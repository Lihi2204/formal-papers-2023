module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.PCPCore
import Mathlib.Computability.Primrec.Basic

/-!
# Domino-Word Matching Machine (`mMatch`) for the PCP Reduction

This module constructs and verifies `mMatch words checkSecond`, the freezing 1-tag system with
states that checks whether an input word `# k₁ ⋯ k_ℓ # u # v` (`ℓ ≥ 1`) satisfies
`u = words[k₁] ⋯ words[k_ℓ]` (when `checkSecond = false`) or `v = words[k₁] ⋯ words[k_ℓ]` (when
`checkSecond = true`), following Figure 3 and Section 5 of Fazekas–Seki,
*Freezing 1-Tag Systems with States* (`arXiv:2309.02753`).

## Main definitions

* `Papers.arxiv_2309_02753.mMatch`: freezing 1TASS matching domino indices against either the
  first (`checkSecond = false`) or second (`checkSecond = true`) bit block.

## Main results

* `Papers.arxiv_2309_02753.primrec_mMatch`: `mMatch · checkSecond` is primitive recursive.
* `Papers.arxiv_2309_02753.mMatch_wf`: `mMatch words checkSecond` is always well-formed.
* `Papers.arxiv_2309_02753.mMatch_lang`: exact language characterization of `mMatch`.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Maximum word length and `mMatch` transition table -/

private def maxWordLen (words : List (List Bool)) : ℕ :=
  words.foldl (fun acc w => max acc w.length) 0

private def matchStates (words : List (List Bool)) : ℕ :=
  10 + 2 * words.length + words.length * (maxWordLen words + 1)

private theorem primrec_maxWordLen : Primrec maxWordLen := by
  have hstep : Primrec (fun z : List (List Bool) × ℕ × List Bool => max z.2.1 z.2.2.length) :=
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)).of_eq fun z => by
        simp only [max_def]
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) (Primrec.to₂ hstep)

private theorem le_foldl_max (words : List (List Bool)) (acc : ℕ) :
    acc ≤ words.foldl (fun s w => max s w.length) acc ∧
      ∀ w ∈ words, w.length ≤ words.foldl (fun s w => max s w.length) acc := by
  induction words generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons w ws ih =>
    have ⟨h1, h2⟩ := ih (max acc w.length)
    refine ⟨le_trans (le_max_left _ _) h1, fun w' hw' => ?_⟩
    rcases List.mem_cons.mp hw' with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 w' hmem

private theorem length_le_maxWordLen {words : List (List Bool)} {w : List Bool}
    (hw : w ∈ words) : w.length ≤ maxWordLen words :=
  (le_foldl_max words 0).2 w hw

private def matchCellLow (n : ℕ) (checkSecond : Bool) (q x : ℕ) : Option (ℕ × Option ℕ) :=
  let A := n + 3
  if q < 5 then pcpValCell n q x
  else if q = 5 then
    if 3 ≤ x ∧ x < A then some (5, some x)
    else if A + 3 ≤ x ∧ x < 2 * A then some (10 + (x - (A + 3)), some (x - A))
    else if x = A then some (if checkSecond then 6 else 7, some x)
    else none
  else if q = 6 then
    if x = A + 1 ∨ x = A + 2 then some (6, some x)
    else if x = A then some (7, some x) else none
  else if q = 7 then
    if x = 1 ∨ x = 2 then some (7, some x)
    else if x = (if checkSecond then 0 else A) then some (9, some x) else none
  else if q = 8 then
    if x = 1 ∨ x = 2 ∨ x = A + 1 ∨ x = A + 2 ∨ x = A then some (8, some x)
    else if x = 0 then some (5, some 0) else none
  else none

private def matchCellWord (words : List (List Bool)) (checkSecond : Bool) (q x : ℕ) :
    Option (ℕ × Option ℕ) :=
  let n := words.length
  let A := n + 3
  let L := maxWordLen words + 1
  if q < 10 + n then
    let k := q - 10
    if A + 3 ≤ x ∧ x < 2 * A then some (q, some x)
    else if x = A then
      if checkSecond then some (10 + n + k, some x)
      else if (words[k]?.getD []).length = 0 then some (8, some x)
      else some (10 + 2 * n + k * L, some x)
    else none
  else if q < 10 + 2 * n then
    let k := q - (10 + n)
    if x = A + 1 ∨ x = A + 2 then some (q, some x)
    else if x = A then
      if (words[k]?.getD []).length = 0 then some (8, some x)
      else some (10 + 2 * n + k * L, some x)
    else none
  else
    let k := (q - (10 + 2 * n)) / L
    let j := (q - (10 + 2 * n)) % L
    let w := words[k]?.getD []
    if j = 0 ∧ (x = 1 ∨ x = 2) then some (q, some x)
    else match w[j]? with
      | none => none
      | some b =>
        if x = A + (if b then 2 else 1) then
          some (if j + 1 = w.length then 8 else q + 1, some (if b then 2 else 1))
        else none

private def matchCell (words : List (List Bool)) (checkSecond : Bool) (q x : ℕ) :
    Option (ℕ × Option ℕ) :=
  if q < 10 then matchCellLow words.length checkSecond q x
  else matchCellWord words checkSecond q x

private theorem primrec_matchCellLow (checkSecond : Bool) :
    Primrec (fun p : ℕ × ℕ × ℕ => matchCellLow p.1 checkSecond p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hq : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hA : Primrec (fun p : ℕ × ℕ × ℕ => p.1 + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have h2A : Primrec (fun p : ℕ × ℕ × ℕ => 2 * (p.1 + 3)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hA
  have hA1 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 1) :=
    Primrec.nat_add.comp hA (Primrec.const 1)
  have hA2 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 2) :=
    Primrec.nat_add.comp hA (Primrec.const 2)
  have hA3 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3) :=
    Primrec.nat_add.comp hA (Primrec.const 3)
  have hmk : ∀ c : ℕ, Primrec (fun p : ℕ × ℕ × ℕ => some (c, some p.2.2)) := fun c =>
    Primrec.option_some.comp (Primrec.pair (Primrec.const c) (Primrec.option_some.comp hx))
  have hmkI : PrimrecPred (fun p : ℕ × ℕ × ℕ => 3 ≤ p.2.2 ∧ p.2.2 < p.1 + 3) :=
    (Primrec.nat_le.comp (Primrec.const 3) hx).and (Primrec.nat_lt.comp hx hA)
  have hunmI : PrimrecPred (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3 ≤ p.2.2 ∧ p.2.2 < 2 * (p.1 + 3)) :=
    (Primrec.nat_le.comp hA3 hx).and (Primrec.nat_lt.comp hx h2A)
  have hmkB : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 = 1 ∨ p.2.2 = 2) :=
    (Primrec.eq.comp hx (Primrec.const 1)).or (Primrec.eq.comp hx (Primrec.const 2))
  have hunmB : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2) :=
    (Primrec.eq.comp hx hA1).or (Primrec.eq.comp hx hA2)
  have h5_mark : Primrec (fun p : ℕ × ℕ × ℕ =>
      some (10 + (p.2.2 - ((p.1 + 3) + 3)), some (p.2.2 - (p.1 + 3)))) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.nat_add.comp (Primrec.const 10) (Primrec.nat_sub.comp hx hA3))
      (Primrec.option_some.comp (Primrec.nat_sub.comp hx hA)))
  have h5 := Primrec.ite hmkI (hmk 5)
    (Primrec.ite hunmI h5_mark
      (Primrec.ite (Primrec.eq.comp hx hA) (hmk (if checkSecond then 6 else 7))
        (Primrec.const none)))
  have h6 := Primrec.ite hunmB (hmk 6)
    (Primrec.ite (Primrec.eq.comp hx hA) (hmk 7) (Primrec.const none))
  have h7_sep : Primrec (fun p : ℕ × ℕ × ℕ => if checkSecond then 0 else p.1 + 3) := by
    cases checkSecond
    · exact hA
    · exact Primrec.const 0
  have h7 := Primrec.ite hmkB (hmk 7)
    (Primrec.ite (Primrec.eq.comp hx h7_sep) (hmk 9) (Primrec.const none))
  have h8_skip : PrimrecPred (fun p : ℕ × ℕ × ℕ =>
      p.2.2 = 1 ∨ p.2.2 = 2 ∨ p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2 ∨
        p.2.2 = p.1 + 3) :=
    (Primrec.eq.comp hx (Primrec.const 1)).or
      ((Primrec.eq.comp hx (Primrec.const 2)).or
        ((Primrec.eq.comp hx hA1).or
          ((Primrec.eq.comp hx hA2).or (Primrec.eq.comp hx hA))))
  have h8 := Primrec.ite h8_skip (hmk 8)
    (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const (some (5, some 0)))
      (Primrec.const none))
  exact (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 5)) primrec_pcpValCell
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 5)) h5
      (Primrec.ite (Primrec.eq.comp hq (Primrec.const 6)) h6
        (Primrec.ite (Primrec.eq.comp hq (Primrec.const 7)) h7
          (Primrec.ite (Primrec.eq.comp hq (Primrec.const 8)) h8
            (Primrec.const none)))))).of_eq fun _ => rfl

private theorem primrec_getWord {α : Type*} [Primcodable α]
    {fw : α → List (List Bool)} {fk : α → ℕ} (hw : Primrec fw) (hk : Primrec fk) :
    Primrec (fun a => (fw a)[fk a]?.getD []) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hw hk) (Primrec.const [])
    Primrec₂.right).of_eq fun a => by cases (fw a)[fk a]? <;> rfl

private theorem primrec_matchCellWord (checkSecond : Bool) :
    Primrec (fun p : List (List Bool) × ℕ × ℕ => matchCellWord p.1 checkSecond p.2.1 p.2.2) := by
  have hw : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.1) := Primrec.fst
  have hq : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.1.length) :=
    Primrec.list_length.comp hw
  have hA : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.1.length + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have h2A : Primrec (fun p : List (List Bool) × ℕ × ℕ => 2 * (p.1.length + 3)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hA
  have hA1 : Primrec (fun p : List (List Bool) × ℕ × ℕ => (p.1.length + 3) + 1) :=
    Primrec.nat_add.comp hA (Primrec.const 1)
  have hA2 : Primrec (fun p : List (List Bool) × ℕ × ℕ => (p.1.length + 3) + 2) :=
    Primrec.nat_add.comp hA (Primrec.const 2)
  have hA3 : Primrec (fun p : List (List Bool) × ℕ × ℕ => (p.1.length + 3) + 3) :=
    Primrec.nat_add.comp hA (Primrec.const 3)
  have hL : Primrec (fun p : List (List Bool) × ℕ × ℕ => maxWordLen p.1 + 1) :=
    Primrec.nat_add.comp (primrec_maxWordLen.comp hw) (Primrec.const 1)
  have h10n : Primrec (fun p : List (List Bool) × ℕ × ℕ => 10 + p.1.length) :=
    Primrec.nat_add.comp (Primrec.const 10) hn
  have h102n : Primrec (fun p : List (List Bool) × ℕ × ℕ => 10 + 2 * p.1.length) :=
    Primrec.nat_add.comp (Primrec.const 10) (Primrec.nat_mul.comp (Primrec.const 2) hn)
  have hkeep : Primrec (fun p : List (List Bool) × ℕ × ℕ => some (p.2.1, some p.2.2)) :=
    Primrec.option_some.comp (Primrec.pair hq (Primrec.option_some.comp hx))
  have hgo8 : Primrec (fun p : List (List Bool) × ℕ × ℕ => some (8, some p.2.2)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.const 8) (Primrec.option_some.comp hx))
  have hk1 : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.2.1 - 10) :=
    Primrec.nat_sub.comp hq (Primrec.const 10)
  have hgoSkipU : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      some (10 + p.1.length + (p.2.1 - 10), some p.2.2)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.nat_add.comp h10n hk1)
      (Primrec.option_some.comp hx))
  have hgoW1 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      some (10 + 2 * p.1.length + (p.2.1 - 10) * (maxWordLen p.1 + 1), some p.2.2)) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.nat_add.comp h102n (Primrec.nat_mul.comp hk1 hL)) (Primrec.option_some.comp hx))
  have hlen1 : Primrec (fun p : List (List Bool) × ℕ × ℕ => (p.1[p.2.1 - 10]?.getD []).length) :=
    Primrec.list_length.comp (primrec_getWord hw hk1)
  have hbr1_A : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      if checkSecond then some (10 + p.1.length + (p.2.1 - 10), some p.2.2)
      else if (p.1[p.2.1 - 10]?.getD []).length = 0 then some (8, some p.2.2)
      else some (10 + 2 * p.1.length + (p.2.1 - 10) * (maxWordLen p.1 + 1), some p.2.2)) := by
    cases checkSecond
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Primrec.ite (Primrec.eq.comp hlen1 (Primrec.const 0)) hgo8 hgoW1
    · simp only [↓reduceIte]
      exact hgoSkipU
  have hbr1 := Primrec.ite
    ((Primrec.nat_le.comp hA3 hx).and (Primrec.nat_lt.comp hx h2A)) hkeep
    (Primrec.ite (Primrec.eq.comp hx hA) hbr1_A (Primrec.const none))
  have hk2 : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.2.1 - (10 + p.1.length)) :=
    Primrec.nat_sub.comp hq h10n
  have hlen2 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      (p.1[p.2.1 - (10 + p.1.length)]?.getD []).length) :=
    Primrec.list_length.comp (primrec_getWord hw hk2)
  have hgoW2 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      some (10 + 2 * p.1.length + (p.2.1 - (10 + p.1.length)) * (maxWordLen p.1 + 1),
        some p.2.2)) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.nat_add.comp h102n (Primrec.nat_mul.comp hk2 hL)) (Primrec.option_some.comp hx))
  have hbr2 := Primrec.ite
    ((Primrec.eq.comp hx hA1).or (Primrec.eq.comp hx hA2)) hkeep
    (Primrec.ite (Primrec.eq.comp hx hA)
      (Primrec.ite (Primrec.eq.comp hlen2 (Primrec.const 0)) hgo8 hgoW2)
      (Primrec.const none))
  have hrem : Primrec (fun p : List (List Bool) × ℕ × ℕ => p.2.1 - (10 + 2 * p.1.length)) :=
    Primrec.nat_sub.comp hq h102n
  have hk3 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      (p.2.1 - (10 + 2 * p.1.length)) / (maxWordLen p.1 + 1)) :=
    Primrec.nat_div.comp hrem hL
  have hj3 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      (p.2.1 - (10 + 2 * p.1.length)) % (maxWordLen p.1 + 1)) :=
    Primrec.nat_mod.comp hrem hL
  have hw3 : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      p.1[(p.2.1 - (10 + 2 * p.1.length)) / (maxWordLen p.1 + 1)]?.getD []) :=
    primrec_getWord hw hk3
  have hbitOpt := Primrec.list_getElem?.comp hw3 hj3
  have hstep : Primrec₂ (fun (p : List (List Bool) × ℕ × ℕ) (b : Bool) =>
      if p.2.2 = (p.1.length + 3) + (if b then 2 else 1) then
        some (if (p.2.1 - (10 + 2 * p.1.length)) % (maxWordLen p.1 + 1) + 1 =
            (p.1[(p.2.1 - (10 + 2 * p.1.length)) / (maxWordLen p.1 + 1)]?.getD []).length
          then 8 else p.2.1 + 1, some (if b then 2 else 1))
      else none) := by
    have hb21 : Primrec (fun z : (List (List Bool) × ℕ × ℕ) × Bool =>
        if z.2 then 2 else 1) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.const 2) (Primrec.const 1)
    have hcond : PrimrecPred (fun z : (List (List Bool) × ℕ × ℕ) × Bool =>
        z.1.2.2 = (z.1.1.length + 3) + (if z.2 then 2 else 1)) :=
      Primrec.eq.comp (hx.comp Primrec.fst) (Primrec.nat_add.comp (hA.comp Primrec.fst) hb21)
    have hnextQ : Primrec (fun z : (List (List Bool) × ℕ × ℕ) × Bool =>
        if (z.1.2.1 - (10 + 2 * z.1.1.length)) % (maxWordLen z.1.1 + 1) + 1 =
            (z.1.1[(z.1.2.1 - (10 + 2 * z.1.1.length)) / (maxWordLen z.1.1 + 1)]?.getD []).length
          then 8 else z.1.2.1 + 1) :=
      Primrec.ite
        (Primrec.eq.comp (Primrec.nat_add.comp (hj3.comp Primrec.fst) (Primrec.const 1))
          (Primrec.list_length.comp (hw3.comp Primrec.fst)))
        (Primrec.const 8)
        (Primrec.nat_add.comp (hq.comp Primrec.fst) (Primrec.const 1))
    exact Primrec.to₂ (Primrec.ite hcond
      (Primrec.option_some.comp (Primrec.pair hnextQ (Primrec.option_some.comp hb21)))
      (Primrec.const none))
  have hbr3 := Primrec.ite
    ((Primrec.eq.comp hj3 (Primrec.const 0)).and
      ((Primrec.eq.comp hx (Primrec.const 1)).or (Primrec.eq.comp hx (Primrec.const 2))))
    hkeep
    (Primrec.option_casesOn hbitOpt (Primrec.const none) hstep)
  exact (Primrec.ite (Primrec.nat_lt.comp hq h10n) hbr1
    (Primrec.ite (Primrec.nat_lt.comp hq h102n) hbr2 hbr3)).of_eq fun p => by
      unfold matchCellWord; dsimp only
      by_cases h1 : p.2.1 < 10 + p.1.length
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p.2.1 < 10 + 2 * p.1.length
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : (p.2.1 - (10 + 2 * p.1.length)) % (maxWordLen p.1 + 1) = 0 ∧
              (p.2.2 = 1 ∨ p.2.2 = 2)
          · simp only [h3, and_self, ↓reduceIte]
          · simp only [h3, ↓reduceIte]
            let k := (p.2.1 - (10 + 2 * p.1.length)) / (maxWordLen p.1 + 1)
            let j := (p.2.1 - (10 + 2 * p.1.length)) % (maxWordLen p.1 + 1)
            cases (p.1[k]?.getD [])[j]? <;> rfl

private theorem primrec_matchCell (checkSecond : Bool) :
    Primrec (fun p : List (List Bool) × ℕ × ℕ => matchCell p.1 checkSecond p.2.1 p.2.2) := by
  have hlow : Primrec (fun p : List (List Bool) × ℕ × ℕ =>
      matchCellLow p.1.length checkSecond p.2.1 p.2.2) :=
    (primrec_matchCellLow checkSecond).comp
      (Primrec.pair (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  exact (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 10))
    hlow (primrec_matchCellWord checkSecond)).of_eq fun _ => rfl

/-- `FinFr1TASS` accepting `# k₁ ⋯ k_ℓ # u # v` (`ℓ ≥ 1`) iff the first bit block `u` (when
`checkSecond = false`) or second bit block `v` (when `checkSecond = true`) equals the concatenation
of `words[k₁] ⋯ words[k_ℓ]`. -/
def mMatch (words : List (List Bool)) (checkSecond : Bool) : FinFr1TASS where
  numAlpha := words.length + 3
  numTape := 2 * (words.length + 3)
  numStates := matchStates words
  embed := (List.range (words.length + 3)).map (· + (words.length + 3))
  start := 0
  accept := [9]
  delta := mkTable (matchStates words) (2 * (words.length + 3))
    (fun q x => matchCell words checkSecond q x)
  acceptEmpty := false

theorem mMatch_numAlpha (words : List (List Bool)) (checkSecond : Bool) :
    (mMatch words checkSecond).numAlpha = words.length + 3 := by rfl

private theorem mMatch_numStates (words : List (List Bool)) (checkSecond : Bool) :
    (mMatch words checkSecond).numStates = matchStates words := rfl

private theorem mMatch_numTape (words : List (List Bool)) (checkSecond : Bool) :
    (mMatch words checkSecond).numTape = 2 * (words.length + 3) := rfl

theorem primrec_mMatch (checkSecond : Bool) :
    Primrec (fun words : List (List Bool) => mMatch words checkSecond) := by
  have hn : Primrec (fun words : List (List Bool) => words.length) := Primrec.list_length
  have hA : Primrec (fun words : List (List Bool) => words.length + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have h2A : Primrec (fun words : List (List Bool) => 2 * (words.length + 3)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hA
  have hQ : Primrec matchStates :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 10) (Primrec.nat_mul.comp (Primrec.const 2) hn))
      (Primrec.nat_mul.comp hn (Primrec.nat_add.comp primrec_maxWordLen (Primrec.const 1)))
  have hemb : Primrec (fun words : List (List Bool) =>
      (List.range (words.length + 3)).map (· + (words.length + 3))) :=
    Primrec.list_map (Primrec.list_range.comp hA)
      (Primrec.nat_add.comp Primrec.snd (hA.comp Primrec.fst))
  have hdel := primrec_mkTable hQ h2A (primrec_matchCell checkSecond)
  exact primrec_finFr1TASS_mk hA h2A hQ hemb (Primrec.const 0) (Primrec.const [9])
    hdel (Primrec.const false)

private theorem matchCellLow_valid {words : List (List Bool)} {checkSecond : Bool}
    {q x q' : ℕ} {opt : Option ℕ}
    (h : matchCellLow words.length checkSecond q x = some (q', opt)) :
    q' < matchStates words ∧ ∀ y, opt = some y → y ≤ x := by
  unfold matchCellLow at h; dsimp only at h
  by_cases hlt : q < 5
  · simp only [hlt, ↓reduceIte] at h
    have hv := pcpValCell_valid h
    exact ⟨by unfold matchStates; omega, hv.2⟩
  · simp only [hlt, ↓reduceIte] at h
    by_cases h5 : q = 5
    · simp only [h5, ↓reduceIte] at h
      split_ifs at h <;> (cases h; exact ⟨by unfold matchStates; omega,
        fun y hy => by cases hy; omega⟩)
    · simp only [h5, ↓reduceIte] at h
      by_cases h6 : q = 6
      · simp only [h6, ↓reduceIte] at h
        split_ifs at h <;> (cases h; exact ⟨by unfold matchStates; omega,
          fun y hy => by cases hy; omega⟩)
      · simp only [h6, ↓reduceIte] at h
        by_cases h7 : q = 7
        · simp only [h7, ↓reduceIte] at h
          split_ifs at h <;> (cases h; exact ⟨by unfold matchStates; omega,
            fun y hy => by cases hy; omega⟩)
        · simp only [h7, ↓reduceIte] at h
          by_cases h8 : q = 8
          · simp only [h8, ↓reduceIte] at h
            split_ifs at h <;> (cases h; exact ⟨by unfold matchStates; omega,
              fun y hy => by cases hy; omega⟩)
          · simp only [h8, ↓reduceIte] at h; cases h

private theorem matchCellWord_valid {words : List (List Bool)} {checkSecond : Bool}
    {q x q' : ℕ} {opt : Option ℕ} (hq : q < matchStates words) (hq10 : ¬ q < 10)
    (h : matchCellWord words checkSecond q x = some (q', opt)) :
    q' < matchStates words ∧ ∀ y, opt = some y → y ≤ x := by
  have hLpos : 0 < maxWordLen words + 1 := Nat.zero_lt_succ _
  unfold matchCellWord at h; dsimp only at h
  by_cases h1 : q < 10 + words.length
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h <;> (cases h; try exact ⟨hq, fun y hy => by cases hy; omega⟩)
    · exact ⟨by unfold matchStates; omega, fun y hy => by cases hy; omega⟩
    · exact ⟨by unfold matchStates; omega, fun y hy => by cases hy; omega⟩
    · have hmul : (q - 10) * (maxWordLen words + 1) < words.length * (maxWordLen words + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hLpos
      exact ⟨by unfold matchStates; omega, fun y hy => by cases hy; omega⟩
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : q < 10 + 2 * words.length
    · simp only [h2, ↓reduceIte] at h
      split_ifs at h <;> (cases h; try exact ⟨hq, fun y hy => by cases hy; omega⟩)
      · exact ⟨by unfold matchStates; omega, fun y hy => by cases hy; omega⟩
      · have hmul : (q - (10 + words.length)) * (maxWordLen words + 1) <
            words.length * (maxWordLen words + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hLpos
        exact ⟨by unfold matchStates; omega, fun y hy => by cases hy; omega⟩
    · simp only [h2, ↓reduceIte] at h
      by_cases hskip : (q - (10 + 2 * words.length)) % (maxWordLen words + 1) = 0 ∧
          (x = 1 ∨ x = 2)
      · simp only [hskip] at h
        cases h; exact ⟨hq, fun y hy => by cases hy; omega⟩
      · simp only [hskip] at h
        let k := (q - (10 + 2 * words.length)) / (maxWordLen words + 1)
        let j := (q - (10 + 2 * words.length)) % (maxWordLen words + 1)
        let wk := words[k]?.getD []
        cases hget : wk[j]? with
        | none =>
          change (match wk[j]? with | none => none | some b => _) = some (q', opt) at h
          rw [hget] at h; cases h
        | some b =>
          change (match wk[j]? with | none => none | some b => _) = some (q', opt) at h
          rw [hget] at h
          by_cases hx_eq : x = words.length + 3 + (if b then 2 else 1)
          · simp only [hx_eq, ↓reduceIte] at h
            cases h
            refine ⟨?_, fun y hy => by
              cases hy; cases b <;> simp at hx_eq ⊢ <;> omega⟩
            split_ifs with hend
            · unfold matchStates; omega
            · have hrem_lt :
                  q - (10 + 2 * words.length) < words.length * (maxWordLen words + 1) := by
                unfold matchStates at hq; omega
              have hklt : k < words.length := (Nat.div_lt_iff_lt_mul hLpos).mpr hrem_lt
              have hw_eq : wk = words[k] := by simp [wk, hklt]
              have hjlt : j < words[k].length := by
                rw [hw_eq] at hget
                exact (List.getElem?_eq_some_iff.mp hget).1
              have hlen_le : words[k].length ≤ maxWordLen words :=
                length_le_maxWordLen (List.getElem_mem hklt)
              have hq_decomp : q = 10 + 2 * words.length + k * (maxWordLen words + 1) + j := by
                have hdm : (maxWordLen words + 1) * k + j = q - (10 + 2 * words.length) :=
                  Nat.div_add_mod (q - (10 + 2 * words.length)) (maxWordLen words + 1)
                rw [Nat.mul_comm] at hdm; omega
              have hmul : (k + 1) * (maxWordLen words + 1) ≤
                  words.length * (maxWordLen words + 1) :=
                Nat.mul_le_mul_right _ hklt
              rw [Nat.add_mul, Nat.one_mul] at hmul
              have hj1_lt : j + 1 < maxWordLen words + 1 := by
                have hend' : ¬ (j + 1 = wk.length) := hend
                rw [hw_eq] at hend'; omega
              unfold matchStates; omega
          · simp only [hx_eq, ↓reduceIte] at h; cases h

theorem mMatch_wf (words : List (List Bool)) (checkSecond : Bool) :
    (mMatch words checkSecond).WellFormed where
  numStates_pos := by rw [mMatch_numStates]; unfold matchStates; omega
  start_lt := by change 0 < matchStates words; unfold matchStates; omega
  accept_lt q hq := by
    rw [mMatch_numStates]
    simp only [mMatch, List.mem_singleton] at hq
    unfold matchStates; omega
  embed_len := by simp [mMatch]
  embed_nodup := by
    simp only [mMatch]
    exact List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  embed_lt x hx := by
    rw [mMatch_numTape]
    simp only [mMatch, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨a, ha, rfl⟩; omega
  delta_len := mkTable_len _ _ _
  delta_row_len _ hrow := mkTable_row_len _ _ _ hrow
  delta_valid q hq x hx q' opt hlk := by
    rw [mMatch_numStates] at hq ⊢
    rw [mMatch_numTape] at hx
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl hq hx] at hlk
    unfold matchCell at hlk
    split_ifs at hlk with hlt10
    · exact matchCellLow_valid hlk
    · exact matchCellWord_valid hq hlt10 hlk

private theorem mMatch_hasVal (words : List (List Bool)) (checkSecond : Bool) :
    HasPCPValidation words.length (mMatch words checkSecond) where
  wf := mMatch_wf words checkSecond
  numAlpha_eq := rfl
  numTape_eq := rfl
  numStates_ge := by rw [mMatch_numStates]; unfold matchStates; omega
  start_eq := rfl
  acceptEmpty_eq := rfl
  accept_ge q hq := by simp only [mMatch, List.mem_singleton] at hq; omega
  embed_eq := rfl
  lookup_val q hq x hx := by
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
      (by unfold matchStates; omega) hx]
    have hlt10 : q < 10 := by omega
    simp [matchCell, matchCellLow, hlt10, hq]

/-! ### Exact operational semantics of `mMatch` -/

private def mMatchFr (words : List (List Bool)) (checkSecond : Bool) :
    Fr1TASS (Fin (words.length + 3)) (Fin (2 * (words.length + 3))) (Fin (matchStates words)) :=
  (mMatch words checkSecond).toFr1TASS (mMatch_wf words checkSecond)

private theorem mMatch_not_acc {words : List (List Bool)} {checkSecond : Bool}
    (q : Fin (matchStates words)) (hq : q.val ≠ 9) :
    q ∉ (mMatchFr words checkSecond).accept := by
  intro hm
  have := (FinFr1TASS.toFr1TASS_mem_accept (mMatch_wf words checkSecond) q).mp hm
  simp only [mMatch, List.mem_singleton] at this
  exact hq this

private theorem mMatch_step_w {words : List (List Bool)} {checkSecond : Bool}
    {q q' : Fin (matchStates words)} {x y : Fin (2 * (words.length + 3))}
    {t : List (Fin (2 * (words.length + 3)))}
    (hlk : (mMatch words checkSecond).lookup q.val x.val = some (q'.val, some y.val)) :
    (mMatchFr words checkSecond).step? ⟨q, x :: t⟩ = some ⟨q', t ++ [y]⟩ :=
  step?_write_of_lookup (mMatch_wf words checkSecond) (q := q) (x := x) (t := t) hlk q'.2 y.2

private theorem mMatch_step_n {words : List (List Bool)} {checkSecond : Bool}
    {q : Fin (matchStates words)} {x : Fin (2 * (words.length + 3))}
    {t : List (Fin (2 * (words.length + 3)))}
    (hlk : (mMatch words checkSecond).lookup q.val x.val = none) :
    (mMatchFr words checkSecond).step? ⟨q, x :: t⟩ = none :=
  step?_none_of_lookup (mMatch_wf words checkSecond) hlk

private theorem lt_matchStates_of_lt_ten (words : List (List Bool)) {q : ℕ} (hq : q < 10) :
    q < matchStates words := by
  unfold matchStates; omega

private theorem mMatch_returnToZero (words : List (List Bool)) (checkSecond : Bool)
    (toSkip suf : List (Fin (2 * (words.length + 3))))
    (hskip : ∀ x ∈ toSkip, x.val = 1 ∨ x.val = 2 ∨ x.val = words.length + 3 + 1 ∨
      x.val = words.length + 3 + 2 ∨ x.val = words.length + 3) :
    ReachesAccept (mMatchFr words checkSecond)
      ⟨⟨8, lt_matchStates_of_lt_ten words (by omega)⟩, toSkip ++ mkHashFin words.length :: suf⟩ ↔
    ReachesAccept (mMatchFr words checkSecond)
      ⟨⟨5, lt_matchStates_of_lt_ten words (by omega)⟩,
        suf ++ toSkip ++ [mkHashFin words.length]⟩ := by
  have hloop : ∀ x ∈ toSkip,
      (mMatchFr words checkSecond).delta ⟨8, lt_matchStates_of_lt_ten words (by omega)⟩ x =
        some (⟨8, lt_matchStates_of_lt_ten words (by omega)⟩, some x) := by
    intro x hx
    have hlk : (mMatch words checkSecond).lookup 8 x.val = some (8, some x.val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
        (lt_matchStates_of_lt_ten words (by omega)) x.2]
      unfold matchCell matchCellLow; dsimp only; simp [hskip x hx]
    exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words checkSecond) hlk
  rw [reachesAccept_skip (mMatch_not_acc ⟨8, lt_matchStates_of_lt_ten words (by omega)⟩ (by simp))
    hloop]
  have hlk80 : (mMatch words checkSecond).lookup 8 (mkHashFin words.length).val =
      some (5, some (mkHashFin words.length).val) := by
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
      (lt_matchStates_of_lt_ten words (by omega)) (mkHashFin words.length).2]
    unfold matchCell matchCellLow; simp only [mkHashFin_val]; simp
  have hst80 := mMatch_step_w (words := words) (checkSecond := checkSecond)
    (q := ⟨8, lt_matchStates_of_lt_ten words (by omega)⟩)
    (q' := ⟨5, lt_matchStates_of_lt_ten words (by omega)⟩)
    (x := mkHashFin words.length) (y := mkHashFin words.length) (t := suf ++ toSkip) hlk80
  rw [List.cons_append, reachesAccept_step
    (mMatch_not_acc ⟨8, lt_matchStates_of_lt_ten words (by omega)⟩ (by simp)) hst80]

private theorem wordState_lt (words : List (List Bool)) (k : Fin words.length) {j : ℕ}
    (hj : j < maxWordLen words + 1) :
    10 + 2 * words.length + k.val * (maxWordLen words + 1) + j < matchStates words := by
  have hmul : (k.val + 1) * (maxWordLen words + 1) ≤ words.length * (maxWordLen words + 1) :=
    Nat.mul_le_mul_right _ k.2
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold matchStates; omega

private theorem mMatch_lookup_word (words : List (List Bool)) (checkSecond : Bool)
    (k : Fin words.length) {j x : ℕ} (hj : j < maxWordLen words + 1)
    (hx : x < 2 * (words.length + 3)) :
    (mMatch words checkSecond).lookup
      (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j) x =
      if j = 0 ∧ (x = 1 ∨ x = 2) then
        some (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j, some x)
      else match words[k.val][j]? with
        | none => none
        | some b =>
          if x = words.length + 3 + (if b then 2 else 1) then
            some (if j + 1 = words[k.val].length then 8
                  else 10 + 2 * words.length + k.val * (maxWordLen words + 1) + (j + 1),
                  some (if b then 2 else 1))
          else none := by
  rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl (wordState_lt words k hj) hx]
  have hn10 : ¬ (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j < 10) := by omega
  have hn10n : ¬ (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j <
      10 + words.length) := by omega
  have hn102n : ¬ (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j <
      10 + 2 * words.length) := by omega
  have hsub : 10 + 2 * words.length + k.val * (maxWordLen words + 1) + j -
      (10 + 2 * words.length) = k.val * (maxWordLen words + 1) + j := by omega
  have hdiv : (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j -
      (10 + 2 * words.length)) / (maxWordLen words + 1) = k.val := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (10 + 2 * words.length + k.val * (maxWordLen words + 1) + j -
      (10 + 2 * words.length)) % (maxWordLen words + 1) = j := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [matchCell, hn10, ↓reduceIte, matchCellWord, hn10n, hn102n, hdiv, hmod, k.2,
    getElem?_pos, Option.getD_some]
  simp only [Nat.add_assoc]

private theorem mMatch_matchSuffix (words : List (List Bool)) (checkSecond : Bool)
    (k : Fin words.length)
    (sep : Fin (2 * (words.length + 3)))
    (hsep : sep.val ≠ 1 ∧ sep.val ≠ 2 ∧ sep.val ≠ words.length + 3 + 1 ∧
      sep.val ≠ words.length + 3 + 2)
    (rest : List (Fin (2 * (words.length + 3)))) :
    ∀ (d j : ℕ) (hjd : j + d + 1 = words[k.val].length)
      (u' : List Bool) (suf : List (Fin (2 * (words.length + 3)))),
      ReachesAccept (mMatchFr words checkSecond)
        ⟨⟨10 + 2 * words.length + k.val * (maxWordLen words + 1) + j,
            wordState_lt words k (by
              have := length_le_maxWordLen (List.getElem_mem k.2); omega)⟩,
          u'.map (unmBitFin words.length) ++ sep :: rest ++ suf⟩ ↔
      ∃ u'', u' = (words[k.val].drop j) ++ u'' ∧
        ReachesAccept (mMatchFr words checkSecond)
          ⟨⟨8, lt_matchStates_of_lt_ten words (by omega)⟩,
            u''.map (unmBitFin words.length) ++ sep :: rest ++ suf ++
              (words[k.val].drop j).map (mkBitFin words.length)⟩ := by
  have hleW : words[k.val].length ≤ maxWordLen words :=
    length_le_maxWordLen (List.getElem_mem k.2)
  intro d
  induction d with
  | zero =>
    intro j hjd u' suf
    have hjlt : j < words[k.val].length := by omega
    have hjltL : j < maxWordLen words + 1 := by omega
    let qj : Fin (matchStates words) :=
      ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1) + j, wordState_lt words k hjltL⟩
    have hnot : qj ∉ (mMatchFr words checkSecond).accept :=
      mMatch_not_acc qj (by simp [qj]; omega)
    have hdrop : words[k.val].drop j = [words[k.val][j]] := by
      rw [List.drop_eq_getElem_cons hjlt, List.drop_eq_nil_of_le (by omega)]
    cases u' with
    | nil =>
      have hlk : (mMatch words checkSecond).lookup qj.val sep.val = none := by
        rw [mMatch_lookup_word words checkSecond k hjltL sep.2]
        simp only [hsep.1, hsep.2.1, or_self, and_false, ↓reduceIte, hjlt, getElem?_pos]
        cases words[k.val][j] <;> simp [hsep.2.2.1, hsep.2.2.2]
      have hst := mMatch_step_n (words := words) (checkSecond := checkSecond)
        (q := qj) (x := sep) (t := rest ++ suf) hlk
      simp only [List.map_nil, List.nil_append, List.cons_append, hdrop]
      exact iff_of_false (not_reachesAccept_stuck hnot hst)
        (by rintro ⟨_, heq, _⟩; simp at heq)
    | cons b u'' =>
      by_cases hbw : b = words[k.val][j]
      · subst hbw
        have hlk : (mMatch words checkSecond).lookup qj.val
            (unmBitFin words.length words[k.val][j]).val =
            some (8, some (mkBitFin words.length words[k.val][j]).val) := by
          rw [mMatch_lookup_word words checkSecond k hjltL (unmBitFin words.length _).2]
          have hne12 : ¬ ((unmBitFin words.length words[k.val][j]).val = 1 ∨
              (unmBitFin words.length words[k.val][j]).val = 2) := by
            simp only [unmBitFin_val]; cases words[k.val][j] <;> simp
          have hj1 : j + 1 = words[k.val].length := by omega
          have hnot0 : ¬ (j = 0 ∧ ((unmBitFin words.length words[k.val][j]).val = 1 ∨
              (unmBitFin words.length words[k.val][j]).val = 2)) := fun hc => hne12 hc.2
          simp only [hnot0, ↓reduceIte]
          simp only [hjlt, getElem?_pos, unmBitFin_val, mkBitFin_val, hj1, ↓reduceIte]
        have hst := mMatch_step_w (words := words) (checkSecond := checkSecond)
          (q := qj) (q' := ⟨8, lt_matchStates_of_lt_ten words (by omega)⟩)
          (x := unmBitFin words.length words[k.val][j])
          (y := mkBitFin words.length words[k.val][j])
          (t := u''.map (unmBitFin words.length) ++ sep :: rest ++ suf) hlk
        simp only [List.map_cons, List.cons_append, hdrop]
        rw [reachesAccept_step hnot (by simpa only [List.append_assoc, List.cons_append] using hst)]
        constructor
        · intro hr
          exact ⟨u'', rfl,
            by simpa only [List.append_assoc, List.cons_append, List.map_nil] using hr⟩
        · rintro ⟨u''', heq, hr⟩
          simp only [List.cons.injEq, true_and] at heq
          subst heq
          simpa only [List.append_assoc, List.cons_append, List.map_nil] using hr
      · have hlk : (mMatch words checkSecond).lookup qj.val (unmBitFin words.length b).val =
            none := by
          rw [mMatch_lookup_word words checkSecond k hjltL (unmBitFin words.length b).2]
          have hne12 : ¬ ((unmBitFin words.length b).val = 1 ∨
              (unmBitFin words.length b).val = 2) := by
            simp only [unmBitFin_val]; cases b <;> simp
          have hnot0 : ¬ (j = 0 ∧ ((unmBitFin words.length b).val = 1 ∨
              (unmBitFin words.length b).val = 2)) := fun hc => hne12 hc.2
          simp only [hnot0, ↓reduceIte, hjlt, getElem?_pos]
          simp only [unmBitFin_val]
          cases b <;> cases hwb : words[k.val][j] <;> simp_all
        have hst := mMatch_step_n (words := words) (checkSecond := checkSecond)
          (q := qj) (x := unmBitFin words.length b)
          (t := u''.map (unmBitFin words.length) ++ sep :: rest ++ suf) hlk
        simp only [List.map_cons, List.cons_append, hdrop]
        exact iff_of_false
          (not_reachesAccept_stuck hnot
            (by simpa only [List.append_assoc, List.cons_append] using hst))
          (by rintro ⟨_, heq, _⟩; exact hbw (List.cons.inj heq).1)
  | succ d ih =>
    intro j hjd u' suf
    have hjlt : j < words[k.val].length := by omega
    have hjltL : j < maxWordLen words + 1 := by omega
    have hj1ltL : j + 1 < maxWordLen words + 1 := by omega
    let qj : Fin (matchStates words) :=
      ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1) + j, wordState_lt words k hjltL⟩
    let qj1 : Fin (matchStates words) :=
      ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1) + (j + 1),
        wordState_lt words k hj1ltL⟩
    have hnot : qj ∉ (mMatchFr words checkSecond).accept :=
      mMatch_not_acc qj (by simp [qj]; omega)
    have hdrop : words[k.val].drop j = words[k.val][j] :: words[k.val].drop (j + 1) :=
      List.drop_eq_getElem_cons hjlt
    cases u' with
    | nil =>
      have hlk : (mMatch words checkSecond).lookup qj.val sep.val = none := by
        rw [mMatch_lookup_word words checkSecond k hjltL sep.2]
        simp only [hsep.1, hsep.2.1, or_self, and_false, ↓reduceIte, hjlt, getElem?_pos]
        cases words[k.val][j] <;> simp [hsep.2.2.1, hsep.2.2.2]
      have hst := mMatch_step_n (words := words) (checkSecond := checkSecond)
        (q := qj) (x := sep) (t := rest ++ suf) hlk
      simp only [List.map_nil, List.nil_append, List.cons_append, hdrop]
      exact iff_of_false (not_reachesAccept_stuck hnot hst)
        (by rintro ⟨_, heq, _⟩; simp at heq)
    | cons b u'' =>
      by_cases hbw : b = words[k.val][j]
      · subst hbw
        have hlk : (mMatch words checkSecond).lookup qj.val
            (unmBitFin words.length words[k.val][j]).val =
            some (qj1.val, some (mkBitFin words.length words[k.val][j]).val) := by
          rw [mMatch_lookup_word words checkSecond k hjltL (unmBitFin words.length _).2]
          have hne12 : ¬ ((unmBitFin words.length words[k.val][j]).val = 1 ∨
              (unmBitFin words.length words[k.val][j]).val = 2) := by
            simp only [unmBitFin_val]; cases words[k.val][j] <;> simp
          have hjne : j + 1 ≠ words[k.val].length := by omega
          have hnot0 : ¬ (j = 0 ∧ ((unmBitFin words.length words[k.val][j]).val = 1 ∨
              (unmBitFin words.length words[k.val][j]).val = 2)) := fun hc => hne12 hc.2
          simp only [hnot0, ↓reduceIte]
          simp only [hjlt, getElem?_pos, unmBitFin_val, mkBitFin_val, hjne, qj1, ↓reduceIte]
        have hst := mMatch_step_w (words := words) (checkSecond := checkSecond)
          (q := qj) (q' := qj1) (x := unmBitFin words.length words[k.val][j])
          (y := mkBitFin words.length words[k.val][j])
          (t := u''.map (unmBitFin words.length) ++ sep :: rest ++ suf) hlk
        simp only [List.map_cons, List.cons_append, hdrop]
        rw [reachesAccept_step hnot (by simpa only [List.append_assoc, List.cons_append] using hst)]
        have hre : u''.map (unmBitFin words.length) ++ sep :: (rest ++
              (suf ++ [mkBitFin words.length words[k.val][j]])) =
            u''.map (unmBitFin words.length) ++ sep :: rest ++
              (suf ++ [mkBitFin words.length words[k.val][j]]) := by
          simp [List.append_assoc]
        rw [hre, ih (j + 1) (by omega) u'' (suf ++ [mkBitFin words.length words[k.val][j]])]
        constructor
        · rintro ⟨u''', hu'', hr⟩
          exact ⟨u''', by simp [hu''],
            by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr⟩
        · rintro ⟨u''', heq, hr⟩
          simp only [List.cons.injEq, true_and] at heq
          exact ⟨u''', heq,
            by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hr⟩
      · have hlk : (mMatch words checkSecond).lookup qj.val (unmBitFin words.length b).val =
            none := by
          rw [mMatch_lookup_word words checkSecond k hjltL (unmBitFin words.length b).2]
          have hne12 : ¬ ((unmBitFin words.length b).val = 1 ∨
              (unmBitFin words.length b).val = 2) := by
            simp only [unmBitFin_val]; cases b <;> simp
          have hnot0 : ¬ (j = 0 ∧ ((unmBitFin words.length b).val = 1 ∨
              (unmBitFin words.length b).val = 2)) := fun hc => hne12 hc.2
          simp only [hnot0, ↓reduceIte, hjlt, getElem?_pos]
          simp only [unmBitFin_val]
          cases b <;> cases hwb : words[k.val][j] <;> simp_all
        have hst := mMatch_step_n (words := words) (checkSecond := checkSecond)
          (q := qj) (x := unmBitFin words.length b)
          (t := u''.map (unmBitFin words.length) ++ sep :: rest ++ suf) hlk
        simp only [List.map_cons, List.cons_append, hdrop]
        exact iff_of_false
          (not_reachesAccept_stuck hnot
            (by simpa only [List.append_assoc, List.cons_append] using hst))
          (by rintro ⟨_, heq, _⟩; exact hbw (List.cons.inj heq).1)

private theorem mMatch_skip_mkIdx (words : List (List Bool)) (checkSecond : Bool)
    (ls : List (Fin words.length)) :
    ∀ x ∈ ls.map (mkIdxFin words.length),
      (mMatchFr words checkSecond).delta ⟨5, by unfold matchStates; omega⟩ x =
        some (⟨5, by unfold matchStates; omega⟩, some x) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  have hlk : (mMatch words checkSecond).lookup 5 (mkIdxFin words.length k).val =
      some (5, some (mkIdxFin words.length k).val) := by
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
      (by unfold matchStates; omega) (mkIdxFin words.length k).2]
    unfold matchCell matchCellLow; simp only [mkIdxFin_val]
    have hc : 3 ≤ 3 + k.val ∧ 3 + k.val < words.length + 3 := by omega
    simp [hc]
  exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words checkSecond) hlk

private theorem mMatch_skip_mkBit7 (words : List (List Bool)) (checkSecond : Bool)
    (ls : List Bool) :
    ∀ x ∈ ls.map (mkBitFin words.length),
      (mMatchFr words checkSecond).delta ⟨7, by unfold matchStates; omega⟩ x =
        some (⟨7, by unfold matchStates; omega⟩, some x) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
  have hlk : (mMatch words checkSecond).lookup 7 (mkBitFin words.length b).val =
      some (7, some (mkBitFin words.length b).val) := by
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
      (by unfold matchStates; omega) (mkBitFin words.length b).2]
    simp only [mkBitFin_val]; cases b <;> simp [matchCell, matchCellLow]
  exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words checkSecond) hlk

private theorem mMatch_skip_unmIdx10 (words : List (List Bool)) (checkSecond : Bool)
    (k : Fin words.length) (ls : List (Fin words.length)) :
    ∀ x ∈ ls.map (unmIdxFin words.length),
      (mMatchFr words checkSecond).delta ⟨10 + k.val, by unfold matchStates; omega⟩ x =
        some (⟨10 + k.val, by unfold matchStates; omega⟩, some x) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨k', _, rfl⟩
  have hlk : (mMatch words checkSecond).lookup (10 + k.val) (unmIdxFin words.length k').val =
      some (10 + k.val, some (unmIdxFin words.length k').val) := by
    rw [FinFr1TASS.lookup_mkTable (M := mMatch words checkSecond) rfl
      (by unfold matchStates; omega) (unmIdxFin words.length k').2]
    unfold matchCell matchCellWord; simp only [unmIdxFin_val]
    have hn10 : ¬ (10 + k.val < 10) := by omega
    have hlt10n : 10 + k.val < 10 + words.length := by omega
    have hc : words.length + 3 + 3 ≤ words.length + 3 + 3 + k'.val ∧
        words.length + 3 + 3 + k'.val < 2 * (words.length + 3) := by omega
    simp [hn10, hlt10n, hc]
  exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words checkSecond) hlk

private theorem mMatch_skip_mkBitW0 (words : List (List Bool)) (checkSecond : Bool)
    (k : Fin words.length) (ls : List Bool) :
    ∀ x ∈ ls.map (mkBitFin words.length),
      (mMatchFr words checkSecond).delta
        ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1),
          by simpa only [Nat.add_zero] using wordState_lt words k (Nat.zero_lt_succ _)⟩ x =
      some (⟨10 + 2 * words.length + k.val * (maxWordLen words + 1),
        by simpa only [Nat.add_zero] using wordState_lt words k (Nat.zero_lt_succ _)⟩, some x) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
  have hlk : (mMatch words checkSecond).lookup
      (10 + 2 * words.length + k.val * (maxWordLen words + 1)) (mkBitFin words.length b).val =
      some (10 + 2 * words.length + k.val * (maxWordLen words + 1),
        some (mkBitFin words.length b).val) := by
    have h := mMatch_lookup_word words checkSecond k (j := 0) (Nat.zero_lt_succ _)
      (mkBitFin words.length b).2
    simp only [Nat.add_zero] at h
    rw [h]; simp only [mkBitFin_val]; cases b <;> simp
  exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words checkSecond) hlk

private theorem mMatch_loop_false (words : List (List Bool))
    (kp ks' : List (Fin words.length)) (up u' v : List Bool) :
    ReachesAccept (mMatchFr words false)
      ⟨⟨5, by unfold matchStates; omega⟩,
        kp.map (mkIdxFin words.length) ++ ks'.map (unmIdxFin words.length) ++
          [unmHashFin words.length] ++ up.map (mkBitFin words.length) ++
          u'.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          v.map (unmBitFin words.length) ++ [mkHashFin words.length]⟩ ↔
      u' = ks'.flatMap (fun k => words[k.val]) := by
  induction ks' generalizing kp up u' with
  | nil =>
    have h1 : kp.map (mkIdxFin words.length) ++
        ([] : List (Fin words.length)).map (unmIdxFin words.length) ++
        [unmHashFin words.length] ++ up.map (mkBitFin words.length) ++
        u'.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
        v.map (unmBitFin words.length) ++ [mkHashFin words.length] =
        kp.map (mkIdxFin words.length) ++ ([unmHashFin words.length] ++
          up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
          [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
          [mkHashFin words.length]) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkIdx words false kp)]
    have hlk5A : (mMatch words false).lookup 5 (unmHashFin words.length).val =
        some (7, some (unmHashFin words.length).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl
        (by unfold matchStates; omega) (unmHashFin words.length).2]
      unfold matchCell matchCellLow; simp only [unmHashFin_val]; simp
    have hst5 := mMatch_step_w (words := words) (checkSecond := false)
      (q := ⟨5, by unfold matchStates; omega⟩) (q' := ⟨7, by unfold matchStates; omega⟩)
      (x := unmHashFin words.length) (y := unmHashFin words.length)
      (t := up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
        [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length)) hlk5A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5)]
    rw [reachesAccept_skip (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkBit7 words false up)]
    cases u' with
    | nil =>
      have hlk7A : (mMatch words false).lookup 7 (unmHashFin words.length).val =
          some (9, some (unmHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl
          (by unfold matchStates; omega) (unmHashFin words.length).2]
        unfold matchCell matchCellLow; simp only [unmHashFin_val]
        have hne : words.length + 3 ≠ 1 ∧ words.length + 3 ≠ 2 := by omega
        simp [hne]
      have hst7 := mMatch_step_w (words := words) (checkSecond := false)
        (q := ⟨7, by unfold matchStates; omega⟩) (q' := ⟨9, by unfold matchStates; omega⟩)
        (x := unmHashFin words.length) (y := unmHashFin words.length)
        (t := v.map (unmBitFin words.length) ++ [mkHashFin words.length] ++
          kp.map (mkIdxFin words.length) ++ [unmHashFin words.length] ++
          up.map (mkBitFin words.length)) hlk7A
      simp only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
      rw [reachesAccept_step (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst7)]
      exact iff_of_true (reachesAccept_of_mem (by
        change (⟨9, by rw [mMatch_numStates]; unfold matchStates; omega⟩ :
            Fin (mMatch words false).numStates) ∈
          ((mMatch words false).toFr1TASS (mMatch_wf words false)).accept
        rw [FinFr1TASS.toFr1TASS_mem_accept]; simp [mMatch])) rfl
    | cons b u'' =>
      have hlk7b : (mMatch words false).lookup 7 (unmBitFin words.length b).val = none := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl
          (by unfold matchStates; omega) (unmBitFin words.length b).2]
        unfold matchCell matchCellLow; simp only [unmBitFin_val]; cases b <;> simp
      have hst7 := mMatch_step_n (words := words) (checkSecond := false)
        (q := ⟨7, by unfold matchStates; omega⟩) (x := unmBitFin words.length b)
        (t := u''.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          v.map (unmBitFin words.length) ++ [mkHashFin words.length] ++
          kp.map (mkIdxFin words.length) ++ [unmHashFin words.length] ++
          up.map (mkBitFin words.length)) hlk7b
      simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
      exact iff_of_false
        (not_reachesAccept_stuck (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst7))
        (List.cons_ne_nil _ _)
  | cons k ks'' ih =>
    have h1 : kp.map (mkIdxFin words.length) ++ (k :: ks'').map (unmIdxFin words.length) ++
        [unmHashFin words.length] ++ up.map (mkBitFin words.length) ++
        u'.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
        v.map (unmBitFin words.length) ++ [mkHashFin words.length] =
        kp.map (mkIdxFin words.length) ++ (unmIdxFin words.length k ::
          (ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
            up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
            [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
            [mkHashFin words.length])) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkIdx words false kp)]
    have hq10k_lt : 10 + k.val < matchStates words := by unfold matchStates; omega
    have hlk5k : (mMatch words false).lookup 5 (unmIdxFin words.length k).val =
        some (10 + k.val, some (mkIdxFin words.length k).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl
        (by unfold matchStates; omega) (unmIdxFin words.length k).2]
      unfold matchCell matchCellLow; simp only [unmIdxFin_val, mkIdxFin_val]
      have h1' : ¬ (3 ≤ words.length + 3 + 3 + k.val ∧
          words.length + 3 + 3 + k.val < words.length + 3) := by omega
      have h2' : words.length + 3 + 3 ≤ words.length + 3 + 3 + k.val ∧
          words.length + 3 + 3 + k.val < 2 * (words.length + 3) := by omega
      simp only [show 5 < 10 by omega, ↓reduceIte, show ¬ (5 < 5) by omega, h1', h2',
        and_self, Option.some.injEq, Prod.mk.injEq]
      constructor <;> omega
    have hst5k := mMatch_step_w (words := words) (checkSecond := false)
      (q := ⟨5, by unfold matchStates; omega⟩) (q' := ⟨10 + k.val, hq10k_lt⟩)
      (x := unmIdxFin words.length k) (y := mkIdxFin words.length k)
      (t := ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
        up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
        [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length)) hlk5k
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5k)]
    rw [reachesAccept_skip (mMatch_not_acc ⟨10 + k.val, hq10k_lt⟩ (by simp; omega))
      (mMatch_skip_unmIdx10 words false k ks'')]
    cases hwlen : words[k.val].length with
    | zero =>
      have hw_nil : words[k.val] = [] := List.eq_nil_of_length_eq_zero hwlen
      have hlk10A : (mMatch words false).lookup (10 + k.val) (unmHashFin words.length).val =
          some (8, some (unmHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl hq10k_lt
          (unmHashFin words.length).2]
        unfold matchCell matchCellWord; simp only [unmHashFin_val]
        have hn10 : ¬ (10 + k.val < 10) := by omega
        have hlt10n : 10 + k.val < 10 + words.length := by omega
        have hsub : 10 + k.val - 10 = k.val := by omega
        simp [hn10, hlt10n, hsub, k.2, hwlen]
      have hst10A := mMatch_step_w (words := words) (checkSecond := false)
        (q := ⟨10 + k.val, hq10k_lt⟩) (q' := ⟨8, by unfold matchStates; omega⟩)
        (x := unmHashFin words.length) (y := unmHashFin words.length)
        (t := up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
          [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
          [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
          [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length)) hlk10A
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [reachesAccept_step (mMatch_not_acc ⟨10 + k.val, hq10k_lt⟩ (by simp; omega))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst10A)]
      let toSkip := up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
        [unmHashFin words.length] ++ v.map (unmBitFin words.length)
      have hskip_all : ∀ x ∈ toSkip, x.val = 1 ∨ x.val = 2 ∨ x.val = words.length + 3 + 1 ∨
          x.val = words.length + 3 + 2 ∨ x.val = words.length + 3 := by
        intro x hx
        simp only [toSkip, List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with (((⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) | rfl) | ⟨b, _, rfl⟩)
        · simp only [mkBitFin_val]; cases b <;> simp
        · simp only [unmBitFin_val]; cases b <;> simp
        · simp only [unmHashFin_val]; simp
        · simp only [unmBitFin_val]; cases b <;> simp
      have hre8 : up.map (mkBitFin words.length) ++ (u'.map (unmBitFin words.length) ++
            unmHashFin words.length :: (v.map (unmBitFin words.length) ++
              mkHashFin words.length :: (kp.map (mkIdxFin words.length) ++
                mkIdxFin words.length k :: (ks''.map (unmIdxFin words.length) ++
                  [unmHashFin words.length])))) =
          toSkip ++ mkHashFin words.length :: (kp.map (mkIdxFin words.length) ++
            mkIdxFin words.length k :: (ks''.map (unmIdxFin words.length) ++
              [unmHashFin words.length])) := by
        simp [toSkip, List.append_assoc]
      rw [hre8, mMatch_returnToZero words false toSkip _ hskip_all]
      have hnext := ih (kp := kp ++ [k]) (up := up) (u' := u')
      rw [List.flatMap_cons, hw_nil, List.nil_append]
      have htape : kp.map (mkIdxFin words.length) ++ mkIdxFin words.length k ::
            (ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length]) ++ toSkip ++
            [mkHashFin words.length] =
          (kp ++ [k]).map (mkIdxFin words.length) ++ ks''.map (unmIdxFin words.length) ++
            [unmHashFin words.length] ++ up.map (mkBitFin words.length) ++
            u'.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
            v.map (unmBitFin words.length) ++ [mkHashFin words.length] := by
        simp [toSkip, List.append_assoc]
      simpa only [htape] using hnext
    | succ d =>
      have hqW0_lt : 10 + 2 * words.length + k.val * (maxWordLen words + 1) <
          matchStates words := by
        simpa only [Nat.add_zero] using wordState_lt words k (Nat.zero_lt_succ _)
      have hlk10A : (mMatch words false).lookup (10 + k.val) (unmHashFin words.length).val =
          some (10 + 2 * words.length + k.val * (maxWordLen words + 1),
            some (unmHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words false) rfl hq10k_lt
          (unmHashFin words.length).2]
        unfold matchCell matchCellWord; simp only [unmHashFin_val]
        have hn10 : ¬ (10 + k.val < 10) := by omega
        have hlt10n : 10 + k.val < 10 + words.length := by omega
        have hsub : 10 + k.val - 10 = k.val := by omega
        simp [hn10, hlt10n, hsub, k.2, hwlen]
      have hst10A := mMatch_step_w (words := words) (checkSecond := false)
        (q := ⟨10 + k.val, hq10k_lt⟩)
        (q' := ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1), hqW0_lt⟩)
        (x := unmHashFin words.length) (y := unmHashFin words.length)
        (t := up.map (mkBitFin words.length) ++ u'.map (unmBitFin words.length) ++
          [unmHashFin words.length] ++ v.map (unmBitFin words.length) ++
          [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
          [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length)) hlk10A
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [reachesAccept_step (mMatch_not_acc ⟨10 + k.val, hq10k_lt⟩ (by simp; omega))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst10A)]
      rw [reachesAccept_skip (mMatch_not_acc _ (by simp; omega))
        (mMatch_skip_mkBitW0 words false k up)]
      have hsepA : (unmHashFin words.length).val ≠ 1 ∧ (unmHashFin words.length).val ≠ 2 ∧
          (unmHashFin words.length).val ≠ words.length + 3 + 1 ∧
          (unmHashFin words.length).val ≠ words.length + 3 + 2 := by
        simp only [unmHashFin_val]; omega
      have hms := mMatch_matchSuffix words false k (unmHashFin words.length) hsepA
        (v.map (unmBitFin words.length) ++ [mkHashFin words.length]) d 0 (by omega) u'
        (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
          ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
          up.map (mkBitFin words.length))
      simp only [Nat.add_zero, List.drop_zero] at hms
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hreW : u'.map (unmBitFin words.length) ++ (unmHashFin words.length ::
            (v.map (unmBitFin words.length) ++ mkHashFin words.length ::
              (kp.map (mkIdxFin words.length) ++ mkIdxFin words.length k ::
                (ks''.map (unmIdxFin words.length) ++ unmHashFin words.length ::
                  up.map (mkBitFin words.length))))) =
          u'.map (unmBitFin words.length) ++ unmHashFin words.length ::
            (v.map (unmBitFin words.length) ++ [mkHashFin words.length]) ++
            (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
              ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
              up.map (mkBitFin words.length)) := by
        simp [List.append_assoc]
      rw [hreW, hms, List.flatMap_cons]
      have hret : ∀ u'' : List Bool,
          ReachesAccept (mMatchFr words false)
            ⟨⟨8, lt_matchStates_of_lt_ten words (by omega)⟩,
              u''.map (unmBitFin words.length) ++ unmHashFin words.length ::
                (v.map (unmBitFin words.length) ++ [mkHashFin words.length]) ++
                (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
                  ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
                  up.map (mkBitFin words.length)) ++ words[k.val].map (mkBitFin words.length)⟩ ↔
          u'' = ks''.flatMap (fun k => words[k.val]) := by
        intro u''
        let toSkip := u''.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          v.map (unmBitFin words.length)
        have hskip_all : ∀ x ∈ toSkip, x.val = 1 ∨ x.val = 2 ∨ x.val = words.length + 3 + 1 ∨
            x.val = words.length + 3 + 2 ∨ x.val = words.length + 3 := by
          intro x hx
          simp only [toSkip, List.mem_append, List.mem_map, List.mem_singleton] at hx
          rcases hx with ((⟨b, _, rfl⟩ | rfl) | ⟨b, _, rfl⟩)
          · simp only [unmBitFin_val]; cases b <;> simp
          · simp only [unmHashFin_val]; simp
          · simp only [unmBitFin_val]; cases b <;> simp
        have hre8 : u''.map (unmBitFin words.length) ++ unmHashFin words.length ::
              (v.map (unmBitFin words.length) ++ [mkHashFin words.length]) ++
              (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
                ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
                up.map (mkBitFin words.length)) ++ words[k.val].map (mkBitFin words.length) =
            toSkip ++ mkHashFin words.length :: (kp.map (mkIdxFin words.length) ++
              [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length) ++
              [unmHashFin words.length] ++ up.map (mkBitFin words.length) ++
              words[k.val].map (mkBitFin words.length)) := by
          simp [toSkip, List.append_assoc]
        rw [hre8, mMatch_returnToZero words false toSkip _ hskip_all]
        have hnext := ih (kp := kp ++ [k]) (up := up ++ words[k.val]) (u' := u'')
        have htape : kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
              ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
              up.map (mkBitFin words.length) ++ words[k.val].map (mkBitFin words.length) ++
              toSkip ++ [mkHashFin words.length] =
            (kp ++ [k]).map (mkIdxFin words.length) ++ ks''.map (unmIdxFin words.length) ++
              [unmHashFin words.length] ++ (up ++ words[k.val]).map (mkBitFin words.length) ++
              u''.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
              v.map (unmBitFin words.length) ++ [mkHashFin words.length] := by
          simp [toSkip, List.append_assoc]
        simpa only [htape] using hnext
      constructor
      · rintro ⟨u'', hu'', hr⟩; rw [hu'', (hret u'').mp hr]
      · intro hu'; exact ⟨ks''.flatMap (fun k => words[k.val]), hu', (hret _).mpr rfl⟩

private theorem mMatch_loop_true (words : List (List Bool))
    (kp ks' : List (Fin words.length)) (u vp v' : List Bool) :
    ReachesAccept (mMatchFr words true)
      ⟨⟨5, by unfold matchStates; omega⟩,
        kp.map (mkIdxFin words.length) ++ ks'.map (unmIdxFin words.length) ++
          [unmHashFin words.length] ++ u.map (unmBitFin words.length) ++
          [unmHashFin words.length] ++ vp.map (mkBitFin words.length) ++
          v'.map (unmBitFin words.length) ++ [mkHashFin words.length]⟩ ↔
      v' = ks'.flatMap (fun k => words[k.val]) := by
  have hskip6 : ∀ (ls : List Bool), ∀ x ∈ ls.map (unmBitFin words.length),
      (mMatchFr words true).delta ⟨6, by unfold matchStates; omega⟩ x =
        some (⟨6, by unfold matchStates; omega⟩, some x) := by
    intro ls x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    have hlk : (mMatch words true).lookup 6 (unmBitFin words.length b).val =
        some (6, some (unmBitFin words.length b).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
        (by unfold matchStates; omega) (unmBitFin words.length b).2]
      simp only [unmBitFin_val]; cases b <;> simp [matchCell, matchCellLow]
    exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words true) hlk
  induction ks' generalizing kp vp v' with
  | nil =>
    have h1 : kp.map (mkIdxFin words.length) ++
        ([] : List (Fin words.length)).map (unmIdxFin words.length) ++
        [unmHashFin words.length] ++ u.map (unmBitFin words.length) ++
        [unmHashFin words.length] ++ vp.map (mkBitFin words.length) ++
        v'.map (unmBitFin words.length) ++ [mkHashFin words.length] =
        kp.map (mkIdxFin words.length) ++ ([unmHashFin words.length] ++
          u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
          [mkHashFin words.length]) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkIdx words true kp)]
    have hlk5A : (mMatch words true).lookup 5 (unmHashFin words.length).val =
        some (6, some (unmHashFin words.length).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
        (by unfold matchStates; omega) (unmHashFin words.length).2]
      unfold matchCell matchCellLow; simp only [unmHashFin_val]; simp
    have hst5 := mMatch_step_w (words := words) (checkSecond := true)
      (q := ⟨5, by unfold matchStates; omega⟩) (q' := ⟨6, by unfold matchStates; omega⟩)
      (x := unmHashFin words.length) (y := unmHashFin words.length)
      (t := u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
        vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length)) hlk5A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5)]
    rw [reachesAccept_skip (mMatch_not_acc ⟨6, by unfold matchStates; omega⟩ (by simp)) (hskip6 u)]
    have hlk6A : (mMatch words true).lookup 6 (unmHashFin words.length).val =
        some (7, some (unmHashFin words.length).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
        (by unfold matchStates; omega) (unmHashFin words.length).2]
      unfold matchCell matchCellLow; simp only [unmHashFin_val]; simp
    have hst6 := mMatch_step_w (words := words) (checkSecond := true)
      (q := ⟨6, by unfold matchStates; omega⟩) (q' := ⟨7, by unfold matchStates; omega⟩)
      (x := unmHashFin words.length) (y := unmHashFin words.length)
      (t := vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
        [unmHashFin words.length] ++ u.map (unmBitFin words.length)) hlk6A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨6, by unfold matchStates; omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst6)]
    rw [reachesAccept_skip (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkBit7 words true vp)]
    cases v' with
    | nil =>
      have hlk70 : (mMatch words true).lookup 7 (mkHashFin words.length).val =
          some (9, some (mkHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
          (by unfold matchStates; omega) (mkHashFin words.length).2]
        unfold matchCell matchCellLow; simp only [mkHashFin_val]; simp
      have hst7 := mMatch_step_w (words := words) (checkSecond := true)
        (q := ⟨7, by unfold matchStates; omega⟩) (q' := ⟨9, by unfold matchStates; omega⟩)
        (x := mkHashFin words.length) (y := mkHashFin words.length)
        (t := kp.map (mkIdxFin words.length) ++ [unmHashFin words.length] ++
          u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          vp.map (mkBitFin words.length)) hlk70
      simp only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
      rw [reachesAccept_step (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst7)]
      exact iff_of_true (reachesAccept_of_mem (by
        change (⟨9, by rw [mMatch_numStates]; unfold matchStates; omega⟩ :
            Fin (mMatch words true).numStates) ∈
          ((mMatch words true).toFr1TASS (mMatch_wf words true)).accept
        rw [FinFr1TASS.toFr1TASS_mem_accept]; simp [mMatch])) rfl
    | cons b v'' =>
      have hlk7b : (mMatch words true).lookup 7 (unmBitFin words.length b).val = none := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
          (by unfold matchStates; omega) (unmBitFin words.length b).2]
        unfold matchCell matchCellLow; simp only [unmBitFin_val]; cases b <;> simp
      have hst7 := mMatch_step_n (words := words) (checkSecond := true)
        (q := ⟨7, by unfold matchStates; omega⟩) (x := unmBitFin words.length b)
        (t := v''.map (unmBitFin words.length) ++ [mkHashFin words.length] ++
          kp.map (mkIdxFin words.length) ++ [unmHashFin words.length] ++
          u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          vp.map (mkBitFin words.length)) hlk7b
      simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
      exact iff_of_false
        (not_reachesAccept_stuck (mMatch_not_acc ⟨7, by unfold matchStates; omega⟩ (by simp))
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst7))
        (List.cons_ne_nil _ _)
  | cons k ks'' ih =>
    have h1 : kp.map (mkIdxFin words.length) ++ (k :: ks'').map (unmIdxFin words.length) ++
        [unmHashFin words.length] ++ u.map (unmBitFin words.length) ++
        [unmHashFin words.length] ++ vp.map (mkBitFin words.length) ++
        v'.map (unmBitFin words.length) ++ [mkHashFin words.length] =
        kp.map (mkIdxFin words.length) ++ (unmIdxFin words.length k ::
          (ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
            u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
            vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
            [mkHashFin words.length])) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (mMatch_skip_mkIdx words true kp)]
    have hq10k_lt : 10 + k.val < matchStates words := by unfold matchStates; omega
    have hq10nk_lt : 10 + words.length + k.val < matchStates words := by unfold matchStates; omega
    have hlk5k : (mMatch words true).lookup 5 (unmIdxFin words.length k).val =
        some (10 + k.val, some (mkIdxFin words.length k).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl
        (by unfold matchStates; omega) (unmIdxFin words.length k).2]
      unfold matchCell matchCellLow; simp only [unmIdxFin_val, mkIdxFin_val]
      have h1' : ¬ (3 ≤ words.length + 3 + 3 + k.val ∧
          words.length + 3 + 3 + k.val < words.length + 3) := by omega
      have h2' : words.length + 3 + 3 ≤ words.length + 3 + 3 + k.val ∧
          words.length + 3 + 3 + k.val < 2 * (words.length + 3) := by omega
      simp only [show 5 < 10 by omega, ↓reduceIte, show ¬ (5 < 5) by omega, h1', h2',
        and_self, Option.some.injEq, Prod.mk.injEq]
      constructor <;> omega
    have hst5k := mMatch_step_w (words := words) (checkSecond := true)
      (q := ⟨5, by unfold matchStates; omega⟩) (q' := ⟨10 + k.val, hq10k_lt⟩)
      (x := unmIdxFin words.length k) (y := mkIdxFin words.length k)
      (t := ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
        u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
        vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length)) hlk5k
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨5, by unfold matchStates; omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5k)]
    rw [reachesAccept_skip (mMatch_not_acc ⟨10 + k.val, hq10k_lt⟩ (by simp; omega))
      (mMatch_skip_unmIdx10 words true k ks'')]
    have hlk10A : (mMatch words true).lookup (10 + k.val) (unmHashFin words.length).val =
        some (10 + words.length + k.val, some (unmHashFin words.length).val) := by
      rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl hq10k_lt
        (unmHashFin words.length).2]
      unfold matchCell matchCellWord; simp only [unmHashFin_val]
      have hn10 : ¬ (10 + k.val < 10) := by omega
      have hlt10n : 10 + k.val < 10 + words.length := by omega
      have hsub : 10 + k.val - 10 = k.val := by omega
      simp [hn10, hlt10n, hsub]
    have hst10A := mMatch_step_w (words := words) (checkSecond := true)
      (q := ⟨10 + k.val, hq10k_lt⟩) (q' := ⟨10 + words.length + k.val, hq10nk_lt⟩)
      (x := unmHashFin words.length) (y := unmHashFin words.length)
      (t := u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
        vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
        [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
        [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length)) hlk10A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (mMatch_not_acc ⟨10 + k.val, hq10k_lt⟩ (by simp; omega))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst10A)]
    have hskip10nk : ∀ x ∈ u.map (unmBitFin words.length),
        (mMatchFr words true).delta ⟨10 + words.length + k.val, hq10nk_lt⟩ x =
          some (⟨10 + words.length + k.val, hq10nk_lt⟩, some x) := by
      intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      have hlk : (mMatch words true).lookup (10 + words.length + k.val)
          (unmBitFin words.length b).val =
          some (10 + words.length + k.val, some (unmBitFin words.length b).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl hq10nk_lt
          (unmBitFin words.length b).2]
        unfold matchCell matchCellWord; simp only [unmBitFin_val]
        have hn10 : ¬ (10 + words.length + k.val < 10) := by omega
        have hn10n : ¬ (10 + words.length + k.val < 10 + words.length) := by omega
        have hlt102n : 10 + words.length + k.val < 10 + 2 * words.length := by omega
        cases b <;> simp [hn10, hn10n, hlt102n]
      exact FinFr1TASS.toFr1TASS_delta_write (mMatch_wf words true) hlk
    rw [reachesAccept_skip (mMatch_not_acc ⟨10 + words.length + k.val, hq10nk_lt⟩ (by simp; omega))
      hskip10nk]
    cases hwlen : words[k.val].length with
    | zero =>
      have hw_nil : words[k.val] = [] := List.eq_nil_of_length_eq_zero hwlen
      have hlk10nA : (mMatch words true).lookup (10 + words.length + k.val)
          (unmHashFin words.length).val = some (8, some (unmHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl hq10nk_lt
          (unmHashFin words.length).2]
        unfold matchCell matchCellWord; simp only [unmHashFin_val]
        have hn10 : ¬ (10 + words.length + k.val < 10) := by omega
        have hn10n : ¬ (10 + words.length + k.val < 10 + words.length) := by omega
        have hlt102n : 10 + words.length + k.val < 10 + 2 * words.length := by omega
        have hsub : 10 + words.length + k.val - (10 + words.length) = k.val := by omega
        simp [hn10, hn10n, hlt102n, hsub, k.2, hwlen]
      have hst10nA := mMatch_step_w (words := words) (checkSecond := true)
        (q := ⟨10 + words.length + k.val, hq10nk_lt⟩) (q' := ⟨8, by unfold matchStates; omega⟩)
        (x := unmHashFin words.length) (y := unmHashFin words.length)
        (t := vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
          [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
          [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length) ++
          [unmHashFin words.length] ++ u.map (unmBitFin words.length)) hlk10nA
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [reachesAccept_step
        (mMatch_not_acc ⟨10 + words.length + k.val, hq10nk_lt⟩ (by simp; omega))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst10nA)]
      let toSkip := vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length)
      have hskip_all : ∀ x ∈ toSkip, x.val = 1 ∨ x.val = 2 ∨ x.val = words.length + 3 + 1 ∨
          x.val = words.length + 3 + 2 ∨ x.val = words.length + 3 := by
        intro x hx; simp only [toSkip, List.mem_append, List.mem_map] at hx
        rcases hx with (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩)
        · simp only [mkBitFin_val]; cases b <;> simp
        · simp only [unmBitFin_val]; cases b <;> simp
      have hre8 : vp.map (mkBitFin words.length) ++ (v'.map (unmBitFin words.length) ++
            mkHashFin words.length :: (kp.map (mkIdxFin words.length) ++
              mkIdxFin words.length k :: (ks''.map (unmIdxFin words.length) ++
                unmHashFin words.length :: (u.map (unmBitFin words.length) ++
                  [unmHashFin words.length])))) =
          toSkip ++ mkHashFin words.length :: (kp.map (mkIdxFin words.length) ++
            mkIdxFin words.length k :: (ks''.map (unmIdxFin words.length) ++
              unmHashFin words.length :: (u.map (unmBitFin words.length) ++
                [unmHashFin words.length]))) := by
        simp [toSkip, List.append_assoc]
      rw [hre8, mMatch_returnToZero words true toSkip _ hskip_all]
      have hnext := ih (kp := kp ++ [k]) (vp := vp) (v' := v')
      rw [List.flatMap_cons, hw_nil, List.nil_append]
      have htape : kp.map (mkIdxFin words.length) ++ mkIdxFin words.length k ::
            (ks''.map (unmIdxFin words.length) ++ unmHashFin words.length ::
              (u.map (unmBitFin words.length) ++ [unmHashFin words.length])) ++
            toSkip ++ [mkHashFin words.length] =
          (kp ++ [k]).map (mkIdxFin words.length) ++ ks''.map (unmIdxFin words.length) ++
            [unmHashFin words.length] ++ u.map (unmBitFin words.length) ++
            [unmHashFin words.length] ++ vp.map (mkBitFin words.length) ++
            v'.map (unmBitFin words.length) ++ [mkHashFin words.length] := by
        simp [toSkip, List.append_assoc]
      simpa only [htape] using hnext
    | succ d =>
      have hqW0_lt : 10 + 2 * words.length + k.val * (maxWordLen words + 1) <
          matchStates words := by
        simpa only [Nat.add_zero] using wordState_lt words k (Nat.zero_lt_succ _)
      have hlk10nA : (mMatch words true).lookup (10 + words.length + k.val)
          (unmHashFin words.length).val =
          some (10 + 2 * words.length + k.val * (maxWordLen words + 1),
            some (unmHashFin words.length).val) := by
        rw [FinFr1TASS.lookup_mkTable (M := mMatch words true) rfl hq10nk_lt
          (unmHashFin words.length).2]
        unfold matchCell matchCellWord; simp only [unmHashFin_val]
        have hn10 : ¬ (10 + words.length + k.val < 10) := by omega
        have hn10n : ¬ (10 + words.length + k.val < 10 + words.length) := by omega
        have hlt102n : 10 + words.length + k.val < 10 + 2 * words.length := by omega
        have hsub : 10 + words.length + k.val - (10 + words.length) = k.val := by omega
        simp [hn10, hn10n, hlt102n, hsub, k.2, hwlen]
      have hst10nA := mMatch_step_w (words := words) (checkSecond := true)
        (q := ⟨10 + words.length + k.val, hq10nk_lt⟩)
        (q' := ⟨10 + 2 * words.length + k.val * (maxWordLen words + 1), hqW0_lt⟩)
        (x := unmHashFin words.length) (y := unmHashFin words.length)
        (t := vp.map (mkBitFin words.length) ++ v'.map (unmBitFin words.length) ++
          [mkHashFin words.length] ++ kp.map (mkIdxFin words.length) ++
          [mkIdxFin words.length k] ++ ks''.map (unmIdxFin words.length) ++
          [unmHashFin words.length] ++ u.map (unmBitFin words.length)) hlk10nA
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [reachesAccept_step
        (mMatch_not_acc ⟨10 + words.length + k.val, hq10nk_lt⟩ (by simp; omega))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst10nA)]
      rw [reachesAccept_skip (mMatch_not_acc _ (by simp; omega))
        (mMatch_skip_mkBitW0 words true k vp)]
      have hsep0 : (mkHashFin words.length).val ≠ 1 ∧ (mkHashFin words.length).val ≠ 2 ∧
          (mkHashFin words.length).val ≠ words.length + 3 + 1 ∧
          (mkHashFin words.length).val ≠ words.length + 3 + 2 := by
        simp only [mkHashFin_val]; omega
      have hms := mMatch_matchSuffix words true k (mkHashFin words.length) hsep0 [] d 0 (by omega)
        v' (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
          ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
          u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
          vp.map (mkBitFin words.length))
      simp only [Nat.add_zero, List.drop_zero] at hms
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hreW : v'.map (unmBitFin words.length) ++ (mkHashFin words.length ::
            (kp.map (mkIdxFin words.length) ++ mkIdxFin words.length k ::
              (ks''.map (unmIdxFin words.length) ++ unmHashFin words.length ::
                (u.map (unmBitFin words.length) ++ unmHashFin words.length ::
                  vp.map (mkBitFin words.length))))) =
          v'.map (unmBitFin words.length) ++ mkHashFin words.length :: [] ++
            (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
              ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
              u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
              vp.map (mkBitFin words.length)) := by
        simp [List.append_assoc]
      rw [hreW, hms, List.flatMap_cons]
      have hret : ∀ v'' : List Bool,
          ReachesAccept (mMatchFr words true)
            ⟨⟨8, lt_matchStates_of_lt_ten words (by omega)⟩,
              v''.map (unmBitFin words.length) ++ mkHashFin words.length :: [] ++
                (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
                  ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
                  u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
                  vp.map (mkBitFin words.length)) ++
                words[k.val].map (mkBitFin words.length)⟩ ↔
          v'' = ks''.flatMap (fun k => words[k.val]) := by
        intro v''
        have hskip_all : ∀ x ∈ v''.map (unmBitFin words.length), x.val = 1 ∨ x.val = 2 ∨
            x.val = words.length + 3 + 1 ∨ x.val = words.length + 3 + 2 ∨
            x.val = words.length + 3 := by
          intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
          simp only [unmBitFin_val]; cases b <;> simp
        have hre8 : v''.map (unmBitFin words.length) ++ mkHashFin words.length :: [] ++
              (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
                ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
                u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
                vp.map (mkBitFin words.length)) ++ words[k.val].map (mkBitFin words.length) =
            v''.map (unmBitFin words.length) ++ mkHashFin words.length ::
              (kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
                ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
                u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
                vp.map (mkBitFin words.length) ++ words[k.val].map (mkBitFin words.length)) := by
          simp [List.append_assoc]
        rw [hre8, mMatch_returnToZero words true _ _ hskip_all]
        have hnext := ih (kp := kp ++ [k]) (vp := vp ++ words[k.val]) (v' := v'')
        have htape : kp.map (mkIdxFin words.length) ++ [mkIdxFin words.length k] ++
              ks''.map (unmIdxFin words.length) ++ [unmHashFin words.length] ++
              u.map (unmBitFin words.length) ++ [unmHashFin words.length] ++
              vp.map (mkBitFin words.length) ++ words[k.val].map (mkBitFin words.length) ++
              v''.map (unmBitFin words.length) ++ [mkHashFin words.length] =
            (kp ++ [k]).map (mkIdxFin words.length) ++ ks''.map (unmIdxFin words.length) ++
              [unmHashFin words.length] ++ u.map (unmBitFin words.length) ++
              [unmHashFin words.length] ++ (vp ++ words[k.val]).map (mkBitFin words.length) ++
              v''.map (unmBitFin words.length) ++ [mkHashFin words.length] := by
          simp [List.append_assoc]
        simpa only [htape] using hnext
      constructor
      · rintro ⟨v'', hv'', hr⟩; rw [hv'', (hret v'').mp hr]
      · intro hv'; exact ⟨ks''.flatMap (fun k => words[k.val]), hv', (hret _).mpr rfl⟩

theorem mMatch_lang (words : List (List Bool)) (checkSecond : Bool)
    (w : List (Fin (mMatch words checkSecond).numAlpha)) :
    w ∈ (mMatch words checkSecond).lang ↔
      ∃ (ks : List (Fin words.length)) (u v : List Bool), ks ≠ [] ∧
        w.map (Fin.cast (mMatch_numAlpha words checkSecond)) = pcpWord words.length ks u v ∧
        (if checkSecond then v else u) = ks.flatMap (fun k => words[k.val]) := by
  rw [hasPCPVal_lang_iff (mMatch_hasVal words checkSecond) w]
  constructor
  · rintro ⟨ks, u, v, hne, hw, hr⟩
    have hmap : (pcpPostValTape words.length ks u v).map
        (Fin.cast (mMatch_hasVal words checkSecond).numTape_eq.symm) =
        pcpPostValTape words.length ks u v := by
      change (pcpPostValTape words.length ks u v).map id = _; exact List.map_id _
    rw [hmap] at hr
    refine ⟨ks, u, v, hne, hw, ?_⟩
    cases checkSecond
    · change ReachesAccept (mMatchFr words false)
        ⟨⟨5, by unfold matchStates; omega⟩, pcpPostValTape words.length ks u v⟩ at hr
      exact (mMatch_loop_false words [] ks [] u v).mp
        (by simpa only [pcpPostValTape_eq, List.map_nil, List.nil_append, List.append_nil] using hr)
    · change ReachesAccept (mMatchFr words true)
        ⟨⟨5, by unfold matchStates; omega⟩, pcpPostValTape words.length ks u v⟩ at hr
      exact (mMatch_loop_true words [] ks u [] v).mp
        (by simpa only [pcpPostValTape_eq, List.map_nil, List.nil_append, List.append_nil] using hr)
  · rintro ⟨ks, u, v, hne, hw, hmatch⟩
    refine ⟨ks, u, v, hne, hw, ?_⟩
    have hmap : (pcpPostValTape words.length ks u v).map
        (Fin.cast (mMatch_hasVal words checkSecond).numTape_eq.symm) =
        pcpPostValTape words.length ks u v := by
      change (pcpPostValTape words.length ks u v).map id = _; exact List.map_id _
    rw [hmap]
    cases checkSecond
    · have hok := (mMatch_loop_false words [] ks [] u v).mpr hmatch
      change ReachesAccept (mMatchFr words false)
        ⟨⟨5, by unfold matchStates; omega⟩, pcpPostValTape words.length ks u v⟩
      simpa only [pcpPostValTape_eq, List.map_nil, List.nil_append, List.append_nil] using hok
    · have hok := (mMatch_loop_true words [] ks u [] v).mpr hmatch
      change ReachesAccept (mMatchFr words true)
        ⟨⟨5, by unfold matchStates; omega⟩, pcpPostValTape words.length ks u v⟩
      simpa only [pcpPostValTape_eq, List.map_nil, List.nil_append, List.append_nil] using hok

end Papers.arxiv_2309_02753
