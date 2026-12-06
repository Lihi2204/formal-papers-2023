module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_18965.AutomataNormalForms

/-!
# Example 3.1 and Lemma 3.4 (Homomorphism Closure of `1#`)

This module completes Section 3 of `arXiv:2310.18965v1`:

* **Example 3.1 (`example_3_1_counting_mem`, `example_3_1_gap_mem`)**: concrete counting and gap
  function families over `D_n = { r₁ # r₂ | r₁, r₂ ∈ A_n }` lying in `1#` and `1Gap`.
* **Lemma 3.4 (`lemma_3_4_homomorphism`)**: closure of `1#` under homomorphisms and under inverses
  of non-erasing prefix-free homomorphisms.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Example 3.1: Concrete Counting and Gap Function Families on `A_n` -/

/-- Encode a list of positive integers `[i₁, …, i_k]` as `1^{i₁} 0 1^{i₂} 0 … 1^{i_k} 0` over
`Fin 3` (`0 = 0`, `1 = 1`, `2 = #`), following Section 2.1 (`A_n`). -/
def encodeEntryList (l : List ℕ) : List (Fin 3) :=
  l.flatMap fun i ↦ List.replicate i (1 : Fin 3) ++ [0]

/-- Predicate expressing that `l` encodes an element of `A_n` (`k ≥ 1`, all `i_e ∈ [1, n]`). -/
def entryListInAn (n : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ ∀ i ∈ l, 1 ≤ i ∧ i ≤ n

lemma encodeEntryList_injective {l₁ l₂ : List ℕ}
    (h₁ : ∀ i ∈ l₁, 1 ≤ i) (h₂ : ∀ i ∈ l₂, 1 ≤ i)
    (heq : encodeEntryList l₁ = encodeEntryList l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons j js =>
      simp only [encodeEntryList, List.flatMap_nil, List.flatMap_cons] at heq
      have h0 := List.append_eq_nil_iff.mp heq.symm
      have h1 := List.append_eq_nil_iff.mp h0.1
      exact absurd h1.2 (List.cons_ne_nil _ _)
  | cons i is ih =>
    cases l₂ with
    | nil =>
      simp only [encodeEntryList, List.flatMap_nil, List.flatMap_cons] at heq
      have h0 := List.append_eq_nil_iff.mp heq
      have h1 := List.append_eq_nil_iff.mp h0.1
      exact absurd h1.2 (List.cons_ne_nil _ _)
    | cons j js =>
      simp only [encodeEntryList, List.flatMap_cons, List.append_assoc,
        List.singleton_append] at heq
      have hij : i = j := by
        have heq' : List.replicate i (1 : Fin 3) ++ (0 :: encodeEntryList is) =
            List.replicate j (1 : Fin 3) ++ (0 :: encodeEntryList js) := heq
        by_contra hne
        have hlt_or : i < j ∨ j < i := by omega
        rcases hlt_or with hlt | hgt
        · have hidx : (List.replicate i (1 : Fin 3) ++ (0 :: encodeEntryList is))[i]? =
              some (0 : Fin 3) := by
            simp
          have hidx2 : (List.replicate j (1 : Fin 3) ++ (0 :: encodeEntryList js))[i]? =
              some (1 : Fin 3) := by
            rw [List.getElem?_append_left (by simp [hlt])]
            simp [hlt]
          rw [heq'] at hidx
          rw [hidx] at hidx2
          exact absurd (Option.some.inj hidx2) (by decide)
        · have hidx : (List.replicate j (1 : Fin 3) ++ (0 :: encodeEntryList js))[j]? =
              some (0 : Fin 3) := by
            simp
          have hidx2 : (List.replicate i (1 : Fin 3) ++ (0 :: encodeEntryList is))[j]? =
              some (1 : Fin 3) := by
            rw [List.getElem?_append_left (by simp [hgt])]
            simp [hgt]
          rw [← heq'] at hidx
          rw [hidx] at hidx2
          exact absurd (Option.some.inj hidx2) (by decide)
      subst hij
      have hrest : encodeEntryList is = encodeEntryList js := by
        have h1 := List.append_cancel_left heq
        exact List.cons.inj h1 |>.2
      have htail := ih (fun x hx ↦ h₁ x (by simp [hx])) (fun x hx ↦ h₂ x (by simp [hx])) hrest
      rw [htail]

/-- Counting function family of **Example 3.1** (line 728): on `r₁ # r₂` with `r₁, r₂ ∈ A_n`,
returns `|{ e | (r₁)_(e) ∈ Set(r₂) }|`. -/
noncomputable def example31CountFamily : PartialIntFamily (Fin 3) := by
  classical
  exact fun n w ↦
    if h : ∃ l₁ l₂ : List ℕ, entryListInAn n l₁ ∧ entryListInAn n l₂ ∧
        w = encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂ then
      some (((h.choose.filter fun i ↦ i ∈ h.choose_spec.choose).length : ℕ) : ℤ)
    else none

/-- Gap function family of **Example 3.1** (line 728): on `r₁ # r₂` with `r₁, r₂ ∈ A_n`,
returns `|{ e | (r₁)_(e) ∈ Set(r₂) }| - |{ e | (r₁)_(e) ∉ Set(r₂) }|`. -/
noncomputable def example31GapFamily : PartialIntFamily (Fin 3) := by
  classical
  exact fun n w ↦
    if h : ∃ l₁ l₂ : List ℕ, entryListInAn n l₁ ∧ entryListInAn n l₂ ∧
        w = encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂ then
      some ((((h.choose.filter fun i ↦ i ∈ h.choose_spec.choose).length : ℕ) : ℤ) -
            (((h.choose.filter fun i ↦ i ∉ h.choose_spec.choose).length : ℕ) : ℤ))
    else none

private lemma mem_encodeEntryList_ne_two (l : List ℕ) : (2 : Fin 3) ∉ encodeEntryList l := by
  intro h
  simp only [encodeEntryList, List.mem_flatMap, List.mem_append, List.mem_replicate,
    List.mem_singleton] at h
  rcases h with ⟨_, _, ⟨_, h1⟩ | h0⟩
  · exact absurd h1 (by decide)
  · exact absurd h0 (by decide)

private lemma example31_unique_split {n : ℕ} {l₁ l₂ l₁' l₂' : List ℕ}
    (h1 : entryListInAn n l₁) (h2 : entryListInAn n l₂)
    (h1' : entryListInAn n l₁') (h2' : entryListInAn n l₂')
    (heq : encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂ =
           encodeEntryList l₁' ++ [2] ++ encodeEntryList l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  have hlen : (encodeEntryList l₁).length = (encodeEntryList l₁').length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (encodeEntryList l₁ ++ (2 :: encodeEntryList l₂))[(encodeEntryList l₁).length]? =
          some (2 : Fin 3) := by simp
      have hget' :
          (encodeEntryList l₁' ++ (2 :: encodeEntryList l₂'))[(encodeEntryList l₁).length]? =
          some ((encodeEntryList l₁')[(encodeEntryList l₁).length]'hlt) := by
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      simp only [List.append_assoc, List.singleton_append] at heq
      rw [heq, hget'] at hget
      have hmem : (2 : Fin 3) ∈ encodeEntryList l₁' := by
        rw [← Option.some.inj hget]
        exact List.getElem_mem hlt
      exact mem_encodeEntryList_ne_two l₁' hmem
    · have hget :
          (encodeEntryList l₁' ++ (2 :: encodeEntryList l₂'))[(encodeEntryList l₁').length]? =
          some (2 : Fin 3) := by simp
      have hget' :
          (encodeEntryList l₁ ++ (2 :: encodeEntryList l₂))[(encodeEntryList l₁').length]? =
          some ((encodeEntryList l₁)[(encodeEntryList l₁').length]'hgt) := by
        rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
      simp only [List.append_assoc, List.singleton_append] at heq
      rw [← heq, hget'] at hget
      have hmem : (2 : Fin 3) ∈ encodeEntryList l₁ := by
        rw [← Option.some.inj hget]
        exact List.getElem_mem hgt
      exact mem_encodeEntryList_ne_two l₁ hmem
  simp only [List.append_assoc, List.singleton_append] at heq
  have hp := List.append_inj heq hlen
  refine ⟨encodeEntryList_injective (fun i hi ↦ (h1.2 i hi).1) (fun i hi ↦ (h1'.2 i hi).1) hp.1,
    encodeEntryList_injective (fun i hi ↦ (h2.2 i hi).1) (fun i hi ↦ (h2'.2 i hi).1)
      (List.cons.inj hp.2).2⟩

private inductive Ex31State (n : ℕ) where
  | scanLeft
  | countLeft (c : Fin (n + 1))
  | waitHash (i : Fin (n + 1))
  | scanRight (i : Fin (n + 1)) (cur : Fin (n + 2)) (found : Bool)
  | acc
  | rej
  deriving DecidableEq

private def ex31StateEquiv (n : ℕ) :
    Ex31State n ≃
      (Unit ⊕ Fin (n + 1) ⊕ Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 2) × Bool) ⊕ Bool) where
  toFun := fun
    | .scanLeft => Sum.inl ()
    | .countLeft c => Sum.inr (Sum.inl c)
    | .waitHash i => Sum.inr (Sum.inr (Sum.inl i))
    | .scanRight i cur f => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, cur, f))))
    | .acc => Sum.inr (Sum.inr (Sum.inr (Sum.inr true)))
    | .rej => Sum.inr (Sum.inr (Sum.inr (Sum.inr false)))
  invFun := fun
    | Sum.inl () => .scanLeft
    | Sum.inr (Sum.inl c) => .countLeft c
    | Sum.inr (Sum.inr (Sum.inl i)) => .waitHash i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, cur, f)))) => .scanRight i cur f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr true))) => .acc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr false))) => .rej
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | ⟨_, _, _⟩ | (_ | _)) <;> rfl

private instance instFintypeEx31State (n : ℕ) : Fintype (Ex31State n) :=
  Fintype.ofEquiv _ (ex31StateEquiv n).symm

private noncomputable def ex31NFA (n : ℕ) : OneNFA (Fin 3) :=
  let deltaS : Ex31State n → Endmarked (Fin 3) → Finset (Ex31State n) := fun s a ↦
    match s with
    | .acc => ∅
    | .rej => ∅
    | .scanLeft =>
      match a with
      | .left => {.scanLeft}
      | .sym (1 : Fin 3) =>
        if h : 1 ≤ n then {.countLeft ⟨1, Nat.lt_succ_of_le h⟩} else ∅
      | .sym (0 : Fin 3) => {.scanLeft}
      | _ => ∅
    | .countLeft c =>
      match a with
      | .sym (1 : Fin 3) =>
        if h : c.val + 1 ≤ n then {.countLeft ⟨c.val + 1, Nat.lt_succ_of_le h⟩} else ∅
      | .sym (0 : Fin 3) => {.scanLeft, .waitHash c}
      | _ => ∅
    | .waitHash i =>
      match a with
      | .sym (0 : Fin 3) => {.waitHash i}
      | .sym (1 : Fin 3) => {.waitHash i}
      | .sym (2 : Fin 3) => {.scanRight i ⟨0, Nat.zero_lt_succ _⟩ false}
      | _ => ∅
    | .scanRight i cur found =>
      match a with
      | .sym (1 : Fin 3) =>
        {.scanRight i ⟨min (cur.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ found}
      | .sym (0 : Fin 3) =>
        {.scanRight i ⟨0, Nat.zero_lt_succ _⟩ (found || decide (cur.val = i.val))}
      | .right => {if found then .acc else .rej}
      | _ => ∅
  OneNFA.ofFintype Ex31State.scanLeft {Ex31State.acc} {Ex31State.rej} (by simp) deltaS

private lemma ex31NFA_sc (n : ℕ) : (ex31NFA n).sc = 2 * n ^ 2 + 8 * n + 9 := by
  rw [ex31NFA, OneNFA.sc_ofFintype, Fintype.card_congr (ex31StateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

private lemma ex31NFA_counts (n : ℕ) (l₁ l₂ : List ℕ)
    (h1 : ∀ i ∈ l₁, 1 ≤ i ∧ i ≤ n) (h2 : ∀ i ∈ l₂, 1 ≤ i ∧ i ≤ n) :
    (ex31NFA n).acceptCount (encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂) =
      (l₁.filter fun i ↦ decide (i ∈ l₂)).length ∧
    (ex31NFA n).rejectCount (encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂) =
      (l₁.filter fun i ↦ decide (i ∉ l₂)).length := by
  let deltaS : Ex31State n → Endmarked (Fin 3) → Finset (Ex31State n) := fun s a ↦
    match s with
    | .acc => ∅
    | .rej => ∅
    | .scanLeft =>
      match a with
      | .left => {.scanLeft}
      | .sym (1 : Fin 3) =>
        if h : 1 ≤ n then {.countLeft ⟨1, Nat.lt_succ_of_le h⟩} else ∅
      | .sym (0 : Fin 3) => {.scanLeft}
      | _ => ∅
    | .countLeft c =>
      match a with
      | .sym (1 : Fin 3) =>
        if h : c.val + 1 ≤ n then {.countLeft ⟨c.val + 1, Nat.lt_succ_of_le h⟩} else ∅
      | .sym (0 : Fin 3) => {.scanLeft, .waitHash c}
      | _ => ∅
    | .waitHash i =>
      match a with
      | .sym (0 : Fin 3) => {.waitHash i}
      | .sym (1 : Fin 3) => {.waitHash i}
      | .sym (2 : Fin 3) => {.scanRight i ⟨0, Nat.zero_lt_succ _⟩ false}
      | _ => ∅
    | .scanRight i cur found =>
      match a with
      | .sym (1 : Fin 3) =>
        {.scanRight i ⟨min (cur.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ found}
      | .sym (0 : Fin 3) =>
        {.scanRight i ⟨0, Nat.zero_lt_succ _⟩ (found || decide (cur.val = i.val))}
      | .right => {if found then .acc else .rej}
      | _ => ∅
  have hrep1 : ∀ (k : ℕ) (i : Fin (n + 1)) (cur : Fin (n + 2)) (f : Bool)
      (rest : List (Endmarked (Fin 3))) (target : Finset (Ex31State n)),
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS target (.scanRight i cur f)
        ((List.replicate k (1 : Fin 3)).map Endmarked.sym ++ rest) =
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS target
        (.scanRight i ⟨min (cur.val + k) (n +
          1), Nat.lt_succ_of_le (min_le_right _ _)⟩ f) rest := by
    intro k
    induction k with
    | zero =>
      intro i cur f rest target
      simp only [List.replicate_zero, List.map_nil, List.nil_append, add_zero,
        Nat.min_eq_left (Nat.le_of_lt_succ cur.isLt)]
    | succ k ih =>
      intro i cur f rest target
      simp only [List.replicate_succ, List.map_cons, List.cons_append]
      have hnh1 : (Ex31State.scanRight i cur f) ∉ ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : (Ex31State.scanRight i cur f) ∉ ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      simp only [deltaS, Finset.sum_singleton, ih]
      congr 2
      apply Fin.ext
      simp only
      omega
  have hright : ∀ (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ≤ n) (i : Fin (n + 1)) (f : Bool)
      (b : Bool),
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS
        {if b then Ex31State.acc else Ex31State.rej}
        (.scanRight i ⟨0, Nat.zero_lt_succ _⟩ f)
        ((encodeEntryList l).map Endmarked.sym ++ [.right]) =
      if (f || decide (i.val ∈ l)) = b then 1 else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ i f b
      simp only [encodeEntryList, List.flatMap_nil, List.map_nil, List.nil_append]
      have hnh1 : (Ex31State.scanRight i ⟨0, Nat.zero_lt_succ _⟩ f) ∉
          ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : (Ex31State.scanRight i ⟨0, Nat.zero_lt_succ _⟩ f) ∉
          ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS (.scanRight i ⟨0, Nat.zero_lt_succ _⟩ f) .right =
          {if f then .acc else .rej} := rfl
      rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
      cases f <;> cases b <;> simp
    | cons j js ih =>
      intro hl i f b
      have hj := hl j (by simp)
      have hjs : ∀ x ∈ js, 1 ≤ x ∧ x ≤ n := fun x hx ↦ hl x (by simp [hx])
      rw [show encodeEntryList (j :: js) = List.replicate j (1 : Fin 3) ++ [0] ++ encodeEntryList js
        from by simp [encodeEntryList, List.append_assoc]]
      simp only [List.map_append, List.append_assoc, List.map_cons,
        List.nil_append, List.cons_append]
      rw [hrep1 j i ⟨0, Nat.zero_lt_succ _⟩ f]
      have hnh1 : (Ex31State.scanRight i
          ⟨min (0 + j) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ f) ∉
          ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : (Ex31State.scanRight i
          ⟨min (0 + j) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ f) ∉
          ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS (Ex31State.scanRight i
          ⟨min (0 + j) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ f) (.sym 0) =
          {Ex31State.scanRight i ⟨0, Nat.zero_lt_succ _⟩
            (f || decide (min (0 + j) (n + 1) = i.val))} := rfl
      rw [hds, Finset.sum_singleton]
      simp only [zero_add, Nat.min_eq_left (show j ≤ n + 1 by omega)]
      rw [ih hjs i (f || decide (j = i.val)) b]
      have hmem : decide (i.val ∈ j :: js) = (decide (j = i.val) || decide (i.val ∈ js)) := by
        simp [List.mem_cons, eq_comm]
      rw [hmem, Bool.or_assoc]
  have hwait : ∀ (u : List (Fin 3)) (hu : (2 : Fin 3) ∉ u) (i : Fin (n + 1)) (b : Bool),
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS
        {if b then Ex31State.acc else Ex31State.rej}
        (.waitHash i)
        (u.map Endmarked.sym ++
          (Endmarked.sym 2 :: ((encodeEntryList l₂).map Endmarked.sym ++ [.right]))) =
      if decide (i.val ∈ l₂) = b then 1 else 0 := by
    intro u
    induction u with
    | nil =>
      intro _ i b
      simp only [List.map_nil, List.nil_append]
      have hnh1 : (Ex31State.waitHash i) ∉ ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : (Ex31State.waitHash i) ∉ ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS (.waitHash i) (.sym 2) = {.scanRight i ⟨0, Nat.zero_lt_succ _⟩ false} :=
        rfl
      rw [hds, Finset.sum_singleton]
      exact hright l₂ h2 i false b
    | cons c cs ih =>
      intro hu i b
      have hc2 : c ≠ 2 := fun h ↦ hu (by simp [h])
      have hcs : (2 : Fin 3) ∉ cs := fun h ↦ hu (by simp [h])
      simp only [List.map_cons, List.cons_append]
      have hnh1 : (Ex31State.waitHash i) ∉ ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : (Ex31State.waitHash i) ∉ ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      rcases c with ⟨cv, hcv⟩
      match cv, hcv with
      | 0, hcv' =>
        have h0 : (⟨0, hcv'⟩ : Fin 3) = 0 := rfl
        rw [h0]
        have hds : deltaS (.waitHash i) (.sym 0) = {.waitHash i} := rfl
        rw [hds, Finset.sum_singleton]; exact ih hcs i b
      | 1, hcv' =>
        have h1 : (⟨1, hcv'⟩ : Fin 3) = 1 := rfl
        rw [h1]
        have hds : deltaS (.waitHash i) (.sym 1) = {.waitHash i} := rfl
        rw [hds, Finset.sum_singleton]; exact ih hcs i b
      | 2, _ => exact absurd rfl hc2
  have hcount : ∀ (k : ℕ) (hk : 1 ≤ k) (c : Fin (n + 1)) (hck : c.val + k ≤ n)
      (rest : List (Endmarked (Fin 3))) (target : Finset (Ex31State n)),
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS target (.countLeft c)
        ((List.replicate k (1 : Fin 3)).map Endmarked.sym ++ rest) =
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS target
        (.countLeft ⟨c.val + k, Nat.lt_succ_of_le hck⟩) rest := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ c hck rest target
      cases k with
      | zero =>
        simp only [List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append]
        have hnh1 : (Ex31State.countLeft c) ∉ ({Ex31State.acc} : Finset _) := by simp
        have hnh2 : (Ex31State.countLeft c) ∉ ({Ex31State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
        have hds : deltaS (.countLeft c) (.sym 1) =
            if h : c.val + 1 ≤ n then {.countLeft ⟨c.val + 1, Nat.lt_succ_of_le h⟩} else ∅ := rfl
        rw [hds]
        simp only [hck, ↓reduceDIte, Finset.sum_singleton]
      | succ m =>
        rw [List.replicate_succ (n := m + 1), List.map_cons, List.cons_append]
        have hnh1 : (Ex31State.countLeft c) ∉ ({Ex31State.acc} : Finset _) := by simp
        have hnh2 : (Ex31State.countLeft c) ∉ ({Ex31State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
        have h1 : c.val + 1 ≤ n := by omega
        have hds : deltaS (.countLeft c) (.sym 1) =
            if h : c.val + 1 ≤ n then {.countLeft ⟨c.val + 1, Nat.lt_succ_of_le h⟩} else ∅ := rfl
        rw [hds]
        simp only [h1, ↓reduceDIte, Finset.sum_singleton]
        rw [ih (by omega) ⟨c.val + 1, Nat.lt_succ_of_le h1⟩ (by dsimp only; omega)]
        congr 2; apply Fin.ext; dsimp only; omega
  have hleft : ∀ (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ≤ n) (b : Bool),
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS
        {if b then Ex31State.acc else Ex31State.rej}
        Ex31State.scanLeft
        ((encodeEntryList l).map Endmarked.sym ++
          (Endmarked.sym 2 :: ((encodeEntryList l₂).map Endmarked.sym ++ [.right]))) =
      (l.filter fun i ↦ decide (i ∈ l₂) == b).length := by
    intro l
    induction l with
    | nil =>
      intro _ b
      simp only [encodeEntryList, List.flatMap_nil, List.map_nil, List.nil_append,
        List.filter_nil, List.length_nil]
      have hnh1 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS .scanLeft (.sym 2) = ∅ := rfl
      rw [hds, Finset.sum_empty]
    | cons j js ih =>
      intro hl b
      have hj := hl j (by simp)
      have hjs : ∀ x ∈ js, 1 ≤ x ∧ x ≤ n := fun x hx ↦ hl x (by simp [hx])
      have hn1 : 1 ≤ n := by omega
      have hrep : List.replicate j (1 : Fin 3) = (1 : Fin 3) :: List.replicate (j - 1) 1 := by
        cases j with
        | zero => omega
        | succ m => rfl
      rw [show encodeEntryList (j :: js) = List.replicate j (1 : Fin 3) ++ [0] ++ encodeEntryList js
        from by simp [encodeEntryList, List.append_assoc]]
      simp only [List.map_append, List.append_assoc, List.map_cons,
        List.nil_append, List.cons_append]
      rw [hrep, List.map_cons, List.cons_append]
      have hnh1 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.acc} : Finset _) := by simp
      have hnh2 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS .scanLeft (.sym 1) =
          if h : 1 ≤ n then {.countLeft ⟨1, Nat.lt_succ_of_le h⟩} else ∅ := rfl
      rw [hds]
      simp only [hn1, ↓reduceDIte, Finset.sum_singleton]
      have hstep_c :
          nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS
            {if b then Ex31State.acc else Ex31State.rej}
            (.countLeft ⟨1, Nat.lt_succ_of_le hn1⟩)
            ((List.replicate (j - 1) (1 : Fin 3)).map Endmarked.sym ++
              (Endmarked.sym 0 :: ((encodeEntryList js).map Endmarked.sym ++
                (Endmarked.sym 2 :: ((encodeEntryList l₂).map Endmarked.sym ++ [.right]))))) =
          nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS
            {if b then Ex31State.acc else Ex31State.rej}
            (.countLeft ⟨j, Nat.lt_succ_of_le hj.2⟩)
            (Endmarked.sym 0 :: ((encodeEntryList js).map Endmarked.sym ++
              (Endmarked.sym 2 :: ((encodeEntryList l₂).map Endmarked.sym ++ [.right])))) := by
        by_cases hj1 : j = 1
        · subst hj1; simp
        · rw [hcount (j - 1) (by omega) ⟨1, Nat.lt_succ_of_le hn1⟩ (by dsimp only; omega)]
          congr 2; apply Fin.ext; dsimp only; omega
      rw [hstep_c]
      have hnhc1 : (Ex31State.countLeft ⟨j, Nat.lt_succ_of_le hj.2⟩) ∉
          ({Ex31State.acc} : Finset _) := by simp
      have hnhc2 : (Ex31State.countLeft ⟨j, Nat.lt_succ_of_le hj.2⟩) ∉
          ({Ex31State.rej} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnhc1 hnhc2]
      have hds0 : deltaS (.countLeft ⟨j, Nat.lt_succ_of_le hj.2⟩) (.sym 0) =
          {.scanLeft, .waitHash ⟨j, Nat.lt_succ_of_le hj.2⟩} := rfl
      rw [hds0]
      have hne_sw : (Ex31State.scanLeft : Ex31State n) ≠
          .waitHash ⟨j, Nat.lt_succ_of_le hj.2⟩ := by intro h; cases h
      rw [Finset.sum_pair hne_sw, ih hjs b,
        hwait (encodeEntryList js) (mem_encodeEntryList_ne_two js) ⟨j, Nat.lt_succ_of_le hj.2⟩ b]
      simp only [List.filter_cons]
      by_cases hjb : j ∈ l₂ <;> cases b <;> simp [hjb]
  have hend : endmarked (encodeEntryList l₁ ++ [2] ++ encodeEntryList l₂) =
      Endmarked.left :: ((encodeEntryList l₁).map Endmarked.sym ++
        (Endmarked.sym 2 :: ((encodeEntryList l₂).map Endmarked.sym ++ [.right]))) := by
    simp [endmarked_eq_cons, List.map_append, List.append_assoc]
  constructor
  · rw [ex31NFA, OneNFA.acceptCount_ofFintype, hend]
    have hnh1 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.acc} : Finset _) := by simp
    have hnh2 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.rej} : Finset _) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
    change ∑ q' ∈ deltaS .scanLeft .left,
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS {Ex31State.acc} q' _ = _
    have hds : deltaS .scanLeft .left = {.scanLeft} := rfl
    rw [hds, Finset.sum_singleton]
    simpa using hleft l₁ h1 true
  · rw [ex31NFA, OneNFA.rejectCount_ofFintype, hend]
    have hnh1 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.acc} : Finset _) := by simp
    have hnh2 : Ex31State.scanLeft (n := n) ∉ ({Ex31State.rej} : Finset _) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
    change ∑ q' ∈ deltaS .scanLeft .left,
      nfaCountFrom {Ex31State.acc} {Ex31State.rej} deltaS {Ex31State.rej} q' _ = _
    have hds : deltaS .scanLeft .left = {.scanLeft} := rfl
    rw [hds, Finset.sum_singleton]
    have h := hleft l₁ h1 false
    simpa [Bool.not_eq_true'] using h

/-- **Example 3.1 (counting function, line 728)**: `example31CountFamily ∈ 1#`. -/
theorem example_3_1_counting_mem : example31CountFamily ∈ OneSharp (Fin 3) := by
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 9,
    ex31NFA, ?_, ?_⟩
  · intro n
    rw [ex31NFA_sc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, le_refl]
  · intro n w v hv
    simp only [example31CountFamily] at hv
    split_ifs at hv with h
    · have hv' := (Option.some.inj hv).symm
      rw [hv']
      rcases h.choose_spec.choose_spec with ⟨h1, h2, hw⟩
      have hcnt := (ex31NFA_counts n h.choose h.choose_spec.choose h1.2 h2.2).1
      rw [← hw] at hcnt
      rw [hcnt]

/-- **Example 3.1 (gap function, line 728)**: `example31GapFamily ∈ 1Gap`. -/
theorem example_3_1_gap_mem : example31GapFamily ∈ OneGap (Fin 3) := by
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 9,
    ex31NFA, ?_, ?_⟩
  · intro n
    rw [ex31NFA_sc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, le_refl]
  · intro n w v hv
    simp only [example31GapFamily] at hv
    split_ifs at hv with h
    · have hv' := (Option.some.inj hv).symm
      rw [hv']
      rcases h.choose_spec.choose_spec with ⟨h1, h2, hw⟩
      have hcnt := ex31NFA_counts n h.choose h.choose_spec.choose h1.2 h2.2
      rw [← hw] at hcnt
      simp only [OneNFA.gap_eq_sub, hcnt.1, hcnt.2]

/-! ### 2. Lemma 3.4: Homomorphism and Inverse Prefix-Free Homomorphism Closure of `1#` -/

/-- Non-erasing prefix-free homomorphisms are injective on strings. -/
lemma homExtend_injective_of_prefixFree {Sym Γ : Type*} {h : Sym → List Γ}
    (hne : IsNonErasing h) (hpf : IsPrefixFree h) :
    Function.Injective (homExtend h) := by
  intro x y hxy
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b bs =>
      simp only [homExtend_nil, homExtend_cons] at hxy
      exact absurd (List.append_eq_nil_iff.mp hxy.symm).1 (hne b)
  | cons a as ih =>
    cases y with
    | nil =>
      simp only [homExtend_nil, homExtend_cons] at hxy
      exact absurd (List.append_eq_nil_iff.mp hxy).1 (hne a)
    | cons b bs =>
      simp only [homExtend_cons] at hxy
      have hab : a = b := by
        by_contra hne_ab
        rcases List.append_eq_append_iff.mp hxy with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
        · exact hpf a b hne_ab ⟨c, hc.symm⟩
        · exact hpf b a (Ne.symm hne_ab) ⟨c, hc.symm⟩
      subst hab
      have hrest := List.append_cancel_left hxy
      rw [ih hrest]

/-- A 1nfa has `NoSymHalt` if no non-halting state transitions into a halting state on any
ordinary symbol `.sym a` (satisfied by `M.toDelayedHalting`). -/
private def NoSymHalt {Sym : Type*} (M : OneNFA Sym) : Prop :=
  (M.start ∉ M.acc ∧ M.start ∉ M.rej) ∧
  (∀ r ∈ M.delta M.start .left, r ∉ M.acc ∧ r ∉ M.rej) ∧
  (∀ q, q ∉ M.acc → q ∉ M.rej → ∀ a : Sym, ∀ r ∈ M.delta q (.sym a), r ∉ M.acc ∧ r ∉ M.rej)

private lemma noSymHalt_toDelayedHalting {Sym : Type*} (M : OneNFA Sym) :
    NoSymHalt M.toDelayedHalting :=
  ⟨M.toDelayedHalting_start_not_halt,
   fun _ hr ↦ M.toDelayedHalting_delta_left_not_halt hr,
   fun _ _ _ a _ hr ↦ M.toDelayedHalting_delta_sym_not_halt a hr⟩

/-- Number of paths in `M` from `q` to `q'` along ordinary symbols `w : List Σ` staying in
non-halting states. -/
private def symPathCount {Sym : Type*} (M : OneNFA Sym) :
    Fin M.numStates → List Sym → Fin M.numStates → ℕ
  | q, [], q' => if q = q' then 1 else 0
  | q, a :: ws, q' =>
    if q ∈ M.acc ∨ q ∈ M.rej then 0
    else ∑ r ∈ M.delta q (.sym a), symPathCount M r ws q'

private lemma symPathCount_le_pow {Sym : Type*} (M : OneNFA Sym) (q q' : Fin M.numStates)
    (w : List Sym) : symPathCount M q w q' ≤ M.numStates ^ w.length := by
  induction w generalizing q with
  | nil =>
    simp only [symPathCount, List.length_nil, pow_zero]
    split_ifs <;> omega
  | cons a ws ih =>
    simp only [symPathCount, List.length_cons, pow_succ']
    split_ifs
    · exact Nat.zero_le _
    · calc ∑ r ∈ M.delta q (.sym a), symPathCount M r ws q'
          ≤ ∑ _r ∈ M.delta q (.sym a), M.numStates ^ ws.length :=
            Finset.sum_le_sum fun r _ ↦ ih r
        _ = (M.delta q (.sym a)).card * M.numStates ^ ws.length := by simp
        _ ≤ M.numStates * M.numStates ^ ws.length :=
            Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (M.delta q (.sym a)))

private lemma nfaCountFrom_sym_eq_sum {Sym : Type*} {M : OneNFA Sym} (hns : NoSymHalt M)
    (q : Fin M.numStates) (hqa : q ∉ M.acc) (hqr : q ∉ M.rej)
    (u : List Sym) (rest : List (Endmarked Sym)) :
    nfaCountFrom M.acc M.rej M.delta M.acc q (u.map Endmarked.sym ++ rest) =
      ∑ r : Fin M.numStates, symPathCount M q u r *
        nfaCountFrom M.acc M.rej M.delta M.acc r rest := by
  induction u generalizing q with
  | nil => simp [symPathCount]
  | cons a us ih =>
    simp only [List.map_cons, List.cons_append, symPathCount, hqa, hqr, or_self, ↓reduceIte,
      Finset.sum_mul]
    rw [nfaCountFrom_cons_of_not_halt hqa hqr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrnh := hns.2.2 q hqa hqr a r hr
    exact ih r hrnh.1 hrnh.2

private lemma nfaCountFrom_right_le {Sym : Type*} (M : OneNFA Sym) (q : Fin M.numStates)
    (hqa : q ∉ M.acc) (hqr : q ∉ M.rej) :
    nfaCountFrom M.acc M.rej M.delta M.acc q [.right] ≤ M.numStates := by
  rw [nfaCountFrom_cons_of_not_halt hqa hqr]
  calc ∑ r ∈ M.delta q .right, nfaCountFrom M.acc M.rej M.delta M.acc r []
      ≤ ∑ _r ∈ M.delta q .right, 1 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [nfaCountFrom_nil_eq]
        split_ifs <;> omega
    _ = (M.delta q .right).card := by simp
    _ ≤ M.numStates := by simpa using Finset.card_le_univ (M.delta q .right)

private lemma nfaCountFrom_right_eq_card_filter {Sym : Type*} (M : OneNFA Sym) (q : Fin M.numStates)
    (hqa : q ∉ M.acc) (hqr : q ∉ M.rej) :
    nfaCountFrom M.acc M.rej M.delta M.acc q [.right] =
      ((M.delta q .right).filter (· ∈ M.acc)).card := by
  rw [nfaCountFrom_cons_of_not_halt hqa hqr, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [nfaCountFrom_nil_eq]
  by_cases hra : r ∈ M.acc
  · simp [hra]
  · by_cases hrr : r ∈ M.rej <;> simp [hra, hrr]

private inductive HomFwdState (Q B : ℕ) where
  | init
  | live (q : Fin Q) (idx : Fin B)
  | acc (idx : Fin B)
  deriving DecidableEq

private def homFwdStateEquiv (Q B : ℕ) : HomFwdState Q B ≃ Unit ⊕ (Fin Q × Fin B) ⊕ Fin B where
  toFun := fun
    | .init => Sum.inl ()
    | .live q i => Sum.inr (Sum.inl (q, i))
    | .acc i => Sum.inr (Sum.inr i)
  invFun := fun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (q, i)) => .live q i
    | Sum.inr (Sum.inr i) => .acc i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | _) <;> rfl

private instance instFintypeHomFwdState (Q B : ℕ) : Fintype (HomFwdState Q B) :=
  Fintype.ofEquiv _ (homFwdStateEquiv Q B).symm

private lemma card_filter_lt_fin_hom {B m : ℕ} (hm : m ≤ B) :
    (Finset.univ.filter fun i : Fin B ↦ i.val < m).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun (i : Fin B) _ ↦ i.val) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩

/-- Forward-homomorphism 1nfa simulating `M'` along `k : Γ → List Σ`. -/
private noncomputable def forwardHomOneNFA {Sym Γ : Type*} [Fintype Γ] (k : Γ → List Sym)
    (M : OneNFA Sym) : OneNFA Γ :=
  let M' := M.toDelayedHalting
  let L := max 1 ((Finset.univ : Finset Γ).sup fun γ ↦ (k γ).length)
  let B := M'.numStates ^ L
  have hQ : 0 < M'.numStates := Fin.pos M'.start
  have hB : 0 < B := pow_pos hQ L
  let accS : Finset (HomFwdState M'.numStates B) := Finset.univ.image HomFwdState.acc
  let deltaS : HomFwdState M'.numStates B → Endmarked Γ →
      Finset (HomFwdState M'.numStates B) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match a with
      | .left => (M'.delta M'.start .left).image fun q ↦ .live q ⟨0, hB⟩
      | _ => ∅
    | .live q _ =>
      match a with
      | .sym γ =>
        (Finset.univ.filter fun p : Fin M'.numStates × Fin B ↦
          p.2.val < symPathCount M' q (k γ) p.1).image fun p ↦ .live p.1 p.2
      | .right =>
        (Finset.univ.filter fun j : Fin B ↦
          j.val < nfaCountFrom M'.acc M'.rej M'.delta M'.acc q [.right]).image .acc
      | _ => ∅
  OneNFA.ofFintype HomFwdState.init accS ∅ (Finset.disjoint_empty_right _) deltaS

private lemma forwardHomOneNFA_sc {Sym Γ : Type*} [Fintype Γ] (k : Γ → List Sym) (M : OneNFA Sym) :
    (forwardHomOneNFA k M).sc =
      1 + (2 * M.sc) * (2 * M.sc) ^ (max 1 ((Finset.univ : Finset Γ).sup fun γ ↦ (k γ).length)) +
      (2 * M.sc) ^ (max 1 ((Finset.univ : Finset Γ).sup fun γ ↦ (k γ).length)) := by
  rw [forwardHomOneNFA, OneNFA.sc_ofFintype, Fintype.card_congr (homFwdStateEquiv _ _)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    ← OneNFA.sc_eq_numStates, OneNFA.sc_toDelayedHalting]
  ring

private lemma forwardHomOneNFA_acceptCount {Sym Γ : Type*} [Fintype Γ] (k : Γ → List Sym)
    (M : OneNFA Sym) (y : List Γ) :
    (forwardHomOneNFA k M).acceptCount y = M.acceptCount (homExtend k y) := by
  let M' := M.toDelayedHalting
  have hns : NoSymHalt M' := noSymHalt_toDelayedHalting M
  let L := max 1 ((Finset.univ : Finset Γ).sup fun γ ↦ (k γ).length)
  let B := M'.numStates ^ L
  have hQ : 1 ≤ M'.numStates := Fin.pos M'.start
  have hB : 0 < B := pow_pos (Fin.pos M'.start) L
  let accS : Finset (HomFwdState M'.numStates B) := Finset.univ.image HomFwdState.acc
  let deltaS : HomFwdState M'.numStates B → Endmarked Γ →
      Finset (HomFwdState M'.numStates B) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match a with
      | .left => (M'.delta M'.start .left).image fun q ↦ .live q ⟨0, hB⟩
      | _ => ∅
    | .live q _ =>
      match a with
      | .sym γ =>
        (Finset.univ.filter fun p : Fin M'.numStates × Fin B ↦
          p.2.val < symPathCount M' q (k γ) p.1).image fun p ↦ .live p.1 p.2
      | .right =>
        (Finset.univ.filter fun j : Fin B ↦
          j.val < nfaCountFrom M'.acc M'.rej M'.delta M'.acc q [.right]).image .acc
      | _ => ∅
  have hlive : ∀ (u : List Γ) (q : Fin M'.numStates) (hqa : q ∉ M'.acc) (hqr : q ∉ M'.rej)
      (idx : Fin B),
      nfaCountFrom accS ∅ deltaS accS (.live q idx) (u.map Endmarked.sym ++ [.right]) =
      nfaCountFrom M'.acc M'.rej M'.delta M'.acc q ((homExtend k u).map Endmarked.sym ++ [.right])
        := by
    intro u
    induction u with
    | nil =>
      intro q hqa hqr idx
      simp only [List.map_nil, List.nil_append, homExtend_nil]
      have hnh : (HomFwdState.live q idx) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; cases hj
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      have hds : deltaS (.live q idx) .right =
          (Finset.univ.filter fun j : Fin B ↦
            j.val < nfaCountFrom M'.acc M'.rej M'.delta M'.acc q [.right]).image .acc := rfl
      rw [hds, Finset.sum_image (by intro x _ y _ h; exact HomFwdState.acc.inj h)]
      have hacc1 : ∀ j : Fin B, nfaCountFrom accS ∅ deltaS accS (.acc j) [] = 1 := by
        intro j
        have hm : HomFwdState.acc j ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ j)
        rw [nfaCountFrom_of_mem_acc hm]; simp [hm]
      simp only [hacc1, Finset.sum_const, smul_eq_mul, mul_one]
      have hle : nfaCountFrom M'.acc M'.rej M'.delta M'.acc q [.right] ≤ B :=
        (nfaCountFrom_right_le M' q hqa hqr).trans
          (by simpa using Nat.le_self_pow (show L ≠ 0 by omega) M'.numStates)
      exact card_filter_lt_fin_hom hle
    | cons γ ys ih =>
      intro q hqa hqr idx
      simp only [List.map_cons, List.cons_append, homExtend_cons, List.map_append,
        List.append_assoc]
      have hnh : (HomFwdState.live q idx) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; cases hj
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      have hds : deltaS (.live q idx) (.sym γ) =
          (Finset.univ.filter fun p : Fin M'.numStates × Fin B ↦
            p.2.val < symPathCount M' q (k γ) p.1).image fun p ↦ .live p.1 p.2 := rfl
      rw [hds, Finset.sum_image (by
        intro x _ y _ h
        exact Prod.ext (HomFwdState.live.inj h).1 (HomFwdState.live.inj h).2)]
      -- Rewrite sum over filtered product Fin M'.numStates × Fin B
      have hsplit : (Finset.univ.filter fun p : Fin M'.numStates × Fin B ↦
          p.2.val < symPathCount M' q (k γ) p.1) =
          Finset.univ.biUnion (fun q' : Fin M'.numStates ↦
            (Finset.univ.filter fun j : Fin B ↦ j.val < symPathCount M' q (k γ) q').image
              (fun j ↦ (q', j))) := by
        ext ⟨q', j⟩
        simp
      rw [hsplit, Finset.sum_biUnion (by
        intro x _ y _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm)]
      rw [nfaCountFrom_sym_eq_sum hns q hqa hqr (k γ)]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)]
      by_cases hzero : symPathCount M' q (k γ) q' = 0
      · simp [hzero]
      · -- Since symPathCount > 0 and k γ can be empty or nonempty, q' is non-halting!
        have hq'nh : q' ∉ M'.acc ∧ q' ∉ M'.rej := by
          have haux : ∀ (w : List Sym) (s : Fin M'.numStates),
              s ∉ M'.acc → s ∉ M'.rej → symPathCount M' s w q' ≠ 0 →
              q' ∉ M'.acc ∧ q' ∉ M'.rej := by
            intro w
            induction w with
            | nil =>
              intro s hsa hsr hne
              simp only [symPathCount] at hne
              split_ifs at hne with hsq
              · subst hsq; exact ⟨hsa, hsr⟩
              · exact absurd rfl hne
            | cons a ws ihw =>
              intro s hsa hsr hne
              simp only [symPathCount, hsa, hsr, or_self, ↓reduceIte] at hne
              obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              have hrnh := hns.2.2 s hsa hsr a r hr
              exact ihw r hrnh.1 hrnh.2 hrne
          exact haux (k γ) q hqa hqr hzero
        have hle : symPathCount M' q (k γ) q' ≤ B := by
          have h1 := symPathCount_le_pow M' q q' (k γ)
          have hlen : (k γ).length ≤ L :=
            le_trans (Finset.le_sup (f := fun g : Γ ↦ (k g).length) (Finset.mem_univ γ))
              (le_max_right _ _)
          exact h1.trans (Nat.pow_le_pow_right hQ hlen)
        have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j.val < symPathCount M' q (k γ) q'),
            nfaCountFrom accS ∅ deltaS accS (.live q' j) (ys.map Endmarked.sym ++ [.right]) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin B ↦ j.val < symPathCount M' q (k γ) q'),
              nfaCountFrom M'.acc M'.rej M'.delta M'.acc q'
                ((homExtend k ys).map Endmarked.sym ++ [.right]) :=
          Finset.sum_congr rfl fun j _ ↦ ih q' hq'nh.1 hq'nh.2 j
        rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_lt_fin_hom hle]
  rw [forwardHomOneNFA, OneNFA.acceptCount_ofFintype]
  have hinit_nh : HomFwdState.init (Q := M'.numStates) (B := B) ∉ accS := by
    simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj; cases hj
  rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt hinit_nh (Finset.notMem_empty _)]
  change ∑ q' ∈ deltaS .init .left, nfaCountFrom accS ∅ deltaS accS q' _ = _
  have hds : deltaS .init .left = (M'.delta M'.start .left).image fun q ↦ .live q ⟨0, hB⟩ := rfl
  rw [hds, Finset.sum_image (by intro x _ y _ h; exact (HomFwdState.live.inj h).1)]
  have hcongr : ∑ q ∈ M'.delta M'.start .left,
      nfaCountFrom accS ∅ deltaS accS (.live q ⟨0, hB⟩) (y.map Endmarked.sym ++ [.right]) =
      ∑ q ∈ M'.delta M'.start .left,
        nfaCountFrom M'.acc M'.rej M'.delta M'.acc q ((homExtend k y).map Endmarked.sym ++ [.right])
          :=
    Finset.sum_congr rfl fun q hq ↦
      hlive y q (hns.2.1 q hq).1 (hns.2.1 q hq).2 ⟨0, hB⟩
  rw [hcongr, ← nfaCountFrom_cons_of_not_halt hns.1.1 hns.1.2, ← endmarked_eq_cons]
  exact (OneNFA.acceptCount_eq_nfaCountFrom M' (homExtend k y)).symm.trans
    (M.acceptCount_toDelayedHalting (homExtend k y))

/-- Proper-prefix buffer set `P(h)` of a homomorphism `h : Σ → List Γ`, always containing `[]`. -/
private def properPrefixSet {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ] (h : Sym → List Γ) :
    Finset (List Γ) :=
  insert [] ((Finset.univ : Finset Sym).biUnion fun a ↦
    (h a).inits.toFinset.filter fun u ↦ u ≠ h a)

private lemma nil_mem_properPrefixSet {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ]
    (h : Sym → List Γ) : ([] : List Γ) ∈ properPrefixSet h :=
  Finset.mem_insert_self [] _

private lemma mem_properPrefixSet_of_prefix {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ]
    {h : Sym → List Γ} {a : Sym} {u : List Γ} (hp : u <+: h a) (hne : u ≠ h a) :
    u ∈ properPrefixSet h := by
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_biUnion]
  refine ⟨a, Finset.mem_univ a, Finset.mem_filter.mpr ⟨?_, hne⟩⟩
  rw [List.mem_toFinset, List.mem_inits]
  exact hp

private inductive InvHomState (Q : ℕ) (P : Type*) where
  | init
  | live (q : Fin Q) (u : P)
  | acc (r : Fin Q)
  deriving DecidableEq

private def invHomStateEquiv (Q : ℕ) (P : Type*) :
    InvHomState Q P ≃ Unit ⊕ (Fin Q × P) ⊕ Fin Q where
  toFun := fun
    | .init => Sum.inl ()
    | .live q u => Sum.inr (Sum.inl (q, u))
    | .acc r => Sum.inr (Sum.inr r)
  invFun := fun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (q, u)) => .live q u
    | Sum.inr (Sum.inr r) => .acc r
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | _) <;> rfl

private instance instFintypeInvHomState (Q : ℕ) (P : Type*) [Fintype P] :
    Fintype (InvHomState Q P) :=
  Fintype.ofEquiv _ (invHomStateEquiv Q P).symm

/-- Inverse prefix-free homomorphism 1nfa simulating `M'` along `h⁻¹` for non-erasing prefix-free
`h : Σ → List Γ`. -/
private noncomputable def invHomOneNFA {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ]
    (h : Sym → List Γ) (M : OneNFA Sym) : OneNFA Γ := by
  classical
  let M' := M.toDelayedHalting
  let P := properPrefixSet h
  let nilP : { u // u ∈ P } := ⟨[], nil_mem_properPrefixSet h⟩
  let accS : Finset (InvHomState M'.numStates { u // u ∈ P }) := Finset.univ.image InvHomState.acc
  let deltaS : InvHomState M'.numStates { u // u ∈ P } → Endmarked Γ →
      Finset (InvHomState M'.numStates { u // u ∈ P }) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match a with
      | .left => (M'.delta M'.start .left).image fun q ↦ .live q nilP
      | _ => ∅
    | .live q u =>
      match a with
      | .sym c =>
        let u' := u.val ++ [c]
        if hex : ∃ b : Sym, h b = u' then
          (M'.delta q (.sym hex.choose)).image fun q' ↦ .live q' nilP
        else if hp : u' ∈ P then
          {.live q ⟨u', hp⟩}
        else ∅
      | .right =>
        if u.val = [] then
          ((M'.delta q .right).filter (· ∈ M'.acc)).image .acc
        else ∅
      | _ => ∅
  exact OneNFA.ofFintype InvHomState.init accS ∅ (Finset.disjoint_empty_right _) deltaS

private lemma invHomOneNFA_sc {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ]
    (h : Sym → List Γ) (M : OneNFA Sym) :
    (invHomOneNFA h M).sc = 1 + (2 * M.sc) * (properPrefixSet h).card + 2 * M.sc := by
  classical
  rw [invHomOneNFA, OneNFA.sc_ofFintype, Fintype.card_congr (invHomStateEquiv _ _)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_coe, ← OneNFA.sc_eq_numStates, OneNFA.sc_toDelayedHalting]
  ring

private lemma invHomOneNFA_acceptCount {Sym Γ : Type*} [Fintype Sym] [DecidableEq Γ]
    {h : Sym → List Γ} (hne : IsNonErasing h) (hpf : IsPrefixFree h)
    (M : OneNFA Sym) (x : List Sym) :
    (invHomOneNFA h M).acceptCount (homExtend h x) = M.acceptCount x := by
  classical
  let M' := M.toDelayedHalting
  have hns : NoSymHalt M' := noSymHalt_toDelayedHalting M
  let P := properPrefixSet h
  let nilP : { u // u ∈ P } := ⟨[], nil_mem_properPrefixSet h⟩
  let accS : Finset (InvHomState M'.numStates { u // u ∈ P }) := Finset.univ.image InvHomState.acc
  let deltaS : InvHomState M'.numStates { u // u ∈ P } → Endmarked Γ →
      Finset (InvHomState M'.numStates { u // u ∈ P }) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match a with
      | .left => (M'.delta M'.start .left).image fun q ↦ .live q nilP
      | _ => ∅
    | .live q u =>
      match a with
      | .sym c =>
        let u' := u.val ++ [c]
        if hex : ∃ b : Sym, h b = u' then
          (M'.delta q (.sym hex.choose)).image fun q' ↦ .live q' nilP
        else if hp : u' ∈ P then
          {.live q ⟨u', hp⟩}
        else ∅
      | .right =>
        if u.val = [] then
          ((M'.delta q .right).filter (· ∈ M'.acc)).image .acc
        else ∅
      | _ => ∅
  have hcode : ∀ (rest : List Γ) (a : Sym) (u : List Γ) (hu : u ∈ P)
      (hpre : u ++ rest = h a) (hrest : rest ≠ [])
      (q : Fin M'.numStates) (tail : List (Endmarked Γ)),
      nfaCountFrom accS ∅ deltaS accS (.live q ⟨u, hu⟩) (rest.map Endmarked.sym ++ tail) =
      ∑ q' ∈ M'.delta q (.sym a), nfaCountFrom accS ∅ deltaS accS (.live q' nilP) tail := by
    intro rest
    induction rest with
    | nil => intro _ _ _ _ hne_r; exact absurd rfl hne_r
    | cons c cs ih =>
      intro a u hu hpre _ q tail
      have hnh : (InvHomState.live q ⟨u, hu⟩) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro r hr; cases hr
      simp only [List.map_cons, List.cons_append]
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      cases cs with
      | nil =>
        have hua : u ++ [c] = h a := by simpa using hpre
        have hex : ∃ b : Sym, h b = u ++ [c] := ⟨a, hua.symm⟩
        have hch : hex.choose = a := by
          have hb : h hex.choose = h a := hex.choose_spec.trans hua
          by_contra hne_ba
          exact hpf _ _ hne_ba ⟨[], by simp [hb]⟩
        have hds : deltaS (.live q ⟨u, hu⟩) (.sym c) =
            (M'.delta q (.sym hex.choose)).image fun q' ↦ .live q' nilP := by
          simp only [deltaS, hex, ↓reduceDIte]
        rw [hds, hch, Finset.sum_image (by intro x _ y _ he; exact (InvHomState.live.inj he).1)]
        simp
      | cons d ds =>
        have hprop : u ++ [c] ≠ h a := by
          intro heq
          have hlen := congrArg List.length hpre
          have hlen' := congrArg List.length heq
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlen'
          omega
        have hno : ¬ ∃ b : Sym, h b = u ++ [c] := by
          rintro ⟨b, hb⟩
          have hp_ba : h b <+: h a := by
            rw [hb, ← hpre]
            exact ⟨d :: ds, by simp [List.append_assoc]⟩
          by_cases hba : b = a
          · subst hba; exact hprop hb.symm
          · exact hpf b a hba hp_ba
        have hp_mem : u ++ [c] ∈ P := by
          apply mem_properPrefixSet_of_prefix (a := a) _ hprop
          rw [← hpre]
          exact ⟨d :: ds, by simp [List.append_assoc]⟩
        have hds : deltaS (.live q ⟨u, hu⟩) (.sym c) = {.live q ⟨u ++ [c], hp_mem⟩} := by
          simp only [deltaS, hno, ↓reduceDIte, hp_mem]
        rw [hds, Finset.sum_singleton]
        exact ih a (u ++ [c]) hp_mem (by simpa [List.append_assoc] using hpre)
          (List.cons_ne_nil d ds) q tail
  have hlive : ∀ (xs : List Sym) (q : Fin M'.numStates) (hqa : q ∉ M'.acc) (hqr : q ∉ M'.rej),
      nfaCountFrom accS ∅ deltaS accS (.live q nilP)
        ((homExtend h xs).map Endmarked.sym ++ [.right]) =
      nfaCountFrom M'.acc M'.rej M'.delta M'.acc q (xs.map Endmarked.sym ++ [.right]) := by
    intro xs
    induction xs with
    | nil =>
      intro q hqa hqr
      simp only [homExtend_nil, List.map_nil, List.nil_append]
      have hnh : (InvHomState.live q nilP) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro r hr; cases hr
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      have hds : deltaS (.live q nilP) .right =
          ((M'.delta q .right).filter (· ∈ M'.acc)).image .acc := by
        simp only [deltaS, nilP, ↓reduceIte]
      rw [hds, Finset.sum_image (by intro x _ y _ he; exact InvHomState.acc.inj he)]
      have hacc1 : ∀ r : Fin M'.numStates, nfaCountFrom accS ∅ deltaS accS (.acc r) [] = 1 := by
        intro r
        have hm : InvHomState.acc r ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ r)
        rw [nfaCountFrom_of_mem_acc hm]; simp [hm]
      simp only [hacc1, Finset.sum_const, smul_eq_mul, mul_one]
      exact (nfaCountFrom_right_eq_card_filter M' q hqa hqr).symm
    | cons a as ih =>
      intro q hqa hqr
      simp only [homExtend_cons, List.map_append, List.append_assoc,
        List.map_cons, List.cons_append]
      rw [hcode (h a) a [] (nil_mem_properPrefixSet h) rfl (hne a) q]
      rw [nfaCountFrom_cons_of_not_halt hqa hqr]
      refine Finset.sum_congr rfl fun q' hq' ↦ ?_
      have hq'nh := hns.2.2 q hqa hqr a q' hq'
      exact ih q' hq'nh.1 hq'nh.2
  rw [invHomOneNFA, OneNFA.acceptCount_ofFintype]
  have hinit_nh : InvHomState.init (Q := M'.numStates) (P := { u // u ∈ P }) ∉ accS := by
    simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr; cases hr
  rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt hinit_nh (Finset.notMem_empty _)]
  change ∑ q' ∈ deltaS .init .left, nfaCountFrom accS ∅ deltaS accS q' _ = _
  have hds : deltaS .init .left = (M'.delta M'.start .left).image fun q ↦ .live q nilP := rfl
  rw [hds, Finset.sum_image (by intro x _ y _ he; exact (InvHomState.live.inj he).1)]
  have hcongr : ∑ q ∈ M'.delta M'.start .left,
      nfaCountFrom accS ∅ deltaS accS (.live q nilP)
        ((homExtend h x).map Endmarked.sym ++ [.right]) =
      ∑ q ∈ M'.delta M'.start .left,
        nfaCountFrom M'.acc M'.rej M'.delta M'.acc q (x.map Endmarked.sym ++ [.right]) :=
    Finset.sum_congr rfl fun q hq ↦
      hlive x q (hns.2.1 q hq).1 (hns.2.1 q hq).2
  rw [hcongr, ← nfaCountFrom_cons_of_not_halt hns.1.1 hns.1.2, ← endmarked_eq_cons]
  exact (OneNFA.acceptCount_eq_nfaCountFrom M' x).symm.trans (M.acceptCount_toDelayedHalting x)

/-- **Lemma 3.4 (`counting-nfa-2023-web-posting-ver01.tex:792`)**: `1#` is closed under
homomorphisms and under inverses of non-erasing prefix-free homomorphisms. -/
theorem lemma_3_4_homomorphism {Sym Γ : Type*} [Finite Sym] [Finite Γ] :
    (∀ (k : Γ → List Sym) (F : PartialIntFamily Sym),
      F ∈ OneSharp Sym → homMapFamily k F ∈ OneSharp Γ) ∧
    (∀ (h : Sym → List Γ) (F : PartialIntFamily Sym),
      IsNonErasing h → IsPrefixFree h →
      F ∈ OneSharp Sym → invPrefFreeHomMapFamily h F ∈ OneSharp Γ) := by
  classical
  have : Fintype Sym := (nonempty_fintype Sym).some
  have : Fintype Γ := (nonempty_fintype Γ).some
  constructor
  · rintro k F ⟨p, M, hsc, hFM⟩
    let L := max 1 ((Finset.univ : Finset Γ).sup fun γ ↦ (k γ).length)
    refine ⟨Polynomial.C 1 + (Polynomial.C 2 * p) ^ (L + 1) + (Polynomial.C 2 * p) ^ L,
      fun n ↦ forwardHomOneNFA k (M n), ?_, ?_⟩
    · intro n
      rw [forwardHomOneNFA_sc]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      change 1 + 2 * (M n).sc * (2 * (M n).sc) ^ L + (2 * (M n).sc) ^ L ≤ _
      have h1 : 2 * (M n).sc ≤ 2 * p.eval n := Nat.mul_le_mul_left 2 (hsc n)
      have h2 : (2 * (M n).sc) ^ L ≤ (2 * p.eval n) ^ L := Nat.pow_le_pow_left h1 L
      have h3 : 2 * (M n).sc * (2 * (M n).sc) ^ L ≤ (2 * p.eval n) ^ (L + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul h1 h2
      omega
    · intro n y v hv
      rw [forwardHomOneNFA_acceptCount]
      exact hFM n (homExtend k y) v hv
  · rintro h F hne hpf ⟨p, M, hsc, hFM⟩
    let P := properPrefixSet h
    refine ⟨Polynomial.C 1 + Polynomial.C (2 * P.card + 2) * p,
      fun n ↦ invHomOneNFA h (M n), ?_, ?_⟩
    · intro n
      rw [invHomOneNFA_sc]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hsc n
      nlinarith
    · intro n y v hv
      rw [invPrefFreeHomMapFamily_eq_some_iff] at hv
      rcases hv with ⟨hex, hv⟩
      have hx := hex.choose_spec
      rw [← hx, invHomOneNFA_acceptCount hne hpf]
      exact hFM n hex.choose v hv

end Papers.arxiv_2310_18965
