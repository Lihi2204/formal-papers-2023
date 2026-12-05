module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2302_00645.Defs

import Papers.arxiv_2302_00645.CongruenceLemma
import Papers.arxiv_2302_00645.ExampleProposition

/-!
# Fibonacci Composition Bijections for Waldron (2023)

This module formalizes the Fibonacci closing remarks from Hunter Waldron's *A Combinatorial Proof
of a Partition Perimeter Inequality* (`arXiv:2302.00645`): for `1 ≤ n`, compositions of `n` with
odd parts, compositions of `n` with parts in `{1, 2}` and last part `1`, and compositions of
`n + 1` with parts `> 1` are linked via `congruenceEquiv` (`m = 2, R = {1}`) and
`examplePropositionEquiv` (`m = 2`) and proved to have cardinality `Nat.fib n`.

## Main declarations

- `compOddParts`, `compOneTwoLastOne`, `compGtOne`: the three Fibonacci composition families.
- `compOddOneTwoEquiv`, `compOneTwoGtOneEquiv`: explicit bijections between the three families.
- `card_compGtOne_succ`, `card_compOneTwoLastOne`, `card_compOddParts`: exact Fibonacci counts
  `Nat.fib n`.
- `fibonacci_witnesses`: non-vacuity at `n = 4` (`F_4 = 3`) and `n = 0` boundary values.

## Source correspondence

- `draft.tex:650-664` (Closing Remarks): `compOddParts`,
  `compOneTwoLastOne`, `compGtOne`, `compOddOneTwoEquiv`, `compOneTwoGtOneEquiv`,
  `card_compGtOne_succ`, `card_compOneTwoLastOne`, `card_compOddParts`, `fibonacci_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Fibonacci Closing Remarks (`draft.tex:650-664`) -/

/-- Compositions of `n` with all parts odd. -/
def compOddParts (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, Odd x

/-- Definitional unfolding of `compOddParts`. -/
theorem compOddParts_def (n : ℕ) :
    compOddParts n = Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, Odd x := by rfl

@[simp]
theorem mem_compOddParts {n : ℕ} {c : Composition n} :
    c ∈ compOddParts n ↔ ∀ x ∈ c.blocks, Odd x := by simp [compOddParts_def]

/-- Compositions of `n` with parts in `{1, 2}` and last part equal to `1`. -/
def compOneTwoLastOne (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦
    (∀ x ∈ c.blocks, x = 1 ∨ x = 2) ∧
      if h : c.blocks ≠ [] then c.blocks.getLast h = 1 else False

/-- Definitional unfolding of `compOneTwoLastOne`. -/
theorem compOneTwoLastOne_def (n : ℕ) :
    compOneTwoLastOne n =
      Finset.univ.filter fun c ↦
        (∀ x ∈ c.blocks, x = 1 ∨ x = 2) ∧
          if h : c.blocks ≠ [] then c.blocks.getLast h = 1 else False := by rfl

@[simp]
theorem mem_compOneTwoLastOne {n : ℕ} {c : Composition n} :
    c ∈ compOneTwoLastOne n ↔
      (∀ x ∈ c.blocks, x = 1 ∨ x = 2) ∧ ∃ h : c.blocks ≠ [], c.blocks.getLast h = 1 := by
  rw [compOneTwoLastOne_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_; by_cases h : c.blocks ≠ [] <;> simp [h]

/-- Compositions of `n` with all parts strictly greater than `1`. -/
def compGtOne (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, 1 < x

/-- Definitional unfolding of `compGtOne`. -/
theorem compGtOne_def (n : ℕ) :
    compGtOne n = Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks, 1 < x := by rfl

@[simp]
theorem mem_compGtOne {n : ℕ} {c : Composition n} :
    c ∈ compGtOne n ↔ ∀ x ∈ c.blocks, 1 < x := by simp [compGtOne_def]

/-- Bijection between `compOddParts n` and `compOneTwoLastOne n` for `1 ≤ n`, obtained by
specializing `congruenceEquiv` to `m = 2` and `R = {1}` (`draft.tex:661-662`). -/
def compOddOneTwoEquiv {n : ℕ} (hn : 1 ≤ n) : compOddParts n ≃ compOneTwoLastOne n :=
  let e1 : compOddParts n ≃ compModSet n 2 {1} :=
    Equiv.subtypeEquivRight fun c ↦ by simp [Nat.odd_iff, Nat.ModEq]
  let e2 : compPartsInLastIn n 2 {1} ≃ compOneTwoLastOne n :=
    Equiv.subtypeEquivRight fun c ↦ by
      simp only [mem_compPartsInLastIn, mem_compOneTwoLastOne, Finset.mem_insert,
        Finset.mem_singleton]
      exact and_congr (forall₂_congr fun _ _ ↦ or_comm) Iff.rfl
  e1.trans ((congruenceEquiv (n := n) (m := 2) (by omega) hn {1} (by decide)).trans e2)

private def compDropLastGtOne (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦ ∀ x ∈ c.blocks.dropLast, 1 < x

@[simp]
private theorem mem_compDropLastGtOne {n : ℕ} {c : Composition n} :
    c ∈ compDropLastGtOne n ↔ ∀ x ∈ c.blocks.dropLast, 1 < x := by simp [compDropLastGtOne]

private theorem singleton_one_infix_iff {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    ¬ (List.replicate (2 - 1) 1 <:+: l) ↔ ∀ x ∈ l, 1 < x := by
  change ¬ ([1] <:+: l) ↔ ∀ x ∈ l, 1 < x
  have hinf : [1] <:+: l ↔ 1 ∈ l :=
    ⟨fun ⟨s, t, h⟩ ↦ h ▸ by simp, fun h ↦ let ⟨s, t, hst⟩ := List.append_of_mem h
      ⟨s, t, by simpa using hst.symm⟩⟩
  rw [hinf]
  exact ⟨fun hnot x hx ↦ by have := hl x hx; have : x ≠ 1 := fun h1 ↦ hnot (h1 ▸ hx); omega,
    fun hgt hmem ↦ by have := hgt 1 hmem; omega⟩

private theorem mem_dropLast_of_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l.dropLast) :
    x ∈ l := by
  by_cases hl : l = []
  · simp [hl] at hx
  · rw [← List.dropLast_append_getLast hl, List.mem_append]; exact Or.inl hx

private theorem sigma_icc_ext {n : ℕ} (Q : ℕ → Finset (Composition n))
    {x y : Σ k : Finset.Icc 1 n, Q k.1} (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨a, ha⟩, ⟨u, hu⟩⟩; rcases y with ⟨⟨b, hb⟩, ⟨v, hv⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private def replaceLast {n m : ℕ} (c : Composition n) (hc : c.blocks ≠ []) (v : ℕ)
    (hv : 0 < v) (hsum : n - c.blocks.getLast hc + v = m) : Composition m where
  blocks := c.blocks.dropLast ++ [v]
  blocks_pos := fun {x} hx ↦ (List.mem_append.mp hx).elim
    (fun h ↦ c.blocks_pos (mem_dropLast_of_mem h)) (fun h ↦ by simp at h; omega)
  blocks_sum := by
    have hs := congrArg List.sum (List.dropLast_append_getLast hc)
    have hle : c.blocks.getLast hc ≤ n := c.blocks_le (List.getLast_mem hc)
    rw [c.blocks_sum, List.sum_append, List.sum_singleton] at hs
    rw [List.sum_append, List.sum_singleton]; omega

private theorem replaceLast_blocks {n m : ℕ} (c : Composition n) (hc : c.blocks ≠ []) (v : ℕ)
    (hv : 0 < v) (hsum : n - c.blocks.getLast hc + v = m) :
    (replaceLast c hc v hv hsum).blocks = c.blocks.dropLast ++ [v] := rfl

/-- Bijection between `compOneTwoLastOne n` and `compGtOne (n + 1)` for `1 ≤ n`
(`draft.tex:662-664`), routing through `examplePropositionEquiv 2 n k` and incrementing the last
part by `1`. -/
def compOneTwoGtOneEquiv {n : ℕ} (hn : 1 ≤ n) : compOneTwoLastOne n ≃ compGtOne (n + 1) :=
  let e1 : compOneTwoLastOne n ≃ Σ k : Finset.Icc 1 n, compLeLastLt n k.1 2 :=
    { toFun := fun c ↦
        ⟨⟨c.1.length, Finset.mem_Icc.mpr ⟨c.1.length_pos_of_pos hn, c.1.length_le⟩⟩,
         ⟨c.1, mem_compLeLastLt.mpr ⟨rfl, fun x hx ↦
            (mem_compOneTwoLastOne.mp c.2).1 x hx |>.elim (by omega) (by omega),
            let ⟨h, hl⟩ := (mem_compOneTwoLastOne.mp c.2).2; ⟨h, by omega⟩⟩⟩⟩
      invFun := fun ⟨k, c⟩ ↦
        ⟨c.1, mem_compOneTwoLastOne.mpr
          ⟨fun x hx ↦ by
              have := c.1.blocks_pos hx; have := (mem_compLeLastLt.mp c.2).2.1 x hx; omega,
           let ⟨h, _⟩ := (mem_compLeLastLt.mp c.2).2.2
           have := c.1.blocks_pos (List.getLast_mem h); ⟨h, by omega⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, c⟩ ↦
        sigma_icc_ext (fun k ↦ compLeLastLt n k 2) (mem_compLeLastLt.mp c.2).1 rfl }
  let e2 := Equiv.sigmaCongrRight fun k : Finset.Icc 1 n ↦
    examplePropositionEquiv 2 n k.1 (by omega) hn
  let e3 : (Σ k : Finset.Icc 1 n, compLenNoConsecOnes n k.1 2) ≃ compDropLastGtOne n :=
    { toFun := fun ⟨_, c⟩ ↦
        ⟨c.1, mem_compDropLastGtOne.mpr ((singleton_one_infix_iff
          fun x hx ↦ c.1.blocks_pos (mem_dropLast_of_mem hx)).mp
            (mem_compLenNoConsecOnes.mp c.2).2)⟩
      invFun := fun c ↦
        ⟨⟨n + 1 - c.1.length, Finset.mem_Icc.mpr
          ⟨by have := c.1.length_le; omega, by have := c.1.length_pos_of_pos hn; omega⟩⟩,
         ⟨c.1, mem_compLenNoConsecOnes.mpr
           ⟨by have hle : c.1.length ≤ n := c.1.length_le
               rw [Nat.cast_sub (by omega : c.1.length ≤ n + 1)]; push_cast; omega,
            (singleton_one_infix_iff fun x hx ↦ c.1.blocks_pos (mem_dropLast_of_mem hx)).mpr
              (mem_compDropLastGtOne.mp c.2)⟩⟩⟩
      left_inv := fun ⟨k, c⟩ ↦ by
        have hlen : (c.1.length : ℤ) = (n : ℤ) - k.1 + 1 := (mem_compLenNoConsecOnes.mp c.2).1
        have hle := c.1.length_le; have hpos := c.1.length_pos_of_pos hn
        refine sigma_icc_ext (fun k ↦ compLenNoConsecOnes n k 2) ?_ rfl
        change n + 1 - c.1.length = k.1; zify [show c.1.length ≤ n + 1 by omega]; omega
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e4 : compDropLastGtOne n ≃ compGtOne (n + 1) :=
    { toFun := fun c ↦
        have hc : c.1.blocks ≠ [] := fun h ↦ absurd (c.1.blocks_eq_nil.mp h) (by omega)
        have hpos := c.1.blocks_pos (List.getLast_mem hc)
        have hle := c.1.blocks_le (List.getLast_mem hc)
        ⟨replaceLast c.1 hc (c.1.blocks.getLast hc + 1) (by omega) (by omega),
          mem_compGtOne.mpr fun x hx ↦ by
            rw [replaceLast_blocks, List.mem_append, List.mem_singleton] at hx
            exact hx.elim ((mem_compDropLastGtOne.mp c.2) x) (fun h ↦ by omega)⟩
      invFun := fun d ↦
        have hd : d.1.blocks ≠ [] := fun h ↦ absurd (d.1.blocks_eq_nil.mp h) (by omega)
        have hgt : 1 < d.1.blocks.getLast hd := (mem_compGtOne.mp d.2) _ (List.getLast_mem hd)
        have hle := d.1.blocks_le (List.getLast_mem hd)
        ⟨replaceLast d.1 hd (d.1.blocks.getLast hd - 1) (by omega) (by omega),
          mem_compDropLastGtOne.mpr fun x hx ↦ by
            rw [replaceLast_blocks, List.dropLast_concat] at hx
            exact (mem_compGtOne.mp d.2) x (mem_dropLast_of_mem hx)⟩
      left_inv := fun c ↦ by
        have hc : c.1.blocks ≠ [] := fun h ↦ absurd (c.1.blocks_eq_nil.mp h) (by omega)
        apply Subtype.ext; ext1; dsimp only
        simp only [replaceLast_blocks, List.dropLast_concat,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          Nat.add_sub_cancel]; exact List.dropLast_append_getLast hc
      right_inv := fun d ↦ by
        have hd : d.1.blocks ≠ [] := fun h ↦ absurd (d.1.blocks_eq_nil.mp h) (by omega)
        have hgt : 1 < d.1.blocks.getLast hd := (mem_compGtOne.mp d.2) _ (List.getLast_mem hd)
        apply Subtype.ext; ext1; dsimp only
        simp only [replaceLast_blocks, List.dropLast_concat,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          Nat.sub_add_cancel (by omega : 1 ≤ d.1.blocks.getLast hd)]
        exact List.dropLast_append_getLast hd }
  e1.trans (e2.trans (e3.trans e4))

private def mkGtOneCons {n : ℕ} (a : ℕ) (ha : 1 < a) (t : List ℕ)
    (ht : ∀ x ∈ t, 1 < x) (hsum : a + t.sum = n) : compGtOne n :=
  ⟨⟨a :: t, fun {x} hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by omega)
      (fun h ↦ by have := ht x h; omega), by simp [hsum]⟩,
    mem_compGtOne.mpr fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (ht x)⟩

private def listGtOneStepToFun (m : ℕ) :
    (l : List ℕ) → (∀ x ∈ l, 1 < x) → l.sum = m + 2 → compGtOne m ⊕ compGtOne (m + 1)
  | [], _, hs => absurd hs (by simp)
  | a :: t, hgt, hs =>
    have hgt_t : ∀ x ∈ t, 1 < x := fun x hx ↦ hgt x (List.mem_cons_of_mem a hx)
    have ha1 : 1 < a := hgt a List.mem_cons_self
    if ha : a = 2 then
      Sum.inl ⟨⟨t, fun {x} hx ↦ by have := hgt_t x hx; omega, by simp at hs; omega⟩,
        mem_compGtOne.mpr hgt_t⟩
    else
      Sum.inr (mkGtOneCons (a - 1) (by omega) t hgt_t (by simp at hs; omega))

private def listGtOneIncHead (m : ℕ) :
    (l : List ℕ) → (∀ x ∈ l, 1 < x) → l.sum = m + 1 → compGtOne (m + 2)
  | [], _, hs => absurd hs (by simp)
  | b :: t, hgt, hs =>
    have hb : 1 < b := hgt b List.mem_cons_self
    have hgt_t : ∀ x ∈ t, 1 < x := fun x hx ↦ hgt x (List.mem_cons_of_mem b hx)
    mkGtOneCons (b + 1) (by omega) t hgt_t (by simp at hs; omega)

private def listGtOneStepInvFun (m : ℕ) :
    compGtOne m ⊕ compGtOne (m + 1) → compGtOne (m + 2)
  | Sum.inl c =>
    mkGtOneCons 2 (by omega) c.1.blocks (mem_compGtOne.mp c.2) (by simp [add_comm])
  | Sum.inr c =>
    listGtOneIncHead m c.1.blocks (mem_compGtOne.mp c.2) c.1.blocks_sum

private lemma listGtOneStep_left_inv (m : ℕ) :
    ∀ (l : List ℕ) (hgt : ∀ x ∈ l, 1 < x) (hs : l.sum = m + 2),
      (listGtOneStepInvFun m (listGtOneStepToFun m l hgt hs)).1.blocks = l
  | [], _, hs => absurd hs (by simp)
  | a :: t, hgt, hs => by
    have ha1 : 1 < a := hgt a List.mem_cons_self
    dsimp only [listGtOneStepToFun]
    split_ifs with ha
    · simp only [listGtOneStepInvFun, mkGtOneCons]; rw [ha]
    · simp only [listGtOneStepInvFun, listGtOneIncHead, mkGtOneCons]
      rw [Nat.sub_add_cancel (by omega)]

private lemma listGtOneStep_right_inv_inr (m : ℕ) :
    ∀ (l : List ℕ) (hgt : ∀ x ∈ l, 1 < x) (hs : l.sum = m + 1),
      listGtOneStepToFun m (listGtOneIncHead m l hgt hs).1.blocks
        (mem_compGtOne.mp (listGtOneIncHead m l hgt hs).2)
        (listGtOneIncHead m l hgt hs).1.blocks_sum =
        Sum.inr ⟨⟨l, fun {x} hx ↦ by have := hgt x hx; omega, hs⟩, mem_compGtOne.mpr hgt⟩
  | [], _, hs => absurd hs (by simp)
  | b :: t, hgt, hs => by
    have hb : 1 < b := hgt b List.mem_cons_self
    dsimp only [listGtOneIncHead, mkGtOneCons, listGtOneStepToFun]
    split_ifs with heq
    · omega
    · refine congrArg Sum.inr (Subtype.ext (Composition.ext ?_))
      simp only [Nat.add_sub_cancel]

private def compGtOneStepEquiv (m : ℕ) :
    compGtOne (m + 2) ≃ compGtOne m ⊕ compGtOne (m + 1) where
  toFun c := listGtOneStepToFun m c.1.blocks (mem_compGtOne.mp c.2) c.1.blocks_sum
  invFun := listGtOneStepInvFun m
  left_inv c := Subtype.ext (Composition.ext
    (listGtOneStep_left_inv m c.1.blocks (mem_compGtOne.mp c.2) c.1.blocks_sum))
  right_inv
    | Sum.inl c => by
      dsimp only [listGtOneStepInvFun, mkGtOneCons, listGtOneStepToFun]
      split_ifs with heq
      · exact congrArg Sum.inl (Subtype.ext (Composition.ext rfl))
      · exact absurd rfl heq
    | Sum.inr c => by
      have h := listGtOneStep_right_inv_inr m c.1.blocks (mem_compGtOne.mp c.2) c.1.blocks_sum
      simpa only [listGtOneStepInvFun] using h

private theorem card_compGtOne_zero : (compGtOne 0).card = 1 := by
  have h : compGtOne 0 = Finset.univ := by ext c; simp [c.blocks_eq_nil.mpr rfl]
  rw [h, Finset.card_univ, composition_card]; norm_num

private theorem card_compGtOne_one : (compGtOne 1).card = 0 := by
  have h : compGtOne 1 = ∅ := by
    ext c; simp only [mem_compGtOne, Finset.notMem_empty, iff_false]; intro hgt
    have hcne : c.blocks ≠ [] := fun h0 ↦ absurd (c.blocks_eq_nil.mp h0) (by omega)
    rcases List.exists_mem_of_ne_nil c.blocks hcne with ⟨x, hx⟩
    have := c.blocks_le hx; have := hgt x hx; omega
  rw [h, Finset.card_empty]

private theorem card_compGtOne_add_two (m : ℕ) :
    (compGtOne (m + 2)).card = (compGtOne m).card + (compGtOne (m + 1)).card := by
  rw [← Fintype.card_coe (compGtOne (m + 2)), Fintype.card_congr (compGtOneStepEquiv m),
    Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

/-- For every `n : ℕ`, the number of compositions of `n + 1` with all parts `> 1` equals
`Nat.fib n` (`draft.tex:658`). -/
theorem card_compGtOne_succ (n : ℕ) : (compGtOne (n + 1)).card = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [card_compGtOne_one, Nat.fib_zero]
  | one => rw [card_compGtOne_add_two 0, card_compGtOne_zero, card_compGtOne_one, Nat.fib_one]
  | more k ih0 ih1 => rw [card_compGtOne_add_two (k + 1), ih0, ih1, Nat.fib_add_two]

/-- For every `n : ℕ`, the number of compositions of `n` with parts in `{1, 2}` and last part `1`
equals `Nat.fib n` (`draft.tex:657`). -/
theorem card_compOneTwoLastOne (n : ℕ) : (compOneTwoLastOne n).card = Nat.fib n := by
  cases n with
  | zero =>
    have h : compOneTwoLastOne 0 = ∅ := by ext c; simp [c.blocks_eq_nil.mpr rfl]
    rw [h, Finset.card_empty, Nat.fib_zero]
  | succ n =>
    rw [← Fintype.card_coe, Fintype.card_congr (compOneTwoGtOneEquiv (by omega)),
      Fintype.card_coe, card_compGtOne_succ]

/-- For all `1 ≤ n`, the number of compositions of `n` with odd parts equals `Nat.fib n`
(`draft.tex:656`). -/
theorem card_compOddParts {n : ℕ} (hn : 1 ≤ n) : (compOddParts n).card = Nat.fib n := by
  rw [← Fintype.card_coe, Fintype.card_congr (compOddOneTwoEquiv hn), Fintype.card_coe,
    card_compOneTwoLastOne]

/-- Fibonacci non-vacuity witness at `n = 4` (`F_4 = 3`) and `n = 0` sharpness for `compOddParts`
(`(compOddParts 0).card = 1 ≠ 0 = Nat.fib 0`). -/
theorem fibonacci_witnesses :
    (compOddParts 4).card = 3 ∧ (compOneTwoLastOne 4).card = 3 ∧ (compGtOne 5).card = 3 ∧
      (compOddParts 0).card = 1 ∧ (compOneTwoLastOne 0).card = 0 ∧ (compGtOne 1).card = 0 := by
  have hfib4 : Nat.fib 4 = 3 := by decide
  have hodd0 : compOddParts 0 = Finset.univ := by ext c; simp [c.blocks_eq_nil.mpr rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_compOddParts (by omega), hfib4]
  · rw [card_compOneTwoLastOne, hfib4]
  · rw [card_compGtOne_succ, hfib4]
  · rw [hodd0, Finset.card_univ, composition_card]; norm_num
  · rw [card_compOneTwoLastOne, Nat.fib_zero]
  · rw [card_compGtOne_succ, Nat.fib_zero]

end Papers.arxiv_2302_00645
