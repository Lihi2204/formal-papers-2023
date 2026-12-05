module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.SparsePairFamily
public import Papers.arxiv_2307_04530.Objects

import Mathlib.Computability.Primrec.List

/-!
# Joint Primitive Recursiveness and Generic Enumerator Machines

This module supplies primitive-recursive combinators, a joint primitive-recursiveness theorem for
`genBobStrategy` in `(useDiag, r, p, f, s)`, and the generic enumerator-backed plain machine
`simMachine` used to construct optimal programming languages in Section 3 of Nikolay Vereshchagin's
*"On information content in certain objects"* (`arXiv:2307.04530v1`).

## Main declarations

* `dedupWords`, `mem_dedupWords`, `nodup_dedupWords`, `primrec_dedupWords`: duplicate-free word
  list deduplication.
* `primrec_pow2`, `primrec_list_replicate`, `primrec_list_getD`, `primrec_list_count`,
  `primrec_list_countP`, `primrec_list_all`, `primrec_list_idxOf`: primitive-recursive list and
  arithmetic combinators.
* `primrec_genBobStrategy_joint`: joint primitive recursiveness of `genBobStrategy` in all five
  arguments `(useDiag, r, p, f, s)`.
* `simMachineStep`, `simMachine`, `isPlainMachine_simMachine`,
  `simMachine_mem_iff_of_prefix`, `simMachine_mem_iff_of_not_prefix`,
  `isOptimalPlainMachine_simMachine`: enumerator-backed universal machine construction
  simulating a base optimal Kleene code `cW` on prefix-shifted programs.

## Source correspondence

* Section 3 (`main-eng.tex`, lines 358–375, 426–439, 546–563, 594–607, 685–695): computable
  graph-enumeration machines extending an optimal programming language `W` and joint computability
  of the staircase-avoidance strategies of Lemmas 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-! ## Primitive-Recursive Combinators and Word Deduplication -/

/-- Raising `2` to a natural-number exponent is primitive recursive. -/
theorem primrec_pow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  have hrec : Primrec (Nat.rec 1 (fun _ acc ↦ 2 * acc)) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [ih, pow_succ']

/-- Bounded iteration `Nat.rec` of a primitive-recursive step without index dependence. -/
theorem primrec_nat_rec_loop {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → β → β} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec₂ fun (a : α) (n : ℕ) ↦
      Nat.rec (motive := fun _ ↦ β) (f a) (fun _ acc ↦ g a acc) n := by
  have hg' : Primrec₂ (fun (a : α) (p : ℕ × β) ↦ g a p.2) :=
    (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.nat_rec hf hg').of_eq fun _ _ ↦ rfl

/-- `List.replicate n a` is primitive recursive jointly in `(n, a)`. -/
theorem primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (a : α) ↦ List.replicate n a) := by
  have hrec := primrec_nat_rec_loop (Primrec.const ([] : List α))
    (Primrec.list_cons.comp Primrec.fst Primrec.snd).to₂
  refine (hrec.comp Primrec.snd Primrec.fst).of_eq fun ⟨n, a⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ, ih]

/-- Safe indexed lookup `List.getD` is primitive recursive in `(l, i, d)`. -/
theorem primrec_list_getD {α : Type*} [Primcodable α] :
    Primrec (fun q : List α × ℕ × α ↦ q.1.getD q.2.1 q.2.2) := by
  have h : Primrec fun q : List α × ℕ × α ↦ (q.1[q.2.1]?).getD q.2.2 :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine h.of_eq fun ⟨l, i, d⟩ ↦ ?_
  exact (List.getD_eq_getElem?_getD).symm

/-- Counting elements matching a primitive-recursive boolean predicate is primitive recursive. -/
theorem primrec_list_countP {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).countP (p a) := by
  let g : α × β → Option β := fun q ↦ Option.guard (fun b ↦ p q.1 b = true) q.2
  have hg : Primrec g :=
    Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const (none : Option β))
  refine (Primrec.list_length.comp (Primrec.listFilterMap hf (Primrec.to₂ hg))).of_eq fun a ↦ ?_
  rw [List.countP_eq_length_filter, ← List.filterMap_eq_filter]
  rfl

/-- Counting occurrences `List.count` in a list is primitive recursive. -/
theorem primrec_list_count {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (a : α) ↦ l.count a) := by
  have hp : Primrec₂ (fun (q : List α × α) (b : α) ↦ decide (b = q.2)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.to₂
  refine (primrec_list_countP Primrec.fst hp).of_eq fun ⟨l, a⟩ ↦ ?_
  induction l with
  | nil => simp
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.countP_cons, List.count_cons, ih]
    by_cases h : x = a <;> simp [h, beq_iff_eq]

/-- Universal list check `List.all` over primitive-recursive inputs is primitive recursive. -/
theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) := by
  have hp' : Primrec₂ (fun a b ↦ !(p a b)) :=
    (Primrec.not.comp (hp.comp Primrec.fst Primrec.snd)).to₂
  refine (Primrec.not.comp (primrec_list_any hf hp')).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- First index lookup `List.idxOf` is primitive recursive. -/
theorem primrec_list_idxOf {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (a : α) ↦ l.idxOf a) := by
  let step : (List α × α) × α × ℕ → ℕ :=
    fun q ↦ if q.2.1 = q.1.2 then 0 else q.2.2 + 1
  have hstep : Primrec step :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.const 0)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_foldr Primrec.fst (Primrec.const 0) hstep.to₂).of_eq fun ⟨l, a⟩ ↦ ?_
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, step] at ih ⊢
    rw [List.idxOf_cons, ih]
    by_cases h : x = a <;> simp [h]

/-- Deduplicate a list of binary words while preserving membership. -/
def dedupWords (l : List (List Bool)) : List (List Bool) :=
  l.foldr (fun x acc ↦ if x ∈ acc then acc else x :: acc) []

/-- Definitional characterization of `dedupWords`. -/
theorem dedupWords_def (l : List (List Bool)) :
    dedupWords l = l.foldr (fun x acc ↦ if x ∈ acc then acc else x :: acc) [] := by
  rfl

@[simp]
theorem dedupWords_nil : dedupWords [] = [] := by
  rfl

/-- Membership in `dedupWords l` agrees with membership in `l`. -/
@[simp, grind =]
theorem mem_dedupWords {l : List (List Bool)} {w : List Bool} :
    w ∈ dedupWords l ↔ w ∈ l := by
  induction l with
  | nil => simp [dedupWords]
  | cons x xs ih =>
    dsimp [dedupWords] at ih ⊢
    split_ifs with h
    · simp only [List.mem_cons]
      exact ⟨fun hw ↦ Or.inr (ih.1 hw), fun hw ↦ hw.elim (fun heq ↦ heq ▸ h) ih.2⟩
    · simp [ih]

/-- `dedupWords l` is duplicate-free. -/
theorem nodup_dedupWords (l : List (List Bool)) : (dedupWords l).Nodup := by
  induction l with
  | nil => simp [dedupWords]
  | cons x xs ih =>
    dsimp [dedupWords] at ih ⊢
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.2 ⟨h, ih⟩

/-- Subset inclusion implies length bound on `dedupWords`. -/
theorem length_dedupWords_le_of_subset {l₁ l₂ : List (List Bool)}
    (hsub : ∀ w ∈ l₁, w ∈ l₂) :
    (dedupWords l₁).length ≤ (dedupWords l₂).length := by
  classical
  have h1 : (dedupWords l₁).toFinset = (dedupWords l₁).toFinset := rfl
  rw [← List.toFinset_card_of_nodup (nodup_dedupWords l₁),
    ← List.toFinset_card_of_nodup (nodup_dedupWords l₂)]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [List.mem_toFinset, mem_dedupWords] at hw ⊢
  exact hsub w hw

/-- Strict subset implies strict length bound on `dedupWords`. -/
theorem length_dedupWords_lt_of_ssubset {l₁ l₂ : List (List Bool)}
    (hsub : ∀ w ∈ l₁, w ∈ l₂) {w₀ : List Bool} (hw₀₂ : w₀ ∈ l₂) (hw₀₁ : w₀ ∉ l₁) :
    (dedupWords l₁).length < (dedupWords l₂).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_dedupWords l₁),
    ← List.toFinset_card_of_nodup (nodup_dedupWords l₂)]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩)
  · rw [List.mem_toFinset, mem_dedupWords] at hw ⊢
    exact hsub w hw
  · have hmem : w₀ ∈ (dedupWords l₂).toFinset := by
      rw [List.mem_toFinset, mem_dedupWords]
      exact hw₀₂
    rw [← heq, List.mem_toFinset, mem_dedupWords] at hmem
    exact hw₀₁ hmem

/-- `dedupWords` is primitive recursive. -/
theorem primrec_dedupWords : Primrec dedupWords := by
  let step : List (List Bool) × List Bool × List (List Bool) → List (List Bool) :=
    fun p ↦ if p.2.1 ∈ p.2.2 then p.2.2 else p.2.1 :: p.2.2
  have hmem : PrimrecRel (fun (x : List Bool) (acc : List (List Bool)) ↦ x ∈ acc) :=
    (PrimrecRel.exists_mem_list (Primrec.eq (α := List Bool))).swap.of_eq
      (fun _ _ ↦ by simp)
  have hstep : Primrec step :=
    Primrec.ite
      (hmem.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : List (List Bool))) hstep.to₂

/-! ## Joint Primitive Recursiveness of `genBobStrategy` -/

/-- List cell deduplication `dedupCells` is primitive recursive. -/
theorem primrec_dedupCells_pub : Primrec dedupCells := by
  let step : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) → List (ℕ × ℕ) :=
    fun p ↦ if p.2.1 ∈ p.2.2 then p.2.2 else p.2.1 :: p.2.2
  have hmem : PrimrecRel (fun (x : ℕ × ℕ) (acc : List (ℕ × ℕ)) ↦ x ∈ acc) :=
    (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).swap.of_eq
      (fun _ _ ↦ by simp)
  have hstep : Primrec step :=
    Primrec.ite
      (hmem.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : List (ℕ × ℕ))) hstep.to₂

private theorem primrec_maxFst_pub : Primrec maxFst :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.to₂ (Primrec.nat_max.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrec_staircaseRedCount_joint :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ ↦
      staircaseRedCount q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ
  have hreds : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hax : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec (fun q : Q ↦ q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hbound : Primrec fun q : Q ↦ maxFst q.1 + 1 :=
    Primrec.succ.comp (primrec_maxFst_pub.comp hreds)
  have hpred : Primrec₂ fun (q : Q) (k : ℕ) ↦
      decide ((q.2.1 + k, q.2.2.1 + k / q.2.2.2.1 + q.2.2.2.2) ∈ q.1) := by
    change Primrec fun p : Q × ℕ ↦
      decide ((p.1.2.1 + p.2, p.1.2.2.1 + p.2 / p.1.2.2.2.1 + p.1.2.2.2.2) ∈ p.1.1)
    have hx : Primrec fun p : Q × ℕ ↦ p.1.2.1 + p.2 :=
      Primrec.nat_add.comp (hax.comp Primrec.fst) Primrec.snd
    have hy : Primrec fun p : Q × ℕ ↦
        p.1.2.2.1 + p.2 / p.1.2.2.2.1 + p.1.2.2.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (hay.comp Primrec.fst)
          (Primrec.nat_div.comp Primrec.snd (hf.comp Primrec.fst)))
        (hj.comp Primrec.fst)
    have hmem : PrimrecRel (fun (l : List (ℕ × ℕ)) (c : ℕ × ℕ) ↦ c ∈ l) :=
      (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).of_eq (fun _ _ ↦ by simp)
    exact hmem.decide.comp (hreds.comp Primrec.fst) (Primrec.pair hx hy)
  exact primrec_list_countP (Primrec.list_range.comp hbound) hpred

/-- Joint primitive recursiveness of `bestStaircase` in `(reds, ax, ay, f, Δ)`. -/
theorem primrec_bestStaircase_joint :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ ↦
      bestStaircase q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ
  let cost : Q → ℕ → ℕ := fun q j ↦ staircaseRedCount q.1 q.2.1 q.2.2.1 q.2.2.2.1 j
  have hcost : Primrec₂ cost := by
    change Primrec fun p : Q × ℕ ↦
      staircaseRedCount p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2
    exact primrec_staircaseRedCount_joint.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.pair
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
                (Primrec.snd.comp Primrec.fst))))
              Primrec.snd))))
  let step : Q × ℕ × ℕ → ℕ :=
    fun p ↦ if cost p.1 p.2.2 < cost p.1 p.2.1 then p.2.2 else p.2.1
  have hstep : Primrec step :=
    Primrec.ite
      (Primrec.nat_lt.comp
        (hcost.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (hcost.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have hΔ : Primrec (fun q : Q ↦ q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl (Primrec.list_range.comp hΔ) (Primrec.const 0) hstep.to₂

private theorem primrec_genAvoidMoves_joint (useDiag : Bool) :
    Primrec fun q : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      genAvoidMoves useDiag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  let Q := List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  let S := (ℕ × List Bool) × (ℕ × List Bool)
  have hreds : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hax : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec (fun q : Q ↦ q.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfuel : Primrec (fun q : Q ↦ q.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  have hi₀ : Primrec (fun q : Q ↦ q.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  have hbase : Primrec fun q : Q ↦
      ((q.2.2.2.2.2.2 + q.2.2.2.2.2.1, ([] : List Bool)),
       (q.2.2.2.2.2.2 + q.2.2.2.2.2.1 + 1, ([] : List Bool))) :=
    Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp hi₀ hfuel) (Primrec.const ([] : List Bool)))
      (Primrec.pair (Primrec.succ.comp (Primrec.nat_add.comp hi₀ hfuel))
        (Primrec.const ([] : List Bool)))
  let idxOf : Q × ℕ × S → ℕ :=
    fun p ↦ p.1.2.2.2.2.2.2 + (p.1.2.2.2.2.2.1 - (p.2.1 + 1))
  let stepFn : Q × ℕ × S → S := fun p ↦
    (genAvoidStep useDiag p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
      (idxOf p) p.2.2.1 p.2.2.2, p.2.2.1)
  have hstep : Primrec stepFn := by
    let P := Q × ℕ × S
    have hq : Primrec (fun p : P ↦ p.1) := Primrec.fst
    have hk : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
    have ha1 : Primrec (fun p : P ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha2 : Primrec (fun p : P ↦ p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hidx : Primrec (fun p : P ↦ idxOf p) :=
      Primrec.nat_add.comp (hi₀.comp hq)
        (Primrec.nat_sub.comp (hfuel.comp hq) (Primrec.succ.comp hk))
    have hx : Primrec fun p : P ↦ p.1.2.1 + idxOf p :=
      Primrec.nat_add.comp (hax.comp hq) hidx
    have hy : Primrec fun p : P ↦
        p.1.2.2.1 + idxOf p / p.1.2.2.2.1 + p.1.2.2.2.2.1 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (hay.comp hq) (Primrec.nat_div.comp hidx (hf.comp hq)))
        (hj.comp hq)
    have hmem : PrimrecRel (fun (l : List (ℕ × ℕ)) (c : ℕ × ℕ) ↦ c ∈ l) :=
      (PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ × ℕ))).of_eq (fun _ _ ↦ by simp)
    have hcond1 : PrimrecPred fun p : P ↦
        (p.1.2.1 + idxOf p, p.1.2.2.1 + idxOf p / p.1.2.2.2.1 + p.1.2.2.2.2.1) ∈ p.1.1 :=
      hmem.comp (hreds.comp hq) (Primrec.pair hx hy)
    have hcond2 : PrimrecPred fun p : P ↦ (idxOf p + 1) % p.1.2.2.2.1 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp hidx) (hf.comp hq))
        (Primrec.const 0)
    have hans : Primrec fun p : P ↦ if useDiag then p.2.2.2 else p.2.2.1 := by
      cases useDiag
      · exact ha1.of_eq fun _ ↦ rfl
      · exact ha2.of_eq fun _ ↦ rfl
    have hmodBranch : Primrec fun p : P ↦
        ((if useDiag then p.2.2.2 else p.2.2.1).1,
         false :: true :: (if useDiag then p.2.2.2 else p.2.2.1).2) :=
      Primrec.pair (Primrec.fst.comp hans)
        (Primrec.list_cons.comp (Primrec.const false)
          (Primrec.list_cons.comp (Primrec.const true) (Primrec.snd.comp hans)))
    have hnoModBranch : Primrec fun p : P ↦ (p.2.2.1.1, false :: p.2.2.1.2) :=
      Primrec.pair (Primrec.fst.comp ha1)
        (Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp ha1))
    have hhead : Primrec fun p : P ↦
        genAvoidStep useDiag p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
          (idxOf p) p.2.2.1 p.2.2.2 := by
      refine (Primrec.ite hcond1 (Primrec.ite hcond2 hmodBranch hnoModBranch)
        (Primrec.pair hidx (Primrec.const ([] : List Bool)))).of_eq fun p ↦ ?_
      rw [genAvoidStep_def]
      by_cases h1 :
          (p.1.2.1 + idxOf p, p.1.2.2.1 + idxOf p / p.1.2.2.2.1 + p.1.2.2.2.2.1) ∈ p.1.1
      · by_cases h2 : (idxOf p + 1) % p.1.2.2.2.1 = 0
        · cases useDiag <;> simp [h1, h2]
        · cases useDiag <;> simp [h1, h2]
      · simp [h1]
    exact Primrec.pair hhead ha1
  exact Primrec.fst.comp (Primrec.nat_rec' hfuel hbase hstep.to₂)

private theorem primrec_gen_tuple_pub :
    Primrec (genGameStateEquiv : GenGameState → RedGameStateTuple) :=
  @Primrec.of_equiv RedGameStateTuple _ GenGameState genGameStateEquiv

private theorem primrec_gen_prevPos_pub : Primrec (fun s : GenGameState ↦ s.prevPos) :=
  Primrec.fst.comp (Primrec.snd.comp primrec_gen_tuple_pub)

private theorem primrec_gen_redCells_pub : Primrec (fun s : GenGameState ↦ s.redCells) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gen_tuple_pub))

private theorem primrec_gen_anchor_pub : Primrec (fun s : GenGameState ↦ s.anchor) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gen_tuple_pub)))

private theorem primrec_gen_declThisTurn_pub : Primrec (fun s : GenGameState ↦ s.declThisTurn) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gen_tuple_pub))))

private theorem primrec_gen_lastAliceShift_pub :
    Primrec (fun s : GenGameState ↦ s.lastAliceShift) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_gen_tuple_pub)))))

private theorem primrec_genReturnMoves_joint (useDiag : Bool) :
    Primrec fun q : ℕ × ℕ × Option Bool ↦ genReturnMoves useDiag q.1 q.2.1 q.2.2 := by
  let R := ℕ × ℕ × Option Bool
  have hf : Primrec (fun r : R ↦ r.1) := Primrec.fst
  have hi₀ : Primrec (fun r : R ↦ r.2.1) := Primrec.fst.comp Primrec.snd
  have hopt : Primrec (fun r : R ↦ r.2.2) := Primrec.snd.comp Primrec.snd
  have hRetCond : PrimrecPred fun r : R ↦ (r.2.1 + 1) % r.1 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp hi₀) hf) (Primrec.const 0)
  have hFalseIdx : Primrec fun r : R ↦ if useDiag then r.2.1 + 2 else r.2.1 + 1 := by
    cases useDiag
    · exact (Primrec.succ.comp hi₀).of_eq fun _ ↦ rfl
    · exact (Primrec.succ.comp (Primrec.succ.comp hi₀)).of_eq fun _ ↦ rfl
  have hFalse : Primrec fun r : R ↦
      if (r.2.1 + 1) % r.1 == 0 then ((if useDiag then r.2.1 + 2 else r.2.1 + 1), [true])
      else (r.2.1 + 1, []) :=
    (Primrec.ite hRetCond
      (Primrec.pair hFalseIdx (Primrec.const [true]))
      (Primrec.pair (Primrec.succ.comp hi₀) (Primrec.const ([] : List Bool)))).of_eq
      fun _ ↦ by simp
  have hSteps : Primrec fun r : R ↦ r.1 - r.2.1 % r.1 :=
    Primrec.nat_sub.comp hf (Primrec.nat_mod.comp hi₀ hf)
  have hTrue : Primrec fun r : R ↦
      (r.2.1 + (r.1 - r.2.1 % r.1), List.replicate (r.1 - r.2.1 % r.1) false) :=
    Primrec.pair (Primrec.nat_add.comp hi₀ hSteps)
      (primrec_list_replicate.comp hSteps (Primrec.const false))
  have hBool : Primrec₂ fun (r : R) (b : Bool) ↦
      if b then (r.2.1 + (r.1 - r.2.1 % r.1), List.replicate (r.1 - r.2.1 % r.1) false)
      else if (r.2.1 + 1) % r.1 == 0 then ((if useDiag then r.2.1 + 2 else r.2.1 + 1), [true])
      else (r.2.1 + 1, []) :=
    Primrec.to₂ (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (hTrue.comp Primrec.fst) (hFalse.comp Primrec.fst))
  refine (Primrec.option_casesOn hopt
    (Primrec.pair hi₀ (Primrec.const ([] : List Bool))) hBool).of_eq fun q ↦ ?_
  rw [genReturnMoves_def]
  dsimp only
  cases q.2.2 with
  | none => rfl
  | some b => cases b <;> rfl

private theorem primrec_genDeclStep_joint (useDiag : Bool) :
    Primrec fun p : List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      List.replicate (genEntrySteps useDiag p.2.2.2.1 p.2.2.2.2.1) true ++
        (genAvoidMoves useDiag p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
          (genEntryIdx useDiag p.2.2.2.1 p.2.2.2.2.1)).2 := by
  let P := List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ
  have hreds : Primrec (fun p : P ↦ p.1) := Primrec.fst
  have hax : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hay : Primrec (fun p : P ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec (fun p : P ↦ p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec (fun p : P ↦ p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfuel : Primrec (fun p : P ↦ p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hentry : Primrec (fun p : P ↦ genEntrySteps useDiag p.2.2.2.1 p.2.2.2.2.1) := by
    cases useDiag
    · exact hj.of_eq fun _ ↦ by rw [genEntrySteps_def]; rfl
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_div.comp hj (Primrec.nat_sub.comp hf (Primrec.const 1))) hf)
        (Primrec.nat_mod.comp hj (Primrec.nat_sub.comp hf (Primrec.const 1)))).of_eq
        fun _ ↦ by rw [genEntrySteps_def]; rfl
  have hi₀ : Primrec (fun p : P ↦ genEntryIdx useDiag p.2.2.2.1 p.2.2.2.2.1) := by
    cases useDiag
    · exact (Primrec.const 0).of_eq fun _ ↦ by rw [genEntryIdx_def]; rfl
    · exact hentry.of_eq fun _ ↦ by rw [genEntrySteps_def, genEntryIdx_def]; rfl
  have hrep : Primrec (fun p : P ↦
      List.replicate (genEntrySteps useDiag p.2.2.2.1 p.2.2.2.2.1) true) :=
    primrec_list_replicate.comp hentry (Primrec.const true)
  have harg : Primrec (fun p : P ↦
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2,
        genEntryIdx useDiag p.2.2.2.1 p.2.2.2.2.1)) :=
    Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay
      (Primrec.pair hf (Primrec.pair hj (Primrec.pair hfuel hi₀)))))
  have havoid : Primrec (fun p : P ↦
      (genAvoidMoves useDiag p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
        (genEntryIdx useDiag p.2.2.2.1 p.2.2.2.2.1)).2) :=
    Primrec.snd.comp ((primrec_genAvoidMoves_joint useDiag).comp harg)
  exact Primrec.list_append.comp hrep havoid

private theorem primrec_genDeclBranch_joint (useDiag : Bool) :
    Primrec fun q : ℕ × ℕ × ℕ × GenGameState × (ℕ × ℕ) ↦
      genDeclBranch useDiag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  let Q := ℕ × ℕ × ℕ × GenGameState × (ℕ × ℕ)
  have hr : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hp : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hanc : Primrec (fun q : Q ↦ q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hax : Primrec (fun q : Q ↦ q.2.2.2.2.1) := Primrec.fst.comp hanc
  have hay : Primrec (fun q : Q ↦ q.2.2.2.2.2) := Primrec.snd.comp hanc
  have hreds : Primrec (fun q : Q ↦ dedupCells q.2.2.2.1.redCells) :=
    primrec_dedupCells_pub.comp (primrec_gen_redCells_pub.comp hs)
  have hfuel : Primrec (fun q : Q ↦ maxFst (dedupCells q.2.2.2.1.redCells) + 1) :=
    Primrec.succ.comp (primrec_maxFst_pub.comp hreds)
  have hΔ : Primrec (fun q : Q ↦ Nat.sqrt (q.1 * q.2.1 / q.2.2.1) + 1) :=
    Primrec.succ.comp (Primrec.nat_sqrt.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp hr hp) hf))
  have hjDecl := primrec_bestStaircase_joint.comp
    (Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay (Primrec.pair hf hΔ))))
  have htuple := Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay
    (Primrec.pair hf (Primrec.pair hjDecl hfuel))))
  refine ((primrec_genDeclStep_joint useDiag).comp htuple).of_eq fun q ↦ ?_
  dsimp only
  rw [genDeclBranch_def]

private theorem primrec_genContBranch_joint (useDiag : Bool) :
    Primrec fun q : ℕ × GenGameState × (ℕ × ℕ) ↦
      genContBranch useDiag q.1 q.2.1 q.2.2 := by
  let Q := ℕ × GenGameState × (ℕ × ℕ)
  have hf : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hs : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hanc : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hax : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp hanc
  have hay : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp hanc
  have hprevPos : Primrec (fun q : Q ↦ q.2.1.prevPos) := primrec_gen_prevPos_pub.comp hs
  have hreds : Primrec (fun q : Q ↦ dedupCells q.2.1.redCells) :=
    primrec_dedupCells_pub.comp (primrec_gen_redCells_pub.comp hs)
  have hfuel : Primrec (fun q : Q ↦ maxFst (dedupCells q.2.1.redCells) + 1) :=
    Primrec.succ.comp (primrec_maxFst_pub.comp hreds)
  have hlastShift : Primrec (fun q : Q ↦ q.2.1.lastAliceShift) :=
    primrec_gen_lastAliceShift_pub.comp hs
  have hi₀Cont : Primrec (fun q : Q ↦ q.2.1.prevPos.1 - q.2.2.1) :=
    Primrec.nat_sub.comp (Primrec.fst.comp hprevPos) hax
  have hjCont : Primrec (fun q : Q ↦
      q.2.1.prevPos.2 - q.2.2.2 - (q.2.1.prevPos.1 - q.2.2.1) / q.1) :=
    Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (Primrec.snd.comp hprevPos) hay)
      (Primrec.nat_div.comp hi₀Cont hf)
  have hret := (primrec_genReturnMoves_joint useDiag).comp
    (Primrec.pair hf (Primrec.pair hi₀Cont hlastShift))
  have harg := Primrec.pair hreds (Primrec.pair hax (Primrec.pair hay
    (Primrec.pair hf (Primrec.pair hjCont (Primrec.pair hfuel (Primrec.fst.comp hret))))))
  have havoid := Primrec.snd.comp ((primrec_genAvoidMoves_joint useDiag).comp harg)
  refine (Primrec.list_append.comp (Primrec.snd.comp hret) havoid).of_eq fun q ↦ ?_
  rw [genContBranch_def]

private theorem primrec_genAnchorAux_joint (useDiag : Bool) :
    Primrec fun q : ℕ × ℕ × ℕ × GenGameState × (ℕ × ℕ) ↦
      genAnchorAux useDiag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  let Q := ℕ × ℕ × ℕ × GenGameState × (ℕ × ℕ)
  have hf : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun q : Q ↦ q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hanc : Primrec (fun q : Q ↦ q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond : PrimrecPred (fun q : Q ↦ q.2.2.2.1.declThisTurn = true) :=
    Primrec.eq.comp (primrec_gen_declThisTurn_pub.comp hs) (Primrec.const true)
  have hCont : Primrec (fun q : Q ↦
      genContBranch useDiag q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    (primrec_genContBranch_joint useDiag).comp (Primrec.pair hf (Primrec.pair hs hanc))
  refine (Primrec.ite hcond (primrec_genDeclBranch_joint useDiag) hCont).of_eq fun q ↦ ?_
  rw [genAnchorAux_def]

private theorem primrec_genBobStrategy_of_useDiag (useDiag : Bool) :
    Primrec fun q : ℕ × ℕ × ℕ × GenGameState ↦
      genBobStrategy useDiag q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := ℕ × ℕ × ℕ × GenGameState
  have hr : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hp : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hanchor : Primrec (fun q : Q ↦ q.2.2.2.anchor) := primrec_gen_anchor_pub.comp hs
  have htriv : PrimrecPred fun q : Q ↦
      q.2.1 = 0 ∨ q.1 = 0 ∨ q.2.2.1 ≤ (if useDiag then 1 else 0) :=
    PrimrecPred.or (Primrec.eq.comp hp (Primrec.const 0))
      (PrimrecPred.or (Primrec.eq.comp hr (Primrec.const 0))
        (Primrec.nat_le.comp hf (Primrec.const (if useDiag then 1 else 0))))
  have hbranch : Primrec₂ fun (q : Q) (anchor : ℕ × ℕ) ↦
      genAnchorAux useDiag q.1 q.2.1 q.2.2.1 q.2.2.2 anchor :=
    ((primrec_genAnchorAux_joint useDiag).comp
      (Primrec.pair (hr.comp Primrec.fst)
        (Primrec.pair (hp.comp Primrec.fst)
          (Primrec.pair (hf.comp Primrec.fst)
            (Primrec.pair (hs.comp Primrec.fst) Primrec.snd))))).to₂
  refine (Primrec.ite htriv (Primrec.const ([] : List Bool))
    (Primrec.option_casesOn hanchor (Primrec.const ([] : List Bool)) hbranch)).of_eq
    fun q ↦ ?_
  rw [genBobStrategy_def]
  rcases q.2.2.2.anchor with _ | anchor <;> simp

/-- Joint primitive recursiveness of `genBobStrategy` in `(useDiag, r, p, f, s)`. -/
theorem primrec_genBobStrategy_joint :
    Primrec fun q : Bool × ℕ × ℕ × ℕ × GenGameState ↦
      genBobStrategy q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hcond : PrimrecPred fun q : Bool × ℕ × ℕ × ℕ × GenGameState ↦ q.1 = true :=
    Primrec.eq.comp Primrec.fst (Primrec.const true)
  refine (Primrec.ite hcond
    ((primrec_genBobStrategy_of_useDiag true).comp Primrec.snd)
    ((primrec_genBobStrategy_of_useDiag false).comp Primrec.snd)).of_eq fun ⟨b, rest⟩ ↦ ?_
  cases b <;> rfl

/-! ## Generic Enumerator Machine Wrapper -/

/-- One step of evaluating `simMachine emit cW e p y` at stage `t`. -/
def simMachineStep (emit : ℕ → List (List Bool × List Bool)) (cW : Nat.Partrec.Code)
    (e : ℕ) (p y : List Bool) (t : ℕ) : Option (List Bool) :=
  if List.replicate e false <+: p then
    evalPlainStep cW (p.drop e) y t
  else if y = [] then
    ((emit t).find? fun px ↦ decide (px.1 = p)).map Prod.snd
  else
    none

/-- Enumerator-backed plain machine simulating `cW` on prefix `0^e` and consulting `emit` on
empty input `[]` for programs not starting with `0^e`. -/
def simMachine (emit : ℕ → List (List Bool × List Bool)) (cW : Nat.Partrec.Code)
    (e : ℕ) (p y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (simMachineStep emit cW e p y)

/-- Definitional characterization of `simMachineStep`. -/
theorem simMachineStep_def (emit : ℕ → List (List Bool × List Bool)) (cW : Nat.Partrec.Code)
    (e : ℕ) (p y : List Bool) (t : ℕ) :
    simMachineStep emit cW e p y t =
      if List.replicate e false <+: p then evalPlainStep cW (p.drop e) y t
      else if y = [] then ((emit t).find? fun px ↦ decide (px.1 = p)).map Prod.snd
      else none := by
  rfl

/-- Definitional characterization of `simMachine`. -/
theorem simMachine_def (emit : ℕ → List (List Bool × List Bool)) (cW : Nat.Partrec.Code)
    (e : ℕ) (p y : List Bool) :
    simMachine emit cW e p y = Nat.rfindOpt (simMachineStep emit cW e p y) := by
  rfl

/-- `simMachine emit cW e` is a plain programming language whenever `emit` is primitive recursive.
-/
theorem isPlainMachine_simMachine {emit : ℕ → List (List Bool × List Bool)}
    (hemit : Primrec emit) (cW : Nat.Partrec.Code) (e : ℕ) :
    IsPlainMachine (simMachine emit cW e) := by
  let Q := (List Bool × List Bool) × ℕ
  have hpref : PrimrecPred fun q : Q ↦ List.replicate e false <+: q.1.1 :=
    List.primrecRel_isPrefix.comp (Primrec.const (List.replicate e false))
      (Primrec.fst.comp Primrec.fst)
  have hyNil : PrimrecPred fun q : Q ↦ q.1.2 = ([] : List Bool) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const ([] : List Bool))
  have heval : Primrec fun q : Q ↦ evalPlainStep cW (q.1.1.drop e) q.1.2 q.2 :=
    (primrec_evalPlainStep_code cW).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.list_drop.comp (Primrec.const e) (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
  have hfindPred : Primrec₂ (fun (q : Q) (px : List Bool × List Bool) ↦ decide (px.1 = q.1.1)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).decide).to₂
  have hfind : Primrec fun q : Q ↦
      ((emit q.2).find? fun px ↦ decide (px.1 = q.1.1)).map Prod.snd :=
    Primrec.option_map
      (primrec_list_find? (hemit.comp Primrec.snd) hfindPred)
      (Primrec.snd.comp Primrec.snd).to₂
  have hstep : Primrec fun q : Q ↦ simMachineStep emit cW e q.1.1 q.1.2 q.2 :=
    (Primrec.ite hpref heval
      (Primrec.ite hyNil hfind (Primrec.const (none : Option (List Bool))))).of_eq
      fun ⟨⟨p, y⟩, t⟩ ↦ rfl
  exact isPlainMachine_iff.mpr (Partrec.rfindOpt hstep.to_comp.to₂)

private lemma find?_fst_eq_some_of_mem_of_nodup {α β : Type*} [DecidableEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup) {a : α} {b : β}
    (hmem : (a, b) ∈ l) :
    l.find? (fun p ↦ decide (p.1 = a)) = some (a, b) := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup'⟩
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · simp
    · have hne : x.1 ≠ a := fun h ↦ hnot (List.mem_map.2 ⟨(a, b), hmem', h.symm⟩)
      simp [hne, ih hnodup' hmem']

private lemma simMachineStep_mono {emit : ℕ → List (List Bool × List Bool)}
    (hmono : ∀ t, emit t <+: emit (t + 1)) (cW : Nat.Partrec.Code) (e : ℕ) (p y : List Bool)
    {x : List Bool} {m n : ℕ} (hmn : m ≤ n) (hx : x ∈ simMachineStep emit cW e p y m) :
    x ∈ simMachineStep emit cW e p y n := by
  have hpref_emit : emit m <+: emit n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (hmono (m + d))
  dsimp only [simMachineStep] at hx ⊢
  by_cases hp : List.replicate e false <+: p
  · simp only [hp, ↓reduceIte] at hx ⊢
    exact evalPlainStep_mono hmn hx
  · by_cases hy : y = []
    · simp only [hp, hy, ↓reduceIte, Option.mem_def, Option.map_eq_some_iff] at hx ⊢
      rcases hx with ⟨⟨p', x'⟩, hfind, rfl⟩
      obtain ⟨t', ht'⟩ := hpref_emit
      refine ⟨(p', x'), ?_, rfl⟩
      rw [← ht', List.find?_append, hfind]
      rfl
    · simp only [hp, hy, ↓reduceIte] at hx
      cases hx

/-- Prefix simulation of `cW` under `simMachine` on inputs starting with `0^e`. -/
theorem simMachine_mem_iff_of_prefix {emit : ℕ → List (List Bool × List Bool)}
    (hmono : ∀ t, emit t <+: emit (t + 1)) (cW : Nat.Partrec.Code) (e : ℕ)
    {p : List Bool} (hp : List.replicate e false <+: p) (y x : List Bool) :
    x ∈ simMachine emit cW e p y ↔ x ∈ evalPlainCode cW (p.drop e) y := by
  rw [simMachine_def, Nat.rfindOpt_mono (simMachineStep_mono hmono cW e p y)]
  simp only [simMachineStep, hp, ↓reduceIte]
  exact ⟨fun ⟨_, hk⟩ ↦ mem_evalPlainCode_of_mem_evalPlainStep hk,
    exists_mem_evalPlainStep_of_mem_evalPlainCode⟩

/-- Behavior of `simMachine` when `¬ (0^e <+: p)` under prefix-monotone duplicate-free
enumerators. -/
theorem simMachine_mem_iff_of_not_prefix {emit : ℕ → List (List Bool × List Bool)}
    (hmono : ∀ t, emit t <+: emit (t + 1))
    (hnodup : ∀ t, ((emit t).map Prod.fst).Nodup)
    (cW : Nat.Partrec.Code) (e : ℕ) {p : List Bool} (hp : ¬ List.replicate e false <+: p)
    (y x : List Bool) :
    x ∈ simMachine emit cW e p y ↔ y = [] ∧ ∃ t, (p, x) ∈ emit t := by
  rw [simMachine_def, Nat.rfindOpt_mono (simMachineStep_mono hmono cW e p y)]
  simp only [simMachineStep, hp, ↓reduceIte]
  by_cases hy : y = []
  · subst hy
    simp only [↓reduceIte, true_and, Option.mem_def, Option.map_eq_some_iff]
    constructor
    · rintro ⟨t, ⟨p', x'⟩, hfind, rfl⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : p' = p := by simpa using List.find?_some hfind
      exact ⟨t, hpred ▸ hmem⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (p, x), find?_fst_eq_some_of_mem_of_nodup (hnodup t) ht, rfl⟩
  · simp [hy]

/-- Optimality of `simMachine emit cW e` inherited from prefix simulation of an optimal code `cW`.
-/
theorem isOptimalPlainMachine_simMachine {emit : ℕ → List (List Bool × List Bool)}
    (hemit : Primrec emit) (hmono : ∀ t, emit t <+: emit (t + 1))
    (cW : Nat.Partrec.Code) (hW : IsOptimalPlainMachine (evalPlainCode cW)) (e : ℕ) :
    IsOptimalPlainMachine (simMachine emit cW e) := by
  refine isOptimalPlainMachine_iff.mpr ⟨isPlainMachine_simMachine hemit cW e, fun F hF ↦ ?_⟩
  obtain ⟨d, hd⟩ := (isOptimalPlainMachine_iff.mp hW).2 F hF
  refine ⟨d + e, fun x y ↦ ?_⟩
  have hlt : plainComplexityCondOn (evalPlainCode cW) x y < ⊤ :=
    plainComplexityCondOn_lt_top_of_isOptimalPlainMachine hW x y
  obtain ⟨q, hlen, hq⟩ := exists_prog_plainComplexityCondOn hlt
  have hpref : List.replicate e false <+: List.replicate e false ++ q := ⟨q, rfl⟩
  have hsim : x ∈ simMachine emit cW e (List.replicate e false ++ q) y :=
    (simMachine_mem_iff_of_prefix hmono cW e hpref y x).mpr (by simpa using hq)
  have hle1 : plainComplexityCondOn (simMachine emit cW e) x y ≤
      ((List.replicate e false ++ q).length : ℕ∞) := plainComplexityCondOn_le hsim
  have hlen_eq : ((List.replicate e false ++ q).length : ℕ∞) =
      plainComplexityCondOn (evalPlainCode cW) x y + e := by
    rw [List.length_append, List.length_replicate, Nat.cast_add, hlen, add_comm]
  calc plainComplexityCondOn (simMachine emit cW e) x y
      ≤ plainComplexityCondOn (evalPlainCode cW) x y + e := hlen_eq ▸ hle1
    _ ≤ (plainComplexityCondOn F x y + d) + e := by gcongr; exact hd x y
    _ = plainComplexityCondOn F x y + ↑(d + e) := by rw [Nat.cast_add, add_assoc]

end Papers.arxiv_2307_04530
