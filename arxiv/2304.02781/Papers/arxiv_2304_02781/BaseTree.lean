module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.ClauseGadget
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base Decision Tree `L` (`arXiv:2304.02781`, Section 4)

Constructs the base decision tree `L` (`buildL`) from a 1-in-E`k`HS instance `φ` and proves
completeness (`evalProb_buildL_completeness`, `7 / 8`) and soundness (`evalProb_buildL_soundness`,
`≤ 7 / 8 - 1 / (128 * √l)`).

## Main definitions

* `numVarsOf`, `paramL`, `buildLTreeAux`, `buildL`: the base decision tree `L`.

## Main results

* `evalProb_buildL_completeness`, `evalProb_buildL_soundness`.
* `queriesSet_buildL_lt`, `isReadOnce_buildL`: structural properties used by `RepeatTree`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Probability

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

/-! ### Part 4: The base decision tree `L` (`main.tex:216-283`) -/

/-- Strict upper bound on all variable indices occurring in `φ` (at least `1`). -/
@[expose] def numVarsOf (φ : OneInEKHS) : ℕ :=
  1 + φ.foldl (fun acc c => max acc (c.foldl max 0)) 0

/-- Every variable appearing in any clause of `φ` is `< numVarsOf φ`. -/
theorem mem_clause_lt_numVarsOf {φ : OneInEKHS} {c : List ℕ} (hc : c ∈ φ) {v : ℕ} (hv : v ∈ c) :
    v < numVarsOf φ := by
  have hfold_ge : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons a as ih =>
      intro init
      exact (le_max_left init a).trans (ih (max init a))
  have hmem_le : ∀ (l : List ℕ) (init : ℕ), ∀ x ∈ l, x ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro _ _ h; exact absurd h List.not_mem_nil
    | cons a as ih =>
      intro init x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact (le_max_right init x).trans (hfold_ge as (max init x))
      · exact ih (max init a) x hx'
  have houter_ge : ∀ (l : OneInEKHS) (init : ℕ),
      init ≤ l.foldl (fun acc d => max acc (d.foldl max 0)) init := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons d ds ih =>
      intro init
      exact (le_max_left init _).trans (ih _)
  have houter_mem : ∀ (l : OneInEKHS) (init : ℕ), ∀ d ∈ l,
      d.foldl max 0 ≤ l.foldl (fun acc d => max acc (d.foldl max 0)) init := by
    intro l
    induction l with
    | nil => intro _ _ h; exact absurd h List.not_mem_nil
    | cons d ds ih =>
      intro init e he
      rcases List.mem_cons.1 he with rfl | he'
      · exact (le_max_right init _).trans (houter_ge ds _)
      · exact ih _ e he'
  have h1 := hmem_le c 0 v hv
  have h2 := houter_mem φ 0 c hc
  unfold numVarsOf
  omega

/-- Upper-bounding `numVarsOf φ` from a bound on the outer `foldl`. -/
theorem numVarsOf_le_of_foldl_le {φ : OneInEKHS} {M : ℕ}
    (h : φ.foldl (fun acc c => max acc (c.foldl max 0)) 0 ≤ M) :
    numVarsOf φ ≤ M + 1 := by
  unfold numVarsOf
  omega

/-- Parameter `l ≥ 1` of `L`: smallest `l ≥ 1` with `φ.length ≤ 2 ^ (2 * l)`. -/
@[expose] def paramL (φ : OneInEKHS) : ℕ :=
  if φ.length ≤ 1 then 1 else Nat.log 2 (φ.length - 1) / 2 + 1

theorem paramL_of_length_le_one {φ : OneInEKHS} (h : φ.length ≤ 1) :
    paramL φ = 1 :=
  ite_eq_left h

theorem paramL_of_one_lt_length {φ : OneInEKHS} (h : 1 < φ.length) :
    paramL φ = Nat.log 2 (φ.length - 1) / 2 + 1 :=
  ite_eq_right (not_le.2 h)

theorem paramL_congr_length {φ₁ φ₂ : OneInEKHS} (h : φ₁.length = φ₂.length) :
    paramL φ₁ = paramL φ₂ := by
  simp only [paramL, h]

/-- `paramL φ ≤ log₂ |φ| + 1`. -/
theorem paramL_le_log_add_one (φ : OneInEKHS) :
    paramL φ ≤ Nat.log 2 φ.length + 1 := by
  unfold paramL
  split_ifs with h
  · omega
  · have hmono : Nat.log 2 (φ.length - 1) ≤ Nat.log 2 φ.length :=
      Nat.log_mono_right (Nat.sub_le _ _)
    omega

theorem paramL_pos (φ : OneInEKHS) : 1 ≤ paramL φ := by
  unfold paramL; split_ifs <;> omega

theorem length_le_two_pow_paramL (φ : OneInEKHS) : φ.length ≤ 2 ^ (2 * paramL φ) := by
  unfold paramL
  split_ifs with h
  · omega
  · have hm : 1 ≤ φ.length - 1 := by omega
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (φ.length - 1)
    have hexp : Nat.log 2 (φ.length - 1) + 1 ≤ 2 * (Nat.log 2 (φ.length - 1) / 2 + 1) := by omega
    have hpow : 2 ^ (Nat.log 2 (φ.length - 1) + 1) ≤
        2 ^ (2 * (Nat.log 2 (φ.length - 1) / 2 + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hexp
    omega

theorem two_pow_paramL_le (φ : OneInEKHS) (hne : φ ≠ []) :
    2 ^ (2 * paramL φ) ≤ 4 * φ.length := by
  have hm : 1 ≤ φ.length := List.length_pos_of_ne_nil hne
  unfold paramL
  split_ifs with h
  · omega
  · have hle := Nat.pow_log_le_self 2 (by omega : φ.length - 1 ≠ 0)
    have hexp : 2 * (Nat.log 2 (φ.length - 1) / 2) ≤ Nat.log 2 (φ.length - 1) := by omega
    have hpow : 2 ^ (2 * (Nat.log 2 (φ.length - 1) / 2)) ≤ 2 ^ Nat.log 2 (φ.length - 1) :=
      Nat.pow_le_pow_right (by norm_num) hexp
    have hmul : 2 ^ (2 * (Nat.log 2 (φ.length - 1) / 2 + 1)) =
        4 * 2 ^ (2 * (Nat.log 2 (φ.length - 1) / 2)) := by
      rw [show 2 * (Nat.log 2 (φ.length - 1) / 2 + 1) =
        2 * (Nat.log 2 (φ.length - 1) / 2) + 2 by omega, pow_add]; ring
    rw [hmul]
    omega

/-- Recursive builder for the `y`-query portion of `L` (`main.tex:219-223`):
queries `y_0, …, y_{2l}` (at variable indices `n, …, n + 2l`) tracking `ones`, `firstBit`, and
`idx` (the canonical bijection `{fat words} ≃ Fin (2 ^ (2 * l))`). -/
@[expose] def buildLTreeAux (φ : OneInEKHS) (n l : ℕ) :
    ℕ → ℕ → Bool → ℕ → DecisionTree ℕ Bool
  | 0, ones, _, idx =>
      if ones ≤ l then .leaf true
      else clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 []) (n + 2 * l + 1) 0
  | rem + 1, ones, firstBit, idx =>
      let j := 2 * l + 1 - (rem + 1)
      if rem = 2 * l then
        .node (n + j)
          (buildLTreeAux φ n l rem ones false 0)
          (buildLTreeAux φ n l rem (ones + 1) true 0)
      else
        .node (n + j)
          (buildLTreeAux φ n l rem ones firstBit (2 * idx + if firstBit then 1 else 0))
          (buildLTreeAux φ n l rem (ones + 1) firstBit (2 * idx + if firstBit then 0 else 1))

/-- The base decision tree `L` (`main.tex:216-225`) over `numVarsOf φ + 2 * paramL φ + 2`
variables. -/
@[expose] def buildL (φ : OneInEKHS) : FinDecisionTree :=
  let n := numVarsOf φ
  let l := paramL φ
  ⟨n + 2 * l + 2, toFinTree (n + 2 * l + 2) (buildLTreeAux φ n l (2 * l + 1) 0 false 0)⟩

@[simp]
theorem buildLTreeAux_zero (φ : OneInEKHS) (n l ones : ℕ) (fb : Bool) (idx : ℕ) :
    buildLTreeAux φ n l 0 ones fb idx =
      if ones ≤ l then .leaf true
      else clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 [])
        (n + 2 * l + 1) 0 := rfl

@[simp]
theorem buildLTreeAux_succ (φ : OneInEKHS) (n l rem ones : ℕ) (firstBit : Bool) (idx : ℕ) :
    buildLTreeAux φ n l (rem + 1) ones firstBit idx =
      let j := 2 * l + 1 - (rem + 1)
      if rem = 2 * l then
        .node (n + j)
          (buildLTreeAux φ n l rem ones false 0)
          (buildLTreeAux φ n l rem (ones + 1) true 0)
      else
        .node (n + j)
          (buildLTreeAux φ n l rem ones firstBit (2 * idx + if firstBit then 1 else 0))
          (buildLTreeAux φ n l rem (ones + 1) firstBit (2 * idx + if firstBit then 0 else 1)) := rfl

theorem numVars_buildL (φ : OneInEKHS) :
    (buildL φ).numVars = numVarsOf φ + 2 * paramL φ + 2 := rfl

/-- Exact evaluation formula for `buildLTreeAux` at depth `rem`, given any partial input `p`
that leaves `y_j` (`j ≥ 2l + 1 - rem`) consistent with `ones, firstBit, idx`. -/
private theorem evalProb_buildLTreeAux_eq (φ : OneInEKHS) (hφ : φ ≠ [])
    (n l : ℕ) (hn : ∀ c ∈ φ, ∀ v ∈ c, v < n)
    (p : PartialAssignment (Fin (n + 2 * l + 2))) (hp : IsOneBot p) :
    ∀ (rem : ℕ) (hrem : rem ≤ 2 * l + 1) (ones : ℕ) (firstBit : Bool) (idx : ℕ),
      let start := 2 * l + 1 - rem
      evalProb (toFinTree (n + 2 * l + 2) (buildLTreeAux φ n l rem ones firstBit idx)) p =
        (∑ w : Fin rem → Bool,
          let ones' := ones + (Finset.univ.filter fun i : Fin rem => w i = true).card
          let idx' := (List.finRange rem).foldl
            (fun acc i =>
              if start + i.val = 0 then 0
              else 2 * acc + if w i = (if start = 0 then w ⟨0, Nat.zero_lt_of_lt i.isLt⟩
                else firstBit) then 0 else 1) idx
          (∏ i : Fin rem,
            (match p ⟨n + (start + i.val), by omega⟩ with
             | some true => if w i then (1 : ℝ) else 0
             | some false => if w i then 0 else 1
             | none => 1 / 2)) *
          (if ones' ≤ l then 1
           else evalProb (toFinTree (n + 2 * l + 2)
             (clauseTreeAux (if idx' < φ.length then φ.getD idx' [] else φ.getD 0 [])
               (n + 2 * l + 1) 0)) p)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ ones firstBit idx
    simp only [buildLTreeAux, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, Nat.add_zero, List.finRange_zero, List.foldl_nil,
      Finset.prod_empty, one_mul]
    by_cases ho : ones ≤ l
    · simp [ho, evalProb_leaf]
    · simp [ho]
  | succ rem ih =>
    intro hrem ones firstBit idx
    -- Check `buildLTreeAux` only queries `y_{start}..y_{2l}` and `x, z`
    have hq_aux : ∀ (r : ℕ) (hr : r ≤ 2 * l + 1) (o : ℕ) (fb : Bool) (ix : ℕ),
        ∀ v ∈ queriesSet (buildLTreeAux φ n l r o fb ix),
          v < n ∨ v = n + 2 * l + 1 ∨ (n + (2 * l + 1 - r) ≤ v ∧ v < n + 2 * l + 1) := by
      intro r
      induction r with
      | zero =>
        intro _ o fb ix v hv
        simp only [buildLTreeAux] at hv
        split_ifs at hv with ho hix
        · simp at hv
        · rw [queriesSet_clauseTreeAux] at hv
          simp only [Finset.mem_insert, List.mem_toFinset] at hv
          rcases hv with rfl | hvc
          · right; left; rfl
          · left; rw [list_getD_eq _ _ hix] at hvc; exact hn _ (List.getElem_mem hix) v hvc
        · rw [queriesSet_clauseTreeAux] at hv
          simp only [Finset.mem_insert, List.mem_toFinset] at hv
          rcases hv with rfl | hvc
          · right; left; rfl
          · left
            have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
            rw [list_getD_eq _ _ h0] at hvc; exact hn _ (List.getElem_mem h0) v hvc
      | succ r ihr =>
        intro hr o fb ix v hv
        simp only [buildLTreeAux] at hv
        split_ifs at hv with hr2 <;>
          · simp only [queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
            rcases hv with rfl | h0 | h1
            · right; right; omega
            · rcases ihr (by omega) _ _ _ v h0 with h | h | ⟨h1', h2'⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨by omega, h2'⟩)
            · rcases ihr (by omega) _ _ _ v h1 with h | h | ⟨h1', h2'⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨by omega, h2'⟩)
    set start := 2 * l + 1 - (rem + 1)
    have hnot : ∀ o fb ix,
        (⟨n + start, by omega⟩ : Fin (n + 2 * l + 2)) ∉
          queriesSet (toFinTree (n + 2 * l + 2) (buildLTreeAux φ n l rem o fb ix)) := by
      intro o fb ix hmem
      have hv := mem_queriesSet_toFinTree_val hmem
      rcases hq_aux rem (by omega) o fb ix (n + start) hv with h | h | ⟨h1, _⟩ <;> omega
    -- Split `Fin (rem + 1) → Bool` by `Fin.cons b w`
    have hsum_cons : ∀ F : (Fin (rem + 1) → Bool) → ℝ,
        (∑ w : Fin (rem + 1) → Bool, F w) =
        (∑ w : Fin rem → Bool, F (Fin.cons false w)) +
        (∑ w : Fin rem → Bool, F (Fin.cons true w)) := fun F => by
      have h := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (rem + 1) => Bool)
        (fun p : Bool × (Fin rem → Bool) => F (Fin.cons p.1 p.2)) F (fun _ => rfl)
      rw [← h, Fintype.sum_prod_type]
      simp [add_comm]
    -- Apply `evalProb_node_of_not_mem` and IH on both branches
    have hstart_eq : (rem = 2 * l) ↔ (start = 0) := by omega
    have hfold_cons : ∀ (b : Bool) (w : Fin rem → Bool),
        (List.finRange (rem + 1)).foldl
          (fun acc (i : Fin (rem + 1)) =>
            if start + i.val = 0 then 0
            else 2 * acc + if Fin.cons (α := fun _ => Bool) b w i =
              (if start = 0 then Fin.cons (α := fun _ => Bool) b w ⟨0, by omega⟩ else firstBit)
              then 0 else 1) idx =
        (List.finRange rem).foldl
          (fun acc (i : Fin rem) =>
            if (2 * l + 1 - rem) + i.val = 0 then 0
            else 2 * acc + if w i =
              (if 2 * l + 1 - rem = 0 then w ⟨0, by have := i.isLt; omega⟩ else
                (if start = 0 then b else firstBit)) then 0 else 1)
          (if start = 0 then 0
           else 2 * idx + if b = firstBit then 0 else 1) := by
      intro b w
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
      congr 1
      · funext acc i
        have hne : 2 * l + 1 - rem + i.val ≠ 0 := by omega
        have hne2 : start + (i.val + 1) ≠ 0 := by omega
        have hne3 : 2 * l + 1 - rem ≠ 0 := by omega
        have h0 : (⟨0, by omega⟩ : Fin (rem + 1)) = 0 := rfl
        simp only [Fin.val_succ, hne, hne2, hne3, ↓reduceIte, Fin.cons_succ, h0, Fin.cons_zero]
      · by_cases hs : start = 0 <;> simp [hs]
    have hones_cons : ∀ (b : Bool) (w : Fin rem → Bool),
        ones + (Finset.univ.filter fun i : Fin (rem + 1) =>
          Fin.cons (α := fun _ => Bool) b w i = true).card =
        (ones + if b then 1 else 0) + (Finset.univ.filter fun i : Fin rem => w i = true).card := by
      intro b w
      have hcard : (Finset.univ.filter fun i : Fin (rem + 1) =>
            Fin.cons (α := fun _ => Bool) b w i = true).card =
          (if b then 1 else 0) + (Finset.univ.filter fun i : Fin rem => w i = true).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      omega
    have hprod_cons : ∀ (b : Bool) (w : Fin rem → Bool),
        (∏ i : Fin (rem + 1),
          (match p ⟨n + (start + i.val), by omega⟩ with
           | some true => if Fin.cons (α := fun _ => Bool) b w i then (1 : ℝ) else 0
           | some false => if Fin.cons (α := fun _ => Bool) b w i then 0 else 1
           | none => 1 / 2)) =
        (match p ⟨n + start, by omega⟩ with
         | some true => if b then (1 : ℝ) else 0
         | some false => if b then 0 else 1
         | none => 1 / 2) *
        (∏ i : Fin rem,
          (match p ⟨n + ((2 * l + 1 - rem) + i.val), by omega⟩ with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) := by
      intro b w
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have heq : n + (start + i.succ.val) = n + (2 * l + 1 - rem + i.val) := by
        simp only [Fin.val_succ]; omega
      simp only [Fin.cons_succ, heq]
    -- Now case split on `rem = 2 * l` and `p ⟨n + start, _⟩`
    dsimp only [start] at hfold_cons hprod_cons
    simp only [buildLTreeAux]
    by_cases hr2 : rem = 2 * l
    · rw [ite_eq_left hr2]
      simp only [toFinTree_node,
        show n + (2 * l + 1 - (rem + 1)) < n + 2 * l + 2 by omega, ↓reduceDIte]
      rw [evalProb_node_of_not_mem (hnot _ _ _) (hnot _ _ _),
        ih (by omega) ones false 0, ih (by omega) (ones + 1) true 0, hsum_cons]
      have hs0 : 2 * l + 1 - (rem + 1) = 0 := by omega
      cases hp0 : p ⟨n + (2 * l + 1 - (rem + 1)), by omega⟩ with
      | none =>
        dsimp only
        rw [add_div, Finset.sum_div, Finset.sum_div]
        congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
        · rw [hprod_cons false w, hones_cons false w, hfold_cons false w, hp0]
          simp only [hs0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          ring
        · rw [hprod_cons true w, hones_cons true w, hfold_cons true w, hp0]
          simp only [hs0, ↓reduceIte]
          ring
      | some b =>
        cases b
        · exact absurd hp0 (hp _)
        · dsimp only
          have hzero : ∀ w : Fin rem → Bool,
              (∏ i : Fin (rem + 1),
                (match p ⟨n + (2 * l + 1 - (rem + 1) + i.val), by omega⟩ with
                 | some true => if Fin.cons (α := fun _ => Bool) false w i then (1 : ℝ) else 0
                 | some false => if Fin.cons (α := fun _ => Bool) false w i then 0 else 1
                 | none => 1 / 2)) = 0 := fun w => by
            rw [hprod_cons false w, hp0]; simp
          conv_rhs => arg 1; rw [Finset.sum_eq_zero (fun w _ => by rw [hzero w, zero_mul])]
          rw [zero_add]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hprod_cons true w, hones_cons true w, hfold_cons true w, hp0]
          simp only [hs0, ↓reduceIte, one_mul]
    · rw [ite_eq_right hr2]
      simp only [toFinTree_node,
        show n + (2 * l + 1 - (rem + 1)) < n + 2 * l + 2 by omega, ↓reduceDIte]
      rw [evalProb_node_of_not_mem (hnot _ _ _) (hnot _ _ _),
        ih (by omega) ones firstBit _, ih (by omega) (ones + 1) firstBit _, hsum_cons]
      have hs0 : 2 * l + 1 - (rem + 1) ≠ 0 := by omega
      cases hp0 : p ⟨n + (2 * l + 1 - (rem + 1)), by omega⟩ with
      | none =>
        dsimp only
        rw [add_div, Finset.sum_div, Finset.sum_div]
        congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
        · rw [hprod_cons false w, hones_cons false w, hfold_cons false w, hp0]
          cases firstBit <;>
            simp only [hs0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
            ring
        · rw [hprod_cons true w, hones_cons true w, hfold_cons true w, hp0]
          cases firstBit <;>
            simp only [hs0, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.add_zero] <;>
            ring
      | some b =>
        cases b
        · exact absurd hp0 (hp _)
        · dsimp only
          have hzero : ∀ w : Fin rem → Bool,
              (∏ i : Fin (rem + 1),
                (match p ⟨n + (2 * l + 1 - (rem + 1) + i.val), by omega⟩ with
                 | some true => if Fin.cons (α := fun _ => Bool) false w i then (1 : ℝ) else 0
                 | some false => if Fin.cons (α := fun _ => Bool) false w i then 0 else 1
                 | none => 1 / 2)) = 0 := fun w => by
            rw [hprod_cons false w, hp0]; simp
          conv_rhs => arg 1; rw [Finset.sum_eq_zero (fun w _ => by rw [hzero w, zero_mul])]
          rw [zero_add]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hprod_cons true w, hones_cons true w, hfold_cons true w, hp0]
          cases firstBit <;>
            simp only [hs0, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              Nat.add_zero, one_mul]

/-- Exact formula for `evalProb (buildL φ).tree p` when `p` is `{1, ⊥}`. -/
private theorem evalProb_buildL_eq (φ : OneInEKHS) (hφ : φ ≠ [])
    (p : PartialAssignment (Fin (buildL φ).numVars)) (hp : IsOneBot p) :
    let n := numVarsOf φ
    let l := paramL φ
    evalProb (buildL φ).tree p =
      ∑ w : Fin (2 * l + 1) → Bool,
        let fat := l + 1 ≤ (Finset.univ.filter fun i : Fin (2 * l + 1) => w i = true).card
        let idx := (List.finRange (2 * l + 1)).foldl
          (fun acc i =>
            if i.val = 0 then 0
            else 2 * acc + if w i = w ⟨0, by omega⟩ then 0 else 1) 0
        (∏ i : Fin (2 * l + 1),
          (match p ⟨n + i.val, by dsimp [buildL]; omega⟩ with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) *
        (if fat then
          evalProb (toFinTree (n + 2 * l + 2)
            (clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 [])
              (n + 2 * l + 1) 0)) p
         else 1) := by
  have h := evalProb_buildLTreeAux_eq φ hφ (numVarsOf φ) (paramL φ)
    (fun c hc v hv => mem_clause_lt_numVarsOf hc hv) p hp (2 * paramL φ + 1) le_rfl 0 false 0
  simp only [Nat.sub_self, Nat.zero_add, ↓reduceIte] at h
  dsimp only [buildL] at p ⊢
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hfat : paramL φ + 1 ≤ (Finset.univ.filter fun i => w i = true).card
  · have hnot : ¬((Finset.univ.filter fun i => w i = true).card ≤ paramL φ) := by omega
    simp only [hfat, hnot, ↓reduceIte]
  · have hle : (Finset.univ.filter fun i => w i = true).card ≤ paramL φ := by omega
    simp only [hfat, hle, ↓reduceIte]

/-- Surjectivity of the canonical fat-word index: for every `idx < 2 ^ (2 * l)`, there is a unique
fat word `w : Fin (2 * l + 1) → Bool` whose fold index equals `idx`. -/
private theorem exists_fat_word_with_idx (l : ℕ) (idx : ℕ) (hidx : idx < 2 ^ (2 * l)) :
    ∃ w : Fin (2 * l + 1) → Bool,
      l + 1 ≤ (Finset.univ.filter fun i : Fin (2 * l + 1) => w i = true).card ∧
      (List.finRange (2 * l + 1)).foldl
        (fun acc i =>
          if i.val = 0 then 0
          else 2 * acc + if w i = w ⟨0, by omega⟩ then 0 else 1) 0 = idx := by
  -- Construct `u : Fin (2 * l) → Bool` with binary value `idx`, then choose `b` so `(b, xor b u)`
  -- is fat!
  have hfold_bin : ∀ (d : ℕ) (m : ℕ), m < 2 ^ d →
      ∃ u : Fin d → Bool,
        (List.finRange d).foldl (fun acc i => 2 * acc + if u i then 1 else 0) 0 = m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have : m = 0 := by simp at hm; omega
      exact ⟨Fin.elim0, by simp [this]⟩
    | succ d ih =>
      intro m hm
      obtain ⟨u, hu⟩ := ih (m / 2) (by rw [pow_succ] at hm; omega)
      -- Wait: `foldl` reads MSB first (`u 0` is multiplied by `2^d`), so place `m % 2` at the LAST
      -- position!
      -- Use `Fin.snoc`!
      refine ⟨Fin.snoc (α := fun _ => Bool) u (decide (m % 2 = 1)), ?_⟩
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      have hpre : (List.finRange d).foldl
          (fun acc (i : Fin d) => 2 * acc + if Fin.snoc (α := fun _ => Bool) u
            (decide (m % 2 = 1)) i.castSucc then 1 else 0) 0 =
          m / 2 := by
        simpa [Fin.snoc_castSucc] using hu
      rw [hpre]
      simp only [Fin.snoc_last]
      cases hm2 : decide (m % 2 = 1) <;> simp_all <;> omega
  obtain ⟨u, hu⟩ := hfold_bin (2 * l) idx hidx
  let w0 : Fin (2 * l + 1) → Bool := Fin.cons false u
  let w1 : Fin (2 * l + 1) → Bool := Fin.cons true (fun i => !u i)
  have hfold_w : ∀ (b : Bool) (v : Fin (2 * l) → Bool),
      (List.finRange (2 * l + 1)).foldl
        (fun acc i =>
          if i.val = 0 then 0
          else 2 * acc + if Fin.cons (α := fun _ => Bool) b v i =
            Fin.cons (α := fun _ => Bool) b v ⟨0, by omega⟩ then 0 else 1) 0 =
      (List.finRange (2 * l)).foldl
        (fun acc i => 2 * acc + if v i = b then 0 else 1) 0 := by
    intro b v
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    simp [Fin.cons_zero, Fin.cons_succ]
  have hsum_compl :
      (Finset.univ.filter fun i : Fin (2 * l + 1) => w0 i = true).card +
      (Finset.univ.filter fun i : Fin (2 * l + 1) => w1 i = true).card = 2 * l + 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * l + 1) => w1 i = true) =
        (Finset.univ.filter fun i : Fin (2 * l + 1) => w0 i = true)ᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      refine Fin.cases (by simp [w0, w1]) (fun j => by simp [w0, w1]) i
    rw [hbij, Finset.card_add_card_compl, Fintype.card_fin]
  by_cases hf0 : l + 1 ≤ (Finset.univ.filter fun i => w0 i = true).card
  · refine ⟨w0, hf0, ?_⟩
    rw [hfold_w false u]
    have hsimp : (fun (acc : ℕ) (i : Fin (2 * l)) => 2 * acc + if u i = false then 0 else 1) =
        (fun acc i => 2 * acc + if u i then 1 else 0) := by
      funext acc i; cases u i <;> simp
    rw [hsimp]; exact hu
  · refine ⟨w1, by omega, ?_⟩
    rw [hfold_w true (fun i => !u i)]
    have hsimp : (fun (acc : ℕ) (i : Fin (2 * l)) => 2 * acc + if (!u i) = true then 0 else 1) =
        (fun acc i => 2 * acc + if u i then 1 else 0) := by
      funext acc i; cases u i <;> simp
    rw [hsimp]; exact hu

/-- The fat-word fold index is injective on fat words (since `w` and `!w` cannot both be fat). -/
private theorem fat_word_idx_injective (l : ℕ) {w₁ w₂ : Fin (2 * l + 1) → Bool}
    (hf1 : l + 1 ≤ (Finset.univ.filter fun i => w₁ i = true).card)
    (hf2 : l + 1 ≤ (Finset.univ.filter fun i => w₂ i = true).card)
    (hidx : (List.finRange (2 * l + 1)).foldl
      (fun acc i => if i.val = 0 then 0 else 2 * acc + if w₁ i = w₁ ⟨0, by omega⟩ then 0 else 1) 0 =
      (List.finRange (2 * l + 1)).foldl
      (fun acc i => if i.val = 0 then 0 else 2 * acc + if w₂ i =
        w₂ ⟨0, by omega⟩ then 0 else 1) 0) :
    w₁ = w₂ := by
  have hfold_inj : ∀ (d : ℕ) (u₁ u₂ : Fin d → Bool) (a₁ a₂ : ℕ),
      (List.finRange d).foldl (fun acc i => 2 * acc + if u₁ i then 1 else 0) a₁ =
      (List.finRange d).foldl (fun acc i => 2 * acc + if u₂ i then 1 else 0) a₂ →
      a₁ = a₂ ∧ u₁ = u₂ := by
    intro d
    induction d with
    | zero =>
      intro u₁ u₂ a₁ a₂ h
      exact ⟨by simpa using h, funext fun i => Fin.elim0 i⟩
    | succ d ih =>
      intro u₁ u₂ a₁ a₂ h
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map, List.foldl_map] at h
      set p₁ := (List.finRange d).foldl (fun acc (i : Fin d) => 2 * acc +
        if u₁ i.castSucc then 1 else 0) a₁
      set p₂ := (List.finRange d).foldl (fun acc (i : Fin d) => 2 * acc +
        if u₂ i.castSucc then 1 else 0) a₂
      have hEq : 2 * p₁ + (if u₁ (Fin.last d) then 1 else 0) =
          2 * p₂ + (if u₂ (Fin.last d) then 1 else 0) := h
      have hlast : u₁ (Fin.last d) = u₂ (Fin.last d) := by
        cases h1 : u₁ (Fin.last d) <;> cases h2 : u₂ (Fin.last d) <;>
          first | rfl | (rw [h1, h2] at hEq; simp only [ite_true, ite_false,
            Bool.false_eq_true] at hEq; omega)
      have hp : p₁ = p₂ := by
        rw [hlast] at hEq
        cases h2 : u₂ (Fin.last d) <;>
          (rw [h2] at hEq; simp only [ite_true, ite_false, Bool.false_eq_true] at hEq; omega)
      obtain ⟨ha, hu⟩ := ih (fun i => u₁ i.castSucc) (fun i => u₂ i.castSucc) a₁ a₂ hp
      refine ⟨ha, funext fun i => ?_⟩
      refine Fin.lastCases hlast (fun j => congrFun hu j) i
  rw [List.finRange_succ, List.foldl_cons, List.foldl_cons, List.foldl_map, List.foldl_map] at hidx
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero] at hidx
  have hdiff := (hfold_inj (2 * l) (fun i => !(w₁ i.succ == w₁ 0))
    (fun i => !(w₂ i.succ == w₂ 0)) 0 0 (by
      have h1 : ∀ (w : Fin (2 * l + 1) → Bool),
          (fun acc (i : Fin (2 * l)) => 2 * acc + if w i.succ = w 0 then 0 else 1) =
          (fun acc (i : Fin (2 * l)) => 2 * acc + if !(w i.succ == w 0) then 1 else 0) :=
        fun w => funext fun acc => funext fun i => by cases w i.succ <;> cases w 0 <;> simp
      rw [← h1 w₁, ← h1 w₂]; exact hidx)).2
  by_cases h0 : w₁ 0 = w₂ 0
  · funext i
    refine Fin.cases h0 (fun j => ?_) i
    have hj := congrFun hdiff j
    cases h1 : w₁ j.succ <;> cases h2 : w₂ j.succ <;> cases h3 : w₁ 0 <;>
      first | rfl | (exfalso; rw [← h0, h3, h1, h2] at hj; simp at hj)
  · -- Then `w₂ = !w₁`, impossible since both are fat!
    have hcomp : ∀ i, w₂ i = !w₁ i := fun i => by
      refine Fin.cases (by
        cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;>
          first | rfl | exact (h0 (h1.trans h2.symm)).elim) (fun j => ?_) i
      have hj := congrFun hdiff j
      cases h1 : w₁ j.succ <;> cases h2 : w₂ j.succ <;> cases h3 : w₁ 0 <;> cases h4 : w₂ 0 <;>
        first | rfl | (exfalso; exact h0 (h3.trans h4.symm)) |
          (exfalso; rw [h1, h2, h3, h4] at hj; simp at hj)
    have hsum : (Finset.univ.filter fun i => w₁ i = true).card +
        (Finset.univ.filter fun i => w₂ i = true).card = 2 * l + 1 := by
      have hcompl : (Finset.univ.filter fun i => w₂ i = true) =
          (Finset.univ.filter fun i => w₁ i = true)ᶜ := by
        ext i; simp [hcomp i]
      rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
    omega

/-- **Completeness of `L` (`main.tex:245-254`)**: if `φ` is a satisfiable width-`k` 1-in-E`k`HS
instance, then there exists `p ∈ {1, ⊥}^{numVarsOf φ + 2l + 2}` with `evalProb (buildL φ).tree p =
    7 / 8`. -/
theorem evalProb_buildL_completeness {k : ℕ} {φ : OneInEKHS} (hφ : φ ≠ [])
    (hk : IsExactKHS k φ) (hsat : SatisfiableOneIn φ) :
    ∃ p : PartialAssignment (Fin (buildL φ).numVars), IsOneBot p ∧
      evalProb (buildL φ).tree p = 7 / 8 := by
  classical
  obtain ⟨α, hα⟩ := hsat
  let n := numVarsOf φ
  let l := paramL φ
  let p : PartialAssignment (Fin (n + 2 * l + 2)) := fun i =>
    if i.val < n then (if α i.val then none else some true) else none
  refine ⟨p, fun i => by dsimp only [p]; split_ifs <;> simp, ?_⟩
  rw [evalProb_buildL_eq φ hφ p
    (fun i => by dsimp only [p]; split_ifs <;> simp)]
  -- For every `w`, every `y`-coordinate is `none`, and every clause `c ∈ φ` is good!
  have hpy : ∀ i : Fin (2 * l + 1), p ⟨n + i.val, by omega⟩ = none := fun i => by
    simp [p]
  have hgood : ∀ c ∈ φ,
      evalProb (toFinTree (n + 2 * l + 2) (clauseTreeAux c (n + 2 * l + 1) 0)) p = 3 / 4 := by
    intro c hc
    refine evalProb_clauseTreeAux_good c (n + 2 * l + 1) (hk c hc).2
      (fun v hv => by have := mem_clause_lt_numVarsOf hc hv; omega) (by omega)
      (fun h => by have := mem_clause_lt_numVarsOf hc h; omega) p
      (fun i => by dsimp only [p]; split_ifs <;> simp)
      (by simp [p, show ¬(n + 2 * l + 1 < n) by omega]) ?_
    have hsatc : c.countP α = 1 := of_decide_eq_true (hα c hc)
    rw [← hsatc]
    refine List.countP_congr fun v hv => ?_
    have hvn : v < n := mem_clause_lt_numVarsOf hc hv
    have hvN : v < n + 2 * l + 2 := by omega
    simp only [hvN, ↓reduceDIte, p, hvn, ↓reduceIte]
    cases α v <;> simp
  have hterm : ∀ w : Fin (2 * l + 1) → Bool,
      let idx := (List.finRange (2 * l + 1)).foldl
        (fun acc i => if i.val = 0 then 0 else 2 * acc + if w i = w ⟨0, by omega⟩ then 0 else 1) 0
      (∏ i : Fin (2 * l + 1),
        (match p ⟨n + i.val, by omega⟩ with
         | some true => if w i then (1 : ℝ) else 0
         | some false => if w i then 0 else 1
         | none => 1 / 2)) *
      (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then
        evalProb (toFinTree (n + 2 * l + 2)
          (clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 [])
            (n + 2 * l + 1) 0)) p
       else 1) =
      ((1 / 2 : ℝ) ^ (2 * l + 1)) *
      (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then 3 / 4 else 1) := by
    intro w
    simp_rw [hpy]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    by_cases hfat : l + 1 ≤ (Finset.univ.filter fun i => w i = true).card
    · simp only [hfat, ↓reduceIte]
      split_ifs with hlt
      · rw [list_getD_eq _ _ hlt]; exact hgood _ (List.getElem_mem hlt)
      · have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
        rw [list_getD_eq _ _ h0]; exact hgood _ (List.getElem_mem h0)
    · simp only [hfat, ↓reduceIte]
  dsimp only
  rw [Finset.sum_congr rfl (fun w _ => hterm w), ← Finset.mul_sum]
  -- Half of words are fat (`2^(2l)`), half are thin (`2^(2l)`)
  have hcard_fat : (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
      l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card = 2 ^ (2 * l) := by
    have hbij : (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
        l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card =
        (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
          ¬(l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)).card := by
      refine Finset.card_bij (fun w _ => fun i => !w i) (fun w hw => ?_)
        (fun w₁ _ w₂ _ h => funext fun i => by
          have := congrFun h i; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all)
        (fun w hw => ⟨fun i => !w i, ?_, funext fun i => by simp⟩)
      · have h1 := (Finset.mem_filter.1 hw).2
        have hcomp : (Finset.univ.filter fun i : Fin (2 * l + 1) => (!w i) = true) =
            (Finset.univ.filter fun i => w i = true)ᶜ := by ext i; simp
        have hsum := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin (2 * l + 1) => w i =
          true)
        rw [Fintype.card_fin] at hsum
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hcomp]; omega
      · have h1 := (Finset.mem_filter.1 hw).2
        have hcomp : (Finset.univ.filter fun i : Fin (2 * l + 1) => (!w i) = true) =
            (Finset.univ.filter fun i => w i = true)ᶜ := by ext i; simp
        have hsum := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin (2 * l + 1) => w i =
          true)
        rw [Fintype.card_fin] at hsum
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hcomp]; omega
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : Fin (2 * l + 1) → Bool => l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at htot
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hcard_fat, show (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
      ¬(l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)).card = 2 ^ (2 * l) by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun w : Fin (2 * l + 1) → Bool => l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ,
        hcard_fat] at htot; omega]
  push_cast
  have hpow : ((1 / 2 : ℝ) ^ (2 * l + 1)) * (2 : ℝ) ^ (2 * l) = 1 / 2 := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  have hrew : (1 / 2 : ℝ) ^ (2 * l + 1) * ((2 : ℝ) ^ (2 * l) * (3 / 4) + (2 : ℝ) ^ (2 * l) * 1) =
      ((1 / 2 : ℝ) ^ (2 * l + 1) * (2 : ℝ) ^ (2 * l)) * (3 / 4 + 1) := by ring
  rw [hrew, hpow]
  norm_num

/-- **Soundness of `L` (`main.tex:255-283`)**: if every assignment satisfies at most `1 / 2` of the
clauses of a nonempty width-`k` instance `φ`, then for every `p ∈ {1, ⊥}^{numVarsOf φ + 2l + 2}`,
`evalProb (buildL φ).tree p ≤ 7 / 8 - 1 / (128 * Real.sqrt (paramL φ))`. -/
theorem evalProb_buildL_soundness {k : ℕ} {φ : OneInEKHS} (hφ : φ ≠ [])
    (hk : IsExactKHS k φ) (hsnd : ∀ α : ℕ → Bool, satFracOneIn φ α ≤ 1 / 2)
    (p : PartialAssignment (Fin (buildL φ).numVars)) (hp : IsOneBot p) :
    evalProb (buildL φ).tree p ≤ 7 / 8 - 1 / (128 * Real.sqrt (paramL φ : ℝ)) := by
  classical
  let n := numVarsOf φ
  let l := paramL φ
  have hl1 : 1 ≤ l := paramL_pos φ
  rw [evalProb_buildL_eq φ hφ p hp]
  by_cases hfix : ∃ j : Fin (2 * l + 1), p ⟨n + j.val, by dsimp [buildL]; omega⟩ = some true
  · -- Case 2 (`main.tex:270-283`): at least one `y_j` fixed to `true`
    have hupper : ∀ w : Fin (2 * l + 1) → Bool,
        let idx := (List.finRange (2 * l + 1)).foldl
          (fun acc i => if i.val = 0 then 0 else 2 * acc + if w i = w ⟨0, by omega⟩ then 0 else 1) 0
        (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then
          evalProb (toFinTree (n + 2 * l + 2)
            (clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 [])
              (n + 2 * l + 1) 0)) p
         else 1) ≤
        1 - (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (1 / 4 : ℝ) else 0) := by
      intro w
      dsimp only
      by_cases hfat : l + 1 ≤ (Finset.univ.filter fun i => w i = true).card
      · simp only [hfat, ↓reduceIte]
        have hle : ∀ c ∈ φ,
            evalProb (toFinTree (n + 2 * l + 2) (clauseTreeAux c (n + 2 * l + 1) 0)) p ≤ 3 / 4 :=
          fun c hc => evalProb_clauseTreeAux_le_three_fourths c (n + 2 * l + 1) (hk c hc).2
            (fun v hv => by have := mem_clause_lt_numVarsOf hc hv; dsimp [buildL]; omega)
            (by dsimp [buildL]; omega)
            (fun h => by have := mem_clause_lt_numVarsOf hc h; omega) p hp
        split_ifs with hlt
        · rw [list_getD_eq _ _ hlt]; linarith [hle _ (List.getElem_mem hlt)]
        · have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
          rw [list_getD_eq _ _ h0]; linarith [hle _ (List.getElem_mem h0)]
      · simp only [hfat, ↓reduceIte, sub_zero, le_refl]
    have hprod_nn : ∀ w : Fin (2 * l + 1) → Bool,
        0 ≤ ∏ i : Fin (2 * l + 1),
          (match p ⟨n + i.val, by dsimp [buildL]; omega⟩ with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2) := fun w =>
      Finset.prod_nonneg fun i _ => by
        cases p ⟨n + i.val, by dsimp [buildL]; omega⟩ with
        | none => norm_num
        | some b => cases b <;> split_ifs <;> norm_num
    let py : PartialAssignment (Fin (2 * l + 1)) := fun i => p ⟨n + i.val, by dsimp [buildL]; omega⟩
    have hpy : IsOneBot py := fun i => hp ⟨n + i.val, by dsimp [buildL]; omega⟩
    -- Relate `∏ i, ...` to `completions py`
    have hprod_eq : ∀ w : Fin (2 * l + 1) → Bool,
        (∏ i : Fin (2 * l + 1),
          (match py i with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) =
        if w ∈ completions py then (1 : ℝ) / ((completions py).card : ℝ) else 0 := by
      intro w
      by_cases hw : w ∈ completions py
      · rw [ite_eq_left hw, card_completions_eq_two_pow]
        have hcons := (Finset.mem_filter.1 hw).2
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * l + 1) => py i =
          none)]
        have h1 : (∏ i ∈ Finset.univ.filter (fun i => py i = none),
            (match py i with
             | some true => if w i then (1 : ℝ) else 0
             | some false => if w i then 0 else 1
             | none => 1 / 2)) =
            (1 / 2 : ℝ) ^ (Finset.univ.filter fun i => py i = none).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.1 hi).2]
        have h2 : (∏ i ∈ Finset.univ.filter (fun i => ¬(py i = none)),
            (match py i with
             | some true => if w i then (1 : ℝ) else 0
             | some false => if w i then 0 else 1
             | none => 1 / 2)) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne := (Finset.mem_filter.1 hi).2
          cases hpi : py i with
          | none => exact absurd hpi hne
          | some b =>
            have hwb := hcons i b hpi
            cases b <;> simp [hwb]
        rw [h1, h2, mul_one, one_div, inv_pow]; simp
      · rw [ite_eq_right hw]
        obtain ⟨i, b, hpi, hwb⟩ : ∃ i b, py i = some b ∧ w i ≠ b :=
          not_consistent_iff.1 fun h => hw (mem_completions_iff.2 h)
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases b <;> simp [hpi, hwb]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ)
      fun (w : Fin (2 * l + 1) → Bool) _ => mul_le_mul_of_nonneg_left (hupper w) (hprod_nn w)
    refine hsum_le.trans ?_
    have hsum1 : (∑ w : Fin (2 * l + 1) → Bool,
        (∏ i : Fin (2 * l + 1),
          (match py i with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) * 1) = 1 := by
      simp_rw [mul_one, hprod_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      have hpos : ((completions py).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (card_completions_pos py).ne'
      exact mul_one_div_cancel hpos
    have hsum2 : (∑ w : Fin (2 * l + 1) → Bool,
        (∏ i : Fin (2 * l + 1),
          (match py i with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) *
        (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (1 / 4 : ℝ) else 0)) =
        (1 / 4 : ℝ) * ((((completions py).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card : ℝ) /
          ((completions py).card : ℝ)) := by
      simp_rw [hprod_eq]
      rw [show (∑ w : Fin (2 * l + 1) → Bool,
          (if w ∈ completions py then (1 : ℝ) / ((completions py).card : ℝ) else 0) *
          (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (1 / 4 : ℝ) else 0)) =
          ∑ w ∈ (completions py).filter (fun w =>
            l + 1 ≤ (Finset.univ.filter fun i => w i = true).card),
            ((1 / 4 : ℝ) * (1 / ((completions py).card : ℝ))) by
        rw [Finset.sum_filter, ← Finset.univ_inter (completions py), ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h1 : w ∈ completions py <;>
          by_cases h2 : l + 1 ≤ (Finset.univ.filter fun i => w i = true).card <;>
          simp [h1, h2, mul_comm]]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hrew : (∑ w : Fin (2 * l + 1) → Bool,
        (∏ i : Fin (2 * l + 1),
          (match py i with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) *
        (1 - if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (1 / 4 : ℝ) else 0)) =
        1 - (1 / 4 : ℝ) * ((((completions py).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card : ℝ) /
          ((completions py).card : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1, hsum2]
    rw [hrew]
    have hpf := prob_fat_ge_of_one_fixed py hpy hfix
    have hcb := choose_two_mul_div_pow_ge hl1
    have hdiv : (Nat.choose (2 * l) l : ℝ) / (2 * (2 : ℝ) ^ (2 * l)) =
        ((Nat.choose (2 * l) l : ℝ) / (2 : ℝ) ^ (2 * l)) / 2 := by ring
    have hsq : (1 : ℝ) / (128 * Real.sqrt (l : ℝ)) ≤
        (1 / 4 : ℝ) * ((1 / (2 * Real.sqrt (l : ℝ))) / 2) := by
      have : (0 : ℝ) < Real.sqrt (l : ℝ) := by positivity
      have h1 : (1 / 4 : ℝ) * ((1 / (2 * Real.sqrt (l : ℝ))) / 2) =
          1 / (16 * Real.sqrt (l : ℝ)) := by ring
      rw [h1]
      gcongr
      norm_num
    linarith
  · -- Case 1 (`main.tex:257-269`): all `y_j` undefined
    push Not at hfix
    have hpy : ∀ i : Fin (2 * l + 1), p ⟨n + i.val, by dsimp [buildL]; omega⟩ = none := fun i => by
      cases hpi : p ⟨n + i.val, by dsimp [buildL]; omega⟩ with
      | none => rfl
      | some b =>
        cases b
        · exact absurd hpi (hp _)
        · exact absurd hpi (hfix i)
    let α : ℕ → Bool := fun v =>
      if h : v < n then decide (p ⟨v, by dsimp [buildL]; omega⟩ = none) else false
    have hunsat : (φ.length : ℝ) / 2 ≤ (φ.countP fun c => !evalOneInClause α c : ℝ) := by
      have hsat_mul : (countSatOneIn φ α : ℝ) ≤ (1 / 2 : ℝ) * (φ.length : ℝ) :=
        (satFracOneIn_le_iff hφ α (1 / 2)).1 (hsnd α)
      have htotR : (countSatOneIn φ α : ℝ) +
          (φ.countP (fun c => !evalOneInClause α c) : ℝ) = (φ.length : ℝ) := by
        exact_mod_cast countSatOneIn_add_countP_not φ α
      linarith
    -- Every unsatisfied clause `c_idx` (at index `idx < φ.length`) has `evalProb ≤ 5 / 8`
    have hbad_idx : ∀ (idx : ℕ) (hidx : idx < φ.length),
        evalOneInClause α (φ[idx]'hidx) = false →
        evalProb (toFinTree (n + 2 * l + 2)
          (clauseTreeAux (φ[idx]'hidx) (n + 2 * l + 1) 0)) p ≤ 5 / 8 := by
      intro idx hidx hfalse
      have hc := List.getElem_mem hidx
      refine evalProb_clauseTreeAux_bad_of_ne_one _ (n + 2 * l + 1) (hk _ hc).2
        (fun v hv => by have := mem_clause_lt_numVarsOf hc hv; dsimp [buildL]; omega)
        (by dsimp [buildL]; omega)
        (fun h => by have := mem_clause_lt_numVarsOf hc h; omega) p hp ?_
      intro h1
      have hcnt : (φ[idx]'hidx).countP α = 1 := by
        rw [← h1]
        refine List.countP_congr fun v hv => ?_
        have hvn : v < n := mem_clause_lt_numVarsOf hc hv
        have hvN : v < (buildL φ).numVars := by dsimp [buildL]; omega
        simp [α, hvn, hvN]
      exact (evalOneInClause_eq_false_iff α _).1 hfalse hcnt
    -- Bound each `w` by `3/4` if fat, `5/8` if fat with unsatisfied `idx < φ.length`, `1` if thin
    let BadWord (w : Fin (2 * l + 1) → Bool) : Prop :=
      l + 1 ≤ (Finset.univ.filter fun i => w i = true).card ∧
      ∃ h : (List.finRange (2 * l + 1)).foldl
          (fun acc i => if i.val = 0 then 0 else 2 * acc + if w i =
            w ⟨0, by omega⟩ then 0 else 1) 0 <
          φ.length,
        evalOneInClause α (φ[(List.finRange (2 * l + 1)).foldl
          (fun acc i => if i.val = 0 then 0 else 2 * acc + if w i =
            w ⟨0, by omega⟩ then 0 else 1) 0]'h) = false
    have hterm_le : ∀ w : Fin (2 * l + 1) → Bool,
        let idx := (List.finRange (2 * l + 1)).foldl
          (fun acc i => if i.val = 0 then 0 else 2 * acc + if w i = w ⟨0, by omega⟩ then 0 else 1) 0
        (∏ i : Fin (2 * l + 1),
          (match p ⟨n + i.val, by dsimp [buildL]; omega⟩ with
           | some true => if w i then (1 : ℝ) else 0
           | some false => if w i then 0 else 1
           | none => 1 / 2)) *
        (if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then
          evalProb (toFinTree (n + 2 * l + 2)
            (clauseTreeAux (if idx < φ.length then φ.getD idx [] else φ.getD 0 [])
              (n + 2 * l + 1) 0)) p
         else 1) ≤
        ((1 / 2 : ℝ) ^ (2 * l + 1)) *
        ((if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (3 / 4 : ℝ) else 1) -
         (if BadWord w then (1 / 8 : ℝ) else 0)) := by
      intro w
      dsimp only
      simp_rw [hpy]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hbw : BadWord w
      · rw [ite_eq_left hbw]
        obtain ⟨hfat, hlt, hfalse⟩ := hbw
        simp only [hfat, hlt, ↓reduceIte, list_getD_eq _ _ hlt]
        linarith [hbad_idx _ hlt hfalse]
      · simp only [hbw, ↓reduceIte, sub_zero]
        by_cases hfat : l + 1 ≤ (Finset.univ.filter fun i => w i = true).card
        · simp only [hfat, ↓reduceIte]
          split_ifs with hlt
          · rw [list_getD_eq _ _ hlt]
            exact evalProb_clauseTreeAux_le_three_fourths _ _ (hk _ (List.getElem_mem hlt)).2
              (fun v hv => by have :=
                mem_clause_lt_numVarsOf (List.getElem_mem hlt) hv; dsimp [buildL]; omega)
              (by dsimp [buildL]; omega) (fun h => by
                have := mem_clause_lt_numVarsOf (List.getElem_mem hlt) h; omega) p hp
          · have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
            rw [list_getD_eq _ _ h0]
            exact evalProb_clauseTreeAux_le_three_fourths _ _ (hk _ (List.getElem_mem h0)).2
              (fun v hv => by have :=
                mem_clause_lt_numVarsOf (List.getElem_mem h0) hv; dsimp [buildL]; omega)
              (by dsimp [buildL]; omega) (fun h => by
                have := mem_clause_lt_numVarsOf (List.getElem_mem h0) h; omega) p hp
        · simp only [hfat, ↓reduceIte, le_refl]
    dsimp only
    refine (Finset.sum_le_sum fun w _ => hterm_le w).trans ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    -- Count of `BadWord` is at least `φ.countP (fun c => !evalOneInClause α c)`
    have hbad_card : φ.countP (fun c => !evalOneInClause α c) ≤
        (Finset.univ.filter BadWord).card := by
      have hcnt_idx : φ.countP (fun c => !evalOneInClause α c) =
          (Finset.univ.filter fun idx : Fin φ.length =>
            evalOneInClause α (φ[idx.val]'idx.isLt) = false).card := by
        rw [List.countP_eq_length_filter]
        have hlen : (φ.filter fun c => !evalOneInClause α c).length =
            ((List.finRange φ.length).filter fun idx =>
              !evalOneInClause α (φ[idx.val]'idx.isLt)).length := by
          have : φ = (List.finRange φ.length).map fun idx => φ[idx.val]'idx.isLt := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
          conv_lhs => rw [this]
          rw [List.filter_map, List.length_map]; rfl
        rw [hlen, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
          List.toFinset_filter]
        congr 1; ext idx; simp
      rw [hcnt_idx]
      have hφ_le := length_le_two_pow_paramL φ
      refine Finset.card_le_card_of_injOn
        (fun idx : Fin φ.length =>
          (exists_fat_word_with_idx l idx.val (lt_of_lt_of_le idx.isLt hφ_le)).choose)
        (fun idx hidx => ?_) (fun idx₁ h1 idx₂ h2 heq => ?_)
      · have hspec :=
        (exists_fat_word_with_idx l idx.val (lt_of_lt_of_le idx.isLt hφ_le)).choose_spec
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec.1, by rw [hspec.2]; exact idx.isLt, ?_⟩
        simp only [hspec.2]
        exact (Finset.mem_filter.1 hidx).2
      · have h1s :=
          (exists_fat_word_with_idx l idx₁.val (lt_of_lt_of_le idx₁.isLt hφ_le)).choose_spec
        have h2s :=
          (exists_fat_word_with_idx l idx₂.val (lt_of_lt_of_le idx₂.isLt hφ_le)).choose_spec
        apply Fin.ext
        dsimp only at heq
        rw [← h1s.2, ← h2s.2, heq]
    have hcard_fat : (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
        l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card = 2 ^ (2 * l) := by
      have hbij : (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
          l + 1 ≤ (Finset.univ.filter fun i => w i = true).card).card =
          (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
            ¬(l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)).card := by
        refine Finset.card_bij (fun w _ => fun i => !w i) (fun w hw => ?_)
          (fun w₁ _ w₂ _ h => funext fun i => by
            have := congrFun h i; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all)
          (fun w hw => ⟨fun i => !w i, ?_, funext fun i => by simp⟩)
        · have h1 := (Finset.mem_filter.1 hw).2
          have hcomp : (Finset.univ.filter fun i : Fin (2 * l + 1) => (!w i) = true) =
              (Finset.univ.filter fun i => w i = true)ᶜ := by ext i; simp
          have hsum := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin (2 * l +
            1) => w i = true)
          rw [Fintype.card_fin] at hsum
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hcomp]; omega
        · have h1 := (Finset.mem_filter.1 hw).2
          have hcomp : (Finset.univ.filter fun i : Fin (2 * l + 1) => (!w i) = true) =
              (Finset.univ.filter fun i => w i = true)ᶜ := by ext i; simp
          have hsum := Finset.card_add_card_compl (Finset.univ.filter fun i : Fin (2 * l +
            1) => w i = true)
          rw [Fintype.card_fin] at hsum
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hcomp]; omega
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun w : Fin (2 * l + 1) → Bool => l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at htot
      omega
    have hsum_base : (∑ w : Fin (2 * l + 1) → Bool,
        if l + 1 ≤ (Finset.univ.filter fun i => w i = true).card then (3 / 4 : ℝ) else 1) =
        (2 : ℝ) ^ (2 * l) * (7 / 4) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hcard_fat, show (Finset.univ.filter fun w : Fin (2 * l + 1) → Bool =>
          ¬(l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)).card = 2 ^ (2 * l) by
          have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun w : Fin (2 * l + 1) →
              Bool => l + 1 ≤ (Finset.univ.filter fun i => w i = true).card)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ,
            hcard_fat] at htot; omega]
      push_cast; ring
    have hsum_bad : (∑ w : Fin (2 * l + 1) → Bool, if BadWord w then (1 / 8 : ℝ) else 0) =
        ((Finset.univ.filter BadWord).card : ℝ) * (1 / 8) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_base, hsum_bad]
    have hpow : ((1 / 2 : ℝ) ^ (2 * l + 1)) * (2 : ℝ) ^ (2 * l) = 1 / 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have hrew : (1 / 2 : ℝ) ^ (2 * l + 1) * ((2 : ℝ) ^ (2 * l) * (7 / 4) -
        ((Finset.univ.filter BadWord).card : ℝ) * (1 / 8)) =
        7 / 8 - ((Finset.univ.filter BadWord).card : ℝ) / (16 * (2 : ℝ) ^ (2 * l)) := by
      have h1 : (1 / 2 : ℝ) ^ (2 * l + 1) = 1 / (2 * (2 : ℝ) ^ (2 * l)) := by
        rw [pow_succ', one_div_pow]; ring
      rw [h1]
      have hne : (2 : ℝ) ^ (2 * l) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]
    have h4m : (2 : ℝ) ^ (2 * l) ≤ 4 * (φ.length : ℝ) := by
      exact_mod_cast two_pow_paramL_le φ hφ
    have hbcR : (φ.length : ℝ) / 2 ≤ ((Finset.univ.filter BadWord).card : ℝ) :=
      hunsat.trans (Nat.cast_le.2 hbad_card)
    have hgap : (1 : ℝ) / 128 ≤
      ((Finset.univ.filter BadWord).card : ℝ) / (16 * (2 : ℝ) ^ (2 * l)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (l : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl1)
    have hgap2 : 1 / (128 * Real.sqrt (l : ℝ)) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith


/-- Every variable queried in `buildLTreeAux` at the root is `< (buildL φ).numVars`. -/
theorem queriesSet_buildL_lt {φ : OneInEKHS} (hφ : φ ≠ []) :
    ∀ v ∈ queriesSet (buildLTreeAux φ (numVarsOf φ) (paramL φ) (2 * paramL φ + 1) 0 false 0),
      v < (buildL φ).numVars := by
  let B := (buildL φ).numVars
  let l := paramL φ
  have haux : ∀ (r : ℕ) (hr : r ≤ 2 * l + 1) (o : ℕ) (fb : Bool) (ix : ℕ) (v : ℕ),
      v ∈ queriesSet (buildLTreeAux φ (numVarsOf φ) l r o fb ix) → v < B := by
    intro r
    induction r with
    | zero =>
      intro _ o fb ix v hv
      simp only [buildLTreeAux] at hv
      split_ifs at hv with ho hix
      · simp at hv
      · rw [queriesSet_clauseTreeAux] at hv
        simp only [Finset.mem_insert, List.mem_toFinset] at hv
        rcases hv with rfl | hvc
        · dsimp [B, buildL]; omega
        · rw [list_getD_eq _ _ hix] at hvc
          have := mem_clause_lt_numVarsOf (List.getElem_mem hix) hvc
          dsimp [B, buildL]; omega
      · rw [queriesSet_clauseTreeAux] at hv
        simp only [Finset.mem_insert, List.mem_toFinset] at hv
        rcases hv with rfl | hvc
        · dsimp [B, buildL]; omega
        · have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
          rw [list_getD_eq _ _ h0] at hvc
          have := mem_clause_lt_numVarsOf (List.getElem_mem h0) hvc
          dsimp [B, buildL]; omega
    | succ r ihr =>
      intro hr o fb ix v hv
      simp only [buildLTreeAux] at hv
      split_ifs at hv <;>
        · simp only [queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | h0 | h1
          · dsimp [B, buildL]; omega
          · exact ihr (by omega) _ _ _ v h0
          · exact ihr (by omega) _ _ _ v h1
  exact haux (2 * l + 1) le_rfl 0 false 0

/-- The base decision tree `(buildL φ).tree` is read-once when every clause has distinct
variables. -/
theorem isReadOnce_buildL {k : ℕ} {φ : OneInEKHS} (hφ : φ ≠ []) (hk : IsExactKHS k φ) :
    IsReadOnce (buildL φ).tree := by
  let B := (buildL φ).numVars
  let l := paramL φ
  have haux : ∀ (r : ℕ) (hr : r ≤ 2 * l + 1) (o : ℕ) (fb : Bool) (ix : ℕ),
      IsReadOnce (toFinTree B (buildLTreeAux φ (numVarsOf φ) l r o fb ix)) := by
    intro r
    induction r with
    | zero =>
      intro _ o fb ix
      simp only [buildLTreeAux]
      split_ifs with ho hix
      · simp
      · refine isReadOnce_toFinTree_clauseTreeAux _ _ _ ?_ ?_
        · rw [list_getD_eq _ _ hix]; exact (hk _ (List.getElem_mem hix)).2
        · rw [list_getD_eq _ _ hix]
          exact fun h => by have := mem_clause_lt_numVarsOf (List.getElem_mem hix) h; omega
      · have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
        refine isReadOnce_toFinTree_clauseTreeAux _ _ _ ?_ ?_
        · rw [list_getD_eq _ _ h0]; exact (hk _ (List.getElem_mem h0)).2
        · rw [list_getD_eq _ _ h0]
          exact fun h => by have := mem_clause_lt_numVarsOf (List.getElem_mem h0) h; omega
    | succ r ihr =>
      intro hr o fb ix
      have hq : ∀ (r' : ℕ) (hr' : r' ≤ 2 * l + 1) (o' : ℕ) (fb' : Bool) (ix' : ℕ) (v : ℕ),
          v ∈ queriesSet (buildLTreeAux φ (numVarsOf φ) l r' o' fb' ix') →
            v < numVarsOf φ ∨ v = numVarsOf φ + 2 * l + 1 ∨
              (numVarsOf φ + (2 * l + 1 - r') ≤ v ∧ v < numVarsOf φ + 2 * l + 1) := by
        intro r'
        induction r' with
        | zero =>
          intro _ o' fb' ix' v hv
          simp only [buildLTreeAux] at hv
          split_ifs at hv with ho' hix'
          · simp at hv
          · rw [queriesSet_clauseTreeAux] at hv
            simp only [Finset.mem_insert, List.mem_toFinset] at hv
            rcases hv with rfl | hvc
            · right; left; rfl
            · left; rw [list_getD_eq _ _ hix'] at hvc
              exact mem_clause_lt_numVarsOf (List.getElem_mem hix') hvc
          · rw [queriesSet_clauseTreeAux] at hv
            simp only [Finset.mem_insert, List.mem_toFinset] at hv
            rcases hv with rfl | hvc
            · right; left; rfl
            · left; have h0 : 0 < φ.length := List.length_pos_of_ne_nil hφ
              rw [list_getD_eq _ _ h0] at hvc
              exact mem_clause_lt_numVarsOf (List.getElem_mem h0) hvc
        | succ r' ihr' =>
          intro hr' o' fb' ix' v hv
          simp only [buildLTreeAux] at hv
          split_ifs at hv <;>
            · simp only [queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
              rcases hv with rfl | h0 | h1
              · right; right; omega
              · rcases ihr' (by omega) _ _ _ v h0 with h | h | ⟨h1', h2'⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨by omega, h2'⟩)
              · rcases ihr' (by omega) _ _ _ v h1 with h | h | ⟨h1', h2'⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨by omega, h2'⟩)
      have hnot : ∀ o' fb' ix',
          (⟨numVarsOf φ + (2 * l + 1 - (r + 1)), by dsimp [B, buildL]; omega⟩ : Fin B) ∉
            queriesSet (toFinTree B (buildLTreeAux φ (numVarsOf φ) l r o' fb' ix')) := by
        intro o' fb' ix' hm
        have hm' := mem_queriesSet_toFinTree_val hm
        dsimp only at hm'
        rcases hq r (by omega) o' fb' ix' _ hm' with h | h | ⟨h1, _⟩ <;> omega
      simp only [buildLTreeAux]
      split_ifs <;>
        · simp only [toFinTree_node,
            show numVarsOf φ + (2 * l + 1 - (r + 1)) < B by dsimp [B, buildL]; omega,
            ↓reduceDIte]
          exact IsReadOnce.node (hnot _ _ _) (hnot _ _ _) (ihr (by omega) _ _ _)
            (ihr (by omega) _ _ _)
  exact haux (2 * l + 1) le_rfl 0 false 0

end Papers.arxiv_2304_02781
