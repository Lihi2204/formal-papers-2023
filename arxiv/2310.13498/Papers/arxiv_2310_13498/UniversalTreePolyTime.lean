module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Papers.arxiv_2310_13498.ParityGameProgress
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Universal-Tree Operations

Provides multi-tape Turing machine `ComputableInPolyTime` certificates for the Jurdziński–Lazić
(2017) succinct universal-tree operations (`bitStrCmp`, `utCmp`, `utOptLeBool`, `utOptMin`,
`utOptMax`, `utOptMinList`, `utOptMaxList`, `minUTree`, `bitsSum`, `stripTrailingTrues`,
`succBitStr`, `succUTree`, and `liftVal`) under standard binary/unary/framed encodings.

## Main definitions

* `Papers.arxiv_2310_13498.encUTOpt`: encoding of optional universal-tree leaves
  `Option (List (List Bool))` via `encOption (encList encBits)`.

## Main results

* `Papers.arxiv_2310_13498.poly_minUTree`, `Papers.arxiv_2310_13498.poly_utOptMinList`,
  `Papers.arxiv_2310_13498.poly_utOptMaxList`, `Papers.arxiv_2310_13498.poly_liftVal`:
  polynomial-time certificates consumed by `ParityGameSolver`.
-/

public section

open Turing.MultiTapeTM

namespace Papers.arxiv_2310_13498

/-- Encoding of optional universal-tree leaves `Option (List (List Bool))`. -/
abbrev encUTOpt : Option (List (List Bool)) ↪ List Bool :=
  encOption (encList encBits)

private def encOrdering : Ordering ↪ List Bool :=
  ⟨fun o ↦ match o with
    | .lt => [false, false]
    | .eq => [false, true]
    | .gt => [true, false], by
    intro a b h; cases a <;> cases b <;> simp_all⟩

private theorem encOrdering_length (o : Ordering) : (encOrdering o).length = 2 := by
  cases o <;> rfl

private theorem poly_ordering_eq_eq :
    ComputableInPolyTime (fun o : Ordering ↦ o == .eq) encOrdering encBool :=
  ComputableInPolyTime.of_finite _

private theorem poly_ordering_ne_eq :
    ComputableInPolyTime (fun o : Ordering ↦ o != .eq) encOrdering encBool :=
  ComputableInPolyTime.of_finite _

private theorem poly_ordering_ne_gt :
    ComputableInPolyTime (fun o : Ordering ↦ decide (o ≠ .gt)) encOrdering encBool :=
  ComputableInPolyTime.of_finite _

private theorem poly_bitPairCmp :
    ComputableInPolyTime
      (fun p : Bool × Bool ↦
        match p.1, p.2 with
        | false, true => Ordering.lt
        | true, false => Ordering.gt
        | _, _ => Ordering.eq)
      (encPair encBool encBool) encOrdering :=
  ComputableInPolyTime.of_finite _

private theorem foldl_const_of_ne_eq {α : Type*} (l : List α) (f : α → Ordering) (acc : Ordering)
    (h : acc ≠ .eq) :
    l.foldl (fun a x ↦ if a == .eq then f x else a) acc = acc := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, show (acc == .eq) = false from beq_false_of_ne h,
      Bool.false_eq_true, ↓reduceIte]
    exact ih

private def bitStrCmpFold (s t : List Bool) : Ordering :=
  let acc := (List.range (min s.length t.length)).foldl (fun acc i ↦
    if acc == .eq then
      match s.getD i false, t.getD i false with
      | false, true => .lt
      | true, false => .gt
      | _, _ => .eq
    else acc) .eq
  if acc != .eq then acc
  else if decide (s.length < t.length) then (if t.getD s.length false then .lt else .gt)
  else if decide (t.length < s.length) then (if s.getD t.length false then .gt else .lt)
  else .eq

private theorem bitStrCmpFold_eq (s t : List Bool) : bitStrCmpFold s t = bitStrCmp s t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs => cases b <;> simp [bitStrCmpFold]
  | cons a as ih =>
    cases t with
    | nil => cases a <;> simp [bitStrCmpFold]
    | cons b bs =>
      unfold bitStrCmpFold
      have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by
        simp
      rw [hmin, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [beq_self_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      cases a <;> cases b
      · simpa [bitStrCmpFold, bitStrCmp_cons_same, Nat.succ_lt_succ_iff] using ih bs
      · rw [foldl_const_of_ne_eq _ _ .lt (by decide)]; rfl
      · rw [foldl_const_of_ne_eq _ _ .gt (by decide)]; rfl
      · simpa [bitStrCmpFold, bitStrCmp_cons_same, Nat.succ_lt_succ_iff] using ih bs

private theorem poly_bitStrCmp :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ bitStrCmp p.1 p.2)
      (encPair encBits encBits) encOrdering := by
  have hacc : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦
        (List.range (min p.1.length p.2.length)).foldl (fun acc i ↦
          if acc == .eq then
            match p.1.getD i false, p.2.getD i false with
            | false, true => Ordering.lt
            | true, false => Ordering.gt
            | _, _ => Ordering.eq
          else acc) Ordering.eq)
      (encPair encBits encBits) encOrdering := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encOrdering) (encP := encPair encBits encBits)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_min.comp
          ((ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd _ _)))))
      (ComputableInPolyTime.const Ordering.eq)
      ?_ (B := fun _ ↦ 2) (PolyBounded.const 2) (fun _ _ _ ↦ by rw [encOrdering_length])
    have hp := ComputableInPolyTime.fst (encPair (encPair encBits encBits) encOrdering) encUnary
    have hi := ComputableInPolyTime.snd (encPair (encPair encBits encBits) encOrdering) encUnary
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hp.fst'.fst' hi false
    have hb2 := ComputableInPolyTime.bitsGetDWithInput hp.fst'.snd' hi false
    exact ComputableInPolyTime.ite'
      (poly_ordering_eq_eq.comp hp.snd')
      (poly_bitPairCmp.comp (hb1.prod hb2))
      hp.snd'
  have hfold : ComputableInPolyTime (fun p : List Bool × List Bool ↦ bitStrCmpFold p.1 p.2)
      (encPair encBits encBits) encOrdering := by
    have hlt1 := ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst encBits encBits))
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encBits encBits))
    have hlt2 := ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encBits encBits))
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst encBits encBits))
    have htb := ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd encBits encBits)
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst encBits encBits)) false
    have hsb := ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encBits)
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encBits encBits)) false
    exact ComputableInPolyTime.ite' (poly_ordering_ne_eq.comp hacc) hacc
      (ComputableInPolyTime.ite' hlt1
        (ComputableInPolyTime.ite' htb (ComputableInPolyTime.const Ordering.lt)
          (ComputableInPolyTime.const Ordering.gt))
        (ComputableInPolyTime.ite' hlt2
          (ComputableInPolyTime.ite' hsb (ComputableInPolyTime.const Ordering.gt)
            (ComputableInPolyTime.const Ordering.lt))
          (ComputableInPolyTime.const Ordering.eq)))
  exact hfold.of_enc_eq fun p ↦ congrArg encOrdering (bitStrCmpFold_eq p.1 p.2).symm

private def utCmpFold (u v : List (List Bool)) : Ordering :=
  let acc := (List.range (min u.length v.length)).foldl (fun acc i ↦
    if acc == .eq then bitStrCmp (u.getD i []) (v.getD i []) else acc) .eq
  if acc != .eq then acc
  else if decide (u.length < v.length) then .lt
  else if decide (v.length < u.length) then .gt
  else .eq

private theorem utCmpFold_eq (u v : List (List Bool)) : utCmpFold u v = utCmp u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [utCmpFold]
  | cons s ss ih =>
    cases v with
    | nil => simp [utCmpFold]
    | cons t ts =>
      unfold utCmpFold
      have hmin : min (s :: ss).length (t :: ts).length = min ss.length ts.length + 1 := by
        simp
      rw [hmin, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [beq_self_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        utCmp_cons_cons]
      cases hst : bitStrCmp s t with
      | lt => rw [foldl_const_of_ne_eq _ _ .lt (by decide)]; rfl
      | eq => simpa [utCmpFold, Nat.succ_lt_succ_iff] using ih ts
      | gt => rw [foldl_const_of_ne_eq _ _ .gt (by decide)]; rfl

private theorem poly_utCmp :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) ↦ utCmp p.1 p.2)
      (encPair (encList encBits) (encList encBits)) encOrdering := by
  have hacc : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) ↦
        (List.range (min p.1.length p.2.length)).foldl (fun acc i ↦
          if acc == .eq then bitStrCmp (p.1.getD i []) (p.2.getD i []) else acc) .eq)
      (encPair (encList encBits) (encList encBits)) encOrdering := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encOrdering) (encP := encPair (encList encBits) (encList encBits))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_min.comp
          (((ComputableInPolyTime.length_list encBits).comp
              (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.length_list encBits).comp
              (ComputableInPolyTime.snd _ _)))))
      (ComputableInPolyTime.const Ordering.eq)
      ?_ (B := fun _ ↦ 2) (PolyBounded.const 2) (fun _ _ _ ↦ by rw [encOrdering_length])
    have hp := ComputableInPolyTime.fst
      (encPair (encPair (encList encBits) (encList encBits)) encOrdering) encUnary
    have hi := ComputableInPolyTime.snd
      (encPair (encPair (encList encBits) (encList encBits)) encOrdering) encUnary
    have hu := ComputableInPolyTime.listGetDWithInput hp.fst'.fst' hi []
    have hv := ComputableInPolyTime.listGetDWithInput hp.fst'.snd' hi []
    exact ComputableInPolyTime.ite'
      (poly_ordering_eq_eq.comp hp.snd')
      (poly_bitStrCmp.comp (hu.prod hv))
      hp.snd'
  have hfold : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) ↦ utCmpFold p.1 p.2)
      (encPair (encList encBits) (encList encBits)) encOrdering := by
    have hlt1 := ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.fst (encList encBits) (encList encBits)))
      ((ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.snd (encList encBits) (encList encBits)))
    have hlt2 := ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.snd (encList encBits) (encList encBits)))
      ((ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.fst (encList encBits) (encList encBits)))
    exact ComputableInPolyTime.ite' (poly_ordering_ne_eq.comp hacc) hacc
      (ComputableInPolyTime.ite' hlt1 (ComputableInPolyTime.const Ordering.lt)
        (ComputableInPolyTime.ite' hlt2 (ComputableInPolyTime.const Ordering.gt)
          (ComputableInPolyTime.const Ordering.eq)))
  exact hfold.of_enc_eq fun p ↦ congrArg encOrdering (utCmpFold_eq p.1 p.2).symm

/-- `utOptLeBool` is computable in polynomial time. -/
theorem poly_utOptLeBool :
    ComputableInPolyTime
      (fun p : Option (List (List Bool)) × Option (List (List Bool)) ↦ utOptLeBool p.1 p.2)
      (encPair encUTOpt encUTOpt) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : Option (List (List Bool)) × Option (List (List Bool)) ↦
        p.1.elim (p.2.elim true fun _ ↦ false)
          (fun u ↦ p.2.elim true fun v ↦ decide (utCmp u v ≠ .gt)))
      (encPair encUTOpt encUTOpt) encBool := by
    refine ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.fst encUTOpt encUTOpt)
      (ComputableInPolyTime.optionElimWithInput (ComputableInPolyTime.snd encUTOpt encUTOpt)
        (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)) ?_
    have hp := ComputableInPolyTime.fst (encPair encUTOpt encUTOpt) (encList encBits)
    have hu := ComputableInPolyTime.snd (encPair encUTOpt encUTOpt) (encList encBits)
    refine ComputableInPolyTime.optionElimWithInput hp.snd' (ComputableInPolyTime.const true) ?_
    have hq := ComputableInPolyTime.fst
      (encPair (encPair encUTOpt encUTOpt) (encList encBits)) (encList encBits)
    have hv := ComputableInPolyTime.snd
      (encPair (encPair encUTOpt encUTOpt) (encList encBits)) (encList encBits)
    exact poly_ordering_ne_gt.comp (poly_utCmp.comp (hq.snd'.prod hv))
  exact h1.of_enc_eq fun p ↦ by rcases p with ⟨_ | u, _ | v⟩ <;> rfl

/-- `utOptMin` is computable in polynomial time. -/
theorem poly_utOptMin :
    ComputableInPolyTime
      (fun p : Option (List (List Bool)) × Option (List (List Bool)) ↦ utOptMin p.1 p.2)
      (encPair encUTOpt encUTOpt) encUTOpt :=
  ComputableInPolyTime.ite' poly_utOptLeBool
    (ComputableInPolyTime.fst encUTOpt encUTOpt)
    (ComputableInPolyTime.snd encUTOpt encUTOpt)

/-- `utOptMax` is computable in polynomial time. -/
theorem poly_utOptMax :
    ComputableInPolyTime
      (fun p : Option (List (List Bool)) × Option (List (List Bool)) ↦ utOptMax p.1 p.2)
      (encPair encUTOpt encUTOpt) encUTOpt :=
  ComputableInPolyTime.ite' poly_utOptLeBool
    (ComputableInPolyTime.snd encUTOpt encUTOpt)
    (ComputableInPolyTime.fst encUTOpt encUTOpt)

private theorem poly_replicateFalse :
    ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false) encUnary encBits := by
  have hfold : ComputableInPolyTime
      (fun n : ℕ ↦ (List.replicate n true).foldl (fun acc _ ↦ false :: acc) [])
      encUnary encBits :=
    ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBits)
      (ComputableInPolyTime.of_eq fun _ ↦ rfl) (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
        (ComputableInPolyTime.fst encBits encBool))
      (B := fun n ↦ n)
      (PolyBounded.of_forall_le 1 1 fun n ↦ by simp [encUnary_apply])
      (fun n i _ ↦ by
        have hlen : ∀ (l : List Bool) (acc : List Bool),
            (l.foldl (fun a _ ↦ false :: a) acc).length = acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons _ ls ih => intro acc; rw [List.foldl_cons, ih]; simp; omega
        simp only [encBits_apply, hlen, List.length_nil, Nat.zero_add, List.length_take,
          List.length_replicate]
        exact min_le_right _ _)
  refine hfold.of_enc_eq fun n ↦ ?_
  have haux : ∀ k (acc : List Bool),
      (List.replicate k true).foldl (fun a _ ↦ false :: a) acc = List.replicate k false ++ acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons, ih]
      have : List.replicate k false ++ false :: acc =
          (List.replicate k false ++ [false]) ++ acc := by simp
      rw [this, ← List.replicate_succ', List.replicate_succ]
  have h0 := haux n []
  simp only [List.append_nil] at h0
  exact congrArg encBits h0.symm

/-- `minUTree` is computable in polynomial time. -/
theorem poly_minUTree :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ minUTree p.1 p.2)
      (encPair encUnary encUnary) (encList encBits) := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        if p.1 == 0 then ([] : List (List Bool))
        else List.replicate p.2 false :: List.replicate (p.1 - 1) [])
      (encPair encUnary encUnary) (encList encBits) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.fst encUnary encUnary)
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.cons'
        (poly_replicateFalse.comp (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst encUnary encUnary)
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const [])))
  exact h1.of_enc_eq fun p ↦ by rcases p with ⟨h, b⟩; cases h <;> rfl

/-- `bitsSum` is computable in polynomial time. -/
theorem poly_bitsSum :
    ComputableInPolyTime bitsSum (encList encBits) encUnary := by
  have hfold : ComputableInPolyTime
      (fun t : List (List Bool) ↦ t.foldl (fun acc s ↦ acc + s.length) 0)
      (encList encBits) encUnary := by
    refine ComputableInPolyTime.foldl' (encA := encBits) (encL := encList encBits)
      (encB := encUnary) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encBits)
        (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)))
      (B := fun t ↦ (encList encBits t).length)
      (PolyBounded.of_forall_le 1 1 fun t ↦ by simp) ?_
    intro t i _
    have hsum_le : ∀ (l : List (List Bool)) (a : ℕ),
        l.foldl (fun acc s ↦ acc + s.length) a ≤ a + (encList encBits l).length := by
      intro l; induction l with
      | nil => intro a; simp
      | cons s ls ih =>
        intro a
        have h1 := ih (a + s.length)
        simp only [List.foldl_cons, encList_cons, List.length_append, length_frame,
          encBits_apply] at h1 ⊢
        omega
    have h1 := hsum_le (t.take i) 0
    have h2 : (encList encBits (t.take i)).length ≤ (encList encBits t).length :=
      length_encList_sublist encBits (List.take_sublist i t)
    simp only [encUnary_apply, List.length_replicate]
    omega
  refine hfold.of_enc_eq fun t ↦ congrArg encUnary ?_
  have haux : ∀ (l : List (List Bool)) (a : ℕ),
      l.foldl (fun acc s ↦ acc + s.length) a = a + bitsSum l := by
    intro l; induction l with
    | nil => intro a; simp
    | cons s ls ih => intro a; simp [bitsSum_cons, ih]; omega
  simpa using (haux t 0).symm

private theorem utOptMinList_eq_foldl_rev (l : List (Option (List (List Bool)))) :
    utOptMinList l = l.reverse.foldl (fun acc x ↦ utOptMin x acc) none := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem utOptMaxList_eq_foldl_rev (h b : ℕ) (l : List (Option (List (List Bool)))) :
    utOptMaxList h b l = l.reverse.foldl (fun acc x ↦ utOptMax x acc) (some (minUTree h b)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- `utOptMinList` is computable in polynomial time. -/
theorem poly_utOptMinList :
    ComputableInPolyTime utOptMinList (encList encUTOpt) encUTOpt := by
  have hfold : ComputableInPolyTime
      (fun l : List (Option (List (List Bool))) ↦
        l.reverse.foldl (fun acc x ↦ utOptMin x acc) none)
      (encList encUTOpt) encUTOpt := by
    refine ComputableInPolyTime.foldl' (encA := encUTOpt) (encL := encList encUTOpt)
      (encB := encUTOpt)
      (ComputableInPolyTime.listReverse encUTOpt) (ComputableInPolyTime.const none)
      (poly_utOptMin.comp
        ((ComputableInPolyTime.snd encUTOpt encUTOpt).prod
          (ComputableInPolyTime.fst encUTOpt encUTOpt)))
      (B := fun l ↦ (encList encUTOpt l).length)
      (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) ?_
    intro l i _
    have hmem : ∀ (xs : List (Option (List (List Bool)))) (a : Option (List (List Bool))),
        xs.foldl (fun acc x ↦ utOptMin x acc) a = a ∨
          xs.foldl (fun acc x ↦ utOptMin x acc) a ∈ xs := by
      intro xs; induction xs with
      | nil => intro a; exact Or.inl rfl
      | cons y ys ih =>
        intro a
        simp only [List.foldl_cons]
        rcases ih (utOptMin y a) with h1 | h2
        · rw [h1]
          rcases utOptMin_eq_left_or_right y a with hEq | hEq <;> rw [hEq]
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h2)
    rcases hmem (l.reverse.take i) none with h1 | h2
    · rw [h1]; simp [encUTOpt]
    · have hl : (l.reverse.take i).foldl (fun acc x ↦ utOptMin x acc) none ∈ l :=
        List.mem_reverse.mp (List.mem_of_mem_take h2)
      exact SizedListEncoding.length_elem_le (encA := encUTOpt) (encL := encList encUTOpt) l _ hl
  exact hfold.of_enc_eq fun l ↦ congrArg encUTOpt (utOptMinList_eq_foldl_rev l)

/-- `utOptMaxList` is computable in polynomial time. -/
theorem poly_utOptMaxList :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Option (List (List Bool))) ↦ utOptMaxList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encUTOpt)) encUTOpt := by
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Option (List (List Bool))) ↦ some (minUTree p.1.1 p.1.2))
      (encPair (encPair encUnary encUnary) (encList encUTOpt)) encUTOpt :=
    (ComputableInPolyTime.optionSome (encList encBits)).comp
      (poly_minUTree.comp (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encUTOpt)))
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Option (List (List Bool))) ↦
        p.2.reverse.foldl (fun acc x ↦ utOptMax x acc) (some (minUTree p.1.1 p.1.2)))
      (encPair (encPair encUnary encUnary) (encList encUTOpt)) encUTOpt := by
    refine ComputableInPolyTime.foldl' (encA := encUTOpt) (encL := encList encUTOpt)
      (encB := encUTOpt)
      ((ComputableInPolyTime.listReverse encUTOpt).comp
        (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encUTOpt)))
      hinit
      (poly_utOptMax.comp
        ((ComputableInPolyTime.snd encUTOpt encUTOpt).prod
          (ComputableInPolyTime.fst encUTOpt encUTOpt)))
      (B := fun p ↦
        (encUTOpt (some (minUTree p.1.1 p.1.2))).length + (encList encUTOpt p.2).length)
      (hinit.polyBounded_length.add
        ((ComputableInPolyTime.snd (encPair encUnary encUnary)
          (encList encUTOpt)).polyBounded_length))
      ?_
    intro p i _
    have hmem : ∀ (xs : List (Option (List (List Bool)))) (a : Option (List (List Bool))),
        xs.foldl (fun acc x ↦ utOptMax x acc) a = a ∨
          xs.foldl (fun acc x ↦ utOptMax x acc) a ∈ xs := by
      intro xs; induction xs with
      | nil => intro a; exact Or.inl rfl
      | cons y ys ih =>
        intro a
        simp only [List.foldl_cons]
        rcases ih (utOptMax y a) with h1 | h2
        · rw [h1]
          rcases utOptMax_eq_left_or_right y a with hEq | hEq <;> rw [hEq]
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h2)
    rcases hmem (p.2.reverse.take i) (some (minUTree p.1.1 p.1.2)) with h1 | h2
    · rw [h1]; omega
    · have hl := List.mem_reverse.mp (List.mem_of_mem_take h2)
      have hle := SizedListEncoding.length_elem_le (encA := encUTOpt) (encL := encList encUTOpt)
        p.2 _ hl
      omega
  exact hfold.of_enc_eq fun p ↦ congrArg encUTOpt (utOptMaxList_eq_foldl_rev p.1.1 p.1.2 p.2)

private def stripTrailingTruesFold (s : List Bool) : Option (List Bool) :=
  let idx := (List.range s.length).foldl
    (fun acc i ↦ if !(s.getD i true) then some i else acc) none
  idx.map fun i ↦ s.take i

private theorem foldl_last_index_spec (P : ℕ → Bool) (k : ℕ) :
    match (List.range k).foldl (fun acc i ↦ if P i then some i else acc) none with
    | none => ∀ i < k, P i = false
    | some j => j < k ∧ P j = true ∧ ∀ i, j < i → i < k → P i = false := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hPk : P k = true
    · simp only [hPk, ↓reduceIte]
      exact ⟨Nat.lt_succ_self k, trivial, fun i h1 h2 ↦ by omega⟩
    · have hPkf : P k = false := Bool.eq_false_iff.mpr hPk
      simp only [hPkf, Bool.false_eq_true, ↓reduceIte]
      cases hprev : (List.range k).foldl (fun acc i ↦ if P i then some i else acc) none with
      | none =>
        rw [hprev] at ih
        intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact hPkf
        · exact ih i hlt
      | some j =>
        rw [hprev] at ih
        refine ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, fun i h1 h2 ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with rfl | hlt
        · exact hPkf
        · exact ih.2.2 i h1 hlt

private theorem stripTrailingTrues_eq_of_split (p : List Bool) (k : ℕ) :
    stripTrailingTrues (p ++ false :: List.replicate k true) = some p :=
  stripTrailingTrues_append_false_replicate p k

private theorem stripTrailingTruesFold_eq (s : List Bool) :
    stripTrailingTruesFold s = stripTrailingTrues s := by
  unfold stripTrailingTruesFold
  have hsp := foldl_last_index_spec (fun i ↦ !(s.getD i true)) s.length
  cases hidx : (List.range s.length).foldl
      (fun acc i ↦ if !(s.getD i true) then some i else acc) none with
  | none =>
    rw [hidx] at hsp
    simp only [Option.map_none]
    have hall : ∀ i (hi : i < s.length), s[i] = true := by
      intro i hi
      have h1 := hsp i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
      cases hsi : s[i] <;> simp_all
    have hs_rep : s = List.replicate s.length true :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp [hall i hi]
    rw [hs_rep]
    exact (stripTrailingTrues_replicate_true s.length).symm
  | some j =>
    rw [hidx] at hsp
    obtain ⟨hj_lt, hj_f, hj_after⟩ := hsp
    have hsj : s[j]'hj_lt = false := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt,
        Option.getD_some] at hj_f
      cases h : s[j] <;> simp_all
    have hs_eq : s = s.take j ++ false :: List.replicate (s.length - j - 1) true := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      by_cases hij : i < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = j
        · subst heq
          have h0 : i - (s.take i).length = 0 := by simp; omega
          have hc : ∀ {a b : ℕ} {l : List Bool} (ha : a < l.length) (hb : b < l.length),
              a = b → l[a]'ha = l[b]'hb := by rintro a _ _ ha hb rfl; rfl
          rw [hc _ (by simp) h0, List.getElem_cons_zero, hsj]
        · have hsucc : i - (s.take j).length = (i - j - 1) + 1 := by simp; omega
          have hc : ∀ {a b : ℕ} {l : List Bool} (ha : a < l.length) (hb : b < l.length),
              a = b → l[a]'ha = l[b]'hb := by rintro a _ _ ha hb rfl; rfl
          rw [hc _ (by simp; omega) hsucc, List.getElem_cons_succ, List.getElem_replicate]
          have h1 := hj_after i (by omega) hi1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
            Option.getD_some] at h1
          cases hsi : s[i] <;> simp_all
    conv_rhs => rw [hs_eq]
    rw [stripTrailingTrues_eq_of_split]
    rfl

private theorem poly_stripTrailingTrues :
    ComputableInPolyTime stripTrailingTrues encBits (encOption encBits) := by
  have hidx : ComputableInPolyTime
      (fun s : List Bool ↦
        (List.range s.length).foldl
          (fun acc i ↦ if !(s.getD i true) then some i else acc) none)
      encBits (encOption encUnary) := by
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × Option ℕ) × ℕ ↦
          if !(q.1.1.getD q.2 true) then some q.2 else q.1.2)
        (encPair (encPair encBits (encOption encUnary)) encUnary) (encOption encUnary) := by
      have hp := ComputableInPolyTime.fst (encPair encBits (encOption encUnary)) encUnary
      have hi := ComputableInPolyTime.snd (encPair encBits (encOption encUnary)) encUnary
      exact ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsGetDWithInput hp.fst' hi true))
        ((ComputableInPolyTime.optionSome encUnary).comp hi)
        hp.snd'
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encOption encUnary) (encP := encBits)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.const none) hstep
      (B := fun s ↦ s.length + 1)
      (PolyBounded.of_forall_le 1 1 fun s ↦ by simp [encBits_apply]) ?_
    intro s k _
    have hbound : ∀ (l : List ℕ) (acc : Option ℕ),
        (∀ x ∈ l, x ≤ s.length) → (encOption encUnary acc).length ≤ s.length + 1 →
        (encOption encUnary (l.foldl (fun a i ↦ if !(s.getD i true) then some i else a) acc)).length
          ≤ s.length + 1 := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons x xs ih =>
        intro acc hl hacc
        simp only [List.foldl_cons]
        apply ih _ (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
        split_ifs
        · simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
          have := hl x List.mem_cons_self; omega
        · exact hacc
    exact hbound _ none (fun x hx ↦ by
      have := List.mem_range.mp (List.mem_of_mem_take hx); omega) (by simp)
  have hfold : ComputableInPolyTime stripTrailingTruesFold encBits (encOption encBits) :=
    ComputableInPolyTime.optionMapWithInput hidx
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary))
  exact hfold.of_enc_eq fun s ↦ congrArg (encOption encBits) (stripTrailingTruesFold_eq s).symm

private theorem poly_succBitStr :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ succBitStr p.1 p.2)
      (encPair encUnary encBits) (encOption encBits) := by
  have hc := ComputableInPolyTime.fst encUnary encBits
  have hs := ComputableInPolyTime.snd encUnary encBits
  have h1 : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        if decide (p.2.length < p.1) then
          some (p.2 ++ true :: List.replicate (p.1 - p.2.length - 1) false)
        else stripTrailingTrues p.2)
      (encPair encUnary encBits) (encOption encBits) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.length_bits_comp hs) hc)
      ((ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsAppend hs
          (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
            (poly_replicateFalse.comp
              (ComputableInPolyTime.unary_sub'
                (ComputableInPolyTime.unary_sub' hc (ComputableInPolyTime.length_bits_comp hs))
                (ComputableInPolyTime.const 1))))))
      (poly_stripTrailingTrues.comp hs)
  exact h1.of_enc_eq fun p ↦ by
    by_cases hlt : p.2.length < p.1
    · simp [hlt, succBitStr_of_lt hlt]
    · simp [hlt, succBitStr_of_not_lt hlt]

private def succUTreeFold (b : ℕ) (t : List (List Bool)) : Option (List (List Bool)) :=
  let idx := (List.range t.length).foldl (fun acc i ↦
    if (succBitStr (b - bitsSum (t.take i)) (t.getD i [])).isSome then some i else acc) none
  idx.elim none fun i ↦
    let rem := b - bitsSum (t.take i)
    (succBitStr rem (t.getD i [])).map fun s' ↦
      t.take i ++ s' :: minUTree (t.length - i - 1) (rem - s'.length)

private theorem foldl_shift_option (P : ℕ → Bool) (l : List ℕ) (acc₀ : Option ℕ) :
    match l.foldl (fun acc j ↦ if P j then some j else acc) none with
    | some j₀ => l.foldl (fun acc j ↦ if P j then some (j + 1) else acc) acc₀ = some (j₀ + 1)
    | none => l.foldl (fun acc j ↦ if P j then some (j + 1) else acc) acc₀ = acc₀ := by
  induction l generalizing acc₀ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hPx : P x = true
    · simp only [hPx, ↓reduceIte]
      have hgen : ∀ (ys : List ℕ) (a : ℕ),
          match ys.foldl (fun acc j ↦ if P j then some j else acc) (some a) with
          | some j₀ =>
              ys.foldl (fun acc j ↦ if P j then some (j + 1) else acc) (some (a + 1)) =
                some (j₀ + 1)
          | none => False := by
        intro ys; induction ys with
        | nil => intro a; rfl
        | cons y ys' ihy =>
          intro a
          simp only [List.foldl_cons]
          by_cases hPy : P y = true
          · simp only [hPy, ↓reduceIte]; exact ihy y
          · have hPyf : P y = false := Bool.eq_false_iff.mpr hPy
            simp only [hPyf, Bool.false_eq_true, ↓reduceIte]; exact ihy a
      have h1 := hgen xs x
      cases hres : xs.foldl (fun acc j ↦ if P j then some j else acc) (some x) with
      | none => rw [hres] at h1; exact False.elim h1
      | some j₀ => rw [hres] at h1; exact h1
    · have hPxf : P x = false := Bool.eq_false_iff.mpr hPx
      simp only [hPxf, Bool.false_eq_true, ↓reduceIte]
      exact ih acc₀

private theorem succUTreeFold_eq (b : ℕ) (t : List (List Bool)) :
    succUTreeFold b t = succUTree b t := by
  induction t generalizing b with
  | nil => rfl
  | cons s rest ih =>
    unfold succUTreeFold
    have hbits_nil : bitsSum [] = 0 := rfl
    simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      List.take_zero, hbits_nil, Nat.sub_zero, List.getD_cons_zero,
      List.take_succ_cons, List.getD_cons_succ, succUTree_cons]
    have hsub : ∀ j, b - (s.length + bitsSum (rest.take j)) =
        (b - s.length) - bitsSum (rest.take j) := fun j ↦ (Nat.sub_sub b s.length _).symm
    have hshift := foldl_shift_option
      (fun j ↦ (succBitStr ((b - s.length) - bitsSum (rest.take j)) (rest.getD j [])).isSome)
      (List.range rest.length)
      (if (succBitStr b s).isSome then some 0 else none)
    have hih := ih (b - s.length)
    unfold succUTreeFold at hih
    simp only [bitsSum_cons, hsub]
    cases hrest : (List.range rest.length).foldl (fun acc i ↦
        if (succBitStr ((b - s.length) - bitsSum (rest.take i)) (rest.getD i [])).isSome
        then some i else acc) none with
    | some j₀ =>
      have hsp := foldl_last_index_spec
        (fun j ↦ (succBitStr ((b - s.length) - bitsSum (rest.take j)) (rest.getD j [])).isSome)
        rest.length
      rw [hrest] at hshift hih hsp
      rw [hshift]
      simp only [Option.elim_some, List.take_succ_cons, bitsSum_cons, hsub, List.getD_cons_succ]
      rw [← hih]
      simp only [Option.elim_some]
      cases hsb : succBitStr ((b - s.length) - bitsSum (rest.take j₀)) (rest.getD j₀ []) with
      | none =>
        have htrue := hsp.2.1
        rw [hsb] at htrue
        simp at htrue
      | some s' =>
        simp only [Option.map_some, List.cons_append,
          show rest.length + 1 - (j₀ + 1) - 1 = rest.length - j₀ - 1 by omega]
    | none =>
      rw [hrest] at hshift hih
      rw [hshift, ← hih]
      simp only [Option.elim_none]
      cases hs : succBitStr b s with
      | none => simp
      | some s' => simp [hbits_nil, hs]

private theorem poly_succUTree :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ succUTree p.1 p.2)
      (encPair encUnary (encList encBits)) (encOption (encList encBits)) := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary (encList encBits)) encUnary
  have hi1 := ComputableInPolyTime.snd (encPair encUnary (encList encBits)) encUnary
  have hrem : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ ↦ p.1.1 - bitsSum (p.1.2.take p.2))
      (encPair (encPair encUnary (encList encBits)) encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' hp1.fst'
      (poly_bitsSum.comp (ComputableInPolyTime.listTakeWithInput hp1.snd' hi1))
  have hsb : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ ↦
        succBitStr (p.1.1 - bitsSum (p.1.2.take p.2)) (p.1.2.getD p.2 []))
      (encPair (encPair encUnary (encList encBits)) encUnary) (encOption encBits) :=
    poly_succBitStr.comp
      (hrem.prod (ComputableInPolyTime.listGetDWithInput hp1.snd' hi1 []))
  have hidx : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (List.range p.2.length).foldl (fun acc i ↦
          if (succBitStr (p.1 - bitsSum (p.2.take i)) (p.2.getD i [])).isSome
          then some i else acc) none)
      (encPair encUnary (encList encBits)) (encOption encUnary) := by
    have hstep : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × Option ℕ) × ℕ ↦
          if (succBitStr (q.1.1.1 - bitsSum (q.1.1.2.take q.2)) (q.1.1.2.getD q.2 [])).isSome
          then some q.2 else q.1.2)
        (encPair (encPair (encPair encUnary (encList encBits)) (encOption encUnary)) encUnary)
        (encOption encUnary) := by
      have hq1 := ComputableInPolyTime.fst
        (encPair (encPair encUnary (encList encBits)) (encOption encUnary)) encUnary
      have hq2 := ComputableInPolyTime.snd
        (encPair (encPair encUnary (encList encBits)) (encOption encUnary)) encUnary
      exact ComputableInPolyTime.ite'
        (ComputableInPolyTime.optionIsSome (hsb.comp (hq1.fst'.prod hq2)))
        ((ComputableInPolyTime.optionSome encUnary).comp hq2)
        hq1.snd'
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encOption encUnary) (encP := encPair encUnary (encList encBits))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encBits).comp
          (ComputableInPolyTime.snd encUnary (encList encBits))))
      (ComputableInPolyTime.const none) hstep
      (B := fun p ↦ p.2.length + 1)
      (((ComputableInPolyTime.length_list encBits).comp
        (ComputableInPolyTime.snd encUnary (encList encBits))).polyBounded.add (.const 1)) ?_
    intro p k _
    have hbound : ∀ (l : List ℕ) (acc : Option ℕ),
        (∀ x ∈ l, x ≤ p.2.length) → (encOption encUnary acc).length ≤ p.2.length + 1 →
        (encOption encUnary (l.foldl (fun a i ↦
          if (succBitStr (p.1 - bitsSum (p.2.take i)) (p.2.getD i [])).isSome
          then some i else a) acc)).length ≤ p.2.length + 1 := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons x xs ih =>
        intro acc hl hacc
        simp only [List.foldl_cons]
        apply ih _ (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
        split_ifs
        · simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
          have := hl x List.mem_cons_self; omega
        · exact hacc
    exact hbound _ none (fun x hx ↦ by
      have := List.mem_range.mp (List.mem_of_mem_take hx); omega) (by simp)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ ↦
        (succBitStr (q.1.1 - bitsSum (q.1.2.take q.2)) (q.1.2.getD q.2 [])).map fun s' ↦
          q.1.2.take q.2 ++ s' ::
            minUTree (q.1.2.length - q.2 - 1) ((q.1.1 - bitsSum (q.1.2.take q.2)) - s'.length))
      (encPair (encPair encUnary (encList encBits)) encUnary) (encOption (encList encBits)) := by
    refine ComputableInPolyTime.optionMapWithInput hsb ?_
    have hr1 := ComputableInPolyTime.fst
      (encPair (encPair encUnary (encList encBits)) encUnary) encBits
    have hs' := ComputableInPolyTime.snd
      (encPair (encPair encUnary (encList encBits)) encUnary) encBits
    have hpref := ComputableInPolyTime.listTakeWithInput hr1.fst'.snd' hr1.snd'
    have hlen1 := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list encBits).comp hr1.fst'.snd') hr1.snd')
      (ComputableInPolyTime.const 1)
    have hrem2 := ComputableInPolyTime.unary_sub' (hrem.comp hr1)
      (ComputableInPolyTime.length_bits_comp hs')
    exact ComputableInPolyTime.listAppend' hpref
      (ComputableInPolyTime.cons' hs' (poly_minUTree.comp (hlen1.prod hrem2)))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦ succUTreeFold p.1 p.2)
      (encPair encUnary (encList encBits)) (encOption (encList encBits)) :=
    ComputableInPolyTime.optionElimWithInput hidx (ComputableInPolyTime.const none) hbody
  exact hfold.of_enc_eq fun p ↦
    congrArg (encOption (encList encBits)) (succUTreeFold_eq p.1 p.2).symm

/-- `liftVal` is computable in polynomial time. -/
theorem poly_liftVal :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Option (List (List Bool)) ↦
        liftVal q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encNat) encUTOpt) encUTOpt := by
  have hq1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) encNat) encUTOpt) (encList encBits)
  have ht := ComputableInPolyTime.snd
    (encPair (encPair (encPair encUnary encUnary) encNat) encUTOpt) (encList encBits)
  have hh := hq1.fst'.fst'.fst'
  have hb := hq1.fst'.fst'.snd'
  have hp := hq1.fst'.snd'
  have hk := ComputableInPolyTime.unary_sub' hh
    (ComputableInPolyTime.binary_min_unary' hh
      (ComputableInPolyTime.binary_shiftRight' hp (ComputableInPolyTime.const 1)))
  have hpref := ComputableInPolyTime.listTakeWithInput ht hk
  have heven := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_and' hp (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 0)
  have htailLen := ComputableInPolyTime.unary_sub' hh hk
  have hbrEven := (ComputableInPolyTime.optionSome (encList encBits)).comp
    (ComputableInPolyTime.listAppend' hpref
      (poly_minUTree.comp (htailLen.prod
        (ComputableInPolyTime.unary_sub' hb (poly_bitsSum.comp hpref)))))
  have hbrOdd := ComputableInPolyTime.optionMapWithInput
    (f := fun (p : ((((ℕ × ℕ) × ℕ) × Option (List (List Bool))) × List (List Bool)))
        (pref' : List (List Bool)) ↦
      pref' ++ minUTree (p.1.1.1.1 - (p.1.1.1.1 - min p.1.1.1.1 (p.1.1.2 >>> 1)))
        (p.1.1.1.2 - bitsSum pref'))
    (poly_succUTree.comp (hb.prod hpref))
    (let hr1 := ComputableInPolyTime.fst
      (encPair (encPair (encPair (encPair encUnary encUnary) encNat) encUTOpt) (encList encBits))
      (encList encBits)
     let hpref' := ComputableInPolyTime.snd
      (encPair (encPair (encPair (encPair encUnary encUnary) encNat) encUTOpt) (encList encBits))
      (encList encBits)
     ComputableInPolyTime.listAppend' hpref'
      (poly_minUTree.comp
        ((htailLen.comp hr1).prod
          (ComputableInPolyTime.unary_sub' (hb.comp hr1) (poly_bitsSum.comp hpref')))))
  have hmain := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : ((ℕ × ℕ) × ℕ) × Option (List (List Bool))) (t : List (List Bool)) ↦
      if decide ((q.1.2 &&& 1) = 0) then
        some (t.take (q.1.1.1 - min q.1.1.1 (q.1.2 >>> 1)) ++
          minUTree (q.1.1.1 - (q.1.1.1 - min q.1.1.1 (q.1.2 >>> 1)))
            (q.1.1.2 - bitsSum (t.take (q.1.1.1 - min q.1.1.1 (q.1.2 >>> 1)))))
      else
        (succUTree q.1.1.2 (t.take (q.1.1.1 - min q.1.1.1 (q.1.2 >>> 1)))).map
          fun pref' ↦ pref' ++
            minUTree (q.1.1.1 - (q.1.1.1 - min q.1.1.1 (q.1.2 >>> 1)))
              (q.1.1.2 - bitsSum pref'))
    (ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encNat) encUTOpt)
    (ComputableInPolyTime.const none)
    (ComputableInPolyTime.ite' heven hbrEven hbrOdd)
  refine hmain.of_enc_eq fun q ↦ ?_
  rcases q with ⟨⟨⟨h, b⟩, p⟩, _ | t⟩
  · rfl
  · simp only [Option.elim_some, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.and_one_is_mod]
    have hmin_eq : h - min h (p / 2) = h - p / 2 := by omega
    rw [hmin_eq]
    by_cases hp0 : p % 2 = 0
    · simp [hp0, liftVal_some_even hp0]
    · simp [hp0, liftVal_some_odd hp0]

end Papers.arxiv_2310_13498
