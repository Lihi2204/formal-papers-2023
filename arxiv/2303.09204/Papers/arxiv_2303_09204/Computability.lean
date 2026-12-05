module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.List

/-!
# Primitive Recursive Polynomial Arithmetic and Decision-Procedure Infrastructure

This module builds the `Primrec` / `Partrec` toolkit for integer arithmetic, polynomial
arithmetic on `List ℤ`, exact unreduced evaluation of hypergeometric sequences, and the
universal refutation-certificate merger (`isDecidableOn_of_refutation_certificate`).

## Main results

* `primrec_int_ofNat`, `primrec_int_neg`, `primrec₂_int_add`, `primrec₂_int_sub`,
  `primrec₂_int_mul`, `primrec_int_natAbs`, `primrecRel_int_le`, `primrecRel_int_lt`,
  `primrec₂_intModNat`, `primrecPred_nat_prime`, `primrec₂_int_pow`: primitive recursiveness
  of integer and primality operations.
* `polyListEval`, `polyListAdd`, `polyListSub`, `polyListMul`, `polyListShift`,
  `polyListDeriv`, `polyListPow`, `polyListEqMod`, `polyListCauchyBound`,
  `polyListAllNonnegPosConst`: primitive recursive polynomial operations on `List ℤ`.
* `seqNum`, `seqDen`, `seqEqTarget`: primitive recursive exact sequence evaluation.
* `isDecidableOn_of_refutation_certificate`: reduces genuine `Partrec` decidability of
  `HypergeometricInput.HasTarget` on any promise class `C` to a sound and complete `Primrec₂`
  refutation-certificate verifier.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### Primitive recursive integer arithmetic -/

/-- `Int.ofNat : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_ofNat : Primrec Int.ofNat := by
  refine Primrec.encode_iff.mp ?_
  have h : (fun n : ℕ ↦ Encodable.encode (Int.ofNat n)) = fun n ↦ 2 * n := by
    funext n; rfl
  rw [h]
  exact Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

/-- `Int.negSucc : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_negSucc : Primrec Int.negSucc := by
  refine Primrec.encode_iff.mp ?_
  have h : (fun n : ℕ ↦ Encodable.encode (Int.negSucc n)) = fun n ↦ 2 * n + 1 := by
    funext n; rfl
  rw [h]
  exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

/-- Primitive recursive case split on `ℤ` via `Int.ofNat` / `Int.negSucc`. -/
theorem primrec_int_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℤ} {g h : α → ℕ → σ} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a ↦ Int.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) := by
  have heq : (fun a ↦ Int.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) =
      fun a ↦ cond (Nat.bodd (Encodable.encode (f a)))
        (h a (Encodable.encode (f a)).div2)
        (g a (Encodable.encode (f a)).div2) := by
    funext a
    cases hfa : f a with
    | ofNat n =>
      change g a n = cond (Nat.bodd (2 * n)) (h a (2 * n).div2) (g a (2 * n).div2)
      simp [Nat.bodd_mul, Nat.div2_val]
    | negSucc n =>
      change h a n = cond (Nat.bodd (2 * n + 1)) (h a (2 * n + 1).div2) (g a (2 * n + 1).div2)
      simp [Nat.bodd_mul, Nat.div2_val]
  rw [heq]
  exact Primrec.cond (Primrec.nat_bodd.comp (Primrec.encode.comp hf))
    (hh.comp Primrec.id (Primrec.nat_div2.comp (Primrec.encode.comp hf)))
    (hg.comp Primrec.id (Primrec.nat_div2.comp (Primrec.encode.comp hf)))

/-- `Int.natAbs : ℤ → ℕ` is primitive recursive. -/
theorem primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Int.natAbs = fun z : ℤ ↦ Int.casesOn z id Nat.succ := by
    funext z; cases z <;> rfl
  rw [h]
  exact primrec_int_casesOn Primrec.id Primrec.snd (Primrec.succ.comp Primrec.snd)

/-- Integer negation `(- ·) : ℤ → ℤ` is primitive recursive. -/
theorem primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : (Neg.neg : ℤ → ℤ) = fun z ↦
      Int.casesOn z (fun n ↦ Nat.casesOn n (0 : ℤ) Int.negSucc) (fun n ↦ Int.ofNat (n + 1)) := by
    funext z
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
  rw [h]
  refine primrec_int_casesOn Primrec.id ?_
    (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd))
  exact Primrec.nat_casesOn Primrec.snd (Primrec.const (0 : ℤ))
    (primrec_int_negSucc.comp Primrec.snd)

/-- Signed subtraction `Int.subNatNat : ℕ → ℕ → ℤ` is primitive recursive. -/
theorem primrec₂_int_subNatNat : Primrec₂ Int.subNatNat := by
  have h : (fun p : ℕ × ℕ ↦ Int.subNatNat p.1 p.2) = fun p ↦
      if p.2 ≤ p.1 then Int.ofNat (p.1 - p.2) else Int.negSucc (p.2 - p.1 - 1) := by
    funext ⟨a, b⟩
    dsimp only [Int.subNatNat]
    split_ifs with hle
    · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le hle
      simp [h0]
    · have hpos : 0 < b - a := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hle)
      cases hk : b - a with
      | zero => omega
      | succ k => simp
  change Primrec (fun p : ℕ × ℕ ↦ Int.subNatNat p.1 p.2)
  rw [h]
  exact Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))

/-- Integer addition `(· + ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec₂_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : (fun p : ℤ × ℤ ↦ p.1 + p.2) = fun p ↦
      Int.casesOn p.1
        (fun a ↦ Int.casesOn p.2
          (fun b ↦ Int.ofNat (a + b))
          (fun b ↦ Int.subNatNat a (b + 1)))
        (fun a ↦ Int.casesOn p.2
          (fun b ↦ Int.subNatNat b (a + 1))
          (fun b ↦ Int.negSucc (a + b + 1))) := by
    funext ⟨x, y⟩
    cases x <;> cases y <;> rfl
  change Primrec (fun p : ℤ × ℤ ↦ p.1 + p.2)
  rw [h]
  refine primrec_int_casesOn Primrec.fst ?_ ?_
  · exact primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (primrec₂_int_subNatNat.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  · exact primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (primrec₂_int_subNatNat.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_int_negSucc.comp
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

/-- Integer subtraction `(· - ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec₂_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  have h : (fun p : ℤ × ℤ ↦ p.1 - p.2) = fun p ↦ p.1 + (-p.2) := by
    funext ⟨x, y⟩; exact sub_eq_add_neg x y
  change Primrec (fun p : ℤ × ℤ ↦ p.1 - p.2)
  rw [h]
  exact primrec₂_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)

/-- Integer multiplication `(· * ·) : ℤ → ℤ → ℤ` is primitive recursive. -/
theorem primrec₂_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : (fun p : ℤ × ℤ ↦ p.1 * p.2) = fun p ↦
      Int.casesOn p.1
        (fun a ↦ Int.casesOn p.2
          (fun b ↦ Int.ofNat (a * b))
          (fun b ↦ -(Int.ofNat (a * (b + 1)))))
        (fun a ↦ Int.casesOn p.2
          (fun b ↦ -(Int.ofNat ((a + 1) * b)))
          (fun b ↦ Int.ofNat ((a + 1) * (b + 1)))) := by
    funext ⟨x, y⟩
    cases x <;> cases y <;> simp [Int.negSucc_eq] <;> ring
  change Primrec (fun p : ℤ × ℤ ↦ p.1 * p.2)
  rw [h]
  refine primrec_int_casesOn Primrec.fst ?_ ?_
  · exact primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
  · exact primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
      (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd)))

/-- Non-negativity predicate `0 ≤ z` on `ℤ` is primitive recursive. -/
theorem primrecPred_int_nonneg : PrimrecPred (fun z : ℤ ↦ 0 ≤ z) := by
  have h : ∀ z : ℤ, ¬ (Nat.bodd (Encodable.encode z) = true) ↔ 0 ≤ z := by
    intro z
    cases z with
    | ofNat n =>
      change ¬ (Nat.bodd (2 * n) = true) ↔ 0 ≤ (n : ℤ)
      simp [Nat.bodd_mul]
    | negSucc n =>
      change ¬ (Nat.bodd (2 * n + 1) = true) ↔ 0 ≤ Int.negSucc n
      simp [Nat.bodd_mul]
  exact ((Primrec.eq.comp (Primrec.nat_bodd.comp Primrec.encode)
    (Primrec.const true)).not).of_eq h

/-- Integer order `x ≤ y` is primitive recursive. -/
theorem primrecRel_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (primrecPred_int_nonneg.comp (primrec₂_int_sub.comp Primrec.snd Primrec.fst)).of_eq
    (fun ⟨_, _⟩ ↦ sub_nonneg)

/-- Integer strict order `x < y` is primitive recursive. -/
theorem primrecRel_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) :=
  (primrecRel_int_le.comp (primrec₂_int_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd).of_eq
    (fun ⟨_, _⟩ ↦ Iff.rfl)

/-- Integer remainder modulo a natural number `m` (returning `0` if `m = 0`). -/
def intModNat (z : ℤ) (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if 0 ≤ z then z.natAbs % m
  else (m - z.natAbs % m) % m

theorem intModNat_eq_zero_iff {z : ℤ} {m : ℕ} (hm : 0 < m) :
    intModNat z m = 0 ↔ (m : ℤ) ∣ z := by
  unfold intModNat
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hm h).elim)]
  split_ifs with hz
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.dvd_iff_mod_eq_zero]
  · have hlt : z.natAbs % m < m := Nat.mod_lt _ hm
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      have hd : m ∣ m - z.natAbs % m := Nat.dvd_of_mod_eq_zero h
      have hle : m - z.natAbs % m ≤ m := Nat.sub_le _ _
      rcases eq_or_lt_of_le (Nat.zero_le (m - z.natAbs % m)) with h0 | hpos
      · omega
      · have hge := Nat.le_of_dvd hpos hd
        omega
    · intro h
      simp [h]

theorem primrec₂_intModNat : Primrec₂ intModNat := by
  change Primrec (fun p : ℤ × ℕ ↦ intModNat p.1 p.2)
  unfold intModNat
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0) ?_
  refine Primrec.ite (primrecPred_int_nonneg.comp Primrec.fst)
    (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd) ?_
  exact Primrec.nat_mod.comp
    (Primrec.nat_sub.comp Primrec.snd
      (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd))
    Primrec.snd

/-- Primality predicate `Nat.Prime` is primitive recursive. -/
theorem primrecPred_nat_prime : PrimrecPred Nat.Prime := by
  have hiff : ∀ p : ℕ, (2 ≤ p ∧ ∀ d ∈ List.range p, ¬ (2 ≤ d ∧ p % d = 0)) ↔ p.Prime := by
    intro p
    constructor
    · rintro ⟨h2, hall⟩
      rw [Nat.prime_def_lt']
      refine ⟨h2, fun m hm2 hmp hdvd ↦ ?_⟩
      exact hall m (List.mem_range.mpr hmp) ⟨hm2, Nat.mod_eq_zero_of_dvd hdvd⟩
    · intro hp
      rw [Nat.prime_def_lt'] at hp
      refine ⟨hp.1, fun d hd hbad ↦ ?_⟩
      exact hp.2 d hbad.1 (List.mem_range.mp hd) (Nat.dvd_of_mod_eq_zero hbad.2)
  have hR : PrimrecRel (fun (d : ℕ) (p : ℕ) ↦ ¬ (2 ≤ d ∧ p % d = 0)) :=
    ((Primrec.nat_le.comp (Primrec.const 2) Primrec.fst).and
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0))).not
  have hforall : PrimrecPred (fun p : ℕ ↦ ∀ d ∈ List.range p, ¬ (2 ≤ d ∧ p % d = 0)) :=
    (PrimrecRel.forall_mem_list hR).comp Primrec.list_range Primrec.id
  exact ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and hforall).of_eq hiff

/-- Integer power `z ^ n` is primitive recursive. -/
theorem primrec₂_int_pow : Primrec₂ (fun (z : ℤ) (n : ℕ) ↦ z ^ n) := by
  have h : (fun p : ℤ × ℕ ↦ p.1 ^ p.2) =
      fun p ↦ (List.range p.2).foldl (fun acc _ ↦ acc * p.1) (1 : ℤ) := by
    funext ⟨z, n⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, pow_succ]
  change Primrec (fun p : ℤ × ℕ ↦ p.1 ^ p.2)
  rw [h]
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const (1 : ℤ))
    (Primrec.to₂ (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)))

/-- Boolean conjunction `(&&)` is primitive recursive. -/
theorem primrec₂_bool_and : Primrec₂ (fun (a b : Bool) ↦ a && b) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
    (fun ⟨a, b⟩ ↦ by cases a <;> rfl)

/-- Boolean disjunction `(||)` is primitive recursive. -/
theorem primrec₂_bool_or : Primrec₂ (fun (a b : Bool) ↦ a || b) :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).of_eq
    (fun ⟨a, b⟩ ↦ by cases a <;> rfl)

/-! ### Primitive recursive polynomial operations on `List ℤ` -/

/-- Horner evaluation of a coefficient list `l : List ℤ` at `x : ℤ`. -/
def polyListEval (l : List ℤ) (x : ℤ) : ℤ :=
  l.reverse.foldl (fun acc a ↦ a + x * acc) 0

theorem polyListEval_eq_eval (l : List ℤ) (x : ℤ) :
    polyListEval l x = (listToPoly l).eval x := by
  induction l with
  | nil => simp [polyListEval]
  | cons a t ih =>
    unfold polyListEval at ih ⊢
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp [eval_add, eval_mul, eval_X]

theorem polyListEval_polyToList (f : ℤ[X]) (x : ℤ) :
    polyListEval (polyToList f) x = f.eval x := by
  rw [polyListEval_eq_eval, listToPoly_polyToList]

theorem primrec₂_polyListEval : Primrec₂ polyListEval := by
  change Primrec (fun p : List ℤ × ℤ ↦ polyListEval p.1 p.2)
  unfold polyListEval
  exact Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst) (Primrec.const (0 : ℤ))
    (Primrec.to₂ (primrec₂_int_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec₂_int_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))

/-- Safe coefficient lookup `(l[i]?).getD 0` on `List ℤ`. -/
def polyListCoeff (l : List ℤ) (i : ℕ) : ℤ :=
  (l[i]?).getD 0

theorem polyListCoeff_eq (l : List ℤ) (i : ℕ) :
    polyListCoeff l i = (listToPoly l).coeff i := by
  rw [listToPoly_coeff, polyListCoeff, List.getD_eq_getElem?_getD]

theorem primrec₂_polyListCoeff : Primrec₂ polyListCoeff := by
  change Primrec (fun p : List ℤ × ℕ ↦ (p.1[p.2]?).getD 0)
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (0 : ℤ))

/-- Addition of coefficient lists representing polynomials in `ℤ[X]`. -/
def polyListAdd (l₁ l₂ : List ℤ) : List ℤ :=
  (List.range (max l₁.length l₂.length)).map (fun i ↦ polyListCoeff l₁ i + polyListCoeff l₂ i)

theorem listToPoly_polyListAdd (l₁ l₂ : List ℤ) :
    listToPoly (polyListAdd l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  ext k
  rw [listToPoly_coeff, coeff_add, ← polyListCoeff_eq, ← polyListCoeff_eq, polyListAdd,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < max l₁.length l₂.length
  · rw [List.getElem?_range hk]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    have h1 : polyListCoeff l₁ k = 0 := by
      simp [polyListCoeff, List.getElem?_eq_none (by omega : l₁.length ≤ k)]
    have h2 : polyListCoeff l₂ k = 0 := by
      simp [polyListCoeff, List.getElem?_eq_none (by omega : l₂.length ≤ k)]
    rw [h1, h2, add_zero]

theorem primrec₂_polyListAdd : Primrec₂ polyListAdd := by
  change Primrec (fun p : List ℤ × List ℤ ↦ polyListAdd p.1 p.2)
  unfold polyListAdd
  have hmax : Primrec (fun p : List ℤ × List ℤ ↦ max p.1.length p.2.length) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)
  exact Primrec.list_map (Primrec.list_range.comp hmax)
    (Primrec.to₂ (primrec₂_int_add.comp
      (primrec₂_polyListCoeff.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (primrec₂_polyListCoeff.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

/-- Subtraction of coefficient lists representing polynomials in `ℤ[X]`. -/
def polyListSub (l₁ l₂ : List ℤ) : List ℤ :=
  (List.range (max l₁.length l₂.length)).map (fun i ↦ polyListCoeff l₁ i - polyListCoeff l₂ i)

theorem listToPoly_polyListSub (l₁ l₂ : List ℤ) :
    listToPoly (polyListSub l₁ l₂) = listToPoly l₁ - listToPoly l₂ := by
  ext k
  rw [listToPoly_coeff, coeff_sub, ← polyListCoeff_eq, ← polyListCoeff_eq, polyListSub,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < max l₁.length l₂.length
  · rw [List.getElem?_range hk]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    have h1 : polyListCoeff l₁ k = 0 := by
      simp [polyListCoeff, List.getElem?_eq_none (by omega : l₁.length ≤ k)]
    have h2 : polyListCoeff l₂ k = 0 := by
      simp [polyListCoeff, List.getElem?_eq_none (by omega : l₂.length ≤ k)]
    rw [h1, h2, sub_zero]

theorem primrec₂_polyListSub : Primrec₂ polyListSub := by
  change Primrec (fun p : List ℤ × List ℤ ↦ polyListSub p.1 p.2)
  unfold polyListSub
  have hmax : Primrec (fun p : List ℤ × List ℤ ↦ max p.1.length p.2.length) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)
  exact Primrec.list_map (Primrec.list_range.comp hmax)
    (Primrec.to₂ (primrec₂_int_sub.comp
      (primrec₂_polyListCoeff.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (primrec₂_polyListCoeff.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

/-- Convolution multiplication of coefficient lists representing polynomials in `ℤ[X]`. -/
def polyListMul (l₁ l₂ : List ℤ) : List ℤ :=
  (List.range (l₁.length + l₂.length)).map fun k ↦
    (List.range (k + 1)).foldl
      (fun acc i ↦ acc + polyListCoeff l₁ i * polyListCoeff l₂ (k - i)) 0

private theorem foldl_add_range (f : ℕ → ℤ) (n : ℕ) :
    (List.range n).foldl (fun acc i ↦ acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

theorem listToPoly_polyListMul (l₁ l₂ : List ℤ) :
    listToPoly (polyListMul l₁ l₂) = listToPoly l₁ * listToPoly l₂ := by
  ext k
  rw [listToPoly_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (listToPoly l₁).coeff i * (listToPoly l₂).coeff j)]
  simp_rw [← polyListCoeff_eq]
  rw [polyListMul, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < l₁.length + l₂.length
  · rw [List.getElem?_range hk]
    simpa only [Option.map_some, Option.getD_some] using
      foldl_add_range (fun i ↦ polyListCoeff l₁ i * polyListCoeff l₂ (k - i)) (k + 1)
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    by_cases h1 : i < l₁.length
    · have h2 : l₂.length ≤ k - i := by omega
      simp [polyListCoeff, List.getElem?_eq_none h2]
    · simp [polyListCoeff, List.getElem?_eq_none (by omega : l₁.length ≤ i)]

theorem primrec₂_polyListMul : Primrec₂ polyListMul := by
  change Primrec (fun p : List ℤ × List ℤ ↦ polyListMul p.1 p.2)
  unfold polyListMul
  have hinner : Primrec (fun q : (List ℤ × List ℤ) × ℕ ↦
      (List.range (q.2 + 1)).foldl
        (fun acc i ↦ acc + polyListCoeff q.1.1 i * polyListCoeff q.1.2 (q.2 - i)) 0) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const (0 : ℤ))
      (Primrec.to₂ (primrec₂_int_add.comp (Primrec.fst.comp Primrec.snd)
        (primrec₂_int_mul.comp
          (primrec₂_polyListCoeff.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
          (primrec₂_polyListCoeff.comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.snd.comp Primrec.snd))))))
  exact Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)))
    (Primrec.to₂ hinner)

/-- Polynomial shift `P(X + k)` on coefficient lists via Horner's rule. -/
def polyListShift (l : List ℤ) (k : ℕ) : List ℤ :=
  l.reverse.foldl (fun acc a ↦ polyListAdd [a] (polyListMul [(k : ℤ), 1] acc)) []

theorem listToPoly_polyListShift (l : List ℤ) (k : ℕ) :
    listToPoly (polyListShift l k) = (listToPoly l).comp (X + C (k : ℤ)) := by
  induction l with
  | nil => simp [polyListShift]
  | cons a t ih =>
    unfold polyListShift at ih ⊢
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      listToPoly_polyListAdd, listToPoly_polyListMul, ih]
    simp [add_comm]

theorem primrec₂_polyListShift : Primrec₂ polyListShift := by
  change Primrec (fun p : List ℤ × ℕ ↦ polyListShift p.1 p.2)
  unfold polyListShift
  have hsingle : Primrec (fun q : (List ℤ × ℕ) × (List ℤ × ℤ) ↦ [q.2.2]) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List ℤ))
  have hlin : Primrec (fun q : (List ℤ × ℕ) × (List ℤ × ℤ) ↦ [(q.1.2 : ℤ), 1]) :=
    Primrec.list_cons.comp (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const [(1 : ℤ)])
  have hstep : Primrec (fun q : (List ℤ × ℕ) × (List ℤ × ℤ) ↦
      polyListAdd [q.2.2] (polyListMul [(q.1.2 : ℤ), 1] q.2.1)) :=
    primrec₂_polyListAdd.comp hsingle
      (primrec₂_polyListMul.comp hlin (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst) (Primrec.const ([] : List ℤ))
    (Primrec.to₂ hstep)

/-- Formal derivative of a coefficient list. -/
def polyListDeriv (l : List ℤ) : List ℤ :=
  (List.range (l.length - 1)).map (fun i ↦ ((i + 1 : ℕ) : ℤ) * polyListCoeff l (i + 1))

theorem listToPoly_polyListDeriv (l : List ℤ) :
    listToPoly (polyListDeriv l) = (listToPoly l).derivative := by
  ext k
  rw [listToPoly_coeff, Polynomial.coeff_derivative, ← polyListCoeff_eq, polyListDeriv,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < l.length - 1
  · rw [List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, Nat.cast_add, Nat.cast_one]
    ring
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    have h0 : polyListCoeff l (k + 1) = 0 := by
      simp [polyListCoeff, List.getElem?_eq_none (by omega : l.length ≤ k + 1)]
    simp [h0]

theorem primrec_polyListDeriv : Primrec polyListDeriv := by
  unfold polyListDeriv
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.pred.comp Primrec.list_length))
    (Primrec.to₂ (primrec₂_int_mul.comp (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd))
      (primrec₂_polyListCoeff.comp Primrec.fst (Primrec.succ.comp Primrec.snd))))

/-- Polynomial power `l ^ e` on coefficient lists. -/
def polyListPow (l : List ℤ) (e : ℕ) : List ℤ :=
  (List.range e).foldl (fun acc _ ↦ polyListMul acc l) [1]

theorem listToPoly_polyListPow (l : List ℤ) (e : ℕ) :
    listToPoly (polyListPow l e) = (listToPoly l) ^ e := by
  induction e with
  | zero => simp [polyListPow]
  | succ e ih =>
    unfold polyListPow at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      listToPoly_polyListMul, ih, pow_succ]

theorem primrec₂_polyListPow : Primrec₂ polyListPow := by
  change Primrec (fun p : List ℤ × ℕ ↦ polyListPow p.1 p.2)
  unfold polyListPow
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const [(1 : ℤ)])
    (Primrec.to₂ (primrec₂_polyListMul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)))

/-- Equality of two coefficient lists modulo a natural number `p > 0`. -/
def polyListEqMod (l₁ l₂ : List ℤ) (p : ℕ) : Bool :=
  (List.range (max l₁.length l₂.length)).all
    (fun i ↦ decide (intModNat (polyListCoeff l₁ i - polyListCoeff l₂ i) p = 0))

theorem polyListEqMod_eq_true_iff {l₁ l₂ : List ℤ} {p : ℕ} (hp : 0 < p) :
    polyListEqMod l₁ l₂ p = true ↔
      (listToPoly l₁).map (Int.castRingHom (ZMod p)) =
        (listToPoly l₂).map (Int.castRingHom (ZMod p)) := by
  unfold polyListEqMod
  rw [List.all_eq_true]
  constructor
  · intro hall
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    change (((listToPoly l₁).coeff k : ℤ) : ZMod p) = (((listToPoly l₂).coeff k : ℤ) : ZMod p)
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← polyListCoeff_eq, ← polyListCoeff_eq]
    by_cases hk : k < max l₁.length l₂.length
    · exact (intModNat_eq_zero_iff hp).mp (of_decide_eq_true (hall k (List.mem_range.mpr hk)))
    · have h1 : polyListCoeff l₁ k = 0 := by
        simp [polyListCoeff, List.getElem?_eq_none (by omega : l₁.length ≤ k)]
      have h2 : polyListCoeff l₂ k = 0 := by
        simp [polyListCoeff, List.getElem?_eq_none (by omega : l₂.length ≤ k)]
      simp [h1, h2]
  · intro heq k _
    apply decide_eq_true
    rw [intModNat_eq_zero_iff hp, polyListCoeff_eq, polyListCoeff_eq,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have := congrArg (fun q : (ZMod p)[X] ↦ q.coeff k) heq
    simpa [Polynomial.coeff_map] using this

theorem primrec_polyListEqMod : Primrec (fun q : (List ℤ × List ℤ) × ℕ ↦
    polyListEqMod q.1.1 q.1.2 q.2) := by
  have hiff : ∀ q : (List ℤ × List ℤ) × ℕ,
      (∀ i ∈ List.range (max q.1.1.length q.1.2.length),
        intModNat (polyListCoeff q.1.1 i - polyListCoeff q.1.2 i) q.2 = 0) ↔
      polyListEqMod q.1.1 q.1.2 q.2 = true := by
    intro q
    unfold polyListEqMod
    rw [List.all_eq_true]
    simp
  have hR : PrimrecRel (fun (i : ℕ) (q : (List ℤ × List ℤ) × ℕ) ↦
      intModNat (polyListCoeff q.1.1 i - polyListCoeff q.1.2 i) q.2 = 0) :=
    Primrec.eq.comp
      (primrec₂_intModNat.comp
        (primrec₂_int_sub.comp
          (primrec₂_polyListCoeff.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
            Primrec.fst)
          (primrec₂_polyListCoeff.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
            Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.const 0)
  have hmax : Primrec (fun q : (List ℤ × List ℤ) × ℕ ↦ max q.1.1.length q.1.2.length) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
  have hpred : PrimrecPred (fun q : (List ℤ × List ℤ) × ℕ ↦
      polyListEqMod q.1.1 q.1.2 q.2 = true) :=
    ((PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp hmax) Primrec.id).of_eq hiff
  exact (PrimrecPred.decide hpred).of_eq (fun q ↦ by simp)

/-- Cauchy root bound `1 + max_i |a_i|` for a coefficient list `l : List ℤ`. -/
def polyListCauchyBound (l : List ℤ) : ℕ :=
  1 + l.foldl (fun m a ↦ max m a.natAbs) 0

private theorem foldl_max_le (l : List ℤ) (init : ℕ) :
    init ≤ l.foldl (fun m a ↦ max m a.natAbs) init ∧
      ∀ a ∈ l, a.natAbs ≤ l.foldl (fun m a ↦ max m a.natAbs) init := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    rcases ih (max init x.natAbs) with ⟨h1, h2⟩
    refine ⟨(le_max_left _ _).trans h1, fun a ha ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (le_max_right _ _).trans h1
    · exact h2 a ht

theorem coeff_natAbs_lt_polyListCauchyBound (f : ℤ[X]) (i : ℕ) :
    (f.coeff i).natAbs < polyListCauchyBound (polyToList f) := by
  unfold polyListCauchyBound
  have hbound : (f.coeff i).natAbs ≤ (polyToList f).foldl (fun m a ↦ max m a.natAbs) 0 := by
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hi : i < f.natDegree + 1
      · exact (foldl_max_le (polyToList f) 0).2 _ (coeff_mem_polyToList hf hi)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
  omega

/-- Every integer root `x` of a nonzero polynomial `f ∈ ℤ[X]` satisfies
`|x| ≤ polyListCauchyBound (polyToList f)`. -/
theorem natAbs_le_polyListCauchyBound_of_eval_eq_zero {f : ℤ[X]} (hf : f ≠ 0) {x : ℤ}
    (hx : f.eval x = 0) :
    x.natAbs ≤ polyListCauchyBound (polyToList f) := by
  by_contra hgt
  push Not at hgt
  set B := polyListCauchyBound (polyToList f)
  have hB1 : 1 ≤ B := Nat.le_add_right 1 _
  have hx2 : 2 ≤ x.natAbs := by omega
  have hdeg : 1 ≤ f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hf hx
    simp only [Polynomial.eval_C] at hx
    exact hf (by simp [hx])
  have heval := Polynomial.eval_eq_sum_range (p := f) (x := x)
  rw [Finset.sum_range_succ, hx] at heval
  have hlead_eq : f.leadingCoeff * x ^ f.natDegree =
      -(∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i) := by
    rw [Polynomial.leadingCoeff]; linarith
  have hlc : 1 ≤ f.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hleft : x.natAbs ^ f.natDegree ≤ (f.leadingCoeff * x ^ f.natDegree).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ hlc
  have hsum : (∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i).natAbs ≤
      ∑ i ∈ Finset.range f.natDegree, (B - 1) * x.natAbs ^ i := by
    calc (∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i).natAbs
        ≤ ∑ i ∈ Finset.range f.natDegree, (f.coeff i * x ^ i).natAbs :=
          natAbs_finset_sum_le _ _
      _ = ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs * x.natAbs ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ ∑ i ∈ Finset.range f.natDegree, (B - 1) * x.natAbs ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci := coeff_natAbs_lt_polyListCauchyBound f i
          exact Nat.mul_le_mul_right _ (by omega)
  have hgeom : (x.natAbs - 1) * ∑ i ∈ Finset.range f.natDegree, x.natAbs ^ i =
      x.natAbs ^ f.natDegree - 1 := by
    induction f.natDegree with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ x.natAbs ^ d := Nat.one_le_pow d x.natAbs (by omega)
      have h2 : (x.natAbs - 1) * x.natAbs ^ d = x.natAbs ^ (d + 1) - x.natAbs ^ d := by
        rw [Nat.sub_mul, one_mul, pow_succ']
      rw [h2]
      have h3 : x.natAbs ^ d ≤ x.natAbs ^ (d + 1) := by
        rw [pow_succ']
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hle : x.natAbs ^ f.natDegree ≤ (B - 1) * ∑ i ∈ Finset.range f.natDegree, x.natAbs ^ i := by
    rw [hlead_eq, Int.natAbs_neg] at hleft
    rw [← Finset.mul_sum] at hsum
    exact hleft.trans hsum
  have hmul : (B - 1) * ∑ i ∈ Finset.range f.natDegree, x.natAbs ^ i ≤
      (x.natAbs - 1) * ∑ i ∈ Finset.range f.natDegree, x.natAbs ^ i :=
    Nat.mul_le_mul_right _ (by omega)
  have hfinal := hle.trans (hmul.trans hgeom.le)
  have hpos : 1 ≤ x.natAbs ^ f.natDegree := Nat.one_le_pow _ _ (by omega)
  omega

theorem primrec_polyListCauchyBound : Primrec polyListCauchyBound := by
  change Primrec (fun l : List ℤ ↦ 1 + l.foldl (fun m a ↦ max m a.natAbs) 0)
  have hfold : Primrec (fun l : List ℤ ↦ l.foldl (fun m a ↦ max m a.natAbs) 0) :=
    Primrec.list_foldl (Primrec.id (α := List ℤ)) (Primrec.const 0)
      (Primrec.to₂ (Primrec.ite
        (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
          (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_add.comp (Primrec.const 1) hfold

/-- Check that every coefficient of `l : List ℤ` is non-negative and the constant term is
strictly positive. -/
def polyListAllNonnegPosConst (l : List ℤ) : Bool :=
  decide (0 < polyListCoeff l 0) && l.all (fun c ↦ decide (0 ≤ c))

theorem eval_pos_of_polyListAllNonnegPosConst {l : List ℤ}
    (hl : polyListAllNonnegPosConst l = true) (y : ℕ) :
    0 < (listToPoly l).eval (y : ℤ) := by
  unfold polyListAllNonnegPosConst at hl
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
  rcases hl with ⟨h0, hall⟩
  rw [Polynomial.eval_eq_sum_range]
  have hnonneg : ∀ i ∈ Finset.range ((listToPoly l).natDegree + 1),
      0 ≤ (listToPoly l).coeff i * (y : ℤ) ^ i := by
    intro i _
    have hc : 0 ≤ (listToPoly l).coeff i := by
      rw [listToPoly_coeff, List.getD_eq_getElem?_getD]
      cases hget : l[i]? with
      | none => simp
      | some c =>
        simp only [Option.getD_some]
        exact of_decide_eq_true (hall c (List.mem_of_getElem? hget))
    positivity
  have hmem0 : 0 ∈ Finset.range ((listToPoly l).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have hsingle : (listToPoly l).coeff 0 * (y : ℤ) ^ 0 ≤
      ∑ i ∈ Finset.range ((listToPoly l).natDegree + 1), (listToPoly l).coeff i * (y : ℤ) ^ i :=
    Finset.single_le_sum hnonneg hmem0
  rw [pow_zero, mul_one, ← polyListCoeff_eq] at hsingle
  linarith

theorem eval_pos_of_shifted_pos {l : List ℤ} {N₀ : ℕ}
    (h : polyListAllNonnegPosConst (polyListShift l N₀) = true) {n : ℕ} (hn : N₀ ≤ n) :
    0 < (listToPoly l).eval (n : ℤ) := by
  have h1 := eval_pos_of_polyListAllNonnegPosConst h (n - N₀)
  rw [listToPoly_polyListShift, Polynomial.eval_comp, eval_add, eval_X, eval_C] at h1
  have hcast : ((n - N₀ : ℕ) : ℤ) + (N₀ : ℤ) = (n : ℤ) := by omega
  rwa [hcast] at h1

/-- Shifting further to the right preserves `polyListAllNonnegPosConst`. -/
theorem polyListAllNonnegPosConst_shift_mono {l : List ℤ} {a b : ℕ}
    (ha : polyListAllNonnegPosConst (polyListShift l a) = true) (hab : a ≤ b) :
    polyListAllNonnegPosConst (polyListShift l b) = true := by
  have heq_poly : listToPoly (polyListShift l b) =
      (listToPoly (polyListShift l a)).comp (X + C ((b - a : ℕ) : ℤ)) := by
    rw [listToPoly_polyListShift, listToPoly_polyListShift, Polynomial.comp_assoc]
    congr 1
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc]
    rw [← C_add]
    have : ((b - a : ℕ) : ℤ) + (a : ℤ) = (b : ℤ) := by omega
    rw [this]
  unfold polyListAllNonnegPosConst at ha ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha ⊢
  have hQa_nn : ∀ j : ℕ, 0 ≤ (listToPoly (polyListShift l a)).coeff j := by
    intro j
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD]
    cases hget : (polyListShift l a)[j]? with
    | none => simp
    | some c =>
      simp only [Option.getD_some]
      exact of_decide_eq_true (ha.2 c (List.mem_of_getElem? hget))
  constructor
  · rw [polyListCoeff_eq, heq_poly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      eval_add, eval_X, eval_C, zero_add]
    exact eval_pos_of_polyListAllNonnegPosConst
      (by unfold polyListAllNonnegPosConst
          rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          exact ha) (b - a)
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    apply decide_eq_true
    have hci : (polyListShift l b)[i] = (listToPoly (polyListShift l b)).coeff i := by
      rw [listToPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
    rw [hci, heq_poly]
    set Q := listToPoly (polyListShift l a)
    have hcomp : Q.comp (X + C ((b - a : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          C (Q.coeff j) * (X + C ((b - a : ℕ) : ℤ)) ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q]
      simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp]
    rw [hcomp, coeff_finset_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    refine mul_nonneg (hQa_nn j) ?_
    rw [add_pow, coeff_finset_sum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    split_ifs
    · positivity
    · simp

/-- Replacing a list `l₁` by any list `l₂` representing the same polynomial preserves
`polyListAllNonnegPosConst`. -/
theorem polyListAllNonnegPosConst_congr {l₁ l₂ : List ℤ}
    (heq : listToPoly l₁ = listToPoly l₂)
    (h₁ : polyListAllNonnegPosConst l₁ = true) :
    polyListAllNonnegPosConst l₂ = true := by
  unfold polyListAllNonnegPosConst at h₁ ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₁ ⊢
  refine ⟨by rw [polyListCoeff_eq, ← heq, ← polyListCoeff_eq]; exact h₁.1, ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  apply decide_eq_true
  have hci : l₂[i] = (listToPoly l₁).coeff i := by
    rw [heq, listToPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  rw [hci, listToPoly_coeff, List.getD_eq_getElem?_getD]
  cases hget : l₁[i]? with
  | none => simp
  | some d =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (h₁.2 d (List.mem_of_getElem? hget))

/-- Any polynomial `P ∈ ℤ[X]` with positive leading coefficient has all coefficients strictly
positive after shifting `X ↦ X + N₀` for sufficiently large `N₀`. -/
theorem exists_shift_allNonnegPosConst {P : ℤ[X]} (hP : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, polyListAllNonnegPosConst (polyListShift (polyToList P) N₀) = true := by
  have hcoeff_ev : ∀ k : ℕ, k ≤ P.natDegree →
      ∃ M : ℕ, ∀ N : ℕ, M ≤ N → 0 < (P.comp (X + C (N : ℤ))).coeff k := by
    intro k hk
    let Q : ℤ[X] := ∑ j ∈ Finset.Icc k P.natDegree,
      C (P.coeff j * (j.choose k : ℤ)) * X ^ (j - k)
    have hQeval : ∀ N : ℕ, Q.eval (N : ℤ) = (P.comp (X + C (N : ℤ))).coeff k := by
      intro N
      have hcomp : P.comp (X + C (N : ℤ)) =
          ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * (X + C (N : ℤ)) ^ j := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
        simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp]
      rw [hcomp, coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul]
      have hbinom : ∀ j : ℕ, ((X + C (N : ℤ)) ^ j).coeff k =
          if k ≤ j then (j.choose k : ℤ) * (N : ℤ) ^ (j - k) else 0 := by
        intro j
        rw [add_pow, coeff_finset_sum]
        have hterm : ∀ b : ℕ, (X ^ b * C (N : ℤ) ^ (j - b) * (j.choose b : ℤ[X])).coeff k =
            if b = k then (N : ℤ) ^ (j - b) * (j.choose b : ℤ) else 0 := by
          intro b
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
          by_cases hbk : b = k
          · simp [hbk]
          · simp [hbk, Ne.symm hbk]
        simp_rw [hterm]
        split_ifs with hkj
        · rw [Finset.sum_eq_single k]
          · simp [mul_comm]
          · intro b _ hbk; simp [hbk]
          · intro hkmem; exact (hkmem (Finset.mem_range.mpr (by omega))).elim
        · refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
          simp [hbk]
      simp_rw [hbinom, mul_ite, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range (P.natDegree + 1)).filter (fun x ↦ k ≤ x) =
          Finset.Icc k P.natDegree := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]
      change (Polynomial.evalRingHom (N : ℤ)) Q = _
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hQcoeff : ∀ m : ℕ, Q.coeff m =
        if k + m ≤ P.natDegree then P.coeff (k + m) * ((k + m).choose k : ℤ) else 0 := by
      intro m
      simp only [Q, coeff_finset_sum]
      split_ifs with hm
      · rw [Finset.sum_eq_single (k + m)]
        · rw [Polynomial.coeff_C_mul_X_pow]
          simp
        · intro j hj hne
          have hj1 := (Finset.mem_Icc.mp hj).1
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
          intro heq
          exact (hne (by omega)).elim
        · intro hmem
          exact (hmem (Finset.mem_Icc.mpr ⟨by omega, hm⟩)).elim
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        intro heq
        omega
    have hQlead : 0 < Q.coeff (P.natDegree - k) := by
      rw [hQcoeff, ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
      have hadd : k + (P.natDegree - k) = P.natDegree := by omega
      rw [hadd, ← Polynomial.leadingCoeff]
      have hch : (0 : ℤ) < (P.natDegree.choose k : ℤ) := by
        exact_mod_cast Nat.choose_pos hk
      exact mul_pos hP hch
    have hQdeg : Q.natDegree = P.natDegree - k := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rw [hQcoeff]
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
      · exact Polynomial.le_natDegree_of_ne_zero (ne_of_gt hQlead)
    refine ⟨polyListCauchyBound (polyToList Q) + 1, fun N hN ↦ ?_⟩
    rw [← hQeval N]
    by_cases hd0 : Q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C]
      rw [hQdeg] at hd0
      rw [← hd0]
      exact hQlead
    · set B := polyListCauchyBound (polyToList Q)
      have hNgt : B < N := by omega
      have hN2 : 2 ≤ N := by
        have : 1 ≤ B := Nat.le_add_right 1 _
        omega
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      have hlcQ : 1 ≤ Q.coeff Q.natDegree := by rw [hQdeg]; exact hQlead
      have hsum_le : |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (N : ℤ) ^ i| ≤
          ((B - 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i := by
        calc |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (N : ℤ) ^ i|
            ≤ ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i * (N : ℤ) ^ i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range Q.natDegree, ((B - 1 : ℕ) : ℤ) * (N : ℤ) ^ i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) N)]
              have hci := coeff_natAbs_lt_polyListCauchyBound Q i
              have habs : |Q.coeff i| ≤ ((B - 1 : ℕ) : ℤ) := by
                rw [Int.abs_eq_natAbs]; omega
              exact mul_le_mul_of_nonneg_right habs (pow_nonneg (Nat.cast_nonneg N) i)
          _ = ((B - 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i := by
              rw [← Finset.mul_sum]
      have hgeom : ((N - 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i =
          (N : ℤ) ^ Q.natDegree - 1 := by
        have hnat : (N - 1) * ∑ i ∈ Finset.range Q.natDegree, N ^ i = N ^ Q.natDegree - 1 := by
          induction Q.natDegree with
          | zero => simp
          | succ d ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            have h1 : 1 ≤ N ^ d := Nat.one_le_pow d N (by omega)
            have h2 : (N - 1) * N ^ d = N ^ (d + 1) - N ^ d := by
              rw [Nat.sub_mul, one_mul, pow_succ']
            rw [h2]
            have h3 : N ^ d ≤ N ^ (d + 1) := by
              rw [pow_succ']
              exact Nat.le_mul_of_pos_left _ (by omega)
            omega
        have h1 : 1 ≤ N ^ Q.natDegree := Nat.one_le_pow _ _ (by omega)
        have hcast_eq : (((N - 1) * ∑ i ∈ Finset.range Q.natDegree, N ^ i : ℕ) : ℤ) =
            ((N ^ Q.natDegree - 1 : ℕ) : ℤ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast_eq
        simpa only [Nat.cast_pow] using hcast_eq
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg N) i
      have hB_le : ((B - 1 : ℕ) : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by omega
      have hbound : |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (N : ℤ) ^ i| ≤
          (N : ℤ) ^ Q.natDegree - 1 := by
        calc |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * (N : ℤ) ^ i|
            ≤ ((B - 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i := hsum_le
          _ ≤ ((N - 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range Q.natDegree, (N : ℤ) ^ i :=
              mul_le_mul_of_nonneg_right hB_le hsum_nonneg
          _ = (N : ℤ) ^ Q.natDegree - 1 := hgeom
      have hneg := neg_le_of_abs_le hbound
      have hlead_ge : (N : ℤ) ^ Q.natDegree ≤ Q.coeff Q.natDegree * (N : ℤ) ^ Q.natDegree :=
        le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg N) _) hlcQ
      linarith
  choose M hM using hcoeff_ev
  let N₀ : ℕ :=
    (Finset.range (P.natDegree + 1)).sup (fun k ↦ if h : k ≤ P.natDegree then M k h else 0)
  refine ⟨N₀, ?_⟩
  unfold polyListAllNonnegPosConst
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have hcomp_eq : listToPoly (polyListShift (polyToList P) N₀) = P.comp (X + C (N₀ : ℤ)) := by
    rw [listToPoly_polyListShift, listToPoly_polyToList]
  have hdeg_le : (P.comp (X + C (N₀ : ℤ))).natDegree ≤ P.natDegree := by
    calc (P.comp (X + C (N₀ : ℤ))).natDegree
        ≤ P.natDegree * (X + C (N₀ : ℤ)).natDegree := Polynomial.natDegree_comp_le
      _ = P.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
      _ = P.natDegree := mul_one _
  constructor
  · rw [polyListCoeff_eq, hcomp_eq]
    have h0le : M 0 (Nat.zero_le _) ≤ N₀ := by
      have hmem : 0 ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.le_sup (f := fun k ↦ if h : k ≤ P.natDegree then M k h else 0) hmem
      simpa using hle
    exact hM 0 (Nat.zero_le _) N₀ h0le
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    apply decide_eq_true
    have hci : (polyListShift (polyToList P) N₀)[i] =
        (P.comp (X + C (N₀ : ℤ))).coeff i := by
      rw [← hcomp_eq, listToPoly_coeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hci]
    by_cases hile : i ≤ P.natDegree
    · have hle : M i hile ≤ N₀ := by
        have hmem : i ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (by omega)
        have := Finset.le_sup (f := fun k ↦ if h : k ≤ P.natDegree then M k h else 0) hmem
        simpa [hile] using this
      exact le_of_lt (hM i hile N₀ hle)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem primrec_polyListAllNonnegPosConst : Primrec polyListAllNonnegPosConst := by
  have hiff : ∀ l : List ℤ,
      (0 < polyListCoeff l 0 ∧ ∀ c ∈ l, 0 ≤ c) ↔ polyListAllNonnegPosConst l = true := by
    intro l
    unfold polyListAllNonnegPosConst
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    simp
  have h1 : PrimrecPred (fun l : List ℤ ↦ 0 < polyListCoeff l 0) :=
    primrecRel_int_lt.comp (Primrec.const (0 : ℤ))
      (primrec₂_polyListCoeff.comp Primrec.id (Primrec.const 0))
  have hR : PrimrecRel (fun (c : ℤ) (_ : List ℤ) ↦ 0 ≤ c) :=
    primrecPred_int_nonneg.comp Primrec.fst
  have h2 : PrimrecPred (fun l : List ℤ ↦ ∀ c ∈ l, 0 ≤ c) :=
    (PrimrecRel.forall_mem_list hR).comp Primrec.id Primrec.id
  exact (PrimrecPred.decide ((h1.and h2).of_eq hiff)).of_eq (fun l ↦ by simp)

/-! ### Exact sequence evaluation and universal `Partrec` certificate merger -/

/-- Exact unreduced integer numerator of `inst.seq n`: `u₀.num * ∏_{k=1}^n g(k)`. -/
noncomputable def seqNum (inst : HypergeometricInput) (n : ℕ) : ℤ :=
  (List.range n).foldl (fun acc k ↦ acc * polyListEval (polyToList inst.g) ((k + 1 : ℕ) : ℤ))
    inst.u₀.num

/-- Exact unreduced integer denominator of `inst.seq n`: `u₀.den * ∏_{k=1}^n f(k)`. -/
noncomputable def seqDen (inst : HypergeometricInput) (n : ℕ) : ℤ :=
  (List.range n).foldl (fun acc k ↦ acc * polyListEval (polyToList inst.f) ((k + 1 : ℕ) : ℤ))
    (inst.u₀.den : ℤ)

theorem seqNum_eq (inst : HypergeometricInput) (n : ℕ) :
    seqNum inst n = inst.u₀.num * monicSeq inst.g n := by
  induction n with
  | zero => simp [seqNum]
  | succ n ih =>
    unfold seqNum at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      polyListEval_polyToList, monicSeq_succ]
    ring

theorem seqDen_eq (inst : HypergeometricInput) (n : ℕ) :
    seqDen inst n = (inst.u₀.den : ℤ) * monicSeq inst.f n := by
  induction n with
  | zero => simp [seqDen]
  | succ n ih =>
    unfold seqDen at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      polyListEval_polyToList, monicSeq_succ]
    ring

theorem seqDen_ne_zero {inst : HypergeometricInput} (hv : inst.IsValid) (n : ℕ) :
    seqDen inst n ≠ 0 := by
  rw [seqDen_eq]
  exact mul_ne_zero (by exact_mod_cast inst.u₀.den_nz) (monicSeq_ne_zero hv.eval_ne_zero n)

theorem seq_eq_seqNum_div_seqDen (inst : HypergeometricInput) (n : ℕ) :
    inst.seq n = (seqNum inst n : ℚ) / (seqDen inst n : ℚ) := by
  rw [inst.seq_eq_u₀_mul_monicSeq_div, seqNum_eq, seqDen_eq]
  have hu : inst.u₀ = (inst.u₀.num : ℚ) / (inst.u₀.den : ℚ) := (Rat.num_div_den inst.u₀).symm
  conv_lhs => rw [hu]
  push_cast
  ring

/-- Boolean check for `inst.seq n = inst.t` via cross-multiplication of exact unreduced integers. -/
noncomputable def seqEqTarget (inst : HypergeometricInput) (n : ℕ) : Bool :=
  decide (seqNum inst n * (inst.t.den : ℤ) = inst.t.num * seqDen inst n)

theorem seqEqTarget_eq_true_iff {inst : HypergeometricInput} (hv : inst.IsValid) (n : ℕ) :
    seqEqTarget inst n = true ↔ inst.seq n = inst.t := by
  unfold seqEqTarget
  rw [decide_eq_true_eq, seq_eq_seqNum_div_seqDen]
  have hd1 : (seqDen inst n : ℚ) ≠ 0 := by exact_mod_cast seqDen_ne_zero hv n
  have hd2 : (inst.t.den : ℚ) ≠ 0 := by exact_mod_cast inst.t.den_nz
  have ht : inst.t = (inst.t.num : ℚ) / (inst.t.den : ℚ) := (Rat.num_div_den inst.t).symm
  conv_rhs => rw [ht]
  rw [div_eq_div_iff hd1 hd2]
  exact_mod_cast Iff.rfl

theorem primrec₂_seqNum : Primrec₂ seqNum := by
  change Primrec (fun p : HypergeometricInput × ℕ ↦ seqNum p.1 p.2)
  unfold seqNum
  exact Primrec.list_foldl
    (Primrec.list_range.comp Primrec.snd)
    (primrec_input_u0Num.comp Primrec.fst)
    (Primrec.to₂ (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_polyListEval.comp (primrec_input_gList.comp (Primrec.fst.comp Primrec.fst))
        (primrec_int_ofNat.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))))

theorem primrec₂_seqDen : Primrec₂ seqDen := by
  change Primrec (fun p : HypergeometricInput × ℕ ↦ seqDen p.1 p.2)
  unfold seqDen
  exact Primrec.list_foldl
    (Primrec.list_range.comp Primrec.snd)
    (primrec_int_ofNat.comp (primrec_input_u0Den.comp Primrec.fst))
    (Primrec.to₂ (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_polyListEval.comp (primrec_input_fList.comp (Primrec.fst.comp Primrec.fst))
        (primrec_int_ofNat.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))))

theorem primrec₂_seqEqTarget : Primrec₂ seqEqTarget := by
  have hpred : PrimrecPred (fun p : HypergeometricInput × ℕ ↦
      seqNum p.1 p.2 * (p.1.t.den : ℤ) = p.1.t.num * seqDen p.1 p.2) :=
    Primrec.eq.comp
      (primrec₂_int_mul.comp primrec₂_seqNum
        (primrec_int_ofNat.comp (primrec_input_tDen.comp Primrec.fst)))
      (primrec₂_int_mul.comp (primrec_input_tNum.comp Primrec.fst) primrec₂_seqDen)
  exact PrimrecPred.decide hpred

/-- **Certificate Merger**: if `cert : HypergeometricInput → ℕ → Bool` is a primitive recursive
refutation-certificate verifier that is sound on valid inputs and complete on valid inputs in `C`
without a target hit, then the Membership Problem is genuinely partial-recursively decidable on
`{inst | inst.IsValid ∧ C inst}`. -/
theorem isDecidableOn_of_refutation_certificate {C : HypergeometricInput → Prop}
    (cert : HypergeometricInput → ℕ → Bool)
    (hcert_prim : Primrec₂ cert)
    (hsound : ∀ inst c, inst.IsValid → cert inst c = true → ¬ inst.HasTarget)
    (hcomp : ∀ inst, inst.IsValid → C inst → ¬ inst.HasTarget → ∃ c : ℕ, cert inst c = true) :
    IsDecidableOn (fun inst ↦ inst.IsValid ∧ C inst) HypergeometricInput.HasTarget := by
  rw [isDecidableOn_iff]
  let step : HypergeometricInput → ℕ → Bool := fun inst k ↦ seqEqTarget inst k || cert inst k
  have hstep_prim : Primrec₂ step := primrec₂_bool_or.comp primrec₂_seqEqTarget hcert_prim
  let search : HypergeometricInput →. ℕ := fun inst ↦ Nat.rfind (fun k ↦ Part.some (step inst k))
  have hsearch : Partrec search := Partrec.rfind hstep_prim.to_comp
  let alg : HypergeometricInput →. Bool := fun inst ↦ (search inst).map (seqEqTarget inst)
  refine ⟨alg, ?_, ?_⟩
  · exact Partrec.map hsearch primrec₂_seqEqTarget.to_comp
  · rintro inst ⟨hv, hC⟩
    have hex : ∃ k, step inst k = true := by
      by_cases ht : inst.HasTarget
      · rcases (inst.hasTarget_iff).mp ht with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        simp [step, (seqEqTarget_eq_true_iff hv n).mpr hn]
      · rcases hcomp inst hv hC ht with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        simp [step, hc]
    have hdom : (search inst).Dom := by
      rcases hex with ⟨k, hk⟩
      exact Nat.rfind_dom.mpr ⟨k, by simp [hk], fun _ ↦ trivial⟩
    let k := (search inst).get hdom
    have hk_mem : k ∈ search inst := Part.get_mem hdom
    have hk_true : step inst k = true := by
      have := Nat.rfind_spec hk_mem
      simpa using this
    refine ⟨seqEqTarget inst k, ?_, ?_⟩
    · have hsk : search inst = Part.some k := Part.eq_some_iff.mpr hk_mem
      simp [alg, hsk]
    · constructor
      · intro hhit
        exact (inst.hasTarget_iff).mpr ⟨k, (seqEqTarget_eq_true_iff hv k).mp hhit⟩
      · intro htarget
        by_contra hne
        have hfalse : seqEqTarget inst k = false := Bool.eq_false_iff.mpr hne
        have hcert_k : cert inst k = true := by
          simp only [step, hfalse, Bool.false_or] at hk_true
          exact hk_true
        exact hsound inst k hv hcert_k htarget

end Papers.arxiv_2303_09204
