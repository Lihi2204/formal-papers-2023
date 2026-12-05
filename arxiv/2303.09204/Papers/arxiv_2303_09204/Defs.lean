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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Computability.Partrec
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Core Definitions for Hypergeometric Sequences and the Membership Problem

This module defines the fundamental objects from Sections 1–5 of Kenison, Nosan, Shirmohammadi,
and Worrell, *The Membership Problem for Hypergeometric Sequences with Quadratic Parameters*
(`arXiv:2303.09204`), together with a canonical `Primcodable` encoding of instances of the
Membership Problem so that all decidability results are stated as genuine partial-recursive
decision procedures (`Partrec` / `Computable`) under standard Lean axioms.

## Main definitions

* `HypergeometricInput`: an input `(f, g, u₀, t)` consisting of integer polynomials `f, g : ℤ[X]`,
  initial value `u₀ : ℚ`, and target `t : ℚ`, with canonical `Primcodable` encoding.
* `HypergeometricInput.IsValid`: standing assumption that `f` has no non-negative integer zeros
  (Equation `(1)` of `main.tex`).
* `HypergeometricInput.seq`: the unique rational hypergeometric sequence satisfying
  `f(n) u_n - g(n) u_{n-1} = 0` with `u_0 = u₀`.
* `HypergeometricInput.HasTarget`: the Membership Problem predicate `∃ n : ℕ, inst.seq n = inst.t`.
* `HypergeometricInput.IsStandardForm`: Conditions `(S1)`–`(S4)` of Section 2.
* `monicSeq`: the integer sequence satisfying the monic recurrence `u_n = f(n) u_{n-1}`, `u_0 = 1`
  (Equation `(2)` of `main.tex`).
* `IsQuadraticResidueMod`: quadratic residue modulo a prime `p` (`\mathcal{L}_p`).
* `IsHenselPrime`, `IsPSymmetric`, `IsPAsymmetric`: Hensel primes and `p`-asymmetric recurrences.
* `polySplittingField`, `HasDistinctSplittingFields`, `IsMonicQuadraticSplit`: splitting field
  conditions for Theorems `theo-distinctsplit` and `theo-decide-quad`.
* `IsDecidableOn`: genuine computability of a decision procedure (`Partrec`) on a class of inputs.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial

/-- An input `(f, g, u₀, t)` to the Membership Problem for hypergeometric sequences:
polynomial coefficients `f, g ∈ ℤ[X]`, initial value `u₀ ∈ ℚ`, and target `t ∈ ℚ`. -/
@[ext]
structure HypergeometricInput where
  /-- Leading recurrence polynomial `f ∈ ℤ[X]` in `f(n) u_n - g(n) u_{n-1} = 0`. -/
  f : ℤ[X]
  /-- Trailing recurrence polynomial `g ∈ ℤ[X]` in `f(n) u_n - g(n) u_{n-1} = 0`. -/
  g : ℤ[X]
  /-- Initial sequence value `u₀ ∈ ℚ`. -/
  u₀ : ℚ
  /-- Target rational value `t ∈ ℚ`. -/
  t : ℚ
  deriving DecidableEq

/-- Canonical coefficient list of a polynomial `p ∈ ℤ[X]` (empty iff `p = 0`; otherwise the last
entry is nonzero). -/
noncomputable def polyToList (p : ℤ[X]) : List ℤ :=
  if p = 0 then [] else (List.range (p.natDegree + 1)).map p.coeff

/-- Reconstruct a polynomial in `ℤ[X]` from its coefficient list (in ascending degree order). -/
noncomputable def listToPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * listToPoly l

@[simp]
theorem listToPoly_nil : listToPoly [] = 0 := by
  rw [listToPoly]

@[simp]
theorem listToPoly_cons (a : ℤ) (l : List ℤ) : listToPoly (a :: l) = C a + X * listToPoly l := by
  rw [listToPoly]

@[simp]
theorem polyToList_zero : polyToList 0 = [] := by
  simp [polyToList]

theorem coeff_mem_polyToList {p : ℤ[X]} (hp : p ≠ 0) {i : ℕ} (hi : i < p.natDegree + 1) :
    p.coeff i ∈ polyToList p := by
  rw [polyToList, ite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem listToPoly_coeff (l : List ℤ) (k : ℕ) :
    (listToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons a l ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k =>
      simp only [listToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

theorem listToPoly_polyToList (p : ℤ[X]) : listToPoly (polyToList p) = p := by
  ext k
  rw [listToPoly_coeff, polyToList]
  split_ifs with hp
  · simp [hp]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hk : k < p.natDegree + 1
    · rw [List.getElem?_range hk]
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [Option.map_none, Option.getD_none]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega)).symm

theorem polyToList_eq_nil_iff {p : ℤ[X]} : polyToList p = [] ↔ p = 0 := by
  constructor
  · intro h
    have := listToPoly_polyToList p
    rw [h, listToPoly_nil] at this
    exact this.symm
  · rintro rfl
    exact polyToList_zero

/-- A list of integers is a canonical polynomial encoding if it is empty or its last entry is
nonzero. -/
@[expose]
def IsCanonicalPolyList (l : List ℤ) : Prop :=
  l.getLast? ≠ some 0

theorem isCanonicalPolyList_iff (l : List ℤ) :
    IsCanonicalPolyList l ↔ l.getLast? ≠ some 0 := Iff.rfl

theorem isCanonicalPolyList_polyToList (p : ℤ[X]) : IsCanonicalPolyList (polyToList p) := by
  unfold IsCanonicalPolyList polyToList
  split_ifs with hp
  · simp
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem?_map]
    have hlt : p.natDegree < p.natDegree + 1 := Nat.lt_succ_self _
    rw [List.getElem?_range hlt]
    simp [Polynomial.leadingCoeff_ne_zero.mpr hp]

theorem polyToList_listToPoly {l : List ℤ} (hl : IsCanonicalPolyList l) :
    polyToList (listToPoly l) = l := by
  unfold IsCanonicalPolyList at hl
  cases l with
  | nil => simp [listToPoly, polyToList]
  | cons a t =>
    have hne : listToPoly (a :: t) ≠ 0 := by
      intro h0
      have hlast : (a :: t).getLast (List.cons_ne_nil a t) = 0 := by
        have hlen : (a :: t).length - 1 < (a :: t).length := by simp
        have hc := congrArg (fun q : ℤ[X] ↦ q.coeff ((a :: t).length - 1)) h0
        rw [listToPoly_coeff, coeff_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlen, Option.getD_some] at hc
        rwa [← List.getLast_eq_getElem] at hc
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hl
      exact hl (congrArg some hlast)
    have hdeg : (listToPoly (a :: t)).natDegree = t.length := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rw [listToPoly_coeff, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
        rfl
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [listToPoly_coeff, List.getD_eq_getElem?_getD]
        have hlen : t.length < (a :: t).length := by simp
        rw [List.getElem?_eq_getElem hlen, Option.getD_some]
        have hlast : (a :: t)[t.length]'hlen = (a :: t).getLast (List.cons_ne_nil a t) := by
          simp [List.getLast_eq_getElem]
        rw [hlast]
        intro h0
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hl
        exact hl (congrArg some h0)
    rw [polyToList, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hdeg]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      Option.getD_some]

/-- Raw tuple representation of a `HypergeometricInput` over `Primcodable` types. -/
abbrev RawHypergeometricCode := List ℤ × List ℤ × (ℤ × ℕ) × (ℤ × ℕ)

/-- Canonical predicate characterizing raw tuples that encode a `HypergeometricInput`. -/
@[expose]
def IsCanonicalRawCode (c : RawHypergeometricCode) : Prop :=
  IsCanonicalPolyList c.1 ∧ IsCanonicalPolyList c.2.1 ∧
    (0 < c.2.2.1.2 ∧ c.2.2.1.1.natAbs.Coprime c.2.2.1.2) ∧
    (0 < c.2.2.2.2 ∧ c.2.2.2.1.natAbs.Coprime c.2.2.2.2)

instance : DecidablePred IsCanonicalPolyList := fun l ↦ by
  unfold IsCanonicalPolyList
  infer_instance

instance : DecidablePred IsCanonicalRawCode := fun c ↦ by
  unfold IsCanonicalRawCode
  infer_instance

private theorem primrec_list_getLast? {α : Type*} [Primcodable α] :
    Primrec (List.getLast? : List α → Option α) := by
  have h : (List.getLast? : List α → Option α) = fun l ↦ l.reverse.head? := by
    funext l
    simp
  rw [h]
  exact Primrec.list_head?.comp Primrec.list_reverse

private theorem primrecPred_isCanonicalPolyList : PrimrecPred IsCanonicalPolyList := by
  unfold IsCanonicalPolyList
  exact (Primrec.eq.comp primrec_list_getLast? (Primrec.const (some (0 : ℤ)))).not

private theorem primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Int.natAbs = fun z : ℤ ↦
      cond (Nat.bodd (Encodable.encode z)) ((Encodable.encode z).div2 + 1)
        (Encodable.encode z).div2 := by
    funext z
    cases z with
    | ofNat n =>
      change n = cond (Nat.bodd (2 * n)) ((2 * n).div2 + 1) (2 * n).div2
      simp [Nat.bodd_mul, Nat.div2_val]
    | negSucc n =>
      change n + 1 = cond (Nat.bodd (2 * n + 1)) ((2 * n + 1).div2 + 1) (2 * n + 1).div2
      simp [Nat.bodd_mul, Nat.div2_val]
  rw [h]
  exact Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.nat_div2.comp Primrec.encode)

private theorem primrecRel_nat_coprime : PrimrecRel Nat.Coprime := by
  have hiff : ∀ p : ℕ × ℕ,
      ((p.1 = 0 ∧ p.2 = 1) ∨
        (0 < p.1 ∧ ∀ d < p.1 + 1, ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0))) ↔
      p.1.Coprime p.2 := by
    rintro ⟨a, b⟩
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨ha, hall⟩)
      · exact (Nat.coprime_zero_left 1).mpr rfl
      · unfold Nat.Coprime
        by_contra hne
        have hpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
        have hgt : 1 < a.gcd b := Nat.lt_of_le_of_ne hpos (Ne.symm hne)
        have hle : a.gcd b < a + 1 := Nat.lt_succ_of_le (Nat.gcd_le_left b ha)
        exact hall (a.gcd b) hle ⟨hgt, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
          Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩
    · intro h
      by_cases ha : a = 0
      · left
        refine ⟨ha, ?_⟩
        subst ha
        exact (Nat.coprime_zero_left b).mp h
      · right
        refine ⟨Nat.pos_of_ne_zero ha, fun d _ hd ↦ ?_⟩
        have hdvd : d ∣ a.gcd b :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hd.2.1) (Nat.dvd_of_mod_eq_zero hd.2.2)
        rw [h] at hdvd
        have hle := Nat.le_of_dvd Nat.one_pos hdvd
        omega
  have hpred : PrimrecPred (fun p : ℕ × ℕ ↦
      (p.1 = 0 ∧ p.2 = 1) ∨
        (0 < p.1 ∧ ∀ d < p.1 + 1, ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0))) := by
    have h1 : PrimrecPred (fun p : ℕ × ℕ ↦ p.1 = 0 ∧ p.2 = 1) :=
      (Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 1))
    have hR : PrimrecRel (fun (d : ℕ) (p : ℕ × ℕ) ↦ ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) := by
      have ha : PrimrecPred (fun x : ℕ × (ℕ × ℕ) ↦ 1 < x.1) :=
        Primrec.nat_lt.comp (Primrec.const 1) Primrec.fst
      have hb : PrimrecPred (fun x : ℕ × (ℕ × ℕ) ↦ x.2.1 % x.1 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
          (Primrec.const 0)
      have hc : PrimrecPred (fun x : ℕ × (ℕ × ℕ) ↦ x.2.2 % x.1 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
          (Primrec.const 0)
      exact (ha.and (hb.and hc)).not
    have hforall : PrimrecPred (fun p : ℕ × ℕ ↦
        ∀ d < p.1 + 1, ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) := by
      have h' : PrimrecRel (fun (L : List ℕ) (p : ℕ × ℕ) ↦
          ∀ d ∈ L, ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) := PrimrecRel.forall_mem_list hR
      exact (h'.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) Primrec.id).of_eq
        (fun p ↦ by simp only [List.mem_range]; rfl)
    have h2 : PrimrecPred (fun p : ℕ × ℕ ↦
        0 < p.1 ∧ ∀ d < p.1 + 1, ¬ (1 < d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
      (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and hforall
    exact h1.or h2
  exact hpred.of_eq hiff

/-- Proof that `IsCanonicalRawCode` is primitive recursive. -/
theorem primrecPred_isCanonicalRawCode : PrimrecPred IsCanonicalRawCode := by
  unfold IsCanonicalRawCode
  have h1 : PrimrecPred (fun c : RawHypergeometricCode ↦ IsCanonicalPolyList c.1) :=
    primrecPred_isCanonicalPolyList.comp Primrec.fst
  have h2 : PrimrecPred (fun c : RawHypergeometricCode ↦ IsCanonicalPolyList c.2.1) :=
    primrecPred_isCanonicalPolyList.comp (Primrec.fst.comp Primrec.snd)
  have h3a : PrimrecPred (fun c : RawHypergeometricCode ↦ 0 < c.2.2.1.2) :=
    Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have h3b : PrimrecPred (fun c : RawHypergeometricCode ↦ c.2.2.1.1.natAbs.Coprime c.2.2.1.2) :=
    primrecRel_nat_coprime.comp
      (primrec_int_natAbs.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have h4a : PrimrecPred (fun c : RawHypergeometricCode ↦ 0 < c.2.2.2.2) :=
    Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h4b : PrimrecPred (fun c : RawHypergeometricCode ↦ c.2.2.2.1.natAbs.Coprime c.2.2.2.2) :=
    primrecRel_nat_coprime.comp
      (primrec_int_natAbs.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact h1.and (h2.and ((h3a.and h3b).and (h4a.and h4b)))

/-- Canonical equivalence between `HypergeometricInput` and canonical raw codes. -/
noncomputable def HypergeometricInput.codeEquiv :
    HypergeometricInput ≃ { c : RawHypergeometricCode // IsCanonicalRawCode c } where
  toFun inst :=
    ⟨(polyToList inst.f, polyToList inst.g, (inst.u₀.num, inst.u₀.den), (inst.t.num, inst.t.den)),
      ⟨isCanonicalPolyList_polyToList inst.f, isCanonicalPolyList_polyToList inst.g,
        ⟨inst.u₀.den_pos, inst.u₀.reduced⟩, ⟨inst.t.den_pos, inst.t.reduced⟩⟩⟩
  invFun c :=
    { f := listToPoly c.1.1
      g := listToPoly c.1.2.1
      u₀ := ⟨c.1.2.2.1.1, c.1.2.2.1.2, Nat.ne_of_gt c.2.2.2.1.1, c.2.2.2.1.2⟩
      t := ⟨c.1.2.2.2.1, c.1.2.2.2.2, Nat.ne_of_gt c.2.2.2.2.1, c.2.2.2.2.2⟩ }
  left_inv inst := by
    ext : 1
    · exact listToPoly_polyToList inst.f
    · exact listToPoly_polyToList inst.g
    · exact Rat.ext rfl rfl
    · exact Rat.ext rfl rfl
  right_inv c := by
    rcases c with ⟨⟨lf, lg, ⟨nu, du⟩, ⟨nt, dt⟩⟩, h1, h2, ⟨hu1, hu2⟩, ⟨ht1, ht2⟩⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    exact ⟨polyToList_listToPoly h1, polyToList_listToPoly h2⟩

noncomputable instance : Primcodable HypergeometricInput :=
  let : Primcodable { c : RawHypergeometricCode // IsCanonicalRawCode c } :=
    Primcodable.subtype primrecPred_isCanonicalRawCode
  Primcodable.ofEquiv { c : RawHypergeometricCode // IsCanonicalRawCode c }
    HypergeometricInput.codeEquiv

theorem primrec_input_code :
    Primrec (fun inst : HypergeometricInput ↦ (HypergeometricInput.codeEquiv inst).1) := by
  let : Primcodable { c : RawHypergeometricCode // IsCanonicalRawCode c } :=
    Primcodable.subtype primrecPred_isCanonicalRawCode
  have h1 : Primrec HypergeometricInput.codeEquiv :=
    (Primrec.of_equiv_iff HypergeometricInput.codeEquiv).mpr Primrec.id
  exact Primrec.subtype_val.comp h1

theorem primrec_input_fList : Primrec (fun inst : HypergeometricInput ↦ polyToList inst.f) :=
  Primrec.fst.comp primrec_input_code

theorem primrec_input_gList : Primrec (fun inst : HypergeometricInput ↦ polyToList inst.g) :=
  Primrec.fst.comp (Primrec.snd.comp primrec_input_code)

theorem primrec_input_u0Num : Primrec (fun inst : HypergeometricInput ↦ inst.u₀.num) :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_input_code)))

theorem primrec_input_u0Den : Primrec (fun inst : HypergeometricInput ↦ inst.u₀.den) :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_input_code)))

theorem primrec_input_tNum : Primrec (fun inst : HypergeometricInput ↦ inst.t.num) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_input_code)))

theorem primrec_input_tDen : Primrec (fun inst : HypergeometricInput ↦ inst.t.den) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_input_code)))

/-- Standing validity assumption for Equation `(1)`: `f(x)` has no non-negative integer zeros. -/
def HypergeometricInput.IsValid (inst : HypergeometricInput) : Prop :=
  ∀ n : ℕ, inst.f.eval (n : ℤ) ≠ 0

theorem HypergeometricInput.isValid_iff (inst : HypergeometricInput) :
    inst.IsValid ↔ ∀ n : ℕ, inst.f.eval (n : ℤ) ≠ 0 := Iff.rfl

theorem HypergeometricInput.IsValid.eval_ne_zero {inst : HypergeometricInput}
    (hv : inst.IsValid) (n : ℕ) : inst.f.eval (n : ℤ) ≠ 0 := hv n

/-- The rational hypergeometric sequence `⟨u_n⟩_{n=0}^∞` defined by `u_0 = inst.u₀` and
`f(n) u_n = g(n) u_{n-1}` for `n ≥ 1`. -/
noncomputable def HypergeometricInput.seq (inst : HypergeometricInput) : ℕ → ℚ
  | 0 => inst.u₀
  | n + 1 =>
    (((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)) *
      inst.seq n

@[simp]
theorem HypergeometricInput.seq_zero (inst : HypergeometricInput) :
    inst.seq 0 = inst.u₀ := by
  rw [HypergeometricInput.seq]

@[simp]
theorem HypergeometricInput.seq_succ (inst : HypergeometricInput) (n : ℕ) :
    inst.seq (n + 1) =
      (((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) /
        ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)) * inst.seq n := by
  rw [HypergeometricInput.seq]

/-- The sequence `inst.seq` satisfies Equation `(1)`: `f(n) u_n - g(n) u_{n-1} = 0` for `n ≥ 1`. -/
theorem HypergeometricInput.seq_recurrence {inst : HypergeometricInput} (hv : inst.IsValid)
    (n : ℕ) :
    ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * inst.seq (n + 1) -
      ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * inst.seq n = 0 := by
  have hf : ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast hv (n + 1)
  rw [seq_succ]
  field_simp [hf]
  ring

/-- Uniqueness of the hypergeometric sequence determined by Equation `(1)` and `u_0`. -/
theorem HypergeometricInput.seq_unique {inst : HypergeometricInput} (hv : inst.IsValid)
    {u : ℕ → ℚ} (hu0 : u 0 = inst.u₀)
    (hrec : ∀ n : ℕ,
      ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * u (n + 1) -
        ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * u n = 0) :
    u = inst.seq := by
  funext n
  induction n with
  | zero => exact hu0
  | succ n ih =>
    have hf : ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hv (n + 1)
    have h1 : ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * u (n + 1) =
        ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) * u n := sub_eq_zero.mp (hrec n)
    rw [seq_succ, ← ih]
    field_simp [hf]
    linarith

/-- Explicit product formula `u_n = u_0 * ∏_{k=1}^n g(k) / f(k)`. -/
theorem HypergeometricInput.seq_eq_mul_prod (inst : HypergeometricInput) (n : ℕ) :
    inst.seq n =
      inst.u₀ * ∏ k ∈ Finset.Icc 1 n,
        (((inst.g.eval (k : ℤ) : ℤ) : ℚ) / ((inst.f.eval (k : ℤ) : ℤ) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seq_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    ring

/-- The Membership Problem predicate: does there exist `n ∈ ℕ` with `u_n = t`? -/
def HypergeometricInput.HasTarget (inst : HypergeometricInput) : Prop :=
  ∃ n : ℕ, inst.seq n = inst.t

theorem HypergeometricInput.hasTarget_iff (inst : HypergeometricInput) :
    inst.HasTarget ↔ ∃ n : ℕ, inst.seq n = inst.t := Iff.rfl

/-- Standard form conditions `(S1)`–`(S4)` from Section 2 (`main.tex:232-233`). -/
def HypergeometricInput.IsStandardForm (inst : HypergeometricInput) : Prop :=
  inst.u₀ = 1 ∧
    (∀ n : ℕ, 0 < n → inst.g.eval (n : ℤ) ≠ 0) ∧
    inst.t ≠ 0 ∧
    inst.f.natDegree = inst.g.natDegree ∧
    inst.f.leadingCoeff = inst.g.leadingCoeff

theorem HypergeometricInput.isStandardForm_iff (inst : HypergeometricInput) :
    inst.IsStandardForm ↔
      inst.u₀ = 1 ∧
        (∀ n : ℕ, 0 < n → inst.g.eval (n : ℤ) ≠ 0) ∧
        inst.t ≠ 0 ∧
        inst.f.natDegree = inst.g.natDegree ∧
        inst.f.leadingCoeff = inst.g.leadingCoeff := Iff.rfl

/-- The integer sequence `u_n = ∏_{k=1}^n f(k)` satisfying the monic recurrence
`u_n = f(n) u_{n-1}`, `u_0 = 1` (Equation `(2)` of `main.tex`). -/
noncomputable def monicSeq (f : ℤ[X]) : ℕ → ℤ
  | 0 => 1
  | n + 1 => f.eval ((n + 1 : ℕ) : ℤ) * monicSeq f n

@[simp]
theorem monicSeq_zero (f : ℤ[X]) : monicSeq f 0 = 1 := by
  rw [monicSeq]

@[simp]
theorem monicSeq_succ (f : ℤ[X]) (n : ℕ) :
    monicSeq f (n + 1) = f.eval ((n + 1 : ℕ) : ℤ) * monicSeq f n := by
  rw [monicSeq]

theorem monicSeq_eq_prod (f : ℤ[X]) (n : ℕ) :
    monicSeq f n = ∏ k ∈ Finset.Icc 1 n, f.eval (k : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [monicSeq_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    ring

theorem monicSeq_ne_zero {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (n : ℕ) :
    monicSeq f n ≠ 0 := by
  rw [monicSeq_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hf k

theorem HypergeometricInput.seq_eq_u₀_mul_monicSeq_div (inst : HypergeometricInput) (n : ℕ) :
    inst.seq n = inst.u₀ * ((monicSeq inst.g n : ℚ) / (monicSeq inst.f n : ℚ)) := by
  rw [seq_eq_mul_prod, monicSeq_eq_prod, monicSeq_eq_prod]
  push_cast
  rw [Finset.prod_div_distrib]

/-- An integer `a` is a quadratic residue modulo a prime `p` (`a ∈ \mathcal{L}_p`,
`main.tex:270-272`) if `p` is prime, `a` is a square modulo `p`, and `a` and `p` are coprime. -/
def IsQuadraticResidueMod (a : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ (∃ x : ℤ, (x : ZMod p) ^ 2 = (a : ZMod p)) ∧ IsCoprime a (p : ℤ)

theorem isQuadraticResidueMod_iff (a : ℤ) (p : ℕ) :
    IsQuadraticResidueMod a p ↔
      p.Prime ∧ (∃ x : ℤ, (x : ZMod p) ^ 2 = (a : ZMod p)) ∧ IsCoprime a (p : ℤ) := Iff.rfl

theorem isQuadraticResidueMod_iff_legendreSym_eq_one {a : ℤ} {p : ℕ} [Fact p.Prime] :
    IsQuadraticResidueMod a p ↔ legendreSym p a = 1 := by
  constructor
  · rintro ⟨_, ⟨x, hx⟩, hcop⟩
    have hndvd : ¬ ((p : ℤ) ∣ a) := by
      intro hdvd
      have hunit : IsUnit (p : ℤ) := by
        rcases hcop with ⟨u, v, huv⟩
        rcases hdvd with ⟨k, rfl⟩
        exact isUnit_iff_exists_inv.mpr ⟨u * k + v, by linear_combination huv⟩
      have h1 : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
      have : p = 1 := by simpa using h1
      exact (Fact.out : p.Prime).ne_one this
    have hne : (a : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [legendreSym.eq_one_iff p hne]
    exact ⟨(x : ZMod p), by rw [← sq, hx]⟩
  · intro hleg
    have hp : p.Prime := Fact.out
    have hne : (a : ZMod p) ≠ 0 := by
      intro h0
      have := (legendreSym.eq_zero_iff p a).mpr h0
      omega
    have hsq : IsSquare (a : ZMod p) := (legendreSym.eq_one_iff p hne).mp hleg
    rcases hsq with ⟨y, hy⟩
    have hndvd : ¬ ((p : ℤ) ∣ a) := by
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcop : IsCoprime a (p : ℤ) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpz.coprime_iff_not_dvd.mpr hndvd).symm
    refine ⟨hp, ⟨y.val, ?_⟩, hcop⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, sq, ← hy]

/-- A prime `p` is a *Hensel prime* for `f ∈ ℤ[X]` (`main.tex:339-341`, with the standing
non-vanishing modulo `p` from `main.tex:348`) if `p` is prime, `f` does not vanish modulo `p`,
and `p` does not divide the discriminant of any irreducible factor of `f` in `ℤ[X]`. -/
def IsHenselPrime (f : ℤ[X]) (p : ℕ) : Prop :=
  p.Prime ∧ f.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    ∀ q : ℤ[X], Irreducible q → q ∣ f → ¬ ((p : ℤ) ∣ q.discr)

theorem isHenselPrime_iff (f : ℤ[X]) (p : ℕ) :
    IsHenselPrime f p ↔
      p.Prime ∧ f.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
        ∀ q : ℤ[X], Irreducible q → q ∣ f → ¬ ((p : ℤ) ∣ q.discr) := Iff.rfl

/-- The number of roots of `f ∈ ℤ[X]` in `ℤ/pℤ`, counted with multiplicity (`main.tex:345-349`),
defined as `0` when `p` is not prime. -/
noncomputable def numRootsMod (f : ℤ[X]) (p : ℕ) : ℕ :=
  if h : p.Prime then
    let : Fact p.Prime := ⟨h⟩
    (f.map (Int.castRingHom (ZMod p))).roots.card
  else 0

theorem numRootsMod_of_prime (f : ℤ[X]) (p : ℕ) [hp : Fact p.Prime] :
    numRootsMod f p = (f.map (Int.castRingHom (ZMod p))).roots.card := by
  simp [numRootsMod, hp.out]

/-- The recurrence `(f, g)` is `p`-symmetric (`main.tex:609-614`) if `p` is a Hensel prime for
`f * g` and `f` and `g` have the same number of roots in `ℤ/pℤ` (counted with multiplicity). -/
def IsPSymmetric (f g : ℤ[X]) (p : ℕ) : Prop :=
  IsHenselPrime (f * g) p ∧ numRootsMod f p = numRootsMod g p

theorem isPSymmetric_iff (f g : ℤ[X]) (p : ℕ) :
    IsPSymmetric f g p ↔ IsHenselPrime (f * g) p ∧ numRootsMod f p = numRootsMod g p := Iff.rfl

/-- The recurrence `(f, g)` is `p`-asymmetric (`main.tex:609-614`) if `p` is a Hensel prime for
`f * g` and `f` and `g` have different numbers of roots in `ℤ/pℤ` (counted with multiplicity). -/
def IsPAsymmetric (f g : ℤ[X]) (p : ℕ) : Prop :=
  IsHenselPrime (f * g) p ∧ numRootsMod f p ≠ numRootsMod g p

theorem isPAsymmetric_iff (f g : ℤ[X]) (p : ℕ) :
    IsPAsymmetric f g p ↔ IsHenselPrime (f * g) p ∧ numRootsMod f p ≠ numRootsMod g p := Iff.rfl

/-- The splitting field of `f ∈ ℤ[X]` inside `AlgebraicClosure ℚ`, defined as the subfield
generated over `ℚ` by the roots of `f` in `AlgebraicClosure ℚ`. -/
noncomputable def polySplittingField (f : ℤ[X]) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ ((f.map (Int.castRingHom (AlgebraicClosure ℚ))).rootSet
    (AlgebraicClosure ℚ))

theorem polySplittingField_eq_adjoin (f : ℤ[X]) :
    polySplittingField f =
      IntermediateField.adjoin ℚ ((f.map (Int.castRingHom (AlgebraicClosure ℚ))).rootSet
        (AlgebraicClosure ℚ)) := by
  rw [polySplittingField]

/-- Two polynomials `f, g ∈ ℤ[X]` have distinct splitting fields over `ℚ`
(Theorem `theo-distinctsplit`, `main.tex:670-674`). -/
def HasDistinctSplittingFields (f g : ℤ[X]) : Prop :=
  polySplittingField f ≠ polySplittingField g

theorem hasDistinctSplittingFields_iff (f g : ℤ[X]) :
    HasDistinctSplittingFields f g ↔ polySplittingField f ≠ polySplittingField g := Iff.rfl

/-- Both `f` and `g` are monic polynomials in `ℤ[X]` that split completely over some quadratic
(degree-2) extension `K` of `ℚ` (Theorem `theo-decide-quad`, `main.tex:767-773`). -/
def IsMonicQuadraticSplit (f g : ℤ[X]) : Prop :=
  f.Monic ∧ g.Monic ∧
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      Module.finrank ℚ K = 2 ∧
      (f.map (Int.castRingHom K)).Splits ∧
      (g.map (Int.castRingHom K)).Splits

theorem isMonicQuadraticSplit_iff (f g : ℤ[X]) :
    IsMonicQuadraticSplit f g ↔
      f.Monic ∧ g.Monic ∧
        ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
          Module.finrank ℚ K = 2 ∧
          (f.map (Int.castRingHom K)).Splits ∧
          (g.map (Int.castRingHom K)).Splits := Iff.rfl

/-- Genuine partial-recursive decidability of a predicate `P` on a promise class `C` of inputs:
there exists a partial-recursive procedure `alg : α →. Bool` (`Partrec alg`) that halts on every
input satisfying `C` and returns `true` iff `P` holds. -/
def IsDecidableOn {α : Type*} [Primcodable α] (C P : α → Prop) : Prop :=
  ∃ alg : α →. Bool, Partrec alg ∧ ∀ x, C x → ∃ b : Bool, alg x = Part.some b ∧ (b = true ↔ P x)

theorem isDecidableOn_iff {α : Type*} [Primcodable α] (C P : α → Prop) :
    IsDecidableOn C P ↔
      ∃ alg : α →. Bool, Partrec alg ∧
        ∀ x, C x → ∃ b : Bool, alg x = Part.some b ∧ (b = true ↔ P x) := Iff.rfl

end Papers.arxiv_2303_09204
