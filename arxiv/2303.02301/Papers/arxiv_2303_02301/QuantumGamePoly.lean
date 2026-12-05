module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Papers.arxiv_2303_02301.QuantumGames

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Encoded Nonlocal Games, Polynomial Square-Root Approximations, and Rational POVMs

This module provides the effective encodings and quantitative `⋆`-polynomial approximations used in
Definitions 13--14 and the proof of Theorem 15 (`\label{KEP4}`, `main.tex:548–578`) of Fox,
Goldbring, and Hart (`arXiv:2303.02301`):

* `EncodedNonlocalGame`: `Primcodable` finite nonlocal games with rational question distributions,
  equipped with genuine binary encoding `encEncodedNonlocalGame : EncodedNonlocalGame ↪ List Bool`
  and conversion `toNonlocalGame`.
* `sqrtReal`, `sqrtPoly`, `ozawaPoly`, and `gameOpTemplatePoly`: computable rational `⋆`-polynomial
  approximations to `A^{1/2}`, Ozawa's product `A • B`, and `𝔊(A, B)` within operator-norm error
  `≤ 1 / 8` on all exact `𝔊`-measurements.
* `sumSqPoly` and `povmPoly`: exact rational POVM parameterizations in presented C\*-algebras and
  their norm density in all POVMs.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section BinaryGameEncoding

/-- Exact rational sum `(num, den)` (`den > 0`) of a list of nonnegative `RatCode`s. -/
def sumNonnegRatCodes (L : List RatCode) : ℕ × ℕ :=
  L.foldr (fun r acc ↦ (r.posPart * acc.2 + acc.1 * r.den, r.den * acc.2)) (0, 1)

theorem primrec_sumNonnegRatCodes : Primrec sumNonnegRatCodes := by
  let X := List RatCode × (RatCode × (ℕ × ℕ))
  have hr : Primrec (fun x : X ↦ x.2.1) := Primrec.fst.comp Primrec.snd
  have hacc1 : Primrec (fun x : X ↦ x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hacc2 : Primrec (fun x : X ↦ x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpos : Primrec (fun x : X ↦ (x.2.1).posPart) :=
    (Primrec.fst.comp RatCode.primrec_parts).comp hr
  have hden : Primrec (fun x : X ↦ (x.2.1).den) :=
    (Primrec.snd.comp (Primrec.snd.comp RatCode.primrec_parts)).comp hr
  have hstep : Primrec (fun x : X ↦
      ((x.2.1).posPart * x.2.2.2 + x.2.2.1 * (x.2.1).den, (x.2.1).den * x.2.2.2)) :=
    Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hpos hacc2) (Primrec.nat_mul.comp hacc1 hden))
      (Primrec.nat_mul.comp hden hacc2)
  exact (Primrec.list_foldr Primrec.id (Primrec.const ((0, 1) : ℕ × ℕ))
    (Primrec.to₂ hstep)).of_eq fun _ ↦ rfl

theorem sumNonnegRatCodes_snd_pos : ∀ L : List RatCode, 0 < (sumNonnegRatCodes L).2
  | [] => zero_lt_one
  | r :: tl => Nat.mul_pos r.den_pos (sumNonnegRatCodes_snd_pos tl)

theorem sumNonnegRatCodes_eq_sum : ∀ (L : List RatCode),
    (∀ r ∈ L, r.negPart = 0) →
    (L.map RatCode.val).sum =
      ((sumNonnegRatCodes L).1 : ℚ) / ((sumNonnegRatCodes L).2 : ℚ)
  | [], _ => by simp [sumNonnegRatCodes]
  | r :: tl, hnn => by
    have hr0 : r.negPart = 0 := hnn r List.mem_cons_self
    have htl := sumNonnegRatCodes_eq_sum tl fun x hx ↦ hnn x (List.mem_cons_of_mem r hx)
    have hr_val : r.val = (r.posPart : ℚ) / (r.den : ℚ) := by
      rw [r.val_eq_div, hr0]; simp
    have hd1 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hd2 : ((sumNonnegRatCodes tl).2 : ℚ) ≠ 0 := by
      exact_mod_cast (sumNonnegRatCodes_snd_pos tl).ne'
    have hcons : sumNonnegRatCodes (r :: tl) =
        (r.posPart * (sumNonnegRatCodes tl).2 + (sumNonnegRatCodes tl).1 * r.den,
          r.den * (sumNonnegRatCodes tl).2) := rfl
    simp only [List.map_cons, List.sum_cons, htl, hr_val, hcons]
    rw [div_add_div _ _ hd1 hd2]
    push_cast
    ring

/-- Raw tuple `(n, k, piRat, decList)` underlying an `EncodedNonlocalGame`. -/
abbrev RawGameTuple : Type :=
  ℕ × ℕ × List RatCode × List Bool

/-- Boolean validity check on `RawGameTuple`: `piRat` has length `n * n`, nonnegative entries
summing to `1`, and `decList` has length `n * n * k * k`. -/
def isValidRawGameTuple (t : RawGameTuple) : Bool :=
  let n := t.1
  let k := t.2.1
  let piRat := t.2.2.1
  let decList := t.2.2.2
  decide (piRat.length = n * n) &&
    piRat.all (fun r ↦ decide (r.negPart = 0)) &&
    decide ((sumNonnegRatCodes piRat).1 = (sumNonnegRatCodes piRat).2) &&
    decide (decList.length = n * n * k * k)

theorem primrec_isValidRawGameTuple : Primrec isValidRawGameTuple := by
  have hn : Primrec (fun t : RawGameTuple ↦ t.1) := Primrec.fst
  have hk : Primrec (fun t : RawGameTuple ↦ t.2.1) := Primrec.fst.comp Primrec.snd
  have hpi : Primrec (fun t : RawGameTuple ↦ t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hdec : Primrec (fun t : RawGameTuple ↦ t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hn2 : Primrec (fun t : RawGameTuple ↦ t.1 * t.1) := Primrec.nat_mul.comp hn hn
  have hk2 : Primrec (fun t : RawGameTuple ↦ t.2.1 * t.2.1) := Primrec.nat_mul.comp hk hk
  have hlen1 : Primrec (fun t : RawGameTuple ↦ decide (t.2.2.1.length = t.1 * t.1)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hpi) hn2).decide
  have hall : Primrec (fun t : RawGameTuple ↦ t.2.2.1.all fun r ↦ decide (r.negPart = 0)) :=
    Primrec.list_all hpi
      (Primrec.to₂
        ((Primrec.eq.comp
          ((Primrec.fst.comp (Primrec.snd.comp RatCode.primrec_parts)).comp Primrec.snd)
          (Primrec.const 0)).decide))
  have hsum_pair : Primrec (fun t : RawGameTuple ↦ sumNonnegRatCodes t.2.2.1) :=
    primrec_sumNonnegRatCodes.comp hpi
  have hsum1 : Primrec (fun t : RawGameTuple ↦
      decide ((sumNonnegRatCodes t.2.2.1).1 = (sumNonnegRatCodes t.2.2.1).2)) :=
    (Primrec.eq.comp (Primrec.fst.comp hsum_pair) (Primrec.snd.comp hsum_pair)).decide
  have hlen2 : Primrec (fun t : RawGameTuple ↦
      decide (t.2.2.2.length = t.1 * t.1 * t.2.1 * t.2.1)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hdec)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn2 hk) hk)).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hlen1 hall) hsum1) hlen2

/-- Finite nonlocal game with rational question distribution, suitable for complexity-theoretic
reductions (`Definitions 13 and 14`, `main.tex:548–566`). -/
@[ext]
structure EncodedNonlocalGame where
  /-- Number of questions `n` per player. -/
  n : ℕ
  /-- Number of answers `k` per player. -/
  k : ℕ
  /-- Flattened `n × n` table of rational question probabilities. -/
  piRat : List RatCode
  /-- Flattened `n × n × k × k` Boolean decision table. -/
  decList : List Bool
  /-- Validity of table lengths and probability normalization. -/
  valid : isValidRawGameTuple (n, k, piRat, decList) = true
  deriving DecidableEq

namespace EncodedNonlocalGame

/-- Equivalence between `EncodedNonlocalGame` and the primitive-recursive subtype of
`RawGameTuple`. -/
def equivSubtype : EncodedNonlocalGame ≃ {t : RawGameTuple // isValidRawGameTuple t = true} where
  toFun E := ⟨(E.n, E.k, E.piRat, E.decList), E.valid⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2⟩
  left_inv E := by cases E; rfl
  right_inv t := by rcases t with ⟨⟨n, k, pi, d⟩, hv⟩; rfl

instance instPrimcodable : Primcodable EncodedNonlocalGame :=
  let hp : PrimrecPred (fun t : RawGameTuple ↦ isValidRawGameTuple t = true) :=
    Primrec.eq.comp primrec_isValidRawGameTuple (Primrec.const true)
  let _ : Primcodable {t : RawGameTuple // isValidRawGameTuple t = true} := Primcodable.subtype hp
  Primcodable.ofEquiv {t : RawGameTuple // isValidRawGameTuple t = true} equivSubtype

theorem primrec_toRaw :
    Primrec (fun E : EncodedNonlocalGame ↦ (E.n, E.k, E.piRat, E.decList)) := by
  let hp : PrimrecPred (fun t : RawGameTuple ↦ isValidRawGameTuple t = true) :=
    Primrec.eq.comp primrec_isValidRawGameTuple (Primrec.const true)
  let _ : Primcodable {t : RawGameTuple // isValidRawGameTuple t = true} := Primcodable.subtype hp
  have heq : Primrec equivSubtype :=
    Primrec.encode_iff.mp (Primrec.encode (α := EncodedNonlocalGame))
  exact (Primrec.subtype_val (hp := hp)).comp heq

theorem valid_iff (E : EncodedNonlocalGame) :
    E.piRat.length = E.n * E.n ∧
      (∀ r ∈ E.piRat, r.negPart = 0) ∧
      (E.piRat.map RatCode.val).sum = 1 ∧
      E.decList.length = E.n * E.n * E.k * E.k := by
  have hv := E.valid
  simp only [isValidRawGameTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨h1, h2, ?_, h4⟩
  rw [sumNonnegRatCodes_eq_sum E.piRat h2, h3]
  have hpos : (0 : ℚ) < ((sumNonnegRatCodes E.piRat).2 : ℚ) :=
    by exact_mod_cast sumNonnegRatCodes_snd_pos E.piRat
  exact div_self hpos.ne'

end EncodedNonlocalGame

theorem isValidRawGameTuple_eq_true {n k : ℕ} {piRat : List RatCode} {decList : List Bool}
    (hlen1 : piRat.length = n * n) (hnn : ∀ r ∈ piRat, r.negPart = 0)
    (hsum1 : (piRat.map RatCode.val).sum = 1) (hlen2 : decList.length = n * n * k * k) :
    isValidRawGameTuple (n, k, piRat, decList) = true := by
  simp only [isValidRawGameTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hlen1, hnn⟩, ?_⟩, hlen2⟩
  have hsum := sumNonnegRatCodes_eq_sum piRat hnn
  rw [hsum1] at hsum
  have hne : ((sumNonnegRatCodes piRat).2 : ℚ) ≠ 0 :=
    by exact_mod_cast (sumNonnegRatCodes_snd_pos piRat).ne'
  have hq : ((sumNonnegRatCodes piRat).1 : ℚ) = ((sumNonnegRatCodes piRat).2 : ℚ) :=
    (div_eq_one_iff_eq hne).mp hsum.symm
  exact_mod_cast hq

namespace EncodedNonlocalGame

/-- Convert `E : EncodedNonlocalGame` to its semantic `NonlocalGame E.n E.k`. -/
@[expose] def toNonlocalGame (E : EncodedNonlocalGame) : NonlocalGame E.n E.k where
  pi xy := ((E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val : ℝ)
  pi_nonneg xy := by
    obtain ⟨hlen, hnn, -, -⟩ := E.valid_iff
    have hidx : xy.1.val * E.n + xy.2.val < E.piRat.length := by
      rw [hlen]
      nlinarith [xy.1.isLt, xy.2.isLt]
    have hmem : E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩ ∈ E.piRat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact List.getElem_mem hidx
    have hneg0 : (E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).negPart = 0 := hnn _ hmem
    have hval := (E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val_eq_div
    rw [hneg0] at hval
    simp only [Nat.cast_zero, sub_zero] at hval
    have hq_nn : (0 : ℚ) ≤ (E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val := by
      rw [hval]; positivity
    exact_mod_cast hq_nn
  sum_pi_eq_one := by
    obtain ⟨hlen, -, hsum1, -⟩ := E.valid_iff
    have hbij : (∑ xy : Fin E.n × Fin E.n,
        (E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val) =
        (E.piRat.map RatCode.val).sum := by
      rw [Fintype.sum_prod_type]
      have hlist_range : (E.piRat.map RatCode.val).sum =
          ((List.range (E.n * E.n)).map fun i ↦ (E.piRat.getD i ⟨0⟩).val).sum := by
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          have hi : i < E.piRat.length := by simpa using h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rfl
      rw [hlist_range]
      suffices ∀ a : ℕ,
          ((List.range (a * E.n)).map fun i ↦ (E.piRat.getD i ⟨0⟩).val).sum =
            ∑ u : Fin a, ∑ v : Fin E.n, (E.piRat.getD (u.val * E.n + v.val) ⟨0⟩).val from
        (this E.n).symm
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih,
          Fin.sum_univ_castSucc]
        congr 1
        rw [Fin.sum_univ_def]
        congr 1
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp [add_comm (a * E.n)]
    have hreal : (∑ xy : Fin E.n × Fin E.n,
        ((E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val : ℝ)) =
        (((∑ xy : Fin E.n × Fin E.n,
          (E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val) : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hreal, hbij, hsum1, Rat.cast_one]
  D x y a b :=
    E.decList.getD
      (((x.val * E.n + y.val) * E.k + a.val) * E.k + b.val) false

@[simp]
theorem toNonlocalGame_pi (E : EncodedNonlocalGame) (xy : Fin E.n × Fin E.n) :
    E.toNonlocalGame.pi xy = ((E.piRat.getD (xy.1.val * E.n + xy.2.val) ⟨0⟩).val : ℝ) := by rfl

@[simp]
theorem toNonlocalGame_D (E : EncodedNonlocalGame) (x y : Fin E.n) (a b : Fin E.k) :
    E.toNonlocalGame.D x y a b =
      E.decList.getD (((x.val * E.n + y.val) * E.k + a.val) * E.k + b.val) false := by rfl

end EncodedNonlocalGame

/-- Binary encoding `RatCode ↪ List Bool` via `(posPart, negPart, den)` in binary (`encNat`). -/
def encRatCode : RatCode ↪ List Bool where
  toFun r :=
    Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
      (r.posPart, r.negPart, r.den)
  inj' r₁ r₂ h := by
    have hinj := (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)).injective h
    rcases Prod.mk.inj hinj with ⟨hp, hnd⟩
    rcases Prod.mk.inj hnd with ⟨hn, hd⟩
    ext
    rw [r₁.val_eq_div, r₂.val_eq_div, hp, hn, hd]

/-- Canonical binary encoding `EncodedNonlocalGame ↪ List Bool` built from `CslibFrontier`'s
binary encodings `encNat`, `encPair`, `encList`, and `encBits`. -/
def encEncodedNonlocalGame : EncodedNonlocalGame ↪ List Bool where
  toFun E :=
    Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encRatCode)
          Turing.MultiTapeTM.encBits))
      (E.n, E.k, E.piRat, E.decList)
  inj' E₁ E₂ h := by
    have hinj :=
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encRatCode)
            Turing.MultiTapeTM.encBits))).injective h
    rcases Prod.mk.inj hinj with ⟨hn, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hk, hpd⟩
    rcases Prod.mk.inj hpd with ⟨hpi, hdec⟩
    ext <;> simp [hn, hk, hpi, hdec]

private lemma primrec_frame : Primrec Turing.MultiTapeTM.frame := by
  have hflat : Primrec (fun w : List Bool ↦ w.flatMap fun b ↦ [true, b]) :=
    Primrec.list_flatMap Primrec.id
      (Primrec.to₂
        (Primrec.list_cons.comp (Primrec.const true)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  exact Primrec.list_append.comp hflat (Primrec.const [false])

private lemma primrec_incr_true : Primrec (Turing.MultiTapeTM.NatSucc.incr true) := by
  -- Fold from right to left tracking `(out_if_no_carry, out_if_carry)`:
  let step (b : Bool) (acc : List Bool × List Bool) : List Bool × List Bool :=
    (b :: acc.1, bif b then false :: acc.2 else true :: acc.1)
  have hfold : Primrec (fun l : List Bool ↦ l.foldr step ([], [true])) := by
    let X := List Bool × (Bool × (List Bool × List Bool))
    have hb : Primrec (fun x : X ↦ x.2.1) := Primrec.fst.comp Primrec.snd
    have ha1 : Primrec (fun x : X ↦ x.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha2 : Primrec (fun x : X ↦ x.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hstep : Primrec (fun x : X ↦ step x.2.1 x.2.2) :=
      Primrec.pair (Primrec.list_cons.comp hb ha1)
        (Primrec.cond hb
          (Primrec.list_cons.comp (Primrec.const false) ha2)
          (Primrec.list_cons.comp (Primrec.const true) ha1))
    exact (Primrec.list_foldr Primrec.id
      (Primrec.const (([], [true]) : List Bool × List Bool)) (Primrec.to₂ hstep)).of_eq fun _ ↦ rfl
  refine (Primrec.snd.comp hfold).of_eq fun l ↦ ?_
  suffices l.foldr step ([], [true]) = (l, Turing.MultiTapeTM.NatSucc.incr true l) by
    rw [this]
  induction l with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldr_cons, ih, step]
    cases b <;> rfl

private lemma primrec_encNat : Primrec Turing.MultiTapeTM.encNat := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
    (Primrec.to₂ (primrec_incr_true.comp (Primrec.snd.comp Primrec.snd)))).of_eq fun n ↦ ?_
  change Nat.rec ([] : List Bool) (fun _ acc ↦ Turing.MultiTapeTM.NatSucc.incr true acc) n = n.bits
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih, Turing.MultiTapeTM.NatSucc.bits_succ]

private lemma primrec_encPair {α β : Type*} [Primcodable α] [Primcodable β]
    {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool} (h₁ : Primrec e₁) (h₂ : Primrec e₂) :
    Primrec (Turing.MultiTapeTM.encPair e₁ e₂) :=
  Primrec.list_append.comp (primrec_frame.comp (h₁.comp Primrec.fst)) (h₂.comp Primrec.snd)

private lemma primrec_encList {α : Type*} [Primcodable α] {e : α ↪ List Bool} (he : Primrec e) :
    Primrec (Turing.MultiTapeTM.encList e) :=
  Primrec.list_flatMap Primrec.id (Primrec.to₂ (primrec_frame.comp (he.comp Primrec.snd)))

theorem primrec_encEncodedNonlocalGame : Primrec encEncodedNonlocalGame := by
  have hencRat : Primrec encRatCode :=
    (primrec_encPair primrec_encNat (primrec_encPair primrec_encNat primrec_encNat)).comp
      RatCode.primrec_parts
  have hencTuple : Primrec
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encRatCode)
            Turing.MultiTapeTM.encBits))) :=
    primrec_encPair primrec_encNat
      (primrec_encPair primrec_encNat
        (primrec_encPair (primrec_encList hencRat) Primrec.id))
  exact hencTuple.comp EncodedNonlocalGame.primrec_toRaw

theorem computable_encEncodedNonlocalGame : _root_.Computable encEncodedNonlocalGame :=
  primrec_encEncodedNonlocalGame.to_comp

end BinaryGameEncoding

section PolynomialSqrtAndGameOperator

/-- Iterative polynomial approximation `Q_0(t) = 0`, `Q_{r+1}(t) = Q_r(t) + (t - Q_r(t)^2) / 2`
converging uniformly to `√t` on `[0, 1]`. -/
noncomputable def sqrtReal : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r + 1, t => sqrtReal r t + (1 / 2 : ℝ) * (t - (sqrtReal r t) ^ 2)

theorem continuous_sqrtReal (r : ℕ) : Continuous (sqrtReal r) := by
  induction r with
  | zero => exact continuous_const
  | succ r ih =>
    change Continuous (fun t ↦ sqrtReal r t + (1 / 2 : ℝ) * (t - (sqrtReal r t) ^ 2))
    exact ih.add (continuous_const.mul (continuous_id.sub (ih.pow 2)))

theorem sqrtReal_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ r : ℕ, 0 ≤ sqrtReal r t ∧ sqrtReal r t ≤ Real.sqrt t ∧
      Real.sqrt t - sqrtReal r t ≤ Real.sqrt t * (1 - Real.sqrt t / 2) ^ r
  | 0 => ⟨le_rfl, Real.sqrt_nonneg t, by simp [sqrtReal]⟩
  | r + 1 => by
    obtain ⟨hs0, hsu, herr⟩ := sqrtReal_bounds ht0 ht1 r
    set u := Real.sqrt t
    set s := sqrtReal r t
    have hu0 : 0 ≤ u := Real.sqrt_nonneg t
    have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hu_sq : u ^ 2 = t := Real.sq_sqrt ht0
    have hnext_eq : sqrtReal (r + 1) t = s + (1 / 2 : ℝ) * ((u - s) * (u + s)) := by
      change s + (1 / 2 : ℝ) * (t - s ^ 2) = _
      rw [← hu_sq]; ring
    have hdiff_eq : u - sqrtReal (r + 1) t = (u - s) * (1 - (u + s) / 2) := by
      rw [hnext_eq]; ring
    have hfac0 : 0 ≤ 1 - (u + s) / 2 := by linarith
    have hfac_le : 1 - (u + s) / 2 ≤ 1 - u / 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hnext_eq]
      have : 0 ≤ (u - s) * (u + s) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have : 0 ≤ u - sqrtReal (r + 1) t := by
        rw [hdiff_eq]; exact mul_nonneg (by linarith) hfac0
      linarith
    · rw [hdiff_eq, pow_succ]
      calc
        (u - s) * (1 - (u + s) / 2)
            ≤ (u - s) * (1 - u / 2) := mul_le_mul_of_nonneg_left hfac_le (by linarith)
        _ ≤ (u * (1 - u / 2) ^ r) * (1 - u / 2) :=
            mul_le_mul_of_nonneg_right herr (by linarith)
        _ = u * ((1 - u / 2) ^ r * (1 - u / 2)) := by ring

private lemma bernoulli_decay_aux {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∀ r : ℕ, ((r : ℝ) * v + 1) * (1 - v) ^ r ≤ 1
  | 0 => by simp
  | r + 1 => by
    have ih := bernoulli_decay_aux hv0 hv1 r
    have hstep : (((r + 1 : ℕ) : ℝ) * v + 1) * (1 - v) ≤ (r : ℝ) * v + 1 := by
      push_cast
      have hsq : 0 ≤ ((r : ℝ) + 1) * v ^ 2 := by positivity
      nlinarith
    rw [pow_succ']
    calc
      ((((r + 1 : ℕ) : ℝ) * v + 1) * ((1 - v) * (1 - v) ^ r))
          = ((((r + 1 : ℕ) : ℝ) * v + 1) * (1 - v)) * (1 - v) ^ r := by ring
      _ ≤ ((r : ℝ) * v + 1) * (1 - v) ^ r :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg (by linarith) r)
      _ ≤ 1 := ih

theorem abs_sqrt_sub_sqrtReal_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) :
    |Real.sqrt t - sqrtReal r t| ≤ 4 / (r + 1 : ℝ) := by
  obtain ⟨-, hsu, herr⟩ := sqrtReal_bounds ht0 ht1 r
  rw [abs_of_nonneg (by linarith)]
  set u := Real.sqrt t
  have hu0 : 0 ≤ u := Real.sqrt_nonneg t
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr ht1
  let v : ℝ := u / 2
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv_half : v ≤ 1 / 2 := by dsimp [v]; linarith
  have haux := bernoulli_decay_aux hv0 (by linarith) (r + 1)
  have h1mv_ge : (1 / 2 : ℝ) ≤ 1 - v := by linarith
  have hpow_le : (1 - v) ^ r ≤ 2 * (1 - v) ^ (r + 1) := by
    rw [pow_succ]
    have hnn : 0 ≤ (1 - v) ^ r := pow_nonneg (by linarith) r
    nlinarith
  have hprod_le2 : ((r + 1 : ℝ) * v) * (1 - v) ^ r ≤ 2 := by
    have hnn1 : 0 ≤ (r + 1 : ℝ) * v := by positivity
    have hnn2 : 0 ≤ (1 - v) ^ (r + 1) := pow_nonneg (by linarith) (r + 1)
    calc
      ((r + 1 : ℝ) * v) * (1 - v) ^ r
          ≤ ((r + 1 : ℝ) * v) * (2 * (1 - v) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le hnn1
      _ ≤ 2 * ((((r + 1 : ℕ) : ℝ) * v + 1) * (1 - v) ^ (r + 1)) := by
          push_cast; nlinarith
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left haux zero_le_two
      _ = 2 := mul_one 2
  have hu_bound : u * (1 - u / 2) ^ r ≤ 4 / (r + 1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have heq : u * (1 - u / 2) ^ r * (r + 1 : ℝ) = 2 * (((r + 1 : ℝ) * v) * (1 - v) ^ r) := by
      dsimp [v]; ring
    linarith
  exact herr.trans hu_bound

/-- Syntactic `RatStarPoly` counterpart of `sqrtReal r`. -/
@[expose] def sqrtPoly {ι : Type*} : ℕ → RatStarPoly ι → RatStarPoly ι
  | 0, _ => []
  | r + 1, P =>
    RatStarPoly.add (sqrtPoly r P)
      (RatStarPoly.smul ⟨1 / 2, 0⟩
        (RatStarPoly.sub P (RatStarPoly.mul (sqrtPoly r P) (sqrtPoly r P))))

/-- Syntactic `RatStarPoly` approximation to Ozawa's symmetric product `P • Q`. -/
@[expose] def ozawaPoly {ι : Type*} (r : ℕ) (P Q : RatStarPoly ι) : RatStarPoly ι :=
  let sP := sqrtPoly r P
  let sQ := sqrtPoly r Q
  RatStarPoly.smul ⟨1 / 2, 0⟩
    (RatStarPoly.add (RatStarPoly.mul (RatStarPoly.mul sP Q) sP)
      (RatStarPoly.mul (RatStarPoly.mul sQ P) sQ))

theorem computable_sqrtPoly : _root_.Computable₂ (sqrtPoly (ι := ℕ)) := by
  let X := (ℕ × RatStarPoly ℕ) × (ℕ × RatStarPoly ℕ)
  have hstep : _root_.Computable (fun x : X ↦
      RatStarPoly.add x.2.2
        (RatStarPoly.smul ⟨1 / 2, 0⟩
          (RatStarPoly.sub x.1.2 (RatStarPoly.mul x.2.2 x.2.2)))) := by
    have hP : _root_.Computable (fun x : X ↦ x.1.2) :=
      _root_.Computable.snd.comp _root_.Computable.fst
    have hs : _root_.Computable (fun x : X ↦ x.2.2) :=
      _root_.Computable.snd.comp _root_.Computable.snd
    exact RatStarPoly.computable_add.comp hs
      (RatStarPoly.computable_smul.comp (_root_.Computable.const (⟨1 / 2, 0⟩ : GaussianRat))
        (RatStarPoly.computable_sub.comp hP (RatStarPoly.computable_mul.comp hs hs)))
  have hmain : _root_.Computable (fun p : ℕ × RatStarPoly ℕ ↦ sqrtPoly p.1 p.2) := by
    refine (_root_.Computable.nat_rec _root_.Computable.fst
      (_root_.Computable.const ([] : RatStarPoly ℕ))
      (_root_.Computable.to₂ hstep)).of_eq fun ⟨r, P⟩ ↦ ?_
    induction r with
    | zero => rfl
    | succ r ih => dsimp [sqrtPoly]; rw [← ih]
  exact _root_.Computable.to₂ hmain

theorem computable_ozawaPoly :
    _root_.Computable (fun x : (ℕ × RatStarPoly ℕ) × RatStarPoly ℕ ↦
      ozawaPoly x.1.1 x.1.2 x.2) := by
  let X := (ℕ × RatStarPoly ℕ) × RatStarPoly ℕ
  have hr : _root_.Computable (fun x : X ↦ x.1.1) :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hP : _root_.Computable (fun x : X ↦ x.1.2) :=
    _root_.Computable.snd.comp _root_.Computable.fst
  have hQ : _root_.Computable (fun x : X ↦ x.2) := _root_.Computable.snd
  have hsP := computable_sqrtPoly.comp hr hP
  have hsQ := computable_sqrtPoly.comp hr hQ
  exact RatStarPoly.computable_smul.comp (_root_.Computable.const (⟨1 / 2, 0⟩ : GaussianRat))
    (RatStarPoly.computable_add.comp
      (RatStarPoly.computable_mul.comp (RatStarPoly.computable_mul.comp hsP hQ) hsP)
      (RatStarPoly.computable_mul.comp (RatStarPoly.computable_mul.comp hsQ hP) hsQ))

theorem eval_sqrtPoly_eq_cfc {ι B : Type*} [CStarAlgebra B]
    (r : ℕ) (P : RatStarPoly ι) (y : ι → B) (hsa : IsSelfAdjoint (P.eval y)) :
    (sqrtPoly r P).eval y = cfc (sqrtReal r) (P.eval y) := by
  obtain (_ | _) := subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  induction r with
  | zero =>
    dsimp [sqrtPoly, sqrtReal]
    rw [RatStarPoly.eval_nil]
    exact (cfc_const_zero ℝ (P.eval y)).symm
  | succ r ih =>
    have hc_r : ContinuousOn (sqrtReal r) (spectrum ℝ (P.eval y)) :=
      (continuous_sqrtReal r).continuousOn
    have hc_sq : ContinuousOn (fun t : ℝ ↦ (sqrtReal r t) ^ 2) (spectrum ℝ (P.eval y)) :=
      (continuous_sqrtReal r |>.pow 2).continuousOn
    have hc_sub : ContinuousOn (fun t : ℝ ↦ t - (sqrtReal r t) ^ 2) (spectrum ℝ (P.eval y)) :=
      continuousOn_id.sub hc_sq
    dsimp [sqrtPoly, sqrtReal]
    rw [RatStarPoly.eval_add, RatStarPoly.eval_smul, RatStarPoly.eval_sub, RatStarPoly.eval_mul, ih]
    have hhalf : (⟨1 / 2, 0⟩ : GaussianRat).toComplex = ((1 / 2 : ℝ) : ℂ) := by
      simp
    rw [hhalf, Complex.coe_smul]
    have hsq_cfc : cfc (sqrtReal r) (P.eval y) * cfc (sqrtReal r) (P.eval y) =
        cfc (fun t : ℝ ↦ (sqrtReal r t) ^ 2) (P.eval y) := by
      rw [← cfc_mul (sqrtReal r) (sqrtReal r) (P.eval y) hc_r hc_r]
      exact cfc_congr fun t _ ↦ (sq (sqrtReal r t)).symm
    rw [hsq_cfc]
    have hsub_cfc : P.eval y - cfc (fun t : ℝ ↦ (sqrtReal r t) ^ 2) (P.eval y) =
        cfc (fun t : ℝ ↦ t - (sqrtReal r t) ^ 2) (P.eval y) := by
      conv_lhs => arg 1; rw [← cfc_id ℝ (P.eval y) hsa]
      rw [← cfc_sub (f := id) (g := fun t : ℝ ↦ (sqrtReal r t) ^ 2) (a := P.eval y)
        (hf := continuousOn_id) (hg := hc_sq)]
      rfl
    rw [hsub_cfc, ← cfc_const_mul (1 / 2 : ℝ) _ (P.eval y) hc_sub,
      ← cfc_add (f := sqrtReal r)
        (g := fun t : ℝ ↦ (1 / 2 : ℝ) * (t - (sqrtReal r t) ^ 2)) (a := P.eval y)
        (hf := hc_r) (hg := continuousOn_const.mul hc_sub)]

private lemma spectrum_mem_Icc_of_zero_le_le_one {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {a : B} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {t : ℝ}
    (ht : t ∈ spectrum ℝ a) : 0 ≤ t ∧ t ≤ 1 := by
  refine ⟨spectrum_nonneg_of_nonneg ha0 ht, ?_⟩
  have hsa := ha0.isSelfAdjoint
  have hsub_nn : 0 ≤ (1 : B) - a := sub_nonneg.mpr ha1
  have hmem : 1 - t ∈ spectrum ℝ ((1 : B) - a) := by
    have hcfc_sub : cfc (fun x : ℝ ↦ 1 - x) a = 1 - a := by
      have hfun : (fun x : ℝ ↦ 1 - x) = (fun x : ℝ ↦ (1 : ℝ) + (-1 : ℝ) * x) := by ext x; ring
      rw [hfun, cfc_const_add (1 : ℝ) ((-1 : ℝ) * ·) a
          ((continuous_const.mul continuous_id).continuousOn) hsa,
        cfc_const_mul_id (-1 : ℝ) a hsa, map_one, neg_one_smul, ← sub_eq_add_neg]
    rw [← hcfc_sub, cfc_map_spectrum (fun x : ℝ ↦ 1 - x) a hsa
      ((continuous_const.sub continuous_id).continuousOn)]
    exact ⟨t, ht, rfl⟩
  linarith [spectrum_nonneg_of_nonneg hsub_nn hmem]

theorem norm_le_one_of_zero_le_le_one {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {a : B} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ‖a‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial B
  · rw [Subsingleton.elim a 0, norm_zero]; exact zero_le_one
  rw [← cfc_id ℝ a ha0.isSelfAdjoint]
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  obtain ⟨ht0, ht1⟩ := spectrum_mem_Icc_of_zero_le_le_one ha0 ha1 ht
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1

theorem norm_ozawaBullet_sub_ozawaPoly_le {ι B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (r : ℕ) (P Q : RatStarPoly ι) (y : ι → B)
    (hP0 : 0 ≤ P.eval y) (hP1 : P.eval y ≤ 1) (hQ0 : 0 ≤ Q.eval y) (hQ1 : Q.eval y ≤ 1) :
    ‖ozawaBullet (P.eval y) (Q.eval y) - (ozawaPoly r P Q).eval y‖ ≤ 8 / (r + 1 : ℝ) := by
  obtain (_ | _) := subsingleton_or_nontrivial B
  · rw [Subsingleton.elim (ozawaBullet (P.eval y) (Q.eval y) - (ozawaPoly r P Q).eval y) 0,
      norm_zero]
    positivity
  set a := P.eval y
  set b := Q.eval y
  have ha_norm : ‖a‖ ≤ 1 := norm_le_one_of_zero_le_le_one hP0 hP1
  have hb_norm : ‖b‖ ≤ 1 := norm_le_one_of_zero_le_le_one hQ0 hQ1
  have hsqrt_err : ∀ {x : B}, 0 ≤ x → x ≤ 1 →
      ‖CFC.sqrt x - cfc (sqrtReal r) x‖ ≤ 4 / (r + 1 : ℝ) ∧
        ‖CFC.sqrt x‖ ≤ 1 ∧ ‖cfc (sqrtReal r) x‖ ≤ 1 := by
    intro x hx0 hx1
    refine ⟨?_, ?_, ?_⟩
    · rw [CFC.sqrt_eq_real_sqrt x hx0, cfcₙ_eq_cfc,
        ← cfc_sub (f := Real.sqrt) (g := sqrtReal r) (a := x)
          (hf := Real.continuous_sqrt.continuousOn) (hg := (continuous_sqrtReal r).continuousOn)]
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := spectrum_mem_Icc_of_zero_le_le_one hx0 hx1 ht
      rw [Real.norm_eq_abs]
      exact abs_sqrt_sub_sqrtReal_le ht0 ht1 r
    · rw [CFC.sqrt_eq_real_sqrt x hx0, cfcₙ_eq_cfc]
      refine norm_cfc_le zero_le_one fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := spectrum_mem_Icc_of_zero_le_le_one hx0 hx1 ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact Real.sqrt_le_one.mpr ht1
    · refine norm_cfc_le zero_le_one fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := spectrum_mem_Icc_of_zero_le_le_one hx0 hx1 ht
      obtain ⟨hs0, hsu, -⟩ := sqrtReal_bounds ht0 ht1 r
      rw [Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hsu.trans (Real.sqrt_le_one.mpr ht1)
  obtain ⟨herr_a, hsq_a, hpl_a⟩ := hsqrt_err hP0 hP1
  obtain ⟨herr_b, hsq_b, hpl_b⟩ := hsqrt_err hQ0 hQ1
  have hterm : ∀ (u u' w : B), ‖u - u'‖ ≤ 4 / (r + 1 : ℝ) → ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖u * w * u - u' * w * u'‖ ≤ 8 / (r + 1 : ℝ) := by
    intro u u' w huu' hu hu' hw
    have hsplit : u * w * u - u' * w * u' = (u - u') * w * u + u' * w * (u - u') := by
      noncomm_ring
    rw [hsplit]
    have h1 : ‖(u - u') * w * u‖ ≤ 4 / (r + 1 : ℝ) := by
      calc
        ‖(u - u') * w * u‖ ≤ ‖u - u'‖ * ‖w‖ * ‖u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (4 / (r + 1 : ℝ)) * 1 * 1 :=
          mul_le_mul (mul_le_mul huu' hw (norm_nonneg _) (by positivity)) hu (norm_nonneg _)
            (by positivity)
        _ = 4 / (r + 1 : ℝ) := by ring
    have h2 : ‖u' * w * (u - u')‖ ≤ 4 / (r + 1 : ℝ) := by
      calc
        ‖u' * w * (u - u')‖ ≤ ‖u'‖ * ‖w‖ * ‖u - u'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * (4 / (r + 1 : ℝ)) :=
          mul_le_mul (mul_le_mul hu' hw (norm_nonneg _) zero_le_one) huu' (norm_nonneg _)
            (by positivity)
        _ = 4 / (r + 1 : ℝ) := by ring
    calc
      ‖(u - u') * w * u + u' * w * (u - u')‖
          ≤ ‖(u - u') * w * u‖ + ‖u' * w * (u - u')‖ := norm_add_le _ _
      _ ≤ 4 / (r + 1 : ℝ) + 4 / (r + 1 : ℝ) := add_le_add h1 h2
      _ = 8 / (r + 1 : ℝ) := by ring
  rw [ozawaBullet_eq]
  dsimp [ozawaPoly]
  rw [RatStarPoly.eval_smul, RatStarPoly.eval_add, RatStarPoly.eval_mul, RatStarPoly.eval_mul,
    RatStarPoly.eval_mul, RatStarPoly.eval_mul,
    eval_sqrtPoly_eq_cfc r P y hP0.isSelfAdjoint,
    eval_sqrtPoly_eq_cfc r Q y hQ0.isSelfAdjoint]
  have hhalf : (⟨1 / 2, 0⟩ : GaussianRat).toComplex = ((2⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hhalf, Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsub_add : (CFC.sqrt a * b * CFC.sqrt a + CFC.sqrt b * a * CFC.sqrt b) -
      (cfc (sqrtReal r) a * b * cfc (sqrtReal r) a +
        cfc (sqrtReal r) b * a * cfc (sqrtReal r) b) =
      (CFC.sqrt a * b * CFC.sqrt a - cfc (sqrtReal r) a * b * cfc (sqrtReal r) a) +
        (CFC.sqrt b * a * CFC.sqrt b - cfc (sqrtReal r) b * a * cfc (sqrtReal r) b) := by
    abel
  rw [hsub_add]
  have ht1 := hterm _ _ b herr_a hsq_a hpl_a hb_norm
  have ht2 := hterm _ _ a herr_b hsq_b hpl_b ha_norm
  have hsum := norm_add_le
    (CFC.sqrt a * b * CFC.sqrt a - cfc (sqrtReal r) a * b * cfc (sqrtReal r) a)
    (CFC.sqrt b * a * CFC.sqrt b - cfc (sqrtReal r) b * a * cfc (sqrtReal r) b)
  linarith

/-- Iteration count `r = 64 + (k * k) * 64` ensuring `k^2 * (8 / (r + 1)) ≤ 1 / 8`. -/
def gameSqrtIter (k : ℕ) : ℕ :=
  64 + (k * k) * 64

theorem gameSqrtIter_eq (k : ℕ) : gameSqrtIter k = 64 + (k * k) * 64 := by rfl

theorem card_sq_mul_eight_div_gameSqrtIter_le (k : ℕ) :
    ((k : ℝ) ^ 2) * (8 / (gameSqrtIter k + 1 : ℝ)) ≤ 1 / 8 := by
  dsimp [gameSqrtIter]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [sq_nonneg (k : ℝ)]

attribute [local irreducible] ozawaPoly gameSqrtIter

/-- Variable index for Alice's `(x, a)` measurement effect in `gameOpTemplatePoly`. -/
@[expose] def aliceVarIdx (k x a : ℕ) : ℕ :=
  x * k + a

theorem aliceVarIdx_eq (k x a : ℕ) : aliceVarIdx k x a = x * k + a := by rfl

/-- Variable index for Bob's `(y, b)` measurement effect in `gameOpTemplatePoly`. -/
@[expose] def bobVarIdx (n k y b : ℕ) : ℕ :=
  n * k + y * k + b

theorem bobVarIdx_eq (n k y b : ℕ) : bobVarIdx n k y b = n * k + y * k + b := by rfl

/-- Syntactic `RatStarPoly ℕ` template approximating `gameOperator E.toNonlocalGame` in
`2 * E.n * E.k` variables. -/
@[expose] def gameOpTemplatePoly (E : EncodedNonlocalGame) : RatStarPoly ℕ :=
  let r := gameSqrtIter E.k
  (List.range E.n).foldr (fun x accX ↦
    RatStarPoly.add
      ((List.range E.n).foldr (fun y accY ↦
        let piQ : GaussianRat := ⟨(E.piRat.getD (x * E.n + y) ⟨0⟩).val, 0⟩
        let innerSum : RatStarPoly ℕ :=
          (List.range E.k).foldr (fun a accA ↦
            RatStarPoly.add
              ((List.range E.k).foldr (fun b accB ↦
                let d : Bool := E.decList.getD (((x * E.n + y) * E.k + a) * E.k + b) false
                let term : RatStarPoly ℕ :=
                  if d then
                    ozawaPoly r (RatStarPoly.var (aliceVarIdx E.k x a))
                      (RatStarPoly.var (bobVarIdx E.n E.k y b))
                  else []
                RatStarPoly.add term accB) [])
              accA) []
        RatStarPoly.add (RatStarPoly.smul piQ innerSum) accY) [])
      accX) []

theorem gameOpTemplatePoly_eq (E : EncodedNonlocalGame) :
    gameOpTemplatePoly E =
      (List.range E.n).foldr (fun x accX ↦
        RatStarPoly.add
          ((List.range E.n).foldr (fun y accY ↦
            RatStarPoly.add
              (RatStarPoly.smul ⟨(E.piRat.getD (x * E.n + y) ⟨0⟩).val, 0⟩
                ((List.range E.k).foldr (fun a accA ↦
                  RatStarPoly.add
                    ((List.range E.k).foldr (fun b accB ↦
                      RatStarPoly.add
                        (if E.decList.getD (((x * E.n + y) * E.k + a) * E.k + b) false then
                          ozawaPoly (gameSqrtIter E.k)
                            (RatStarPoly.var (aliceVarIdx E.k x a))
                            (RatStarPoly.var (bobVarIdx E.n E.k y b))
                        else [])
                        accB) [])
                    accA) []))
              accY) [])
          accX) [] := by rfl

private lemma bif_eq_ite_bool {α : Type*} (b : Bool) (x y : α) :
    (bif b then x else y) = (if b then x else y) := by
  cases b <;> rfl

private def gameOpFoldB (c : ((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) : RatStarPoly ℕ :=
  (List.range c.1.1.2).foldr (fun b accB ↦
    RatStarPoly.add
      (if c.1.2.getD (((c.2.1.1 * c.1.1.1 + c.2.1.2) * c.1.1.2 + c.2.2) * c.1.1.2 + b)
          false then
        ozawaPoly (gameSqrtIter c.1.1.2)
          (RatStarPoly.var (aliceVarIdx c.1.1.2 c.2.1.1 c.2.2))
          (RatStarPoly.var (bobVarIdx c.1.1.1 c.1.1.2 c.2.1.2 b))
      else [])
      accB) []

private lemma gameOpFoldB_eq (n k : ℕ) (decList : List Bool) (x y a : ℕ) :
    gameOpFoldB (((n, k), decList), ((x, y), a)) =
      (List.range k).foldr (fun b accB ↦
        RatStarPoly.add
          (if decList.getD (((x * n + y) * k + a) * k + b) false then
            ozawaPoly (gameSqrtIter k)
              (RatStarPoly.var (aliceVarIdx k x a))
              (RatStarPoly.var (bobVarIdx n k y b))
          else [])
          accB) [] := by rfl

private lemma computable_gameOpFoldB : _root_.Computable gameOpFoldB := by
  let C3 := ((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)
  let Z := C3 × (ℕ × RatStarPoly ℕ)
  have hvar : Primrec (RatStarPoly.var (ι := ℕ)) := RatStarPoly.primrec_var
  have hc : Primrec (fun z : Z ↦ z.1) := Primrec.fst
  have hb : Primrec (fun z : Z ↦ z.2.1) := Primrec.fst.comp Primrec.snd
  have haccB : _root_.Computable (fun z : Z ↦ z.2.2) :=
    _root_.Computable.snd.comp _root_.Computable.snd
  have hnZ : Primrec (fun z : Z ↦ z.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hc))
  have hkZ : Primrec (fun z : Z ↦ z.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hc))
  have hdecZ : Primrec (fun z : Z ↦ z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp hc)
  have hxZ : Primrec (fun z : Z ↦ z.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hc))
  have hyZ : Primrec (fun z : Z ↦ z.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hc))
  have haZ : Primrec (fun z : Z ↦ z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hc)
  have hrZ : Primrec (fun z : Z ↦ gameSqrtIter z.1.1.1.2) :=
    (Primrec.nat_add.comp (Primrec.const 64)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hkZ hkZ) (Primrec.const 64))).of_eq
      fun z ↦ (gameSqrtIter_eq z.1.1.1.2).symm
  have hidx : Primrec (fun z : Z ↦
      (((z.1.2.1.1 * z.1.1.1.1 + z.1.2.1.2) * z.1.1.1.2 + z.1.2.2) * z.1.1.1.2 + z.2.1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hxZ hnZ) hyZ) hkZ) haZ) hkZ) hb
  have hd : Primrec (fun z : Z ↦
      z.1.1.2.getD
        (((z.1.2.1.1 * z.1.1.1.1 + z.1.2.1.2) * z.1.1.1.2 + z.1.2.2) * z.1.1.1.2 + z.2.1)
        false) :=
    (Primrec.list_getD false).comp hdecZ hidx
  have haVar : Primrec (fun z : Z ↦ RatStarPoly.var (aliceVarIdx z.1.1.1.2 z.1.2.1.1 z.1.2.2)) :=
    hvar.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hxZ hkZ) haZ)
  have hbVar : Primrec (fun z : Z ↦
      RatStarPoly.var (bobVarIdx z.1.1.1.1 z.1.1.1.2 z.1.2.1.2 z.2.1)) :=
    hvar.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hnZ hkZ) (Primrec.nat_mul.comp hyZ hkZ)) hb)
  have hoz : _root_.Computable (fun z : Z ↦
      ozawaPoly (gameSqrtIter z.1.1.1.2)
        (RatStarPoly.var (aliceVarIdx z.1.1.1.2 z.1.2.1.1 z.1.2.2))
        (RatStarPoly.var (bobVarIdx z.1.1.1.1 z.1.1.1.2 z.1.2.1.2 z.2.1))) :=
    computable_ozawaPoly.comp
      (_root_.Computable.pair (_root_.Computable.pair hrZ.to_comp haVar.to_comp) hbVar.to_comp)
  have hterm : _root_.Computable (fun z : Z ↦
      if z.1.1.2.getD
          (((z.1.2.1.1 * z.1.1.1.1 + z.1.2.1.2) * z.1.1.1.2 + z.1.2.2) * z.1.1.1.2 + z.2.1)
          false then
        ozawaPoly (gameSqrtIter z.1.1.1.2)
          (RatStarPoly.var (aliceVarIdx z.1.1.1.2 z.1.2.1.1 z.1.2.2))
          (RatStarPoly.var (bobVarIdx z.1.1.1.1 z.1.1.1.2 z.1.2.1.2 z.2.1))
      else []) :=
    (_root_.Computable.cond hd.to_comp hoz
      (_root_.Computable.const ([] : RatStarPoly ℕ))).of_eq fun _ ↦ bif_eq_ite_bool _ _ _
  have hstepB : _root_.Computable (fun z : Z ↦
      RatStarPoly.add
        (if z.1.1.2.getD
            (((z.1.2.1.1 * z.1.1.1.1 + z.1.2.1.2) * z.1.1.1.2 + z.1.2.2) * z.1.1.1.2 + z.2.1)
            false then
          ozawaPoly (gameSqrtIter z.1.1.1.2)
            (RatStarPoly.var (aliceVarIdx z.1.1.1.2 z.1.2.1.1 z.1.2.2))
            (RatStarPoly.var (bobVarIdx z.1.1.1.1 z.1.1.1.2 z.1.2.1.2 z.2.1))
        else []) z.2.2) :=
    RatStarPoly.computable_add.comp hterm haccB
  have hk3 : Primrec (fun c : C3 ↦ c.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact (computable_list_foldr ((Primrec.list_range.comp hk3).to_comp)
    (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepB)).of_eq
    fun _ ↦ rfl

attribute [local irreducible] gameOpFoldB

private def gameOpFoldA (c : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ)) : RatStarPoly ℕ :=
  (List.range c.1.1.2).foldr (fun a accA ↦
    RatStarPoly.add (gameOpFoldB (c.1, (c.2, a))) accA) []

private lemma gameOpFoldA_eq (n k : ℕ) (decList : List Bool) (x y : ℕ) :
    gameOpFoldA (((n, k), decList), (x, y)) =
      (List.range k).foldr (fun a accA ↦
        RatStarPoly.add (gameOpFoldB (((n, k), decList), ((x, y), a))) accA) [] := by rfl

private lemma computable_gameOpFoldA : _root_.Computable gameOpFoldA := by
  let C2 := ((ℕ × ℕ) × List Bool) × (ℕ × ℕ)
  let U := C2 × (ℕ × RatStarPoly ℕ)
  have hc3U : Primrec (fun u : U ↦ (u.1.1, (u.1.2, u.2.1))) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have haccA : Primrec (fun u : U ↦ u.2.2) := Primrec.snd.comp Primrec.snd
  have hstepA : _root_.Computable (fun u : U ↦
      RatStarPoly.add (gameOpFoldB (u.1.1, (u.1.2, u.2.1))) u.2.2) :=
    RatStarPoly.computable_add.comp (computable_gameOpFoldB.comp hc3U.to_comp) haccA.to_comp
  have hk2 : Primrec (fun c : C2 ↦ c.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact (computable_list_foldr ((Primrec.list_range.comp hk2).to_comp)
    (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepA)).of_eq fun _ ↦ rfl

attribute [local irreducible] gameOpFoldA

private def gameOpFoldY (c : (((ℕ × ℕ) × List RatCode) × List Bool) × ℕ) : RatStarPoly ℕ :=
  (List.range c.1.1.1.1).foldr (fun y accY ↦
    RatStarPoly.add (RatStarPoly.smul ⟨(c.1.1.2.getD (c.2 * c.1.1.1.1 + y) ⟨0⟩).val, 0⟩
      (gameOpFoldA ((c.1.1.1, c.1.2), (c.2, y)))) accY) []

private lemma gameOpFoldY_eq (n k : ℕ) (piRat : List RatCode) (decList : List Bool) (x : ℕ) :
    gameOpFoldY ((((n, k), piRat), decList), x) =
      (List.range n).foldr (fun y accY ↦
        RatStarPoly.add (RatStarPoly.smul ⟨(piRat.getD (x * n + y) ⟨0⟩).val, 0⟩
          (gameOpFoldA (((n, k), decList), (x, y)))) accY) [] := by rfl

private lemma computable_gameOpFoldY : _root_.Computable gameOpFoldY := by
  let C1 := (((ℕ × ℕ) × List RatCode) × List Bool) × ℕ
  let W := C1 × (ℕ × RatStarPoly ℕ)
  have hnW : Primrec (fun w : W ↦ w.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hpiW_list : Primrec (fun w : W ↦ w.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hxW : Primrec (fun w : W ↦ w.1.2) := Primrec.snd.comp Primrec.fst
  have hyW : Primrec (fun w : W ↦ w.2.1) := Primrec.fst.comp Primrec.snd
  have haccY : Primrec (fun w : W ↦ w.2.2) := Primrec.snd.comp Primrec.snd
  have hpiCode : Primrec (fun w : W ↦ w.1.1.1.2.getD (w.1.2 * w.1.1.1.1.1 + w.2.1) ⟨0⟩) :=
    (Primrec.list_getD (⟨0⟩ : RatCode)).comp hpiW_list
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hxW hnW) hyW)
  have hpiW : _root_.Computable (fun w : W ↦
      (⟨(w.1.1.1.2.getD (w.1.2 * w.1.1.1.1.1 + w.2.1) ⟨0⟩).val, 0⟩ : GaussianRat)) :=
    (GaussianRat.computable_mkCode.comp hpiCode.to_comp
      (_root_.Computable.const (⟨0⟩ : RatCode))).of_eq fun _ ↦ rfl
  have hc2W : Primrec (fun w : W ↦ ((w.1.1.1.1, w.1.1.2), (w.1.2, w.2.1))) :=
    Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.pair hxW hyW)
  have hstepY : _root_.Computable (fun w : W ↦
      RatStarPoly.add (RatStarPoly.smul ⟨(w.1.1.1.2.getD (w.1.2 * w.1.1.1.1.1 + w.2.1) ⟨0⟩).val, 0⟩
        (gameOpFoldA ((w.1.1.1.1, w.1.1.2), (w.1.2, w.2.1)))) w.2.2) :=
    RatStarPoly.computable_add.comp
      (RatStarPoly.computable_smul.comp hpiW (computable_gameOpFoldA.comp hc2W.to_comp))
      haccY.to_comp
  have hn1 : Primrec (fun c : C1 ↦ c.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact (computable_list_foldr ((Primrec.list_range.comp hn1).to_comp)
    (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepY)).of_eq fun _ ↦ rfl

attribute [local irreducible] gameOpFoldY

private def gameOpFoldX (c : ((ℕ × ℕ) × List RatCode) × List Bool) : RatStarPoly ℕ :=
  (List.range c.1.1.1).foldr (fun x accX ↦ RatStarPoly.add (gameOpFoldY (c, x)) accX) []

private lemma gameOpFoldX_eq (n k : ℕ) (piRat : List RatCode) (decList : List Bool) :
    gameOpFoldX (((n, k), piRat), decList) = (List.range n).foldr
      (fun x accX ↦ RatStarPoly.add (gameOpFoldY ((((n, k), piRat), decList), x)) accX) [] := by rfl

private lemma computable_gameOpFoldX : _root_.Computable gameOpFoldX := by
  let C0 := ((ℕ × ℕ) × List RatCode) × List Bool
  let U0 := C0 × (ℕ × RatStarPoly ℕ)
  have hc1U : Primrec (fun u : U0 ↦ (u.1, u.2.1)) :=
    Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)
  have haccX : Primrec (fun u : U0 ↦ u.2.2) := Primrec.snd.comp Primrec.snd
  have hstepX : _root_.Computable (fun u : U0 ↦
      RatStarPoly.add (gameOpFoldY (u.1, u.2.1)) u.2.2) :=
    RatStarPoly.computable_add.comp (computable_gameOpFoldY.comp hc1U.to_comp) haccX.to_comp
  have hn0 : Primrec (fun c : C0 ↦ c.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact (computable_list_foldr ((Primrec.list_range.comp hn0).to_comp)
    (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepX)).of_eq fun _ ↦ rfl

attribute [local irreducible] gameOpFoldX

theorem computable_gameOpTemplatePoly : _root_.Computable gameOpTemplatePoly := by
  have hraw := EncodedNonlocalGame.primrec_toRaw
  have hn : Primrec (fun E : EncodedNonlocalGame ↦ E.n) := Primrec.fst.comp hraw
  have hk : Primrec (fun E : EncodedNonlocalGame ↦ E.k) := Primrec.fst.comp (Primrec.snd.comp hraw)
  have hpi : Primrec (fun E : EncodedNonlocalGame ↦ E.piRat) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hraw))
  have hdec : Primrec (fun E : EncodedNonlocalGame ↦ E.decList) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hraw))
  have htoC0 : Primrec (fun E : EncodedNonlocalGame ↦ (((E.n, E.k), E.piRat), E.decList)) :=
    Primrec.pair (Primrec.pair (Primrec.pair hn hk) hpi) hdec
  refine (computable_gameOpFoldX.comp htoC0.to_comp).of_eq fun E ↦ ?_
  rw [gameOpFoldX_eq, gameOpTemplatePoly_eq]
  simp only [gameOpFoldY_eq, gameOpFoldA_eq, gameOpFoldB_eq]

/-- Combine two families `A B : Fin n → Fin k → C` into a single assignment `ℕ → C` matching
`aliceVarIdx` and `bobVarIdx`. -/
@[expose] def assignAB {n k : ℕ} {C : Type*} [Zero C] (A B : Fin n → Fin k → C) (v : ℕ) : C :=
  if h1 : v < n * k then
    if hk : 0 < k then
      A ⟨v / k, (Nat.div_lt_iff_lt_mul hk).mpr h1⟩ ⟨v % k, Nat.mod_lt v hk⟩
    else 0
  else if h2 : v < 2 * (n * k) then
    let w := v - n * k
    if hk : 0 < k then
      B ⟨w / k, (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩ ⟨w % k, Nat.mod_lt w hk⟩
    else 0
  else 0

theorem assignAB_eq {n k : ℕ} {C : Type*} [Zero C] (A B : Fin n → Fin k → C) (v : ℕ) :
    assignAB A B v =
      if h1 : v < n * k then
        if hk : 0 < k then
          A ⟨v / k, (Nat.div_lt_iff_lt_mul hk).mpr h1⟩ ⟨v % k, Nat.mod_lt v hk⟩
        else 0
      else if h2 : v < 2 * (n * k) then
        if hk : 0 < k then
          B ⟨(v - n * k) / k, (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩
            ⟨(v - n * k) % k, Nat.mod_lt (v - n * k) hk⟩
        else 0
      else 0 := by rfl

theorem assignAB_aliceVarIdx {n k : ℕ} {C : Type*} [Zero C] (A B : Fin n → Fin k → C)
    (x : Fin n) (a : Fin k) :
    assignAB A B (aliceVarIdx k x.val a.val) = A x a := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 a
  have hlt : x.val * k + a.val < n * k := by
    calc
      x.val * k + a.val < x.val * k + k := Nat.add_lt_add_left a.isLt _
      _ = (x.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k x.isLt
  have hdiv : (x.val * k + a.val) / k = x.val := by
    rw [mul_comm x.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt a.isLt, add_zero]
  have hmod : (x.val * k + a.val) % k = a.val := by
    rw [mul_comm x.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  dsimp [assignAB, aliceVarIdx]
  rw [dite_eq_left hlt, dite_eq_left hk]
  congr 1 <;> exact Fin.ext (by assumption)

theorem assignAB_bobVarIdx {n k : ℕ} {C : Type*} [Zero C] (A B : Fin n → Fin k → C)
    (y : Fin n) (b : Fin k) :
    assignAB A B (bobVarIdx n k y.val b.val) = B y b := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 b
  have hlt_yk : y.val * k + b.val < n * k := by
    calc
      y.val * k + b.val < y.val * k + k := Nat.add_lt_add_left b.isLt _
      _ = (y.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k y.isLt
  have hnot1 : ¬ (n * k + y.val * k + b.val < n * k) := by omega
  have h2 : n * k + y.val * k + b.val < 2 * (n * k) := by omega
  have hdiv : (y.val * k + b.val) / k = y.val := by
    rw [mul_comm y.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt b.isLt, add_zero]
  have hmod : (y.val * k + b.val) % k = b.val := by
    rw [mul_comm y.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  dsimp [assignAB, bobVarIdx]
  rw [dite_eq_right hnot1, dite_eq_left h2, dite_eq_left hk]
  have hsub : n * k + y.val * k + b.val - n * k = y.val * k + b.val := by omega
  congr 1 <;> apply Fin.ext <;> simp [hsub, hdiv, hmod]

private lemma eval_foldr_range_add {m : ℕ} {C : Type*} [CStarAlgebra C]
    (f : ℕ → RatStarPoly ℕ) (y : ℕ → C) :
    ((List.range m).foldr (fun i acc ↦ RatStarPoly.add (f i) acc) []).eval y =
      ∑ i : Fin m, (f i.val).eval y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
      RatStarPoly.eval_add_foldr_aux, RatStarPoly.eval_add, RatStarPoly.eval_nil, add_zero, ih,
      Fin.sum_univ_castSucc]
    rfl
where
  RatStarPoly.eval_add_foldr_aux :
      ∀ (l : List ℕ) (base : RatStarPoly ℕ),
        (l.foldr (fun i acc ↦ RatStarPoly.add (f i) acc) base).eval y =
          (l.foldr (fun i acc ↦ RatStarPoly.add (f i) acc) []).eval y + base.eval y
    | [], base => by simp
    | hd :: tl, base => by
      simp only [List.foldr_cons, RatStarPoly.eval_add,
        RatStarPoly.eval_add_foldr_aux tl base, add_assoc]

/-- On any exact pair `(A, B)` of `E.toNonlocalGame`-measurements in a unital C\*-algebra `C`,
`(gameOpTemplatePoly E).eval` approximates `gameOperator E.toNonlocalGame A B` within `≤ 1 / 8`. -/
theorem norm_gameOperator_sub_eval_gameOpTemplatePoly_le (E : EncodedNonlocalGame) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (A B : GameMeasurement E.toNonlocalGame C) :
    ‖gameOperator E.toNonlocalGame A B -
      (gameOpTemplatePoly E).eval
        (assignAB (fun x a ↦ (A x).effect a) (fun y b ↦ (B y).effect b))‖ ≤ 1 / 8 := by
  set yAssign := assignAB (fun x a ↦ (A x).effect a) (fun y b ↦ (B y).effect b)
  set r := gameSqrtIter E.k
  have heval : (gameOpTemplatePoly E).eval yAssign =
      ∑ x : Fin E.n, ∑ y : Fin E.n,
        ((E.toNonlocalGame.pi (x, y) : ℂ) •
          ∑ a : Fin E.k, ∑ b : Fin E.k,
            if E.toNonlocalGame.D x y a b then
              (ozawaPoly r (RatStarPoly.var (aliceVarIdx E.k x.val a.val))
                (RatStarPoly.var (bobVarIdx E.n E.k y.val b.val))).eval yAssign
            else 0) := by
    dsimp [gameOpTemplatePoly]
    rw [eval_foldr_range_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_foldr_range_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RatStarPoly.eval_smul]
    have hpi_eq : (⟨(E.piRat.getD (x.val * E.n + y.val) ⟨0⟩).val, 0⟩ : GaussianRat).toComplex =
        (E.toNonlocalGame.pi (x, y) : ℂ) := by
      simp
    rw [hpi_eq]
    congr 1
    rw [eval_foldr_range_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [eval_foldr_range_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change RatStarPoly.eval yAssign (if E.toNonlocalGame.D x y a b then _ else []) = _
    split_ifs <;> [rfl; exact RatStarPoly.eval_nil yAssign]
  rw [heval, gameOperator_eq]
  rw [← Finset.sum_sub_distrib]
  have hpi_sum := E.toNonlocalGame.sum_pi_eq_one
  calc
    ‖∑ x : Fin E.n, ((∑ y : Fin E.n, (E.toNonlocalGame.pi (x, y) : ℂ) •
        ∑ a : Fin E.k, ∑ b : Fin E.k,
          if E.toNonlocalGame.D x y a b then
            ozawaBullet ((A x).effect a) ((B y).effect b)
          else 0) -
      (∑ y : Fin E.n, (E.toNonlocalGame.pi (x, y) : ℂ) •
        ∑ a : Fin E.k, ∑ b : Fin E.k,
          if E.toNonlocalGame.D x y a b then
            (ozawaPoly r (RatStarPoly.var (aliceVarIdx E.k x.val a.val))
              (RatStarPoly.var (bobVarIdx E.n E.k y.val b.val))).eval yAssign
          else 0))‖
        ≤ ∑ x : Fin E.n, ∑ y : Fin E.n,
            E.toNonlocalGame.pi (x, y) * (1 / 8 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [← smul_sub, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (E.toNonlocalGame.pi_nonneg (x, y))]
          refine mul_le_mul_of_nonneg_left ?_ (E.toNonlocalGame.pi_nonneg (x, y))
          rw [← Finset.sum_sub_distrib]
          have hinner :
              ‖∑ a : Fin E.k, ((∑ b : Fin E.k,
                  if E.toNonlocalGame.D x y a b then
                    ozawaBullet ((A x).effect a) ((B y).effect b) else 0) -
                (∑ b : Fin E.k,
                  if E.toNonlocalGame.D x y a b then
                    (ozawaPoly r (RatStarPoly.var (aliceVarIdx E.k x.val a.val))
                      (RatStarPoly.var (bobVarIdx E.n E.k y.val b.val))).eval yAssign
                  else 0))‖ ≤
                ∑ _a : Fin E.k, ∑ _b : Fin E.k, (8 / (r + 1 : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
            split_ifs
            · have ha_ev : (RatStarPoly.var (aliceVarIdx E.k x.val a.val)).eval yAssign =
                  (A x).effect a := by
                rw [RatStarPoly.eval_var]; dsimp only [yAssign]; exact assignAB_aliceVarIdx _ _ x a
              have hb_ev : (RatStarPoly.var (bobVarIdx E.n E.k y.val b.val)).eval yAssign =
                  (B y).effect b := by
                rw [RatStarPoly.eval_var]; dsimp only [yAssign]; exact assignAB_bobVarIdx _ _ y b
              have hbound := norm_ozawaBullet_sub_ozawaPoly_le r
                (RatStarPoly.var (aliceVarIdx E.k x.val a.val))
                (RatStarPoly.var (bobVarIdx E.n E.k y.val b.val)) yAssign
                (ha_ev ▸ (A x).nonneg a) (ha_ev ▸ (A x).effect_le_one a)
                (hb_ev ▸ (B y).nonneg b) (hb_ev ▸ (B y).effect_le_one b)
              simpa [ha_ev, hb_ev] using hbound
            · rw [sub_zero, norm_zero]; positivity
          have hcard : (∑ _a : Fin E.k, ∑ _b : Fin E.k, (8 / (r + 1 : ℝ))) =
              ((E.k : ℝ) ^ 2) * (8 / (r + 1 : ℝ)) := by simp [sq, mul_assoc]
          exact hinner.trans (hcard ▸ card_sq_mul_eight_div_gameSqrtIter_le E.k)
    _ = 1 / 8 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_mul, hpi_sum, one_mul]

end PolynomialSqrtAndGameOperator

section RationalPOVMs

/-- Syntactic sum of squares `∑_{i < k - 1} (Z_i)* Z_i` certifying a rational POVM of length `k`. -/
@[expose] def sumSqPoly (k : ℕ) (Z : List (RatStarPoly ℕ)) : RatStarPoly ℕ :=
  (List.range (k - 1)).foldr (fun i acc ↦
    let zi := Z.getD i []
    RatStarPoly.add (RatStarPoly.mul (RatStarPoly.starPoly zi) zi) acc) []

/-- Coordinate `a` (`a < k`) of the rational POVM certified by `Z : List (RatStarPoly ℕ)` with
`‖(sumSqPoly k Z).eval gen‖ < 1`. -/
@[expose] def povmPoly (k : ℕ) (Z : List (RatStarPoly ℕ)) (a : ℕ) : RatStarPoly ℕ :=
  if a < k - 1 then
    let za := Z.getD a []
    RatStarPoly.mul (RatStarPoly.starPoly za) za
  else
    RatStarPoly.sub (RatStarPoly.one ℕ) (sumSqPoly k Z)

theorem computable_sumSqPoly : _root_.Computable₂ sumSqPoly := by
  let X := (ℕ × List (RatStarPoly ℕ)) × (ℕ × RatStarPoly ℕ)
  have hzi : _root_.Computable (fun x : X ↦ x.1.2.getD x.2.1 []) :=
    (Primrec.list_getD []).to_comp.comp
      (_root_.Computable.snd.comp _root_.Computable.fst)
      (_root_.Computable.fst.comp _root_.Computable.snd)
  have hstepSq : _root_.Computable (fun x : X ↦
      RatStarPoly.add (RatStarPoly.mul (RatStarPoly.starPoly (x.1.2.getD x.2.1 []))
        (x.1.2.getD x.2.1 [])) x.2.2) :=
    RatStarPoly.computable_add.comp
      (RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hzi) hzi)
      (_root_.Computable.snd.comp _root_.Computable.snd)
  exact _root_.Computable.to₂ <|
    computable_list_foldr
      ((Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))).to_comp)
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepSq)

theorem computable_povmPoly :
    _root_.Computable (fun x : (ℕ × List (RatStarPoly ℕ)) × ℕ ↦ povmPoly x.1.1 x.1.2 x.2) := by
  let X := (ℕ × List (RatStarPoly ℕ)) × ℕ
  have hk : Primrec (fun x : X ↦ x.1.1) := Primrec.fst.comp Primrec.fst
  have hZ : _root_.Computable (fun x : X ↦ x.1.2) :=
    _root_.Computable.snd.comp _root_.Computable.fst
  have ha : Primrec (fun x : X ↦ x.2) := Primrec.snd
  have hcond : Primrec (fun x : X ↦ decide (x.2 < x.1.1 - 1)) :=
    (Primrec.nat_lt.comp ha (Primrec.nat_sub.comp hk (Primrec.const 1))).decide
  have hza : _root_.Computable (fun x : X ↦ x.1.2.getD x.2 []) :=
    (Primrec.list_getD []).to_comp.comp hZ ha.to_comp
  have hlt_br := RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hza) hza
  have hge_br := RatStarPoly.computable_sub.comp (_root_.Computable.const (RatStarPoly.one ℕ))
    (computable_sumSqPoly.comp hk.to_comp hZ)
  refine (_root_.Computable.cond hcond.to_comp hlt_br hge_br).of_eq fun x ↦ ?_
  dsimp [povmPoly]
  by_cases h : x.2 < x.1.1 - 1 <;> simp [h]

/-- Whenever `1 ≤ k` and `‖(sumSqPoly k Z).eval gen‖ ≤ 1`, `(povmPoly k Z a.val).eval gen` forms
an exact `Cslib.Quantum.Measurement (Fin k) C`! -/
@[expose] noncomputable def measurementOfPovmPoly {k : ℕ} (hk : 1 ≤ k) {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] (gen : ℕ → C) (Z : List (RatStarPoly ℕ))
    (hnorm : ‖(sumSqPoly k Z).eval gen‖ ≤ 1) :
    Cslib.Quantum.Measurement (Fin k) C where
  effect a := (povmPoly k Z a.val).eval gen
  nonneg a := by
    dsimp [povmPoly]
    by_cases ha : a.val < k - 1
    · rw [ite_eq_left ha, RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
      exact star_mul_self_nonneg _
    · rw [ite_eq_right ha, RatStarPoly.eval_sub, RatStarPoly.eval_one]
      obtain (_ | _) := subsingleton_or_nontrivial C
      · rw [Subsingleton.elim ((1 : C) - (sumSqPoly k Z).eval gen) 0]
      have hS_nn : 0 ≤ (sumSqPoly k Z).eval gen := by
        dsimp [sumSqPoly]
        rw [eval_foldr_range_add]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
        exact star_mul_self_nonneg _
      have hsa := hS_nn.isSelfAdjoint
      have hcfc_sub : cfc (fun t : ℝ ↦ 1 - t) ((sumSqPoly k Z).eval gen) =
          1 - (sumSqPoly k Z).eval gen := by
        have hfun : (fun t : ℝ ↦ 1 - t) = (fun t : ℝ ↦ (1 : ℝ) + (-1 : ℝ) * t) := by ext t; ring
        rw [hfun, cfc_const_add (1 : ℝ) ((-1 : ℝ) * ·) _
            ((continuous_const.mul continuous_id).continuousOn) hsa,
          cfc_const_mul_id (-1 : ℝ) _ hsa, map_one, neg_one_smul, ← sub_eq_add_neg]
      rw [← hcfc_sub]
      refine cfc_nonneg fun t ht ↦ ?_
      have habs : |t| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem ht).trans hnorm
      linarith [(abs_le.mp habs).2]
  sum_effect := by
    rcases k with _ | m
    · omega
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (povmPoly (m + 1) Z i.castSucc.val).eval gen =
        (RatStarPoly.mul (RatStarPoly.starPoly (Z.getD i.val [])) (Z.getD i.val [])).eval gen := by
      intro i
      dsimp [povmPoly]; rw [ite_eq_left i.isLt]
    simp_rw [hcast]
    have hsum_eq : (∑ i : Fin m,
        (RatStarPoly.mul (RatStarPoly.starPoly (Z.getD i.val [])) (Z.getD i.val [])).eval gen) =
        (sumSqPoly (m + 1) Z).eval gen := by
      dsimp [sumSqPoly]
      exact (eval_foldr_range_add
        (fun i ↦ RatStarPoly.mul (RatStarPoly.starPoly (Z.getD i [])) (Z.getD i [])) gen).symm
    rw [hsum_eq]
    dsimp [povmPoly]
    rw [ite_eq_right (lt_irrefl m), RatStarPoly.eval_sub, RatStarPoly.eval_one]
    abel

@[simp]
theorem measurementOfPovmPoly_effect {k : ℕ} (hk : 1 ≤ k) {C : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (gen : ℕ → C)
    (Z : List (RatStarPoly ℕ)) (hnorm : ‖(sumSqPoly k Z).eval gen‖ ≤ 1) (a : Fin k) :
    (measurementOfPovmPoly hk gen Z hnorm).effect a = (povmPoly k Z a.val).eval gen := by rfl

/-- Density of exact rational POVMs (`povmPoly k Z`) in all POVMs of a presented unital
C\*-algebra `(C, PC)`. -/
theorem exists_povmPoly_near {k : ℕ} (hk : 1 ≤ k) {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (PC : Presentation C) (M : Cslib.Quantum.Measurement (Fin k) C)
    {η : ℝ} (hη : 0 < η) :
    ∃ Z : List (RatStarPoly ℕ),
      ‖(sumSqPoly k Z).eval PC.gen‖ < 1 ∧
      ∀ a : Fin k, ‖M.effect a - (povmPoly k Z a.val).eval PC.gen‖ < η := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · refine ⟨[], ?_, fun a ↦ ?_⟩
    · rw [Subsingleton.elim ((sumSqPoly k []).eval PC.gen) 0, norm_zero]; exact zero_lt_one
    · rw [Subsingleton.elim (M.effect a - (povmPoly k [] a.val).eval PC.gen) 0, norm_zero]
      exact hη
  rcases k with _ | m
  · omega
  let η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right _ _
  have hη₀_le : η₀ ≤ η := min_le_left _ _
  let θ : ℝ := η₀ / 4
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 4 := by dsimp [θ]; linarith
  -- Step 1: Shrink `M` slightly toward the uniform POVM `(1 / (m + 1)) • 1`:
  let M' (a : Fin (m + 1)) : C :=
    ((1 - θ : ℝ) : ℂ) • M.effect a + ((θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C)
  have hM'_nn : ∀ a, 0 ≤ M' a := fun a ↦ by
    dsimp only [M']
    rw [Complex.coe_smul, Complex.coe_smul]
    exact add_nonneg (smul_nonneg (by linarith) (M.nonneg a))
      (smul_nonneg (by positivity) zero_le_one)
  have hM'_sum : ∑ a : Fin (m + 1), M' a = 1 := by
    dsimp only [M']
    simp_rw [Complex.coe_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, M.sum_effect, ← Finset.sum_smul]
    have hconst : (∑ _a : Fin (m + 1), (θ / (m + 1 : ℝ))) = θ := by
      simp [mul_div_cancel₀ θ (by positivity : (m + 1 : ℝ) ≠ 0)]
    rw [hconst, ← add_smul, sub_add_cancel, one_smul]
  have hM'_le1 : ∀ a, M' a ≤ 1 := fun a ↦ by
    rw [← hM'_sum]
    exact Finset.single_le_sum (fun b _ ↦ hM'_nn b) (Finset.mem_univ a)
  have hM_sub_M' : ∀ a, ‖M.effect a - M' a‖ ≤ η₀ / 2 := fun a ↦ by
    have hsplit : M.effect a - M' a =
        ((θ : ℝ) : ℂ) • M.effect a - ((θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C) := by
      dsimp only [M']
      push_cast; module
    rw [hsplit]
    have h1 : ‖((θ : ℝ) : ℂ) • M.effect a‖ ≤ θ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
      exact mul_le_of_le_one_right hθ_pos.le
        (norm_le_one_of_zero_le_le_one (M.nonneg a) (M.effect_le_one a))
    have h2 : ‖((θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C)‖ ≤ θ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity)
        (norm_le_one_of_zero_le_le_one zero_le_one le_rfl)).trans
        (div_le_self hθ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have htri := norm_sub_le (((θ : ℝ) : ℂ) • M.effect a)
      (((θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C))
    have hθ_def : θ = η₀ / 4 := rfl
    linarith
  have hsum_cast_norm : ‖∑ i : Fin m, M' i.castSucc‖ ≤ 1 - θ / (m + 1 : ℝ) := by
    have hnn_sum : 0 ≤ ∑ i : Fin m, M' i.castSucc := Finset.sum_nonneg fun i _ ↦ hM'_nn _
    have heq_sub : (∑ i : Fin m, M' i.castSucc) = 1 - M' (Fin.last m) := by
      have := hM'_sum
      rw [Fin.sum_univ_castSucc] at this
      exact eq_sub_of_add_eq this
    have hle_bound : (∑ i : Fin m, M' i.castSucc) ≤
        ((1 - θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C) := by
      rw [heq_sub]
      dsimp only [M']
      rw [Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]
      have hsub_eq :
          (1 : C) - ((1 - θ) • M.effect (Fin.last m) + (θ / (m + 1 : ℝ)) • (1 : C)) =
          (1 - θ / (m + 1 : ℝ)) • (1 : C) - (1 - θ) • M.effect (Fin.last m) := by
        simp only [sub_smul, one_smul]; abel
      rw [hsub_eq, sub_le_self_iff]
      exact smul_nonneg (by linarith) (M.nonneg _)
    have hsa := hnn_sum.isSelfAdjoint
    rw [← cfc_id ℝ _ hsa]
    have h0_bound : 0 ≤ 1 - θ / (m + 1 : ℝ) := by
      have hdiv : θ / (m + 1 : ℝ) ≤ θ :=
        div_le_self hθ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    refine norm_cfc_le h0_bound fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hnn_sum ht
    have hsub_nn : 0 ≤ ((1 - θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C) - ∑ i : Fin m, M' i.castSucc :=
      sub_nonneg.mpr hle_bound
    have hmem : (1 - θ / (m + 1 : ℝ)) - t ∈
        spectrum ℝ (((1 - θ / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : C) - ∑ i : Fin m, M' i.castSucc) := by
      let c₀ : ℝ := 1 - θ / (m + 1 : ℝ)
      have hcfc_sub : cfc (fun x : ℝ ↦ c₀ - x) (∑ i : Fin m, M' i.castSucc) =
          (c₀ : ℂ) • (1 : C) - ∑ i : Fin m, M' i.castSucc := by
        have hfun : (fun x : ℝ ↦ c₀ - x) = (fun x : ℝ ↦ c₀ + (-1 : ℝ) * x) := by ext x; ring
        rw [hfun, cfc_const_add c₀ ((-1 : ℝ) * ·) _
            ((continuous_const.mul continuous_id).continuousOn) hsa,
          cfc_const_mul_id (-1 : ℝ) _ hsa, Algebra.algebraMap_eq_smul_one,
          ← Complex.coe_smul, neg_one_smul, ← sub_eq_add_neg]
      rw [← hcfc_sub, cfc_map_spectrum (fun x : ℝ ↦ c₀ - x) _ hsa
        ((continuous_const.sub continuous_id).continuousOn)]
      exact ⟨t, ht, rfl⟩
    have ht_le : t ≤ 1 - θ / (m + 1 : ℝ) := by linarith [spectrum_nonneg_of_nonneg hsub_nn hmem]
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht_le
  -- Step 2: Approximate each `CFC.sqrt (M' i.castSucc)` (`i : Fin m`) by `Z_i.eval PC.gen`:
  let slack : ℝ := min (θ / (2 * (m + 1 : ℝ))) (η₀ / 2)
  have hslack_pos : 0 < slack := lt_min (by positivity) (by positivity)
  let τ : ℝ := min 1 (slack / (3 * (m + 1 : ℝ)))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hex_Z : ∀ i : Fin m, ∃ z : RatStarPoly ℕ,
      ‖CFC.sqrt (M' i.castSucc) - z.eval PC.gen‖ < τ := fun i ↦ by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
      (PC.denseRange_eval (CFC.sqrt (M' i.castSucc))) τ hτ_pos
    exact ⟨z, by simpa [dist_eq_norm] using hz⟩
  let Z : List (RatStarPoly ℕ) := (List.finRange m).map fun i ↦ (hex_Z i).choose
  have hZ_getD : ∀ i : Fin m, Z.getD i.val [] = (hex_Z i).choose := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Z])]
    simp [Z]
  have hsq_diff : ∀ i : Fin m,
      ‖M' i.castSucc - (star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen)‖ <
        3 * τ := fun i ↦ by
    set w := CFC.sqrt (M' i.castSucc)
    set z := (hex_Z i).choose.eval PC.gen
    have hw_sa : IsSelfAdjoint w := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hw_sq : star w * w = M' i.castSucc := by
      rw [hw_sa.star_eq, CFC.sqrt_mul_sqrt_self _ (hM'_nn _)]
    have hw_norm : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [CFC.sqrt_eq_real_sqrt _ (hM'_nn _), cfcₙ_eq_cfc]
      refine norm_cfc_le zero_le_one fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := spectrum_mem_Icc_of_zero_le_le_one (hM'_nn _) (hM'_le1 _) ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact Real.sqrt_le_one.mpr ht1
    have hwz : ‖w - z‖ < τ := (hex_Z i).choose_spec
    have hz_norm : ‖z‖ ≤ 2 := by
      have h1 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        have : z = w - (w - z) := by abel
        exact (congrArg norm this).le.trans (norm_sub_le _ _)
      have : τ ≤ 1 := min_le_left _ _
      linarith
    rw [← hw_sq]
    have hsplit : star w * w - star z * z = star (w - z) * w + star z * (w - z) := by
      rw [star_sub]; noncomm_ring
    rw [hsplit]
    have ht1 : ‖star (w - z) * w‖ ≤ ‖w - z‖ := by
      calc
        ‖star (w - z) * w‖ ≤ ‖star (w - z)‖ * ‖w‖ := norm_mul_le _ _
        _ = ‖w - z‖ * ‖w‖ := by rw [norm_star]
        _ ≤ ‖w - z‖ * 1 := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
        _ = ‖w - z‖ := mul_one _
    have ht2 : ‖star z * (w - z)‖ ≤ 2 * ‖w - z‖ := by
      calc
        ‖star z * (w - z)‖ ≤ ‖star z‖ * ‖w - z‖ := norm_mul_le _ _
        _ = ‖z‖ * ‖w - z‖ := by rw [norm_star]
        _ ≤ 2 * ‖w - z‖ := mul_le_mul_of_nonneg_right hz_norm (norm_nonneg _)
    linarith [norm_add_le (star (w - z) * w) (star z * (w - z))]
  have hsumSq_eval : (sumSqPoly (m + 1) Z).eval PC.gen =
      ∑ i : Fin m, star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen := by
    dsimp [sumSqPoly]
    rw [eval_foldr_range_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hZ_getD i, RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
  have hsum_diff_lt : ‖(∑ i : Fin m, M' i.castSucc) - (sumSqPoly (m + 1) Z).eval PC.gen‖ <
      slack := by
    rw [hsumSq_eval, ← Finset.sum_sub_distrib]
    have hle : ‖∑ i : Fin m,
        (M' i.castSucc - star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen)‖ ≤
        (m : ℝ) * (3 * τ) := by
      calc
        ‖∑ i : Fin m,
            (M' i.castSucc - star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen)‖
            ≤ ∑ i : Fin m,
                ‖M' i.castSucc -
                  star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, (3 * τ) := Finset.sum_le_sum fun i _ ↦ (hsq_diff i).le
        _ = (m : ℝ) * (3 * τ) := by simp
    have h3m_lt : (m : ℝ) * (3 * τ) < slack := by
      have hτ_le : τ ≤ slack / (3 * (m + 1 : ℝ)) := min_le_right _ _
      calc
        (m : ℝ) * (3 * τ) = (3 * (m : ℝ)) * τ := by ring
        _ < (3 * (m + 1 : ℝ)) * τ := mul_lt_mul_of_pos_right (by linarith) hτ_pos
        _ ≤ (3 * (m + 1 : ℝ)) * (slack / (3 * (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hτ_le (by positivity)
        _ = slack := mul_div_cancel₀ _ (by positivity)
    exact hle.trans_lt h3m_lt
  refine ⟨Z, ?_, fun a ↦ ?_⟩
  · have htri : ‖(sumSqPoly (m + 1) Z).eval PC.gen‖ ≤
        ‖∑ i : Fin m, M' i.castSucc‖ +
          ‖(∑ i : Fin m, M' i.castSucc) - (sumSqPoly (m + 1) Z).eval PC.gen‖ := by
      have : (sumSqPoly (m + 1) Z).eval PC.gen =
          (∑ i : Fin m, M' i.castSucc) -
            ((∑ i : Fin m, M' i.castSucc) - (sumSqPoly (m + 1) Z).eval PC.gen) := by abel
      exact (congrArg norm this).le.trans (norm_sub_le _ _)
    have hslack_le : slack ≤ θ / (2 * (m + 1 : ℝ)) := min_le_left _ _
    have hhalf_div : θ / (2 * (m + 1 : ℝ)) = (θ / (m + 1 : ℝ)) / 2 := by
      field_simp
    have hpos_div : 0 < θ / (m + 1 : ℝ) := by positivity
    linarith
  · refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · dsimp [povmPoly]
      rw [ite_eq_right (lt_irrefl m), RatStarPoly.eval_sub, RatStarPoly.eval_one]
      have hm'_last : M' (Fin.last m) = 1 - ∑ i : Fin m, M' i.castSucc := by
        have := hM'_sum; rw [Fin.sum_univ_castSucc] at this; exact eq_sub_of_add_eq' this
      have hsplit : M.effect (Fin.last m) - (1 - (sumSqPoly (m + 1) Z).eval PC.gen) =
          (M.effect (Fin.last m) - M' (Fin.last m)) -
            ((∑ i : Fin m, M' i.castSucc) - (sumSqPoly (m + 1) Z).eval PC.gen) := by
        rw [hm'_last]; abel
      rw [hsplit]
      have hslack_le : slack ≤ η₀ / 2 := min_le_right _ _
      linarith [norm_sub_le (M.effect (Fin.last m) - M' (Fin.last m))
        ((∑ i : Fin m, M' i.castSucc) - (sumSqPoly (m + 1) Z).eval PC.gen),
        hM_sub_M' (Fin.last m)]
    · dsimp [povmPoly]
      rw [ite_eq_left i.isLt, hZ_getD i, RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
      have hsplit : M.effect i.castSucc -
            star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen =
          (M.effect i.castSucc - M' i.castSucc) +
            (M' i.castSucc -
              star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen) := by abel
      rw [hsplit]
      have h3τ_le : 3 * τ ≤ η₀ / 2 := by
        have h1 : τ ≤ slack / (3 * (m + 1 : ℝ)) := min_le_right _ _
        have h2 : slack ≤ η₀ / 2 := min_le_right _ _
        have h3 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        calc
          3 * τ ≤ 3 * (slack / (3 * (m + 1 : ℝ))) := mul_le_mul_of_nonneg_left h1 zero_le_three
          _ = slack / (m + 1 : ℝ) := by field_simp
          _ ≤ slack := div_le_self hslack_pos.le h3
          _ ≤ η₀ / 2 := h2
      linarith [norm_add_le (M.effect i.castSucc - M' i.castSucc)
        (M' i.castSucc - star ((hex_Z i).choose.eval PC.gen) * (hex_Z i).choose.eval PC.gen),
        hM_sub_M' i.castSucc, hsq_diff i]

end RationalPOVMs

end Papers.arxiv_2303_02301
