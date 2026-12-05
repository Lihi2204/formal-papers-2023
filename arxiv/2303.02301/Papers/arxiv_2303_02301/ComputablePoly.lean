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

public import CslibFrontier.Foundations.Computability.ComputablePred
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Computability.RE
public import Papers.arxiv_2303_02301.Defs

/-!
# Computable Rational Star-Polynomial Arithmetic and Norm-Approximation Equivalence

This module develops partial-recursive (`Computable`, `ComputablePred`, `REPred`) arithmetic over
`RatCode`, `DyadicRat`, `GaussianRat`, and `RatStarPoly ℕ`, proves decidability (`ComputablePred`)
of semantic `StarPolynomial ℂ ℕ` equality for rational `⋆`-polynomials, and establishes the
equivalence between two-sided recursively enumerable rational norm bounds and
`IsComputablePresentation` (`main.tex:252, 483–484` of `arXiv:2303.02301`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section ComputableRationalArithmetic

namespace DyadicRat

/-- Exact addition of nonnegative dyadic rationals `d₁ + d₂`. -/
def add (d₁ d₂ : DyadicRat) : DyadicRat :=
  ⟨d₁.num * 2 ^ d₂.exp + d₂.num * 2 ^ d₁.exp, d₁.exp + d₂.exp⟩

@[simp]
theorem add_toRat (d₁ d₂ : DyadicRat) : (d₁.add d₂).toRat = d₁.toRat + d₂.toRat := by
  simp only [add, toRat_eq]
  have h1 : (2 : ℚ) ^ d₁.exp ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ d₂.exp ≠ 0 := by positivity
  rw [pow_add]
  push_cast
  field_simp [h1, h2]

@[simp]
theorem add_toReal (d₁ d₂ : DyadicRat) : (d₁.add d₂).toReal = d₁.toReal + d₂.toReal := by
  rw [← coe_toRat, add_toRat, Rat.cast_add, coe_toRat, coe_toRat]

theorem primrec_num : Primrec DyadicRat.num :=
  (Primrec.fst.comp (Primrec.encode_iff.mp Primrec.encode : Primrec equivProd)).of_eq
    fun _ ↦ by simp

theorem primrec_exp : Primrec DyadicRat.exp :=
  (Primrec.snd.comp (Primrec.encode_iff.mp Primrec.encode : Primrec equivProd)).of_eq
    fun _ ↦ by simp

theorem primrec_mk : Primrec₂ DyadicRat.mk := by
  have h1 : Primrec (fun p : ℕ × ℕ ↦ equivProd (equivProd.symm p)) :=
    (Primrec.id : Primrec (id : ℕ × ℕ → ℕ × ℕ)).of_eq
      fun p ↦ (Equiv.apply_symm_apply equivProd p).symm
  have hsymm : Primrec (fun p : ℕ × ℕ ↦ DyadicRat.mk p.1 p.2) :=
    ((Primrec.of_equiv_iff (e := equivProd)).mp h1).of_eq equivProd_symm_apply
  exact Primrec.to₂ hsymm

theorem primrec_twoPow : Primrec (fun e : ℕ ↦ 2 ^ e) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).of_eq fun e ↦ ?_
  dsimp
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

theorem primrec_twoPowNeg : Primrec DyadicRat.twoPowNeg :=
  (primrec_mk.comp (Primrec.const 1) Primrec.id).of_eq fun m ↦ (twoPowNeg_eq m).symm

theorem primrec_add : Primrec₂ DyadicRat.add := by
  have hn1 : Primrec fun p : DyadicRat × DyadicRat ↦ p.1.num := primrec_num.comp Primrec.fst
  have he1 : Primrec fun p : DyadicRat × DyadicRat ↦ p.1.exp := primrec_exp.comp Primrec.fst
  have hn2 : Primrec fun p : DyadicRat × DyadicRat ↦ p.2.num := primrec_num.comp Primrec.snd
  have he2 : Primrec fun p : DyadicRat × DyadicRat ↦ p.2.exp := primrec_exp.comp Primrec.snd
  have hnum : Primrec fun p : DyadicRat × DyadicRat ↦
      p.1.num * 2 ^ p.2.exp + p.2.num * 2 ^ p.1.exp :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp hn1 (primrec_twoPow.comp he2))
      (Primrec.nat_mul.comp hn2 (primrec_twoPow.comp he1))
  have hexp : Primrec fun p : DyadicRat × DyadicRat ↦ p.1.exp + p.2.exp :=
    Primrec.nat_add.comp he1 he2
  exact Primrec.to₂ (primrec_mk.comp hnum hexp)

end DyadicRat

namespace RatCode

/-- Reconstruct `RatCode` from an unreduced fraction `((p : ℚ) - (m : ℚ)) / (d : ℚ)` (`0` when
`d = 0`). -/
def ofFrac (t : ℕ × ℕ × ℕ) : RatCode :=
  ⟨if t.2.2 = 0 then 0 else ((t.1 : ℚ) - (t.2.1 : ℚ)) / (t.2.2 : ℚ)⟩

/-- `ofFrac` is partial-recursively `Computable` (via cross-multiplication search over
`RatCode`). -/
theorem computable_ofFrac : _root_.Computable ofFrac := by
  let matchBool (t : ℕ × ℕ × ℕ) (r : RatCode) : Bool :=
    if t.2.2 = 0 then
      decide (r.posPart = 0 ∧ r.negPart = 0)
    else
      decide (t.1 * r.den + r.negPart * t.2.2 = r.posPart * t.2.2 + t.2.1 * r.den)
  have hprim_match : Primrec₂ matchBool := by
    have hp1 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hm1 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hd1 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hparts : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦
        (x.2.posPart, x.2.negPart, x.2.den) :=
      primrec_parts.comp Primrec.snd
    have hp2 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.2.posPart :=
      Primrec.fst.comp hparts
    have hm2 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.2.negPart :=
      Primrec.fst.comp (Primrec.snd.comp hparts)
    have hd2 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.2.den :=
      Primrec.snd.comp (Primrec.snd.comp hparts)
    have hcond0 : PrimrecPred fun x : (ℕ × ℕ × ℕ) × RatCode ↦ x.1.2.2 = 0 :=
      Primrec.eq.comp hd1 (Primrec.const 0)
    have hbr0 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦
        decide (x.2.posPart = 0 ∧ x.2.negPart = 0) :=
      (PrimrecPred.and (Primrec.eq.comp hp2 (Primrec.const 0))
        (Primrec.eq.comp hm2 (Primrec.const 0))).decide
    have hlhs : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦
        x.1.1 * x.2.den + x.2.negPart * x.1.2.2 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hd2) (Primrec.nat_mul.comp hm2 hd1)
    have hrhs : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦
        x.2.posPart * x.1.2.2 + x.1.2.1 * x.2.den :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp hp2 hd1) (Primrec.nat_mul.comp hm1 hd2)
    have hbr1 : Primrec fun x : (ℕ × ℕ × ℕ) × RatCode ↦
        decide (x.1.1 * x.2.den + x.2.negPart * x.1.2.2 =
          x.2.posPart * x.1.2.2 + x.1.2.1 * x.2.den) :=
      (Primrec.eq.comp hlhs hrhs).decide
    exact Primrec.to₂ (Primrec.ite hcond0 hbr0 hbr1)
  have hmatch_iff : ∀ (t : ℕ × ℕ × ℕ) (r : RatCode),
      matchBool t r = true ↔ r = ofFrac t := by
    rintro ⟨p, m, d⟩ r
    dsimp [matchBool, ofFrac]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceIte, decide_eq_true_eq]
      constructor
      · rintro ⟨hp, hm⟩
        ext
        rw [r.val_eq_div, hp, hm]
        simp
      · intro hr
        have hv : r.val = 0 := by simpa using congrArg RatCode.val hr
        have hr0 : r = ⟨0⟩ := RatCode.ext hv
        subst hr0
        simp
    · rw [ite_eq_right hd0, ite_eq_right hd0, decide_eq_true_eq]
      have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hrd_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
      constructor
      · intro hnat
        ext
        rw [r.val_eq_div, div_eq_div_iff hrd_q hd_q]
        have hq : ((p * r.den + r.negPart * d : ℕ) : ℚ) =
            ((r.posPart * d + m * r.den : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hq
        linarith
      · intro hr
        have hv : r.val = ((p : ℚ) - (m : ℚ)) / (d : ℚ) := congrArg RatCode.val hr
        rw [r.val_eq_div, div_eq_div_iff hrd_q hd_q] at hv
        have hq : ((p * r.den + r.negPart * d : ℕ) : ℚ) =
            ((r.posPart * d + m * r.den : ℕ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast hq
  let searchOpt (t : ℕ × ℕ × ℕ) (n : ℕ) : Option RatCode :=
    match Encodable.decode (α := RatCode) n with
    | none => none
    | some r => if matchBool t r then some r else none
  have hcomp_search : _root_.Computable₂ searchOpt := by
    have hdec : _root_.Computable fun x : (ℕ × ℕ × ℕ) × ℕ ↦
        Encodable.decode (α := RatCode) x.2 :=
      _root_.Computable.decode.comp _root_.Computable.snd
    have hbr_p : _root_.Computable fun y : ((ℕ × ℕ × ℕ) × ℕ) × RatCode ↦
        if matchBool y.1.1 y.2 then some y.2 else none := by
      have hm : _root_.Computable fun y : ((ℕ × ℕ × ℕ) × ℕ) × RatCode ↦
          matchBool y.1.1 y.2 :=
        hprim_match.to_comp.comp (_root_.Computable.fst.comp _root_.Computable.fst)
          _root_.Computable.snd
      refine (_root_.Computable.cond hm (_root_.Computable.option_some.comp _root_.Computable.snd)
        (_root_.Computable.const none)).of_eq fun ⟨⟨t, _⟩, r⟩ ↦ ?_
      cases matchBool t r <;> rfl
    have hsearch_p : _root_.Computable fun x : (ℕ × ℕ × ℕ) × ℕ ↦ searchOpt x.1 x.2 := by
      refine (_root_.Computable.option_casesOn hdec (_root_.Computable.const none)
        (_root_.Computable.to₂ hbr_p)).of_eq fun ⟨t, n⟩ ↦ ?_
      dsimp [searchOpt]
      cases Encodable.decode (α := RatCode) n <;> rfl
    exact _root_.Computable.to₂ hsearch_p
  refine (Partrec.rfindOpt hcomp_search).of_eq_tot fun t ↦ ?_
  have hmem0 : ofFrac t ∈ searchOpt t (Encodable.encode (ofFrac t)) := by
    dsimp [searchOpt]
    rw [Encodable.encodek]
    dsimp only
    rw [ite_eq_left ((hmatch_iff t (ofFrac t)).mpr rfl)]
    rfl
  have hdom : (Nat.rfindOpt (searchOpt t)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode (ofFrac t), ofFrac t, hmem0⟩
  have hget := Part.get_mem hdom
  obtain ⟨n₁, hn₁⟩ := Nat.rfindOpt_spec hget
  dsimp [searchOpt] at hn₁
  rcases hdec₁ : Encodable.decode (α := RatCode) n₁ with _ | r
  · rw [hdec₁] at hn₁; simp at hn₁
  · rw [hdec₁] at hn₁
    dsimp only at hn₁
    by_cases hm : matchBool t r = true
    · rw [ite_eq_left hm, Option.mem_def, Option.some.injEq] at hn₁
      have hr_eq : r = ofFrac t := (hmatch_iff t r).mp hm
      rwa [← hr_eq, hn₁]
    · rw [ite_eq_right hm] at hn₁; simp at hn₁

theorem computable_ofNat : _root_.Computable (fun n : ℕ ↦ (⟨(n : ℚ)⟩ : RatCode)) := by
  refine (computable_ofFrac.comp
    (_root_.Computable.pair _root_.Computable.id
      (_root_.Computable.const (0, 1)))).of_eq fun n ↦ ?_
  ext; simp [ofFrac]

theorem primrec_twoPow : Primrec (fun e : ℕ ↦ 2 ^ e) :=
  DyadicRat.primrec_twoPow

theorem val_ofFrac_of_ne_zero {p m d : ℕ} (hd : d ≠ 0) :
    (ofFrac (p, m, d)).val = ((p : ℚ) - (m : ℚ)) / (d : ℚ) := by
  simp [ofFrac, hd]

theorem computable_ofDyadic : _root_.Computable (fun d : DyadicRat ↦ (⟨d.toRat⟩ : RatCode)) := by
  have hden : Primrec (fun d : DyadicRat ↦ 2 ^ d.exp) :=
    DyadicRat.primrec_twoPow.comp DyadicRat.primrec_exp
  refine (computable_ofFrac.comp
    (Primrec.pair DyadicRat.primrec_num (Primrec.pair (Primrec.const 0) hden)).to_comp).of_eq
      fun d ↦ ?_
  ext
  simp [ofFrac, DyadicRat.toRat_eq]

theorem computable_neg : _root_.Computable (fun a : RatCode ↦ (⟨-a.val⟩ : RatCode)) := by
  have ht : Primrec fun a : RatCode ↦ (a.negPart, a.posPart, a.den) :=
    Primrec.pair (Primrec.fst.comp (Primrec.snd.comp primrec_parts))
      (Primrec.pair (Primrec.fst.comp primrec_parts)
        (Primrec.snd.comp (Primrec.snd.comp primrec_parts)))
  refine (computable_ofFrac.comp ht.to_comp).of_eq fun a ↦ ?_
  ext
  have hne : a.den ≠ 0 := a.den_pos.ne'
  dsimp [ofFrac]
  rw [ite_eq_right hne, a.val_eq_div]
  ring

theorem computable_add : _root_.Computable₂ (fun a b : RatCode ↦ (⟨a.val + b.val⟩ : RatCode)) := by
  have ha : Primrec fun x : RatCode × RatCode ↦ (x.1.posPart, x.1.negPart, x.1.den) :=
    primrec_parts.comp Primrec.fst
  have hb : Primrec fun x : RatCode × RatCode ↦ (x.2.posPart, x.2.negPart, x.2.den) :=
    primrec_parts.comp Primrec.snd
  have hp : Primrec fun x : RatCode × RatCode ↦ x.1.posPart * x.2.den + x.2.posPart * x.1.den :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.snd.comp (Primrec.snd.comp hb)))
      (Primrec.nat_mul.comp (Primrec.fst.comp hb) (Primrec.snd.comp (Primrec.snd.comp ha)))
  have hm : Primrec fun x : RatCode × RatCode ↦ x.1.negPart * x.2.den + x.2.negPart * x.1.den :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp ha))
        (Primrec.snd.comp (Primrec.snd.comp hb)))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hb))
        (Primrec.snd.comp (Primrec.snd.comp ha)))
  have hd : Primrec fun x : RatCode × RatCode ↦ x.1.den * x.2.den :=
    Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp ha))
      (Primrec.snd.comp (Primrec.snd.comp hb))
  have hadd_p : _root_.Computable fun x : RatCode × RatCode ↦ (⟨x.1.val + x.2.val⟩ : RatCode) := by
    refine (computable_ofFrac.comp (Primrec.pair hp (Primrec.pair hm hd)).to_comp).of_eq
      fun ⟨a, b⟩ ↦ ?_
    ext
    have ha_ne : a.den ≠ 0 := a.den_pos.ne'
    have hb_ne : b.den ≠ 0 := b.den_pos.ne'
    have hab_ne : a.den * b.den ≠ 0 := mul_ne_zero ha_ne hb_ne
    dsimp [ofFrac]
    rw [ite_eq_right hab_ne, a.val_eq_div, b.val_eq_div]
    have ha_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_ne
    have hb_q : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
    push_cast
    field_simp [ha_q, hb_q]
    ring
  exact _root_.Computable.to₂ hadd_p

theorem computable_sub : _root_.Computable₂ (fun a b : RatCode ↦ (⟨a.val - b.val⟩ : RatCode)) := by
  have hsub_p : _root_.Computable fun x : RatCode × RatCode ↦ (⟨x.1.val - x.2.val⟩ : RatCode) :=
    (computable_add.comp _root_.Computable.fst
      (computable_neg.comp _root_.Computable.snd)).of_eq fun ⟨a, b⟩ ↦ by
      ext; simp [sub_eq_add_neg]
  exact _root_.Computable.to₂ hsub_p

theorem computable_mul : _root_.Computable₂ (fun a b : RatCode ↦ (⟨a.val * b.val⟩ : RatCode)) := by
  have ha : Primrec fun x : RatCode × RatCode ↦ (x.1.posPart, x.1.negPart, x.1.den) :=
    primrec_parts.comp Primrec.fst
  have hb : Primrec fun x : RatCode × RatCode ↦ (x.2.posPart, x.2.negPart, x.2.den) :=
    primrec_parts.comp Primrec.snd
  have hp : Primrec fun x : RatCode × RatCode ↦
      x.1.posPart * x.2.posPart + x.1.negPart * x.2.negPart :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp ha))
        (Primrec.fst.comp (Primrec.snd.comp hb)))
  have hm : Primrec fun x : RatCode × RatCode ↦
      x.1.posPart * x.2.negPart + x.1.negPart * x.2.posPart :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.fst.comp (Primrec.snd.comp hb)))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp ha)) (Primrec.fst.comp hb))
  have hd : Primrec fun x : RatCode × RatCode ↦ x.1.den * x.2.den :=
    Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp ha))
      (Primrec.snd.comp (Primrec.snd.comp hb))
  have hmul_p : _root_.Computable fun x : RatCode × RatCode ↦ (⟨x.1.val * x.2.val⟩ : RatCode) := by
    refine (computable_ofFrac.comp (Primrec.pair hp (Primrec.pair hm hd)).to_comp).of_eq
      fun ⟨a, b⟩ ↦ ?_
    ext
    have ha_ne : a.den ≠ 0 := a.den_pos.ne'
    have hb_ne : b.den ≠ 0 := b.den_pos.ne'
    have hab_ne : a.den * b.den ≠ 0 := mul_ne_zero ha_ne hb_ne
    dsimp [ofFrac]
    rw [ite_eq_right hab_ne, a.val_eq_div, b.val_eq_div]
    have ha_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_ne
    have hb_q : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
    push_cast
    field_simp [ha_q, hb_q]
    ring
  exact _root_.Computable.to₂ hmul_p

theorem computablePred_le :
    ComputablePred (fun p : RatCode × RatCode ↦ p.1.val ≤ p.2.val) := by
  have ha : Primrec fun x : RatCode × RatCode ↦ (x.1.posPart, x.1.negPart, x.1.den) :=
    primrec_parts.comp Primrec.fst
  have hb : Primrec fun x : RatCode × RatCode ↦ (x.2.posPart, x.2.negPart, x.2.den) :=
    primrec_parts.comp Primrec.snd
  have hlhs : Primrec fun x : RatCode × RatCode ↦
      x.1.posPart * x.2.den + x.2.negPart * x.1.den :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp ha) (Primrec.snd.comp (Primrec.snd.comp hb)))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hb))
        (Primrec.snd.comp (Primrec.snd.comp ha)))
  have hrhs : Primrec fun x : RatCode × RatCode ↦
      x.2.posPart * x.1.den + x.1.negPart * x.2.den :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp hb) (Primrec.snd.comp (Primrec.snd.comp ha)))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp ha))
        (Primrec.snd.comp (Primrec.snd.comp hb)))
  refine (ComputablePred.nat_le hlhs.to_comp hrhs.to_comp).of_eq fun ⟨a, b⟩ ↦ ?_
  rw [a.val_eq_div, b.val_eq_div]
  have ha_pos : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
  have hb_pos : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr b.den_pos
  rw [div_le_div_iff₀ ha_pos hb_pos]
  constructor
  · intro hnat
    have hq : ((a.posPart * b.den + b.negPart * a.den : ℕ) : ℚ) ≤
        ((b.posPart * a.den + a.negPart * b.den : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith
  · intro hq
    have hq' : ((a.posPart * b.den + b.negPart * a.den : ℕ) : ℚ) ≤
        ((b.posPart * a.den + a.negPart * b.den : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq'

theorem computablePred_lt :
    ComputablePred (fun p : RatCode × RatCode ↦ p.1.val < p.2.val) :=
  (computablePred_le.comp (_root_.Computable.pair _root_.Computable.snd
    _root_.Computable.fst)).not.of_eq fun ⟨_a, _b⟩ ↦ not_le

theorem computable_abs : _root_.Computable (fun a : RatCode ↦ (⟨|a.val|⟩ : RatCode)) := by
  have hlt0 : ComputablePred (fun a : RatCode ↦ a.val < 0) :=
    computablePred_lt.comp (_root_.Computable.pair _root_.Computable.id
      (_root_.Computable.const (⟨0⟩ : RatCode)))
  refine (_root_.Computable.cond hlt0.decide computable_neg _root_.Computable.id).of_eq fun a ↦ ?_
  ext
  by_cases h : a.val < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

end RatCode

namespace GaussianRat

theorem toComplex_injective : Function.Injective toComplex := by
  intro z w h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [toComplex_re] at hre
  simp only [toComplex_im] at him
  ext
  · exact Rat.cast_injective hre
  · exact Rat.cast_injective him

theorem computable_reCode : _root_.Computable (fun z : GaussianRat ↦ (⟨z.re⟩ : RatCode)) :=
  ((Primrec.fst.comp (Primrec.encode_iff.mp Primrec.encode : Primrec equivRatCodeProd)).of_eq
    fun _ ↦ by simp).to_comp

theorem computable_imCode : _root_.Computable (fun z : GaussianRat ↦ (⟨z.im⟩ : RatCode)) :=
  ((Primrec.snd.comp (Primrec.encode_iff.mp Primrec.encode : Primrec equivRatCodeProd)).of_eq
    fun _ ↦ by simp).to_comp

theorem computable_mkCode :
    _root_.Computable₂ (fun a b : RatCode ↦ (⟨a.val, b.val⟩ : GaussianRat)) := by
  have h1 : Primrec (fun a : RatCode × RatCode ↦ equivRatCodeProd (equivRatCodeProd.symm a)) :=
    (Primrec.id : Primrec (id : RatCode × RatCode → RatCode × RatCode)).of_eq
      fun a ↦ (Equiv.apply_symm_apply equivRatCodeProd a).symm
  have hsymm : Primrec (fun p : RatCode × RatCode ↦ (⟨p.1.val, p.2.val⟩ : GaussianRat)) :=
    ((Primrec.of_equiv_iff (e := equivRatCodeProd)).mp h1).of_eq equivRatCodeProd_symm_apply
  exact (Primrec.to₂ hsymm).to_comp

theorem computable_add : _root_.Computable₂ ((· + ·) : GaussianRat → GaussianRat →
    GaussianRat) := by
  have h_p : _root_.Computable fun p : GaussianRat × GaussianRat ↦ p.1 + p.2 :=
    (computable_mkCode.comp
      (RatCode.computable_add.comp (computable_reCode.comp _root_.Computable.fst)
        (computable_reCode.comp _root_.Computable.snd))
      (RatCode.computable_add.comp (computable_imCode.comp _root_.Computable.fst)
        (computable_imCode.comp _root_.Computable.snd))).of_eq fun ⟨_, _⟩ ↦ by ext <;> simp
  exact _root_.Computable.to₂ h_p

theorem computable_mul : _root_.Computable₂ ((· * ·) : GaussianRat → GaussianRat →
    GaussianRat) := by
  have ar := computable_reCode.comp (_root_.Computable.fst (α := GaussianRat) (β := GaussianRat))
  have ai := computable_imCode.comp (_root_.Computable.fst (α := GaussianRat) (β := GaussianRat))
  have br := computable_reCode.comp (_root_.Computable.snd (α := GaussianRat) (β := GaussianRat))
  have bi := computable_imCode.comp (_root_.Computable.snd (α := GaussianRat) (β := GaussianRat))
  have h_p : _root_.Computable fun p : GaussianRat × GaussianRat ↦ p.1 * p.2 :=
    (computable_mkCode.comp
      (RatCode.computable_sub.comp (RatCode.computable_mul.comp ar br)
        (RatCode.computable_mul.comp ai bi))
      (RatCode.computable_add.comp (RatCode.computable_mul.comp ar bi)
        (RatCode.computable_mul.comp ai br))).of_eq fun ⟨_, _⟩ ↦ by ext <;> simp
  exact _root_.Computable.to₂ h_p

theorem computable_star : _root_.Computable (star : GaussianRat → GaussianRat) :=
  (computable_mkCode.comp computable_reCode (RatCode.computable_neg.comp computable_imCode)).of_eq
    fun _ ↦ by ext <;> simp

end GaussianRat

/-- General `Computable` list `foldr` helper for `Primcodable` types. -/
theorem computable_list_foldr
    {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : _root_.Computable f) (hg : _root_.Computable g) (hh : _root_.Computable₂ h) :
    _root_.Computable (fun a : α ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a)) := by
  let step (a : α) (kAcc : ℕ × σ) : σ :=
    match (f a)[(f a).length - 1 - kAcc.1]? with
    | none => kAcc.2
    | some b => h a (b, kAcc.2)
  have hstep : _root_.Computable₂ step := by
    have hidx : _root_.Computable fun x : α × (ℕ × σ) ↦ (f x.1).length - 1 - x.2.1 :=
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
        Primrec.snd).to_comp.comp
        (_root_.Computable.pair
          (_root_.Computable.list_length.comp (hf.comp _root_.Computable.fst))
          (_root_.Computable.fst.comp _root_.Computable.snd))
    have hget : _root_.Computable fun x : α × (ℕ × σ) ↦
        (f x.1)[(f x.1).length - 1 - x.2.1]? :=
      _root_.Computable.list_getElem?.comp (hf.comp _root_.Computable.fst) hidx
    have hsome : _root_.Computable₂ fun (x : α × (ℕ × σ)) (b : β) ↦ h x.1 (b, x.2.2) :=
      _root_.Computable.to₂ <|
        hh.comp (_root_.Computable.fst.comp _root_.Computable.fst)
          (_root_.Computable.pair _root_.Computable.snd
            (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.fst)))
    have hstep_p : _root_.Computable fun x : α × (ℕ × σ) ↦ step x.1 x.2 := by
      refine (_root_.Computable.option_casesOn hget
        (_root_.Computable.snd.comp _root_.Computable.snd) hsome).of_eq fun ⟨a, kAcc⟩ ↦ ?_
      dsimp [step]
      cases (f a)[(f a).length - 1 - kAcc.1]? <;> rfl
    exact _root_.Computable.to₂ hstep_p
  refine (_root_.Computable.nat_rec (_root_.Computable.list_length.comp hf) hg hstep).of_eq
    fun a ↦ ?_
  set L := f a
  suffices ∀ k ≤ L.length,
      Nat.rec (motive := fun _ ↦ σ) (g a) (fun y IH ↦ step a (y, IH)) k =
        (L.drop (L.length - k)).foldr (fun b s ↦ h a (b, s)) (g a) by
    simpa using this L.length le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : L.length - 1 - k < L.length := by omega
    have hdrop : L.drop (L.length - (k + 1)) =
      L[L.length - 1 - k]'hlt :: L.drop (L.length - k) := by
      have heq_idx : L.length - (k + 1) = L.length - 1 - k := by omega
      have heq_succ : L.length - k = (L.length - 1 - k) + 1 := by omega
      rw [heq_idx, heq_succ, List.drop_eq_getElem_cons hlt]
    simp only [ih (Nat.le_of_succ_le hk), step, L, List.getElem?_eq_getElem hlt, hdrop,
      List.foldr_cons]

namespace RatStarPoly

theorem computable_add {ι : Type*} [Primcodable ι] :
    _root_.Computable₂ (add : RatStarPoly ι → RatStarPoly ι → RatStarPoly ι) := by
  have hp : _root_.Computable fun pq : RatStarPoly ι × RatStarPoly ι ↦ add pq.1 pq.2 :=
    _root_.Computable.list_append.of_eq fun ⟨p, q⟩ ↦ (add_eq p q).symm
  exact _root_.Computable.to₂ hp

theorem computable_smul {ι : Type*} [Primcodable ι] :
    _root_.Computable₂ (smul : GaussianRat → RatStarPoly ι → RatStarPoly ι) := by
  have hp : _root_.Computable fun x : GaussianRat × RatStarPoly ι ↦ smul x.1 x.2 := by
    refine (computable_list_foldr _root_.Computable.snd (_root_.Computable.const [])
      (_root_.Computable.to₂ <|
        _root_.Computable.list_cons.comp
          (_root_.Computable.pair
            (GaussianRat.computable_mul.comp
              (_root_.Computable.fst.comp _root_.Computable.fst)
              (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
            (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun ⟨c, L⟩ ↦ ?_
    induction L with
    | nil => simp
    | cons hd tl ih => simp [← ih]
  exact _root_.Computable.to₂ hp

theorem computable_neg {ι : Type*} [Primcodable ι] :
    _root_.Computable (neg : RatStarPoly ι → RatStarPoly ι) :=
  (computable_smul.comp (_root_.Computable.const (-1)) _root_.Computable.id).of_eq
    fun p ↦ (neg_eq p).symm

theorem computable_sub {ι : Type*} [Primcodable ι] :
    _root_.Computable₂ (sub : RatStarPoly ι → RatStarPoly ι → RatStarPoly ι) := by
  have hp : _root_.Computable fun pq : RatStarPoly ι × RatStarPoly ι ↦ sub pq.1 pq.2 :=
    (computable_add.comp _root_.Computable.fst
      (computable_neg.comp _root_.Computable.snd)).of_eq fun ⟨p, q⟩ ↦ (sub_eq p q).symm
  exact _root_.Computable.to₂ hp

theorem computable_starPoly {ι : Type*} [Primcodable ι] :
    _root_.Computable (starPoly : RatStarPoly ι → RatStarPoly ι) := by
  have hrev_not : Primrec (fun m : RatStarMonom ι ↦ m.reverse.map fun lit ↦ (lit.1, !lit.2)) :=
    Primrec.list_map Primrec.list_reverse
      (Primrec.to₂ (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd))))
  refine (computable_list_foldr _root_.Computable.id (_root_.Computable.const [])
     (_root_.Computable.to₂ <|
      _root_.Computable.list_cons.comp
        (_root_.Computable.pair
          (GaussianRat.computable_star.comp (_root_.Computable.fst.comp
            (_root_.Computable.fst.comp _root_.Computable.snd)))
          (hrev_not.to_comp.comp (_root_.Computable.snd.comp
            (_root_.Computable.fst.comp _root_.Computable.snd))))
        (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun p ↦ ?_
  induction p with
  | nil => simp
  | cons hd tl ih => simp [← ih]

theorem computable_mul {ι : Type*} [Primcodable ι] :
    _root_.Computable₂ (mul : RatStarPoly ι → RatStarPoly ι → RatStarPoly ι) := by
  have hinner : _root_.Computable₂
      fun (q : RatStarPoly ι) (t₁ : GaussianRat × RatStarMonom ι) ↦
        q.map fun t₂ ↦ (t₁.1 * t₂.1, t₁.2 ++ t₂.2) := by
    have hinner_p : _root_.Computable
        fun x : RatStarPoly ι × (GaussianRat × RatStarMonom ι) ↦
          x.1.map fun t₂ ↦ (x.2.1 * t₂.1, x.2.2 ++ t₂.2) := by
      refine (computable_list_foldr (_root_.Computable.fst) (_root_.Computable.const [])
        (_root_.Computable.to₂ <|
          _root_.Computable.list_cons.comp
            (_root_.Computable.pair
              (GaussianRat.computable_mul.comp
                (_root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.fst))
                (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
              (_root_.Computable.list_append.comp
                (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.fst))
                (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))))
            (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun ⟨q, t₁⟩ ↦ ?_
      induction q with
      | nil => rfl
      | cons hd tl ih => simp only [List.foldr_cons, ih, List.map_cons]
    exact _root_.Computable.to₂ hinner_p
  have hmul_p : _root_.Computable fun pq : RatStarPoly ι × RatStarPoly ι ↦ mul pq.1 pq.2 := by
    refine (computable_list_foldr _root_.Computable.fst (_root_.Computable.const [])
      (_root_.Computable.to₂ <|
        _root_.Computable.list_append.comp
          (hinner.comp (_root_.Computable.snd.comp _root_.Computable.fst)
            (_root_.Computable.fst.comp _root_.Computable.snd))
          (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun ⟨p, q⟩ ↦ ?_
    induction p with
    | nil => simp
    | cons hd tl ih => rw [List.foldr_cons, ih, mul_cons_left]
  exact _root_.Computable.to₂ hmul_p

theorem forall_vars_subst {ι κ : Type*} (P : κ → Prop) (σ : ι → RatStarPoly κ)
    (hσ : ∀ (i : ι) (t : GaussianRat × RatStarMonom κ), t ∈ σ i → ∀ lit ∈ t.2, P lit.1)
    (p : RatStarPoly ι) :
    ∀ t ∈ subst σ p, ∀ lit ∈ t.2, P lit.1 := by
  have hmon : ∀ m : RatStarMonom ι,
      ∀ t ∈ m.foldr
        (fun lit mAcc ↦ mul (if lit.2 then starPoly (σ lit.1) else σ lit.1) mAcc)
        (one κ),
      ∀ lit ∈ t.2, P lit.1 := by
    intro m
    induction m with
    | nil =>
      intro t ht lit hlit
      simp only [List.foldr_nil, mem_one_iff] at ht
      subst ht
      simp at hlit
    | cons l tl ih =>
      intro t ht lit hlit
      simp only [List.foldr_cons] at ht
      rcases mem_mul_iff.mp ht with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      rcases List.mem_append.mp hlit with h₁ | h₂
      · by_cases hb : l.2
        · rw [ite_eq_left hb] at ht₁
          rcases mem_starPoly_iff.mp ht₁ with ⟨s, hs, rfl⟩
          rcases List.mem_map.mp h₁ with ⟨lit₀, hlit₀, rfl⟩
          exact hσ l.1 s hs lit₀ (List.mem_reverse.mp hlit₀)
        · rw [ite_eq_right hb] at ht₁
          exact hσ l.1 t₁ ht₁ lit h₁
      · exact ih t₂ ht₂ lit h₂
  rw [subst_eq_foldr]
  induction p with
  | nil => simp
  | cons hd tl ih =>
    intro t ht lit hlit
    simp only [List.foldr_cons] at ht
    rcases mem_add_iff.mp ht with hhead | htail
    · rcases mem_smul_iff.mp hhead with ⟨s, hs, rfl⟩
      exact hmon hd.2 s hs lit hlit
    · exact ih t htail lit hlit

/-- Coefficient of a monomial `m : RatStarMonom ℕ` in `p : RatStarPoly ℕ`. -/
def monomCoeff (m : RatStarMonom ℕ) (p : RatStarPoly ℕ) : GaussianRat :=
  p.foldr (fun t acc ↦ if t.2 = m then t.1 + acc else acc) 0

@[simp] theorem monomCoeff_nil (m : RatStarMonom ℕ) : monomCoeff m [] = 0 := by
  unfold monomCoeff; rfl

@[simp] theorem monomCoeff_cons (m : RatStarMonom ℕ) (t : GaussianRat × RatStarMonom ℕ)
    (tl : RatStarPoly ℕ) :
    monomCoeff m (t :: tl) = if t.2 = m then t.1 + monomCoeff m tl else monomCoeff m tl := by
  unfold monomCoeff; rfl

theorem monomCoeff_eq_zero_of_not_mem {m : RatStarMonom ℕ} {p : RatStarPoly ℕ}
    (hm : m ∉ p.map Prod.snd) : monomCoeff m p = 0 := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hm
    simp [Ne.symm hm.1, ih hm.2]

theorem computable_monomCoeff : _root_.Computable₂ monomCoeff := by
  have heq_m : Primrec fun x : (RatStarMonom ℕ × RatStarPoly ℕ) ×
      ((GaussianRat × RatStarMonom ℕ) × GaussianRat) ↦ decide (x.2.1.2 = x.1.1) := by
    have h1 : Primrec fun x : (RatStarMonom ℕ × RatStarPoly ℕ) ×
        ((GaussianRat × RatStarMonom ℕ) × GaussianRat) ↦
        Encodable.encode x.2.1.2 :=
      Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have h2 : Primrec fun x : (RatStarMonom ℕ × RatStarPoly ℕ) ×
        ((GaussianRat × RatStarMonom ℕ) × GaussianRat) ↦
        Encodable.encode x.1.1 :=
      Primrec.encode.comp (Primrec.fst.comp Primrec.fst)
    exact ((Primrec.eq.comp h1 h2).decide).of_eq fun _ ↦ by simp [Encodable.encode_inj]
  have hstep : _root_.Computable fun x : (RatStarMonom ℕ × RatStarPoly ℕ) ×
      ((GaussianRat × RatStarMonom ℕ) × GaussianRat) ↦
      if x.2.1.2 = x.1.1 then x.2.1.1 + x.2.2 else x.2.2 := by
    refine (_root_.Computable.cond heq_m.to_comp
      (GaussianRat.computable_add.comp
        (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
        (_root_.Computable.snd.comp _root_.Computable.snd))
      (_root_.Computable.snd.comp _root_.Computable.snd)).of_eq fun ⟨⟨m, _⟩, ⟨t, acc⟩⟩ ↦ ?_
    by_cases h : t.2 = m <;> simp [h]
  have hmc : _root_.Computable fun mp : RatStarMonom ℕ × RatStarPoly ℕ ↦ monomCoeff mp.1 mp.2 :=
    computable_list_foldr _root_.Computable.snd (_root_.Computable.const 0)
      (_root_.Computable.to₂ hstep)
  exact _root_.Computable.to₂ hmc

/-- Canonical algebra embedding of `TauCeti.StarPolynomial ℂ ℕ` into
`MonoidAlgebra ℂ (FreeMonoid (ℕ × Bool))`. -/
noncomputable def starPolyToMonoidAlg :
    TauCeti.StarPolynomial ℂ ℕ →ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid (ℕ × Bool)) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := ℕ × Bool)).toAlgHom.comp
    (TauCeti.StarPolynomial.toFreeAlgebra ℂ ℕ).toAlgHom

theorem starPolyToMonoidAlg_injective : Function.Injective starPolyToMonoidAlg :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := ℕ × Bool)).injective.comp
    (TauCeti.StarPolynomial.toFreeAlgebra ℂ ℕ).injective

theorem starPolyToMonoidAlg_monom (m : RatStarMonom ℕ) :
    starPolyToMonoidAlg (monomToStarPolynomial m) =
      MonoidAlgebra.single (FreeMonoid.ofList m) (1 : ℂ) := by
  induction m with
  | nil =>
    simp [starPolyToMonoidAlg, MonoidAlgebra.one_def, FreeMonoid.ofList_nil]
  | cons lit tl ih =>
    have hhead : starPolyToMonoidAlg
        (if lit.2 then star (TauCeti.StarPolynomial.X lit.1)
         else TauCeti.StarPolynomial.X lit.1) =
        MonoidAlgebra.single (FreeMonoid.of lit) (1 : ℂ) := by
      rcases lit with ⟨i, (_ | _)⟩
      · dsimp [starPolyToMonoidAlg]
        rw [TauCeti.StarPolynomial.toFreeAlgebra_X]
        exact FreeAlgebra.lift_ι_apply _ (i, false)
      · dsimp [starPolyToMonoidAlg]
        rw [TauCeti.StarPolynomial.toFreeAlgebra_star_X]
        exact FreeAlgebra.lift_ι_apply _ (i, true)
    have hcons : monomToStarPolynomial (lit :: tl) =
        (if lit.2 then star (TauCeti.StarPolynomial.X lit.1)
         else TauCeti.StarPolynomial.X lit.1) * monomToStarPolynomial tl := by
      rcases lit with ⟨i, (_ | _)⟩ <;> simp
    rw [hcons, map_mul, hhead, ih, MonoidAlgebra.single_mul_single, one_mul,
      ← FreeMonoid.ofList_cons]

theorem starPolyToMonoidAlg_apply (p : RatStarPoly ℕ) (m : RatStarMonom ℕ) :
    (starPolyToMonoidAlg p.toStarPolynomial).coeff (FreeMonoid.ofList m) =
      GaussianRat.toComplex (monomCoeff m p) := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    simp only [toStarPolynomial_cons, map_add, map_smul, starPolyToMonoidAlg_monom,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, ih, monomCoeff_cons]
    by_cases h : hd.2 = m
    · subst h
      simp [map_add]
    · have hne : FreeMonoid.ofList hd.2 ≠ FreeMonoid.ofList m :=
        fun hc ↦ h (by simpa using congrArg FreeMonoid.toList hc)
      simp [h, hne]

theorem toStarPolynomial_eq_iff (p q : RatStarPoly ℕ) :
    p.toStarPolynomial = q.toStarPolynomial ↔
      ∀ m ∈ (p ++ q).map Prod.snd, monomCoeff m p = monomCoeff m q := by
  constructor
  · intro heq m _
    apply GaussianRat.toComplex_injective
    rw [← starPolyToMonoidAlg_apply, ← starPolyToMonoidAlg_apply, heq]
  · intro hall
    apply starPolyToMonoidAlg_injective
    rw [← MonoidAlgebra.coeff_inj]
    ext w
    rw [← FreeMonoid.ofList_toList w, starPolyToMonoidAlg_apply, starPolyToMonoidAlg_apply]
    congr 1
    by_cases hm : w.toList ∈ (p ++ q).map Prod.snd
    · exact hall w.toList hm
    · simp only [List.map_append, List.mem_append, not_or] at hm
      rw [monomCoeff_eq_zero_of_not_mem hm.1, monomCoeff_eq_zero_of_not_mem hm.2]

/-- Equality of semantic `StarPolynomial ℂ ℕ` images of two `RatStarPoly ℕ` polynomials is a
`ComputablePred`. -/
theorem computablePred_toStarPolynomial_eq :
    ComputablePred (fun pq : RatStarPoly ℕ × RatStarPoly ℕ ↦
      pq.1.toStarPolynomial = pq.2.toStarPolynomial) := by
  have hmems : Primrec (fun pq : RatStarPoly ℕ × RatStarPoly ℕ ↦ (pq.1 ++ pq.2).map Prod.snd) :=
    Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
      (Primrec.to₂ (Primrec.snd.comp Primrec.snd))
  have hneq_m : ComputablePred (Function.uncurry
      fun (pq : RatStarPoly ℕ × RatStarPoly ℕ) (m : RatStarMonom ℕ) ↦
        monomCoeff m pq.1 ≠ monomCoeff m pq.2) := by
    have hc1 : _root_.Computable fun x : (RatStarPoly ℕ × RatStarPoly ℕ) × RatStarMonom ℕ ↦
        Encodable.encode (monomCoeff x.2 x.1.1) :=
      _root_.Computable.encode.comp
        (computable_monomCoeff.comp _root_.Computable.snd
          (_root_.Computable.fst.comp _root_.Computable.fst))
    have hc2 : _root_.Computable fun x : (RatStarPoly ℕ × RatStarPoly ℕ) × RatStarMonom ℕ ↦
        Encodable.encode (monomCoeff x.2 x.1.2) :=
      _root_.Computable.encode.comp
        (computable_monomCoeff.comp _root_.Computable.snd
          (_root_.Computable.snd.comp _root_.Computable.fst))
    exact ((ComputablePred.nat_le hc1 hc2).and (ComputablePred.nat_le hc2 hc1)).not.of_eq
      fun ⟨⟨_p, _q⟩, _m⟩ ↦
        not_congr ⟨fun ⟨h1, h2⟩ ↦ Encodable.encode_inj.mp (le_antisymm h1 h2),
          fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  refine (ComputablePred.exists_mem_list hneq_m hmems.to_comp).not.of_eq fun ⟨p, q⟩ ↦ ?_
  rw [toStarPolynomial_eq_iff]
  push Not
  rfl

end RatStarPoly

end ComputableRationalArithmetic

section UpperAndLowerNormEquivalence

universe u

/-- Every computable presentation has recursively enumerable strict upper norm bounds
`‖p(P.gen)‖ < r`. -/
theorem rePred_norm_lt_of_isComputablePresentation {C : Type u} [CStarAlgebra C]
    {P : Presentation C} (hP : IsComputablePresentation P) :
    REPred (fun x : RatStarPoly ℕ × RatCode ↦ ‖x.1.eval P.gen‖ < (x.2.val : ℝ)) := by
  obtain ⟨approx, hcomp, hspec⟩ := hP
  have hpred : ComputablePred (Function.uncurry
      fun (x : RatStarPoly ℕ × RatCode) (k : ℕ) ↦
        (approx x.1 k).val + (DyadicRat.twoPowNeg k).toRat < x.2.val) := by
    have hlhs : _root_.Computable fun y : (RatStarPoly ℕ × RatCode) × ℕ ↦
        (⟨(approx y.1.1 y.2).val + (DyadicRat.twoPowNeg y.2).toRat⟩ : RatCode) :=
      RatCode.computable_add.comp
        (hcomp.comp (_root_.Computable.fst.comp _root_.Computable.fst) _root_.Computable.snd)
        (RatCode.computable_ofDyadic.comp
          (DyadicRat.primrec_twoPowNeg.to_comp.comp _root_.Computable.snd))
    exact RatCode.computablePred_lt.comp
      (_root_.Computable.pair hlhs (_root_.Computable.snd.comp _root_.Computable.fst))
  refine (ComputablePred.rePred_exists hpred).of_eq fun ⟨p, r⟩ ↦ ?_
  dsimp [Function.uncurry]
  constructor
  · rintro ⟨k, hk⟩
    have hk_real : ((approx p k).val : ℝ) + (2 : ℝ) ^ (-(k : ℤ)) < (r.val : ℝ) := by
      have hcast : (((approx p k).val + (DyadicRat.twoPowNeg k).toRat : ℚ) : ℝ) < (r.val : ℝ) :=
        by exact_mod_cast hk
      simpa [Rat.cast_add] using hcast
    have habs := (abs_lt.mp (hspec p k)).2
    linarith
  · intro hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ((r.val : ℝ) - ‖p.eval P.gen‖))
    have h2k : 2 * (2 : ℝ) ^ (-(k : ℤ)) < (r.val : ℝ) - ‖p.eval P.gen‖ := by
      rw [zpow_neg, zpow_natCast]
      have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h1 : 2 / ((r.val : ℝ) - ‖p.eval P.gen‖) < (2 : ℝ) ^ k := hk.trans hpow
      have hpos : 0 < (r.val : ℝ) - ‖p.eval P.gen‖ := sub_pos.mpr hlt
      have h2 : 2 < ((r.val : ℝ) - ‖p.eval P.gen‖) * (2 : ℝ) ^ k := by
        have := (div_lt_iff₀ hpos).mp h1
        linarith
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨k, ?_⟩
    have habs := (abs_lt.mp (hspec p k)).1
    have hreal : (((approx p k).val + (DyadicRat.twoPowNeg k).toRat : ℚ) : ℝ) < (r.val : ℝ) := by
      simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
      linarith
    exact_mod_cast hreal

/-- Every computable presentation has recursively enumerable strict lower norm bounds
`r < ‖p(P.gen)‖`. -/
theorem rePred_norm_gt_of_isComputablePresentation {C : Type u} [CStarAlgebra C]
    {P : Presentation C} (hP : IsComputablePresentation P) :
    REPred (fun x : RatStarPoly ℕ × RatCode ↦ (x.2.val : ℝ) < ‖x.1.eval P.gen‖) := by
  obtain ⟨approx, hcomp, hspec⟩ := hP
  have htwoPow : _root_.Computable (fun k : ℕ ↦ (⟨(DyadicRat.twoPowNeg k).toRat⟩ : RatCode)) :=
    RatCode.computable_ofDyadic.comp DyadicRat.primrec_twoPowNeg.to_comp
  have hpred : ComputablePred (Function.uncurry
      fun (x : RatStarPoly ℕ × RatCode) (k : ℕ) ↦
        x.2.val + (DyadicRat.twoPowNeg k).toRat < (approx x.1 k).val) := by
    have hlhs : _root_.Computable fun y : (RatStarPoly ℕ × RatCode) × ℕ ↦
        (⟨y.1.2.val + (DyadicRat.twoPowNeg y.2).toRat⟩ : RatCode) :=
      RatCode.computable_add.comp
        (_root_.Computable.snd.comp _root_.Computable.fst)
        (htwoPow.comp _root_.Computable.snd)
    have hrhs : _root_.Computable fun y : (RatStarPoly ℕ × RatCode) × ℕ ↦ approx y.1.1 y.2 :=
      hcomp.comp (_root_.Computable.fst.comp _root_.Computable.fst) _root_.Computable.snd
    exact RatCode.computablePred_lt.comp (_root_.Computable.pair hlhs hrhs)
  refine (ComputablePred.rePred_exists hpred).of_eq fun ⟨p, r⟩ ↦ ?_
  dsimp [Function.uncurry]
  constructor
  · rintro ⟨k, hk⟩
    have hk_real : (r.val : ℝ) + (2 : ℝ) ^ (-(k : ℤ)) < ((approx p k).val : ℝ) := by
      have hcast : ((r.val + (DyadicRat.twoPowNeg k).toRat : ℚ) : ℝ) < ((approx p k).val : ℝ) :=
        by exact_mod_cast hk
      simpa [Rat.cast_add] using hcast
    have habs := (abs_lt.mp (hspec p k)).1
    linarith
  · intro hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / (‖p.eval P.gen‖ - (r.val : ℝ)))
    have h2k : 2 * (2 : ℝ) ^ (-(k : ℤ)) < ‖p.eval P.gen‖ - (r.val : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have hpos : 0 < ‖p.eval P.gen‖ - (r.val : ℝ) := sub_pos.mpr hgt
      have h1 : 2 < (‖p.eval P.gen‖ - (r.val : ℝ)) * (2 : ℝ) ^ k := by
        have := (div_lt_iff₀ hpos).mp (hk.trans hpow)
        linarith
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨k, ?_⟩
    have habs := (abs_lt.mp (hspec p k)).2
    have hreal : ((r.val + (DyadicRat.twoPowNeg k).toRat : ℚ) : ℝ) < ((approx p k).val : ℝ) := by
      simp only [Rat.cast_add, DyadicRat.coe_toRat, DyadicRat.twoPowNeg_toReal]
      linarith
    exact_mod_cast hreal

private def encPolyRat (pq : RatStarPoly ℕ × RatCode) : ℕ :=
  @Encodable.encode (RatStarPoly ℕ × RatCode) Primcodable.toEncodable pq

private def checkNormPair (c_up c_lo : Nat.Partrec.Code)
    (pk : RatStarPoly ℕ × ℕ) (tq : ℕ × RatCode) : Bool :=
  let δ : RatCode := ⟨(DyadicRat.twoPowNeg (pk.2 + 1)).toRat⟩
  let q_hi : RatCode := ⟨tq.2.val + δ.val⟩
  let q_lo : RatCode := ⟨tq.2.val - δ.val⟩
  decide (0 ≤ tq.2.val) &&
    (Nat.Partrec.Code.evaln tq.1 c_up (encPolyRat (pk.1, q_hi))).isSome &&
    (decide (tq.2.val = 0) ||
      (Nat.Partrec.Code.evaln tq.1 c_lo (encPolyRat (pk.1, q_lo))).isSome)

private theorem computable_checkNormPair (c_up c_lo : Nat.Partrec.Code) :
    _root_.Computable₂ (checkNormPair c_up c_lo) := by
  have htwoPow : _root_.Computable
      (fun k : ℕ ↦ (⟨(DyadicRat.twoPowNeg (k + 1)).toRat⟩ : RatCode)) :=
    RatCode.computable_ofDyadic.comp
      ((DyadicRat.primrec_twoPowNeg.comp Primrec.succ).to_comp)
  have hδ : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      (⟨(DyadicRat.twoPowNeg (x.1.2 + 1)).toRat⟩ : RatCode) :=
    htwoPow.comp (_root_.Computable.snd.comp _root_.Computable.fst)
  have hq : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦ x.2.2 :=
    _root_.Computable.snd.comp _root_.Computable.snd
  have ht : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦ x.2.1 :=
    _root_.Computable.fst.comp _root_.Computable.snd
  have hp : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦ x.1.1 :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hq_hi : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      (⟨x.2.2.val + (DyadicRat.twoPowNeg (x.1.2 + 1)).toRat⟩ : RatCode) :=
    RatCode.computable_add.comp hq hδ
  have hq_lo : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      (⟨x.2.2.val - (DyadicRat.twoPowNeg (x.1.2 + 1)).toRat⟩ : RatCode) :=
    RatCode.computable_sub.comp hq hδ
  have h0_le : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      decide ((0 : ℚ) ≤ x.2.2.val) :=
    (RatCode.computablePred_le.comp
      (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hq)).decide
  have hq_eq0 : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      decide (x.2.2.val = 0) :=
    ((RatCode.computablePred_le.comp
      (_root_.Computable.pair hq (_root_.Computable.const (⟨0⟩ : RatCode)))).and
      (RatCode.computablePred_le.comp
        (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hq))).of_eq
        (fun _ ↦ le_antisymm_iff.symm) |>.decide
  have henc : _root_.Computable encPolyRat := _root_.Computable.encode
  have heval_up : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      (Nat.Partrec.Code.evaln x.2.1 c_up (encPolyRat (x.1.1,
        (⟨x.2.2.val + (DyadicRat.twoPowNeg (x.1.2 + 1)).toRat⟩ : RatCode)))).isSome :=
    Primrec.option_isSome.to_comp.comp
      (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (_root_.Computable.pair
          (_root_.Computable.pair ht (_root_.Computable.const c_up))
          (henc.comp (_root_.Computable.pair hp hq_hi))))
  have heval_lo : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × (ℕ × RatCode) ↦
      (Nat.Partrec.Code.evaln x.2.1 c_lo (encPolyRat (x.1.1,
        (⟨x.2.2.val - (DyadicRat.twoPowNeg (x.1.2 + 1)).toRat⟩ : RatCode)))).isSome :=
    Primrec.option_isSome.to_comp.comp
      (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (_root_.Computable.pair
          (_root_.Computable.pair ht (_root_.Computable.const c_lo))
          (henc.comp (_root_.Computable.pair hp hq_lo))))
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h0_le heval_up)
    (Primrec.or.to_comp.comp hq_eq0 heval_lo)

private def searchNormOpt (c_up c_lo : Nat.Partrec.Code)
    (pk : RatStarPoly ℕ × ℕ) (n : ℕ) : Option RatCode :=
  match Encodable.decode (α := RatCode) (Nat.unpair n).2 with
  | none => none
  | some q => if checkNormPair c_up c_lo pk ((Nat.unpair n).1, q) then some q else none

private theorem computable_searchNormOpt (c_up c_lo : Nat.Partrec.Code) :
    _root_.Computable₂ (searchNormOpt c_up c_lo) := by
  have hdec : _root_.Computable fun x : (RatStarPoly ℕ × ℕ) × ℕ ↦
      Encodable.decode (α := RatCode) (Nat.unpair x.2).2 :=
    _root_.Computable.decode.comp
      ((Primrec.snd.comp Primrec.unpair).to_comp.comp _root_.Computable.snd)
  have ht_unp : _root_.Computable fun y : ((RatStarPoly ℕ × ℕ) × ℕ) × RatCode ↦
      (Nat.unpair y.1.2).1 :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp
      (_root_.Computable.snd.comp _root_.Computable.fst)
  have hbr_p : _root_.Computable
      fun y : ((RatStarPoly ℕ × ℕ) × ℕ) × RatCode ↦
        if checkNormPair c_up c_lo y.1.1 ((Nat.unpair y.1.2).1, y.2) then some y.2 else none := by
    refine (_root_.Computable.cond
      ((computable_checkNormPair c_up c_lo).comp
        (_root_.Computable.fst.comp _root_.Computable.fst)
        (_root_.Computable.pair ht_unp _root_.Computable.snd))
      (_root_.Computable.option_some.comp _root_.Computable.snd)
      (_root_.Computable.const none)).of_eq fun ⟨⟨pk, n⟩, q⟩ ↦ ?_
    cases checkNormPair c_up c_lo pk ((Nat.unpair n).1, q) <;> rfl
  exact (_root_.Computable.option_casesOn hdec (_root_.Computable.const none)
    (_root_.Computable.to₂ hbr_p)).of_eq fun ⟨pk, n⟩ ↦ by
      dsimp [searchNormOpt]
      cases Encodable.decode (α := RatCode) (Nat.unpair n).2 <;> rfl

/-- Combining recursively enumerable strict upper and strict lower rational norm bounds yields a
computable presentation (`main.tex:252, 483–484`). -/
theorem isComputablePresentation_of_rePred_upper_lower {C : Type u} [CStarAlgebra C]
    {P : Presentation C}
    (h_up : REPred (fun x : RatStarPoly ℕ × RatCode ↦ ‖x.1.eval P.gen‖ < (x.2.val : ℝ)))
    (h_lo : REPred (fun x : RatStarPoly ℕ × RatCode ↦ (x.2.val : ℝ) < ‖x.1.eval P.gen‖)) :
    IsComputablePresentation P := by
  obtain ⟨c_up, hc_up⟩ := rePred_iff_exists_code.mp h_up
  obtain ⟨c_lo, hc_lo⟩ := rePred_iff_exists_code.mp h_lo
  have hc_up' : ∀ pq : RatStarPoly ℕ × RatCode,
      ‖pq.1.eval P.gen‖ < (pq.2.val : ℝ) ↔ (c_up.eval (encPolyRat pq)).Dom := hc_up
  have hc_lo' : ∀ pq : RatStarPoly ℕ × RatCode,
      (pq.2.val : ℝ) < ‖pq.1.eval P.gen‖ ↔ (c_lo.eval (encPolyRat pq)).Dom := hc_lo
  have hex_valid : ∀ (p : RatStarPoly ℕ) (k : ℕ), ∃ tq : ℕ × RatCode,
      checkNormPair c_up c_lo (p, k) tq = true := by
    intro p k
    let δ_q : ℚ := (DyadicRat.twoPowNeg (k + 1)).toRat
    have hδ_real : (δ_q : ℝ) = ((2 : ℝ) ^ (k + 1))⁻¹ := by simp [δ_q]
    have hδ_pos : (0 : ℝ) < (δ_q : ℝ) := by rw [hδ_real]; positivity
    by_cases hsmall : ‖p.eval P.gen‖ < (δ_q : ℝ)
    · have hdom_up : (c_up.eval (encPolyRat (p, ⟨0 + δ_q⟩))).Dom :=
        (hc_up' (p, ⟨0 + δ_q⟩)).mp (by simpa using hsmall)
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom_up
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      have hq_hi0 : (⟨(⟨0⟩ : RatCode).val + (⟨δ_q⟩ : RatCode).val⟩ : RatCode) = ⟨0 + δ_q⟩ := rfl
      refine ⟨(t, ⟨0⟩), ?_⟩
      dsimp [checkNormPair]
      rw [hq_hi0, ht]
      simp
    · push Not at hsmall
      obtain ⟨_, ⟨q_val, rfl⟩, hq_dist⟩ := Metric.mem_closure_iff.mp
        (Rat.denseRange_cast (𝕜 := ℝ) ‖p.eval P.gen‖) ((δ_q : ℝ) / 2) (half_pos hδ_pos)
      rw [Real.dist_eq] at hq_dist
      have hq_bounds := abs_lt.mp hq_dist
      have hq_pos_r : (0 : ℝ) < (q_val : ℝ) := by linarith
      have hq_nonneg : (0 : ℚ) ≤ q_val := (show (0 : ℚ) < q_val by exact_mod_cast hq_pos_r).le
      have hup_lt : ‖p.eval P.gen‖ < ((q_val + δ_q : ℚ) : ℝ) := by push_cast; linarith
      have hlo_gt : ((q_val - δ_q : ℚ) : ℝ) < ‖p.eval P.gen‖ := by push_cast; linarith
      obtain ⟨v₁, hv₁⟩ := Part.dom_iff_mem.mp ((hc_up' (p, ⟨q_val + δ_q⟩)).mp hup_lt)
      obtain ⟨t₁, ht₁⟩ := Nat.Partrec.Code.evaln_complete.mp hv₁
      obtain ⟨v₂, hv₂⟩ := Part.dom_iff_mem.mp ((hc_lo' (p, ⟨q_val - δ_q⟩)).mp hlo_gt)
      obtain ⟨t₂, ht₂⟩ := Nat.Partrec.Code.evaln_complete.mp hv₂
      let t := max t₁ t₂
      have ht₁' := Nat.Partrec.Code.evaln_mono (le_max_left t₁ t₂) ht₁
      have ht₂' := Nat.Partrec.Code.evaln_mono (le_max_right t₁ t₂) ht₂
      have hq_hi1 :
          (⟨(⟨q_val⟩ : RatCode).val + (⟨δ_q⟩ : RatCode).val⟩ : RatCode) = ⟨q_val + δ_q⟩ := rfl
      have hq_lo1 :
          (⟨(⟨q_val⟩ : RatCode).val - (⟨δ_q⟩ : RatCode).val⟩ : RatCode) = ⟨q_val - δ_q⟩ := rfl
      refine ⟨(t, ⟨q_val⟩), ?_⟩
      dsimp [checkNormPair]
      rw [hq_hi1, hq_lo1, ht₁', ht₂']
      simp [hq_nonneg]
  have hsound : ∀ (p : RatStarPoly ℕ) (k : ℕ) (tq : ℕ × RatCode),
      checkNormPair c_up c_lo (p, k) tq = true →
        |‖p.eval P.gen‖ - (tq.2.val : ℝ)| < (2 : ℝ) ^ (-(k : ℤ)) := by
    intro p k ⟨t, q⟩ hchk
    dsimp [checkNormPair] at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists] at hchk
    rcases hchk with ⟨⟨_, ⟨v₁, hv₁⟩⟩, hlo_case⟩
    have hdom_up : (c_up.eval (encPolyRat
        (p, (⟨q.val + (DyadicRat.twoPowNeg (k + 1)).toRat⟩ : RatCode)))).Dom :=
      Part.dom_iff_mem.mpr ⟨v₁, Nat.Partrec.Code.evaln_sound hv₁⟩
    have hup_lt : ‖p.eval P.gen‖ < (q.val : ℝ) + ((2 : ℝ) ^ (k + 1))⁻¹ := by
      have := (hc_up' _).mpr hdom_up
      simpa [Rat.cast_add] using this
    have hlo_gt : (q.val : ℝ) - ((2 : ℝ) ^ (k + 1))⁻¹ < ‖p.eval P.gen‖ := by
      rcases hlo_case with hq0 | ⟨v₂, hv₂⟩
      · rw [hq0]
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
        have hnn : (0 : ℝ) ≤ ‖p.eval P.gen‖ := norm_nonneg _
        push_cast; linarith
      · have hdom_lo : (c_lo.eval (encPolyRat
            (p, (⟨q.val - (DyadicRat.twoPowNeg (k + 1)).toRat⟩ : RatCode)))).Dom :=
          Part.dom_iff_mem.mpr ⟨v₂, Nat.Partrec.Code.evaln_sound hv₂⟩
        have := (hc_lo' _).mpr hdom_lo
        simpa [Rat.cast_sub] using this
    have hhalf : ((2 : ℝ) ^ (k + 1))⁻¹ < (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, pow_succ, inv_lt_inv₀ (by positivity) (by positivity)]
      have hpk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdom_all : ∀ pk : RatStarPoly ℕ × ℕ,
      (Nat.rfindOpt (searchNormOpt c_up c_lo pk)).Dom := by
    rintro ⟨p, k⟩
    obtain ⟨tq, htq⟩ := hex_valid p k
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair tq.1 (Encodable.encode tq.2), tq.2, ?_⟩
    dsimp [searchNormOpt]
    rw [Nat.unpair_pair, Encodable.encodek]
    dsimp only
    rw [ite_eq_left htq]
    rfl
  let approx (p : RatStarPoly ℕ) (k : ℕ) : RatCode :=
    (Nat.rfindOpt (searchNormOpt c_up c_lo (p, k))).get (hdom_all (p, k))
  have hcomp_approx : _root_.Computable₂ approx :=
    (Partrec.rfindOpt (computable_searchNormOpt c_up c_lo)).of_eq_tot
      fun pk ↦ Part.get_mem (hdom_all pk)
  refine ⟨approx, hcomp_approx, fun p k ↦ ?_⟩
  have hmem : approx p k ∈ Nat.rfindOpt (searchNormOpt c_up c_lo (p, k)) :=
    Part.get_mem (hdom_all (p, k))
  obtain ⟨n₁, hn₁⟩ := Nat.rfindOpt_spec hmem
  dsimp [searchNormOpt] at hn₁
  rcases hdec₁ : Encodable.decode (α := RatCode) (Nat.unpair n₁).2 with _ | q
  · rw [hdec₁] at hn₁; simp at hn₁
  · rw [hdec₁] at hn₁
    dsimp only at hn₁
    by_cases hchk : checkNormPair c_up c_lo (p, k) ((Nat.unpair n₁).1, q) = true
    · rw [ite_eq_left hchk, Option.mem_def, Option.some.injEq] at hn₁
      rw [← hn₁]
      exact hsound p k ((Nat.unpair n₁).1, q) hchk
    · rw [ite_eq_right hchk] at hn₁; simp at hn₁

end UpperAndLowerNormEquivalence

section FiniteCEPresentationBridge

theorem list_lookup_map_of_nodup {β α : Type*} [DecidableEq β] {L : List β}
    (hnd : L.Nodup) (f : β → α) {k : β} (hk : k ∈ L) :
    (L.map fun i ↦ (i, f i)).lookup k = some (f k) := by
  induction L with
  | nil => cases hk
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
    rcases List.mem_cons.mp hk with rfl | htl
    · simp
    · have hne : (k == hd) = false := beq_false_of_ne fun h ↦ hnot (h ▸ htl)
      simp [List.lookup, hne, ih hnd_tl htl]

theorem list_lookup_finRange {n : ℕ} {α : Type*} (f : Fin n → α) (k : Fin n) :
    ((List.finRange n).map fun i ↦ (i, f i)).lookup k = some (f k) :=
  list_lookup_map_of_nodup (List.nodup_finRange n) f (List.mem_finRange k)

private theorem computable_finTable {k : ℕ} {α : Type*} [Primcodable α]
    (f : Fin k → α) (d₀ : α) :
    _root_.Computable (fun n : ℕ ↦ if h : n < k then f ⟨n, h⟩ else d₀) := by
  let table : List (ℕ × α) := (List.finRange k).map fun i ↦ (i.val, f i)
  have heq_idx : Primrec fun x : ℕ × ((ℕ × α) × α) ↦ decide (x.2.1.1 = x.1) :=
    ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst).decide)
  have hstep : _root_.Computable fun x : ℕ × ((ℕ × α) × α) ↦
      if x.2.1.1 = x.1 then x.2.1.2 else x.2.2 := by
    refine (_root_.Computable.cond heq_idx.to_comp
      (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))
      (_root_.Computable.snd.comp _root_.Computable.snd)).of_eq fun ⟨n, ⟨p, acc⟩⟩ ↦ ?_
    by_cases h : p.1 = n <;> simp [h]
  refine (computable_list_foldr (_root_.Computable.const table) (_root_.Computable.const d₀)
    (_root_.Computable.to₂ hstep)).of_eq fun n ↦ ?_
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  by_cases hn : n < k
  · simp only [hn, ↓reduceDIte]
    have hmem : (⟨n, hn⟩ : Fin k) ∈ List.finRange k := List.mem_finRange _
    dsimp [table]
    generalize List.finRange k = L at hnd hmem
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp
      · have hne : hd.val ≠ n := fun h ↦ by
          have hfin : hd = ⟨n, hn⟩ := Fin.ext h
          exact hnot (hfin ▸ htl)
        simp [hne, ih hnd_tl htl]
  · simp only [hn, ↓reduceDIte]
    have hnot_all : ∀ i ∈ List.finRange k, i.val ≠ n := fun i _ h ↦ hn (h ▸ i.isLt)
    dsimp [table]
    generalize List.finRange k = L at hnot_all
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp [hnot_all hd List.mem_cons_self,
        ih fun i hi ↦ hnot_all i (List.mem_cons_of_mem hd hi)]

namespace FiniteCEPresentation

/-- Standard `Presentation` of `P.Algebra` (`main.tex:255`). -/
noncomputable def toPresentation {l m : ℕ} (P : FiniteCEPresentation l m) :
    Presentation P.Algebra where
  gen := P.natGen
  denseRange_eval := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨Q, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
      (UniversalCStarAlgebra.denseRange_polyHom P.toFinitePresentation.relations
        P.toFinitePresentation.hasGeneratorBounds x)
      (ε / 2) (half_pos hε)
    rw [← UniversalCStarAlgebra.lift_ι_eq_polyHom] at hy
    obtain ⟨q, hq⟩ := RatStarPoly.exists_eval_near_starPolynomial_lift P.gen Q (half_pos hε)
    refine ⟨(q.mapVars Fin.val).eval P.natGen, ⟨q.mapVars Fin.val, rfl⟩, ?_⟩
    have heval : (q.mapVars Fin.val).eval P.natGen = q.eval P.gen := by
      rw [RatStarPoly.eval_mapVars]
      congr 1; funext k; exact P.natGen_val k
    rw [heval]
    rw [dist_eq_norm] at hy ⊢
    calc
      ‖x - q.eval P.gen‖
          = ‖(x - TauCeti.StarPolynomial.lift P.gen Q) +
              (TauCeti.StarPolynomial.lift P.gen Q - q.eval P.gen)‖ := by abel_nf
      _ ≤ ‖x - TauCeti.StarPolynomial.lift P.gen Q‖ +
            ‖TauCeti.StarPolynomial.lift P.gen Q - q.eval P.gen‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy hq
      _ = ε := add_halves ε

@[simp] theorem toPresentation_gen {l m : ℕ} (P : FiniteCEPresentation l m) :
    P.toPresentation.gen = P.natGen := by unfold toPresentation; rfl

/-- Canonical `CEPresentation` associated to a `FiniteCEPresentation` (`main.tex:255`). -/
def toCEPresentation {l m : ℕ} (P : FiniteCEPresentation l m) : CEPresentation where
  genBound n := if h : n < l then P.bounds ⟨n, h⟩ else ⟨0, 0⟩
  computable_genBound := computable_finTable P.bounds ⟨0, 0⟩
  relEnum t := if h : t < m then some ⟨(P.rels ⟨t, h⟩).mapVars Fin.val, ⟨0, 0⟩⟩ else none
  computable_relEnum := computable_finTable
    (fun i : Fin m ↦ (some ⟨(P.rels i).mapVars Fin.val, ⟨0, 0⟩⟩ : Option (RatCStarRelation ℕ))) none

/-- Canonical `⋆`-isomorphism between `P.Algebra` and `P.toCEPresentation.Algebra`. -/
noncomputable def equivCEAlgebra {l m : ℕ} (P : FiniteCEPresentation l m) :
    P.Algebra ≃⋆ₐ[ℂ] P.toCEPresentation.Algebra := by
  let E := P.toCEPresentation
  have hgb_lt : ∀ k : Fin l, E.genBound k.val = P.bounds k :=
    fun k ↦ by simp [E, toCEPresentation, k.isLt]
  have hgb_ge : ∀ {n : ℕ}, ¬ n < l → E.genBound n = ⟨0, 0⟩ :=
    fun h ↦ by simp [E, toCEPresentation, h]
  have hrel_i : ∀ i : Fin m,
      E.relEnum i.val = some ⟨(P.rels i).mapVars Fin.val, ⟨0, 0⟩⟩ :=
    fun i ↦ by simp [E, toCEPresentation, i.isLt]
  let toCE : P.Algebra →⋆ₐ[ℂ] E.Algebra :=
    P.lift (fun k : Fin l ↦ E.gen k.val)
      (fun k ↦ by simpa [hgb_lt k] using E.norm_gen_le k.val)
      (fun i ↦ by
        have hrep := UniversalCStarAlgebra.isRepresentation_ι E.relations E.hasGeneratorBounds
        have hrel_mem :
            (⟨(P.rels i).mapVars Fin.val, ⟨0, 0⟩⟩ : RatCStarRelation ℕ).toCStarRelation ∈
              E.relations :=
          Or.inr ⟨i.val, _, hrel_i i, rfl⟩
        have hle := hrep _ hrel_mem
        simp only [RatCStarRelation.toCStarRelation_poly, RatCStarRelation.toCStarRelation_bound,
          DyadicRat.mk_toReal, Nat.cast_zero, zero_div] at hle
        have h0 : ((P.rels i).mapVars Fin.val).eval E.gen = 0 := norm_le_zero_iff.mp hle
        rwa [RatStarPoly.eval_mapVars] at h0)
  let fromCE : E.Algebra →⋆ₐ[ℂ] P.Algebra :=
    UniversalCStarAlgebra.lift E.relations E.hasGeneratorBounds P.natGen <| by
      rintro r (⟨n, rfl⟩ | ⟨t, rr, hrr, rfl⟩)
      · simp only [TauCeti.StarPolynomial.lift_X]
        by_cases hn : n < l
        · rw [P.natGen_lt hn, hgb_lt ⟨n, hn⟩]
          exact P.norm_gen_le ⟨n, hn⟩
        · rw [P.natGen_not_lt hn, hgb_ge hn]
          simp
      · dsimp [E, toCEPresentation] at hrr
        by_cases ht : t < m
        · simp only [ht, ↓reduceDIte, Option.mem_def, Option.some.injEq] at hrr
          subst hrr
          simp only [RatCStarRelation.toCStarRelation_poly,
            RatCStarRelation.toCStarRelation_bound, DyadicRat.mk_toReal, Nat.cast_zero, zero_div]
          have heval :
              TauCeti.StarPolynomial.lift P.natGen
                  (((P.rels ⟨t, ht⟩).mapVars Fin.val).toStarPolynomial) =
                (P.rels ⟨t, ht⟩).eval P.gen := by
            rw [← RatStarPoly.eval_eq_lift_toStarPolynomial, RatStarPoly.eval_mapVars]
            congr 1; funext k; exact P.natGen_val k
          rw [heval, P.eval_rels_gen, norm_zero]
        · simp only [ht, ↓reduceDIte] at hrr
          cases hrr
  have hfrom : ∀ n : ℕ, fromCE (E.gen n) = P.natGen n :=
    fun n ↦ UniversalCStarAlgebra.lift_ι P.natGen _ n
  have hleft : fromCE.comp toCE = StarAlgHom.id ℂ P.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro k
    change fromCE (toCE (P.gen k)) = P.gen k
    rw [P.lift_gen, hfrom, P.natGen_val]
  have hright : toCE.comp fromCE = StarAlgHom.id ℂ E.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro n
    change toCE (fromCE (E.gen n)) = E.gen n
    rw [hfrom]
    by_cases hn : n < l
    · rw [P.natGen_lt hn, P.lift_gen]
    · rw [P.natGen_not_lt hn, map_zero]
      have h0 : ‖E.gen n‖ ≤ 0 := by simpa [hgb_ge hn] using E.norm_gen_le n
      exact (norm_le_zero_iff.mp h0).symm
  exact
    { toCE with
      invFun := fromCE
      left_inv := fun a ↦ DFunLike.congr_fun hleft a
      right_inv := fun b ↦ DFunLike.congr_fun hright b
      map_smul' := map_smul toCE }

@[simp] theorem equivCEAlgebra_gen {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) :
    P.equivCEAlgebra (P.gen k) = P.toCEPresentation.gen k.val := by
  unfold equivCEAlgebra; exact P.lift_gen _ _ _ k

@[simp] theorem equivCEAlgebra_symm_gen {l m : ℕ} (P : FiniteCEPresentation l m) (n : ℕ) :
    P.equivCEAlgebra.symm (P.toCEPresentation.gen n) = P.natGen n := by
  unfold equivCEAlgebra; exact UniversalCStarAlgebra.lift_ι P.natGen _ n

end FiniteCEPresentation

end FiniteCEPresentationBridge

end Papers.arxiv_2303_02301
