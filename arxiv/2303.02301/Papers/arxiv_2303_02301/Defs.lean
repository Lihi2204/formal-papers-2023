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

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Encodable
public import PaperLib.Analysis.CStarAlgebra.Cuntz
public import PaperLib.Analysis.CStarAlgebra.LocalUniversality
public import PaperLib.Analysis.CStarAlgebra.Perturbation
public import PaperLib.Analysis.CStarAlgebra.Ultraproduct
public import PaperLib.Analysis.CStarAlgebra.Universal

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Instances.Rat

/-!
# Core Definitions for Locally Universal C*-Algebras with Computable Presentations

This module formalizes the foundational definitions of Sections 1 and 2 of Fox, Goldbring, and
Hart, *Locally universal C\*-algebras with computable presentations* (`arXiv:2303.02301`) under
standard Lean axioms:

* Gaussian rationals `ℚ(i)` (`GaussianRat`), dyadic rationals (`DyadicRat`), and syntactic
  noncommutative rational `⋆`-polynomials (`RatStarPoly`) with effective algebraic operations and
  universal Lipschitz norm moduli.
* Presentations (`Presentation`), computable presentations (`IsComputablePresentation`), and
  computable `⋆`-homomorphisms (`IsComputableMap`) of unital C\*-algebras (`main.tex:252–253`).
* Computably enumerable (`CEPresentation`), finite (`FinitePresentation`), and finitely c.e.
  (`FiniteCEPresentation`) universal presentations (`main.tex:249–256`).
* Weakly stable finitely presented C\*-algebras (`IsWeaklyStable`, `main.tex:267`) and computably
  weakly stable presentations (`IsComputablyWeaklyStable`, `main.tex:297`).
* Nonprincipal ultrafilters (`IsNonprincipalUltrafilter`), locally universal unital C\*-algebras
  (`IsLocallyUniversal`), and the Kirchberg Embedding Conjecture (`KirchbergEmbeddingConjecture`)
  are imported from `PaperLib.Analysis.CStarAlgebra.LocalUniversality`.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section GaussianAndDyadicRationals

/-- Canonical `Primcodable` wrapper around `ℚ` for partial-recursive algorithms over `ℚ` and
`ℚ(i)`. -/
@[ext]
structure RatCode where
  /-- Underlying rational number. -/
  val : ℚ
  deriving DecidableEq

namespace RatCode

instance instInhabited : Inhabited RatCode := ⟨⟨0⟩⟩

/-- Canonical equivalence `ℤ ≃ ℕ ⊕ ℕ` splitting nonnegative and negative integers. -/
def intEquivSum : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl

/-- Absolute value on `ℕ ⊕ ℕ` corresponding to `Int.natAbs ∘ intEquivSum.symm`. -/
def sumNatAbs : ℕ ⊕ ℕ → ℕ
  | Sum.inl n => n
  | Sum.inr n => n + 1

private lemma natAbs_intEquivSum_symm (s : ℕ ⊕ ℕ) :
    (intEquivSum.symm s).natAbs = sumNatAbs s := by cases s <;> rfl

theorem primrec_sumNatAbs : Primrec sumNatAbs := by
  refine (Primrec.sumCasesOn Primrec.id Primrec.snd.to₂
    (Primrec.succ.comp Primrec.snd).to₂).of_eq ?_
  rintro (n | n) <;> rfl

/-- Primitive-recursive reduced-fraction check `0 < d ∧ gcd(|num|, d) = 1` on `(ℕ ⊕ ℕ) × ℕ`. -/
def isReducedBool (p : (ℕ ⊕ ℕ) × ℕ) : Bool :=
  decide (0 < p.2) &&
    (List.range (p.2 + 1)).all fun k ↦
      !(decide (2 ≤ k) && decide (sumNatAbs p.1 % k = 0) && decide (p.2 % k = 0))

theorem primrec_isReducedBool : Primrec isReducedBool := by
  unfold isReducedBool
  have hd_pos : Primrec fun p : (ℕ ⊕ ℕ) × ℕ ↦ decide (0 < p.2) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
  have hrange : Primrec fun p : (ℕ ⊕ ℕ) × ℕ ↦ List.range (p.2 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)
  have hpred : Primrec₂ fun (p : (ℕ ⊕ ℕ) × ℕ) (k : ℕ) ↦
      !(decide (2 ≤ k) && decide (sumNatAbs p.1 % k = 0) && decide (p.2 % k = 0)) := by
    have h1 : Primrec fun x : ((ℕ ⊕ ℕ) × ℕ) × ℕ ↦ decide (2 ≤ x.2) :=
      (Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).decide
    have h2 : Primrec fun x : ((ℕ ⊕ ℕ) × ℕ) × ℕ ↦ decide (sumNatAbs x.1.1 % x.2 = 0) :=
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (primrec_sumNatAbs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const 0)).decide
    have h3 : Primrec fun x : ((ℕ ⊕ ℕ) × ℕ) × ℕ ↦ decide (x.1.2 % x.2 = 0) :=
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).decide
    exact Primrec.to₂ (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3))
  exact Primrec.and.comp hd_pos (Primrec.list_all hrange hpred)

theorem isReducedBool_eq_true_iff (p : (ℕ ⊕ ℕ) × ℕ) :
    isReducedBool p = true ↔ 0 < p.2 ∧ (sumNatAbs p.1).Coprime p.2 := by
  simp only [isReducedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine and_congr_right fun hd ↦ ?_
  constructor
  · intro hall
    rw [Nat.Coprime]
    by_contra hne
    let g := (sumNatAbs p.1).gcd p.2
    have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hd.ne'
    have hg2 : 2 ≤ g := by omega
    have hgle : g < p.2 + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
    have hmod1 : sumNatAbs p.1 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
    have hmod2 : p.2 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
    have hfalse := hall g hgle
    simp [hg2, hmod1, hmod2] at hfalse
  · intro hcop k _
    by_cases hk2 : 2 ≤ k
    · by_cases hm1 : sumNatAbs p.1 % k = 0
      · by_cases hm2 : p.2 % k = 0
        · exfalso
          have hdvd : k ∣ (sumNatAbs p.1).gcd p.2 :=
            Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm1) (Nat.dvd_of_mod_eq_zero hm2)
          rw [hcop.gcd_eq_one] at hdvd
          have hk1 : k ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
          omega
        · simp [hm2]
      · simp [hm1]
    · simp [hk2]

/-- Equivalence between reduced `(ℕ ⊕ ℕ) × ℕ` pairs and `RatCode`. -/
def reducedSubtypeEquiv :
    {p : (ℕ ⊕ ℕ) × ℕ // isReducedBool p = true} ≃ RatCode where
  toFun x :=
    have hx := (isReducedBool_eq_true_iff x.1).mp x.2
    ⟨{ num := intEquivSum.symm x.1.1
       den := x.1.2
       den_nz := hx.1.ne'
       reduced := by rw [natAbs_intEquivSum_symm]; exact hx.2 }⟩
  invFun r :=
    ⟨(intEquivSum r.val.num, r.val.den),
      (isReducedBool_eq_true_iff _).mpr
        ⟨Nat.pos_of_ne_zero r.val.den_nz, by
          dsimp
          rw [← natAbs_intEquivSum_symm, Equiv.symm_apply_apply]
          exact r.val.reduced⟩⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨s, d⟩, hx⟩
    simp only [Equiv.apply_symm_apply]
  right_inv r := by
    ext
    apply Rat.ext <;> simp

instance instPrimcodable : Primcodable RatCode :=
  let hp : PrimrecPred (fun p : (ℕ ⊕ ℕ) × ℕ ↦ isReducedBool p = true) :=
    Primrec.eq.comp primrec_isReducedBool (Primrec.const true)
  let _ : Primcodable {p : (ℕ ⊕ ℕ) × ℕ // isReducedBool p = true} := Primcodable.subtype hp
  Primcodable.ofEquiv _ reducedSubtypeEquiv.symm

/-- Positive integer part `p` in `r.val = (p - m) / d`. -/
def posPart (r : RatCode) : ℕ :=
  match intEquivSum r.val.num with | Sum.inl n => n | Sum.inr _ => 0

/-- Negative integer part `m` in `r.val = (p - m) / d`. -/
def negPart (r : RatCode) : ℕ :=
  match intEquivSum r.val.num with | Sum.inl _ => 0 | Sum.inr n => n + 1

/-- Positive denominator `d` of `r.val`. -/
def den (r : RatCode) : ℕ := r.val.den

theorem den_pos (r : RatCode) : 0 < r.den := by unfold den; exact Nat.pos_of_ne_zero r.val.den_nz

@[simp] theorem posPart_zero : (⟨0⟩ : RatCode).posPart = 0 := by unfold posPart; rfl

@[simp] theorem negPart_zero : (⟨0⟩ : RatCode).negPart = 0 := by unfold negPart; rfl

theorem negPart_eq_zero_of_nonneg {r : RatCode} (hr : 0 ≤ r.val) : r.negPart = 0 := by
  rw [← Rat.num_div_den r.val, div_nonneg_iff] at hr
  have hden : (0 : ℚ) < r.val.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r.val.den_nz)
  have hnum : (0 : ℤ) ≤ r.val.num :=
    hr.elim (fun h ↦ by exact_mod_cast h.1) (fun h ↦ by linarith)
  dsimp [negPart, intEquivSum]
  cases h : r.val.num with
  | ofNat _ => rfl
  | negSucc _ => rw [h] at hnum; omega

theorem val_eq_div (r : RatCode) :
    r.val = ((r.posPart : ℚ) - (r.negPart : ℚ)) / (r.den : ℚ) := by
  rw [← Rat.num_div_den r.val]
  congr 1
  dsimp [posPart, negPart, intEquivSum]
  cases h : r.val.num with
  | ofNat n => simp
  | negSucc n =>
    push_cast
    ring

theorem primrec_parts : Primrec (fun r : RatCode ↦ (r.posPart, r.negPart, r.den)) := by
  let hp : PrimrecPred (fun p : (ℕ ⊕ ℕ) × ℕ ↦ isReducedBool p = true) :=
    Primrec.eq.comp primrec_isReducedBool (Primrec.const true)
  let _ : Primcodable {p : (ℕ ⊕ ℕ) × ℕ // isReducedBool p = true} := Primcodable.subtype hp
  have hraw : Primrec (fun r : RatCode ↦ (intEquivSum r.val.num, r.val.den)) := by
    have hsymm : Primrec reducedSubtypeEquiv.symm :=
      Primrec.of_equiv (e := reducedSubtypeEquiv.symm)
    exact (Primrec.subtype_val (hp := hp)).comp hsymm
  have hpos : Primrec posPart :=
    (Primrec.sumCasesOn (Primrec.fst.comp hraw) Primrec.snd.to₂
      (Primrec.const 0).to₂).of_eq fun r ↦ by
        dsimp [posPart]; cases intEquivSum r.val.num <;> rfl
  have hneg : Primrec negPart :=
    (Primrec.sumCasesOn (Primrec.fst.comp hraw) (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun r ↦ by
        dsimp [negPart]; cases intEquivSum r.val.num <;> rfl
  have hden : Primrec den := Primrec.snd.comp hraw
  exact Primrec.pair hpos (Primrec.pair hneg hden)

end RatCode

/-- The ring `ℚ(i)` of Gaussian rationals `re + im · i` (`main.tex:230, 252`). -/
@[ext]
structure GaussianRat where
  /-- Real rational part. -/
  re : ℚ
  /-- Imaginary rational part. -/
  im : ℚ
  deriving DecidableEq

namespace GaussianRat

instance instZero : Zero GaussianRat := ⟨⟨0, 0⟩⟩
instance instInhabited : Inhabited GaussianRat := ⟨0⟩
instance instOne : One GaussianRat := ⟨⟨1, 0⟩⟩
instance instAdd : Add GaussianRat := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩
instance instNeg : Neg GaussianRat := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩
instance instSub : Sub GaussianRat := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩
instance instMul : Mul GaussianRat :=
  ⟨fun z w ↦ ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance instStar : Star GaussianRat := ⟨fun z ↦ ⟨z.re, -z.im⟩⟩

@[simp] theorem zero_re : (0 : GaussianRat).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussianRat).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussianRat).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussianRat).im = 0 := rfl
@[simp] theorem add_re (z w : GaussianRat) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : GaussianRat) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : GaussianRat) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : GaussianRat) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : GaussianRat) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : GaussianRat) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : GaussianRat) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : GaussianRat) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem star_re (z : GaussianRat) : (star z).re = z.re := rfl
@[simp] theorem star_im (z : GaussianRat) : (star z).im = -z.im := rfl

instance instCommRing : CommRing GaussianRat where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance instStarRing : StarRing GaussianRat where
  star_involutive z := by ext <;> simp
  star_mul z w := by ext <;> simp <;> ring
  star_add z w := by ext <;> simp; ring

/-- Equivalence between `GaussianRat` and `RatCode × RatCode` for `Primcodable` encoding. -/
def equivRatCodeProd : GaussianRat ≃ RatCode × RatCode where
  toFun z := (⟨z.re⟩, ⟨z.im⟩)
  invFun p := ⟨p.1.val, p.2.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable : Primcodable GaussianRat :=
  Primcodable.ofEquiv (RatCode × RatCode) equivRatCodeProd

@[simp] theorem equivRatCodeProd_apply (z : GaussianRat) :
    equivRatCodeProd z = (⟨z.re⟩, ⟨z.im⟩) := by unfold equivRatCodeProd; rfl

@[simp] theorem equivRatCodeProd_symm_apply (p : RatCode × RatCode) :
    equivRatCodeProd.symm p = ⟨p.1.val, p.2.val⟩ := by unfold equivRatCodeProd; rfl

/-- Canonical ring embedding `ℚ(i) →+* ℂ`. -/
noncomputable def toComplex : GaussianRat →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' z w := by
    simp
    linear_combination ((z.im : ℂ) * (w.im : ℂ)) * Complex.I_sq.symm
  map_zero' := by simp
  map_add' z w := by simp; ring

@[simp] theorem toComplex_mk (r i : ℚ) : toComplex ⟨r, i⟩ = (r : ℂ) + (i : ℂ) * Complex.I := by
  unfold toComplex; rfl

theorem toComplex_eq (z : GaussianRat) : toComplex z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  unfold toComplex; rfl

@[simp] theorem toComplex_star (z : GaussianRat) : toComplex (star z) = star (toComplex z) := by
  rw [toComplex_eq, toComplex_eq]
  simp

@[simp] theorem toComplex_re (z : GaussianRat) : (toComplex z).re = (z.re : ℝ) := by
  rw [toComplex_eq]; simp

@[simp] theorem toComplex_im (z : GaussianRat) : (toComplex z).im = (z.im : ℝ) := by
  rw [toComplex_eq]; simp

/-- Upper rational bound `|re| + |im|` on the complex norm `‖toComplex z‖`. -/
def l1Bound (z : GaussianRat) : ℚ := |z.re| + |z.im|

theorem l1Bound_eq (z : GaussianRat) : z.l1Bound = |z.re| + |z.im| := by unfold l1Bound; rfl

/-- `l1Bound z` is nonnegative and bounds `‖toComplex z‖`. -/
theorem norm_toComplex_le_l1Bound (z : GaussianRat) :
    ‖toComplex z‖ ≤ (z.l1Bound : ℝ) := by
  rw [toComplex_eq, l1Bound_eq]
  push_cast
  calc
    ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
        ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(z.re : ℝ)| + |(z.im : ℝ)| := by
      rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ratCast,
        ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]

/-- `ℚ(i)` has dense image in `ℂ`. -/
theorem denseRange_toComplex : DenseRange toComplex := by
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q₁, hq₁⟩ := Metric.mem_closure_iff.mp
    (Rat.denseRange_cast (𝕜 := ℝ) w.re) (ε / 2) (half_pos hε)
  obtain ⟨r₁, rfl⟩ := hq₁.1
  obtain ⟨q₂, hq₂⟩ := Metric.mem_closure_iff.mp
    (Rat.denseRange_cast (𝕜 := ℝ) w.im) (ε / 2) (half_pos hε)
  obtain ⟨r₂, rfl⟩ := hq₂.1
  refine ⟨toComplex ⟨r₁, r₂⟩, ⟨⟨r₁, r₂⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdiff : w - toComplex ⟨r₁, r₂⟩ =
      ((w.re - (r₁ : ℝ) : ℝ) : ℂ) + ((w.im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hdiff]
  calc
    ‖((w.re - (r₁ : ℝ) : ℝ) : ℂ) + ((w.im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((w.re - (r₁ : ℝ) : ℝ) : ℂ)‖ + ‖((w.im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
    _ = dist w.re (r₁ : ℝ) + dist w.im (r₂ : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hq₁.2 hq₂.2
    _ = ε := add_halves ε

end GaussianRat

/-- Nonnegative dyadic rationals `num / 2 ^ exp` (`main.tex:255`). -/
@[ext]
structure DyadicRat where
  /-- Nonnegative integer numerator. -/
  num : ℕ
  /-- Binary exponent in the denominator `2 ^ exp`. -/
  exp : ℕ
  deriving DecidableEq

namespace DyadicRat

instance instInhabited : Inhabited DyadicRat := ⟨⟨0, 0⟩⟩

/-- Equivalence between `DyadicRat` and `ℕ × ℕ` for `Primcodable` encoding. -/
def equivProd : DyadicRat ≃ ℕ × ℕ where
  toFun d := (d.num, d.exp)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable : Primcodable DyadicRat :=
  Primcodable.ofEquiv (ℕ × ℕ) equivProd

@[simp] theorem equivProd_apply (d : DyadicRat) : equivProd d = (d.num, d.exp) := by
  unfold equivProd; rfl

@[simp] theorem equivProd_symm_apply (p : ℕ × ℕ) : equivProd.symm p = ⟨p.1, p.2⟩ := by
  unfold equivProd; rfl

/-- Value of a dyadic rational in `ℚ`. -/
def toRat (d : DyadicRat) : ℚ := (d.num : ℚ) / (2 : ℚ) ^ d.exp

/-- Value of a dyadic rational in `ℝ`. -/
noncomputable def toReal (d : DyadicRat) : ℝ := (d.num : ℝ) / (2 : ℝ) ^ d.exp

@[simp] theorem mk_toRat (n e : ℕ) : (⟨n, e⟩ : DyadicRat).toRat = (n : ℚ) / (2 : ℚ) ^ e := by
  unfold toRat; rfl

@[simp] theorem mk_toReal (n e : ℕ) : (⟨n, e⟩ : DyadicRat).toReal = (n : ℝ) / (2 : ℝ) ^ e := by
  unfold toReal; rfl

theorem toRat_eq (d : DyadicRat) : d.toRat = (d.num : ℚ) / (2 : ℚ) ^ d.exp := by unfold toRat; rfl

theorem toReal_eq (d : DyadicRat) : d.toReal = (d.num : ℝ) / (2 : ℝ) ^ d.exp := by
  unfold toReal; rfl

/-- Every `DyadicRat` is nonnegative in `ℚ`. -/
theorem toRat_nonneg (d : DyadicRat) : 0 ≤ d.toRat := by dsimp [toRat]; positivity

/-- Every `DyadicRat` is nonnegative. -/
theorem toReal_nonneg (d : DyadicRat) : 0 ≤ d.toReal := by dsimp [toReal]; positivity

theorem toReal_le_num (d : DyadicRat) : d.toReal ≤ (d.num : ℝ) := by
  dsimp [toReal]; exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))

/-- Compatibility between `toRat` and `toReal`. -/
@[simp] theorem coe_toRat (d : DyadicRat) : ((d.toRat : ℚ) : ℝ) = d.toReal := by
  dsimp [toRat, toReal]; push_cast; rfl

/-- The dyadic rational `2 ^ (-m)`. -/
def twoPowNeg (m : ℕ) : DyadicRat := ⟨1, m⟩

theorem twoPowNeg_eq (m : ℕ) : twoPowNeg m = ⟨1, m⟩ := by unfold twoPowNeg; rfl

@[simp] theorem twoPowNeg_toRat (m : ℕ) : (twoPowNeg m).toRat = 1 / (2 : ℚ) ^ m := by
  simp [twoPowNeg]

@[simp] theorem twoPowNeg_toReal (m : ℕ) : (twoPowNeg m).toReal = (2 : ℝ) ^ (-(m : ℤ)) := by
  dsimp [twoPowNeg, toReal]
  rw [zpow_neg, zpow_natCast]
  simp [div_eq_mul_inv]

end DyadicRat

end GaussianAndDyadicRationals

section RationalStarPolynomials

/-- A syntactic `⋆`-monomial over `ι`: each factor `(i, b)` represents `X_i` (`b = false`) or
`X_i*` (`b = true`). -/
abbrev RatStarMonom (ι : Type*) : Type _ :=
  List (ι × Bool)

/-- A syntactic noncommutative `ℚ(i)` `⋆`-polynomial over `ι` (`main.tex:252`). -/
abbrev RatStarPoly (ι : Type*) : Type _ :=
  List (GaussianRat × RatStarMonom ι)

namespace RatStarPoly

/-- Zero rational `⋆`-polynomial. -/
@[expose] def zero (ι : Type*) : RatStarPoly ι := []
/-- Multiplicative identity rational `⋆`-polynomial `1`. -/
def one (ι : Type*) : RatStarPoly ι := [(1, [])]
/-- Scalar constant rational `⋆`-polynomial `c · 1`. -/
def const {ι : Type*} (c : GaussianRat) : RatStarPoly ι := [(c, [])]
/-- Generator variable `X_i` as a `RatStarPoly`. -/
def var {ι : Type*} (i : ι) : RatStarPoly ι := [(1, [(i, false)])]
/-- Adjoint generator variable `X_i*` as a `RatStarPoly`. -/
def starVar {ι : Type*} (i : ι) : RatStarPoly ι := [(1, [(i, true)])]
/-- Formal addition of rational `⋆`-polynomials. -/
def add {ι : Type*} (p q : RatStarPoly ι) : RatStarPoly ι := p ++ q
/-- Scalar multiplication by `c : GaussianRat`. -/
def smul {ι : Type*} (c : GaussianRat) (p : RatStarPoly ι) : RatStarPoly ι :=
  p.map fun t ↦ (c * t.1, t.2)
/-- Formal negation of a rational `⋆`-polynomial. -/
def neg {ι : Type*} (p : RatStarPoly ι) : RatStarPoly ι := smul (-1) p
/-- Formal subtraction of rational `⋆`-polynomials. -/
def sub {ι : Type*} (p q : RatStarPoly ι) : RatStarPoly ι := add p (neg q)
/-- Formal involution `p*` of a rational `⋆`-polynomial. -/
def starPoly {ι : Type*} (p : RatStarPoly ι) : RatStarPoly ι :=
  p.map fun t ↦ (star t.1, t.2.reverse.map fun lit ↦ (lit.1, !lit.2))
/-- Formal multiplication of rational `⋆`-polynomials. -/
def mul {ι : Type*} (p q : RatStarPoly ι) : RatStarPoly ι :=
  p.flatMap fun t₁ ↦ q.map fun t₂ ↦ (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

/-- Evaluate a `RatStarMonom ι` into `TauCeti.StarPolynomial ℂ ι`. -/
noncomputable def monomToStarPolynomial {ι : Type*} :
    RatStarMonom ι → TauCeti.StarPolynomial ℂ ι
  | [] => 1
  | (i, false) :: tl => TauCeti.StarPolynomial.X i * monomToStarPolynomial tl
  | (i, true) :: tl => star (TauCeti.StarPolynomial.X i) * monomToStarPolynomial tl

/-- Map a syntactic `RatStarPoly ι` to `TauCeti.StarPolynomial ℂ ι`. -/
noncomputable def toStarPolynomial {ι : Type*} (p : RatStarPoly ι) :
    TauCeti.StarPolynomial ℂ ι :=
  (p.map fun t ↦ (GaussianRat.toComplex t.1) • monomToStarPolynomial t.2).sum

/-- Evaluate `p : RatStarPoly ι` at `x : ι → A` in any unital C*-algebra `A`. -/
@[expose] noncomputable def eval {ι : Type*} {A : Type*} [CStarAlgebra A] (x : ι → A)
    (p : RatStarPoly ι) : A :=
  TauCeti.StarPolynomial.lift x p.toStarPolynomial

theorem eval_eq_lift_toStarPolynomial {ι A : Type*} [CStarAlgebra A] (x : ι → A)
    (p : RatStarPoly ι) : eval x p = TauCeti.StarPolynomial.lift x p.toStarPolynomial := by rfl

@[simp] theorem monomToStarPolynomial_nil (ι : Type*) :
    monomToStarPolynomial ([] : RatStarMonom ι) = 1 := by unfold monomToStarPolynomial; rfl

@[simp] theorem monomToStarPolynomial_cons_false {ι : Type*} (i : ι) (tl : RatStarMonom ι) :
    monomToStarPolynomial ((i, false) :: tl) =
      TauCeti.StarPolynomial.X i * monomToStarPolynomial tl := by
  conv_lhs => unfold monomToStarPolynomial

@[simp] theorem monomToStarPolynomial_cons_true {ι : Type*} (i : ι) (tl : RatStarMonom ι) :
    monomToStarPolynomial ((i, true) :: tl) =
      star (TauCeti.StarPolynomial.X i) * monomToStarPolynomial tl := by
  conv_lhs => unfold monomToStarPolynomial

@[simp] theorem toStarPolynomial_nil (ι : Type*) :
    toStarPolynomial ([] : RatStarPoly ι) = 0 := by unfold toStarPolynomial; rfl

@[simp] theorem toStarPolynomial_cons {ι : Type*} (t : GaussianRat × RatStarMonom ι)
    (tl : RatStarPoly ι) :
    toStarPolynomial (t :: tl) =
      (GaussianRat.toComplex t.1) • monomToStarPolynomial t.2 + toStarPolynomial tl := by
  unfold toStarPolynomial; rfl

@[simp] theorem eval_nil {ι A : Type*} [CStarAlgebra A] (x : ι → A) :
    eval x ([] : RatStarPoly ι) = 0 := by simp [eval]

@[simp] theorem eval_cons {ι A : Type*} [CStarAlgebra A] (x : ι → A)
    (t : GaussianRat × RatStarMonom ι) (tl : RatStarPoly ι) :
    eval x (t :: tl) =
      (GaussianRat.toComplex t.1) • TauCeti.StarPolynomial.lift x (monomToStarPolynomial t.2) +
        eval x tl := by simp [eval, toStarPolynomial]

@[simp] theorem smul_nil {ι : Type*} (c : GaussianRat) : smul c ([] : RatStarPoly ι) = [] := by
  unfold smul; rfl

@[simp] theorem smul_cons {ι : Type*} (c : GaussianRat) (t : GaussianRat × RatStarMonom ι)
    (tl : RatStarPoly ι) : smul c (t :: tl) = (c * t.1, t.2) :: smul c tl := by unfold smul; rfl

@[simp] theorem starPoly_nil (ι : Type*) : starPoly ([] : RatStarPoly ι) = [] := by
  unfold starPoly; rfl

@[simp] theorem starPoly_cons {ι : Type*} (t : GaussianRat × RatStarMonom ι)
    (tl : RatStarPoly ι) :
    starPoly (t :: tl) = (star t.1, t.2.reverse.map fun lit ↦ (lit.1, !lit.2)) :: starPoly tl := by
  unfold starPoly; rfl

@[simp] theorem mul_nil_left {ι : Type*} (q : RatStarPoly ι) : mul [] q = [] := by unfold mul; rfl

@[simp] theorem mul_cons_left {ι : Type*} (t₁ : GaussianRat × RatStarMonom ι)
    (tl q : RatStarPoly ι) :
    mul (t₁ :: tl) q = (q.map fun t₂ ↦ (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) ++ mul tl q := by
  unfold mul; rfl

theorem mem_add_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {p q : RatStarPoly ι} :
    t ∈ add p q ↔ t ∈ p ∨ t ∈ q := by unfold add; exact List.mem_append

theorem mem_smul_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {c : GaussianRat}
    {p : RatStarPoly ι} : t ∈ smul c p ↔ ∃ s ∈ p, (c * s.1, s.2) = t := by
  unfold smul; exact List.mem_map

theorem mem_sub_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {p q : RatStarPoly ι} :
    t ∈ sub p q ↔ t ∈ p ∨ ∃ s ∈ q, ((-1 : GaussianRat) * s.1, s.2) = t := by
  simp [sub, neg, add, smul]

theorem mem_starPoly_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {p : RatStarPoly ι} :
    t ∈ starPoly p ↔ ∃ s ∈ p, (star s.1, s.2.reverse.map fun lit ↦ (lit.1, !lit.2)) = t := by
  unfold starPoly; exact List.mem_map

theorem mem_mul_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {p q : RatStarPoly ι} :
    t ∈ mul p q ↔ ∃ t₁ ∈ p, ∃ t₂ ∈ q, (t₁.1 * t₂.1, t₁.2 ++ t₂.2) = t := by simp [mul]

theorem add_eq {ι : Type*} (p q : RatStarPoly ι) : add p q = p ++ q := by unfold add; rfl

theorem neg_eq {ι : Type*} (p : RatStarPoly ι) : neg p = smul (-1) p := by unfold neg; rfl

theorem sub_eq {ι : Type*} (p q : RatStarPoly ι) : sub p q = add p (neg q) := by unfold sub; rfl

theorem mem_one_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} :
    t ∈ one ι ↔ t = (1, []) := by simp [one]

theorem primrec_const {ι : Type*} [Primcodable ι] : Primrec (const (ι := ι)) :=
  Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const ([] : RatStarMonom ι)))
    (Primrec.const [])

theorem primrec_var {ι : Type*} [Primcodable ι] : Primrec (var (ι := ι)) :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.const (1 : GaussianRat))
      (Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false)) (Primrec.const [])))
    (Primrec.const [])

theorem primrec_mul_starVar_var {ι : Type*} [Primcodable ι] :
    Primrec (fun i : ι ↦ mul (starVar i) (var i)) := by
  have hm : Primrec (fun i : ι ↦ ([(i, true), (i, false)] : RatStarMonom ι)) :=
    Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false))
        (Primrec.const []))
  exact (Primrec.list_cons.comp (Primrec.pair (Primrec.const (1 : GaussianRat)) hm)
    (Primrec.const [])).of_eq fun i ↦ by
      simp [mul, starVar, var]

theorem mem_var_iff {ι : Type*} {t : GaussianRat × RatStarMonom ι} {i : ι} :
    t ∈ var i ↔ t = (1, [(i, false)]) := by
  simp [var]

@[simp] theorem toStarPolynomial_zero (ι : Type*) : toStarPolynomial (zero ι) = 0 := by
  simp [zero]

@[simp] theorem toStarPolynomial_one (ι : Type*) : toStarPolynomial (one ι) = 1 := by
  simp [toStarPolynomial, one, monomToStarPolynomial]

@[simp] theorem toStarPolynomial_const {ι : Type*} (c : GaussianRat) :
    toStarPolynomial (const (ι := ι) c) = (GaussianRat.toComplex c) • 1 := by
  simp [toStarPolynomial, const, monomToStarPolynomial]

@[simp] theorem toStarPolynomial_var {ι : Type*} (i : ι) :
    toStarPolynomial (var i) = TauCeti.StarPolynomial.X i := by
  simp [toStarPolynomial, var, monomToStarPolynomial]

@[simp] theorem toStarPolynomial_starVar {ι : Type*} (i : ι) :
    toStarPolynomial (starVar i) = star (TauCeti.StarPolynomial.X i) := by
  simp [toStarPolynomial, starVar, monomToStarPolynomial]

@[simp] theorem toStarPolynomial_add {ι : Type*} (p q : RatStarPoly ι) :
    toStarPolynomial (add p q) = toStarPolynomial p + toStarPolynomial q := by
  simp [toStarPolynomial, add]

@[simp] theorem toStarPolynomial_smul {ι : Type*} (c : GaussianRat) (p : RatStarPoly ι) :
    toStarPolynomial (smul c p) = (GaussianRat.toComplex c) • toStarPolynomial p := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rw [smul_cons, toStarPolynomial_cons, toStarPolynomial_cons, ih, map_mul, smul_add, mul_smul]

@[simp] theorem toStarPolynomial_neg {ι : Type*} (p : RatStarPoly ι) :
    toStarPolynomial (neg p) = -toStarPolynomial p := by
  simp [neg]

@[simp] theorem toStarPolynomial_sub {ι : Type*} (p q : RatStarPoly ι) :
    toStarPolynomial (sub p q) = toStarPolynomial p - toStarPolynomial q := by
  simp [sub, sub_eq_add_neg]

theorem monomToStarPolynomial_append {ι : Type*} (m₁ m₂ : RatStarMonom ι) :
    monomToStarPolynomial (m₁ ++ m₂) =
      monomToStarPolynomial m₁ * monomToStarPolynomial m₂ := by
  induction m₁ with
  | nil => simp [monomToStarPolynomial]
  | cons lit tl ih =>
    rcases lit with ⟨i, (_ | _)⟩ <;> simp [monomToStarPolynomial, ih, mul_assoc]

theorem monomToStarPolynomial_reverse_not {ι : Type*} (m : RatStarMonom ι) :
    monomToStarPolynomial (m.reverse.map fun lit ↦ (lit.1, !lit.2)) =
      star (monomToStarPolynomial m) := by
  induction m with
  | nil => simp
  | cons lit tl ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      monomToStarPolynomial_append, ih]
    rcases lit with ⟨i, (_ | _)⟩ <;> simp

@[simp] theorem toStarPolynomial_starPoly {ι : Type*} (p : RatStarPoly ι) :
    toStarPolynomial (starPoly p) = star (toStarPolynomial p) := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rw [starPoly_cons, toStarPolynomial_cons, toStarPolynomial_cons, star_add, star_smul, ih,
      GaussianRat.toComplex_star, monomToStarPolynomial_reverse_not]

@[simp] theorem toStarPolynomial_mul {ι : Type*} (p q : RatStarPoly ι) :
    toStarPolynomial (mul p q) = toStarPolynomial p * toStarPolynomial q := by
  induction p with
  | nil => simp
  | cons t₁ tl ih =>
    rw [mul_cons_left, ← add_eq, toStarPolynomial_add, ih, toStarPolynomial_cons, add_mul]
    refine congrArg (· + _) ?_
    clear ih tl
    induction q with
    | nil => simp
    | cons t₂ qtl ihq =>
      rw [List.map_cons, toStarPolynomial_cons, toStarPolynomial_cons, ihq, mul_add, map_mul,
        monomToStarPolynomial_append, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, ← mul_smul, mul_comm (GaussianRat.toComplex t₂.1)]

@[simp] theorem eval_zero {ι A : Type*} [CStarAlgebra A] (x : ι → A) :
    eval x (zero ι) = 0 := by simp [eval]
@[simp] theorem eval_one {ι A : Type*} [CStarAlgebra A] (x : ι → A) :
    eval x (one ι) = 1 := by simp [eval]
@[simp] theorem eval_const {ι A : Type*} [CStarAlgebra A] (x : ι → A) (c : GaussianRat) :
    eval x (const c) = (GaussianRat.toComplex c) • 1 := by simp [eval]
@[simp] theorem eval_var {ι A : Type*} [CStarAlgebra A] (x : ι → A) (i : ι) :
    eval x (var i) = x i := by simp [eval]
@[simp] theorem eval_starVar {ι A : Type*} [CStarAlgebra A] (x : ι → A) (i : ι) :
    eval x (starVar i) = star (x i) := by simp [eval]
@[simp] theorem eval_add {ι A : Type*} [CStarAlgebra A] (x : ι → A) (p q : RatStarPoly ι) :
    eval x (add p q) = eval x p + eval x q := by simp [eval]
@[simp] theorem eval_smul {ι A : Type*} [CStarAlgebra A] (x : ι → A) (c : GaussianRat)
    (p : RatStarPoly ι) :
    eval x (smul c p) = (GaussianRat.toComplex c) • eval x p := by simp [eval]
@[simp] theorem eval_neg {ι A : Type*} [CStarAlgebra A] (x : ι → A) (p : RatStarPoly ι) :
    eval x (neg p) = -eval x p := by simp [eval]
@[simp] theorem eval_sub {ι A : Type*} [CStarAlgebra A] (x : ι → A) (p q : RatStarPoly ι) :
    eval x (sub p q) = eval x p - eval x q := by simp [eval]
@[simp] theorem eval_starPoly {ι A : Type*} [CStarAlgebra A] (x : ι → A) (p : RatStarPoly ι) :
    eval x (starPoly p) = star (eval x p) := by simp [eval, map_star]
@[simp] theorem eval_mul {ι A : Type*} [CStarAlgebra A] (x : ι → A) (p q : RatStarPoly ι) :
    eval x (mul p q) = eval x p * eval x q := by simp [eval]

/-- Unital `⋆`-homomorphisms commute with `RatStarPoly.eval`. -/
theorem map_eval {ι A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (x : ι → A) (p : RatStarPoly ι) :
    φ (eval x p) = eval (fun i ↦ φ (x i)) p := by
  dsimp [eval]
  have hcomp : φ.comp (TauCeti.StarPolynomial.lift x) =
      TauCeti.StarPolynomial.lift (fun i ↦ φ (x i)) :=
    TauCeti.StarPolynomial.hom_ext fun _ ↦ by simp
  exact DFunLike.congr_fun hcomp p.toStarPolynomial

/-- Reindex variables of a `RatStarPoly`. -/
def mapVars {ι κ : Type*} (f : ι → κ) (p : RatStarPoly ι) : RatStarPoly κ :=
  p.map fun t ↦ (t.1, t.2.map fun lit ↦ (f lit.1, lit.2))

@[simp] theorem mapVars_nil {ι κ : Type*} (f : ι → κ) : mapVars f [] = [] := by
  unfold mapVars; rfl

@[simp] theorem mapVars_cons {ι κ : Type*} (f : ι → κ) (t : GaussianRat × RatStarMonom ι)
    (tl : RatStarPoly ι) :
    mapVars f (t :: tl) = (t.1, t.2.map fun lit ↦ (f lit.1, lit.2)) :: mapVars f tl := by
  unfold mapVars; rfl

theorem mem_mapVars_iff {ι κ : Type*} {f : ι → κ} {t : GaussianRat × RatStarMonom κ}
    {p : RatStarPoly ι} :
    t ∈ mapVars f p ↔ ∃ s ∈ p, (s.1, s.2.map fun lit ↦ (f lit.1, lit.2)) = t := by
  unfold mapVars; exact List.mem_map

theorem eval_mapVars {ι κ A : Type*} [CStarAlgebra A] (f : ι → κ) (x : κ → A)
    (p : RatStarPoly ι) :
    eval x (mapVars f p) = eval (x ∘ f) p := by
  have hmon : ∀ m : RatStarMonom ι,
      TauCeti.StarPolynomial.lift x (monomToStarPolynomial (m.map fun lit ↦ (f lit.1, lit.2))) =
        TauCeti.StarPolynomial.lift (x ∘ f) (monomToStarPolynomial m) := by
    intro m
    induction m with
    | nil => simp [monomToStarPolynomial]
    | cons lit tl ih =>
      rcases lit with ⟨i, (_ | _)⟩ <;> simp [monomToStarPolynomial, ih]
  induction p with
  | nil => simp [eval, mapVars]
  | cons hd tl ih =>
    simp only [mapVars, List.map_cons, eval, toStarPolynomial, List.sum_cons, map_add,
      map_smul, hmon hd.2] at ih ⊢
    rw [ih]

/-- Substitute a `RatStarPoly κ` for each generator `i : ι`. -/
def subst {ι κ : Type*} (σ : ι → RatStarPoly κ) (p : RatStarPoly ι) : RatStarPoly κ :=
  p.foldr
    (fun t acc ↦
      add (smul t.1 (t.2.foldr
        (fun lit mAcc ↦ mul (if lit.2 then starPoly (σ lit.1) else σ lit.1) mAcc)
        (one κ))) acc)
    (zero κ)

theorem subst_eq_foldr {ι κ : Type*} (σ : ι → RatStarPoly κ) (p : RatStarPoly ι) :
    subst σ p = p.foldr (fun t acc ↦ add (smul t.1 (t.2.foldr
      (fun lit mAcc ↦ mul (if lit.2 then starPoly (σ lit.1) else σ lit.1) mAcc) (one κ))) acc)
      [] := by unfold subst; rfl

/-- Evaluation of `subst σ p` at `y` equals evaluation of `p` at `fun i ↦ eval y (σ i)`. -/
theorem eval_subst {ι κ A : Type*} [CStarAlgebra A] (σ : ι → RatStarPoly κ) (y : κ → A)
    (p : RatStarPoly ι) : eval y (subst σ p) = eval (fun i ↦ eval y (σ i)) p := by
  have hmon : ∀ m : RatStarMonom ι, eval y (m.foldr
      (fun lit mAcc ↦ mul (if lit.2 then starPoly (σ lit.1) else σ lit.1) mAcc) (one κ)) =
      TauCeti.StarPolynomial.lift (fun i ↦ eval y (σ i)) (monomToStarPolynomial m) := fun m ↦ by
    induction m with
    | nil => simp [monomToStarPolynomial]
    | cons lit tl ih => rcases lit with ⟨i, (_ | _)⟩ <;> simp [monomToStarPolynomial, ih]
  induction p with
  | nil => simp [subst, eval]
  | cons hd tl ih =>
    rw [subst, List.foldr_cons, ← subst, eval_add, eval_smul, hmon hd.2, ih, eval_cons]

/-- Relativize a `RatStarPoly ι` to a corner with unit `e` by multiplying every monomial on both
sides by `e` (`e * m * e`, sending `1 ↦ e * 1 * e = e` in the corner). -/
def relativizeToCorner {ι : Type*} (e : RatStarPoly ι) (p : RatStarPoly ι) : RatStarPoly ι :=
  p.foldr (fun t acc ↦ add (mul e (mul [(t.1, t.2)] e)) acc) (zero ι)

@[simp] theorem relativizeToCorner_nil {ι : Type*} (e : RatStarPoly ι) :
    relativizeToCorner e [] = [] := by unfold relativizeToCorner; rfl

@[simp] theorem relativizeToCorner_cons {ι : Type*} (e : RatStarPoly ι)
    (t : GaussianRat × RatStarMonom ι) (tl : RatStarPoly ι) :
    relativizeToCorner e (t :: tl) =
      add (mul e (mul [(t.1, t.2)] e)) (relativizeToCorner e tl) := by
  unfold relativizeToCorner; rfl

theorem relativizeToCorner_var_mapVars_sum {ι κ : Type*} (f : ι → κ) (e : κ) (p : RatStarPoly ι) :
    relativizeToCorner (var e) (p.mapVars f) =
      (relativizeToCorner (var (Sum.inr ())) (p.mapVars Sum.inl)).mapVars
        (Sum.elim f fun _ ↦ e) := by
  have hadd : ∀ (q₁ q₂ : RatStarPoly (ι ⊕ Unit)),
      mapVars (Sum.elim f fun _ ↦ e) (add q₁ q₂) =
        add (mapVars (Sum.elim f fun _ ↦ e) q₁) (mapVars (Sum.elim f fun _ ↦ e) q₂) :=
    fun _ _ ↦ by simp [mapVars, add]
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rw [mapVars_cons, mapVars_cons, relativizeToCorner_cons, relativizeToCorner_cons, hadd, ← ih]
    congr 1
    simp [mapVars, mul, var, List.map_map, Function.comp_def]

/-- If `x : ι → Corner q hq` in `Corner q hq ⊆ B` and `eval y e = q` where `y i = (x i).val`, then
evaluating `relativizeToCorner e p` in `B` gives `(eval x p).val`. -/
theorem eval_relativizeToCorner_eq_corner_val {ι B : Type*} [CStarAlgebra B]
    (q : B) (hq : IsStarProjection q) (x : ι → Corner q hq) (e : RatStarPoly ι)
    (he : eval (fun i ↦ (x i).val) e = q) (p : RatStarPoly ι) :
    eval (fun i ↦ (x i).val) (relativizeToCorner e p) = (eval x p).val := by
  let y : ι → B := fun i ↦ (x i).val
  have hmon : ∀ m : RatStarMonom ι,
      q * TauCeti.StarPolynomial.lift y (monomToStarPolynomial m) * q =
        (TauCeti.StarPolynomial.lift x (monomToStarPolynomial m)).val := by
    intro m
    induction m with
    | nil =>
      simp only [monomToStarPolynomial, map_one, Corner.val_one, mul_one]
      exact hq.isIdempotentElem.eq
    | cons lit tl ih =>
      rcases lit with ⟨i, (_ | _)⟩
      · simp only [monomToStarPolynomial, map_mul, TauCeti.StarPolynomial.lift_X, Corner.val_mul]
        calc
          q * (y i * TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl)) * q
              = (q * (x i).val) * TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q := by
                simp [y, mul_assoc]
          _ = ((x i).val * q) *
                TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q := by
            rw [Corner.mul_left (x i), Corner.mul_right (x i)]
          _ = (x i).val * (q * TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q) := by
            simp [mul_assoc]
          _ = (x i).val * (TauCeti.StarPolynomial.lift x (monomToStarPolynomial tl)).val := by
            rw [ih]
      · simp only [monomToStarPolynomial, map_mul, map_star, TauCeti.StarPolynomial.lift_X,
          Corner.val_mul, Corner.val_star]
        calc
          q * (star (y i) * TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl)) * q
              = (q * (star (x i)).val) *
                  TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q := by
                simp [y, mul_assoc]
          _ = ((star (x i)).val * q) *
                TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q := by
            rw [Corner.mul_left (star (x i)), Corner.mul_right (star (x i))]
          _ = (star (x i)).val *
                (q * TauCeti.StarPolynomial.lift y (monomToStarPolynomial tl) * q) := by
            simp [mul_assoc]
          _ = star (x i).val *
                (TauCeti.StarPolynomial.lift x (monomToStarPolynomial tl)).val := by
            rw [ih, Corner.val_star]
  induction p with
  | nil => simp [relativizeToCorner, eval]
  | cons hd tl ih =>
    have hhead : eval y [(hd.1, hd.2)] =
        (GaussianRat.toComplex hd.1) •
          TauCeti.StarPolynomial.lift y (monomToStarPolynomial hd.2) := by
      simp [eval, toStarPolynomial]
    have hcons : eval y (relativizeToCorner e (hd :: tl)) =
        eval y e * eval y [(hd.1, hd.2)] * eval y e + eval y (relativizeToCorner e tl) := by
      rw [relativizeToCorner_cons, eval_add, eval_mul, eval_mul, mul_assoc]
    rw [hcons, he, hhead, ih]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hmon hd.2]
    simp [eval, toStarPolynomial]

/-- Explicit rational Lipschitz constant of `p : RatStarPoly ι` on tuples bounded in norm by
`M ≥ 1`: if `‖u i‖ ≤ M` and `‖v i‖ ≤ M` for all `i`, then
`‖eval u p - eval v p‖ ≤ (lipschitzConst M p : ℝ) * sup_i ‖u i - v i‖`. -/
def lipschitzConst {ι : Type*} (M : ℕ) (p : RatStarPoly ι) : ℚ :=
  (p.map fun t ↦
    t.1.l1Bound * (t.2.length : ℚ) * ((M + 1 : ℕ) : ℚ) ^ t.2.length).sum

@[simp] theorem lipschitzConst_nil {ι : Type*} (M : ℕ) :
    lipschitzConst M ([] : RatStarPoly ι) = 0 := by unfold lipschitzConst; rfl

@[simp] theorem lipschitzConst_cons {ι : Type*} (M : ℕ) (t : GaussianRat × RatStarMonom ι)
    (tl : RatStarPoly ι) :
    lipschitzConst M (t :: tl) =
      t.1.l1Bound * (t.2.length : ℚ) * ((M + 1 : ℕ) : ℚ) ^ t.2.length + lipschitzConst M tl := by
  unfold lipschitzConst; rfl

theorem lipschitzConst_nonneg {ι : Type*} (M : ℕ) (p : RatStarPoly ι) :
    0 ≤ lipschitzConst M p := by
  unfold lipschitzConst
  induction p with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_nonneg ?_ ih
    have hl1 : 0 ≤ hd.1.l1Bound := by dsimp [GaussianRat.l1Bound]; positivity
    positivity

theorem norm_eval_sub_le_lipschitzConst {ι A : Type*} [CStarAlgebra A] (M : ℕ)
    (p : RatStarPoly ι) (u v : ι → A) (hu : ∀ i, ‖u i‖ ≤ (M + 1 : ℝ))
    (hv : ∀ i, ‖v i‖ ≤ (M + 1 : ℝ)) {δ : ℝ} (hδ0 : 0 ≤ δ) (huv : ∀ i, ‖u i - v i‖ ≤ δ) :
    ‖eval u p - eval v p‖ ≤ (lipschitzConst M p : ℝ) * δ := by
  have hM1 : (1 : ℝ) ≤ (M + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hmon : ∀ m : RatStarMonom ι,
      ‖TauCeti.StarPolynomial.lift u (monomToStarPolynomial m)‖ ≤ (M + 1 : ℝ) ^ m.length ∧
      ‖TauCeti.StarPolynomial.lift u (monomToStarPolynomial m) -
          TauCeti.StarPolynomial.lift v (monomToStarPolynomial m)‖ ≤
        (m.length : ℝ) * (M + 1 : ℝ) ^ m.length * δ := by
    intro m
    induction m with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp only [monomToStarPolynomial, map_one, List.length_nil, pow_zero]
        by_cases h0 : ‖(1 : A)‖ = 0
        · linarith
        · have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
            rw [← CStarRing.norm_star_mul_self (x := (1 : A))]; simp
          linarith [mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)]
      · simp
    | cons lit tl ih =>
      let a_u : A := if lit.2 then star (u lit.1) else u lit.1
      let a_v : A := if lit.2 then star (v lit.1) else v lit.1
      have hau_le : ‖a_u‖ ≤ (M + 1 : ℝ) := by
        dsimp [a_u]; split_ifs <;> simp [hu lit.1]
      have hav_le : ‖a_v‖ ≤ (M + 1 : ℝ) := by
        dsimp [a_v]; split_ifs <;> simp [hv lit.1]
      have hauv_le : ‖a_u - a_v‖ ≤ δ := by
        dsimp [a_u, a_v]
        split_ifs
        · rw [← star_sub, norm_star]; exact huv lit.1
        · exact huv lit.1
      have hval_u : TauCeti.StarPolynomial.lift u (monomToStarPolynomial (lit :: tl)) =
          a_u * TauCeti.StarPolynomial.lift u (monomToStarPolynomial tl) := by
        rcases lit with ⟨i, (_ | _)⟩ <;> simp [monomToStarPolynomial, a_u]
      have hval_v : TauCeti.StarPolynomial.lift v (monomToStarPolynomial (lit :: tl)) =
          a_v * TauCeti.StarPolynomial.lift v (monomToStarPolynomial tl) := by
        rcases lit with ⟨i, (_ | _)⟩ <;> simp [monomToStarPolynomial, a_v]
      have htl_u : ‖TauCeti.StarPolynomial.lift u (monomToStarPolynomial tl)‖ ≤
          (M + 1 : ℝ) ^ tl.length := ih.1
      -- Also bound `lift v (monomToStarPolynomial tl)`:
      have htl_v : ∀ m' : RatStarMonom ι,
          ‖TauCeti.StarPolynomial.lift v (monomToStarPolynomial m')‖ ≤
            (M + 1 : ℝ) ^ m'.length := by
        intro m'
        induction m' with
        | nil =>
          simp only [monomToStarPolynomial, map_one, List.length_nil, pow_zero]
          by_cases h0 : ‖(1 : A)‖ = 0
          · linarith
          · have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
              rw [← CStarRing.norm_star_mul_self (x := (1 : A))]; simp
            linarith [mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)]
        | cons l' t' iht =>
          have h1 : ‖TauCeti.StarPolynomial.lift v (monomToStarPolynomial (l' :: t'))‖ ≤
              (M + 1 : ℝ) * ‖TauCeti.StarPolynomial.lift v (monomToStarPolynomial t')‖ := by
            rcases l' with ⟨j, (_ | _)⟩
            · simpa [monomToStarPolynomial] using
                (norm_mul_le (v j) _).trans (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _))
            · simpa [monomToStarPolynomial] using
                (norm_mul_le (star (v j)) _).trans
                  (mul_le_mul_of_nonneg_right (by simpa using hv j) (norm_nonneg _))
          calc
            ‖TauCeti.StarPolynomial.lift v (monomToStarPolynomial (l' :: t'))‖
                ≤ (M + 1 : ℝ) * (M + 1 : ℝ) ^ t'.length :=
                  h1.trans (mul_le_mul_of_nonneg_left iht (by positivity))
            _ = (M + 1 : ℝ) ^ (l' :: t').length := by simp [pow_succ']
      refine ⟨?_, ?_⟩
      · rw [hval_u, List.length_cons, pow_succ']
        exact (norm_mul_le _ _).trans (mul_le_mul hau_le htl_u (norm_nonneg _) (by positivity))
      · rw [hval_u, hval_v, List.length_cons]
        let b_u := TauCeti.StarPolynomial.lift u (monomToStarPolynomial tl)
        let b_v := TauCeti.StarPolynomial.lift v (monomToStarPolynomial tl)
        have hsplit : a_u * b_u - a_v * b_v = (a_u - a_v) * b_v + a_u * (b_u - b_v) := by
          noncomm_ring
        rw [hsplit]
        have hpow_le : (M + 1 : ℝ) ^ tl.length ≤ (M + 1 : ℝ) ^ (tl.length + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) hM1
        calc
          ‖(a_u - a_v) * b_v + a_u * (b_u - b_v)‖
              ≤ ‖a_u - a_v‖ * ‖b_v‖ + ‖a_u‖ * ‖b_u - b_v‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ δ * (M + 1 : ℝ) ^ tl.length +
                (M + 1 : ℝ) * ((tl.length : ℝ) * (M + 1 : ℝ) ^ tl.length * δ) := by
            refine add_le_add (mul_le_mul hauv_le (htl_v tl) (norm_nonneg _) hδ0)
              (mul_le_mul hau_le ih.2 (norm_nonneg _) (by positivity))
          _ ≤ δ * (M + 1 : ℝ) ^ (tl.length + 1) +
                (tl.length : ℝ) * (M + 1 : ℝ) ^ (tl.length + 1) * δ := by
            have h1 : δ * (M + 1 : ℝ) ^ tl.length ≤ δ * (M + 1 : ℝ) ^ (tl.length + 1) :=
              mul_le_mul_of_nonneg_left hpow_le hδ0
            have h2 : (M + 1 : ℝ) * ((tl.length : ℝ) * (M + 1 : ℝ) ^ tl.length * δ) =
                (tl.length : ℝ) * (M + 1 : ℝ) ^ (tl.length + 1) * δ := by
              rw [pow_succ']; ring
            linarith
          _ = ((tl.length + 1 : ℕ) : ℝ) * (M + 1 : ℝ) ^ (tl.length + 1) * δ := by
            push_cast; ring
  induction p with
  | nil => simp [eval, lipschitzConst]
  | cons hd tl ih =>
    simp only [lipschitzConst, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_pow, add_mul]
    have hcons : ∀ w : ι → A, eval w (hd :: tl) =
        (GaussianRat.toComplex hd.1) •
          TauCeti.StarPolynomial.lift w (monomToStarPolynomial hd.2) + eval w tl := by
      intro w; simp [eval, toStarPolynomial]
    rw [hcons u, hcons v]
    have hsplit : ((GaussianRat.toComplex hd.1) •
          TauCeti.StarPolynomial.lift u (monomToStarPolynomial hd.2) + eval u tl) -
        ((GaussianRat.toComplex hd.1) •
          TauCeti.StarPolynomial.lift v (monomToStarPolynomial hd.2) + eval v tl) =
        (GaussianRat.toComplex hd.1) •
          (TauCeti.StarPolynomial.lift u (monomToStarPolynomial hd.2) -
            TauCeti.StarPolynomial.lift v (monomToStarPolynomial hd.2)) +
          (eval u tl - eval v tl) := by module
    rw [hsplit]
    calc
      ‖(GaussianRat.toComplex hd.1) •
            (TauCeti.StarPolynomial.lift u (monomToStarPolynomial hd.2) -
              TauCeti.StarPolynomial.lift v (monomToStarPolynomial hd.2)) +
          (eval u tl - eval v tl)‖
          ≤ ‖GaussianRat.toComplex hd.1‖ *
              ‖TauCeti.StarPolynomial.lift u (monomToStarPolynomial hd.2) -
                TauCeti.StarPolynomial.lift v (monomToStarPolynomial hd.2)‖ +
              ‖eval u tl - eval v tl‖ := by
            rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ (hd.1.l1Bound : ℝ) * ((hd.2.length : ℝ) * (M + 1 : ℝ) ^ hd.2.length * δ) +
            (lipschitzConst M tl : ℝ) * δ := by
        refine add_le_add (mul_le_mul (GaussianRat.norm_toComplex_le_l1Bound hd.1) (hmon hd.2).2
          (norm_nonneg _) ?_) ih
        have := GaussianRat.norm_toComplex_le_l1Bound hd.1
        linarith [norm_nonneg (GaussianRat.toComplex hd.1)]
      _ = (hd.1.l1Bound : ℝ) * (hd.2.length : ℝ) * ((M + 1 : ℕ) : ℝ) ^ hd.2.length * δ +
            (lipschitzConst M tl : ℝ) * δ := by push_cast; ring

/-- The `ℚ(i)` `⋆`-polynomials `RatStarPoly.toStarPolynomial` are dense in the image of
`TauCeti.StarPolynomial.lift x : TauCeti.StarPolynomial ℂ ι → A` in any unital C*-algebra `A`. -/
theorem exists_eval_near_starPolynomial_lift {ι A : Type*} [CStarAlgebra A] (x : ι → A)
    (P : TauCeti.StarPolynomial ℂ ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RatStarPoly ι, ‖TauCeti.StarPolynomial.lift x P - eval x q‖ < ε := by
  induction P using TauCeti.StarPolynomial.induction generalizing ε with
  | algebraMap c =>
    have hnorm1 : ‖(1 : A)‖ ≤ 1 := by
      by_cases h0 : ‖(1 : A)‖ = 0
      · linarith
      · have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
          rw [← CStarRing.norm_star_mul_self (x := (1 : A))]; simp
        linarith [mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)]
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
      (GaussianRat.denseRange_toComplex c) ε hε
    refine ⟨const z, ?_⟩
    rw [dist_eq_norm] at hz
    have hdiff :
        TauCeti.StarPolynomial.lift x ((algebraMap ℂ (TauCeti.StarPolynomial ℂ ι)) c) -
          eval x (const z) =
        (c - GaussianRat.toComplex z) • (1 : A) := by
      simp [Algebra.algebraMap_eq_smul_one, sub_smul]
    rw [hdiff, norm_smul]
    calc
      ‖c - GaussianRat.toComplex z‖ * ‖(1 : A)‖ ≤ ‖c - GaussianRat.toComplex z‖ * 1 :=
        mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
      _ < ε := by simpa using hz
  | X i =>
    exact ⟨var i, by simpa using hε⟩
  | star_X i =>
    exact ⟨starVar i, by simpa using hε⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁ (half_pos hε)
    obtain ⟨q₂, hq₂⟩ := ih₂ (half_pos hε)
    refine ⟨add q₁ q₂, ?_⟩
    rw [map_add, eval_add]
    have hsplit : (TauCeti.StarPolynomial.lift x P₁ + TauCeti.StarPolynomial.lift x P₂) -
        (eval x q₁ + eval x q₂) =
        (TauCeti.StarPolynomial.lift x P₁ - eval x q₁) +
          (TauCeti.StarPolynomial.lift x P₂ - eval x q₂) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hq₁ hq₂).trans_eq (add_halves ε))
  | mul P₁ P₂ ih₁ ih₂ =>
    let M₁ : ℝ := ‖TauCeti.StarPolynomial.lift x P₁‖ + 1
    let M₂ : ℝ := ‖TauCeti.StarPolynomial.lift x P₂‖ + 1
    have hM₁_pos : 0 < M₁ := by positivity
    have hM₂_pos : 0 < M₂ := by positivity
    obtain ⟨q₁, hq₁⟩ := ih₁ (show 0 < min 1 (ε / (2 * M₂)) by positivity)
    have hq₁_1 : ‖TauCeti.StarPolynomial.lift x P₁ - eval x q₁‖ < 1 :=
      hq₁.trans_le (min_le_left _ _)
    have hq₁_ε : ‖TauCeti.StarPolynomial.lift x P₁ - eval x q₁‖ < ε / (2 * M₂) :=
      hq₁.trans_le (min_le_right _ _)
    have hnorm_q₁ : ‖eval x q₁‖ ≤ M₁ := by
      calc
        ‖eval x q₁‖ = ‖TauCeti.StarPolynomial.lift x P₁ -
            (TauCeti.StarPolynomial.lift x P₁ - eval x q₁)‖ := by abel_nf
        _ ≤ ‖TauCeti.StarPolynomial.lift x P₁‖ +
              ‖TauCeti.StarPolynomial.lift x P₁ - eval x q₁‖ := norm_sub_le _ _
        _ ≤ ‖TauCeti.StarPolynomial.lift x P₁‖ + 1 := add_le_add le_rfl hq₁_1.le
    obtain ⟨q₂, hq₂⟩ := ih₂ (show 0 < ε / (2 * M₁) by positivity)
    refine ⟨mul q₁ q₂, ?_⟩
    rw [map_mul, eval_mul]
    have hsplit :
        TauCeti.StarPolynomial.lift x P₁ * TauCeti.StarPolynomial.lift x P₂ -
          eval x q₁ * eval x q₂ =
        (TauCeti.StarPolynomial.lift x P₁ - eval x q₁) * TauCeti.StarPolynomial.lift x P₂ +
          eval x q₁ * (TauCeti.StarPolynomial.lift x P₂ - eval x q₂) := by noncomm_ring
    rw [hsplit]
    have hterm1 :
        ‖(TauCeti.StarPolynomial.lift x P₁ - eval x q₁) *
            TauCeti.StarPolynomial.lift x P₂‖ < ε / 2 := by
      have hle2 : ‖TauCeti.StarPolynomial.lift x P₂‖ ≤ M₂ := by dsimp [M₂]; linarith
      calc
        ‖(TauCeti.StarPolynomial.lift x P₁ - eval x q₁) *
            TauCeti.StarPolynomial.lift x P₂‖
            ≤ ‖TauCeti.StarPolynomial.lift x P₁ - eval x q₁‖ * M₂ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hle2 (norm_nonneg _))
        _ < (ε / (2 * M₂)) * M₂ := mul_lt_mul_of_pos_right hq₁_ε hM₂_pos
        _ = ε / 2 := by field_simp
    have hterm2 :
        ‖eval x q₁ * (TauCeti.StarPolynomial.lift x P₂ - eval x q₂)‖ < ε / 2 := by
      calc
        ‖eval x q₁ * (TauCeti.StarPolynomial.lift x P₂ - eval x q₂)‖
            ≤ M₁ * ‖TauCeti.StarPolynomial.lift x P₂ - eval x q₂‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hnorm_q₁ (norm_nonneg _))
        _ < M₁ * (ε / (2 * M₁)) := mul_lt_mul_of_pos_left hq₂ hM₁_pos
        _ = ε / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

end RatStarPoly

end RationalStarPolynomials

section PresentationsAndWeakStability

universe u v

/-- A presentation `C† = (C, (a_n)_{n ∈ ℕ})` of a unital C*-algebra `C` (`main.tex:252`): a sequence
of special points whose rational `⋆`-polynomials are dense in `C`. -/
structure Presentation (C : Type u) [CStarAlgebra C] where
  /-- Sequence `(a_n)_{n ∈ ℕ}` of special points. -/
  gen : ℕ → C
  /-- Rational `⋆`-polynomials in the special points are dense in `C` (equivalently, `(a_n)`
  generates `C` as a unital C*-algebra). -/
  denseRange_eval : DenseRange (RatStarPoly.eval gen)

namespace Presentation

/-- Every unital C*-algebra admitting a presentation is separable (`main.tex:238, 252`). -/
theorem separableSpace {C : Type u} [CStarAlgebra C] (P : Presentation C) :
    TopologicalSpace.SeparableSpace C :=
  ⟨⟨Set.range (RatStarPoly.eval P.gen), Set.countable_range _, P.denseRange_eval⟩⟩

end Presentation

/-- A presentation `C†` of `C` is computable (`main.tex:252`) if there is a computable algorithm
that, given a rational `⋆`-polynomial `p` and `k ∈ ℕ`, outputs a rational `q` (`RatCode`) with
`|‖p(a)‖ - q| < 2 ^ (-k)`. -/
@[expose] def IsComputablePresentation {C : Type u} [CStarAlgebra C] (P : Presentation C) : Prop :=
  ∃ approx : RatStarPoly ℕ → ℕ → RatCode, _root_.Computable₂ approx ∧
    ∀ (p : RatStarPoly ℕ) (k : ℕ),
      |‖p.eval P.gen‖ - ((approx p k).val : ℝ)| < (2 : ℝ) ^ (-(k : ℤ))

/-- A unital `⋆`-homomorphism `φ : A →⋆ₐ[ℂ] C` is a computable map from `A†` to `C†`
(`main.tex:253`) if there is a computable algorithm approximating `φ(p(a))` within `< 2 ^ (-k)` by
rational points of `C†`. -/
@[expose] def IsComputableMap {A : Type u} {C : Type v} [CStarAlgebra A] [CStarAlgebra C]
    (PA : Presentation A) (PC : Presentation C) (φ : A →⋆ₐ[ℂ] C) : Prop :=
  ∃ approx : RatStarPoly ℕ → ℕ → RatStarPoly ℕ, _root_.Computable₂ approx ∧
    ∀ (p : RatStarPoly ℕ) (k : ℕ),
      ‖φ (p.eval PA.gen) - (approx p k).eval PC.gen‖ < (2 : ℝ) ^ (-(k : ℤ))

/-- A unital `⋆`-isomorphism `ψ : A ≃⋆ₐ[ℂ] C` is computable from `A†` to `C†` (`main.tex:305`) if
its underlying `⋆`-homomorphism is a computable map from `A†` to `C†`. -/
@[expose] def IsComputableIso {A : Type u} {C : Type v} [CStarAlgebra A] [CStarAlgebra C]
    (PA : Presentation A) (PC : Presentation C) (ψ : A ≃⋆ₐ[ℂ] C) : Prop :=
  IsComputableMap PA PC ψ.toStarAlgHom

/-- The identity `⋆`-homomorphism on any presentation `P` is a computable map. -/
theorem isComputableMap_id {A : Type u} [CStarAlgebra A] (P : Presentation A) :
    IsComputableMap P P (StarAlgHom.id ℂ A) :=
  ⟨fun p _ ↦ p, _root_.Computable.fst.to₂, fun p k ↦ by
    simp only [StarAlgHom.coe_id, id_eq, sub_self, norm_zero]
    positivity⟩

/-- The identity `⋆`-isomorphism on any presentation `P` is a computable isomorphism. -/
theorem isComputableIso_refl {A : Type u} [CStarAlgebra A] (P : Presentation A) :
    IsComputableIso P P (StarAlgEquiv.refl ℂ A) :=
  isComputableMap_id P

/-- A syntactic rational C*-relation `‖p(x)‖ ≤ a` (`p : RatStarPoly ι`, `a : DyadicRat`,
`main.tex:255`). -/
@[ext]
structure RatCStarRelation (ι : Type*) where
  /-- Rational `⋆`-polynomial `p`. -/
  poly : RatStarPoly ι
  /-- Nonnegative dyadic rational upper bound `a`. -/
  bound : DyadicRat
  deriving DecidableEq

namespace RatCStarRelation

/-- Equivalence for `Primcodable` encoding of `RatCStarRelation ι`. -/
def equivProd (ι : Type*) : RatCStarRelation ι ≃ RatStarPoly ι × DyadicRat where
  toFun r := (r.poly, r.bound)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable {ι : Type*} [Primcodable ι] : Primcodable (RatCStarRelation ι) :=
  Primcodable.ofEquiv _ (equivProd ι)

@[simp] theorem equivProd_apply {ι : Type*} (r : RatCStarRelation ι) :
    equivProd ι r = (r.poly, r.bound) := by unfold equivProd; rfl

@[simp] theorem equivProd_symm_apply {ι : Type*} (p : RatStarPoly ι × DyadicRat) :
    (equivProd ι).symm p = ⟨p.1, p.2⟩ := by unfold equivProd; rfl

/-- Semantic `PaperLib.CStarAlgebra.CStarRelation` associated to a `RatCStarRelation`. -/
@[expose] noncomputable def toCStarRelation {ι : Type*} (r : RatCStarRelation ι) :
    CStarRelation ι :=
  ⟨r.poly.toStarPolynomial, r.bound.toReal, r.bound.toReal_nonneg⟩

@[simp] theorem toCStarRelation_poly {ι : Type*} (r : RatCStarRelation ι) :
    r.toCStarRelation.poly = r.poly.toStarPolynomial := rfl
@[simp] theorem toCStarRelation_bound {ι : Type*} (r : RatCStarRelation ι) :
    r.toCStarRelation.bound = r.bound.toReal := rfl

end RatCStarRelation

/-- A computably enumerable (c.e.) presentation of a unital C*-algebra (`main.tex:255`): a
computably enumerable sequence of rational relations `‖p_m(x)‖ ≤ a_m` on `ℕ` together with explicit
computable dyadic generator bounds `‖x_n‖ ≤ M_n`. -/
structure CEPresentation where
  /-- Computable generator norm bounds `‖x_n‖ ≤ genBound n`. -/
  genBound : ℕ → DyadicRat
  /-- Computability of `genBound`. -/
  computable_genBound : _root_.Computable genBound
  /-- Computable enumeration of rational relations (`none` for padding steps). -/
  relEnum : ℕ → Option (RatCStarRelation ℕ)
  /-- Computability of `relEnum`. -/
  computable_relEnum : _root_.Computable relEnum

namespace CEPresentation

/-- The semantic set of `CStarRelation ℕ` of a `CEPresentation`. -/
@[expose] noncomputable def relations (E : CEPresentation) : Set (CStarRelation ℕ) :=
  {r | (∃ n : ℕ, r = ⟨TauCeti.StarPolynomial.X n, (E.genBound n).toReal,
          (E.genBound n).toReal_nonneg⟩) ∨
       (∃ m : ℕ, ∃ rr ∈ E.relEnum m, r = rr.toCStarRelation)}

theorem hasGeneratorBounds (E : CEPresentation) : HasGeneratorBounds E.relations :=
  fun n ↦ ⟨_, Or.inl ⟨n, rfl⟩, rfl⟩

/-- The universal unital C*-algebra `C*⟨x_0, x_1, ... | ℛ⟩` of a `CEPresentation`. -/
abbrev Algebra (E : CEPresentation) : Type :=
  UniversalCStarAlgebra E.relations E.hasGeneratorBounds

/-- The `n`-th distinguished generator of `E.Algebra`. -/
@[expose] noncomputable def gen (E : CEPresentation) (n : ℕ) : E.Algebra :=
  UniversalCStarAlgebra.ι E.relations E.hasGeneratorBounds n

/-- Standard `Presentation` of `E.Algebra` (`main.tex:255`). -/
noncomputable def toPresentation (E : CEPresentation) : Presentation E.Algebra where
  gen := E.gen
  denseRange_eval := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨P, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
      (UniversalCStarAlgebra.denseRange_polyHom E.relations E.hasGeneratorBounds x)
      (ε / 2) (half_pos hε)
    rw [← UniversalCStarAlgebra.lift_ι_eq_polyHom] at hy
    obtain ⟨q, hq⟩ := RatStarPoly.exists_eval_near_starPolynomial_lift E.gen P (half_pos hε)
    refine ⟨q.eval E.gen, ⟨q, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc
      ‖x - q.eval E.gen‖
          = ‖(x - TauCeti.StarPolynomial.lift E.gen P) +
              (TauCeti.StarPolynomial.lift E.gen P - q.eval E.gen)‖ := by abel_nf
      _ ≤ ‖x - TauCeti.StarPolynomial.lift E.gen P‖ +
            ‖TauCeti.StarPolynomial.lift E.gen P - q.eval E.gen‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hy hq
      _ = ε := add_halves ε

@[simp] theorem toPresentation_gen (E : CEPresentation) : E.toPresentation.gen = E.gen := by
  unfold toPresentation; rfl

theorem norm_gen_le (E : CEPresentation) (n : ℕ) :
    ‖E.gen n‖ ≤ (E.genBound n).toReal := by
  have hrep := UniversalCStarAlgebra.isRepresentation_ι E.relations E.hasGeneratorBounds
  have h := hrep ⟨TauCeti.StarPolynomial.X n, (E.genBound n).toReal,
    (E.genBound n).toReal_nonneg⟩ (Or.inl ⟨n, rfl⟩)
  rwa [TauCeti.StarPolynomial.lift_X] at h

end CEPresentation

/-- A finite presentation `A = C*⟨x_1, ..., x_l | p_i(x) = 0, ‖x_k‖ ≤ C_k⟩`
(`main.tex:249, 267`). -/
structure FinitePresentation (l m : ℕ) where
  /-- Exact `⋆`-polynomial relations `p_i(x) = 0` (`i : Fin m`). -/
  rels : Fin m → TauCeti.StarPolynomial ℂ (Fin l)
  /-- Generator norm bounds `‖x_k‖ ≤ C_k` (`k : Fin l`). -/
  bounds : Fin l → ℝ
  /-- Nonnegativity of generator norm bounds. -/
  bounds_nonneg : ∀ k : Fin l, 0 ≤ bounds k

namespace FinitePresentation

/-- Semantic set of `CStarRelation (Fin l)` for a `FinitePresentation`. -/
@[expose] def relations {l m : ℕ} (P : FinitePresentation l m) : Set (CStarRelation (Fin l)) :=
  {r | (∃ k : Fin l, r = ⟨TauCeti.StarPolynomial.X k, P.bounds k, P.bounds_nonneg k⟩) ∨
       (∃ i : Fin m, r = ⟨P.rels i, 0, le_rfl⟩)}

theorem hasGeneratorBounds {l m : ℕ} (P : FinitePresentation l m) :
    HasGeneratorBounds P.relations :=
  fun k ↦ ⟨_, Or.inl ⟨k, rfl⟩, rfl⟩

/-- Universal unital C*-algebra `C*⟨x_1, ..., x_l | p_i(x) = 0, ‖x_k‖ ≤ C_k⟩`. -/
abbrev Algebra {l m : ℕ} (P : FinitePresentation l m) : Type :=
  UniversalCStarAlgebra P.relations P.hasGeneratorBounds

/-- The `k`-th distinguished generator `x_k` of `P.Algebra`. -/
@[expose] noncomputable def gen {l m : ℕ} (P : FinitePresentation l m) (k : Fin l) : P.Algebra :=
  UniversalCStarAlgebra.ι P.relations P.hasGeneratorBounds k

/-- Universal lift out of `P.Algebra` for any exact representation `z : Fin l → B`. -/
noncomputable def lift {l m : ℕ} (P : FinitePresentation l m) {B : Type v} [CStarAlgebra B]
    (z : Fin l → B) (hbounds : ∀ k : Fin l, ‖z k‖ ≤ P.bounds k)
    (hrels : ∀ i : Fin m, TauCeti.StarPolynomial.lift z (P.rels i) = 0) :
    P.Algebra →⋆ₐ[ℂ] B :=
  UniversalCStarAlgebra.lift P.relations P.hasGeneratorBounds z <| by
    rintro r (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · simpa using hbounds k
    · simp [hrels i]

@[simp]
theorem lift_gen {l m : ℕ} (P : FinitePresentation l m) {B : Type v} [CStarAlgebra B]
    (z : Fin l → B) (hbounds : ∀ k : Fin l, ‖z k‖ ≤ P.bounds k)
    (hrels : ∀ i : Fin m, TauCeti.StarPolynomial.lift z (P.rels i) = 0) (k : Fin l) :
    P.lift z hbounds hrels (P.gen k) = z k := by
  unfold lift gen
  exact UniversalCStarAlgebra.lift_ι z _ k

theorem norm_gen_le {l m : ℕ} (P : FinitePresentation l m) (k : Fin l) :
    ‖P.gen k‖ ≤ P.bounds k := by
  have hrep := UniversalCStarAlgebra.isRepresentation_ι P.relations P.hasGeneratorBounds
  have h := hrep ⟨TauCeti.StarPolynomial.X k, P.bounds k, P.bounds_nonneg k⟩
    (Or.inl ⟨k, rfl⟩)
  rwa [TauCeti.StarPolynomial.lift_X] at h

theorem lift_rels_gen {l m : ℕ} (P : FinitePresentation l m) (i : Fin m) :
    TauCeti.StarPolynomial.lift P.gen (P.rels i) = 0 := by
  have hrep := UniversalCStarAlgebra.isRepresentation_ι P.relations P.hasGeneratorBounds
  exact norm_le_zero_iff.mp (hrep ⟨P.rels i, 0, le_rfl⟩ (Or.inr ⟨i, rfl⟩))

end FinitePresentation

/-- Definition (`main.tex:267–269`): A finitely presented C*-algebra
`A = C*⟨x_1, ..., x_l | p_i(x) = 0, ‖x_k‖ ≤ C_k⟩` is **weakly stable** if for every `ε > 0` there
is `δ > 0` such that every `δ`-representation `z` in any unital C*-algebra `B` lies within `≤ ε`
of an exact `⋆`-homomorphism `φ : A →⋆ₐ[ℂ] B`. -/
@[expose] def IsWeaklyStable {l m : ℕ} (P : FinitePresentation l m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {B : Type} [CStarAlgebra B] (z : Fin l → B),
      (∀ i : Fin m, ‖TauCeti.StarPolynomial.lift z (P.rels i)‖ ≤ δ) →
      (∀ k : Fin l, ‖z k‖ ≤ P.bounds k + δ) →
      ∃ φ : P.Algebra →⋆ₐ[ℂ] B, ∀ k : Fin l, ‖φ (P.gen k) - z k‖ ≤ ε

/-- A finitely c.e. presentation `A† = C*⟨x_1, ..., x_l | p_i(x) = 0, ‖x_k‖ ≤ C_k⟩`
(`main.tex:255, 297`) with rational `⋆`-polynomials `p_i` and dyadic rational bounds `C_k`. -/
structure FiniteCEPresentation (l m : ℕ) where
  /-- Rational `⋆`-polynomial relations `p_i(x) = 0` (`i : Fin m`). -/
  rels : Fin m → RatStarPoly (Fin l)
  /-- Dyadic rational generator bounds `‖x_k‖ ≤ C_k` (`k : Fin l`). -/
  bounds : Fin l → DyadicRat

namespace FiniteCEPresentation

/-- Underlying `FinitePresentation l m` of a `FiniteCEPresentation l m`. -/
@[expose] noncomputable def toFinitePresentation {l m : ℕ} (P : FiniteCEPresentation l m) :
    FinitePresentation l m where
  rels i := (P.rels i).toStarPolynomial
  bounds k := (P.bounds k).toReal
  bounds_nonneg k := (P.bounds k).toReal_nonneg

/-- Universal unital C*-algebra `P.Algebra` of a `FiniteCEPresentation`. -/
abbrev Algebra {l m : ℕ} (P : FiniteCEPresentation l m) : Type :=
  P.toFinitePresentation.Algebra

/-- The `k`-th distinguished generator `x_k` of `P.Algebra`. -/
@[expose] noncomputable def gen {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) : P.Algebra :=
  P.toFinitePresentation.gen k

/-- Sequence of special points `ℕ → P.Algebra` (mapping `k < l` to `P.gen ⟨k, hk⟩` and `k ≥ l` to
`0`). -/
noncomputable def natGen {l m : ℕ} (P : FiniteCEPresentation l m) (n : ℕ) : P.Algebra :=
  if h : n < l then P.gen ⟨n, h⟩ else 0

@[simp] theorem toFinitePresentation_rels {l m : ℕ} (P : FiniteCEPresentation l m) (i : Fin m) :
    P.toFinitePresentation.rels i = (P.rels i).toStarPolynomial := by rfl
@[simp] theorem toFinitePresentation_bounds {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) :
    P.toFinitePresentation.bounds k = (P.bounds k).toReal := by rfl
@[simp] theorem toFinitePresentation_gen {l m : ℕ} (P : FiniteCEPresentation l m) :
    P.toFinitePresentation.gen = P.gen := by rfl
@[simp] theorem natGen_lt {l m : ℕ} (P : FiniteCEPresentation l m) {n : ℕ} (h : n < l) :
    P.natGen n = P.gen ⟨n, h⟩ := by unfold natGen; simp [h]
@[simp] theorem natGen_not_lt {l m : ℕ} (P : FiniteCEPresentation l m) {n : ℕ} (h : ¬ n < l) :
    P.natGen n = 0 := by unfold natGen; simp [h]
theorem natGen_val {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) :
    P.natGen k.val = P.gen k := by unfold natGen; simp [k.isLt]
theorem norm_gen_le {l m : ℕ} (P : FiniteCEPresentation l m) (k : Fin l) :
    ‖P.gen k‖ ≤ (P.bounds k).toReal := P.toFinitePresentation.norm_gen_le k
theorem eval_rels_gen {l m : ℕ} (P : FiniteCEPresentation l m) (i : Fin m) :
    (P.rels i).eval P.gen = 0 := P.toFinitePresentation.lift_rels_gen i

/-- Universal lift out of `P.Algebra` for any exact representation `z : Fin l → B`. -/
noncomputable def lift {l m : ℕ} (P : FiniteCEPresentation l m) {B : Type v} [CStarAlgebra B]
    (z : Fin l → B) (hbounds : ∀ k : Fin l, ‖z k‖ ≤ (P.bounds k).toReal)
    (hrels : ∀ i : Fin m, (P.rels i).eval z = 0) : P.Algebra →⋆ₐ[ℂ] B :=
  P.toFinitePresentation.lift z hbounds hrels

@[simp] theorem lift_gen {l m : ℕ} (P : FiniteCEPresentation l m) {B : Type v} [CStarAlgebra B]
    (z : Fin l → B) (hbounds : ∀ k : Fin l, ‖z k‖ ≤ (P.bounds k).toReal)
    (hrels : ∀ i : Fin m, (P.rels i).eval z = 0) (k : Fin l) :
    P.lift z hbounds hrels (P.gen k) = z k := by
  unfold lift; exact P.toFinitePresentation.lift_gen z hbounds hrels k

end FiniteCEPresentation

/-- Definition 3 (`\label{cws}`, `main.tex:297–299`): A finitely c.e. presentation
`A† = C*⟨x_1, ..., x_l | p_i(x) = 0, ‖x_k‖ ≤ C_k⟩` is **computably weakly stable** if there is a
computable modulus `mod : ℕ → ℕ` such that every `2 ^ (-mod n)`-representation `z` in any unital
C*-algebra `B` lies within `< 2 ^ (-n)` of an exact `⋆`-homomorphism `φ : A →⋆ₐ[ℂ] B`. -/
@[expose] def IsComputablyWeaklyStable {l m : ℕ} (P : FiniteCEPresentation l m) : Prop :=
  ∃ mod : ℕ → ℕ, _root_.Computable mod ∧
    ∀ (n : ℕ) {B : Type} [CStarAlgebra B] (z : Fin l → B),
      (∀ i : Fin m, ‖(P.rels i).eval z‖ ≤ (2 : ℝ) ^ (-(mod n : ℤ))) →
      (∀ k : Fin l, ‖z k‖ ≤ (P.bounds k).toReal + (2 : ℝ) ^ (-(mod n : ℤ))) →
      ∃ φ : P.Algebra →⋆ₐ[ℂ] B, ∀ k : Fin l, ‖φ (P.gen k) - z k‖ < (2 : ℝ) ^ (-(n : ℤ))

/-- Every computably weakly stable finitely c.e. presentation is weakly stable (`main.tex:267,
297`). -/
theorem IsComputablyWeaklyStable.isWeaklyStable {l m : ℕ} {P : FiniteCEPresentation l m}
    (hP : IsComputablyWeaklyStable P) : IsWeaklyStable P.toFinitePresentation := by
  obtain ⟨mod, -, hmod⟩ := hP
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have h2n_lt : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
    rw [zpow_neg, zpow_natCast]
    have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h1 : 1 / ε < (2 : ℝ) ^ n := hn.trans hpow_gt
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have h1' : 1 < ε * (2 : ℝ) ^ n := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    linarith
  refine ⟨(2 : ℝ) ^ (-(mod n : ℤ)), by positivity, fun z hrels hbounds ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hmod n z hrels hbounds
  exact ⟨φ, fun k ↦ ((hφ k).trans h2n_lt).le⟩

end PresentationsAndWeakStability

end Papers.arxiv_2303_02301
