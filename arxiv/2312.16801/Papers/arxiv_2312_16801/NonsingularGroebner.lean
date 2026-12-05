module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified `y`-Side Gröbner Basis Derivation

This module establishes the 11-element reduced Gröbner basis of the affine `y`-side gradient
ideal `(∂g/∂y₀, ∂g/∂y₁, ∂g/∂y₃)|_{y₂=1}` over any field `K` of characteristic `0`, used in
Section 4 of Santiago Laplagne, *"Sum of squares decomposition of positive polynomials with
rational coefficients"* (`arXiv:2312.16801v1`).

Each Gröbner basis element is derived from the three initial partial derivatives via an explicit
13-step certified integer polynomial combination verified by sparse sorted-list arithmetic.

## Main declarations

* `LaplagneSOS.ySideBasisExp`: exponent vectors of the 27 standard monomials in `(y₀, y₁, y₃)`.
* `LaplagneSOS.ySideLeadExp`: leading exponent vectors of the 11 reduced Gröbner basis elements.
* `LaplagneSOS.ySideLeadCoeff`: positive integer leading coefficients of the 11 basis elements.
* `LaplagneSOS.ySideLeadCoeff_mod5_ne_zero`: none of the 11 leading coefficients is divisible by 5.
* `LaplagneSOS.ySideTailVec`: integer tail coefficient vectors of the 11 basis elements.
* `LaplagneSOS.ySideGroebner_sum_eq`: vanishing of the three affine `y`-partial derivatives forces
  the 11 linear reduction identities in any characteristic-`0` field.

## Source correspondence

* Section `\label{section:hyper}` (`arXiv:2312.16801v1`, Section 4): Gröbner basis elimination
  for the `y`-block supporting nonsingularity of `{h = 0}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace LaplagneSOS

section Poly3Arith

private abbrev Exp3 := ℕ × ℕ × ℕ
private abbrev Poly3 := List (Exp3 × ℤ)

private def expLt (e1 e2 : Exp3) : Bool :=
  if e1.1 != e2.1 then e1.1 < e2.1
  else if e1.2.1 != e2.2.1 then e1.2.1 < e2.2.1 else e1.2.2 < e2.2.2

private def polyMerge (go : Poly3 → Poly3) (e1 : Exp3) (c1 : ℤ) : Poly3 → Poly3
  | [] => (e1, c1) :: go []
  | (e2, c2) :: t2 =>
    if e1 == e2 then
      let s := c1 + c2
      if s == 0 then go t2 else (e1, s) :: go t2
    else if expLt e1 e2 then (e1, c1) :: go ((e2, c2) :: t2)
    else (e2, c2) :: polyMerge go e1 c1 t2

private def polyAdd : Poly3 → Poly3 → Poly3
  | [], q => q
  | (e1, c1) :: t1, q => polyMerge (polyAdd t1) e1 c1 q

private def polyScale (c : ℤ) : Poly3 → Poly3
  | [] => []
  | (e, v) :: rest =>
    let cv := c * v
    if cv == 0 then polyScale c rest else (e, cv) :: polyScale c rest

private def polyMulTerm (e : Exp3) (c : ℤ) : Poly3 → Poly3
  | [] => []
  | (e', c') :: rest =>
    let cc := c * c'
    if cc == 0 then polyMulTerm e c rest
    else ((e.1 + e'.1, e.2.1 + e'.2.1, e.2.2 + e'.2.2), cc) :: polyMulTerm e c rest

private def polyMul : Poly3 → Poly3 → Poly3
  | [], _ => []
  | (e, c) :: rest, q => polyAdd (polyMulTerm e c q) (polyMul rest q)

private def polyComb : List (Poly3 × Poly3) → Poly3
  | [] => []
  | (q, p) :: rest => polyAdd (polyMul q p) (polyComb rest)

private def evalMon {K : Type*} [CommRing K] (y0 y1 y3 : K) (e : Exp3) : K :=
  y0 ^ e.1 * y1 ^ e.2.1 * y3 ^ e.2.2

private def evalPoly3 {K : Type*} [CommRing K] (y0 y1 y3 : K) : Poly3 → K
  | [] => 0
  | (e, c) :: rest => (c : K) * evalMon y0 y1 y3 e + evalPoly3 y0 y1 y3 rest

private def allEvalZero {K : Type*} [CommRing K] (y0 y1 y3 : K) : List (Poly3 × Poly3) → Prop
  | [] => True
  | (_, p) :: rest => evalPoly3 y0 y1 y3 p = 0 ∧ allEvalZero y0 y1 y3 rest

private lemma evalPoly3_polyMerge {K : Type*} [CommRing K] (y0 y1 y3 : K)
    {go : Poly3 → Poly3} {t : Poly3}
    (hgo : ∀ q, evalPoly3 y0 y1 y3 (go q) = evalPoly3 y0 y1 y3 t + evalPoly3 y0 y1 y3 q)
    (e1 : Exp3) (c1 : ℤ) (q : Poly3) :
    evalPoly3 y0 y1 y3 (polyMerge go e1 c1 q) =
      (c1 : K) * evalMon y0 y1 y3 e1 + evalPoly3 y0 y1 y3 t + evalPoly3 y0 y1 y3 q := by
  induction q with
  | nil => simp [polyMerge, evalPoly3, hgo]
  | cons hd t2 ih =>
    rcases hd with ⟨e2, c2⟩
    unfold polyMerge
    by_cases he : (e1 == e2) = true
    · have heq : e1 = e2 := beq_iff_eq.mp he; subst heq
      simp only [he, ↓reduceIte]
      by_cases hs : (c1 + c2 == 0) = true
      · have hsK : (c1 : K) + (c2 : K) = 0 := by
          rw [← Int.cast_add, beq_iff_eq.mp hs, Int.cast_zero]
        simp only [hs, ↓reduceIte, hgo, evalPoly3]
        linear_combination -evalMon y0 y1 y3 e1 * hsK
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalPoly3, hgo, Int.cast_add]; ring
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : expLt e1 e2 = true
      · simp only [hlt, ↓reduceIte, evalPoly3, hgo]; ring
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly3, ih]; ring

private lemma evalPoly3_polyAdd {K : Type*} [CommRing K] (y0 y1 y3 : K) (p q : Poly3) :
    evalPoly3 y0 y1 y3 (polyAdd p q) = evalPoly3 y0 y1 y3 p + evalPoly3 y0 y1 y3 q := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly3]
  | cons hd t1 ih =>
    rcases hd with ⟨e1, c1⟩
    simp only [polyAdd, evalPoly3_polyMerge y0 y1 y3 ih, evalPoly3, add_assoc]

private lemma evalPoly3_polyScale {K : Type*} [CommRing K] (y0 y1 y3 : K) (c : ℤ) (p : Poly3) :
    evalPoly3 y0 y1 y3 (polyScale c p) = (c : K) * evalPoly3 y0 y1 y3 p := by
  induction p with
  | nil => simp [polyScale, evalPoly3]
  | cons hd rest ih =>
    rcases hd with ⟨e, v⟩
    unfold polyScale
    by_cases h0 : (c * v == 0) = true
    · have hcvK : (c : K) * (v : K) = 0 := by rw [← Int.cast_mul, beq_iff_eq.mp h0, Int.cast_zero]
      simp only [h0, ↓reduceIte, ih, evalPoly3]; linear_combination -evalMon y0 y1 y3 e * hcvK
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, evalPoly3, ih, Int.cast_mul]; ring

private lemma evalPoly3_polyMulTerm {K : Type*} [CommRing K] (y0 y1 y3 : K)
    (e : Exp3) (c : ℤ) (q : Poly3) :
    evalPoly3 y0 y1 y3 (polyMulTerm e c q) =
      (c : K) * evalMon y0 y1 y3 e * evalPoly3 y0 y1 y3 q := by
  induction q with
  | nil => simp [polyMulTerm, evalPoly3]
  | cons hd rest ih =>
    rcases hd with ⟨e', c'⟩
    unfold polyMulTerm
    by_cases h0 : (c * c' == 0) = true
    · have hccK : (c : K) * (c' : K) = 0 := by rw [← Int.cast_mul, beq_iff_eq.mp h0, Int.cast_zero]
      simp only [h0, ↓reduceIte, ih, evalPoly3]
      linear_combination -(evalMon y0 y1 y3 e * evalMon y0 y1 y3 e') * hccK
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, evalPoly3, ih, evalMon, Int.cast_mul, pow_add]
      ring

private lemma evalPoly3_polyMul {K : Type*} [CommRing K] (y0 y1 y3 : K) (p q : Poly3) :
    evalPoly3 y0 y1 y3 (polyMul p q) = evalPoly3 y0 y1 y3 p * evalPoly3 y0 y1 y3 q := by
  induction p with
  | nil => simp [polyMul, evalPoly3]
  | cons hd rest ih =>
    rcases hd with ⟨e, c⟩
    simp only [polyMul, evalPoly3_polyAdd, evalPoly3_polyMulTerm, ih, evalPoly3]; ring

private lemma evalPoly3_polyComb_zero {K : Type*} [CommRing K] (y0 y1 y3 : K) :
    ∀ ts : List (Poly3 × Poly3), allEvalZero y0 y1 y3 ts → evalPoly3 y0 y1 y3 (polyComb ts) = 0
  | [], _ => rfl
  | (q, p) :: rest, ⟨hp, hrest⟩ => by
    simp only [polyComb, evalPoly3_polyAdd, evalPoly3_polyMul, hp, mul_zero, zero_add]
    exact evalPoly3_polyComb_zero y0 y1 y3 rest hrest

private lemma evalPoly3_eq_zero_of_comb {K : Type*} [Field K] {y0 y1 y3 : K}
    {target : Poly3} {c : ℤ} {ts : List (Poly3 × Poly3)}
    (hc : (c : K) ≠ 0) (hts : allEvalZero y0 y1 y3 ts)
    (heq : polyScale c target = polyComb ts) : evalPoly3 y0 y1 y3 target = 0 := by
  have h1 : (c : K) * evalPoly3 y0 y1 y3 target = 0 := by
    rw [← evalPoly3_polyScale, heq]; exact evalPoly3_polyComb_zero y0 y1 y3 ts hts
  exact (mul_eq_zero.mp h1).resolve_left hc


end Poly3Arith

section YSideGroebnerCert

/-- Exponent vectors `(e₀, e₁, e₃)` of the 27 standard monomials for the `y`-side quotient ring. -/
def ySideBasisExp (i : Fin 27) : ℕ × ℕ × ℕ :=
  match i.1 with
  | 0 => (0, 0, 0)  | 1 => (0, 0, 1)  | 2 => (0, 0, 2)  | 3 => (0, 0, 3)  | 4 => (0, 0, 4)
  | 5 => (0, 0, 5)  | 6 => (0, 0, 6)  | 7 => (0, 1, 0)  | 8 => (0, 1, 1)  | 9 => (0, 1, 2)
  | 10 => (0, 1, 3) | 11 => (0, 1, 4) | 12 => (0, 2, 0) | 13 => (0, 2, 1) | 14 => (0, 2, 2)
  | 15 => (0, 3, 0) | 16 => (1, 0, 0) | 17 => (1, 0, 1) | 18 => (1, 0, 2) | 19 => (1, 0, 3)
  | 20 => (1, 0, 4) | 21 => (1, 1, 0) | 22 => (1, 1, 1) | 23 => (1, 1, 2) | 24 => (2, 0, 0)
  | 25 => (2, 0, 1) | _ => (2, 0, 2)

/-- Leading exponent vectors `(e₀, e₁, e₃)` of the 11 reduced `y`-side Gröbner basis elements. -/
def ySideLeadExp : Fin 11 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (3, 0, 0) | ⟨1, _⟩ => (2, 1, 0) | ⟨2, _⟩ => (1, 2, 0) | ⟨3, _⟩ => (0, 4, 0)
  | ⟨4, _⟩ => (0, 3, 1) | ⟨5, _⟩ => (2, 0, 3) | ⟨6, _⟩ => (1, 1, 3) | ⟨7, _⟩ => (0, 2, 3)
  | ⟨8, _⟩ => (1, 0, 5) | ⟨9, _⟩ => (0, 1, 5) | ⟨10, _⟩ => (0, 0, 7)

/-- Positive integer leading coefficients of the 11 primitive reduced `y`-side Gröbner basis
elements. -/
def ySideLeadCoeff : Fin 11 → ℕ
  | ⟨0, _⟩ => 2             | ⟨1, _⟩ => 2              | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 148           | ⟨4, _⟩ => 74             | ⟨5, _⟩ => 3965956
  | ⟨6, _⟩ => 3965956       | ⟨7, _⟩ => 31228          | ⟨8, _⟩ => 3580627680996
  | ⟨9, _⟩ => 10741883042988 | ⟨10, _⟩ => 19525445614057986684

/-- None of the 11 `y`-side Gröbner leading coefficients is divisible by `5`. -/
theorem ySideLeadCoeff_mod5_ne_zero : ∀ k : Fin 11, ySideLeadCoeff k % 5 ≠ 0 := by decide

/-- Negated integer tail coefficients of the 11 reduced `y`-side Gröbner basis elements in the
27-element standard monomial basis `ySideBasisExp`. -/
def ySideTailVec : Fin 11 → Vector ℤ 27
  | ⟨0, _⟩ => #v[0, 1, 0, -6, 0, 0, 0, 1, -1, -2, 0, 0, 0, 2, 0, 2, 1, -1, 2, 0, 0, 1, 0, 0, 1,
      2, 0]
  | ⟨1, _⟩ => #v[0, 1, -2, 6, 0, 0, 0, -3, 5, 4, 0, 0, 0, -2, 0, -6, -3, 7, -4, 0, 0, -5, 4, 0,
      -5, 2, 0]
  | ⟨2, _⟩ => #v[0, -5, 4, 6, 0, 0, 0, 3, -5, -6, 0, 0, -2, 0, 0, 10, 3, -9, 6, 0, 0, 3, -4, 0,
      5, -8, 0]
  | ⟨3, _⟩ => #v[0, 73, -111, -350, 498, 0, 0, 49, -82, 47, -54, 0, 0, 86, -8, 28, 49, -124,
      107, -42, 0, 79, -111, 32, 79, -1, -144]
  | ⟨4, _⟩ => #v[0, -10, 37, -22, -15, 0, 0, 9, -43, 26, 52, 0, 0, 9, -6, 21, 9, -56, 71, -13,
      0, 13, -37, 24, 13, -47, 40]
  | ⟨5, _⟩ => #v[0, 1855769, -4942127, -1791184, 11549194, 15749568, 0, -856551, 799842,
      -592599, 11892896, -9798340, 1716208, 1228214, -10257756, -5733140, -856551, -2527916,
      -4107715, 18867136, -9957884, -321145, 7116913, -14078478, -2037353, 2987599, -11401538]
  | ⟨6, _⟩ => #v[0, -781917, 5006285, -886008, -16713782, -15998208, 0, 620923, 1091532,
      -2049063, -12778992, 14511104, -1310392, 298838, 11357700, 4097860, 620923, 4793994,
      930973, -20455504, 13542592, 225421, -2756611, 13969962, 1535813, 1504831, 14497102]
  | ⟨7, _⟩ => #v[0, 5737, 17723, -43404, -87946, 17760, 0, 3417, -872, -11157, -1816, 22496,
      -2220, 16922, 41160, 3348, 3417, 17638, -21045, -26408, 27232, 5059, 5291, 15106, 7279,
      23645, 29074]
  | ⟨8, _⟩ => #v[0, -2230333642492, 3330689995943, 3369295454040, -5125165625167,
      -6816291889070, 2684718220596, 854674164751, -1561696875137, 436677286754,
      -7320927657332, 4445609976260, -1058538101856, -1913270915527, 4811444845288,
      4950714944597, 854674164751, -526382338898, 2577088138169, -7668104413199, 6584440321166,
      586116897495, -5943084589525, 7767695809586, 1644654999351, -3079138852775, 4343299455774]
  | ⟨9, _⟩ => #v[0, 3814551215440, -18269178659578, 3784061803772, 60075636178587,
      31355401543298, 1765667406936, -3312720497211, 755122625252, 7357422592777,
      29125368497294, -25890494642280, 3588227288004, -886568348755, -31871096856980,
      -14796464393217, -3312720497211, -9219527828867, -1749968938870, 42938915754621,
      -24912311144570, -2918800662111, 8974738622914, -28685747901104, -6507027950115,
      -6259299500724, -35905916759556]
  | ⟨10, _⟩ => #v[0, 9307885048484581639, -6941523305278099068, -24420884248695357377,
      -14131388651055634450, 43555294907676229256, -5021012638073025336, -911263829046741641,
      2857785143703663047, -12820977116772796655, 44545989799019340179, -13938389688830220622,
      6002160585167999856, 15069726357208836426, -16397159357601785664, -20142438461097058660,
      -911263829046741641, -5208281713950394611, -18143300898022824339, 60932553510847016155,
      -30492205864861632986, 2714504030571026889, 34063743093638590318, -40589391106385439971,
      -3287656554596972967, 24120759589949700256, -13415735393103935745]


private def yBasisVec {K : Type*} [CommRing K] (y0 y1 y3 : K) (j : Fin 27) : K :=
  evalMon y0 y1 y3 (ySideBasisExp j)

private def gTailPoly (k : Fin 11) : Poly3 :=
  (List.finRange 27).filterMap fun j ↦
    if (ySideTailVec k)[j] == 0 then none else some (ySideBasisExp j, -(ySideTailVec k)[j])

private def gPoly (k : Fin 11) : Poly3 :=
  polyAdd [(ySideLeadExp k, (ySideLeadCoeff k : ℤ))] (gTailPoly k)

private lemma evalPoly3_filterMap_tail {K : Type*} [CommRing K] (y0 y1 y3 : K)
    (f : Fin 27 → ℤ) (l : List (Fin 27)) :
    evalPoly3 y0 y1 y3 (l.filterMap fun j ↦
        if f j == 0 then none else some (ySideBasisExp j, -f j)) =
      (l.map fun j ↦ -(f j : K) * yBasisVec y0 y1 y3 j).sum := by
  induction l with
  | nil => simp [evalPoly3]
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases h0 : (f a == 0) = true
    · have hfa : f a = 0 := beq_iff_eq.mp h0
      have hite : (if (f a == 0) = true then none else some (ySideBasisExp a, -f a)) = none := by
        simp [h0]
      rw [hite]
      simp only [ih, hfa, Int.cast_zero, neg_zero, zero_mul, zero_add]
    · have hite : (if (f a == 0) = true then none else some (ySideBasisExp a, -f a)) =
          some (ySideBasisExp a, -f a) := by simp [h0]
      rw [hite]
      simp only [evalPoly3, ih, yBasisVec, Int.cast_neg]


private def tmpPoly3 : Poly3 := [((0, 0, 1), -13), ((0, 0, 2), 18), ((0, 0, 3), 68),
    ((0, 0, 4), -93), ((0, 1, 0), -10), ((0, 1, 1), 19), ((0, 1, 2), -11), ((0, 1, 3), 6),
    ((0, 2, 1), -17), ((0, 2, 2), 2), ((0, 3, 0), -7), ((0, 3, 1), 6), ((0, 4, 0), 28),
    ((1, 0, 0), -10), ((1, 0, 1), 28), ((1, 0, 2), -26), ((1, 0, 3), 9), ((1, 1, 0), -16),
    ((1, 1, 1), 24), ((1, 1, 2), -8), ((2, 0, 0), -16), ((2, 0, 1), 4), ((2, 0, 2), 24)]
private def combStep0 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -5), ((0, 0, 1), 8)], gPoly 0),
  ([((0, 0, 0), -33), ((0, 0, 1), 46), ((0, 1, 0), 2)], gPoly 1),
  ([((0, 0, 0), -18), ((0, 0, 1), 24), ((0, 1, 0), -10), ((1, 0, 0), -2)], gPoly 2)
]
private def combStep1 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -35), ((0, 0, 1), 14), ((0, 1, 0), -14)], gPoly 0),
  ([((0, 0, 0), -147), ((0, 0, 1), 182), ((1, 0, 0), 14)], gPoly 1),
  ([((0, 0, 0), -70), ((0, 0, 1), 70), ((0, 1, 0), -42)], gPoly 2),
  ([((0, 0, 0), -16)], tmpPoly3)
]
private def combStep2 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 37)], tmpPoly3),
  ([((0, 0, 0), -3)], gPoly 4)
]
private def tmpPoly5 : Poly3 := [((0, 0, 1), -48135), ((0, 0, 2), 28527), ((0, 0, 3), 158320),
    ((0, 0, 4), 75150), ((0, 0, 5), -305472), ((0, 1, 0), 4305), ((0, 1, 1), -13156),
    ((0, 1, 2), 45675), ((0, 1, 3), -185632), ((0, 1, 4), 86432), ((0, 2, 0), -21904),
    ((0, 2, 1), -70990), ((0, 2, 2), 45156), ((0, 2, 3), 90280), ((0, 3, 0), 85340),
    ((1, 0, 0), 4305), ((1, 0, 1), -13442), ((1, 0, 2), 131839), ((1, 0, 3), -226208),
    ((1, 0, 4), 76960), ((1, 1, 0), -9297), ((1, 1, 1), -136641), ((1, 1, 2), 183974),
    ((1, 1, 3), 5772), ((2, 0, 0), 12607), ((2, 0, 1), -123171), ((2, 0, 2), 95674),
    ((2, 0, 3), 69856)]
private def combStep3 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -35594), ((0, 0, 1), 128686), ((0, 0, 2), -109520)], gPoly 1),
  ([((0, 0, 0), -35594), ((0, 0, 1), 101306), ((0, 0, 2), -65712)], gPoly 2),
  ([((0, 0, 0), -777), ((0, 0, 1), 2738)], gPoly 3),
  ([((0, 0, 0), 3752), ((0, 0, 1), 444), ((0, 1, 0), -5476)], gPoly 4)
]
private def tmpPoly6 : Poly3 := [((0, 0, 1), 1184733), ((0, 0, 2), -1018277),
    ((0, 0, 3), -4675920), ((0, 0, 4), -70810), ((0, 0, 5), 12225984), ((0, 1, 0), 20693),
    ((0, 1, 1), -793188), ((0, 1, 2), -53913), ((0, 1, 3), 7836000), ((0, 1, 4), -6433856),
    ((0, 2, 0), 558256), ((0, 2, 1), 1852378), ((0, 2, 2), -2195340), ((0, 2, 3), -3766008),
    ((0, 3, 0), -2179252), ((1, 0, 0), 20693), ((1, 0, 1), -894714), ((1, 0, 2), -3124789),
    ((1, 0, 3), 9709024), ((1, 0, 4), -5252224), ((1, 1, 0), 468011), ((1, 1, 1), 2375659),
    ((1, 1, 2), -6983970), ((1, 1, 3), 2499868), ((2, 0, 0), -90245), ((2, 0, 1), 1902977),
    ((2, 0, 2), -5631742)]
private def combStep4 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -16800368), ((0, 0, 1), 60739792), ((0, 0, 2), -51693440)], gPoly 0),
  ([((0, 0, 0), -84648008), ((0, 0, 1), 395454816), ((0, 0, 2), -413547520)], gPoly 1),
  ([((0, 0, 0), -40708584), ((0, 0, 1), 186096384), ((0, 0, 2), -183511712),
    ((0, 1, 0), -27139056), ((0, 1, 1), 95632864)], gPoly 2),
  ([((0, 0, 0), -1833720), ((0, 0, 1), 6461680)], gPoly 3),
  ([((0, 0, 0), -3332320), ((0, 0, 1), 7334880), ((1, 0, 0), -2584672)], gPoly 4),
  ([((0, 0, 0), -943)], tmpPoly5)
]
private def tmpPoly5r2 : Poly3 := [((0, 0, 1), -1820451), ((0, 0, 2), 1105005),
    ((0, 0, 3), 6052000), ((0, 0, 4), 2695170), ((0, 0, 5), -11941824), ((0, 1, 0), 152349),
    ((0, 1, 1), -405262), ((0, 1, 2), 1638981), ((0, 1, 3), -7290496), ((0, 1, 4), 3624668),
    ((0, 2, 0), -829984), ((0, 2, 1), -2693506), ((0, 2, 2), 1797348), ((0, 2, 3), 3541936),
    ((0, 3, 0), 3234044), ((1, 0, 0), 152349), ((1, 0, 1), -407108), ((1, 0, 2), 4976185),
    ((1, 0, 3), -8897312), ((1, 0, 4), 3188068), ((1, 1, 0), -371373), ((1, 1, 1), -5086131),
    ((1, 1, 2), 7160762), ((2, 0, 0), 458611), ((2, 0, 1), -4565037), ((2, 0, 2), 3889126),
    ((2, 0, 3), 2499868)]
private def combStep5 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 16891)], tmpPoly5),
  ([((0, 0, 0), -39)], tmpPoly6)
]
private def combStep6 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 1826778541), ((0, 0, 1), -23123779), ((0, 0, 2), -3329824176)], gPoly 0),
  ([((0, 0, 0), 2867348596), ((0, 0, 1), -10174462760), ((0, 0, 2), 3699804640),
    ((0, 1, 0), -8555798230), ((0, 1, 1), 13689277168)], gPoly 1),
  ([((0, 0, 0), 393104243), ((0, 0, 1), -1873026099), ((0, 0, 2), -462475580),
    ((0, 1, 0), -4486013126), ((0, 1, 1), 6844638584), ((0, 2, 0), -3422319292)], gPoly 2),
  ([((0, 0, 0), 46247558), ((0, 0, 1), -92495116), ((0, 1, 0), -231237790),
    ((1, 0, 0), 46247558)], gPoly 3),
  ([((0, 0, 0), 397411448), ((0, 0, 1), -519972544)], gPoly 4),
  ([((0, 0, 0), -1993)], tmpPoly5r2),
  ([((0, 0, 0), -2106)], tmpPoly6)
]
private def combStep7 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 211)], tmpPoly5r2),
  ([((0, 0, 0), -23932)], gPoly 7)
]
private def combStep8 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 211)], tmpPoly6),
  ([((0, 0, 0), 25446)], gPoly 7)
]
private def tmpPoly8 : Poly3 := [((0, 0, 1), 54347180652356), ((0, 0, 2), 117411354069455),
    ((0, 0, 3), -232878060933336), ((0, 0, 4), -685497392961835),
    ((0, 0, 5), -145004495672534), ((0, 0, 6), -165826499556396), ((0, 1, 0), 8407827573355),
    ((0, 1, 1), 68313080141455), ((0, 1, 2), -138638442964018), ((0, 1, 3), -83855665452236),
    ((0, 1, 4), 180497223113060), ((0, 1, 5), 169655840270064), ((0, 2, 0), -2284693764144),
    ((0, 2, 1), 112305463018421), ((0, 2, 2), 256157586614776), ((0, 3, 0), -20672481065815),
    ((1, 0, 0), 8407827573355), ((1, 0, 1), 172657290927370), ((1, 0, 2), -104771024912047),
    ((1, 0, 3), -284187144628691), ((1, 0, 4), 55155646243862), ((1, 0, 5), 183971271762588),
    ((1, 1, 0), 15984680257923), ((1, 1, 1), 163607596645283), ((1, 1, 2), 53957581864754),
    ((2, 0, 0), 18269374022067), ((2, 0, 1), 257063494108297), ((2, 0, 2), 343936113449646)]
private def combStep9 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -7155624131803759), ((0, 0, 1), -23244227585726045),
    ((0, 0, 2), -28581208408855954)], gPoly 1),
  ([((0, 0, 0), -4973252161395139), ((0, 0, 1), -5201319862807211),
    ((0, 0, 2), -14849959903149826)], gPoly 2),
  ([((0, 0, 0), -44476390047042)], gPoly 3),
  ([((0, 0, 0), -612342989559857), ((0, 0, 1), -547479386684198),
    ((0, 0, 2), 829694568930124)], gPoly 4),
  ([((0, 0, 0), -66416512557), ((0, 0, 1), 8368167160)], gPoly 5),
  ([((0, 0, 0), -77386401814), ((0, 0, 1), -8479213928)], gPoly 6),
  ([((0, 0, 0), -5620466875757), ((0, 0, 1), -1575751654942), ((0, 1, 0), -1966100874242)]
    , gPoly 7)
]
private def combStep10 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 23345060524795073923201793), ((0, 0, 1), 22874119944672883929831091),
    ((0, 0, 2), 220362585564862203772332022)], gPoly 1),
  ([((0, 0, 0), 3426502372723652136583081), ((0, 0, 1), -41901748870673625970421671),
    ((0, 0, 2), 212349816298655656967560482), ((0, 0, 3), -60284346374639472511409716)], gPoly 2),
  ([((0, 0, 0), 841747939806163599018290)], gPoly 3),
  ([((0, 0, 0), 386861902051010014966095), ((0, 0, 1), 13182836851567391714573202),
    ((0, 0, 2), -8146533293870198988028340)], gPoly 4),
  ([((0, 0, 0), 259452991767125880704), ((0, 0, 1), 39439025355376565088)], gPoly 5),
  ([((0, 0, 0), 287413005983526697025), ((0, 0, 1), 115313377112061920988),
    ((0, 1, 0), 30400915378102768922)], gPoly 6),
  ([((0, 0, 0), 22094164359465892331433), ((0, 0, 1), 15692008598375489831026)], gPoly 7),
  ([((0, 0, 0), 7286118091645)], tmpPoly8)
]
private def combStep11 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), 300947)], tmpPoly8),
  ([((0, 0, 0), -4753116)], gPoly 9)
]
private def combStep12 : List (Poly3 × Poly3) := [
  ([((0, 0, 0), -10428239930256718419070279969486960230),
    ((0, 0, 1), -10031227388186086865047484239528457448),
    ((0, 0, 2), -57543246741065300800135609776228383112)], gPoly 1),
  ([((0, 0, 0), -4677704452237329358909719984790608222),
    ((0, 0, 1), 14383022232052179967995598192139061828),
    ((0, 0, 2), -45972118759115486829350677637153978208)], gPoly 2),
  ([((0, 0, 0), -320445794406862671960756482330826141)], gPoly 3),
  ([((0, 0, 0), 761824177373020674248348526000754938),
    ((0, 0, 1), -2977121707533984329900411525529335640)], gPoly 4),
  ([((0, 0, 0), -61779044396150823826005518515302),
    ((0, 0, 1), -8082607350345510160056300592986)], gPoly 5),
  ([((0, 0, 0), -72666059297289763626839675105769),
    ((0, 0, 1), -24333226830571677885532284136164)], gPoly 6),
  ([((0, 0, 0), -4436826271282576869897806679807102),
    ((0, 0, 1), -4110586536477727729604583445673520),
    ((0, 0, 2), -1102540590106173147566081229777684)], gPoly 7),
  ([((0, 0, 0), -95706139427118461180115830), ((0, 0, 1), -8385229637005883403119328)], gPoly 8),
  ([((0, 0, 0), -23739938359908346215933460), ((0, 0, 1), -1782126477464403337478040),
    ((0, 1, 0), 3205223647478698184888004)], gPoly 9)
]

private lemma yGroebner_vanish {K : Type*} [Field K] [CharZero K] {y0 y1 y3 : K}
    (hd0 : 4 * y0 * (y0 ^ 2 - y3 ^ 2) +
      2 * (-2 * y0 - y1 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd1 : 4 * y1 * (y1 ^ 2 - y3 ^ 2) +
      2 * (-y0 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd3 : -4 * y3 * ((y0 ^ 2 - y3 ^ 2) + (y1 ^ 2 - y3 ^ 2) + (1 - y3 ^ 2)) +
      2 * (y0 + y1 + 1) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0) :
    ∀ k : Fin 11, evalPoly3 y0 y1 y3 (gPoly k) = 0 := by
  have hG0 : evalPoly3 y0 y1 y3 (gPoly 0) = 0 := by
    have h0eq : gPoly 0 = [((0, 0, 1), -1), ((0, 0, 3), 6), ((0, 1, 0), -1), ((0, 1, 1), 1),
        ((0, 1, 2), 2), ((0, 2, 1), -2), ((0, 3, 0), -2), ((1, 0, 0), -1), ((1, 0, 1), 1),
        ((1, 0, 2), -2), ((1, 1, 0), -1), ((2, 0, 0), -1), ((2, 0, 1), -2), ((3, 0, 0), 2)] := by
      decide
    rw [h0eq]; simp only [evalPoly3, evalMon, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    linear_combination (hd0 - hd1 + hd3) / 2
  have hG1 : evalPoly3 y0 y1 y3 (gPoly 1) = 0 := by
    have h1eq : gPoly 1 = [((0, 0, 1), -1), ((0, 0, 2), 2), ((0, 0, 3), -6), ((0, 1, 0), 3),
        ((0, 1, 1), -5), ((0, 1, 2), -4), ((0, 2, 1), 2), ((0, 3, 0), 6), ((1, 0, 0), 3),
        ((1, 0, 1), -7), ((1, 0, 2), 4), ((1, 1, 0), 5), ((1, 1, 1), -4), ((2, 0, 0), 5),
        ((2, 0, 1), -2), ((2, 1, 0), 2)] := by
      decide
    rw [h1eq]; simp only [evalPoly3, evalMon, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    linear_combination (-hd0 + 3 * hd1 - hd3) / 2
  have hG2 : evalPoly3 y0 y1 y3 (gPoly 2) = 0 := by
    have h2eq : gPoly 2 = [((0, 0, 1), 5), ((0, 0, 2), -4), ((0, 0, 3), -6), ((0, 1, 0), -3),
        ((0, 1, 1), 5), ((0, 1, 2), 6), ((0, 2, 0), 2), ((0, 3, 0), -10), ((1, 0, 0), -3),
        ((1, 0, 1), 9), ((1, 0, 2), -6), ((1, 1, 0), -3), ((1, 1, 1), 4), ((1, 2, 0), 2),
        ((2, 0, 0), -5), ((2, 0, 1), 8)] := by
      decide
    rw [h2eq]; simp only [evalPoly3, evalMon, Int.cast_neg, Int.cast_ofNat]
    linear_combination (hd0 - 5 * hd1 - hd3) / 2
  have hPoly3 : evalPoly3 y0 y1 y3 (tmpPoly3) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 4) (ts := combStep0) (by norm_num)
      ⟨hG0, hG1, hG2, trivial⟩ (by decide)
  have hG4 : evalPoly3 y0 y1 y3 (gPoly 4) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 4) (ts := combStep1) (by norm_num)
      ⟨hG0, hG1, hG2, hPoly3, trivial⟩ (by decide)
  have hG3 : evalPoly3 y0 y1 y3 (gPoly 3) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 7) (ts := combStep2) (by norm_num)
      ⟨hPoly3, hG4, trivial⟩ (by decide)
  have hPoly5 : evalPoly3 y0 y1 y3 (tmpPoly5) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 1) (ts := combStep3) (by norm_num)
      ⟨hG1, hG2, hG3, hG4, trivial⟩ (by decide)
  have hPoly6 : evalPoly3 y0 y1 y3 (tmpPoly6) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 37) (ts := combStep4) (by norm_num)
      ⟨hG0, hG1, hG2, hG3, hG4, hPoly5, trivial⟩ (by decide)
  have hPoly5r2 : evalPoly3 y0 y1 y3 (tmpPoly5r2) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 472) (ts := combStep5) (by norm_num)
      ⟨hPoly5, hPoly6, trivial⟩ (by decide)
  have hG7 : evalPoly3 y0 y1 y3 (gPoly 7) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 173863) (ts := combStep6) (by norm_num)
      ⟨hG0, hG1, hG2, hG3, hG4, hPoly5r2, hPoly6, trivial⟩ (by decide)
  have hG5 : evalPoly3 y0 y1 y3 (gPoly 5) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 133) (ts := combStep7) (by norm_num)
      ⟨hPoly5r2, hG7, trivial⟩ (by decide)
  have hG6 : evalPoly3 y0 y1 y3 (gPoly 6) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 133) (ts := combStep8) (by norm_num)
      ⟨hPoly6, hG7, trivial⟩ (by decide)
  have hPoly8 : evalPoly3 y0 y1 y3 (tmpPoly8) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 1369) (ts := combStep9) (by norm_num)
      ⟨hG1, hG2, hG3, hG4, hG5, hG6, hG7, trivial⟩ (by decide)
  have hG9 : evalPoly3 y0 y1 y3 (gPoly 9) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 13453083934774) (ts := combStep10) (by norm_num)
      ⟨hG1, hG2, hG3, hG4, hG5, hG6, hG7, hPoly8, trivial⟩ (by decide)
  have hG8 : evalPoly3 y0 y1 y3 (gPoly 8) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 15462541) (ts := combStep11) (by norm_num)
      ⟨hPoly8, hG9, trivial⟩ (by decide)
  have hG10 : evalPoly3 y0 y1 y3 (gPoly 10) = 0 :=
    evalPoly3_eq_zero_of_comb (c := 2316963371855730352) (ts := combStep12) (by norm_num)
      ⟨hG1, hG2, hG3, hG4, hG5, hG6, hG7, hG8, hG9, trivial⟩ (by decide)
  intro k
  fin_cases k
  · exact hG0
  · exact hG1
  · exact hG2
  · exact hG3
  · exact hG4
  · exact hG5
  · exact hG6
  · exact hG7
  · exact hG8
  · exact hG9
  · exact hG10


/-- Over any field `K` of characteristic `0`, if `(y₀, y₁, y₃)` satisfies the three affine
`y`-partial derivative equations `(∂g/∂y₀, ∂g/∂y₁, ∂g/∂y₃)|_{y₂=1} = 0`, then all 11 reduced
Gröbner basis reduction identities hold. -/
theorem ySideGroebner_sum_eq {K : Type*} [Field K] [CharZero K] {y0 y1 y3 : K}
    (hd0 : 4 * y0 * (y0 ^ 2 - y3 ^ 2) +
      2 * (-2 * y0 - y1 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd1 : 4 * y1 * (y1 ^ 2 - y3 ^ 2) +
      2 * (-y0 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd3 : -4 * y3 * ((y0 ^ 2 - y3 ^ 2) + (y1 ^ 2 - y3 ^ 2) + (1 - y3 ^ 2)) +
      2 * (y0 + y1 + 1) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (k : Fin 11) :
    ∑ j : Fin 27, ((ySideTailVec k)[j] : K) *
        (y0 ^ (ySideBasisExp j).1 * y1 ^ (ySideBasisExp j).2.1 * y3 ^ (ySideBasisExp j).2.2) =
      (ySideLeadCoeff k : K) *
        (y0 ^ (ySideLeadExp k).1 * y1 ^ (ySideLeadExp k).2.1 * y3 ^ (ySideLeadExp k).2.2) := by
  have hk := yGroebner_vanish hd0 hd1 hd3 k
  have h1 : evalPoly3 y0 y1 y3 (gPoly k) =
      (ySideLeadCoeff k : K) * evalMon y0 y1 y3 (ySideLeadExp k) -
        ∑ j : Fin 27, ((ySideTailVec k)[j] : K) * yBasisVec y0 y1 y3 j := by
    rw [gPoly, evalPoly3_polyAdd]
    simp only [evalPoly3, add_zero, Int.cast_natCast, gTailPoly,
      evalPoly3_filterMap_tail y0 y1 y3 (fun j ↦ (ySideTailVec k)[j])]
    rw [← Fin.sum_univ_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ∑ j : Fin 27, ((ySideTailVec k)[j] : K) * yBasisVec y0 y1 y3 j =
    (ySideLeadCoeff k : K) * evalMon y0 y1 y3 (ySideLeadExp k)
  linear_combination h1 - hk

end YSideGroebnerCert

end LaplagneSOS
