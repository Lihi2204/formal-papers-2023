module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Ptolemy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptolemy Transformation and Algebraic Pentagon Flip Identity

This module formalizes the Ptolemy diagonal-flip transformation and the five-step pentagon
flip identity from Section 2 of *The photography method: solving pentagon equation*
(`arXiv:2305.11945`).

Building on the core definitions `ptolemyTransform`, `pentagonStep1`..`pentagonStep5`, and
`pentagonFiveFlips` from `Papers.arxiv_2305_11945.Defs`, we establish:
- Dihedral symmetries, positivity, involutivity, and Euclidean cyclic quadrilateral realization
  (`ptolemyTransform_eq_dist_of_cospherical`) of `ptolemyTransform`;
- Closed-form rational expressions for all intermediate diagonal labels along the five-flip
  sequence on a labeled pentagon `A₁ A₂ A₃ A₄ A₅`;
- The algebraic pentagon flip identity `pentagonFiveFlips_eq_self`, its ordered-field and rational
  function specializations, and Laurent polynomial membership for all five steps.

## Main declarations

- `ptolemyTransform_cyclic`, `ptolemyTransform_rev`, `ptolemyTransform_involutive`: dihedral
  symmetries and involutivity of `ptolemyTransform`.
- `ptolemyTransform_eq_dist_of_cospherical`: connection to Euclidean Ptolemy's theorem for
  cospherical quadrilaterals.
- `pentagonStep2_fst_eq`, `pentagonStep3_snd_eq`, `pentagonStep4_fst_eq`,
  `pentagonStep5_fst_eq`: closed-form rational expressions for all intermediate diagonal labels.
- `pentagonFiveFlips_eq_self`: the algebraic pentagon flip identity over any field `K`.
- `pentagonFiveFlips_pos`, `pentagonFiveFlips_ratFunc`: ordered-field and rational function
  specializations.
- `pentagonStep1_snd_mem_laurent` through `pentagonStep5_fst_mem_laurent`: Laurent polynomial
  membership of all five intermediate and restored diagonals.

## Source correspondence

- Equation `\eqref{eq:Ptolemy}` and `\eqref{eq:hyperbolic-Ptolemy}` (Section 2, lines 604–619):
  `ptolemyTransform_eq_dist_of_cospherical` and `ptolemyTransform_*`.
- Five-flip sequence (Section 2, lines 650–665, Figure `\ref{flip_5-gon}`): `pentagonStep2_fst_eq`
  through `pentagonStep5_fst_eq`.
- Lemma `\ref{lm1}` (Section 2, lines 667–683): `pentagonFiveFlips_eq_self`,
  `pentagonFiveFlips_pos`, and `pentagonFiveFlips_ratFunc`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

@[expose] public section

section PtolemyTransform

variable {K : Type*} [Field K]

/-- Evaluating `ptolemyTransform` at diagonal `0` yields `0` by field division totalization. -/
@[grind =]
theorem ptolemyTransform_zero (a b c d : K) :
    ptolemyTransform a b c d 0 = 0 := by
  simp [ptolemyTransform_def]

/-- Over a strictly ordered field, `ptolemyTransform` preserves strict positivity. -/
theorem ptolemyTransform_pos [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d x : K} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) :
    0 < ptolemyTransform a b c d x := by
  rw [ptolemyTransform_def]
  positivity

/-- `ptolemyTransform a b c d x` is nonzero whenever `x ≠ 0` and `a * c + b * d ≠ 0`. -/
theorem ptolemyTransform_ne_zero {a b c d x : K} (hx : x ≠ 0) (hnum : a * c + b * d ≠ 0) :
    ptolemyTransform a b c d x ≠ 0 := by
  rw [ptolemyTransform_def]
  exact div_ne_zero hnum hx

/-- Cyclic rotation invariance of `ptolemyTransform` on the four boundary edge labels. -/
theorem ptolemyTransform_cyclic (a b c d x : K) :
    ptolemyTransform b c d a x = ptolemyTransform a b c d x := by
  simp only [ptolemyTransform_def]
  ring

/-- Reversal (reflection) invariance of `ptolemyTransform` on the four boundary edge labels. -/
theorem ptolemyTransform_rev (a b c d x : K) :
    ptolemyTransform d c b a x = ptolemyTransform a b c d x := by
  simp only [ptolemyTransform_def]
  ring

/-- Involutivity of `ptolemyTransform` when `x ≠ 0` and `a * c + b * d ≠ 0`. -/
theorem ptolemyTransform_involutive {a b c d x : K} (hx : x ≠ 0) (hnum : a * c + b * d ≠ 0) :
    ptolemyTransform a b c d (ptolemyTransform a b c d x) = x := by
  simp only [ptolemyTransform_def]
  field_simp

/-- Geometric Ptolemy theorem: for four cospherical points `a, b, c, d` in a Euclidean affine
space whose diagonals `a c` and `b d` intersect at `p` (`∠ a p c = π` and `∠ b p d = π`) with
`dist a c ≠ 0`, `dist b d` equals `ptolemyTransform (dist a b) (dist b c) (dist c d)
(dist d a) (dist a c)` (`\eqref{eq:Ptolemy}`). -/
theorem ptolemyTransform_eq_dist_of_cospherical {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {a b c d p : P}
    (h : EuclideanGeometry.Cospherical ({a, b, c, d} : Set P))
    (hapc : EuclideanGeometry.angle a p c = Real.pi)
    (hbpd : EuclideanGeometry.angle b p d = Real.pi)
    (hac : dist a c ≠ 0) :
    dist b d = ptolemyTransform (dist a b) (dist b c) (dist c d) (dist d a) (dist a c) := by
  have hpt :=
    EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical h hapc hbpd
  rw [ptolemyTransform_def, eq_div_iff hac, mul_comm (dist b d), ← hpt]

end PtolemyTransform

section PentagonFlips

variable {K : Type*} [Field K]

/-- Closed form for the new diagonal label `w` on `A₂ A₅` after Step 2, provided `x ≠ 0` and
`y ≠ 0`. -/
theorem pentagonStep2_fst_eq {a b c d e x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    let p1 := pentagonStep1 a b c d e x y
    (pentagonStep2 a b c d e p1.1 p1.2).1 =
      (a * x * d + a * c * e + b * e * y) / (x * y) := by
  simp only [pentagonStep1_def, pentagonStep2_def, ptolemyTransform_def]
  field_simp

/-- Closed form for the new diagonal label `u` on `A₂ A₄` after Step 3, provided `x ≠ 0`,
`y ≠ 0`, and `x * d + c * e ≠ 0`. -/
theorem pentagonStep3_snd_eq {a b c d e x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0) :
    let p1 := pentagonStep1 a b c d e x y
    let p2 := pentagonStep2 a b c d e p1.1 p1.2
    (pentagonStep3 a b c d e p2.1 p2.2).2 = (a * c + b * y) / x := by
  have hz' : d * x + c * e ≠ 0 := by
    rwa [mul_comm]
  simp only [pentagonStep1_def, pentagonStep2_def, pentagonStep3_def, ptolemyTransform_def]
  field_simp
  ring

/-- Closed form for the restored diagonal label `v = y` on `A₁ A₄` after Step 4, provided
`x ≠ 0`, `y ≠ 0`, `x * d + c * e ≠ 0`, and `a * x * d + a * c * e + b * e * y ≠ 0`. -/
theorem pentagonStep4_fst_eq {a b c d e x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0)
    (hw : a * x * d + a * c * e + b * e * y ≠ 0) :
    let p1 := pentagonStep1 a b c d e x y
    let p2 := pentagonStep2 a b c d e p1.1 p1.2
    let p3 := pentagonStep3 a b c d e p2.1 p2.2
    (pentagonStep4 a b c d e p3.1 p3.2).1 = y := by
  have hu := pentagonStep3_snd_eq (a := a) (b := b) hx hy hz
  have hw_eq := pentagonStep2_fst_eq (a := a) (b := b) (c := c) (d := d) (e := e) hx hy
  have hw' : a * (d * x + c * e) + b * y * e ≠ 0 := by
    convert hw using 1
    ring
  dsimp only at hu hw_eq ⊢
  rw [hu, hw_eq, pentagonStep3_def, pentagonStep4_def, ptolemyTransform_def]
  field_simp
  ring

/-- Closed form for the restored diagonal label `x` on `A₁ A₃` after Step 5, provided
`x ≠ 0`, `y ≠ 0`, `x * d + c * e ≠ 0`, `a * x * d + a * c * e + b * e * y ≠ 0`, and
`a * c + b * y ≠ 0`. -/
theorem pentagonStep5_fst_eq {a b c d e x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0)
    (hw : a * x * d + a * c * e + b * e * y ≠ 0) (hu : a * c + b * y ≠ 0) :
    (pentagonFiveFlips a b c d e x y).1 = x := by
  have hv := pentagonStep4_fst_eq hx hy hz hw
  have hu_eq := pentagonStep3_snd_eq (a := a) (b := b) hx hy hz
  rw [pentagonFiveFlips_def]
  dsimp only at hv hu_eq ⊢
  rw [hv, hu_eq, pentagonStep4_def, pentagonStep5_def, ptolemyTransform_def]
  field_simp

/-- Algebraic pentagon flip identity over an arbitrary field `K`: composing the five diagonal
flips restores the initial diagonal labels `(x, y)` whenever all intermediate denominators are
nonzero. -/
theorem pentagonFiveFlips_eq_self {a b c d e x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0)
    (hw : a * x * d + a * c * e + b * e * y ≠ 0) (hu : a * c + b * y ≠ 0) :
    pentagonFiveFlips a b c d e x y = (x, y) := by
  refine Prod.ext (pentagonStep5_fst_eq hx hy hz hw hu) ?_
  rw [pentagonFiveFlips_def]
  dsimp only
  rw [pentagonStep5_def]
  exact pentagonStep4_fst_eq hx hy hz hw

/-- Specialization of the algebraic pentagon flip identity to strictly positive edge and diagonal
labels `(a, b, c, d, e, x, y)` in any strictly ordered field `K`. -/
theorem pentagonFiveFlips_pos [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d e x y : K} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    pentagonFiveFlips a b c d e x y = (x, y) := by
  have hz : x * d + c * e ≠ 0 := by positivity
  have hw : a * x * d + a * c * e + b * e * y ≠ 0 := by positivity
  have hu : a * c + b * y ≠ 0 := by positivity
  exact pentagonFiveFlips_eq_self hx.ne' hy.ne' hz hw hu

end PentagonFlips

section RationalAndLaurent

private lemma coeff_monomial_ne_zero {K : Type*} [Field K]
    (p : MvPolynomial (Fin 7) K) (m : Fin 7 →₀ ℕ) (hm : p.coeff m = 1) :
    p ≠ 0 := by
  intro hp
  rw [hp] at hm
  simp at hm

private lemma mvX_eq_monomial {K : Type*} [Field K] (i : Fin 7) :
    (MvPolynomial.X i : MvPolynomial (Fin 7) K) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 :=
  rfl

/-- Rational-function specialization of the pentagon flip identity over the field of fractions
`FractionRing (MvPolynomial (Fin 7) K)` in seven indeterminates `(a, b, c, d, e, x, y)`. -/
theorem pentagonFiveFlips_ratFunc (K : Type*) [Field K] :
    let ι := algebraMap (MvPolynomial (Fin 7) K) (FractionRing (MvPolynomial (Fin 7) K))
    pentagonFiveFlips (ι (.X 0)) (ι (.X 1)) (ι (.X 2)) (ι (.X 3)) (ι (.X 4))
      (ι (.X 5)) (ι (.X 6)) = (ι (.X 5), ι (.X 6)) := by
  intro ι
  have hinj : Function.Injective ι :=
    IsFractionRing.injective (MvPolynomial (Fin 7) K) (FractionRing (MvPolynomial (Fin 7) K))
  have hx0 : (MvPolynomial.X 5 : MvPolynomial (Fin 7) K) ≠ 0 :=
    coeff_monomial_ne_zero _ (Finsupp.single 5 1) (by simp)
  have hy0 : (MvPolynomial.X 6 : MvPolynomial (Fin 7) K) ≠ 0 :=
    coeff_monomial_ne_zero _ (Finsupp.single 6 1) (by simp)
  have hz0 : (MvPolynomial.X 5 * MvPolynomial.X 3 +
      MvPolynomial.X 2 * MvPolynomial.X 4 : MvPolynomial (Fin 7) K) ≠ 0 := by
    refine coeff_monomial_ne_zero _ (Finsupp.single 5 1 + Finsupp.single 3 1) ?_
    simp [mvX_eq_monomial, MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.coeff_add,
      Finsupp.ext_iff, Fin.forall_fin_succ]
  have hw0 : (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 +
      MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 6 : MvPolynomial (Fin 7) K) ≠ 0 := by
    refine coeff_monomial_ne_zero _
      (Finsupp.single 0 1 + Finsupp.single 5 1 + Finsupp.single 3 1) ?_
    simp [mvX_eq_monomial, MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.coeff_add,
      Finsupp.ext_iff, Fin.forall_fin_succ]
  have hu0 : (MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 6 : MvPolynomial (Fin 7) K) ≠ 0 := by
    refine coeff_monomial_ne_zero _ (Finsupp.single 0 1 + Finsupp.single 2 1) ?_
    simp [mvX_eq_monomial, MvPolynomial.monomial_mul_monomial, AddMonoidAlgebra.coeff_add,
      Finsupp.ext_iff, Fin.forall_fin_succ]
  have hx : ι (.X 5) ≠ 0 := fun h => hx0 (hinj (h.trans (map_zero ι).symm))
  have hy : ι (.X 6) ≠ 0 := fun h => hy0 (hinj (h.trans (map_zero ι).symm))
  have hz : ι (.X 5) * ι (.X 3) + ι (.X 2) * ι (.X 4) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_add]
    exact fun h => hz0 (hinj (h.trans (map_zero ι).symm))
  have hw : ι (.X 0) * ι (.X 5) * ι (.X 3) + ι (.X 0) * ι (.X 2) * ι (.X 4) +
      ι (.X 1) * ι (.X 4) * ι (.X 6) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
    exact fun h => hw0 (hinj (h.trans (map_zero ι).symm))
  have hu : ι (.X 0) * ι (.X 2) + ι (.X 1) * ι (.X 6) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_add]
    exact fun h => hu0 (hinj (h.trans (map_zero ι).symm))
  exact pentagonFiveFlips_eq_self hx hy hz hw hu

private lemma mem_laurent_of_mem {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    {a b c d e x y z : K}
    (hz : z ∈ ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K)) :
    z ∈ Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) :=
  Algebra.subset_adjoin hz

/-- After Step 1 of the pentagon flip sequence, the new diagonal label `z` lies in the
Laurent polynomial subalgebra generated by `a, b, c, d, e, x, y` and their inverses. -/
theorem pentagonStep1_snd_mem_laurent {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    (a b c d e x y : K) :
    (pentagonStep1 a b c d e x y).2 ∈
      Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) := by
  simp only [pentagonStep1_def, ptolemyTransform_def, div_eq_mul_inv]
  refine Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ ?_)
    (Subalgebra.mul_mem _ ?_ ?_)) ?_
  all_goals exact mem_laurent_of_mem (by simp)

/-- After Step 2 of the pentagon flip sequence, the new diagonal label `w` lies in the
Laurent polynomial subalgebra generated by `a, b, c, d, e, x, y` and their inverses. -/
theorem pentagonStep2_fst_mem_laurent {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    (a b c d e x y : K) :
    let p1 := pentagonStep1 a b c d e x y
    (pentagonStep2 a b c d e p1.1 p1.2).1 ∈
      Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) := by
  dsimp only
  have h1 := pentagonStep1_snd_mem_laurent (R := R) a b c d e x y
  simp only [pentagonStep2_def, ptolemyTransform_def, div_eq_mul_inv]
  refine Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ h1)
    (Subalgebra.mul_mem _ ?_ ?_)) ?_
  all_goals exact mem_laurent_of_mem (by simp)

/-- After Step 3 of the pentagon flip sequence, the new diagonal label `u` lies in the
Laurent polynomial subalgebra generated by `a, b, c, d, e, x, y` and their inverses. -/
theorem pentagonStep3_snd_mem_laurent {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    (a b c d e x y : K) :
    let p1 := pentagonStep1 a b c d e x y
    let p2 := pentagonStep2 a b c d e p1.1 p1.2
    (pentagonStep3 a b c d e p2.1 p2.2).2 ∈
      Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) := by
  dsimp only
  by_cases hy : y = 0
  · simp [pentagonStep1_def, pentagonStep2_def, pentagonStep3_def, ptolemyTransform_def, hy]
  by_cases hz : x * d + c * e = 0
  · simp [pentagonStep1_def, pentagonStep2_def, pentagonStep3_def, ptolemyTransform_def, hz]
  by_cases hx : x = 0
  · have h3 :
        (pentagonStep3 a b c d e (pentagonStep2 a b c d e x (ptolemyTransform x c d e y)).1
          (pentagonStep2 a b c d e x (ptolemyTransform x c d e y)).2).2 =
        b * d * y * c⁻¹ * e⁻¹ := by
      simp only [pentagonStep2_def, pentagonStep3_def, ptolemyTransform_def, hx]
      ring_nf
      rw [inv_inv]
      ring
    simp only [pentagonStep1_def]
    rw [h3]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ ?_ ?_) ?_) ?_) ?_
    all_goals exact mem_laurent_of_mem (by simp)
  · rw [pentagonStep3_snd_eq hx hy hz, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ ?_)
      (Subalgebra.mul_mem _ ?_ ?_)) ?_
    all_goals exact mem_laurent_of_mem (by simp)

/-- After Step 4 of the pentagon flip sequence, the restored diagonal label `v = y` lies in the
Laurent polynomial subalgebra generated by `a, b, c, d, e, x, y` and their inverses whenever the
intermediate denominators are nonzero. -/
theorem pentagonStep4_fst_mem_laurent {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    {a b c d e x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0)
    (hw : a * x * d + a * c * e + b * e * y ≠ 0) :
    let p1 := pentagonStep1 a b c d e x y
    let p2 := pentagonStep2 a b c d e p1.1 p1.2
    let p3 := pentagonStep3 a b c d e p2.1 p2.2
    (pentagonStep4 a b c d e p3.1 p3.2).1 ∈
      Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) := by
  dsimp only
  rw [pentagonStep4_fst_eq hx hy hz hw]
  exact mem_laurent_of_mem (by simp)

/-- After Step 5 of the pentagon flip sequence, the restored diagonal label `x` lies in the
Laurent polynomial subalgebra generated by `a, b, c, d, e, x, y` and their inverses whenever all
intermediate denominators are nonzero. -/
theorem pentagonStep5_fst_mem_laurent {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    {a b c d e x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : x * d + c * e ≠ 0)
    (hw : a * x * d + a * c * e + b * e * y ≠ 0) (hu : a * c + b * y ≠ 0) :
    let p1 := pentagonStep1 a b c d e x y
    let p2 := pentagonStep2 a b c d e p1.1 p1.2
    let p3 := pentagonStep3 a b c d e p2.1 p2.2
    let p4 := pentagonStep4 a b c d e p3.1 p3.2
    (pentagonStep5 a b c d e p4.1 p4.2).1 ∈
      Algebra.adjoin R ({a, b, c, d, e, x, y, a⁻¹, b⁻¹, c⁻¹, d⁻¹, e⁻¹, x⁻¹, y⁻¹} : Set K) := by
  dsimp only
  have h5 := pentagonStep5_fst_eq hx hy hz hw hu
  rw [pentagonFiveFlips_def] at h5
  dsimp only at h5
  rw [h5]
  exact mem_laurent_of_mem (by simp)

end RationalAndLaurent

end

end Papers.arxiv_2305_11945
