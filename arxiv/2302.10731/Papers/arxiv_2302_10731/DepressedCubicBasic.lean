module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Algebra.Polynomial.QuadCubicClosed
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Depressed Cubic: Basic API, Derivatives, Inflection, and Monotonicity

This module formalizes the foundational definitions and calculus properties of Section 2 ("The
depressed cubic") of Bauschke, Krishan Lal, and Wang, *Real roots of real cubics and optimization*
(`arXiv:2302.10731v1`, staged `230220.tex`), for `g(z) = z^3 + p*z + q` represented via
`Polynomial.cubicPoly (1 : ℝ) 0 p q` and `Real.depressedCubic p q`.

## Main declarations

* `Papers.arxiv_2302_10731.depressedDelta`, `Papers.arxiv_2302_10731.cardanoUPos`,
  `Papers.arxiv_2302_10731.cardanoUNeg`, `Papers.arxiv_2302_10731.depressedTrigAngle`,
  `Papers.arxiv_2302_10731.depressedTrigRoot`, `Papers.arxiv_2302_10731.primCubeRoot`:
  radicand, Cardano terms, trigonometric root formulas, and primitive cube root of unity.
* `Papers.arxiv_2302_10731.eval_cubicPoly_one_zero`,
  `Papers.arxiv_2302_10731.monic_cubicPoly_one_zero`,
  `Papers.arxiv_2302_10731.cubicPoly_one_zero_ne_zero`,
  `Papers.arxiv_2302_10731.natDegree_cubicPoly_one_zero`,
  `Papers.arxiv_2302_10731.derivative_cubicPoly_one_zero`: helper API for
  `Polynomial.cubicPoly (1 : ℝ) 0 p q`.
* `Papers.arxiv_2302_10731.deriv_depressedCubic`,
  `Papers.arxiv_2302_10731.deriv_deriv_depressedCubic`,
  `Papers.arxiv_2302_10731.strictConcaveOn_depressedCubic_Iic`,
  `Papers.arxiv_2302_10731.strictConvexOn_depressedCubic_Ici`,
  `Papers.arxiv_2302_10731.depressedCubic_inflection_unique`: first and second derivatives and
  unique inflection point at `0`.
* `Papers.arxiv_2302_10731.depressedCubic_of_pos_delta`: unique real root and simple conjugate
  non-real complex roots whenever `0 < depressedDelta p q`.
* `Papers.arxiv_2302_10731.depressedCubic_neg_p_monotonicity`,
  `Papers.arxiv_2302_10731.depressedCubic_neg_p_extrema_mul`: critical points, piecewise
  monotonicity, and critical-value product `g(z_-) * g(z_+) = 4 * Δ`.

## Source correspondence

* `230220.tex` (`arXiv:2302.10731v1`), Section `\label{sec:depcubic}`
  (lines 677–852):
  - Theorem `\label{t:roots}` derivative, concavity/convexity, and inflection claims (lines
    689–700).
  - Case `\label{t:roots1}` monotonicity and `\label{e:221212c}` (lines 704–716).
  - Primitive root identity `\label{e:prim3root}` (lines 828–834).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Polynomial Real Complex

/-! ### Core definitions and basic APIs -/

/-- The depressed cubic radicand `Δ = (p / 3)^3 + (q / 2)^2`. -/
noncomputable def depressedDelta (p q : ℝ) : ℝ :=
  (p / 3) ^ 3 + (q / 2) ^ 2

/-- Definitional expansion of `depressedDelta`. -/
theorem depressedDelta_def (p q : ℝ) :
    depressedDelta p q = (p / 3) ^ 3 + (q / 2) ^ 2 := rfl

@[simp, grind =] theorem depressedDelta_eq_radicand (p q : ℝ) :
    depressedDelta p q = Real.depressedCubicRadicand p q := by
  rw [depressedDelta_def, Real.depressedCubicRadicand_def]
  ring

/-- The positive-radicand Cardano cube-root term `u₊ = (-q / 2 + √Δ)^(1/3)`. -/
noncomputable def cardanoUPos (p q : ℝ) : ℝ :=
  Real.signedCbrt (-q / 2 + √(depressedDelta p q))

/-- Definitional expansion of `cardanoUPos`. -/
theorem cardanoUPos_def (p q : ℝ) :
    cardanoUPos p q = Real.signedCbrt (-q / 2 + √(depressedDelta p q)) := rfl

/-- The negative-radicand Cardano cube-root term `u₋ = (-q / 2 - √Δ)^(1/3)`. -/
noncomputable def cardanoUNeg (p q : ℝ) : ℝ :=
  Real.signedCbrt (-q / 2 - √(depressedDelta p q))

/-- Definitional expansion of `cardanoUNeg`. -/
theorem cardanoUNeg_def (p q : ℝ) :
    cardanoUNeg p q = Real.signedCbrt (-q / 2 - √(depressedDelta p q)) := rfl

@[simp, grind =] theorem cardanoUNeg_add_cardanoUPos (p q : ℝ) :
    cardanoUNeg p q + cardanoUPos p q = Real.cardanoRoot p q := by
  rw [cardanoUNeg_def, cardanoUPos_def, Real.cardanoRoot_def, depressedDelta_eq_radicand, add_comm]

/-- The trigonometric angle `θ = arccos ((-q / 2) / (-p / 3)^(3/2))` in the casus irreducibilis
regime `Δ < 0`. -/
noncomputable def depressedTrigAngle (p q : ℝ) : ℝ :=
  Real.arccos ((-q / 2) / ((-p / 3) ^ ((3 : ℝ) / 2)))

/-- Definitional expansion of `depressedTrigAngle`. -/
theorem depressedTrigAngle_def (p q : ℝ) :
    depressedTrigAngle p q = Real.arccos ((-q / 2) / ((-p / 3) ^ ((3 : ℝ) / 2))) := rfl

/-- The trigonometric root formula `z_k = 2 * (-p / 3)^(1/2) * cos ((θ + 2 * k * π) / 3)` for
`k : ℕ`. -/
noncomputable def depressedTrigRoot (p q : ℝ) (k : ℕ) : ℝ :=
  2 * (-p / 3) ^ ((1 : ℝ) / 2) * Real.cos ((depressedTrigAngle p q + 2 * k * Real.pi) / 3)

/-- Definitional expansion of `depressedTrigRoot`. -/
theorem depressedTrigRoot_def (p q : ℝ) (k : ℕ) :
    depressedTrigRoot p q k =
      2 * (-p / 3) ^ ((1 : ℝ) / 2) * Real.cos ((depressedTrigAngle p q + 2 * k * Real.pi) / 3) :=
  rfl

/-- The primitive third root of unity `ω = -1/2 + i * √3/2`. -/
noncomputable def primCubeRoot : ℂ :=
  -((1 : ℂ) / 2) + Complex.I * (√3 / 2)

/-- Definitional expansion of `primCubeRoot`. -/
theorem primCubeRoot_def :
    primCubeRoot = -((1 : ℂ) / 2) + Complex.I * (√3 / 2) := rfl

/-- Exponential representation `exp (2 * π * i / 3) = -1/2 + i * √3/2`. -/
theorem exp_two_pi_mul_I_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) = primCubeRoot := by
  have harg : (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, primCubeRoot_def]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext
  · simp; norm_num
  · simp

/-- `primCubeRoot` satisfies `ω^3 = 1`. -/
@[simp] theorem primCubeRoot_pow_three : primCubeRoot ^ 3 = 1 := by
  rw [primCubeRoot_def]
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [pow_three, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring_nf
    rw [hsq]
    norm_num
  · simp [pow_three, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring_nf
    rw [show (√3 : ℝ) ^ 3 = √3 ^ 2 * √3 by ring, hsq]
    ring

/-- `primCubeRoot` is distinct from `1`. -/
theorem primCubeRoot_ne_one : primCubeRoot ≠ 1 := by
  intro h
  have him := congr_arg Complex.im h
  rw [primCubeRoot_def] at him
  simp at him

/-- The square of `primCubeRoot` equals its complex conjugate `-1/2 - i * √3/2`. -/
theorem primCubeRoot_sq :
    primCubeRoot ^ 2 = starRingEnd ℂ primCubeRoot := by
  rw [primCubeRoot_def]
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, map_ofNat]
    ring_nf
    rw [hsq]
    norm_num
  · simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, map_ofNat]
    ring

/-- Cyclotomic identity `1 + ω + ω^2 = 0` for `primCubeRoot`. -/
theorem one_add_primCubeRoot_add_sq :
    1 + primCubeRoot + primCubeRoot ^ 2 = 0 := by
  rw [primCubeRoot_sq, primCubeRoot_def]
  apply Complex.ext
  · simp [map_ofNat]
    norm_num
  · simp [map_ofNat]

/-! ### Helper lemmas for depressed `Polynomial.cubicPoly (1 : ℝ) 0 p q` -/

/-- Evaluation of `Polynomial.cubicPoly (1 : ℝ) 0 p q` agrees with `Real.depressedCubic p q`. -/
theorem eval_cubicPoly_one_zero (p q z : ℝ) :
    (cubicPoly (1 : ℝ) 0 p q).eval z = Real.depressedCubic p q z := by
  rw [eval_cubicPoly, evalCubic_apply, Real.depressedCubic_def]
  ring

/-- The depressed cubic polynomial `Polynomial.cubicPoly (1 : ℝ) 0 p q` is monic. -/
theorem monic_cubicPoly_one_zero (p q : ℝ) : (cubicPoly (1 : ℝ) 0 p q).Monic := by
  rw [cubicPoly_def, C_1, one_mul, C_0, zero_mul, add_zero, add_assoc]
  have hdeg : (C p * X + C q).degree < (X ^ 3 : ℝ[X]).degree := by
    calc
      (C p * X + C q).degree ≤ max (C p * X).degree (C q).degree := degree_add_le _ _
      _ ≤ 1 := max_le (degree_C_mul_X_le p) (degree_C_le.trans (by norm_num))
      _ < (3 : ℕ) := by norm_num
      _ = (X ^ 3 : ℝ[X]).degree := by simp
  exact (monic_X_pow 3).add_of_left hdeg

/-- The depressed cubic polynomial `Polynomial.cubicPoly (1 : ℝ) 0 p q` is nonzero. -/
theorem cubicPoly_one_zero_ne_zero (p q : ℝ) : cubicPoly (1 : ℝ) 0 p q ≠ 0 :=
  (monic_cubicPoly_one_zero p q).ne_zero

/-- The depressed cubic polynomial `Polynomial.cubicPoly (1 : ℝ) 0 p q` has degree `3`. -/
theorem natDegree_cubicPoly_one_zero (p q : ℝ) : (cubicPoly (1 : ℝ) 0 p q).natDegree = 3 :=
  natDegree_cubicPoly_of_ne_zero one_ne_zero 0 p q

/-- Explicit formal derivative `(cubicPoly (1 : ℝ) 0 p q).derivative = C 3 * X ^ 2 + C p`. -/
theorem derivative_cubicPoly_one_zero (p q : ℝ) :
    (cubicPoly (1 : ℝ) 0 p q).derivative = C 3 * X ^ 2 + C p := by
  rw [derivative_cubicPoly, quadPoly_def]
  simp

/-! ### Derivatives and unique inflection point -/

/-- Exact derivative of `Real.depressedCubic p q` at `z : ℝ`: `HasDerivAt` form. -/
theorem hasDerivAt_depressedCubic (p q z : ℝ) :
    HasDerivAt (Real.depressedCubic p q) (3 * z ^ 2 + p) z := by
  have hfun : Real.depressedCubic p q = fun x : ℝ ↦ x ^ 3 + p * x + q := by
    funext x
    exact Real.depressedCubic_def p q x
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3 + p * x + q)
      (((3 : ℕ) : ℝ) * z ^ (3 - 1) + p * 1 + 0) z :=
    (((hasDerivAt_pow 3 z).add ((hasDerivAt_id z).const_mul p)).add (hasDerivAt_const z q))
  refine hd.congr_deriv ?_
  ring

/-- First derivative formula `g'(z) = 3 * z^2 + p`. -/
theorem deriv_depressedCubic (p q z : ℝ) :
    deriv (Real.depressedCubic p q) z = 3 * z ^ 2 + p :=
  (hasDerivAt_depressedCubic p q z).deriv

/-- `Real.depressedCubic p q` is differentiable everywhere on `ℝ`. -/
theorem differentiable_depressedCubic (p q : ℝ) :
    Differentiable ℝ (Real.depressedCubic p q) :=
  fun z ↦ (hasDerivAt_depressedCubic p q z).differentiableAt

/-- `Real.depressedCubic p q` is continuous everywhere on `ℝ`. -/
theorem continuous_depressedCubic (p q : ℝ) :
    Continuous (Real.depressedCubic p q) :=
  (differentiable_depressedCubic p q).continuous

/-- Exact second derivative of `Real.depressedCubic p q` at `z : ℝ`: `HasDerivAt` form. -/
theorem hasDerivAt_deriv_depressedCubic (p q z : ℝ) :
    HasDerivAt (deriv (Real.depressedCubic p q)) (6 * z) z := by
  have hfun : deriv (Real.depressedCubic p q) = fun x : ℝ ↦ 3 * x ^ 2 + p := by
    funext x
    exact deriv_depressedCubic p q x
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 + p)
      (3 * (((2 : ℕ) : ℝ) * z ^ (2 - 1)) + 0) z :=
    ((hasDerivAt_pow 2 z).const_mul 3).add (hasDerivAt_const z p)
  refine hd.congr_deriv ?_
  ring

/-- Second derivative formula `g''(z) = 6 * z`. -/
theorem deriv_deriv_depressedCubic (p q z : ℝ) :
    deriv (deriv (Real.depressedCubic p q)) z = 6 * z :=
  (hasDerivAt_deriv_depressedCubic p q z).deriv

/-- `deriv (deriv (Real.depressedCubic p q)) z = 0 ↔ z = 0`. -/
theorem deriv_deriv_depressedCubic_eq_zero_iff (p q z : ℝ) :
    deriv (deriv (Real.depressedCubic p q)) z = 0 ↔ z = 0 := by
  rw [deriv_deriv_depressedCubic]
  constructor <;> intro h <;> linarith

/-- The depressed cubic `g` is strictly concave on `(-∞, 0]`. -/
theorem strictConcaveOn_depressedCubic_Iic (p q : ℝ) :
    StrictConcaveOn ℝ (Set.Iic 0) (Real.depressedCubic p q) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Iic 0)
    (continuous_depressedCubic p q).continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  change deriv (deriv (Real.depressedCubic p q)) x < 0
  rw [deriv_deriv_depressedCubic]
  linarith [Set.mem_Iio.mp hx]

/-- The depressed cubic `g` is strictly convex on `[0, +∞)`. -/
theorem strictConvexOn_depressedCubic_Ici (p q : ℝ) :
    StrictConvexOn ℝ (Set.Ici 0) (Real.depressedCubic p q) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
    (continuous_depressedCubic p q).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  change 0 < deriv (deriv (Real.depressedCubic p q)) x
  rw [deriv_deriv_depressedCubic]
  linarith [Set.mem_Ioi.mp hx]

/-- `0` is the unique inflection point of `g`: `c = 0` is the unique threshold such that `g`
is strictly concave on `(-∞, c]` and strictly convex on `[c, +∞)`. -/
theorem depressedCubic_inflection_unique (p q c : ℝ) :
    (StrictConcaveOn ℝ (Set.Iic c) (Real.depressedCubic p q) ∧
      StrictConvexOn ℝ (Set.Ici c) (Real.depressedCubic p q)) ↔ c = 0 := by
  constructor
  · rintro ⟨hconc, hconv⟩
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · have h1 := hconv.2 Set.self_mem_Ici (show (0 : ℝ) ∈ Set.Ici c from hlt.le) hlt.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have h2 := (strictConcaveOn_depressedCubic_Iic p q).2
        (show c ∈ Set.Iic 0 from hlt.le) Set.self_mem_Iic hlt.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      linarith
    · rfl
    · have h1 := hconc.2 (show (0 : ℝ) ∈ Set.Iic c from hgt.le) Set.self_mem_Iic hgt.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have h2 := (strictConvexOn_depressedCubic_Ici p q).2
        Set.self_mem_Ici (show c ∈ Set.Ici 0 from hgt.le) hgt.ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      linarith
  · rintro rfl
    exact ⟨strictConcaveOn_depressedCubic_Iic p q, strictConvexOn_depressedCubic_Ici p q⟩

/-! ### Complex root factorization in the positive-radicand regime -/

private lemma cardanoU_prod_eq {p q : ℝ} (hΔ : 0 ≤ depressedDelta p q) :
    cardanoUNeg p q * cardanoUPos p q = -p / 3 := by
  have hs2 : √(depressedDelta p q) ^ 2 = depressedDelta p q := Real.sq_sqrt hΔ
  have hmul : (-q / 2 - √(depressedDelta p q)) * (-q / 2 + √(depressedDelta p q)) =
      (-p / 3) ^ 3 := by
    calc
      (-q / 2 - √(depressedDelta p q)) * (-q / 2 + √(depressedDelta p q))
          = q ^ 2 / 4 - √(depressedDelta p q) ^ 2 := by ring
      _ = q ^ 2 / 4 - ((p / 3) ^ 3 + (q / 2) ^ 2) := by rw [hs2, depressedDelta_def]
      _ = (-p / 3) ^ 3 := by ring
  rw [cardanoUNeg_def, cardanoUPos_def, ← Real.signedCbrt_mul, hmul, Real.signedCbrt_cube]

private lemma cardanoU_cube_sum {p q : ℝ} :
    cardanoUNeg p q ^ 3 + cardanoUPos p q ^ 3 = -q := by
  rw [cardanoUNeg_def, cardanoUPos_def, Real.signedCbrt_pow_three, Real.signedCbrt_pow_three]
  ring

private lemma cubicPoly_one_zero_map_eq_linear_prod_of_nonneg_delta {p q : ℝ}
    (hΔ : 0 ≤ depressedDelta p q) :
    (cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ) =
      (X - C ((cardanoUNeg p q + cardanoUPos p q : ℝ) : ℂ)) *
        (X - C (-((cardanoUNeg p q + cardanoUPos p q : ℝ) : ℂ) / 2 +
          Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((cardanoUNeg p q - cardanoUPos p q : ℝ) : ℂ))) *
        (X - C (-((cardanoUNeg p q + cardanoUPos p q : ℝ) : ℂ) / 2 -
          Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((cardanoUNeg p q - cardanoUPos p q : ℝ) : ℂ))) := by
  set u := cardanoUNeg p q
  set v := cardanoUPos p q
  have huv : u * v = -p / 3 := cardanoU_prod_eq hΔ
  have hsum : u ^ 3 + v ^ 3 = -q := cardanoU_cube_sum
  have hp_eq : p = -3 * (u * v) := by linarith
  have hq_eq : q = -(u ^ 3 + v ^ 3) := by linarith
  have hc2 : (Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((u - v : ℝ) : ℂ)) ^ 2 =
      -(((3 : ℝ) / 4 * (u - v) ^ 2 : ℝ) : ℂ) := by
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((u - v : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * (((√3 : ℝ) ^ 2 / 4 * (u - v) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      _ = (-1) * (((3 : ℝ) / 4 * (u - v) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq3]
      _ = -(((3 : ℝ) / 4 * (u - v) ^ 2 : ℝ) : ℂ) := by ring
  set a : ℂ := -((u + v : ℝ) : ℂ) / 2
  set b : ℂ := Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((u - v : ℝ) : ℂ)
  have hquad : (X - C (a + b)) * (X - C (a - b)) =
      X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2) := by
    rw [show (X - C (a + b)) * (X - C (a - b)) =
        X ^ 2 - (C (a + b) + C (a - b)) * X + C (a + b) * C (a - b) by ring]
    rw [← C_add, ← C_mul]
    congr 2 <;> ring_nf
  have hcoeff1 : -((u + v : ℝ) : ℂ) - 2 * a = 0 := by dsimp [a]; ring
  have hcoeff2 : a ^ 2 - b ^ 2 + 2 * ((u + v : ℝ) : ℂ) * a =
      ((-(3 * (u * v)) : ℝ) : ℂ) := by
    dsimp [a, b]
    rw [hc2]
    push_cast
    ring
  have hcoeff0 : -((u + v : ℝ) : ℂ) * (a ^ 2 - b ^ 2) =
      ((-(u ^ 3 + v ^ 3) : ℝ) : ℂ) := by
    dsimp [a, b]
    rw [hc2]
    push_cast
    ring
  have hprod :
      (X - C ((u + v : ℝ) : ℂ)) * (X - C (a + b)) * (X - C (a - b)) =
        X ^ 3 + C ((algebraMap ℝ ℂ) (-3 * (u * v))) * X +
          C ((algebraMap ℝ ℂ) (-(u ^ 3 + v ^ 3))) := by
    rw [mul_assoc, hquad]
    have hexp :
        (X - C ((u + v : ℝ) : ℂ)) * (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2)) =
          X ^ 3 + C (-((u + v : ℝ) : ℂ) - 2 * a) * X ^ 2 +
            C (a ^ 2 - b ^ 2 + 2 * ((u + v : ℝ) : ℂ) * a) * X +
            C (-((u + v : ℝ) : ℂ) * (a ^ 2 - b ^ 2)) := by
      simp only [C_sub, C_add, C_mul, C_neg]
      ring
    rw [hexp, hcoeff1, hcoeff2, hcoeff0]
    simp
  rw [cubicPoly_def, C_1, one_mul, C_0, zero_mul, add_zero]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rw [hp_eq, hq_eq]
  exact hprod.symm

/-- Whenever `0 < depressedDelta p q`, the depressed cubic `g` has a unique real root
`r = u_- + u_+` (which is simple) and a conjugate pair of simple nonreal complex roots
`-(u_- + u_+) / 2 ± i * (√3 / 2) * (u_- - u_+)`. -/
theorem depressedCubic_of_pos_delta {p q : ℝ} (hΔ : 0 < depressedDelta p q) :
    let uNeg := cardanoUNeg p q
    let uPos := cardanoUPos p q
    let r := uNeg + uPos
    let c₁ : ℂ := -((r : ℂ) / 2) + Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    let c₂ : ℂ := -((r : ℂ) / 2) - Complex.I * (√3 / 2 : ℂ) * (uNeg - uPos : ℂ)
    (∀ z : ℝ, Real.depressedCubic p q z = 0 ↔ z = r) ∧
      (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r = 1 ∧
      deriv (Real.depressedCubic p q) r ≠ 0 ∧
      c₁.im ≠ 0 ∧ c₂.im ≠ 0 ∧ starRingEnd ℂ c₁ = c₂ ∧ c₁ ≠ c₂ ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 ∧
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
  intro uNeg uPos r c₁ c₂
  have hdisc : Real.depressedCubicDiscriminant p q < 0 := by
    have hR := Real.depressedCubicRadicand_eq_neg_discriminant_div p q
    rw [← depressedDelta_eq_radicand] at hR
    linarith
  have huniq : ∀ z : ℝ, Real.depressedCubic p q z = 0 ↔ z = r := by
    intro z
    have h := Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hdisc z
    simpa [r, uNeg, uPos, cardanoUNeg_add_cardanoUPos] using h
  have hsqrtΔ : 0 < √(depressedDelta p q) := Real.sqrt_pos.mpr hΔ
  have hu_lt : uNeg < uPos := by
    rw [show uNeg = cardanoUNeg p q from rfl, show uPos = cardanoUPos p q from rfl,
      cardanoUNeg_def, cardanoUPos_def, Real.signedCbrt_lt_signedCbrt_iff]
    linarith
  have hudiff : uNeg - uPos ≠ 0 := sub_ne_zero.mpr hu_lt.ne
  have hc₁_im : c₁.im ≠ 0 := by
    have him : c₁.im = (√3 / 2) * (uNeg - uPos) := by
      simp [c₁, Complex.add_im, Complex.mul_im]
    rw [him]
    have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_ne_zero (by positivity) hudiff
  have hc₂_im : c₂.im ≠ 0 := by
    have him : c₂.im = -(√3 / 2) * (uNeg - uPos) := by
      simp [c₂, Complex.sub_im, Complex.mul_im]
    rw [him]
    have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_ne_zero (by linarith) hudiff
  have hconj : starRingEnd ℂ c₁ = c₂ := by
    apply Complex.ext
    · simp [c₁, c₂, map_ofNat]
    · simp [c₁, c₂, map_ofNat]
  have hc₁_ne_c₂ : c₁ ≠ c₂ := by
    intro h
    have him := congr_arg Complex.im h
    have him1 : c₁.im = (√3 / 2) * (uNeg - uPos) := by
      simp [c₁, Complex.add_im, Complex.mul_im]
    have him2 : c₂.im = -(√3 / 2) * (uNeg - uPos) := by
      simp [c₂, Complex.sub_im, Complex.mul_im]
    rw [him1, him2] at him
    have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have : (√3 / 2) * (uNeg - uPos) = 0 := by linarith
    exact hc₁_im (him1.trans this)
  have hr_ne_c₁ : (r : ℂ) ≠ c₁ := by
    intro h
    have := congr_arg Complex.im h
    simp at this
    exact hc₁_im this.symm
  have hr_ne_c₂ : (r : ℂ) ≠ c₂ := by
    intro h
    have := congr_arg Complex.im h
    simp at this
    exact hc₂_im this.symm
  have hfacC : (cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ) =
      (X - C (r : ℂ)) * (X - C c₁) * (X - C c₂) := by
    have hf := cubicPoly_one_zero_map_eq_linear_prod_of_nonneg_delta hΔ.le
    have h1 : -((cardanoUNeg p q + cardanoUPos p q : ℝ) : ℂ) / 2 +
        Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((cardanoUNeg p q - cardanoUPos p q : ℝ) : ℂ) = c₁ := by
      simp only [c₁, r, uNeg, uPos]
      push_cast
      ring
    have h2 : -((cardanoUNeg p q + cardanoUPos p q : ℝ) : ℂ) / 2 -
        Complex.I * ((√3 : ℝ) / 2 : ℂ) * ((cardanoUNeg p q - cardanoUPos p q : ℝ) : ℂ) = c₂ := by
      simp only [c₂, r, uNeg, uPos]
      push_cast
      ring
    rw [hf, h1, h2]
  have hrootsC : ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), c₁, c₂} := by
    rw [hfacC]
    have h12 : (X - C (r : ℂ)) * (X - C c₁) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero h12 (X_sub_C_ne_zero _)), roots_mul h12,
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    ext z
    simp [Multiset.count_cons]
  have hmultC_r :
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 := by
    rw [← count_roots, hrootsC]
    simp [hr_ne_c₁, hr_ne_c₂]
  have hmultC_c₁ :
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₁ = 1 := by
    rw [← count_roots, hrootsC]
    simp [hr_ne_c₁.symm, hc₁_ne_c₂]
  have hmultC_c₂ :
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity c₂ = 1 := by
    rw [← count_roots, hrootsC]
    simp [hr_ne_c₂.symm, hc₁_ne_c₂.symm]
  have hmultR_r : (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r = 1 := by
    have hmap := eq_rootMultiplicity_map (p := cubicPoly (1 : ℝ) 0 p q)
      (f := algebraMap ℝ ℂ) Complex.ofReal_injective r
    change (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r =
      ((cubicPoly (1 : ℝ) 0 p q).map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) at hmap
    rw [hmap, hmultC_r]
  have hderiv_r : deriv (Real.depressedCubic p q) r ≠ 0 := by
    intro hdr
    have hr_isRoot : (cubicPoly (1 : ℝ) 0 p q).IsRoot r := by
      rw [IsRoot, eval_cubicPoly_one_zero]
      exact (huniq r).mpr rfl
    have hdrv_isRoot : (cubicPoly (1 : ℝ) 0 p q).derivative.IsRoot r := by
      rw [IsRoot, derivative_cubicPoly_one_zero]
      simpa [deriv_depressedCubic] using hdr
    have hgt1 : 1 < (cubicPoly (1 : ℝ) 0 p q).rootMultiplicity r :=
      (one_lt_rootMultiplicity_iff_isRoot (cubicPoly_one_zero_ne_zero p q)).mpr
        ⟨hr_isRoot, hdrv_isRoot⟩
    omega
  exact ⟨huniq, hmultR_r, hderiv_r, hc₁_im, hc₂_im, hconj, hc₁_ne_c₂, hrootsC,
    hmultC_r, hmultC_c₁, hmultC_c₂⟩

/-! ### Case 1 (`p < 0`): monotonicity and extrema product -/

section CaseNegP

/-- When `p < 0`, the critical points `z_- = -√(-p/3)` and `z_+ = √(-p/3)` satisfy
`z_- < z_+`, and are the two distinct simple roots of `g'`, while `g` is strictly
increasing on `(-∞, z_-]`, strictly decreasing on `[z_-, z_+]`, and strictly increasing on
`[z_+, +∞)`. -/
theorem depressedCubic_neg_p_monotonicity {p : ℝ} (hp : p < 0) (q : ℝ) :
    let zNeg := -√(-p / 3)
    let zPos := √(-p / 3)
    zNeg < zPos ∧
      (∀ z : ℝ, deriv (Real.depressedCubic p q) z = 0 ↔ z = zNeg ∨ z = zPos) ∧
      (cubicPoly (1 : ℝ) 0 p q).derivative.rootMultiplicity zNeg = 1 ∧
      (cubicPoly (1 : ℝ) 0 p q).derivative.rootMultiplicity zPos = 1 ∧
      StrictMonoOn (Real.depressedCubic p q) (Set.Iic zNeg) ∧
      StrictAntiOn (Real.depressedCubic p q) (Set.Icc zNeg zPos) ∧
      StrictMonoOn (Real.depressedCubic p q) (Set.Ici zPos) := by
  intro zNeg zPos
  have ha : 0 < -p / 3 := by linarith
  have hs : 0 < √(-p / 3) := Real.sqrt_pos.mpr ha
  have hs2 : √(-p / 3) ^ 2 = -p / 3 := Real.sq_sqrt ha.le
  have hz_lt : zNeg < zPos := by dsimp [zNeg, zPos]; linarith
  have hderiv_iff : ∀ z : ℝ, deriv (Real.depressedCubic p q) z = 0 ↔ z = zNeg ∨ z = zPos := by
    intro z
    rw [deriv_depressedCubic]
    have hfac : 3 * z ^ 2 + p = 3 * (z - zNeg) * (z - zPos) := by
      dsimp [zNeg, zPos]
      calc
        3 * z ^ 2 + p = 3 * (z ^ 2 - (-p / 3)) := by ring
        _ = 3 * (z ^ 2 - √(-p / 3) ^ 2) := by rw [hs2]
        _ = 3 * (z - -√(-p / 3)) * (z - √(-p / 3)) := by ring
    rw [hfac]
    constructor
    · intro h
      have h' : (z - zNeg) * (z - zPos) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (rfl | rfl) <;> ring
  have hder_fac : (cubicPoly (1 : ℝ) 0 p q).derivative =
      C 3 * (X - C zNeg) * (X - C zPos) := by
    rw [derivative_cubicPoly_one_zero]
    have hexp : C 3 * (X - C zNeg) * (X - C zPos) =
        C 3 * X ^ 2 - C (3 * (zNeg + zPos)) * X + C (3 * (zNeg * zPos)) := by
      simp only [C_add, C_mul]
      ring
    have hz_sum : zNeg + zPos = 0 := by dsimp [zNeg, zPos]; ring
    have hz_mul : 3 * (zNeg * zPos) = p := by
      dsimp [zNeg, zPos]
      calc
        3 * (-√(-p / 3) * √(-p / 3)) = -3 * (√(-p / 3) ^ 2) := by ring
        _ = -3 * (-p / 3) := by rw [hs2]
        _ = p := by ring
    rw [hexp, hz_sum, mul_zero, map_zero, zero_mul, sub_zero, hz_mul]
  have hder_roots : (cubicPoly (1 : ℝ) 0 p q).derivative.roots = {zNeg, zPos} := by
    rw [hder_fac]
    have h12 : C (3 : ℝ) * (X - C zNeg) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_sub_C_ne_zero _)
    rw [roots_mul (mul_ne_zero h12 (X_sub_C_ne_zero _)),
      roots_mul h12, roots_C, roots_X_sub_C, roots_X_sub_C]
    simp
  have hmult_neg : (cubicPoly (1 : ℝ) 0 p q).derivative.rootMultiplicity zNeg = 1 := by
    rw [← count_roots, hder_roots]
    simp [hz_lt.ne]
  have hmult_pos : (cubicPoly (1 : ℝ) 0 p q).derivative.rootMultiplicity zPos = 1 := by
    rw [← count_roots, hder_roots]
    simp [hz_lt.ne']
  have hmono_left : StrictMonoOn (Real.depressedCubic p q) (Set.Iic zNeg) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic zNeg)
      (continuous_depressedCubic p q).continuousOn ?_
    intro x hx
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [deriv_depressedCubic]
    have hsq : zPos ^ 2 < x ^ 2 := by
      have hx_neg : x < 0 := hx.trans (by dsimp [zNeg]; linarith)
      have hneg : zPos < -x := by dsimp [zNeg, zPos] at *; linarith
      nlinarith
    have hzp2 : zPos ^ 2 = -p / 3 := hs2
    linarith
  have hanti_mid : StrictAntiOn (Real.depressedCubic p q) (Set.Icc zNeg zPos) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc zNeg zPos)
      (continuous_depressedCubic p q).continuousOn ?_
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    rw [deriv_depressedCubic]
    have hsq : x ^ 2 < zPos ^ 2 := by
      have h1 : -zPos < x := by dsimp [zNeg, zPos] at *; linarith
      have h2 : x < zPos := hx.2
      nlinarith
    have hzp2 : zPos ^ 2 = -p / 3 := hs2
    linarith
  have hmono_right : StrictMonoOn (Real.depressedCubic p q) (Set.Ici zPos) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici zPos)
      (continuous_depressedCubic p q).continuousOn ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [deriv_depressedCubic]
    have hsq : zPos ^ 2 < x ^ 2 := by nlinarith
    have hzp2 : zPos ^ 2 = -p / 3 := hs2
    linarith
  exact ⟨hz_lt, hderiv_iff, hmult_neg, hmult_pos, hmono_left, hanti_mid, hmono_right⟩

/-- Product of critical values `g(z_-) * g(z_+) = 4 * Δ` for `p ≤ 0`. -/
theorem depressedCubic_neg_p_extrema_mul {p : ℝ} (hp : p ≤ 0) (q : ℝ) :
    Real.depressedCubic p q (-√(-p / 3)) * Real.depressedCubic p q (√(-p / 3)) =
      4 * depressedDelta p q := by
  have ha : 0 ≤ -p / 3 := by linarith
  set s := √(-p / 3)
  have hs2 : s ^ 2 = -p / 3 := Real.sq_sqrt ha
  rw [Real.depressedCubic_def, Real.depressedCubic_def, depressedDelta_def]
  calc
    ((-s) ^ 3 + p * (-s) + q) * (s ^ 3 + p * s + q)
        = q ^ 2 - s ^ 2 * (s ^ 2 + p) ^ 2 := by ring
    _ = q ^ 2 - (-p / 3) * (-p / 3 + p) ^ 2 := by rw [hs2]
    _ = 4 * ((p / 3) ^ 3 + (q / 2) ^ 2) := by ring

end CaseNegP

end Papers.arxiv_2302_10731

end
