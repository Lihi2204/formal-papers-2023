module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Aykut Has, Beyhan
   Yilmaz, "A non-Newtonian approach in differential geometry of curves: multiplicative
   rectifying curves", arXiv:2307.16782 (arXiv:2307.16782v1), https://arxiv.org/abs/2307.16782.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.NonNewtonian.Arithmetic
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Multiplicative Calculus and Multiplicative Euclidean Space

This file formalizes the foundations of multiplicative real arithmetic, multiplicative calculus,
multiplicative Euclidean $n$-space, and multiplicative vector calculus along curves from
`arXiv:2307.16782v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MulReal`, `mulOfReal`, `mulLog`, `ofPosReal`, `mulSqrt`: the multiplicative real field
  $\mathbb{R}_*$ realized via `NonNewtonianReal NonNewtonianReal.expGenerator`, its order-ring
  isomorphisms with $\mathbb{R}$, and explicit positive-real coordinate formulas.
* `mulCos`, `mulSin`, `mulArccos`, `mulTan`, `mulSec`, `mulArctan`: multiplicative trigonometric
  and inverse trigonometric functions with Pythagorean and inverse identities.
* `HasMulDerivAt`, `mulDeriv`, `MulDifferentiableAt`, `iteratedMulDeriv`, `MulContDiffOn`,
  `mulIntegral`: multiplicative derivative, classical limit and logarithmic derivative
  characterizations, differentiation rules, higher derivatives, and the multiplicative integral with
  its change-of-variables formula and fundamental theorems of multiplicative calculus.
* `MulEuclideanSpace`, `toEuclidean`, `ofEuclidean`, `mulStdBasis`, `mulBasisFun`, `mulInner`,
  `IsMulOrthogonal`, `mulNorm`, `IsMulUnitary`, `mulAngle`, `mulCross`, `IsMulCollinear`,
  `mulLine`, `mulPlane`, `mulSphere`, `unitMulSphere2`, `IsProperMulRigidMotion`: the
  multiplicative Euclidean $n$-space $\mathbb{E}_*^n$, its inner product, norm, angle,
  $3$-dimensional cross product, affine subspaces, spheres, and proper rigid motions.
* `HasMulVecDerivAt`, `mulVecDeriv`, `MulVecContDiffOn`, `hasMulDerivAt_mulInner`,
  `hasMulVecDerivAt_mulCross`, `introPlanarMulCircle`: multiplicative calculus for vector-valued
  curves and the unit-speed multiplicative planar circle benchmark.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * `\label{intro}` (planar circle example): `introPlanarMulCircle`,
    `range_introPlanarMulCircle`, `mulNorm_mulVecDeriv_introPlanarMulCircle`.
  * `\label{sec2}`: `MulReal`, `mulOfReal`, `mulLog`, `ofPosReal`, `mulSqrt`, `val_abs_eq_ite`,
    `HasMulDerivAt`, `hasMulDerivAt_iff_tendsto_classical`,
    `hasMulDerivAt_of_hasDerivAt_log_val`, `iteratedMulDeriv`, `mulIntegral`, `val_mulIntegral`,
    `MulEuclideanSpace`, `mulStdBasis`, `mulInner`, `IsMulOrthogonal`, `mulNorm`, `IsMulUnitary`,
    `mulCos`, `mulArccos`, `mulAngle`, `mulCross`, `mulCross_eq_zero_iff_collinear`, `mulLine`,
    `mulPlane`, `mulSphere`.
  * `\label{sec3}`, `\label{metric}`: `HasMulVecDerivAt`, `mulVecDeriv`, `MulVecContDiffOn`,
    `hasMulDerivAt_mulInner`, `mulDeriv_mulInner`, `IsProperMulRigidMotion`.
  * Section 4 preliminaries (`\tan_*`, `\sec_*`): `mulTan`, `mulSec`, `mulArctan`,
    `mulSec_sq_eq_one_add_mulTan_sq`, `hasMulDerivAt_mulSec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16782

open PaperLib Filter Matrix WithLp
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### 1. Multiplicative Real Field `MulReal` -/

section MulRealSection

/-- The multiplicative real field $\mathbb{R}_*$ of positive real numbers equipped with
exponential-generated non-Newtonian arithmetic. -/
abbrev MulReal : Type := NonNewtonianReal NonNewtonianReal.expGenerator
/-- Embed a classical real number $x \in \mathbb{R}$ into $\mathbb{R}_*$ via $x \mapsto e^x$. -/
noncomputable def mulOfReal (x : ℝ) : MulReal :=
  NonNewtonianReal.ofReal NonNewtonianReal.expGenerator x
theorem mulOfReal_def (x : ℝ) :
    mulOfReal x = NonNewtonianReal.ofReal NonNewtonianReal.expGenerator x := rfl
/-- Project an element $a \in \mathbb{R}_*$ to $\mathbb{R}$ via $a \mapsto \log a$. -/
noncomputable def mulLog (a : MulReal) : ℝ := a.toReal
theorem mulLog_def (a : MulReal) : mulLog a = a.toReal := rfl
/-- Construct an element of $\mathbb{R}_*$ from a classical positive real number $r > 0$. -/
noncomputable def ofPosReal (r : ℝ) (hr : 0 < r) : MulReal := ⟨r, Real.log r, Real.exp_log hr⟩
theorem ofPosReal_def (r : ℝ) (hr : 0 < r) :
    ofPosReal r hr = ⟨r, Real.log r, Real.exp_log hr⟩ := rfl
/-- Canonical ring isomorphism `MulReal ≃+* ℝ` given by `mulLog` and `mulOfReal`. -/
noncomputable def mulLogRingEquiv : MulReal ≃+* ℝ :=
  NonNewtonianReal.equivRealRingEquiv NonNewtonianReal.expGenerator
/-- Canonical order-ring isomorphism `MulReal ≃+*o ℝ`. -/
noncomputable def mulLogOrderRingIso : MulReal ≃+*o ℝ :=
  NonNewtonianReal.toRealOrderRingIso NonNewtonianReal.expGenerator

@[simp] theorem mulLog_mulOfReal (x : ℝ) : mulLog (mulOfReal x) = x :=
  NonNewtonianReal.toReal_ofReal _ x
@[simp] theorem mulOfReal_mulLog (a : MulReal) : mulOfReal (mulLog a) = a :=
  NonNewtonianReal.ofReal_toReal a
theorem val_mulOfReal (x : ℝ) : (mulOfReal x).val = Real.exp x := rfl
theorem mulOfReal_mulLog_val (a : MulReal) : (mulOfReal (mulLog a)).val = a.val := by
  rw [mulOfReal_mulLog]
theorem exp_mulLog (a : MulReal) : Real.exp (mulLog a) = a.val :=
  (NonNewtonianReal.val_expGenerator a).symm
theorem val_ofPosReal (r : ℝ) (hr : 0 < r) : (ofPosReal r hr).val = r := rfl
@[simp] theorem mulLog_ofPosReal (r : ℝ) (hr : 0 < r) : mulLog (ofPosReal r hr) = Real.log r := by
  rw [mulLog_def, NonNewtonianReal.toReal_expGenerator, val_ofPosReal]
theorem ofPosReal_eq_mulOfReal (r : ℝ) (hr : 0 < r) : ofPosReal r hr = mulOfReal (Real.log r) := by
  ext; rw [val_ofPosReal, val_mulOfReal, Real.exp_log hr]
theorem val_pos (a : MulReal) : 0 < a.val := NonNewtonianReal.val_pos_expGenerator a
theorem mulLog_eq_log_val (a : MulReal) : mulLog a = Real.log a.val :=
  NonNewtonianReal.toReal_expGenerator a
theorem mulOfReal_log_val (a : MulReal) : mulOfReal (Real.log a.val) = a := by
  rw [← mulLog_eq_log_val, mulOfReal_mulLog]
theorem mulLog_injective : Function.Injective mulLog := NonNewtonianReal.toReal_injective _
@[simp] theorem mulLog_inj {a b : MulReal} : mulLog a = mulLog b ↔ a = b := mulLog_injective.eq_iff
theorem mulOfReal_injective : Function.Injective mulOfReal := NonNewtonianReal.ofReal_injective _
@[simp] theorem mulOfReal_inj {x y : ℝ} : mulOfReal x = mulOfReal y ↔ x = y :=
  mulOfReal_injective.eq_iff

@[simp] theorem mulLog_zero : mulLog 0 = 0 := NonNewtonianReal.toReal_zero _
@[simp] theorem mulLog_one : mulLog 1 = 1 := NonNewtonianReal.toReal_one _
theorem val_zero : (0 : MulReal).val = 1 := NonNewtonianReal.expGenerator_zero_val
theorem val_one : (1 : MulReal).val = Real.exp 1 := by rw [← exp_mulLog, mulLog_one]
theorem val_neg_one : (-1 : MulReal).val = Real.exp (-1) := by
  rw [← exp_mulLog, mulLog_def, NonNewtonianReal.toReal_neg, NonNewtonianReal.toReal_one]

@[simp] theorem mulLog_add (a b : MulReal) : mulLog (a + b) = mulLog a + mulLog b :=
  NonNewtonianReal.toReal_add a b
@[simp] theorem mulLog_sub (a b : MulReal) : mulLog (a - b) = mulLog a - mulLog b :=
  NonNewtonianReal.toReal_sub a b
@[simp] theorem mulLog_neg (a : MulReal) : mulLog (-a) = -mulLog a := NonNewtonianReal.toReal_neg a
@[simp] theorem mulLog_mul (a b : MulReal) : mulLog (a * b) = mulLog a * mulLog b :=
  NonNewtonianReal.toReal_mul a b
@[simp] theorem mulLog_inv (a : MulReal) : mulLog a⁻¹ = (mulLog a)⁻¹ :=
  NonNewtonianReal.toReal_inv a
@[simp] theorem mulLog_div (a b : MulReal) : mulLog (a / b) = mulLog a / mulLog b :=
  NonNewtonianReal.toReal_div a b
@[simp] theorem mulLog_pow (a : MulReal) (n : ℕ) : mulLog (a ^ n) = mulLog a ^ n :=
  NonNewtonianReal.toReal_pow a n
@[simp] theorem mulLog_abs (a : MulReal) : mulLog |a| = |mulLog a| := NonNewtonianReal.toReal_abs a
@[simp] theorem mulLog_le_iff {a b : MulReal} : mulLog a ≤ mulLog b ↔ a ≤ b := Iff.rfl
@[simp] theorem mulLog_lt_iff {a b : MulReal} : mulLog a < mulLog b ↔ a < b := Iff.rfl

@[simp] theorem mulOfReal_zero : mulOfReal 0 = 0 := rfl
@[simp] theorem mulOfReal_one : mulOfReal 1 = 1 := rfl
@[simp] theorem mulOfReal_add (x y : ℝ) : mulOfReal (x + y) = mulOfReal x + mulOfReal y := by
  rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_sub (x y : ℝ) : mulOfReal (x - y) = mulOfReal x - mulOfReal y := by
  rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_neg (x : ℝ) : mulOfReal (-x) = -mulOfReal x := by rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_mul (x y : ℝ) : mulOfReal (x * y) = mulOfReal x * mulOfReal y := by
  rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_inv (x : ℝ) : mulOfReal x⁻¹ = (mulOfReal x)⁻¹ := by
  rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_div (x y : ℝ) : mulOfReal (x / y) = mulOfReal x / mulOfReal y := by
  rw [← mulLog_inj]; simp
@[simp] theorem mulOfReal_pow (x : ℝ) (n : ℕ) : mulOfReal (x ^ n) = mulOfReal x ^ n := by
  rw [← mulLog_inj]; simp

theorem val_add_eq_exp (a b : MulReal) :
    (a + b).val = Real.exp (Real.log a.val + Real.log b.val) := by
  rw [← exp_mulLog, mulLog_add, mulLog_eq_log_val, mulLog_eq_log_val]
theorem val_add (a b : MulReal) : (a + b).val = a.val * b.val :=
  NonNewtonianReal.expGenerator_add_val a b
theorem val_sub_eq_exp (a b : MulReal) :
    (a - b).val = Real.exp (Real.log a.val - Real.log b.val) := by
  rw [← exp_mulLog, mulLog_sub, mulLog_eq_log_val, mulLog_eq_log_val]
theorem val_sub (a b : MulReal) : (a - b).val = a.val / b.val := by
  rw [val_sub_eq_exp, Real.exp_sub, Real.exp_log (val_pos a), Real.exp_log (val_pos b)]
theorem val_neg (a : MulReal) : (-a).val = (a.val)⁻¹ := by
  rw [← exp_mulLog, mulLog_neg, mulLog_eq_log_val, Real.exp_neg, Real.exp_log (val_pos a)]
theorem val_mul_eq_exp (a b : MulReal) :
    (a * b).val = Real.exp (Real.log a.val * Real.log b.val) := by
  rw [← exp_mulLog, mulLog_mul, mulLog_eq_log_val, mulLog_eq_log_val]
theorem val_div_eq_exp (a b : MulReal) :
    (a / b).val = Real.exp (Real.log a.val / Real.log b.val) := by
  rw [← exp_mulLog, mulLog_div, mulLog_eq_log_val, mulLog_eq_log_val]
theorem ne_zero_iff_val_ne_one (b : MulReal) : b ≠ 0 ↔ b.val ≠ 1 := by
  rw [ne_eq, ne_eq, ← mulLog_inj, mulLog_zero, ← Real.exp_injective.eq_iff, Real.exp_zero,
    exp_mulLog]

/-- The multiplicative square root $a^{\frac{1}{2}_*} = e^{\sqrt{\log a}}$ on `MulReal`. -/
noncomputable def mulSqrt (a : MulReal) : MulReal := a.nnSqrt
theorem mulSqrt_def (a : MulReal) : mulSqrt a = a.nnSqrt := rfl
@[simp] theorem mulLog_mulSqrt (a : MulReal) : mulLog (mulSqrt a) = Real.sqrt (mulLog a) :=
  NonNewtonianReal.toReal_nnSqrt a
@[simp] theorem mulSqrt_mulOfReal (x : ℝ) : mulSqrt (mulOfReal x) = mulOfReal (Real.sqrt x) :=
  NonNewtonianReal.nnSqrt_ofReal _ x
@[simp] theorem mulSqrt_zero : mulSqrt 0 = 0 := NonNewtonianReal.nnSqrt_zero _
@[simp] theorem mulSqrt_one : mulSqrt 1 = 1 := NonNewtonianReal.nnSqrt_one _
@[simp] theorem mulSqrt_sq (a : MulReal) : mulSqrt (a ^ 2) = |a| := by
  rw [← mulLog_inj, mulLog_mulSqrt, mulLog_pow, Real.sqrt_sq_eq_abs, mulLog_abs]
@[simp] theorem sq_mulSqrt {a : MulReal} (ha : 0 ≤ a) : mulSqrt a ^ 2 = a :=
  NonNewtonianReal.sq_nnSqrt ha
@[simp] theorem mulSqrt_nonneg (a : MulReal) : 0 ≤ mulSqrt a := NonNewtonianReal.nnSqrt_nonneg a

/-- Piecewise classical formula for the multiplicative absolute value $|a|_*$. -/
theorem val_abs_eq_ite (a : MulReal) : |a|.val = if 1 ≤ a.val then a.val else 1 / a.val := by
  have h1 : (1 : ℝ) ≤ a.val ↔ (0 : MulReal) ≤ a := by
    rw [← mulLog_le_iff, mulLog_zero, mulLog_eq_log_val]
    exact (Real.log_nonneg_iff (val_pos a)).symm
  split_ifs with h
  · rw [abs_of_nonneg (h1.mp h)]
  · rw [abs_of_neg (lt_of_not_ge fun hle ↦ h (h1.mpr hle)), val_neg, one_div]

end MulRealSection

/-! ### 2. Multiplicative Trigonometric Functions -/

section MulTrigSection

/-- Multiplicative cosine $\cos_* \theta = e^{\cos(\log \theta)}$. -/
noncomputable def mulCos (θ : MulReal) : MulReal := mulOfReal (Real.cos (mulLog θ))
theorem mulCos_def (θ : MulReal) : mulCos θ = mulOfReal (Real.cos (mulLog θ)) := rfl
@[simp] theorem mulLog_mulCos (θ : MulReal) : mulLog (mulCos θ) = Real.cos (mulLog θ) :=
  mulLog_mulOfReal _
theorem val_mulCos (θ : MulReal) : (mulCos θ).val = Real.exp (Real.cos (Real.log θ.val)) := by
  rw [mulCos_def, val_mulOfReal, mulLog_eq_log_val]
/-- Multiplicative sine $\sin_* \theta = e^{\sin(\log \theta)}$. -/
noncomputable def mulSin (θ : MulReal) : MulReal := mulOfReal (Real.sin (mulLog θ))
theorem mulSin_def (θ : MulReal) : mulSin θ = mulOfReal (Real.sin (mulLog θ)) := rfl
@[simp] theorem mulLog_mulSin (θ : MulReal) : mulLog (mulSin θ) = Real.sin (mulLog θ) :=
  mulLog_mulOfReal _
theorem val_mulSin (θ : MulReal) : (mulSin θ).val = Real.exp (Real.sin (Real.log θ.val)) := by
  rw [mulSin_def, val_mulOfReal, mulLog_eq_log_val]
/-- Multiplicative arccosine $\arccos_* \varphi = e^{\arccos(\log \varphi)}$. -/
noncomputable def mulArccos (φ : MulReal) : MulReal := mulOfReal (Real.arccos (mulLog φ))
theorem mulArccos_def (φ : MulReal) : mulArccos φ = mulOfReal (Real.arccos (mulLog φ)) := rfl
@[simp] theorem mulLog_mulArccos (φ : MulReal) : mulLog (mulArccos φ) = Real.arccos (mulLog φ) :=
  mulLog_mulOfReal _
/-- Multiplicative tangent $\tan_* \theta = e^{\tan(\log \theta)}$. -/
noncomputable def mulTan (θ : MulReal) : MulReal := mulOfReal (Real.tan (mulLog θ))
theorem mulTan_def (θ : MulReal) : mulTan θ = mulOfReal (Real.tan (mulLog θ)) := rfl
@[simp] theorem mulLog_mulTan (θ : MulReal) : mulLog (mulTan θ) = Real.tan (mulLog θ) :=
  mulLog_mulOfReal _
/-- Multiplicative secant $\sec_* s = e^{(\cos(\log s))^{-1}}$. -/
noncomputable def mulSec (s : MulReal) : MulReal := mulOfReal ((Real.cos (mulLog s))⁻¹)
theorem mulSec_def (s : MulReal) : mulSec s = mulOfReal ((Real.cos (mulLog s))⁻¹) := rfl
@[simp] theorem mulLog_mulSec (s : MulReal) : mulLog (mulSec s) = (Real.cos (mulLog s))⁻¹ :=
  mulLog_mulOfReal _
/-- Multiplicative arctangent $\arctan_* s = e^{\arctan(\log s)}$. -/
noncomputable def mulArctan (s : MulReal) : MulReal := mulOfReal (Real.arctan (mulLog s))
theorem mulArctan_def (s : MulReal) : mulArctan s = mulOfReal (Real.arctan (mulLog s)) := rfl
@[simp] theorem mulLog_mulArctan (s : MulReal) : mulLog (mulArctan s) = Real.arctan (mulLog s) :=
  mulLog_mulOfReal _

/-- Multiplicative Pythagorean identity: $\cos_*^2 \theta +_* \sin_*^2 \theta = 1_*$. -/
@[simp] theorem mulCos_sq_add_mulSin_sq (θ : MulReal) : mulCos θ ^ 2 + mulSin θ ^ 2 = 1 := by
  rw [← mulLog_inj, mulLog_add, mulLog_pow, mulLog_pow, mulLog_mulCos, mulLog_mulSin, mulLog_one]
  exact Real.cos_sq_add_sin_sq (mulLog θ)

/-- Left inverse identity $\arccos_*(\cos_* \theta) = \theta$ on $[0_*, e^\pi]$. -/
theorem mulArccos_mulCos {θ : MulReal} (hθ : θ ∈ Set.Icc 0 (mulOfReal Real.pi)) :
    mulArccos (mulCos θ) = θ := by
  rw [← mulLog_inj, mulLog_mulArccos, mulLog_mulCos]
  exact Real.arccos_cos (by simpa [← mulLog_le_iff] using hθ.1)
    (by simpa [← mulLog_le_iff] using hθ.2)

/-- Right inverse identity $\cos_*(\arccos_* \varphi) = \varphi$ on $[e^{-1}, 1_*]$. -/
theorem mulCos_mulArccos {φ : MulReal} (hφ : φ ∈ Set.Icc (-1) 1) :
    mulCos (mulArccos φ) = φ := by
  rw [← mulLog_inj, mulLog_mulCos, mulLog_mulArccos]
  exact Real.cos_arccos (by simpa [← mulLog_le_iff] using hφ.1)
    (by simpa [← mulLog_le_iff] using hφ.2)

theorem cos_mulLog_ne_zero_of_mem_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (mulOfReal (-Real.pi / 2)) (mulOfReal (Real.pi / 2))) :
    Real.cos (mulLog s) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by simpa [neg_div] using mulLog_lt_iff.mpr hs.1,
    by simpa using mulLog_lt_iff.mpr hs.2⟩).ne'

theorem cos_mulLog_ne_zero_of_mem_Icc {s : MulReal}
    (hs : s ∈ Set.Icc 0 (mulOfReal Real.pi)) (hs' : s ≠ mulOfReal (Real.pi / 2)) :
    Real.cos (mulLog s) ≠ 0 := by
  intro hcos
  have h1 : mulLog s ∈ Set.Icc 0 Real.pi :=
    ⟨by simpa [← mulLog_le_iff] using hs.1, by simpa [← mulLog_le_iff] using hs.2⟩
  have h2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, half_le_self Real.pi_pos.le⟩
  exact hs' (mulLog_inj.mp <| by
    simpa using Real.strictAntiOn_cos.injOn h1 h2 (by rw [hcos, Real.cos_pi_div_two]))

/-- Multiplicative identity $\sec_*^2 s = 1_* +_* \tan_*^2 s$ whenever $\cos(\log s) \neq 0$. -/
theorem mulSec_sq_eq_one_add_mulTan_sq {s : MulReal} (hs : Real.cos (mulLog s) ≠ 0) :
    mulSec s ^ 2 = 1 + mulTan s ^ 2 := by
  rw [← mulLog_inj, mulLog_pow, mulLog_mulSec, mulLog_add, mulLog_one, mulLog_pow, mulLog_mulTan,
    Real.tan_eq_sin_div_cos]
  have hsq := Real.cos_sq_add_sin_sq (mulLog s); field_simp [hs]; linarith

theorem mulSec_sq_eq_one_add_mulTan_sq_of_mem_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (mulOfReal (-Real.pi / 2)) (mulOfReal (Real.pi / 2))) :
    mulSec s ^ 2 = 1 + mulTan s ^ 2 :=
  mulSec_sq_eq_one_add_mulTan_sq (cos_mulLog_ne_zero_of_mem_Ioo hs)

theorem mulSec_sq_eq_one_add_mulTan_sq_of_mem_Icc {s : MulReal}
    (hs : s ∈ Set.Icc 0 (mulOfReal Real.pi)) (hs' : s ≠ mulOfReal (Real.pi / 2)) :
    mulSec s ^ 2 = 1 + mulTan s ^ 2 :=
  mulSec_sq_eq_one_add_mulTan_sq (cos_mulLog_ne_zero_of_mem_Icc hs hs')

@[simp] theorem mulTan_mulArctan (s : MulReal) : mulTan (mulArctan s) = s := by
  rw [← mulLog_inj, mulLog_mulTan, mulLog_mulArctan, Real.tan_arctan]

theorem mulArctan_mulTan {θ : MulReal}
    (hθ : θ ∈ Set.Ioo (mulOfReal (-Real.pi / 2)) (mulOfReal (Real.pi / 2))) :
    mulArctan (mulTan θ) = θ := by
  rw [← mulLog_inj, mulLog_mulArctan, mulLog_mulTan]
  exact Real.arctan_tan (by simpa [neg_div] using mulLog_lt_iff.mpr hθ.1)
    (by simpa using mulLog_lt_iff.mpr hθ.2)

end MulTrigSection

/-! ### 3. Multiplicative Derivative and Integral -/

section MulCalculusSection

/-- Multiplicative differentiability at a point with multiplicative derivative `f'`. -/
def HasMulDerivAt (f : MulReal → MulReal) (f' x : MulReal) : Prop :=
  Filter.Tendsto (fun h : MulReal ↦ (f (x + h) - f x) / h) (nhdsWithin 0 {0}ᶜ) (nhds f')
theorem hasMulDerivAt_def (f : MulReal → MulReal) (f' x : MulReal) :
    HasMulDerivAt f f' x ↔
      Filter.Tendsto (fun h : MulReal ↦ (f (x + h) - f x) / h) (nhdsWithin 0 {0}ᶜ) (nhds f') :=
  Iff.rfl

private theorem continuous_mulOfReal : Continuous mulOfReal :=
  (NonNewtonianReal.isometry_ofReal NonNewtonianReal.expGenerator).continuous
private theorem continuous_mulLog : Continuous mulLog :=
  (NonNewtonianReal.isometry_toReal NonNewtonianReal.expGenerator).continuous

private theorem tendsto_mulOfReal_nhdsNE :
    Filter.Tendsto mulOfReal (nhdsWithin (0 : ℝ) {0}ᶜ) (nhdsWithin (0 : MulReal) {0}ᶜ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
  · rw [← mulOfReal_zero]
    exact continuous_mulOfReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · rwa [Set.mem_compl_iff, Set.mem_singleton_iff, ← mulOfReal_zero, mulOfReal_inj]

private theorem tendsto_mulLog_nhdsNE :
    Filter.Tendsto mulLog (nhdsWithin (0 : MulReal) {0}ᶜ) (nhdsWithin (0 : ℝ) {0}ᶜ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ ?_⟩
  · rw [← mulLog_zero]; exact continuous_mulLog.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · rwa [Set.mem_compl_iff, Set.mem_singleton_iff, ← mulLog_zero, mulLog_inj]

/-- Equivalence between `HasMulDerivAt` and classical `HasDerivAt` after logarithmic conjugation
$u \mapsto \log f(e^u)$. -/
theorem hasMulDerivAt_iff_hasDerivAt_log {f : MulReal → MulReal} {f' x : MulReal} :
    HasMulDerivAt f f' x ↔
      HasDerivAt (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog f') (mulLog x) := by
  rw [hasMulDerivAt_def, hasDerivAt_iff_tendsto_slope_zero]
  have hadd : ∀ u : ℝ, x + mulOfReal u = mulOfReal (mulLog x + u) := fun u ↦ by
    rw [mulOfReal_add, mulOfReal_mulLog]
  constructor
  · intro hf
    refine ((continuous_mulLog.continuousAt.tendsto.comp hf).comp
      tendsto_mulOfReal_nhdsNE).congr fun u ↦ ?_
    dsimp [Function.comp_def]
    rw [mulLog_div, mulLog_sub, mulLog_mulOfReal, hadd u, mulOfReal_mulLog, div_eq_inv_mul]
  · intro hg
    have hc := (continuous_mulOfReal.continuousAt.tendsto.comp hg).comp tendsto_mulLog_nhdsNE
    rw [mulOfReal_mulLog f'] at hc
    refine hc.congr fun h ↦ ?_
    dsimp [Function.comp_def]
    rw [inv_mul_eq_div, mulOfReal_div, mulOfReal_sub]
    simp only [mulOfReal_mulLog]; rw [← hadd (mulLog h), mulOfReal_mulLog]

/-- Classical limit characterization of the multiplicative derivative:
$f^*(x) = \lim_{h \to 1} \bigl(f(hx)/f(x)\bigr)^{1/\log h}$. -/
theorem hasMulDerivAt_iff_tendsto_classical {f : MulReal → MulReal} {f' x : MulReal} :
    HasMulDerivAt f f' x ↔
      Filter.Tendsto
        (fun h : ℝ ↦
          if hh : 0 < h then
            Real.exp (Real.log ((f (ofPosReal (h * x.val) (mul_pos hh (val_pos x)))).val /
              (f x).val) / Real.log h)
          else 1)
        (nhdsWithin 1 {h : ℝ | 0 < h ∧ h ≠ 1}) (nhds f'.val) := by
  have hexp : Filter.Tendsto Real.exp (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhdsWithin (1 : ℝ) {h : ℝ | 0 < h ∧ h ≠ 1}) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← Real.exp_zero]; exact
      Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu ↦ ⟨Real.exp_pos u, by simpa using hu⟩⟩
  have hlog : Filter.Tendsto Real.log (nhdsWithin (1 : ℝ) {h : ℝ | 0 < h ∧ h ≠ 1})
      (nhdsWithin (0 : ℝ) {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun h hh ↦ Real.log_ne_zero_of_pos_of_ne_one hh.1 hh.2⟩
  have harg : ∀ {h : ℝ} (hh : 0 < h),
      ofPosReal (h * x.val) (mul_pos hh (val_pos x)) = mulOfReal (mulLog x + Real.log h) :=
    fun hh ↦ by ext; rw [val_ofPosReal, val_mulOfReal, Real.exp_add, exp_mulLog,
      Real.exp_log hh, mul_comm]
  rw [hasMulDerivAt_iff_hasDerivAt_log, hasDerivAt_iff_tendsto_slope_zero]
  constructor
  · intro h
    have hc := (Real.continuous_exp.continuousAt.tendsto.comp h).comp hlog
    rw [exp_mulLog] at hc; refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp [Function.comp_def]; split_ifs with hp
    · rw [inv_mul_eq_div, harg hp, Real.log_div (val_pos _).ne' (val_pos _).ne',
        ← mulLog_eq_log_val, ← mulLog_eq_log_val, mulOfReal_mulLog]
    · exact absurd hh.1 hp
  · intro h
    have hc := ((Real.continuousAt_log (val_pos f').ne').tendsto.comp h).comp hexp
    rw [← mulLog_eq_log_val] at hc; refine hc.congr fun u ↦ ?_
    dsimp [Function.comp_def]; have hpos := Real.exp_pos u
    have harg' : ofPosReal (Real.exp u * x.val) (mul_pos hpos (val_pos x)) =
        mulOfReal (mulLog x + u) := by simpa [Real.log_exp] using harg hpos
    split_ifs
    rw [Real.log_exp, Real.log_exp, inv_mul_eq_div, harg',
      Real.log_div (val_pos _).ne' (val_pos _).ne', ← mulLog_eq_log_val, ← mulLog_eq_log_val,
      mulOfReal_mulLog]

/-- Chain-rule / L'Hôpital characterization of the multiplicative derivative on $(0, \infty)$. -/
theorem hasMulDerivAt_of_hasDerivAt_log_val {f : MulReal → MulReal} {g : ℝ → ℝ}
    {x : MulReal} {L : ℝ} (hg : ∀ r : ℝ, (hr : 0 < r) → g r = (f (ofPosReal r hr)).val)
    (hL : HasDerivAt (fun r : ℝ ↦ Real.log (g r)) L x.val) :
    HasMulDerivAt f (mulOfReal (x.val * L)) x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_mulOfReal]; rw [← exp_mulLog x] at hL
  have hcomp := hL.comp (mulLog x) (Real.hasDerivAt_exp (mulLog x))
  rw [exp_mulLog] at hcomp
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv (mul_comm _ _)
  dsimp only [Function.comp_def]
  rw [mulLog_eq_log_val, hg (Real.exp u) (Real.exp_pos u),
    ofPosReal_eq_mulOfReal _ (Real.exp_pos u), Real.log_exp]

/-- Logarithmic-derivative characterization (biconditional) of `HasMulDerivAt` on $(0, \infty)$. -/
theorem hasMulDerivAt_iff_hasDerivAt_log_val {f : MulReal → MulReal} {g : ℝ → ℝ}
    {f' x : MulReal} (hg : ∀ r : ℝ, (hr : 0 < r) → g r = (f (ofPosReal r hr)).val) :
    HasMulDerivAt f f' x ↔
      HasDerivAt (fun r : ℝ ↦ Real.log (g r)) (mulLog f' / x.val) x.val := by
  constructor
  · intro hf
    have hf' : HasDerivAt (fun u ↦ mulLog (f (mulOfReal u))) (mulLog f') (Real.log x.val) := by
      rw [← mulLog_eq_log_val]; exact hasMulDerivAt_iff_hasDerivAt_log.mp hf
    have hev : (fun r : ℝ ↦ Real.log (g r)) =ᶠ[nhds x.val]
        ((fun u ↦ mulLog (f (mulOfReal u))) ∘ Real.log) := by
      filter_upwards [isOpen_Ioi.mem_nhds (val_pos x)] with r hr
      dsimp only [Function.comp_def]; rw [mulLog_eq_log_val, hg r hr, ofPosReal_eq_mulOfReal r hr]
    exact ((hf'.comp x.val (Real.hasDerivAt_log (val_pos x).ne')).congr_of_eventuallyEq
      hev).congr_deriv (div_eq_mul_inv _ _).symm
  · intro hL
    have hm := hasMulDerivAt_of_hasDerivAt_log_val hg hL
    rwa [mul_div_cancel₀ _ (val_pos x).ne', mulOfReal_mulLog] at hm

/-- The multiplicative derivative $f^*(x) = e^{(\log f(e^u))'|_{u = \log x}}$. -/
noncomputable def mulDeriv (f : MulReal → MulReal) (x : MulReal) : MulReal :=
  mulOfReal (deriv (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog x))
theorem mulDeriv_def (f : MulReal → MulReal) (x : MulReal) :
    mulDeriv f x = mulOfReal (deriv (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog x)) := rfl

/-- Multiplicative differentiability predicate at a point `x : MulReal`. -/
def MulDifferentiableAt (f : MulReal → MulReal) (x : MulReal) : Prop :=
  DifferentiableAt ℝ (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog x)
theorem mulDifferentiableAt_def (f : MulReal → MulReal) (x : MulReal) :
    MulDifferentiableAt f x ↔
      DifferentiableAt ℝ (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog x) := Iff.rfl

theorem HasMulDerivAt.unique {f : MulReal → MulReal} {f₁' f₂' x : MulReal}
    (h₁ : HasMulDerivAt f f₁' x) (h₂ : HasMulDerivAt f f₂' x) : f₁' = f₂' := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at h₁ h₂; exact mulLog_inj.mp (h₁.unique h₂)
theorem HasMulDerivAt.mulDeriv {f : MulReal → MulReal} {f' x : MulReal}
    (h : HasMulDerivAt f f' x) : mulDeriv f x = f' := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at h; rw [mulDeriv_def, h.deriv, mulOfReal_mulLog]
theorem HasMulDerivAt.mulDifferentiableAt {f : MulReal → MulReal} {f' x : MulReal}
    (h : HasMulDerivAt f f' x) : MulDifferentiableAt f x :=
  (hasMulDerivAt_iff_hasDerivAt_log.mp h).differentiableAt
theorem MulDifferentiableAt.hasMulDerivAt {f : MulReal → MulReal} {x : MulReal}
    (h : MulDifferentiableAt f x) : HasMulDerivAt f (mulDeriv f x) x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulDeriv_def, mulLog_mulOfReal]; exact h.hasDerivAt
theorem hasMulDerivAt_iff_mulDeriv {f : MulReal → MulReal} {f' x : MulReal} :
    HasMulDerivAt f f' x ↔ MulDifferentiableAt f x ∧ mulDeriv f x = f' :=
  ⟨fun h ↦ ⟨h.mulDifferentiableAt, h.mulDeriv⟩, fun ⟨hd, heq⟩ ↦ heq ▸ hd.hasMulDerivAt⟩

theorem HasMulDerivAt.continuousAt {f : MulReal → MulReal} {f' x : MulReal}
    (h : HasMulDerivAt f f' x) : ContinuousAt f x :=
  ((continuous_mulOfReal.continuousAt.comp
    (hasMulDerivAt_iff_hasDerivAt_log.mp h).continuousAt).comp
    continuous_mulLog.continuousAt).congr (Eventually.of_forall fun _ ↦ by simp)

theorem hasMulDerivAt_const (c x : MulReal) : HasMulDerivAt (fun _ ↦ c) 0 x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_zero]; exact hasDerivAt_const (mulLog x) (mulLog c)
@[simp] theorem mulDeriv_const (c x : MulReal) : mulDeriv (fun _ ↦ c) x = 0 :=
  (hasMulDerivAt_const c x).mulDeriv
theorem hasMulDerivAt_id (x : MulReal) : HasMulDerivAt id 1 x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_one]
  exact (hasDerivAt_id (mulLog x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
@[simp] theorem mulDeriv_id (x : MulReal) : mulDeriv id x = 1 := (hasMulDerivAt_id x).mulDeriv

theorem HasMulDerivAt.add {f g : MulReal → MulReal} {f' g' x : MulReal}
    (hf : HasMulDerivAt f f' x) (hg : HasMulDerivAt g g' x) :
    HasMulDerivAt (fun s ↦ f s + g s) (f' + g') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf hg ⊢
  convert hf.add hg using 1 <;> [ext u; skip] <;> simp [mulLog_add]
theorem HasMulDerivAt.sub {f g : MulReal → MulReal} {f' g' x : MulReal}
    (hf : HasMulDerivAt f f' x) (hg : HasMulDerivAt g g' x) :
    HasMulDerivAt (fun s ↦ f s - g s) (f' - g') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf hg ⊢
  convert hf.sub hg using 1 <;> [ext u; skip] <;> simp [mulLog_sub]
theorem HasMulDerivAt.neg {f : MulReal → MulReal} {f' x : MulReal}
    (hf : HasMulDerivAt f f' x) : HasMulDerivAt (fun s ↦ -f s) (-f') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf ⊢
  convert hf.neg using 1 <;> [ext u; skip] <;> simp [mulLog_neg]
theorem HasMulDerivAt.const_mul (c : MulReal) {f : MulReal → MulReal} {f' x : MulReal}
    (hf : HasMulDerivAt f f' x) : HasMulDerivAt (fun s ↦ c * f s) (c * f') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf ⊢; simpa [mulLog_mul] using hf.const_mul (mulLog c)
theorem HasMulDerivAt.mul {f g : MulReal → MulReal} {f' g' x : MulReal}
    (hf : HasMulDerivAt f f' x) (hg : HasMulDerivAt g g' x) :
    HasMulDerivAt (fun s ↦ f s * g s) (f' * g x + f x * g') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf hg ⊢
  convert hf.mul hg using 1 <;> [ext u; skip] <;> simp [mulLog_mul, mulLog_add]
theorem HasMulDerivAt.div {f g : MulReal → MulReal} {f' g' x : MulReal}
    (hf : HasMulDerivAt f f' x) (hg : HasMulDerivAt g g' x) (hx : g x ≠ 0) :
    HasMulDerivAt (fun s ↦ f s / g s) ((f' * g x - f x * g') / g x ^ 2) x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf hg ⊢
  have hx' : mulLog (g (mulOfReal (mulLog x))) ≠ 0 := by simpa [← mulLog_inj] using hx
  convert hf.div hg hx' using 1 <;> [ext u; skip] <;>
    simp [mulLog_div, mulLog_sub, mulLog_mul, mulLog_pow]
theorem HasMulDerivAt.pow {f : MulReal → MulReal} {f' x : MulReal}
    (hf : HasMulDerivAt f f' x) (n : ℕ) :
    HasMulDerivAt (fun s ↦ f s ^ n) ((n : MulReal) * f x ^ (n - 1) * f') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hf ⊢
  have hlog : mulLog (n : MulReal) = (n : ℝ) := NonNewtonianReal.toReal_natCast _ n
  convert hf.pow n using 1 <;> [ext u; skip] <;> simp [mulLog_pow, mulLog_mul, hlog]
theorem HasMulDerivAt.comp {g f : MulReal → MulReal} {g' f' x : MulReal}
    (hg : HasMulDerivAt g g' (f x)) (hf : HasMulDerivAt f f' x) :
    HasMulDerivAt (fun s ↦ g (f s)) (g' * f') x := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hg hf ⊢
  have hg' : HasDerivAt (fun u ↦ mulLog (g (mulOfReal u))) (mulLog g')
      (mulLog (f (mulOfReal (mulLog x)))) := by simpa using hg
  refine ((hg'.comp (mulLog x) hf).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_))
    |>.congr_deriv (mulLog_mul g' f').symm
  dsimp only [Function.comp_def]; rw [mulOfReal_mulLog]

theorem mulDeriv_add {f g : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x)
    (hg : MulDifferentiableAt g x) : mulDeriv (fun s ↦ f s + g s) x = mulDeriv f x + mulDeriv g x :=
  (hf.hasMulDerivAt.add hg.hasMulDerivAt).mulDeriv
theorem mulDeriv_sub {f g : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x)
    (hg : MulDifferentiableAt g x) : mulDeriv (fun s ↦ f s - g s) x = mulDeriv f x - mulDeriv g x :=
  (hf.hasMulDerivAt.sub hg.hasMulDerivAt).mulDeriv
theorem mulDeriv_neg {f : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x) :
    mulDeriv (fun s ↦ -f s) x = -mulDeriv f x := hf.hasMulDerivAt.neg.mulDeriv
theorem mulDeriv_const_mul (c : MulReal) {f : MulReal → MulReal} {x : MulReal}
    (hf : MulDifferentiableAt f x) : mulDeriv (fun s ↦ c * f s) x = c * mulDeriv f x :=
  (hf.hasMulDerivAt.const_mul c).mulDeriv
theorem mulDeriv_mul {f g : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x)
    (hg : MulDifferentiableAt g x) :
    mulDeriv (fun s ↦ f s * g s) x = mulDeriv f x * g x + f x * mulDeriv g x :=
  (hf.hasMulDerivAt.mul hg.hasMulDerivAt).mulDeriv
theorem mulDeriv_div {f g : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x)
    (hg : MulDifferentiableAt g x) (hx : g x ≠ 0) :
    mulDeriv (fun s ↦ f s / g s) x = (mulDeriv f x * g x - f x * mulDeriv g x) / g x ^ 2 :=
  (hf.hasMulDerivAt.div hg.hasMulDerivAt hx).mulDeriv
theorem mulDeriv_pow {f : MulReal → MulReal} {x : MulReal} (hf : MulDifferentiableAt f x)
    (n : ℕ) : mulDeriv (fun s ↦ f s ^ n) x = (n : MulReal) * f x ^ (n - 1) * mulDeriv f x :=
  (hf.hasMulDerivAt.pow n).mulDeriv

theorem hasMulDerivAt_mulCos (s : MulReal) : HasMulDerivAt mulCos (-mulSin s) s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  simpa [mulLog_mulCos, mulLog_neg, mulLog_mulSin] using Real.hasDerivAt_cos (mulLog s)
theorem hasMulDerivAt_mulSin (s : MulReal) : HasMulDerivAt mulSin (mulCos s) s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  simpa [mulLog_mulSin, mulLog_mulCos] using Real.hasDerivAt_sin (mulLog s)
theorem hasMulDerivAt_mulTan {s : MulReal} (hs : Real.cos (mulLog s) ≠ 0) :
    HasMulDerivAt mulTan (mulSec s ^ 2) s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  exact ((Real.hasDerivAt_tan hs).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp [one_div, inv_pow])
theorem hasMulDerivAt_mulSec {s : MulReal} (hs : Real.cos (mulLog s) ≠ 0) :
    HasMulDerivAt mulSec (mulSec s * mulTan s) s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  refine (((Real.hasDerivAt_cos (mulLog s)).inv hs).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
  simp only [mulLog_mul, mulLog_mulSec, mulLog_mulTan, Real.tan_eq_sin_div_cos]; field_simp [hs]
theorem hasMulDerivAt_mulArctan (s : MulReal) : HasMulDerivAt mulArctan ((1 + s ^ 2)⁻¹) s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  simpa [mulLog_mulArctan, mulLog_inv, mulLog_add, mulLog_one, mulLog_pow] using
    Real.hasDerivAt_arctan' (mulLog s)

/-- Higher-order multiplicative derivative $f^{*(n)}$ defined recursively by `mulDeriv`. -/
noncomputable def iteratedMulDeriv : ℕ → (MulReal → MulReal) → MulReal → MulReal
  | 0, f => f
  | n + 1, f => mulDeriv (iteratedMulDeriv n f)
@[simp] theorem iteratedMulDeriv_zero (f : MulReal → MulReal) : iteratedMulDeriv 0 f = f := rfl
@[simp] theorem iteratedMulDeriv_succ (n : ℕ) (f : MulReal → MulReal) :
    iteratedMulDeriv (n + 1) f = mulDeriv (iteratedMulDeriv n f) := rfl
theorem mulLog_iteratedMulDeriv (n : ℕ) (f : MulReal → MulReal) (u : ℝ) :
    mulLog (iteratedMulDeriv n f (mulOfReal u)) =
      iteratedDeriv n (fun t ↦ mulLog (f (mulOfReal t))) u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedMulDeriv_succ, iteratedDeriv_succ, mulDeriv_def, mulLog_mulOfReal, mulLog_mulOfReal]
    exact congrArg (fun g ↦ deriv g u) (funext ih)

/-- Multiplicative $C^n$-regularity on a set $I \subseteq \mathbb{R}_*$. -/
def MulContDiffOn (n : WithTop ℕ∞) (f : MulReal → MulReal) (I : Set MulReal) : Prop :=
  ContDiffOn ℝ n (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog '' I)
theorem mulContDiffOn_def (n : WithTop ℕ∞) (f : MulReal → MulReal) (I : Set MulReal) :
    MulContDiffOn n f I ↔
      ContDiffOn ℝ n (fun u : ℝ ↦ mulLog (f (mulOfReal u))) (mulLog '' I) := Iff.rfl

@[simp] theorem mulLog_image_Ioo (p q : MulReal) :
    mulLog '' Set.Ioo p q = Set.Ioo (mulLog p) (mulLog q) := by
  ext u; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨mulLog_lt_iff.mpr h1, mulLog_lt_iff.mpr h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨mulOfReal u, ⟨mulLog_lt_iff.mp (by simpa using h1),
      mulLog_lt_iff.mp (by simpa using h2)⟩, mulLog_mulOfReal u⟩

theorem MulContDiffOn.hasMulDerivAt {n : WithTop ℕ∞} {f : MulReal → MulReal}
    {p q x : MulReal} (hf : MulContDiffOn n f (Set.Ioo p q)) (hn : 1 ≤ n)
    (hx : x ∈ Set.Ioo p q) : HasMulDerivAt f (mulDeriv f x) x := by
  rw [mulContDiffOn_def, mulLog_image_Ioo] at hf
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hx' : mulLog x ∈ Set.Ioo (mulLog p) (mulLog q) :=
    ⟨mulLog_lt_iff.mpr hx.1, mulLog_lt_iff.mpr hx.2⟩
  exact MulDifferentiableAt.hasMulDerivAt
    ((hf.differentiableOn hn0 (mulLog x) hx').differentiableAt (isOpen_Ioo.mem_nhds hx'))

/-- Multiplicative integral
$\int_{*a}^b f(x) \cdot_* d_*x = e^{\int_{\log a}^{\log b} \log f(e^u) du}$. -/
noncomputable def mulIntegral (f : MulReal → MulReal) (a b : MulReal) : MulReal :=
  mulOfReal (∫ u in mulLog a..mulLog b, mulLog (f (mulOfReal u)))
theorem mulIntegral_def (f : MulReal → MulReal) (a b : MulReal) :
    mulIntegral f a b = mulOfReal (∫ u in mulLog a..mulLog b, mulLog (f (mulOfReal u))) := rfl
@[simp] theorem mulLog_mulIntegral (f : MulReal → MulReal) (a b : MulReal) :
    mulLog (mulIntegral f a b) = ∫ u in mulLog a..mulLog b, mulLog (f (mulOfReal u)) :=
  mulLog_mulOfReal _

/-- Classical integral formula for `mulIntegral`. -/
theorem val_mulIntegral (f : MulReal → MulReal) (a b : MulReal) :
    (mulIntegral f a b).val =
      Real.exp (∫ x in a.val..b.val,
        (1 / x) * Real.log (if hx : 0 < x then (f (ofPosReal x hx)).val else 1)) := by
  rw [mulIntegral_def, val_mulOfReal]; congr 1
  have huIcc : ∀ x ∈ Set.uIcc a.val b.val, 0 < x :=
    fun x hx ↦ lt_of_lt_of_le (lt_min (val_pos a) (val_pos b)) hx.1
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun u ↦ mulLog (f (mulOfReal u)))
    (fun x hx ↦ (Real.continuousAt_log (huIcc x hx).ne').continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_log (lt_of_lt_of_le (lt_min (val_pos a) (val_pos b)) hx.1.le).ne')
    (fun x hx ↦ inv_nonneg.mpr (lt_of_lt_of_le (lt_min (val_pos a) (val_pos b)) hx.1.le).le)
  rw [← mulLog_eq_log_val a, ← mulLog_eq_log_val b] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hxpos := huIcc x hx; dsimp only [Function.comp_def]; split_ifs
  rw [one_div, mul_comm, mulLog_eq_log_val, ofPosReal_eq_mulOfReal x hxpos]

/-- Second Fundamental Theorem of Multiplicative Calculus:
$\int_{*a}^b f^*(x) \cdot_* d_*x = f(b) -_* f(a)$. -/
theorem mulIntegral_mulDeriv_eq_sub {f f' : MulReal → MulReal} {a b : MulReal}
    (hf : ∀ x ∈ Set.uIcc a b, HasMulDerivAt f (f' x) x)
    (hint : IntervalIntegrable (fun u ↦ mulLog (f' (mulOfReal u)))
      MeasureTheory.volume (mulLog a) (mulLog b)) : mulIntegral f' a b = f b - f a := by
  rw [← mulLog_inj, mulLog_mulIntegral, mulLog_sub]
  have hderiv : ∀ u ∈ Set.uIcc (mulLog a) (mulLog b),
      HasDerivAt (fun t ↦ mulLog (f (mulOfReal t))) (mulLog (f' (mulOfReal u))) u := by
    intro u hu; rw [Set.mem_uIcc] at hu
    have hmem : mulOfReal u ∈ Set.uIcc a b := by
      rw [Set.mem_uIcc]; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simpa [← mulLog_le_iff] using h1, by simpa [← mulLog_le_iff] using h2⟩
      · exact Or.inr ⟨by simpa [← mulLog_le_iff] using h1, by simpa [← mulLog_le_iff] using h2⟩
    simpa [mulLog_mulOfReal] using hasMulDerivAt_iff_hasDerivAt_log.mp (hf (mulOfReal u) hmem)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- First Fundamental Theorem of Multiplicative Calculus. -/
theorem hasMulDerivAt_mulIntegral {f : MulReal → MulReal} {a b : MulReal}
    (hint : IntervalIntegrable (fun u ↦ mulLog (f (mulOfReal u)))
      MeasureTheory.volume (mulLog a) (mulLog b))
    (hmeas : _root_.StronglyMeasurableAtFilter
      (fun u ↦ mulLog (f (mulOfReal u))) (nhds (mulLog b)) MeasureTheory.volume)
    (hcont : ContinuousAt f b) : HasMulDerivAt (fun x ↦ mulIntegral f a x) (f b) b := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  have hcont' := continuous_mulLog.continuousAt.comp
    (hcont.comp_of_eq continuous_mulOfReal.continuousAt (mulOfReal_mulLog b))
  exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas hcont').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [mulLog_mulIntegral])).congr_deriv (by simp)

/-- First Fundamental Theorem of Multiplicative Calculus for continuous integrands. -/
theorem hasMulDerivAt_mulIntegral_of_continuous {f : MulReal → MulReal} (hf : Continuous f)
    (a b : MulReal) : HasMulDerivAt (fun x ↦ mulIntegral f a x) (f b) b := by
  have hc : Continuous (fun u ↦ mulLog (f (mulOfReal u))) :=
    continuous_mulLog.comp (hf.comp continuous_mulOfReal)
  exact hasMulDerivAt_mulIntegral (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hf.continuousAt

end MulCalculusSection

/-! ### 4. Multiplicative Euclidean Space `MulEuclideanSpace n` -/

section MulEuclideanSpaceSection

/-- The $n$-dimensional multiplicative Euclidean space $\mathbb{E}_*^n = \mathbb{R}_*^n$,
represented by its `Fin n → MulReal` coordinate tuple. -/
@[ext]
structure MulEuclideanSpace (n : ℕ) where
  /-- The `Fin n`-indexed coordinates in `MulReal`. -/
  coord : Fin n → MulReal

noncomputable instance {n : ℕ} : Zero (MulEuclideanSpace n) where zero := ⟨fun _ ↦ 0⟩
noncomputable instance {n : ℕ} : Add (MulEuclideanSpace n) where
  add x y := ⟨fun i ↦ x.coord i + y.coord i⟩
noncomputable instance {n : ℕ} : Neg (MulEuclideanSpace n) where neg x := ⟨fun i ↦ -x.coord i⟩
noncomputable instance {n : ℕ} : Sub (MulEuclideanSpace n) where
  sub x y := ⟨fun i ↦ x.coord i - y.coord i⟩
noncomputable instance {n : ℕ} : SMul ℕ (MulEuclideanSpace n) where
  smul k x := ⟨fun i ↦ k • x.coord i⟩
noncomputable instance {n : ℕ} : SMul ℤ (MulEuclideanSpace n) where
  smul k x := ⟨fun i ↦ k • x.coord i⟩
noncomputable instance {n : ℕ} : SMul MulReal (MulEuclideanSpace n) where
  smul a x := ⟨fun i ↦ a * x.coord i⟩

@[simp] theorem zero_coord {n : ℕ} (i : Fin n) : (0 : MulEuclideanSpace n).coord i = 0 := rfl
@[simp] theorem add_coord {n : ℕ} (x y : MulEuclideanSpace n) (i : Fin n) :
    (x + y).coord i = x.coord i + y.coord i := rfl
@[simp] theorem neg_coord {n : ℕ} (x : MulEuclideanSpace n) (i : Fin n) :
    (-x).coord i = -x.coord i := rfl
@[simp] theorem sub_coord {n : ℕ} (x y : MulEuclideanSpace n) (i : Fin n) :
    (x - y).coord i = x.coord i - y.coord i := rfl
@[simp] theorem smul_coord {n : ℕ} (a : MulReal) (x : MulEuclideanSpace n) (i : Fin n) :
    (a • x).coord i = a * x.coord i := rfl

theorem val_add_coord {n : ℕ} (x y : MulEuclideanSpace n) (i : Fin n) :
    ((x + y).coord i).val = (x.coord i).val * (y.coord i).val := val_add (x.coord i) (y.coord i)
theorem val_smul_coord {n : ℕ} (a : MulReal) (x : MulEuclideanSpace n) (i : Fin n) :
    ((a • x).coord i).val = Real.exp (Real.log a.val * Real.log (x.coord i).val) :=
  val_mul_eq_exp a (x.coord i)

noncomputable instance {n : ℕ} : AddCommGroup (MulEuclideanSpace n) :=
  Function.Injective.addCommGroup MulEuclideanSpace.coord (fun _ _ ↦ MulEuclideanSpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance {n : ℕ} : Module MulReal (MulEuclideanSpace n) :=
  Function.Injective.module MulReal ⟨⟨MulEuclideanSpace.coord, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ MulEuclideanSpace.ext) (fun _ _ ↦ rfl)

/-- Map `x : MulEuclideanSpace n` to `EuclideanSpace ℝ (Fin n)` via `mulLog` on each coordinate. -/
noncomputable def toEuclidean {n : ℕ} (x : MulEuclideanSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ mulLog (x.coord i))
theorem toEuclidean_def {n : ℕ} (x : MulEuclideanSpace n) :
    toEuclidean x = WithLp.toLp 2 (fun i ↦ mulLog (x.coord i)) := rfl
/-- Map `v : EuclideanSpace ℝ (Fin n)` to `MulEuclideanSpace n` via `mulOfReal`. -/
noncomputable def ofEuclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : MulEuclideanSpace n :=
  ⟨fun i ↦ mulOfReal (v.ofLp i)⟩
theorem ofEuclidean_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean v = ⟨fun i ↦ mulOfReal (v.ofLp i)⟩ := rfl

@[simp] theorem toEuclidean_apply {n : ℕ} (x : MulEuclideanSpace n) (i : Fin n) :
    (toEuclidean x).ofLp i = mulLog (x.coord i) := rfl
@[simp] theorem ofEuclidean_coord {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (ofEuclidean v).coord i = mulOfReal (v.ofLp i) := rfl
@[simp] theorem toEuclidean_ofEuclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    toEuclidean (ofEuclidean v) = v := by ext i; simp
@[simp] theorem ofEuclidean_toEuclidean {n : ℕ} (x : MulEuclideanSpace n) :
    ofEuclidean (toEuclidean x) = x := MulEuclideanSpace.ext (funext fun _ ↦ by simp)
theorem toEuclidean_injective (n : ℕ) : Function.Injective (toEuclidean (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg ofEuclidean h
@[simp] theorem toEuclidean_inj {n : ℕ} {x y : MulEuclideanSpace n} :
    toEuclidean x = toEuclidean y ↔ x = y := (toEuclidean_injective n).eq_iff
theorem ofEuclidean_injective (n : ℕ) : Function.Injective (ofEuclidean (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg toEuclidean h
@[simp] theorem ofEuclidean_inj {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} :
    ofEuclidean u = ofEuclidean v ↔ u = v := (ofEuclidean_injective n).eq_iff

@[simp] theorem toEuclidean_zero (n : ℕ) : toEuclidean (0 : MulEuclideanSpace n) = 0 := by
  ext i; simp
@[simp] theorem toEuclidean_add {n : ℕ} (x y : MulEuclideanSpace n) :
    toEuclidean (x + y) = toEuclidean x + toEuclidean y := by ext i; simp
@[simp] theorem toEuclidean_neg {n : ℕ} (x : MulEuclideanSpace n) :
    toEuclidean (-x) = -toEuclidean x := by ext i; simp
@[simp] theorem toEuclidean_sub {n : ℕ} (x y : MulEuclideanSpace n) :
    toEuclidean (x - y) = toEuclidean x - toEuclidean y := by ext i; simp
@[simp] theorem toEuclidean_smul {n : ℕ} (a : MulReal) (x : MulEuclideanSpace n) :
    toEuclidean (a • x) = mulLog a • toEuclidean x := by ext i; simp
@[simp] theorem ofEuclidean_zero (n : ℕ) : ofEuclidean (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [← toEuclidean_inj]
@[simp] theorem ofEuclidean_add {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean (u + v) = ofEuclidean u + ofEuclidean v := by simp [← toEuclidean_inj]
@[simp] theorem ofEuclidean_smul {n : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean (c • u) = mulOfReal c • ofEuclidean u := by simp [← toEuclidean_inj]

/-- The $i$-th multiplicative canonical basis vector $(0_*, \dots, 1_*, \dots, 0_*)$. -/
noncomputable def mulStdBasis (n : ℕ) (i : Fin n) : MulEuclideanSpace n :=
  ⟨fun j ↦ if j = i then 1 else 0⟩
theorem mulStdBasis_def (n : ℕ) (i : Fin n) :
    mulStdBasis n i = ⟨fun j ↦ if j = i then 1 else 0⟩ := rfl
@[simp] theorem mulStdBasis_coord (n : ℕ) (i j : Fin n) :
    (mulStdBasis n i).coord j = if j = i then 1 else 0 := rfl
@[simp] theorem toEuclidean_mulStdBasis (n : ℕ) (i : Fin n) :
    toEuclidean (mulStdBasis n i) = EuclideanSpace.basisFun (Fin n) ℝ i := by
  ext j; rw [toEuclidean_apply, mulStdBasis_coord, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> simp

/-- `MulReal`-linear equivalence between `MulEuclideanSpace n` and `Fin n → MulReal`. -/
noncomputable def mulLinearEquivFun (n : ℕ) :
    MulEuclideanSpace n ≃ₗ[MulReal] (Fin n → MulReal) where
  toFun := MulEuclideanSpace.coord; invFun := MulEuclideanSpace.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The multiplicative canonical basis of `MulEuclideanSpace n` bundled as a `Module.Basis`. -/
noncomputable def mulBasisFun (n : ℕ) : Module.Basis (Fin n) MulReal (MulEuclideanSpace n) :=
  Module.Basis.ofEquivFun (mulLinearEquivFun n)
@[simp] theorem mulBasisFun_apply (n : ℕ) (i : Fin n) : mulBasisFun n i = mulStdBasis n i := by
  refine MulEuclideanSpace.ext (funext fun j ↦ ?_)
  rw [mulBasisFun, Module.Basis.coe_ofEquivFun]
  change Pi.single (M := fun _ ↦ MulReal) i (1 : MulReal) j = if j = i then 1 else 0
  rw [Pi.single_apply, eq_comm]
@[simp] theorem mulBasisFun_repr (n : ℕ) (x : MulEuclideanSpace n) (i : Fin n) :
    (mulBasisFun n).repr x i = x.coord i := by
  rw [mulBasisFun, Module.Basis.ofEquivFun_repr_apply]; rfl

/-! #### Inner product, norm, and angle -/

/-- Multiplicative Euclidean inner product
$\langle \mathbf{x}, \mathbf{y} \rangle_* = e^{\sum_i \log x_i \log y_i}$. -/
noncomputable def mulInner {n : ℕ} (x y : MulEuclideanSpace n) : MulReal :=
  mulOfReal ⟪toEuclidean x, toEuclidean y⟫
theorem mulInner_def {n : ℕ} (x y : MulEuclideanSpace n) :
    mulInner x y = mulOfReal ⟪toEuclidean x, toEuclidean y⟫ := rfl
@[simp] theorem mulLog_mulInner {n : ℕ} (x y : MulEuclideanSpace n) :
    mulLog (mulInner x y) = ⟪toEuclidean x, toEuclidean y⟫ := mulLog_mulOfReal _
theorem mulInner_eq_sum {n : ℕ} (x y : MulEuclideanSpace n) :
    mulInner x y = ∑ i : Fin n, x.coord i * y.coord i := by
  rw [← mulLog_inj, mulLog_mulInner, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply]
  rw [show (∑ i : Fin n, mulLog (y.coord i) * mulLog (x.coord i)) =
      mulLog (∑ i : Fin n, x.coord i * y.coord i) by
    change _ = mulLogRingEquiv _; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; exact mul_comm _ _]
theorem val_mulInner_eq_exp {n : ℕ} (x y : MulEuclideanSpace n) :
    (mulInner x y).val =
      Real.exp (∑ i : Fin n, Real.log (x.coord i).val * Real.log (y.coord i).val) := by
  rw [← exp_mulLog, mulLog_mulInner, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, mulLog_eq_log_val]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
theorem mulInner_comm {n : ℕ} (x y : MulEuclideanSpace n) : mulInner x y = mulInner y x := by
  rw [mulInner_def, real_inner_comm, mulInner_def]
@[simp] theorem mulInner_zero_left {n : ℕ} (y : MulEuclideanSpace n) : mulInner 0 y = 0 := by
  simp [mulInner_def]
@[simp] theorem mulInner_zero_right {n : ℕ} (x : MulEuclideanSpace n) : mulInner x 0 = 0 := by
  simp [mulInner_def]
theorem mulInner_add_left {n : ℕ} (x y z : MulEuclideanSpace n) :
    mulInner (x + y) z = mulInner x z + mulInner y z := by simp [mulInner_def, inner_add_left]
theorem mulInner_add_right {n : ℕ} (x y z : MulEuclideanSpace n) :
    mulInner x (y + z) = mulInner x y + mulInner x z := by simp [mulInner_def, inner_add_right]
theorem mulInner_sub_left {n : ℕ} (x y z : MulEuclideanSpace n) :
    mulInner (x - y) z = mulInner x z - mulInner y z := by simp [mulInner_def, inner_sub_left]
theorem mulInner_sub_right {n : ℕ} (x y z : MulEuclideanSpace n) :
    mulInner x (y - z) = mulInner x y - mulInner x z := by simp [mulInner_def, inner_sub_right]
@[simp] theorem mulInner_neg_left {n : ℕ} (x y : MulEuclideanSpace n) :
    mulInner (-x) y = -mulInner x y := by simp [mulInner_def]
@[simp] theorem mulInner_neg_right {n : ℕ} (x y : MulEuclideanSpace n) :
    mulInner x (-y) = -mulInner x y := by simp [mulInner_def]
@[simp] theorem mulInner_smul_left {n : ℕ} (a : MulReal) (x y : MulEuclideanSpace n) :
    mulInner (a • x) y = a * mulInner x y := by simp [mulInner_def, real_inner_smul_left]
@[simp] theorem mulInner_smul_right {n : ℕ} (a : MulReal) (x y : MulEuclideanSpace n) :
    mulInner x (a • y) = a * mulInner x y := by simp [mulInner_def, real_inner_smul_right]
@[simp] theorem mulInner_self_nonneg {n : ℕ} (x : MulEuclideanSpace n) : 0 ≤ mulInner x x := by
  rw [← mulLog_le_iff, mulLog_zero, mulLog_mulInner]; exact real_inner_self_nonneg
@[simp] theorem mulInner_self_eq_zero {n : ℕ} (x : MulEuclideanSpace n) :
    mulInner x x = 0 ↔ x = 0 := by
  rw [← mulLog_inj, mulLog_mulInner, mulLog_zero, inner_self_eq_zero, ← toEuclidean_zero,
    toEuclidean_inj]
theorem mulInner_self_pos {n : ℕ} (x : MulEuclideanSpace n) : 0 < mulInner x x ↔ x ≠ 0 := by
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulInner, real_inner_self_eq_norm_sq, sq_pos_iff,
    norm_ne_zero_iff, ne_eq, ← toEuclidean_zero, toEuclidean_inj]

/-- Two vectors in $\mathbb{E}_*^n$ are multiplicatively orthogonal when
$\langle x, y \rangle_* = 0_*$. -/
def IsMulOrthogonal {n : ℕ} (x y : MulEuclideanSpace n) : Prop := mulInner x y = 0
theorem isMulOrthogonal_def {n : ℕ} (x y : MulEuclideanSpace n) :
    IsMulOrthogonal x y ↔ mulInner x y = 0 := Iff.rfl

/-- Multiplicative Euclidean norm $\|x\|_* = \langle x, x \rangle_*^{\frac{1}{2}_*}$. -/
noncomputable def mulNorm {n : ℕ} (x : MulEuclideanSpace n) : MulReal := mulSqrt (mulInner x x)
theorem mulNorm_def {n : ℕ} (x : MulEuclideanSpace n) : mulNorm x = mulSqrt (mulInner x x) := rfl
theorem mulNorm_eq_mulOfReal_norm {n : ℕ} (x : MulEuclideanSpace n) :
    mulNorm x = mulOfReal ‖toEuclidean x‖ := by
  rw [mulNorm_def, mulInner_def, mulSqrt_mulOfReal, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
@[simp] theorem mulLog_mulNorm {n : ℕ} (x : MulEuclideanSpace n) :
    mulLog (mulNorm x) = ‖toEuclidean x‖ := by rw [mulNorm_eq_mulOfReal_norm, mulLog_mulOfReal]
theorem val_mulNorm_eq_exp {n : ℕ} (x : MulEuclideanSpace n) :
    (mulNorm x).val = Real.exp (Real.sqrt (∑ i : Fin n, (Real.log (x.coord i).val) ^ 2)) := by
  rw [← exp_mulLog, mulLog_mulNorm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, mulLog_eq_log_val, ← sq]
@[simp] theorem mulNorm_sq {n : ℕ} (x : MulEuclideanSpace n) : mulNorm x ^ 2 = mulInner x x :=
  sq_mulSqrt (mulInner_self_nonneg x)
@[simp] theorem mulNorm_nonneg {n : ℕ} (x : MulEuclideanSpace n) : 0 ≤ mulNorm x :=
  mulSqrt_nonneg _
@[simp] theorem mulNorm_zero (n : ℕ) : mulNorm (0 : MulEuclideanSpace n) = 0 := by
  simp [mulNorm_def]
@[simp] theorem mulNorm_eq_zero_iff {n : ℕ} {x : MulEuclideanSpace n} : mulNorm x = 0 ↔ x = 0 := by
  rw [← mulLog_inj, mulLog_mulNorm, mulLog_zero, norm_eq_zero, ← toEuclidean_zero, toEuclidean_inj]
theorem mulNorm_pos_iff {n : ℕ} {x : MulEuclideanSpace n} : 0 < mulNorm x ↔ x ≠ 0 := by
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulNorm, norm_pos_iff, ne_eq, ← toEuclidean_zero,
    toEuclidean_inj]
@[simp] theorem mulNorm_smul {n : ℕ} (a : MulReal) (x : MulEuclideanSpace n) :
    mulNorm (a • x) = |a| * mulNorm x := by
  rw [← mulLog_inj, mulLog_mulNorm, toEuclidean_smul, norm_smul, Real.norm_eq_abs, mulLog_mul,
    mulLog_abs, mulLog_mulNorm]
@[simp] theorem mulNorm_neg {n : ℕ} (x : MulEuclideanSpace n) : mulNorm (-x) = mulNorm x := by
  rw [← mulLog_inj, mulLog_mulNorm, toEuclidean_neg, norm_neg, mulLog_mulNorm]
theorem abs_mulInner_le_mulNorm_mul {n : ℕ} (x y : MulEuclideanSpace n) :
    |mulInner x y| ≤ mulNorm x * mulNorm y := by
  rw [← mulLog_le_iff, mulLog_abs, mulLog_mulInner, mulLog_mul, mulLog_mulNorm, mulLog_mulNorm]
  exact abs_real_inner_le_norm (toEuclidean x) (toEuclidean y)
theorem mulInner_le_mulNorm_mul {n : ℕ} (x y : MulEuclideanSpace n) :
    mulInner x y ≤ mulNorm x * mulNorm y := (le_abs_self _).trans (abs_mulInner_le_mulNorm_mul x y)
theorem mulNorm_add_le {n : ℕ} (x y : MulEuclideanSpace n) :
    mulNorm (x + y) ≤ mulNorm x + mulNorm y := by
  rw [← mulLog_le_iff, mulLog_mulNorm, toEuclidean_add, mulLog_add, mulLog_mulNorm, mulLog_mulNorm]
  exact norm_add_le (toEuclidean x) (toEuclidean y)

/-- A vector $x \in \mathbb{E}_*^n$ is multiplicatively unitary when $\|x\|_* = 1_*$. -/
def IsMulUnitary {n : ℕ} (x : MulEuclideanSpace n) : Prop := mulNorm x = 1
theorem isMulUnitary_def {n : ℕ} (x : MulEuclideanSpace n) :
    IsMulUnitary x ↔ mulNorm x = 1 := Iff.rfl
theorem isMulUnitary_iff_mulInner_self {n : ℕ} (x : MulEuclideanSpace n) :
    IsMulUnitary x ↔ mulInner x x = 1 := by
  rw [isMulUnitary_def, ← mulNorm_sq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  rw [← abs_of_nonneg (mulNorm_nonneg x), ← mulSqrt_sq (mulNorm x), h, mulSqrt_one]
theorem isMulUnitary_iff_norm_toEuclidean {n : ℕ} (x : MulEuclideanSpace n) :
    IsMulUnitary x ↔ ‖toEuclidean x‖ = 1 := by
  rw [isMulUnitary_def, ← mulLog_inj, mulLog_mulNorm, mulLog_one]

/-- Multiplicative angle between two vectors in $\mathbb{E}_*^n$. -/
noncomputable def mulAngle {n : ℕ} (x y : MulEuclideanSpace n) : MulReal :=
  mulArccos (mulInner x y / (mulNorm x * mulNorm y))
theorem mulAngle_def {n : ℕ} (x y : MulEuclideanSpace n) :
    mulAngle x y = mulArccos (mulInner x y / (mulNorm x * mulNorm y)) := rfl
theorem mulAngle_eq_mulOfReal_angle {n : ℕ} (x y : MulEuclideanSpace n) :
    mulAngle x y = mulOfReal (InnerProductGeometry.angle (toEuclidean x) (toEuclidean y)) := by
  rw [mulAngle_def, mulArccos_def, InnerProductGeometry.angle, mulLog_div, mulLog_mulInner,
    mulLog_mul, mulLog_mulNorm, mulLog_mulNorm]
theorem mulCos_mulAngle {n : ℕ} {x y : MulEuclideanSpace n} (hx : x ≠ 0) (hy : y ≠ 0) :
    mulCos (mulAngle x y) = mulInner x y / (mulNorm x * mulNorm y) := by
  have hden := mul_pos (mulNorm_pos_iff.mpr hx) (mulNorm_pos_iff.mpr hy)
  exact mulCos_mulArccos <| abs_le.mp <| by
    rw [abs_div, abs_of_pos hden, div_le_one hden]; exact abs_mulInner_le_mulNorm_mul x y

/-! #### Cross product in `MulEuclideanSpace 3` -/

/-- The multiplicative cross product on $\mathbb{E}_*^3$, lifted from
`InnerProductGeometry.cross3`. -/
noncomputable def mulCross (x y : MulEuclideanSpace 3) : MulEuclideanSpace 3 :=
  ofEuclidean (InnerProductGeometry.cross3 (toEuclidean x) (toEuclidean y))
theorem mulCross_def (x y : MulEuclideanSpace 3) :
    mulCross x y = ofEuclidean (InnerProductGeometry.cross3 (toEuclidean x) (toEuclidean y)) := rfl
@[simp] theorem toEuclidean_mulCross (x y : MulEuclideanSpace 3) :
    toEuclidean (mulCross x y) = InnerProductGeometry.cross3 (toEuclidean x) (toEuclidean y) :=
  toEuclidean_ofEuclidean _

theorem val_mulCross_zero (x y : MulEuclideanSpace 3) :
    ((mulCross x y).coord 0).val = Real.exp
      (Real.log (x.coord 1).val * Real.log (y.coord 2).val -
        Real.log (x.coord 2).val * Real.log (y.coord 1).val) := by
  rw [mulCross_def, ofEuclidean_coord, val_mulOfReal, InnerProductGeometry.cross3_apply_zero]
  simp only [toEuclidean_apply, mulLog_eq_log_val]
theorem val_mulCross_one (x y : MulEuclideanSpace 3) :
    ((mulCross x y).coord 1).val = Real.exp
      (Real.log (x.coord 2).val * Real.log (y.coord 0).val -
        Real.log (x.coord 0).val * Real.log (y.coord 2).val) := by
  rw [mulCross_def, ofEuclidean_coord, val_mulOfReal, InnerProductGeometry.cross3_apply_one]
  simp only [toEuclidean_apply, mulLog_eq_log_val]
theorem val_mulCross_two (x y : MulEuclideanSpace 3) :
    ((mulCross x y).coord 2).val = Real.exp
      (Real.log (x.coord 0).val * Real.log (y.coord 1).val -
        Real.log (x.coord 1).val * Real.log (y.coord 0).val) := by
  rw [mulCross_def, ofEuclidean_coord, val_mulOfReal, InnerProductGeometry.cross3_apply_two]
  simp only [toEuclidean_apply, mulLog_eq_log_val]

theorem mulCross_anticomm (x y : MulEuclideanSpace 3) : mulCross x y = -mulCross y x := by
  rw [← toEuclidean_inj, toEuclidean_mulCross, toEuclidean_neg, toEuclidean_mulCross,
    InnerProductGeometry.cross3_anticomm]
@[simp] theorem mulCross_self (x : MulEuclideanSpace 3) : mulCross x x = 0 := by
  rw [← toEuclidean_inj, toEuclidean_mulCross, toEuclidean_zero, InnerProductGeometry.cross3_self]
@[simp] theorem mulCross_zero_left (y : MulEuclideanSpace 3) : mulCross 0 y = 0 := by
  simp [mulCross_def]
@[simp] theorem mulCross_zero_right (x : MulEuclideanSpace 3) : mulCross x 0 = 0 := by
  simp [mulCross_def]
theorem mulCross_add_left (x y z : MulEuclideanSpace 3) :
    mulCross (x + y) z = mulCross x z + mulCross y z := by
  simp [← toEuclidean_inj, InnerProductGeometry.cross3_add_left]
theorem mulCross_add_right (x y z : MulEuclideanSpace 3) :
    mulCross x (y + z) = mulCross x y + mulCross x z := by
  simp [← toEuclidean_inj, InnerProductGeometry.cross3_add_right]
theorem mulCross_sub_left (x y z : MulEuclideanSpace 3) :
    mulCross (x - y) z = mulCross x z - mulCross y z := by
  simp [← toEuclidean_inj, InnerProductGeometry.cross3_sub_left]
theorem mulCross_sub_right (x y z : MulEuclideanSpace 3) :
    mulCross x (y - z) = mulCross x y - mulCross x z := by
  simp [← toEuclidean_inj, InnerProductGeometry.cross3_sub_right]
@[simp] theorem mulCross_smul_left (a : MulReal) (x y : MulEuclideanSpace 3) :
    mulCross (a • x) y = a • mulCross x y := by simp [← toEuclidean_inj]
@[simp] theorem mulCross_smul_right (a : MulReal) (x y : MulEuclideanSpace 3) :
    mulCross x (a • y) = a • mulCross x y := by simp [← toEuclidean_inj]
@[simp] theorem mulCross_neg_left (x y : MulEuclideanSpace 3) :
    mulCross (-x) y = -mulCross x y := by simp [← toEuclidean_inj]
@[simp] theorem mulCross_neg_right (x y : MulEuclideanSpace 3) :
    mulCross x (-y) = -mulCross x y := by simp [← toEuclidean_inj]
@[simp] theorem mulInner_self_mulCross (x y : MulEuclideanSpace 3) :
    mulInner x (mulCross x y) = 0 := by simp [mulInner_def]
@[simp] theorem mulInner_mulCross_self (x y : MulEuclideanSpace 3) :
    mulInner y (mulCross x y) = 0 := by simp [mulInner_def]
@[simp] theorem mulInner_mulCross_left_self (x y : MulEuclideanSpace 3) :
    mulInner (mulCross x y) x = 0 := by rw [mulInner_comm, mulInner_self_mulCross]
@[simp] theorem mulInner_mulCross_right_self (x y : MulEuclideanSpace 3) :
    mulInner (mulCross x y) y = 0 := by rw [mulInner_comm, mulInner_mulCross_self]

/-- Multiplicative Lagrange norm identity. -/
theorem mulNorm_mulCross_sq (x y : MulEuclideanSpace 3) :
    mulNorm (mulCross x y) ^ 2 = mulNorm x ^ 2 * mulNorm y ^ 2 - mulInner x y ^ 2 := by
  rw [← mulLog_inj, mulLog_pow, mulLog_mulNorm, toEuclidean_mulCross, mulLog_sub, mulLog_mul,
    mulLog_pow, mulLog_pow, mulLog_pow, mulLog_mulNorm, mulLog_mulNorm, mulLog_mulInner]
  exact InnerProductGeometry.norm_cross3_sq (toEuclidean x) (toEuclidean y)

/-- Two vectors $x, y \in \mathbb{E}_*^n$ are multiplicatively collinear when linearly dependent
over $\mathbb{R}_*$. -/
def IsMulCollinear {n : ℕ} (x y : MulEuclideanSpace n) : Prop :=
  ∃ a b : MulReal, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0
theorem isMulCollinear_def {n : ℕ} (x y : MulEuclideanSpace n) :
    IsMulCollinear x y ↔ ∃ a b : MulReal, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := Iff.rfl
theorem isMulCollinear_comm {n : ℕ} {x y : MulEuclideanSpace n} :
    IsMulCollinear x y ↔ IsMulCollinear y x := by
  constructor <;> rintro ⟨a, b, hab, heq⟩ <;> exact ⟨b, a, hab.symm, by rwa [add_comm]⟩

/-- Scalar-multiple characterization of multiplicative collinearity. -/
theorem isMulCollinear_iff_exists_smul {n : ℕ} {x y : MulEuclideanSpace n} :
    IsMulCollinear x y ↔ x = 0 ∨ ∃ c : MulReal, y = c • x := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    by_cases hb : b = 0
    · left; rw [hb, zero_smul, add_zero] at heq
      exact (smul_eq_zero.mp heq).resolve_left (hab.resolve_right (not_not.mpr hb))
    · right; refine ⟨-(b⁻¹ * a), ?_⟩
      have hby : b • y = -(a • x) := eq_neg_of_add_eq_zero_right heq
      calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = -(b⁻¹ * a) • x := by rw [hby, smul_neg, smul_smul, neg_smul]
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp⟩
    · exact ⟨c, -1, Or.inr (neg_ne_zero.mpr one_ne_zero), by simp [neg_smul]⟩

/-- Vanishing of `mulCross x y` characterizes multiplicative collinearity. -/
theorem mulCross_eq_zero_iff_collinear (x y : MulEuclideanSpace 3) :
    mulCross x y = 0 ↔ IsMulCollinear x y := by
  constructor
  · intro h; rw [isMulCollinear_iff_exists_smul]
    by_cases hx : x = 0
    · exact Or.inl hx
    · right; let c := mulInner x y / mulNorm x ^ 2; refine ⟨c, ?_⟩
      have hxnorm : mulNorm x ≠ 0 := mt mulNorm_eq_zero_iff.mp hx
      have hlag := mulNorm_mulCross_sq x y
      rw [h, mulNorm_zero, zero_pow two_ne_zero] at hlag
      have hsq : mulInner x y ^ 2 = mulNorm x ^ 2 * mulNorm y ^ 2 := by linarith [hlag.symm]
      have hdiff : mulNorm (y - c • x) ^ 2 = 0 := by
        rw [mulNorm_sq, mulInner_sub_left, mulInner_sub_right, mulInner_sub_right,
          mulInner_smul_left, mulInner_smul_right, mulInner_smul_left, mulInner_smul_right,
          mulInner_comm y x, ← mulNorm_sq y, ← mulNorm_sq x,
          show mulNorm y ^ 2 - c * mulInner x y - (c * mulInner x y - c * (c * mulNorm x ^ 2)) =
            mulNorm y ^ 2 - 2 * c * mulInner x y + c ^ 2 * mulNorm x ^ 2 by ring]
        dsimp [c]; field_simp [hxnorm]; rw [hsq]; ring
      exact sub_eq_zero.mp (mulNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hdiff))
  · intro h; rcases isMulCollinear_iff_exists_smul.mp h with rfl | ⟨c, rfl⟩
    · exact mulCross_zero_left y
    · rw [mulCross_smul_right, mulCross_self, smul_zero]

/-! #### Multiplicative lines, planes, spheres, and proper rigid motions -/

/-- Multiplicative line passing through $P$ and multiplicatively parallel to $v$. -/
def mulLine {n : ℕ} (P v : MulEuclideanSpace n) : Set (MulEuclideanSpace n) :=
  {Q | ∃ t : MulReal, Q = P + t • v}
@[simp] theorem mem_mulLine_iff {n : ℕ} {P v Q : MulEuclideanSpace n} :
    Q ∈ mulLine P v ↔ ∃ t : MulReal, Q = P + t • v := Iff.rfl
theorem mem_mulLine_three_val_iff {P v Q : MulEuclideanSpace 3} :
    Q ∈ mulLine P v ↔ ∃ t : MulReal, ∀ i : Fin 3, (Q.coord i).val =
      Real.exp (Real.log (P.coord i).val + Real.log t.val * Real.log (v.coord i).val) := by
  simp only [mem_mulLine_iff, MulEuclideanSpace.ext_iff]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · intro i; rw [congrFun ht i, add_coord, smul_coord, val_add_eq_exp, val_mul_eq_exp, Real.log_exp]
  · funext i; ext; rw [ht i, add_coord, smul_coord, val_add_eq_exp, val_mul_eq_exp, Real.log_exp]

/-- Multiplicative plane passing through $P$ and multiplicatively orthogonal to $v$. -/
def mulPlane {n : ℕ} (P v : MulEuclideanSpace n) : Set (MulEuclideanSpace n) :=
  {Q | mulInner (Q - P) v = 0}
@[simp] theorem mem_mulPlane_iff {n : ℕ} {P v Q : MulEuclideanSpace n} :
    Q ∈ mulPlane P v ↔ mulInner (Q - P) v = 0 := Iff.rfl
theorem mem_mulPlane_three_val_iff {P v Q : MulEuclideanSpace 3} :
    Q ∈ mulPlane P v ↔
      Real.exp ((Real.log (Q.coord 0).val - Real.log (P.coord 0).val) * Real.log (v.coord 0).val +
        (Real.log (Q.coord 1).val - Real.log (P.coord 1).val) * Real.log (v.coord 1).val +
        (Real.log (Q.coord 2).val - Real.log (P.coord 2).val) * Real.log (v.coord 2).val) = 1 := by
  rw [mem_mulPlane_iff, ← mulLog_inj, mulLog_zero, mulLog_mulInner, PiLp.inner_apply,
    Fin.sum_univ_three, Real.exp_eq_one_iff]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, sub_coord, mulLog_sub]
  simp only [mulLog_eq_log_val]; constructor <;> intro h <;> linarith

/-- Multiplicative sphere in $\mathbb{E}_*^n$ centered at $C$ with radius $r$. -/
def mulSphere (n : ℕ) (C : MulEuclideanSpace n) (r : MulReal) : Set (MulEuclideanSpace n) :=
  {Q | mulNorm (Q - C) = r}
@[simp] theorem mem_mulSphere_iff {n : ℕ} {C Q : MulEuclideanSpace n} {r : MulReal} :
    Q ∈ mulSphere n C r ↔ mulNorm (Q - C) = r := Iff.rfl
theorem mem_mulSphere_three_val_iff {C Q : MulEuclideanSpace 3} {r : MulReal} (hr : 0 ≤ r) :
    Q ∈ mulSphere 3 C r ↔
      Real.exp ((Real.log (Q.coord 0).val - Real.log (C.coord 0).val) ^ 2 +
        (Real.log (Q.coord 1).val - Real.log (C.coord 1).val) ^ 2 +
        (Real.log (Q.coord 2).val - Real.log (C.coord 2).val) ^ 2) =
        Real.exp ((Real.log r.val) ^ 2) := by
  rw [mem_mulSphere_iff, ← sq_eq_sq₀ (mulNorm_nonneg (Q - C)) hr, mulNorm_sq, ← mulLog_inj,
    mulLog_mulInner, mulLog_pow, PiLp.inner_apply, Fin.sum_univ_three, Real.exp_eq_exp]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, sub_coord, mulLog_sub]
  simp only [mulLog_eq_log_val, ← sq]

/-- The unit multiplicative $2$-sphere $\mathbb{S}_*^2$ at $\mathbf{0}_*$ with radius $1_*$. -/
noncomputable def unitMulSphere2 : Set (MulEuclideanSpace 3) := mulSphere 3 0 1
theorem unitMulSphere2_def : unitMulSphere2 = mulSphere 3 0 1 := rfl
@[simp] theorem mem_unitMulSphere2_iff {Q : MulEuclideanSpace 3} :
    Q ∈ unitMulSphere2 ↔ mulNorm Q = 1 := by rw [unitMulSphere2_def, mem_mulSphere_iff, sub_zero]

/-- A map $F : \mathbb{E}_*^n \to \mathbb{E}_*^n$ is a **proper multiplicative rigid motion** if
$F(x) = A(x) +_* b$ for a `MulReal`-linear norm-preserving endomorphism $A$ with $\det A = 1_*$
and a translation $b \in \mathbb{E}_*^n$. -/
def IsProperMulRigidMotion {n : ℕ} (F : MulEuclideanSpace n → MulEuclideanSpace n) : Prop :=
  ∃ (A : MulEuclideanSpace n →ₗ[MulReal] MulEuclideanSpace n) (b : MulEuclideanSpace n),
    (∀ x, mulNorm (A x) = mulNorm x) ∧ LinearMap.det A = 1 ∧ ∀ x, F x = A x + b
theorem isProperMulRigidMotion_def {n : ℕ} (F : MulEuclideanSpace n → MulEuclideanSpace n) :
    IsProperMulRigidMotion F ↔
      ∃ (A : MulEuclideanSpace n →ₗ[MulReal] MulEuclideanSpace n) (b : MulEuclideanSpace n),
        (∀ x, mulNorm (A x) = mulNorm x) ∧ LinearMap.det A = 1 ∧ ∀ x, F x = A x + b := Iff.rfl
theorem isProperMulRigidMotion_id (n : ℕ) :
    IsProperMulRigidMotion (id : MulEuclideanSpace n → MulEuclideanSpace n) :=
  ⟨LinearMap.id, 0, fun _ ↦ rfl, LinearMap.det_id, fun x ↦ by simp⟩
theorem IsProperMulRigidMotion.comp {n : ℕ} {F G : MulEuclideanSpace n → MulEuclideanSpace n}
    (hF : IsProperMulRigidMotion F) (hG : IsProperMulRigidMotion G) :
    IsProperMulRigidMotion (F ∘ G) := by
  rcases hF with ⟨A, b, hAnorm, hAdet, hFeq⟩; rcases hG with ⟨B, c, hBnorm, hBdet, hGeq⟩
  refine ⟨A.comp B, A c + b, fun x ↦ (hAnorm (B x)).trans (hBnorm x),
    by rw [LinearMap.det_comp, hAdet, hBdet, mul_one], fun x ↦ by simp [hFeq, hGeq, add_assoc]⟩
theorem IsProperMulRigidMotion.dist_eq {n : ℕ} {F : MulEuclideanSpace n → MulEuclideanSpace n}
    (hF : IsProperMulRigidMotion F) (x y : MulEuclideanSpace n) :
    mulNorm (F x - F y) = mulNorm (x - y) := by
  rcases hF with ⟨A, b, hAnorm, -, hFeq⟩
  rw [hFeq x, hFeq y, add_sub_add_right_eq_sub, ← LinearMap.map_sub, hAnorm]

/-- Equivalence between `IsProperMulRigidMotion` and classical orientation-preserving rigid
motions of `EuclideanSpace ℝ (Fin n)` conjugated via `toEuclidean` and `ofEuclidean`. -/
theorem isProperMulRigidMotion_iff_euclidean {n : ℕ}
    (F : MulEuclideanSpace n → MulEuclideanSpace n) :
    IsProperMulRigidMotion F ↔
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : MulEuclideanSpace n),
        LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) = 1 ∧
        ∀ x, F x = ofEuclidean (L (toEuclidean x)) + b := by
  let bE := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis; let bM := mulBasisFun n
  constructor
  · rintro ⟨A, b, hAnorm, hAdet, hFeq⟩
    let L₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦ toEuclidean (A (ofEuclidean v))
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hL₀norm : ∀ v, ‖L₀ v‖ = ‖v‖ := fun v ↦ by
      simpa [L₀] using congrArg mulLog (hAnorm (ofEuclidean v))
    have hmat : LinearMap.toMatrix bE bE L₀ =
        mulLogRingEquiv.toRingHom.mapMatrix (LinearMap.toMatrix bM bM A) := by
      ext i j
      have hbas : ofEuclidean (bE j) = bM j := by
        rw [← toEuclidean_inj, toEuclidean_ofEuclidean]
        change EuclideanSpace.basisFun (Fin n) ℝ j = toEuclidean (mulBasisFun n j)
        rw [mulBasisFun_apply, toEuclidean_mulStdBasis]
      rw [LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        LinearMap.toMatrix_apply, show bE.repr (L₀ (bE j)) i = (L₀ (bE j)).ofLp i from rfl,
        mulBasisFun_repr]
      change mulLog ((A (ofEuclidean (bE j))).coord i) = mulLog ((A (bM j)).coord i); rw [hbas]
    have hdetL₀ : LinearMap.det L₀ = 1 := by
      rw [← LinearMap.det_toMatrix bE, hmat, ← RingHom.map_det, LinearMap.det_toMatrix, hAdet,
        map_one]
    let Le := L₀.equivOfDetNeZero (by rw [hdetL₀]; exact one_ne_zero)
    refine ⟨{ toLinearEquiv := Le, norm_map' := hL₀norm }, b, hdetL₀, fun x ↦ ?_⟩
    change F x = ofEuclidean (L₀ (toEuclidean x)) + b
    dsimp [L₀]; simp only [ofEuclidean_toEuclidean, hFeq x]
  · rintro ⟨L, b, hdet, hFeq⟩
    let A : MulEuclideanSpace n →ₗ[MulReal] MulEuclideanSpace n :=
      { toFun := fun x ↦ ofEuclidean (L (toEuclidean x))
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hAnorm : ∀ x, mulNorm (A x) = mulNorm x := fun x ↦ by
      rw [← mulLog_inj, mulLog_mulNorm, mulLog_mulNorm]; dsimp [A]
      rw [toEuclidean_ofEuclidean]; exact L.norm_map (toEuclidean x)
    have hmat : LinearMap.toMatrix bM bM A =
        mulLogRingEquiv.symm.toRingHom.mapMatrix (LinearMap.toMatrix bE bE
          (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
      ext i j
      have hbas : toEuclidean (bM j) = bE j := by
        change toEuclidean (mulBasisFun n j) = EuclideanSpace.basisFun (Fin n) ℝ j
        rw [mulBasisFun_apply, toEuclidean_mulStdBasis]
      rw [LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        LinearMap.toMatrix_apply, mulBasisFun_repr,
        show (bE.repr ((L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) (bE j))) i = (L (bE j)).ofLp i from rfl]
      dsimp [A]; rw [hbas]; rfl
    have hAdet : LinearMap.det A = 1 := by
      rw [← LinearMap.det_toMatrix bM, hmat, ← RingHom.map_det, LinearMap.det_toMatrix, hdet,
        map_one]
    exact ⟨A, b, hAnorm, hAdet, hFeq⟩

/-- Matrix `.val` characterization of `IsProperMulRigidMotion`. -/
theorem isProperMulRigidMotion_iff_matrix_val {n : ℕ}
    (F : MulEuclideanSpace n → MulEuclideanSpace n) :
    IsProperMulRigidMotion F ↔
      ∃ (M : Matrix (Fin n) (Fin n) ℝ) (b : MulEuclideanSpace n),
        Mᵀ * M = 1 ∧ M.det = 1 ∧ ∀ x i, ((F x).coord i).val =
          (b.coord i).val * Real.exp (∑ j : Fin n, M i j * Real.log (x.coord j).val) := by
  rw [isProperMulRigidMotion_iff_euclidean]
  let bE := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  constructor
  · rintro ⟨L, b, hdet, hFeq⟩
    let M := Matrix.toEuclideanLin.symm
      (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    have hML : Matrix.toEuclideanLin M =
        (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
      Matrix.toEuclideanLin.apply_symm_apply _
    refine ⟨M, b, ?_, ?_, fun x i ↦ ?_⟩
    · ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
      have hcol : ∀ m i, (L (bE m)).ofLp i = M i m := fun m i ↦ by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i)
          (LinearMap.congr_fun hML (bE m))
        simpa [Matrix.toLpLin_apply, bE, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
          PiLp.single_apply, Matrix.mulVec, dotProduct] using h.symm
      have hlhs : ∑ i : Fin n, Mᵀ j i * M i k = ⟪L (bE j), L (bE k)⟫ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [RCLike.inner_apply, conj_trivial, hcol, mul_comm]
      have hrhs : ⟪bE j, bE k⟫ = if j = k then (1 : ℝ) else 0 := by
        have hon := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
        rw [orthonormal_iff_ite] at hon; simpa [bE] using hon j k
      rw [hlhs, L.inner_map_map (bE j) (bE k), hrhs]
    · rw [← LinearMap.det_toLin bE M, ← Matrix.toEuclideanLin_eq_toLin_orthonormal, hML, hdet]
    · rw [hFeq x, add_coord, val_add, ofEuclidean_coord, val_mulOfReal, mul_comm]; congr 2
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i)
        (LinearMap.congr_fun hML (toEuclidean x))
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mulLog_eq_log_val] using h.symm
  · rintro ⟨M, b, hMorth, hMdet, hFeq⟩
    let L₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin M
    have hL₀inner : ∀ u v, ⟪L₀ u, L₀ v⟫ = ⟪u, v⟫ := fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, L₀, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hMorth,
        Matrix.one_mulVec]
    have hL₀norm : ∀ v, ‖L₀ v‖ = ‖v‖ := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hL₀inner v v]
    have hdetL₀ : LinearMap.det L₀ = 1 := by
      dsimp [L₀]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hMdet]
    let Le := L₀.equivOfDetNeZero (by rw [hdetL₀]; exact one_ne_zero)
    refine ⟨{ toLinearEquiv := Le, norm_map' := hL₀norm }, b, hdetL₀, fun x ↦ ?_⟩
    refine MulEuclideanSpace.ext (funext fun i ↦ ?_)
    rw [← mulLog_inj, add_coord, mulLog_add, ofEuclidean_coord, mulLog_mulOfReal,
      mulLog_eq_log_val, hFeq x i, Real.log_mul (val_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, ← mulLog_eq_log_val, add_comm]
    change _ = (L₀ (toEuclidean x)).ofLp i + mulLog (b.coord i)
    simp [L₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mulLog_eq_log_val]

/-! #### Multiplicative calculus for vector-valued curves -/

/-- Multiplicative differentiability of a curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^n$ at $t$
with multiplicative velocity $\gamma'$. -/
def HasMulVecDerivAt {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (γ' : MulEuclideanSpace n)
    (t : MulReal) : Prop :=
  ∀ i : Fin n, HasMulDerivAt (fun s ↦ (γ s).coord i) (γ'.coord i) t
theorem hasMulVecDerivAt_def {n : ℕ} (γ : MulReal → MulEuclideanSpace n)
    (γ' : MulEuclideanSpace n) (t : MulReal) :
    HasMulVecDerivAt γ γ' t ↔ ∀ i : Fin n, HasMulDerivAt (fun s ↦ (γ s).coord i) (γ'.coord i) t :=
  Iff.rfl

private theorem hasDerivAt_euclidean_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

theorem hasMulVecDerivAt_iff_hasDerivAt {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {γ' : MulEuclideanSpace n} {t : MulReal} :
    HasMulVecDerivAt γ γ' t ↔
      HasDerivAt (fun u : ℝ ↦ toEuclidean (γ (mulOfReal u))) (toEuclidean γ') (mulLog t) := by
  rw [hasMulVecDerivAt_def, hasDerivAt_euclidean_iff]
  exact forall_congr' fun i ↦ hasMulDerivAt_iff_hasDerivAt_log

/-- Multiplicative derivative $\gamma^*(t)$ of a vector-valued curve. -/
noncomputable def mulVecDeriv {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (t : MulReal) :
    MulEuclideanSpace n := ⟨fun i ↦ mulDeriv (fun s ↦ (γ s).coord i) t⟩
theorem mulVecDeriv_def {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (t : MulReal) :
    mulVecDeriv γ t = ⟨fun i ↦ mulDeriv (fun s ↦ (γ s).coord i) t⟩ := rfl
@[simp] theorem mulVecDeriv_coord {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (t : MulReal)
    (i : Fin n) : (mulVecDeriv γ t).coord i = mulDeriv (fun s ↦ (γ s).coord i) t := rfl

/-- Multiplicative differentiability predicate for vector-valued curves. -/
def MulVecDifferentiableAt {n : ℕ} (γ : MulReal → MulEuclideanSpace n) (t : MulReal) : Prop :=
  DifferentiableAt ℝ (fun u : ℝ ↦ toEuclidean (γ (mulOfReal u))) (mulLog t)

theorem HasMulVecDerivAt.unique {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {γ₁' γ₂' : MulEuclideanSpace n} {t : MulReal}
    (h₁ : HasMulVecDerivAt γ γ₁' t) (h₂ : HasMulVecDerivAt γ γ₂' t) : γ₁' = γ₂' :=
  MulEuclideanSpace.ext (funext fun i ↦ (h₁ i).unique (h₂ i))
theorem HasMulVecDerivAt.mulVecDeriv {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {γ' : MulEuclideanSpace n} {t : MulReal} (h : HasMulVecDerivAt γ γ' t) :
    mulVecDeriv γ t = γ' := MulEuclideanSpace.ext (funext fun i ↦ (h i).mulDeriv)
theorem HasMulVecDerivAt.mulVecDifferentiableAt {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {γ' : MulEuclideanSpace n} {t : MulReal} (h : HasMulVecDerivAt γ γ' t) :
    MulVecDifferentiableAt γ t := (hasMulVecDerivAt_iff_hasDerivAt.mp h).differentiableAt
theorem MulVecDifferentiableAt.hasMulVecDerivAt {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {t : MulReal} (h : MulVecDifferentiableAt γ t) : HasMulVecDerivAt γ (mulVecDeriv γ t) t := by
  intro i
  have hi := hasDerivAt_euclidean_iff.mp h.hasDerivAt i
  have hd : HasMulDerivAt (fun s ↦ (γ s).coord i)
      (mulOfReal ((deriv (fun u ↦ toEuclidean (γ (mulOfReal u))) (mulLog t)).ofLp i)) t := by
    rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_mulOfReal]; exact hi
  rwa [← hd.mulDeriv] at hd
theorem MulVecDifferentiableAt.toEuclidean_mulVecDeriv {n : ℕ}
    {γ : MulReal → MulEuclideanSpace n} {t : MulReal} (h : MulVecDifferentiableAt γ t) :
    toEuclidean (mulVecDeriv γ t) =
      deriv (fun u : ℝ ↦ toEuclidean (γ (mulOfReal u))) (mulLog t) := by
  rw [(hasMulVecDerivAt_iff_hasDerivAt.mp h.hasMulVecDerivAt).deriv]

/-- Multiplicative $C^k$-regularity for vector-valued curves
$\gamma : \mathbb{R}_* \to \mathbb{E}_*^n$. -/
def MulVecContDiffOn {n : ℕ} (k : WithTop ℕ∞) (γ : MulReal → MulEuclideanSpace n)
    (I : Set MulReal) : Prop :=
  ContDiffOn ℝ k (fun u : ℝ ↦ toEuclidean (γ (mulOfReal u))) (mulLog '' I)
theorem mulVecContDiffOn_def {n : ℕ} (k : WithTop ℕ∞) (γ : MulReal → MulEuclideanSpace n)
    (I : Set MulReal) :
    MulVecContDiffOn k γ I ↔
      ContDiffOn ℝ k (fun u : ℝ ↦ toEuclidean (γ (mulOfReal u))) (mulLog '' I) := Iff.rfl
theorem mulVecContDiffOn_iff_coord {n : ℕ} (k : WithTop ℕ∞) (γ : MulReal → MulEuclideanSpace n)
    (I : Set MulReal) :
    MulVecContDiffOn k γ I ↔ ∀ i : Fin n, MulContDiffOn k (fun s ↦ (γ s).coord i) I := by
  rw [mulVecContDiffOn_def,
    ← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).comp_contDiffOn_iff, contDiffOn_pi]
  rfl
theorem MulVecContDiffOn.hasMulVecDerivAt {n : ℕ} {k : WithTop ℕ∞}
    {γ : MulReal → MulEuclideanSpace n} {p q t : MulReal}
    (hγ : MulVecContDiffOn k γ (Set.Ioo p q)) (hk : 1 ≤ k) (ht : t ∈ Set.Ioo p q) :
    HasMulVecDerivAt γ (mulVecDeriv γ t) t :=
  fun i ↦ ((mulVecContDiffOn_iff_coord k γ (Set.Ioo p q)).mp hγ i).hasMulDerivAt hk ht

theorem hasMulVecDerivAt_const {n : ℕ} (c : MulEuclideanSpace n) (t : MulReal) :
    HasMulVecDerivAt (fun _ ↦ c) 0 t := fun i ↦ hasMulDerivAt_const (c.coord i) t
theorem HasMulVecDerivAt.add {n : ℕ} {u v : MulReal → MulEuclideanSpace n}
    {u' v' : MulEuclideanSpace n} {t : MulReal} (hu : HasMulVecDerivAt u u' t)
    (hv : HasMulVecDerivAt v v' t) : HasMulVecDerivAt (fun s ↦ u s + v s) (u' + v') t :=
  fun i ↦ (hu i).add (hv i)
theorem HasMulVecDerivAt.sub {n : ℕ} {u v : MulReal → MulEuclideanSpace n}
    {u' v' : MulEuclideanSpace n} {t : MulReal} (hu : HasMulVecDerivAt u u' t)
    (hv : HasMulVecDerivAt v v' t) : HasMulVecDerivAt (fun s ↦ u s - v s) (u' - v') t :=
  fun i ↦ (hu i).sub (hv i)
theorem HasMulVecDerivAt.neg {n : ℕ} {u : MulReal → MulEuclideanSpace n}
    {u' : MulEuclideanSpace n} {t : MulReal} (hu : HasMulVecDerivAt u u' t) :
    HasMulVecDerivAt (fun s ↦ -u s) (-u') t := fun i ↦ (hu i).neg

/-- **Metric Leibniz rule**:
$(\langle \mathbf{u}(t), \mathbf{v}(t) \rangle_*)^* =
\langle \mathbf{u}^*(t), \mathbf{v}(t) \rangle_* +_*
\langle \mathbf{u}(t), \mathbf{v}^*(t) \rangle_*$. -/
theorem hasMulDerivAt_mulInner {n : ℕ} {u v : MulReal → MulEuclideanSpace n}
    {u' v' : MulEuclideanSpace n} {t : MulReal}
    (hu : HasMulVecDerivAt u u' t) (hv : HasMulVecDerivAt v v' t) :
    HasMulDerivAt (fun s ↦ mulInner (u s) (v s)) (mulInner u' (v t) + mulInner (u t) v') t := by
  rw [hasMulDerivAt_iff_hasDerivAt_log]
  simpa [mulLog_add, mulLog_mulInner, add_comm] using
    (hasMulVecDerivAt_iff_hasDerivAt.mp hu).inner ℝ (hasMulVecDerivAt_iff_hasDerivAt.mp hv)
theorem mulDeriv_mulInner {n : ℕ} {u v : MulReal → MulEuclideanSpace n} {t : MulReal}
    (hu : MulVecDifferentiableAt u t) (hv : MulVecDifferentiableAt v t) :
    mulDeriv (fun s ↦ mulInner (u s) (v s)) t =
      mulInner (mulVecDeriv u t) (v t) + mulInner (u t) (mulVecDeriv v t) :=
  (hasMulDerivAt_mulInner hu.hasMulVecDerivAt hv.hasMulVecDerivAt).mulDeriv

theorem hasMulVecDerivAt_smul {n : ℕ} {f : MulReal → MulReal} {γ : MulReal → MulEuclideanSpace n}
    {f' : MulReal} {γ' : MulEuclideanSpace n} {t : MulReal} (hf : HasMulDerivAt f f' t)
    (hγ : HasMulVecDerivAt γ γ' t) :
    HasMulVecDerivAt (fun s ↦ f s • γ s) (f' • γ t + f t • γ') t := fun i ↦ hf.mul (hγ i)
theorem mulVecDeriv_smul {n : ℕ} {f : MulReal → MulReal} {γ : MulReal → MulEuclideanSpace n}
    {t : MulReal} (hf : MulDifferentiableAt f t) (hγ : MulVecDifferentiableAt γ t) :
    mulVecDeriv (fun s ↦ f s • γ s) t = mulDeriv f t • γ t + f t • mulVecDeriv γ t :=
  (hasMulVecDerivAt_smul hf.hasMulDerivAt hγ.hasMulVecDerivAt).mulVecDeriv

theorem hasMulVecDerivAt_mulCross {u v : MulReal → MulEuclideanSpace 3}
    {u' v' : MulEuclideanSpace 3} {t : MulReal}
    (hu : HasMulVecDerivAt u u' t) (hv : HasMulVecDerivAt v v' t) :
    HasMulVecDerivAt (fun s ↦ mulCross (u s) (v s))
      (mulCross u' (v t) + mulCross (u t) v') t := by
  rw [hasMulVecDerivAt_iff_hasDerivAt]
  simpa [toEuclidean_add, toEuclidean_mulCross] using InnerProductGeometry.hasDerivAt_cross3
    (hasMulVecDerivAt_iff_hasDerivAt.mp hu) (hasMulVecDerivAt_iff_hasDerivAt.mp hv)
theorem mulVecDeriv_mulCross {u v : MulReal → MulEuclideanSpace 3} {t : MulReal}
    (hu : MulVecDifferentiableAt u t) (hv : MulVecDifferentiableAt v t) :
    mulVecDeriv (fun s ↦ mulCross (u s) (v s)) t =
      mulCross (mulVecDeriv u t) (v t) + mulCross (u t) (mulVecDeriv v t) :=
  (hasMulVecDerivAt_mulCross hu.hasMulVecDerivAt hv.hasMulVecDerivAt).mulVecDeriv

/-! #### Section 1 planar multiplicative circle benchmark -/

/-- The introductory planar multiplicative circle parameterization
$\mathbf{x}(t) = (e^{\cos(\log t)}, e^{\sin(\log t)}) \in \mathbb{E}_*^2$. -/
noncomputable def introPlanarMulCircle (t : MulReal) : MulEuclideanSpace 2 :=
  ⟨![mulCos t, mulSin t]⟩
theorem introPlanarMulCircle_def (t : MulReal) :
    introPlanarMulCircle t = ⟨![mulCos t, mulSin t]⟩ := rfl
theorem introPlanarMulCircle_val (t : MulReal) :
    ((introPlanarMulCircle t).coord 0).val = Real.exp (Real.cos (Real.log t.val)) ∧
      ((introPlanarMulCircle t).coord 1).val = Real.exp (Real.sin (Real.log t.val)) :=
  ⟨val_mulCos t, val_mulSin t⟩

theorem mem_mulSphere_two_zero_one_val_iff (Q : MulEuclideanSpace 2) :
    Q ∈ mulSphere 2 0 1 ↔
      (Real.log (Q.coord 0).val) ^ 2 + (Real.log (Q.coord 1).val) ^ 2 = 1 := by
  rw [mem_mulSphere_iff, sub_zero, ← mulLog_inj, mulLog_mulNorm, mulLog_one]
  have hsqrt : ‖toEuclidean Q‖ = 1 ↔ ‖toEuclidean Q‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]⟩
  rw [hsqrt, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, mulLog_eq_log_val, ← sq]

/-- The image of `introPlanarMulCircle` equals the multiplicative circle `mulSphere 2 0 1`. -/
theorem range_introPlanarMulCircle : Set.range introPlanarMulCircle = mulSphere 2 0 1 := by
  ext Q; rw [Set.mem_range, mem_mulSphere_two_zero_one_val_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rw [(introPlanarMulCircle_val t).1, (introPlanarMulCircle_val t).2, Real.log_exp, Real.log_exp]
    exact Real.cos_sq_add_sin_sq (Real.log t.val)
  · intro h
    let z : ℂ := ⟨Real.log (Q.coord 0).val, Real.log (Q.coord 1).val⟩
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp only [z, ← sq]; rw [h, Real.sqrt_one]
    refine ⟨mulOfReal z.arg, MulEuclideanSpace.ext (funext fun i ↦ ?_)⟩
    fin_cases i
    · have hcos := Complex.norm_mul_cos_arg z; rw [hnorm, one_mul] at hcos
      rw [← mulLog_inj, introPlanarMulCircle_def]
      simpa [mulLog_mulCos] using hcos.trans (mulLog_eq_log_val _).symm
    · have hsin := Complex.norm_mul_sin_arg z; rw [hnorm, one_mul] at hsin
      rw [← mulLog_inj, introPlanarMulCircle_def]
      simpa [mulLog_mulSin] using hsin.trans (mulLog_eq_log_val _).symm

theorem hasMulVecDerivAt_introPlanarMulCircle (t : MulReal) :
    HasMulVecDerivAt introPlanarMulCircle ⟨![-mulSin t, mulCos t]⟩ t := fun i ↦ by
  fin_cases i <;> [exact hasMulDerivAt_mulCos t; exact hasMulDerivAt_mulSin t]

/-- `introPlanarMulCircle` is parameterized by multiplicative arc length everywhere:
$\|\mathbf{x}^*(t)\|_* = 1_*$. -/
theorem mulNorm_mulVecDeriv_introPlanarMulCircle (t : MulReal) :
    mulNorm (mulVecDeriv introPlanarMulCircle t) = 1 := by
  rw [(hasMulVecDerivAt_introPlanarMulCircle t).mulVecDeriv, ← mulLog_inj, mulLog_mulNorm,
    mulLog_one]
  have hsq : ‖toEuclidean (⟨![-mulSin t, mulCos t]⟩ : MulEuclideanSpace 2)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Real.sin_sq_add_cos_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

end MulEuclideanSpaceSection

end Papers.arxiv_2307_16782
