module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Elliott, Witold A. Krzymień,
   "Corrections, Improvements, and Comments on Some Gradshteyn and Ryzhik Integrals",
   arXiv:2307.14546 (v3), https://arxiv.org/abs/2307.14546. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.VerticalStirling

/-!
# Definitions and Parameter Algebra for Elliott–Krzymień (`arXiv:2307.14546v3`)

Core definitions, algebraic parameter identities, integrability lemmas, half-plane `Real.arctan2`
formulas, and `₀F₁`/`I_m` helper lemmas for Elliott and Krzymień, *Corrections, Improvements, and
Comments on Some Gradshteyn and Ryzhik Integrals* (`arXiv:2307.14546v3`).

## Main declarations

* `Papers.arxiv_2307_14546.paramA`, `paramB`, `paramC`, `paramD`, `paramX`, `paramY`,
  `paramYAlgConj`: parameters `A, B, C, D, X, Y` of Sections 1–2.
* `Papers.arxiv_2307_14546.paramA'`, `paramB'`, `paramC'`, `paramD'`: improved parameters
  `A', B', C', D'` of Section 5 (Eq. (5.3)).
* `Papers.arxiv_2307_14546.cplxParamA1`, `cplxParamA2`, `cplxParamB1`, `cplxParamB2`,
  `cplxParamC1`, `cplxParamC2`, `cplxParamD1`, `cplxParamD2`: complex-parameter constants
  `A₁, A₂, B₁, B₂, C₁, C₂, D₁, D₂` of Section 5 (Eq. (5.10)).
* `Papers.arxiv_2307_14546.complexIntegral`, `sinIntegral`, `cosIntegral`,
  `realSinIntegral`, `realCosIntegral`: the oscillatory exponential-trigonometric integrals.
* `Papers.arxiv_2307_14546.grOldF`, `grOldSin`, `grOldCos`: the original Gradshteyn–Ryzhik
  formulas (Eqs. (1.1), (1.2), (2.9)).
* `Papers.arxiv_2307_14546.case1ErrorCond`, `case2ErrorCond`, `case3ErrorCond`,
  `overallParamK`, `overallSignErrorCond`: branch-cut error conditions
  (Eqs. (4.2), (4.3), (4.4), (4.5), (4.6)).
* `Papers.arxiv_2307_14546.arctan2_of_im_pos`, `arctan2_of_im_neg`: upper and lower half-plane
  formulas for canonical `Real.arctan2` (Eq. (4.1)).

## Source correspondence

* `main_RCE090123_formatted.tex`:
  - Section 1–2: parameters, integrals, and Gradshteyn–Ryzhik formulas
    (Eqs. (1.1), (1.2), (2.1), (2.9)).
  - Section 4: `Real.arctan2` (Eq. (4.1)) and branch-cut conditions (Eqs. (4.2)–(4.6)).
  - Section 5: improved constants (Eq. (5.3)) and complex-parameter constants (Eq. (5.10)).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14546

open Complex Real

/-! ### Parameters and algebraic identities -/

/-- Parameter `A = p² - q² + a² - b²` of Section 1. -/
def paramA (p q a b : ℂ) : ℂ := p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2

/-- Unfolding lemma for `paramA`. -/
theorem paramA_def (p q a b : ℂ) :
    paramA p q a b = p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2 := by rfl

/-- Parameter `B = 2(pq + ab)` of Section 1. -/
def paramB (p q a b : ℂ) : ℂ := 2 * (p * q + a * b)

/-- Unfolding lemma for `paramB`. -/
theorem paramB_def (p q a b : ℂ) :
    paramB p q a b = 2 * (p * q + a * b) := by rfl

/-- Parameter `C = p² + q² - a² - b²` of Section 1. -/
def paramC (p q a b : ℂ) : ℂ := p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2

/-- Unfolding lemma for `paramC`. -/
theorem paramC_def (p q a b : ℂ) :
    paramC p q a b = p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2 := by rfl

/-- Parameter `D = 2(ap + bq)` of Section 1 (correcting the 8th-edition sign typo in G&R). -/
def paramD (p q a b : ℂ) : ℂ := 2 * (a * p + b * q)

/-- Unfolding lemma for `paramD`. -/
theorem paramD_def (p q a b : ℂ) :
    paramD p q a b = 2 * (a * p + b * q) := by rfl

/-- Contour parameter `X = ((p + b) + i(a - q)) / 2` of Section 2. -/
def paramX (p q a b : ℂ) : ℂ := ((p + b) + I * (a - q)) / 2

/-- Unfolding lemma for `paramX`. -/
theorem paramX_def (p q a b : ℂ) :
    paramX p q a b = ((p + b) + I * (a - q)) / 2 := by rfl

/-- Contour parameter `Y = ((p - b) + i(a + q)) / 2` of Section 2. -/
def paramY (p q a b : ℂ) : ℂ := ((p - b) + I * (a + q)) / 2

/-- Unfolding lemma for `paramY`. -/
theorem paramY_def (p q a b : ℂ) :
    paramY p q a b = ((p - b) + I * (a + q)) / 2 := by rfl

/-- Formal reflection `Y' = ((p - b) - i(a + q)) / 2`, equal to `conj (paramY p q a b)`
when `p, q, a, b` are real. -/
def paramYAlgConj (p q a b : ℂ) : ℂ := ((p - b) - I * (a + q)) / 2

/-- Unfolding lemma for `paramYAlgConj`. -/
theorem paramYAlgConj_def (p q a b : ℂ) :
    paramYAlgConj p q a b = ((p - b) - I * (a + q)) / 2 := by rfl

/-- For real parameters, `paramYAlgConj` equals `starRingEnd ℂ (paramY ...)`. -/
@[simp]
theorem paramYAlgConj_ofReal (p q a b : ℝ) :
    paramYAlgConj p q a b = starRingEnd ℂ (paramY p q a b) := by
  rw [paramYAlgConj_def, paramY_def]
  apply Complex.ext
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

/-- Real part of `paramX` for real inputs. -/
@[simp]
theorem paramX_ofReal_re (p q a b : ℝ) : (paramX p q a b).re = (p + b) / 2 := by
  rw [paramX_def]; simp [div_eq_mul_inv]

/-- Imaginary part of `paramX` for real inputs. -/
@[simp]
theorem paramX_ofReal_im (p q a b : ℝ) : (paramX p q a b).im = (a - q) / 2 := by
  rw [paramX_def]; simp [div_eq_mul_inv]

/-- Real part of `paramY` for real inputs. -/
@[simp]
theorem paramY_ofReal_re (p q a b : ℝ) : (paramY p q a b).re = (p - b) / 2 := by
  rw [paramY_def]; simp [div_eq_mul_inv]

/-- Imaginary part of `paramY` for real inputs. -/
@[simp]
theorem paramY_ofReal_im (p q a b : ℝ) : (paramY p q a b).im = (a + q) / 2 := by
  rw [paramY_def]; simp [div_eq_mul_inv]

/-- Algebraic identity `Y * Y' = ((b - p)² + (a + q)²) / 4` (for all complex `p, q, a, b`). -/
theorem paramY_mul_paramYAlgConj (p q a b : ℂ) :
    paramY p q a b * paramYAlgConj p q a b = ((b - p) ^ 2 + (a + q) ^ 2) / 4 := by
  rw [paramY_def, paramYAlgConj_def]
  ring_nf
  simp only [I_sq]
  ring

/-- For real `p, q, a, b`, `Y * conj Y = ((b - p)² + (a + q)²) / 4`. -/
theorem paramY_mul_conj (p q a b : ℝ) :
    paramY p q a b * starRingEnd ℂ (paramY p q a b) =
      (((b - p) ^ 2 + (a + q) ^ 2 : ℝ) : ℂ) / 4 := by
  rw [← paramYAlgConj_ofReal, paramY_mul_paramYAlgConj]
  push_cast; rfl

/-- Algebraic identity `X * Y' = (A - iB) / 4` (for all complex `p, q, a, b`). -/
theorem paramX_mul_paramYAlgConj (p q a b : ℂ) :
    paramX p q a b * paramYAlgConj p q a b = (paramA p q a b - I * paramB p q a b) / 4 := by
  rw [paramX_def, paramYAlgConj_def, paramA_def, paramB_def]
  ring_nf
  simp only [I_sq]
  ring

/-- For real `p, q, a, b`, `X * conj Y = (A - iB) / 4`. -/
theorem paramX_mul_conj_paramY (p q a b : ℝ) :
    paramX p q a b * starRingEnd ℂ (paramY p q a b) =
      (paramA p q a b - I * paramB p q a b) / 4 := by
  rw [← paramYAlgConj_ofReal, paramX_mul_paramYAlgConj]

/-- Algebraic identity `4 * X * Y = C + iD` (for all complex `p, q, a, b`). -/
theorem four_mul_paramX_mul_paramY (p q a b : ℂ) :
    4 * (paramX p q a b * paramY p q a b) = paramC p q a b + I * paramD p q a b := by
  rw [paramX_def, paramY_def, paramC_def, paramD_def]
  ring_nf
  simp only [I_sq]
  ring

/-- Improved parameter `A' = (p + b) / 2`. -/
def paramA' (p _q _a b : ℂ) : ℂ := (p + b) / 2

/-- Unfolding lemma for `paramA'`. -/
theorem paramA'_def (p q a b : ℂ) : paramA' p q a b = (p + b) / 2 := by rfl

/-- Improved parameter `B' = (a - q) / 2`. -/
def paramB' (_p q a _b : ℂ) : ℂ := (a - q) / 2

/-- Unfolding lemma for `paramB'`. -/
theorem paramB'_def (p q a b : ℂ) : paramB' p q a b = (a - q) / 2 := by rfl

/-- Improved parameter `C' = (p² + q² - a² - b²) / 4`. -/
def paramC' (p q a b : ℂ) : ℂ := (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2) / 4

/-- Unfolding lemma for `paramC'`. -/
theorem paramC'_def (p q a b : ℂ) :
    paramC' p q a b = (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2) / 4 := by rfl

/-- Improved parameter `D' = (ap + bq) / 2`. -/
def paramD' (p q a b : ℂ) : ℂ := (a * p + b * q) / 2

/-- Unfolding lemma for `paramD'`. -/
theorem paramD'_def (p q a b : ℂ) : paramD' p q a b = (a * p + b * q) / 2 := by rfl

/-- `A' + iB' = X`. -/
theorem paramA'_add_I_mul_paramB' (p q a b : ℂ) :
    paramA' p q a b + I * paramB' p q a b = paramX p q a b := by
  rw [paramA'_def, paramB'_def, paramX_def]; ring

/-- `C' + iD' = XY`. -/
theorem paramC'_add_I_mul_paramD' (p q a b : ℂ) :
    paramC' p q a b + I * paramD' p q a b = paramX p q a b * paramY p q a b := by
  rw [paramC'_def, paramD'_def]
  have h := four_mul_paramX_mul_paramY p q a b
  rw [paramC_def, paramD_def] at h
  linear_combination -h / 4

/-- For real `p, q, a, b`, `A' - iB' = conj X`. -/
theorem paramA'_sub_I_mul_paramB'_ofReal (p q a b : ℝ) :
    paramA' p q a b - I * paramB' p q a b = starRingEnd ℂ (paramX p q a b) := by
  rw [paramA'_def, paramB'_def, paramX_def]
  apply Complex.ext
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]; ring

/-- For real `p, q, a, b`, `C' - iD' = conj (X * Y)`. -/
theorem paramC'_sub_I_mul_paramD'_ofReal (p q a b : ℝ) :
    paramC' p q a b - I * paramD' p q a b =
      starRingEnd ℂ (paramX p q a b * paramY p q a b) := by
  rw [← paramC'_add_I_mul_paramD' p q a b, paramC'_def, paramD'_def]
  apply Complex.ext
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]; ring

/-- Complex-parameter constant `A₁`. -/
def cplxParamA1 (p q a b : ℂ) : ℝ := (p.re + a.im - q.im + b.re) / 2

/-- Unfolding lemma for `cplxParamA1`. -/
theorem cplxParamA1_def (p q a b : ℂ) :
    cplxParamA1 p q a b = (p.re + a.im - q.im + b.re) / 2 := by rfl

/-- Complex-parameter constant `A₂`. -/
def cplxParamA2 (p q a b : ℂ) : ℝ := (p.re - a.im + q.im + b.re) / 2

/-- Unfolding lemma for `cplxParamA2`. -/
theorem cplxParamA2_def (p q a b : ℂ) :
    cplxParamA2 p q a b = (p.re - a.im + q.im + b.re) / 2 := by rfl

/-- Complex-parameter constant `B₁`. -/
def cplxParamB1 (p q a b : ℂ) : ℝ := (p.im - a.re + q.re + b.im) / 2

/-- Unfolding lemma for `cplxParamB1`. -/
theorem cplxParamB1_def (p q a b : ℂ) :
    cplxParamB1 p q a b = (p.im - a.re + q.re + b.im) / 2 := by rfl

/-- Complex-parameter constant `B₂`. -/
def cplxParamB2 (p q a b : ℂ) : ℝ := (p.im + a.re - q.re + b.im) / 2

/-- Unfolding lemma for `cplxParamB2`. -/
theorem cplxParamB2_def (p q a b : ℂ) :
    cplxParamB2 p q a b = (p.im + a.re - q.re + b.im) / 2 := by rfl

/-- Complex-parameter constant `C₁`. -/
def cplxParamC1 (p q a b : ℂ) : ℝ :=
  ((p.re + a.im) ^ 2 + (q.re + b.im) ^ 2 - (p.im - a.re) ^ 2 - (q.im - b.re) ^ 2) / 4

/-- Unfolding lemma for `cplxParamC1`. -/
theorem cplxParamC1_def (p q a b : ℂ) :
    cplxParamC1 p q a b =
      ((p.re + a.im) ^ 2 + (q.re + b.im) ^ 2 - (p.im - a.re) ^ 2 - (q.im - b.re) ^ 2) / 4 := by
  rfl

/-- Complex-parameter constant `C₂`. -/
def cplxParamC2 (p q a b : ℂ) : ℝ :=
  ((p.re - a.im) ^ 2 + (q.re - b.im) ^ 2 - (p.im + a.re) ^ 2 - (q.im + b.re) ^ 2) / 4

/-- Unfolding lemma for `cplxParamC2`. -/
theorem cplxParamC2_def (p q a b : ℂ) :
    cplxParamC2 p q a b =
      ((p.re - a.im) ^ 2 + (q.re - b.im) ^ 2 - (p.im + a.re) ^ 2 - (q.im + b.re) ^ 2) / 4 := by
  rfl

/-- Complex-parameter constant `D₁`. -/
def cplxParamD1 (p q a b : ℂ) : ℝ :=
  ((p.im - a.re) * (p.re + a.im) + (q.im - b.re) * (q.re + b.im)) / 2

/-- Unfolding lemma for `cplxParamD1`. -/
theorem cplxParamD1_def (p q a b : ℂ) :
    cplxParamD1 p q a b =
      ((p.im - a.re) * (p.re + a.im) + (q.im - b.re) * (q.re + b.im)) / 2 := by rfl

/-- Complex-parameter constant `D₂`. -/
def cplxParamD2 (p q a b : ℂ) : ℝ :=
  ((p.im + a.re) * (p.re - a.im) + (q.im + b.re) * (q.re - b.im)) / 2

/-- Unfolding lemma for `cplxParamD2`. -/
theorem cplxParamD2_def (p q a b : ℂ) :
    cplxParamD2 p q a b =
      ((p.im + a.re) * (p.re - a.im) + (q.im + b.re) * (q.re - b.im)) / 2 := by rfl

/-! ### Four-quadrant `Real.arctan2` half-plane formulas and `₀F₁`/`I_m` lemmas -/

/-- Upper half-plane formula `\mathrm{atan2}(y, x) = \pi / 2 - \mathrm{atan}(x / y)`
for `y > 0`. -/
theorem arctan2_of_im_pos {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Real.arctan2 y x = Real.pi / 2 - Real.arctan (x / y) := by
  rw [Real.arctan2_def]
  exact Complex.arg_add_mul_I_of_pos hy

/-- Lower half-plane formula `\mathrm{atan2}(y, x) = -\pi / 2 - \mathrm{atan}(x / y)`
for `y < 0`. -/
theorem arctan2_of_im_neg {y : ℝ} (hy : y < 0) (x : ℝ) :
    Real.arctan2 y x = -(Real.pi / 2) - Real.arctan (x / y) := by
  rw [Real.arctan2_def]
  have hneg_im : 0 < -y := neg_pos.mpr hy
  have hconj : ((x : ℂ) + (y : ℂ) * I) = starRingEnd ℂ ((x : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  have hne : Complex.arg ((x : ℂ) + ((-y : ℝ) : ℂ) * I) ≠ Real.pi := by
    rw [Complex.arg_add_mul_I_of_pos hneg_im]
    have hlt := Real.arctan_lt_pi_div_two (x / (-y))
    have hgt := Real.neg_pi_div_two_lt_arctan (x / (-y))
    linarith [Real.pi_pos]
  rw [hconj, Complex.arg_conj, ite_eq_right (fun h ↦ absurd h hne),
    Complex.arg_add_mul_I_of_pos hneg_im, div_neg, Real.arctan_neg]
  ring

/-- Conjugation symmetry `₀F₁(; b₁; conj z) = conj (₀F₁(; b₁; z))` for real `b₁` avoiding
nonpositive integers (`b₁ + n ≠ 0` for all `n : ℕ`). -/
theorem hypergeometric0F1_ofReal_conj {b₁ : ℝ} (hb : ∀ n : ℕ, b₁ + n ≠ 0) (z : ℂ) :
    Complex.hypergeometric0F1 (b₁ : ℂ) (starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.hypergeometric0F1 (b₁ : ℂ) z) := by
  have hbC : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hb n)
  rw [Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hbC,
    Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hbC,
    map_mul, Complex.Gamma_ofReal, Complex.conj_ofReal,
    Complex.regularizedHGFun_zero_singleton_ofReal_conj]

/-- Relation between natural-order modified Bessel `I_m(z)` and confluent limit function
`₀F₁(; m + 1; (z / 2)²)`: `I_m(z) = (z / 2)^m / m! * ₀F₁(; m + 1; (z / 2)²)`. -/
theorem besselI_natCast_eq_cpow_mul_hypergeometric0F1 (m : ℕ) (z : ℂ) :
    Complex.besselI (m : ℂ) z =
      (z / 2) ^ m / (m.factorial : ℂ) *
        Complex.hypergeometric0F1 ((m : ℂ) + 1) ((z / 2) ^ 2) := by
  have hm : ∀ n : ℕ, (m : ℂ) + 1 + n ≠ 0 := fun n ↦ by
    rw [show (m : ℂ) + 1 + n = ((m + 1 + n : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hfac : ((m.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [Complex.besselI_def, Complex.cpow_natCast,
    Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hm,
    show (m : ℂ) + 1 = ((m : ℕ) : ℂ) + 1 by rfl, Complex.Gamma_nat_eq_factorial]
  field_simp [hfac]

/-! ### Integrals and Gradshteyn–Ryzhik formulas -/

/-- Complex exponential-trigonometric integral `f` of Eq.:
`∫₀^{2π} exp(p cos x + q sin x) exp(i(a cos x + b sin x - m x)) dx`. -/
def complexIntegral (p q a b : ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (p * Complex.cos x + q * Complex.sin x) *
      Complex.exp (I * (a * Complex.cos x + b * Complex.sin x - m * x))

/-- Unfolding lemma for `complexIntegral`. -/
theorem complexIntegral_def (p q a b : ℂ) (m : ℕ) :
    complexIntegral p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.exp (I * (a * Complex.cos x + b * Complex.sin x - m * x)) := by rfl

/-- Complex sine integral. -/
def sinIntegral (p q a b : ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (p * Complex.cos x + q * Complex.sin x) *
      Complex.sin (a * Complex.cos x + b * Complex.sin x - m * x)

/-- Unfolding lemma for `sinIntegral`. -/
theorem sinIntegral_def (p q a b : ℂ) (m : ℕ) :
    sinIntegral p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.sin (a * Complex.cos x + b * Complex.sin x - m * x) := by rfl

/-- Complex cosine integral. -/
def cosIntegral (p q a b : ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (p * Complex.cos x + q * Complex.sin x) *
      Complex.cos (a * Complex.cos x + b * Complex.sin x - m * x)

/-- Unfolding lemma for `cosIntegral`. -/
theorem cosIntegral_def (p q a b : ℂ) (m : ℕ) :
    cosIntegral p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (p * Complex.cos x + q * Complex.sin x) *
          Complex.cos (a * Complex.cos x + b * Complex.sin x - m * x) := by rfl

/-- Real-valued sine integral. -/
def realSinIntegral (p q a b : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Real.exp (p * Real.cos x + q * Real.sin x) *
      Real.sin (a * Real.cos x + b * Real.sin x - m * x)

/-- Unfolding lemma for `realSinIntegral`. -/
theorem realSinIntegral_def (p q a b : ℝ) (m : ℕ) :
    realSinIntegral p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.sin (a * Real.cos x + b * Real.sin x - m * x) := by rfl

/-- Real-valued cosine integral. -/
def realCosIntegral (p q a b : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    Real.exp (p * Real.cos x + q * Real.sin x) *
      Real.cos (a * Real.cos x + b * Real.sin x - m * x)

/-- Unfolding lemma for `realCosIntegral`. -/
theorem realCosIntegral_def (p q a b : ℝ) (m : ℕ) :
    realCosIntegral p q a b m =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.exp (p * Real.cos x + q * Real.sin x) *
          Real.cos (a * Real.cos x + b * Real.sin x - m * x) := by rfl

/-- Original Gradshteyn–Ryzhik formula for `f`. -/
def grOldF (p q a b : ℂ) (m : ℕ) : ℂ :=
  2 * Real.pi * ((b - p) ^ 2 + (a + q) ^ 2) ^ (-(m : ℂ) / 2) *
    (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
    Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))

/-- Unfolding lemma for `grOldF`. -/
theorem grOldF_def (p q a b : ℂ) (m : ℕ) :
    grOldF p q a b m =
      2 * Real.pi * ((b - p) ^ 2 + (a + q) ^ 2) ^ (-(m : ℂ) / 2) *
        (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
        Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
  rfl

/-- Original Gradshteyn–Ryzhik 3.937 1 formula. -/
def grOldSin (p q a b : ℝ) (m : ℕ) : ℂ :=
  I * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
    ((paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2)) -
     (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)))

/-- Unfolding lemma for `grOldSin`. -/
theorem grOldSin_def (p q a b : ℝ) (m : ℕ) :
    grOldSin p q a b m =
      I * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
        ((paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) *
          Complex.besselI (m : ℂ) ((paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2)) -
         (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
          Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
  rfl

/-- Original Gradshteyn–Ryzhik 3.937 2 formula. -/
def grOldCos (p q a b : ℝ) (m : ℕ) : ℂ :=
  Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
    ((paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2)) +
     (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)))

/-- Unfolding lemma for `grOldCos`. -/
theorem grOldCos_def (p q a b : ℝ) (m : ℕ) :
    grOldCos p q a b m =
      Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
        ((paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) *
          Complex.besselI (m : ℂ) ((paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2)) +
         (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
          Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
  rfl

/-! ### Branch-cut error conditions (Section 4) -/

/-- Case 1 sign-error condition. -/
def case1ErrorCond (p q a b : ℝ) : Prop :=
  ((|q| > |a| ∨ (q = -|a| ∧ q ≠ 0)) ∧ p < -(b * a / q)) ∨
    (q > |a| ∧ p = -(b * a / q)) ∨
    (q = 0 ∧ a = 0 ∧ p < -|b|)

/-- Unfolding lemma for `case1ErrorCond`. -/
theorem case1ErrorCond_iff (p q a b : ℝ) :
    case1ErrorCond p q a b ↔
      ((|q| > |a| ∨ (q = -|a| ∧ q ≠ 0)) ∧ p < -(b * a / q)) ∨
        (q > |a| ∧ p = -(b * a / q)) ∨
        (q = 0 ∧ a = 0 ∧ p < -|b|) := Iff.rfl

/-- Case 2 sign-error condition. -/
def case2ErrorCond (p q a b : ℝ) : Prop :=
  ((|a| > |q| ∨ (a = |q| ∧ a ≠ 0)) ∧ p < -(b * q / a)) ∨
    (a < -|q| ∧ p = -(b * q / a)) ∨
    (a = 0 ∧ q = 0 ∧ p < -|b|)

/-- Unfolding lemma for `case2ErrorCond`. -/
theorem case2ErrorCond_iff (p q a b : ℝ) :
    case2ErrorCond p q a b ↔
      ((|a| > |q| ∨ (a = |q| ∧ a ≠ 0)) ∧ p < -(b * q / a)) ∨
        (a < -|q| ∧ p = -(b * q / a)) ∨
        (a = 0 ∧ q = 0 ∧ p < -|b|) := Iff.rfl

/-- Case 3 sign-error condition. -/
def case3ErrorCond (p q a b : ℝ) : Prop := a = -q ∧ p < b

/-- Unfolding lemma for `case3ErrorCond`. -/
theorem case3ErrorCond_iff (p q a b : ℝ) :
    case3ErrorCond p q a b ↔ a = -q ∧ p < b := Iff.rfl

/-- Auxiliary ratio `K` of `\label{eq:K_def}`. -/
def overallParamK (q a : ℝ) : ℝ :=
  if |a| ≥ |q| ∧ a ≠ 0 then q / a
  else if |q| ≥ |a| ∧ q ≠ 0 then a / q
  else -1

/-- Unfolding lemma for `overallParamK`. -/
theorem overallParamK_def (q a : ℝ) :
    overallParamK q a =
      if |a| ≥ |q| ∧ a ≠ 0 then q / a
      else if |q| ≥ |a| ∧ q ≠ 0 then a / q
      else -1 := by rfl

/-- Overall sign-error condition. -/
def overallSignErrorCond (p q a b : ℝ) : Prop :=
  p < -(b * overallParamK q a) ∨
    ((a < -|q| ∨ q > |a|) ∧ p = -(b * overallParamK q a))

/-- Unfolding lemma for `overallSignErrorCond`. -/
theorem overallSignErrorCond_iff (p q a b : ℝ) :
    overallSignErrorCond p q a b ↔
      p < -(b * overallParamK q a) ∨
        ((a < -|q| ∨ q > |a|) ∧ p = -(b * overallParamK q a)) := Iff.rfl

instance instDecidableCase1ErrorCond (p q a b : ℝ) :
    Decidable (case1ErrorCond p q a b) :=
  Classical.propDecidable _

instance instDecidableCase2ErrorCond (p q a b : ℝ) :
    Decidable (case2ErrorCond p q a b) :=
  Classical.propDecidable _

instance instDecidableCase3ErrorCond (p q a b : ℝ) :
    Decidable (case3ErrorCond p q a b) :=
  Classical.propDecidable _

instance instDecidableOverallSignErrorCond (p q a b : ℝ) :
    Decidable (overallSignErrorCond p q a b) :=
  Classical.propDecidable _

end Papers.arxiv_2307_14546

end
