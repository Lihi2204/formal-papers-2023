module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v1),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2: Preliminary Observations — Transform and Critical Points

This module formalizes Section 2 ("Preliminary observations") of Alexey Kanel-Belov and
Rodion Zaytsev, *"Insolvability of $x^x = a$ in elementary functions"* (`arXiv:2312.02174v1`):

1. **Section 2.1 (Transform)**:
   - Taking the logarithm twice on $x^x = a$ yields $\ln(x) + \ln\ln(x) = \ln\ln(a)$.
   - Under the elementary change of variables $z = \ln\ln(x)$ and $b = \ln\ln(a)$ (with inverse
     $x = e^{e^z}$ and $a = e^{e^b}$), the equation $x^x = a$ is transformed into the equivalent
     equation $z + e^z = b$ (renamed $z + e^z = a$).
2. **Section 2.2 (Critical points)**:
   - The transformed entire map $f(z) = z + e^z$ (`expAddMap`) has derivative
     $f'(z) = 1 + e^z$.
   - The critical points of $f$ are characterized by
     $f'(z) = 0 \iff e^z = -1 \iff \exists n \in \mathbb{Z},\ z = (2n + 1)\pi i$
     (`criticalPoint n`), all located along the imaginary axis
     ($\mathrm{Re}(z_n) = 0$, $\mathrm{Im}(z_n) = (2n+1)\pi$).
   - The corresponding critical values are
     $a_n = f(z_n) = (2n + 1)\pi i - 1 = z_n - 1$ (`criticalValue n`), shifted to the left of $z_n$
     by $1$ ($\mathrm{Re}(a_n) = -1$, $\mathrm{Im}(a_n) = (2n+1)\pi$).
   - The second derivative satisfies $f''(z) = e^z \neq 0$ for all $z \in \mathbb{C}$, and
     $f''(z_n) = -1 \neq 0$, establishing that every critical point $z_n$ is of first order.

## Main declarations

* `Papers.«arxiv-2312.02174».expAddMap`: the complex map $f(z) = z + e^z$.
* `Papers.«arxiv-2312.02174».realExpAddMap`: the real restriction $f_{\mathbb{R}}(x) = x + e^x$.
* `Papers.«arxiv-2312.02174».doubleExp`, `Papers.«arxiv-2312.02174».doubleLog`:
  the elementary transforms $z \mapsto e^{e^z}$ and $x \mapsto \ln\ln(x)$ on $\mathbb{C}$.
* `Papers.«arxiv-2312.02174».realDoubleExp`, `Papers.«arxiv-2312.02174».realDoubleLog`:
  the elementary transforms $z \mapsto e^{e^z}$ and $x \mapsto \ln\ln(x)$ on $\mathbb{R}$.
* `Papers.«arxiv-2312.02174».real_rpow_self_eq_iff_log_add_log_log`:
  $x^x = a \iff \ln(x) + \ln\ln(x) = \ln\ln(a)$ for $x > 1, a > 1$.
* `Papers.«arxiv-2312.02174».real_rpow_self_eq_iff_realExpAddMap`:
  $x^x = a \iff z + e^z = b$ under $z = \ln\ln(x), b = \ln\ln(a)$.
* `Papers.«arxiv-2312.02174».critIm`: the imaginary height $y_n = (2n + 1)\pi$.
* `Papers.«arxiv-2312.02174».criticalPoint`: the $n$-th critical point $z_n = (2n + 1)\pi i$.
* `Papers.«arxiv-2312.02174».criticalValue`: the $n$-th critical value $a_n = (2n + 1)\pi i - 1$.
* `Papers.«arxiv-2312.02174».deriv_expAddMap_eq_zero_iff`:
  $f'(z) = 0 \iff \exists n \in \mathbb{Z},\ z = z_n$.
* `Papers.«arxiv-2312.02174».expAddMap_criticalPoint`: $f(z_n) = a_n$.
* `Papers.«arxiv-2312.02174».deriv_deriv_expAddMap_ne_zero`: $f''(z) = e^z \neq 0$.
* `Papers.«arxiv-2312.02174».realRoot`: the unique real root $x_0$ of $x + e^x = 0$.
* `Papers.«arxiv-2312.02174».realRoot_lt_neg_half`: $x_0 < -1/2$ (and $2x_0 < -1$).
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Real Set

/-! ### Section 2.1: Transform of $x^x = a$ to $z + e^z = a$ -/

/-- The transformed holomorphic function $f(z) = z + e^z$ on $\mathbb{C}$
(Section 2.1, equations (65)–(67), and Section 2.2, equation (71)). -/
noncomputable def expAddMap (z : ℂ) : ℂ :=
  z + Complex.exp z

theorem expAddMap_def (z : ℂ) : expAddMap z = z + Complex.exp z := by rfl

@[grind =]
theorem expAddMap_apply (z : ℂ) : expAddMap z = z + Complex.exp z := by rfl

@[simp]
theorem expAddMap_re (z : ℂ) : (expAddMap z).re = z.re + Real.exp z.re * Real.cos z.im := by
  simp [expAddMap, Complex.exp_re]

@[simp]
theorem expAddMap_im (z : ℂ) : (expAddMap z).im = z.im + Real.exp z.re * Real.sin z.im := by
  simp [expAddMap, Complex.exp_im]

/-- The real restriction $f_{\mathbb{R}}(x) = x + e^x$ on $\mathbb{R}$ (Section 3.1, Figure 1). -/
noncomputable def realExpAddMap (x : ℝ) : ℝ :=
  x + Real.exp x

theorem realExpAddMap_def (x : ℝ) : realExpAddMap x = x + Real.exp x := by rfl

@[grind =]
theorem realExpAddMap_apply (x : ℝ) : realExpAddMap x = x + Real.exp x := by rfl

@[simp]
theorem expAddMap_ofReal (x : ℝ) : expAddMap (x : ℂ) = (realExpAddMap x : ℂ) := by
  simp [expAddMap, realExpAddMap, Complex.ofReal_exp]

/-- The complex double-exponential transform $z \mapsto e^{e^z}$, inverse to $x \mapsto \ln\ln(x)$
(Section 2.1, equation (63)). -/
noncomputable def doubleExp (z : ℂ) : ℂ :=
  Complex.exp (Complex.exp z)

theorem doubleExp_def (z : ℂ) : doubleExp z = Complex.exp (Complex.exp z) := by rfl

@[grind =]
theorem doubleExp_apply (z : ℂ) : doubleExp z = Complex.exp (Complex.exp z) := by rfl

/-- The complex double-logarithm transform $x \mapsto \ln\ln(x)$ (Section 2.1, equation (63)). -/
noncomputable def doubleLog (x : ℂ) : ℂ :=
  Complex.log (Complex.log x)

theorem doubleLog_def (x : ℂ) : doubleLog x = Complex.log (Complex.log x) := by rfl

@[grind =]
theorem doubleLog_apply (x : ℂ) : doubleLog x = Complex.log (Complex.log x) := by rfl

/-- The real double-exponential transform $z \mapsto e^{e^z}$ (Section 2.1, equation (63)). -/
noncomputable def realDoubleExp (z : ℝ) : ℝ :=
  Real.exp (Real.exp z)

theorem realDoubleExp_def (z : ℝ) : realDoubleExp z = Real.exp (Real.exp z) := by rfl

@[grind =]
theorem realDoubleExp_apply (z : ℝ) : realDoubleExp z = Real.exp (Real.exp z) := by rfl

/-- The real double-logarithm transform $x \mapsto \ln\ln(x)$ (Section 2.1, equation (63)). -/
noncomputable def realDoubleLog (x : ℝ) : ℝ :=
  Real.log (Real.log x)

theorem realDoubleLog_def (x : ℝ) : realDoubleLog x = Real.log (Real.log x) := by rfl

@[grind =]
theorem realDoubleLog_apply (x : ℝ) : realDoubleLog x = Real.log (Real.log x) := by rfl

theorem one_lt_realDoubleExp (z : ℝ) : 1 < realDoubleExp z := by
  rw [realDoubleExp_apply]
  exact Real.one_lt_exp_iff.mpr (Real.exp_pos z)

theorem realDoubleExp_pos (z : ℝ) : 0 < realDoubleExp z :=
  lt_trans zero_lt_one (one_lt_realDoubleExp z)

@[simp]
theorem realDoubleLog_realDoubleExp (z : ℝ) : realDoubleLog (realDoubleExp z) = z := by
  simp [realDoubleLog, realDoubleExp]

theorem realDoubleExp_realDoubleLog {x : ℝ} (hx : 1 < x) :
    realDoubleExp (realDoubleLog x) = x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  simp [realDoubleExp, realDoubleLog, Real.exp_log hlog, Real.exp_log hxpos]

/-- **Double-Logarithm Equation (Section 2.1, equation (61))**:
Taking the logarithm twice on both sides of $x^x = a$ (for $x > 1, a > 1$) yields the equivalent
equation $\ln(x) + \ln\ln(x) = \ln\ln(a)$. -/
theorem real_rpow_self_eq_iff_log_add_log_log {x a : ℝ} (hx : 1 < x) (ha : 1 < a) :
    x ^ x = a ↔ Real.log x + Real.log (Real.log x) = Real.log (Real.log a) := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hapos : 0 < a := lt_trans zero_lt_one ha
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hxlogx : 0 < x * Real.log x := mul_pos hxpos hlogx
  have hpowpos : 0 < x ^ x := Real.rpow_pos_of_pos hxpos x
  calc
    x ^ x = a ↔ Real.log (x ^ x) = Real.log a :=
      ⟨fun h => h ▸ rfl, fun h => Real.log_injOn_pos hpowpos hapos h⟩
    _ ↔ x * Real.log x = Real.log a := by rw [Real.log_rpow hxpos]
    _ ↔ Real.log (x * Real.log x) = Real.log (Real.log a) :=
      ⟨fun h => h ▸ rfl, fun h => Real.log_injOn_pos hxlogx hloga h⟩
    _ ↔ Real.log x + Real.log (Real.log x) = Real.log (Real.log a) := by
      rw [Real.log_mul (ne_of_gt hxpos) (ne_of_gt hlogx)]

/-- **Equivalence with $z + e^z = b$ under $z = \ln\ln(x), b = \ln\ln(a)$
(Section 2.1, equations (63)–(65))**:
For $x > 1$ and $a > 1$, setting $z = \ln\ln(x)$ and $b = \ln\ln(a)$ transforms $x^x = a$
into $z + e^z = b$. -/
theorem real_rpow_self_eq_iff_realExpAddMap {x a : ℝ} (hx : 1 < x) (ha : 1 < a) :
    x ^ x = a ↔ realExpAddMap (realDoubleLog x) = realDoubleLog a := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  rw [real_rpow_self_eq_iff_log_add_log_log hx ha, realExpAddMap_apply, realDoubleLog_apply,
    realDoubleLog_apply, Real.exp_log hlogx, add_comm]

/-- **Inverse Transform Equivalence (Section 2.1, equations (63)–(65))**:
For any $z, b \in \mathbb{R}$, $z + e^z = b$ holds if and only if $x = e^{e^z}$ and $a = e^{e^b}$
satisfy $x^x = a$. -/
theorem realExpAddMap_eq_iff_rpow_self (z b : ℝ) :
    realExpAddMap z = b ↔
      (realDoubleExp z) ^ (realDoubleExp z) = realDoubleExp b := by
  have h := real_rpow_self_eq_iff_realExpAddMap (one_lt_realDoubleExp z) (one_lt_realDoubleExp b)
  simpa [realDoubleLog_realDoubleExp] using h.symm

/-- **Complex Transform Identity (Section 2.1, equations (63)–(65))**:
For any $z, b \in \mathbb{C}$, if $z + e^z = b$, then for $x = e^{e^z}$ and the branch
$w = e^z$ of $\ln(x)$ (satisfying $e^w = x$), one has $\exp(x \cdot w) = e^{e^b}$. -/
theorem expAddMap_eq_imp_doubleExp {z b : ℂ} (h : expAddMap z = b) :
    Complex.exp (doubleExp z * Complex.exp z) = doubleExp b := by
  rw [doubleExp_apply, doubleExp_apply, ← Complex.exp_add, add_comm (Complex.exp z) z]
  exact congrArg (fun w => Complex.exp (Complex.exp w)) h

/-- Inductive syntax of elementary expressions in one complex variable $a$, built from complex
constants, the variable $a$, field operations ($+, -, \times, /$), $\exp$, and $\ln$
(Section 1, line 55: *"compositions and algebraic operations of the logarithm, exponent and
identity functions"*, and Section 2.1, line 62). -/
inductive ElementaryExpr : Type
  | const (c : ℂ) : ElementaryExpr
  | var : ElementaryExpr
  | add (e₁ e₂ : ElementaryExpr) : ElementaryExpr
  | sub (e₁ e₂ : ElementaryExpr) : ElementaryExpr
  | mul (e₁ e₂ : ElementaryExpr) : ElementaryExpr
  | div (e₁ e₂ : ElementaryExpr) : ElementaryExpr
  | exp (e : ElementaryExpr) : ElementaryExpr
  | log (e : ElementaryExpr) : ElementaryExpr

/-- Evaluation of an elementary expression on $\mathbb{C}$ using principal values of
$\exp$ and $\ln$. -/
noncomputable def ElementaryExpr.eval : ElementaryExpr → ℂ → ℂ
  | .const c, _ => c
  | .var, a => a
  | .add e₁ e₂, a => e₁.eval a + e₂.eval a
  | .sub e₁ e₂, a => e₁.eval a - e₂.eval a
  | .mul e₁ e₂, a => e₁.eval a * e₂.eval a
  | .div e₁ e₂, a => e₁.eval a / e₂.eval a
  | .exp e, a => Complex.exp (e.eval a)
  | .log e, a => Complex.log (e.eval a)

/-- Formal composition $e_1 \circ e_2$ of two elementary expressions, substituting $e_2$ for the
variable in $e_1$. -/
@[expose]
def ElementaryExpr.comp : ElementaryExpr → ElementaryExpr → ElementaryExpr
  | .const c, _ => .const c
  | .var, e₂ => e₂
  | .add e₁₁ e₁₂, e₂ => .add (e₁₁.comp e₂) (e₁₂.comp e₂)
  | .sub e₁₁ e₁₂, e₂ => .sub (e₁₁.comp e₂) (e₁₂.comp e₂)
  | .mul e₁₁ e₁₂, e₂ => .mul (e₁₁.comp e₂) (e₁₂.comp e₂)
  | .div e₁₁ e₁₂, e₂ => .div (e₁₁.comp e₂) (e₁₂.comp e₂)
  | .exp e₁, e₂ => .exp (e₁.comp e₂)
  | .log e₁, e₂ => .log (e₁.comp e₂)

@[simp]
theorem ElementaryExpr.eval_comp (e₁ e₂ : ElementaryExpr) (a : ℂ) :
    (e₁.comp e₂).eval a = e₁.eval (e₂.eval a) := by
  induction e₁ with
  | const c => rfl
  | var => rfl
  | add e₁₁ e₁₂ ih₁ ih₂ => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih₁, ih₂]
  | sub e₁₁ e₁₂ ih₁ ih₂ => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih₁, ih₂]
  | mul e₁₁ e₁₂ ih₁ ih₂ => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih₁, ih₂]
  | div e₁₁ e₁₂ ih₁ ih₂ => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih₁, ih₂]
  | exp e₁ ih => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih]
  | log e₁ ih => simp [ElementaryExpr.comp, ElementaryExpr.eval, ih]

/-- The elementary expression $z \mapsto e^{e^z}$ representing the Section 2.1 inverse transform
`doubleExp` (Section 2.1, equation (63)). -/
@[expose]
def doubleExpExpr : ElementaryExpr :=
  .exp (.exp .var)

theorem doubleExpExpr_def : doubleExpExpr = .exp (.exp .var) := by rfl

@[simp]
theorem eval_doubleExpExpr (z : ℂ) : doubleExpExpr.eval z = doubleExp z := by
  simp [doubleExpExpr, ElementaryExpr.eval, doubleExp_apply]

/-- The elementary expression $x \mapsto \ln\ln(x)$ representing the Section 2.1 forward transform
`doubleLog` (Section 2.1, equation (63)). -/
@[expose]
def doubleLogExpr : ElementaryExpr :=
  .log (.log .var)

theorem doubleLogExpr_def : doubleLogExpr = .log (.log .var) := by rfl

@[simp]
theorem eval_doubleLogExpr (x : ℂ) : doubleLogExpr.eval x = doubleLog x := by
  simp [doubleLogExpr, ElementaryExpr.eval, doubleLog_apply]

/-- Conjugating an elementary expression $e$ for $x(a)$ by the Section 2.1 transforms
$z = \ln\ln(x)$ and $a = e^{e^b}$ yields the transformed elementary expression
$b \mapsto \ln\ln(e(e^{e^b}))$ (Section 2.1, lines 62–66). -/
@[expose]
def toTransformedElementaryExpr (e : ElementaryExpr) : ElementaryExpr :=
  doubleLogExpr.comp (e.comp doubleExpExpr)

theorem toTransformedElementaryExpr_def (e : ElementaryExpr) :
    toTransformedElementaryExpr e = doubleLogExpr.comp (e.comp doubleExpExpr) := by rfl

@[simp]
theorem eval_toTransformedElementaryExpr (e : ElementaryExpr) (b : ℂ) :
    (toTransformedElementaryExpr e).eval b = doubleLog (e.eval (doubleExp b)) := by
  simp [toTransformedElementaryExpr]

/-- Conjugating an elementary expression $e$ for $z(b)$ by the inverse Section 2.1 transforms
$x = e^{e^z}$ and $b = \ln\ln(a)$ yields the elementary expression
$a \mapsto \exp(\exp(e(\ln\ln(a))))$ (Section 2.1, lines 62–66). -/
@[expose]
def fromTransformedElementaryExpr (e : ElementaryExpr) : ElementaryExpr :=
  doubleExpExpr.comp (e.comp doubleLogExpr)

theorem fromTransformedElementaryExpr_def (e : ElementaryExpr) :
    fromTransformedElementaryExpr e = doubleExpExpr.comp (e.comp doubleLogExpr) := by rfl

@[simp]
theorem eval_fromTransformedElementaryExpr (e : ElementaryExpr) (a : ℂ) :
    (fromTransformedElementaryExpr e).eval a = doubleExp (e.eval (doubleLog a)) := by
  simp [fromTransformedElementaryExpr]

/-! ### Section 2.2: Critical Points and Critical Values of $f(z) = z + e^z$ -/

/-- The imaginary coordinate $y_n = (2n + 1)\pi$ of the $n$-th critical point and critical value
(Section 2.2, lines 74–80, and Section 3.2, line 103). -/
noncomputable def critIm (n : ℤ) : ℝ :=
  (2 * (n : ℝ) + 1) * Real.pi

theorem critIm_def (n : ℤ) : critIm n = (2 * (n : ℝ) + 1) * Real.pi := by rfl

@[grind =]
theorem critIm_apply (n : ℤ) : critIm n = (2 * (n : ℝ) + 1) * Real.pi := by rfl

theorem critIm_injective : Function.Injective critIm := by
  intro m n h
  simp only [critIm] at h
  have h1 : 2 * (m : ℝ) + 1 = 2 * (n : ℝ) + 1 := mul_right_cancel₀ Real.pi_ne_zero h
  have h2 : (m : ℝ) = (n : ℝ) := by linarith
  exact Int.cast_injective h2

theorem critIm_ne_zero (n : ℤ) : critIm n ≠ 0 := by
  intro h
  have h1 : 2 * (n : ℝ) + 1 = 0 := by
    rcases mul_eq_zero.mp h with h0 | hpi
    · exact h0
    · exact absurd hpi Real.pi_ne_zero
  have h2 : (2 * n + 1 : ℤ) = 0 := by
    exact_mod_cast h1
  omega

/-- The $n$-th critical point $z_n = (2n + 1)\pi i$ of $f(z) = z + e^z$
(Section 2.2, equation (74) and line 81). -/
noncomputable def criticalPoint (n : ℤ) : ℂ :=
  (critIm n : ℂ) * Complex.I

theorem criticalPoint_def (n : ℤ) : criticalPoint n = (critIm n : ℂ) * Complex.I := by rfl

@[simp]
theorem criticalPoint_re (n : ℤ) : (criticalPoint n).re = 0 := by
  simp [criticalPoint]

@[simp]
theorem criticalPoint_im (n : ℤ) : (criticalPoint n).im = critIm n := by
  simp [criticalPoint]

theorem criticalPoint_injective : Function.Injective criticalPoint := by
  intro m n h
  have him := congrArg Complex.im h
  simp only [criticalPoint_im] at him
  exact critIm_injective him

/-- The $n$-th critical value $a_n = f(z_n) = (2n + 1)\pi i - 1$ of $f(z) = z + e^z$
(Section 2.2, equation (79) and line 81). -/
noncomputable def criticalValue (n : ℤ) : ℂ :=
  (critIm n : ℂ) * Complex.I - 1

theorem criticalValue_def (n : ℤ) : criticalValue n = (critIm n : ℂ) * Complex.I - 1 := by rfl

/-- The critical values $a_n$ are shifted to the left of the critical points $z_n$ by $1$
(Section 2.2, lines 79–81). -/
theorem criticalValue_eq_criticalPoint_sub_one (n : ℤ) :
    criticalValue n = criticalPoint n - 1 := by rfl

@[simp]
theorem criticalValue_re (n : ℤ) : (criticalValue n).re = -1 := by
  simp [criticalValue]

@[simp]
theorem criticalValue_im (n : ℤ) : (criticalValue n).im = critIm n := by
  simp [criticalValue]

theorem criticalValue_injective : Function.Injective criticalValue := by
  intro m n h
  have him := congrArg Complex.im h
  simp only [criticalValue_im] at him
  exact critIm_injective him

/-- At every $z_n = (2n + 1)\pi i$, $\exp(z_n) = -1$ (Section 2.2, equation (74)). -/
@[simp]
theorem exp_criticalPoint (n : ℤ) : Complex.exp (criticalPoint n) = -1 := by
  have hsplit : criticalPoint n =
      (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    simp only [criticalPoint, critIm, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

/-- **Evaluation at Critical Points (Section 2.2, equation (79))**:
$f(z_n) = f((2n + 1)\pi i) = (2n + 1)\pi i - 1 = a_n$. -/
@[simp]
theorem expAddMap_criticalPoint (n : ℤ) : expAddMap (criticalPoint n) = criticalValue n := by
  rw [expAddMap_apply, exp_criticalPoint, criticalValue_eq_criticalPoint_sub_one]
  ring

/-- The map $f(z) = z + e^z$ has complex derivative $f'(z) = 1 + e^z$ at every $z \in \mathbb{C}$
(Section 2.2, equation (71)). -/
theorem hasDerivAt_expAddMap (z : ℂ) : HasDerivAt expAddMap (1 + Complex.exp z) z :=
  (hasDerivAt_id z).add (Complex.hasDerivAt_exp z)

theorem differentiableAt_expAddMap (z : ℂ) : DifferentiableAt ℂ expAddMap z :=
  (hasDerivAt_expAddMap z).differentiableAt

theorem differentiable_expAddMap : Differentiable ℂ expAddMap :=
  differentiableAt_expAddMap

@[simp]
theorem deriv_expAddMap (z : ℂ) : deriv expAddMap z = 1 + Complex.exp z :=
  (hasDerivAt_expAddMap z).deriv

theorem deriv_expAddMap_eq : deriv expAddMap = fun z => 1 + Complex.exp z := by
  ext z
  exact deriv_expAddMap z

/-- $f'(z) = 0 \iff e^z = -1$ (Section 2.2, equation (74)). -/
theorem deriv_expAddMap_eq_zero_iff_exp_eq_neg_one (z : ℂ) :
    deriv expAddMap z = 0 ↔ Complex.exp z = -1 := by
  rw [deriv_expAddMap, add_comm, add_eq_zero_iff_eq_neg]

/-- $e^z = -1 \iff \exists n \in \mathbb{Z},\ z = (2n + 1)\pi i$ (Section 2.2, equation (74)). -/
theorem exp_eq_neg_one_iff_exists_criticalPoint (z : ℂ) :
    Complex.exp z = -1 ↔ ∃ n : ℤ, z = criticalPoint n := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
  · rw [hn]
    simp only [criticalPoint, critIm, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one]
    ring
  · rw [hn]
    simp only [criticalPoint, critIm, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one]
    ring

/-- **Characterization of Critical Points (Section 2.2, equation (74))**:
$f'(z) = 0 \iff \exists n \in \mathbb{Z},\ z = z_n = (2n + 1)\pi i$. -/
theorem deriv_expAddMap_eq_zero_iff (z : ℂ) :
    deriv expAddMap z = 0 ↔ ∃ n : ℤ, z = criticalPoint n := by
  rw [deriv_expAddMap_eq_zero_iff_exp_eq_neg_one, exp_eq_neg_one_iff_exists_criticalPoint]

theorem deriv_expAddMap_criticalPoint (n : ℤ) : deriv expAddMap (criticalPoint n) = 0 := by
  rw [deriv_expAddMap_eq_zero_iff]
  exact ⟨n, rfl⟩

/-- Every critical point of $f(z) = z + e^z$ lies on the imaginary axis
(Section 2.2, line 76: *"Notice that the critical points are all located along the imaginary
axis"*). -/
theorem re_eq_zero_of_deriv_expAddMap_eq_zero {z : ℂ} (hz : deriv expAddMap z = 0) :
    z.re = 0 := by
  rcases (deriv_expAddMap_eq_zero_iff z).mp hz with ⟨n, rfl⟩
  exact criticalPoint_re n

/-- $z_n$ is the unique critical point of $f$ in the fiber over the critical value $a_n$. -/
theorem deriv_eq_zero_and_expAddMap_eq_criticalValue_iff (z : ℂ) (n : ℤ) :
    deriv expAddMap z = 0 ∧ expAddMap z = criticalValue n ↔ z = criticalPoint n := by
  constructor
  · rintro ⟨hd, hf⟩
    rcases (deriv_expAddMap_eq_zero_iff z).mp hd with ⟨m, rfl⟩
    rw [expAddMap_criticalPoint] at hf
    exact congrArg criticalPoint (criticalValue_injective hf)
  · rintro rfl
    exact ⟨deriv_expAddMap_criticalPoint n, expAddMap_criticalPoint n⟩

/-- The second derivative $f''(z)$ is $\exp(z)$ at every $z \in \mathbb{C}$
(Section 2.2, equation (82)). -/
theorem hasDerivAt_deriv_expAddMap (z : ℂ) :
    HasDerivAt (deriv expAddMap) (Complex.exp z) z := by
  rw [deriv_expAddMap_eq]
  simpa using (Complex.hasDerivAt_exp z).const_add (1 : ℂ)

@[simp]
theorem deriv_deriv_expAddMap (z : ℂ) :
    deriv (deriv expAddMap) z = Complex.exp z :=
  (hasDerivAt_deriv_expAddMap z).deriv

/-- **First-Order Critical Points (Section 2.2, lines 82–83)**:
$f''(z) = e^z \neq 0$ for all $z \in \mathbb{C}$, so all critical points $z_n$ are of first order
(precisely two roots merge at each $z_n$). -/
theorem deriv_deriv_expAddMap_ne_zero (z : ℂ) :
    deriv (deriv expAddMap) z ≠ 0 := by
  rw [deriv_deriv_expAddMap]
  exact Complex.exp_ne_zero z

theorem deriv_deriv_expAddMap_criticalPoint (n : ℤ) :
    deriv (deriv expAddMap) (criticalPoint n) = -1 := by
  rw [deriv_deriv_expAddMap, exp_criticalPoint]

theorem deriv_deriv_expAddMap_criticalPoint_ne_zero (n : ℤ) :
    deriv (deriv expAddMap) (criticalPoint n) ≠ 0 :=
  deriv_deriv_expAddMap_ne_zero (criticalPoint n)

/-- The starting point $a = 0$ is not a critical value of $f(z) = z + e^z$
(Section 3.1, line 87). -/
theorem criticalValue_ne_zero (n : ℤ) : criticalValue n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [criticalValue_re, Complex.zero_re] at hre
  norm_num at hre

theorem zero_not_mem_range_criticalValue : (0 : ℂ) ∉ Set.range criticalValue := by
  rintro ⟨n, hn⟩
  exact criticalValue_ne_zero n hn

/-! ### Section 3.1: Existence, Uniqueness, and Bounds of the Real Root of $x + e^x = 0$ -/

theorem hasDerivAt_realExpAddMap (x : ℝ) : HasDerivAt realExpAddMap (1 + Real.exp x) x :=
  (hasDerivAt_id x).add (Real.hasDerivAt_exp x)

theorem differentiable_realExpAddMap : Differentiable ℝ realExpAddMap :=
  fun x => (hasDerivAt_realExpAddMap x).differentiableAt

@[continuity, fun_prop]
theorem continuous_realExpAddMap : Continuous realExpAddMap :=
  differentiable_realExpAddMap.continuous

theorem deriv_realExpAddMap (x : ℝ) : deriv realExpAddMap x = 1 + Real.exp x :=
  (hasDerivAt_realExpAddMap x).deriv

theorem deriv_realExpAddMap_pos (x : ℝ) : 0 < deriv realExpAddMap x := by
  rw [deriv_realExpAddMap]
  linarith [Real.exp_pos x]

/-- The real function $x \mapsto x + e^x$ is strictly increasing on $\mathbb{R}$
(Section 3.1, lines 88–92, Figure 1). -/
theorem strictMono_realExpAddMap : StrictMono realExpAddMap :=
  strictMono_id.add Real.exp_strictMono

theorem realExpAddMap_neg_one_lt_zero : realExpAddMap (-1) < 0 := by
  rw [realExpAddMap_apply]
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem zero_lt_realExpAddMap_neg_half : 0 < realExpAddMap (-1 / 2) := by
  rw [realExpAddMap_apply]
  have h : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2) :=
    Real.add_one_lt_exp (by norm_num)
  linarith

/-- There exists a real root of $x + e^x = 0$ in $[-1, -1/2]$ (Section 3.1, line 92). -/
theorem exists_realExpAddMap_eq_zero : ∃ x ∈ Icc (-1 : ℝ) (-1 / 2), realExpAddMap x = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (realExpAddMap (-1)) (realExpAddMap (-1 / 2)) :=
    ⟨le_of_lt realExpAddMap_neg_one_lt_zero, le_of_lt zero_lt_realExpAddMap_neg_half⟩
  exact intermediate_value_Icc (by norm_num) continuous_realExpAddMap.continuousOn h0

/-- **Uniqueness of the Real Root (Section 3.1, line 92)**:
There is a unique real root $x_0 \in \mathbb{R}$ of $x + e^x = 0$. -/
theorem existsUnique_realExpAddMap_eq_zero : ∃! x : ℝ, realExpAddMap x = 0 := by
  rcases exists_realExpAddMap_eq_zero with ⟨x₀, _, hx₀⟩
  exact ⟨x₀, hx₀, fun y hy => strictMono_realExpAddMap.injective (hy.trans hx₀.symm)⟩

/-- The unique real root $x_0$ of $x + e^x = 0$ (Section 3.1, line 92, and Section 3.2,
line 100). -/
noncomputable def realRoot : ℝ :=
  existsUnique_realExpAddMap_eq_zero.choose

theorem realRoot_def : realRoot = existsUnique_realExpAddMap_eq_zero.choose := by rfl

@[simp]
theorem realExpAddMap_realRoot : realExpAddMap realRoot = 0 :=
  existsUnique_realExpAddMap_eq_zero.choose_spec.1

theorem realRoot_add_exp_realRoot : realRoot + Real.exp realRoot = 0 :=
  realExpAddMap_realRoot

/-- $e^{x_0} = -x_0$ for the real root $x_0$ (Section 3.2, line 100). -/
@[simp]
theorem exp_realRoot : Real.exp realRoot = -realRoot := by
  linarith [realRoot_add_exp_realRoot]

@[simp]
theorem exp_ofReal_realRoot : Complex.exp (realRoot : ℂ) = -(realRoot : ℂ) := by
  rw [← Complex.ofReal_exp, exp_realRoot, Complex.ofReal_neg]

theorem expAddMap_realRoot : expAddMap (realRoot : ℂ) = 0 := by
  rw [expAddMap_ofReal, realExpAddMap_realRoot, Complex.ofReal_zero]

theorem realExpAddMap_eq_zero_iff (x : ℝ) : realExpAddMap x = 0 ↔ x = realRoot :=
  ⟨existsUnique_realExpAddMap_eq_zero.choose_spec.2 x, fun h => h ▸ realExpAddMap_realRoot⟩

theorem expAddMap_ofReal_eq_zero_iff (x : ℝ) : expAddMap (x : ℂ) = 0 ↔ x = realRoot := by
  rw [expAddMap_ofReal, Complex.ofReal_eq_zero, realExpAddMap_eq_zero_iff]

/-- In $\mathbb{C}$, $x_0$ is the unique root of $f(z) = 0$ on the real axis. -/
theorem expAddMap_eq_zero_and_im_eq_zero_iff (z : ℂ) :
    expAddMap z = 0 ∧ z.im = 0 ↔ z = (realRoot : ℂ) := by
  constructor
  · rintro ⟨hf, him⟩
    have hz : (z.re : ℂ) = z := Complex.ext rfl him.symm
    rw [← hz, expAddMap_ofReal_eq_zero_iff] at hf
    exact hz.symm.trans (congrArg Complex.ofReal hf)
  · rintro rfl
    exact ⟨expAddMap_realRoot, Complex.ofReal_im realRoot⟩

/-- Lower bound $-1 < x_0$ on the real root. -/
theorem neg_one_lt_realRoot : -1 < realRoot := by
  rw [← strictMono_realExpAddMap.lt_iff_lt, realExpAddMap_realRoot]
  exact realExpAddMap_neg_one_lt_zero

/-- **Upper Bound on the Real Root (Section 3.2, line 103)**:
$x_0 < -\frac{1}{2}$. -/
theorem realRoot_lt_neg_half : realRoot < -1 / 2 := by
  rw [← strictMono_realExpAddMap.lt_iff_lt, realExpAddMap_realRoot]
  exact zero_lt_realExpAddMap_neg_half

theorem realRoot_neg : realRoot < 0 :=
  lt_trans realRoot_lt_neg_half (by norm_num)

/-- $2 x_0 < -1 = \mathrm{Re}(a_k)$ (Section 3.2, lines 102–103). -/
theorem two_mul_realRoot_lt_neg_one : 2 * realRoot < -1 := by
  linarith [realRoot_lt_neg_half]

end Papers.arxiv_2312_02174

end
