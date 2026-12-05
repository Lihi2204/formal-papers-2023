module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Leake, "The Theory of Functional
   Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
   https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint
public import Mathlib.Data.Complex.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Univariate Theory of Functional Connections Example: `String → ℂ²`

This module formalizes the univariate string-to-`ℂ²` example from Section 4.2 of Carl Leake,
*The Theory of Functional Connections on Vector Spaces* (`arXiv:2302.10223`), instantiating the
general vector-space Theory of Functional Connections (TFC) framework from
`PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint` on `A = String`
with scalar field `F = ℂ` and target vector space `V = Fin 2 → ℂ` (see
`Papers.«arxiv-2302.10223».Examples.LowercaseStringComplex` for the explicit restriction to the
lowercase alphabetic subtype `{x : String // ∀ c ∈ x.toList, 'a' ≤ c ∧ c ≤ 'z'}`).

Given any free function `g : String → Fin 2 → ℂ`, the univariate TFC operator enforces the point
value constraint `u("tfc") = ![42i, 19 + 79i]` together with the two-point relative constraint
`u("dont") = u("panic")` using constant first support function `s₁(x) = 4 + 2i` and cipher-based
second support function `s₂(x) = cipherOne(x) + cipherTwo(x)`.

## Main declarations

- Alphabet cipher and support functions:
  `Papers.«arxiv-2302.10223».StringComplex.letterValue`,
  `Papers.«arxiv-2302.10223».StringComplex.letterValue_bounds`,
  `Papers.«arxiv-2302.10223».StringComplex.cipherOne`,
  `Papers.«arxiv-2302.10223».StringComplex.cipherTwo`,
  `Papers.«arxiv-2302.10223».StringComplex.supportOne`,
  `Papers.«arxiv-2302.10223».StringComplex.supportTwo`,
  `Papers.«arxiv-2302.10223».StringComplex.supportFun`,
  together with exact evaluations on `"tfc"`, `"dont"`, and `"panic"` (`cipherOne_tfc`,
  `cipherTwo_tfc`, `supportTwo_tfc`, `cipherOne_dont`, `cipherTwo_dont`, `supportTwo_dont`,
  `cipherOne_panic`, `cipherTwo_panic`, `supportTwo_panic`).
- Linear point-evaluation constraints and target data:
  `Papers.«arxiv-2302.10223».StringComplex.constraintWeights`,
  `Papers.«arxiv-2302.10223».StringComplex.constraintOp`,
  `Papers.«arxiv-2302.10223».StringComplex.constraintScalarOp`,
  `Papers.«arxiv-2302.10223».StringComplex.kappa`.
- Support matrix and exact rational-complex inverse:
  `Papers.«arxiv-2302.10223».StringComplex.supportMat`,
  `Papers.«arxiv-2302.10223».StringComplex.supportMat_eq`,
  `Papers.«arxiv-2302.10223».StringComplex.supportMat_det`,
  `Papers.«arxiv-2302.10223».StringComplex.supportMat_det_ne_zero`,
  `Papers.«arxiv-2302.10223».StringComplex.supportMat_inv`.
- Constrained expression, closed-form formulas, intermediate switching-coefficient evaluations,
  and constraint verification:
  `Papers.«arxiv-2302.10223».StringComplex.constrainedExpr`,
  `Papers.«arxiv-2302.10223».StringComplex.constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».StringComplex.constrainedExpr_eq_simplified`,
  `Papers.«arxiv-2302.10223».StringComplex.switchingFun_one_eq`,
  `Papers.«arxiv-2302.10223».StringComplex.phiTwo_tfc`,
  `Papers.«arxiv-2302.10223».StringComplex.phiTwo_dont`,
  `Papers.«arxiv-2302.10223».StringComplex.phiTwo_panic`,
  `Papers.«arxiv-2302.10223».StringComplex.constrainedExpr_at_tfc`,
  `Papers.«arxiv-2302.10223».StringComplex.constrainedExpr_at_dont_eq_panic`,
  `Papers.«arxiv-2302.10223».StringComplex.range_constrainedExpr_eq`,
  `Papers.«arxiv-2302.10223».StringComplex.exists_distinct_constrainedExpr`.

## Source correspondence

From `main.tex`, Section 4.2 (`arXiv:2302.10223`, lines 133–184):

- Lines 134–148 (constraints, support functions `s₁`, `s₂`, and evaluation `s₂("tfc") = 29 - i`):
  `letterValue`, `cipherOne`, `cipherTwo`, `supportOne`, `supportTwo`, `supportTwo_tfc`,
  `constraintWeights`, `kappa`.
- Lines 150–154 (support matrix `C_i[s_j]` and inverse matrix `α`): `supportMat`, `supportMat_eq`,
  `supportMat_det`, `supportMat_det_ne_zero`, `supportMat_inv`.
- Lines 155–164 (unsimplified and simplified univariate constrained expressions):
  `constrainedExpr`, `constrainedExpr_eq_formula`, `constrainedExpr_eq_simplified`.
- Lines 166–183 (intermediate switching-function evaluations at `"tfc"`, `"dont"`, and `"panic"`
  using `s₂("dont") = 54 - i`, `s₂("panic") = 43 + i`, and full constraint verification):
  `supportTwo_dont`, `supportTwo_panic`, `switchingFun_one_eq`, `phiTwo_tfc`, `phiTwo_dont`,
  `phiTwo_panic`, `constrainedExpr_at_tfc`, `constrainedExpr_at_dont_eq_panic`.

## Formalization notes

Section 4.2 (`main.tex`, line 145) informally describes the outputs of the two character-sum
ciphers as forming the real and imaginary parts of `s₂(x)`, while defining the second cipher to sum
complex powers `i^k` directly in `ℂ`. Since even powers of `i` are real (for instance
`cipherTwo "dont" = i^4 + i^15 + i^14 + i^20 = 1 - i` has real part `1`, whereas
`cipherOne "dont" = 53`), `s₂(x)` is the complex sum `cipherOne x + cipherTwo x`; this reproduces
every displayed quantity in Section 4.2, including `s₂("tfc") = 29 - i` (line 147),
`s₂("dont") = 54 - i` (line 176), `s₂("panic") = 43 + i` (line 177), and
`s₂("dont") - s₂("panic") = 11 - 2i` in the support matrix (line 152).
-/

@[expose] public section

namespace Papers.arxiv_2302_10223.StringComplex

/-! ### Lowercase alphabet ciphers and support functions -/

/-- The 1-indexed lowercase ASCII alphabet value mapping `'a' ↦ 1`, `'b' ↦ 2`, ..., `'z' ↦ 26`,
and mapping every character outside `'a'..'z'` to `0`. -/
def letterValue (c : Char) : ℕ :=
  if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 1 else 0

/-- Definitional unfolding of `letterValue` as a function `Char → ℕ`. -/
theorem letterValue_def :
    letterValue = fun c ↦ if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 1 else 0 :=
  rfl

/-- Pointwise definitional unfolding of `letterValue`. -/
theorem letterValue_apply (c : Char) :
    letterValue c = if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 1 else 0 :=
  rfl

/-- Every lowercase ASCII letter `'a' ≤ c ∧ c ≤ 'z'` has `letterValue c` between `1` and `26`. -/
theorem letterValue_bounds {c : Char} (hc : 'a' ≤ c ∧ c ≤ 'z') :
    1 ≤ letterValue c ∧ letterValue c ≤ 26 := by
  simp only [letterValue_apply, hc, and_self, ↓reduceIte]
  have ha : 'a'.toNat ≤ c.toNat := hc.1
  have hz : c.toNat ≤ 'z'.toNat := hc.2
  have ha_val : 'a'.toNat = 97 := rfl
  have hz_val : 'z'.toNat = 122 := rfl
  omega

/-- First character-sum cipher mapping a string `x` to the complex-cast sum of `letterValue c`
across its characters. -/
def cipherOne (x : String) : ℂ :=
  ((x.toList.map letterValue).sum : ℂ)

/-- Definitional unfolding of `cipherOne`. -/
theorem cipherOne_def : cipherOne = fun x ↦ ((x.toList.map letterValue).sum : ℂ) :=
  rfl

/-- Pointwise definitional unfolding of `cipherOne`. -/
theorem cipherOne_apply (x : String) : cipherOne x = ((x.toList.map letterValue).sum : ℂ) :=
  rfl

/-- Second character-sum cipher mapping a string `x` to the sum of complex unit powers
`Complex.I ^ letterValue c` across its characters. -/
def cipherTwo (x : String) : ℂ :=
  (x.toList.map fun c ↦ Complex.I ^ letterValue c).sum

/-- Definitional unfolding of `cipherTwo`. -/
theorem cipherTwo_def :
    cipherTwo = fun x ↦ (x.toList.map fun c ↦ Complex.I ^ letterValue c).sum :=
  rfl

/-- Pointwise definitional unfolding of `cipherTwo`. -/
theorem cipherTwo_apply (x : String) :
    cipherTwo x = (x.toList.map fun c ↦ Complex.I ^ letterValue c).sum :=
  rfl

/-- Constant first scalar support function `s₁(x) = 4 + 2i` on `String`. -/
def supportOne (_x : String) : ℂ :=
  4 + 2 * Complex.I

/-- Definitional unfolding of `supportOne`. -/
theorem supportOne_def : supportOne = fun _ ↦ 4 + 2 * Complex.I :=
  rfl

@[simp, grind =]
theorem supportOne_apply (x : String) : supportOne x = 4 + 2 * Complex.I :=
  rfl

/-- Second scalar support function `s₂(x) = cipherOne x + cipherTwo x` on `String`.

Here `cipherOne x` sums `letterValue c` (real integers cast to `ℂ`) and `cipherTwo x` sums
`Complex.I ^ letterValue c`. Note that `cipherTwo x` can itself have a nonzero real part when `x`
contains letters at even alphabet positions (for example, `cipherTwo "dont" = 1 - Complex.I`), so
forming `cipherOne x + cipherTwo x` in `ℂ` produces `supportTwo "dont" = 54 - Complex.I` and the
exact support-matrix difference `supportTwo "dont" - supportTwo "panic" = 11 - 2 * Complex.I`. -/
def supportTwo (x : String) : ℂ :=
  cipherOne x + cipherTwo x

/-- Definitional unfolding of `supportTwo`. -/
theorem supportTwo_def : supportTwo = fun x ↦ cipherOne x + cipherTwo x :=
  rfl

/-- Pointwise definitional unfolding of `supportTwo`. -/
theorem supportTwo_apply (x : String) : supportTwo x = cipherOne x + cipherTwo x :=
  rfl

/-- Evaluating `cipherOne` on `"tfc"` yields `(20 + 6 + 3 : ℂ) = 29`. -/
@[simp, grind =]
theorem cipherOne_tfc : cipherOne "tfc" = 29 := by
  have hlist : "tfc".toList = ['t', 'f', 'c'] := rfl
  have ht : letterValue 't' = 20 := by decide
  have hf : letterValue 'f' = 6 := by decide
  have hc : letterValue 'c' = 3 := by decide
  rw [cipherOne_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, hf, hc]
  norm_num

/-- Evaluating `cipherTwo` on `"tfc"` yields `i^20 + i^6 + i^3 = -i`. -/
@[simp, grind =]
theorem cipherTwo_tfc : cipherTwo "tfc" = -Complex.I := by
  have hlist : "tfc".toList = ['t', 'f', 'c'] := rfl
  have ht : letterValue 't' = 20 := by decide
  have hf : letterValue 'f' = 6 := by decide
  have hc : letterValue 'c' = 3 := by decide
  rw [cipherTwo_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht, hf, hc]
  apply Complex.ext <;> norm_num

/-- Evaluating `supportTwo` on `"tfc"` yields `29 - i`. -/
@[simp, grind =]
theorem supportTwo_tfc : supportTwo "tfc" = 29 - Complex.I := by
  rw [supportTwo_apply, cipherOne_tfc, cipherTwo_tfc, sub_eq_add_neg]

/-- Evaluating `cipherOne` on `"dont"` yields `(4 + 15 + 14 + 20 : ℂ) = 53`. -/
@[simp, grind =]
theorem cipherOne_dont : cipherOne "dont" = 53 := by
  have hlist : "dont".toList = ['d', 'o', 'n', 't'] := rfl
  have hd : letterValue 'd' = 4 := by decide
  have ho : letterValue 'o' = 15 := by decide
  have hn : letterValue 'n' = 14 := by decide
  have ht : letterValue 't' = 20 := by decide
  rw [cipherOne_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hd, ho, hn, ht]
  norm_num

/-- Evaluating `cipherTwo` on `"dont"` yields `i^4 + i^15 + i^14 + i^20 = 1 - i`. -/
@[simp, grind =]
theorem cipherTwo_dont : cipherTwo "dont" = 1 - Complex.I := by
  have hlist : "dont".toList = ['d', 'o', 'n', 't'] := rfl
  have hd : letterValue 'd' = 4 := by decide
  have ho : letterValue 'o' = 15 := by decide
  have hn : letterValue 'n' = 14 := by decide
  have ht : letterValue 't' = 20 := by decide
  rw [cipherTwo_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hd, ho, hn, ht]
  apply Complex.ext <;> norm_num

/-- Evaluating `supportTwo` on `"dont"` yields `54 - i`. -/
@[simp, grind =]
theorem supportTwo_dont : supportTwo "dont" = 54 - Complex.I := by
  rw [supportTwo_apply, cipherOne_dont, cipherTwo_dont]
  ring

/-- Evaluating `cipherOne` on `"panic"` yields `(16 + 1 + 14 + 9 + 3 : ℂ) = 43`. -/
@[simp, grind =]
theorem cipherOne_panic : cipherOne "panic" = 43 := by
  have hlist : "panic".toList = ['p', 'a', 'n', 'i', 'c'] := rfl
  have hp : letterValue 'p' = 16 := by decide
  have ha : letterValue 'a' = 1 := by decide
  have hn : letterValue 'n' = 14 := by decide
  have hi : letterValue 'i' = 9 := by decide
  have hc : letterValue 'c' = 3 := by decide
  rw [cipherOne_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, ha, hn, hi, hc]
  norm_num

/-- Evaluating `cipherTwo` on `"panic"` yields `i^16 + i^1 + i^14 + i^9 + i^3 = i`. -/
@[simp, grind =]
theorem cipherTwo_panic : cipherTwo "panic" = Complex.I := by
  have hlist : "panic".toList = ['p', 'a', 'n', 'i', 'c'] := rfl
  have hp : letterValue 'p' = 16 := by decide
  have ha : letterValue 'a' = 1 := by decide
  have hn : letterValue 'n' = 14 := by decide
  have hi : letterValue 'i' = 9 := by decide
  have hc : letterValue 'c' = 3 := by decide
  rw [cipherTwo_apply, hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, ha, hn, hi, hc]
  apply Complex.ext <;> norm_num

/-- Evaluating `supportTwo` on `"panic"` yields `43 + i`. -/
@[simp, grind =]
theorem supportTwo_panic : supportTwo "panic" = 43 + Complex.I := by
  rw [supportTwo_apply, cipherOne_panic, cipherTwo_panic]

/-- The indexed pair of scalar support functions `s : Fin 2 → String → ℂ` with `s 0 = supportOne`
and `s 1 = supportTwo`. -/
def supportFun : Fin 2 → String → ℂ :=
  ![supportOne, supportTwo]

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def : supportFun = ![supportOne, supportTwo] :=
  rfl

@[simp, grind =]
theorem supportFun_zero : supportFun 0 = supportOne :=
  rfl

@[simp, grind =]
theorem supportFun_one : supportFun 1 = supportTwo :=
  rfl

/-! ### Point-evaluation constraints and target vector values -/

/-- Finitely supported point-evaluation weights `Fin 2 → String →₀ ℂ` encoding the point value
constraint at `"tfc"` (`i = 0`) and the relative difference between `"dont"` and `"panic"`
(`i = 1`). -/
noncomputable def constraintWeights : Fin 2 → String →₀ ℂ :=
  ![Finsupp.single "tfc" 1, Finsupp.single "dont" 1 - Finsupp.single "panic" 1]

/-- Definitional unfolding of `constraintWeights`. -/
theorem constraintWeights_def :
    constraintWeights =
      ![Finsupp.single "tfc" 1, Finsupp.single "dont" 1 - Finsupp.single "panic" 1] :=
  rfl

@[simp, grind =]
theorem constraintWeights_zero : constraintWeights 0 = Finsupp.single "tfc" 1 :=
  rfl

@[simp, grind =]
theorem constraintWeights_one :
    constraintWeights 1 = Finsupp.single "dont" 1 - Finsupp.single "panic" 1 :=
  rfl

/-- Vector-valued `ℂ`-linear constraint functionals `(String → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)`
induced by `constraintWeights` via `FunctionalConnections.pointConstraint`. -/
noncomputable def constraintOp (i : Fin 2) : (String → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  FunctionalConnections.pointConstraint (constraintWeights i)

/-- Definitional unfolding of `constraintOp`. -/
theorem constraintOp_def :
    constraintOp = fun i ↦ FunctionalConnections.pointConstraint (constraintWeights i) :=
  rfl

/-- Pointwise definitional unfolding of `constraintOp`. -/
theorem constraintOp_apply (i : Fin 2) (u : String → Fin 2 → ℂ) :
    constraintOp i u = FunctionalConnections.pointConstraint (constraintWeights i) u :=
  rfl

@[simp, grind =]
theorem constraintOp_zero_apply (u : String → Fin 2 → ℂ) :
    constraintOp 0 u = u "tfc" := by
  rw [constraintOp_apply, constraintWeights_zero, FunctionalConnections.pointConstraint_single,
    one_smul]

@[simp, grind =]
theorem constraintOp_one_apply (u : String → Fin 2 → ℂ) :
    constraintOp 1 u = u "dont" - u "panic" := by
  rw [constraintOp_apply, constraintWeights_one, FunctionalConnections.pointConstraint_sub_single,
    one_smul, one_smul]

/-- Scalar `ℂ`-linear constraint functionals `(String → ℂ) →ₗ[ℂ] ℂ` induced by
`constraintWeights` via `FunctionalConnections.pointConstraint`. -/
noncomputable def constraintScalarOp (i : Fin 2) : (String → ℂ) →ₗ[ℂ] ℂ :=
  FunctionalConnections.pointConstraint (constraintWeights i)

/-- Definitional unfolding of `constraintScalarOp`. -/
theorem constraintScalarOp_def :
    constraintScalarOp = fun i ↦ FunctionalConnections.pointConstraint (constraintWeights i) :=
  rfl

/-- Pointwise definitional unfolding of `constraintScalarOp`. -/
theorem constraintScalarOp_apply (i : Fin 2) (f : String → ℂ) :
    constraintScalarOp i f = FunctionalConnections.pointConstraint (constraintWeights i) f :=
  rfl

@[simp, grind =]
theorem constraintScalarOp_zero_apply (f : String → ℂ) :
    constraintScalarOp 0 f = f "tfc" := by
  rw [constraintScalarOp_apply, constraintWeights_zero,
    FunctionalConnections.pointConstraint_single, one_smul]

@[simp, grind =]
theorem constraintScalarOp_one_apply (f : String → ℂ) :
    constraintScalarOp 1 f = f "dont" - f "panic" := by
  rw [constraintScalarOp_apply, constraintWeights_one,
    FunctionalConnections.pointConstraint_sub_single, one_smul, one_smul]

/-- Target constraint values `κ : Fin 2 → Fin 2 → ℂ` specifying `κ 0 = ![42i, 19 + 79i]` and
`κ 1 = 0`. -/
def kappa : Fin 2 → Fin 2 → ℂ :=
  ![![42 * Complex.I, 19 + 79 * Complex.I], 0]

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def : kappa = ![![42 * Complex.I, 19 + 79 * Complex.I], 0] :=
  rfl

@[simp, grind =]
theorem kappa_zero : kappa 0 = ![42 * Complex.I, 19 + 79 * Complex.I] :=
  rfl

@[simp, grind =]
theorem kappa_one : kappa 1 = 0 :=
  rfl

/-! ### Support matrix and exact complex inverse -/

/-- The `2 × 2` complex support matrix `S_{i j} = C_{ℂ, i}(s_j)` for the `String → ℂ²` system. -/
noncomputable def supportMat : Matrix (Fin 2) (Fin 2) ℂ :=
  FunctionalConnections.supportMatrix constraintScalarOp supportFun

/-- Definitional unfolding of `supportMat`. -/
theorem supportMat_def :
    supportMat = FunctionalConnections.supportMatrix constraintScalarOp supportFun :=
  rfl

/-- Explicit `2 × 2` evaluation of `supportMat`, yielding
`![![4 + 2i, 29 - i], ![0, 11 - 2i]]`. -/
theorem supportMat_eq :
    supportMat =
      Matrix.of ![![4 + 2 * Complex.I, 29 - Complex.I], ![0, 11 - 2 * Complex.I]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [supportMat_def, FunctionalConnections.supportMatrix_apply, Fin.zero_eta,
      Fin.mk_one, constraintScalarOp_zero_apply, constraintScalarOp_one_apply, supportFun_zero,
      supportFun_one, supportOne_apply, supportTwo_tfc, supportTwo_dont, supportTwo_panic,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact sub_self _
  · ring

/-- The determinant of `supportMat` factors into its diagonal entries `(4 + 2i)(11 - 2i)`. -/
theorem supportMat_det :
    supportMat.det = (4 + 2 * Complex.I) * (11 - 2 * Complex.I) := by
  rw [supportMat_eq, Matrix.det_fin_two_of]
  ring

/-- The support matrix `supportMat` is nonsingular (`supportMat.det ≠ 0`). -/
theorem supportMat_det_ne_zero : supportMat.det ≠ 0 := by
  rw [supportMat_det]
  intro h
  have hre : ((4 + 2 * Complex.I) * (11 - 2 * Complex.I)).re = 0 := by
    rw [h, Complex.zero_re]
  norm_num at hre

/-- Exact rational-complex evaluation of `supportMat⁻¹`: every decimal coefficient is an exact
rational fraction (`1 / 2500 = 0.0004`) over `ℂ`. -/
theorem supportMat_inv :
    supportMat⁻¹ =
      Matrix.of ![![(0.2 : ℂ) - 0.1 * Complex.I, (-0.5512 : ℂ) + 0.1816 * Complex.I],
        ![0, (0.088 : ℂ) + 0.016 * Complex.I]] := by
  apply Matrix.inv_eq_right_inv
  rw [supportMat_eq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [Matrix.one_apply_eq]; apply Complex.ext <;> norm_num
  · rw [Matrix.one_apply_ne (by decide)]; apply Complex.ext <;> norm_num
  · rw [Matrix.one_apply_ne (by decide)]; apply Complex.ext <;> norm_num
  · rw [Matrix.one_apply_eq]; apply Complex.ext <;> norm_num

/-! ### Univariate constrained expression on `String` -/

/-- The univariate TFC constrained expression `u(x, g)` mapping a string `x : String` and any free
function `g : String → Fin 2 → ℂ` into `Fin 2 → ℂ`. -/
noncomputable def constrainedExpr (x : String) (g : String → Fin 2 → ℂ) : Fin 2 → ℂ :=
  FunctionalConnections.univariate constraintOp constraintScalarOp kappa supportFun g x

/-- Definitional unfolding of `constrainedExpr`. -/
theorem constrainedExpr_def (x : String) (g : String → Fin 2 → ℂ) :
    constrainedExpr x g =
      FunctionalConnections.univariate constraintOp constraintScalarOp kappa supportFun g x :=
  rfl

/-- Unsimplified expansion of `constrainedExpr x g` in terms of the inverted support-matrix entries
and `supportTwo x`. -/
theorem constrainedExpr_eq_formula (x : String) (g : String → Fin 2 → ℂ) :
    constrainedExpr x g =
      g x + ((0.2 - 0.1 * Complex.I) * (4 + 2 * Complex.I)) •
          (![42 * Complex.I, 19 + 79 * Complex.I] - g "tfc") +
        ((-0.5512 + 0.1816 * Complex.I) * (4 + 2 * Complex.I) +
          (0.088 + 0.016 * Complex.I) * supportTwo x) • (g "panic" - g "dont") := by
  rw [constrainedExpr_def, FunctionalConnections.univariate_apply,
    FunctionalConnections.univariateWith_apply, ← supportMat_def, supportMat_inv,
    Fin.sum_univ_two]
  simp only [FunctionalConnections.switchingFun_apply, Fin.sum_univ_two, supportFun_zero,
    supportFun_one, supportOne_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    FunctionalConnections.projection_apply, kappa_zero, kappa_one, constraintOp_zero_apply,
    constraintOp_one_apply, mul_zero, add_zero, zero_sub, neg_sub]
  rw [mul_comm (4 + 2 * Complex.I) ((0.2 : ℂ) - 0.1 * Complex.I),
    mul_comm (4 + 2 * Complex.I) ((-0.5512 : ℂ) + 0.1816 * Complex.I),
    mul_comm (supportTwo x) ((0.088 : ℂ) + 0.016 * Complex.I), add_assoc]

/-- Simplified closed-form formula for `constrainedExpr x g`:
`g x + ![42i, 19 + 79i] - g "tfc"` plus
`(-2.568 - 0.376i + (0.088 + 0.016i) * supportTwo x) • (g "panic" - g "dont")`. -/
theorem constrainedExpr_eq_simplified (x : String) (g : String → Fin 2 → ℂ) :
    constrainedExpr x g =
      g x + ![42 * Complex.I, 19 + 79 * Complex.I] - g "tfc" +
        (-2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo x) •
          (g "panic" - g "dont") := by
  have hc1 : ((0.2 : ℂ) - 0.1 * Complex.I) * (4 + 2 * Complex.I) = 1 := by
    apply Complex.ext <;> norm_num
  have hc2 : ((-0.5512 : ℂ) + 0.1816 * Complex.I) * (4 + 2 * Complex.I) =
      -2.568 - 0.376 * Complex.I := by
    apply Complex.ext <;> norm_num
  rw [constrainedExpr_eq_formula, hc1, hc2, one_smul, add_sub_assoc]

/-- Simplified form of the second switching function
`φ₁(x) = -2.568 - 0.376i + (0.088 + 0.016i) * s₂(x)`. -/
theorem switchingFun_one_eq (x : String) :
    FunctionalConnections.switchingFun supportFun supportMat⁻¹ 1 x =
      -2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo x := by
  rw [supportMat_inv, FunctionalConnections.switchingFun_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, supportFun_zero, supportFun_one, supportOne_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc2 : (4 + 2 * Complex.I) * ((-0.5512 : ℂ) + 0.1816 * Complex.I) =
      -2.568 - 0.376 * Complex.I := by
    apply Complex.ext <;> norm_num
  rw [hc2, mul_comm (supportTwo x) ((0.088 : ℂ) + 0.016 * Complex.I)]

/-- Intermediate cipher evaluation at `"tfc"`:
`-2.568 - 0.376i + (0.088 + 0.016i) * supportTwo "tfc" = 0`. -/
theorem phiTwo_tfc :
    (-2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo "tfc") = 0 := by
  rw [supportTwo_tfc]
  apply Complex.ext <;> norm_num

/-- Intermediate cipher evaluation at `"dont"`:
`-2.568 - 0.376i + (0.088 + 0.016i) * supportTwo "dont" = 2.2 + 0.4i`. -/
theorem phiTwo_dont :
    (-2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo "dont") =
      2.2 + 0.4 * Complex.I := by
  rw [supportTwo_dont]
  apply Complex.ext <;> norm_num

/-- Intermediate cipher evaluation at `"panic"`:
`-2.568 - 0.376i + (0.088 + 0.016i) * supportTwo "panic" = 1.2 + 0.4i`. -/
theorem phiTwo_panic :
    (-2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo "panic") =
      1.2 + 0.4 * Complex.I := by
  rw [supportTwo_panic]
  apply Complex.ext <;> norm_num

/-- **First constraint verification**: for every free function `g : String → Fin 2 → ℂ`,
evaluating `constrainedExpr` at `"tfc"` yields `![42 * Complex.I, 19 + 79 * Complex.I]`. -/
@[simp, grind =]
theorem constrainedExpr_at_tfc (g : String → Fin 2 → ℂ) :
    constrainedExpr "tfc" g = ![42 * Complex.I, 19 + 79 * Complex.I] := by
  have h := FunctionalConnections.apply_univariate_pointConstraint
    (w := constraintWeights) (κ := kappa) (s := supportFun) supportMat_det_ne_zero g 0
  simpa only [constraintWeights_zero, FunctionalConnections.pointConstraint_single, one_smul,
    kappa_zero, ← constraintOp_def, ← constraintScalarOp_def, ← constrainedExpr_def] using h

/-- **Second constraint verification**: for every free function `g : String → Fin 2 → ℂ`,
`constrainedExpr "dont" g = constrainedExpr "panic" g`. -/
theorem constrainedExpr_at_dont_eq_panic (g : String → Fin 2 → ℂ) :
    constrainedExpr "dont" g = constrainedExpr "panic" g := by
  have h := FunctionalConnections.apply_univariate_pointConstraint
    (w := constraintWeights) (κ := kappa) (s := supportFun) supportMat_det_ne_zero g 1
  simp only [constraintWeights_one, FunctionalConnections.pointConstraint_sub_single, one_smul,
    kappa_one, ← constraintOp_def, ← constraintScalarOp_def, ← constrainedExpr_def] at h
  exact sub_eq_zero.mp h

/-- **Surjectivity onto the constrained function space on `String`**: the set of functions
generated by `fun x ↦ constrainedExpr x g` as `g` ranges over all `String → Fin 2 → ℂ` equals the
exact affine subspace of functions satisfying both constraints. -/
theorem range_constrainedExpr_eq :
    Set.range (fun (g : String → Fin 2 → ℂ) x ↦ constrainedExpr x g) =
      {u : String → Fin 2 → ℂ |
        u "tfc" = ![42 * Complex.I, 19 + 79 * Complex.I] ∧ u "dont" = u "panic"} := by
  have hrange := FunctionalConnections.range_univariate_pointConstraint_eq
    (w := constraintWeights) (κ := kappa) (s := supportFun) supportMat_det_ne_zero
  have hfun : (fun (g : String → Fin 2 → ℂ) x ↦ constrainedExpr x g) =
      FunctionalConnections.univariate constraintOp constraintScalarOp kappa supportFun := rfl
  rw [hfun, constraintOp_def, constraintScalarOp_def, hrange]
  ext u
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, constraintWeights_zero,
    FunctionalConnections.pointConstraint_single, one_smul, kappa_zero, constraintWeights_one,
    FunctionalConnections.pointConstraint_sub_single, kappa_one, sub_eq_zero]

/-- **Non-triviality of the free parameter space on `String`**: there exist free functions
`g₁, g₂ : String → Fin 2 → ℂ` producing distinct constrained expressions while both satisfying
both constraints. -/
theorem exists_distinct_constrainedExpr :
    ∃ g₁ g₂ : String → Fin 2 → ℂ,
      constrainedExpr "tfc" g₁ = ![42 * Complex.I, 19 + 79 * Complex.I] ∧
      constrainedExpr "dont" g₁ = constrainedExpr "panic" g₁ ∧
      constrainedExpr "tfc" g₂ = ![42 * Complex.I, 19 + 79 * Complex.I] ∧
      constrainedExpr "dont" g₂ = constrainedExpr "panic" g₂ ∧
      (fun x ↦ constrainedExpr x g₁) ≠ (fun x ↦ constrainedExpr x g₂) := by
  let g₁ : String → Fin 2 → ℂ := fun _ _ ↦ 0
  let g₂ : String → Fin 2 → ℂ := fun s _ ↦ if s = "a" then 1 else 0
  refine ⟨g₁, g₂, constrainedExpr_at_tfc g₁, constrainedExpr_at_dont_eq_panic g₁,
    constrainedExpr_at_tfc g₂, constrainedExpr_at_dont_eq_panic g₂, fun heq ↦ ?_⟩
  have ha : constrainedExpr "a" g₁ 0 = constrainedExpr "a" g₂ 0 :=
    congrFun (congrFun heq "a") 0
  rw [constrainedExpr_eq_simplified, constrainedExpr_eq_simplified] at ha
  have htfc : (("tfc" : String) = "a") = False := eq_false (by decide)
  have hdont : (("dont" : String) = "a") = False := eq_false (by decide)
  have hpanic : (("panic" : String) = "a") = False := eq_false (by decide)
  simp only [g₁, g₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, htfc, hdont,
    hpanic, ↓reduceIte, zero_add, sub_zero, smul_zero, add_zero] at ha
  have hre := congrArg Complex.re ha
  norm_num at hre

end Papers.arxiv_2302_10223.StringComplex

end
