module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "On the mixed monotonicity of
   polynomial functions", arXiv:2312.15517v2, https://arxiv.org/abs/2312.15517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_15517.Defs
public import Papers.arxiv_2312_15517.MixedMonotonicity
public import Papers.arxiv_2312_15517.PolynomialDecomp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples and Reachable Set Over-Approximation

This module formalizes Section VI (Examples 1–3 and Example 5; Example 4 is in
`Papers.arxiv_2312_15517.MultivariateExample`) of Adam M. Tahir,
"On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`, `autosam.tex`):

- **Example 1** (`ex1Poly`, `gramZeroSet_one_eq_singleton`, `isMixedMonotoneDecomp_ex1`,
  `isMixedMonotoneDecomp_ex1Lin`, `ex1_tighter_than_lin`): Comparison of the global polynomial
  decomposition function `g₁` for `p₁(x) = x² + 1` against the Jacobian-bound local decomposition
  function `g₂` on `[-2, 2]`.
- **Example 2** (`ex2Poly`, `ex2_isGramRep`, `isMixedMonotoneDecomp_ex2Frob`,
  `isMixedMonotoneDecomp_ex2L1`, `ex2_frob_tighter_than_l1`): Fourth Legendre polynomial `p₂` and
  tightness comparison of `g₃` (Frobenius-norm objective) vs. `g₄` (1-norm objective).
- **Example 3** (`ex3Poly`, `ex3_isGramRep`, `ex3Gram_one_posSemidef`, `ex3_monotone`):
  Global monotonicity verification for `p₃(x) = x⁵/5 - 2x² + 3x` via Corollary 1.
- **Example 5** (`reachableSet`, `overApproxLo`, `overApproxHi`, `reachableSet_subset_overApprox`,
  `isMixedMonotoneDecomp_ex4Exact`, `ex4_reachableSet_overApprox`,
  `not_isMixedMonotoneDecomp_ex4Printed`, `isMixedMonotoneDecomp_ex4Printed_Ici`; numbered
  Example 4 in `v1`):
  General discrete-time reachable set over-approximation theorem and instantiation for
  `f(x) = 0.7x + 0.32x²`, including exact spectral decomposition and analysis of the 4-digit
  rounded polynomial printed in `\label{e:overapp}`.
-/

namespace Papers.arxiv_2312_15517

open Polynomial Matrix Set

public section

/-! ### Example 1: Comparison to Jacobian-Bound Decomposition Function -/

/-- Example 1 polynomial `p₁(x) = x² + 1` (`\label{e:example}`, `autosam.tex:469`). -/
noncomputable def ex1Poly : ℝ[X] := X ^ 2 + 1

/-- Gram matrix `G₁ = !![0, 1; 1, 0]` for `p₁'(x) = 2x`. -/
def ex1Gram : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem ex1_isGramRep : IsGramRep (Polynomial.derivative ex1Poly) ex1Gram := by
  rw [isGramRep_iff]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1Gram]
  · simp only [ex1Poly, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, mul_one, add_zero, Nat.cast_ofNat,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [gramEval_eq_sum]
    simp [Fin.sum_univ_two, ex1Gram]
    ring

/-- For `σ = 1`, the Gram zero-form set `ℒ` is the singleton `{0}`
(Section VI.A, `autosam.tex:475`). -/
theorem gramZeroSet_one_eq_singleton :
    gramZeroSet 1 = {(0 : Matrix (Fin 2) (Fin 2) ℝ)} := by
  ext L
  simp only [mem_gramZeroSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hsymm, hzero⟩
    have h01 : L 1 0 = L 0 1 := by
      have h := congrFun (congrFun hsymm 0) 1
      simpa [Matrix.transpose_apply] using h
    have heval : ∀ x : ℝ, L 0 0 + 2 * L 0 1 * x + L 1 1 * x ^ 2 = 0 := by
      intro x
      have hx := hzero x
      rw [gramEval_eq_sum] at hx
      simp [Fin.sum_univ_two, h01] at hx
      linarith
    have h0 := heval 0
    have h1 := heval 1
    have hm1 := heval (-1)
    have h00 : L 0 0 = 0 := by linarith
    have h01z : L 0 1 = 0 := by linarith
    have h11 : L 1 1 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01z, h11, h01]
  · rintro rfl
    exact ⟨isSymm_zero, fun _ => gramEval_zero _⟩

/-- Positive semidefinite matrix `U₁ = (1/2) !![1, 1; 1, 1]` from Example 1. -/
noncomputable def ex1U : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]

/-- Positive semidefinite matrix `V₁ = (1/2) !![1, -1; -1, 1]` from Example 1. -/
noncomputable def ex1V : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, -1; -1, 1]

theorem ex1U_posSemidef : ex1U.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1U]
  · have hq : star v ⬝ᵥ ex1U *ᵥ v = (1 / 2 : ℝ) * (v 0 + v 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, ex1U]
      ring
    rw [hq]
    positivity

theorem ex1V_posSemidef : ex1V.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1V]
  · have hq : star v ⬝ᵥ ex1V *ᵥ v = (1 / 2 : ℝ) * (v 0 - v 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, ex1V]
      ring
    rw [hq]
    positivity

theorem ex1Gram_eq_sub : ex1Gram = ex1U - ex1V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1Gram, ex1U, ex1V] <;> ring

/-- Example 1 polynomial decomposition function `g₁(x, y)`. -/
noncomputable def ex1Decomp (x y : ℝ) : ℝ :=
  x ^ 3 / 6 + x ^ 2 / 2 + x / 2 - y ^ 3 / 6 + y ^ 2 / 2 - y / 2 + 1

theorem ex1Decomp_def (x y : ℝ) :
    ex1Decomp x y = x ^ 3 / 6 + x ^ 2 / 2 + x / 2 - y ^ 3 / 6 + y ^ 2 / 2 - y / 2 + 1 := by rfl

/-- The Theorem 1 construction for `(ex1Poly, ex1U, ex1V)` coincides with `ex1Decomp`. -/
theorem polyDecompFun_ex1_eq (x y : ℝ) :
    polyDecompFun ex1Poly ex1U ex1V x y = ex1Decomp x y := by
  let q0 : ℝ[X] := C (1 / 6) * X ^ 3 + C (1 / 2) * X ^ 2 + C (1 / 2) * X + C 1
  let r0 : ℝ[X] := C (1 / 6) * X ^ 3 - C (1 / 2) * X ^ 2 + C (1 / 2) * X
  have hq_deriv : Polynomial.derivative q0 = gramPoly ex1U := by
    apply Polynomial.funext
    intro t
    rw [eval_gramPoly, gramEval_eq_sum]
    simp [q0, Fin.sum_univ_two, ex1U]
    ring
  have hr_deriv : Polynomial.derivative r0 = gramPoly ex1V := by
    apply Polynomial.funext
    intro t
    rw [eval_gramPoly, gramEval_eq_sum]
    simp [r0, Fin.sum_univ_two, ex1V]
    ring
  have hq : decompUp ex1Poly ex1U = q0 := by
    rw [decompUp_def, ← hq_deriv]
    have h0 : ex1Poly.eval 0 = q0.eval 0 := by simp [ex1Poly, q0]
    rw [h0, polyIntegral_derivative_add_C]
  have hr : decompDown ex1V = r0 := by
    rw [decompDown_def, ← hr_deriv]
    have h0 : r0.eval 0 = 0 := by simp [r0]
    have hftc := polyIntegral_derivative_add_C r0
    rw [h0, map_zero, add_zero] at hftc
    exact hftc
  rw [polyDecompFun_def, hq, hr, ex1Decomp]
  simp only [q0, r0, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- `ex1Decomp` is a global mixed monotone decomposition function for `p₁(x) = x² + 1` on `ℝ`. -/
theorem isMixedMonotoneDecomp_ex1 :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) ex1Poly.eval ex1Decomp := by
  have h := isMixedMonotoneDecomp_polyDecompFun ex1_isGramRep (zero_mem_gramZeroSet 1)
    ex1U_posSemidef ex1V_posSemidef (by rw [add_zero]; exact ex1Gram_eq_sub)
  have heq : polyDecompFun ex1Poly ex1U ex1V = ex1Decomp := by
    funext x y
    exact polyDecompFun_ex1_eq x y
  rwa [heq] at h

/-- Bounding property illustrated in Example 1 / Fig. 1: for all `z ∈ ℝ` and `c ∈ [-1/2, 1]`,
`g₁(z - 0.5, z + 1) ≤ p₁(z + c) ≤ g₁(z + 1, z - 0.5)`. -/
theorem ex1_bounding_interval (z c : ℝ) (hc1 : -(1 / 2 : ℝ) ≤ c) (hc2 : c ≤ 1) :
    ex1Decomp (z - 1 / 2) (z + 1) ≤ ex1Poly.eval (z + c) ∧
    ex1Poly.eval (z + c) ≤ ex1Decomp (z + 1) (z - 1 / 2) := by
  have hb := isMixedMonotoneDecomp_ex1.bounding (mem_univ (z - 1 / 2)) (mem_univ (z + c))
    (mem_univ (z + 1)) (by linarith) (by linarith)
  exact ⟨hb.1, hb.2.2⟩

/-- Jacobian-bound decomposition function `g₂(x, y) = p₁(x) + 4(x - y)` on `[-2, 2]`. -/
noncomputable def ex1LinDecomp (x y : ℝ) : ℝ :=
  ex1Poly.eval x + 4 * (x - y)

theorem ex1LinDecomp_def (x y : ℝ) :
    ex1LinDecomp x y = ex1Poly.eval x + 4 * (x - y) := by rfl

/-- `g₂` is a mixed monotone decomposition function for `p₁` on `X = {x : |x| ≤ 2}`,
derived from Proposition 1. -/
theorem isMixedMonotoneDecomp_ex1Lin :
    IsMixedMonotoneDecomp {x : ℝ | |x| ≤ 2} ex1Poly.eval ex1LinDecomp := by
  have hX : Convex ℝ {x : ℝ | |x| ≤ 2} := by
    have heq : {x : ℝ | |x| ≤ 2} = Icc (-2 : ℝ) 2 := by
      ext x
      simp [abs_le]
    rw [heq]
    exact convex_Icc (-2) 2
  have hL : ∀ x ∈ {x : ℝ | |x| ≤ 2}, |deriv ex1Poly.eval x| ≤ 4 := by
    intro x hx
    have hd : HasDerivAt ex1Poly.eval (2 * x) x := by
      have hp := ex1Poly.hasDerivAt x
      have hval : (Polynomial.derivative ex1Poly).eval x = 2 * x := by
        simp only [ex1Poly, Polynomial.derivative_add, Polynomial.derivative_pow,
          Polynomial.derivative_X, Polynomial.derivative_one, mul_one, add_zero, Nat.cast_ofNat,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rwa [hval] at hp
    rw [hd.deriv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hx' : |x| ≤ 2 := hx
    linarith
  exact isMixedMonotoneDecomp_of_deriv_abs_le hX
    (fun x _ => ex1Poly.differentiable.differentiableAt) hL

/-- Comparison of `g₁` and `g₂` in Example 1 / Fig. 2: for all `z ∈ [-1, 1]`,
`[g₁(z - 0.5, z + 1), g₁(z + 1, z - 0.5)]` is strictly contained in
`[g₂(z - 0.5, z + 1), g₂(z + 1, z - 0.5)]`. -/
theorem ex1_tighter_than_lin {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ex1LinDecomp (z - 1 / 2) (z + 1) < ex1Decomp (z - 1 / 2) (z + 1) ∧
    ex1Decomp (z + 1) (z - 1 / 2) < ex1LinDecomp (z + 1) (z - 1 / 2) := by
  simp only [ex1LinDecomp, ex1Decomp, ex1Poly, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  have hzsq : z ^ 2 ≤ 1 := by nlinarith
  constructor <;> nlinarith

/-! ### Example 2: Tightness for the Fourth Legendre Polynomial -/

/-- Fourth Legendre polynomial `p₂(x) = (35/8) x⁴ - (15/4) x² + 3/8`
(Section VI.B, `autosam.tex:518`). -/
noncomputable def ex2Poly : ℝ[X] :=
  C (35 / 8) * X ^ 4 - C (15 / 4) * X ^ 2 + C (3 / 8)

/-- Parameterized Gram matrix for `p₂'(x)` (Section VI.B, `autosam.tex:522`). -/
noncomputable def ex2Gram (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(15 / 4), α; -(15 / 4), -2 * α, 35 / 4; α, 35 / 4, 0]

theorem ex2_isGramRep (α : ℝ) : IsGramRep (Polynomial.derivative ex2Poly) (ex2Gram α) := by
  rw [isGramRep_iff]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex2Gram]
  · simp only [ex2Poly, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, add_zero,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [gramEval_eq_sum]
    simp [Fin.sum_univ_three, ex2Gram]
    ring

/-- Polynomial decomposition function `g₃(x, y)` from minimizing the Frobenius objective
(`\label{e:frob}`, `autosam.tex:527-529`). -/
noncomputable def ex2FrobDecomp (x y : ℝ) : ℝ :=
  375 / 1000 + 9206 / 10000 * x - 1875 / 1000 * x ^ 2 + 4897 / 10000 * x ^ 3 +
    21875 / 10000 * x ^ 4 + 8109 / 10000 * x ^ 5 -
  9206 / 10000 * y - 1875 / 1000 * y ^ 2 - 4897 / 10000 * y ^ 3 +
    21875 / 10000 * y ^ 4 - 8109 / 10000 * y ^ 5

theorem ex2FrobDecomp_def (x y : ℝ) :
    ex2FrobDecomp x y =
      375 / 1000 + 9206 / 10000 * x - 1875 / 1000 * x ^ 2 + 4897 / 10000 * x ^ 3 +
        21875 / 10000 * x ^ 4 + 8109 / 10000 * x ^ 5 -
      9206 / 10000 * y - 1875 / 1000 * y ^ 2 - 4897 / 10000 * y ^ 3 +
        21875 / 10000 * y ^ 4 - 8109 / 10000 * y ^ 5 := by rfl

/-- Polynomial decomposition function `g₄(x, y)` from minimizing the 1-norm objective
(`\label{e:l1}`, `autosam.tex:538-540`). -/
noncomputable def ex2L1Decomp (x y : ℝ) : ℝ :=
  375 / 1000 + 81767 / 10000 * x - 1875 / 1000 * x ^ 2 + 12672 / 10000 * x ^ 3 +
    21875 / 10000 * x ^ 4 + 11353 / 10000 * x ^ 5 -
  81767 / 10000 * y - 1875 / 1000 * y ^ 2 - 12672 / 10000 * y ^ 3 +
    21875 / 10000 * y ^ 4 - 11353 / 10000 * y ^ 5

theorem ex2L1Decomp_def (x y : ℝ) :
    ex2L1Decomp x y =
      375 / 1000 + 81767 / 10000 * x - 1875 / 1000 * x ^ 2 + 12672 / 10000 * x ^ 3 +
        21875 / 10000 * x ^ 4 + 11353 / 10000 * x ^ 5 -
      81767 / 10000 * y - 1875 / 1000 * y ^ 2 - 12672 / 10000 * y ^ 3 +
        21875 / 10000 * y ^ 4 - 11353 / 10000 * y ^ 5 := by rfl

private lemma ex2Frob_deriv_nonneg (x : ℝ) :
    0 ≤ 9206 / 10000 - 375 / 100 * x + 14691 / 10000 * x ^ 2 +
      875 / 100 * x ^ 3 + 40545 / 10000 * x ^ 4 := by
  have hsos :
      9206 / 10000 - 375 / 100 * x + 14691 / 10000 * x ^ 2 +
        875 / 100 * x ^ 3 + 40545 / 10000 * x ^ 4 =
      (8109 / 2000 : ℝ) * (x ^ 2 + (8750 / 8109 : ℝ) * x - 43 / 100) ^ 2 +
      (190671073 / 810900000 : ℝ) * (x + (5068125 / 190671073 : ℝ)) ^ 2 +
      (651167729911507 / 3813421460000000 : ℝ) := by ring
  rw [hsos]
  positivity

private lemma ex2L1_deriv_nonneg (x : ℝ) :
    0 ≤ 81767 / 10000 - 375 / 100 * x + 38016 / 10000 * x ^ 2 +
      875 / 100 * x ^ 3 + 56765 / 10000 * x ^ 4 := by
  have hsos :
      81767 / 10000 - 375 / 100 * x + 38016 / 10000 * x ^ 2 +
        875 / 100 * x ^ 3 + 56765 / 10000 * x ^ 4 =
      (11353 / 2000 : ℝ) * (x ^ 2 + (8750 / 11353 : ℝ) * x - 3 / 10) ^ 2 +
      (17418199 / 4541200 : ℝ) * (x - (2554425 / 17418199 : ℝ)) ^ 2 +
      (26417565420937 / 3483639800000 : ℝ) := by ring
  rw [hsos]
  positivity

/-- `g₃` (`\label{e:frob}`, `autosam.tex:527-529`) is a global mixed monotone decomposition
function for `p₂` on `ℝ`. -/
theorem isMixedMonotoneDecomp_ex2Frob :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) ex2Poly.eval ex2FrobDecomp := by
  let q : ℝ[X] := C (375 / 1000) + C (9206 / 10000) * X - C (1875 / 1000) * X ^ 2 +
    C (4897 / 10000) * X ^ 3 + C (21875 / 10000) * X ^ 4 + C (8109 / 10000) * X ^ 5
  let r : ℝ[X] := C (9206 / 10000) * X + C (1875 / 1000) * X ^ 2 +
    C (4897 / 10000) * X ^ 3 - C (21875 / 10000) * X ^ 4 + C (8109 / 10000) * X ^ 5
  have hqr : ∀ x y : ℝ, ex2FrobDecomp x y = q.eval x - r.eval y := by
    intro x y
    simp only [ex2FrobDecomp, q, r, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hq_mono : Monotone q.eval := by
    refine monotone_of_deriv_nonneg q.differentiable fun x => ?_
    rw [(q.hasDerivAt x).deriv]
    have hval : (Polynomial.derivative q).eval x =
        9206 / 10000 - 375 / 100 * x + 14691 / 10000 * x ^ 2 +
          875 / 100 * x ^ 3 + 40545 / 10000 * x ^ 4 := by
      simp [q]
      ring
    rw [hval]
    exact ex2Frob_deriv_nonneg x
  have hr_mono : Monotone r.eval := by
    refine monotone_of_deriv_nonneg r.differentiable fun y => ?_
    rw [(r.hasDerivAt y).deriv]
    have hval : (Polynomial.derivative r).eval y =
        9206 / 10000 - 375 / 100 * (-y) + 14691 / 10000 * (-y) ^ 2 +
          875 / 100 * (-y) ^ 3 + 40545 / 10000 * (-y) ^ 4 := by
      simp [r]
      ring
    rw [hval]
    exact ex2Frob_deriv_nonneg (-y)
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp only [ex2FrobDecomp, ex2Poly, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · intro x₁ _ x₂ _ y _ hx
    rw [hqr, hqr]
    linarith [hq_mono hx]
  · intro x _ y₁ _ y₂ _ hy
    rw [hqr, hqr]
    linarith [hr_mono hy]

/-- `g₄` (`\label{e:l1}`, `autosam.tex:538-540`) is a global mixed monotone decomposition
function for `p₂` on `ℝ`. -/
theorem isMixedMonotoneDecomp_ex2L1 :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) ex2Poly.eval ex2L1Decomp := by
  let q : ℝ[X] := C (375 / 1000) + C (81767 / 10000) * X - C (1875 / 1000) * X ^ 2 +
    C (12672 / 10000) * X ^ 3 + C (21875 / 10000) * X ^ 4 + C (11353 / 10000) * X ^ 5
  let r : ℝ[X] := C (81767 / 10000) * X + C (1875 / 1000) * X ^ 2 +
    C (12672 / 10000) * X ^ 3 - C (21875 / 10000) * X ^ 4 + C (11353 / 10000) * X ^ 5
  have hqr : ∀ x y : ℝ, ex2L1Decomp x y = q.eval x - r.eval y := by
    intro x y
    simp only [ex2L1Decomp, q, r, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hq_mono : Monotone q.eval := by
    refine monotone_of_deriv_nonneg q.differentiable fun x => ?_
    rw [(q.hasDerivAt x).deriv]
    have hval : (Polynomial.derivative q).eval x =
        81767 / 10000 - 375 / 100 * x + 38016 / 10000 * x ^ 2 +
          875 / 100 * x ^ 3 + 56765 / 10000 * x ^ 4 := by
      simp [q]
      ring
    rw [hval]
    exact ex2L1_deriv_nonneg x
  have hr_mono : Monotone r.eval := by
    refine monotone_of_deriv_nonneg r.differentiable fun y => ?_
    rw [(r.hasDerivAt y).deriv]
    have hval : (Polynomial.derivative r).eval y =
        81767 / 10000 - 375 / 100 * (-y) + 38016 / 10000 * (-y) ^ 2 +
          875 / 100 * (-y) ^ 3 + 56765 / 10000 * (-y) ^ 4 := by
      simp [r]
      ring
    rw [hval]
    exact ex2L1_deriv_nonneg (-y)
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp only [ex2L1Decomp, ex2Poly, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · intro x₁ _ x₂ _ y _ hx
    rw [hqr, hqr]
    linarith [hq_mono hx]
  · intro x _ y₁ _ y₂ _ hy
    rw [hqr, hqr]
    linarith [hr_mono hy]

/-- Comparison of `g₃` and `g₄` in Example 2 / Fig. 3: for every non-degenerate interval `[a, b]`
(`a < b`), `[g₃(a, b), g₃(b, a)]` is strictly tighter than `[g₄(a, b), g₄(b, a)]`. -/
theorem ex2_frob_tighter_than_l1 {a b : ℝ} (hab : a < b) :
    ex2L1Decomp a b < ex2FrobDecomp a b ∧ ex2FrobDecomp b a < ex2L1Decomp b a := by
  have h3 : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hab
  have h5 : a ^ 5 < b ^ 5 := Odd.strictMono_pow (by decide : Odd 5) hab
  have hdiff : ∀ x y : ℝ,
      ex2L1Decomp x y - ex2FrobDecomp x y =
        (72561 / 10000 : ℝ) * (x - y) + (7775 / 10000 : ℝ) * (x ^ 3 - y ^ 3) +
        (3244 / 10000 : ℝ) * (x ^ 5 - y ^ 5) := by
    intro x y
    simp only [ex2L1Decomp, ex2FrobDecomp]
    ring
  constructor
  · linarith [hdiff a b]
  · linarith [hdiff b a]

/-! ### Example 3: Checking Monotonicity of a Polynomial -/

/-- Example 3 polynomial `p₃(x) = x⁵/5 - 2x² + 3x`. -/
noncomputable def ex3Poly : ℝ[X] :=
  C (1 / 5) * X ^ 5 - C 2 * X ^ 2 + C 3 * X

/-- Parameterized Gram matrix `G + L(α)` for `p₃'(x) = x⁴ - 4x + 3`. -/
def ex3Gram (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -2, -α; -2, 2 * α, 0; -α, 0, 1]

theorem ex3_isGramRep (α : ℝ) : IsGramRep (Polynomial.derivative ex3Poly) (ex3Gram α) := by
  rw [isGramRep_iff]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex3Gram]
  · simp only [ex3Poly, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [gramEval_eq_sum]
    simp [Fin.sum_univ_three, ex3Gram]
    ring

/-- The matrix `G + L(1)` in Example 3 is positive semidefinite. -/
theorem ex3Gram_one_posSemidef : (ex3Gram 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex3Gram]
  · have hq : star v ⬝ᵥ ex3Gram 1 *ᵥ v = 2 * (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, ex3Gram]
      ring
    rw [hq]
    positivity

/-- Example 3 conclusion: `p₃(x) = x⁵/5 - 2x² + 3x` is monotonically increasing on `ℝ`,
proved via Corollary 1. -/
theorem ex3_monotone : Monotone ex3Poly.eval := by
  refine monotone_of_exists_gramZero_posSemidef (ex3_isGramRep 0) ?_
  refine ⟨ex3Gram 1 - ex3Gram 0, ?_, ?_⟩
  · rw [mem_gramZeroSet_iff]
    refine ⟨(isGramRep_iff.mp (ex3_isGramRep 1)).1.sub (isGramRep_iff.mp (ex3_isGramRep 0)).1,
      fun x => ?_⟩
    rw [gramEval_sub, ← (isGramRep_iff.mp (ex3_isGramRep 1)).2 x,
      ← (isGramRep_iff.mp (ex3_isGramRep 0)).2 x, sub_self]
  · simpa [add_sub_cancel] using ex3Gram_one_posSemidef

/-! ### Example 5 (v1 Example 4): Reachable Set Computation -/

/-- A valid discrete-time trajectory `x[k + 1] = f(x[k]) + u[k]` for `k = 0, ..., N - 1`
with initial condition `x[0] ∈ [ξ_lo, ξ_hi]` and inputs `u[k] ∈ [u_lo, u_hi]`. -/
def IsTrajectory (f : ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (N : ℕ) (x u : ℕ → ℝ) : Prop :=
  (ξ_lo ≤ x 0 ∧ x 0 ≤ ξ_hi) ∧
  ∀ k < N, u_lo ≤ u k ∧ u k ≤ u_hi ∧ x (k + 1) = f (x k) + u k

/-- The exact reachable set `ℛ_N` after `N` steps (Section VI.E / Example 5, cf. Definition 4 of
`[10068731]`). -/
def reachableSet (f : ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (N : ℕ) : Set ℝ :=
  {y | ∃ x u : ℕ → ℝ, IsTrajectory f u_lo u_hi ξ_lo ξ_hi N x u ∧ y = x N}

/-- Coupled propagation `(x_lo[k], x_hi[k])` for over-approximating the reachable set. -/
def overApproxPair (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ξ_lo, ξ_hi)
  | k + 1 =>
      let p := overApproxPair g u_lo u_hi ξ_lo ξ_hi k
      (g p.1 p.2 + u_lo, g p.2 p.1 + u_hi)

/-- Lower bound sequence `x_lo[k]` of the reachable set over-approximation. -/
def overApproxLo (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (k : ℕ) : ℝ :=
  (overApproxPair g u_lo u_hi ξ_lo ξ_hi k).1

/-- Upper bound sequence `x_hi[k]` of the reachable set over-approximation. -/
def overApproxHi (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (k : ℕ) : ℝ :=
  (overApproxPair g u_lo u_hi ξ_lo ξ_hi k).2

@[simp]
theorem overApproxLo_zero (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) :
    overApproxLo g u_lo u_hi ξ_lo ξ_hi 0 = ξ_lo := by rfl

@[simp]
theorem overApproxHi_zero (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) :
    overApproxHi g u_lo u_hi ξ_lo ξ_hi 0 = ξ_hi := by rfl

@[simp]
theorem overApproxLo_succ (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (k : ℕ) :
    overApproxLo g u_lo u_hi ξ_lo ξ_hi (k + 1) =
      g (overApproxLo g u_lo u_hi ξ_lo ξ_hi k) (overApproxHi g u_lo u_hi ξ_lo ξ_hi k) + u_lo := by
  rfl

@[simp]
theorem overApproxHi_succ (g : ℝ → ℝ → ℝ) (u_lo u_hi ξ_lo ξ_hi : ℝ) (k : ℕ) :
    overApproxHi g u_lo u_hi ξ_lo ξ_hi (k + 1) =
      g (overApproxHi g u_lo u_hi ξ_lo ξ_hi k) (overApproxLo g u_lo u_hi ξ_lo ξ_hi k) + u_hi := by
  rfl

/-- The over-approximation bounds stay ordered: `x_lo[k] ≤ x_hi[k]` for every `k : ℕ`. -/
theorem overApproxLo_le_overApproxHi {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsMixedMonotoneDecomp (Set.univ : Set ℝ) f g)
    {u_lo u_hi ξ_lo ξ_hi : ℝ} (hu : u_lo ≤ u_hi) (hξ : ξ_lo ≤ ξ_hi) (k : ℕ) :
    overApproxLo g u_lo u_hi ξ_lo ξ_hi k ≤ overApproxHi g u_lo u_hi ξ_lo ξ_hi k := by
  induction k with
  | zero => exact hξ
  | succ k ih =>
    rw [overApproxLo_succ, overApproxHi_succ]
    have hb := hg.bounding (mem_univ _) (mem_univ _) (mem_univ _) ih le_rfl
    linarith [hb.1, hb.2.2]

/-- Reachable set over-approximation theorem (Section VI.E / Example 5):
If `g` is a global mixed monotone decomposition function for `f`, then
`ℛ_N ⊆ [x_lo[N], x_hi[N]]` for all `N : ℕ`. -/
theorem reachableSet_subset_overApprox {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsMixedMonotoneDecomp (Set.univ : Set ℝ) f g)
    (u_lo u_hi ξ_lo ξ_hi : ℝ) (N : ℕ) :
    reachableSet f u_lo u_hi ξ_lo ξ_hi N ⊆
      Icc (overApproxLo g u_lo u_hi ξ_lo ξ_hi N) (overApproxHi g u_lo u_hi ξ_lo ξ_hi N) := by
  rintro y ⟨x, u, htraj, rfl⟩
  have hstep : ∀ k ≤ N,
      overApproxLo g u_lo u_hi ξ_lo ξ_hi k ≤ x k ∧
      x k ≤ overApproxHi g u_lo u_hi ξ_lo ξ_hi k := by
    intro k hk
    induction k with
    | zero => exact htraj.1
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hu1, hu2, hdyn⟩ := htraj.2 k (Nat.lt_of_succ_le hk)
      rw [overApproxLo_succ, overApproxHi_succ, hdyn]
      have hb := hg.bounding (mem_univ _) (mem_univ _) (mem_univ _) hlo hhi
      exact ⟨by linarith [hb.1], by linarith [hb.2.2]⟩
  exact hstep N le_rfl

/-- Example 5 (v1 Example 4) polynomial dynamics `f(x) = 0.7 x + 0.32 x²`. -/
noncomputable def ex4Poly : ℝ[X] :=
  C (7 / 10) * X + C (32 / 100) * X ^ 2

/-- Gram matrix `G₄ = !![7/10, 32/100; 32/100, 0]` for `f'(x) = 0.7 + 0.64 x`. -/
noncomputable def ex4Gram : Matrix (Fin 2) (Fin 2) ℝ := !![7 / 10, 32 / 100; 32 / 100, 0]

theorem ex4_isGramRep : IsGramRep (Polynomial.derivative ex4Poly) ex4Gram := by
  rw [isGramRep_iff]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex4Gram]
  · simp only [ex4Poly, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [gramEval_eq_sum]
    simp [Fin.sum_univ_two, ex4Gram]
    ring

/-- Spectral discriminant `s = √(0.7² + 4 · 0.32²)` for `ex4Gram`. -/
noncomputable def ex4Disc : ℝ := Real.sqrt ((7 / 10 : ℝ) ^ 2 + 4 * (32 / 100 : ℝ) ^ 2)

/-- Positive eigenvalue `λ₁ = (0.7 + s) / 2` of `ex4Gram`. -/
noncomputable def ex4EigPos : ℝ := (7 / 10 + ex4Disc) / 2

/-- Negative eigenvalue `λ₂ = (0.7 - s) / 2` of `ex4Gram`. -/
noncomputable def ex4EigNeg : ℝ := (7 / 10 - ex4Disc) / 2

/-- Exact spectral PSD factor `U₄` of `ex4Gram`. -/
noncomputable def ex4U : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ex4Disc) • !![ex4EigPos ^ 2, ex4EigPos * (32 / 100);
                     ex4EigPos * (32 / 100), (32 / 100) ^ 2]

/-- Exact spectral PSD factor `V₄` of `ex4Gram`. -/
noncomputable def ex4V : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ex4Disc) • !![ex4EigNeg ^ 2, ex4EigNeg * (32 / 100);
                     ex4EigNeg * (32 / 100), (32 / 100) ^ 2]

private lemma ex4Disc_pos : 0 < ex4Disc := by
  unfold ex4Disc
  positivity

theorem ex4U_posSemidef : ex4U.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex4U]
  · have hq : star v ⬝ᵥ ex4U *ᵥ v = (1 / ex4Disc) * (ex4EigPos * v 0 + (32 / 100) * v 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, ex4U]
      ring
    rw [hq]
    have hs : 0 ≤ 1 / ex4Disc := div_nonneg zero_le_one ex4Disc_pos.le
    positivity

theorem ex4V_posSemidef : ex4V.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex4V]
  · have hq : star v ⬝ᵥ ex4V *ᵥ v = (1 / ex4Disc) * (ex4EigNeg * v 0 + (32 / 100) * v 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, ex4V]
      ring
    rw [hq]
    have hs : 0 ≤ 1 / ex4Disc := div_nonneg zero_le_one ex4Disc_pos.le
    positivity

theorem ex4Gram_eq_sub : ex4Gram = ex4U - ex4V := by
  have hsne : ex4Disc ≠ 0 := ex4Disc_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4Gram, ex4U, ex4V, ex4EigPos, ex4EigNeg]
  · field_simp [hsne]; ring
  · field_simp [hsne]; ring
  · field_simp [hsne]; ring

/-- The exact spectral decomposition `polyDecompFun ex4Poly ex4U ex4V` is a global mixed
monotone decomposition function for `f(x) = 0.7x + 0.32x²` on `ℝ`. -/
theorem isMixedMonotoneDecomp_ex4Exact :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) ex4Poly.eval
      (polyDecompFun ex4Poly ex4U ex4V) := by
  exact isMixedMonotoneDecomp_polyDecompFun ex4_isGramRep (zero_mem_gramZeroSet 1)
    ex4U_posSemidef ex4V_posSemidef (by rw [add_zero]; exact ex4Gram_eq_sub)

/-- Reachable set over-approximation for Example 5 (v1 Example 4, `f(x) = 0.7x + 0.32x²`,
`-0.1 ≤ u[k] ≤ 0.1`, initial interval `[ξ_lo, ξ_hi]`) using the exact spectral polynomial
decomposition function. -/
theorem ex4_reachableSet_overApprox (ξ_lo ξ_hi : ℝ) (N : ℕ) :
    reachableSet ex4Poly.eval (-(1 / 10)) (1 / 10) ξ_lo ξ_hi N ⊆
      Icc (overApproxLo (polyDecompFun ex4Poly ex4U ex4V) (-(1 / 10)) (1 / 10) ξ_lo ξ_hi N)
          (overApproxHi (polyDecompFun ex4Poly ex4U ex4V) (-(1 / 10)) (1 / 10) ξ_lo ξ_hi N) :=
  reachableSet_subset_overApprox isMixedMonotoneDecomp_ex4Exact (-(1 / 10)) (1 / 10) ξ_lo ξ_hi N

/-- The 4-significant-digit rounded polynomial printed in `\label{e:overapp}` of Example 5. -/
noncomputable def ex4PrintedDecomp (x y : ℝ) : ℝ :=
  7163 / 10000 * x + 2781 / 10000 * x ^ 2 + 3599 / 100000 * x ^ 3 -
  163 / 10000 * y + 419 / 10000 * y ^ 2 - 3599 / 100000 * y ^ 3

theorem ex4PrintedDecomp_def (x y : ℝ) :
    ex4PrintedDecomp x y =
      7163 / 10000 * x + 2781 / 10000 * x ^ 2 + 3599 / 100000 * x ^ 3 -
      163 / 10000 * y + 419 / 10000 * y ^ 2 - 3599 / 100000 * y ^ 3 := by rfl

/-- Due to 4-digit decimal rounding of the numerical SDP solution in `\label{e:overapp}`, the
literal printed polynomial `ex4PrintedDecomp` fails monotonicity in `x` near `x ≈ -2.576` and is
therefore not a global mixed monotone decomposition function on `ℝ`
(see `README.md` `## Formalization Notes`). -/
theorem not_isMixedMonotoneDecomp_ex4Printed :
    ¬ IsMixedMonotoneDecomp (Set.univ : Set ℝ) ex4Poly.eval ex4PrintedDecomp := by
  intro h
  have hinc := ((isMixedMonotoneDecomp_iff _ _ _).mp h).2.1
    (-(257 / 100 : ℝ)) (mem_univ _) (-(258 / 100 : ℝ)) (mem_univ _) 0 (mem_univ _) (by norm_num)
  simp only [ex4PrintedDecomp] at hinc
  norm_num at hinc

/-- On `[-2.5, ∞)` (which contains the entire reachability regime from the origin),
the printed 4-digit polynomial `ex4PrintedDecomp` is a valid mixed monotone decomposition
function for `f(x) = 0.7x + 0.32x²`. -/
theorem isMixedMonotoneDecomp_ex4Printed_Ici :
    IsMixedMonotoneDecomp (Ici (-(5 / 2 : ℝ))) ex4Poly.eval ex4PrintedDecomp := by
  let q : ℝ[X] := C (7163 / 10000) * X + C (2781 / 10000) * X ^ 2 + C (3599 / 100000) * X ^ 3
  let r : ℝ[X] := C (163 / 10000) * X - C (419 / 10000) * X ^ 2 + C (3599 / 100000) * X ^ 3
  have hqr : ∀ x y : ℝ, ex4PrintedDecomp x y = q.eval x - r.eval y := by
    intro x y
    simp only [ex4PrintedDecomp, q, r, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hq_mono : MonotoneOn q.eval (Ici (-(5 / 2 : ℝ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) q.differentiable.continuous.continuousOn
      q.differentiable.differentiableOn fun x hx => ?_
    have hxmem : -(5 / 2 : ℝ) ≤ x := interior_subset hx
    rw [(q.hasDerivAt x).deriv]
    have hval : (Polynomial.derivative q).eval x =
        7163 / 10000 + 5562 / 10000 * x + 10797 / 100000 * x ^ 2 := by
      simp [q]
      ring
    rw [hval]
    have hquad :
        7163 / 10000 + 5562 / 10000 * x + 10797 / 100000 * x ^ 2 =
        (10797 / 100000 : ℝ) * (x + 5 / 2) ^ 2 + (327 / 20000 : ℝ) * (x + 5 / 2) +
          (49 / 80000 : ℝ) := by ring
    rw [hquad]
    have hnonneg : 0 ≤ x + 5 / 2 := by linarith
    positivity
  have hr_mono : Monotone r.eval := by
    refine monotone_of_deriv_nonneg r.differentiable fun y => ?_
    rw [(r.hasDerivAt y).deriv]
    have hval : (Polynomial.derivative r).eval y =
        163 / 10000 - 838 / 10000 * y + 10797 / 100000 * y ^ 2 := by
      simp [r]
      ring
    rw [hval]
    have hsos :
        163 / 10000 - 838 / 10000 * y + 10797 / 100000 * y ^ 2 =
        (10797 / 100000 : ℝ) * (y - (4190 / 10797 : ℝ)) ^ 2 +
          (4301 / 107970000 : ℝ) := by ring
    rw [hsos]
    positivity
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp only [ex4PrintedDecomp, ex4Poly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · intro x₁ hx₁ x₂ hx₂ y _ hx
    rw [hqr, hqr]
    linarith [hq_mono hx₂ hx₁ hx]
  · intro x _ y₁ _ y₂ _ hy
    rw [hqr, hqr]
    linarith [hr_mono hy]

end

end Papers.arxiv_2312_15517
