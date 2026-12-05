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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2312_15517.Defs
public import Papers.arxiv_2312_15517.MixedMonotonicity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Monotonicity of Univariate Polynomial Functions

This module formalizes Section IV of Adam M. Tahir,
"On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`, `autosam.tex`):

- **Constructive polynomial decomposition** (`decompUp`, `decompDown`, `polyDecompFun`,
  `isMixedMonotoneDecomp_polyDecompFun`): `\label{e:pmono}`, and
  `\label{e:decomp}`.
- **Theorem 1** (`theorem_mixedMonotone_of_gramRep`, `every_polynomial_isMixedMonotone`):
  Every univariate polynomial function is globally mixed monotone on `ℝ` with a polynomial
  decomposition function `g(x, y) = q(x) - r(y)` constructed from a Gram matrix representation
  of `p'`.
- **Corollary 1** (`monotone_of_exists_gramZero_posSemidef`,
  `antitone_of_exists_gramZero_negSemidef`): Sufficient Gram-matrix positivity/negativity
  criteria for global monotonicity of a polynomial.
- **Section IV.A Tightness Bound** (`abs_gramEval_le_frobenius_mul_sq`,
  `tightness_triangle_ineq`, `tightness_mvt_decompUp`, `tightness_mvt_decompDown`,
  `tightness_frobenius_bound`): Mean-value and Frobenius-norm upper bound motivating the
  objective `J(α, U, V) = ‖U‖_F + ‖V‖_F` in `\label{e:frobob}`.
-/

namespace Papers.arxiv_2312_15517

open Polynomial Matrix Set BigOperators
open scoped Matrix.Norms.Frobenius

public section

/-! ### Section IV: Polynomial Decomposition Construction and Theorem 1 -/

/-- The monotonically increasing polynomial component `q(x) = ∫ (x^{σ})ᵀ U x^{σ} dx + p(0)`
from Equation (5a). -/
noncomputable def decompUp {σ : ℕ} (p : ℝ[X])
    (U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) : ℝ[X] :=
  polyIntegral (gramPoly U) + C (p.eval 0)

theorem decompUp_def {σ : ℕ} (p : ℝ[X]) (U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    decompUp p U = polyIntegral (gramPoly U) + C (p.eval 0) := by rfl

/-- The monotonically increasing polynomial component `r(y) = ∫ (y^{σ})ᵀ V y^{σ} dy`
from Equation (5b). -/
noncomputable def decompDown {σ : ℕ}
    (V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) : ℝ[X] :=
  polyIntegral (gramPoly V)

theorem decompDown_def {σ : ℕ} (V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    decompDown V = polyIntegral (gramPoly V) := by rfl

/-- The polynomial decomposition function `g(x, y) = q(x) - r(y)` from Equation (7). -/
noncomputable def polyDecompFun {σ : ℕ} (p : ℝ[X])
    (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x y : ℝ) : ℝ :=
  (decompUp p U).eval x - (decompDown V).eval y

theorem polyDecompFun_def {σ : ℕ} (p : ℝ[X])
    (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x y : ℝ) :
    polyDecompFun p U V x y = (decompUp p U).eval x - (decompDown V).eval y := by rfl

@[simp]
theorem derivative_decompUp {σ : ℕ} (p : ℝ[X])
    (U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    Polynomial.derivative (decompUp p U) = gramPoly U := by
  simp [decompUp]

@[simp]
theorem derivative_decompDown {σ : ℕ}
    (V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    Polynomial.derivative (decompDown V) = gramPoly V := by
  simp [decompDown]

/-- Two real polynomials with the same values on `ℝ` are equal; hence `gramPoly G = p`
whenever `IsGramRep p G`. -/
theorem gramPoly_eq_of_isGramRep {σ : ℕ} {p : ℝ[X]}
    {G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ} (hG : IsGramRep p G) :
    gramPoly G = p := by
  apply Polynomial.funext
  intro x
  rw [eval_gramPoly, ← ((isGramRep_iff.mp hG).2 x)]

/-- Derivative of `x ↦ (decompUp p U).eval x` is `(x^{σ})ᵀ U x^{σ}`. -/
theorem hasDerivAt_decompUp {σ : ℕ} (p : ℝ[X])
    (U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    HasDerivAt (fun t => (decompUp p U).eval t) (gramEval U x) x := by
  simpa [derivative_decompUp, eval_gramPoly] using (decompUp p U).hasDerivAt x

/-- Derivative of `y ↦ (decompDown V).eval y` is `(y^{σ})ᵀ V y^{σ}`. -/
theorem hasDerivAt_decompDown {σ : ℕ}
    (V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (y : ℝ) :
    HasDerivAt (fun t => (decompDown V).eval t) (gramEval V y) y := by
  simpa [derivative_decompDown, eval_gramPoly] using (decompDown V).hasDerivAt y

/-- If `U ⪰ 0`, then `decompUp p U` is monotonically increasing on `ℝ`. -/
theorem monotone_eval_decompUp {σ : ℕ} (p : ℝ[X])
    {U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ} (hU : U.PosSemidef) :
    Monotone (decompUp p U).eval := by
  refine monotone_of_deriv_nonneg (decompUp p U).differentiable fun x => ?_
  rw [(hasDerivAt_decompUp p U x).deriv]
  exact gramEval_nonneg_of_posSemidef hU x

/-- If `V ⪰ 0`, then `decompDown V` is monotonically increasing on `ℝ`. -/
theorem monotone_eval_decompDown {σ : ℕ}
    {V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ} (hV : V.PosSemidef) :
    Monotone (decompDown V).eval := by
  refine monotone_of_deriv_nonneg (decompDown V).differentiable fun y => ?_
  rw [(hasDerivAt_decompDown V y).deriv]
  exact gramEval_nonneg_of_posSemidef hV y

/-- Constructive form of Theorem 1:
Given a Gram matrix representation `G` of `p'`, any `L ∈ ℒ`, and positive semidefinite
matrices `U, V ⪰ 0` satisfying `G + L = U - V`, the function
`g(x, y) = (decompUp p U).eval x - (decompDown V).eval y` is a mixed monotone decomposition
function for `p` on `ℝ`. -/
theorem isMixedMonotoneDecomp_polyDecompFun {σ : ℕ} {p : ℝ[X]}
    {G L U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hG : IsGramRep (Polynomial.derivative p) G)
    (hL : L ∈ gramZeroSet σ)
    (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hdecomp : G + L = U - V) :
    IsMixedMonotoneDecomp (Set.univ : Set ℝ) p.eval (polyDecompFun p U V) := by
  have hGL : IsGramRep (Polynomial.derivative p) (G + L) := hG.add_gramZero hL
  have hpoly : gramPoly U - gramPoly V = Polynomial.derivative p := by
    rw [← gramPoly_sub, ← hdecomp, gramPoly_eq_of_isGramRep hGL]
  have hdiag_poly : decompUp p U - decompDown V = p := by
    rw [decompUp, decompDown]
    calc polyIntegral (gramPoly U) + C (p.eval 0) - polyIntegral (gramPoly V)
        = (polyIntegral (gramPoly U) - polyIntegral (gramPoly V)) + C (p.eval 0) := by ring
      _ = polyIntegral (gramPoly U - gramPoly V) + C (p.eval 0) := by rw [polyIntegral_sub]
      _ = polyIntegral (Polynomial.derivative p) + C (p.eval 0) := by rw [hpoly]
      _ = p := polyIntegral_derivative_add_C p
  rw [isMixedMonotoneDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    rw [polyDecompFun, ← Polynomial.eval_sub, hdiag_poly]
  · intro x₁ _ x₂ _ y _ hx
    rw [polyDecompFun, polyDecompFun]
    linarith [monotone_eval_decompUp p hU hx]
  · intro x _ y₁ _ y₂ _ hy
    rw [polyDecompFun, polyDecompFun]
    linarith [monotone_eval_decompDown hV hy]

/-- Theorem 1:
Let `p : ℝ[X]` be a univariate polynomial whose derivative has a Gram matrix representation `G`
of degree parameter `σ`, and let `L ∈ ℒ`. Then there exist `U, V ⪰ 0` with `G + L = U - V`
and polynomials `q = decompUp p U`, `r = decompDown V` such that
`g(x, y) = q(x) - r(y)` is a mixed monotone decomposition function for `p` on `ℝ`. -/
theorem theorem_mixedMonotone_of_gramRep {σ : ℕ} (p : ℝ[X])
    {G L : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hG : IsGramRep (Polynomial.derivative p) G)
    (hL : L ∈ gramZeroSet σ) :
    ∃ (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (q r : ℝ[X]),
      U.PosSemidef ∧ V.PosSemidef ∧ G + L = U - V ∧
      q = decompUp p U ∧ r = decompDown V ∧
      IsMixedMonotoneDecomp (Set.univ : Set ℝ) p.eval (fun x y => q.eval x - r.eval y) := by
  have hsymm : (G + L).IsSymm := (isGramRep_iff.mp hG).1.add (mem_gramZeroSet_iff.mp hL).1
  obtain ⟨U, V, hU, hV, hdecomp⟩ := exists_posSemidef_sub_of_isSymm hsymm
  exact ⟨U, V, decompUp p U, decompDown V, hU, hV, hdecomp, rfl, rfl,
    isMixedMonotoneDecomp_polyDecompFun hG hL hU hV hdecomp⟩

/-- Global consequence of Theorem 1: Every univariate real polynomial `p` is globally mixed
monotone on `ℝ` with a polynomial decomposition function `g(x, y) = q(x) - r(y)`. -/
theorem every_polynomial_isMixedMonotone (p : ℝ[X]) :
    ∃ q r : ℝ[X],
      IsMixedMonotoneDecomp (Set.univ : Set ℝ) p.eval (fun x y => q.eval x - r.eval y) := by
  obtain ⟨G, hG⟩ := exists_isGramRep (Polynomial.derivative p)
  obtain ⟨_, _, q, r, _, _, _, _, _, hdecomp⟩ :=
    theorem_mixedMonotone_of_gramRep p hG (zero_mem_gramZeroSet _)
  exact ⟨q, r, hdecomp⟩

/-- Every univariate real polynomial is mixed monotone on `ℝ`. -/
theorem isMixedMonotoneOn_univ_polynomial (p : ℝ[X]) :
    IsMixedMonotoneOn (Set.univ : Set ℝ) p.eval := by
  rw [isMixedMonotoneOn_iff]
  obtain ⟨q, r, hdecomp⟩ := every_polynomial_isMixedMonotone p
  exact ⟨fun x y => q.eval x - r.eval y, hdecomp⟩

/-! ### Corollary 1: Sufficient Condition for Monotonicity of a Polynomial -/

private lemma gramPoly_zero {σ : ℕ} :
    gramPoly (0 : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) = 0 := by
  rw [gramPoly_def]
  simp

private lemma polyIntegral_zero : polyIntegral (0 : ℝ[X]) = 0 := by
  rw [polyIntegral_def]
  simp

/-- Corollary 1 (increasing case):
If `p'` has a Gram matrix representation `G` and there exists `L ∈ ℒ` such that `G + L ⪰ 0`,
then `p` is monotonically increasing on `ℝ`. -/
theorem monotone_of_exists_gramZero_posSemidef {σ : ℕ} {p : ℝ[X]}
    {G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hG : IsGramRep (Polynomial.derivative p) G)
    (hpos : ∃ L ∈ gramZeroSet σ, (G + L).PosSemidef) :
    Monotone p.eval := by
  rcases hpos with ⟨L, hL, hGL⟩
  have hmm := isMixedMonotoneDecomp_polyDecompFun hG hL hGL Matrix.PosSemidef.zero
    (by simp)
  have h0 : decompDown (0 : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) = 0 := by
    rw [decompDown, gramPoly_zero, polyIntegral_zero]
  intro x y hxy
  have h1 := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).1 x (mem_univ x)
  have h2 := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).1 y (mem_univ y)
  have hinc := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).2.1 y (mem_univ y) x (mem_univ x)
    x (mem_univ x) hxy
  rw [polyDecompFun, polyDecompFun, h0, Polynomial.eval_zero, sub_zero, sub_zero] at hinc
  rw [polyDecompFun, h0, Polynomial.eval_zero, sub_zero] at h1 h2
  change p.eval x ≤ p.eval y
  linarith

/-- Corollary 1 (decreasing case):
If `p'` has a Gram matrix representation `G` and there exists `L ∈ ℒ` such that `G + L ⪯ 0`
(i.e. `-(G + L) ⪰ 0`), then `p` is monotonically decreasing on `ℝ`. -/
theorem antitone_of_exists_gramZero_negSemidef {σ : ℕ} {p : ℝ[X]}
    {G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hG : IsGramRep (Polynomial.derivative p) G)
    (hneg : ∃ L ∈ gramZeroSet σ, (-(G + L)).PosSemidef) :
    Antitone p.eval := by
  rcases hneg with ⟨L, hL, hGL⟩
  have hmm := isMixedMonotoneDecomp_polyDecompFun hG hL Matrix.PosSemidef.zero hGL
    (by simp)
  have h0 : decompUp p (0 : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) = C (p.eval 0) := by
    rw [decompUp, gramPoly_zero, polyIntegral_zero, zero_add]
  intro x y hxy
  have h1 := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).1 x (mem_univ x)
  have h2 := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).1 y (mem_univ y)
  have hdec := ((isMixedMonotoneDecomp_iff _ _ _).mp hmm).2.2 x (mem_univ x) y (mem_univ y)
    x (mem_univ x) hxy
  rw [polyDecompFun, polyDecompFun, h0, Polynomial.eval_C] at hdec
  rw [polyDecompFun, h0, Polynomial.eval_C] at h1 h2
  change p.eval y ≤ p.eval x
  linarith

/-! ### Section IV.A: Polynomial Decomposition Function Tightness -/

/-- Frobenius-norm objective function `J(U, V) = ‖U‖_F + ‖V‖_F` from Equation (9). -/
noncomputable def frobObjective {σ : ℕ}
    (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) : ℝ :=
  ‖U‖ + ‖V‖

theorem frobObjective_def {σ : ℕ} (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    frobObjective U V = ‖U‖ + ‖V‖ := by rfl

/-- Cauchy–Schwarz bound for the quadratic form `(x^{σ})ᵀ M x^{σ}` in terms of the
Frobenius norm `‖M‖_F` and squared Euclidean norm `‖x^{σ}‖₂²`:
`|(x^{σ})ᵀ M x^{σ}| ≤ ‖M‖_F * ‖x^{σ}‖₂²`. -/
theorem abs_gramEval_le_frobenius_mul_sq {σ : ℕ}
    (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    |gramEval M x| ≤ ‖M‖ * ‖WithLp.toLp 2 (monomialVec σ x)‖ ^ 2 := by
  let v := monomialVec σ x
  have hcs :
      ∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| * (|v p.1| * |v p.2|) ≤
        Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| ^ 2) *
        Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), (|v p.1| * |v p.2|) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun p : Fin (σ + 1) × Fin (σ + 1) => |M p.1 p.2|)
      (fun p : Fin (σ + 1) × Fin (σ + 1) => |v p.1| * |v p.2|)
  have habs : |gramEval M x| ≤
      ∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| * (|v p.1| * |v p.2|) := by
    rw [gramEval_eq_sum]
    calc |∑ i : Fin (σ + 1), ∑ j : Fin (σ + 1), M i j * x ^ ((i : ℕ) + (j : ℕ))|
        = |∑ p : Fin (σ + 1) × Fin (σ + 1), M p.1 p.2 * (v p.1 * v p.2)| := by
            rw [Fintype.sum_prod_type]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp [v, pow_add]
      _ ≤ ∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2 * (v p.1 * v p.2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| * (|v p.1| * |v p.2|) := by
            refine Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_mul]
  have hfrob : Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| ^ 2) = ‖M‖ := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, ← Real.rpow_natCast]
    norm_num
  have hvec : Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), (|v p.1| * |v p.2|) ^ 2) =
      ‖WithLp.toLp 2 v‖ ^ 2 := by
    have hprod :
        ∑ p : Fin (σ + 1) × Fin (σ + 1), (|v p.1| * |v p.2|) ^ 2 =
          (∑ i : Fin (σ + 1), |v i| ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ ∑ i : Fin (σ + 1), |v i| ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hprod, Real.sqrt_sq hnn]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]
  calc |gramEval M x|
      ≤ ∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| * (|v p.1| * |v p.2|) := habs
    _ ≤ Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), |M p.1 p.2| ^ 2) *
        Real.sqrt (∑ p : Fin (σ + 1) × Fin (σ + 1), (|v p.1| * |v p.2|) ^ 2) := hcs
    _ = ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by rw [hfrob, hvec]

/-- Triangle inequality for the interval width `|g(x_hi, x_lo) - g(x_lo, x_hi)|`
(Section IV.A). -/
theorem tightness_triangle_ineq {σ : ℕ} (p : ℝ[X])
    (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x_lo x_hi : ℝ) :
    |polyDecompFun p U V x_hi x_lo - polyDecompFun p U V x_lo x_hi| ≤
      |(decompUp p U).eval x_hi - (decompUp p U).eval x_lo| +
      |(decompDown V).eval x_hi - (decompDown V).eval x_lo| := by
  have heq : polyDecompFun p U V x_hi x_lo - polyDecompFun p U V x_lo x_hi =
      ((decompUp p U).eval x_hi - (decompUp p U).eval x_lo) +
      ((decompDown V).eval x_hi - (decompDown V).eval x_lo) := by
    simp only [polyDecompFun]
    ring
  rw [heq]
  exact abs_add_le _ _

/-- Mean value theorem identity for `q = decompUp p U` (Section IV.A):
for `x_lo ≤ x_hi`, there exists `ξ₁ ∈ [x_lo, x_hi]` such that
`q(x_hi) - q(x_lo) = (ξ₁^{σ})ᵀ U ξ₁^{σ} (x_hi - x_lo)`. -/
theorem tightness_mvt_decompUp {σ : ℕ} (p : ℝ[X])
    (U : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) {x_lo x_hi : ℝ} (h : x_lo ≤ x_hi) :
    ∃ ξ₁ ∈ Icc x_lo x_hi,
      (decompUp p U).eval x_hi - (decompUp p U).eval x_lo =
        gramEval U ξ₁ * (x_hi - x_lo) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨x_lo, ⟨le_rfl, le_rfl⟩, by simp⟩
  · obtain ⟨ξ₁, hξ₁, hderiv⟩ := exists_hasDerivAt_eq_slope (decompUp p U).eval
      (fun t => gramEval U t) hlt (decompUp p U).differentiable.continuous.continuousOn
      (fun t _ => hasDerivAt_decompUp p U t)
    refine ⟨ξ₁, Ioo_subset_Icc_self hξ₁, ?_⟩
    have hne : x_hi - x_lo ≠ 0 := sub_ne_zero.mpr hlt.ne'
    exact (eq_div_iff hne).mp hderiv |>.symm

/-- Mean value theorem identity for `r = decompDown V` (Section IV.A):
for `x_lo ≤ x_hi`, there exists `ξ₂ ∈ [x_lo, x_hi]` such that
`r(x_hi) - r(x_lo) = (ξ₂^{σ})ᵀ V ξ₂^{σ} (x_hi - x_lo)`. -/
theorem tightness_mvt_decompDown {σ : ℕ}
    (V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) {x_lo x_hi : ℝ} (h : x_lo ≤ x_hi) :
    ∃ ξ₂ ∈ Icc x_lo x_hi,
      (decompDown V).eval x_hi - (decompDown V).eval x_lo =
        gramEval V ξ₂ * (x_hi - x_lo) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨x_lo, ⟨le_rfl, le_rfl⟩, by simp⟩
  · obtain ⟨ξ₂, hξ₂, hderiv⟩ := exists_hasDerivAt_eq_slope (decompDown V).eval
      (fun t => gramEval V t) hlt (decompDown V).differentiable.continuous.continuousOn
      (fun t _ => hasDerivAt_decompDown V t)
    refine ⟨ξ₂, Ioo_subset_Icc_self hξ₂, ?_⟩
    have hne : x_hi - x_lo ≠ 0 := sub_ne_zero.mpr hlt.ne'
    exact (eq_div_iff hne).mp hderiv |>.symm

/-- Section IV.A Tightness Bound:
For any `x_lo ≤ x_hi`, there exist `ξ₁, ξ₂ ∈ [x_lo, x_hi]` such that
`|g(x_hi, x_lo) - g(x_lo, x_hi)|` is bounded by
`‖U‖_F ‖ξ₁^{σ}‖₂² |x_hi - x_lo| + ‖V‖_F ‖ξ₂^{σ}‖₂² |x_hi - x_lo|`. -/
theorem tightness_frobenius_bound {σ : ℕ} (p : ℝ[X])
    (U V : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) {x_lo x_hi : ℝ} (h : x_lo ≤ x_hi) :
    ∃ ξ₁ ∈ Icc x_lo x_hi, ∃ ξ₂ ∈ Icc x_lo x_hi,
      |polyDecompFun p U V x_hi x_lo - polyDecompFun p U V x_lo x_hi| ≤
        ‖U‖ * ‖WithLp.toLp 2 (monomialVec σ ξ₁)‖ ^ 2 * |x_hi - x_lo| +
        ‖V‖ * ‖WithLp.toLp 2 (monomialVec σ ξ₂)‖ ^ 2 * |x_hi - x_lo| := by
  obtain ⟨ξ₁, hξ₁, hq⟩ := tightness_mvt_decompUp p U h
  obtain ⟨ξ₂, hξ₂, hr⟩ := tightness_mvt_decompDown V h
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  have htri := tightness_triangle_ineq p U V x_lo x_hi
  rw [hq, hr, abs_mul, abs_mul] at htri
  have h1 := mul_le_mul_of_nonneg_right (abs_gramEval_le_frobenius_mul_sq U ξ₁)
    (abs_nonneg (x_hi - x_lo))
  have h2 := mul_le_mul_of_nonneg_right (abs_gramEval_le_frobenius_mul_sq V ξ₂)
    (abs_nonneg (x_hi - x_lo))
  linarith

end

end Papers.arxiv_2312_15517
