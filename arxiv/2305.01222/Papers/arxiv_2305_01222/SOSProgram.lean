module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schneeberger, Florian Dörfler,
   Silvia Mastellone, "SOS Construction of Compatible Control Lyapunov and Barrier Functions",
   arXiv:2305.01222 (v1), https://arxiv.org/abs/2305.01222v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2305_01222.Positivstellensatz

import Mathlib.Tactic

/-!
# Linear Gram-Matrix Parameterization and Unified SOS Program

This module formalizes the linearly parameterized Gram-matrix representation of SOS polynomials,
the unified bilinear SOS optimization program, its feasibility and certificate soundness theorems,
and positive/negative non-vacuity witnesses from Schneeberger, Dörfler, and Mastellone, *"SOS
Construction of Compatible Control Lyapunov and Barrier Functions"* (`arXiv:2305.01222v1`):

1. **Linear Gram-matrix parameterization**: `LinearParamGramMatrix n d l` parameterizes symmetric
   Gram matrices `Q(v) = Q₀ + ∑ k, v k • Qdir k` on bounded-degree monomials of half-degree at
   most `d` in `n` variables, with bounded-degree SOS membership
   `poly_mem_isBoundedDegreeSOS_of_posSemidef` and `isSumSq_poly_of_posSemidef` when
   `(G.matrix v).PosSemidef`.
2. **Cost function and unified SOS program**: `sosProgramCost` encodes the trace surrogate plus
   center-point regularization, and `UnifiedSOSProgram n m t d k` bundles the polynomial control
   system, equilibrium `xStar`, regularization `l`, allowable-set polynomials `w`, margin
   `ε₁ > 0`, Gram-matrix parameterizations `Q_B`, and center data `(xCenter, bCenter)`.
3. **Soundness of feasible solutions**: every `prog.Feasible v V s₁ s₄ pTop p` induces a
   `IsCompatibleSOSCertificate`, strict denominator positivity `prog.ε₁ ≤ polyEval s₁ x`,
   pointwise nonnegativity of `V` and `s₄`, and individual CBF/CLF SOS certificates.
4. **Non-vacuity and negative witnesses**: `exists_feasible_unifiedSOSProgram` constructs an
   explicit feasible 2-state, 1-input unified SOS program around `x* = 0`, while
   `not_isPosDefWrt_const` and `not_feasible_unifiedSOSProgram_zero_s₁` verify negative cases.

## Main declarations

- `Papers.arxiv_2305_01222.LinearParamGramMatrix`,
  `Papers.arxiv_2305_01222.LinearParamGramMatrix.matrix`,
  `Papers.arxiv_2305_01222.LinearParamGramMatrix.poly`,
  `Papers.arxiv_2305_01222.LinearParamGramMatrix.poly_mem_isBoundedDegreeSOS_of_posSemidef`.
- `Papers.arxiv_2305_01222.sosProgramCost`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram.Feasible`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram.Feasible.isCompatibleSOSCertificate`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram.Feasible.le_polyEval_s₁`.
- `Papers.arxiv_2305_01222.exists_feasible_unifiedSOSProgram`,
  `Papers.arxiv_2305_01222.not_isPosDefWrt_const`,
  `Papers.arxiv_2305_01222.not_feasible_unifiedSOSProgram_zero_s₁`.

## Source correspondence

Corresponds to `ifacconf.tex`:
- Section 2.2 (SOS Programming, Eq. (3)): `LinearParamGramMatrix`,
  `LinearParamGramMatrix.matrix`, `LinearParamGramMatrix.poly`,
  `LinearParamGramMatrix.poly_mem_isBoundedDegreeSOS_of_posSemidef`.
- Section 5.1 (Cost function, Eqs. (28)–(30)): `sosProgramCost`, `sosProgramCost_nonneg`.
- Section 5.2 (SOS Program): `UnifiedSOSProgram`, `UnifiedSOSProgram.barrierPoly`,
  `UnifiedSOSProgram.cost`, `UnifiedSOSProgram.Feasible`, and `UnifiedSOSProgram.Feasible.*`.
-/

public section

namespace Papers.arxiv_2305_01222

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

/-! ### Linear Gram-matrix parameterization and unified SOS program -/

section SOSProgram

/-- Linearly parameterized symmetric Gram-matrix family
`Q(v) = Q₀ + ∑ k, v k • Qdir k` on bounded-degree monomials of half-degree at most `d` in `n`
variables. -/
@[ext] structure LinearParamGramMatrix (n d l : ℕ) where
  /-- Constant Gram matrix `Q₀`. -/
  Q₀ : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ
  /-- Directional Gram matrices `Q_{1,k}` indexed by decision parameters `k : Fin l`. -/
  Qdir : Fin l → Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ

namespace LinearParamGramMatrix

/-- Evaluated Gram matrix `Q(v) = Q₀ + ∑ k, v k • Qdir k` at decision parameter vector
`v : Fin l → ℝ`. -/
@[expose] def matrix {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ :=
  G.Q₀ + ∑ k, v k • G.Qdir k

/-- Explicit definitional formula for `LinearParamGramMatrix.matrix`. -/
theorem matrix_def {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    G.matrix v = G.Q₀ + ∑ k, v k • G.Qdir k := rfl

/-- Entry evaluation of `LinearParamGramMatrix.matrix`. -/
@[simp, grind =] theorem matrix_apply {n d l : ℕ} (G : LinearParamGramMatrix n d l)
    (v : Fin l → ℝ) (α β : BoundedDegreeIndex (Fin n) d) :
    G.matrix v α β = G.Q₀ α β + ∑ k, v k * G.Qdir k α β := by
  simp [matrix, Matrix.sum_apply]

/-- Parameterized polynomial `Z(x)ᵀ Q(v) Z(x)` associated to `G` and parameter vector `v`. -/
@[expose] noncomputable def poly {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  gramPoly (G.matrix v)

/-- Explicit definitional formula for `LinearParamGramMatrix.poly`. -/
theorem poly_def {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    G.poly v = gramPoly (G.matrix v) := rfl

/-- Evaluation formula for `LinearParamGramMatrix.poly`. -/
@[grind =] theorem poly_apply {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    G.poly v = gramPoly (G.matrix v) := rfl

/-- Affine expansion of `G.poly v` in terms of the basis Gram polynomials. -/
theorem poly_eq_add_sum {n d l : ℕ} (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) :
    G.poly v = gramPoly G.Q₀ + ∑ k, v k • gramPoly (G.Qdir k) := by
  rw [poly_def, matrix_def, gramPoly_add, gramPoly_sum]
  refine congrArg (gramPoly G.Q₀ + ·)
    (Finset.sum_congr rfl fun k _ ↦ gramPoly_smul (v k) (G.Qdir k))

/-- If `G.matrix v` is positive semidefinite, then `G.poly v` is a bounded-degree SOS polynomial
of half-degree at most `d`. -/
theorem poly_mem_isBoundedDegreeSOS_of_posSemidef {n d l : ℕ}
    (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) (hPos : (G.matrix v).PosSemidef) :
    IsBoundedDegreeSOS d (G.poly v) :=
  isBoundedDegreeSOS_gramPoly_of_posSemidef hPos

/-- If `G.matrix v` is positive semidefinite, then `G.poly v` is a sum of squares. -/
theorem isSumSq_poly_of_posSemidef {n d l : ℕ}
    (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) (hPos : (G.matrix v).PosSemidef) :
    IsSumSq (G.poly v) :=
  (G.poly_mem_isBoundedDegreeSOS_of_posSemidef v hPos).isSumSq

/-- If `G.matrix v` is positive semidefinite, then `G.poly v` evaluates nonnegatively everywhere. -/
theorem polyEval_poly_nonneg_of_posSemidef {n d l : ℕ}
    (G : LinearParamGramMatrix n d l) (v : Fin l → ℝ) (hPos : (G.matrix v).PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyEval (G.poly v) x :=
  (G.poly_mem_isBoundedDegreeSOS_of_posSemidef v hPos).eval_nonneg x

end LinearParamGramMatrix

/-- Objective function `c(v) = ∑ i, tr(Q_{B,i}(v)) + ∑ i, (B_i(x_{c,i}, v) - B_{c,i})²` of the
unified SOS program, combining the trace surrogate for safe-set volume with center-point
regularization. -/
@[expose] noncomputable def sosProgramCost {n d l t : ℕ}
    (Q_B : Fin t → LinearParamGramMatrix n d l)
    (xCenter : Fin t → EuclideanSpace ℝ (Fin n))
    (bCenter : Fin t → ℝ)
    (v : Fin l → ℝ) : ℝ :=
  (∑ i, Matrix.trace ((Q_B i).matrix v)) +
    ∑ i, (polyEval ((Q_B i).poly v) (xCenter i) - bCenter i) ^ 2

/-- Explicit definitional formula for `sosProgramCost`. -/
theorem sosProgramCost_def {n d l t : ℕ}
    (Q_B : Fin t → LinearParamGramMatrix n d l)
    (xCenter : Fin t → EuclideanSpace ℝ (Fin n))
    (bCenter : Fin t → ℝ)
    (v : Fin l → ℝ) :
    sosProgramCost Q_B xCenter bCenter v =
      (∑ i, Matrix.trace ((Q_B i).matrix v)) +
        ∑ i, (polyEval ((Q_B i).poly v) (xCenter i) - bCenter i) ^ 2 := rfl

/-- Evaluation formula for `sosProgramCost`. -/
@[grind =] theorem sosProgramCost_apply {n d l t : ℕ}
    (Q_B : Fin t → LinearParamGramMatrix n d l)
    (xCenter : Fin t → EuclideanSpace ℝ (Fin n))
    (bCenter : Fin t → ℝ)
    (v : Fin l → ℝ) :
    sosProgramCost Q_B xCenter bCenter v =
      (∑ i, Matrix.trace ((Q_B i).matrix v)) +
        ∑ i, (polyEval ((Q_B i).poly v) (xCenter i) - bCenter i) ^ 2 := rfl

/-- When every Gram matrix `(Q_B i).matrix v` is positive semidefinite, `sosProgramCost` is
nonnegative. -/
theorem sosProgramCost_nonneg {n d l t : ℕ}
    (Q_B : Fin t → LinearParamGramMatrix n d l)
    (xCenter : Fin t → EuclideanSpace ℝ (Fin n))
    (bCenter : Fin t → ℝ)
    (v : Fin l → ℝ)
    (hPos : ∀ i, ((Q_B i).matrix v).PosSemidef) :
    0 ≤ sosProgramCost Q_B xCenter bCenter v := by
  rw [sosProgramCost_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ (hPos i).trace_nonneg)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Unified bilinear SOS optimization program synthesizing a compatible CLF `V`, `t` CBFs
`B_i(x, v) = (Q_{B,i}).poly v`, and a rational feedback law `p(x) / s₁(x)`. -/
@[ext] structure UnifiedSOSProgram (n m t d k : ℕ) where
  /-- Underlying polynomial control system. -/
  sys : PolyControlSystem n m
  /-- Target equilibrium state `x*`. -/
  xStar : EuclideanSpace ℝ (Fin n)
  /-- Positive-definite regularization polynomial `l(x)` vanishing at `x*`. -/
  l : MvPolynomial (Fin n) ℝ
  /-- Allowable-set defining polynomials `w_i(x)` (`i : Fin t`). -/
  w : Fin t → MvPolynomial (Fin n) ℝ
  /-- Strict positivity margin `ε₁ > 0` for the rational-controller denominator `s₁(x)`. -/
  ε₁ : ℝ
  /-- Positivity of `ε₁`. -/
  hε₁ : 0 < ε₁
  /-- Linearly parameterized Gram-matrix families encoding the barrier functions `B_i(x, v)`. -/
  Q_B : Fin t → LinearParamGramMatrix n d k
  /-- Predefined barrier center points `x_{c,i}`. -/
  xCenter : Fin t → EuclideanSpace ℝ (Fin n)
  /-- Predefined barrier center values `B_{c,i}`. -/
  bCenter : Fin t → ℝ

namespace UnifiedSOSProgram

/-- Barrier polynomial `B_i(x, v)` determined by parameter vector `v : Fin k → ℝ`. -/
@[expose] noncomputable def barrierPoly {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (i : Fin t) : MvPolynomial (Fin n) ℝ :=
  (prog.Q_B i).poly v

/-- Explicit definitional formula for `UnifiedSOSProgram.barrierPoly`. -/
theorem barrierPoly_def {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (i : Fin t) :
    prog.barrierPoly v i = (prog.Q_B i).poly v := rfl

/-- Evaluation formula for `UnifiedSOSProgram.barrierPoly`. -/
@[grind =] theorem barrierPoly_apply {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (i : Fin t) :
    prog.barrierPoly v i = (prog.Q_B i).poly v := rfl

/-- Objective value of `prog` at barrier parameter vector `v : Fin k → ℝ`. -/
@[expose] noncomputable def cost {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) : ℝ :=
  sosProgramCost prog.Q_B prog.xCenter prog.bCenter v

/-- Explicit definitional formula for `UnifiedSOSProgram.cost`. -/
theorem cost_def {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k) (v : Fin k → ℝ) :
    prog.cost v = sosProgramCost prog.Q_B prog.xCenter prog.bCenter v := rfl

/-- Evaluation formula for `UnifiedSOSProgram.cost`. -/
@[grind =] theorem cost_apply {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) :
    prog.cost v = sosProgramCost prog.Q_B prog.xCenter prog.bCenter v := rfl

/-- Feasibility predicate for `UnifiedSOSProgram`: `(v, V, s₁, s₄, pTop, p)` satisfies all SOS
dissipation, safe-set inclusion, denominator positivity, and equilibrium constraints. -/
@[expose] def Feasible {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (V s₁ : MvPolynomial (Fin n) ℝ)
    (s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  IsSumSq (-∑ i, MvPolynomial.pderiv i V *
    (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2) ∧
  (∀ i : Fin t,
    IsSumSq (-∑ r, MvPolynomial.pderiv r (prog.barrierPoly v i) *
      (s₁ * prog.sys.f r + ∑ j, prog.sys.G r j * p j) -
      pTop i * prog.barrierPoly v i)) ∧
  (∀ i : Fin t, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i)) ∧
  IsSumSq (s₁ - MvPolynomial.C prog.ε₁) ∧
  (∀ i : Fin t, IsSumSq (s₄ i)) ∧
  IsSumSq V ∧
  polyEval V prog.xStar = 0

/-- Explicit definitional formula for `UnifiedSOSProgram.Feasible`. -/
theorem feasible_def {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (V s₁ : MvPolynomial (Fin n) ℝ)
    (s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) :
    prog.Feasible v V s₁ s₄ pTop p =
      (IsSumSq (-∑ i, MvPolynomial.pderiv i V *
        (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2) ∧
      (∀ i : Fin t,
        IsSumSq (-∑ r, MvPolynomial.pderiv r (prog.barrierPoly v i) *
          (s₁ * prog.sys.f r + ∑ j, prog.sys.G r j * p j) -
          pTop i * prog.barrierPoly v i)) ∧
      (∀ i : Fin t, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i)) ∧
      IsSumSq (s₁ - MvPolynomial.C prog.ε₁) ∧
      (∀ i : Fin t, IsSumSq (s₄ i)) ∧
      IsSumSq V ∧
      polyEval V prog.xStar = 0) := rfl

/-- Characterization of `UnifiedSOSProgram.Feasible`. -/
@[grind =] theorem feasible_iff {n m t d k : ℕ} (prog : UnifiedSOSProgram n m t d k)
    (v : Fin k → ℝ) (V s₁ : MvPolynomial (Fin n) ℝ)
    (s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) :
    prog.Feasible v V s₁ s₄ pTop p ↔
      IsSumSq (-∑ i, MvPolynomial.pderiv i V *
        (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2) ∧
      (∀ i : Fin t,
        IsSumSq (-∑ r, MvPolynomial.pderiv r (prog.barrierPoly v i) *
          (s₁ * prog.sys.f r + ∑ j, prog.sys.G r j * p j) -
          pTop i * prog.barrierPoly v i)) ∧
      (∀ i : Fin t, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i)) ∧
      IsSumSq (s₁ - MvPolynomial.C prog.ε₁) ∧
      (∀ i : Fin t, IsSumSq (s₄ i)) ∧
      IsSumSq V ∧
      polyEval V prog.xStar = 0 := Iff.rfl

/-- Every feasible solution of `UnifiedSOSProgram` yields a `IsCompatibleSOSCertificate`. -/
theorem Feasible.isCompatibleSOSCertificate {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) :
    IsCompatibleSOSCertificate prog.sys V prog.l s₁ (prog.barrierPoly v) p pTop s₄ prog.w
      prog.ε₁ :=
  ⟨prog.hε₁, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Every feasible solution of `UnifiedSOSProgram` satisfies `prog.ε₁ ≤ polyEval s₁ x`
everywhere. -/
theorem Feasible.le_polyEval_s₁ {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (x : EuclideanSpace ℝ (Fin n)) :
    prog.ε₁ ≤ polyEval s₁ x :=
  h.isCompatibleSOSCertificate.le_polyEval_s₁ x

/-- Every feasible solution of `UnifiedSOSProgram` renders `0 < polyEval s₁ x` everywhere. -/
theorem Feasible.pos_polyEval_s₁ {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (x : EuclideanSpace ℝ (Fin n)) :
    0 < polyEval s₁ x :=
  h.isCompatibleSOSCertificate.pos_polyEval_s₁ x

/-- Every feasible solution of `UnifiedSOSProgram` has globally nonnegative `V`. -/
theorem Feasible.polyEval_V_nonneg {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyEval V x :=
  polyEval_nonneg_of_isSumSq h.2.2.2.2.2.1 x

/-- Every feasible solution of `UnifiedSOSProgram` has globally nonnegative multipliers `s₄ i`. -/
theorem Feasible.polyEval_s₄_nonneg {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (i : Fin t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyEval (s₄ i) x :=
  polyEval_nonneg_of_isSumSq (h.2.2.2.2.1 i) x

/-- Every feasible solution of `UnifiedSOSProgram` satisfies
`polyEval (s₄ i) x * polyEval (prog.w i) x ≤ polyEval (prog.barrierPoly v i) x` everywhere. -/
theorem Feasible.barrier_sub_allowable_nonneg {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (i : Fin t) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (s₄ i) x * polyEval (prog.w i) x ≤ polyEval (prog.barrierPoly v i) x := by
  have hev := polyEval_nonneg_of_isSumSq (h.2.2.1 i) x
  simp only [polyEval_apply, map_sub, map_mul] at hev ⊢
  linarith

/-- Every feasible solution of `UnifiedSOSProgram` satisfies the pointwise CLF SOS inequality. -/
theorem Feasible.clf_sos_eval_nonneg {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (x : EuclideanSpace ℝ (Fin n)) :
    (polyEval prog.l x) ^ 2 ≤
      -(∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
        (polyEval s₁ x * polyEval (prog.sys.f i) x +
          ∑ j, polyEval (prog.sys.G i j) x * polyEval (p j) x)) := by
  have hev := polyEval_nonneg_of_isSumSq h.1 x
  simp only [polyEval_apply, map_sub, map_neg, map_sum, map_add, map_mul, map_pow] at hev ⊢
  linarith

/-- Every feasible solution of `UnifiedSOSProgram` satisfies each pointwise CBF SOS inequality. -/
theorem Feasible.cbf_sos_eval_nonneg {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (i : Fin t) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval (pTop i) x * polyEval (prog.barrierPoly v i) x ≤
      -(∑ r, MvPolynomial.eval x (MvPolynomial.pderiv r (prog.barrierPoly v i)) *
        (polyEval s₁ x * polyEval (prog.sys.f r) x +
          ∑ j, polyEval (prog.sys.G r j) x * polyEval (p j) x)) := by
  have hev := polyEval_nonneg_of_isSumSq (h.2.1 i) x
  simp only [polyEval_apply, map_sub, map_neg, map_sum, map_add, map_mul] at hev ⊢
  linarith

/-- Every feasible solution of `UnifiedSOSProgram` yields a `IsCBFSOSCertificate` for each
barrier index `i : Fin t`. -/
theorem Feasible.isCBFSOSCertificate {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p) (i : Fin t) :
    IsCBFSOSCertificate prog.sys (prog.barrierPoly v i) s₁ p (pTop i) prog.ε₁ :=
  h.isCompatibleSOSCertificate.isCBFSOSCertificate i

/-- Every feasible solution of `UnifiedSOSProgram` whose Lyapunov candidate `V` and
regularization `l` vanish strictly at `prog.xStar` yields a `IsCLFSOSCertificate`. -/
theorem Feasible.isCLFSOSCertificate {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p)
    (hV : ∀ x, x ≠ prog.xStar → 0 < polyEval V x)
    (hl0 : polyEval prog.l prog.xStar = 0)
    (hl_ne : ∀ x, x ≠ prog.xStar → polyEval prog.l x ≠ 0) :
    IsCLFSOSCertificate prog.sys V prog.l s₁ p prog.ε₁ :=
  h.isCompatibleSOSCertificate.isCLFSOSCertificate prog.xStar ⟨h.2.2.2.2.2.2, hV⟩ hl0 hl_ne

end UnifiedSOSProgram

end SOSProgram

/-! ### Intended-domain non-vacuity and negative benchmark witnesses -/

section Witnesses

private def idx2Zero : BoundedDegreeIndex (Fin 2) 1 := ⟨0, by simp⟩

private noncomputable def idx2X0 : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩

private noncomputable def idx2X1 : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 1 1, by simp⟩

private lemma boundedDegreeIndex_fin2_one_eq (α : BoundedDegreeIndex (Fin 2) 1) :
    α = idx2Zero ∨ α = idx2X0 ∨ α = idx2X1 := by
  have hdeg : α.1 0 + α.1 1 ≤ 1 := by
    have h : α.1.degree ≤ 1 := α.2
    simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, smul_eq_mul, mul_one] at h
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  have h01 : α.1 0 ≤ 1 := by omega
  have h11 : α.1 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h11 with h1 | h1
  · left; ext i; fin_cases i <;> simp [idx2Zero, h0, h1]
  · right; right; ext i; fin_cases i <;> simp [idx2X1, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [idx2X0, h0, h1]
  · omega

private lemma univ_boundedDegreeIndex_fin2_one :
    (Finset.univ : Finset (BoundedDegreeIndex (Fin 2) 1)) =
      {idx2Zero, idx2X0, idx2X1} := by
  ext α
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact boundedDegreeIndex_fin2_one_eq α

private lemma idx2_ne : idx2Zero ≠ idx2X0 ∧ idx2Zero ≠ idx2X1 ∧ idx2X0 ≠ idx2X1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 0; simp [idx2Zero, idx2X0] at this
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 1; simp [idx2Zero, idx2X1] at this
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 0; simp [idx2X0, idx2X1] at this

private noncomputable def idx2Q₀ :
    Matrix (BoundedDegreeIndex (Fin 2) 1) (BoundedDegreeIndex (Fin 2) 1) ℝ :=
  Matrix.of fun α β ↦
    if α = β then (if α = idx2Zero then -1 else 1) else 0

private lemma gramPoly_idx2Q₀ :
    gramPoly idx2Q₀ = (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 - 1 := by
  classical
  rw [gramPoly_def]
  have hdiag : ∀ α : BoundedDegreeIndex (Fin 2) 1,
      (∑ β : BoundedDegreeIndex (Fin 2) 1,
        C (idx2Q₀ α β) * monomial (α.1 + β.1) 1) =
      C (idx2Q₀ α α) * monomial (α.1 + α.1) 1 := fun α ↦ by
    refine Finset.sum_eq_single α (fun β _ hβα ↦ ?_) (fun h ↦ absurd (Finset.mem_univ α) h)
    simp [idx2Q₀, hβα.symm]
  simp_rw [hdiag, univ_boundedDegreeIndex_fin2_one]
  obtain ⟨h01, h02, h12⟩ := idx2_ne
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hq0 : idx2Q₀ idx2Zero idx2Zero = -1 := by simp [idx2Q₀]
  have hq1 : idx2Q₀ idx2X0 idx2X0 = 1 := by simp [idx2Q₀, h01.symm]
  have hq2 : idx2Q₀ idx2X1 idx2X1 = 1 := by simp [idx2Q₀, h02.symm]
  rw [hq0, hq1, hq2]
  have hm0 : monomial (idx2Zero.1 + idx2Zero.1) (1 : ℝ) = 1 := by
    simp [idx2Zero, monomial_zero']
  have hm1 : monomial (idx2X0.1 + idx2X0.1) (1 : ℝ) = X 0 ^ 2 := by
    simp [idx2X0, ← Finsupp.single_add, ← X_pow_eq_monomial]
  have hm2 : monomial (idx2X1.1 + idx2X1.1) (1 : ℝ) = X 1 ^ 2 := by
    simp [idx2X1, ← Finsupp.single_add, ← X_pow_eq_monomial]
  rw [hm0, hm1, hm2]
  simp only [map_neg, map_one]
  ring

private lemma isSumSq_C_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) :=
  (show (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]) ▸ (IsSquare.sq _).isSumSq

/-- Positive non-vacuity witness on `n = 2, m = 1, t = 1`: there exists a concrete unified SOS
program `prog : UnifiedSOSProgram 2 1 1 1 1` and a feasible tuple `(v, V, s₁, s₄, pTop, p)`
inducing both a `IsCLFSOSCertificate` and a `IsCBFSOSCertificate` around `x* = 0`. -/
theorem exists_feasible_unifiedSOSProgram :
    ∃ (prog : UnifiedSOSProgram 2 1 1 1 1)
      (v : Fin 1 → ℝ) (V s₁ : MvPolynomial (Fin 2) ℝ)
      (s₄ pTop : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (p : Fin 1 → MvPolynomial (Fin 2) ℝ),
      prog.Feasible v V s₁ s₄ pTop p ∧
      IsCLFSOSCertificate prog.sys V prog.l s₁ p prog.ε₁ ∧
      IsCBFSOSCertificate prog.sys (prog.barrierPoly v 0) s₁ p (pTop 0) prog.ε₁ := by
  classical
  let sys : PolyControlSystem 2 1 :=
    { f := fun i ↦ match i with
        | ⟨0, _⟩ => -X 0 + X 1
        | ⟨1, _⟩ => -X 0
      G := Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 1 }
  let QB : LinearParamGramMatrix 2 1 1 := { Q₀ := idx2Q₀, Qdir := 0 }
  let l : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  let w : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 4
  let prog : UnifiedSOSProgram 2 1 1 1 1 :=
    { sys := sys
      xStar := 0
      l := l
      w := w
      ε₁ := 1 / 2
      hε₁ := by norm_num
      Q_B := fun _ ↦ QB
      xCenter := fun _ ↦ 0
      bCenter := fun _ ↦ -1 }
  let v : Fin 1 → ℝ := 0
  let V : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  let s₁ : MvPolynomial (Fin 2) ℝ := 1
  let s₄ : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1
  let pTop : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 2
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ -X 1
  have hB_eq : prog.barrierPoly v 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := by
    rw [UnifiedSOSProgram.barrierPoly_apply, LinearParamGramMatrix.poly_eq_add_sum]
    dsimp [prog, QB, v]
    simp [gramPoly_idx2Q₀]
  have hV_sos : IsSumSq V := (IsSquare.sq (X 0 ^ 2 + X 1 ^ 2)).isSumSq
  have hs₁_sos : IsSumSq (s₁ - MvPolynomial.C prog.ε₁) := by
    have hrew : s₁ - MvPolynomial.C prog.ε₁ = MvPolynomial.C (1 / 2 : ℝ) := by
      dsimp [s₁, prog]
      rw [← map_one MvPolynomial.C, ← map_sub]
      norm_num
    rw [hrew]
    exact isSumSq_C_nonneg (by norm_num)
  have hclf_sos : IsSumSq (-∑ i, MvPolynomial.pderiv i V *
      (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2) := by
    have hp0 : MvPolynomial.pderiv 0 V = 4 * X 0 * (X 0 ^ 2 + X 1 ^ 2) := by
      dsimp [V]
      rw [MvPolynomial.pderiv_pow]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, add_zero]
      ring
    have hp1 : MvPolynomial.pderiv 1 V = 4 * X 1 * (X 0 ^ 2 + X 1 ^ 2) := by
      dsimp [V]
      rw [MvPolynomial.pderiv_pow]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, zero_add]
      ring
    have hrew : -∑ i, MvPolynomial.pderiv i V *
        (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2 =
        MvPolynomial.C 3 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      dsimp [prog, sys, s₁, p, l]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [map_ofNat C 3]
      ring
    rw [hrew]
    exact (isSumSq_C_nonneg (by norm_num)).mul (IsSquare.sq (X 0 ^ 2 + X 1 ^ 2)).isSumSq
  have hcbf_sos : ∀ i : Fin 1,
      IsSumSq (-∑ r, MvPolynomial.pderiv r (prog.barrierPoly v i) *
        (s₁ * prog.sys.f r + ∑ j, prog.sys.G r j * p j) -
        pTop i * prog.barrierPoly v i) := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hB_eq]
    have hp0 : MvPolynomial.pderiv 0 (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
        2 * X 0 := by simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hp1 : MvPolynomial.pderiv 1 (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
        2 * X 1 := by simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hrew : -∑ r, MvPolynomial.pderiv r (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) *
        (s₁ * prog.sys.f r + ∑ j, prog.sys.G r j * p j) -
        pTop 0 * (X 0 ^ 2 + X 1 ^ 2 - 1) = MvPolynomial.C 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      dsimp [prog, sys, s₁, p, pTop]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [map_ofNat C 2]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg (by norm_num)
  have hw_sos : ∀ i : Fin 1, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i) := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hB_eq]
    have hrew : (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) - s₄ 0 * prog.w 0 =
        MvPolynomial.C 3 := by
      dsimp [prog, s₄, w]
      rw [map_ofNat C 3]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg (by norm_num)
  have hs₄_sos : ∀ i : Fin 1, IsSumSq (s₄ i) := fun _ ↦ IsSumSq.one
  have hV0 : polyEval V prog.xStar = 0 := by simp [polyEval_apply, V, prog]
  have hFeas : prog.Feasible v V s₁ s₄ pTop p :=
    ⟨hclf_sos, hcbf_sos, hw_sos, hs₁_sos, hs₄_sos, hV_sos, hV0⟩
  have hne_coord : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ prog.xStar → x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    intro x hx
    by_contra h0
    push Not at h0
    apply hx
    ext i
    fin_cases i <;> simp [prog, h0.1, h0.2]
  have hV_pos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ prog.xStar → 0 < polyEval V x := by
    intro x hx
    simp only [V, polyEval_apply, map_pow, map_add, eval_X]
    rcases hne_coord x hx with h0 | h1 <;> exact pow_two_pos_of_ne_zero (by positivity)
  have hl0 : polyEval prog.l prog.xStar = 0 := by simp [polyEval_apply, prog, l]
  have hl_ne : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ prog.xStar → polyEval prog.l x ≠ 0 := by
    intro x hx
    simp only [prog, l, polyEval_apply, map_add, map_pow, eval_X]
    rcases hne_coord x hx with h0 | h1 <;> positivity
  exact ⟨prog, v, V, s₁, s₄, pTop, p, hFeas,
    hFeas.isCLFSOSCertificate hV_pos hl0 hl_ne,
    hFeas.isCBFSOSCertificate 0⟩

/-- Negative benchmark check: no constant function on a positive-dimensional Euclidean space
can be positive definite with respect to a point `xStar`. -/
theorem not_isPosDefWrt_const {n : ℕ} [NeZero n] (c : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ¬ IsPosDefWrt (fun _ ↦ c) xStar := by
  rintro ⟨rfl, hpos⟩
  let x : EuclideanSpace ℝ (Fin n) := xStar + (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single 0 1)
  have hne : x ≠ xStar := by
    intro heq
    have h0 : x 0 = xStar 0 := congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y 0) heq
    simp [x] at h0
  exact lt_irrefl 0 (hpos x hne)

/-- Negative benchmark check: `s₁ = 0` can never be feasible in `UnifiedSOSProgram` because
`prog.ε₁ > 0`. -/
theorem not_feasible_unifiedSOSProgram_zero_s₁ {n m t d k : ℕ}
    (prog : UnifiedSOSProgram n m t d k) (v : Fin k → ℝ) (V : MvPolynomial (Fin n) ℝ)
    (s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ) :
    ¬ prog.Feasible v V 0 s₄ pTop p := by
  intro hFeas
  have hle := hFeas.le_polyEval_s₁ 0
  simp only [polyEval_apply, map_zero] at hle
  linarith [prog.hε₁]

end Witnesses

end Papers.arxiv_2305_01222
