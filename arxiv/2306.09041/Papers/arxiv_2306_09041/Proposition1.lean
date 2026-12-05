module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2306_09041.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Appendix 1.1 (Proposition 1): Constraint-Induced Zero Eigenvalue and Dimensional Reduction

This module formalizes Proposition 1 (, Appendix 1.1) of C. Kariyapperuma and
K. De Silva, *Bilingualism beyond a transitional state and its societal stability*
(`arXiv:2306.09041v1`):

For any smooth three-dimensional system $\dot m_1 = f(m_1, m_2, b)$, $\dot m_2 = g(m_1, m_2, b)$,
$\dot b = h(m_1, m_2, b)$ satisfying the linear conservation law $f + g + h = 0$ (corresponding
to the constraint $m_1 + m_2 + b = 1$), let $J_1 \in M_3(\mathbb{R})$ be the $3 \times 3$
Jacobian matrix of $(f, g, h)$ and let $J_2 \in M_2(\mathbb{R})$ be the $2 \times 2$ Jacobian
matrix of the reduced planar system
$(m_1, m_2) \mapsto (f(m_1, m_2, 1 - m_1 - m_2), g(m_1, m_2, 1 - m_1 - m_2))$.

1. **Conserved 3D Jacobian structure**
   (`Papers.arxiv_2306_09041.hasFDerivAt_conserved_eq_jacobian3D`):
   proves that any Fréchet derivative of a conserved vector field $V$ with $V_0 + V_1 + V_2 = 0$
   is represented by `jacobian3D`.
2. **Chain rule for the reduced Jacobian**
   (`Papers.arxiv_2306_09041.hasFDerivAt_reducedSystem`):
   proves from Fréchet differentiability of `f` and `g` at `(m₁, m₂, 1 - m₁ - m₂)` that
   the $2 \times 2$ Jacobian matrix of the reduced planar map is
   $J_2$ with entries $f_{m_1} - f_b$, $f_{m_2} - f_b$,
   $g_{m_1} - g_b$, $g_{m_2} - g_b$.
3. **Characteristic polynomial factorization**
   (`Papers.arxiv_2306_09041.charpoly_jacobian3D_eq`):
   proves $\mathrm{charpoly}(J_1) = X \cdot \mathrm{charpoly}(J_2)$ over any nontrivial
   commutative ring `R`, showing that $0$ is always an eigenvalue of $J_1$ and that the
   remaining eigenvalues (with algebraic multiplicities) coincide identically with those of $J_2$
   (`Papers.arxiv_2306_09041.aeval_charpoly_jacobian3D_eq_zero_iff`,
   `Papers.arxiv_2306_09041.trace_jacobian3D_eq_trace_jacobian2D`).
4. **Discrepancy witness for displayed Eqs. (24) and (28)**
   (`Papers.arxiv_2306_09041.writtenCharpoly_ne_trueCharpoly`): witnesses that the final factor
   $(g_{m_1} - g_{m_2})$ printed in Eqs. `\eqref{approach1}` and `\eqref{approach2}` (in place
   of $(g_{m_1} - g_b)$) fails to match $\mathrm{charpoly}(J_1) = X \cdot \mathrm{charpoly}(J_2)$.

## Main declarations

- `Papers.arxiv_2306_09041.jacobian3D`, `Papers.arxiv_2306_09041.jacobian2D`,
  `Papers.arxiv_2306_09041.charpoly_jacobian3D_eq`,
  `Papers.arxiv_2306_09041.eval_charpoly_jacobian3D`,
  `Papers.arxiv_2306_09041.aeval_charpoly_jacobian3D_eq_zero_iff`,
  `Papers.arxiv_2306_09041.trace_jacobian3D_eq_trace_jacobian2D`.
- `Papers.arxiv_2306_09041.embedSimplex`,
  `Papers.arxiv_2306_09041.hasFDerivAt_conserved_eq_jacobian3D`,
  `Papers.arxiv_2306_09041.hasFDerivAt_reducedSystem`.
- `Papers.arxiv_2306_09041.writtenCharpoly_ne_trueCharpoly`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Appendix 1.1:
  - Proposition 1, Eqs. (20)–(29) (`\eqref{jac_f,g,h_1}`–`\eqref{rel_char}`):
    `Papers.arxiv_2306_09041.jacobian3D`, `Papers.arxiv_2306_09041.jacobian2D`,
    `Papers.arxiv_2306_09041.hasFDerivAt_conserved_eq_jacobian3D`,
    `Papers.arxiv_2306_09041.hasFDerivAt_reducedSystem`,
    `Papers.arxiv_2306_09041.charpoly_jacobian3D_eq`,
    `Papers.arxiv_2306_09041.aeval_charpoly_jacobian3D_eq_zero_iff`.

## Formalization notes

- In the proof of Proposition 1 (`LD_preprint.tex`, lines 520, 535, 554, 559, 564):
  (a) Eqs. (21) and (27) (`\eqref{char_eq}`, `\eqref{char_eq2}`) define
  $p_{J_k} = \det(J_k - \lambda I)$ while Eqs. (22), (24), and (28)
  (`\eqref{char_eq_subs}`, `\eqref{approach1}`, `\eqref{approach2}`) expand the monic polynomial
  $\det(\lambda I - J_k)$ (which differs by $-1$ for $3 \times 3$ matrices);
  (b) Eqs. (24) and (28) (`\eqref{approach1}`, `\eqref{approach2}`) print the last factor as
  $(f_{m_2} - f_b)(g_{m_1} - g_{m_2})$ instead of $(f_{m_2} - f_b)(g_{m_1} - g_b)$
  (disproved in `Papers.arxiv_2306_09041.writtenCharpoly_ne_trueCharpoly`);
  (c) line 554 prints $b = 1 - m_1 + m_2$ instead of $b = 1 - m_1 - m_2$.
  The proposition's conclusion `charpoly J₁ = X * charpoly J₂` holds exactly with the corrected
  monic characteristic polynomial and factor $(g_{m_1} - g_b)$.
-/

public section

namespace Papers.arxiv_2306_09041

open Matrix Polynomial

/-! ### 1. Exact Algebraic Factorization of the Constrained 3D Jacobian -/

section AlgebraicReduction

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ Jacobian matrix $J_1$ of a conserved 3D system $(f, g, h)$ with
$h = -f - g$, parameterized by the six partial derivatives
$f_{m_1}, f_{m_2}, f_b, g_{m_1}, g_{m_2}, g_b$. -/
@[expose] def jacobian3D (fm₁ fm₂ fb gm₁ gm₂ gb : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => fm₁
    | 0, 1 => fm₂
    | 0, 2 => fb
    | 1, 0 => gm₁
    | 1, 1 => gm₂
    | 1, 2 => gb
    | 2, 0 => -fm₁ - gm₁
    | 2, 1 => -fm₂ - gm₂
    | 2, 2 => -fb - gb

/-- The $2 \times 2$ Jacobian matrix $J_2$ of the reduced 2D system obtained by substituting
$b = 1 - m_1 - m_2$ into $(f, g)$, with rows `(fm₁ - fb, fm₂ - fb)` and
`(gm₁ - gb, gm₂ - gb)`. -/
@[expose] def jacobian2D (fm₁ fm₂ fb gm₁ gm₂ gb : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => fm₁ - fb
    | 0, 1 => fm₂ - fb
    | 1, 0 => gm₁ - gb
    | 1, 1 => gm₂ - gb

theorem jacobian3D_def (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => fm₁
        | 0, 1 => fm₂
        | 0, 2 => fb
        | 1, 0 => gm₁
        | 1, 1 => gm₂
        | 1, 2 => gb
        | 2, 0 => -fm₁ - gm₁
        | 2, 1 => -fm₂ - gm₂
        | 2, 2 => -fb - gb := rfl

theorem jacobian2D_def (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => fm₁ - fb
        | 0, 1 => fm₂ - fb
        | 1, 0 => gm₁ - gb
        | 1, 1 => gm₂ - gb := rfl

@[simp, grind =]
theorem jacobian3D_apply (fm₁ fm₂ fb gm₁ gm₂ gb : R) (i j : Fin 3) :
    jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb i j =
      ![![fm₁, fm₂, fb], ![gm₁, gm₂, gb], ![-fm₁ - gm₁, -fm₂ - gm₂, -fb - gb]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem jacobian2D_zero_zero (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb 0 0 = fm₁ - fb := rfl

@[simp, grind =]
theorem jacobian2D_zero_one (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb 0 1 = fm₂ - fb := rfl

@[simp, grind =]
theorem jacobian2D_one_zero (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb 1 0 = gm₁ - gb := rfl

@[simp, grind =]
theorem jacobian2D_one_one (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb 1 1 = gm₂ - gb := rfl

/-- The trace of the 3D conserved Jacobian equals the trace of the reduced 2D Jacobian. -/
theorem trace_jacobian3D_eq_trace_jacobian2D (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).trace = (jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb).trace := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_two,
    jacobian3D_apply, jacobian2D, Matrix.of_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The determinant of the 3D conserved Jacobian vanishes identically because its rows sum to 0. -/
theorem det_jacobian3D_eq_zero (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [jacobian3D_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The order-2 principal minor sum of the 3D conserved Jacobian equals the determinant of the
reduced 2D Jacobian. -/
theorem principalMinorSum_two_jacobian3D_eq_det_jacobian2D (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    Matrix.principalMinorSum (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb) 2 =
      (jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb).det := by
  rw [Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_two]
  simp only [jacobian3D_apply, jacobian2D, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Characteristic polynomial factorization: for any conserved 3D system with $h = -f - g$,
the monic characteristic polynomial of the $3 \times 3$ Jacobian $J_1$ factors as
$$\mathrm{charpoly}(J_1) = X \cdot \mathrm{charpoly}(J_2),$$
where $J_2$ is the $2 \times 2$ reduced Jacobian. -/
theorem charpoly_jacobian3D_eq [Nontrivial R] (fm₁ fm₂ fb gm₁ gm₂ gb : R) :
    (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly =
      X * (jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly := by
  rw [Matrix.charpoly_fin_three, Matrix.charpoly_fin_two,
    trace_jacobian3D_eq_trace_jacobian2D,
    principalMinorSum_two_jacobian3D_eq_det_jacobian2D,
    det_jacobian3D_eq_zero]
  simp only [map_zero, sub_zero]
  ring

/-- Explicit evaluation of $\mathrm{charpoly}(J_1)$ at any scalar $\mu \in R$. -/
theorem eval_charpoly_jacobian3D [Nontrivial R] (fm₁ fm₂ fb gm₁ gm₂ gb μ : R) :
    (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly.eval μ =
      μ * (μ ^ 2 - ((fm₁ - fb) + (gm₂ - gb)) * μ +
        ((fm₁ - fb) * (gm₂ - gb) - (fm₂ - fb) * (gm₁ - gb))) := by
  rw [charpoly_jacobian3D_eq, eval_mul, eval_X, Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two,
    jacobian2D, Matrix.of_apply]

/-- Eigenvalue correspondence over any integral domain `K`:
a scalar $\mu \in K$ (for instance $\mu \in \mathbb{C}$) is a root of $\mathrm{charpoly}(J_1)$
if and only if $\mu = 0$ or $\mu$ is a root of $\mathrm{charpoly}(J_2)$. Thus the nonzero
eigenvalues of $J_1$ coincide identically with the nonzero eigenvalues of $J_2$. -/
theorem aeval_charpoly_jacobian3D_eq_zero_iff [Nontrivial R] {K : Type*} [CommRing K]
    [IsDomain K] [Algebra R K] (fm₁ fm₂ fb gm₁ gm₂ gb : R) (μ : K) :
    aeval μ (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly = 0 ↔
      μ = 0 ∨ aeval μ (jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly = 0 := by
  rw [charpoly_jacobian3D_eq, map_mul, aeval_X, mul_eq_zero]

/-- Counterexample showing that replacing the factor $(f_{m_2} - f_b)(g_{m_1} - g_b)$ by
$(f_{m_2} - f_b)(g_{m_1} - g_{m_2})$ in the expanded characteristic polynomial disagrees with
$\mathrm{charpoly}(J_1)$ even when $f_{m_2} = g_{m_1} = 0$ (the decoupled cross-terms of the
language-competition Jacobian). -/
theorem writtenCharpoly_ne_trueCharpoly :
    let fm₁ : ℝ := 2; let fm₂ : ℝ := 0; let fb : ℝ := 5
    let gm₁ : ℝ := 0; let gm₂ : ℝ := 11; let gb : ℝ := 13
    let μ : ℝ := 1
    let printed := μ * (μ ^ 2 - (fm₁ - fb + gm₂ - gb) * μ +
      (fm₁ - fb) * (gm₂ - gb) - (fm₂ - fb) * (gm₁ - gm₂))
    printed ≠ (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).charpoly.eval μ := by
  dsimp only
  rw [eval_charpoly_jacobian3D]
  norm_num

end AlgebraicReduction

/-! ### 2. Analytic Chain Rule for the Simplex Elimination $b = 1 - m_1 - m_2$ -/

section AnalyticChainRule

/-- Affine embedding of the $(m_1, m_2)$-plane into the affine hyperplane $m_1 + m_2 + b = 1$
in `Fin 3 → ℝ`, sending `(m₁, m₂) ↦ (m₁, m₂, 1 - m₁ - m₂)`. -/
@[expose] def embedSimplex (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1, 1 - y 0 - y 1]

theorem embedSimplex_def (y : Fin 2 → ℝ) :
    embedSimplex y = ![y 0, y 1, 1 - y 0 - y 1] := rfl

@[simp, grind =]
theorem embedSimplex_zero (y : Fin 2 → ℝ) : embedSimplex y 0 = y 0 := rfl

@[simp, grind =]
theorem embedSimplex_one (y : Fin 2 → ℝ) : embedSimplex y 1 = y 1 := rfl

@[simp, grind =]
theorem embedSimplex_two (y : Fin 2 → ℝ) : embedSimplex y 2 = 1 - y 0 - y 1 := rfl

/-- The affine simplex embedding coordinates sum identically to `1`. -/
@[grind =]
theorem embedSimplex_sum (y : Fin 2 → ℝ) :
    embedSimplex y 0 + embedSimplex y 1 + embedSimplex y 2 = 1 := by
  simp only [embedSimplex_zero, embedSimplex_one, embedSimplex_two]
  ring

/-- Linear differential $D(\mathrm{embedSimplex}) : (\mathrm{Fin}\,2 \to \mathbb{R}) \to_L
(\mathrm{Fin}\,3 \to \mathbb{R})$ sending $(u_1, u_2) \mapsto (u_1, u_2, -u_1 - u_2)$. -/
@[expose] noncomputable def embedSimplexLinear : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![u 0, u 1, -u 0 - u 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · simp; ring_nf
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i
        · simp
        · simp
        · simp; ring_nf }

theorem embedSimplexLinear_def (u : Fin 2 → ℝ) :
    embedSimplexLinear u = ![u 0, u 1, -u 0 - u 1] := rfl

@[simp, grind =]
theorem embedSimplexLinear_zero (u : Fin 2 → ℝ) : embedSimplexLinear u 0 = u 0 := rfl

@[simp, grind =]
theorem embedSimplexLinear_one (u : Fin 2 → ℝ) : embedSimplexLinear u 1 = u 1 := rfl

@[simp, grind =]
theorem embedSimplexLinear_two (u : Fin 2 → ℝ) : embedSimplexLinear u 2 = -u 0 - u 1 := rfl

/-- Fréchet derivative of `embedSimplex` at every point `y : Fin 2 → ℝ`. -/
theorem hasFDerivAt_embedSimplex (y : Fin 2 → ℝ) :
    HasFDerivAt embedSimplex embedSimplexLinear y := by
  have heq : embedSimplex = fun z : Fin 2 → ℝ ↦ embedSimplexLinear z + ![0, 0, 1] := by
    ext z i
    fin_cases i
    · simp [embedSimplex, embedSimplexLinear]
    · simp [embedSimplex, embedSimplexLinear]
    · simp [embedSimplex, embedSimplexLinear, sub_eq_add_neg]; ring
  rw [heq]
  exact embedSimplexLinear.hasFDerivAt.add_const ![0, 0, 1]

/-- Any Fréchet derivative `D` at `x₀` of a conserved vector field `V : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
satisfying `V x 0 + V x 1 + V x 2 = 0` has matrix representation `jacobian3D` built from the
partial derivatives of its first two components. -/
theorem hasFDerivAt_conserved_eq_jacobian3D {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ}
    (hsum : ∀ x, V x 0 + V x 1 + V x 2 = 0) (hV : HasFDerivAt V D x₀) :
    D = LinearMap.toContinuousLinearMap
      (jacobian3D (D (Pi.single 0 1) 0) (D (Pi.single 1 1) 0) (D (Pi.single 2 1) 0)
        (D (Pi.single 0 1) 1) (D (Pi.single 1 1) 1) (D (Pi.single 2 1) 1)).mulVecLin := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp x₀ hV
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp x₀ hV
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp x₀ hV
  have hadd := (h0.add h1).add h2
  have hzero : HasFDerivAt (fun x ↦ V x 0 + V x 1 + V x 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x₀ := by
    convert hasFDerivAt_const (0 : ℝ) x₀ using 1
    exact funext hsum
  have hDsum : ∀ u : Fin 3 → ℝ, D u 0 + D u 1 + D u 2 = 0 := fun u ↦ by
    have h := DFunLike.congr_fun (hadd.unique hzero) u
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, zero_apply] using h
  ext u i
  have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
    ext k
    fin_cases k <;> simp
  have hDu0 : D u 0 =
      u 0 * D (Pi.single 0 1) 0 + u 1 * D (Pi.single 1 1) 0 + u 2 * D (Pi.single 2 1) 0 := by
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hDu1 : D u 1 =
      u 0 * D (Pi.single 0 1) 1 + u 1 * D (Pi.single 1 1) 1 + u 2 * D (Pi.single 2 1) 1 := by
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change D u 0 = _
    rw [hDu0]
    simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change D u 1 = _
    rw [hDu1]
    simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change D u 2 = _
    have hDu2 : D u 2 = -D u 0 - D u 1 := by linarith [hDsum u]
    rw [hDu2, hDu0, hDu1]
    simp [jacobian3D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Chain rule for simplex elimination: if a conserved 3D vector field
`V : (Fin 3 → ℝ) → (Fin 3 → ℝ)` has Fréchet derivative given by the matrix
`jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb` at `embedSimplex y`, then the reduced 2D vector field
`y ↦ ![V (embedSimplex y) 0, V (embedSimplex y) 1]` has Fréchet derivative given by the
reduced $2 \times 2$ Jacobian matrix `jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb` at `y`. -/
theorem hasFDerivAt_reducedSystem {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {fm₁ fm₂ fb gm₁ gm₂ gb : ℝ} {y : Fin 2 → ℝ}
    (hV : HasFDerivAt V
      (LinearMap.toContinuousLinearMap (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).mulVecLin)
      (embedSimplex y)) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ ![V (embedSimplex z) 0, V (embedSimplex z) 1])
      (LinearMap.toContinuousLinearMap (jacobian2D fm₁ fm₂ fb gm₁ gm₂ gb).mulVecLin) y := by
  have hcomp := hV.comp y (hasFDerivAt_embedSimplex y)
  have hpi : HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ fun j : Fin 2 ↦ V (embedSimplex z) j.castSucc)
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j.castSucc).comp
          ((LinearMap.toContinuousLinearMap (jacobian3D fm₁ fm₂ fb gm₁ gm₂ gb).mulVecLin).comp
            embedSimplexLinear)) y := by
    rw [hasFDerivAt_pi]
    intro j
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j.castSucc).hasFDerivAt.comp
      y hcomp
  have hfun : (fun z : Fin 2 → ℝ ↦ ![V (embedSimplex z) 0, V (embedSimplex z) 1]) =
      (fun z : Fin 2 → ℝ ↦ fun j : Fin 2 ↦ V (embedSimplex z) j.castSucc) := by
    ext z j; fin_cases j <;> rfl
  rw [hfun]
  convert hpi using 1
  ext u j
  fin_cases j
  · simp [jacobian3D_apply, jacobian2D, embedSimplexLinear, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · simp [jacobian3D_apply, jacobian2D, embedSimplexLinear, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring

end AnalyticChainRule

end Papers.arxiv_2306_09041
