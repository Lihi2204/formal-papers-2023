module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Design of the Impulsive Goodwin's Oscillator: A Case Study",
   arXiv:2305.11136 (v1), https://arxiv.org/abs/2305.11136, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.368. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Continuous Plant Dynamics, Divided Differences, and the Opitz Matrix Exponential

This module formalizes Section II-A (continuous linear dynamics of the Impulsive Goodwin's
Oscillator) and Section III-A (first and second divided differences, Lagrange mean value
theorems, and the 3-dimensional generalized Opitz functional-calculus and matrix-exponential
representation) of Medvedev, Proskurnikov, and Zhusubaliyev (`arXiv:2305.11136v1`).

## Main declarations

- `Papers.arxiv_2305_11136.plantMatrix`, `Papers.arxiv_2305_11136.inputVec`,
  `Papers.arxiv_2305_11136.outputRow`, `Papers.arxiv_2305_11136.outputCoord`:
  the continuous third-order IGO matrices $A, B, C$ and scalar output map $z = C x = x_3$ (eq. (1)).
- `Papers.arxiv_2305_11136.outputCoord_inputVec`,
  `Papers.arxiv_2305_11136.outputCoord_plantMatrix_inputVec`,
  `Papers.arxiv_2305_11136.outputCoord_plantMatrix_sq_inputVec`:
  relative-degree-3 identities $C B = 0$, $C A B = 0$, $C A^2 B = g_1 g_2 \neq 0$ (eq. (3)).
- `Papers.arxiv_2305_11136.plantMatrix_isMetzler`,
  `Papers.arxiv_2305_11136.plantMatrix_isHurwitzStable`:
  Metzler and Hurwitz stability properties of $A$.
- `Papers.arxiv_2305_11136.divDiff1`, `Papers.arxiv_2305_11136.divDiff2`:
  first and second divided differences $f[z_0, z_1]$ and $f[z_0, z_1, z_2]$, together with full
  permutation symmetry, dilation scaling $f_\xi[z_0, z_1] = \xi f[z_0 \xi, z_1 \xi]$ and
  $f_\xi[z_0, z_1, z_2] = \xi^2 f[z_0 \xi, z_1 \xi, z_2 \xi]$, the Lagrange-coefficient expansion
  $f[z_0, z_1, z_2] = \sum_{i=0}^2 \beta_i f(z_i)$, and Leibniz product rules.
- `Papers.arxiv_2305_11136.exists_deriv_eq_divDiff1`,
  `Papers.arxiv_2305_11136.exists_iteratedDeriv_two_eq_divDiff2`:
  Lagrange mean value theorems $f[z_0, z_1] = f'(\zeta)$ and
  $f[z_0, z_1, z_2] = \frac{1}{2} f''(\zeta)$, and strict positivity of divided differences of
  `Real.exp` (`divDiff1_exp_pos`, `divDiff2_exp_pos`).
- `Papers.arxiv_2305_11136.opitzMatrix`,
  `Papers.arxiv_2305_11136.exp_smul_plantMatrix_eq_opitzMatrix`,
  `Papers.arxiv_2305_11136.exp_smul_plantMatrix_apply`:
  the generalized 3D Opitz matrix representation $f(A)$, its algebra homomorphism properties, and
  the exact closed-form identity for $\exp(t A)$ (`NormedSpace.exp (t • A)`).
-/

@[expose] public section

namespace Papers.arxiv_2305_11136

open Matrix NormedSpace Filter Topology

/-! ### Section II-A: Continuous Linear Part of the Impulsive Goodwin's Oscillator -/

/-- The $3 \times 3$ state matrix $A$ of the continuous part of the Impulsive Goodwin's Oscillator
(eq. (1)):
$$A = \begin{bmatrix} -a_1 & 0 & 0 \\ g_1 & -a_2 & 0 \\ 0 & g_2 & -a_3 \end{bmatrix}.$$ -/
def plantMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-a₁, 0, 0; g₁, -a₂, 0; 0, g₂, -a₃]

theorem plantMatrix_def (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    plantMatrix a₁ a₂ a₃ g₁ g₂ = !![-a₁, 0, 0; g₁, -a₂, 0; 0, g₂, -a₃] :=
  rfl

/-- The impulse input column vector $B = [1, 0, 0]^\top \in \mathbb{R}^3$ (eq. (1)). -/
def inputVec : Fin 3 → ℝ :=
  ![1, 0, 0]

theorem inputVec_def : inputVec = ![1, 0, 0] :=
  rfl

/-- The $1 \times 3$ output row matrix $C = [0, 0, 1]$ (eq. (1)). -/
def outputRow : Matrix (Fin 1) (Fin 3) ℝ :=
  !![0, 0, 1]

theorem outputRow_def : outputRow = !![0, 0, 1] :=
  rfl

/-- The scalar output functional $z = C x = x_3$ for a state vector $x \in \mathbb{R}^3$
(eq. (1)). -/
def outputCoord (x : Fin 3 → ℝ) : ℝ :=
  x 2

theorem outputCoord_apply (x : Fin 3 → ℝ) : outputCoord x = x 2 :=
  rfl

/-- Compatibility between `outputRow` matrix-vector multiplication and `outputCoord`. -/
@[simp]
theorem outputRow_mulVec_zero (x : Fin 3 → ℝ) : (outputRow *ᵥ x) 0 = outputCoord x := by
  simp [outputRow, outputCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- First relative-degree-3 identity $C B = 0$ (eq. (3)). -/
@[simp]
theorem outputCoord_inputVec : outputCoord inputVec = 0 :=
  rfl

/-- Second relative-degree-3 identity $C A B = 0$ (eq. (3)). -/
@[simp]
theorem outputCoord_plantMatrix_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputCoord (plantMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ inputVec) = 0 := by
  simp [plantMatrix, inputVec, outputCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Third relative-degree-3 identity $C A^2 B = g_1 g_2$ (eq. (3)). -/
@[simp]
theorem outputCoord_plantMatrix_sq_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputCoord ((plantMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ inputVec) = g₁ * g₂ := by
  rw [sq, ← Matrix.mulVec_mulVec]
  simp [plantMatrix, inputVec, outputCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- For positive gains $g_1, g_2 > 0$, $C A^2 B = g_1 g_2 > 0$ (in particular $C A^2 B \neq 0$,
eq. (3)). -/
theorem outputCoord_plantMatrix_sq_inputVec_ne_zero {g₁ g₂ : ℝ}
    (a₁ a₂ a₃ : ℝ) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    outputCoord ((plantMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ inputVec) ≠ 0 := by
  rw [outputCoord_plantMatrix_sq_inputVec]
  exact (mul_pos hg₁ hg₂).ne'

/-- Trace of the IGO plant matrix: $\mathrm{tr} A = -(a_1 + a_2 + a_3)$. -/
@[simp]
theorem trace_plantMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (plantMatrix a₁ a₂ a₃ g₁ g₂).trace = -(a₁ + a₂ + a₃) := by
  rw [Matrix.trace_fin_three]
  simp [plantMatrix]
  ring

/-- Determinant of the IGO plant matrix: $\det A = -a_1 a_2 a_3$. -/
@[simp]
theorem det_plantMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (plantMatrix a₁ a₂ a₃ g₁ g₂).det = -(a₁ * a₂ * a₃) := by
  rw [Matrix.det_fin_three]
  simp [plantMatrix]

/-- Sum of $2 \times 2$ principal minors of the IGO plant matrix:
$M(A) = a_1 a_2 + a_1 a_3 + a_2 a_3$. -/
@[simp]
theorem principalMinorSum_two_plantMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (plantMatrix a₁ a₂ a₃ g₁ g₂).principalMinorSum 2 = a₁ * a₂ + a₁ * a₃ + a₂ * a₃ := by
  rw [Matrix.principalMinorSum_two_fin_three]
  simp [plantMatrix]

/-- The plant matrix $A$ is Metzler (`Matrix.IsMetzler`, off-diagonal entries nonnegative) whenever
$g_1 \ge 0$ and $g_2 \ge 0$ (Section II-B, line 170). -/
theorem plantMatrix_isMetzler {g₁ g₂ : ℝ} (a₁ a₂ a₃ : ℝ) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (plantMatrix a₁ a₂ a₃ g₁ g₂).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [plantMatrix]

/-- The plant matrix $A$ is Hurwitz stable (`Matrix.IsHurwitzStable`) whenever $a_1, a_2, a_3 > 0$
(Section II-A, line 149). -/
theorem plantMatrix_isHurwitzStable {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    (plantMatrix a₁ a₂ a₃ g₁ g₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff, trace_plantMatrix, principalMinorSum_two_plantMatrix,
    det_plantMatrix]
  refine ⟨by linarith, by positivity, by nlinarith [mul_pos ha₁ ha₂], ?_⟩
  have h : -(a₁ + a₂ + a₃) * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) - -(a₁ * a₂ * a₃) =
      -((a₁ + a₂) * (a₁ + a₃) * (a₂ + a₃)) := by ring
  have hpos : 0 < (a₁ + a₂) * (a₁ + a₃) * (a₂ + a₃) := by positivity
  linarith

/-! ### Section III-A: First and Second Divided Differences -/

/-- First divided difference (1-DD) of $f : \mathbb{R} \to \mathbb{R}$ (Section III-A):
$$f[z_0, z_1] \triangleq \frac{f(z_1) - f(z_0)}{z_1 - z_0}.$$ -/
noncomputable def divDiff1 (f : ℝ → ℝ) (z₀ z₁ : ℝ) : ℝ :=
  (f z₁ - f z₀) / (z₁ - z₀)

theorem divDiff1_def (f : ℝ → ℝ) (z₀ z₁ : ℝ) :
    divDiff1 f z₀ z₁ = (f z₁ - f z₀) / (z₁ - z₀) :=
  rfl

/-- Second divided difference (2-DD) of $f : \mathbb{R} \to \mathbb{R}$ (Section III-A):
$$f[z_0, z_1, z_2] \triangleq \frac{f[z_1, z_2] - f[z_0, z_1]}{z_2 - z_0}.$$ -/
noncomputable def divDiff2 (f : ℝ → ℝ) (z₀ z₁ z₂ : ℝ) : ℝ :=
  (divDiff1 f z₁ z₂ - divDiff1 f z₀ z₁) / (z₂ - z₀)

theorem divDiff2_def (f : ℝ → ℝ) (z₀ z₁ z₂ : ℝ) :
    divDiff2 f z₀ z₁ z₂ = (divDiff1 f z₁ z₂ - divDiff1 f z₀ z₁) / (z₂ - z₀) :=
  rfl

/-- Symmetry of the first divided difference: $f[z_0, z_1] = f[z_1, z_0]$. -/
theorem divDiff1_comm (f : ℝ → ℝ) (z₀ z₁ : ℝ) :
    divDiff1 f z₀ z₁ = divDiff1 f z₁ z₀ := by
  simp only [divDiff1]
  rw [← neg_sub (f z₀) (f z₁), ← neg_sub z₀ z₁, neg_div_neg_eq]

/-- Symmetry of the second divided difference under swapping outer nodes
$z_0 \leftrightarrow z_2$. -/
theorem divDiff2_swap₀₂ (f : ℝ → ℝ) (z₀ z₁ z₂ : ℝ) :
    divDiff2 f z₂ z₁ z₀ = divDiff2 f z₀ z₁ z₂ := by
  simp only [divDiff2, divDiff1_comm f z₁ z₀, divDiff1_comm f z₂ z₁]
  rw [← neg_sub (divDiff1 f z₁ z₂), ← neg_sub z₂ z₀, neg_div_neg_eq]

/-- Symmetry of the second divided difference under swapping the first two arguments
$z_0 \leftrightarrow z_1$ for pairwise distinct nodes. -/
theorem divDiff2_swap₀₁ (f : ℝ → ℝ) {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    divDiff2 f z₁ z₀ z₂ = divDiff2 f z₀ z₁ z₂ := by
  have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h2 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h3 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h4 : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr h₀₁
  simp only [divDiff2, divDiff1]
  field_simp
  ring

/-- Symmetry of the second divided difference under swapping the last two arguments
$z_1 \leftrightarrow z_2$ for pairwise distinct nodes. -/
theorem divDiff2_swap₁₂ (f : ℝ → ℝ) {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    divDiff2 f z₀ z₂ z₁ = divDiff2 f z₀ z₁ z₂ := by
  rw [← divDiff2_swap₀₂ f z₀ z₂ z₁, divDiff2_swap₀₁ f h₁₂.symm h₀₂.symm h₀₁.symm,
    divDiff2_swap₀₂]

/-- Dilation scaling law for the first divided difference (Section III-A, line 247):
for $f_\xi(z) = f(z \xi)$ and $\xi \neq 0$, $f_\xi[z_0, z_1] = \xi f[z_0 \xi, z_1 \xi]$. -/
theorem divDiff1_comp_mul_right (f : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (z₀ z₁ : ℝ) :
    divDiff1 (fun z ↦ f (z * ξ)) z₀ z₁ = ξ * divDiff1 f (z₀ * ξ) (z₁ * ξ) := by
  simp only [divDiff1]
  have hsub : z₁ * ξ - z₀ * ξ = (z₁ - z₀) * ξ := by ring
  rw [hsub, ← div_div, mul_div_left_comm, div_self hξ, mul_one]

/-- Dilation scaling law for the second divided difference (Section III-A, line 247):
for $f_\xi(z) = f(z \xi)$ and $\xi \neq 0$,
$f_\xi[z_0, z_1, z_2] = \xi^2 f[z_0 \xi, z_1 \xi, z_2 \xi]$. -/
theorem divDiff2_comp_mul_right (f : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (z₀ z₁ z₂ : ℝ) :
    divDiff2 (fun z ↦ f (z * ξ)) z₀ z₁ z₂ = ξ ^ 2 * divDiff2 f (z₀ * ξ) (z₁ * ξ) (z₂ * ξ) := by
  simp only [divDiff2, divDiff1_comp_mul_right f hξ]
  have hsub : z₂ * ξ - z₀ * ξ = (z₂ - z₀) * ξ := by ring
  rw [hsub, ← mul_sub, sq, mul_assoc, ← div_div, mul_div_left_comm, div_self hξ,
    mul_one, mul_div_assoc]

/-- Explicit partial-fraction / Lagrange-coefficient expansion of the second divided difference
(Section III-A, lines 250–253):
$$f[z_0, z_1, z_2] = \frac{f(z_0)}{(z_1 - z_0)(z_2 - z_0)} +
  \frac{f(z_1)}{(z_0 - z_1)(z_2 - z_1)} + \frac{f(z_2)}{(z_0 - z_2)(z_1 - z_2)}.$$ -/
theorem divDiff2_eq_sum_lagrange (f : ℝ → ℝ) {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    divDiff2 f z₀ z₁ z₂ =
      f z₀ / ((z₁ - z₀) * (z₂ - z₀)) +
      f z₁ / ((z₀ - z₁) * (z₂ - z₁)) +
      f z₂ / ((z₀ - z₂) * (z₁ - z₂)) := by
  have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h2 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h3 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h4 : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr h₀₁
  have h5 : z₀ - z₂ ≠ 0 := sub_ne_zero.mpr h₀₂
  have h6 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  simp only [divDiff2, divDiff1]
  field_simp
  ring

/-- Leibniz product rule for the first divided difference:
$$(f g)[z_0, z_1] = f[z_0, z_1] g(z_0) + f(z_1) g[z_0, z_1].$$ -/
theorem divDiff1_mul (f g : ℝ → ℝ) {z₀ z₁ : ℝ} (h₀₁ : z₀ ≠ z₁) :
    divDiff1 (fun z ↦ f z * g z) z₀ z₁ =
      divDiff1 f z₀ z₁ * g z₀ + f z₁ * divDiff1 g z₀ z₁ := by
  have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  simp only [divDiff1]
  field_simp
  ring

/-- Leibniz product rule for the second divided difference:
$$(f g)[z_0, z_1, z_2] = f[z_0, z_1, z_2] g(z_0) + f[z_1, z_2] g[z_0, z_1] +
  f(z_2) g[z_0, z_1, z_2].$$ -/
theorem divDiff2_mul (f g : ℝ → ℝ) {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    divDiff2 (fun z ↦ f z * g z) z₀ z₁ z₂ =
      divDiff2 f z₀ z₁ z₂ * g z₀ + divDiff1 f z₁ z₂ * divDiff1 g z₀ z₁ +
        f z₂ * divDiff2 g z₀ z₁ z₂ := by
  have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h2 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h3 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  simp only [divDiff2, divDiff1]
  field_simp
  ring

/-! ### Mean Value Theorems for First and Second Divided Differences -/

/-- **Lagrange Mean Value Theorem for the first divided difference** (Section III-A, lines 257–260):
for $z_0 < z_1$ and $f$ continuous on $[z_0, z_1]$ and differentiable on $(z_0, z_1)$, there
exists $\zeta \in (z_0, z_1) \subseteq [z_0, z_1]$ such that $f[z_0, z_1] = f'(\zeta)$. -/
theorem exists_deriv_eq_divDiff1 {f : ℝ → ℝ} {z₀ z₁ : ℝ} (hlt : z₀ < z₁)
    (hcont : ContinuousOn f (Set.Icc z₀ z₁))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo z₀ z₁)) :
    ∃ ζ ∈ Set.Ioo z₀ z₁, divDiff1 f z₀ z₁ = deriv f ζ := by
  obtain ⟨ζ, hζ, hderiv⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  exact ⟨ζ, hζ, hderiv.symm⟩

/-- Ordered-node **Lagrange Mean Value Theorem for the second divided difference** (Section III-A,
eq. on line 264, citing de Boor [DeBoor2005, Corollary to Proposition 43]):
if $z_0 < z_1 < z_2$ and $f$ has continuous first derivative on $[z_0, z_2]$ and is twice
differentiable on $(z_0, z_2)$, then there exists $\zeta \in (z_0, z_2)$ such that
$$f[z_0, z_1, z_2] = \frac{1}{2} f''(\zeta).$$ -/
theorem exists_deriv_deriv_eq_divDiff2_of_lt {f : ℝ → ℝ} {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂)
    (hf : DifferentiableOn ℝ f (Set.Icc z₀ z₂))
    (hdf_cont : ContinuousOn (deriv f) (Set.Icc z₀ z₂))
    (hdf_diff : DifferentiableOn ℝ (deriv f) (Set.Ioo z₀ z₂)) :
    ∃ ζ ∈ Set.Ioo z₀ z₂, divDiff2 f z₀ z₁ z₂ = (1 / 2 : ℝ) * deriv (deriv f) ζ := by
  have h₀₂ : z₀ < z₂ := h₀₁.trans h₁₂
  let c₁ : ℝ := divDiff1 f z₀ z₁
  let c₂ : ℝ := divDiff2 f z₀ z₁ z₂
  let P : ℝ → ℝ := fun x ↦ f z₀ + c₁ * (x - z₀) + c₂ * ((x - z₀) * (x - z₁))
  let g : ℝ → ℝ := fun x ↦ f x - P x
  have hP_hasDeriv (x : ℝ) : HasDerivAt P (c₁ + c₂ * (2 * x - z₀ - z₁)) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - z₀) 1 x := (hasDerivAt_id x).sub_const z₀
    have h2 : HasDerivAt (fun x : ℝ ↦ x - z₁) 1 x := (hasDerivAt_id x).sub_const z₁
    have h3 : HasDerivAt (fun x : ℝ ↦ (x - z₀) * (x - z₁)) (1 * (x - z₁) + (x - z₀) * 1) x :=
      h1.mul h2
    have h4 : HasDerivAt P (0 + c₁ * 1 + c₂ * (1 * (x - z₁) + (x - z₀) * 1)) x :=
      ((hasDerivAt_const x (f z₀)).add (h1.const_mul c₁)).add (h3.const_mul c₂)
    convert h4 using 1
    ring
  have hf_all (x : ℝ) (hx : x ∈ Set.Ioo z₀ z₂) : DifferentiableAt ℝ f x :=
    (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hg_deriv (x : ℝ) (hx : x ∈ Set.Ioo z₀ z₂) :
      deriv g x = deriv f x - (c₁ + c₂ * (2 * x - z₀ - z₁)) := by
    exact ((hf_all x hx).hasDerivAt.sub (hP_hasDeriv x)).deriv
  have hg_z₀ : g z₀ = 0 := by simp [g, P]
  have hg_z₁ : g z₁ = 0 := by
    have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.ne'
    simp only [g, P, c₁, divDiff1]
    field_simp
    ring
  have hg_z₂ : g z₂ = 0 := by
    have h1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₁.ne'
    have h2 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr h₀₂.ne'
    have h3 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.ne'
    simp only [g, P, c₁, c₂, divDiff2, divDiff1]
    field_simp
    ring
  have hP_diff : Differentiable ℝ P := fun x ↦ (hP_hasDeriv x).differentiableAt
  have hP_cont : Continuous P := hP_diff.continuous
  have hg_cont₁ : ContinuousOn g (Set.Icc z₀ z₁) :=
    (hf.continuousOn.mono (Set.Icc_subset_Icc_right h₁₂.le)).sub hP_cont.continuousOn
  obtain ⟨ξ₁, hξ₁, hderiv₁⟩ := exists_deriv_eq_zero h₀₁ hg_cont₁ (hg_z₀.trans hg_z₁.symm)
  have hg_cont₂ : ContinuousOn g (Set.Icc z₁ z₂) :=
    (hf.continuousOn.mono (Set.Icc_subset_Icc_left h₀₁.le)).sub hP_cont.continuousOn
  obtain ⟨ξ₂, hξ₂, hderiv₂⟩ := exists_deriv_eq_zero h₁₂ hg_cont₂ (hg_z₁.trans hg_z₂.symm)
  have hξ₁_in : ξ₁ ∈ Set.Ioo z₀ z₂ := ⟨hξ₁.1, hξ₁.2.trans h₁₂⟩
  have hξ₂_in : ξ₂ ∈ Set.Ioo z₀ z₂ := ⟨h₀₁.trans hξ₂.1, hξ₂.2⟩
  have hξ₁₂ : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hdf_ξ₁ : deriv f ξ₁ = c₁ + c₂ * (2 * ξ₁ - z₀ - z₁) := by
    have h := hg_deriv ξ₁ hξ₁_in
    linarith
  have hdf_ξ₂ : deriv f ξ₂ = c₁ + c₂ * (2 * ξ₂ - z₀ - z₁) := by
    have h := hg_deriv ξ₂ hξ₂_in
    linarith
  have hsub_Icc : Set.Icc ξ₁ ξ₂ ⊆ Set.Icc z₀ z₂ :=
    Set.Icc_subset_Icc hξ₁_in.1.le hξ₂_in.2.le
  have hsub_Ioo : Set.Ioo ξ₁ ξ₂ ⊆ Set.Ioo z₀ z₂ :=
    Set.Ioo_subset_Ioo hξ₁_in.1.le hξ₂_in.2.le
  obtain ⟨ζ, hζ, hderiv_ζ⟩ := exists_deriv_eq_slope (deriv f) hξ₁₂
    (hdf_cont.mono hsub_Icc) (hdf_diff.mono hsub_Ioo)
  refine ⟨ζ, hsub_Ioo hζ, ?_⟩
  have hξ_ne : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr hξ₁₂.ne'
  have hslope : (deriv f ξ₂ - deriv f ξ₁) / (ξ₂ - ξ₁) = 2 * c₂ := by
    rw [hdf_ξ₂, hdf_ξ₁]
    field_simp
    ring
  rw [hslope] at hderiv_ζ
  change c₂ = (1 / 2 : ℝ) * deriv (deriv f) ζ
  linarith

/-- Unordered **Lagrange Mean Value Theorem for the second divided difference** (Section III-A,
line 264): for any pairwise distinct $z_0, z_1, z_2 \in \mathbb{R}$ and any twice continuously
differentiable $f : \mathbb{R} \to \mathbb{R}$, there exists
$\zeta \in [\min(z_0, \min(z_1, z_2)), \max(z_0, \max(z_1, z_2))]$ such that
$$f[z_0, z_1, z_2] = \frac{1}{2} f''(\zeta).$$ -/
theorem exists_iteratedDeriv_two_eq_divDiff2 {f : ℝ → ℝ} {z₀ z₁ z₂ : ℝ}
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂)
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f)) :
    ∃ ζ ∈ Set.Icc (min z₀ (min z₁ z₂)) (max z₀ (max z₁ z₂)),
      divDiff2 f z₀ z₁ z₂ = (1 / 2 : ℝ) * deriv (deriv f) ζ := by
  have horder : ∀ (u v w : ℝ), u < v → v < w →
      ∃ ζ ∈ Set.Ioo u w, divDiff2 f u v w = (1 / 2 : ℝ) * deriv (deriv f) ζ := fun u v w huv hvw ↦
    exists_deriv_deriv_eq_divDiff2_of_lt huv hvw hf.differentiableOn
      hdf.continuous.continuousOn hdf.differentiableOn
  rcases lt_or_gt_of_ne h₀₁ with h01 | h10
  · rcases lt_or_gt_of_ne h₁₂ with h12 | h21
    · obtain ⟨ζ, hζ, hval⟩ := horder z₀ z₁ z₂ h01 h12
      refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
      · exact le_trans (min_le_left _ _) hζ.1.le
      · exact le_trans hζ.2.le (le_trans (le_max_right _ _) (le_max_right _ _))
    · rcases lt_or_gt_of_ne h₀₂ with h02 | h20
      · obtain ⟨ζ, hζ, hval⟩ := horder z₀ z₂ z₁ h02 h21
        rw [divDiff2_swap₁₂ f h₀₁ h₀₂ h₁₂] at hval
        refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
        · exact le_trans (min_le_left _ _) hζ.1.le
        · exact le_trans hζ.2.le (le_trans (le_max_left _ _) (le_max_right _ _))
      · obtain ⟨ζ, hζ, hval⟩ := horder z₂ z₀ z₁ h20 h01
        have hperm : divDiff2 f z₂ z₀ z₁ = divDiff2 f z₀ z₁ z₂ := by
          rw [divDiff2_swap₀₁ f h₀₂ h₀₁ h₁₂.symm,
            divDiff2_swap₁₂ f h₀₁ h₀₂ h₁₂]
        rw [hperm] at hval
        refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
        · exact le_trans (min_le_of_right_le (min_le_right _ _)) hζ.1.le
        · exact le_trans hζ.2.le (le_trans (le_max_left _ _) (le_max_right _ _))
  · rcases lt_or_gt_of_ne h₀₂ with h02 | h20
    · obtain ⟨ζ, hζ, hval⟩ := horder z₁ z₀ z₂ h10 h02
      rw [divDiff2_swap₀₁ f h₀₁ h₀₂ h₁₂] at hval
      refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) hζ.1.le
      · exact le_trans hζ.2.le (le_trans (le_max_right _ _) (le_max_right _ _))
    · rcases lt_or_gt_of_ne h₁₂ with h12 | h21
      · obtain ⟨ζ, hζ, hval⟩ := horder z₁ z₂ z₀ h12 h20
        have hperm : divDiff2 f z₁ z₂ z₀ = divDiff2 f z₀ z₁ z₂ := by
          rw [divDiff2_swap₁₂ f h₀₁.symm h₁₂ h₀₂,
            divDiff2_swap₀₁ f h₀₁ h₀₂ h₁₂]
        rw [hperm] at hval
        refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
        · exact le_trans (min_le_of_right_le (min_le_left _ _)) hζ.1.le
        · exact le_trans hζ.2.le (le_max_left _ _)
      · obtain ⟨ζ, hζ, hval⟩ := horder z₂ z₁ z₀ h21 h10
        rw [divDiff2_swap₀₂ f z₀ z₁ z₂] at hval
        refine ⟨ζ, ⟨?_, ?_⟩, hval⟩
        · exact le_trans (min_le_of_right_le (min_le_right _ _)) hζ.1.le
        · exact le_trans hζ.2.le (le_max_left _ _)

/-- Every first divided difference of `Real.exp` at distinct points is strictly positive
(Section III-A, line 292). -/
theorem divDiff1_exp_pos {z₀ z₁ : ℝ} (h₀₁ : z₀ ≠ z₁) :
    0 < divDiff1 Real.exp z₀ z₁ := by
  rcases lt_or_gt_of_ne h₀₁ with hlt | hgt
  · obtain ⟨ζ, _, heq⟩ := exists_deriv_eq_divDiff1 hlt
      Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
    rw [heq, Real.deriv_exp]
    exact Real.exp_pos ζ
  · rw [divDiff1_comm]
    obtain ⟨ζ, _, heq⟩ := exists_deriv_eq_divDiff1 hgt
      Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
    rw [heq, Real.deriv_exp]
    exact Real.exp_pos ζ

/-- Every second divided difference of `Real.exp` at pairwise distinct points is strictly positive
(Section III-A, line 292). -/
theorem divDiff2_exp_pos {z₀ z₁ z₂ : ℝ} (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    0 < divDiff2 Real.exp z₀ z₁ z₂ := by
  have hdf : Differentiable ℝ (deriv Real.exp) := by
    rw [Real.deriv_exp]
    exact Real.differentiable_exp
  obtain ⟨ζ, _, heq⟩ := exists_iteratedDeriv_two_eq_divDiff2 h₀₁ h₀₂ h₁₂
    Real.differentiable_exp hdf
  rw [heq, Real.deriv_exp, Real.deriv_exp]
  positivity

/-! ### Section III-A: Generalized 3D Opitz Formula and Matrix Exponential -/

/-- The generalized 3-dimensional Opitz matrix representation of $f(A)$ for the bidiagonal plant
matrix $A = \mathrm{plantMatrix}(a_1, a_2, a_3, g_1, g_2)$ with distinct diagonal entries
(Section III-A, lines 269–289):
$$f(A) = \begin{bmatrix}
  f(-a_1) & 0 & 0 \\
  g_1 f[-a_1, -a_2] & f(-a_2) & 0 \\
  g_1 g_2 f[-a_1, -a_2, -a_3] & g_2 f[-a_2, -a_3] & f(-a_3)
\end{bmatrix}.$$ -/
noncomputable def opitzMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) (f : ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![f (-a₁), 0, 0;
     g₁ * divDiff1 f (-a₁) (-a₂), f (-a₂), 0;
     g₁ * g₂ * divDiff2 f (-a₁) (-a₂) (-a₃), g₂ * divDiff1 f (-a₂) (-a₃), f (-a₃)]

theorem opitzMatrix_def (a₁ a₂ a₃ g₁ g₂ : ℝ) (f : ℝ → ℝ) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ f =
      !![f (-a₁), 0, 0;
         g₁ * divDiff1 f (-a₁) (-a₂), f (-a₂), 0;
         g₁ * g₂ * divDiff2 f (-a₁) (-a₂) (-a₃), g₂ * divDiff1 f (-a₂) (-a₃), f (-a₃)] :=
  rfl

/-- The Opitz matrix of the constant function $f(z) = 1$ is the $3 \times 3$ identity matrix. -/
@[simp]
theorem opitzMatrix_const_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun _ ↦ 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opitzMatrix, divDiff1, divDiff2]

/-- The Opitz matrix of the scaled linear function $f(z) = t z$ is $t \cdot A$. -/
theorem opitzMatrix_mul_left {a₁ a₂ a₃ : ℝ} (g₁ g₂ t : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ t * z) = t • plantMatrix a₁ a₂ a₃ g₁ g₂ := by
  have h1 : -a₂ - -a₁ ≠ 0 := by intro h; apply h₁₂; linarith
  have h2 : -a₃ - -a₂ ≠ 0 := by intro h; apply h₂₃; linarith
  have hd1 : divDiff1 (fun z ↦ t * z) (-a₁) (-a₂) = t := by
    simp only [divDiff1, ← mul_sub, mul_div_cancel_right₀ _ h1]
  have hd2 : divDiff1 (fun z ↦ t * z) (-a₂) (-a₃) = t := by
    simp only [divDiff1, ← mul_sub, mul_div_cancel_right₀ _ h2]
  have hd12 : divDiff2 (fun z ↦ t * z) (-a₁) (-a₂) (-a₃) = 0 := by
    simp [divDiff2, hd1, hd2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix, plantMatrix, hd1, hd2, hd12] <;> ring

/-- The Opitz matrix of the identity function $f(z) = z$ is the plant matrix $A$ when
$a_1, a_2, a_3$ are pairwise distinct. -/
theorem opitzMatrix_id {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ z) = plantMatrix a₁ a₂ a₃ g₁ g₂ := by
  simpa only [one_mul, one_smul] using opitzMatrix_mul_left g₁ g₂ 1 h₁₂ h₂₃

/-- Additivity of `opitzMatrix`:
$\mathrm{opitz}(f + h) = \mathrm{opitz}(f) + \mathrm{opitz}(h)$. -/
theorem opitzMatrix_add (a₁ a₂ a₃ g₁ g₂ : ℝ) (f h : ℝ → ℝ) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ f z + h z) =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ f + opitzMatrix a₁ a₂ a₃ g₁ g₂ h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix, divDiff1, divDiff2] <;> ring

/-- Scalar homogeneity of `opitzMatrix`: $\mathrm{opitz}(c f) = c \mathrm{opitz}(f)$. -/
theorem opitzMatrix_smul (a₁ a₂ a₃ g₁ g₂ c : ℝ) (f : ℝ → ℝ) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ c * f z) =
      c • opitzMatrix a₁ a₂ a₃ g₁ g₂ f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix, divDiff1, divDiff2] <;> ring

/-- Multiplicativity of `opitzMatrix`: when $a_1, a_2, a_3$ are pairwise distinct,
$\mathrm{opitz}(f \cdot h) = \mathrm{opitz}(f) \cdot \mathrm{opitz}(h)$. -/
theorem opitzMatrix_mul {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) (f h : ℝ → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ f z * h z) =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ f * opitzMatrix a₁ a₂ a₃ g₁ g₂ h := by
  have hn₁₂ : -a₁ ≠ -a₂ := neg_inj.ne.mpr h₁₂
  have hn₁₃ : -a₁ ≠ -a₃ := neg_inj.ne.mpr h₁₃
  have hn₂₃ : -a₂ ≠ -a₃ := neg_inj.ne.mpr h₂₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      divDiff1_mul f h hn₁₂, divDiff1_mul f h hn₂₃,
      divDiff2_mul f h hn₁₂ hn₁₃ hn₂₃] <;> ring

/-- Power law for `opitzMatrix`: $\mathrm{opitz}(f)^k = \mathrm{opitz}(f^k)$ for all
$k \in \mathbb{N}$. -/
theorem opitzMatrix_pow {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) (f : ℝ → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (k : ℕ) :
    (opitzMatrix a₁ a₂ a₃ g₁ g₂ f) ^ k = opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ f z ^ k) := by
  induction k with
  | zero =>
    simp [pow_zero, opitzMatrix_const_one]
  | succ k ih =>
    rw [pow_succ, ih, ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃]
    simp only [pow_succ]

/-- Powers of the scaled plant matrix $(t A)^k$ via the Opitz formula. -/
theorem smul_plantMatrix_pow_eq_opitzMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ t : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (k : ℕ) :
    (t • plantMatrix a₁ a₂ a₃ g₁ g₂) ^ k =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ (t * z) ^ k) := by
  rw [← opitzMatrix_mul_left g₁ g₂ t h₁₂ h₂₃, opitzMatrix_pow g₁ g₂ _ h₁₂ h₁₃ h₂₃]

/-- Time-rescaling identity for `opitzMatrix`: for $T \neq 0$,
$\mathrm{opitz}_{a_1, a_2, a_3, g_1, g_2}(z \mapsto f(z T)) =
  \mathrm{opitz}_{a_1 T, a_2 T, a_3 T, g_1 T, g_2 T}(f)$. -/
theorem opitzMatrix_comp_mul_right (a₁ a₂ a₃ g₁ g₂ : ℝ) {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) :
    opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ f (z * T)) =
      opitzMatrix (a₁ * T) (a₂ * T) (a₃ * T) (g₁ * T) (g₂ * T) f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opitzMatrix, divDiff1_comp_mul_right f hT, divDiff2_comp_mul_right f hT, neg_mul] <;>
    ring

/-- **Opitz representation of the matrix exponential** $\exp(t A)$ (Section III-A, lines 280–289):
for pairwise distinct $a_1, a_2, a_3$,
$$\exp(t A) = \mathrm{opitzMatrix}(a_1, a_2, a_3, g_1, g_2, z \mapsto \mathrm{e}^{z t}).$$ -/
theorem exp_smul_plantMatrix_eq_opitzMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ t : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) =
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ Real.exp (z * t)) := by
  ext i j
  have hmat := Matrix.exp_series_hasSum_exp_apply (t • plantMatrix a₁ a₂ a₃ g₁ g₂) i j
  have hmat' : HasSum (fun k : ℕ ↦
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ (k.factorial : ℝ)⁻¹ * (z * t) ^ k) i j)
      (NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) i j) := by
    refine hmat.congr_fun fun k ↦ ?_
    rw [smul_plantMatrix_pow_eq_opitzMatrix g₁ g₂ t h₁₂ h₁₃ h₂₃ k, Rat.smul_def]
    have hsmul := congr_fun (congr_fun (opitzMatrix_smul a₁ a₂ a₃ g₁ g₂ (k.factorial : ℝ)⁻¹
      (fun z ↦ (z * t) ^ k)) i) j
    simpa [mul_comm t] using hsmul
  have hexp (z : ℝ) : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (z * t) ^ k)
      (Real.exp (z * t)) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (z * t))
  have hlin (c₁ c₂ c₃ : ℝ) :
      HasSum (fun k : ℕ ↦
        c₁ * ((k.factorial : ℝ)⁻¹ * (-a₁ * t) ^ k) +
        c₂ * ((k.factorial : ℝ)⁻¹ * (-a₂ * t) ^ k) +
        c₃ * ((k.factorial : ℝ)⁻¹ * (-a₃ * t) ^ k))
        (c₁ * Real.exp (-a₁ * t) + c₂ * Real.exp (-a₂ * t) + c₃ * Real.exp (-a₃ * t)) :=
    (((hexp (-a₁)).mul_left c₁).add ((hexp (-a₂)).mul_left c₂)).add ((hexp (-a₃)).mul_left c₃)
  have hdecomp : ∃ c₁ c₂ c₃ : ℝ, ∀ f : ℝ → ℝ,
      opitzMatrix a₁ a₂ a₃ g₁ g₂ f i j = c₁ * f (-a₁) + c₂ * f (-a₂) + c₃ * f (-a₃) := by
    fin_cases i <;> fin_cases j
    · exact ⟨1, 0, 0, fun f ↦ by simp [opitzMatrix]⟩
    · exact ⟨0, 0, 0, fun f ↦ by simp [opitzMatrix]⟩
    · exact ⟨0, 0, 0, fun f ↦ by simp [opitzMatrix]⟩
    · exact ⟨-g₁ / (-a₂ - -a₁), g₁ / (-a₂ - -a₁), 0,
        fun f ↦ by simp [opitzMatrix, divDiff1]; ring⟩
    · exact ⟨0, 1, 0, fun f ↦ by simp [opitzMatrix]⟩
    · exact ⟨0, 0, 0, fun f ↦ by simp [opitzMatrix]⟩
    · exact ⟨g₁ * g₂ / (-a₂ - -a₁) / (-a₃ - -a₁),
        -g₁ * g₂ * (1 / (-a₃ - -a₂) + 1 / (-a₂ - -a₁)) / (-a₃ - -a₁),
        g₁ * g₂ / (-a₃ - -a₂) / (-a₃ - -a₁),
        fun f ↦ by simp [opitzMatrix, divDiff2, divDiff1]; ring⟩
    · exact ⟨0, -g₂ / (-a₃ - -a₂), g₂ / (-a₃ - -a₂),
        fun f ↦ by simp [opitzMatrix, divDiff1]; ring⟩
    · exact ⟨0, 0, 1, fun f ↦ by simp [opitzMatrix]⟩
  obtain ⟨c₁, c₂, c₃, hEq⟩ := hdecomp
  have hopitz : HasSum (fun k : ℕ ↦
      opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ (k.factorial : ℝ)⁻¹ * (z * t) ^ k) i j)
      (opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ Real.exp (z * t)) i j) := by
    rw [hEq (fun z ↦ Real.exp (z * t))]
    exact (hlin c₁ c₂ c₃).congr_fun fun k ↦ hEq _
  exact hmat'.unique hopitz

/-- **Explicit entrywise Opitz matrix exponential formula** (Section III-A, lines 283–288):
for pairwise distinct $a_1, a_2, a_3$ and $t \neq 0$,
$$\exp(A t) = \begin{bmatrix}
  \mathrm{e}^{-a_1 t} & 0 & 0 \\
  g_1 t \mathrm{e}[-a_1 t, -a_2 t] & \mathrm{e}^{-a_2 t} & 0 \\
  g_1 g_2 t^2 \mathrm{e}[-a_1 t, -a_2 t, -a_3 t] &
  g_2 t \mathrm{e}[-a_2 t, -a_3 t] & \mathrm{e}^{-a_3 t}
\end{bmatrix}.$$ -/
theorem exp_smul_plantMatrix_apply {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {t : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (ht : t ≠ 0) :
    NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) =
      !![Real.exp (-a₁ * t), 0, 0;
         g₁ * t * divDiff1 Real.exp (-a₁ * t) (-a₂ * t), Real.exp (-a₂ * t), 0;
         g₁ * g₂ * t ^ 2 * divDiff2 Real.exp (-a₁ * t) (-a₂ * t) (-a₃ * t),
         g₂ * t * divDiff1 Real.exp (-a₂ * t) (-a₃ * t), Real.exp (-a₃ * t)] := by
  rw [exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ t h₁₂ h₁₃ h₂₃, opitzMatrix_def,
    divDiff1_comp_mul_right Real.exp ht, divDiff1_comp_mul_right Real.exp ht,
    divDiff2_comp_mul_right Real.exp ht]
  simp only [mul_assoc]

/-- All lower-triangular entries of $\exp(t A)$ are strictly positive for $t > 0$ and
$g_1, g_2 > 0$, and all entries of $\exp(t A)$ are non-negative (Section III-A, lines 292–294). -/
theorem exp_smul_plantMatrix_lower_pos {a₁ a₂ a₃ g₁ g₂ t : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (ht : 0 < t) :
    (NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂)).IsEntrywiseNonneg ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 0 0 ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 1 0 ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 1 1 ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 2 0 ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 2 1 ∧
    0 < NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂) 2 2 := by
  have hmetz := plantMatrix_isMetzler a₁ a₂ a₃ hg₁.le hg₂.le
  have hnonneg := (Matrix.isMetzler_iff_forall_exp_nonneg _).mp hmetz t ht.le
  have ht₁₂ : -a₁ * t ≠ -a₂ * t := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ ht.ne' h])
  have ht₁₃ : -a₁ * t ≠ -a₃ * t := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ ht.ne' h])
  have ht₂₃ : -a₂ * t ≠ -a₃ * t := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ ht.ne' h])
  have hdd1_12 : 0 < divDiff1 Real.exp (-a₁ * t) (-a₂ * t) := divDiff1_exp_pos ht₁₂
  have hdd1_23 : 0 < divDiff1 Real.exp (-a₂ * t) (-a₃ * t) := divDiff1_exp_pos ht₂₃
  have hdd2 : 0 < divDiff2 Real.exp (-a₁ * t) (-a₂ * t) (-a₃ * t) :=
    divDiff2_exp_pos ht₁₂ ht₁₃ ht₂₃
  rw [exp_smul_plantMatrix_apply g₁ g₂ h₁₂ h₁₃ h₂₃ ht.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← exp_smul_plantMatrix_apply g₁ g₂ h₁₂ h₁₃ h₂₃ ht.ne']
  · exact Real.exp_pos _
  · change 0 < g₁ * t * divDiff1 Real.exp (-a₁ * t) (-a₂ * t); positivity
  · exact Real.exp_pos _
  · change 0 < g₁ * g₂ * t ^ 2 * divDiff2 Real.exp (-a₁ * t) (-a₂ * t) (-a₃ * t); positivity
  · change 0 < g₂ * t * divDiff1 Real.exp (-a₂ * t) (-a₃ * t); positivity
  · exact Real.exp_pos _

/-- Trace of the transition matrix $\exp(t A)$:
$\mathrm{tr}(\exp(t A)) = \mathrm{e}^{-a_1 t} + \mathrm{e}^{-a_2 t} + \mathrm{e}^{-a_3 t}$. -/
theorem trace_exp_smul_plantMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ t : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    (NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂)).trace =
      Real.exp (-a₁ * t) + Real.exp (-a₂ * t) + Real.exp (-a₃ * t) := by
  rw [exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ t h₁₂ h₁₃ h₂₃, Matrix.trace_fin_three]
  simp [opitzMatrix, neg_mul]

/-- Determinant of the transition matrix $\exp(t A)$:
$\det(\exp(t A)) = \mathrm{e}^{-(a_1 + a_2 + a_3) t}$. -/
theorem det_exp_smul_plantMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ t : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    (NormedSpace.exp (t • plantMatrix a₁ a₂ a₃ g₁ g₂)).det =
      Real.exp (-(a₁ + a₂ + a₃) * t) := by
  rw [exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ t h₁₂ h₁₃ h₂₃, Matrix.det_fin_three]
  simp only [opitzMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons, zero_mul, mul_zero, sub_zero, add_zero, neg_mul]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Papers.arxiv_2305_11136
