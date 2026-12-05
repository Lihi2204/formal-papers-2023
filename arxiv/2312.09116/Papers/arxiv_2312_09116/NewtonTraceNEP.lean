module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2312_09116.QuantumGraphNEP

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Newton–Trace Iteration and Reciprocal Condition Number for the NEP Matrix

This module formalizes the Newton–trace iteration identity (`\eqref{eq:New_trace_iteration}`,
Section 3) and the stopping-criterion reciprocal condition number (Section 5.2) of Chong-Son Dröge
and Anna Weller, "Numerical Computation of Non-Equilateral Quantum Graph Spectra"
(`arXiv:2312.09116v1`):

1. **Analytic derivative $\mathbf{H}'(z)$ (`nepMatrixDeriv`, `hasDerivAt_nepMatrix`)**: entrywise
   derivative of the vertex-reduced NEP matrix $\mathbf{H}(z)$ for $z > 0$ away from non-vertex
   Dirichlet resonances $\sin(\sqrt{z}\,\ell_e) = 0$.
2. **Jacobi determinant derivative and Newton–trace step (`hasDerivAt_det_nepMatrix`,
   `deriv_det_nepMatrix_ne_zero_iff`, `newtonStep_det_nepMatrix_eq_trace`)**: proves
   $(\det \mathbf{H}(z))' = \det \mathbf{H}(z) \, \mathrm{tr}(\mathbf{H}(z)^{-1}\mathbf{H}'(z))$
   and equates the scalar Newton step on $\det \mathbf{H}(z)$ with
   $z - (\mathrm{tr}(\mathbf{H}(z)^{-1}\mathbf{H}'(z)))^{-1}$ whenever
   $\mathrm{tr}(\mathbf{H}(z)^{-1}\mathbf{H}'(z)) \neq 0$.
3. **Reciprocal condition number (`Matrix.linftyCondNumber`)**: relates
   $\kappa^{-1}(\mathbf{H}(z)) := (\mathbf{H}(z).\mathrm{linftyCondNumber})^{-1}$ directly to
   vertex eigenvalues ($\kappa^{-1}(\mathbf{H}(z)) = 0 \iff \text{IsNKEigenvalue}\ \Gamma\ z$
   outside the Dirichlet spectrum) and non-eigenvalues ($\kappa^{-1}(\mathbf{H}(z)) \in (0, 1]$),
   together with a non-vacuous $K_3$ witness (`top_fin_three_newtonStep_and_cond_witness`).

## Main declarations

- `nepMatrixDeriv`, `nepMatrixDeriv_def`, `nepMatrixDeriv_apply_self`,
  `nepMatrixDeriv_apply_of_adj`, `nepMatrixDeriv_apply_of_ne_not_adj`,
  `hasDerivAt_nepMatrix`, `hasDerivAt_det_nepMatrix`, `deriv_det_nepMatrix_ne_zero_iff`,
  `newtonStep_det_nepMatrix_eq_trace`
- `inv_linftyCondNumber_eq_inv_norm_mul`, `inv_linftyCondNumber_eq_zero_of_det_eq_zero`,
  `inv_linftyCondNumber_pos_le_one`, `inv_linftyCondNumber_eq_zero_iff_det_eq_zero`,
  `inv_linftyCondNumber_nepMatrix_eq_zero_iff`,
  `inv_linftyCondNumber_nepMatrix_pos_le_one_of_not_isNKEigenvalue`
- `top_fin_three_newtonStep_and_cond_witness`

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Sections 3 and 5.2):
- Equation `\eqref{eq:New_trace_iteration}` (lines 316–321): `nepMatrixDeriv`,
  `hasDerivAt_nepMatrix`, `hasDerivAt_det_nepMatrix`, `deriv_det_nepMatrix_ne_zero_iff`,
  `newtonStep_det_nepMatrix_eq_trace`.
- Section 5.2 stopping criterion (lines 660–665): `inv_linftyCondNumber_eq_inv_norm_mul`,
  `inv_linftyCondNumber_eq_zero_of_det_eq_zero`, `inv_linftyCondNumber_pos_le_one`,
  `inv_linftyCondNumber_eq_zero_iff_det_eq_zero`,
  `inv_linftyCondNumber_nepMatrix_eq_zero_iff`,
  `inv_linftyCondNumber_nepMatrix_pos_le_one_of_not_isNKEigenvalue`,
  `top_fin_three_newtonStep_and_cond_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Set SimpleGraph
open scoped Matrix.Norms.Operator Topology

namespace Papers.arxiv_2312_09116

section NewtonTraceAndCondition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)

/-- Entrywise derivative $\mathbf{H}'(z) \in \mathbb{R}^{V \times V}$ of the vertex-reduced NEP
matrix (`main.tex` line 320). -/
noncomputable def nepMatrixDeriv (z : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ∑ v ∈ (G.neighborFinset i).attach,
        (let L := ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩;
        L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2))
    else if h : G.Adj i j then
      (let L := ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩;
      -(L * Real.cos (Real.sqrt z * L) / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2)))
    else 0

/-- Definitional expansion of `nepMatrixDeriv`. -/
theorem nepMatrixDeriv_def (z : ℝ) :
    nepMatrixDeriv G ℓ z =
      Matrix.of fun i j ↦
        if i = j then
          ∑ v ∈ (G.neighborFinset i).attach,
            (let L := ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩;
            L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2))
        else if h : G.Adj i j then
          (let L := ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩;
          -(L * Real.cos (Real.sqrt z * L) / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2)))
        else 0 :=
  rfl

@[simp, grind =]
theorem nepMatrixDeriv_apply_self (z : ℝ) (i : V) :
    nepMatrixDeriv G ℓ z i i =
      ∑ v ∈ (G.neighborFinset i).attach,
        (let L := ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩;
        L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2)) := by
  simp [nepMatrixDeriv_def]

@[simp, grind =]
theorem nepMatrixDeriv_apply_of_adj (z : ℝ) {i j : V} (h : G.Adj i j) :
    nepMatrixDeriv G ℓ z i j =
      (let L := ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩;
      -(L * Real.cos (Real.sqrt z * L) / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2))) := by
  have hne : i ≠ j := G.ne_of_adj h
  simp [nepMatrixDeriv_def, hne, h]

@[simp, grind =]
theorem nepMatrixDeriv_apply_of_ne_not_adj (z : ℝ) {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    nepMatrixDeriv G ℓ z i j = 0 := by
  simp [nepMatrixDeriv_def, hne, hnadj]

private lemma hasDerivAt_neg_cot_sqrt_mul {L z : ℝ} (hz : 0 < z)
    (hsin : Real.sin (Real.sqrt z * L) ≠ 0) :
    HasDerivAt (fun w ↦ -Real.cot (Real.sqrt w * L))
      (L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2)) z := by
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt z)⁻¹ z := by
    simpa [one_div] using Real.hasDerivAt_sqrt hz.ne'
  have harg : HasDerivAt (fun w ↦ Real.sqrt w * L) ((2 * Real.sqrt z)⁻¹ * L) z :=
    hsqrt.mul_const L
  have hcos := (Real.hasDerivAt_cos (Real.sqrt z * L)).comp z harg
  have hsin_d := (Real.hasDerivAt_sin (Real.sqrt z * L)).comp z harg
  have hdiv : HasDerivAt (fun w ↦ -(Real.cos (Real.sqrt w * L) / Real.sin (Real.sqrt w * L)))
      (-((-Real.sin (Real.sqrt z * L) * ((2 * Real.sqrt z)⁻¹ * L) * Real.sin (Real.sqrt z * L) -
        Real.cos (Real.sqrt z * L) * (Real.cos (Real.sqrt z * L) * ((2 * Real.sqrt z)⁻¹ * L))) /
        Real.sin (Real.sqrt z * L) ^ 2)) z :=
    (hcos.div hsin_d hsin).neg
  have hfun : (fun w ↦ -(Real.cos (Real.sqrt w * L) / Real.sin (Real.sqrt w * L))) =
      fun w ↦ -Real.cot (Real.sqrt w * L) := by
    ext w
    rw [Real.cot_eq_cos_div_sin]
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hid := Real.sin_sq_add_cos_sq (Real.sqrt z * L)
  calc
    -((-Real.sin (Real.sqrt z * L) * ((2 * Real.sqrt z)⁻¹ * L) * Real.sin (Real.sqrt z * L) -
        Real.cos (Real.sqrt z * L) * (Real.cos (Real.sqrt z * L) * ((2 * Real.sqrt z)⁻¹ * L))) /
        Real.sin (Real.sqrt z * L) ^ 2)
      = (Real.sin (Real.sqrt z * L) ^ 2 + Real.cos (Real.sqrt z * L) ^ 2) *
          ((2 * Real.sqrt z)⁻¹ * L) / Real.sin (Real.sqrt z * L) ^ 2 := by ring
    _ = 1 * ((2 * Real.sqrt z)⁻¹ * L) / Real.sin (Real.sqrt z * L) ^ 2 := by rw [hid]
    _ = L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2) := by
          field_simp [hsqrt_ne, hsin]

private lemma hasDerivAt_inv_sin_sqrt_mul {L z : ℝ} (hz : 0 < z)
    (hsin : Real.sin (Real.sqrt z * L) ≠ 0) :
    HasDerivAt (fun w ↦ (Real.sin (Real.sqrt w * L))⁻¹)
      (-(L * Real.cos (Real.sqrt z * L) /
        (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2))) z := by
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt z)⁻¹ z := by
    simpa [one_div] using Real.hasDerivAt_sqrt hz.ne'
  have harg : HasDerivAt (fun w ↦ Real.sqrt w * L) ((2 * Real.sqrt z)⁻¹ * L) z :=
    hsqrt.mul_const L
  have hsin_d := (Real.hasDerivAt_sin (Real.sqrt z * L)).comp z harg
  refine (hsin_d.inv hsin).congr_deriv ?_
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  dsimp only [Function.comp_apply]
  field_simp [hsqrt_ne, hsin]

/-- Differentiability of `nepMatrix G ℓ` at any `z > 0` away from non-vertex resonances. -/
theorem hasDerivAt_nepMatrix {z : ℝ} (hz : 0 < z)
    (hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0) :
    HasDerivAt (nepMatrix G ℓ) (nepMatrixDeriv G ℓ z) z := by
  have hentry_ij (i j : V) :
      HasDerivAt (fun w ↦ nepMatrix G ℓ w i j) (nepMatrixDeriv G ℓ z i j) z := by
    by_cases hij : i = j
    · subst hij
      have hfun : (fun w ↦ nepMatrix G ℓ w i i) = fun w ↦
          ∑ v ∈ (G.neighborFinset i).attach,
            -Real.cot (Real.sqrt w *
              ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩) := by
        ext w
        rw [nepMatrix_apply_self, Finset.sum_neg_distrib]
      rw [hfun, nepMatrixDeriv_apply_self]
      exact HasDerivAt.fun_sum fun v _ ↦ hasDerivAt_neg_cot_sqrt_mul hz (hsin _)
    · by_cases hadj : G.Adj i j
      · have hfun : (fun w ↦ nepMatrix G ℓ w i j) = fun w ↦
            (Real.sin (Real.sqrt w * ℓ ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩))⁻¹ := by
          ext w
          exact nepMatrix_apply_of_adj G ℓ w hadj
        rw [hfun, nepMatrixDeriv_apply_of_adj G ℓ z hadj]
        exact hasDerivAt_inv_sin_sqrt_mul hz (hsin _)
      · have hfun : (fun w ↦ nepMatrix G ℓ w i j) = fun _ ↦ 0 := by
          ext w
          exact nepMatrix_apply_of_ne_not_adj G ℓ w hij hadj
        rw [hfun, nepMatrixDeriv_apply_of_ne_not_adj G ℓ z hij hadj]
        exact hasDerivAt_const z 0
  have hentry : HasDerivAt (fun w (i j : V) ↦ nepMatrix G ℓ w i j)
      (fun (i j : V) ↦ nepMatrixDeriv G ℓ z i j) z := by
    refine ((hasFDerivAt_pi.mpr fun i ↦
      hasFDerivAt_pi.mpr fun j ↦ (hentry_ij i j).hasFDerivAt).hasDerivAt).congr_deriv ?_
    ext i j
    simp
  let rowsToMatrix : (V → V → ℝ) ≃L[ℝ] Matrix V V ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact (rowsToMatrix.hasFDerivAt
    (x := fun (i j : V) ↦ nepMatrix G ℓ z i j)).comp_hasDerivAt z hentry

/-- Jacobi's determinant derivative formula for $\det \mathbf{H}(z)$ at an invertible
$\mathbf{H}(z)$ (`main.tex` line 320). -/
theorem hasDerivAt_det_nepMatrix {z : ℝ} (hz : 0 < z)
    (hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0)
    (hunit : IsUnit (nepMatrix G ℓ z)) :
    HasDerivAt (fun w ↦ (nepMatrix G ℓ w).det)
      ((nepMatrix G ℓ z).det * ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace) z := by
  have hdet_unit : IsUnit (nepMatrix G ℓ z).det :=
    (Matrix.isUnit_iff_isUnit_det (nepMatrix G ℓ z)).mp hunit
  have hcomp := (Matrix.differentiable_det (nepMatrix G ℓ z)).hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_nepMatrix G ℓ hz hsin)
  exact hcomp.congr_deriv (Matrix.fderiv_det_apply hdet_unit (nepMatrixDeriv G ℓ z))

/-- Nonvanishing of the determinant derivative `deriv (det ∘ nepMatrix G ℓ) z` at an invertible
$\mathbf{H}(z)$ is equivalent to $\mathrm{tr}(\mathbf{H}(z)^{-1}\mathbf{H}'(z)) \neq 0$. -/
theorem deriv_det_nepMatrix_ne_zero_iff {z : ℝ} (hz : 0 < z)
    (hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0)
    (hunit : IsUnit (nepMatrix G ℓ z)) :
    deriv (fun w ↦ (nepMatrix G ℓ w).det) z ≠ 0 ↔
      ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace ≠ 0 := by
  have hdet_ne : (nepMatrix G ℓ z).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (nepMatrix G ℓ z)).mp hunit).ne_zero
  rw [(hasDerivAt_det_nepMatrix G ℓ hz hsin hunit).deriv, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdet_ne, h⟩⟩

/-- **Newton–trace iteration identity (`\eqref{eq:New_trace_iteration}`, `main.tex` line 320)**:
for $z > 0$ with $\sin(\sqrt{z}\,\ell_e) \neq 0$, $\mathbf{H}(z)$ invertible, and
$\mathrm{tr}(\mathbf{H}^{-1}(z)\mathbf{H}'(z)) \neq 0$, the scalar Newton step on
$\det \mathbf{H}(z)$ equals $z - (\mathrm{tr}(\mathbf{H}^{-1}(z)\mathbf{H}'(z)))^{-1}$. -/
theorem newtonStep_det_nepMatrix_eq_trace {z : ℝ} (hz : 0 < z)
    (hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0)
    (hunit : IsUnit (nepMatrix G ℓ z))
    (htrace : ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace ≠ 0) :
    z - (nepMatrix G ℓ z).det / deriv (fun w ↦ (nepMatrix G ℓ w).det) z =
      z - ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace⁻¹ := by
  have hdet_ne : (nepMatrix G ℓ z).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (nepMatrix G ℓ z)).mp hunit).ne_zero
  rw [(hasDerivAt_det_nepMatrix G ℓ hz hsin hunit).deriv]
  field_simp [hdet_ne, htrace]

/-- Reciprocal condition number $\kappa^{-1}(A) := (\|A\|\,\|A^{-1}\|)^{-1}$ (`main.tex`
line 662) expressed via the canonical $\ell_\infty$ operator condition number
`Matrix.linftyCondNumber`. -/
theorem inv_linftyCondNumber_eq_inv_norm_mul {n K : Type*} [NormedField K]
    [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    (A.linftyCondNumber)⁻¹ = (‖A‖ * ‖A⁻¹‖)⁻¹ := by
  rw [Matrix.linftyCondNumber_def]

/-- On every singular matrix (`A.det = 0`), the reciprocal condition number vanishes (`main.tex`
line 664). -/
theorem inv_linftyCondNumber_eq_zero_of_det_eq_zero {n K : Type*} [NormedField K]
    [Fintype n] [DecidableEq n] {A : Matrix n n K} (hA : A.det = 0) :
    (A.linftyCondNumber)⁻¹ = 0 := by
  rw [Matrix.linftyCondNumber_eq_zero_of_det_eq_zero hA, _root_.inv_zero]

/-- For any invertible matrix `A : Matrix n n ℝ` on a nonempty finite index type,
$0 < \kappa^{-1}(A) \le 1$. -/
theorem inv_linftyCondNumber_pos_le_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    0 < (A.linftyCondNumber)⁻¹ ∧ (A.linftyCondNumber)⁻¹ ≤ 1 := by
  have hone : (1 : ℝ) ≤ A.linftyCondNumber := by
    calc
      (1 : ℝ) = ‖(1 : Matrix n n ℝ)‖ := norm_one.symm
      _ = ‖A * A⁻¹‖ := by rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
      _ ≤ ‖A‖ * ‖A⁻¹‖ := norm_mul_le A A⁻¹
      _ = A.linftyCondNumber := (Matrix.linftyCondNumber_def A).symm
  have hpos : 0 < A.linftyCondNumber := lt_of_lt_of_le zero_lt_one hone
  exact ⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ hone⟩

/-- On a nonempty finite index type, `(A.linftyCondNumber)⁻¹ = 0` holds if and only if
`A.det = 0`. -/
theorem inv_linftyCondNumber_eq_zero_iff_det_eq_zero {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] (A : Matrix n n ℝ) :
    (A.linftyCondNumber)⁻¹ = 0 ↔ A.det = 0 := by
  constructor
  · intro h0
    by_contra hdet
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet)
    exact (inv_linftyCondNumber_pos_le_one hunit).1.ne' h0
  · exact inv_linftyCondNumber_eq_zero_of_det_eq_zero

/-- **Stopping-criterion characterization (`main.tex` lines 660–665)**: outside the non-vertex
Dirichlet spectrum, $\kappa^{-1}(\mathbf{H}(z)) = 0$ if and only if $z$ is a Neumann–Kirchhoff
eigenvalue of $\Gamma$. -/
theorem inv_linftyCondNumber_nepMatrix_eq_zero_iff
    [Nontrivial V] (hconn : G.Connected) (hℓ : ∀ e, 0 < ℓ e)
    {z : ℝ} (hz : 0 ≤ z)
    (hnonv : ∀ (k : ℕ) (e : { p : Sym2 V // p ∈ G.edgeSet }), z ≠ (k * Real.pi / ℓ e) ^ 2) :
    ((nepMatrix G ℓ z).linftyCondNumber)⁻¹ = 0 ↔
      IsNKEigenvalue (simpleGraphMetricGraph G ℓ hℓ) z :=
  (inv_linftyCondNumber_eq_zero_iff_det_eq_zero (nepMatrix G ℓ z)).trans
    (isNKEigenvalue_iff_det_nepMatrix_eq_zero G hconn ℓ hℓ hz hnonv).symm

/-- Away from Neumann–Kirchhoff eigenvalues (and Dirichlet resonances), the reciprocal condition
number of $\mathbf{H}(z)$ lies in $(0, 1]$. -/
theorem inv_linftyCondNumber_nepMatrix_pos_le_one_of_not_isNKEigenvalue
    [Nontrivial V] (hconn : G.Connected) (hℓ : ∀ e, 0 < ℓ e)
    {z : ℝ} (hz : 0 ≤ z)
    (hnonv : ∀ (k : ℕ) (e : { p : Sym2 V // p ∈ G.edgeSet }), z ≠ (k * Real.pi / ℓ e) ^ 2)
    (hnot : ¬ IsNKEigenvalue (simpleGraphMetricGraph G ℓ hℓ) z) :
    0 < ((nepMatrix G ℓ z).linftyCondNumber)⁻¹ ∧
      ((nepMatrix G ℓ z).linftyCondNumber)⁻¹ ≤ 1 := by
  have hdet : (nepMatrix G ℓ z).det ≠ 0 :=
    mt (isNKEigenvalue_iff_det_nepMatrix_eq_zero G hconn ℓ hℓ hz hnonv).mpr hnot
  exact inv_linftyCondNumber_pos_le_one
    ((Matrix.isUnit_iff_isUnit_det (nepMatrix G ℓ z)).mpr (Ne.isUnit hdet))

/-- **Non-vacuous Newton–trace and conditioning witness on $K_3$**: on the equilateral complete
graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`) with unit edge lengths at $z = (\pi / 2)^2$,
$\mathbf{H}(z)$ is invertible, $\mathrm{tr}(\mathbf{H}^{-1}(z)\mathbf{H}'(z)) = -3 / \pi \neq 0$,
`newtonStep_det_nepMatrix_eq_trace` holds non-vacuously, and
$0 < \kappa^{-1}(\mathbf{H}(z)) \le 1$. -/
theorem top_fin_three_newtonStep_and_cond_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let ℓ : { p : Sym2 (Fin 3) // p ∈ G.edgeSet } → ℝ := fun _ ↦ 1
    let z : ℝ := (Real.pi / 2) ^ 2
    IsUnit (nepMatrix G ℓ z) ∧
      ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace ≠ 0 ∧
      z - (nepMatrix G ℓ z).det / deriv (fun w ↦ (nepMatrix G ℓ w).det) z =
        z - ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace⁻¹ ∧
      0 < ((nepMatrix G ℓ z).linftyCondNumber)⁻¹ ∧
      ((nepMatrix G ℓ z).linftyCondNumber)⁻¹ ≤ 1 := by
  intro G ℓ z
  have hz : 0 < z := sq_pos_of_pos (by positivity)
  have hsqrt : Real.sqrt z = Real.pi / 2 := Real.sqrt_sq (by positivity)
  have hsin : ∀ e : { p : Sym2 (Fin 3) // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0 := by
    intro e
    change Real.sin (Real.sqrt z * 1) ≠ 0
    rw [mul_one, hsqrt, Real.sin_pi_div_two]
    exact one_ne_zero
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2
  have hH_entry (i j : Fin 3) : nepMatrix G ℓ z i j = if i = j then 0 else 1 := by
    by_cases hij : i = j
    · subst hij
      rw [nepMatrix_apply_self]
      simp only [↓reduceIte, neg_eq_zero]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change Real.cot (Real.sqrt z * 1) = 0
      rw [mul_one, hsqrt, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    · have hadj : G.Adj i j := hij
      rw [nepMatrix_apply_of_adj G ℓ z hadj, ite_eq_right (fun h ↦ (hij h).elim)]
      change (Real.sin (Real.sqrt z * 1))⁻¹ = 1
      rw [mul_one, hsqrt, Real.sin_pi_div_two, inv_one]
  have hHB : nepMatrix G ℓ z * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp only [hH_entry, B, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hunit : IsUnit (nepMatrix G ℓ z) := isUnit_iff_exists_inv.mpr ⟨B, hHB⟩
  have hinv : (nepMatrix G ℓ z)⁻¹ = B := Matrix.inv_eq_right_inv hHB
  have hH'_eq : nepMatrixDeriv G ℓ z = (2 / Real.pi) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [nepMatrixDeriv_apply_self]
      simp only [↓reduceIte, mul_one]
      have hcard : (G.neighborFinset i).card = 2 := by
        rw [G.card_neighborFinset_eq_degree]
        fin_cases i <;> decide
      have hterm : ∀ v ∈ (G.neighborFinset i).attach,
          (let L := ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩;
          L / (2 * Real.sqrt z * Real.sin (Real.sqrt z * L) ^ 2)) = 1 / Real.pi := by
        intro v _
        change 1 / (2 * Real.sqrt z * Real.sin (Real.sqrt z * 1) ^ 2) = 1 / Real.pi
        rw [mul_one, hsqrt, Real.sin_pi_div_two]
        field_simp [Real.pi_ne_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hcard, nsmul_eq_mul]
      ring
    · have hadj : G.Adj i j := hij
      rw [nepMatrixDeriv_apply_of_adj G ℓ z hadj, ite_eq_right (fun h ↦ (hij h).elim),
        mul_zero]
      change -(1 * Real.cos (Real.sqrt z * 1) /
        (2 * Real.sqrt z * Real.sin (Real.sqrt z * 1) ^ 2)) = 0
      rw [mul_one, hsqrt, Real.cos_pi_div_two]
      simp
  have htrace_val : ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace = -3 / Real.pi := by
    rw [hinv, hH'_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace, Fin.sum_univ_three]
    simp only [B, Matrix.diag, Matrix.of_apply, ↓reduceIte]
    ring
  have htrace : ((nepMatrix G ℓ z)⁻¹ * nepMatrixDeriv G ℓ z).trace ≠ 0 := by
    rw [htrace_val]
    exact div_ne_zero (by norm_num) Real.pi_ne_zero
  obtain ⟨hcond_pos, hcond_le⟩ := inv_linftyCondNumber_pos_le_one hunit
  exact ⟨hunit, htrace, newtonStep_det_nepMatrix_eq_trace G ℓ hz hsin hunit htrace,
    hcond_pos, hcond_le⟩

end NewtonTraceAndCondition

end Papers.arxiv_2312_09116
