module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.MetricGravity
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Metric Formalism for $\mathrm{AdS}_3$ Gravity with $T\overline{T}$-Deformed Boundary Conditions

This module formalizes Appendix A.1 of Ebert, Ferko, and Sun (`arXiv:2304.08723v3`), covering
$T\overline{T}$-deformed boundary conditions on Ba\~nados geometries, the state-dependent
coordinate transformation, stress tensor conservation and trace flow, horizon areas, and the
holographic derivation of the $T\overline{T}$ energy spectrum.

## Source correspondence
- `arxiv_v3.tex`: Appendix A.1, equations (2079)--(2294).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real

noncomputable section

private theorem mat2_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (h00 : a₁ = a₂) (h01 : b₁ = b₂)
    (h10 : c₁ = c₂) (h11 : d₁ = d₂) : !![a₁, b₁; c₁, d₁] = !![a₂, b₂; c₂, d₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private theorem mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) : !![a₁, b₁; c₁, d₁] * !![a₂, b₂; c₂, d₂] =
    !![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂; c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_transpose (a b c d : ℝ) : (!![a, b; c, d])ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_smul (r a b c d : ℝ) : r • !![a, b; c, d] =
    !![r * a, r * b; r * c, r * d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) : !![a₁, b₁; c₁, d₁] + !![a₂, b₂; c₂, d₂] =
    !![a₁ + a₂, b₁ + b₂; c₁ + c₂, d₁ + d₂] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) : !![a₁, b₁; c₁, d₁] - !![a₂, b₂; c₂, d₂] =
    !![a₁ - a₂, b₁ - b₂; c₁ - c₂, d₁ - d₂] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### 1. $T\overline{T}$-Deformed Boundary Conditions and Fefferman-Graham Expansion -/

private theorem g2_traceReversed (c L Lb : ℝ) :
    traceReversed banadosG0 (c • banadosG2 L Lb) = c • banadosG2 L Lb := by
  have htr : stressTrace banadosG0 (c • banadosG2 L Lb) = 0 := by
    rw [stressTrace_def, banadosG0_inv, banadosG2_def, mat2_smul, mat2_mul]; simp [Matrix.trace]
  rw [traceReversed_def, htr, zero_smul, sub_zero]

/-- $T\overline{T}$-deformed boundary metric in terms of Fefferman-Graham coefficients with
explicit $(G, \ell)$ and $\lambda = -4\pi G \ell \rho_c$ (eq. (2079), (2096)). -/
theorem banadosTTDeformedMetric_units {G ell : ℝ} (hG : G ≠ 0) (hell : ell ≠ 0)
    (L Lb rho_c : ℝ) :
    ttDeformedMetric banadosG0 ((1 / (8 * Real.pi * G * ell)) • banadosG2 L Lb)
        (-4 * Real.pi * G * ell * rho_c) =
      banadosG0 + rho_c • banadosG2 L Lb + rho_c ^ 2 • banadosG4 L Lb := by
  have hnz : 8 * Real.pi * G * ell ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG) hell
  rw [ttDeformedMetric_def, g2_traceReversed, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    banadosG4_eq_fg_termination, sub_eq_add_neg, ← neg_smul]
  simp only [smul_smul]
  congr 1
  · congr 1
    congr 1
    field_simp [hnz]; ring
  · congr 1
    field_simp [hnz]; ring

/-- $T\overline{T}$-deformed trace-reversed stress tensor with explicit $(G, \ell)$
(eq. (2090)). -/
theorem banadosTTDeformedTraceRev_units {G ell : ℝ} (hG : G ≠ 0) (hell : ell ≠ 0)
    (L Lb rho_c : ℝ) :
    ttDeformedTraceRev banadosG0 ((1 / (8 * Real.pi * G * ell)) • banadosG2 L Lb)
        (-4 * Real.pi * G * ell * rho_c) =
      (1 / (8 * Real.pi * G * ell)) • (banadosG2 L Lb + (2 * rho_c) • banadosG4 L Lb) := by
  have hnz : 8 * Real.pi * G * ell ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG) hell
  rw [ttDeformedTraceRev_def, g2_traceReversed, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    banadosG4_eq_fg_termination, smul_add, sub_eq_add_neg, ← neg_smul]
  simp only [smul_smul]
  congr 2
  field_simp [hnz]; ring

/-- $T\overline{T}$-deformed boundary metric in units $4\pi G\ell = 1$ with $\rho_c = -\lambda$
(eq. (2081), (2101)). -/
theorem banadosTTDeformedMetric_eq (L Lb rho_c : ℝ) :
    ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c) =
      banadosG0 + rho_c • banadosG2 L Lb + rho_c ^ 2 • banadosG4 L Lb := by
  rw [ttDeformedMetric_def, banadosSeedStress_def, g2_traceReversed, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, banadosG4_eq_fg_termination, sub_eq_add_neg, ← neg_smul]
  simp only [smul_smul]
  congr 1
  · congr 1
    congr 1
    ring
  · congr 1
    ring

/-- $T\overline{T}$-deformed trace-reversed stress tensor in units $4\pi G\ell = 1$
(eq. (2092), (2101)). -/
theorem banadosTTDeformedTraceRev_eq (L Lb rho_c : ℝ) :
    ttDeformedTraceRev banadosG0 (banadosSeedStress L Lb) (-rho_c) =
      (1 / 2 : ℝ) • (banadosG2 L Lb + (2 * rho_c) • banadosG4 L Lb) := by
  rw [ttDeformedTraceRev_def, banadosSeedStress_def, g2_traceReversed, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, banadosG4_eq_fg_termination, smul_add, sub_eq_add_neg,
    ← neg_smul]
  simp only [smul_smul]
  congr 2
  ring

/-- Cutoff interpretation: for $\rho_c \neq 0$, the deformed boundary metric equals
$\rho_c g(\rho_c)$ from the Fefferman-Graham slice (footnote on L2096). -/
theorem banadosTTDeformedMetric_eq_cutoff_slice (L Lb : ℝ) {rho_c : ℝ} (hρ : rho_c ≠ 0) :
    ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c) =
      rho_c • banadosFGSlice L Lb rho_c := by
  rw [banadosTTDeformedMetric_eq, banadosFGSlice_def, smul_add, smul_add, smul_smul, smul_smul,
    mul_one_div_cancel hρ, one_smul, sq]

/-- Explicit matrix entries of the $T\overline{T}$-deformed boundary metric (eq. (2108)). -/
theorem banadosTTDeformedMetric_matrix_eq (L Lb rho_c : ℝ) :
    ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c) =
      !![rho_c * L, (1 + rho_c ^ 2 * L * Lb) / 2;
         (1 + rho_c ^ 2 * L * Lb) / 2, rho_c * Lb] := by
  rw [banadosTTDeformedMetric_eq, banadosG0_def, banadosG2_def, banadosG4_def, mat2_smul, mat2_smul,
    mat2_add, mat2_add]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

theorem banadosTTDeformedMetric_det (L Lb rho_c : ℝ) :
    (ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c)).det =
      -(1 - rho_c ^ 2 * L * Lb) ^ 2 / 4 := by
  rw [banadosTTDeformedMetric_matrix_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem banadosTTDeformedMetric_isLorentzian {L Lb rho_c : ℝ}
    (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    IsLorentzianMatrix2 (ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c)) := by
  refine (isLorentzianMatrix2_def _).mpr ⟨?_, ?_⟩
  · rw [banadosTTDeformedMetric_matrix_eq, Matrix.IsSymm, mat2_transpose]
  · rw [banadosTTDeformedMetric_det]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hD)) (by norm_num)

/-! ### 2. State-Dependent Coordinate Transformation, Trace Flow, and Conservation -/

/-- State-dependent coordinate Jacobian $\partial(U, V) / \partial(u, v)$ (eq. (2128)). -/
def ttJacobian (L Lb rho_c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, rho_c * Lb; rho_c * L, 1]

theorem ttJacobian_def (L Lb rho_c : ℝ) :
    ttJacobian L Lb rho_c = !![1, rho_c * Lb; rho_c * L, 1] := by rfl

theorem ttJacobian_det (L Lb rho_c : ℝ) :
    (ttJacobian L Lb rho_c).det = 1 - rho_c ^ 2 * L * Lb := by
  rw [ttJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Inverse Jacobian $\partial(u, v) / \partial(U, V)$ (eq. (2140)--(2146)). -/
theorem ttJacobian_inv {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    (ttJacobian L Lb rho_c)⁻¹ =
      (1 - rho_c ^ 2 * L * Lb)⁻¹ • !![1, -(rho_c * Lb); -(rho_c * L), 1] := by
  apply Matrix.inv_eq_right_inv
  rw [ttJacobian_def, mat2_smul, mat2_mul, mat2_one]
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;> (field_simp [hD]; ring)

/-- Pullback identity $J^\top g^{(0)} J = \gamma^{(\lambda)}$ (eq. (2114)). -/
theorem banadosTT_pullback (L Lb rho_c : ℝ) :
    (ttJacobian L Lb rho_c)ᵀ * banadosG0 * ttJacobian L Lb rho_c =
      ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c) := by
  rw [banadosTTDeformedMetric_matrix_eq, ttJacobian_def, banadosG0_def, mat2_transpose, mat2_mul,
    mat2_mul]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Pushforward identity $(J^{-1})^\top \gamma^{(\lambda)} J^{-1} = g^{(0)}$ (eq. (2114)). -/
theorem banadosTT_pushforward {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ * ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c) *
        (ttJacobian L Lb rho_c)⁻¹ = banadosG0 := by
  have h1 := Matrix.mul_nonsing_inv _ (by rw [ttJacobian_det]; exact hD.isUnit)
  rw [← banadosTT_pullback L Lb rho_c, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul]

/-- Fefferman-Graham coefficient $g^{(0)}$ in $(U, V)$ coordinates (eq. (2155)). -/
theorem banadosG0_in_TTUV {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ * banadosG0 * (ttJacobian L Lb rho_c)⁻¹ =
      (1 / (1 - rho_c ^ 2 * L * Lb) ^ 2) •
        !![-(rho_c * L), (1 + rho_c ^ 2 * L * Lb) / 2;
           (1 + rho_c ^ 2 * L * Lb) / 2, -(rho_c * Lb)] := by
  rw [ttJacobian_inv hD, banadosG0_def, mat2_smul, mat2_transpose, mat2_mul, mat2_mul, mat2_smul]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hD]; ring)

/-- Fefferman-Graham coefficient $g^{(2)}$ in $(U, V)$ coordinates (eq. (2165)). -/
theorem banadosG2_in_TTUV {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ * banadosG2 L Lb * (ttJacobian L Lb rho_c)⁻¹ =
      (1 / (1 - rho_c ^ 2 * L * Lb) ^ 2) •
        !![(1 + rho_c ^ 2 * L * Lb) * L, -(2 * rho_c * L * Lb);
           -(2 * rho_c * L * Lb), (1 + rho_c ^ 2 * L * Lb) * Lb] := by
  rw [ttJacobian_inv hD, banadosG2_def, mat2_smul, mat2_transpose, mat2_mul, mat2_mul, mat2_smul]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hD]; ring)

/-- Fefferman-Graham coefficient $g^{(4)}$ in $(U, V)$ coordinates (eq. (2174)). -/
theorem banadosG4_in_TTUV {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ * banadosG4 L Lb * (ttJacobian L Lb rho_c)⁻¹ =
      ((L * Lb) / (1 - rho_c ^ 2 * L * Lb) ^ 2) •
        !![-(rho_c * L), (1 + rho_c ^ 2 * L * Lb) / 2;
           (1 + rho_c ^ 2 * L * Lb) / 2, -(rho_c * Lb)] := by
  rw [banadosG4_eq_smul, Matrix.mul_smul, Matrix.smul_mul, banadosG0_in_TTUV hD, smul_smul,
    mul_one_div]

/-- Trace-reversed deformed stress tensor in $(U, V)$ coordinates (eq. (2198)). -/
theorem ttTraceRev_in_UV {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ *
        ttDeformedTraceRev banadosG0 (banadosSeedStress L Lb) (-rho_c) *
        (ttJacobian L Lb rho_c)⁻¹ =
      (1 / (2 * (1 - rho_c ^ 2 * L * Lb))) •
        !![L, -(rho_c * L * Lb); -(rho_c * L * Lb), Lb] := by
  rw [banadosTTDeformedTraceRev_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, banadosG2_in_TTUV hD, banadosG4_in_TTUV hD,
    mat2_smul, mat2_smul, mat2_smul, mat2_add, mat2_smul, mat2_smul]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hD]; ring)

/-- Deformed stress tensor $T^{(\lambda)}_{\alpha\beta}$ in $(U, V)$ coordinates (eq. (2206)). -/
def ttDeformedStressUV (L Lb rho_c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * (1 - rho_c ^ 2 * L * Lb))) • !![L, rho_c * L * Lb; rho_c * L * Lb, Lb]

theorem ttDeformedStressUV_def (L Lb rho_c : ℝ) :
    ttDeformedStressUV L Lb rho_c =
      (1 / (2 * (1 - rho_c ^ 2 * L * Lb))) • !![L, rho_c * L * Lb; rho_c * L * Lb, Lb] := by rfl

/-- Pushforward of `ttDeformedStress` to $(U, V)$ coordinates equals `ttDeformedStressUV`
(eq. (2206)). -/
theorem ttStress_in_UV {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ((ttJacobian L Lb rho_c)⁻¹)ᵀ *
        ttDeformedStress banadosG0 (banadosSeedStress L Lb) (-rho_c) *
        (ttJacobian L Lb rho_c)⁻¹ =
      ttDeformedStressUV L Lb rho_c := by
  let gL := ttDeformedMetric banadosG0 (banadosSeedStress L Lb) (-rho_c)
  let TL := ttDeformedTraceRev banadosG0 (banadosSeedStress L Lb) (-rho_c)
  let J := ttJacobian L Lb rho_c
  have hJ : IsUnit J.det := by rw [ttJacobian_det]; exact hD.isUnit
  have hg0 : IsUnit banadosG0.det := banadosG0_isLorentzian.isUnit
  have hginv : gL⁻¹ = J⁻¹ * banadosG0⁻¹ * (J⁻¹)ᵀ := by
    apply Matrix.inv_eq_right_inv
    calc
      gL * (J⁻¹ * banadosG0⁻¹ * (J⁻¹)ᵀ)
          = (Jᵀ * banadosG0 * J) * (J⁻¹ * banadosG0⁻¹ * (J⁻¹)ᵀ) := by
              rw [banadosTT_pullback]
      _ = Jᵀ * banadosG0 * (J * J⁻¹) * banadosG0⁻¹ * (J⁻¹)ᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Jᵀ * (banadosG0 * banadosG0⁻¹) * (J⁻¹)ᵀ := by
              rw [Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = (J⁻¹ * J)ᵀ := by
              rw [Matrix.mul_nonsing_inv banadosG0 hg0, Matrix.mul_one, ← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul J hJ, Matrix.transpose_one]
  have htr : stressTrace gL TL = -(2 * rho_c * L * Lb) / (1 - rho_c ^ 2 * L * Lb) := by
    rw [stressTrace_def, hginv]
    have hcyc : (J⁻¹ * banadosG0⁻¹ * (J⁻¹)ᵀ * TL).trace =
        (banadosG0⁻¹ * ((J⁻¹)ᵀ * TL * J⁻¹)).trace := by
      rw [Matrix.mul_assoc J⁻¹ banadosG0⁻¹, Matrix.mul_assoc J⁻¹, Matrix.trace_mul_comm J⁻¹]
      simp only [Matrix.mul_assoc]
    rw [hcyc, ttTraceRev_in_UV hD, banadosG0_inv, Matrix.mul_smul, mat2_mul, Matrix.trace_smul,
      Matrix.trace_fin_two, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hD]; ring
  rw [ttDeformedStress_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    ttTraceRev_in_UV hD, banadosTT_pushforward hD, htr, ttDeformedStressUV_def, banadosG0_def,
    mat2_smul, mat2_smul, mat2_smul, mat2_sub]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> (field_simp [hD]; ring)

theorem ttDeformedStressUV_trace {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    stressTrace banadosG0 (ttDeformedStressUV L Lb rho_c) =
      2 * rho_c * L * Lb / (1 - rho_c ^ 2 * L * Lb) := by
  rw [stressTrace_def, banadosG0_inv, ttDeformedStressUV_def, Matrix.mul_smul, mat2_mul,
    Matrix.trace_smul, Matrix.trace_fin_two, smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hD]; ring

theorem ttDeformedStressUV_mixed_det {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    (banadosG0⁻¹ * ttDeformedStressUV L Lb rho_c).det = -(L * Lb) / (1 - rho_c ^ 2 * L * Lb) := by
  rw [banadosG0_inv, ttDeformedStressUV_def, Matrix.mul_smul, mat2_mul, mat2_smul,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hD]; ring

theorem ttDeformedStressUV_ttbarOperator {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    ttbarOperator banadosG0 (ttDeformedStressUV L Lb rho_c) =
      2 * L * Lb / (1 - rho_c ^ 2 * L * Lb) := by
  rw [ttbarOperator_def, stressSqTrace_def, stressTrace_def,
    fin2_trace_sq_sub_trace_sq (banadosG0⁻¹ * ttDeformedStressUV L Lb rho_c),
    ttDeformedStressUV_mixed_det hD]
  field_simp [hD]

/-- Trace flow equation for `ttDeformedStressUV` in units $4\pi G\ell = 1$ ($\lambda = -\rho_c$,
footnote on L2096 and L2209): $T^\alpha{}_\alpha = \rho_c \mathcal{O}_{T\overline{T}} =
-2\rho_c \det(g^{(0)-1} T)$. -/
theorem ttDeformedStressUV_trace_flow {L Lb rho_c : ℝ} (hD : 1 - rho_c ^ 2 * L * Lb ≠ 0) :
    stressTrace banadosG0 (ttDeformedStressUV L Lb rho_c) =
        rho_c * ttbarOperator banadosG0 (ttDeformedStressUV L Lb rho_c) ∧
      stressTrace banadosG0 (ttDeformedStressUV L Lb rho_c) =
        -2 * rho_c * (banadosG0⁻¹ * ttDeformedStressUV L Lb rho_c).det := by
  rw [ttDeformedStressUV_trace hD, ttDeformedStressUV_ttbarOperator hD,
    ttDeformedStressUV_mixed_det hD]
  refine ⟨?_, ?_⟩ <;> field_simp [hD]

private theorem hasDerivAt_ttDenom {f g : ℝ → ℝ} {df dg t rho_c : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ 2 * (1 - rho_c ^ 2 * f s * g s))
      (-2 * rho_c ^ 2 * (df * g t + f t * dg)) t := by
  have hmul : HasDerivAt (fun s ↦ rho_c ^ 2 * f s * g s)
      (rho_c ^ 2 * (df * g t + f t * dg)) t := by
    refine (((hf.const_mul (rho_c ^ 2)).mul hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  refine (((hasDerivAt_const t 1).sub hmul).const_mul 2).congr_deriv ?_
  ring

private theorem hasDerivAt_ttStressUV_00 {f g : ℝ → ℝ} {df dg t rho_c : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (hD : 1 - rho_c ^ 2 * f t * g t ≠ 0) :
    HasDerivAt (fun s ↦ ttDeformedStressUV (f s) (g s) rho_c 0 0)
      ((df * (1 - rho_c ^ 2 * f t * g t) +
        f t * (rho_c ^ 2 * (df * g t + f t * dg))) /
        (2 * (1 - rho_c ^ 2 * f t * g t) ^ 2)) t := by
  have hne : 2 * (1 - rho_c ^ 2 * f t * g t) ≠ 0 := mul_ne_zero two_ne_zero hD
  refine ((hf.div (hasDerivAt_ttDenom hf hg) hne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [ttDeformedStressUV_def, div_eq_mul_inv]; ring
  · field_simp [hD]; ring

private theorem hasDerivAt_ttStressUV_offdiag {f g : ℝ → ℝ} {df dg t rho_c : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (hD : 1 - rho_c ^ 2 * f t * g t ≠ 0) (i j : Fin 2)
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    HasDerivAt (fun s ↦ ttDeformedStressUV (f s) (g s) rho_c i j)
      ((rho_c * (df * g t + f t * dg)) / (2 * (1 - rho_c ^ 2 * f t * g t) ^ 2)) t := by
  have hnum : HasDerivAt (fun s ↦ rho_c * f s * g s)
      (rho_c * (df * g t + f t * dg)) t := by
    refine (((hf.const_mul rho_c).mul hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hne : 2 * (1 - rho_c ^ 2 * f t * g t) ≠ 0 := mul_ne_zero two_ne_zero hD
  refine ((hnum.div (hasDerivAt_ttDenom hf hg) hne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [ttDeformedStressUV_def, div_eq_mul_inv]; ring
  · field_simp [hD]; ring

private theorem hasDerivAt_ttStressUV_11 {f g : ℝ → ℝ} {df dg t rho_c : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (hD : 1 - rho_c ^ 2 * f t * g t ≠ 0) :
    HasDerivAt (fun s ↦ ttDeformedStressUV (f s) (g s) rho_c 1 1)
      ((dg * (1 - rho_c ^ 2 * f t * g t) +
        g t * (rho_c ^ 2 * (df * g t + f t * dg))) /
        (2 * (1 - rho_c ^ 2 * f t * g t) ^ 2)) t := by
  have hne : 2 * (1 - rho_c ^ 2 * f t * g t) ≠ 0 := mul_ne_zero two_ne_zero hD
  refine ((hg.div (hasDerivAt_ttDenom hf hg) hne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [ttDeformedStressUV_def, div_eq_mul_inv]; ring
  · field_simp [hD]; ring

/-- Conservation of the deformed stress tensor in $(U, V)$ coordinates:
$\partial_V T^{(\lambda)}_{UU} + \partial_U T^{(\lambda)}_{VU} = 0$ and
$\partial_V T^{(\lambda)}_{UV} + \partial_U T^{(\lambda)}_{VV} = 0$ (eq. (2212)). -/
theorem ttDeformedStressUV_conserved {u v : ℝ → ℝ → ℝ} {L Lb L' Lb' : ℝ → ℝ} {U V rho_c : ℝ}
    (hD : 1 - rho_c ^ 2 * L (u U V) * Lb (v U V) ≠ 0)
    (huV : HasDerivAt (fun V' ↦ u U V') (-(rho_c * Lb (v U V)) /
      (1 - rho_c ^ 2 * L (u U V) * Lb (v U V))) V)
    (hvV : HasDerivAt (fun V' ↦ v U V') (1 / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V))) V)
    (huU : HasDerivAt (fun U' ↦ u U' V) (1 / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V))) U)
    (hvU : HasDerivAt (fun U' ↦ v U' V) (-(rho_c * L (u U V)) /
      (1 - rho_c ^ 2 * L (u U V) * Lb (v U V))) U)
    (hL : HasDerivAt L (L' (u U V)) (u U V)) (hLb : HasDerivAt Lb (Lb' (v U V)) (v U V)) :
    ∃ dV_TUU dU_TVU dV_TUV dU_TVV : ℝ,
      HasDerivAt (fun V' ↦ ttDeformedStressUV (L (u U V')) (Lb (v U V')) rho_c 0 0) dV_TUU V ∧
      HasDerivAt (fun U' ↦ ttDeformedStressUV (L (u U' V)) (Lb (v U' V)) rho_c 1 0) dU_TVU U ∧
      dV_TUU + dU_TVU = 0 ∧
      HasDerivAt (fun V' ↦ ttDeformedStressUV (L (u U V')) (Lb (v U V')) rho_c 0 1) dV_TUV V ∧
      HasDerivAt (fun U' ↦ ttDeformedStressUV (L (u U' V)) (Lb (v U' V)) rho_c 1 1) dU_TVV U ∧
      dV_TUV + dU_TVV = 0 := by
  have hLV : HasDerivAt (fun V' ↦ L (u U V'))
      (L' (u U V) * (-(rho_c * Lb (v U V)) / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V)))) V :=
    hL.comp V huV
  have hLbV : HasDerivAt (fun V' ↦ Lb (v U V'))
      (Lb' (v U V) * (1 / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V)))) V := hLb.comp V hvV
  have hLU : HasDerivAt (fun U' ↦ L (u U' V))
      (L' (u U V) * (1 / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V)))) U := hL.comp U huU
  have hLbU : HasDerivAt (fun U' ↦ Lb (v U' V))
      (Lb' (v U V) * (-(rho_c * L (u U V)) / (1 - rho_c ^ 2 * L (u U V) * Lb (v U V)))) U :=
    hLb.comp U hvU
  refine ⟨_, _, _, _, hasDerivAt_ttStressUV_00 hLV hLbV hD,
    hasDerivAt_ttStressUV_offdiag hLU hLbU hD 1 0 (Or.inr ⟨rfl, rfl⟩), ?_,
    hasDerivAt_ttStressUV_offdiag hLV hLbV hD 0 1 (Or.inl ⟨rfl, rfl⟩),
    hasDerivAt_ttStressUV_11 hLU hLbU hD, ?_⟩ <;> (field_simp [hD]; ring)

/-! ### 3. $(T, \phi)$ Stress Tensor, Charges, and Black Hole Horizon Areas -/

/-- Deformed stress tensor in $(T, \phi)$ coordinates with $(U, V) = (\phi + T, \phi - T)$
(eq. (2218)). -/
theorem ttDeformedStressTPhi (Llam Lblam rho_c : ℝ) :
    tPhiToUVMatrixᵀ * ttDeformedStressUV Llam Lblam rho_c * tPhiToUVMatrix =
      (1 / (2 * (1 - rho_c ^ 2 * Llam * Lblam))) •
        !![Llam + Lblam - 2 * rho_c * Llam * Lblam, Llam - Lblam;
           Llam - Lblam, Llam + Lblam + 2 * rho_c * Llam * Lblam] := by
  rw [ttDeformedStressUV_def, Matrix.mul_smul, Matrix.smul_mul, tPhiToUVMatrix_def,
    mat2_transpose, mat2_mul, mat2_mul]
  congr 1
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Deformed energy $E_\lambda = \int_0^R d\phi \, T^{(\lambda)}_{TT}$ with factors of
$4\pi G \ell$ restored (eq. (2226)). -/
def ttDeformedEnergy (G ell Llam Lblam rho_c R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) *
    (tPhiToUVMatrixᵀ * ttDeformedStressUV Llam Lblam rho_c * tPhiToUVMatrix) 0 0

/-- Deformed angular momentum $J_\lambda = \int_0^R d\phi \, T^{(\lambda)}_{T\phi}$ with factors
of $4\pi G \ell$ restored (eq. (2226)). -/
def ttDeformedAngularMomentum (G ell Llam Lblam rho_c R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) *
    (tPhiToUVMatrixᵀ * ttDeformedStressUV Llam Lblam rho_c * tPhiToUVMatrix) 0 1

theorem ttDeformedEnergy_def (G ell Llam Lblam rho_c R : ℝ) :
    ttDeformedEnergy G ell Llam Lblam rho_c R =
      ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) *
        (tPhiToUVMatrixᵀ * ttDeformedStressUV Llam Lblam rho_c * tPhiToUVMatrix) 0 0 := by rfl

theorem ttDeformedAngularMomentum_def (G ell Llam Lblam rho_c R : ℝ) :
    ttDeformedAngularMomentum G ell Llam Lblam rho_c R =
      ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) *
        (tPhiToUVMatrixᵀ * ttDeformedStressUV Llam Lblam rho_c * tPhiToUVMatrix) 0 1 := by rfl

theorem ttDeformedEnergy_eq (G ell Llam Lblam rho_c R : ℝ) :
    ttDeformedEnergy G ell Llam Lblam rho_c R =
      R * (Llam + Lblam - 2 * rho_c * Llam * Lblam) /
        (8 * Real.pi * G * ell * (1 - rho_c ^ 2 * Llam * Lblam)) := by
  rw [ttDeformedEnergy_def, ttDeformedStressTPhi, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem ttDeformedAngularMomentum_eq (G ell Llam Lblam rho_c R : ℝ) :
    ttDeformedAngularMomentum G ell Llam Lblam rho_c R =
      R * (Llam - Lblam) / (8 * Real.pi * G * ell * (1 - rho_c ^ 2 * Llam * Lblam)) := by
  rw [ttDeformedAngularMomentum_def, ttDeformedStressTPhi, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem banadosFGSlice_at_horizon {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) :
    banadosFGSlice L Lb (Real.sqrt (L * Lb))⁻¹ =
      !![L, Real.sqrt (L * Lb); Real.sqrt (L * Lb), Lb] := by
  have hs := (Real.sqrt_pos.mpr (mul_pos hL hLb)).ne'
  rw [banadosFGSlice_def, banadosG4_eq_smul, smul_smul, add_right_comm, ← add_smul,
    show 1 / (Real.sqrt (L * Lb))⁻¹ + (Real.sqrt (L * Lb))⁻¹ * (L * Lb) =
        2 * Real.sqrt (L * Lb) by
      field_simp [hs]; rw [Real.sq_sqrt (mul_pos hL hLb).le]; ring,
    banadosG0_def, banadosG2_def, mat2_smul, mat2_add]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

private theorem horizon_bulk_rho_comp (ell L Lb : ℝ) {hL : 0 < L} {hLb : 0 < Lb} :
    banadosBulkMatrix ell L Lb (Real.sqrt (L * Lb))⁻¹ 0 0 = ell ^ 2 * L * Lb / 4 := by
  have hs := (Real.sqrt_pos.mpr (mul_pos hL hLb)).ne'
  rw [banadosBulkMatrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  field_simp [hs]; rw [Real.sq_sqrt (mul_pos hL hLb).le]; ring

/-- Undeformed black hole metric at the event horizon $\rho_h = (\mathcal{L}_0
\overline{\mathcal{L}}_0)^{-1/2}$ in $(\rho, T, \phi)$ coordinates (eq. (2243)). -/
theorem ttUndeformedHorizonMetric_TPhi {L0 Lb0 : ℝ} (hL0 : 0 < L0) (hLb0 : 0 < Lb0) (ell : ℝ) :
    banadosBulkMatrix ell L0 Lb0 (Real.sqrt (L0 * Lb0))⁻¹ 0 0 = ell ^ 2 * L0 * Lb0 / 4 ∧
      tPhiToUVMatrixᵀ * banadosFGSlice L0 Lb0 (Real.sqrt (L0 * Lb0))⁻¹ * tPhiToUVMatrix =
        !![(Real.sqrt L0 - Real.sqrt Lb0) ^ 2, L0 - Lb0;
           L0 - Lb0, (Real.sqrt L0 + Real.sqrt Lb0) ^ 2] := by
  refine ⟨horizon_bulk_rho_comp ell L0 Lb0 (hL := hL0) (hLb := hLb0), ?_⟩
  rw [banadosFGSlice_at_horizon hL0 hLb0, tPhiToUVMatrix_def, mat2_transpose, mat2_mul, mat2_mul,
    Real.sqrt_mul hL0.le Lb0]
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    (ring_nf; simp only [Real.sq_sqrt hL0.le, Real.sq_sqrt hLb0.le]; ring)

/-- $T\overline{T}$-deformed Fefferman-Graham boundary slice in $(U, V)$ coordinates. -/
def ttDeformedSliceUV (Llam Lblam rho_c ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((ttJacobian Llam Lblam rho_c)⁻¹)ᵀ * banadosFGSlice Llam Lblam ρ *
    (ttJacobian Llam Lblam rho_c)⁻¹

theorem ttDeformedSliceUV_def (Llam Lblam rho_c ρ : ℝ) :
    ttDeformedSliceUV Llam Lblam rho_c ρ =
      ((ttJacobian Llam Lblam rho_c)⁻¹)ᵀ * banadosFGSlice Llam Lblam ρ *
        (ttJacobian Llam Lblam rho_c)⁻¹ := by rfl

/-- $T\overline{T}$-deformed black hole metric at the event horizon
$\rho_h = (\mathcal{L}_\lambda \overline{\mathcal{L}}_\lambda)^{-1/2}$ (eq. (2255)). -/
theorem ttDeformedHorizonMetric_TPhi {Llam Lblam rho_c : ℝ} (hL : 0 < Llam) (hLb : 0 < Lblam)
    (hD : 1 - rho_c ^ 2 * Llam * Lblam ≠ 0) (ell : ℝ) :
    banadosBulkMatrix ell Llam Lblam (Real.sqrt (Llam * Lblam))⁻¹ 0 0 =
        ell ^ 2 * Llam * Lblam / 4 ∧
      tPhiToUVMatrixᵀ *
          ttDeformedSliceUV Llam Lblam rho_c (Real.sqrt (Llam * Lblam))⁻¹ * tPhiToUVMatrix =
        (1 / (1 + rho_c * Real.sqrt (Llam * Lblam)) ^ 2) •
          !![(Real.sqrt Llam - Real.sqrt Lblam) ^ 2, Llam - Lblam;
             Llam - Lblam, (Real.sqrt Llam + Real.sqrt Lblam) ^ 2] := by
  have hmul : Real.sqrt (Llam * Lblam) = Real.sqrt Llam * Real.sqrt Lblam :=
    Real.sqrt_mul hL.le Lblam
  have hfac : (1 - rho_c * Real.sqrt (Llam * Lblam)) *
      (1 + rho_c * Real.sqrt (Llam * Lblam)) = 1 - rho_c ^ 2 * Llam * Lblam := by
    linear_combination -(rho_c ^ 2 * Real.sq_sqrt (mul_pos hL hLb).le)
  have h1p : 1 + rho_c * Real.sqrt (Llam * Lblam) ≠ 0 :=
    fun h0 ↦ hD (by rw [← hfac, h0, mul_zero])
  have huv : ttDeformedSliceUV Llam Lblam rho_c (Real.sqrt (Llam * Lblam))⁻¹ =
      (1 / (1 + rho_c * Real.sqrt (Llam * Lblam)) ^ 2) •
        !![Llam, Real.sqrt (Llam * Lblam); Real.sqrt (Llam * Lblam), Lblam] := by
    rw [ttDeformedSliceUV_def, banadosFGSlice_at_horizon hL hLb, ttJacobian_inv hD, mat2_smul,
      mat2_transpose, mat2_mul, mat2_mul, mat2_smul, hmul]
    have hL2 : Real.sqrt Llam ^ 2 = Llam := Real.sq_sqrt hL.le
    have hLb2 : Real.sqrt Lblam ^ 2 = Lblam := Real.sq_sqrt hLb.le
    generalize Real.sqrt Llam = a at hL2 hmul ⊢
    generalize Real.sqrt Lblam = b at hLb2 hmul ⊢
    rw [← hL2, ← hLb2] at hD ⊢
    rw [hmul] at h1p
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      · rw [one_div, mul_comm ((1 + rho_c * (a * b)) ^ 2)⁻¹, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 2 h1p)]
        field_simp [hD]; ring
  refine ⟨horizon_bulk_rho_comp ell Llam Lblam (hL := hL) (hLb := hLb), ?_⟩
  rw [huv, Matrix.mul_smul, Matrix.smul_mul, tPhiToUVMatrix_def, mat2_transpose, mat2_mul,
    mat2_mul, hmul]
  congr 1
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    (ring_nf; simp only [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le]; ring)

/-- $T\overline{T}$-deformed black hole event horizon area $A^{(\lambda)}$ (eq. (2261)). -/
def ttDeformedHorizonArea (Llam Lblam rho_c R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R,
    Real.sqrt ((1 / (1 + rho_c * Real.sqrt (Llam * Lblam)) ^ 2) *
      (Real.sqrt Llam + Real.sqrt Lblam) ^ 2)

theorem ttDeformedHorizonArea_def (Llam Lblam rho_c R : ℝ) :
    ttDeformedHorizonArea Llam Lblam rho_c R =
      ∫ _ in (0 : ℝ)..R,
        Real.sqrt ((1 / (1 + rho_c * Real.sqrt (Llam * Lblam)) ^ 2) *
          (Real.sqrt Llam + Real.sqrt Lblam) ^ 2) := by rfl

theorem ttDeformedHorizonArea_eq_integral_metric {Llam Lblam rho_c : ℝ} (hL : 0 < Llam)
    (hLb : 0 < Lblam) (hD : 1 - rho_c ^ 2 * Llam * Lblam ≠ 0) (R : ℝ) :
    ttDeformedHorizonArea Llam Lblam rho_c R =
      ∫ _ in (0 : ℝ)..R, Real.sqrt ((tPhiToUVMatrixᵀ *
        ttDeformedSliceUV Llam Lblam rho_c (Real.sqrt (Llam * Lblam))⁻¹ * tPhiToUVMatrix) 1 1) := by
  rw [ttDeformedHorizonArea_def, (ttDeformedHorizonMetric_TPhi hL hLb hD 1).2]
  simp

theorem ttDeformedHorizonArea_eq {Llam Lblam rho_c R : ℝ}
    (hpos : 0 < 1 + rho_c * Real.sqrt (Llam * Lblam)) :
    ttDeformedHorizonArea Llam Lblam rho_c R =
      R * ((Real.sqrt Llam + Real.sqrt Lblam) / (1 + rho_c * Real.sqrt (Llam * Lblam))) := by
  have hs : 0 ≤ Real.sqrt Llam + Real.sqrt Lblam :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [ttDeformedHorizonArea_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_div, ← inv_pow, ← mul_pow, mul_comm _ (Real.sqrt Llam + Real.sqrt Lblam),
    ← div_eq_mul_inv, Real.sqrt_sq (div_nonneg hs hpos.le)]

/-! ### 4. Matching Equations and $T\overline{T}$-Deformed Energy Spectrum -/

/-- Discriminant $1 - 2\rho_c(\mathcal{L}_0 + \overline{\mathcal{L}}_0) +
\rho_c^2(\mathcal{L}_0 - \overline{\mathcal{L}}_0)^2$ under the square root in eqs.
(2276)--(2285). -/
def ttDiscriminant (L0 Lb0 rho_c : ℝ) : ℝ :=
  1 - 2 * rho_c * (L0 + Lb0) + rho_c ^ 2 * (L0 - Lb0) ^ 2

theorem ttDiscriminant_def (L0 Lb0 rho_c : ℝ) :
    ttDiscriminant L0 Lb0 rho_c =
      1 - 2 * rho_c * (L0 + Lb0) + rho_c ^ 2 * (L0 - Lb0) ^ 2 := by rfl

theorem ttDiscriminant_eq_mul {L0 Lb0 : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0) (rho_c : ℝ) :
    ttDiscriminant L0 Lb0 rho_c =
      (1 - rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2) *
        (1 - rho_c * (Real.sqrt L0 - Real.sqrt Lb0) ^ 2) := by
  rw [ttDiscriminant_def]
  conv_lhs => rw [← Real.sq_sqrt hL0, ← Real.sq_sqrt hLb0]
  ring

private theorem tt_sub_factor_pos {L0 Lb0 rho_c : ℝ}
    (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < 1 - rho_c * (Real.sqrt L0 - Real.sqrt Lb0) ^ 2 := by
  have h1 : 0 ≤ 4 * Real.sqrt L0 * Real.sqrt Lb0 :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt L0 - Real.sqrt Lb0) ^ 2 ≤ (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 := by
    linarith
  rcases le_or_gt rho_c 0 with hρ | hρ
  · have : rho_c * (Real.sqrt L0 - Real.sqrt Lb0) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hρ (sq_nonneg _)
    linarith
  · have : rho_c * (Real.sqrt L0 - Real.sqrt Lb0) ^ 2 ≤
        rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hρ.le
    linarith

theorem ttDiscriminant_pos {L0 Lb0 rho_c : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0)
    (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < ttDiscriminant L0 Lb0 rho_c := by
  rw [ttDiscriminant_eq_mul hL0 hLb0 rho_c]
  exact mul_pos (sub_pos.mpr hcut) (tt_sub_factor_pos hcut)

/-- Deformed parameter $\mathcal{L}_\lambda$ in eq. (2276). -/
def ttDeformedL (L0 Lb0 rho_c : ℝ) : ℝ :=
  (-(1 + rho_c * (L0 - Lb0)) * Real.sqrt (ttDiscriminant L0 Lb0 rho_c) +
    rho_c ^ 2 * (L0 - Lb0) ^ 2 - 2 * rho_c * Lb0 + 1) / (2 * rho_c ^ 2 * L0)

/-- Deformed parameter $\overline{\mathcal{L}}_\lambda$ in eq. (2277). -/
def ttDeformedLb (L0 Lb0 rho_c : ℝ) : ℝ :=
  (-(1 - rho_c * (L0 - Lb0)) * Real.sqrt (ttDiscriminant L0 Lb0 rho_c) +
    rho_c ^ 2 * (L0 - Lb0) ^ 2 - 2 * rho_c * L0 + 1) / (2 * rho_c ^ 2 * Lb0)

theorem ttDeformedL_def (L0 Lb0 rho_c : ℝ) :
    ttDeformedL L0 Lb0 rho_c =
      (-(1 + rho_c * (L0 - Lb0)) * Real.sqrt (ttDiscriminant L0 Lb0 rho_c) +
        rho_c ^ 2 * (L0 - Lb0) ^ 2 - 2 * rho_c * Lb0 + 1) / (2 * rho_c ^ 2 * L0) := by rfl

theorem ttDeformedLb_def (L0 Lb0 rho_c : ℝ) :
    ttDeformedLb L0 Lb0 rho_c =
      (-(1 - rho_c * (L0 - Lb0)) * Real.sqrt (ttDiscriminant L0 Lb0 rho_c) +
        rho_c ^ 2 * (L0 - Lb0) ^ 2 - 2 * rho_c * L0 + 1) / (2 * rho_c ^ 2 * Lb0) := by rfl

private theorem ttDeformedL_sq_mul {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 ≤ Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    4 * rho_c ^ 2 * L0 * ttDeformedL L0 Lb0 rho_c =
      (1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) ^ 2 := by
  have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0.le hLb0 hcut).le
  have hden : 2 * rho_c ^ 2 * L0 ≠ 0 := by positivity
  rw [ttDeformedL_def]
  generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
  conv_rhs => rw [sub_sq, hΔsq, ttDiscriminant_def]
  field_simp [hden]
  ring

private theorem ttDeformedLb_sq_mul {L0 Lb0 rho_c : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    4 * rho_c ^ 2 * Lb0 * ttDeformedLb L0 Lb0 rho_c =
      (1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) ^ 2 := by
  have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0 hLb0.le hcut).le
  have hden : 2 * rho_c ^ 2 * Lb0 ≠ 0 := by positivity
  rw [ttDeformedLb_def]
  generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
  conv_rhs => rw [sub_sq, hΔsq, ttDiscriminant_def]
  field_simp [hden]
  ring

private theorem tt_branch_sign {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 ≤ Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < (1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
      (2 * rho_c * Real.sqrt L0) := by
  have hΔpos := ttDiscriminant_pos hL0.le hLb0 hcut
  have hsΔ : 0 < Real.sqrt (ttDiscriminant L0 Lb0 rho_c) := Real.sqrt_pos.mpr hΔpos
  have hsL0 : 0 < Real.sqrt L0 := Real.sqrt_pos.mpr hL0
  have hdiff : (1 + rho_c * (L0 - Lb0)) ^ 2 - ttDiscriminant L0 Lb0 rho_c = 4 * rho_c * L0 := by
    rw [ttDiscriminant_def]; ring
  rcases hρ.lt_or_gt with hneg | hpos
  · have hlt : (1 + rho_c * (L0 - Lb0)) ^ 2 < Real.sqrt (ttDiscriminant L0 Lb0 rho_c) ^ 2 := by
      rw [Real.sq_sqrt hΔpos.le]; nlinarith
    have hnum : 1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) < 0 := by
      nlinarith
    exact div_pos_of_neg_of_neg hnum (by nlinarith)
  · have hLb_le : Lb0 ≤ (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 := by
      have : 0 ≤ Real.sqrt L0 := hsL0.le
      have : 0 ≤ Real.sqrt Lb0 := Real.sqrt_nonneg Lb0
      nlinarith [Real.sq_sqrt hLb0]
    have h1 : 0 < 1 - rho_c * Lb0 := by nlinarith
    have hpos1 : 0 < 1 + rho_c * (L0 - Lb0) := by nlinarith
    have hgt : Real.sqrt (ttDiscriminant L0 Lb0 rho_c) ^ 2 < (1 + rho_c * (L0 - Lb0)) ^ 2 := by
      rw [Real.sq_sqrt hΔpos.le]; nlinarith
    have hnum : 0 < 1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) := by
      nlinarith
    exact div_pos hnum (by positivity)

private theorem tt_branch_sign_bar {L0 Lb0 rho_c : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < (1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
      (2 * rho_c * Real.sqrt Lb0) := by
  have hcut' : rho_c * (Real.sqrt Lb0 + Real.sqrt L0) ^ 2 < 1 := by
    simpa [add_comm] using hcut
  have h := tt_branch_sign hLb0 hL0 hρ hcut'
  have heq : ttDiscriminant Lb0 L0 rho_c = ttDiscriminant L0 Lb0 rho_c := by
    rw [ttDiscriminant_def, ttDiscriminant_def]; ring
  have hnum : 1 + rho_c * (Lb0 - L0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) =
      1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) := by ring
  rw [heq, hnum] at h
  exact h

theorem ttDeformed_sqrt_L {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 ≤ Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    Real.sqrt (ttDeformedL L0 Lb0 rho_c) =
      (1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
        (2 * rho_c * Real.sqrt L0) := by
  have hpos := tt_branch_sign hL0 hLb0 hρ hcut
  have hsL : Real.sqrt L0 ≠ 0 := (Real.sqrt_pos.mpr hL0).ne'
  have hsq : ((1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
      (2 * rho_c * Real.sqrt L0)) ^ 2 = ttDeformedL L0 Lb0 rho_c := by
    have hmul := ttDeformedL_sq_mul hL0 hLb0 hρ hcut
    have hden : 4 * rho_c ^ 2 * L0 ≠ 0 := by positivity
    rw [div_pow, ← hmul]
    field_simp [hden, hsL, hρ]
    rw [Real.sq_sqrt hL0.le]; ring
  rw [← hsq, Real.sqrt_sq hpos.le]

theorem ttDeformed_sqrt_Lb {L0 Lb0 rho_c : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    Real.sqrt (ttDeformedLb L0 Lb0 rho_c) =
      (1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
        (2 * rho_c * Real.sqrt Lb0) := by
  have hpos := tt_branch_sign_bar hL0 hLb0 hρ hcut
  have hsLb : Real.sqrt Lb0 ≠ 0 := (Real.sqrt_pos.mpr hLb0).ne'
  have hsq : ((1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) /
      (2 * rho_c * Real.sqrt Lb0)) ^ 2 = ttDeformedLb L0 Lb0 rho_c := by
    have hmul := ttDeformedLb_sq_mul hL0 hLb0 hρ hcut
    have hden : 4 * rho_c ^ 2 * Lb0 ≠ 0 := by positivity
    rw [div_pow, ← hmul]
    field_simp [hden, hsLb, hρ]
    rw [Real.sq_sqrt hLb0.le]; ring
  rw [← hsq, Real.sqrt_sq hpos.le]

theorem ttDeformedL_pos {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 ≤ Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < ttDeformedL L0 Lb0 rho_c := by
  have hpos := tt_branch_sign hL0 hLb0 hρ hcut
  have hmul := ttDeformedL_sq_mul hL0 hLb0 hρ hcut
  have hne : 1 + rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hsq_pos : 0 < 4 * rho_c ^ 2 * L0 * ttDeformedL L0 Lb0 rho_c := by
    rw [hmul]; exact sq_pos_of_ne_zero hne
  exact pos_of_mul_pos_right hsq_pos (by positivity)

theorem ttDeformedLb_pos {L0 Lb0 rho_c : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < ttDeformedLb L0 Lb0 rho_c := by
  have hpos := tt_branch_sign_bar hL0 hLb0 hρ hcut
  have hmul := ttDeformedLb_sq_mul hL0 hLb0 hρ hcut
  have hne : 1 - rho_c * (L0 - Lb0) - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hsq_pos : 0 < 4 * rho_c ^ 2 * Lb0 * ttDeformedLb L0 Lb0 rho_c := by
    rw [hmul]; exact sq_pos_of_ne_zero hne
  exact pos_of_mul_pos_right hsq_pos (by positivity)

theorem ttDeformed_one_add_horizon_pos {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < 1 + rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) := by
  rcases hρ.lt_or_gt with hneg | hpos
  · let a := Real.sqrt L0; let b := Real.sqrt Lb0
    let A := 1 - rho_c * (a + b) ^ 2; let B := 1 - rho_c * (a - b) ^ 2
    have hab : 0 < a * b := mul_pos (Real.sqrt_pos.mpr hL0) (Real.sqrt_pos.mpr hLb0)
    have hA : 0 < A := sub_pos.mpr hcut
    have hB : 0 < B := tt_sub_factor_pos hcut
    have hBA : B < A := by dsimp [A, B]; nlinarith
    have hΔ : ttDiscriminant L0 Lb0 rho_c = A * B := ttDiscriminant_eq_mul hL0.le hLb0.le rho_c
    have hsqrt_lt : Real.sqrt B < Real.sqrt A := Real.sqrt_lt_sqrt hB.le hBA
    have hBsub : B - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) < 0 := by
      rw [hΔ, Real.sqrt_mul hA.le, show B - Real.sqrt A * Real.sqrt B =
        Real.sqrt B * (Real.sqrt B - Real.sqrt A) by rw [mul_sub, Real.mul_self_sqrt hB.le]; ring]
      exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hB) (sub_neg.mpr hsqrt_lt)
    have hLpos := ttDeformedL_pos hL0 hLb0.le hρ hcut
    have hLbpos := ttDeformedLb_pos hL0.le hLb0 hρ hcut
    have ha := (Real.sqrt_pos.mpr hL0).ne'; have hb := (Real.sqrt_pos.mpr hLb0).ne'
    have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0.le hLb0.le hcut).le
    have hid : 2 * rho_c * a * b *
        (1 + rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c)) =
        B - Real.sqrt (ttDiscriminant L0 Lb0 rho_c) := by
      rw [Real.sqrt_mul hLpos.le, ttDeformed_sqrt_L hL0 hLb0.le hρ hcut,
        ttDeformed_sqrt_Lb hL0.le hLb0 hρ hcut]
      dsimp [B, a, b]
      generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
      field_simp [hρ, ha, hb]
      ring_nf
      rw [Real.sq_sqrt hL0.le, Real.sq_sqrt hLb0.le, hΔsq, ttDiscriminant_def]
      ring
    have hden_neg : 2 * rho_c * a * b < 0 := by nlinarith
    exact pos_of_mul_neg_left (by rw [mul_comm, hid]; exact hBsub) hden_neg.le
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hpos.le (Real.sqrt_nonneg _))

theorem ttDeformed_one_sub_sq_pos {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c ≠ 0) (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    0 < 1 - rho_c ^ 2 * (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) := by
  have h1p := ttDeformed_one_add_horizon_pos hL0 hLb0 hρ hcut
  have hLpos := ttDeformedL_pos hL0 hLb0.le hρ hcut
  have hLbpos := ttDeformedLb_pos hL0.le hLb0 hρ hcut
  have h1m : 0 < 1 - rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) := by
    rcases hρ.lt_or_gt with hneg | hpos
    · have : rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _)
      linarith
    · let a := Real.sqrt L0; let b := Real.sqrt Lb0
      let A := 1 - rho_c * (a + b) ^ 2; let B := 1 - rho_c * (a - b) ^ 2
      have hab : 0 < a * b := mul_pos (Real.sqrt_pos.mpr hL0) (Real.sqrt_pos.mpr hLb0)
      have hA : 0 < A := sub_pos.mpr hcut
      have hB : 0 < B := tt_sub_factor_pos hcut
      have hAB : A < B := by dsimp [A, B]; nlinarith
      have hΔ : ttDiscriminant L0 Lb0 rho_c = A * B := ttDiscriminant_eq_mul hL0.le hLb0.le rho_c
      have hsubA : 0 < Real.sqrt (ttDiscriminant L0 Lb0 rho_c) - A := by
        rw [hΔ, Real.sqrt_mul hA.le, show Real.sqrt A * Real.sqrt B - A =
          Real.sqrt A * (Real.sqrt B - Real.sqrt A) by rw [mul_sub, Real.mul_self_sqrt hA.le]]
        exact mul_pos (Real.sqrt_pos.mpr hA) (sub_pos.mpr (Real.sqrt_lt_sqrt hA.le hAB))
      have ha := (Real.sqrt_pos.mpr hL0).ne'; have hb := (Real.sqrt_pos.mpr hLb0).ne'
      have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0.le hLb0.le hcut).le
      have hid : 2 * rho_c * a * b *
          (1 - rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c)) =
          Real.sqrt (ttDiscriminant L0 Lb0 rho_c) - A := by
        rw [Real.sqrt_mul hLpos.le, ttDeformed_sqrt_L hL0 hLb0.le hρ hcut,
          ttDeformed_sqrt_Lb hL0.le hLb0 hρ hcut]
        dsimp [A, a, b]
        generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
        field_simp [hρ, ha, hb]
        ring_nf
        rw [Real.sq_sqrt hL0.le, Real.sq_sqrt hLb0.le, hΔsq, ttDiscriminant_def]
        ring
      have hden_pos : 0 < 2 * rho_c * a * b := by positivity
      exact pos_of_mul_pos_right (hid ▸ hsubA) hden_pos.le
  have hsq := Real.sq_sqrt (mul_pos hLpos hLbpos).le
  rw [show 1 - rho_c ^ 2 * (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) =
      (1 - rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c)) *
        (1 + rho_c * Real.sqrt (ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c)) by
    linear_combination rho_c ^ 2 * hsq]
  exact mul_pos h1m h1p

/-- The explicit $T\overline{T}$ solution `ttDeformedL`, `ttDeformedLb` (eqs. (2276)--(2277))
satisfies both the horizon area and angular momentum matching equations (eq. (2268)). -/
theorem tt_matching {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 < Lb0) (hρ : rho_c ≠ 0)
    (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) :
    let Llam := ttDeformedL L0 Lb0 rho_c
    let Lblam := ttDeformedLb L0 Lb0 rho_c
    Real.sqrt L0 + Real.sqrt Lb0 =
        (Real.sqrt Llam + Real.sqrt Lblam) / (1 + rho_c * Real.sqrt (Llam * Lblam)) ∧
      L0 - Lb0 = (Llam - Lblam) / (1 - rho_c ^ 2 * Llam * Lblam) := by
  intro Llam Lblam
  have hLpos := ttDeformedL_pos hL0 hLb0.le hρ hcut
  have hLbpos := ttDeformedLb_pos hL0.le hLb0 hρ hcut
  have h1p := (ttDeformed_one_add_horizon_pos hL0 hLb0 hρ hcut).ne'
  have hD := (ttDeformed_one_sub_sq_pos hL0 hLb0 hρ hcut).ne'
  have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0.le hLb0.le hcut).le
  have hsL0 := (Real.sqrt_pos.mpr hL0).ne'; have hsLb0 := (Real.sqrt_pos.mpr hLb0).ne'
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff h1p, Real.sqrt_mul hLpos.le, ttDeformed_sqrt_L hL0 hLb0.le hρ hcut,
      ttDeformed_sqrt_Lb hL0.le hLb0 hρ hcut]
    generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
    field_simp [hρ, hsL0, hsLb0]
    ring_nf
    rw [Real.sq_sqrt hL0.le, Real.sq_sqrt hLb0.le, hΔsq, ttDiscriminant_def]
    ring
  · rw [show 1 - rho_c ^ 2 * Llam * Lblam = 1 - rho_c ^ 2 * (Llam * Lblam) by ring, eq_div_iff hD]
    dsimp [Llam, Lblam]
    rw [ttDeformedL_def, ttDeformedLb_def]
    generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
    field_simp [hρ, hL0.ne', hLb0.ne']
    ring_nf
    rw [hΔsq, ttDiscriminant_def]
    ring

theorem tt_matching_of_neg_rhoc {L0 Lb0 rho_c : ℝ} (hL0 : 0 < L0) (hLb0 : 0 < Lb0)
    (hρ : rho_c < 0) :
    let Llam := ttDeformedL L0 Lb0 rho_c
    let Lblam := ttDeformedLb L0 Lb0 rho_c
    Real.sqrt L0 + Real.sqrt Lb0 =
        (Real.sqrt Llam + Real.sqrt Lblam) / (1 + rho_c * Real.sqrt (Llam * Lblam)) ∧
      L0 - Lb0 = (Llam - Lblam) / (1 - rho_c ^ 2 * Llam * Lblam) :=
  tt_matching hL0 hLb0 hρ.ne
    (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hρ.le (sq_nonneg _)) one_pos)

/-- $T\overline{T}$-deformed energy in terms of $(\mathcal{L}_0, \overline{\mathcal{L}}_0)$
(eq. (2285)). -/
theorem ttDeformedEnergy_of_seed {G ell L0 Lb0 rho_c : ℝ} (hG : G ≠ 0) (hell : ell ≠ 0)
    (hL0 : 0 < L0) (hLb0 : 0 < Lb0) (hρ : rho_c ≠ 0)
    (hcut : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1) (R : ℝ) :
    ttDeformedEnergy G ell (ttDeformedL L0 Lb0 rho_c) (ttDeformedLb L0 Lb0 rho_c) rho_c R =
      (R / (8 * Real.pi * G * ell * rho_c)) *
        (1 - Real.sqrt (ttDiscriminant L0 Lb0 rho_c)) := by
  have hD := (ttDeformed_one_sub_sq_pos hL0 hLb0 hρ hcut).ne'
  have hD' : 1 - rho_c ^ 2 * ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c ≠ 0 := by
    convert hD using 2; ring
  have h8 : 8 * Real.pi * G * ell ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG) hell
  have hden1 : 8 * Real.pi * G * ell *
      (1 - rho_c ^ 2 * ttDeformedL L0 Lb0 rho_c * ttDeformedLb L0 Lb0 rho_c) ≠ 0 :=
    mul_ne_zero h8 hD'
  have hden2 : 8 * Real.pi * G * ell * rho_c ≠ 0 := mul_ne_zero h8 hρ
  have hΔsq := Real.sq_sqrt (ttDiscriminant_pos hL0.le hLb0.le hcut).le
  rw [ttDeformedEnergy_eq, div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
  rw [ttDeformedL_def, ttDeformedLb_def]
  generalize Real.sqrt (ttDiscriminant L0 Lb0 rho_c) = s at hΔsq ⊢
  field_simp [hρ, hL0.ne', hLb0.ne']
  ring_nf
  have hs3 : s ^ 3 = s * ttDiscriminant L0 Lb0 rho_c := by
    rw [show s ^ 3 = s ^ 2 * s by ring, hΔsq]; ring
  simp only [hs3, hΔsq, ttDiscriminant_def]
  ring

/-- Holographic derivation of the finite-volume $T\overline{T}$ energy spectrum (eq. (2286)):
$E_\lambda = \frac{R}{2\lambda} \left( \sqrt{1 + \frac{4\lambda E_0}{R} +
\frac{4\lambda^2 P_0^2}{R^2}} - 1 \right)$. -/
theorem tt_energy_spectrum {G ell R E0 P0 lam : ℝ} (hG : 0 < G) (hell : 0 < ell) (hR : 0 < R)
    (hEP : |P0| < E0) (hlam : lam ≠ 0)
    (hcut : -2 * lam * (E0 + Real.sqrt (E0 ^ 2 - P0 ^ 2)) < R) :
    let L0 := (4 * Real.pi * G * ell / R) * (E0 + P0)
    let Lb0 := (4 * Real.pi * G * ell / R) * (E0 - P0)
    let rho_c := -lam / (4 * Real.pi * G * ell)
    ttDeformedEnergy G ell (ttDeformedL L0 Lb0 rho_c) (ttDeformedLb L0 Lb0 rho_c) rho_c R =
      (R / (2 * lam)) *
        (Real.sqrt (1 + 4 * lam * E0 / R + 4 * lam ^ 2 * P0 ^ 2 / R ^ 2) - 1) := by
  intro L0 Lb0 rho_c
  have hcp : 0 < 4 * Real.pi * G * ell / R := by positivity
  obtain ⟨h1, h2⟩ := abs_lt.mp hEP
  have hL0 : 0 < L0 := mul_pos hcp (by linarith)
  have hLb0 : 0 < Lb0 := mul_pos hcp (by linarith)
  have hρ : rho_c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlam) (by positivity)
  have hsq_sum : (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 =
      (4 * Real.pi * G * ell / R) * (2 * E0 + 2 * Real.sqrt (E0 ^ 2 - P0 ^ 2)) := by
    dsimp [L0, Lb0]
    rw [Real.sqrt_mul hcp.le, Real.sqrt_mul hcp.le, ← mul_add, mul_pow,
      Real.sq_sqrt hcp.le, add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      mul_assoc 2 (Real.sqrt _) (Real.sqrt _), ← Real.sqrt_mul (by linarith)]
    congr 1; ring_nf
  have hcut' : rho_c * (Real.sqrt L0 + Real.sqrt Lb0) ^ 2 < 1 := by
    rw [hsq_sum]
    dsimp [rho_c]
    have h4 : 4 * Real.pi * G * ell ≠ 0 := by positivity
    rw [show (-lam / (4 * Real.pi * G * ell)) *
        ((4 * Real.pi * G * ell / R) * (2 * E0 + 2 * Real.sqrt (E0 ^ 2 - P0 ^ 2))) =
        (-2 * lam * (E0 + Real.sqrt (E0 ^ 2 - P0 ^ 2))) / R by field_simp [h4]]
    exact (div_lt_one hR).mpr hcut
  have hdisc : ttDiscriminant L0 Lb0 rho_c =
      1 + 4 * lam * E0 / R + 4 * lam ^ 2 * P0 ^ 2 / R ^ 2 := by
    rw [ttDiscriminant_def]
    dsimp [L0, Lb0, rho_c]
    field_simp [hG.ne', hell.ne', Real.pi_ne_zero, hR.ne']
    ring
  rw [ttDeformedEnergy_of_seed hG.ne' hell.ne' hL0 hLb0 hρ hcut' R, hdisc]
  dsimp [rho_c]
  field_simp [hG.ne', hell.ne', Real.pi_ne_zero, hlam]
  ring

theorem tt_energy_spectrum_of_pos_lam {G ell R E0 P0 lam : ℝ} (hG : 0 < G) (hell : 0 < ell)
    (hR : 0 < R) (hEP : |P0| < E0) (hlam : 0 < lam) :
    let L0 := (4 * Real.pi * G * ell / R) * (E0 + P0)
    let Lb0 := (4 * Real.pi * G * ell / R) * (E0 - P0)
    let rho_c := -lam / (4 * Real.pi * G * ell)
    ttDeformedEnergy G ell (ttDeformedL L0 Lb0 rho_c) (ttDeformedLb L0 Lb0 rho_c) rho_c R =
      (R / (2 * lam)) *
        (Real.sqrt (1 + 4 * lam * E0 / R + 4 * lam ^ 2 * P0 ^ 2 / R ^ 2) - 1) := by
  obtain ⟨_, _⟩ := abs_lt.mp hEP
  have hnn : 0 ≤ E0 + Real.sqrt (E0 ^ 2 - P0 ^ 2) :=
    add_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hneg : -2 * lam * (E0 + Real.sqrt (E0 ^ 2 - P0 ^ 2)) ≤ 0 := by nlinarith
  exact tt_energy_spectrum hG hell hR hEP hlam.ne' (lt_of_le_of_lt hneg hR)

end

end Papers.arxiv_2304_08723
