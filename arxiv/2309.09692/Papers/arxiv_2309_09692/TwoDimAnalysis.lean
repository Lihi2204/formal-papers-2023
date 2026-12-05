module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09692.Defs
public import Papers.arxiv_2309_09692.TwoDimSolutions
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Analysis: ODE Bridges, Equilibrium Linearization, and Free-Boundary Extraction

This module extends `Papers.arxiv_2309_09692.TwoDimSolutions` by formalizing the analytic
bridges in Section 4.2 of Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact Solutions
to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates* (`arXiv:2309.09692v1`):

* Section 4.2.1 Case 1 ODE reduction bridge (`main.tex:497-510`), showing that any smooth
  solution of the Case 1 ODE system `case1ODEField` annihilates the time derivatives of all four
  Wronskian Cauchy-invariant equations.
* Section 4.2.1 Gerstner equilibrium $5 \times 5$ Jacobian, characteristic polynomial,
  unique stability threshold $\alpha = (6 - \sqrt{33})^{1/4} \in (0, 1)$, and purely imaginary
  eigenvalue factorization (`main.tex:541`).
* Section 4.2.1 Eq. (4.3) harmonic extraction from the free-boundary condition
  $\langle \nabla p, \beta'\rangle = 0$ to $G(z)^T \beta' = 0$ and the full obstruction theorem
  (`main.tex:590-624`).
* Section 4.2.2 Case 2 separated Cauchy invariant and $b_{11} = y'$ ODE reduction bridge
  (`main.tex:641-650`).
* Section 4.2.3 Case 3 separated Cauchy invariant and Wronskian ODE bridge (`main.tex:686-692`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_09692
open Matrix BigOperators

/-! ### Local calculus and matrix helpers -/

private lemma fin2_zero_ne_one' : ¬((0 : Fin 2) = 1) := by decide
private lemma fin2_one_ne_zero' : ¬((1 : Fin 2) = 0) := by decide

private lemma mat2x4_00' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 0 = a0 := rfl
private lemma mat2x4_01' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 1 = a1 := rfl
private lemma mat2x4_02' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 2 = a2 := rfl
private lemma mat2x4_03' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 3 = a3 := rfl
private lemma mat2x4_10' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 0 = b0 := rfl
private lemma mat2x4_11' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 1 = b1 := rfl
private lemma mat2x4_12' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 2 = b2 := rfl
private lemma mat2x4_13' (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 3 = b3 := rfl

private lemma hasDerivAt_congr' {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hfg : ∀ s, g s = f s) (hfg' : g' = f') : HasDerivAt g g' t := by
  rw [show g = f from funext hfg, hfg']; exact hf

private lemma hasDerivAt_pow_comp' {f : ℝ → ℝ} {f' : ℝ} (n : ℕ) {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ n) ((n : ℝ) * (f t) ^ (n - 1) * f') t := by
  convert hf.pow n using 1

private lemma hasDerivAt_one_div' {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ 1 / f s) (-deriv f t / (f t) ^ 2) t := by
  have heq : (fun s ↦ 1 / f s) = fun s ↦ (f s)⁻¹ := funext fun s ↦ one_div (f s)
  rw [heq]; exact hf.hasDerivAt.inv hft

private lemma differentiableAt_coord' {n : ℕ} (i : Fin n) (z : Fin n → ℝ) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) z := (hasFDerivAt_apply i z).differentiableAt

private lemma differentiableAt_comp_coord' {n : ℕ} (i : Fin n) {f : ℝ → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (z i)) : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ f (w i)) z :=
  hf.comp z (differentiableAt_coord' i z)

private lemma partialDeriv_comp_zero' {f : ℝ → ℝ} {z : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (z 0)) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ f (w 0)) z = deriv f (z 0) ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ f (w 0)) z = 0 :=
  ⟨by rw [partialDeriv_comp_coord 0 0 hf]; simp, by rw [partialDeriv_comp_coord 1 0 hf]; simp⟩

private lemma partialDeriv_comp_one' {f : ℝ → ℝ} {z : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (z 1)) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ f (w 1)) z = 0 ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ f (w 1)) z = deriv f (z 1) :=
  ⟨by rw [partialDeriv_comp_coord 0 1 hf]; simp, by rw [partialDeriv_comp_coord 1 1 hf]; simp⟩

private lemma partialDeriv_linear_one' (c : ℝ) (z : Fin 2 → ℝ) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ c * w 1) z = 0 ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ c * w 1) z = c :=
  ⟨by rw [partialDeriv_const_mul 0 c (differentiableAt_coord' 1 z), partialDeriv_id_apply]; simp,
   by rw [partialDeriv_const_mul 1 c (differentiableAt_coord' 1 z), partialDeriv_id_apply]; simp⟩

private lemma partialDeriv_linear_comb (c₁ c₂ : ℝ) (z : Fin 2 → ℝ) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ c₁ * w 0 + c₂ * w 1) z = c₁ ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ c₁ * w 0 + c₂ * w 1) z = c₂ := by
  have h0 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ c₁ * w 0) z :=
    (differentiableAt_coord' 0 z).const_mul c₁
  have h1 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ c₂ * w 1) z :=
    (differentiableAt_coord' 1 z).const_mul c₂
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_add 0 h0 h1, partialDeriv_const_mul 0 c₁ (differentiableAt_coord' 0 z),
      partialDeriv_const_mul 0 c₂ (differentiableAt_coord' 1 z), partialDeriv_id_apply,
      partialDeriv_id_apply]
    simp
  · rw [partialDeriv_add 1 h0 h1, partialDeriv_const_mul 1 c₁ (differentiableAt_coord' 0 z),
      partialDeriv_const_mul 1 c₂ (differentiableAt_coord' 1 z), partialDeriv_id_apply,
      partialDeriv_id_apply]
    simp

private lemma spatialMinor2D_apply' {m : ℕ} (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 2 → ℝ) :
    spatialMinor2D v i j z =
      partialDeriv 0 (fun w ↦ v w i) z * partialDeriv 1 (fun w ↦ v w j) z -
        partialDeriv 1 (fun w ↦ v w i) z * partialDeriv 0 (fun w ↦ v w j) z := by
  rw [spatialMinor2D_def, det2Vec_def, spatialGrad_apply, spatialGrad_apply,
    spatialGrad_apply, spatialGrad_apply]

private lemma columnWronskian_fin_two' {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ) :
    columnWronskian A i j t =
      (deriv (fun s ↦ A s 0 i) t * A t 0 j + deriv (fun s ↦ A s 1 i) t * A t 1 j) -
        (deriv (fun s ↦ A s 0 j) t * A t 0 i + deriv (fun s ↦ A s 1 j) t * A t 1 i) := by
  rw [columnWronskian_def, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [matrixCol_apply, matrixTimeDeriv_apply]

private lemma separatedCauchy2D_fin_four' (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedCauchy2D A v ρ y z t =
      (columnWronskian A 0 1 t * spatialMinor2D v 0 1 z +
        columnWronskian A 0 2 t * spatialMinor2D v 0 2 z +
        columnWronskian A 0 3 t * spatialMinor2D v 0 3 z +
        columnWronskian A 1 2 t * spatialMinor2D v 1 2 z +
        columnWronskian A 1 3 t * spatialMinor2D v 1 3 z +
        columnWronskian A 2 3 t * spatialMinor2D v 2 3 z) +
      (y 0 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 0) z) +
        y 1 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 1) z) +
        y 2 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 2) z) +
        y 3 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 3) z)) := by
  rw [separatedCauchy2D_def]
  simp only [Fin.sum_univ_four, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

private lemma partialDeriv_eq_of_hasDerivAt_line {n : ℕ} (j : Fin n)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun h : ℝ ↦ f (x + h • stdBasisVec n j)) d 0) :
    partialDeriv j f x = d := by
  have hline : HasDerivAt (fun h : ℝ ↦ x + h • stdBasisVec n j) (stdBasisVec n j) 0 := by
    have hsmul : HasDerivAt (fun h : ℝ ↦ h • stdBasisVec n j) ((1 : ℝ) • stdBasisVec n j) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (stdBasisVec n j)
    simpa using hsmul.const_add x
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (x + h • stdBasisVec n j))
      (fderiv ℝ f x (stdBasisVec n j)) 0 := by
    have h0 : x + (0 : ℝ) • stdBasisVec n j = x := by simp
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • stdBasisVec n j) := by
      rw [h0]; exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  rw [partialDeriv_def]
  exact hcomp.unique hd

/-! ### Section 1: Case 1 ODE reduction bridge (`main.tex:497-510`) -/

/-- Autonomous vector field $F_{c_0} : \mathbb{R}^5 \to \mathbb{R}^5$ for the Case 1 ODE system
with state $x = (b_{11}, b_{12}, s, \theta_0, \theta)$ (`main.tex:504-509`). -/
noncomputable def case1ODEField (c₀ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-(c₀ * x 0 * x 1 * Real.cos (x 4) + 2 * x 1 * (x 2) ^ 2 + c₀ * Real.sin (x 4)) / (4 * x 2),
    (c₀ * (x 0) ^ 2 * x 1 * Real.sin (x 4) -
      c₀ * (x 0) ^ 3 * (x 1) ^ 2 * Real.cos (x 4) -
      2 * c₀ * x 0 * Real.cos (x 4) + 2 * ((x 0) ^ 4 - 1) * (x 2) ^ 2) /
      (4 * (x 0) ^ 3 * x 2),
    c₀ * (x 0 * x 1 * Real.cos (x 4) - Real.sin (x 4)) / (2 * x 0),
    (2 * c₀ ^ 2 * (x 0) ^ 2 * x 1 * (Real.sin (x 4)) ^ 2 +
      c₀ ^ 2 * (x 0) ^ 2 * x 1 - 8 * x 1 * (x 2) ^ 4 +
      (4 * c₀ * (x 0) ^ 3 * x 1 * x 2 * x 3 - 10 * c₀ * x 0 * x 1 * (x 2) ^ 2) * Real.cos (x 4) +
      (4 * c₀ * (x 0) ^ 2 * x 2 * x 3 + 2 * (3 * c₀ * (x 0) ^ 4 - c₀) * (x 2) ^ 2 -
        (3 * c₀ ^ 2 * (x 0) ^ 3 * (x 1) ^ 2 + 5 * c₀ ^ 2 * x 0) * Real.cos (x 4)) *
        Real.sin (x 4)) / (16 * (x 0) ^ 3 * (x 2) ^ 2),
    x 3]

lemma case1ODEField_def (c₀ : ℝ) (x : Fin 5 → ℝ) :
    case1ODEField c₀ x =
      ![-(c₀ * x 0 * x 1 * Real.cos (x 4) + 2 * x 1 * (x 2) ^ 2 + c₀ * Real.sin (x 4)) / (4 * x 2),
        (c₀ * (x 0) ^ 2 * x 1 * Real.sin (x 4) -
          c₀ * (x 0) ^ 3 * (x 1) ^ 2 * Real.cos (x 4) -
          2 * c₀ * x 0 * Real.cos (x 4) + 2 * ((x 0) ^ 4 - 1) * (x 2) ^ 2) /
          (4 * (x 0) ^ 3 * x 2),
        c₀ * (x 0 * x 1 * Real.cos (x 4) - Real.sin (x 4)) / (2 * x 0),
        (2 * c₀ ^ 2 * (x 0) ^ 2 * x 1 * (Real.sin (x 4)) ^ 2 +
          c₀ ^ 2 * (x 0) ^ 2 * x 1 - 8 * x 1 * (x 2) ^ 4 +
          (4 * c₀ * (x 0) ^ 3 * x 1 * x 2 * x 3 - 10 * c₀ * x 0 * x 1 * (x 2) ^ 2) *
            Real.cos (x 4) +
          (4 * c₀ * (x 0) ^ 2 * x 2 * x 3 + 2 * (3 * c₀ * (x 0) ^ 4 - c₀) * (x 2) ^ 2 -
            (3 * c₀ ^ 2 * (x 0) ^ 3 * (x 1) ^ 2 + 5 * c₀ ^ 2 * x 0) * Real.cos (x 4)) *
            Real.sin (x 4)) / (16 * (x 0) ^ 3 * (x 2) ^ 2),
        x 3] := by rfl

/-- First-order ODE system for $(b_{11}, b_{12}, s, \theta_0, \theta)$ matching `main.tex:504-509`
expressed directly via `case1ODEField`. -/
def SatisfiesCase1ODEField (c₀ : ℝ) (b₁₁ b₁₂ s θ₀ θ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv b₁₁ t = case1ODEField c₀ ![b₁₁ t, b₁₂ t, s t, θ₀ t, θ t] 0 ∧
  deriv b₁₂ t = case1ODEField c₀ ![b₁₁ t, b₁₂ t, s t, θ₀ t, θ t] 1 ∧
  deriv s t = case1ODEField c₀ ![b₁₁ t, b₁₂ t, s t, θ₀ t, θ t] 2 ∧
  deriv θ₀ t = case1ODEField c₀ ![b₁₁ t, b₁₂ t, s t, θ₀ t, θ t] 3 ∧
  deriv θ t = case1ODEField c₀ ![b₁₁ t, b₁₂ t, s t, θ₀ t, θ t] 4

@[simp]
lemma satisfiesCase1ODEField_iff (c₀ : ℝ) (b₁₁ b₁₂ s θ₀ θ : ℝ → ℝ) (t : ℝ) :
    SatisfiesCase1ODEField c₀ b₁₁ b₁₂ s θ₀ θ t ↔
      deriv b₁₁ t = -(c₀ * b₁₁ t * b₁₂ t * Real.cos (θ t) + 2 * b₁₂ t * (s t) ^ 2 +
          c₀ * Real.sin (θ t)) / (4 * s t) ∧
      deriv b₁₂ t = (c₀ * (b₁₁ t) ^ 2 * b₁₂ t * Real.sin (θ t) -
          c₀ * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 * Real.cos (θ t) - 2 * c₀ * b₁₁ t * Real.cos (θ t) +
          2 * ((b₁₁ t) ^ 4 - 1) * (s t) ^ 2) / (4 * (b₁₁ t) ^ 3 * s t) ∧
      deriv s t = c₀ * (b₁₁ t * b₁₂ t * Real.cos (θ t) - Real.sin (θ t)) / (2 * b₁₁ t) ∧
      deriv θ₀ t = (2 * c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t * (Real.sin (θ t)) ^ 2 +
          c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t - 8 * b₁₂ t * (s t) ^ 4 +
          (4 * c₀ * (b₁₁ t) ^ 3 * b₁₂ t * s t * θ₀ t -
            10 * c₀ * b₁₁ t * b₁₂ t * (s t) ^ 2) * Real.cos (θ t) +
          (4 * c₀ * (b₁₁ t) ^ 2 * s t * θ₀ t + 2 * (3 * c₀ * (b₁₁ t) ^ 4 - c₀) * (s t) ^ 2 -
            (3 * c₀ ^ 2 * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 + 5 * c₀ ^ 2 * b₁₁ t) *
              Real.cos (θ t)) * Real.sin (θ t)) / (16 * (b₁₁ t) ^ 3 * (s t) ^ 2) ∧
      deriv θ t = θ₀ t := by
  rfl

/-- `SatisfiesCase1ODESystem` (from `TwoDimSolutions.lean`) is equivalent to
`SatisfiesCase1ODEField` (`main.tex:504-509`). -/
theorem satisfiesCase1ODESystem_iff_field (c₀ : ℝ) (b₁₁ b₁₂ s θ₀ θ : ℝ → ℝ) (t : ℝ) :
    SatisfiesCase1ODESystem c₀ b₁₁ b₁₂ s θ₀ θ t ↔
      SatisfiesCase1ODEField c₀ b₁₁ b₁₂ s θ₀ θ t := by
  rw [satisfiesCase1ODESystem_iff, satisfiesCase1ODEField_iff]

/-- Along any smooth solution `(b₁₁, b₁₂, s, θ₀, θ)` of the Case 1 ODE system (`main.tex:504-509`)
with `μ' = s`, `b₁₁ ≠ 0`, `s ≠ 0`, and antiderivatives `y₁, y₃, y₄` of row 2 of `matrix2DCase1`,
the time derivatives of all four Wronskian Cauchy-invariant equations (`main.tex:497-500`)
vanish. -/
theorem case1_ode_implies_wronskian_deriv_zero (c₀ t : ℝ)
    (b₁₁ b₁₂ s θ₀ θ μ y₁ y₃ y₄ : ℝ → ℝ)
    (hb_ne : b₁₁ t ≠ 0) (hs_ne : s t ≠ 0)
    (hode : ∀ᶠ τ in nhds t, SatisfiesCase1ODEField c₀ b₁₁ b₁₂ s θ₀ θ τ)
    (hμ' : ∀ᶠ τ in nhds t, HasDerivAt μ (s τ) τ)
    (hdiff : ∀ᶠ τ in nhds t,
      DifferentiableAt ℝ b₁₁ τ ∧ DifferentiableAt ℝ b₁₂ τ ∧ DifferentiableAt ℝ θ τ)
    (hs : DifferentiableAt ℝ s t) (hθ₀ : DifferentiableAt ℝ θ₀ t)
    (hy₁ : HasDerivAt y₁ (matrix2DCase1 θ b₁₁ b₁₂ μ t 1 0) t)
    (hy₃ : HasDerivAt y₃ (matrix2DCase1 θ b₁₁ b₁₂ μ t 1 2) t)
    (hy₄ : HasDerivAt y₄ (matrix2DCase1 θ b₁₁ b₁₂ μ t 1 3) t) :
    let A := matrix2DCase1 θ b₁₁ b₁₂ μ
    deriv (fun τ ↦ columnWronskian A 0 1 τ - c₀ * y₁ τ) t = 0 ∧
    deriv (fun τ ↦ columnWronskian A 2 3 τ) t = 0 ∧
    deriv (fun τ ↦ columnWronskian A 0 2 τ - columnWronskian A 1 3 τ - c₀ * y₄ τ) t = 0 ∧
    deriv (fun τ ↦ columnWronskian A 0 3 τ + columnWronskian A 1 2 τ + c₀ * y₃ τ) t = 0 := by
  intro A
  obtain ⟨hb₁₁_t, hb₁₂_t, hθ_t⟩ := hdiff.self_of_nhds
  obtain ⟨hb₁₁_ode, hb₁₂_ode, hs_ode, hθ₀_ode, hθ_ode⟩ :=
    (satisfiesCase1ODEField_iff c₀ b₁₁ b₁₂ s θ₀ θ t).mp hode.self_of_nhds
  have hμ_t : HasDerivAt μ (s t) t := hμ'.self_of_nhds
  have hb_near : ∀ᶠ τ in nhds t, b₁₁ τ ≠ 0 :=
    hb₁₁_t.continuousAt.eventually_ne hb_ne
  have hs_near : ∀ᶠ τ in nhds t, s τ ≠ 0 :=
    hs.continuousAt.eventually_ne hs_ne
  -- Row-2 entries of `matrix2DCase1` at `t`
  have ha10 : matrix2DCase1 θ b₁₁ b₁₂ μ t 1 0 = Real.sin (θ t) * b₁₁ t := by
    simp only [matrix2DCase1_def, Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_one_zero,
      rotMatrix2D_one_one, mat2x4_00', mat2x4_10']; ring
  have ha12 : matrix2DCase1 θ b₁₁ b₁₂ μ t 1 2 =
      Real.sin (θ t) * (Real.cos (μ t) * b₁₁ t + Real.sin (μ t) * b₁₂ t) +
      Real.cos (θ t) * (Real.sin (μ t) / b₁₁ t) := by
    simp only [matrix2DCase1_def, Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_one_zero,
      rotMatrix2D_one_one, mat2x4_02', mat2x4_12']
  have ha13 : matrix2DCase1 θ b₁₁ b₁₂ μ t 1 3 =
      Real.sin (θ t) * (Real.cos (μ t) * b₁₂ t - Real.sin (μ t) * b₁₁ t) +
      Real.cos (θ t) * (Real.cos (μ t) / b₁₁ t) := by
    simp only [matrix2DCase1_def, Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_one_zero,
      rotMatrix2D_one_one, mat2x4_03', mat2x4_13']
  -- Common derivatives at `t`
  have hdb₁₁ := hb₁₁_t.hasDerivAt
  have hdb₁₂ := hb₁₂_t.hasDerivAt
  have hds := hs.hasDerivAt
  have hdθ₀ := hθ₀.hasDerivAt
  have hdθ := hθ_t.hasDerivAt
  have hsinθ : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hdθ
  have hcosθ : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hdθ
  have hsinμ : HasDerivAt (fun τ ↦ Real.sin (μ τ)) (Real.cos (μ t) * s t) t :=
    (Real.hasDerivAt_sin (μ t)).comp t hμ_t
  have hcosμ : HasDerivAt (fun τ ↦ Real.cos (μ τ)) (-Real.sin (μ t) * s t) t :=
    (Real.hasDerivAt_cos (μ t)).comp t hμ_t
  have hb₁₁sq : HasDerivAt (fun τ ↦ (b₁₁ τ) ^ 2) (2 * b₁₁ t * deriv b₁₁ t) t :=
    hasDerivAt_congr' (hasDerivAt_pow_comp' 2 hdb₁₁) (fun _ ↦ rfl) (by push_cast; ring)
  have hb₁₂sq : HasDerivAt (fun τ ↦ (b₁₂ τ) ^ 2) (2 * b₁₂ t * deriv b₁₂ t) t :=
    hasDerivAt_congr' (hasDerivAt_pow_comp' 2 hdb₁₂) (fun _ ↦ rfl) (by push_cast; ring)
  have hinv_b₁₁sq : HasDerivAt (fun τ ↦ 1 / (b₁₁ τ) ^ 2)
      (-(2 * b₁₁ t * deriv b₁₁ t) / ((b₁₁ t) ^ 2) ^ 2) t :=
    hasDerivAt_congr' (hasDerivAt_one_div' hb₁₁sq.differentiableAt (pow_ne_zero 2 hb_ne))
      (fun _ ↦ rfl) (by rw [hb₁₁sq.deriv])
  -- Helper: algebraic simplification of `E₁` without `y₁` on `nhds t`
  let F₁ : ℝ → ℝ := fun τ ↦
    2 * θ₀ τ - (b₁₁ τ) ^ 2 * s τ / 2 - (b₁₂ τ) ^ 2 * s τ / 2 -
      b₁₂ τ * c₀ * Real.sin (θ τ) / (2 * s τ) +
      c₀ * Real.cos (θ τ) / (2 * b₁₁ τ * s τ) + s τ / (2 * (b₁₁ τ) ^ 2)
  have hE1_near : (fun τ ↦ columnWronskian A 0 1 τ - c₀ * y₁ τ) =ᶠ[nhds t]
      fun τ ↦ F₁ τ - c₀ * y₁ τ := by
    filter_upwards [hode, hμ', hdiff, hb_near, hs_near] with τ hodeτ hμτ hdiffτ hbτ hsτ
    obtain ⟨hb1, hb2, _, _, hth⟩ :=
      (satisfiesCase1ODEField_iff c₀ b₁₁ b₁₂ s θ₀ θ τ).mp hodeτ
    have hw := (case1_wronskian_identities θ b₁₁ b₁₂ μ c₀ (fun _ ↦ y₁) τ
      hbτ hdiffτ.2.2 hdiffτ.1 hdiffτ.2.1 hμτ.differentiableAt).1
    rw [hw, hth, hb1, hb2]
    dsimp only [F₁]; field_simp; ring
  have hdF₁ : HasDerivAt F₁ (c₀ * (Real.sin (θ t) * b₁₁ t)) t := by
    have ht1 : HasDerivAt (fun τ ↦ 2 * θ₀ τ) (2 * deriv θ₀ t) t := hdθ₀.const_mul 2
    have ht2 : HasDerivAt (fun τ ↦ (b₁₁ τ) ^ 2 * s τ / 2)
        (((2 * b₁₁ t * deriv b₁₁ t) * s t + (b₁₁ t) ^ 2 * deriv s t) / 2) t :=
      (hb₁₁sq.mul hds).div_const 2
    have ht3 : HasDerivAt (fun τ ↦ (b₁₂ τ) ^ 2 * s τ / 2)
        (((2 * b₁₂ t * deriv b₁₂ t) * s t + (b₁₂ t) ^ 2 * deriv s t) / 2) t :=
      (hb₁₂sq.mul hds).div_const 2
    have ht4 : HasDerivAt (fun τ ↦ b₁₂ τ * c₀ * Real.sin (θ τ) / (2 * s τ)) _ t :=
      ((hdb₁₂.mul_const c₀).mul hsinθ).div (hds.const_mul 2) (mul_ne_zero two_ne_zero hs_ne)
    have ht5 : HasDerivAt (fun τ ↦ c₀ * Real.cos (θ τ) / (2 * b₁₁ τ * s τ)) _ t :=
      (hcosθ.const_mul c₀).div ((hdb₁₁.const_mul 2).mul hds)
        (mul_ne_zero (mul_ne_zero two_ne_zero hb_ne) hs_ne)
    have ht6 : HasDerivAt (fun τ ↦ s τ / (2 * (b₁₁ τ) ^ 2)) _ t :=
      hds.div (hb₁₁sq.const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hb_ne))
    have hall := ((((ht1.sub ht2).sub ht3).sub ht4).add ht5).add ht6
    refine hasDerivAt_congr' hall (fun _ ↦ rfl) ?_
    simp only [Pi.mul_apply]
    rw [hθ_ode, hb₁₁_ode, hb₁₂_ode, hs_ode, hθ₀_ode]
    field_simp
    have hcs : Real.cos (θ t) ^ 2 = 1 - Real.sin (θ t) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (θ t)]
    ring_nf
    simp only [hcs]
    ring
  have h1 : deriv (fun τ ↦ columnWronskian A 0 1 τ - c₀ * y₁ τ) t = 0 := by
    have hd : HasDerivAt (fun τ ↦ F₁ τ - c₀ * y₁ τ) 0 t := by
      have hsub := hdF₁.sub (hy₁.const_mul c₀)
      refine hasDerivAt_congr' hsub (fun _ ↦ rfl) ?_
      rw [ha10]; ring
    exact (hd.congr_of_eventuallyEq hE1_near).deriv
  -- Second Wronskian `Q₂₃ = F₁ + s * (b₁₁^2 + b₁₂^2 + 1/b₁₁^2)`
  let G₂ : ℝ → ℝ := fun τ ↦ s τ * ((b₁₁ τ) ^ 2 + (b₁₂ τ) ^ 2 + 1 / (b₁₁ τ) ^ 2)
  have hE2_near : (fun τ ↦ columnWronskian A 2 3 τ) =ᶠ[nhds t] fun τ ↦ F₁ τ + G₂ τ := by
    filter_upwards [hode, hμ', hdiff, hb_near, hs_near] with τ hodeτ hμτ hdiffτ hbτ hsτ
    obtain ⟨hb1, hb2, _, _, hth⟩ :=
      (satisfiesCase1ODEField_iff c₀ b₁₁ b₁₂ s θ₀ θ τ).mp hodeτ
    have hw := (case1_wronskian_identities θ b₁₁ b₁₂ μ c₀ (fun _ ↦ y₁) τ
      hbτ hdiffτ.2.2 hdiffτ.1 hdiffτ.2.1 hμτ.differentiableAt).2.1
    rw [hw, hth, hb1, hb2, hμτ.deriv]
    dsimp only [F₁, G₂]; field_simp; ring
  have hdG₂ : HasDerivAt G₂ (-(c₀ * (Real.sin (θ t) * b₁₁ t))) t := by
    have hsum := (hb₁₁sq.add hb₁₂sq).add hinv_b₁₁sq
    have hprod := hds.mul hsum
    refine hasDerivAt_congr' hprod (fun _ ↦ rfl) ?_
    simp only [Pi.add_apply]
    rw [hb₁₁_ode, hb₁₂_ode, hs_ode]; field_simp; ring
  have h2 : deriv (fun τ ↦ columnWronskian A 2 3 τ) t = 0 := by
    have hd : HasDerivAt (fun τ ↦ F₁ τ + G₂ τ) 0 t :=
      hasDerivAt_congr' (hdF₁.add hdG₂) (fun _ ↦ rfl) (by ring)
    exact (hd.congr_of_eventuallyEq hE2_near).deriv
  -- Third and fourth Wronskians
  let P : ℝ → ℝ := fun τ ↦ (b₁₁ τ) ^ 2 - (b₁₂ τ) ^ 2 - 1 / (b₁₁ τ) ^ 2
  have hdP : HasDerivAt P
      (2 * b₁₁ t * deriv b₁₁ t - 2 * b₁₂ t * deriv b₁₂ t -
        (-(2 * b₁₁ t * deriv b₁₁ t) / ((b₁₁ t) ^ 2) ^ 2)) t :=
    (hb₁₁sq.sub hb₁₂sq).sub hinv_b₁₁sq
  let Q : ℝ → ℝ := fun τ ↦ 2 * b₁₁ τ * b₁₂ τ
  have hdQ : HasDerivAt Q (2 * deriv b₁₁ t * b₁₂ t + 2 * b₁₁ t * deriv b₁₂ t) t :=
    hasDerivAt_congr' ((hdb₁₁.const_mul 2).mul hdb₁₂) (fun _ ↦ rfl) (by ring)
  have hE3_near : (fun τ ↦ columnWronskian A 0 2 τ - columnWronskian A 1 3 τ - c₀ * y₄ τ) =ᶠ[nhds t]
      fun τ ↦ s τ * Real.sin (μ τ) * P τ - s τ * Real.cos (μ τ) * Q τ - c₀ * y₄ τ := by
    filter_upwards [hμ', hdiff, hb_near] with τ hμτ hdiffτ hbτ
    have hw := (case1_wronskian_identities θ b₁₁ b₁₂ μ c₀ (fun _ ↦ y₄) τ
      hbτ hdiffτ.2.2 hdiffτ.1 hdiffτ.2.1 hμτ.differentiableAt).2.2.1
    rw [hw, hμτ.deriv]; dsimp only [P, Q]; ring
  have h3 : deriv (fun τ ↦
      columnWronskian A 0 2 τ - columnWronskian A 1 3 τ - c₀ * y₄ τ) t = 0 := by
    have hd1 := ((hds.mul hsinμ).mul hdP).sub ((hds.mul hcosμ).mul hdQ)
    have hd : HasDerivAt (fun τ ↦ s τ * Real.sin (μ τ) * P τ - s τ * Real.cos (μ τ) * Q τ -
        c₀ * y₄ τ) 0 t := by
      refine hasDerivAt_congr' (hd1.sub (hy₄.const_mul c₀)) (fun _ ↦ rfl) ?_
      simp only [Pi.mul_apply]
      dsimp only [P, Q]
      rw [ha13, hb₁₁_ode, hb₁₂_ode, hs_ode]
      field_simp; ring
    exact (hd.congr_of_eventuallyEq hE3_near).deriv
  have hE4_near : (fun τ ↦ columnWronskian A 0 3 τ + columnWronskian A 1 2 τ + c₀ * y₃ τ) =ᶠ[nhds t]
      fun τ ↦ s τ * Real.cos (μ τ) * P τ + s τ * Real.sin (μ τ) * Q τ + c₀ * y₃ τ := by
    filter_upwards [hμ', hdiff, hb_near] with τ hμτ hdiffτ hbτ
    have hw := (case1_wronskian_identities θ b₁₁ b₁₂ μ c₀ (fun _ ↦ y₃) τ
      hbτ hdiffτ.2.2 hdiffτ.1 hdiffτ.2.1 hμτ.differentiableAt).2.2.2
    rw [hw, hμτ.deriv]; dsimp only [P, Q]; ring
  have h4 : deriv (fun τ ↦
      columnWronskian A 0 3 τ + columnWronskian A 1 2 τ + c₀ * y₃ τ) t = 0 := by
    have hd1 := ((hds.mul hcosμ).mul hdP).add ((hds.mul hsinμ).mul hdQ)
    have hd : HasDerivAt (fun τ ↦ s τ * Real.cos (μ τ) * P τ + s τ * Real.sin (μ τ) * Q τ +
        c₀ * y₃ τ) 0 t := by
      refine hasDerivAt_congr' (hd1.add (hy₃.const_mul c₀)) (fun _ ↦ rfl) ?_
      simp only [Pi.mul_apply]
      dsimp only [P, Q]
      rw [ha12, hb₁₁_ode, hb₁₂_ode, hs_ode]
      field_simp; ring
    exact (hd.congr_of_eventuallyEq hE4_near).deriv
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 2: Gerstner equilibrium 5×5 Jacobian and stability eigenvalues (`main.tex:541`) -/

/-- Explicit $5 \times 5$ Jacobian matrix of `case1ODEField c₀` at the Gerstner equilibrium point
$x_0 = (c_1, 0, \mu_0, 0, 0)$ (`main.tex:541`). -/
noncomputable def case1EquilibriumJacobian (c₀ c₁ μ₀ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, -(c₀ * c₁ + 2 * μ₀ ^ 2) / (4 * μ₀), 0, 0, -c₀ / (4 * μ₀)],
      ![(2 * c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 + 3)) / (2 * c₁ ^ 4 * μ₀), 0,
        (c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 - 1)) / (2 * c₁ ^ 3 * μ₀ ^ 2), 0, 0],
      ![0, c₀ / 2, 0, 0, -c₀ / (2 * c₁)],
      ![0, (c₀ ^ 2 * c₁ ^ 2 - 10 * c₀ * c₁ * μ₀ ^ 2 - 8 * μ₀ ^ 4) / (16 * c₁ ^ 3 * μ₀ ^ 2),
        0, 0, c₀ * (2 * (3 * c₁ ^ 4 - 1) * μ₀ ^ 2 - 5 * c₀ * c₁) / (16 * c₁ ^ 3 * μ₀ ^ 2)],
      ![0, 0, 0, 1, 0]]

lemma case1EquilibriumJacobian_def (c₀ c₁ μ₀ : ℝ) :
    case1EquilibriumJacobian c₀ c₁ μ₀ =
      Matrix.of
        ![![0, -(c₀ * c₁ + 2 * μ₀ ^ 2) / (4 * μ₀), 0, 0, -c₀ / (4 * μ₀)],
          ![(2 * c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 + 3)) / (2 * c₁ ^ 4 * μ₀), 0,
            (c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 - 1)) / (2 * c₁ ^ 3 * μ₀ ^ 2), 0, 0],
          ![0, c₀ / 2, 0, 0, -c₀ / (2 * c₁)],
          ![0, (c₀ ^ 2 * c₁ ^ 2 - 10 * c₀ * c₁ * μ₀ ^ 2 - 8 * μ₀ ^ 4) / (16 * c₁ ^ 3 * μ₀ ^ 2),
            0, 0, c₀ * (2 * (3 * c₁ ^ 4 - 1) * μ₀ ^ 2 - 5 * c₀ * c₁) / (16 * c₁ ^ 3 * μ₀ ^ 2)],
          ![0, 0, 0, 1, 0]] := by rfl

private lemma case1ODEField_differentiableAt (c₀ c₁ μ₀ : ℝ) (hc₁ : c₁ ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (i : Fin 5) :
    DifferentiableAt ℝ (fun w ↦ case1ODEField c₀ w i) ![c₁, 0, μ₀, 0, 0] := by
  let x₀ : Fin 5 → ℝ := ![c₁, 0, μ₀, 0, 0]
  have d0 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 0) x₀ := differentiableAt_coord' 0 x₀
  have d1 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 1) x₀ := differentiableAt_coord' 1 x₀
  have d2 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 2) x₀ := differentiableAt_coord' 2 x₀
  have d3 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 3) x₀ := differentiableAt_coord' 3 x₀
  have d4 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w 4) x₀ := differentiableAt_coord' 4 x₀
  have dsin : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ Real.sin (w 4)) x₀ := d4.sin
  have dcos : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ Real.cos (w 4)) x₀ := d4.cos
  have pmul : ∀ {f g : (Fin 5 → ℝ) → ℝ}, DifferentiableAt ℝ f x₀ → DifferentiableAt ℝ g x₀ →
      DifferentiableAt ℝ (fun w ↦ f w * g w) x₀ := fun hf hg ↦ hf.mul hg
  have padd : ∀ {f g : (Fin 5 → ℝ) → ℝ}, DifferentiableAt ℝ f x₀ → DifferentiableAt ℝ g x₀ →
      DifferentiableAt ℝ (fun w ↦ f w + g w) x₀ := fun hf hg ↦ hf.add hg
  have psub : ∀ {f g : (Fin 5 → ℝ) → ℝ}, DifferentiableAt ℝ f x₀ → DifferentiableAt ℝ g x₀ →
      DifferentiableAt ℝ (fun w ↦ f w - g w) x₀ := fun hf hg ↦ hf.sub hg
  have ppow : ∀ {f : (Fin 5 → ℝ) → ℝ} (k : ℕ), DifferentiableAt ℝ f x₀ →
      DifferentiableAt ℝ (fun w ↦ (f w) ^ k) x₀ := fun k hf ↦ hf.pow k
  have pdiv : ∀ {f g : (Fin 5 → ℝ) → ℝ}, DifferentiableAt ℝ f x₀ → DifferentiableAt ℝ g x₀ →
      g x₀ ≠ 0 → DifferentiableAt ℝ (fun w ↦ f w / g w) x₀ := fun {f g} hf hg hne ↦ by
    have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) x₀ := (differentiableAt_inv hne).comp x₀ hg
    have hmul : DifferentiableAt ℝ (fun w ↦ f w * (g w)⁻¹) x₀ := hf.mul hinv
    rwa [show (fun w ↦ f w * (g w)⁻¹) = (fun w ↦ f w / g w) from
      funext fun w ↦ (div_eq_mul_inv (f w) (g w)).symm] at hmul
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, case1ODEField_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact pdiv ((padd (padd (pmul (pmul (d0.const_mul c₀) d1) dcos)
      (pmul (d1.const_mul 2) (ppow 2 d2))) (dsin.const_mul c₀)).neg)
      (d2.const_mul 4) (by simp [x₀, hμ₀])
  · exact pdiv (padd (psub (psub (pmul (pmul ((ppow 2 d0).const_mul c₀) d1) dsin)
      (pmul (pmul ((ppow 3 d0).const_mul c₀) (ppow 2 d1)) dcos))
      (pmul (d0.const_mul (2 * c₀)) dcos))
      (pmul ((psub (ppow 4 d0) (differentiableAt_const 1)).const_mul 2) (ppow 2 d2)))
      (pmul ((ppow 3 d0).const_mul 4) d2) (by simp [x₀, hc₁, hμ₀])
  · exact pdiv ((psub (pmul (pmul d0 d1) dcos) dsin).const_mul c₀)
      (d0.const_mul 2) (by simp [x₀, hc₁])
  · have h1 := psub (padd (pmul (pmul ((ppow 2 d0).const_mul (2 * c₀ ^ 2)) d1) (ppow 2 dsin))
      (pmul ((ppow 2 d0).const_mul (c₀ ^ 2)) d1)) (pmul (d1.const_mul 8) (ppow 4 d2))
    have h2 := pmul (psub (pmul (pmul (pmul ((ppow 3 d0).const_mul (4 * c₀)) d1) d2) d3)
      (pmul (pmul (d0.const_mul (10 * c₀)) d1) (ppow 2 d2))) dcos
    have h3 := pmul (psub (padd (pmul (pmul ((ppow 2 d0).const_mul (4 * c₀)) d2) d3)
      (pmul ((psub ((ppow 4 d0).const_mul (3 * c₀)) (differentiableAt_const c₀)).const_mul 2)
        (ppow 2 d2)))
      (pmul (padd (pmul ((ppow 3 d0).const_mul (3 * c₀ ^ 2)) (ppow 2 d1))
        (d0.const_mul (5 * c₀ ^ 2))) dcos)) dsin
    exact pdiv (padd (padd h1 h2) h3) (pmul ((ppow 3 d0).const_mul 16) (ppow 2 d2))
      (by simp [x₀, hc₁, hμ₀])
  · exact d3

/-- The Jacobian matrix of `case1ODEField c₀` at the Gerstner equilibrium point
$(c_1, 0, \mu_0, 0, 0)$ equals `case1EquilibriumJacobian c₀ c₁ μ₀` whenever $c_1 \ne 0$ and
$\mu_0 \ne 0$ (`main.tex:541`). -/
theorem jacobianMatrix_case1ODEField_equilibrium (c₀ c₁ μ₀ : ℝ)
    (hc₁ : c₁ ≠ 0) (hμ₀ : μ₀ ≠ 0) :
    jacobianMatrix (case1ODEField c₀) ![c₁, 0, μ₀, 0, 0] =
      case1EquilibriumJacobian c₀ c₁ μ₀ := by
  let x₀ : Fin 5 → ℝ := ![c₁, 0, μ₀, 0, 0]
  have hcoord : ∀ (j : Fin 5) (h : ℝ),
      (x₀ + h • stdBasisVec 5 j) 0 = c₁ + (if (0 : Fin 5) = j then h else 0) ∧
      (x₀ + h • stdBasisVec 5 j) 1 = (if (1 : Fin 5) = j then h else 0) ∧
      (x₀ + h • stdBasisVec 5 j) 2 = μ₀ + (if (2 : Fin 5) = j then h else 0) ∧
      (x₀ + h • stdBasisVec 5 j) 3 = (if (3 : Fin 5) = j then h else 0) ∧
      (x₀ + h • stdBasisVec 5 j) 4 = (if (4 : Fin 5) = j then h else 0) := by
    intro j h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      split_ifs <;> ring
  ext i j
  rw [jacobianMatrix_apply]
  change partialDeriv j (fun w ↦ case1ODEField c₀ w i) x₀ = case1EquilibriumJacobian c₀ c₁ μ₀ i j
  refine partialDeriv_eq_of_hasDerivAt_line j (case1ODEField_differentiableAt c₀ c₁ μ₀ hc₁ hμ₀ i) ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, case1ODEField_def,
      case1EquilibriumJacobian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hcoord, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_zero,
      zero_mul, Real.cos_zero, Real.sin_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
      zero_sub, zero_div, neg_zero]
  -- Constant entries (all 14 zero-derivative entries, including non-zero constant `(1, 3)`)
  all_goals try exact hasDerivAt_const 0 _
  -- (0, 1): linear in h
  · exact hasDerivAt_congr' ((hasDerivAt_id (0 : ℝ)).const_mul (-(c₀ * c₁ + 2 * μ₀ ^ 2) / (4 * μ₀)))
      (fun h ↦ by simp only [id_eq]; ring) (by ring)
  -- (0, 4): -c₀ * sin h / (4 * μ₀)
  · exact hasDerivAt_congr' (((Real.hasDerivAt_sin 0).const_mul (-c₀)).div_const (4 * μ₀))
      (fun h ↦ by ring) (by simp [Real.cos_zero])
  -- (1, 0): rational function of c₁ + h
  · have hlin : HasDerivAt (fun h : ℝ ↦ c₁ + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add c₁
    have hp4 : HasDerivAt (fun h : ℝ ↦ (c₁ + h) ^ 4) (4 * c₁ ^ 3) 0 :=
      hasDerivAt_congr' (hasDerivAt_pow_comp' 4 hlin) (fun _ ↦ rfl) (by push_cast; ring)
    have hp3 : HasDerivAt (fun h : ℝ ↦ (c₁ + h) ^ 3) (3 * c₁ ^ 2) 0 :=
      hasDerivAt_congr' (hasDerivAt_pow_comp' 3 hlin) (fun _ ↦ rfl) (by push_cast; ring)
    have hnum : HasDerivAt (fun h : ℝ ↦ -(2 * c₀ * (c₁ + h)) + 2 * ((c₁ + h) ^ 4 - 1) * μ₀ ^ 2)
        (-(2 * c₀ * 1) + 2 * (4 * c₁ ^ 3) * μ₀ ^ 2) 0 :=
      ((hlin.const_mul (2 * c₀)).neg).add (((hp4.sub_const 1).const_mul 2).mul_const (μ₀ ^ 2))
    have hden : HasDerivAt (fun h : ℝ ↦ 4 * (c₁ + h) ^ 3 * μ₀) (4 * (3 * c₁ ^ 2) * μ₀) 0 :=
      (hp3.const_mul 4).mul_const μ₀
    have hq := hnum.div hden (by simp [hc₁, hμ₀])
    refine hasDerivAt_congr' hq (fun h ↦ by simp only [Pi.div_apply]; ring) ?_
    simp only [add_zero]; field_simp; ring
  -- (1, 1): quadratic in h with zero linear term
  · have h2 : HasDerivAt (fun h : ℝ ↦ h ^ 2) 0 0 :=
      hasDerivAt_congr' (hasDerivAt_pow_comp' 2 (hasDerivAt_id (0 : ℝ))) (fun _ ↦ rfl) (by simp)
    have hnum := (((h2.const_mul (-(c₀ * c₁ ^ 3))).sub_const (2 * c₀ * c₁)).add_const
      (2 * (c₁ ^ 4 - 1) * μ₀ ^ 2)).div_const (4 * c₁ ^ 3 * μ₀)
    exact hasDerivAt_congr' hnum (fun h ↦ by ring) (by ring)
  -- (1, 2): rational function of μ₀ + h
  · have hlin : HasDerivAt (fun h : ℝ ↦ μ₀ + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add μ₀
    have hp2 : HasDerivAt (fun h : ℝ ↦ (μ₀ + h) ^ 2) (2 * μ₀) 0 :=
      hasDerivAt_congr' (hasDerivAt_pow_comp' 2 hlin) (fun _ ↦ rfl) (by push_cast; ring)
    have hnum := (hp2.const_mul (2 * (c₁ ^ 4 - 1))).const_add (-(2 * c₀ * c₁))
    have hden := hlin.const_mul (4 * c₁ ^ 3)
    have hq := hnum.div hden (by simp [hc₁, hμ₀])
    refine hasDerivAt_congr' hq (fun h ↦ by simp only [Pi.div_apply]; ring) ?_
    simp only [add_zero]; field_simp; ring
  -- (1, 4): function of cos h
  · have hcos := Real.hasDerivAt_cos 0
    have hnum := (((hcos.const_mul (-(2 * c₀ * c₁))).add_const
      (2 * (c₁ ^ 4 - 1) * μ₀ ^ 2))).div_const (4 * c₁ ^ 3 * μ₀)
    exact hasDerivAt_congr' hnum (fun h ↦ by ring) (by simp [Real.sin_zero])
  -- (2, 1): c₀ * (c₁ * h) / (2 * c₁) = (c₀ / 2) * h
  · exact hasDerivAt_congr' ((hasDerivAt_id (0 : ℝ)).const_mul (c₀ / 2))
      (fun h ↦ by simp only [id_eq]; field_simp) (by ring)
  -- (2, 4): c₀ * (-sin h) / (2 * c₁)
  · exact hasDerivAt_congr' ((((Real.hasDerivAt_sin 0).neg).const_mul c₀).div_const (2 * c₁))
      (fun h ↦ by simp only [Pi.neg_apply]) (by simp [Real.cos_zero])
  -- (3, 1): linear in h
  · exact hasDerivAt_congr' ((hasDerivAt_id (0 : ℝ)).const_mul
      ((c₀ ^ 2 * c₁ ^ 2 - 10 * c₀ * c₁ * μ₀ ^ 2 - 8 * μ₀ ^ 4) / (16 * c₁ ^ 3 * μ₀ ^ 2)))
      (fun h ↦ by simp only [id_eq]; ring) (by ring)
  -- (3, 4): (2 * (3*c₀*c₁^4 - c₀) * μ₀^2 - 5*c₀^2*c₁ * cos h) * sin h / (16 * c₁^3 * μ₀^2)
  · have hsin := Real.hasDerivAt_sin 0
    have hcos := Real.hasDerivAt_cos 0
    have hfac := ((hcos.const_mul (5 * c₀ ^ 2 * c₁)).const_sub
      (2 * (3 * c₀ * c₁ ^ 4 - c₀) * μ₀ ^ 2))
    have hq := (hfac.mul hsin).div_const (16 * c₁ ^ 3 * μ₀ ^ 2)
    refine hasDerivAt_congr' hq (fun h ↦ by simp only [Pi.mul_apply]) ?_
    simp only [Real.cos_zero, Real.sin_zero]; ring
  -- (4, 3): id h
  · exact hasDerivAt_id (0 : ℝ)

/-- Exact determinant formula for a $5 \times 5$ matrix with the sparsity pattern of
$\lambda I - J_{\mathrm{eq}}$. -/
private lemma det_fin_five_sparse {R : Type*} [CommRing R]
    (lam a b c d e f g h : R) :
    (Matrix.of
      ![![lam, -a, 0, 0, -b],
        ![-c, lam, -d, 0, 0],
        ![0, -e, lam, 0, -f],
        ![0, -g, 0, lam, -h],
        ![0, 0, 0, -1, lam]] : Matrix (Fin 5) (Fin 5) R).det =
      lam ^ 5 - (a * c + d * e + h) * lam ^ 3 +
        (a * c * h - b * c * g + d * e * h - d * f * g) * lam := by
  let M : Matrix (Fin 5) (Fin 5) R := Matrix.of
    ![![lam, -a, 0, 0, -b],
      ![-c, lam, -d, 0, 0],
      ![0, -e, lam, 0, -f],
      ![0, -g, 0, lam, -h],
      ![0, 0, 0, -1, lam]]
  change M.det = _
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
  have hsub0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      lam ^ 4 - (d * e + h) * lam ^ 2 + (d * e * h - d * f * g) := by
    rw [Matrix.det_succ_row_zero]
    simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hsub1 : (M.submatrix Fin.succ (Fin.succAbove 1)).det =
      -c * (lam ^ 3 - h * lam) := by
    rw [Matrix.det_succ_row_zero]
    simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hsub4 : (M.submatrix Fin.succ (Fin.succAbove 4)).det =
      c * g * lam := by
    rw [Matrix.det_succ_row_zero]
    simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [hsub0, hsub1, hsub4]
  simp [M]
  ring

private lemma det_case1Eq_field {K : Type*} [Field K] [CharZero K] (c₀ c₁ μ₀ lam : K)
    (hc₁ : c₁ ≠ 0) (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    (Matrix.of
      ![![lam, -(-(c₀ * c₁ + 2 * μ₀ ^ 2) / (4 * μ₀)), 0, 0, -(-c₀ / (4 * μ₀))],
        ![-((2 * c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 + 3)) / (2 * c₁ ^ 4 * μ₀)), lam,
          -((c₀ * c₁ + μ₀ ^ 2 * (c₁ ^ 4 - 1)) / (2 * c₁ ^ 3 * μ₀ ^ 2)), 0, 0],
        ![0, -(c₀ / 2), lam, 0, -(-c₀ / (2 * c₁))],
        ![0, -((c₀ ^ 2 * c₁ ^ 2 - 10 * c₀ * c₁ * μ₀ ^ 2 - 8 * μ₀ ^ 4) / (16 * c₁ ^ 3 * μ₀ ^ 2)),
          0, lam, -(c₀ * (2 * (3 * c₁ ^ 4 - 1) * μ₀ ^ 2 - 5 * c₀ * c₁) /
            (16 * c₁ ^ 3 * μ₀ ^ 2))],
        ![0, 0, 0, -1, lam]] : Matrix (Fin 5) (Fin 5) K).det =
      lam * (16 * c₁ ^ 4 * lam ^ 4 + (-3 * c₁ ^ 8 + 22 * c₁ ^ 4 - 3) * μ₀ ^ 2 * lam ^ 2 +
        (c₁ ^ 4 - 1) * (c₁ ^ 8 - 12 * c₁ ^ 4 + 3) * μ₀ ^ 4) / (16 * c₁ ^ 4) := by
  rw [det_fin_five_sparse]
  have hc₀ : c₀ = μ₀ ^ 2 * (c₁ ^ 4 - 1) / c₁ := by rw [hμ, mul_div_cancel_right₀ _ hc₁]
  rw [hc₀]; field_simp [hc₁]; ring

/-- Characteristic polynomial of `case1EquilibriumJacobian c₀ c₁ μ₀` over `ℝ` along the equilibrium
curve $\mu_0^2 (c_1^4 - 1) = c_0 c_1$ (`main.tex:541`). -/
theorem det_sub_case1EquilibriumJacobian_real (c₀ c₁ μ₀ lam : ℝ)
    (hc₁ : c₁ ≠ 0) (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    Matrix.det (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) - case1EquilibriumJacobian c₀ c₁ μ₀) =
      lam * (16 * c₁ ^ 4 * lam ^ 4 + (-3 * c₁ ^ 8 + 22 * c₁ ^ 4 - 3) * μ₀ ^ 2 * lam ^ 2 +
        (c₁ ^ 4 - 1) * (c₁ ^ 8 - 12 * c₁ ^ 4 + 3) * μ₀ ^ 4) / (16 * c₁ ^ 4) := by
  convert det_case1Eq_field c₀ c₁ μ₀ lam hc₁ hμ using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [case1EquilibriumJacobian_def]

/-- Characteristic polynomial of `case1EquilibriumJacobian c₀ c₁ μ₀` over `ℂ` along the equilibrium
curve $\mu_0^2 (c_1^4 - 1) = c_0 c_1$ (`main.tex:541`). -/
theorem det_sub_case1EquilibriumJacobian_complex (c₀ c₁ μ₀ : ℝ) (lam : ℂ)
    (hc₁ : c₁ ≠ 0) (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    Matrix.det (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        (case1EquilibriumJacobian c₀ c₁ μ₀).map (algebraMap ℝ ℂ)) =
      lam * (16 * (c₁ : ℂ) ^ 4 * lam ^ 4 +
        (-3 * (c₁ : ℂ) ^ 8 + 22 * (c₁ : ℂ) ^ 4 - 3) * (μ₀ : ℂ) ^ 2 * lam ^ 2 +
        ((c₁ : ℂ) ^ 4 - 1) * ((c₁ : ℂ) ^ 8 - 12 * (c₁ : ℂ) ^ 4 + 3) * (μ₀ : ℂ) ^ 4) /
        (16 * (c₁ : ℂ) ^ 4) := by
  have hμC : (μ₀ : ℂ) ^ 2 * ((c₁ : ℂ) ^ 4 - 1) = (c₀ : ℂ) * (c₁ : ℂ) := by exact_mod_cast hμ
  convert det_case1Eq_field (c₀ : ℂ) c₁ μ₀ lam (Complex.ofReal_ne_zero.mpr hc₁) hμC using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [case1EquilibriumJacobian_def]

/-- The unique root $\alpha = (6 - \sqrt{33})^{1/4} \in (0, 1)$ of the Gerstner stability
polynomial $q(y) = y^8 - 12 y^4 + 3$ (`main.tex:541`). -/
noncomputable def gerstnerStabilityAlpha : ℝ := (6 - Real.sqrt 33) ^ ((1 : ℝ) / 4)

lemma gerstnerStabilityAlpha_def :
    gerstnerStabilityAlpha = (6 - Real.sqrt 33) ^ ((1 : ℝ) / 4) := by rfl

private lemma sqrt_33_bounds : (5.74 : ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < (5.75 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma gerstnerStabilityAlpha_pow_four :
    gerstnerStabilityAlpha ^ 4 = 6 - Real.sqrt 33 := by
  have hpos : 0 ≤ 6 - Real.sqrt 33 := by linarith [sqrt_33_bounds.2]
  rw [gerstnerStabilityAlpha_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

/-- There is a unique root $\alpha \in (0, 1)$ of `gerstnerStabilityPoly` (namely
$\alpha = (6 - \sqrt{33})^{1/4}$), and for $c_1 \in (0, 1)$, $\alpha < c_1 \iff q(c_1) < 0$
(`main.tex:541`). -/
theorem gerstnerStabilityPoly_unique_root_Ioo :
    (∃! α ∈ Set.Ioo (0 : ℝ) 1, gerstnerStabilityPoly α = 0) ∧
      gerstnerStabilityAlpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      gerstnerStabilityPoly gerstnerStabilityAlpha = 0 ∧
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) 1,
        gerstnerStabilityAlpha < c₁ ↔ gerstnerStabilityPoly c₁ < 0 := by
  have hpos : 0 < 6 - Real.sqrt 33 := by linarith [sqrt_33_bounds.2]
  have hlt1 : 6 - Real.sqrt 33 < 1 := by linarith [sqrt_33_bounds.1]
  have hsq33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  have hα_pos : 0 < gerstnerStabilityAlpha := Real.rpow_pos_of_pos hpos _
  have hα_lt : gerstnerStabilityAlpha < 1 := by
    by_contra hge; push Not at hge
    have : (1 : ℝ) ^ 4 ≤ gerstnerStabilityAlpha ^ 4 := by gcongr
    rw [gerstnerStabilityAlpha_pow_four] at this; linarith
  have hα_mem : gerstnerStabilityAlpha ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hα_root : gerstnerStabilityPoly gerstnerStabilityAlpha = 0 := by
    rw [gerstnerStabilityPoly_eq_sq_sub, gerstnerStabilityAlpha_pow_four]; nlinarith
  have hiff : ∀ c₁ ∈ Set.Ioo (0 : ℝ) 1,
      gerstnerStabilityAlpha < c₁ ↔ gerstnerStabilityPoly c₁ < 0 := by
    intro c₁ ⟨hc1_pos, hc1_lt⟩
    have hc1_4_lt : c₁ ^ 4 < 1 := by simpa using (by gcongr : c₁ ^ 4 < (1 : ℝ) ^ 4)
    rw [gerstnerStabilityPoly_eq_sq_sub]
    constructor
    · intro hlt
      have hpow : gerstnerStabilityAlpha ^ 4 < c₁ ^ 4 := by gcongr
      rw [gerstnerStabilityAlpha_pow_four] at hpow; nlinarith
    · intro hneg
      have h1 : 6 - c₁ ^ 4 < Real.sqrt 33 := by nlinarith
      by_contra hge; push Not at hge
      have : c₁ ^ 4 ≤ gerstnerStabilityAlpha ^ 4 := by gcongr
      rw [gerstnerStabilityAlpha_pow_four] at this; linarith
  refine ⟨⟨gerstnerStabilityAlpha, ⟨hα_mem, hα_root⟩, ?_⟩, hα_mem, hα_root, hiff⟩
  intro y ⟨⟨hy_pos, hy_lt⟩, hy_root⟩
  have hy4_lt : y ^ 4 < 1 := by simpa using (by gcongr : y ^ 4 < (1 : ℝ) ^ 4)
  rw [gerstnerStabilityPoly_eq_sq_sub] at hy_root
  have hy4_eq : y ^ 4 = gerstnerStabilityAlpha ^ 4 := by
    rw [gerstnerStabilityAlpha_pow_four]
    have hprod : (6 - y ^ 4 - Real.sqrt 33) * (6 - y ^ 4 + Real.sqrt 33) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith
  rcases lt_trichotomy y gerstnerStabilityAlpha with hlt | heq | hgt
  · have : y ^ 4 < gerstnerStabilityAlpha ^ 4 := by gcongr
    linarith
  · exact heq
  · have : gerstnerStabilityAlpha ^ 4 < y ^ 4 := by gcongr
    linarith

/-- Eigenvalue structure of the Gerstner equilibrium linearization (`main.tex:541`): when
$c_0 < 0$, $c_1 > 0$, $\mu_0 \ne 0$, $\mu_0^2 (c_1^4 - 1) = c_0 c_1$, and
`gerstnerStabilityPoly c₁ < 0` (equivalently $\alpha < c_1 < 1$), the $5 \times 5$ Jacobian has
one zero eigenvalue and four distinct purely imaginary eigenvalues $\pm i\omega_1, \pm i\omega_2$
with $0 < \omega_1, \omega_2$ and $\omega_1 \ne \omega_2$. -/
theorem case1EquilibriumJacobian_eigenvalues_purely_imaginary (c₀ c₁ μ₀ : ℝ)
    (hc₀ : c₀ < 0) (hc₁_pos : 0 < c₁) (hμ₀ : μ₀ ≠ 0)
    (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) (hq : gerstnerStabilityPoly c₁ < 0) :
    ∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ 0 < ω₂ ∧ ω₁ ≠ ω₂ ∧
      ∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
            (case1EquilibriumJacobian c₀ c₁ μ₀).map (algebraMap ℝ ℂ)) =
          lam * (lam - Complex.I * ω₁) * (lam + Complex.I * ω₁) *
            (lam - Complex.I * ω₂) * (lam + Complex.I * ω₂) := by
  set x : ℝ := c₁ ^ 4
  have hx_pos : 0 < x := pow_pos hc₁_pos 4
  have hμ₀_sq_pos : 0 < μ₀ ^ 2 := sq_pos_of_ne_zero hμ₀
  have hx_lt_one : x < 1 := by
    have : μ₀ ^ 2 * (x - 1) < 0 := by rw [hμ]; nlinarith
    nlinarith
  have hq_x : x ^ 2 - 12 * x + 3 < 0 := by
    rw [gerstnerStabilityPoly_def] at hq
    have : x ^ 2 = c₁ ^ 8 := by dsimp only [x]; ring
    linarith
  have hx_gt_quarter : (1 / 4 : ℝ) < x := by
    by_contra hle; push Not at hle; nlinarith
  -- Quadratic `16 x w^2 - B w + C = 0` for `w = -(lam / μ₀)^2`
  set B : ℝ := -3 * x ^ 2 + 22 * x - 3
  set C : ℝ := (x - 1) * (x ^ 2 - 12 * x + 3)
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have hC_pos : 0 < C := by dsimp only [C]; nlinarith
  set D : ℝ := B ^ 2 - 64 * x * C
  have hD_pos : 0 < D := by
    set s : ℝ := x - 3 / 8
    have hs_lo : -(1 / 8 : ℝ) < s := by dsimp only [s]; linarith
    have hs_hi : s < 5 / 8 := by dsimp only [s]; linarith
    have hD_eq : D = 55 * s ^ 2 * (1 - s ^ 2) + (1235 / 2 : ℝ) * s ^ 2 * (s + 1 / 8) +
        (4829 / 32 : ℝ) * s ^ 2 + (27 / 128 : ℝ) * s + 11961 / 4096 := by
      dsimp only [D, B, C, s]; ring
    have ht1 : 0 ≤ 55 * s ^ 2 * (1 - s ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    have ht2 : 0 ≤ (1235 / 2 : ℝ) * s ^ 2 * (s + 1 / 8) := mul_nonneg (by positivity) (by linarith)
    have ht3 : 0 < (4829 / 32 : ℝ) * s ^ 2 + (27 / 128 : ℝ) * s + 11961 / 4096 := by
      nlinarith [sq_nonneg (128 * s + 1)]
    linarith
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrtD_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsqrtD_lt_B : Real.sqrt D < B := by
    have : D < B ^ 2 := by dsimp only [D]; nlinarith
    nlinarith
  set w₁ : ℝ := (B - Real.sqrt D) / (32 * x)
  set w₂ : ℝ := (B + Real.sqrt D) / (32 * x)
  have hw₁_pos : 0 < w₁ := div_pos (by linarith) (by positivity)
  have hw₂_pos : 0 < w₂ := div_pos (by linarith) (by positivity)
  have hw₁_lt_w₂ : w₁ < w₂ := div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨Real.sqrt w₁ * |μ₀|, Real.sqrt w₂ * |μ₀|,
    mul_pos (Real.sqrt_pos.mpr hw₁_pos) (abs_pos.mpr hμ₀),
    mul_pos (Real.sqrt_pos.mpr hw₂_pos) (abs_pos.mpr hμ₀), ?_, ?_⟩
  · intro heq
    have hsq := congr_arg (· ^ 2) (mul_right_cancel₀ (abs_ne_zero.mpr hμ₀) heq)
    rw [Real.sq_sqrt hw₁_pos.le, Real.sq_sqrt hw₂_pos.le] at hsq; linarith
  · intro lam
    rw [det_sub_case1EquilibriumJacobian_complex c₀ c₁ μ₀ lam hc₁_pos.ne' hμ]
    have hsum : w₁ + w₂ = B / (16 * x) := by dsimp only [w₁, w₂]; field_simp; ring
    have hprod : w₁ * w₂ = C / (16 * x) := by
      dsimp only [w₁, w₂]; have hx0 : x ≠ 0 := hx_pos.ne'; field_simp
      dsimp only [D] at hsqrtD_sq; linear_combination -16 * hsqrtD_sq
    have hω₁C : ((Real.sqrt w₁ * |μ₀| : ℝ) : ℂ) ^ 2 = (w₁ : ℂ) * (μ₀ : ℂ) ^ 2 := by
      exact_mod_cast (by rw [mul_pow, Real.sq_sqrt hw₁_pos.le, sq_abs] :
        (Real.sqrt w₁ * |μ₀|) ^ 2 = w₁ * μ₀ ^ 2)
    have hω₂C : ((Real.sqrt w₂ * |μ₀| : ℝ) : ℂ) ^ 2 = (w₂ : ℂ) * (μ₀ : ℂ) ^ 2 := by
      exact_mod_cast (by rw [mul_pow, Real.sq_sqrt hw₂_pos.le, sq_abs] :
        (Real.sqrt w₂ * |μ₀|) ^ 2 = w₂ * μ₀ ^ 2)
    have hsumC : (w₁ : ℂ) + (w₂ : ℂ) = (B : ℂ) / (16 * (x : ℂ)) := by exact_mod_cast hsum
    have hprodC : (w₁ : ℂ) * (w₂ : ℂ) = (C : ℂ) / (16 * (x : ℂ)) := by exact_mod_cast hprod
    have hfac : lam * (lam - Complex.I * ↑(Real.sqrt w₁ * |μ₀|)) *
          (lam + Complex.I * ↑(Real.sqrt w₁ * |μ₀|)) *
          (lam - Complex.I * ↑(Real.sqrt w₂ * |μ₀|)) *
          (lam + Complex.I * ↑(Real.sqrt w₂ * |μ₀|)) =
        lam * (lam ^ 4 + ((w₁ : ℂ) + (w₂ : ℂ)) * (μ₀ : ℂ) ^ 2 * lam ^ 2 +
          (w₁ : ℂ) * (w₂ : ℂ) * (μ₀ : ℂ) ^ 4) := by
      calc _ = lam * (lam ^ 2 - Complex.I ^ 2 * (↑(Real.sqrt w₁ * |μ₀|)) ^ 2) *
              (lam ^ 2 - Complex.I ^ 2 * (↑(Real.sqrt w₂ * |μ₀|)) ^ 2) := by ring
        _ = _ := by rw [Complex.I_sq, hω₁C, hω₂C]; ring
    rw [hfac, hsumC, hprodC]
    have hxC : (x : ℂ) = (c₁ : ℂ) ^ 4 := by dsimp only [x]; push_cast; rfl
    have hBC : (B : ℂ) = -3 * (c₁ : ℂ) ^ 8 + 22 * (c₁ : ℂ) ^ 4 - 3 := by
      dsimp only [B, x]; push_cast; ring
    have hCC : (C : ℂ) = ((c₁ : ℂ) ^ 4 - 1) * ((c₁ : ℂ) ^ 8 - 12 * (c₁ : ℂ) ^ 4 + 3) := by
      dsimp only [C, x]; push_cast; ring
    have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁_pos.ne'
    rw [hxC, hBC, hCC]; field_simp

/-! ### Section 3: Eq. (4.3) free-boundary harmonic extraction (`main.tex:590`) -/

/-- Free-boundary pressure constancy condition Eq. (4.3) (`\label{free}`, `main.tex:591-594`):
$\langle \nabla \hat{p}(z, t), \beta' \rangle = 0$ for all $t \in \mathbb{R}$. -/
def SatisfiesFreeBoundaryCondition (pHat : (Fin 2 → ℝ) → ℝ → ℝ) (z β' : Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, spatialGrad (fun w ↦ pHat w t) z ⬝ᵥ β' = 0

@[simp]
lemma satisfiesFreeBoundaryCondition_iff (pHat : (Fin 2 → ℝ) → ℝ → ℝ) (z β' : Fin 2 → ℝ) :
    SatisfiesFreeBoundaryCondition pHat z β' ↔
      ∀ t : ℝ, spatialGrad (fun w ↦ pHat w t) z ⬝ᵥ β' = 0 := by rfl

/-- Harmonic extraction for Eq. (4.3) (`main.tex:590-620`): if the Gerstner-type solution Eq. (4.2)
with $c_1^4 \ne 1$ satisfies the standard Boussinesq momentum equation and the free-boundary
condition `SatisfiesFreeBoundaryCondition pHat z β'` for all $t \in \mathbb{R}$, then the
second-harmonic coefficient vanishes, i.e., $G(z)^T \beta' = 0$. -/
theorem gerstner_freeBoundary_matrix_eq_zero (D : Set (Fin 2 → ℝ))
    (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (pHat : (Fin 2 → ℝ) → ℝ → ℝ)
    (ρBar c₀ c₁ μ₀ : ℝ) (z β' : Fin 2 → ℝ)
    (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D)
    (hdiff : DifferentiableAt ℝ f₁ z ∧ DifferentiableAt ℝ f₂ z)
    (hmom : ∀ t : ℝ,
      (jacobianMatrix (fun w ↦
          separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂) w t) z)ᵀ.mulVec
        (ρBar • timeDeriv2Vec
            (separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂)) z t +
          (ρBar * c₀ * z 1) • stdBasisVec 2 1) +
        spatialGrad (fun w ↦ pHat w t) z = 0)
    (hfree : SatisfiesFreeBoundaryCondition pHat z β')
    (hc₁ : c₁ ≠ 0) (hc₁4 : c₁ ^ 4 ≠ 1) (hρBar : ρBar ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    (freeBoundaryMatrixG f₁ f₂ z)ᵀ.mulVec β' = 0 := by
  set γ := gerstnerGamma c₁
  set g₁ := freeBoundaryG1 f₁ f₂ z
  set g₂ := freeBoundaryG2 f₁ f₂ z
  set A := γ * (g₁ * β' 0 + g₂ * β' 1)
  set B := γ * (-g₂ * β' 0 + g₁ * β' 1)
  set C := (c₁ ^ 2 * f₁ z - γ * z 1 * partialDeriv 1 f₁ z) * β' 0 +
      (γ * z 1 * partialDeriv 0 f₁ z + f₂ z / c₁ ^ 2) * β' 1
  set E := -(γ * z 1 * partialDeriv 0 f₁ z + c₁ ^ 2 * f₂ z) * β' 0 +
      (f₁ z / c₁ ^ 2 - γ * z 1 * partialDeriv 1 f₁ z) * β' 1
  set K := (c₁ ^ 2 * f₂ z * partialDeriv 1 f₁ z + f₁ z * partialDeriv 0 f₁ z / c₁ ^ 2) * β' 0 +
      (f₁ z * partialDeriv 1 f₁ z / c₁ ^ 2 - c₁ ^ 2 * f₂ z * partialDeriv 0 f₁ z -
        γ * z 1) * β' 1
  have hH : ∀ θ : ℝ,
      A * (Real.cos θ) ^ 2 + B * Real.cos θ * Real.sin θ +
        C * Real.cos θ + E * Real.sin θ + K = 0 := by
    intro θ
    have hgrad := gerstner_pressure_gradient_formula D f₁ f₂ pHat ρBar c₀ c₁ μ₀ z (θ / μ₀)
      hCR hz hdiff (hmom (θ / μ₀)) hc₁ hρBar hμ₀ hμ
    have hμθ : μ₀ * (θ / μ₀) = θ := mul_div_cancel₀ θ hμ₀
    rw [hμθ] at hgrad
    have hdot := hfree (θ / μ₀)
    have hdiv : (spatialGrad (fun w ↦ pHat w (θ / μ₀)) z ⬝ᵥ β') / (ρBar * μ₀ ^ 2) = 0 := by
      rw [hdot, zero_div]
    have hexp : (spatialGrad (fun w ↦ pHat w (θ / μ₀)) z ⬝ᵥ β') / (ρBar * μ₀ ^ 2) =
        (partialDeriv 0 (fun w ↦ pHat w (θ / μ₀)) z / (ρBar * μ₀ ^ 2)) * β' 0 +
          (partialDeriv 1 (fun w ↦ pHat w (θ / μ₀)) z / (ρBar * μ₀ ^ 2)) * β' 1 := by
      simp only [dotProduct, Fin.sum_univ_two, spatialGrad_apply]
      ring
    rw [hexp, hgrad.1, hgrad.2] at hdiv
    dsimp only [A, B, C, E, K, γ, g₁, g₂]
    linarith
  have h0 := hH 0
  have hpi := hH Real.pi
  have hpi2 := hH (Real.pi / 2)
  have hmpi2 := hH (-(Real.pi / 2))
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg] at h0 hpi hpi2 hmpi2
  have hA : A = 0 := by linarith
  have hK : K = 0 := by linarith
  have hpi4 := hH (Real.pi / 4)
  have h5pi4 := hH (Real.pi / 4 + Real.pi)
  rw [Real.cos_add_pi, Real.sin_add_pi] at h5pi4
  have hBprod : 2 * B * (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) = 0 := by
    linear_combination hpi4 + h5pi4 - 2 * (Real.cos (Real.pi / 4)) ^ 2 * hA - 2 * hK
  have hcs4 : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hsq2 / 4
  rw [hcs4] at hBprod
  have hB : B = 0 := by linarith
  have hγ_ne : γ ≠ 0 := by
    dsimp only [γ]; rw [gerstnerGamma_def]
    intro hzero
    have hc4 : c₁ ^ 4 = 1 := by
      have : c₁ ^ 2 * (c₁ ^ 2 - 1 / c₁ ^ 2) = 0 := by rw [hzero, mul_zero]
      have hsub : c₁ ^ 2 * (c₁ ^ 2 - 1 / c₁ ^ 2) = c₁ ^ 4 - 1 := by field_simp
      linarith
    exact hc₁4 hc4
  have hrow0 : g₁ * β' 0 + g₂ * β' 1 = 0 := (mul_eq_zero.mp hA).resolve_left hγ_ne
  have hrow1 : -g₂ * β' 0 + g₁ * β' 1 = 0 := (mul_eq_zero.mp hB).resolve_left hγ_ne
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      freeBoundaryMatrixG_def, Pi.zero_apply]
    exact hrow0
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      freeBoundaryMatrixG_def, Pi.zero_apply]
    exact hrow1

/-- Complete free-boundary obstruction for the Gerstner-type solution Eq. (4.2)
(`main.tex:590-624`): if the free-boundary condition Eq. (4.3) holds along a regular tangent
vector $\beta' \ne 0$ for all $t \in \mathbb{R}$ (with $c_1^4 \ne 1$), then $\det G(z) = 0$ and
either $\nabla f^1(z) = 0$ or $f^1(z) = f^2(z) = 0$. -/
theorem gerstner_freeBoundary_obstruction (D : Set (Fin 2 → ℝ))
    (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (pHat : (Fin 2 → ℝ) → ℝ → ℝ)
    (ρBar c₀ c₁ μ₀ : ℝ) (z β' : Fin 2 → ℝ)
    (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D)
    (hdiff : DifferentiableAt ℝ f₁ z ∧ DifferentiableAt ℝ f₂ z)
    (hmom : ∀ t : ℝ,
      (jacobianMatrix (fun w ↦
          separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂) w t) z)ᵀ.mulVec
        (ρBar • timeDeriv2Vec
            (separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂)) z t +
          (ρBar * c₀ * z 1) • stdBasisVec 2 1) +
        spatialGrad (fun w ↦ pHat w t) z = 0)
    (hfree : SatisfiesFreeBoundaryCondition pHat z β')
    (hβ : β' 0 ≠ 0 ∨ β' 1 ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₁4 : c₁ ^ 4 ≠ 1) (hρBar : ρBar ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    (freeBoundaryMatrixG f₁ f₂ z).det = 0 ∧
      ((partialDeriv 0 f₁ z = 0 ∧ partialDeriv 1 f₁ z = 0) ∨ (f₁ z = 0 ∧ f₂ z = 0)) :=
  freeBoundary_obstruction f₁ f₂ z β' hβ
    (gerstner_freeBoundary_matrix_eq_zero D f₁ f₂ pHat ρBar c₀ c₁ μ₀ z β'
      hCR hz hdiff hmom hfree hc₁ hc₁4 hρBar hμ₀ hμ)

/-! ### Section 4: Case 2 Wronskian system and `b₁₁ = y'` ODE reduction (`main.tex:641-650`) -/

/-- Separated Cauchy invariant formula for Section 4.2.2 (Case 2, `main.tex:641-645`) with
$\theta = 0$, $b_{12} = 0$, and $\rho(z) = c_0 z_2$. -/
theorem separatedCauchy2D_matrix2DCase2 (f₁ f₂ : ℝ → ℝ) (b₁₁ ℓ : ℝ → ℝ)
    (c₀ : ℝ) (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hb : b₁₁ t ≠ 0) (hℓ : ℓ t ≠ 0)
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hℓ_diff : DifferentiableAt ℝ ℓ t) :
    separatedCauchy2D (matrix2DCase2 (fun _ ↦ 0) b₁₁ (fun _ ↦ 0) ℓ)
        (spatialVec2DCase2 f₁ f₂) (fun w ↦ c₀ * w 1) y z t =
      (deriv ℓ t / (ℓ t) ^ 2 * (b₁₁ t) ^ 2) * deriv f₂ (z 1) +
        (-deriv ℓ t / (b₁₁ t) ^ 2 + c₀ * y 2 t) * (-deriv f₁ (z 0)) - c₀ * y 0 t := by
  let A := matrix2DCase2 (fun _ ↦ 0) b₁₁ (fun _ ↦ 0) ℓ
  have hA : ∀ s, A s = Matrix.of ![![b₁₁ s, 0, 0, b₁₁ s / ℓ s],
      ![0, 1 / b₁₁ s, ℓ s / b₁₁ s, 0]] := by
    intro s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, matrix2DCase2_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_zero, Real.sin_zero]
  have hd00 : HasDerivAt (fun s ↦ A s 0 0) (deriv b₁₁ t) t :=
    hasDerivAt_congr' hb₁₁.hasDerivAt (fun s ↦ by rw [hA s]; rfl) rfl
  have hd01 : HasDerivAt (fun s ↦ A s 0 1) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd02 : HasDerivAt (fun s ↦ A s 0 2) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd03 : HasDerivAt (fun s ↦ A s 0 3)
      ((deriv b₁₁ t * ℓ t - b₁₁ t * deriv ℓ t) / (ℓ t) ^ 2) t :=
    hasDerivAt_congr' (hb₁₁.hasDerivAt.div hℓ_diff.hasDerivAt hℓ)
      (fun s ↦ by rw [hA s]; rfl) rfl
  have hd10 : HasDerivAt (fun s ↦ A s 1 0) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd11 : HasDerivAt (fun s ↦ A s 1 1) (-deriv b₁₁ t / (b₁₁ t) ^ 2) t :=
    hasDerivAt_congr' (hasDerivAt_one_div' hb₁₁ hb) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd12 : HasDerivAt (fun s ↦ A s 1 2)
      ((deriv ℓ t * b₁₁ t - ℓ t * deriv b₁₁ t) / (b₁₁ t) ^ 2) t :=
    hasDerivAt_congr' (hℓ_diff.hasDerivAt.div hb₁₁.hasDerivAt hb)
      (fun s ↦ by rw [hA s]; rfl) rfl
  have hd13 : HasDerivAt (fun s ↦ A s 1 3) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero' hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one' hf₂
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_one' c₀ z
  change separatedCauchy2D A (spatialVec2DCase2 f₁ f₂) (fun w ↦ c₀ * w 1) y z t = _
  rw [separatedCauchy2D_fin_four']
  simp only [columnWronskian_fin_two', hd00.deriv, hd01.deriv, hd02.deriv, hd03.deriv,
    hd10.deriv, hd11.deriv, hd12.deriv, hd13.deriv, hA t, mat2x4_00', mat2x4_01', mat2x4_02',
    mat2x4_03', mat2x4_10', mat2x4_11', mat2x4_12', mat2x4_13', spatialMinor2D_apply',
    det2Vec_def, spatialGrad_apply, hp0, hp1, spatialVec2DCase2_zero, spatialVec2DCase2_one,
    spatialVec2DCase2_two, spatialVec2DCase2_three, partialDeriv_id_apply, hf10, hf11, hf20, hf21,
    fin2_zero_ne_one', fin2_one_ne_zero', ite_true, ite_false]
  field_simp; ring

private lemma case2_ode_wronskian_hasDerivAt (c₀ k₀ t : ℝ) (b₁₁ ℓ y y₃ : ℝ → ℝ)
    (hy_pos : 0 < y t) (hb_ne : b₁₁ t ≠ 0) (hℓ_ne : ℓ t ≠ 0)
    (hℓ_diff : DifferentiableAt ℝ ℓ t) (hy_diff : DifferentiableAt ℝ y t)
    (hb_eq : ∀ᶠ τ in nhds t, b₁₁ τ = deriv y τ)
    (hℓ_ode : ∀ᶠ τ in nhds t, deriv ℓ τ = (c₀ / 2) * y τ * ℓ τ)
    (hy_ode : ∀ᶠ τ in nhds t, deriv y τ = (k₀ * Real.sqrt (y τ) + c₀ * (y τ) ^ 3) / (10 * y τ))
    (hy₃ : HasDerivAt y₃ (ℓ t / b₁₁ t) t) :
    HasDerivAt (fun τ ↦ deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) 0 t ∧
    HasDerivAt (fun τ ↦ -deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * y₃ τ) 0 t := by
  have hy_t := hy_ode.self_of_nhds
  have hℓ_t := hℓ_ode.self_of_nhds
  have hb_t := hb_eq.self_of_nhds
  have hy_ne : y t ≠ 0 := hy_pos.ne'
  have hsqy : (Real.sqrt (y t)) ^ 2 = y t := Real.sq_sqrt hy_pos.le
  have hsqrt_ne : Real.sqrt (y t) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hdy := hy_diff.hasDerivAt
  have hdℓ := hℓ_diff.hasDerivAt
  have hdsqrt : HasDerivAt (fun τ ↦ Real.sqrt (y τ)) (deriv y t / (2 * Real.sqrt (y t))) t :=
    hasDerivAt_congr' ((Real.hasDerivAt_sqrt hy_ne).comp t hdy) (fun _ ↦ rfl) (by ring)
  have hypow3 : HasDerivAt (fun τ ↦ (y τ) ^ 3) (3 * (y t) ^ 2 * deriv y t) t :=
    hasDerivAt_congr' (hasDerivAt_pow_comp' 3 hdy) (fun _ ↦ rfl) (by push_cast; ring)
  let R : ℝ → ℝ := fun τ ↦ (k₀ * Real.sqrt (y τ) + c₀ * (y τ) ^ 3) / (10 * y τ)
  have hRt : R t = b₁₁ t := by dsimp only [R]; rw [hb_t, hy_t]
  have hRt_ne : R t ≠ 0 := by rw [hRt]; exact hb_ne
  have hdR : HasDerivAt R
      (((k₀ * (deriv y t / (2 * Real.sqrt (y t))) + c₀ * (3 * (y t) ^ 2 * deriv y t)) *
          (10 * y t) -
        (k₀ * Real.sqrt (y t) + c₀ * (y t) ^ 3) * (10 * deriv y t)) / (10 * y t) ^ 2) t :=
    ((hdsqrt.const_mul k₀).add (hypow3.const_mul c₀)).div (hdy.const_mul 10)
      (mul_ne_zero (by norm_num) hy_ne)
  have hdRsq : HasDerivAt (fun τ ↦ (R τ) ^ 2)
      (2 * R t * (((k₀ * (deriv y t / (2 * Real.sqrt (y t))) +
          c₀ * (3 * (y t) ^ 2 * deriv y t)) * (10 * y t) -
        (k₀ * Real.sqrt (y t) + c₀ * (y t) ^ 3) * (10 * deriv y t)) / (10 * y t) ^ 2)) t :=
    hasDerivAt_congr' (hasDerivAt_pow_comp' 2 hdR) (fun _ ↦ rfl) (by push_cast; ring)
  have hℓ_near : ∀ᶠ τ in nhds t, ℓ τ ≠ 0 := hℓ_diff.continuousAt.eventually_ne hℓ_ne
  have h643_near : (fun τ ↦ deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) =ᶠ[nhds t]
      fun τ ↦ ((c₀ / 2) * y τ / ℓ τ) * (R τ) ^ 2 := by
    filter_upwards [hb_eq, hℓ_ode, hy_ode, hℓ_near] with τ hbτ hℓτ hyτ hℓneτ
    rw [hbτ, hℓτ, hyτ]; dsimp only [R]; field_simp
  have h643 : HasDerivAt (fun τ ↦ deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) 0 t := by
    have hq1 := ((hdy.const_mul (c₀ / 2)).div hdℓ hℓ_ne).mul hdRsq
    have hd0 : HasDerivAt (fun τ ↦ ((c₀ / 2) * y τ / ℓ τ) * (R τ) ^ 2) 0 t := by
      refine hasDerivAt_congr' hq1 (fun _ ↦ rfl) ?_
      simp only [Pi.div_apply]
      dsimp only [R]
      rw [hℓ_t, hy_t]
      set r : ℝ := Real.sqrt (y t)
      have hr : y t = r ^ 2 := hsqy.symm
      rw [hr]
      have hr_ne : r ≠ 0 := hsqrt_ne
      field_simp
      ring
    exact hd0.congr_of_eventuallyEq h643_near
  have h644_near : (fun τ ↦ -deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * y₃ τ) =ᶠ[nhds t]
      fun τ ↦ -((c₀ / 2) * y τ * ℓ τ) / (R τ) ^ 2 + c₀ * y₃ τ := by
    filter_upwards [hb_eq, hℓ_ode, hy_ode] with τ hbτ hℓτ hyτ
    rw [hbτ, hℓτ, hyτ]
  have h644 : HasDerivAt (fun τ ↦ -deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * y₃ τ) 0 t := by
    have hnum := (((hdy.const_mul (c₀ / 2)).mul hdℓ).neg)
    have hq := (hnum.div hdRsq (pow_ne_zero 2 hRt_ne)).add (hy₃.const_mul c₀)
    have hd0 : HasDerivAt (fun τ ↦ -((c₀ / 2) * y τ * ℓ τ) / (R τ) ^ 2 + c₀ * y₃ τ) 0 t := by
      refine hasDerivAt_congr' hq (fun _ ↦ rfl) ?_
      simp only [Pi.mul_apply, Pi.neg_apply]
      rw [← hRt]; dsimp only [R]
      rw [hℓ_t, hy_t]
      have hRnum_ne : k₀ * Real.sqrt (y t) + c₀ * (y t) ^ 3 ≠ 0 := by
        intro hz; apply hRt_ne; dsimp only [R]; rw [hz, zero_div]
      set r : ℝ := Real.sqrt (y t)
      have hr : y t = r ^ 2 := hsqy.symm
      rw [hr] at hRnum_ne ⊢
      have hr_ne : r ≠ 0 := hsqrt_ne
      field_simp
      ring
    exact hd0.congr_of_eventuallyEq h644_near
  exact ⟨h643, h644⟩

/-- Case 2 ODE reduction bridge (`main.tex:643-650`): under $b_{11} = y'$,
$\ell' = (c_0 / 2) y \ell$, and $y' = (k_0 \sqrt{y} + c_0 y^3) / (10 y)$ with $y > 0$,
$b_{11} \ne 0$, $\ell \ne 0$, and $y_3' = \ell / b_{11}$, the time derivatives of both Wronskian
equations $(\ell' / \ell^2) b_{11}^2 = c_{14}$ and $-\ell' / b_{11}^2 + c_0 y_3 = c_{23}$
vanish. -/
theorem case2_ode_implies_wronskian_deriv_zero (c₀ k₀ t : ℝ) (b₁₁ ℓ y y₃ : ℝ → ℝ)
    (hy_pos : 0 < y t) (hb_ne : b₁₁ t ≠ 0) (hℓ_ne : ℓ t ≠ 0)
    (hℓ_diff : DifferentiableAt ℝ ℓ t) (hy_diff : DifferentiableAt ℝ y t)
    (hb_eq : ∀ᶠ τ in nhds t, b₁₁ τ = deriv y τ)
    (hℓ_ode : ∀ᶠ τ in nhds t, deriv ℓ τ = (c₀ / 2) * y τ * ℓ τ)
    (hy_ode : ∀ᶠ τ in nhds t, deriv y τ = (k₀ * Real.sqrt (y τ) + c₀ * (y τ) ^ 3) / (10 * y τ))
    (hy₃ : HasDerivAt y₃ (ℓ t / b₁₁ t) t) :
    deriv (fun τ ↦ deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) t = 0 ∧
    deriv (fun τ ↦ -deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * y₃ τ) t = 0 := by
  obtain ⟨h1, h2⟩ := case2_ode_wronskian_hasDerivAt c₀ k₀ t b₁₁ ℓ y y₃
    hy_pos hb_ne hℓ_ne hℓ_diff hy_diff hb_eq hℓ_ode hy_ode hy₃
  exact ⟨h1.deriv, h2.deriv⟩

/-- Corollary of `separatedCauchy2D_matrix2DCase2` and `case2_ode_implies_wronskian_deriv_zero`:
along any smooth solution of the Case 2 ODE system (`main.tex:646-650`) with antiderivatives
$y_0' = 0$ and $y_2' = \ell / b_{11}$, the time derivative of the separated Cauchy invariant
vanishes. -/
theorem case2_ode_implies_cauchy_deriv_zero (f₁ f₂ : ℝ → ℝ) (b₁₁ ℓ y : ℝ → ℝ)
    (c₀ k₀ : ℝ) (yVec : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hy_pos : 0 < y t) (hb_ne : b₁₁ t ≠ 0) (hℓ_ne : ℓ t ≠ 0)
    (hdiff : ∀ᶠ τ in nhds t,
      DifferentiableAt ℝ b₁₁ τ ∧ DifferentiableAt ℝ ℓ τ ∧ DifferentiableAt ℝ y τ)
    (hb_eq : ∀ᶠ τ in nhds t, b₁₁ τ = deriv y τ)
    (hℓ_ode : ∀ᶠ τ in nhds t, deriv ℓ τ = (c₀ / 2) * y τ * ℓ τ)
    (hy_ode : ∀ᶠ τ in nhds t, deriv y τ = (k₀ * Real.sqrt (y τ) + c₀ * (y τ) ^ 3) / (10 * y τ))
    (hy₀ : HasDerivAt (yVec 0) 0 t) (hy₂ : HasDerivAt (yVec 2) (ℓ t / b₁₁ t) t) :
    deriv (fun τ ↦ separatedCauchy2D (matrix2DCase2 (fun _ ↦ 0) b₁₁ (fun _ ↦ 0) ℓ)
      (spatialVec2DCase2 f₁ f₂) (fun w ↦ c₀ * w 1) yVec z τ) t = 0 := by
  obtain ⟨hb_diff, hℓ_diff, hy_diff⟩ := hdiff.self_of_nhds
  have hb_near : ∀ᶠ τ in nhds t, b₁₁ τ ≠ 0 := hb_diff.continuousAt.eventually_ne hb_ne
  have hℓ_near : ∀ᶠ τ in nhds t, ℓ τ ≠ 0 := hℓ_diff.continuousAt.eventually_ne hℓ_ne
  have hnear : (fun τ ↦ separatedCauchy2D (matrix2DCase2 (fun _ ↦ 0) b₁₁ (fun _ ↦ 0) ℓ)
        (spatialVec2DCase2 f₁ f₂) (fun w ↦ c₀ * w 1) yVec z τ) =ᶠ[nhds t]
      fun τ ↦
        (deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) * deriv f₂ (z 1) +
          (-deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * yVec 2 τ) * (-deriv f₁ (z 0)) - c₀ * yVec 0 τ := by
    filter_upwards [hdiff, hb_near, hℓ_near] with τ hdiffτ hbτ hℓτ
    exact separatedCauchy2D_matrix2DCase2 f₁ f₂ b₁₁ ℓ c₀ yVec z τ
      hf₁ hf₂ hbτ hℓτ hdiffτ.1 hdiffτ.2.1
  obtain ⟨hd1, hd2⟩ := case2_ode_wronskian_hasDerivAt c₀ k₀ t b₁₁ ℓ y (yVec 2)
    hy_pos hb_ne hℓ_ne hℓ_diff hy_diff hb_eq hℓ_ode hy_ode hy₂
  have hall : HasDerivAt (fun τ ↦
      (deriv ℓ τ / (ℓ τ) ^ 2 * (b₁₁ τ) ^ 2) * deriv f₂ (z 1) +
        (-deriv ℓ τ / (b₁₁ τ) ^ 2 + c₀ * yVec 2 τ) * (-deriv f₁ (z 0)) - c₀ * yVec 0 τ) 0 t :=
    hasDerivAt_congr' (((hd1.mul_const _).add (hd2.mul_const _)).sub (hy₀.const_mul c₀))
      (fun _ ↦ rfl) (by ring)
  exact (hall.congr_of_eventuallyEq hnear).deriv

/-! ### Section 5: Case 3 separated Cauchy invariant and ODE bridge (`main.tex:686-692`) -/

/-- Separated Cauchy invariant formula for Section 4.2.3 (Case 3, `main.tex:686-692`) with
$\theta = 0$ and $\rho(z) = c_1 z_1 + c_2 z_2$. -/
theorem separatedCauchy2D_matrix2DCase3 (f₁ f₂ : ℝ → ℝ) (b₁₂ b₁₃ ℓ : ℝ → ℝ)
    (c₁ c₂ : ℝ) (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 0)) (hb : b₁₃ t ≠ 0)
    (hb₁₂ : DifferentiableAt ℝ b₁₂ t) (hb₁₃ : DifferentiableAt ℝ b₁₃ t)
    (hℓ : DifferentiableAt ℝ ℓ t) :
    separatedCauchy2D (matrix2DCase3 (fun _ ↦ 0) b₁₂ b₁₃ ℓ)
        (spatialVec2DCase3 f₁ f₂) (fun w ↦ c₁ * w 0 + c₂ * w 1) y z t =
      (deriv ℓ t * ((b₁₂ t) ^ 2 + 1 / (b₁₃ t) ^ 2) + c₁ * y 1 t - c₂ * y 0 t) +
        (2 * b₁₂ t * b₁₃ t * deriv ℓ t + c₁ * y 2 t - c₂ * y 3 t) * deriv f₁ (z 0) +
        ((b₁₂ t * deriv b₁₃ t - b₁₃ t * deriv b₁₂ t) - c₂ * y 2 t) *
          (z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0)) +
        ((b₁₃ t) ^ 2 * deriv ℓ t) * (deriv f₁ (z 0)) ^ 2 := by
  let A := matrix2DCase3 (fun _ ↦ 0) b₁₂ b₁₃ ℓ
  have hA : ∀ s, A s = Matrix.of ![![ℓ s * b₁₂ s, b₁₂ s, b₁₃ s, ℓ s * b₁₃ s],
      ![-ℓ s / b₁₃ s, -1 / b₁₃ s, 0, 0]] := by
    intro s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, matrix2DCase3_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_zero, Real.sin_zero]
  have hd00 : HasDerivAt (fun s ↦ A s 0 0) (deriv ℓ t * b₁₂ t + ℓ t * deriv b₁₂ t) t :=
    hasDerivAt_congr' (hℓ.hasDerivAt.mul hb₁₂.hasDerivAt) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd01 : HasDerivAt (fun s ↦ A s 0 1) (deriv b₁₂ t) t :=
    hasDerivAt_congr' hb₁₂.hasDerivAt (fun s ↦ by rw [hA s]; rfl) rfl
  have hd02 : HasDerivAt (fun s ↦ A s 0 2) (deriv b₁₃ t) t :=
    hasDerivAt_congr' hb₁₃.hasDerivAt (fun s ↦ by rw [hA s]; rfl) rfl
  have hd03 : HasDerivAt (fun s ↦ A s 0 3) (deriv ℓ t * b₁₃ t + ℓ t * deriv b₁₃ t) t :=
    hasDerivAt_congr' (hℓ.hasDerivAt.mul hb₁₃.hasDerivAt) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd10 : HasDerivAt (fun s ↦ A s 1 0)
      ((-deriv ℓ t * b₁₃ t - (-ℓ t) * deriv b₁₃ t) / (b₁₃ t) ^ 2) t :=
    hasDerivAt_congr' ((hℓ.hasDerivAt.neg).div hb₁₃.hasDerivAt hb) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd11 : HasDerivAt (fun s ↦ A s 1 1) (deriv b₁₃ t / (b₁₃ t) ^ 2) t :=
    hasDerivAt_congr' (hasDerivAt_one_div' hb₁₃ hb).neg
      (fun s ↦ by rw [hA s]; simp [neg_div]) (by ring)
  have hd12 : HasDerivAt (fun s ↦ A s 1 2) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  have hd13 : HasDerivAt (fun s ↦ A s 1 3) 0 t :=
    hasDerivAt_congr' (hasDerivAt_const t 0) (fun s ↦ by rw [hA s]; rfl) rfl
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero' hf₁
  obtain ⟨hdf10, hdf11⟩ := partialDeriv_comp_zero' hdf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_zero' hf₂
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_comb c₁ c₂ z
  have hv20 : partialDeriv 0 (fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0) + f₂ (w 0)) z =
      z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0) := by
    rw [partialDeriv_add 0 (f := fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0))
        (g := fun w : Fin 2 → ℝ ↦ f₂ (w 0))
        ((differentiableAt_coord' 1 z).mul (differentiableAt_comp_coord' 0 hdf₁))
        (differentiableAt_comp_coord' 0 hf₂),
      partialDeriv_mul 0 (f := fun w : Fin 2 → ℝ ↦ w 1)
        (g := fun w : Fin 2 → ℝ ↦ deriv f₁ (w 0))
        (differentiableAt_coord' 1 z) (differentiableAt_comp_coord' 0 hdf₁),
      partialDeriv_id_apply, hdf10, hf20]
    simp
  have hv21 : partialDeriv 1 (fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0) + f₂ (w 0)) z =
      deriv f₁ (z 0) := by
    rw [partialDeriv_add 1 (f := fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0))
        (g := fun w : Fin 2 → ℝ ↦ f₂ (w 0))
        ((differentiableAt_coord' 1 z).mul (differentiableAt_comp_coord' 0 hdf₁))
        (differentiableAt_comp_coord' 0 hf₂),
      partialDeriv_mul 1 (f := fun w : Fin 2 → ℝ ↦ w 1)
        (g := fun w : Fin 2 → ℝ ↦ deriv f₁ (w 0))
        (differentiableAt_coord' 1 z) (differentiableAt_comp_coord' 0 hdf₁),
      partialDeriv_id_apply, hdf11, hf21]
    simp
  change separatedCauchy2D A (spatialVec2DCase3 f₁ f₂) (fun w ↦ c₁ * w 0 + c₂ * w 1) y z t = _
  rw [separatedCauchy2D_fin_four']
  simp only [columnWronskian_fin_two', hd00.deriv, hd01.deriv, hd02.deriv, hd03.deriv,
    hd10.deriv, hd11.deriv, hd12.deriv, hd13.deriv, hA t, mat2x4_00', mat2x4_01', mat2x4_02',
    mat2x4_03', mat2x4_10', mat2x4_11', mat2x4_12', mat2x4_13', spatialMinor2D_apply',
    det2Vec_def, spatialGrad_apply, hp0, hp1, spatialVec2DCase3_zero, spatialVec2DCase3_one,
    spatialVec2DCase3_two, spatialVec2DCase3_three, partialDeriv_id_apply, hv20, hv21, hf10, hf11,
    fin2_zero_ne_one', fin2_one_ne_zero', ite_true, ite_false]
  field_simp; ring

/-- Case 3 Wronskian ODE bridge (`main.tex:686-692`): along any smooth solution of
$\ell' = k_0 / b_{13}^2$, $b_{13}' = (c_2 \ell - c_1) b_{13}^4 / (4 k_0)$,
$b_{12}' = (c_2 \ell - c_1) b_{12} b_{13}^3 / (4 k_0)$ with $k_0 \ne 0$, $b_{13} \ne 0$, and
antiderivatives $y_0' = -\ell / b_{13}$, $y_1' = -1 / b_{13}$, $y_2' = 0$, $y_3' = 0$, the time
derivative of the separated Cauchy invariant vanishes. -/
theorem case3_ode_implies_cauchy_deriv_zero (f₁ f₂ : ℝ → ℝ) (b₁₂ b₁₃ ℓ : ℝ → ℝ)
    (k₀ c₁ c₂ : ℝ) (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (hk₀ : k₀ ≠ 0) (hb_ne : b₁₃ t ≠ 0)
    (hdiff : ∀ᶠ τ in nhds t,
      DifferentiableAt ℝ b₁₂ τ ∧ DifferentiableAt ℝ b₁₃ τ ∧ DifferentiableAt ℝ ℓ τ)
    (hℓ_ode : ∀ᶠ τ in nhds t, deriv ℓ τ = k₀ / (b₁₃ τ) ^ 2)
    (hb₁₃_ode : ∀ᶠ τ in nhds t, deriv b₁₃ τ = (c₂ * ℓ τ - c₁) * (b₁₃ τ) ^ 4 / (4 * k₀))
    (hb₁₂_ode : ∀ᶠ τ in nhds t, deriv b₁₂ τ = (c₂ * ℓ τ - c₁) * b₁₂ τ * (b₁₃ τ) ^ 3 / (4 * k₀))
    (hy₀ : HasDerivAt (y 0) (-ℓ t / b₁₃ t) t) (hy₁ : HasDerivAt (y 1) (-1 / b₁₃ t) t)
    (hy₂ : HasDerivAt (y 2) 0 t) (hy₃ : HasDerivAt (y 3) 0 t) :
    deriv (fun τ ↦ separatedCauchy2D (matrix2DCase3 (fun _ ↦ 0) b₁₂ b₁₃ ℓ)
      (spatialVec2DCase3 f₁ f₂) (fun w ↦ c₁ * w 0 + c₂ * w 1) y z τ) t = 0 := by
  obtain ⟨hb₁₂_t, hb₁₃_t, _⟩ := hdiff.self_of_nhds
  have hb₁₃_t_ode := hb₁₃_ode.self_of_nhds
  have hb₁₂_t_ode := hb₁₂_ode.self_of_nhds
  have hb_near : ∀ᶠ τ in nhds t, b₁₃ τ ≠ 0 := hb₁₃_t.continuousAt.eventually_ne hb_ne
  have hnear : (fun τ ↦ separatedCauchy2D (matrix2DCase3 (fun _ ↦ 0) b₁₂ b₁₃ ℓ)
        (spatialVec2DCase3 f₁ f₂) (fun w ↦ c₁ * w 0 + c₂ * w 1) y z τ) =ᶠ[nhds t]
      fun τ ↦
        (k₀ * (b₁₂ τ / b₁₃ τ) ^ 2 + k₀ / (b₁₃ τ) ^ 4 + c₁ * y 1 τ - c₂ * y 0 τ) +
          (2 * k₀ * (b₁₂ τ / b₁₃ τ) + c₁ * y 2 τ - c₂ * y 3 τ) * deriv f₁ (z 0) +
          (-c₂ * y 2 τ) * (z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0)) +
          k₀ * (deriv f₁ (z 0)) ^ 2 := by
    filter_upwards [hdiff, hb_near, hℓ_ode, hb₁₃_ode, hb₁₂_ode] with
      τ hdiffτ hbτ hℓτ hb₁₃τ hb₁₂τ
    rw [separatedCauchy2D_matrix2DCase3 f₁ f₂ b₁₂ b₁₃ ℓ c₁ c₂ y z τ
      hf₁ hdf₁ hf₂ hbτ hdiffτ.1 hdiffτ.2.1 hdiffτ.2.2, hℓτ, hb₁₃τ, hb₁₂τ]
    field_simp; ring
  have hratio : HasDerivAt (fun τ ↦ b₁₂ τ / b₁₃ τ) 0 t := by
    have hq := hb₁₂_t.hasDerivAt.div hb₁₃_t.hasDerivAt hb_ne
    refine hasDerivAt_congr' hq (fun _ ↦ rfl) ?_
    rw [hb₁₂_t_ode, hb₁₃_t_ode]; field_simp; ring
  have hratio_sq : HasDerivAt (fun τ ↦ k₀ * (b₁₂ τ / b₁₃ τ) ^ 2) 0 t := by
    have h2 := (hasDerivAt_pow_comp' 2 hratio).const_mul k₀
    exact hasDerivAt_congr' h2 (fun _ ↦ rfl) (by ring)
  have hpow4 : HasDerivAt (fun τ ↦ (b₁₃ τ) ^ 4) (4 * (b₁₃ t) ^ 3 * deriv b₁₃ t) t :=
    hasDerivAt_congr' (hasDerivAt_pow_comp' 4 hb₁₃_t.hasDerivAt) (fun _ ↦ rfl) (by push_cast; ring)
  have hinv4 : HasDerivAt (fun τ ↦ k₀ / (b₁₃ τ) ^ 4) ((c₁ - c₂ * ℓ t) / b₁₃ t) t := by
    have hq := (hasDerivAt_const t k₀).div hpow4 (pow_ne_zero 4 hb_ne)
    refine hasDerivAt_congr' hq (fun _ ↦ rfl) ?_
    rw [hb₁₃_t_ode]; field_simp; ring
  have ht1 : HasDerivAt (fun τ ↦ k₀ * (b₁₂ τ / b₁₃ τ) ^ 2 + k₀ / (b₁₃ τ) ^ 4 +
      c₁ * y 1 τ - c₂ * y 0 τ) 0 t := by
    have h := ((hratio_sq.add hinv4).add (hy₁.const_mul c₁)).sub (hy₀.const_mul c₂)
    refine hasDerivAt_congr' h (fun _ ↦ rfl) ?_
    field_simp; ring
  have ht2 : HasDerivAt (fun τ ↦ (2 * k₀ * (b₁₂ τ / b₁₃ τ) + c₁ * y 2 τ - c₂ * y 3 τ) *
      deriv f₁ (z 0)) 0 t := by
    have h := (((hratio.const_mul (2 * k₀)).add (hy₂.const_mul c₁)).sub
      (hy₃.const_mul c₂)).mul_const (deriv f₁ (z 0))
    exact hasDerivAt_congr' h (fun _ ↦ rfl) (by ring)
  have ht3 : HasDerivAt (fun τ ↦ (-c₂ * y 2 τ) *
      (z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0))) 0 t :=
    hasDerivAt_congr' ((hy₂.const_mul (-c₂)).mul_const _) (fun _ ↦ rfl) (by ring)
  have ht4 : HasDerivAt (fun _ : ℝ ↦ k₀ * (deriv f₁ (z 0)) ^ 2) 0 t := hasDerivAt_const t _
  have hall : HasDerivAt (fun τ ↦
      (k₀ * (b₁₂ τ / b₁₃ τ) ^ 2 + k₀ / (b₁₃ τ) ^ 4 + c₁ * y 1 τ - c₂ * y 0 τ) +
        (2 * k₀ * (b₁₂ τ / b₁₃ τ) + c₁ * y 2 τ - c₂ * y 3 τ) * deriv f₁ (z 0) +
        (-c₂ * y 2 τ) * (z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0)) +
        k₀ * (deriv f₁ (z 0)) ^ 2) 0 t :=
    hasDerivAt_congr' (((ht1.add ht2).add ht3).add ht4) (fun _ ↦ rfl) (by ring)
  exact (hall.congr_of_eventuallyEq hnear).deriv

end Papers.arxiv_2309_09692
