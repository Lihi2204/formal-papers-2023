module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic KKT System and Quartic Reduction for Pointwise P-Optimization

Formalizes the pure matrix-algebra, Lagrangian/KKT system, and quartic reduction for the pointwise
symmetric `2 × 2` matrix optimization problem from Section 2.2 of Bertens, Anthonissen, ten Thije
Boonkkamp, and IJzerman (arXiv:2303.15459):

1. Symmetric `2 × 2` matrix coordinates `symMat2`, the Lagrangian `lagrangianP`, the KKT system
   `IsPKKT`, and hyperbolic constraint membership `symMat2_mem_hyperbolicSet`.
2. Linear matrix system `lambdaMatrix`, its determinant and explicit inverse `lambdaInvMatrix`,
   and unique coordinate inversion away from `λ = ±1`.
3. Determinant and trace identities (`det_Ds_eq_of_isPKKT`, `trace_Ds_eq_of_isPKKT`), the quartic
   reduction `quarticLambdaPoly`, and the non-degenerate KKT witness
   `exists_nondegenerate_isPKKT_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

noncomputable section

open scoped Matrix

/-! ### 1. Symmetric 2×2 Coordinates, Lagrangian, and KKT System -/

/-- Symmetric `2 × 2` real matrix with diagonal `(p₁₁, p₂₂)` and off-diagonal `p₁₂`. -/
def symMat2 (p₁₁ p₂₂ p₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p₁₁, p₁₂], ![p₁₂, p₂₂]]

theorem symMat2_def :
    symMat2 = fun p₁₁ p₂₂ p₁₂ : ℝ ↦ Matrix.of ![![p₁₁, p₁₂], ![p₁₂, p₂₂]] := by
  funext p₁₁ p₂₂ p₁₂
  rw [symMat2]

@[simp, grind =]
theorem symMat2_apply (p₁₁ p₂₂ p₁₂ : ℝ) (i j : Fin 2) :
    symMat2 p₁₁ p₂₂ p₁₂ i j = ![![p₁₁, p₁₂], ![p₁₂, p₂₂]] i j := by
  rw [symMat2]
  rfl

/-- Every matrix `symMat2 p₁₁ p₂₂ p₁₂` is symmetric. -/
theorem symMat2_isSymm (p₁₁ p₂₂ p₁₂ : ℝ) : (symMat2 p₁₁ p₂₂ p₁₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `symMat2 p₁₁ p₂₂ p₁₂` equals `p₁₁ * p₂₂ - p₁₂ ^ 2`. -/
theorem det_symMat2 (p₁₁ p₂₂ p₁₂ : ℝ) :
    (symMat2 p₁₁ p₂₂ p₁₂).det = p₁₁ * p₂₂ - p₁₂ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Trace of `symMat2 p₁₁ p₂₂ p₁₂` equals `p₁₁ + p₂₂`. -/
theorem trace_symMat2 (p₁₁ p₂₂ p₁₂ : ℝ) :
    (symMat2 p₁₁ p₂₂ p₁₂).trace = p₁₁ + p₂₂ := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Any symmetric `2 × 2` matrix equals `symMat2 (P 0 0) (P 1 1) (P 0 1)`. -/
theorem symMat2_eq_self {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    symMat2 (P 0 0) (P 1 1) (P 0 1) = P := by
  have h10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10]

/-- Pointwise Lagrangian `Λ(p₁₁, p₂₂, p₁₂, λ)` for minimizing `Fₛ` subject to
`p₁₁ * p₂₂ - p₁₂² + f² = 0`. -/
def lagrangianP (d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((p₁₁ - d₁₁) ^ 2 + 2 * (p₁₂ - dₛ) ^ 2 + (p₂₂ - d₂₂) ^ 2) +
    lam * (p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2)

theorem lagrangianP_def :
    lagrangianP = fun d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ ↦
      (1 / 2 : ℝ) * ((p₁₁ - d₁₁) ^ 2 + 2 * (p₁₂ - dₛ) ^ 2 + (p₂₂ - d₂₂) ^ 2) +
        lam * (p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2) := by
  funext d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam
  rw [lagrangianP]

@[simp, grind =]
theorem lagrangianP_apply (d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ) :
    lagrangianP d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam =
      2⁻¹ * ((p₁₁ - d₁₁) ^ 2 + 2 * (p₁₂ - dₛ) ^ 2 + (p₂₂ - d₂₂) ^ 2) +
        lam * (p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2) := by
  rw [lagrangianP, one_div]

/-- KKT optimality system (critical point equations for `lagrangianP`). -/
def IsPKKT (d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ) : Prop :=
  p₁₁ + lam * p₂₂ = d₁₁ ∧
    lam * p₁₁ + p₂₂ = d₂₂ ∧
    (1 - lam) * p₁₂ = dₛ ∧
    p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2)

theorem isPKKT_def :
    IsPKKT = fun d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ ↦
      p₁₁ + lam * p₂₂ = d₁₁ ∧
        lam * p₁₁ + p₂₂ = d₂₂ ∧
        (1 - lam) * p₁₂ = dₛ ∧
        p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2) := by
  funext d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam
  rw [IsPKKT]

@[simp, grind =]
theorem isPKKT_iff (d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ) :
    IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam ↔
      p₁₁ + lam * p₂₂ = d₁₁ ∧
        lam * p₁₁ + p₂₂ = d₂₂ ∧
        (1 - lam) * p₁₂ = dₛ ∧
        p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2) := by
  rw [IsPKKT]

/-- Witness matrix `symMat2 1 (-(f ^ 2)) 0` lies in the hyperbolic constraint set. -/
theorem symMat2_mem_hyperbolicSet (f : ℝ) :
    symMat2 1 (-(f ^ 2)) 0 ∈
      {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} := by
  refine ⟨symMat2_isSymm 1 (-(f ^ 2)) 0, ?_⟩
  rw [det_symMat2]
  ring

/-! ### 2. Linear Matrix System and Quartic Reduction -/

/-- Coefficient matrix `Λ_mat(λ)` of the linear KKT equations `Λ_mat(λ) p = d`. -/
def lambdaMatrix (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, lam, 0], ![lam, 1, 0], ![0, 0, 1 - lam]]

theorem lambdaMatrix_def :
    lambdaMatrix = fun lam : ℝ ↦
      Matrix.of ![![1, lam, 0], ![lam, 1, 0], ![0, 0, 1 - lam]] := by
  funext lam
  rw [lambdaMatrix]

@[simp, grind =]
theorem lambdaMatrix_apply (lam : ℝ) (i j : Fin 3) :
    lambdaMatrix lam i j = ![![1, lam, 0], ![lam, 1, 0], ![0, 0, 1 - lam]] i j := by
  rw [lambdaMatrix]
  rfl

/-- Determinant formula `det(Λ_mat(λ)) = (1 - λ)² (1 + λ)`. -/
theorem det_lambdaMatrix (lam : ℝ) :
    (lambdaMatrix lam).det = (1 - lam) ^ 2 * (1 + lam) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Matrix form of the KKT system `IsPKKT`: `Λ_mat(λ) *ᵥ p = d` together with the determinant
constraint `p₁₁ p₂₂ - p₁₂² = -f²`. -/
theorem isPKKT_iff_lambdaMatrix (d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ) :
    IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam ↔
      lambdaMatrix lam *ᵥ ![p₁₁, p₂₂, p₁₂] = ![d₁₁, d₂₂, dₛ] ∧
        p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2) := by
  rw [isPKKT_iff]
  have hvec : lambdaMatrix lam *ᵥ ![p₁₁, p₂₂, p₁₂] = ![d₁₁, d₂₂, dₛ] ↔
      p₁₁ + lam * p₂₂ = d₁₁ ∧ lam * p₁₁ + p₂₂ = d₂₂ ∧ (1 - lam) * p₁₂ = dₛ := by
    rw [funext_iff]
    constructor
    · intro h
      have h0 : p₁₁ + lam * p₂₂ = d₁₁ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h 0
      have h1 : lam * p₁₁ + p₂₂ = d₂₂ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h 1
      have h2 : (1 - lam) * p₁₂ = dₛ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h 2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  rw [hvec, and_assoc, and_assoc]

/-- Explicit inverse matrix `Λ_mat(λ)⁻¹` for `λ ≠ ±1`. -/
def lambdaInvMatrix (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - lam ^ 2)⁻¹ • Matrix.of ![![1, -lam, 0], ![-lam, 1, 0], ![0, 0, 1 + lam]]

theorem lambdaInvMatrix_def :
    lambdaInvMatrix = fun lam : ℝ ↦
      (1 - lam ^ 2)⁻¹ • Matrix.of ![![1, -lam, 0], ![-lam, 1, 0], ![0, 0, 1 + lam]] := by
  funext lam
  rw [lambdaInvMatrix]

@[simp, grind =]
theorem lambdaInvMatrix_apply (lam : ℝ) (i j : Fin 3) :
    lambdaInvMatrix lam i j =
      (1 - lam ^ 2)⁻¹ * ![![1, -lam, 0], ![-lam, 1, 0], ![0, 0, 1 + lam]] i j := by
  rw [lambdaInvMatrix]
  rfl

private theorem one_sub_sq_ne_zero {lam : ℝ} (h1 : lam ≠ 1) (h2 : lam ≠ -1) :
    1 - lam ^ 2 ≠ 0 := by
  have hfac : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr h1.symm) (by intro h; apply h2; linarith)

/-- Right inverse identity `Λ_mat(λ) * Λ_mat(λ)⁻¹ = 1` when `λ ≠ 1` and `λ ≠ -1`. -/
theorem lambdaMatrix_mul_lambdaInvMatrix {lam : ℝ} (h1 : lam ≠ 1) (h2 : lam ≠ -1) :
    lambdaMatrix lam * lambdaInvMatrix lam = 1 := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hne] <;> ring

/-- Left inverse identity `Λ_mat(λ)⁻¹ * Λ_mat(λ) = 1` when `λ ≠ 1` and `λ ≠ -1`. -/
theorem lambdaInvMatrix_mul_lambdaMatrix {lam : ℝ} (h1 : lam ≠ 1) (h2 : lam ≠ -1) :
    lambdaInvMatrix lam * lambdaMatrix lam = 1 := by
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hne] <;> ring

/-- Unique solution `p = Λ_mat(λ)⁻¹ *ᵥ d` of `Λ_mat(λ) *ᵥ p = d` when `λ ≠ ±1`. -/
theorem lambdaInvMatrix_mulVec_iff {lam : ℝ} (h1 : lam ≠ 1) (h2 : lam ≠ -1)
    (p d : Fin 3 → ℝ) :
    lambdaMatrix lam *ᵥ p = d ↔ p = lambdaInvMatrix lam *ᵥ d := by
  constructor
  · intro h
    calc
      p = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ p := (Matrix.one_mulVec p).symm
      _ = (lambdaInvMatrix lam * lambdaMatrix lam) *ᵥ p := by
        rw [lambdaInvMatrix_mul_lambdaMatrix h1 h2]
      _ = lambdaInvMatrix lam *ᵥ (lambdaMatrix lam *ᵥ p) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = lambdaInvMatrix lam *ᵥ d := by rw [h]
  · intro h
    calc
      lambdaMatrix lam *ᵥ p = lambdaMatrix lam *ᵥ (lambdaInvMatrix lam *ᵥ d) := by rw [h]
      _ = (lambdaMatrix lam * lambdaInvMatrix lam) *ᵥ d := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ d := by rw [lambdaMatrix_mul_lambdaInvMatrix h1 h2]
      _ = d := Matrix.one_mulVec d

/-- Explicit coordinate solution `(p₁₁, p₂₂, p₁₂)` of `Λ_mat(λ) *ᵥ p = d` when `λ ≠ ±1`. -/
theorem lambdaMatrix_mulVec_eq_iff_coords {lam : ℝ} (h1 : lam ≠ 1) (h2 : lam ≠ -1)
    (p₁₁ p₂₂ p₁₂ d₁₁ d₂₂ dₛ : ℝ) :
    lambdaMatrix lam *ᵥ ![p₁₁, p₂₂, p₁₂] = ![d₁₁, d₂₂, dₛ] ↔
      p₁₁ = (lam * d₂₂ - d₁₁) / (lam ^ 2 - 1) ∧
        p₂₂ = (lam * d₁₁ - d₂₂) / (lam ^ 2 - 1) ∧
        p₁₂ = dₛ / (1 - lam) := by
  rw [lambdaInvMatrix_mulVec_iff h1 h2, funext_iff]
  have hne : 1 - lam ^ 2 ≠ 0 := one_sub_sq_ne_zero h1 h2
  have hne' : lam ^ 2 - 1 ≠ 0 := by intro h; apply hne; linarith
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hr0 : (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 0 =
      (1 - lam ^ 2)⁻¹ * d₁₁ + -((1 - lam ^ 2)⁻¹ * lam * d₂₂) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hr1 : (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 1 =
      -((1 - lam ^ 2)⁻¹ * lam * d₁₁) + (1 - lam ^ 2)⁻¹ * d₂₂ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hr2 : (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 2 =
      (1 - lam ^ 2)⁻¹ * (1 + lam) * dₛ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  constructor
  · intro h
    have h0 : p₁₁ = (1 - lam ^ 2)⁻¹ * d₁₁ + -((1 - lam ^ 2)⁻¹ * lam * d₂₂) := by
      simpa [hr0] using h 0
    have h1' : p₂₂ = -((1 - lam ^ 2)⁻¹ * lam * d₁₁) + (1 - lam ^ 2)⁻¹ * d₂₂ := by
      simpa [hr1] using h 1
    have h2' : p₁₂ = (1 - lam ^ 2)⁻¹ * (1 + lam) * dₛ := by
      simpa [hr2] using h 2
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; field_simp [hne, hne']; ring
    · rw [h1']; field_simp [hne, hne']; ring
    · rw [h2']; field_simp [hne, h1m]; ring
  · rintro ⟨hp11, hp22, hp12⟩ i
    fin_cases i
    · change p₁₁ = (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 0
      rw [hp11, hr0]; field_simp [hne, hne']; ring
    · change p₂₂ = (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 1
      rw [hp22, hr1]; field_simp [hne, hne']; ring
    · change p₁₂ = (lambdaInvMatrix lam *ᵥ ![d₁₁, d₂₂, dₛ]) 2
      rw [hp12, hr2]; field_simp [hne, h1m]; ring

/-- Determinant identity `d₁₁ d₂₂ - dₛ² = λ (p₁₁ + p₂₂)² - (λ - 1)² f²` for KKT points. -/
theorem det_Ds_eq_of_isPKKT {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    d₁₁ * d₂₂ - dₛ ^ 2 = lam * (p₁₁ + p₂₂) ^ 2 - (lam - 1) ^ 2 * f ^ 2 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [← h1, ← h2, ← h3]
  have hp12 : p₁₂ ^ 2 = p₁₁ * p₂₂ + f ^ 2 := by linarith
  calc
    (p₁₁ + lam * p₂₂) * (lam * p₁₁ + p₂₂) - ((1 - lam) * p₁₂) ^ 2
        = (p₁₁ + lam * p₂₂) * (lam * p₁₁ + p₂₂) - (1 - lam) ^ 2 * (p₁₁ * p₂₂ + f ^ 2) := by
          rw [mul_pow, hp12]
    _ = lam * (p₁₁ + p₂₂) ^ 2 - (lam - 1) ^ 2 * f ^ 2 := by ring

/-- Trace identity `d₁₁ + d₂₂ = (λ + 1) (p₁₁ + p₂₂)` for KKT points. -/
theorem trace_Ds_eq_of_isPKKT {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    d₁₁ + d₂₂ = (lam + 1) * (p₁₁ + p₂₂) := by
  rcases h with ⟨h1, h2, _, _⟩
  rw [← h1, ← h2]
  ring

/-- Quartic polynomial in `λ` satisfied by the Lagrange multiplier of any KKT solution. -/
def quarticLambdaPoly (d₁₁ d₂₂ dₛ f lam : ℝ) : ℝ :=
  f ^ 2 * (lam ^ 2 - 1) ^ 2 + (d₁₁ * d₂₂ - dₛ ^ 2) * (lam + 1) ^ 2 - (d₁₁ + d₂₂) ^ 2 * lam

theorem quarticLambdaPoly_def :
    quarticLambdaPoly = fun d₁₁ d₂₂ dₛ f lam : ℝ ↦
      f ^ 2 * (lam ^ 2 - 1) ^ 2 + (d₁₁ * d₂₂ - dₛ ^ 2) * (lam + 1) ^ 2 -
        (d₁₁ + d₂₂) ^ 2 * lam := by
  funext d₁₁ d₂₂ dₛ f lam
  rw [quarticLambdaPoly]

@[simp, grind =]
theorem quarticLambdaPoly_apply (d₁₁ d₂₂ dₛ f lam : ℝ) :
    quarticLambdaPoly d₁₁ d₂₂ dₛ f lam =
      f ^ 2 * (lam ^ 2 - 1) ^ 2 + (d₁₁ * d₂₂ - dₛ ^ 2) * (lam + 1) ^ 2 -
        (d₁₁ + d₂₂) ^ 2 * lam := by
  rw [quarticLambdaPoly]

/-- Every KKT solution `(p₁₁, p₂₂, p₁₂, λ)` satisfies `quarticLambdaPoly d₁₁ d₂₂ dₛ f λ = 0`. -/
theorem quarticLambdaPoly_eq_zero_of_isPKKT {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    quarticLambdaPoly d₁₁ d₂₂ dₛ f lam = 0 := by
  rw [quarticLambdaPoly_apply, det_Ds_eq_of_isPKKT h, trace_Ds_eq_of_isPKKT h]
  ring

/-- Regularity characterization: `det(Λ_mat(λ)) ≠ 0 ↔ λ ≠ 1 ∧ λ ≠ -1`. -/
theorem det_lambdaMatrix_ne_zero_iff (lam : ℝ) :
    (lambdaMatrix lam).det ≠ 0 ↔ lam ≠ 1 ∧ lam ≠ -1 := by
  rw [det_lambdaMatrix, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h ↦ h1 (by linarith), fun h ↦ h2 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_ne_zero.mpr h1.symm, fun h ↦ h2 (by linarith)⟩

/-- Matrix-determinant form of `det_Ds_eq_of_isPKKT`:
`det(Dₛ) = λ * Tr(P)² - (λ - 1)² * f²`. -/
theorem det_symMat2_Ds_eq_of_isPKKT {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    (symMat2 d₁₁ d₂₂ dₛ).det =
      lam * (symMat2 p₁₁ p₂₂ p₁₂).trace ^ 2 - (lam - 1) ^ 2 * f ^ 2 := by
  rw [det_symMat2, trace_symMat2]
  exact det_Ds_eq_of_isPKKT h

/-- Matrix-trace form of `trace_Ds_eq_of_isPKKT`: `Tr(Dₛ) = (λ + 1) * Tr(P)`. -/
theorem trace_symMat2_Ds_eq_of_isPKKT {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    (symMat2 d₁₁ d₂₂ dₛ).trace = (lam + 1) * (symMat2 p₁₁ p₂₂ p₁₂).trace := by
  rw [trace_symMat2, trace_symMat2]
  exact trace_Ds_eq_of_isPKKT h

/-- Non-vacuity witness: a genuine non-diagonal symmetric data matrix `Dₛ` with `f = 2 ≠ 0`
admits a KKT solution `(p₁₁, p₂₂, p₁₂, λ)` with `λ = 1 / 2 ∉ {0, 1, -1}` and
`quarticLambdaPoly = 0`. -/
theorem exists_nondegenerate_isPKKT_witness :
    ∃ d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ,
      f ≠ 0 ∧ dₛ ≠ 0 ∧ lam ≠ 0 ∧ lam ≠ 1 ∧ lam ≠ -1 ∧
        IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam ∧
        quarticLambdaPoly d₁₁ d₂₂ dₛ f lam = 0 := by
  refine ⟨-(1 / 2), -(5 / 2), 1 / 2, 2, 1, -3, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isPKKT_iff]; norm_num
  · rw [quarticLambdaPoly_apply]; norm_num

end

end Papers.arxiv_2303_15459
