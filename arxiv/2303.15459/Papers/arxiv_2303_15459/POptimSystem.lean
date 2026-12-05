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

public import Papers.arxiv_2303_15459.POptimAlgebra
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pointwise Matrix Optimization and Lagrange-Multiplier Necessity

Formalizes the analytic pointwise Frobenius optimization of the symmetric matrix field `P` from
Section 2.2 of Bertens, Anthonissen, ten Thije Boonkkamp, and IJzerman (arXiv:2303.15459),
building on `Papers.arxiv_2303_15459.POptimAlgebra`:

1. Symmetrization of the finite-difference Jacobian `D` via `symPart D` and equivalence of
   the Frobenius least-squares objectives `objF` and `objFs`.
2. Coordinate evaluation `objFs_symMat2`, global minimum existence `exists_globalMin_objFs` and
   `exists_globalMin_objF`, and Lagrange-multiplier KKT necessity `isPKKT_of_isLocalExtrOn`,
   `isPKKT_of_isLocalExtrOn_matrix`, and `exists_isPKKT_globalMin_objFs`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Matrix Symmetrization and Objective Equivalence -/

/-- Symmetric part `(1 / 2) * (D + Dᵀ)` of a `2 × 2` real matrix. -/
def symPart (D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (D + Dᵀ)

theorem symPart_def :
    symPart = fun D : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2 : ℝ) • (D + Dᵀ) := by
  funext D
  rw [symPart]

@[simp, grind =]
theorem symPart_apply (D : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    symPart D i j = 2⁻¹ * (D i j + D j i) := by
  simp [symPart, one_div]

/-- The symmetric part `symPart D` is a symmetric matrix. -/
theorem symPart_isSymm (D : Matrix (Fin 2) (Fin 2) ℝ) : (symPart D).IsSymm := by
  ext i j
  simp [add_comm]

/-- A symmetric matrix equals its own symmetric part. -/
theorem symPart_eq_self_of_isSymm {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm) :
    symPart D = D := by
  ext i j
  have hji : D j i = D i j := by simpa using congrFun (congrFun hD i) j
  simp [hji]
  ring

/-- Pointwise Frobenius objective `F(P) = (1 / 2) * ‖D - P‖²` on `2 × 2` matrices. -/
def objF (D P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖D - P‖ ^ 2

theorem objF_def :
    objF = fun D P : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * ‖D - P‖ ^ 2 := by
  funext D P
  rw [objF]

@[simp, grind =]
theorem objF_apply (D P : Matrix (Fin 2) (Fin 2) ℝ) :
    objF D P = 2⁻¹ * ‖D - P‖ ^ 2 := by
  rw [objF, one_div]

/-- Symmetrized pointwise Frobenius objective `Fₛ(P) = (1 / 2) * ‖P - Ds‖²`. -/
def objFs (Ds P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P - Ds‖ ^ 2

theorem objFs_def :
    objFs = fun Ds P : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * ‖P - Ds‖ ^ 2 := by
  funext Ds P
  rw [objFs]

@[simp, grind =]
theorem objFs_apply (Ds P : Matrix (Fin 2) (Fin 2) ℝ) :
    objFs Ds P = 2⁻¹ * ‖P - Ds‖ ^ 2 := by
  rw [objFs, one_div]

private theorem frobenius_norm_sq_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ (2 : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    positivity
  rw [Real.sq_sqrt hnonneg]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  ring

/-- Coordinate expansion of `objF D P` for symmetric `P`. -/
theorem objF_eq_coord {D P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    objF D P =
      (1 / 2 : ℝ) *
        ((P 0 0 - D 0 0) ^ 2 + (P 0 1 - D 0 1) ^ 2 +
          (P 0 1 - D 1 0) ^ 2 + (P 1 1 - D 1 1) ^ 2) := by
  have h10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP 0) 1
  rw [objF_apply, frobenius_norm_sq_fin2]
  simp [h10]
  ring

/-- Coordinate expansion of `objFs Ds P` for symmetric `Ds` and `P`. -/
theorem objFs_eq_coord_of_isSymm {Ds P : Matrix (Fin 2) (Fin 2) ℝ}
    (hDs : Ds.IsSymm) (hP : P.IsSymm) :
    objFs Ds P =
      (1 / 2 : ℝ) *
        ((P 0 0 - Ds 0 0) ^ 2 + 2 * (P 0 1 - Ds 0 1) ^ 2 + (P 1 1 - Ds 1 1) ^ 2) := by
  have hDs10 : Ds 1 0 = Ds 0 1 := by simpa using congrFun (congrFun hDs 0) 1
  have hP10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP 0) 1
  rw [objFs_apply, frobenius_norm_sq_fin2]
  simp [hDs10, hP10]
  ring

/-- Coordinate expansion of `objFs (symPart D) P` for symmetric `P`. -/
theorem objFs_eq_coord {D P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    objFs (symPart D) P =
      (1 / 2 : ℝ) *
        ((P 0 0 - D 0 0) ^ 2 + 2 * (P 0 1 - symPart D 0 1) ^ 2 + (P 1 1 - D 1 1) ^ 2) := by
  rw [objFs_eq_coord_of_isSymm (symPart_isSymm D) hP]
  have h00 : symPart D 0 0 = D 0 0 := by simp; ring
  have h11 : symPart D 1 1 = D 1 1 := by simp; ring
  rw [h00, h11]

/-- Decomposition `F(P) = Fₛ(P) + (1 / 4) * (d₁₂ - d₂₁)²` for symmetric `P`. -/
theorem objF_eq_objFs_add {D P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    objF D P = objFs (symPart D) P + (1 / 4 : ℝ) * (D 0 1 - D 1 0) ^ 2 := by
  rw [objF_eq_coord hP, objFs_eq_coord hP, symPart_apply]
  ring

/-- On any subset of symmetric matrices, `P` minimizes `objF D` iff it minimizes
`objFs (symPart D)`. -/
theorem isMinOn_objF_iff_isMinOn_objFs {D : Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hS : S ⊆ {P | P.IsSymm})
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P ∈ S) :
    IsMinOn (objF D) S P ↔ IsMinOn (objFs (symPart D)) S P := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · intro h Q hQ
    have h1 := h Q hQ
    rw [objF_eq_objFs_add (hS hP), objF_eq_objFs_add (hS hQ)] at h1
    linarith
  · intro h Q hQ
    rw [objF_eq_objFs_add (hS hP), objF_eq_objFs_add (hS hQ)]
    linarith [h Q hQ]

/-- On any subset of symmetric matrices, `P` locally minimizes `objF D` iff it locally
minimizes `objFs (symPart D)`. -/
theorem isLocalMinOn_objF_iff_isLocalMinOn_objFs {D : Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hS : S ⊆ {P | P.IsSymm})
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P ∈ S) :
    IsLocalMinOn (objF D) S P ↔ IsLocalMinOn (objFs (symPart D)) S P := by
  simp only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  constructor
  · intro h
    filter_upwards [h] with Q hQ hQS
    have h1 := hQ hQS
    rw [objF_eq_objFs_add (hS hP), objF_eq_objFs_add (hS hQS)] at h1
    linarith
  · intro h
    filter_upwards [h] with Q hQ hQS
    rw [objF_eq_objFs_add (hS hP), objF_eq_objFs_add (hS hQS)]
    linarith [hQ hQS]

/-! ### 2. Analytic Optimality, Global Existence, and Lagrange Multipliers -/

/-- Evaluation of `objFs` on symmetric `2 × 2` coordinate matrices. -/
theorem objFs_symMat2 (d₁₁ d₂₂ dₛ p₁₁ p₂₂ p₁₂ : ℝ) :
    objFs (symMat2 d₁₁ d₂₂ dₛ) (symMat2 p₁₁ p₂₂ p₁₂) =
      (1 / 2 : ℝ) * ((p₁₁ - d₁₁) ^ 2 + 2 * (p₁₂ - dₛ) ^ 2 + (p₂₂ - d₂₂) ^ 2) := by
  rw [objFs_eq_coord_of_isSymm (symMat2_isSymm d₁₁ d₂₂ dₛ) (symMat2_isSymm p₁₁ p₂₂ p₁₂)]
  simp

private theorem continuous_matrix_entry_frobenius (i j : Fin 2) :
    Continuous (fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ P i j) := by
  refine continuous_iff_continuousAt.mpr fun P ↦ ?_
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {Q} hQ ↦ ?_⟩
  have hle : ‖Q i j - P i j‖ ≤ ‖Q - P‖ := by
    simpa using Matrix.norm_apply_le_frobenius_norm (Q - P) i j
  rw [dist_eq_norm] at hQ ⊢
  exact lt_of_le_of_lt hle hQ

/-- Global minimum of `objFs Ds` exists on
`{P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -f²}` for any `Ds` and `f`. -/
theorem exists_globalMin_objFs (Ds : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    ∃ P ∈ {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)},
      IsMinOn (objFs Ds) {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} P := by
  set S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {P | P.IsSymm ∧ P.det = -(f ^ 2)}
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := symMat2 1 (-(f ^ 2)) 0
  have hP₀ : P₀ ∈ S := symMat2_mem_hyperbolicSet f
  let r : ℝ := ‖P₀ - Ds‖
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := S ∩ Metric.closedBall Ds r
  have hS_closed : IsClosed S := by
    have hsym : IsClosed {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm} := by
      have heq : {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm} =
          {P | P 1 0 = P 0 1} := by
        ext P
        constructor
        · intro hP; simpa using congrFun (congrFun hP 0) 1
        · intro hP
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hP.symm]
      rw [heq]
      exact isClosed_eq (continuous_matrix_entry_frobenius 1 0)
        (continuous_matrix_entry_frobenius 0 1)
    have hdet : IsClosed {P : Matrix (Fin 2) (Fin 2) ℝ | P.det = -(f ^ 2)} := by
      have hcont : Continuous (fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ P.det) := by
        simp_rw [Matrix.det_fin_two]
        exact ((continuous_matrix_entry_frobenius 0 0).mul
          (continuous_matrix_entry_frobenius 1 1)).sub
          ((continuous_matrix_entry_frobenius 0 1).mul
            (continuous_matrix_entry_frobenius 1 0))
      exact isClosed_eq hcont continuous_const
    exact hsym.inter hdet
  have hK_compact : IsCompact K :=
    (isCompact_closedBall Ds r).inter_left hS_closed
  have hP₀K : P₀ ∈ K := ⟨hP₀, by simp [r, dist_eq_norm]⟩
  have hcont : ContinuousOn (objFs Ds) K := by
    refine Continuous.continuousOn ?_
    simp_rw [objFs_def]
    exact continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  obtain ⟨P, hPK, hPmin⟩ := hK_compact.exists_isMinOn ⟨P₀, hP₀K⟩ hcont
  refine ⟨P, hPK.1, ?_⟩
  intro Q hQS
  by_cases hQB : Q ∈ Metric.closedBall Ds r
  · exact hPmin ⟨hQS, hQB⟩
  · have hlt : r < ‖Q - Ds‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQB
    have hr0 : 0 ≤ r := norm_nonneg _
    have hsq : ‖P₀ - Ds‖ ^ 2 < ‖Q - Ds‖ ^ 2 := by
      nlinarith
    have hleP₀ : objFs Ds P ≤ objFs Ds P₀ := hPmin hP₀K
    have hP₀Q : objFs Ds P₀ ≤ objFs Ds Q := by
      simp_rw [objFs_apply]
      linarith
    exact le_trans hleP₀ hP₀Q

/-- Global minimum of `objF D` exists on
`{P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -f²}`. -/
theorem exists_globalMin_objF (D : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    ∃ P ∈ {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)},
      IsMinOn (objF D) {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} P := by
  obtain ⟨P, hPS, hmin⟩ := exists_globalMin_objFs (symPart D) f
  refine ⟨P, hPS, ?_⟩
  exact (isMinOn_objF_iff_isMinOn_objFs
    (S := {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)})
    (fun _ h ↦ h.1) hPS).mpr hmin

/-- Lagrange-multiplier necessity in `ℝ × ℝ × ℝ`: any constrained local extremum of `Fₛ`
with `f ≠ 0` satisfies `IsPKKT` for some multiplier `lam : ℝ`. -/
theorem isPKKT_of_isLocalExtrOn {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ : ℝ} (hf : f ≠ 0)
    (hdet : p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2 = 0)
    (hextr : IsLocalExtrOn
      (fun p : ℝ × ℝ × ℝ ↦
        (1 / 2 : ℝ) * ((p.1 - d₁₁) ^ 2 + 2 * (p.2.2 - dₛ) ^ 2 + (p.2.1 - d₂₂) ^ 2))
      {p : ℝ × ℝ × ℝ | p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2 = 0} (p₁₁, p₂₂, p₁₂)) :
    ∃ lam : ℝ, IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam := by
  let L₁ : StrongDual ℝ (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : StrongDual ℝ (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₃ : StrongDual ℝ (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let x₀ : ℝ × ℝ × ℝ := (p₁₁, p₂₂, p₁₂)
  let g : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2
  let φ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦
    (1 / 2 : ℝ) * ((p.1 - d₁₁) ^ 2 + 2 * (p.2.2 - dₛ) ^ 2 + (p.2.1 - d₂₂) ^ 2)
  let g' : StrongDual ℝ (ℝ × ℝ × ℝ) :=
    p₁₁ • L₂ + p₂₂ • L₁ - (2 * p₁₂) • L₃
  let φ' : StrongDual ℝ (ℝ × ℝ × ℝ) :=
    (p₁₁ - d₁₁) • L₁ + (p₂₂ - d₂₂) • L₂ + (2 * (p₁₂ - dₛ)) • L₃
  have hg' : HasStrictFDerivAt g g' x₀ := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) L₁ x₀ := L₁.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) L₂ x₀ := L₂.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) L₃ x₀ := L₃.hasStrictFDerivAt
    have hmul : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.1)
        (p₁₁ • L₂ + p₂₂ • L₁) x₀ := h1.mul h2
    have hsq : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2)
        ((2 * p₁₂) • L₃) x₀ := by
      simpa using h3.pow 2
    exact (hmul.sub hsq).add_const (f ^ 2)
  have hφ' : HasStrictFDerivAt φ φ' x₀ := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1 - d₁₁) L₁ x₀ :=
      L₁.hasStrictFDerivAt.sub_const d₁₁
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - d₂₂) L₂ x₀ :=
      L₂.hasStrictFDerivAt.sub_const d₂₂
    have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - dₛ) L₃ x₀ :=
      L₃.hasStrictFDerivAt.sub_const dₛ
    have hs1 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ (p.1 - d₁₁) ^ 2)
        ((2 * (p₁₁ - d₁₁)) • L₁) x₀ := by
      simpa using h1.pow 2
    have hs2 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 - d₂₂) ^ 2)
        ((2 * (p₂₂ - d₂₂)) • L₂) x₀ := by
      simpa using h2.pow 2
    have hs3 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ 2 * (p.2.2 - dₛ) ^ 2)
        ((2 : ℝ) • ((2 * (p₁₂ - dₛ)) • L₃)) x₀ := by
      have hsq3 : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ (p.2.2 - dₛ) ^ 2)
          ((2 * (p₁₂ - dₛ)) • L₃) x₀ := by
        simpa using h3.pow 2
      exact hsq3.const_mul 2
    have hsum := (hs1.add hs3).add hs2
    have hscaled := hsum.const_mul (1 / 2 : ℝ)
    convert hscaled using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [φ', L₁, L₂, L₃]
    ring
  have hextr' : IsLocalExtrOn φ {p | g p = g x₀} x₀ := by
    have hset : {p : ℝ × ℝ × ℝ | g p = g x₀} =
        {p : ℝ × ℝ × ℝ | p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2 = 0} := by
      ext p
      simp [g, x₀, hdet]
    simpa [φ, x₀, hset] using hextr
  obtain ⟨α, β, hαβ, hlin⟩ := hextr'.exists_multipliers_of_hasStrictFDerivAt_1d hg' hφ'
  have hg'_ne : g' ≠ 0 := by
    intro hg0
    have h100 : p₂₂ = 0 := by
      have h := DFunLike.congr_fun hg0 (1, 0, 0)
      simpa [g', L₁, L₂, L₃] using h
    have h010 : p₁₁ = 0 := by
      have h := DFunLike.congr_fun hg0 (0, 1, 0)
      simpa [g', L₁, L₂, L₃] using h
    have h001 : -(2 * p₁₂) = 0 := by
      have h := DFunLike.congr_fun hg0 (0, 0, 1)
      simpa [g', L₁, L₂, L₃] using h
    have hp12 : p₁₂ = 0 := by linarith
    have hzero : p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2 = f ^ 2 := by
      rw [h100, h010, hp12]; ring
    rw [hdet] at hzero
    exact hf (sq_eq_zero_iff.mp hzero.symm)
  have hβ : β ≠ 0 := by
    intro hβ0
    have hα0 : α ≠ 0 := fun h ↦ hαβ (Prod.ext h hβ0)
    rw [hβ0, zero_smul, add_zero] at hlin
    exact hg'_ne ((smul_eq_zero.mp hlin).resolve_left hα0)
  refine ⟨α / β, ?_⟩
  have hcomb : ∀ v : ℝ × ℝ × ℝ, φ' v + (α / β) * g' v = 0 := fun v ↦ by
    have hv : (α • g' + β • φ') v = 0 := by rw [hlin]; rfl
    change α * g' v + β * φ' v = 0 at hv
    calc
      φ' v + (α / β) * g' v = β⁻¹ * (α * g' v + β * φ' v) := by
        field_simp [hβ]; ring
      _ = 0 := by rw [hv, mul_zero]
  have e1 : (p₁₁ - d₁₁) + (α / β) * p₂₂ = 0 := by
    simpa [φ', g', L₁, L₂, L₃] using hcomb (1, 0, 0)
  have e2 : (p₂₂ - d₂₂) + (α / β) * p₁₁ = 0 := by
    simpa [φ', g', L₁, L₂, L₃] using hcomb (0, 1, 0)
  have e3 : 2 * (p₁₂ - dₛ) - (α / β) * (2 * p₁₂) = 0 := by
    simpa [φ', g', L₁, L₂, L₃, sub_eq_add_neg] using hcomb (0, 0, 1)
  rw [isPKKT_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hmul : (α / β) * (2 * p₁₂) = 2 * ((α / β) * p₁₂) := by ring
    have hsub : (1 - α / β) * p₁₂ = p₁₂ - (α / β) * p₁₂ := by ring
    linarith
  · linarith

/-- Matrix form of `isPKKT_of_isLocalExtrOn` on `{P | P.IsSymm ∧ P.det = -f²}`. -/
theorem isPKKT_of_isLocalExtrOn_matrix {Ds P : Matrix (Fin 2) (Fin 2) ℝ} {f : ℝ}
    (hf : f ≠ 0) (hDs : Ds.IsSymm)
    (hP : P ∈ {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)})
    (hextr : IsLocalExtrOn (objFs Ds)
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)} P) :
    ∃ lam : ℝ, IsPKKT (Ds 0 0) (Ds 1 1) (Ds 0 1) f (P 0 0) (P 1 1) (P 0 1) lam := by
  let emb : (ℝ × ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ symMat2 p.1 p.2.1 p.2.2
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [emb, symMat2_apply]
    fin_cases i <;> fin_cases j
    · exact show Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) from continuous_fst
    · exact show Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) from continuous_snd.comp continuous_snd
    · exact show Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) from continuous_snd.comp continuous_snd
    · exact show Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) from continuous_fst.comp continuous_snd
  have hemb_P : emb (P 0 0, P 1 1, P 0 1) = P := symMat2_eq_self hP.1
  have hdet : P 0 0 * P 1 1 - P 0 1 ^ 2 + f ^ 2 = 0 := by
    have h1 := hP.2
    rw [← symMat2_eq_self hP.1, det_symMat2] at h1
    linarith
  have hmaps : Set.MapsTo emb {p : ℝ × ℝ × ℝ | p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2 = 0}
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)} := by
    intro p hp
    refine ⟨symMat2_isSymm p.1 p.2.1 p.2.2, ?_⟩
    rw [det_symMat2]
    linarith [show p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2 = 0 from hp]
  have hextr_comp : IsLocalExtrOn (objFs Ds ∘ emb)
      {p : ℝ × ℝ × ℝ | p.1 * p.2.1 - p.2.2 ^ 2 + f ^ 2 = 0} (P 0 0, P 1 1, P 0 1) := by
    have hextr_pt : IsLocalExtrOn (objFs Ds)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)}
        (emb (P 0 0, P 1 1, P 0 1)) := by
      simpa [hemb_P] using hextr
    exact hextr_pt.comp_continuousOn emb hmaps hemb_cont.continuousOn hdet
  have hobj : (objFs Ds ∘ emb) = fun p : ℝ × ℝ × ℝ ↦
      (1 / 2 : ℝ) *
        ((p.1 - Ds 0 0) ^ 2 + 2 * (p.2.2 - Ds 0 1) ^ 2 + (p.2.1 - Ds 1 1) ^ 2) := by
    ext p
    simp only [Function.comp_apply, emb]
    rw [objFs_eq_coord_of_isSymm hDs (symMat2_isSymm p.1 p.2.1 p.2.2)]
    simp
  rw [hobj] at hextr_comp
  exact isPKKT_of_isLocalExtrOn hf hdet hextr_comp

/-- Every symmetric `Ds` and nonzero `f` admits a global minimizer `P` on the hyperbolic
constraint set satisfying `IsPKKT` for some multiplier `lam : ℝ`. -/
theorem exists_isPKKT_globalMin_objFs {Ds : Matrix (Fin 2) (Fin 2) ℝ} {f : ℝ}
    (hf : f ≠ 0) (hDs : Ds.IsSymm) :
    ∃ P ∈ {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)},
      IsMinOn (objFs Ds) {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)} P ∧
      ∃ lam : ℝ, IsPKKT (Ds 0 0) (Ds 1 1) (Ds 0 1) f (P 0 0) (P 1 1) (P 0 1) lam := by
  obtain ⟨P, hPS, hmin⟩ := exists_globalMin_objFs Ds f
  refine ⟨P, hPS, hmin, isPKKT_of_isLocalExtrOn_matrix hf hDs hPS (Or.inl hmin.isLocalMinOn)⟩

end

end Papers.arxiv_2303_15459
