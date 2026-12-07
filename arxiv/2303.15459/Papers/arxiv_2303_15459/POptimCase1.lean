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

public import Papers.arxiv_2303_15459.POptimSystem
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Case 1 Classification and Global Optimality for Pointwise P-Optimization

Formalizes Case 1 (`Dₛ = d I`, i.e., `d₁₁ = d₂₂` and `dₛ = 0`) of the pointwise Frobenius matrix
optimization problem from Section 2.2 of Bertens, Anthonissen, ten Thije Boonkkamp, and IJzerman
(arXiv:2303.15459): equivalence with `λ = 1`, nullspace and general linear solution, exact
constant objective `(1 / 2) * d² + f²` on the full KKT solution circle, characterization of all
global minimizers, and the two diagonal roots.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

noncomputable section

open scoped Matrix

/-! ### 1. Case 1: Scalar Multiple of the Identity (`d₁₁ = d₂₂ ∧ dₛ = 0`) -/

/-- When `f ≠ 0`, any KKT point satisfies `(d₁₁ = d₂₂ ∧ dₛ = 0) ↔ λ = 1`. -/
theorem case1_lambda_eq_one_iff {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (hf : f ≠ 0) (h : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam) :
    (d₁₁ = d₂₂ ∧ dₛ = 0) ↔ lam = 1 := by
  rw [isPKKT_iff] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  constructor
  · rintro ⟨hd, hds⟩
    by_contra hlam
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
    have hp_eq : p₁₁ = p₂₂ := by
      have hdiff : (1 - lam) * (p₁₁ - p₂₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp hdiff).resolve_left h1m]
    have hp12 : p₁₂ = 0 :=
      (mul_eq_zero.mp (by linarith : (1 - lam) * p₁₂ = 0)).resolve_left h1m
    have hsq : p₂₂ ^ 2 + f ^ 2 = 0 := by rw [hp_eq, hp12] at h4; linarith
    have hf2 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
    nlinarith [sq_nonneg p₂₂]
  · intro hlam; subst hlam; constructor <;> linarith

/-- Nullspace of `lambdaMatrix 1`: spanned by `![1, -1, 0]` and `![0, 0, 1]`. -/
theorem case1_nullspace (v : Fin 3 → ℝ) :
    lambdaMatrix 1 *ᵥ v = 0 ↔
      ∃ μ₁ μ₂ : ℝ, v = μ₁ • ![1, -1, 0] + μ₂ • ![0, 0, 1] := by
  constructor
  · intro h
    have h0 : v 0 + v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
    refine ⟨v 0, v 2, ?_⟩
    ext i; fin_cases i <;> simp; linarith
  · rintro ⟨μ₁, μ₂, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Linear KKT system at `λ = 1` for `Dₛ = d I`: holds iff `p₁₁ + p₂₂ = d`. -/
theorem case1_general_linear_sol (d p₁₁ p₂₂ p₁₂ : ℝ) :
    lambdaMatrix 1 *ᵥ ![p₁₁, p₂₂, p₁₂] = ![d, d, 0] ↔ p₁₁ + p₂₂ = d := by
  constructor
  · intro h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
  · intro h
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]

/-- Parametric general solution of `lambdaMatrix 1 *ᵥ v = ![d, d, 0]`. -/
theorem case1_general_linear_sol_param (d : ℝ) (v : Fin 3 → ℝ) :
    lambdaMatrix 1 *ᵥ v = ![d, d, 0] ↔
      ∃ p μ₁ μ₂ : ℝ, v = ![p, d - p, 0] + μ₁ • ![1, -1, 0] + μ₂ • ![0, 0, 1] := by
  constructor
  · intro h
    have h0 : v 0 + v 1 = d := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
    refine ⟨v 0, 0, v 2, ?_⟩
    ext i; fin_cases i <;> simp; linarith
  · rintro ⟨p, μ₁, μ₂, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Evaluation of `objFs` on the parametric linear solution in Case 1. -/
theorem case1_objFs_param (d p μ₁ μ₂ : ℝ) :
    objFs (symMat2 d d 0) (symMat2 (p + μ₁) (d - p - μ₁) μ₂) =
      (1 / 2 : ℝ) * ((p + μ₁ - d) ^ 2 + 2 * μ₂ ^ 2 + (p + μ₁) ^ 2) := by
  rw [objFs_symMat2]; ring

/-- On the entire Case 1 constraint circle `p₁₁ + p₂₂ = d ∧ p₁₁ * p₂₂ - p₁₂² = -f²`, the
objective `objFs (symMat2 d d 0)` takes the constant value `(1 / 2) * d² + f²`. -/
theorem case1_objFs_eq_of_trace_eq {d f p₁₁ p₂₂ p₁₂ : ℝ}
    (htr : p₁₁ + p₂₂ = d) (hdet : p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2)) :
    objFs (symMat2 d d 0) (symMat2 p₁₁ p₂₂ p₁₂) = (1 / 2 : ℝ) * d ^ 2 + f ^ 2 := by
  rw [objFs_symMat2, show (p₁₁ - d) ^ 2 + 2 * (p₁₂ - 0) ^ 2 + (p₂₂ - d) ^ 2 =
      (p₁₁ + p₂₂ - d) ^ 2 + d ^ 2 - 2 * (p₁₁ * p₂₂ - p₁₂ ^ 2) by ring, htr, hdet]
  ring

/-- Exact circle characterization of Case 1 KKT solutions at `λ = 1`. -/
theorem case1_isPKKT_iff (d f p₁₁ p₂₂ p₁₂ : ℝ) :
    IsPKKT d d 0 f p₁₁ p₂₂ p₁₂ 1 ↔
      p₁₁ + p₂₂ = d ∧ (p₁₁ - d / 2) ^ 2 + p₁₂ ^ 2 = d ^ 2 / 4 + f ^ 2 := by
  rw [isPKKT_iff]
  constructor
  · rintro ⟨h1, _, _, h4⟩
    have htr : p₁₁ + p₂₂ = d := by linarith
    refine ⟨htr, ?_⟩
    rw [show p₂₂ = d - p₁₁ by linarith] at h4
    linarith
  · rintro ⟨htr, hcirc⟩
    refine ⟨by linarith, by linarith, by ring, ?_⟩
    rw [show p₂₂ = d - p₁₁ by linarith]
    linarith

/-- Positive diagonal root `(1 / 2) * (d + √(d² + 4 f²))` in Case 1. -/
def case1DiagRootPos (d f : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d + Real.sqrt (d ^ 2 + 4 * f ^ 2))

/-- Function-level unfolding equality for `case1DiagRootPos`. -/
theorem case1_diagRootPos_def :
    case1DiagRootPos = fun d f : ℝ ↦
      (1 / 2 : ℝ) * (d + Real.sqrt (d ^ 2 + 4 * f ^ 2)) := by
  funext d f; rw [case1DiagRootPos]

/-- Pointwise evaluation of `case1DiagRootPos`. -/
@[simp, grind =]
theorem case1_diagRootPos_apply (d f : ℝ) :
    case1DiagRootPos d f = 2⁻¹ * (d + Real.sqrt (d ^ 2 + 4 * f ^ 2)) := by
  rw [case1DiagRootPos, one_div]

/-- Negative diagonal root `(1 / 2) * (d - √(d² + 4 f²))` in Case 1. -/
def case1DiagRootNeg (d f : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d - Real.sqrt (d ^ 2 + 4 * f ^ 2))

/-- Function-level unfolding equality for `case1DiagRootNeg`. -/
theorem case1_diagRootNeg_def :
    case1DiagRootNeg = fun d f : ℝ ↦
      (1 / 2 : ℝ) * (d - Real.sqrt (d ^ 2 + 4 * f ^ 2)) := by
  funext d f; rw [case1DiagRootNeg]

/-- Pointwise evaluation of `case1DiagRootNeg`. -/
@[simp, grind =]
theorem case1_diagRootNeg_apply (d f : ℝ) :
    case1DiagRootNeg d f = 2⁻¹ * (d - Real.sqrt (d ^ 2 + 4 * f ^ 2)) := by
  rw [case1DiagRootNeg, one_div]

/-- Sum of the two Case 1 diagonal roots equals `d`. -/
theorem case1_diagRootPos_add_neg (d f : ℝ) :
    case1DiagRootPos d f + case1DiagRootNeg d f = d := by
  simp only [case1_diagRootPos_apply, case1_diagRootNeg_apply]; ring

/-- Product of the two Case 1 diagonal roots equals `-f²`. -/
theorem case1_diagRootPos_mul_neg (d f : ℝ) :
    case1DiagRootPos d f * case1DiagRootNeg d f = -(f ^ 2) := by
  simp only [case1_diagRootPos_apply, case1_diagRootNeg_apply]
  have hsq : Real.sqrt (d ^ 2 + 4 * f ^ 2) ^ 2 = d ^ 2 + 4 * f ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination -(1 / 4 : ℝ) * hsq

/-- Positive diagonal root `(case1DiagRootPos d f, d - case1DiagRootPos d f, 0)` satisfies
`IsPKKT` at `λ = 1`. -/
theorem case1_diagRootPos_isPKKT (d f : ℝ) :
    IsPKKT d d 0 f (case1DiagRootPos d f) (d - case1DiagRootPos d f) 0 1 := by
  rw [isPKKT_iff]
  refine ⟨by ring, by ring, by ring, ?_⟩
  rw [show d - case1DiagRootPos d f = case1DiagRootNeg d f by
    linarith [case1_diagRootPos_add_neg d f], sq, zero_mul, sub_zero]
  exact case1_diagRootPos_mul_neg d f

/-- Negative diagonal root `(case1DiagRootNeg d f, d - case1DiagRootNeg d f, 0)` satisfies
`IsPKKT` at `λ = 1`. -/
theorem case1_diagRootNeg_isPKKT (d f : ℝ) :
    IsPKKT d d 0 f (case1DiagRootNeg d f) (d - case1DiagRootNeg d f) 0 1 := by
  rw [isPKKT_iff]
  refine ⟨by ring, by ring, by ring, ?_⟩
  rw [show d - case1DiagRootNeg d f = case1DiagRootPos d f by
    linarith [case1_diagRootPos_add_neg d f], sq, zero_mul, sub_zero, mul_comm]
  exact case1_diagRootPos_mul_neg d f

private theorem case1_objFs_on_hyperbolicSet {d f : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P ∈ {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsSymm ∧ Q.det = -(f ^ 2)}) :
    objFs (symMat2 d d 0) P = (1 / 2 : ℝ) * ((P 0 0 + P 1 1 - d) ^ 2 + d ^ 2) + f ^ 2 := by
  have hdet : P 0 0 * P 1 1 - P 0 1 ^ 2 = -(f ^ 2) := by
    have h1 := hP.2; rw [← symMat2_eq_self hP.1, det_symMat2] at h1; exact h1
  conv_lhs => rw [← symMat2_eq_self hP.1]
  rw [objFs_symMat2, show (P 0 0 - d) ^ 2 + 2 * (P 0 1 - 0) ^ 2 + (P 1 1 - d) ^ 2 =
      (P 0 0 + P 1 1 - d) ^ 2 + d ^ 2 - 2 * (P 0 0 * P 1 1 - P 0 1 ^ 2) by ring, hdet]
  ring

/-- Exact global minimizer characterization in Case 1: for `f ≠ 0`, `symMat2 p₁₁ p₂₂ p₁₂` is
a global minimizer of `objFs (symMat2 d d 0)` on `{P | P.IsSymm ∧ P.det = -f²}` iff it lies
on the solution circle `p₁₁ + p₂₂ = d ∧ p₁₁ * p₂₂ - p₁₂² = -f²`. -/
theorem case1_isGlobalMin_iff {d f p₁₁ p₂₂ p₁₂ : ℝ} (hf : f ≠ 0) :
    (symMat2 p₁₁ p₂₂ p₁₂ ∈ {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} ∧
        IsMinOn (objFs (symMat2 d d 0))
          {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)}
          (symMat2 p₁₁ p₂₂ p₁₂)) ↔
      p₁₁ + p₂₂ = d ∧ p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2) := by
  constructor
  · rintro ⟨hmem, hmin⟩
    have hdet : p₁₁ * p₂₂ - p₁₂ ^ 2 = -(f ^ 2) := by
      have h1 := hmem.2; rw [det_symMat2] at h1; exact h1
    obtain ⟨lam, hpk⟩ := isPKKT_of_isLocalExtrOn_matrix hf (symMat2_isSymm d d 0) hmem
      (Or.inl hmin.isLocalMinOn)
    have hpk' : IsPKKT d d 0 f p₁₁ p₂₂ p₁₂ lam := by simpa using hpk
    have hlam : lam = 1 := (case1_lambda_eq_one_iff hf hpk').mp ⟨rfl, rfl⟩
    rw [hlam, case1_isPKKT_iff] at hpk'
    exact ⟨hpk'.1, hdet⟩
  · rintro ⟨htr, hdet⟩
    refine ⟨⟨symMat2_isSymm _ _ _, by rw [det_symMat2]; exact hdet⟩, fun Q hQS ↦ ?_⟩
    change objFs (symMat2 d d 0) (symMat2 p₁₁ p₂₂ p₁₂) ≤ objFs (symMat2 d d 0) Q
    rw [case1_objFs_eq_of_trace_eq htr hdet, case1_objFs_on_hyperbolicSet (d := d) hQS]
    nlinarith [sq_nonneg (Q 0 0 + Q 1 1 - d)]

/-- Positive diagonal root attains the global minimum `(1 / 2) * d² + f²` in Case 1. -/
theorem case1_diagRootPos_isGlobalMin {d f : ℝ} (hf : f ≠ 0) :
    symMat2 (case1DiagRootPos d f) (d - case1DiagRootPos d f) 0 ∈
        {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} ∧
      IsMinOn (objFs (symMat2 d d 0))
        {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)}
        (symMat2 (case1DiagRootPos d f) (d - case1DiagRootPos d f) 0) ∧
      objFs (symMat2 d d 0) (symMat2 (case1DiagRootPos d f) (d - case1DiagRootPos d f) 0) =
        (1 / 2 : ℝ) * d ^ 2 + f ^ 2 := by
  have hpk := case1_diagRootPos_isPKKT d f
  rw [isPKKT_iff] at hpk
  have hmin := (case1_isGlobalMin_iff (d := d) hf).mpr ⟨by ring, hpk.2.2.2⟩
  exact ⟨hmin.1, hmin.2, case1_objFs_eq_of_trace_eq (by ring) hpk.2.2.2⟩

/-- Negative diagonal root attains the global minimum `(1 / 2) * d² + f²` in Case 1. -/
theorem case1_diagRootNeg_isGlobalMin {d f : ℝ} (hf : f ≠ 0) :
    symMat2 (case1DiagRootNeg d f) (d - case1DiagRootNeg d f) 0 ∈
        {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)} ∧
      IsMinOn (objFs (symMat2 d d 0))
        {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)}
        (symMat2 (case1DiagRootNeg d f) (d - case1DiagRootNeg d f) 0) ∧
      objFs (symMat2 d d 0) (symMat2 (case1DiagRootNeg d f) (d - case1DiagRootNeg d f) 0) =
        (1 / 2 : ℝ) * d ^ 2 + f ^ 2 := by
  have hpk := case1_diagRootNeg_isPKKT d f
  rw [isPKKT_iff] at hpk
  have hmin := (case1_isGlobalMin_iff (d := d) hf).mpr ⟨by ring, hpk.2.2.2⟩
  exact ⟨hmin.1, hmin.2, case1_objFs_eq_of_trace_eq (by ring) hpk.2.2.2⟩

/-- Specialization of Case 1 to `Dₛ = 0` (`d = 0`): `case1DiagRootPos 0 f = |f|` and
`case1DiagRootNeg 0 f = -|f|`, both attaining global minimum `f²`. -/
theorem case1_zero_matrix_isGlobalMin {f : ℝ} (hf : f ≠ 0) :
    case1DiagRootPos 0 f = |f| ∧
      case1DiagRootNeg 0 f = -|f| ∧
      IsMinOn (objFs (symMat2 0 0 0))
        {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)}
        (symMat2 |f| (-|f|) 0) ∧
      objFs (symMat2 0 0 0) (symMat2 |f| (-|f|) 0) = f ^ 2 := by
  have hpos : case1DiagRootPos 0 f = |f| := by
    rw [case1_diagRootPos_apply, show (0 : ℝ) ^ 2 + 4 * f ^ 2 = (2 * f) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_two]
    ring
  have hneg : case1DiagRootNeg 0 f = -|f| := by linarith [case1_diagRootPos_add_neg 0 f]
  obtain ⟨_, hmin, hval⟩ := case1_diagRootPos_isGlobalMin (d := 0) hf
  rw [hpos, zero_sub] at hmin hval
  exact ⟨hpos, hneg, hmin, by linarith⟩

end

end Papers.arxiv_2303_15459
