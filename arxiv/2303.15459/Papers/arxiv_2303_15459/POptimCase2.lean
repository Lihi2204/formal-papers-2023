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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 Classification and Global Optimality for Pointwise P-Optimization

Formalizes Case 2 (`d₁₁ = -d₂₂`) of the pointwise Frobenius matrix optimization problem from
Section 2.2 of Bertens, Anthonissen, ten Thije Boonkkamp, and IJzerman (arXiv:2303.15459):
quartic factorization, exact root list `-1` and `1 ± r / |f|`, `λ = -1` existence criterion
`4 * f² ≤ d² + dₛ²`, both non-`λ = -1` roots `1 ± r / f` (including the boundary `r = 2 * f`),
complete KKT classification, and sharp global minimizer comparison between `r < 2 * f` and
`2 * f ≤ r`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

noncomputable section

open scoped Matrix

/-! ### 2. Case 2: Trace-Zero Symmetric Data (`d₁₁ = -d₂₂`) -/

/-- Quartic factorization in Case 2:
`quarticLambdaPoly d (-d) dₛ f λ = (λ + 1)² * (f² * (λ - 1)² - (d² + dₛ²))`. -/
theorem case2_quartic_factor (d dₛ f lam : ℝ) :
    quarticLambdaPoly d (-d) dₛ f lam =
      (lam + 1) ^ 2 * (f ^ 2 * (lam - 1) ^ 2 - (d ^ 2 + dₛ ^ 2)) := by
  rw [quarticLambdaPoly_apply]; ring

/-- Complete list of real roots of `quarticLambdaPoly` in Case 2 for `f ≠ 0`. -/
theorem case2_quartic_roots_iff {d dₛ f lam : ℝ} (hf : f ≠ 0) :
    quarticLambdaPoly d (-d) dₛ f lam = 0 ↔
      lam = -1 ∨
        lam = 1 + Real.sqrt (d ^ 2 + dₛ ^ 2) / |f| ∨
        lam = 1 - Real.sqrt (d ^ 2 + dₛ ^ 2) / |f| := by
  rw [case2_quartic_factor, mul_eq_zero, pow_eq_zero_iff two_ne_zero]
  have habs : |f| ≠ 0 := abs_ne_zero.mpr hf
  have hsq : Real.sqrt (d ^ 2 + dₛ ^ 2) ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : f ^ 2 * (lam - 1) ^ 2 - (d ^ 2 + dₛ ^ 2) =
      (|f| * (lam - 1)) ^ 2 - Real.sqrt (d ^ 2 + dₛ ^ 2) ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
  rw [hprod, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  have heq (s : ℝ) : |f| * (lam - 1) = s ↔ lam = 1 + s / |f| := by
    constructor
    · intro h; have : lam - 1 = s / |f| := by field_simp [habs]; linarith
      linarith
    · intro h; rw [show lam - 1 = s / |f| by linarith]; field_simp [habs]
  rw [show (lam + 1 = 0) ↔ lam = -1 by constructor <;> intro h <;> linarith,
    heq _, heq _, neg_div, ← sub_eq_add_neg]

/-- Root characterization in Case 2 for `0 < f`. -/
theorem case2_quartic_roots_iff_of_pos {d dₛ f lam : ℝ} (hf : 0 < f) :
    quarticLambdaPoly d (-d) dₛ f lam = 0 ↔
      lam = -1 ∨
        lam = 1 + Real.sqrt (d ^ 2 + dₛ ^ 2) / f ∨
        lam = 1 - Real.sqrt (d ^ 2 + dₛ ^ 2) / f := by
  simpa [abs_of_pos hf] using case2_quartic_roots_iff (d := d) (dₛ := dₛ) hf.ne' (lam := lam)

/-- Nullspace of `lambdaMatrix (-1)`: spanned by `![1, 1, 0]`. -/
theorem case2_neg_one_nullspace (v : Fin 3 → ℝ) :
    lambdaMatrix (-1) *ᵥ v = 0 ↔ ∃ μ₃ : ℝ, v = μ₃ • ![1, 1, 0] := by
  constructor
  · intro h
    have h0 := congrFun h 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    have h2 := congrFun h 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨μ₃, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Linear KKT system at `λ = -1`: solvable only in Case 2 (`d₁₁ = -d₂₂`). -/
theorem case2_neg_one_linear_iff (p₁₁ p₂₂ p₁₂ d₁₁ d₂₂ dₛ : ℝ) :
    lambdaMatrix (-1) *ᵥ ![p₁₁, p₂₂, p₁₂] = ![d₁₁, d₂₂, dₛ] ↔
      d₁₁ = -d₂₂ ∧ p₁₁ - p₂₂ = d₁₁ ∧ p₁₂ = dₛ / 2 := by
  constructor
  · intro h
    have h0 := congrFun h 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    have h1 := congrFun h 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    have h2 := congrFun h 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hd, hp, hp12⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- Parametric general solution of `lambdaMatrix (-1) *ᵥ v = ![d, -d, dₛ]`. -/
theorem case2_neg_one_general_linear_sol (d dₛ : ℝ) (v : Fin 3 → ℝ) :
    lambdaMatrix (-1) *ᵥ v = ![d, -d, dₛ] ↔
      ∃ p μ₃ : ℝ, v = ![p, p - d, dₛ / 2] + μ₃ • ![1, 1, 0] := by
  constructor
  · intro h
    have h0 := congrFun h 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    have h2 := congrFun h 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    refine ⟨v 0, 0, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨p, μ₃, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Equivalence of `IsPKKT` at `λ = -1` in Case 2. -/
theorem case2_lambda_neg_one_iff_isPKKT (d dₛ f p₁₁ p₂₂ p₁₂ : ℝ) :
    IsPKKT d (-d) dₛ f p₁₁ p₂₂ p₁₂ (-1) ↔
      p₁₁ - p₂₂ = d ∧ p₁₂ = dₛ / 2 ∧ p₁₁ * (p₁₁ - d) - dₛ ^ 2 / 4 + f ^ 2 = 0 := by
  rw [isPKKT_iff]
  constructor
  · rintro ⟨h1, _, h3, h4⟩
    have hp22 : p₂₂ = p₁₁ - d := by linarith
    have hp12 : p₁₂ = dₛ / 2 := by linarith
    rw [hp22, hp12] at h4
    exact ⟨by linarith, hp12, by linarith⟩
  · rintro ⟨hp, hp12, hq⟩
    have hp22 : p₂₂ = p₁₁ - d := by linarith
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [hp22, hp12]; linarith

/-- Non-existence of real `λ = -1` KKT solutions when `d² + dₛ² - 4 f² < 0`. -/
theorem case2_no_lambda_neg_one_of_lt {d dₛ f : ℝ} (hlt : d ^ 2 + dₛ ^ 2 - 4 * f ^ 2 < 0) :
    ¬ ∃ p₁₁ p₂₂ p₁₂ : ℝ, IsPKKT d (-d) dₛ f p₁₁ p₂₂ p₁₂ (-1) := by
  rintro ⟨p₁₁, p₂₂, p₁₂, h⟩
  rw [case2_lambda_neg_one_iff_isPKKT] at h
  have hsq : (p₁₁ - d / 2) ^ 2 = (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2) / 4 := by linarith [h.2.2]
  nlinarith [sq_nonneg (p₁₁ - d / 2)]

/-- Positive `p₁₁` root `(1 / 2) * (d + √(d² + dₛ² - 4 f²))` for `λ = -1` in Case 2. -/
def case2NegOneRootPos (d dₛ f : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d + Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2))

/-- Function-level unfolding equality for `case2NegOneRootPos`. -/
theorem case2_negOneRootPos_def :
    case2NegOneRootPos = fun d dₛ f : ℝ ↦
      (1 / 2 : ℝ) * (d + Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2)) := by
  funext d dₛ f; rw [case2NegOneRootPos]

/-- Pointwise evaluation of `case2NegOneRootPos`. -/
@[simp, grind =]
theorem case2_negOneRootPos_apply (d dₛ f : ℝ) :
    case2NegOneRootPos d dₛ f = 2⁻¹ * (d + Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2)) := by
  rw [case2NegOneRootPos, one_div]

/-- Negative `p₁₁` root `(1 / 2) * (d - √(d² + dₛ² - 4 f²))` for `λ = -1` in Case 2. -/
def case2NegOneRootNeg (d dₛ f : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d - Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2))

/-- Function-level unfolding equality for `case2NegOneRootNeg`. -/
theorem case2_negOneRootNeg_def :
    case2NegOneRootNeg = fun d dₛ f : ℝ ↦
      (1 / 2 : ℝ) * (d - Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2)) := by
  funext d dₛ f; rw [case2NegOneRootNeg]

/-- Pointwise evaluation of `case2NegOneRootNeg`. -/
@[simp, grind =]
theorem case2_negOneRootNeg_apply (d dₛ f : ℝ) :
    case2NegOneRootNeg d dₛ f = 2⁻¹ * (d - Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2)) := by
  rw [case2NegOneRootNeg, one_div]

/-- Exact characterization of all `λ = -1` KKT solutions in Case 2. -/
theorem case2_lambda_neg_one_roots_iff (d dₛ f p₁₁ p₂₂ p₁₂ : ℝ) :
    IsPKKT d (-d) dₛ f p₁₁ p₂₂ p₁₂ (-1) ↔
      4 * f ^ 2 ≤ d ^ 2 + dₛ ^ 2 ∧
        (p₁₁ = case2NegOneRootPos d dₛ f ∨ p₁₁ = case2NegOneRootNeg d dₛ f) ∧
        p₂₂ = p₁₁ - d ∧ p₁₂ = dₛ / 2 := by
  rw [case2_lambda_neg_one_iff_isPKKT]
  constructor
  · rintro ⟨hp, hp12, hq⟩
    have hsq : (2 * p₁₁ - d) ^ 2 = d ^ 2 + dₛ ^ 2 - 4 * f ^ 2 := by linarith
    have hle : 4 * f ^ 2 ≤ d ^ 2 + dₛ ^ 2 := by nlinarith [sq_nonneg (2 * p₁₁ - d)]
    have hrt : (2 * p₁₁ - d) ^ 2 = Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2) ^ 2 := by
      rw [hsq, Real.sq_sqrt (by linarith)]
    refine ⟨hle, ?_, by linarith, hp12⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrt with h | h
    · left; simp only [case2_negOneRootPos_apply]; linarith
    · right; simp only [case2_negOneRootNeg_apply]; linarith
  · rintro ⟨hle, hroot, hp22, hp12⟩
    have hsq : Real.sqrt (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2) ^ 2 = d ^ 2 + dₛ ^ 2 - 4 * f ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hquad (s : ℝ) (hs : s ^ 2 = d ^ 2 + dₛ ^ 2 - 4 * f ^ 2) :
        2⁻¹ * (d + s) * (2⁻¹ * (d + s) - d) - dₛ ^ 2 / 4 + f ^ 2 = 0 := by
      rw [show 2⁻¹ * (d + s) * (2⁻¹ * (d + s) - d) - dₛ ^ 2 / 4 + f ^ 2 =
          4⁻¹ * (s ^ 2 - (d ^ 2 + dₛ ^ 2 - 4 * f ^ 2)) by ring, hs]; ring
    refine ⟨by linarith, hp12, ?_⟩
    rcases hroot with rfl | rfl
    · rw [case2_negOneRootPos_apply]; exact hquad _ hsq
    · rw [case2_negOneRootNeg_apply, sub_eq_add_neg]; exact hquad _ (by rw [neg_sq]; exact hsq)

/-- Objective value `(1 / 2) * (d² + dₛ²) - f²` at any `λ = -1` KKT solution in Case 2. -/
theorem case2_lambda_neg_one_objFs {d dₛ f p₁₁ p₂₂ p₁₂ : ℝ}
    (h : IsPKKT d (-d) dₛ f p₁₁ p₂₂ p₁₂ (-1)) :
    objFs (symMat2 d (-d) dₛ) (symMat2 p₁₁ p₂₂ p₁₂) =
      (1 / 2 : ℝ) * (d ^ 2 + dₛ ^ 2) - f ^ 2 := by
  rw [case2_lambda_neg_one_iff_isPKKT] at h
  rcases h with ⟨hp, hp12, hq⟩
  rw [objFs_symMat2, show p₂₂ = p₁₁ - d by linarith, hp12]
  linarith

/-- New Case 2 root corresponding to `λ = 1 + r / f`: `(-d * f / r, d * f / r, -dₛ * f / r)`. -/
def case2NewRootPos (d dₛ f : ℝ) : ℝ × ℝ × ℝ :=
  (-(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
    d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
    -(dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2)))

/-- Function-level unfolding equality for `case2NewRootPos`. -/
theorem case2_newRootPos_def :
    case2NewRootPos = fun d dₛ f : ℝ ↦
      (-(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
        d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
        -(dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2))) := by
  funext d dₛ f; rw [case2NewRootPos]

/-- Pointwise evaluation of `case2NewRootPos`. -/
@[simp, grind =]
theorem case2_newRootPos_apply (d dₛ f : ℝ) :
    case2NewRootPos d dₛ f =
      (-(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
        d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
        -(dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2))) := by
  rw [case2NewRootPos]

/-- New Case 2 root corresponding to `λ = 1 - r / f`: `(d * f / r, -d * f / r, dₛ * f / r)`. -/
def case2NewRootNeg (d dₛ f : ℝ) : ℝ × ℝ × ℝ :=
  (d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
    -(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
    dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2))

/-- Function-level unfolding equality for `case2NewRootNeg`. -/
theorem case2_newRootNeg_def :
    case2NewRootNeg = fun d dₛ f : ℝ ↦
      (d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
        -(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
        dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2)) := by
  funext d dₛ f; rw [case2NewRootNeg]

/-- Pointwise evaluation of `case2NewRootNeg`. -/
@[simp, grind =]
theorem case2_newRootNeg_apply (d dₛ f : ℝ) :
    case2NewRootNeg d dₛ f =
      (d * f / Real.sqrt (d ^ 2 + dₛ ^ 2),
        -(d * f / Real.sqrt (d ^ 2 + dₛ ^ 2)),
        dₛ * f / Real.sqrt (d ^ 2 + dₛ ^ 2)) := by
  rw [case2NewRootNeg]

/-- `case2NewRootPos` solves `IsPKKT` with `λ = 1 + √(d² + dₛ²) / f` when `0 < d² + dₛ²` and
`0 < f`. -/
theorem case2_newRootPos_isPKKT {d dₛ f : ℝ} (hr : 0 < d ^ 2 + dₛ ^ 2) (hf : 0 < f) :
    let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
    let p := case2NewRootPos d dₛ f
    IsPKKT d (-d) dₛ f p.1 p.2.1 p.2.2 (1 + r / f) := by
  intro r p
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hf_ne : f ≠ 0 := hf.ne'
  have hrsq : r ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt hr.le
  have hr_def : Real.sqrt (d ^ 2 + dₛ ^ 2) = r := rfl
  rw [isPKKT_iff]
  simp only [p, case2_newRootPos_apply, hr_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne]; nlinarith [hrsq]

/-- Objective value `(r + f)²` at `case2NewRootPos`. -/
theorem case2_newRootPos_objFs {d dₛ f : ℝ} (hr : 0 < d ^ 2 + dₛ ^ 2) :
    let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
    let p := case2NewRootPos d dₛ f
    objFs (symMat2 d (-d) dₛ) (symMat2 p.1 p.2.1 p.2.2) = (r + f) ^ 2 := by
  intro r p
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hrsq : r ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt hr.le
  have hr_def : Real.sqrt (d ^ 2 + dₛ ^ 2) = r := rfl
  simp only [p, case2_newRootPos_apply, hr_def]
  rw [objFs_symMat2]
  calc
    (1 / 2 : ℝ) * ((-(d * f / r) - d) ^ 2 + 2 * (-(dₛ * f / r) - dₛ) ^ 2 +
        (d * f / r - -d) ^ 2)
        = (d ^ 2 + dₛ ^ 2) * (r + f) ^ 2 / r ^ 2 := by field_simp [hr_ne]; ring
    _ = (r + f) ^ 2 := by rw [← hrsq]; field_simp [hr_ne]

/-- `case2NewRootNeg` solves `IsPKKT` with `λ = 1 - √(d² + dₛ²) / f` when `0 < d² + dₛ²` and
`0 < f` (including at the boundary `r = 2 * f` where `λ = -1`). -/
theorem case2_newRootNeg_isPKKT {d dₛ f : ℝ} (hr : 0 < d ^ 2 + dₛ ^ 2) (hf : 0 < f) :
    let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
    let p := case2NewRootNeg d dₛ f
    IsPKKT d (-d) dₛ f p.1 p.2.1 p.2.2 (1 - r / f) := by
  intro r p
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hf_ne : f ≠ 0 := hf.ne'
  have hrsq : r ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt hr.le
  have hr_def : Real.sqrt (d ^ 2 + dₛ ^ 2) = r := rfl
  rw [isPKKT_iff]
  simp only [p, case2_newRootNeg_apply, hr_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne, hf_ne]; ring
  · field_simp [hr_ne]; nlinarith [hrsq]

/-- Objective value `(r - f)²` at `case2NewRootNeg`. -/
theorem case2_newRootNeg_objFs {d dₛ f : ℝ} (hr : 0 < d ^ 2 + dₛ ^ 2) :
    let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
    let p := case2NewRootNeg d dₛ f
    objFs (symMat2 d (-d) dₛ) (symMat2 p.1 p.2.1 p.2.2) = (r - f) ^ 2 := by
  intro r p
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hrsq : r ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt hr.le
  have hr_def : Real.sqrt (d ^ 2 + dₛ ^ 2) = r := rfl
  simp only [p, case2_newRootNeg_apply, hr_def]
  rw [objFs_symMat2]
  calc
    (1 / 2 : ℝ) * ((d * f / r - d) ^ 2 + 2 * (dₛ * f / r - dₛ) ^ 2 +
        (-(d * f / r) - -d) ^ 2)
        = (d ^ 2 + dₛ ^ 2) * (r - f) ^ 2 / r ^ 2 := by field_simp [hr_ne]; ring
    _ = (r - f) ^ 2 := by rw [← hrsq]; field_simp [hr_ne]

/-- Complete classification of all KKT solutions in Case 2 (`0 < d² + dₛ²`, `0 < f`). -/
theorem case2_complete_classification {d dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (hr : 0 < d ^ 2 + dₛ ^ 2) (hf : 0 < f) :
    IsPKKT d (-d) dₛ f p₁₁ p₂₂ p₁₂ lam ↔
      (lam = -1 ∧ 4 * f ^ 2 ≤ d ^ 2 + dₛ ^ 2 ∧
          (p₁₁ = case2NegOneRootPos d dₛ f ∨ p₁₁ = case2NegOneRootNeg d dₛ f) ∧
          p₂₂ = p₁₁ - d ∧ p₁₂ = dₛ / 2) ∨
        (lam = 1 + Real.sqrt (d ^ 2 + dₛ ^ 2) / f ∧
          (p₁₁, p₂₂, p₁₂) = case2NewRootPos d dₛ f) ∨
        (lam = 1 - Real.sqrt (d ^ 2 + dₛ ^ 2) / f ∧
          (p₁₁, p₂₂, p₁₂) = case2NewRootNeg d dₛ f) := by
  let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hf_ne : f ≠ 0 := hf.ne'
  have hr_def : Real.sqrt (d ^ 2 + dₛ ^ 2) = r := rfl
  constructor
  · intro hpk
    have hq := quarticLambdaPoly_eq_zero_of_isPKKT hpk
    rw [case2_quartic_roots_iff_of_pos hf] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, (case2_lambda_neg_one_roots_iff d dₛ f p₁₁ p₂₂ p₁₂).mp hpk⟩
    · right; left; refine ⟨rfl, ?_⟩
      have hpos : 0 < r / f := div_pos hr_pos hf
      have hlin := ((isPKKT_iff_lambdaMatrix d (-d) dₛ f p₁₁ p₂₂ p₁₂ (1 + r / f)).mp hpk).1
      rw [lambdaMatrix_mulVec_eq_iff_coords (by linarith) (by linarith)] at hlin
      rcases hlin with ⟨hp11, hp22, hp12⟩
      have hne : r * (2 * f + r) ≠ 0 := mul_ne_zero hr_ne (by linarith)
      have hfac : (1 + r / f) ^ 2 - 1 = r * (2 * f + r) / f ^ 2 := by
        field_simp [hf_ne]; ring
      have qp11 : p₁₁ = -(d * f / r) := by
        rw [hp11, hfac]; field_simp [hr_ne, hf_ne, hne]; ring
      have qp22 : p₂₂ = d * f / r := by
        rw [hp22, hfac]; field_simp [hr_ne, hf_ne, hne]; ring
      have qp12 : p₁₂ = -(dₛ * f / r) := by rw [hp12]; field_simp [hr_ne, hf_ne]; ring
      simp only [case2_newRootPos_apply, hr_def, qp11, qp22, qp12]
    · by_cases hr2f : r = 2 * f
      · left
        have hlam : 1 - r / f = -1 := by rw [hr2f]; field_simp [hf_ne]; ring
        rw [hlam] at hpk ⊢
        exact ⟨rfl, (case2_lambda_neg_one_roots_iff d dₛ f p₁₁ p₂₂ p₁₂).mp hpk⟩
      · right; right; refine ⟨rfl, ?_⟩
        have hpos : 0 < r / f := div_pos hr_pos hf
        have h2 : 1 - r / f ≠ -1 := fun h ↦ hr2f (by
          have : r / f = 2 := by linarith
          field_simp [hf_ne] at this ⊢; linarith)
        have hlin := ((isPKKT_iff_lambdaMatrix d (-d) dₛ f p₁₁ p₂₂ p₁₂ (1 - r / f)).mp hpk).1
        rw [lambdaMatrix_mulVec_eq_iff_coords (by linarith) h2] at hlin
        rcases hlin with ⟨hp11, hp22, hp12⟩
        have h2mf : f * 2 - r ≠ 0 := fun h ↦ hr2f (by linarith)
        have hfac : (1 - r / f) ^ 2 - 1 = -(r * (f * 2 - r)) / f ^ 2 := by
          field_simp [hf_ne]; ring
        have qp11 : p₁₁ = d * f / r := by
          rw [hp11, hfac]; field_simp [hr_ne, hf_ne, h2mf]; ring
        have qp22 : p₂₂ = -(d * f / r) := by
          rw [hp22, hfac]; field_simp [hr_ne, hf_ne, h2mf]; ring
        have qp12 : p₁₂ = dₛ * f / r := by rw [hp12]; field_simp [hr_ne, hf_ne]; ring
        simp only [case2_newRootNeg_apply, hr_def, qp11, qp22, qp12]
  · rintro (⟨rfl, hrest⟩ | ⟨rfl, hpeq⟩ | ⟨rfl, hpeq⟩)
    · exact (case2_lambda_neg_one_roots_iff d dₛ f p₁₁ p₂₂ p₁₂).mpr hrest
    · have hp11 : p₁₁ = (case2NewRootPos d dₛ f).1 := congrArg Prod.fst hpeq
      have hp22 : p₂₂ = (case2NewRootPos d dₛ f).2.1 :=
        congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hpeq
      have hp12 : p₁₂ = (case2NewRootPos d dₛ f).2.2 :=
        congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hpeq
      rw [hp11, hp22, hp12]; exact case2_newRootPos_isPKKT hr hf
    · have hp11 : p₁₁ = (case2NewRootNeg d dₛ f).1 := congrArg Prod.fst hpeq
      have hp22 : p₂₂ = (case2NewRootNeg d dₛ f).2.1 :=
        congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hpeq
      have hp12 : p₁₂ = (case2NewRootNeg d dₛ f).2.2 :=
        congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hpeq
      rw [hp11, hp22, hp12]; exact case2_newRootNeg_isPKKT hr hf

private theorem symMat2_of_prod_eq {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm)
    {p : ℝ × ℝ × ℝ} (hp : (Q 0 0, Q 1 1, Q 0 1) = p) :
    Q = symMat2 p.1 p.2.1 p.2.2 := by
  have h1 : Q 0 0 = p.1 := congrArg Prod.fst hp
  have h2 : Q 1 1 = p.2.1 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hp
  have h3 : Q 0 1 = p.2.2 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hp
  rw [← symMat2_eq_self hQ, h1, h2, h3]

/-- Sharp global minimizer characterization in Case 2 across both regimes: for `r < 2 * f`,
`case2NewRootNeg` is the unique global minimizer on `{P | P.IsSymm ∧ P.det = -f²}` with value
`(r - f)²`; for `2 * f ≤ r`, both `λ = -1` roots attain the global minimum
`(1 / 2) * r² - f² ≤ (r - f)²`. -/
theorem case2_global_minimizer {d dₛ f : ℝ} (hr : 0 < d ^ 2 + dₛ ^ 2) (hf : 0 < f) :
    let r := Real.sqrt (d ^ 2 + dₛ ^ 2)
    let S := {P : Matrix (Fin 2) (Fin 2) ℝ | P.IsSymm ∧ P.det = -(f ^ 2)}
    (r < 2 * f →
      let p := case2NewRootNeg d dₛ f
      let Pstar := symMat2 p.1 p.2.1 p.2.2
      Pstar ∈ S ∧ IsMinOn (objFs (symMat2 d (-d) dₛ)) S Pstar ∧
        objFs (symMat2 d (-d) dₛ) Pstar = (r - f) ^ 2 ∧
        ∀ Q ∈ S, IsMinOn (objFs (symMat2 d (-d) dₛ)) S Q → Q = Pstar) ∧
    (2 * f ≤ r →
      let pPos := case2NegOneRootPos d dₛ f
      let pNeg := case2NegOneRootNeg d dₛ f
      let Ppos := symMat2 pPos (pPos - d) (dₛ / 2)
      let Pneg := symMat2 pNeg (pNeg - d) (dₛ / 2)
      Ppos ∈ S ∧ Pneg ∈ S ∧
        IsMinOn (objFs (symMat2 d (-d) dₛ)) S Ppos ∧
        IsMinOn (objFs (symMat2 d (-d) dₛ)) S Pneg ∧
        objFs (symMat2 d (-d) dₛ) Ppos = (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ∧
        objFs (symMat2 d (-d) dₛ) Pneg = (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ∧
        (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ≤ (r - f) ^ 2) := by
  intro r S
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr
  have hrsq : r ^ 2 = d ^ 2 + dₛ ^ 2 := Real.sq_sqrt hr.le
  constructor
  · intro hlt p Pstar
    have hlt_sq : d ^ 2 + dₛ ^ 2 < 4 * f ^ 2 := by rw [← hrsq]; nlinarith
    have hpk := case2_newRootNeg_isPKKT hr hf
    rw [isPKKT_iff] at hpk
    have hPstar_mem : Pstar ∈ S := ⟨symMat2_isSymm _ _ _, by rw [det_symMat2]; exact hpk.2.2.2⟩
    have hval : objFs (symMat2 d (-d) dₛ) Pstar = (r - f) ^ 2 := case2_newRootNeg_objFs hr
    have huniq : ∀ Q ∈ S, IsMinOn (objFs (symMat2 d (-d) dₛ)) S Q → Q = Pstar := by
      intro Q hQS hQmin
      obtain ⟨lam, hQpk⟩ := isPKKT_of_isLocalExtrOn_matrix hf.ne' (symMat2_isSymm d (-d) dₛ) hQS
        (Or.inl hQmin.isLocalMinOn)
      rcases (case2_complete_classification hr hf).mp (by simpa using hQpk) with
        ⟨_, hle4, _⟩ | ⟨_, hpeq⟩ | ⟨_, hpeq⟩
      · linarith
      · exfalso
        have hQval : objFs (symMat2 d (-d) dₛ) Q = (r + f) ^ 2 := by
          rw [symMat2_of_prod_eq hQS.1 hpeq]; exact case2_newRootPos_objFs hr
        have hle : objFs (symMat2 d (-d) dₛ) Q ≤ objFs (symMat2 d (-d) dₛ) Pstar :=
          hQmin hPstar_mem
        rw [hQval, hval] at hle; nlinarith
      · exact symMat2_of_prod_eq hQS.1 hpeq
    obtain ⟨Q₀, hQ₀S, hQ₀min⟩ := exists_globalMin_objFs (symMat2 d (-d) dₛ) f
    rw [huniq Q₀ hQ₀S hQ₀min] at hQ₀min
    exact ⟨hPstar_mem, hQ₀min, hval, huniq⟩
  · intro hle pPos pNeg Ppos Pneg
    have hle4 : 4 * f ^ 2 ≤ d ^ 2 + dₛ ^ 2 := by rw [← hrsq]; nlinarith
    have hpkPos : IsPKKT d (-d) dₛ f pPos (pPos - d) (dₛ / 2) (-1) :=
      (case2_lambda_neg_one_roots_iff ..).mpr ⟨hle4, Or.inl rfl, rfl, rfl⟩
    have hpkNeg : IsPKKT d (-d) dₛ f pNeg (pNeg - d) (dₛ / 2) (-1) :=
      (case2_lambda_neg_one_roots_iff ..).mpr ⟨hle4, Or.inr rfl, rfl, rfl⟩
    have hPos_mem : Ppos ∈ S :=
      ⟨symMat2_isSymm _ _ _, by rw [det_symMat2]; exact ((isPKKT_iff ..).mp hpkPos).2.2.2⟩
    have hNeg_mem : Pneg ∈ S :=
      ⟨symMat2_isSymm _ _ _, by rw [det_symMat2]; exact ((isPKKT_iff ..).mp hpkNeg).2.2.2⟩
    have hPos_val : objFs (symMat2 d (-d) dₛ) Ppos = (1 / 2 : ℝ) * r ^ 2 - f ^ 2 := by
      rw [case2_lambda_neg_one_objFs hpkPos, hrsq]
    have hNeg_val : objFs (symMat2 d (-d) dₛ) Pneg = (1 / 2 : ℝ) * r ^ 2 - f ^ 2 := by
      rw [case2_lambda_neg_one_objFs hpkNeg, hrsq]
    have hcmp : (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ≤ (r - f) ^ 2 := by nlinarith [sq_nonneg (r - 2 * f)]
    have hlb : ∀ Q ∈ S, (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ≤ objFs (symMat2 d (-d) dₛ) Q := by
      obtain ⟨Q₀, hQ₀S, hQ₀min⟩ := exists_globalMin_objFs (symMat2 d (-d) dₛ) f
      obtain ⟨lam, hQ₀pk⟩ := isPKKT_of_isLocalExtrOn_matrix hf.ne' (symMat2_isSymm d (-d) dₛ)
        hQ₀S (Or.inl hQ₀min.isLocalMinOn)
      have hQ₀val : (1 / 2 : ℝ) * r ^ 2 - f ^ 2 ≤ objFs (symMat2 d (-d) dₛ) Q₀ := by
        rcases (case2_complete_classification hr hf).mp (by simpa using hQ₀pk) with
          ⟨rfl, h1⟩ | ⟨rfl, hpeq⟩ | ⟨rfl, hpeq⟩
        · rw [← symMat2_eq_self hQ₀S.1, case2_lambda_neg_one_objFs
            ((case2_lambda_neg_one_roots_iff ..).mpr h1), hrsq]
        · rw [symMat2_of_prod_eq hQ₀S.1 hpeq, case2_newRootPos_objFs hr]
          nlinarith [sq_nonneg (r - 2 * f)]
        · rw [symMat2_of_prod_eq hQ₀S.1 hpeq, case2_newRootNeg_objFs hr]; exact hcmp
      exact fun Q hQS ↦ le_trans hQ₀val (hQ₀min hQS)
    refine ⟨hPos_mem, hNeg_mem, ?_, ?_, hPos_val, hNeg_val, hcmp⟩
    · intro Q hQS; dsimp only; rw [hPos_val]; exact hlb Q hQS
    · intro Q hQS; dsimp only; rw [hNeg_val]; exact hlb Q hQS

end

end Papers.arxiv_2303_15459
