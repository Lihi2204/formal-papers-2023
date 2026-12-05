module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.ApproxSolutions

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Approximate Minimum-Norm Solutions and Error Bounds

This module formalizes Definitions 2 and 3 and Proposition 1 of Section 2 of Chun Lau and Bahman
Kalantari, *"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms"* (`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Ellipsoid-certified `ε`-approximate minimum-norm solutions (`IsApproxMinNormSol`,
   `IsApproxMinNormNormalSol`)**: three-condition ellipsoid-certified `ε`-approximate minimum-norm
   solutions of `A x = b` and `Aᵀ A x = Aᵀ b`, exact equivalence with the normal system
   `(Aᵀ * A, Aᵀ b)`, structural projections, and `2 × 2` separation witnesses.
2. **Minimum-norm solvability bridge and Proposition 1 analysis**: characterization of
   `A.pinv.toEuclideanLin b` as the unique minimum-norm solution of any solvable system `A x = b`,
   `2 × 2` positive definite and exact-residual counterexamples to the literal vector-norm bound,
   and sharp repaired norm-gap and Euclidean vector-error bounds.

## Main declarations

- `Papers.arxiv_2304_12168.IsApproxMinNormSol`,
  `Papers.arxiv_2304_12168.IsApproxMinNormNormalSol`,
  `Papers.arxiv_2304_12168.isApproxMinNormNormalSol_iff_isApproxMinNormSol`.
- `Papers.arxiv_2304_12168.toEuclideanLin_pinv_of_exists_eq`,
  `Papers.arxiv_2304_12168.existsUnique_toEuclideanLin_eq_and_norm_le`,
  `Papers.arxiv_2304_12168.norm_sub_norm_pinv_le_of_isApproxMinNormSol`,
  `Papers.arxiv_2304_12168.abs_norm_sub_norm_pinv_le_of_isApproxMinNormSol`,
  `Papers.arxiv_2304_12168.norm_sub_pinv_sq_le_of_isApproxMinNormSol`,
  `Papers.arxiv_2304_12168.norm_sub_pinv_le_of_isApproxMinNormSol`,
  `Papers.arxiv_2304_12168.norm_sub_pinv_le_of_isApproxMinNormSol_of_toEuclideanLin_eq`,
  `Papers.arxiv_2304_12168.exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_posDef`,
  `Papers.arxiv_2304_12168.exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_exact`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec2}`:
  - Definition 2 (`\label{minnormapp}`, lines 148–157): `IsApproxMinNormSol`.
  - Proposition 1 (`\label{propx}`, lines 159–165):
    `norm_sub_norm_pinv_le_of_isApproxMinNormSol`,
    `abs_norm_sub_norm_pinv_le_of_isApproxMinNormSol`,
    `norm_sub_pinv_sq_le_of_isApproxMinNormSol`,
    `norm_sub_pinv_le_of_isApproxMinNormSol`,
    `norm_sub_pinv_le_of_isApproxMinNormSol_of_toEuclideanLin_eq`,
    `exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_posDef`,
    `exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_exact`.
  - Definition 3 (`\label{minnormappnormal}`, lines 211–222): `IsApproxMinNormNormalSol`,
    `isApproxMinNormNormalSol_iff_isApproxMinNormSol`.

## Formalization notes

- **Statement discrepancy in `\label{propx}` (Section 2, lines 159–165)**: For a solvable system
  `A x = b` with minimum-norm solution `x_* = A.pinv.toEuclideanLin b` and an `ε`-approximate
  minimum-norm solution `x_ε` satisfying `‖x_*‖ ≤ ‖x_ε‖` (`ε ∈ (0, 1)`), `‖x_ε - x_*‖ ≤ ε` need not
  hold even for invertible positive definite `A = diag(1, 1/10)`
  (`exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_posDef`) or zero-residual `A = diag(1, 0)`
  (`exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_exact`). Both the norm-gap bound
  `0 ≤ ‖x_ε‖ - ‖x_*‖ ≤ ε` (`norm_sub_norm_pinv_le_of_isApproxMinNormSol`,
  `abs_norm_sub_norm_pinv_le_of_isApproxMinNormSol`) and the Euclidean vector-error bound
  `‖x_ε - x_*‖ ≤ √(ε (‖x_ε‖ + ‖x_*‖) + 2 ε ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ ‖x_*‖)`
  (`norm_sub_pinv_le_of_isApproxMinNormSol`, specializing to `√(ε (‖x_ε‖ + ‖x_*‖))` under
  `A x_ε = b` in `norm_sub_pinv_le_of_isApproxMinNormSol_of_toEuclideanLin_eq`) hold.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Ellipsoid-certified `ε`-approximate minimum-norm solutions -/

section ApproxMinNormSol

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is an *`ε`-approximate minimum-norm solution* of `A x = b`
if `‖A x - b‖ ≤ ε` and there exists `0 < ρ_low ≤ ‖x‖` such that `b ∉ openEllipsoid A ρ_low` and
`‖x‖ - ρ_low ≤ ε`. -/
def IsApproxMinNormSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  ‖A.toEuclideanLin x - b‖ ≤ ε ∧
    ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧ b ∉ openEllipsoid A ρ_low ∧ ‖x‖ - ρ_low ≤ ε

/-- Definitional unfolding of `IsApproxMinNormSol`. -/
theorem isApproxMinNormSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsApproxMinNormSol A b ε x ↔
      ‖A.toEuclideanLin x - b‖ ≤ ε ∧
        ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧ b ∉ openEllipsoid A ρ_low ∧ ‖x‖ - ρ_low ≤ ε :=
  Iff.rfl
@[simp, grind =]
theorem isApproxMinNormSol_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} :
    IsApproxMinNormSol A b ε x ↔
      ‖A.toEuclideanLin x - b‖ ≤ ε ∧
        ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧ b ∉ openEllipsoid A ρ_low ∧ ‖x‖ - ρ_low ≤ ε :=
  Iff.rfl
/-- Every `ε`-approximate minimum-norm solution of `A x = b` is an `ε`-approximate linear
solution. -/
theorem IsApproxMinNormSol.isApproxLinearSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormSol A b ε x) :
    IsApproxLinearSol A b ε x := h.1
/-- Any `ε`-approximate minimum-norm solution forces `0 ≤ ε`. -/
theorem IsApproxMinNormSol.nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormSol A b ε x) : 0 ≤ ε :=
  h.isApproxLinearSol.nonneg
/-- Every `ε`-approximate minimum-norm solution `x` has strictly positive Euclidean norm. -/
theorem IsApproxMinNormSol.norm_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormSol A b ε x) : 0 < ‖x‖ := by
  obtain ⟨ρ_low, hpos, hle, _, _⟩ := h.2; exact hpos.trans_le hle
/-- Every `ε`-approximate minimum-norm solution is nonzero. -/
theorem IsApproxMinNormSol.ne_zero {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormSol A b ε x) : x ≠ 0 :=
  norm_pos_iff.mp h.norm_pos
/-- If `(A, b)` admits an `ε`-approximate minimum-norm solution, then `b ≠ 0`. -/
theorem IsApproxMinNormSol.right_ne_zero {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormSol A b ε x) : b ≠ 0 := by
  obtain ⟨ρ_low, hpos, _, hb_not, _⟩ := h.2
  rintro rfl; exact hb_not (zero_mem_openEllipsoid A hpos)
/-- If `x` is an `ε`-approximate minimum-norm solution of `A x = b`, then `b` lies outside
`openEllipsoid A (‖x‖ - ε)`. -/
theorem IsApproxMinNormSol.not_mem_openEllipsoid_norm_sub {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x : EuclideanSpace ℝ n}
    (h : IsApproxMinNormSol A b ε x) :
    b ∉ openEllipsoid A (‖x‖ - ε) := by
  obtain ⟨ρ_low, _, _, hb_not, hgap⟩ := h.2
  exact fun hmem ↦ hb_not (openEllipsoid_mono (by linarith) hmem)

end ApproxMinNormSol

section ApproxMinNormNormalSol

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is an *`ε`-approximate minimum-norm solution of the normal
equation* `Aᵀ A x = Aᵀ b` if `‖Aᵀ A x - Aᵀ b‖ ≤ ε` and there exists `0 < ρ_low ≤ ‖x‖` such that
`Aᵀ b ∉ openEllipsoid (Aᵀ * A) ρ_low` and `‖x‖ - ρ_low ≤ ε`. -/
def IsApproxMinNormNormalSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε ∧
    ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧
      Aᵀ.toEuclideanLin b ∉ openEllipsoid (Aᵀ * A) ρ_low ∧ ‖x‖ - ρ_low ≤ ε
/-- Definitional unfolding of `IsApproxMinNormNormalSol`. -/
theorem isApproxMinNormNormalSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsApproxMinNormNormalSol A b ε x ↔
      ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε ∧
        ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧
          Aᵀ.toEuclideanLin b ∉ openEllipsoid (Aᵀ * A) ρ_low ∧ ‖x‖ - ρ_low ≤ ε :=
  Iff.rfl
@[simp, grind =]
theorem isApproxMinNormNormalSol_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} :
    IsApproxMinNormNormalSol A b ε x ↔
      ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε ∧
        ∃ ρ_low : ℝ, 0 < ρ_low ∧ ρ_low ≤ ‖x‖ ∧
          Aᵀ.toEuclideanLin b ∉ openEllipsoid (Aᵀ * A) ρ_low ∧ ‖x‖ - ρ_low ≤ ε :=
  Iff.rfl
/-- Equivalence of `IsApproxMinNormNormalSol` with `IsApproxMinNormSol` applied to the
normal system `(Aᵀ * A, Aᵀ.toEuclideanLin b)`. -/
@[grind =]
theorem isApproxMinNormNormalSol_iff_isApproxMinNormSol {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x : EuclideanSpace ℝ n} :
    IsApproxMinNormNormalSol A b ε x ↔
      IsApproxMinNormSol (Aᵀ * A) (Aᵀ.toEuclideanLin b) ε x := Iff.rfl
/-- Every `ε`-approximate minimum-norm normal solution is an `ε`-approximate normal solution. -/
theorem IsApproxMinNormNormalSol.isApproxNormalSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x : EuclideanSpace ℝ n} (h : IsApproxMinNormNormalSol A b ε x) :
    IsApproxNormalSol A b ε x := h.1
/-- Every `ε`-approximate minimum-norm normal solution has strictly positive Euclidean norm. -/
theorem IsApproxMinNormNormalSol.norm_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxMinNormNormalSol A b ε x) : 0 < ‖x‖ :=
  (isApproxMinNormNormalSol_iff_isApproxMinNormSol.mp h).norm_pos
/-- If `x` is an `ε`-approximate minimum-norm normal solution of `(A, b)`, then
`Aᵀ.toEuclideanLin b ∉ openEllipsoid (Aᵀ * A) (‖x‖ - ε)`. -/
theorem IsApproxMinNormNormalSol.not_mem_openEllipsoid_norm_sub {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x : EuclideanSpace ℝ n}
    (h : IsApproxMinNormNormalSol A b ε x) :
    Aᵀ.toEuclideanLin b ∉ openEllipsoid (Aᵀ * A) (‖x‖ - ε) :=
  (isApproxMinNormNormalSol_iff_isApproxMinNormSol.mp h).not_mem_openEllipsoid_norm_sub

end ApproxMinNormNormalSol

section ApproxMinNormWitnesses
private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq := (norm_sq_toLp_fin_two u v).trans h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_sq_sub_toLp_fin_two (u₁ v₁ u₂ v₂ : ℝ) :
    ‖(WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂]‖ ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
  have hsub : (WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂] =
      WithLp.toLp 2 ![u₁ - u₂, v₁ - v₂] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp)
  rw [hsub, norm_sq_toLp_fin_two]

private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

/-- Positive separation witness for `IsApproxMinNormSol` on `Fin 2` with `ε ∈ Set.Ioo 0 1`
and `A x ≠ b` (realizing the inner-`b` case `b ∈ openEllipsoid A ‖x‖`). -/
theorem exists_isApproxMinNormSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      ε ∈ Set.Ioo 0 1 ∧ A.toEuclideanLin x ≠ b ∧ b ∈ openEllipsoid A ‖x‖ ∧
        IsApproxMinNormSol A b ε x := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 0]
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
    fun v ↦ by simp [toEuclideanLin]
  have hx_norm : ‖x‖ = 5 / 4 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hb_norm : ‖b‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  refine ⟨1, b, x, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ⟨b, by linarith, h1 b⟩, ?_, 1,
    by norm_num, by linarith, ?_, by linarith⟩
  · rw [h1]; intro h
    have h0 : (5 / 4 : ℝ) = 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  · rw [h1]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)
  · rw [not_mem_openEllipsoid_iff]
    intro y hy; rw [h1] at hy; subst hy; linarith

/-- Negative separation witness for `IsApproxMinNormSol` on `Fin 2` (`ε ∈ Set.Ioo 0 1`): an
exact solution of excessive norm satisfies `IsApproxLinearSol` yet fails
`IsApproxMinNormSol`. -/
theorem exists_not_isApproxMinNormSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      ε ∈ Set.Ioo 0 1 ∧ IsApproxLinearSol A b ε x ∧ ¬ IsApproxMinNormSol A b ε x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4 / 3]
  have hAx : A.toEuclideanLin x = b := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 (4 / 3)
  have hAb : A.toEuclideanLin b = b := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 0
  have hx_norm : ‖x‖ = 5 / 3 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hb_norm : ‖b‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  refine ⟨A, b, x, 1 / 2, ⟨by norm_num, by norm_num⟩,
    isApproxLinearSol_of_toEuclideanLin_eq hAx (by norm_num), ?_⟩
  rintro ⟨_, ρ_low, _, _, hb_not, hgap⟩; exact hb_not ⟨b, by linarith, hAb⟩

end ApproxMinNormWitnesses


/-! ### Minimum-norm solvability bridge and Proposition 1 analysis -/

section MinNormPinvBridge
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- When `A x = b` is solvable, `A.pinv.toEuclideanLin b` is an exact solution of `A x = b`. -/
theorem toEuclideanLin_pinv_of_exists_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  obtain ⟨x, rfl⟩ := hsol
  calc A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin x))
      = (A * A.pinv * A).toEuclideanLin x := by
          simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    _ = A.toEuclideanLin x := by rw [mul_pinv_mul_self]
/-- Consistency criterion via `Matrix.pinv`: `A x = b` is solvable if and only if
`A.pinv.toEuclideanLin b` solves `A x = b`. -/
theorem exists_toEuclideanLin_eq_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} :
    (∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) ↔
      A.toEuclideanLin (A.pinv.toEuclideanLin b) = b :=
  ⟨toEuclideanLin_pinv_of_exists_eq, fun h ↦ ⟨A.pinv.toEuclideanLin b, h⟩⟩
/-- Every exact solution `x` of `A x = b` satisfies `‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖`. -/
theorem norm_pinv_le_of_toEuclideanLin_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : A.toEuclideanLin x = b) :
    ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖ :=
  norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hx)
/-- Among exact solutions `x` of `A x = b`, `‖x‖ = ‖A.pinv.toEuclideanLin b‖` holds if and only if
`x = A.pinv.toEuclideanLin b`. -/
theorem norm_eq_norm_pinv_iff_eq_of_toEuclideanLin_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : A.toEuclideanLin x = b) :
    ‖x‖ = ‖A.pinv.toEuclideanLin b‖ ↔ x = A.pinv.toEuclideanLin b :=
  norm_eq_norm_pinv_iff_eq (isLeastSquaresSol_of_toEuclideanLin_eq hx)
/-- A solution `xStar` of `A x = b` has minimal Euclidean norm among all solutions if and only if
`xStar = A.pinv.toEuclideanLin b`. -/
theorem eq_pinv_iff_toEuclideanLin_eq_and_norm_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) {xStar : EuclideanSpace ℝ n} :
    xStar = A.pinv.toEuclideanLin b ↔
      A.toEuclideanLin xStar = b ∧
        ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b → ‖xStar‖ ≤ ‖x‖ := by
  refine ⟨?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨toEuclideanLin_pinv_of_exists_eq hsol, fun _ hx ↦ norm_pinv_le_of_toEuclideanLin_eq hx⟩
  · exact (norm_eq_norm_pinv_iff_eq_of_toEuclideanLin_eq hx).mp
      (le_antisymm (hmin _ (toEuclideanLin_pinv_of_exists_eq hsol))
        (norm_pinv_le_of_toEuclideanLin_eq hx))
/-- For every `A` and `b`, `b` never belongs to `openEllipsoid A ‖A.pinv.toEuclideanLin b‖`. -/
theorem not_mem_openEllipsoid_norm_pinv (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    b ∉ openEllipsoid A ‖A.pinv.toEuclideanLin b‖ :=
  not_mem_openEllipsoid_iff.mpr fun _ hx ↦ norm_pinv_le_of_toEuclideanLin_eq hx
/-- Any radius `ρ ≤ ‖A.pinv.toEuclideanLin b‖` satisfies `b ∉ openEllipsoid A ρ`. -/
theorem not_mem_openEllipsoid_of_le_norm_pinv {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ : ℝ} (hρ : ρ ≤ ‖A.pinv.toEuclideanLin b‖) : b ∉ openEllipsoid A ρ :=
  fun hmem ↦ not_mem_openEllipsoid_norm_pinv A b (openEllipsoid_mono hρ hmem)
/-- For a solvable system `A x = b`, any radius `ρ` with `b ∉ openEllipsoid A ρ` satisfies
`ρ ≤ ‖A.pinv.toEuclideanLin b‖`. -/
theorem le_norm_pinv_of_not_mem_openEllipsoid {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ : ℝ}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) (hb : b ∉ openEllipsoid A ρ) :
    ρ ≤ ‖A.pinv.toEuclideanLin b‖ :=
  not_mem_openEllipsoid_iff.mp hb _ (toEuclideanLin_pinv_of_exists_eq hsol)

/-- **Norm upper bound for approximate minimum-norm solutions**: if `A x = b` is solvable and
`x_ε` is an `ε`-approximate minimum-norm solution, then `‖x_ε‖ - ‖A.pinv.toEuclideanLin b‖ ≤ ε`. -/
theorem norm_sub_norm_pinv_le_of_isApproxMinNormSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x_ε : EuclideanSpace ℝ n}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hx : IsApproxMinNormSol A b ε x_ε) :
    ‖x_ε‖ - ‖A.pinv.toEuclideanLin b‖ ≤ ε := by
  obtain ⟨ρ_low, _, _, hb_not, hgap⟩ := hx.2
  linarith [le_norm_pinv_of_not_mem_openEllipsoid hsol hb_not]

/-- **Absolute norm-gap bound for approximate minimum-norm solutions**: if `A x = b` is solvable,
`x_ε` is an `ε`-approximate minimum-norm solution, and `‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖`, then
`|‖x_ε‖ - ‖A.pinv.toEuclideanLin b‖| ≤ ε`. -/
theorem abs_norm_sub_norm_pinv_le_of_isApproxMinNormSol {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x_ε : EuclideanSpace ℝ n}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hx : IsApproxMinNormSol A b ε x_ε) (hle : ‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖) :
    |‖x_ε‖ - ‖A.pinv.toEuclideanLin b‖| ≤ ε := by
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact norm_sub_norm_pinv_le_of_isApproxMinNormSol hsol hx

/-- **Squared Euclidean vector-error bound for approximate minimum-norm solutions**: if `A x = b`
is solvable and `x_ε` is an `ε`-approximate minimum-norm solution, then
`‖x_ε - A.pinv.toEuclideanLin b‖ ^ 2 ≤ ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) +
2 * ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A.pinv.toEuclideanLin b‖`. -/
theorem norm_sub_pinv_sq_le_of_isApproxMinNormSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x_ε : EuclideanSpace ℝ n}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hx : IsApproxMinNormSol A b ε x_ε) :
    ‖x_ε - A.pinv.toEuclideanLin b‖ ^ 2 ≤
      ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) +
        2 * ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A.pinv.toEuclideanLin b‖ := by
  set xStar := A.pinv.toEuclideanLin b
  have hAxStar : A.toEuclideanLin xStar = b := toEuclideanLin_pinv_of_exists_eq hsol
  have hproj : (A.pinv * A).toEuclideanLin xStar = xStar := by
    dsimp [xStar]
    calc (A.pinv * A).toEuclideanLin (A.pinv.toEuclideanLin b)
        = (A.pinv * A * A.pinv).toEuclideanLin b := by
            simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
      _ = A.pinv.toEuclideanLin b := by rw [pinv_mul_self_mul_pinv]
  have hinner :
      ⟪xStar - x_ε, xStar⟫_ℝ = ⟪A.pinv.toEuclideanLin (b - A.toEuclideanLin x_ε), xStar⟫_ℝ := by
    calc ⟪xStar - x_ε, xStar⟫_ℝ = ⟪xStar - x_ε, (A.pinv * A).toEuclideanLin xStar⟫_ℝ := by
            rw [hproj]
      _ = ⟪(A.pinv * A)ᴴ.toEuclideanLin (xStar - x_ε), xStar⟫_ℝ := by
            rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪(A.pinv * A).toEuclideanLin (xStar - x_ε), xStar⟫_ℝ := by
            rw [(isHermitian_pinv_mul A).eq]
      _ = ⟪A.pinv.toEuclideanLin (b - A.toEuclideanLin x_ε), xStar⟫_ℝ := by
            have hcomp : (A.pinv * A).toEuclideanLin (xStar - x_ε) =
                A.pinv.toEuclideanLin (A.toEuclideanLin (xStar - x_ε)) := by
              simp [toEuclideanLin, toLpLin_mul_same]
            rw [hcomp, map_sub, hAxStar]
  have hid : ‖x_ε - xStar‖ ^ 2 = (‖x_ε‖ ^ 2 - ‖xStar‖ ^ 2) + 2 * ⟪xStar - x_ε, xStar⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm xStar x_ε]
    ring
  have hterm1 : ‖x_ε‖ ^ 2 - ‖xStar‖ ^ 2 ≤ ε * (‖x_ε‖ + ‖xStar‖) := by
    have hgap : ‖x_ε‖ - ‖xStar‖ ≤ ε := norm_sub_norm_pinv_le_of_isApproxMinNormSol hsol hx
    calc ‖x_ε‖ ^ 2 - ‖xStar‖ ^ 2 = (‖x_ε‖ - ‖xStar‖) * (‖x_ε‖ + ‖xStar‖) := by ring
      _ ≤ ε * (‖x_ε‖ + ‖xStar‖) :=
            mul_le_mul_of_nonneg_right hgap (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hterm2 : ⟪xStar - x_ε, xStar⟫_ℝ ≤
      ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖xStar‖ := by
    rw [hinner]
    have hres : ‖b - A.toEuclideanLin x_ε‖ ≤ ε := by rw [norm_sub_rev]; exact hx.1
    calc ⟪A.pinv.toEuclideanLin (b - A.toEuclideanLin x_ε), xStar⟫_ℝ
        ≤ ‖A.pinv.toEuclideanLin (b - A.toEuclideanLin x_ε)‖ * ‖xStar‖ := real_inner_le_norm _ _
      _ ≤ (‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖b - A.toEuclideanLin x_ε‖) *
            ‖xStar‖ := mul_le_mul_of_nonneg_right
              (A.pinv.toEuclideanLin.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ε) * ‖xStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hres (norm_nonneg _)) (norm_nonneg _)
      _ = ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖xStar‖ := by ring
  linarith

/-- **Sharp Euclidean vector-error bound for approximate minimum-norm solutions**: if `A x = b` is
solvable and `x_ε` is an `ε`-approximate minimum-norm solution, then
`‖x_ε - A.pinv.toEuclideanLin b‖ ≤ √(ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) +
2 * ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A.pinv.toEuclideanLin b‖)`. -/
theorem norm_sub_pinv_le_of_isApproxMinNormSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x_ε : EuclideanSpace ℝ n}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hx : IsApproxMinNormSol A b ε x_ε) :
    ‖x_ε - A.pinv.toEuclideanLin b‖ ≤
      Real.sqrt (ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) +
        2 * ε * ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A.pinv.toEuclideanLin b‖) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sub_pinv_sq_le_of_isApproxMinNormSol hsol hx)

/-- **Zero-residual vector-error bound for approximate minimum-norm solutions**: if `x_ε` solves
`A x_ε = b` exactly and is an `ε`-approximate minimum-norm solution, then
`‖x_ε - A.pinv.toEuclideanLin b‖ ≤ √(ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖))`. -/
theorem norm_sub_pinv_le_of_isApproxMinNormSol_of_toEuclideanLin_eq {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x_ε : EuclideanSpace ℝ n}
    (hAx : A.toEuclideanLin x_ε = b) (hx : IsApproxMinNormSol A b ε x_ε) :
    ‖x_ε - A.pinv.toEuclideanLin b‖ ≤
      Real.sqrt (ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖)) := by
  have hpyth := norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (isLeastSquaresSol_of_toEuclideanLin_eq hAx)
  have hgap := norm_sub_norm_pinv_le_of_isApproxMinNormSol ⟨x_ε, hAx⟩ hx
  have hsq : ‖x_ε - A.pinv.toEuclideanLin b‖ ^ 2 ≤ ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) := by
    calc ‖x_ε - A.pinv.toEuclideanLin b‖ ^ 2
        = ‖x_ε‖ ^ 2 - ‖A.pinv.toEuclideanLin b‖ ^ 2 := by linarith
      _ = (‖x_ε‖ - ‖A.pinv.toEuclideanLin b‖) * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) := by ring
      _ ≤ ε * (‖x_ε‖ + ‖A.pinv.toEuclideanLin b‖) :=
            mul_le_mul_of_nonneg_right hgap (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

end MinNormPinvBridge

section MinNormExistsUnique
variable {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]

/-- Every solvable linear system `A x = b` admits a unique solution of minimal Euclidean norm. -/
theorem existsUnique_toEuclideanLin_eq_and_norm_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    ∃! xStar : EuclideanSpace ℝ n,
      A.toEuclideanLin xStar = b ∧
        ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b → ‖xStar‖ ≤ ‖x‖ := by
  classical
  cases nonempty_fintype m
  exact ⟨A.pinv.toEuclideanLin b,
    (eq_pinv_iff_toEuclideanLin_eq_and_norm_le hsol).mp rfl,
    fun _ hx ↦ (eq_pinv_iff_toEuclideanLin_eq_and_norm_le hsol).mpr hx⟩

end MinNormExistsUnique

section PropOneCounterexamples

private lemma isMoorePenroseInverse_diagonal_fin_two {a₀ a₁ g₀ g₁ : ℝ}
    (ha₀ : a₀ * g₀ * a₀ = a₀) (ha₁ : a₁ * g₁ * a₁ = a₁)
    (hg₀ : g₀ * a₀ * g₀ = g₀) (hg₁ : g₁ * a₁ * g₁ = g₁) :
    IsMoorePenroseInverse (diagonal ![a₀, a₁]) (diagonal ![g₀, g₁]) := by
  refine ⟨?_, ?_, IsHermitian.ext fun i j ↦ ?_, IsHermitian.ext fun i j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal, ha₀, ha₁]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal, hg₀, hg₁]
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp

/-- **Invertible positive definite witness exceeding `ε` in Euclidean vector distance**: for
`A = diag(1, 1/10)`, `b = (1, 0)`, `ε = 1/2 ∈ (0, 1)`, and `x_ε = (3/4, 1)` (`ρ_low = 1`), `A` is
symmetric positive definite and invertible, `A x = b` is solvable, `x_ε` is an `ε`-approximate
minimum-norm solution with `‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖`, yet
`ε < ‖x_ε - A.pinv.toEuclideanLin b‖`. -/
theorem exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_posDef :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_ε : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      A.PosDef ∧ IsUnit A ∧ (∃ x, A.toEuclideanLin x = b) ∧ ε ∈ Set.Ioo 0 1 ∧
        IsApproxMinNormSol A b ε x_ε ∧ ‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖ ∧
        ε < ‖x_ε - A.pinv.toEuclideanLin b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 10]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1]
  have hPD : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hUnit : IsUnit A := A.isUnit_iff_isUnit_det.mpr <| by
    have hdet : A.det = 1 / 10 := by simp [A, det_diagonal, Fin.prod_univ_two]
    rw [hdet]; norm_num
  have hAb : A.toEuclideanLin b = b := by
    simpa only [one_mul, mul_zero] using diagonal_toEuclideanLin_fin_two 1 (1 / 10) 1 0
  have hpinvA : A.pinv = diagonal ![1, 10] := pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hpinvb : A.pinv.toEuclideanLin b = b := by
    rw [hpinvA]; simpa only [one_mul, mul_zero] using diagonal_toEuclideanLin_fin_two 1 10 1 0
  have hb_norm : ‖b‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hx_norm : ‖x_ε‖ = 5 / 4 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hres : ‖A.toEuclideanLin x_ε - b‖ ≤ 1 / 2 := by
    have hAx : A.toEuclideanLin x_ε = WithLp.toLp 2 ![3 / 4, 1 / 10] := by
      simpa only [one_mul, mul_one] using diagonal_toEuclideanLin_fin_two 1 (1 / 10) (3 / 4) 1
    rw [hAx]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)
  have hb_not : b ∉ openEllipsoid A 1 := by
    simpa only [hpinvb, hb_norm] using not_mem_openEllipsoid_norm_pinv A b
  have herr : (1 / 2 : ℝ) < ‖x_ε - A.pinv.toEuclideanLin b‖ := by
    rw [hpinvb]
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)
  exact ⟨A, b, x_ε, 1 / 2, hPD, hUnit, ⟨b, hAb⟩, ⟨by norm_num, by norm_num⟩,
    ⟨hres, 1, by norm_num, by linarith, hb_not, by linarith⟩,
    by rw [hpinvb, hb_norm, hx_norm]; norm_num, herr⟩

/-- **Exact-residual positive semidefinite witness exceeding `ε` in Euclidean vector distance**:
for `A = diag(1, 0)`, `b = (1, 0)`, `ε = 1/2 ∈ (0, 1)`, and `x_ε = (1, 3/4)` (`ρ_low = 1`), `A` is
positive semidefinite, `A x_ε = b` holds with zero residual, `x_ε` is an `ε`-approximate
minimum-norm solution with `‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖`, yet
`ε < ‖x_ε - A.pinv.toEuclideanLin b‖`. -/
theorem exists_not_norm_sub_pinv_le_of_isApproxMinNormSol_exact :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_ε : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      A.PosSemidef ∧ A.toEuclideanLin x_ε = b ∧ ε ∈ Set.Ioo 0 1 ∧
        IsApproxMinNormSol A b ε x_ε ∧ ‖A.pinv.toEuclideanLin b‖ ≤ ‖x_ε‖ ∧
        ε < ‖x_ε - A.pinv.toEuclideanLin b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3 / 4]
  have hPSD : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAx : A.toEuclideanLin x_ε = b := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 (3 / 4)
  have hpinvA : A.pinv = A := pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hpinvb : A.pinv.toEuclideanLin b = b := by
    rw [hpinvA]; simpa only [one_mul, mul_zero] using diagonal_toEuclideanLin_fin_two 1 0 1 0
  have hb_norm : ‖b‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hx_norm : ‖x_ε‖ = 5 / 4 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hb_not : b ∉ openEllipsoid A 1 := by
    simpa only [hpinvb, hb_norm] using not_mem_openEllipsoid_norm_pinv A b
  have herr : (1 / 2 : ℝ) < ‖x_ε - A.pinv.toEuclideanLin b‖ := by
    rw [hpinvb]
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)
  exact ⟨A, b, x_ε, 1 / 2, hPSD, hAx, ⟨by norm_num, by norm_num⟩,
    ⟨by rw [hAx, sub_self, norm_zero]; norm_num, 1, by norm_num, by linarith, hb_not, by linarith⟩,
    by rw [hpinvb, hb_norm, hx_norm]; norm_num, herr⟩

end PropOneCounterexamples

end Papers.arxiv_2304_12168
