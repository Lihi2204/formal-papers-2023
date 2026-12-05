module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.SecularWalk
public import Papers.arxiv_2309_13268.VertexWalk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 4 Product Johnson Walk and Lemma 4 (`lem:layer_4_success`)

This module formalizes Section 5.1 (`subsec:layer_4`, `main.tex:549-688`) of Guanzhong Li and
Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* The 9-dimensional invariant subspace `ℋ₀` of the product Johnson vertex-walk on
  `G₄ = J(r₁, m) × J(r₂, m)`, whose matrices `A, B`, initial state `|ψ₀⟩`, walk step
  `W = (2 B B† - I)(2 A A† - I)`, and check `C₄ = 2 |t⟩⟨t| - I` (`|t⟩ = |e₉⟩`) factor cleanly
  as a tensor product of two 3-dimensional `J(rᵢ, m)` (`|K| = 1`) walk factors via
  `l4Row : Fin 9 ≃ Fin 3 × Fin 3`.
* **Lemma 4 (`lem:layer_4_success`, `layer4_success_amplitude`)**: Setting
  `t₁ = ⌊(π / 2) √(m / 2)⌉` and `t₂ = ⌊(π / 4) √(r₁ r₂) / m⌉`, the success amplitude
  `p = |⟨t | (W^{t₁} C₄)^{t₂} | ψ₀⟩|` satisfies
  `1 - 10500 * (m / r₁ + m / r₂ + 1 / m) ≤ p` for all `1 ≤ m`, `m + 2 ≤ r₁`, `m + 2 ≤ r₂`.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

/-! ### 1. Tensor Factorization and 9D Layer-4 Subspace (`main.tex:614-658`) -/

/-- Exact row bijection `Fin 9 ≃ Fin 3 × Fin 3` matching the 9 basis states
`|(j₁, j₂)-(k₁, k₂)⟩` of `main.tex:618-655` with the tensor product of the two 3-state
`J(r₁, m)` and `J(r₂, m)` factors (`0 ↦ (0,0), 1 ↦ (0,1), 2 ↦ (1,1)` per factor). -/
@[expose] def l4Row : Fin 9 ≃ Fin 3 × Fin 3 where
  toFun i := match i.1 with
    | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)
    | 4 => (2, 0) | 5 => (2, 1) | 6 => (0, 2) | 7 => (1, 2) | _ => (2, 2)
  invFun p := match p.1.1, p.2.1 with
    | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 2 | 1, 1 => 3
    | 2, 0 => 4 | 2, 1 => 5 | 0, 2 => 6 | 1, 2 => 7 | _, _ => 8
  left_inv := by decide
  right_inv := by decide

theorem l4Row_eight : l4Row 8 = (2, 2) := rfl

theorem l4Row_eq_two_two_iff (i : Fin 9) : l4Row i = (2, 2) ↔ i = 8 := by
  fin_cases i <;> decide

/-- Tensor product of two 3-dimensional factor vectors inside the 9-dimensional Layer-4
invariant subspace `ℋ₀`. -/
@[expose] noncomputable def l4Tensor (x y : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 9) :=
  WithLp.toLp 2 fun i ↦ x (l4Row i).1 * y (l4Row i).2

theorem l4Tensor_apply (x y : EuclideanSpace ℂ (Fin 3)) (i : Fin 9) :
    l4Tensor x y i = x (l4Row i).1 * y (l4Row i).2 := rfl

/-- Columns `a₀, a₁` of the 3-dimensional `A`-factor for `J(r, m)` (`|K| = 1`). -/
@[expose] noncomputable def l4ColA1D (r m : ℕ) (j : Fin 2) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match j.1, i.1 with
    | 0, 0 => (Real.sqrt (((r : ℝ) - m - 1) / ((r : ℝ) - m)) : ℂ)
    | 0, 1 => (Real.sqrt (1 / ((r : ℝ) - m)) : ℂ)
    | 1, 2 => 1
    | _, _ => 0

theorem l4ColA1D_zero (r m : ℕ) (i : Fin 3) : l4ColA1D r m 0 i =
    match i.1 with
    | 0 => (Real.sqrt (((r : ℝ) - m - 1) / ((r : ℝ) - m)) : ℂ)
    | 1 => (Real.sqrt (1 / ((r : ℝ) - m)) : ℂ)
    | _ => 0 := by fin_cases i <;> rfl

theorem l4ColA1D_one (r m : ℕ) (i : Fin 3) :
    l4ColA1D r m 1 i = if i = 2 then 1 else 0 := by fin_cases i <;> rfl

/-- Columns `b₀, b₁` of the 3-dimensional `B`-factor for `J(r, m)` (`|K| = 1`). -/
@[expose] noncomputable def l4ColB1D (m : ℕ) (j : Fin 2) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match j.1, i.1 with
    | 0, 0 => 1
    | 1, 1 => (Real.sqrt (1 / ((m : ℝ) + 1)) : ℂ)
    | 1, 2 => (Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) : ℂ)
    | _, _ => 0

theorem l4ColB1D_zero (m : ℕ) (i : Fin 3) :
    l4ColB1D m 0 i = if i = 0 then 1 else 0 := by fin_cases i <;> rfl

theorem l4ColB1D_one (m : ℕ) (i : Fin 3) : l4ColB1D m 1 i =
    match i.1 with
    | 1 => (Real.sqrt (1 / ((m : ℝ) + 1)) : ℂ)
    | 2 => (Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) : ℂ)
    | _ => 0 := by fin_cases i <;> rfl

/-- 3-dimensional initial state for a single `J(r, m)` factor (`|K| = 1`). -/
@[expose] noncomputable def l4Init1D (r m : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i.1 with
    | 0 => (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ)
    | 1 => (Real.sqrt (1 / (r : ℝ)) : ℂ)
    | _ => (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ)

/-- The 4 columns of `A` in `ℋ₀` (`main.tex:618-628`). -/
@[expose] noncomputable def l4ColA (r₁ r₂ m : ℕ) (k : Fin 4) : EuclideanSpace ℂ (Fin 9) :=
  match k.1 with
  | 0 => l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 0)
  | 1 => l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 0)
  | 2 => l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 1)
  | _ => l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 1)

theorem l4ColA_zero (r₁ r₂ m : ℕ) :
    l4ColA r₁ r₂ m 0 = l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 0) := rfl

theorem l4ColA_one (r₁ r₂ m : ℕ) :
    l4ColA r₁ r₂ m 1 = l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 0) := rfl

theorem l4ColA_two (r₁ r₂ m : ℕ) :
    l4ColA r₁ r₂ m 2 = l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 1) := rfl

theorem l4ColA_three (r₁ r₂ m : ℕ) :
    l4ColA r₁ r₂ m 3 = l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 1) := rfl

/-- The 4 columns of `B` in `ℋ₀` (`main.tex:629-639`). -/
@[expose] noncomputable def l4ColB (m : ℕ) (k : Fin 4) : EuclideanSpace ℂ (Fin 9) :=
  match k.1 with
  | 0 => l4Tensor (l4ColB1D m 0) (l4ColB1D m 0)
  | 1 => l4Tensor (l4ColB1D m 1) (l4ColB1D m 0)
  | 2 => l4Tensor (l4ColB1D m 0) (l4ColB1D m 1)
  | _ => l4Tensor (l4ColB1D m 1) (l4ColB1D m 1)

theorem l4ColB_zero (m : ℕ) : l4ColB m 0 = l4Tensor (l4ColB1D m 0) (l4ColB1D m 0) := rfl

theorem l4ColB_one (m : ℕ) : l4ColB m 1 = l4Tensor (l4ColB1D m 1) (l4ColB1D m 0) := rfl

theorem l4ColB_two (m : ℕ) : l4ColB m 2 = l4Tensor (l4ColB1D m 0) (l4ColB1D m 1) := rfl

theorem l4ColB_three (m : ℕ) : l4ColB m 3 = l4Tensor (l4ColB1D m 1) (l4ColB1D m 1) := rfl

/-- Column space `col(A) ⊆ ℂ⁹` for Layer 4. -/
@[expose] noncomputable def l4SubA (r₁ r₂ m : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 9)) :=
  Submodule.span ℂ (Set.range (l4ColA r₁ r₂ m))

/-- Column space `col(B) ⊆ ℂ⁹` for Layer 4. -/
@[expose] noncomputable def l4SubB (m : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 9)) :=
  Submodule.span ℂ (Set.range (l4ColB m))

/-- Initial state `|ψ₀⟩ ∈ ℋ₀` of Layer 4 (`main.tex:644-656`). -/
@[expose] noncomputable def l4Init (r₁ r₂ m : ℕ) : EuclideanSpace ℂ (Fin 9) :=
  l4Tensor (l4Init1D r₁ m) (l4Init1D r₂ m)

theorem l4Init_eq_tensor (r₁ r₂ m : ℕ) :
    l4Init r₁ r₂ m = l4Tensor (l4Init1D r₁ m) (l4Init1D r₂ m) := rfl

/-- Target state `|t⟩ = |e₉⟩` (`0`-indexed coordinate `8`) of Layer 4 (`main.tex:658`). -/
@[expose] noncomputable def l4Target : EuclideanSpace ℂ (Fin 9) :=
  EuclideanSpace.single (8 : Fin 9) (1 : ℂ)

theorem norm_l4Target : ‖l4Target‖ = 1 := by
  rw [l4Target, EuclideanSpace.single, PiLp.norm_single, norm_one]

theorem l4Target_apply (i : Fin 9) : l4Target i = if i = 8 then 1 else 0 := by
  simp [l4Target, EuclideanSpace.single]

theorem inner_l4Target_left (x : EuclideanSpace ℂ (Fin 9)) : ⟪l4Target, x⟫_ℂ = x 8 := by
  rw [l4Target, EuclideanSpace.inner_single_left]; simp

/-- One Layer-4 quantum-walk step `W = (2 B B† - I)(2 A A† - I)` (`main.tex:614`, Eq. (20)),
expressed via `phaseShift S π = -(2 P_S - I)`. -/
@[expose] noncomputable def l4Walk (r₁ r₂ m : ℕ) :
    EuclideanSpace ℂ (Fin 9) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 9) :=
  (phaseShift (l4SubA r₁ r₂ m) Real.pi).trans (phaseShift (l4SubB m) Real.pi)

/-- Layer-4 checking reflection `C₄ = 2 |t⟩⟨t| - I` (`main.tex:671`). -/
@[expose] noncomputable def l4Check :
    EuclideanSpace ℂ (Fin 9) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 9) :=
  (negEquiv _).trans (phaseShift (ℂ ∙ l4Target) Real.pi)

theorem l4Check_apply (x : EuclideanSpace ℂ (Fin 9)) :
    l4Check x = phaseShift (ℂ ∙ l4Target) Real.pi (-x) := by
  simp only [l4Check, LinearIsometryEquiv.trans_apply, negEquiv_apply]

/-- Nearest-integer inner walk step count `t₁ = ⌊(π / 2) √(m / 2)⌉` (`main.tex:661`). -/
@[expose] noncomputable def l4T1 (m : ℕ) : ℕ :=
  Int.toNat (round ((Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)))

/-- Nearest-integer outer iteration count `t₂ = ⌊(π / 4) √(r₁ r₂) / m⌉` (`main.tex:661`). -/
@[expose] noncomputable def l4T2 (r₁ r₂ m : ℕ) : ℕ :=
  Int.toNat (round ((Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)))

/-! ### 2. Tensor Inner Products and 1D Factor SVD -/

private theorem l4Tensor_add_left (x₁ x₂ y : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor (x₁ + x₂) y = l4Tensor x₁ y + l4Tensor x₂ y := by ext i; simp [l4Tensor, add_mul]

private theorem l4Tensor_add_right (x y₁ y₂ : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor x (y₁ + y₂) = l4Tensor x y₁ + l4Tensor x y₂ := by ext i; simp [l4Tensor, mul_add]

private theorem l4Tensor_sub_left (x₁ x₂ y : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor (x₁ - x₂) y = l4Tensor x₁ y - l4Tensor x₂ y := by ext i; simp [l4Tensor, sub_mul]

private theorem l4Tensor_sub_right (x y₁ y₂ : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor x (y₁ - y₂) = l4Tensor x y₁ - l4Tensor x y₂ := by ext i; simp [l4Tensor, mul_sub]

private theorem l4Tensor_smul_left (c : ℂ) (x y : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor (c • x) y = c • l4Tensor x y := by ext i; simp [l4Tensor, mul_assoc]

private theorem l4Tensor_smul_right (c : ℂ) (x y : EuclideanSpace ℂ (Fin 3)) :
    l4Tensor x (c • y) = c • l4Tensor x y := by ext i; simp [l4Tensor]; ring

private theorem inner_l4Tensor (x₁ x₂ y₁ y₂ : EuclideanSpace ℂ (Fin 3)) :
    ⟪l4Tensor x₁ y₁, l4Tensor x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Equiv.sum_comp l4Row]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [l4Tensor, RCLike.inner_apply, map_mul]
  ring

private theorem norm_l4Tensor (x y : EuclideanSpace ℂ (Fin 3)) :
    ‖l4Tensor x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖l4Tensor x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    have hC : ⟪l4Tensor x y, l4Tensor x y⟫_ℂ = ⟪x, x⟫_ℂ * ⟪y, y⟫_ℂ := inner_l4Tensor x x y y
    simp only [inner_self_eq_norm_sq_to_K] at hC
    have hR : ‖l4Tensor x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by exact_mod_cast hC
    linarith only [hR, show (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 by ring]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private noncomputable def l4U1 (r m : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) • l4ColA1D r m 0 -
    (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ) • l4ColA1D r m 1

private noncomputable def l4V1 (r m : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) • l4ColB1D m 0 -
    (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) • l4ColB1D m 1

private noncomputable def l4Mu (r m : ℕ) : ℝ :=
  (r : ℝ) / (((r : ℝ) - m) * ((m : ℝ) + 1))

private theorem l4ColA1D_orthonormal {r m : ℕ} (hr : m + 2 ≤ r) :
    (∀ j : Fin 2, ‖l4ColA1D r m j‖ = 1) ∧ ⟪l4ColA1D r m 0, l4ColA1D r m 1⟫_ℂ = 0 := by
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  constructor
  · intro j
    have hsq : ‖l4ColA1D r m j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases j
      · simp only [l4ColA1D, Fin.val_zero, Fin.val_one, Fin.val_two, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          add_zero]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hrm.ne']; ring
      · simp [l4ColA1D]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [l4ColA1D]

private theorem l4ColB1D_orthonormal (m : ℕ) :
    (∀ j : Fin 2, ‖l4ColB1D m j‖ = 1) ∧ ⟪l4ColB1D m 0, l4ColB1D m 1⟫_ℂ = 0 := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · intro j
    have hsq : ‖l4ColB1D m j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases j
      · simp [l4ColB1D]
      · simp only [l4ColB1D, Fin.val_zero, Fin.val_one, Fin.val_two, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_add]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hm1.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [l4ColB1D]

private theorem l4Init1D_eq_A {r m : ℕ} (hr : m + 2 ≤ r) :
    l4Init1D r m = (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ) • l4ColA1D r m 0 +
      (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) • l4ColA1D r m 1 := by
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  ext i
  fin_cases i <;>
    simp only [l4Init1D, l4ColA1D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, mul_zero, add_zero, zero_add, mul_one]
  · rw [← Complex.ofReal_mul]; exact Complex.ofReal_inj.mpr (by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hr0.ne', hrm.ne'])
  · rw [← Complex.ofReal_mul]; exact Complex.ofReal_inj.mpr (by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hr0.ne', hrm.ne'])

private theorem l4Init1D_eq_B {r m : ℕ} (hr : m + 2 ≤ r) :
    l4Init1D r m = (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) • l4ColB1D m 0 +
      (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) • l4ColB1D m 1 := by
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  ext i
  fin_cases i <;>
    simp only [l4Init1D, l4ColB1D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, mul_zero, add_zero, zero_add, mul_one]
  · rw [← Complex.ofReal_mul]; exact Complex.ofReal_inj.mpr (by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hr0.ne', hm1.ne'])
  · rw [← Complex.ofReal_mul]; exact Complex.ofReal_inj.mpr (by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hr0.ne', hm1.ne'])

private theorem l4_1D_svd {r m : ℕ} (hm : 1 ≤ m) (hr : m + 2 ≤ r) :
    ‖l4Init1D r m‖ = 1 ∧ ‖l4U1 r m‖ = 1 ∧ ‖l4V1 r m‖ = 1 ∧
    ⟪l4Init1D r m, l4U1 r m⟫_ℂ = 0 ∧ ⟪l4Init1D r m, l4V1 r m⟫_ℂ = 0 ∧
    ⟪l4U1 r m, l4V1 r m⟫_ℂ = (Real.sqrt (1 - l4Mu r m) : ℂ) ∧
    l4ColA1D r m 1 = (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) • l4Init1D r m -
      (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ) • l4U1 r m := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hmR, hrR]
  have hrm : (0 : ℝ) < (r : ℝ) - m := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hA := l4ColA1D_orthonormal hr
  have hB := l4ColB1D_orthonormal m
  have hA10 : ⟪l4ColA1D r m 1, l4ColA1D r m 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hA.2, map_zero]
  have hB10 : ⟪l4ColB1D m 1, l4ColB1D m 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hB.2, map_zero]
  have hlin_norm : ∀ (e₀ e₁ : EuclideanSpace ℂ (Fin 3)) (c₀ c₁ : ℝ),
      ‖e₀‖ = 1 → ‖e₁‖ = 1 → ⟪e₀, e₁⟫_ℂ = 0 → c₀ ^ 2 + c₁ ^ 2 = 1 →
      ‖(c₀ : ℂ) • e₀ + (c₁ : ℂ) • e₁‖ = 1 := fun e₀ e₁ c₀ c₁ h0 h1 h01 hcsq ↦ by
    have horth : ⟪(c₀ : ℂ) • e₀, (c₁ : ℂ) • e₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h01]; simp
    have hsq : ‖(c₀ : ℂ) • e₀ + (c₁ : ℂ) • e₁‖ ^ 2 = 1 := by
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_smul,
        h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
        mul_one]
      nlinarith only [sq_abs c₀, sq_abs c₁, hcsq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  have hnorm_init : ‖l4Init1D r m‖ = 1 := by
    rw [l4Init1D_eq_A hr]
    refine hlin_norm _ _ _ _ (hA.1 0) (hA.1 1) hA.2 ?_
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hr0.ne']; ring
  have hnorm_U1 : ‖l4U1 r m‖ = 1 := by
    rw [l4U1, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    refine hlin_norm _ _ _ _ (hA.1 0) (hA.1 1) hA.2 ?_
    rw [neg_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hr0.ne']; ring
  have hnorm_V1 : ‖l4V1 r m‖ = 1 := by
    rw [l4V1, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    refine hlin_norm _ _ _ _ (hB.1 0) (hB.1 1) hB.2 ?_
    rw [neg_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hr0.ne']; ring
  have horth_U : ⟪l4Init1D r m, l4U1 r m⟫_ℂ = 0 := by
    rw [l4Init1D_eq_A hr, l4U1, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, hA.2, hA10, inner_self_eq_norm_sq_to_K,
      hA.1 0, hA.1 1, Complex.conj_ofReal]
    ring
  have horth_V : ⟪l4Init1D r m, l4V1 r m⟫_ℂ = 0 := by
    rw [l4Init1D_eq_B hr, l4V1, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, hB.2, hB10, inner_self_eq_norm_sq_to_K,
      hB.1 0, hB.1 1, Complex.conj_ofReal]
    ring
  have hUV : ⟪l4U1 r m, l4V1 r m⟫_ℂ = (Real.sqrt (1 - l4Mu r m) : ℂ) := by
    have hmu_id : 1 - l4Mu r m = (m : ℝ) * ((r : ℝ) - m - 1) / (((r : ℝ) - m) * ((m : ℝ) + 1)) := by
      simp only [l4Mu]; field_simp [hrm.ne', hm1.ne']; ring
    rw [hmu_id, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [l4U1, l4V1, l4ColA1D, l4ColB1D, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, sub_zero, zero_sub,
      mul_one, map_neg, map_mul, Complex.conj_ofReal]
    have hreal : ∀ a b c : ℝ,
        ((a : ℂ) * (b : ℂ) * (c : ℂ)) = ((a * b * c : ℝ) : ℂ) := fun _ _ _ ↦ by push_cast; ring
    have hsum :
        (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) *
          (Real.sqrt ((m : ℝ) / (r : ℝ)) * Real.sqrt (((r : ℝ) - m - 1) / ((r : ℝ) - m)))) +
        (-(Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) * Real.sqrt (1 / ((m : ℝ) + 1))) *
          (Real.sqrt ((m : ℝ) / (r : ℝ)) * Real.sqrt (1 / ((r : ℝ) - m)))) +
        (-(Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) + 1))) *
          -Real.sqrt (((r : ℝ) - m) / (r : ℝ))) =
        Real.sqrt ((m : ℝ) * ((r : ℝ) - m - 1) / (((r : ℝ) - m) * ((m : ℝ) + 1))) := by
      set B := Real.sqrt ((m : ℝ) * ((r : ℝ) - m - 1) /
        ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1))))
      have hfac : ∀ {x y z a : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ a →
          x * (y * z) = a ^ 2 * ((m : ℝ) * ((r : ℝ) - m - 1) /
            ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1)))) →
          Real.sqrt x * (Real.sqrt y * Real.sqrt z) = a * B := fun {x y z a} hx hy ha heq ↦ by
        rw [← Real.sqrt_mul hy, ← Real.sqrt_mul hx, heq, Real.sqrt_mul (sq_nonneg a),
          Real.sqrt_sq ha]
      have ht0 := hfac (by positivity) (by positivity) hm1.le
        (show ((m : ℝ) + 1) / (r : ℝ) * ((m : ℝ) / (r : ℝ) * (((r : ℝ) - m - 1) / ((r : ℝ) - m))) =
          ((m : ℝ) + 1) ^ 2 * ((m : ℝ) * ((r : ℝ) - m - 1) /
            ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1)))) by
          field_simp [hr0.ne', hrm.ne', hm1.ne'])
      have ht1 : Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) * Real.sqrt (1 / ((m : ℝ) + 1)) *
          (Real.sqrt ((m : ℝ) / (r : ℝ)) * Real.sqrt (1 / ((r : ℝ) - m))) = 1 * B := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul (by positivity), one_mul]
        congr 1; field_simp [hr0.ne', hrm.ne', hm1.ne']
      have ht2 : Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) + 1)) *
          Real.sqrt (((r : ℝ) - m) / (r : ℝ)) = ((r : ℝ) - m) * B := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        have heq : (((r : ℝ) - m - 1) / (r : ℝ) * ((m : ℝ) / ((m : ℝ) + 1))) *
            (((r : ℝ) - m) / (r : ℝ)) = ((r : ℝ) - m) ^ 2 *
            ((m : ℝ) * ((r : ℝ) - m - 1) / ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1)))) := by
          field_simp [hr0.ne', hrm.ne', hm1.ne']
        rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrm.le]
      have hrB : (r : ℝ) * B =
          Real.sqrt ((m : ℝ) * ((r : ℝ) - m - 1) / (((r : ℝ) - m) * ((m : ℝ) + 1))) := by
        have heq : (r : ℝ) ^ 2 * ((m : ℝ) * ((r : ℝ) - m - 1) /
            ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1)))) =
            (m : ℝ) * ((r : ℝ) - m - 1) / (((r : ℝ) - m) * ((m : ℝ) + 1)) := by
          field_simp [hr0.ne', hrm.ne', hm1.ne']
        calc (r : ℝ) * B = Real.sqrt ((r : ℝ) ^ 2) * B := by rw [Real.sqrt_sq hr0.le]
          _ = Real.sqrt ((r : ℝ) ^ 2 * ((m : ℝ) * ((r : ℝ) - m - 1) /
                ((r : ℝ) ^ 2 * (((r : ℝ) - m) * ((m : ℝ) + 1))))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = _ := by rw [heq]
      rw [neg_mul, neg_mul_neg, ht0, ht1, ht2]
      linear_combination hrB
    have hsumC : ((_ : ℝ) : ℂ) = _ := congrArg (fun x : ℝ ↦ (x : ℂ)) hsum
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, hreal] using hsumC
  have he2 : l4ColA1D r m 1 = (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) • l4Init1D r m -
      (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ) • l4U1 r m := by
    rw [l4Init1D_eq_A hr, l4U1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    set c := (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ)
    set s := (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ)
    have hsq1 : s * s + c * c = 1 := by
      have hR : Real.sqrt ((m : ℝ) / (r : ℝ)) * Real.sqrt ((m : ℝ) / (r : ℝ)) +
          Real.sqrt (((r : ℝ) - m) / (r : ℝ)) * Real.sqrt (((r : ℝ) - m) / (r : ℝ)) = 1 := by
        rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
        field_simp [hr0.ne']; ring
      dsimp only [s, c]; exact_mod_cast hR
    have hrearr : (s * c) • l4ColA1D r m 0 + (s * s) • l4ColA1D r m 1 -
        ((c * s) • l4ColA1D r m 0 - (c * c) • l4ColA1D r m 1) =
        (s * s + c * c) • l4ColA1D r m 1 := by
      rw [show s * c = c * s by ring, add_smul]; abel
    rw [hrearr, hsq1, one_smul]
  exact ⟨hnorm_init, hnorm_U1, hnorm_V1, horth_U, horth_V, hUV, he2⟩

/-! ### 3. 9D Spectral Decomposition of `l4Walk` -/

private theorem l4SubA_orthonormal_basis {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁)
    (hr₂ : m + 2 ≤ r₂) :
    let e : Fin 4 → EuclideanSpace ℂ (Fin 9) := fun k ↦ match k.1 with
      | 0 => l4Init r₁ r₂ m
      | 1 => l4Tensor (l4U1 r₁ m) (l4Init1D r₂ m)
      | 2 => l4Tensor (l4Init1D r₁ m) (l4U1 r₂ m)
      | _ => l4Tensor (l4U1 r₁ m) (l4U1 r₂ m)
    (∀ k, e k ∈ l4SubA r₁ r₂ m) ∧
    (∀ k, ‖e k‖ = 1) ∧
    (∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0) ∧
    (∀ x, (l4SubA r₁ r₂ m).starProjection x = ∑ k : Fin 4, ⟪e k, x⟫_ℂ • e k) := by
  intro e
  have h1 := l4_1D_svd hm hr₁
  have h2 := l4_1D_svd hm hr₂
  have hu10 : ⟪l4U1 r₁ m, l4Init1D r₁ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h1.2.2.2.1, map_zero]
  have hu20 : ⟪l4U1 r₂ m, l4Init1D r₂ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h2.2.2.2.1, map_zero]
  have hA_mem : ∀ i j : Fin 2, l4Tensor (l4ColA1D r₁ m i) (l4ColA1D r₂ m j) ∈ l4SubA r₁ r₂ m := by
    intro i j; fin_cases i <;> fin_cases j
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
  have hlin_mem : ∀ c₁ d₁ c₂ d₂ : ℂ,
      l4Tensor (c₁ • l4ColA1D r₁ m 0 + d₁ • l4ColA1D r₁ m 1)
        (c₂ • l4ColA1D r₂ m 0 + d₂ • l4ColA1D r₂ m 1) ∈ l4SubA r₁ r₂ m := by
    intro c₁ d₁ c₂ d₂
    rw [l4Tensor_add_left, l4Tensor_add_right, l4Tensor_add_right]
    simp only [l4Tensor_smul_left, l4Tensor_smul_right]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hA_mem 0 0)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hA_mem 0 1))))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hA_mem 1 0)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hA_mem 1 1))))
  have hsub3 : ∀ (u v : EuclideanSpace ℂ (Fin 3)) (c : ℂ), u - c • v = u + (-c) • v :=
    fun _ _ _ ↦ by rw [sub_eq_add_neg, neg_smul]
  have hmem : ∀ k, e k ∈ l4SubA r₁ r₂ m := by
    intro k; fin_cases k
    · change l4Tensor (l4Init1D r₁ m) (l4Init1D r₂ m) ∈ _
      rw [l4Init1D_eq_A hr₁, l4Init1D_eq_A hr₂]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4U1 r₁ m) (l4Init1D r₂ m) ∈ _
      rw [l4U1, hsub3, l4Init1D_eq_A hr₂]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4Init1D r₁ m) (l4U1 r₂ m) ∈ _
      rw [l4Init1D_eq_A hr₁, l4U1, hsub3]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4U1 r₁ m) (l4U1 r₂ m) ∈ _
      rw [l4U1, hsub3, l4U1, hsub3]; exact hlin_mem _ _ _ _
  have hnorm : ∀ k, ‖e k‖ = 1 := by
    intro k; fin_cases k <;>
      simp [e, l4Init, norm_l4Tensor, h1.1, h1.2.1, h2.1, h2.2.1]
  have horth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0 := by
    intro j k hjk; fin_cases j <;> fin_cases k <;>
      simp [e, l4Init, inner_l4Tensor, h1.2.2.2.1, h2.2.2.2.1, hu10, hu20] at hjk ⊢
  have hspan_eq : Submodule.span ℂ (Set.range e) = l4SubA r₁ r₂ m := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k
    · rw [l4SubA, Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have hinvA0 : ∀ {r : ℕ}, m + 2 ≤ r →
          l4ColA1D r m 0 = (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ) • l4Init1D r m +
            (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ) • l4U1 r m := fun {r} hr ↦ by
        have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
        have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
        have hrm : (0 : ℝ) ≤ (r : ℝ) - m := by linarith only [hrR]
        rw [l4Init1D_eq_A hr, l4U1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        set c := (Real.sqrt (((r : ℝ) - m) / (r : ℝ)) : ℂ)
        set s := (Real.sqrt ((m : ℝ) / (r : ℝ)) : ℂ)
        have hsq : c * c + s * s = 1 := by
          have hR : Real.sqrt (((r : ℝ) - m) / (r : ℝ)) * Real.sqrt (((r : ℝ) - m) / (r : ℝ)) +
              Real.sqrt ((m : ℝ) / (r : ℝ)) * Real.sqrt ((m : ℝ) / (r : ℝ)) = 1 := by
            rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
            field_simp [hr0.ne']; ring
          dsimp only [c, s]; exact_mod_cast hR
        have hrearr : (c * c) • l4ColA1D r m 0 + (c * s) • l4ColA1D r m 1 +
            ((s * s) • l4ColA1D r m 0 - (s * c) • l4ColA1D r m 1) =
            (c * c + s * s) • l4ColA1D r m 0 := by
          rw [show s * c = c * s by ring, add_smul]; abel
        rw [hrearr, hsq, one_smul]
      have h1_a0 := hinvA0 hr₁; have h2_a0 := hinvA0 hr₂
      have hspan_lin : ∀ c₁ d₁ c₂ d₂ : ℂ,
          l4Tensor (c₁ • l4Init1D r₁ m + d₁ • l4U1 r₁ m)
            (c₂ • l4Init1D r₂ m + d₂ • l4U1 r₂ m) ∈ Submodule.span ℂ (Set.range e) := by
        intro c₁ d₁ c₂ d₂
        rw [l4Tensor_add_left, l4Tensor_add_right, l4Tensor_add_right]
        simp only [l4Tensor_smul_left, l4Tensor_smul_right]
        refine Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))))
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))))
      have h1_a1 : l4ColA1D r₁ m 1 = (Real.sqrt ((m : ℝ) / (r₁ : ℝ)) : ℂ) • l4Init1D r₁ m +
          (-(Real.sqrt (((r₁ : ℝ) - m) / (r₁ : ℝ)) : ℂ)) • l4U1 r₁ m := by
        rw [h1.2.2.2.2.2.2, hsub3]
      have h2_a1 : l4ColA1D r₂ m 1 = (Real.sqrt ((m : ℝ) / (r₂ : ℝ)) : ℂ) • l4Init1D r₂ m +
          (-(Real.sqrt (((r₂ : ℝ) - m) / (r₂ : ℝ)) : ℂ)) • l4U1 r₂ m := by
        rw [h2.2.2.2.2.2.2, hsub3]
      fin_cases k
      · change l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 0) ∈ _
        rw [h1_a0, h2_a0]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 0) ∈ _
        rw [h1_a1, h2_a0]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColA1D r₁ m 0) (l4ColA1D r₂ m 1) ∈ _
        rw [h1_a0, h2_a1]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 1) ∈ _
        rw [h1_a1, h2_a1]; exact hspan_lin _ _ _ _
  refine ⟨hmem, hnorm, horth, fun x ↦ ?_⟩
  set p := ∑ k : Fin 4, ⟪e k, x⟫_ℂ • e k
  have hp_mem : p ∈ l4SubA r₁ r₂ m := Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmem k)
  have hrem_orth : x - p ∈ (l4SubA r₁ r₂ m)ᗮ := by
    rw [← hspan_eq, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm j]; simp
    · intro k _ hkj; rw [inner_smul_right, horth j k hkj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hker : (l4SubA r₁ r₂ m).starProjection (x - p) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection (l4SubA r₁ r₂ m)).symm ▸ hrem_orth)
  conv_lhs => rw [show x = p + (x - p) by abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, hker, add_zero]

private theorem l4SubB_orthonormal_basis {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁)
    (hr₂ : m + 2 ≤ r₂) :
    let f : Fin 4 → EuclideanSpace ℂ (Fin 9) := fun k ↦ match k.1 with
      | 0 => l4Init r₁ r₂ m
      | 1 => l4Tensor (l4V1 r₁ m) (l4Init1D r₂ m)
      | 2 => l4Tensor (l4Init1D r₁ m) (l4V1 r₂ m)
      | _ => l4Tensor (l4V1 r₁ m) (l4V1 r₂ m)
    (∀ k, f k ∈ l4SubB m) ∧
    (∀ k, ‖f k‖ = 1) ∧
    (∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0) ∧
    (∀ x, (l4SubB m).starProjection x = ∑ k : Fin 4, ⟪f k, x⟫_ℂ • f k) := by
  intro f
  have h1 := l4_1D_svd hm hr₁
  have h2 := l4_1D_svd hm hr₂
  have hv10 : ⟪l4V1 r₁ m, l4Init1D r₁ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h1.2.2.2.2.1, map_zero]
  have hv20 : ⟪l4V1 r₂ m, l4Init1D r₂ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h2.2.2.2.2.1, map_zero]
  have hB_mem : ∀ i j : Fin 2, l4Tensor (l4ColB1D m i) (l4ColB1D m j) ∈ l4SubB m := by
    intro i j; fin_cases i <;> fin_cases j
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
  have hlin_mem : ∀ c₁ d₁ c₂ d₂ : ℂ,
      l4Tensor (c₁ • l4ColB1D m 0 + d₁ • l4ColB1D m 1)
        (c₂ • l4ColB1D m 0 + d₂ • l4ColB1D m 1) ∈ l4SubB m := by
    intro c₁ d₁ c₂ d₂
    rw [l4Tensor_add_left, l4Tensor_add_right, l4Tensor_add_right]
    simp only [l4Tensor_smul_left, l4Tensor_smul_right]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hB_mem 0 0)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hB_mem 0 1))))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hB_mem 1 0)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hB_mem 1 1))))
  have hsub3 : ∀ (u v : EuclideanSpace ℂ (Fin 3)) (c : ℂ), u - c • v = u + (-c) • v :=
    fun _ _ _ ↦ by rw [sub_eq_add_neg, neg_smul]
  have hmem : ∀ k, f k ∈ l4SubB m := by
    intro k; fin_cases k
    · change l4Tensor (l4Init1D r₁ m) (l4Init1D r₂ m) ∈ _
      rw [l4Init1D_eq_B hr₁, l4Init1D_eq_B hr₂]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4V1 r₁ m) (l4Init1D r₂ m) ∈ _
      rw [l4V1, hsub3, l4Init1D_eq_B hr₂]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4Init1D r₁ m) (l4V1 r₂ m) ∈ _
      rw [l4Init1D_eq_B hr₁, l4V1, hsub3]; exact hlin_mem _ _ _ _
    · change l4Tensor (l4V1 r₁ m) (l4V1 r₂ m) ∈ _
      rw [l4V1, hsub3, l4V1, hsub3]; exact hlin_mem _ _ _ _
  have hnorm : ∀ k, ‖f k‖ = 1 := by
    intro k; fin_cases k <;>
      simp [f, l4Init, norm_l4Tensor, h1.1, h1.2.2.1, h2.1, h2.2.2.1]
  have horth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0 := by
    intro j k hjk; fin_cases j <;> fin_cases k <;>
      simp [f, l4Init, inner_l4Tensor, h1.2.2.2.2.1, h2.2.2.2.2.1, hv10, hv20] at hjk ⊢
  have hspan_eq : Submodule.span ℂ (Set.range f) = l4SubB m := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k
    · rw [l4SubB, Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have hinvB : ∀ {r : ℕ}, m + 2 ≤ r →
          l4ColB1D m 0 = (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) • l4Init1D r m +
            (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) • l4V1 r m ∧
          l4ColB1D m 1 = (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) • l4Init1D r m -
            (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) • l4V1 r m := by
        intro r hr
        have hrR : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hr
        have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
        have hrm1 : (0 : ℝ) < (r : ℝ) - m - 1 := by linarith only [hrR]
        have hsq : (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) *
            (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ) +
            (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) *
            (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ) = 1 := by
          have hR : Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) *
              Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) +
              Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) * Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) = 1 := by
            rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
            field_simp [hr0.ne']; ring
          exact_mod_cast hR
        constructor
        · rw [l4Init1D_eq_B hr, l4V1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
            smul_smul]
          set c := (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ)
          set s := (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ)
          have hrearr : (c * c) • l4ColB1D m 0 + (c * s) • l4ColB1D m 1 +
              ((s * s) • l4ColB1D m 0 - (s * c) • l4ColB1D m 1) =
              (c * c + s * s) • l4ColB1D m 0 := by
            rw [show s * c = c * s by ring, add_smul]; abel
          rw [hrearr, hsq, one_smul]
        · rw [l4Init1D_eq_B hr, l4V1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
            smul_smul]
          set c := (Real.sqrt (((r : ℝ) - m - 1) / (r : ℝ)) : ℂ)
          set s := (Real.sqrt (((m : ℝ) + 1) / (r : ℝ)) : ℂ)
          have hrearr : (s * c) • l4ColB1D m 0 + (s * s) • l4ColB1D m 1 -
              ((c * s) • l4ColB1D m 0 - (c * c) • l4ColB1D m 1) =
              (c * c + s * s) • l4ColB1D m 1 := by
            rw [show s * c = c * s by ring, add_smul]; abel
          rw [hrearr, hsq, one_smul]
      have h1B := hinvB hr₁; have h2B := hinvB hr₂
      have hspan_lin : ∀ c₁ d₁ c₂ d₂ : ℂ,
          l4Tensor (c₁ • l4Init1D r₁ m + d₁ • l4V1 r₁ m)
            (c₂ • l4Init1D r₂ m + d₂ • l4V1 r₂ m) ∈ Submodule.span ℂ (Set.range f) := by
        intro c₁ d₁ c₂ d₂
        rw [l4Tensor_add_left, l4Tensor_add_right, l4Tensor_add_right]
        simp only [l4Tensor_smul_left, l4Tensor_smul_right]
        refine Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))))
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))))
      have h1B_1 : l4ColB1D m 1 = (Real.sqrt (((m : ℝ) + 1) / (r₁ : ℝ)) : ℂ) • l4Init1D r₁ m +
          (-(Real.sqrt (((r₁ : ℝ) - m - 1) / (r₁ : ℝ)) : ℂ)) • l4V1 r₁ m := by
        rw [h1B.2, hsub3]
      have h2B_1 : l4ColB1D m 1 = (Real.sqrt (((m : ℝ) + 1) / (r₂ : ℝ)) : ℂ) • l4Init1D r₂ m +
          (-(Real.sqrt (((r₂ : ℝ) - m - 1) / (r₂ : ℝ)) : ℂ)) • l4V1 r₂ m := by
        rw [h2B.2, hsub3]
      fin_cases k
      · change l4Tensor (l4ColB1D m 0) (l4ColB1D m 0) ∈ _
        rw [congrArg₂ l4Tensor h1B.1 h2B.1]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColB1D m 1) (l4ColB1D m 0) ∈ _
        rw [congrArg₂ l4Tensor h1B_1 h2B.1]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColB1D m 0) (l4ColB1D m 1) ∈ _
        rw [congrArg₂ l4Tensor h1B.1 h2B_1]; exact hspan_lin _ _ _ _
      · change l4Tensor (l4ColB1D m 1) (l4ColB1D m 1) ∈ _
        rw [congrArg₂ l4Tensor h1B_1 h2B_1]; exact hspan_lin _ _ _ _
  refine ⟨hmem, hnorm, horth, fun x ↦ ?_⟩
  set p := ∑ k : Fin 4, ⟪f k, x⟫_ℂ • f k
  have hp_mem : p ∈ l4SubB m := Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmem k)
  have hrem_orth : x - p ∈ (l4SubB m)ᗮ := by
    rw [← hspan_eq, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm j]; simp
    · intro k _ hkj; rw [inner_smul_right, horth j k hkj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hker : (l4SubB m).starProjection (x - p) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection (l4SubB m)).symm ▸ hrem_orth)
  conv_lhs => rw [show x = p + (x - p) by abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, hker, add_zero]

/-! ### 4. Elementary Angle & Rounding Bounds -/

private theorem arcsin_upper_cube {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.arcsin s ≤ s + s ^ 3 := by
  have hle_pi2 : s + s ^ 3 ≤ Real.pi / 2 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs1]
    have hcube : s ^ 3 ≤ 1 / 8 := by nlinarith only [hs0, hs1, hsq]
    linarith only [hs1, hcube, hpi]
  by_cases h0 : s = 0
  · subst h0; simp
  · have hcube_nn : 0 ≤ s ^ 3 := by positivity
    have hle_sin : s ≤ Real.sin (s + s ^ 3) := by
      have hgt := (Real.sin_gt_sub_cube (by positivity : 0 < s + s ^ 3)).le
      have hcube : (s + s ^ 3) ^ 3 / 6 ≤ s ^ 3 := by
        have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs1]
        have h4 : s ^ 4 ≤ s ^ 2 / 4 := by nlinarith only [hsq, sq_nonneg s]
        have h6 : s ^ 6 ≤ s ^ 2 / 16 := by nlinarith only [hsq, h4, sq_nonneg (s ^ 2)]
        have h1 : (1 + s ^ 2) ^ 3 ≤ 6 := by nlinarith only [hsq, h4, h6]
        rw [show (s + s ^ 3) ^ 3 = s ^ 3 * (1 + s ^ 2) ^ 3 by ring]
        nlinarith only [h1, hcube_nn]
      linarith only [hgt, hcube]
    calc Real.arcsin s ≤ Real.arcsin (Real.sin (s + s ^ 3)) := Real.arcsin_le_arcsin hle_sin
      _ = s + s ^ 3 := Real.arcsin_sin (by linarith only [hs0, hcube_nn, Real.pi_pos]) hle_pi2

private theorem arcsin_lower_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ Real.arcsin s := by
  have hle := Real.sin_le (Real.arcsin_nonneg.mpr hs0)
  rwa [Real.sin_arcsin (by linarith only [hs0]) hs1] at hle

private theorem cos_le_neg_two_fifths {x : ℝ} (hx1 : (2 : ℝ) ≤ x) (hx2 : x ≤ 2.5) :
    Real.cos x ≤ -2 / 5 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  set y : ℝ := x - Real.pi / 2
  have hy_lo : (0.42 : ℝ) ≤ y := by dsimp only [y]; linarith only [hx1, hpi_hi]
  have hy_hi : y ≤ 0.93 := by dsimp only [y]; linarith only [hx2, hpi_lo]
  have hcos_eq : Real.cos x = -Real.sin y := by
    rw [show x = y + Real.pi / 2 by simp only [y]; ring, Real.cos_add_pi_div_two]
  have hsin_ge : (2 : ℝ) / 5 ≤ Real.sin y := by
    have hgt := (Real.sin_gt_sub_cube (by norm_num : 0 < (0.42 : ℝ))).le
    have h042 : (2 : ℝ) / 5 ≤ Real.sin (0.42 : ℝ) := by
      have h3 : (0.42 : ℝ) ^ 3 / 6 ≤ 0.013 := by norm_num
      linarith only [hgt, h3]
    exact le_trans h042 (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos]) (by linarith only [hy_hi, hpi_lo]) hy_lo)
  linarith only [hcos_eq, hsin_ge]

private theorem int_toNat_round_abs_sub {x : ℝ} (hx : 0 ≤ x) :
    |((Int.toNat (round x) : ℕ) : ℝ) - x| ≤ 1 / 2 := by
  have hr_nn : (0 : ℤ) ≤ round x := by
    rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith only [hx])
  have hcast : ((Int.toNat (round x) : ℕ) : ℝ) = (round x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr_nn
  rw [hcast, abs_sub_comm]
  exact abs_sub_round x

theorem l4T1_le (m : ℕ) : (l4T1 m : ℝ) ≤ (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2) + 1 := by
  have h := (abs_le.mp (int_toNat_round_abs_sub
    (by positivity : 0 ≤ (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)))).2
  unfold l4T1; linarith only [h]

theorem l4T2_le (r₁ r₂ m : ℕ) :
    (l4T2 r₁ r₂ m : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ) + 1 := by
  have h := (abs_le.mp (int_toNat_round_abs_sub
    (by positivity : 0 ≤ (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)))).2
  unfold l4T2; linarith only [h]

private theorem l4_param_pos {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) :
    (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) + 2 ≤ (r₁ : ℝ) ∧ (m : ℝ) + 2 ≤ (r₂ : ℝ) ∧
      (0 : ℝ) < (m : ℝ) ∧ (0 : ℝ) < (r₁ : ℝ) ∧ (0 : ℝ) < (r₂ : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr1R : (m : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  have hr2R : (m : ℝ) + 2 ≤ (r₂ : ℝ) := by exact_mod_cast hr₂
  exact ⟨hmR, hr1R, hr2R, by linarith only [hmR], by linarith only [hmR, hr1R],
    by linarith only [hmR, hr2R]⟩

/-! ### 5. Quantitative Angle, Weight & Rounding Bounds for Lemma 4 -/

private theorem l4_alpha_bounds {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (hbig : (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ) < 1 / 10500) :
    let base : ℝ := (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)
    let μ₁ := l4Mu r₁ m; let μ₂ := l4Mu r₂ m
    let σ : Fin 3 → ℝ := fun k ↦ match k.1 with
      | 0 => Real.sqrt (1 - μ₁) | 1 => Real.sqrt (1 - μ₂)
      | _ => Real.sqrt (1 - μ₁) * Real.sqrt (1 - μ₂)
    let α : Fin 3 → ℝ := fun k ↦ (l4T1 m : ℝ) * (2 * Real.arccos (σ k))
    (∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k)) ∧ 1 + Real.cos (α 2) ≤ 5 * base := by
  intro base μ₁ μ₂ σ α
  obtain ⟨hmR, hr1R, hr2R, hm0, hr10, hr20⟩ := l4_param_pos hm hr₁ hr₂
  have hm_ge : (10500 : ℝ) < (m : ℝ) := by
    have h1 : 1 / (m : ℝ) < 1 / 10500 := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 10500), one_mul, one_mul] at h1
  have hr1_ge : 10500 * (m : ℝ) < (r₁ : ℝ) := by
    have h1 : (m : ℝ) / (r₁ : ℝ) < 1 / 10500 := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hr10 (by norm_num : (0 : ℝ) < 10500), one_mul, mul_comm] at h1
  have hr2_ge : 10500 * (m : ℝ) < (r₂ : ℝ) := by
    have h1 : (m : ℝ) / (r₂ : ℝ) < 1 / 10500 := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ) + 1 / (m : ℝ) := by positivity
      linarith only [hbig, this]
    rwa [div_lt_div_iff₀ hr20 (by norm_num : (0 : ℝ) < 10500), one_mul, mul_comm] at h1
  have hμ₁_pos : 0 < μ₁ := by
    simp only [μ₁, l4Mu]
    have : (0 : ℝ) < (r₁ : ℝ) - m := by linarith only [hr1R]
    positivity
  have hμ₂_pos : 0 < μ₂ := by
    simp only [μ₂, l4Mu]
    have : (0 : ℝ) < (r₂ : ℝ) - m := by linarith only [hr2R]
    positivity
  have hμ₁_lt : μ₁ < 1 := by
    simp only [μ₁, l4Mu]; rw [div_lt_one (by nlinarith only [hr1R, hmR])]
    nlinarith only [hr1R, hmR]
  have hμ₂_lt : μ₂ < 1 := by
    simp only [μ₂, l4Mu]; rw [div_lt_one (by nlinarith only [hr2R, hmR])]
    nlinarith only [hr2R, hmR]
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have hμ_approx : ∀ {r : ℕ}, 10500 * (m : ℝ) < (r : ℝ) →
      |l4Mu r m - 1 / (m : ℝ)| ≤ 2 * ((m : ℝ) / (r : ℝ) + 1 / (m : ℝ)) / (m : ℝ) := by
    intro r hr_big
    have hrm_pos : (0 : ℝ) < (r : ℝ) - m := by linarith only [hr_big, hm0]
    have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hr_big, hm0]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiff : l4Mu r m - 1 / (m : ℝ) =
        ((m : ℝ) ^ 2 + (m : ℝ) - (r : ℝ)) / ((m : ℝ) * ((r : ℝ) - m) * ((m : ℝ) + 1)) := by
      simp only [l4Mu]; field_simp [hm0.ne', hrm_pos.ne', hm1_pos.ne']; ring
    rw [hdiff, abs_div,
      abs_of_pos (show 0 < (m : ℝ) * ((r : ℝ) - m) * ((m : ℝ) + 1) by positivity)]
    have hnum : |(m : ℝ) ^ 2 + (m : ℝ) - (r : ℝ)| ≤ (m : ℝ) ^ 2 + (r : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith only [hm0, hr_big]
    have hden : (m : ℝ) ^ 2 * (r : ℝ) / 2 ≤ (m : ℝ) * ((r : ℝ) - m) * ((m : ℝ) + 1) := by
      nlinarith only [hm0, hr_big]
    have hstep1 : |(m : ℝ) ^ 2 + (m : ℝ) - (r : ℝ)| / ((m : ℝ) * ((r : ℝ) - m) * ((m : ℝ) + 1)) ≤
        ((m : ℝ) ^ 2 + (r : ℝ)) / ((m : ℝ) ^ 2 * (r : ℝ) / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : ((m : ℝ) ^ 2 + (r : ℝ)) / ((m : ℝ) ^ 2 * (r : ℝ) / 2) =
        2 * ((m : ℝ) / (r : ℝ) + 1 / (m : ℝ)) / (m : ℝ) := by
      field_simp [hm0.ne', hr0.ne']
    linarith only [hstep1, heq]
  have hμ₁_err : |μ₁ - 1 / (m : ℝ)| ≤ 2 * base / (m : ℝ) := by
    have h := hμ_approx hr1_ge
    have hle1 : (m : ℝ) / (r₁ : ℝ) + 1 / (m : ℝ) ≤ base := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₂ : ℝ) := by positivity
      dsimp only [base]; linarith only [this]
    have hle : 2 * ((m : ℝ) / (r₁ : ℝ) + 1 / (m : ℝ)) / (m : ℝ) ≤ 2 * base / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hle1]) hm0.le
    linarith only [h, hle]
  have hμ₂_err : |μ₂ - 1 / (m : ℝ)| ≤ 2 * base / (m : ℝ) := by
    have h := hμ_approx hr2_ge
    have hle1 : (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ) ≤ base := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ) := by positivity
      dsimp only [base]; linarith only [this]
    have hle : 2 * ((m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) / (m : ℝ) ≤ 2 * base / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hle1]) hm0.le
    linarith only [h, hle]
  have hbase_lt : base < 1 / 10500 := hbig
  have h2bm : 2 * base / (m : ℝ) ≤ 0.01 / (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hbase_lt]) hm0.le
  have hμ₁_lo : 0.99 / (m : ℝ) ≤ μ₁ := by
    have h1 := (abs_le.mp hμ₁_err).1
    linarith only [h1, h2bm, show 1 / (m : ℝ) - 0.01 / (m : ℝ) = 0.99 / (m : ℝ) by ring]
  have hμ₁_hi : μ₁ ≤ 1.01 / (m : ℝ) := by
    have h1 := (abs_le.mp hμ₁_err).2
    linarith only [h1, h2bm, show 1 / (m : ℝ) + 0.01 / (m : ℝ) = 1.01 / (m : ℝ) by ring]
  have hμ₂_lo : 0.99 / (m : ℝ) ≤ μ₂ := by
    have h1 := (abs_le.mp hμ₂_err).1
    linarith only [h1, h2bm, show 1 / (m : ℝ) - 0.01 / (m : ℝ) = 0.99 / (m : ℝ) by ring]
  have hμ₂_hi : μ₂ ≤ 1.01 / (m : ℝ) := by
    have h1 := (abs_le.mp hμ₂_err).2
    linarith only [h1, h2bm, show 1 / (m : ℝ) + 0.01 / (m : ℝ) = 1.01 / (m : ℝ) by ring]
  set s : Fin 3 → ℝ := fun k ↦ Real.sqrt (1 - σ k ^ 2)
  set φ : Fin 3 → ℝ := fun k ↦ 2 * Real.arccos (σ k)
  have hφ_eq : ∀ k : Fin 3, φ k = 2 * Real.arcsin (s k) := fun k ↦ by
    have hσ0 : 0 ≤ σ k := by fin_cases k <;> simp only [σ] <;> positivity
    have hsin_eq : Real.sin (Real.arccos (σ k)) = s k := by simp only [s, Real.sin_arccos]
    have hle_pi2 : Real.arccos (σ k) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hσ0
    have hge_neg : -(Real.pi / 2) ≤ Real.arccos (σ k) := by
      linarith only [Real.arccos_nonneg (σ k), Real.pi_pos]
    have hEq : Real.arcsin (s k) = Real.arccos (σ k) := by
      rw [← hsin_eq, Real.arcsin_sin hge_neg hle_pi2]
    simp only [φ, hEq]
  have h1mμ₁ : 0 ≤ 1 - μ₁ := by linarith only [hμ₁_lt]
  have h1mμ₂ : 0 ≤ 1 - μ₂ := by linarith only [hμ₂_lt]
  have hs_sq : s 0 ^ 2 = μ₁ ∧ s 1 ^ 2 = μ₂ ∧ s 2 ^ 2 = μ₁ + μ₂ - μ₁ * μ₂ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [s, σ, Fin.val_zero]
      rw [Real.sq_sqrt h1mμ₁, Real.sq_sqrt (by linarith only [hμ₁_pos])]; ring
    · simp only [s, σ, Fin.val_one]
      rw [Real.sq_sqrt h1mμ₂, Real.sq_sqrt (by linarith only [hμ₂_pos])]; ring
    · simp only [s, σ, Fin.val_two, mul_pow]
      rw [Real.sq_sqrt h1mμ₁, Real.sq_sqrt h1mμ₂,
        Real.sq_sqrt (by nlinarith only [hμ₁_pos, hμ₂_pos, hμ₁_lt, hμ₂_lt])]; ring
  have h101m : 1.01 / (m : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith only [hm_ge]
  have h202m : 2.02 / (m : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith only [hm_ge]
  have hs_le_half : ∀ k : Fin 3, s k ≤ 1 / 2 := fun k ↦ by
    have hsq_le : s k ^ 2 ≤ 1 / 4 := by
      fin_cases k
      · change s 0 ^ 2 ≤ 1 / 4; rw [hs_sq.1]; linarith only [hμ₁_hi, h101m]
      · change s 1 ^ 2 ≤ 1 / 4; rw [hs_sq.2.1]; linarith only [hμ₂_hi, h101m]
      · change s 2 ^ 2 ≤ 1 / 4; rw [hs_sq.2.2]
        nlinarith only [hμ₁_hi, hμ₂_hi, hμ₁_pos, hμ₂_pos, h202m,
          show 1.01 / (m : ℝ) + 1.01 / (m : ℝ) = 2.02 / (m : ℝ) by ring]
    nlinarith only [hsq_le, Real.sqrt_nonneg (1 - σ k ^ 2)]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  set t₁ := l4T1 m
  have ht1_err : |(t₁ : ℝ) - (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)| ≤ 1 / 2 :=
    int_toNat_round_abs_sub (by positivity)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsm_ge : (100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm0.le]; linarith only [hm_ge]
  have hs2_lo : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsm2_eq : Real.sqrt ((m : ℝ) / 2) = Real.sqrt (m : ℝ) / Real.sqrt 2 :=
    Real.sqrt_div hm0.le 2
  have h1m_le_base : 1 / (m : ℝ) ≤ base := by
    have : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) := by positivity
    dsimp only [base]; linarith only [this]
  have hφ01_bounds : ∀ k : Fin 2, 2 ≤ α k.castSucc ∧ α k.castSucc ≤ 2.5 := by
    intro k
    have hμ_lo : 0.99 / (m : ℝ) ≤ s k.castSucc ^ 2 := by
      fin_cases k <;> [exact hs_sq.1.symm ▸ hμ₁_lo; exact hs_sq.2.1.symm ▸ hμ₂_lo]
    have hμ_hi : s k.castSucc ^ 2 ≤ 1.01 / (m : ℝ) := by
      fin_cases k <;> [exact hs_sq.1.symm ▸ hμ₁_hi; exact hs_sq.2.1.symm ▸ hμ₂_hi]
    have hsnn : 0 ≤ s k.castSucc := Real.sqrt_nonneg _
    have hs_lo : 0.99 / Real.sqrt (m : ℝ) ≤ s k.castSucc := by
      have hsq : (0.99 / Real.sqrt (m : ℝ)) ^ 2 ≤ s k.castSucc ^ 2 := by
        rw [div_pow, Real.sq_sqrt hm0.le]
        have : (0.99 : ℝ) ^ 2 / (m : ℝ) ≤ 0.99 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hm0.le
        linarith only [hμ_lo, this]
      nlinarith only [hsq, hsnn, (by positivity : 0 < 0.99 / Real.sqrt (m : ℝ))]
    have hs_hi : s k.castSucc ≤ 1.01 / Real.sqrt (m : ℝ) := by
      have hsq : s k.castSucc ^ 2 ≤ (1.01 / Real.sqrt (m : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hm0.le]
        have : 1.01 / (m : ℝ) ≤ (1.01 : ℝ) ^ 2 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hm0.le
        linarith only [hμ_hi, this]
      nlinarith only [hsq, hsnn, (by positivity : 0 < 1.01 / Real.sqrt (m : ℝ))]
    have hφ_lo : 1.98 / Real.sqrt (m : ℝ) ≤ φ k.castSucc := by
      rw [hφ_eq]; have := arcsin_lower_self hsnn (by linarith only [hs_le_half k.castSucc])
      linarith only [this, hs_lo,
        show 2 * (0.99 / Real.sqrt (m : ℝ)) = 1.98 / Real.sqrt (m : ℝ) by ring]
    have hφ_hi : φ k.castSucc ≤ 2.04 / Real.sqrt (m : ℝ) := by
      rw [hφ_eq]; have h1 := arcsin_upper_cube hsnn (hs_le_half k.castSucc)
      have hcube : s k.castSucc ^ 3 ≤ 0.01 / Real.sqrt (m : ℝ) := by
        have hsq1 : s k.castSucc ^ 2 ≤ 1 / 1000 := by
          have : 1.01 / (m : ℝ) ≤ 1 / 1000 := by
            rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith only [hm_ge]
          linarith only [hμ_hi, this]
        have hprod := mul_le_mul hsq1 hs_hi hsnn (by norm_num)
        have h3 : (1 / 1000 : ℝ) * (1.01 / Real.sqrt (m : ℝ)) ≤ 0.01 / Real.sqrt (m : ℝ) := by
          rw [show (1 / 1000 : ℝ) * (1.01 / Real.sqrt (m : ℝ)) =
              0.00101 / Real.sqrt (m : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hsm_pos.le
        rw [show s k.castSucc ^ 3 = s k.castSucc ^ 2 * s k.castSucc by ring]
        linarith only [hprod, h3]
      linarith only [h1, hs_hi, hcube,
        show 2 * (1.01 / Real.sqrt (m : ℝ) + 0.01 / Real.sqrt (m : ℝ)) =
          2.04 / Real.sqrt (m : ℝ) by ring]
    have ht1_lo : 1.09 * Real.sqrt (m : ℝ) ≤ (t₁ : ℝ) := by
      have h1 := (abs_le.mp ht1_err).1; rw [hsm2_eq] at h1
      have h2 : 1.1 * Real.sqrt (m : ℝ) ≤ (Real.pi / 2) * (Real.sqrt (m : ℝ) / Real.sqrt 2) := by
        rw [show (Real.pi / 2) * (Real.sqrt (m : ℝ) / Real.sqrt 2) =
            (Real.pi / (2 * Real.sqrt 2)) * Real.sqrt (m : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right ?_ hsm_pos.le
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hpi_lo, hs2_hi]
      linarith only [h1, h2, hsm_ge]
    have ht1_hi : (t₁ : ℝ) ≤ 1.13 * Real.sqrt (m : ℝ) := by
      have h1 := (abs_le.mp ht1_err).2; rw [hsm2_eq] at h1
      have h2 : (Real.pi / 2) * (Real.sqrt (m : ℝ) / Real.sqrt 2) ≤ 1.12 * Real.sqrt (m : ℝ) := by
        rw [show (Real.pi / 2) * (Real.sqrt (m : ℝ) / Real.sqrt 2) =
            (Real.pi / (2 * Real.sqrt 2)) * Real.sqrt (m : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right ?_ hsm_pos.le
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi_hi, hs2_lo]
      linarith only [h1, h2, hsm_ge]
    constructor
    · have hprod := mul_le_mul ht1_lo hφ_lo (by positivity) (by positivity)
      have heq : 1.09 * Real.sqrt (m : ℝ) * (1.98 / Real.sqrt (m : ℝ)) = 1.09 * 1.98 := by
        field_simp [hsm_pos.ne']
      change 2 ≤ (t₁ : ℝ) * φ k.castSucc; linarith only [hprod, heq]
    · have hφ_nn : 0 ≤ φ k.castSucc := by
        have : (0 : ℝ) < 1.98 / Real.sqrt (m : ℝ) := by positivity
        linarith only [hφ_lo, this]
      have hprod := mul_le_mul ht1_hi hφ_hi hφ_nn (by positivity)
      have heq : 1.13 * Real.sqrt (m : ℝ) * (2.04 / Real.sqrt (m : ℝ)) = 1.13 * 2.04 := by
        field_simp [hsm_pos.ne']
      change (t₁ : ℝ) * φ k.castSucc ≤ 2.5; linarith only [hprod, heq]
  have hα2_err : |α 2 - Real.pi| ≤ 2 / Real.sqrt (m : ℝ) + 25 * base := by
    have hs2m_pos : 0 < Real.sqrt (2 / (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hs2m_eq : Real.sqrt (2 / (m : ℝ)) = Real.sqrt 2 / Real.sqrt (m : ℝ) :=
      Real.sqrt_div (by norm_num) (m : ℝ)
    have hs2_sq_err : |s 2 ^ 2 - 2 / (m : ℝ)| ≤ 6 * base / (m : ℝ) := by
      rw [hs_sq.2.2]
      have hsplit : μ₁ + μ₂ - μ₁ * μ₂ - 2 / (m : ℝ) =
          (μ₁ - 1 / (m : ℝ)) + (μ₂ - 1 / (m : ℝ)) - μ₁ * μ₂ := by ring
      rw [hsplit]
      have hprod : μ₁ * μ₂ ≤ 2 * base / (m : ℝ) := by
        have h1 : μ₁ * μ₂ ≤ (1.01 / (m : ℝ)) * (1.01 / (m : ℝ)) :=
          mul_le_mul hμ₁_hi hμ₂_hi hμ₂_pos.le (by positivity)
        have h2 : (1.01 / (m : ℝ)) * (1.01 / (m : ℝ)) = 1.0201 * (1 / (m : ℝ)) / (m : ℝ) := by ring
        have h4 : 1.0201 * (1 / (m : ℝ)) / (m : ℝ) ≤ 2 * base / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h1m_le_base, hbase_pos]) hm0.le
        linarith only [h1, h2, h4]
      have htri1 := abs_sub ((μ₁ - 1 / (m : ℝ)) + (μ₂ - 1 / (m : ℝ))) (μ₁ * μ₂)
      have htri2 := abs_add_le (μ₁ - 1 / (m : ℝ)) (μ₂ - 1 / (m : ℝ))
      rw [abs_of_pos (mul_pos hμ₁_pos hμ₂_pos)] at htri1
      linarith only [htri1, htri2, hμ₁_err, hμ₂_err, hprod,
        show 2 * base / (m : ℝ) + 2 * base / (m : ℝ) + 2 * base / (m : ℝ) =
          6 * base / (m : ℝ) by ring]
    have hs2_err : |s 2 - Real.sqrt (2 / (m : ℝ))| ≤ 5 * base / Real.sqrt (m : ℝ) := by
      have hden_pos : 0 < s 2 + Real.sqrt (2 / (m : ℝ)) := by
        have := Real.sqrt_nonneg (1 - σ 2 ^ 2); linarith only [this, hs2m_pos]
      have hfac : |s 2 ^ 2 - 2 / (m : ℝ)| =
          |s 2 - Real.sqrt (2 / (m : ℝ))| * (s 2 + Real.sqrt (2 / (m : ℝ))) := by
        rw [show s 2 ^ 2 - 2 / (m : ℝ) =
            (s 2 - Real.sqrt (2 / (m : ℝ))) * (s 2 + Real.sqrt (2 / (m : ℝ))) by
          have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ)); linear_combination this,
          abs_mul, abs_of_pos hden_pos]
      have hden_ge : 1.4 / Real.sqrt (m : ℝ) ≤ s 2 + Real.sqrt (2 / (m : ℝ)) := by
        have := Real.sqrt_nonneg (1 - σ 2 ^ 2)
        have h1 : 1.4 / Real.sqrt (m : ℝ) ≤ Real.sqrt 2 / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hs2_lo]) hsm_pos.le
        rw [hs2m_eq]; linarith only [this, h1]
      have hmul : |s 2 - Real.sqrt (2 / (m : ℝ))| * (1.4 / Real.sqrt (m : ℝ)) ≤
          6 * base / (m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hden_ge (abs_nonneg (s 2 - Real.sqrt (2 / (m : ℝ))))
        linarith only [h1, hfac, hs2_sq_err]
      rw [le_div_iff₀ hsm_pos]
      have h1 : |s 2 - Real.sqrt (2 / (m : ℝ))| * 1.4 * Real.sqrt (m : ℝ) ≤ 6 * base := by
        have h2 := mul_le_mul_of_nonneg_right hmul hm0.le
        have h3 : |s 2 - Real.sqrt (2 / (m : ℝ))| * (1.4 / Real.sqrt (m : ℝ)) * (m : ℝ) =
            |s 2 - Real.sqrt (2 / (m : ℝ))| * 1.4 * Real.sqrt (m : ℝ) := by
          calc |s 2 - Real.sqrt (2 / (m : ℝ))| * (1.4 / Real.sqrt (m : ℝ)) * (m : ℝ)
              = |s 2 - Real.sqrt (2 / (m : ℝ))| * (1.4 / Real.sqrt (m : ℝ)) *
                  (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by rw [Real.mul_self_sqrt hm0.le]
            _ = _ := by field_simp [hsm_pos.ne']
        have h4 : 6 * base / (m : ℝ) * (m : ℝ) = 6 * base := by field_simp [hm0.ne']
        linarith only [h2, h3, h4]
      nlinarith only [h1, hbase_pos, hsm_pos, abs_nonneg (s 2 - Real.sqrt (2 / (m : ℝ)))]
    have hφ2_err : |φ 2 - 2 * Real.sqrt (2 / (m : ℝ))| ≤ 18 * base / Real.sqrt (m : ℝ) := by
      have hsnn : 0 ≤ s 2 := Real.sqrt_nonneg _
      have hlo := arcsin_lower_self hsnn (by linarith only [hs_le_half 2])
      have hhi := arcsin_upper_cube hsnn (hs_le_half 2)
      have hs2_sq_hi : s 2 ^ 2 ≤ 2.1 / (m : ℝ) := by
        rw [hs_sq.2.2]
        have hsum : 1.01 / (m : ℝ) + 1.01 / (m : ℝ) ≤ 2.1 / (m : ℝ) := by
          rw [show 1.01 / (m : ℝ) + 1.01 / (m : ℝ) = 2.02 / (m : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hm0.le
        nlinarith only [hμ₁_hi, hμ₂_hi, hμ₁_pos, hμ₂_pos, hsum]
      have hs2_hi : s 2 ≤ 1.5 / Real.sqrt (m : ℝ) := by
        have hsq : s 2 ^ 2 ≤ (1.5 / Real.sqrt (m : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hm0.le]
          have : 2.1 / (m : ℝ) ≤ (1.5 : ℝ) ^ 2 / (m : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hm0.le
          linarith only [hs2_sq_hi, this]
        nlinarith only [hsq, hsnn, (by positivity : 0 < 1.5 / Real.sqrt (m : ℝ))]
      have hcube : 2 * s 2 ^ 3 ≤ 8 * base / Real.sqrt (m : ℝ) := by
        have h1 : s 2 ^ 3 = s 2 ^ 2 * s 2 := by ring
        have h2 : s 2 ^ 2 * s 2 ≤ (2.1 / (m : ℝ)) * (1.5 / Real.sqrt (m : ℝ)) :=
          mul_le_mul hs2_sq_hi hs2_hi hsnn (by positivity)
        have h3 : (2.1 / (m : ℝ)) * (1.5 / Real.sqrt (m : ℝ)) =
            3.15 * (1 / (m : ℝ)) / Real.sqrt (m : ℝ) := by ring
        have h5 : 2 * (3.15 * (1 / (m : ℝ)) / Real.sqrt (m : ℝ)) ≤
            8 * base / Real.sqrt (m : ℝ) := by
          rw [show 2 * (3.15 * (1 / (m : ℝ)) / Real.sqrt (m : ℝ)) =
              (6.3 * (1 / (m : ℝ))) / Real.sqrt (m : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith only [h1m_le_base, hbase_pos]) hsm_pos.le
        linarith only [h1, h2, h3, h5]
      rw [hφ_eq 2]
      have htri := abs_add_le (2 * (Real.arcsin (s 2) - s 2)) (2 * (s 2 - Real.sqrt (2 / (m : ℝ))))
      have heq : 2 * Real.arcsin (s 2) - 2 * Real.sqrt (2 / (m : ℝ)) =
          2 * (Real.arcsin (s 2) - s 2) + 2 * (s 2 - Real.sqrt (2 / (m : ℝ))) := by ring
      rw [heq]
      have ha1 : |2 * (Real.arcsin (s 2) - s 2)| ≤ 8 * base / Real.sqrt (m : ℝ) := by
        rw [abs_of_nonneg (by linarith only [hlo])]; linarith only [hhi, hcube]
      have ha2 : |2 * (s 2 - Real.sqrt (2 / (m : ℝ)))| ≤ 10 * base / Real.sqrt (m : ℝ) := by
        rw [abs_mul, abs_of_pos two_pos]
        linarith only [hs2_err,
          show 2 * (5 * base / Real.sqrt (m : ℝ)) = 10 * base / Real.sqrt (m : ℝ) by ring]
      linarith only [htri, ha1, ha2,
        show 8 * base / Real.sqrt (m : ℝ) + 10 * base / Real.sqrt (m : ℝ) =
          18 * base / Real.sqrt (m : ℝ) by ring]
    have hprod_pi : (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2) * (2 * Real.sqrt (2 / (m : ℝ))) =
        Real.pi := by
      rw [hsm2_eq, hs2m_eq]; field_simp [hsm_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
    have hsplit : α 2 - Real.pi =
        ((t₁ : ℝ) - (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) * φ 2 +
        ((Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) * (φ 2 - 2 * Real.sqrt (2 / (m : ℝ))) := by
      change (t₁ : ℝ) * φ 2 - Real.pi = _; linear_combination hprod_pi
    rw [hsplit]
    have htri := abs_add_le
      (((t₁ : ℝ) - (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) * φ 2)
      (((Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) * (φ 2 - 2 * Real.sqrt (2 / (m : ℝ))))
    have hφ2_pos : 0 ≤ φ 2 := by
      rw [hφ_eq]; exact mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
    have hφ2_hi : φ 2 ≤ 4 / Real.sqrt (m : ℝ) := by
      have h1 := (abs_le.mp hφ2_err).2
      have h2 : 2 * Real.sqrt (2 / (m : ℝ)) ≤ 3 / Real.sqrt (m : ℝ) := by
        rw [hs2m_eq, show 2 * (Real.sqrt 2 / Real.sqrt (m : ℝ)) =
            (2 * Real.sqrt 2) / Real.sqrt (m : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hs2_hi]) hsm_pos.le
      have h3 : 18 * base / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hbase_lt]) hsm_pos.le
      linarith only [h1, h2, h3,
        show 3 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) = 4 / Real.sqrt (m : ℝ) by ring]
    have hterm1 : |((t₁ : ℝ) - (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) * φ 2| ≤
        2 / Real.sqrt (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg hφ2_pos]
      have h1 := mul_le_mul ht1_err hφ2_hi hφ2_pos (by norm_num)
      linarith only [h1, show (1 / 2 : ℝ) * (4 / Real.sqrt (m : ℝ)) = 2 / Real.sqrt (m : ℝ) by ring]
    have hterm2 : |((Real.pi / 2) * Real.sqrt ((m : ℝ) / 2)) *
        (φ 2 - 2 * Real.sqrt (2 / (m : ℝ)))| ≤ 25 * base := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hφ2_err
        (by positivity : 0 ≤ (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2))
      have h2 : (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2) * (18 * base / Real.sqrt (m : ℝ)) =
          (9 * Real.pi / Real.sqrt 2) * base := by
        rw [hsm2_eq]; field_simp [hsm_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']; ring
      have h3 : 9 * Real.pi / Real.sqrt 2 ≤ 25 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]; nlinarith only [hpi_hi, hs2_lo]
      have h4 : (9 * Real.pi / Real.sqrt 2) * base ≤ 25 * base :=
        mul_le_mul_of_nonneg_right h3 hbase_pos.le
      linarith only [h1, h2, h4]
    linarith only [htri, hterm1, hterm2]
  have h1p_cos2 : 1 + Real.cos (α 2) ≤ 5 * base := by
    have heq : 1 + Real.cos (α 2) = 1 - Real.cos (α 2 - Real.pi) := by
      rw [Real.cos_sub_pi]; ring
    rw [heq, one_sub_cos_eq_two_sin_sq]
    have hsin : Real.sin ((α 2 - Real.pi) / 2) ^ 2 ≤ ((α 2 - Real.pi) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((α 2 - Real.pi) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hsq1 : (α 2 - Real.pi) ^ 2 ≤ (2 / Real.sqrt (m : ℝ) + 25 * base) ^ 2 := by
      rw [← sq_abs (α 2 - Real.pi)]
      exact pow_le_pow_left₀ (abs_nonneg _) hα2_err 2
    have hsq2 : (2 / Real.sqrt (m : ℝ) + 25 * base) ^ 2 ≤
        2 * ((2 / Real.sqrt (m : ℝ)) ^ 2 + (25 * base) ^ 2) := by
      nlinarith only [sq_nonneg (2 / Real.sqrt (m : ℝ) - 25 * base)]
    have h4m : (2 / Real.sqrt (m : ℝ)) ^ 2 = 4 * (1 / (m : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hm0.le]; ring
    have h625 : 625 * base ^ 2 ≤ base := by nlinarith only [hbase_lt, hbase_pos]
    rw [h4m] at hsq2
    nlinarith only [hsin, hsq1, hsq2, h1m_le_base, h625,
      show 2 * ((α 2 - Real.pi) / 2) ^ 2 = (α 2 - Real.pi) ^ 2 / 2 by ring]
  have hgap : ∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k) := fun k ↦ by
    fin_cases k
    · change 1 / 5 ≤ 1 - Real.cos (α 0)
      have hb : 2 ≤ α 0 ∧ α 0 ≤ 2.5 := hφ01_bounds 0
      linarith only [cos_le_neg_two_fifths hb.1 hb.2]
    · change 1 / 5 ≤ 1 - Real.cos (α 1)
      have hb : 2 ≤ α 1 ∧ α 1 ≤ 2.5 := hφ01_bounds 1
      linarith only [cos_le_neg_two_fifths hb.1 hb.2]
    · change 1 / 5 ≤ 1 - Real.cos (α 2); linarith only [h1p_cos2, hbase_lt]
  exact ⟨hgap, h1p_cos2⟩

private theorem l4_quantitative_bounds {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁)
    (hr₂ : m + 2 ≤ r₂)
    (hbig : (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ) < 1 / 10500) :
    let base : ℝ := (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)
    let δ : ℝ := 20 * base
    let ε : ℝ := (m : ℝ) ^ 2 / ((r₁ : ℝ) * (r₂ : ℝ))
    let μ₁ := l4Mu r₁ m
    let μ₂ := l4Mu r₂ m
    let σ : Fin 3 → ℝ := fun k ↦ match k.1 with
      | 0 => Real.sqrt (1 - μ₁)
      | 1 => Real.sqrt (1 - μ₂)
      | _ => Real.sqrt (1 - μ₁) * Real.sqrt (1 - μ₂)
    let α : Fin 3 → ℝ := fun k ↦ (l4T1 m : ℝ) * (2 * Real.arccos (σ k))
    let w : Fin 3 → ℝ := fun k ↦ match k.1 with
      | 0 => ((r₁ : ℝ) - m) * (m : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))
      | 1 => (m : ℝ) * ((r₂ : ℝ) - m) / ((r₁ : ℝ) * (r₂ : ℝ))
      | _ => ((r₁ : ℝ) - m) * ((r₂ : ℝ) - m) / ((r₁ : ℝ) * (r₂ : ℝ))
    0 < ε ∧ 0 < δ ∧ δ ≤ 1 / 200 ∧ ε ≤ δ ∧
    (∀ k : Fin 3, (1 : ℝ) / 5 ≤ 1 - Real.cos (α k)) ∧
    ∑ k : Fin 3, w k * (1 + Real.cos (α k)) ≤ δ ∧
    |((l4T2 r₁ r₂ m : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2| ≤
      4 * Real.sqrt ε + 10 * δ := by
  intro base δ ε μ₁ μ₂ σ α w
  obtain ⟨hgap, h1p_cos2⟩ := l4_alpha_bounds hm hr₁ hr₂ hbig
  obtain ⟨hmR, hr1R, hr2R, hm0, hr10, hr20⟩ := l4_param_pos hm hr₁ hr₂
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 200 := by dsimp only [δ, base]; linarith only [hbig]
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ δ := by
    have h1 : ε = ((m : ℝ) / (r₁ : ℝ)) * ((m : ℝ) / (r₂ : ℝ)) := by simp only [ε]; ring
    have h2 : (m : ℝ) / (r₁ : ℝ) ≤ 1 := by rw [div_le_one hr10]; linarith only [hr1R]
    have h3 : (m : ℝ) / (r₂ : ℝ) ≤ base := by
      have : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ) + 1 / (m : ℝ) := by positivity
      dsimp only [base]; linarith only [this]
    rw [h1]; dsimp only [δ]
    nlinarith only [h2, h3, hbase_pos, (by positivity : (0 : ℝ) ≤ (m : ℝ) / (r₂ : ℝ))]
  set t₂ := l4T2 r₁ r₂ m
  have hσ_sum : ∑ k : Fin 3, w k * (1 + Real.cos (α k)) ≤ δ := by
    rw [Fin.sum_univ_three]
    have hw0 : 0 ≤ w 0 ∧ w 0 ≤ (m : ℝ) / (r₂ : ℝ) := by
      have hrm : (0 : ℝ) ≤ (r₁ : ℝ) - m := by linarith only [hr1R]
      refine ⟨by simp only [w, Fin.val_zero]; positivity, ?_⟩
      simp only [w, Fin.val_zero]
      rw [show ((r₁ : ℝ) - m) * (m : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)) =
          (((r₁ : ℝ) - m) / (r₁ : ℝ)) * ((m : ℝ) / (r₂ : ℝ)) by ring]
      have hle1 : ((r₁ : ℝ) - m) / (r₁ : ℝ) ≤ 1 := by rw [div_le_one hr10]; linarith only [hm0]
      nlinarith only [hle1, (by positivity : (0 : ℝ) ≤ (m : ℝ) / (r₂ : ℝ))]
    have hw1 : 0 ≤ w 1 ∧ w 1 ≤ (m : ℝ) / (r₁ : ℝ) := by
      have hrm : (0 : ℝ) ≤ (r₂ : ℝ) - m := by linarith only [hr2R]
      refine ⟨by simp only [w, Fin.val_one]; positivity, ?_⟩
      simp only [w, Fin.val_one]
      rw [show (m : ℝ) * ((r₂ : ℝ) - m) / ((r₁ : ℝ) * (r₂ : ℝ)) =
          (((r₂ : ℝ) - m) / (r₂ : ℝ)) * ((m : ℝ) / (r₁ : ℝ)) by ring]
      have hle1 : ((r₂ : ℝ) - m) / (r₂ : ℝ) ≤ 1 := by rw [div_le_one hr20]; linarith only [hm0]
      nlinarith only [hle1, (by positivity : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ))]
    have hw2 : 0 ≤ w 2 ∧ w 2 ≤ 1 := by
      have hrm1 : (0 : ℝ) ≤ (r₁ : ℝ) - m := by linarith only [hr1R]
      have hrm2 : (0 : ℝ) ≤ (r₂ : ℝ) - m := by linarith only [hr2R]
      refine ⟨by simp only [w, Fin.val_two]; positivity, ?_⟩
      simp only [w, Fin.val_two]; rw [div_le_one (by positivity)]; nlinarith only [hm0, hr1R, hr2R]
    have ht0 : w 0 * (1 + Real.cos (α 0)) ≤ 2 * ((m : ℝ) / (r₂ : ℝ)) := by
      nlinarith only [hw0.1, hw0.2, Real.cos_le_one (α 0), Real.neg_one_le_cos (α 0)]
    have ht1 : w 1 * (1 + Real.cos (α 1)) ≤ 2 * ((m : ℝ) / (r₁ : ℝ)) := by
      nlinarith only [hw1.1, hw1.2, Real.cos_le_one (α 1), Real.neg_one_le_cos (α 1)]
    have ht2 : w 2 * (1 + Real.cos (α 2)) ≤ 5 * base := by
      nlinarith only [hw2.1, hw2.2, h1p_cos2, Real.neg_one_le_cos (α 2)]
    dsimp only [δ, base] at ht2 ⊢
    linarith only [ht0, ht1, ht2, (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)),
      (by positivity : (0 : ℝ) ≤ (m : ℝ) / (r₁ : ℝ)),
      (by positivity : (0 : ℝ) ≤ (m : ℝ) / (r₂ : ℝ))]
  have ht2_hyp : |((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2| ≤
      4 * Real.sqrt ε + 10 * δ := by
    have hsqrt_ε : Real.sqrt ε = (m : ℝ) / Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) := by
      simp only [ε, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm0.le]
    have hrnd : |(t₂ : ℝ) - (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)| ≤ 1 / 2 :=
      int_toNat_round_abs_sub
        (by positivity : 0 ≤ (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ))
    have hcancel : ((Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)) *
        (2 * Real.sqrt ε) = Real.pi / 2 := by
      rw [hsqrt_ε]; field_simp [hm0.ne', (Real.sqrt_pos.mpr (mul_pos hr10 hr20)).ne']; ring
    have hsplit : ((t₂ : ℝ) + 1 / 2) * (2 * Real.sqrt ε) - Real.pi / 2 =
        ((t₂ : ℝ) - (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)) *
          (2 * Real.sqrt ε) + Real.sqrt ε := by
      linear_combination hcancel
    rw [hsplit]
    have htri := abs_add_le
      (((t₂ : ℝ) - (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ)) *
        (2 * Real.sqrt ε)) (Real.sqrt ε)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt ε),
      abs_of_nonneg (Real.sqrt_nonneg ε)] at htri
    have hmul := mul_le_mul_of_nonneg_right hrnd (by positivity : 0 ≤ 2 * Real.sqrt ε)
    linarith only [htri, hmul, Real.sqrt_nonneg ε, hδ0]
  exact ⟨hε_pos, hδ0, hδ_le, hε_le, hgap, hσ_sum, ht2_hyp⟩

/-! ### 6. Lemma 4 (`lem:layer_4_success`, `main.tex:660-688`) -/

/-- **Lemma 4 (`lem:layer_4_success`, `main.tex:660-688`)**:
Setting `t₁ = l4T1 m = ⌊(π / 2) √(m / 2)⌉` and `t₂ = l4T2 r₁ r₂ m = ⌊(π / 4) √(r₁ r₂) / m⌉`,
the Layer-4 product Johnson quantum walk `W = l4Walk r₁ r₂ m` with check `C₄ = l4Check` achieves
success amplitude `p = |⟨t | (W^{t₁} C₄)^{t₂} | ψ₀⟩|` satisfying
`1 - 10500 * (m / r₁ + m / r₂ + 1 / m) ≤ p` for all `1 ≤ m`, `m + 2 ≤ r₁`, `m + 2 ≤ r₂`. -/
theorem layer4_success_amplitude {r₁ r₂ m : ℕ} (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) :
    1 - 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤
      ‖⟪l4Target,
        (l4Check.trans (iterLinearIsometryEquiv (l4Walk r₁ r₂ m) (l4T1 m)))^[l4T2 r₁ r₂ m]
          (l4Init r₁ r₂ m)⟫_ℂ‖ := by
  set base : ℝ := (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)
  by_cases hbig : 1 / 10500 ≤ base
  · exact le_trans (by dsimp only [base] at hbig ⊢; linarith only [hbig]) (norm_nonneg _)
  push Not at hbig
  obtain ⟨hmR, hr1R, hr2R, hm0, hr10, hr20⟩ := l4_param_pos hm hr₁ hr₂
  set W := l4Walk r₁ r₂ m; set t₁ := l4T1 m; set t₂ := l4T2 r₁ r₂ m
  set R := iterLinearIsometryEquiv W t₁
  rw [show l4Check = (negEquiv _).trans (phaseShift (ℂ ∙ l4Target) Real.pi) from rfl,
    norm_inner_iterate_neg_left]
  have h1 := l4_1D_svd hm hr₁; have h2 := l4_1D_svd hm hr₂
  have hA := l4SubA_orthonormal_basis hm hr₁ hr₂; have hB := l4SubB_orthonormal_basis hm hr₁ hr₂
  set μ₁ := l4Mu r₁ m; set μ₂ := l4Mu r₂ m
  have hμ₁_pos : 0 < μ₁ := by
    simp only [μ₁, l4Mu]; have : (0 : ℝ) < (r₁ : ℝ) - m := (by linarith only [hr1R]); positivity
  have hμ₂_pos : 0 < μ₂ := by
    simp only [μ₂, l4Mu]; have : (0 : ℝ) < (r₂ : ℝ) - m := (by linarith only [hr2R]); positivity
  have hμ₁_lt : μ₁ < 1 := by
    simp only [μ₁, l4Mu]
    rw [div_lt_one (by nlinarith only [hr1R, hmR])]; nlinarith only [hr1R, hmR]
  have hμ₂_lt : μ₂ < 1 := by
    simp only [μ₂, l4Mu]
    rw [div_lt_one (by nlinarith only [hr2R, hmR])]; nlinarith only [hr2R, hmR]
  set σ : Fin 3 → ℝ := fun k ↦ match k.1 with
    | 0 => Real.sqrt (1 - μ₁) | 1 => Real.sqrt (1 - μ₂)
    | _ => Real.sqrt (1 - μ₁) * Real.sqrt (1 - μ₂)
  set a : Fin 3 → EuclideanSpace ℂ (Fin 9) := fun k ↦ match k.1 with
    | 0 => l4Tensor (l4U1 r₁ m) (l4Init1D r₂ m) | 1 => l4Tensor (l4Init1D r₁ m) (l4U1 r₂ m)
    | _ => l4Tensor (l4U1 r₁ m) (l4U1 r₂ m)
  set b : Fin 3 → EuclideanSpace ℂ (Fin 9) := fun k ↦ match k.1 with
    | 0 => l4Tensor (l4V1 r₁ m) (l4Init1D r₂ m) | 1 => l4Tensor (l4Init1D r₁ m) (l4V1 r₂ m)
    | _ => l4Tensor (l4V1 r₁ m) (l4V1 r₂ m)
  have hu10 : ⟪l4U1 r₁ m, l4Init1D r₁ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h1.2.2.2.1, map_zero]
  have hu20 : ⟪l4U1 r₂ m, l4Init1D r₂ m⟫_ℂ = 0 := by rw [← inner_conj_symm, h2.2.2.2.1, map_zero]
  have hinner_ab : ∀ j k : Fin 3, ⟪a j, b k⟫_ℂ = if j = k then (σ j : ℂ) else 0 := by
    intro j k; fin_cases j <;> fin_cases k <;>
      simp [a, b, σ, inner_l4Tensor, h1.2.2.2.2.1, h2.2.2.2.2.1,
        hu10, hu20, h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, inner_self_eq_norm_sq_to_K, h1.1, h2.1]
  have hinner_ba : ∀ j k : Fin 3, ⟪b j, a k⟫_ℂ = if j = k then (σ j : ℂ) else 0 := fun j k ↦ by
    rw [← inner_conj_symm, hinner_ab k j]
    by_cases h : j = k
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hψ_a : ∀ k : Fin 3, ⟪l4Init r₁ r₂ m, a k⟫_ℂ = 0 := fun k ↦ by
    have h := hA.2.2.1 0 k.succ (Fin.succ_ne_zero k).symm; fin_cases k <;> exact h
  have hψ_b : ∀ k : Fin 3, ⟪l4Init r₁ r₂ m, b k⟫_ℂ = 0 := fun k ↦ by
    have h := hB.2.2.1 0 k.succ (Fin.succ_ne_zero k).symm; fin_cases k <;> exact h
  have ha_mem : ∀ k : Fin 3, a k ∈ l4SubA r₁ r₂ m := fun k ↦ by
    have h := hA.1 k.succ; fin_cases k <;> exact h
  have hb_mem : ∀ k : Fin 3, b k ∈ l4SubB m := fun k ↦ by
    have h := hB.1 k.succ; fin_cases k <;> exact h
  have ha_norm : ∀ k : Fin 3, ‖a k‖ = 1 := fun k ↦ by
    have h := hA.2.1 k.succ; fin_cases k <;> exact h
  have hb_norm : ∀ k : Fin 3, ‖b k‖ = 1 := fun k ↦ by
    have h := hB.2.1 k.succ; fin_cases k <;> exact h
  have ha_orth : ∀ j k : Fin 3, j ≠ k → ⟪a j, a k⟫_ℂ = 0 := fun j k hjk ↦ by
    have h := hA.2.2.1 j.succ k.succ ((Fin.succ_injective _).ne hjk)
    fin_cases j <;> fin_cases k <;> exact h
  have hb_orth : ∀ j k : Fin 3, j ≠ k → ⟪b j, b k⟫_ℂ = 0 := fun j k hjk ↦ by
    have h := hB.2.2.1 j.succ k.succ ((Fin.succ_injective _).ne hjk)
    fin_cases j <;> fin_cases k <;> exact h
  have hAb : ∀ k : Fin 3, (l4SubA r₁ r₂ m).starProjection (b k) = (σ k : ℂ) • a k := fun k ↦ by
    rw [hA.2.2.2, Fin.sum_univ_four]
    change ⟪l4Init r₁ r₂ m, b k⟫_ℂ • l4Init r₁ r₂ m + ⟪a 0, b k⟫_ℂ • a 0 +
      ⟪a 1, b k⟫_ℂ • a 1 + ⟪a 2, b k⟫_ℂ • a 2 = _
    fin_cases k <;> simp [hψ_b, hinner_ab]
  have hBa : ∀ k : Fin 3, (l4SubB m).starProjection (a k) = (σ k : ℂ) • b k := fun k ↦ by
    rw [hB.2.2.2, Fin.sum_univ_four]
    change ⟪l4Init r₁ r₂ m, a k⟫_ℂ • l4Init r₁ r₂ m + ⟪b 0, a k⟫_ℂ • b 0 +
      ⟪b 1, a k⟫_ℂ • b 1 + ⟪b 2, a k⟫_ℂ • b 2 = _
    fin_cases k <;> simp [hψ_a, hinner_ba]
  have hσ_lt : ∀ k : Fin 3, |σ k| < 1 := fun k ↦ by
    have h1lt : Real.sqrt (1 - μ₁) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith only [hμ₁_pos]
    have h2lt : Real.sqrt (1 - μ₂) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith only [hμ₂_pos]
    fin_cases k
    · simp only [σ, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h1lt
    · simp only [σ, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h2lt
    · simp only [σ, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      nlinarith only [h1lt, h2lt, Real.sqrt_nonneg (1 - μ₁), Real.sqrt_nonneg (1 - μ₂)]
  set s : Fin 3 → ℝ := fun k ↦ Real.sqrt (1 - σ k ^ 2)
  set bp : Fin 3 → EuclideanSpace ℂ (Fin 9) := fun k ↦ ((s k : ℂ)⁻¹) • (b k - (σ k : ℂ) • a k)
  set φ : Fin 3 → ℝ := fun k ↦ 2 * Real.arccos (σ k)
  have hrot : ∀ k : Fin 3,
      ‖bp k‖ = 1 ∧ ⟪a k, bp k⟫_ℂ = 0 ∧
      W (a k) = (Real.cos (φ k) : ℂ) • a k + (Real.sin (φ k) : ℂ) • bp k ∧
      W (bp k) = ((-Real.sin (φ k) : ℝ) : ℂ) • a k + (Real.cos (φ k) : ℂ) • bp k := fun k ↦ by
    have h := twoProj_rotation_block (l4SubA r₁ r₂ m) (l4SubB m)
      (ha_mem k) (hb_mem k) (ha_norm k) (hb_norm k) (hAb k) (hBa k) (hσ_lt k)
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  set uP : Fin 3 → EuclideanSpace ℂ (Fin 9) := fun k ↦ rotEigPlus (a k) (bp k)
  set uM : Fin 3 → EuclideanSpace ℂ (Fin 9) := fun k ↦ rotEigMinus (a k) (bp k)
  have heig : ∀ k : Fin 3,
      ‖uP k‖ = 1 ∧ ‖uM k‖ = 1 ∧ ⟪uP k, uM k⟫_ℂ = 0 ∧
      W (uP k) = Complex.exp (Complex.I * (φ k : ℂ)) • uP k ∧
      W (uM k) = Complex.exp (Complex.I * ((-φ k : ℝ) : ℂ)) • uM k := fun k ↦
    rotation_block_eigenvectors W (ha_norm k) (hrot k).1 (hrot k).2.1 (φ k)
      (hrot k).2.2.1 (hrot k).2.2.2
  have hiter_eig : ∀ (v : EuclideanSpace ℂ (Fin 9)) (θ : ℝ),
      W v = Complex.exp (Complex.I * (θ : ℂ)) • v →
      R v = Complex.exp (Complex.I * (((t₁ : ℝ) * θ : ℝ) : ℂ)) • v := fun v θ hv ↦ by
    rw [iterLinearIsometryEquiv_apply]
    induction t₁ with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hv, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hWψ : W (l4Init r₁ r₂ m) = l4Init r₁ r₂ m := by
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have hψA : l4Init r₁ r₂ m ∈ l4SubA r₁ r₂ m := hA.1 0
    have hψB : l4Init r₁ r₂ m ∈ l4SubB m := hB.1 0
    change phaseShift (l4SubB m) Real.pi (phaseShift (l4SubA r₁ r₂ m) Real.pi (l4Init r₁ r₂ m)) = _
    rw [phaseShift_of_mem _ _ hψA, hexp, neg_one_smul, map_neg,
      phaseShift_of_mem _ _ hψB, hexp, neg_one_smul, neg_neg]
  have hRψ : R (l4Init r₁ r₂ m) = l4Init r₁ r₂ m := by
    rw [iterLinearIsometryEquiv_apply]
    induction t₁ with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hWψ]
  set α : Fin 3 → ℝ := fun k ↦ (t₁ : ℝ) * φ k
  have hRuP : ∀ k, R (uP k) = Complex.exp (Complex.I * (α k : ℂ)) • uP k :=
    fun k ↦ hiter_eig (uP k) (φ k) (heig k).2.2.2.1
  have hRuM : ∀ k, R (uM k) = Complex.exp (Complex.I * ((-α k : ℝ) : ℂ)) • uM k := fun k ↦ by
    have h := hiter_eig (uM k) (-φ k) (heig k).2.2.2.2
    simpa only [mul_neg, α] using h
  have hψ_bp : ∀ k : Fin 3, ⟪l4Init r₁ r₂ m, bp k⟫_ℂ = 0 := fun k ↦ by
    simp only [bp, inner_smul_right, inner_sub_right, hψ_b k, hψ_a k, mul_zero, sub_self]
  have hcross_abp : ∀ j k : Fin 3, j ≠ k → ⟪a j, bp k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [bp, inner_smul_right, inner_sub_right, hinner_ab j k, hjk, ↓reduceIte,
      ha_orth j k hjk, mul_zero, sub_self]
  have hcross_bpa : ∀ j k : Fin 3, j ≠ k → ⟪bp j, a k⟫_ℂ = 0 := fun j k hjk ↦ by
    rw [← inner_conj_symm, hcross_abp k j hjk.symm, map_zero]
  have hcross_bpbp : ∀ j k : Fin 3, j ≠ k → ⟪bp j, bp k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [bp, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hb_orth j k hjk, hinner_ba j k, hinner_ab j k, ha_orth j k hjk, hjk, ↓reduceIte,
      mul_zero, sub_self]
  have hψ_uP : ∀ k, ⟪l4Init r₁ r₂ m, uP k⟫_ℂ = 0 := fun k ↦ by
    simp only [uP, inner_rotEigPlus_right, hψ_a k, hψ_bp k, mul_zero, sub_self]
  have hψ_uM : ∀ k, ⟪l4Init r₁ r₂ m, uM k⟫_ℂ = 0 := fun k ↦ by
    simp only [uM, inner_rotEigMinus_right, hψ_a k, hψ_bp k, mul_zero, add_zero]
  have huP_uP : ∀ j k, j ≠ k → ⟪uP j, uP k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [uP, inner_rotEigPlus_left, inner_rotEigPlus_right, ha_orth j k hjk,
      hcross_abp j k hjk, hcross_bpa j k hjk, hcross_bpbp j k hjk, mul_zero, sub_self, add_zero]
  have huM_uM : ∀ j k, j ≠ k → ⟪uM j, uM k⟫_ℂ = 0 := fun j k hjk ↦ by
    simp only [uM, inner_rotEigMinus_left, inner_rotEigMinus_right, ha_orth j k hjk,
      hcross_abp j k hjk, hcross_bpa j k hjk, hcross_bpbp j k hjk, mul_zero, add_zero, sub_self]
  have huP_uM : ∀ j k, ⟪uP j, uM k⟫_ℂ = 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; exact (heig j).2.2.1
    · simp only [uP, uM, inner_rotEigPlus_left, inner_rotEigMinus_right, ha_orth j k hjk,
        hcross_abp j k hjk, hcross_bpa j k hjk, hcross_bpbp j k hjk, mul_zero, add_zero]
  set ε : ℝ := (m : ℝ) ^ 2 / ((r₁ : ℝ) * (r₂ : ℝ))
  set w : Fin 3 → ℝ := fun k ↦ match k.1 with
    | 0 => ((r₁ : ℝ) - m) * (m : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))
    | 1 => (m : ℝ) * ((r₂ : ℝ) - m) / ((r₁ : ℝ) * (r₂ : ℝ))
    | _ => ((r₁ : ℝ) - m) * ((r₂ : ℝ) - m) / ((r₁ : ℝ) * (r₂ : ℝ))
  set sgn : Fin 3 → ℝ := fun k ↦ match k.1 with | 0 => -1 | 1 => -1 | _ => 1
  set cP : Fin 3 → ℂ := fun k ↦ ((sgn k * Real.sqrt (w k) / Real.sqrt 2 : ℝ) : ℂ)
  have ht_eq_tensor : l4Target = l4Tensor (l4ColA1D r₁ m 1) (l4ColA1D r₂ m 1) := by
    ext i; fin_cases i <;> simp [l4Target, l4Tensor, l4ColA1D, l4Row, EuclideanSpace.single]
  have ht_decomp : l4Target = (Real.sqrt ε : ℂ) • l4Init r₁ r₂ m +
      ∑ k : Fin 3, (cP k • uP k + cP k • uM k) + (0 : EuclideanSpace ℂ (Fin 9)) := by
    rw [add_zero, ht_eq_tensor, h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, l4Tensor_sub_left,
      l4Tensor_sub_right, l4Tensor_sub_right]
    simp only [l4Tensor_smul_left, l4Tensor_smul_right, smul_smul, Fin.sum_univ_three]
    have hsqrt_mul : ∀ {x y z : ℝ}, 0 ≤ x → x * y = z →
        (Real.sqrt x : ℂ) * (Real.sqrt y : ℂ) = (Real.sqrt z : ℂ) := fun hx hxy ↦ by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hx, hxy]
    have hrm1 : (0 : ℝ) ≤ (r₁ : ℝ) - m := by linarith only [hr1R]
    have hrm2 : (0 : ℝ) ≤ (r₂ : ℝ) - m := by linarith only [hr2R]
    have hcoeff0 := hsqrt_mul (by positivity) (show ((m : ℝ) / (r₂ : ℝ)) * ((m : ℝ) / (r₁ : ℝ)) = ε
      by simp only [ε]; ring)
    have hcoeff1 := hsqrt_mul (by positivity)
      (show ((m : ℝ) / (r₂ : ℝ)) * (((r₁ : ℝ) - m) / (r₁ : ℝ)) = w 0 by
        simp only [w, Fin.val_zero]; ring)
    have hcoeff2 := hsqrt_mul (by positivity)
      (show (((r₂ : ℝ) - m) / (r₂ : ℝ)) * ((m : ℝ) / (r₁ : ℝ)) = w 1 by
        simp only [w, Fin.val_one]; ring)
    have hcoeff3 := hsqrt_mul (by positivity)
      (show (((r₂ : ℝ) - m) / (r₂ : ℝ)) * (((r₁ : ℝ) - m) / (r₁ : ℝ)) = w 2 by
        simp only [w, Fin.val_two]; ring)
    have hterm : ∀ k : Fin 3,
        cP k • uP k + cP k • uM k = ((sgn k * Real.sqrt (w k) : ℝ) : ℂ) • a k := fun k ↦ by
      conv_rhs => rw [self_eq_rotEig_sum (a k) (bp k)]
      rw [smul_add, smul_smul, smul_smul]
      simp only [cP, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]; rfl
    rw [hterm 0, hterm 1, hterm 2, hcoeff0, hcoeff1, hcoeff2, hcoeff3]
    simp only [sgn, Fin.val_zero, Fin.val_one, Fin.val_two, neg_one_mul, one_mul,
      Complex.ofReal_neg, neg_smul]
    change (Real.sqrt ε : ℂ) • l4Init r₁ r₂ m - (Real.sqrt (w 1) : ℂ) • a 1 -
        ((Real.sqrt (w 0) : ℂ) • a 0 - (Real.sqrt (w 2) : ℂ) • a 2) = _
    abel
  have hcP : ∀ k : Fin 3, ‖cP k‖ ^ 2 = w k / 2 := fun k ↦ by
    have hw_nn : 0 ≤ w k := by
      have : (0 : ℝ) ≤ (r₁ : ℝ) - m := by linarith only [hr1R]
      have : (0 : ℝ) ≤ (r₂ : ℝ) - m := by linarith only [hr2R]
      fin_cases k <;> simp only [w] <;> positivity
    simp only [cP, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      Real.sq_sqrt hw_nn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases k <;> simp [sgn]
  obtain ⟨hε_pos, hδ0, hδ_le, hε_le, hgap, hσ_sum, ht2_hyp⟩ :=
    l4_quantitative_bounds hm hr₁ hr₂ hbig
  have hsec := secular_walk_rounded_bound R (l4Init r₁ r₂ m) l4Target uP uM 0 ε (20 * base) w α cP
    cP (hA.2.1 0) norm_l4Target
    hRψ hRuP hRuM (by simp) (fun k ↦ (heig k).1) (fun k ↦ (heig k).2.1)
    hψ_uP hψ_uM (by simp) huP_uP huM_uM huP_uM (fun _ ↦ by simp) (fun _ ↦ by simp)
    ht_decomp hcP hcP hε_pos hδ0 hδ_le hε_le hgap hσ_sum ht2_hyp
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  dsimp only [base] at hsec hbase_pos ⊢
  linarith only [hsec, hbase_pos]

end Papers.arxiv_2309_13268
