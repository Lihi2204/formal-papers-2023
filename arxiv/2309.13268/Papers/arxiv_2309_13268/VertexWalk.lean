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

public import Papers.arxiv_2309_13268.VertexWalkSubspace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hahn SVD, Lemma 1 (`lem:eedp`), and Exact Layer-2 Vertex-Walk Search

This module completes Section 2.2 (`main.tex:316-333`) and the spectral analysis of Section 4.3
(`main.tex:734-746`) of Guanzhong Li and Lvzhou Li, *Derandomization of quantum algorithm for
triangle finding* (`arXiv:2309.13268`):

1. **Exact Hahn-polynomial singular value decomposition** of the `5 × 3` matrices `A, B` on `ℋ₀`,
   with singular values `1`, `√(1 - μ₁)`, `√(1 - μ₂)` where `μ₁ = N / ((N - r)(r + 1))` and
   `μ₂ = 2(N - 1) / ((N - r)(r + 1))`.
2. **Lemma 1 (`lem:eedp`, `main.tex:319-326`)**: `vertexWalk_eedp_5d`, `vertexWalk_eedp`, and
   `vwEedpBeta_approx`, proving that with `t = max 64 ⌈16 √(r + 1)⌉ = O(√r)` and explicit
   `(θ₁, θ₂)`, `(e^{-iγ} U)^t` acts on `ℋ₀` identically as `I - (1 - e^{iβ}) |ψ₀⟩⟨ψ₀|`
   (equivalently `U^t = e^{iβ} (I - (1 - e^{iβ}) |ψ₀⟩⟨ψ₀|)` up to global phase `e^{iβ}`), with
   `β = t (θ₁ + θ₂) / 2 - 4π ∈ (0.04π, 1.6π)` and
   `|β - (2√7 - 4)π| ≤ 40 / N + 20 / r` (`(2√7 - 4)π ≈ 1.2915π`).
3. **Exact Condition-1 and Layer-2 quantum vertex-walk search**: `vertexWalk_exact_search` and
   `layer2_exact_search`, combining Lemma 1 with Lemma 3 (`fixed_beta_exact_search`) to achieve
   exact amplitude `1` on any Condition-1 target (in particular `|1, 0⟩` with marked fraction
   `ε₂ = 2 (r₂ / n₁) (1 - r₂ / (n₁ - 1))`) in `O(√(1 / ε))` outer iterations.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

/-! ### 1. Linear Isometry Iteration Helper and Hahn SVD Parameters -/

/-- `t`-fold composition of a unitary equivalence `U : E ≃ₗᵢ[ℂ] E`. -/
@[expose] noncomputable def iterLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) : ℕ → (E ≃ₗᵢ[ℂ] E)
  | 0 => LinearIsometryEquiv.refl ℂ E
  | t + 1 => (iterLinearIsometryEquiv U t).trans U

theorem iterLinearIsometryEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (t : ℕ) (x : E) :
    iterLinearIsometryEquiv U t x = U^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterLinearIsometryEquiv, LinearIsometryEquiv.trans_apply,
      Function.iterate_succ_apply', ih]

/-- First singular-value defect `μ₁ = N / ((N - r)(r + 1))`. -/
noncomputable def vwMu1 (N r : ℕ) : ℝ := (N : ℝ) / (((N : ℝ) - r) * ((r : ℝ) + 1))

/-- Second singular-value defect `μ₂ = 2(N - 1) / ((N - r)(r + 1))`. -/
noncomputable def vwMu2 (N r : ℕ) : ℝ := 2 * ((N : ℝ) - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1))

/-- Exact walk step count `t(r) = max 64 ⌈16 √(r + 1)⌉ = O(√r)` for Lemma 1 (`lem:eedp`). -/
@[expose] noncomputable def vwEedpT (r : ℕ) : ℕ :=
  max 64 (Nat.ceil (16 * Real.sqrt ((r : ℝ) + 1)))

theorem vwEedpT_le (r : ℕ) :
    (vwEedpT r : ℝ) ≤ max (64 : ℝ) (16 * Real.sqrt ((r : ℝ) + 1) + 1) := by
  unfold vwEedpT; rw [Nat.cast_max]; push_cast
  exact max_le_max_left _ (Nat.ceil_lt_add_one (by positivity)).le

/-- Half-sum angle `γ = (θ₁ + θ₂) / 2` for Lemma 1 (`lem:eedp`). -/
noncomputable def vwEedpGamma (N r : ℕ) : ℝ :=
  Real.arccos ((2 * ((N : ℝ) - 1) * Real.cos (8 * Real.pi / (vwEedpT r : ℝ)) -
    (N : ℝ) * Real.cos (10 * Real.pi / (vwEedpT r : ℝ))) / ((N : ℝ) - 2))

/-- Half-difference angle `δ = (θ₁ - θ₂) / 2` for Lemma 1 (`lem:eedp`). -/
noncomputable def vwEedpDelta (N r : ℕ) : ℝ :=
  let t : ℝ := (vwEedpT r : ℝ)
  let X := (2 * ((N : ℝ) - 1) * Real.cos (8 * Real.pi / t) -
    (N : ℝ) * Real.cos (10 * Real.pi / t)) / ((N : ℝ) - 2)
  Real.arccos (X + (Real.cos (10 * Real.pi / t) - Real.cos (8 * Real.pi / t)) /
    (vwMu2 N r - vwMu1 N r))

/-- Walk parameter `θ₁ = γ + δ` for Lemma 1 (`lem:eedp`). -/
noncomputable def vwEedpTheta1 (N r : ℕ) : ℝ := vwEedpGamma N r + vwEedpDelta N r

/-- Walk parameter `θ₂ = γ - δ` for Lemma 1 (`lem:eedp`). -/
noncomputable def vwEedpTheta2 (N r : ℕ) : ℝ := vwEedpGamma N r - vwEedpDelta N r

/-- Effective phase angle `β = t (θ₁ + θ₂) / 2 - 4π = (t γ) mod 2π` for Lemma 1 (`lem:eedp`). -/
noncomputable def vwEedpBeta (N r : ℕ) : ℝ := (vwEedpT r : ℝ) * vwEedpGamma N r - 4 * Real.pi

private noncomputable def hahnCoeff0 (N r : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => Real.sqrt ((N - r) * (N - r - 1) / (N * (N - 1)))
  | ⟨1, _⟩ => Real.sqrt (2 * r * (N - r) / (N * (N - 1)))
  | ⟨2, _⟩ => Real.sqrt (r * (r - 1) / (N * (N - 1)))

private noncomputable def hahnCoeff1 (N r : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => -Real.sqrt (2 * r * (N - r - 1) / (N * (N - 2)))
  | ⟨1, _⟩ => (N - 2 * r) / Real.sqrt (N * (N - 2))
  | ⟨2, _⟩ => Real.sqrt (2 * (N - r) * (r - 1) / (N * (N - 2)))

private noncomputable def hahnCoeff2 (N r : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => Real.sqrt (r * (r - 1) / ((N - 1) * (N - 2)))
  | ⟨1, _⟩ => -Real.sqrt (2 * (r - 1) * (N - r - 1) / ((N - 1) * (N - 2)))
  | ⟨2, _⟩ => Real.sqrt ((N - r) * (N - r - 1) / ((N - 1) * (N - 2)))

private noncomputable def hahnA1 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  ∑ i : Fin 3, (hahnCoeff1 (N : ℝ) (r : ℝ) i : ℂ) • vw5ColA N r i
private noncomputable def hahnB1 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  ∑ i : Fin 3, (hahnCoeff1 (N : ℝ) ((r : ℝ) + 1) i : ℂ) • vw5ColB N r i
private noncomputable def hahnA2 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  ∑ i : Fin 3, (hahnCoeff2 (N : ℝ) (r : ℝ) i : ℂ) • vw5ColA N r i
private noncomputable def hahnB2 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  ∑ i : Fin 3, (hahnCoeff2 (N : ℝ) ((r : ℝ) + 1) i : ℂ) • vw5ColB N r i

private theorem sqrt_eq_mul_sqrt {a b c : ℝ} (ha : 0 ≤ a) (h : a * b = c) :
    Real.sqrt c = Real.sqrt a * Real.sqrt b := by rw [← Real.sqrt_mul ha, h]

private theorem vw5Init_eq_hahnA0 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    vw5Init N r = ∑ i : Fin 3, (hahnCoeff0 (N : ℝ) (r : ℝ) i : ℂ) • vw5ColA N r i := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  have hNr1 : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith only [hNR]
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith only [hrR, hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hrR, hNR]
  have hN1_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by positivity
  have h0 := sqrt_eq_mul_sqrt (by positivity) (show ((N : ℝ) - r) * ((N : ℝ) - r - 1) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) - r - 2) / ((N : ℝ) - r)) =
    ((N : ℝ) - r - 1) * ((N : ℝ) - r - 2) / ((N : ℝ) * ((N : ℝ) - 1)) by
      field_simp [hNr.ne', hN1_ne])
  have h1 := sqrt_eq_mul_sqrt (by positivity) (show ((N : ℝ) - r) * ((N : ℝ) - r - 1) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (2 / ((N : ℝ) - r)) =
    2 * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hNr.ne', hN1_ne])
  have h2 := sqrt_eq_mul_sqrt (by positivity) (show 2 * (r : ℝ) * ((N : ℝ) - r) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) - r - 1) / ((N : ℝ) - r)) =
    2 * (r : ℝ) * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hNr.ne', hN1_ne])
  have h3 := sqrt_eq_mul_sqrt (by positivity) (show 2 * (r : ℝ) * ((N : ℝ) - r) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (1 / ((N : ℝ) - r)) =
    2 * (r : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hNr.ne', hN1_ne])
  ext j; rw [Fin.sum_univ_three]
  fin_cases j <;> simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv, vw5Init_apply,
    vw5Prob_zero, vw5Prob_one, vw5Prob_two, vw5Prob_three, vw5Prob_four, vw5ColA_zero, vw5ColA_one,
    vw5ColA_two, hahnCoeff0, ← Complex.ofReal_mul, h0, h1, h2, h3]

private theorem vw5Init_eq_hahnB0 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    vw5Init N r = ∑ i : Fin 3, (hahnCoeff0 (N : ℝ) ((r : ℝ) + 1) i : ℂ) • vw5ColB N r i := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hrR]
  have hr1m : (0 : ℝ) < (r : ℝ) + 1 - 1 := by linarith only [hrR]
  have hNr1 : (0 : ℝ) < (N : ℝ) - ((r : ℝ) + 1) := by linarith only [hNR]
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith only [hrR, hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hrR, hNR]
  have hN1_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by positivity
  have h0 : ((N : ℝ) - r - 1) * ((N : ℝ) - r - 2) / ((N : ℝ) * ((N : ℝ) - 1)) =
      ((N : ℝ) - ((r : ℝ) + 1)) * ((N : ℝ) - ((r : ℝ) + 1) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    ring
  have h1 := sqrt_eq_mul_sqrt (by positivity) (show 2 * ((r : ℝ) + 1) * ((N : ℝ) - ((r : ℝ) + 1)) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (1 / ((r : ℝ) + 1)) =
    2 * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hr1.ne', hN1_ne]; ring)
  have h2 := sqrt_eq_mul_sqrt (by positivity) (show 2 * ((r : ℝ) + 1) * ((N : ℝ) - ((r : ℝ) + 1)) /
    ((N : ℝ) * ((N : ℝ) - 1)) * ((r : ℝ) / ((r : ℝ) + 1)) =
    2 * (r : ℝ) * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 1)) by
      field_simp [hr1.ne', hN1_ne]; ring)
  have h3 := sqrt_eq_mul_sqrt (by positivity) (show ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (2 / ((r : ℝ) + 1)) =
    2 * (r : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hr1.ne', hN1_ne]; ring)
  have h4 := sqrt_eq_mul_sqrt (by positivity) (show ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) /
    ((N : ℝ) * ((N : ℝ) - 1)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) =
    (r : ℝ) * ((r : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) by field_simp [hr1.ne', hN1_ne]; ring)
  ext j; rw [Fin.sum_univ_three]
  fin_cases j <;> simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv, vw5Init_apply,
    vw5Prob_zero, vw5Prob_one, vw5Prob_two, vw5Prob_three, vw5Prob_four, vw5ColB_zero, vw5ColB_one,
    vw5ColB_two, hahnCoeff0, ← Complex.ofReal_mul, h0, h1, h2, h3, h4]

theorem norm_vw5Init {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    ‖vw5Init N r‖ = 1 := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by nlinarith only [hrR, hNR]
  have hsq : ‖vw5Init N r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    have hp : ∀ i : Fin 5, 0 ≤ vw5Prob N r i := fun i ↦ (vw5Prob_pos hr hN i).le
    simp only [vw5Init_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp _)]
    rw [vw5Prob_zero, vw5Prob_one, vw5Prob_two, vw5Prob_three, vw5Prob_four,
      ← add_div, ← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hN1_ne]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])

private theorem vw5ColA_orthonormal {N r : ℕ} (hN : r + 3 ≤ N) :
    (∀ i : Fin 3, ‖vw5ColA N r i‖ = 1) ∧
    (∀ i j : Fin 3, i ≠ j → ⟪vw5ColA N r i, vw5ColA N r j⟫_ℂ = 0) := by
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  have hNr1 : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith only [hNR]
  have hNr2 : (0 : ℝ) < (N : ℝ) - r - 2 := by linarith only [hNR]
  constructor
  · intro i
    have hsq : ‖vw5ColA N r i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      fin_cases i
      · dsimp only; rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, vw5ColA_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hNr.ne']; ring
      · dsimp only; rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, vw5ColA_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hNr.ne']; ring
      · simp [vw5ColA_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  · intro i j hij; rw [PiLp.inner_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [vw5ColA_zero, vw5ColA_one, vw5ColA_two] at hij ⊢

private theorem vw5ColB_orthonormal {N r : ℕ} (hr : 2 ≤ r) :
    (∀ i : Fin 3, ‖vw5ColB N r i‖ = 1) ∧
    (∀ i j : Fin 3, i ≠ j → ⟪vw5ColB N r i, vw5ColB N r j⟫_ℂ = 0) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  constructor
  · intro i
    have hsq : ‖vw5ColB N r i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      fin_cases i
      · simp [vw5ColB_zero]
      · dsimp only; rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, vw5ColB_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hr1.ne']; ring
      · dsimp only; rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, vw5ColB_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_add]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hr1.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  · intro i j hij; rw [PiLp.inner_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [vw5ColB_zero, vw5ColB_one, vw5ColB_two] at hij ⊢

private theorem hahnCoeff_ortho {N r : ℝ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    (∑ i : Fin 3, hahnCoeff0 N r i * hahnCoeff0 N r i = 1) ∧
    (∑ i : Fin 3, hahnCoeff1 N r i * hahnCoeff1 N r i = 1) ∧
    (∑ i : Fin 3, hahnCoeff2 N r i * hahnCoeff2 N r i = 1) ∧
    (∑ i : Fin 3, hahnCoeff0 N r i * hahnCoeff1 N r i = 0) ∧
    (∑ i : Fin 3, hahnCoeff0 N r i * hahnCoeff2 N r i = 0) ∧
    (∑ i : Fin 3, hahnCoeff1 N r i * hahnCoeff2 N r i = 0) := by
  have hN0 : 0 < N := by linarith only [hr, hN]
  have hN1 : 0 < N - 1 := by linarith only [hr, hN]
  have hN2 : 0 < N - 2 := by linarith only [hr, hN]
  have hr1 : 0 < r - 1 := by linarith only [hr]
  have hNr : 0 < N - r := by linarith only [hN]
  have hNr1 : 0 < N - r - 1 := by linarith only [hN]
  simp only [Fin.sum_univ_three, hahnCoeff0, hahnCoeff1, hahnCoeff2]
  have hfac : ∀ a b : ℝ, 0 ≤ a → Real.sqrt (a ^ 2 * b) = a * Real.sqrt b := fun a b ha ↦ by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]; field_simp [hN0.ne', hN1.ne']; ring
  · rw [neg_mul_neg, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; field_simp [hN0.ne', hN2.ne']; ring
  · rw [neg_mul_neg, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]; field_simp [hN1.ne', hN2.ne']; ring
  · rw [mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have ht0 : (N - r) * (N - r - 1) / (N * (N - 1)) * (2 * r * (N - r - 1) / (N * (N - 2))) =
        ((N - r - 1) / N) ^ 2 * (2 * r * (N - r) / ((N - 1) * (N - 2))) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    have ht1 : Real.sqrt (2 * r * (N - r) / (N * (N - 1))) *
        ((N - 2 * r) / Real.sqrt (N * (N - 2))) =
        ((N - 2 * r) / N) * Real.sqrt (2 * r * (N - r) / ((N - 1) * (N - 2))) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_mul hN0.le, Real.sqrt_mul hN0.le, Real.sqrt_mul hN1.le]
      have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
      field_simp [(Real.sqrt_pos.mpr hN0).ne', (Real.sqrt_pos.mpr hN1).ne',
        (Real.sqrt_pos.mpr hN2).ne']
      rw [hsqN]
    have ht2 : r * (r - 1) / (N * (N - 1)) * (2 * (N - r) * (r - 1) / (N * (N - 2))) =
        ((r - 1) / N) ^ 2 * (2 * r * (N - r) / ((N - 1) * (N - 2))) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    rw [ht0, ht2, hfac _ _ (by positivity), hfac _ _ (by positivity), ht1]; ring
  · rw [mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    have h1 : (N - r) * (N - r - 1) / (N * (N - 1)) * (r * (r - 1) / ((N - 1) * (N - 2))) =
        r * (r - 1) * (N - r) * (N - r - 1) / (N * (N - 1) ^ 2 * (N - 2)) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    have h2 : 2 * r * (N - r) / (N * (N - 1)) * (2 * (r - 1) * (N - r - 1) / ((N - 1) * (N - 2))) =
        2 ^ 2 * (r * (r - 1) * (N - r) * (N - r - 1) / (N * (N - 1) ^ 2 * (N - 2))) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    have h3 : r * (r - 1) / (N * (N - 1)) * ((N - r) * (N - r - 1) / ((N - 1) * (N - 2))) =
        r * (r - 1) * (N - r) * (N - r - 1) / (N * (N - 1) ^ 2 * (N - 2)) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    rw [h1, h2, h3, hfac _ _ (by norm_num)]; ring
  · rw [neg_mul, mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have ht0 : 2 * r * (N - r - 1) / (N * (N - 2)) * (r * (r - 1) / ((N - 1) * (N - 2))) =
        (r / (N - 2)) ^ 2 * (2 * (r - 1) * (N - r - 1) / (N * (N - 1))) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    have ht1 : (N - 2 * r) / Real.sqrt (N * (N - 2)) *
        Real.sqrt (2 * (r - 1) * (N - r - 1) / ((N - 1) * (N - 2))) =
        ((N - 2 * r) / (N - 2)) * Real.sqrt (2 * (r - 1) * (N - r - 1) / (N * (N - 1))) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_mul hN0.le, Real.sqrt_mul hN1.le, Real.sqrt_mul hN0.le]
      have hsqN2 : Real.sqrt (N - 2) ^ 2 = N - 2 := Real.sq_sqrt hN2.le
      field_simp [(Real.sqrt_pos.mpr hN0).ne', (Real.sqrt_pos.mpr hN1).ne',
        (Real.sqrt_pos.mpr hN2).ne']
      rw [hsqN2]
    have ht2 : 2 * (N - r) * (r - 1) / (N * (N - 2)) *
        ((N - r) * (N - r - 1) / ((N - 1) * (N - 2))) =
        ((N - r) / (N - 2)) ^ 2 * (2 * (r - 1) * (N - r - 1) / (N * (N - 1))) := by
      field_simp [hN0.ne', hN1.ne', hN2.ne']
    rw [ht0, ht2, hfac _ _ (by positivity), hfac _ _ (by positivity), ht1]
    field_simp [hN2.ne']; ring

private theorem hahn_orth_init {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    ⟪vw5Init N r, hahnA1 N r⟫_ℂ = 0 ∧ ⟪vw5Init N r, hahnA2 N r⟫_ℂ = 0 ∧
    ⟪vw5Init N r, hahnB1 N r⟫_ℂ = 0 ∧ ⟪vw5Init N r, hahnB2 N r⟫_ℂ = 0 := by
  have hinner3 : ∀ (e : Fin 3 → EuclideanSpace ℂ (Fin 5)),
      (∀ i, ‖e i‖ = 1) → (∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0) →
      ∀ (a b : Fin 3 → ℝ),
        ⟪∑ i : Fin 3, (a i : ℂ) • e i, ∑ j : Fin 3, (b j : ℂ) • e j⟫_ℂ =
          ((∑ i : Fin 3, a i * b i : ℝ) : ℂ) := by
    intro e hn ho a b
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hn i]
      simp [Complex.conj_ofReal]
    · intro j _ hji; rw [inner_smul_left, inner_smul_right, ho i j hji.symm]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hoA := hahnCoeff_ortho (N := (N : ℝ)) (r := (r : ℝ)) (by exact_mod_cast hr)
    (by exact_mod_cast (by omega : r + 2 ≤ N))
  have hoB := hahnCoeff_ortho (N := (N : ℝ)) (r := (r : ℝ) + 1)
    (by exact_mod_cast (by omega : 2 ≤ r + 1)) (by exact_mod_cast (by omega : r + 1 + 2 ≤ N))
  have hCA := vw5ColA_orthonormal (N := N) (r := r) hN
  have hCB := vw5ColB_orthonormal (N := N) (r := r) hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vw5Init_eq_hahnA0 hr hN, hahnA1, hinner3 _ hCA.1 hCA.2, hoA.2.2.2.1, Complex.ofReal_zero]
  · rw [vw5Init_eq_hahnA0 hr hN, hahnA2, hinner3 _ hCA.1 hCA.2, hoA.2.2.2.2.1, Complex.ofReal_zero]
  · rw [vw5Init_eq_hahnB0 hr hN, hahnB1, hinner3 _ hCB.1 hCB.2, hoB.2.2.2.1, Complex.ofReal_zero]
  · rw [vw5Init_eq_hahnB0 hr hN, hahnB2, hinner3 _ hCB.1 hCB.2, hoB.2.2.2.2.1, Complex.ofReal_zero]

private theorem hahn_svd_equations {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    let σ₁ : ℝ := Real.sqrt (1 - vwMu1 N r)
    let σ₂ : ℝ := Real.sqrt (1 - vwMu2 N r)
    (vw5SubA N r).starProjection (hahnB1 N r) = (σ₁ : ℂ) • hahnA1 N r ∧
    (vw5SubB N r).starProjection (hahnA1 N r) = (σ₁ : ℂ) • hahnB1 N r ∧
    (vw5SubA N r).starProjection (hahnB2 N r) = (σ₂ : ℂ) • hahnA2 N r ∧
    (vw5SubB N r).starProjection (hahnA2 N r) = (σ₂ : ℂ) • hahnB2 N r := by
  intro σ₁ σ₂
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  have hNr1 : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith only [hNR]
  have hNr2 : (0 : ℝ) < (N : ℝ) - r - 2 := by linarith only [hNR]
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith only [hrR, hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hrR, hNR]
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith only [hrR, hNR]
  have hσ₁ : σ₁ = Real.sqrt ((r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1))) := by
    simp only [σ₁, vwMu1]; congr 1; field_simp [hNr.ne', hr1.ne']; ring
  have hσ₂ : σ₂ =
      Real.sqrt (((r : ℝ) - 1) * ((N : ℝ) - r - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1))) := by
    simp only [σ₂, vwMu2]; congr 1; field_simp [hNr.ne', hr1.ne']; ring
  let D : Fin 3 → Fin 3 → ℝ := fun i k ↦
    match i.1, k.1 with
    | 0, 0 => Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r))
    | 0, 1 => Real.sqrt (2 / (((N : ℝ) - r) * ((r : ℝ) + 1)))
    | 1, 1 => Real.sqrt ((r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)))
    | 1, 2 => Real.sqrt (2 / (((N : ℝ) - r) * ((r : ℝ) + 1)))
    | 2, 2 => Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1))
    | _, _ => 0
  have hD : ∀ (i k : Fin 3), ⟪vw5ColA N r i, vw5ColB N r k⟫_ℂ = (D i k : ℂ) := by
    have hd01 := (sqrt_eq_mul_sqrt (by positivity) (show (1 / ((r : ℝ) + 1)) * (2 / ((N : ℝ) - r)) =
      2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) by field_simp [hNr.ne', hr1.ne'])).symm
    have hd11 := (sqrt_eq_mul_sqrt (by positivity) (show ((r : ℝ) / ((r : ℝ) + 1)) *
      (((N : ℝ) - r - 1) / ((N : ℝ) - r)) =
      (r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) by
        field_simp [hNr.ne', hr1.ne'])).symm
    have hd12 := (sqrt_eq_mul_sqrt (by positivity) (show (2 / ((r : ℝ) + 1)) * (1 / ((N : ℝ) - r)) =
      2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) by field_simp [hNr.ne', hr1.ne'])).symm
    intro i k; rw [PiLp.inner_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases k <;>
      simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv, vw5ColA_zero, vw5ColA_one,
        vw5ColA_two, vw5ColB_zero, vw5ColB_one, vw5ColB_two, D,
        RCLike.inner_apply, ← Complex.ofReal_mul, hd01, hd11, hd12]
  have hD' : ∀ (k i : Fin 3), ⟪vw5ColB N r k, vw5ColA N r i⟫_ℂ = (D i k : ℂ) :=
    fun k i ↦ by rw [← inner_conj_symm, hD i k, Complex.conj_ofReal]
  have hAB : ∀ (cA cB : Fin 3 → ℝ) (σ : ℝ),
      (∀ i : Fin 3, ∑ k : Fin 3, D i k * cB k = σ * cA i) →
      (vw5SubA N r).starProjection (∑ k : Fin 3, (cB k : ℂ) • vw5ColB N r k) =
        (σ : ℂ) • (∑ i : Fin 3, (cA i : ℂ) • vw5ColA N r i) := by
    intro cA cB σ hEq; rw [vw5SubA_proj hN, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, smul_smul]; congr 1; simp_rw [inner_smul_right, hD i]
    have hC : ((∑ k : Fin 3, D i k * cB k : ℝ) : ℂ) = ((σ * cA i : ℝ) : ℂ) := by
      exact_mod_cast hEq i
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using hC
  have hBA : ∀ (cA cB : Fin 3 → ℝ) (σ : ℝ),
      (∀ k : Fin 3, ∑ i : Fin 3, D i k * cA i = σ * cB k) →
      (vw5SubB N r).starProjection (∑ i : Fin 3, (cA i : ℂ) • vw5ColA N r i) =
        (σ : ℂ) • (∑ k : Fin 3, (cB k : ℂ) • vw5ColB N r k) := by
    intro cA cB σ hEq; rw [vw5SubB_proj hr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, smul_smul]; congr 1; simp_rw [inner_smul_right, hD' k]
    have hC : ((∑ i : Fin 3, D i k * cA i : ℝ) : ℂ) = ((σ * cB k : ℝ) : ℂ) := by
      exact_mod_cast hEq k
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using hC
  have hsmul : ∀ {x y a b : ℝ}, 0 ≤ x → 0 ≤ a → x * y = a ^ 2 * b →
      Real.sqrt x * Real.sqrt y = a * Real.sqrt b := fun {x y a b} hx ha h ↦ by
    rw [← Real.sqrt_mul hx, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hsmul_neg : ∀ {x y a b : ℝ}, 0 ≤ x → 0 ≤ a → x * y = a ^ 2 * b →
      Real.sqrt x * (-Real.sqrt y) = -a * Real.sqrt b := fun hx ha h ↦ by
    rw [mul_neg, hsmul hx ha h, neg_mul]
  have hB1 : Real.sqrt (2 / (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) =
      Real.sqrt (2 / (((N : ℝ) - r) * ((r : ℝ) + 1))) / Real.sqrt ((N : ℝ) * ((N : ℝ) - 2)) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; rw [div_div]; ring
  have hB2 : Real.sqrt ((r : ℝ) * ((N : ℝ) - r - 1) /
      (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) =
      Real.sqrt ((r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1))) /
      Real.sqrt ((N : ℝ) * ((N : ℝ) - 2)) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; rw [div_div]; ring
  refine ⟨hAB _ _ σ₁ ?_, hBA _ _ σ₁ ?_, hAB _ _ σ₂ ?_, hBA _ _ σ₂ ?_⟩
  · intro i; fin_cases i <;>
      simp only [Fin.sum_univ_three, D, hahnCoeff1, hσ₁, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, add_zero, zero_add]
    · have ht1 := hsmul_neg (by positivity) (by positivity : 0 ≤ ((N : ℝ) - r - 2) * ((r : ℝ) + 1))
        (show ((N : ℝ) - r - 2) / ((N : ℝ) - r) * (2 * ((r : ℝ) + 1) *
            ((N : ℝ) - ((r : ℝ) + 1) - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          (((N : ℝ) - r - 2) * ((r : ℝ) + 1)) ^ 2 *
            (2 / (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne']; ring)
      have hrhs := hsmul_neg (by positivity) (by positivity : 0 ≤ (r : ℝ) * ((N : ℝ) - r - 1))
        (show (r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * (r : ℝ) * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          ((r : ℝ) * ((N : ℝ) - r - 1)) ^ 2 *
            (2 / (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne'])
      rw [ht1, hrhs, hB1]; ring
    · have ht2 := hsmul (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) * (2 * ((N : ℝ) - ((r : ℝ) + 1)) *
            ((r : ℝ) + 1 - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          (2 : ℝ) ^ 2 * ((r : ℝ) * ((N : ℝ) - r - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne']; ring)
      rw [ht2, hB2]; ring
    · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne']; ring
  · intro k; fin_cases k <;>
      simp only [Fin.sum_univ_three, D, hahnCoeff1, hσ₁, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, add_zero, zero_add]
    · rw [mul_neg, mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2; field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne']; ring
    · have ht1 := hsmul_neg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * (r : ℝ) * ((N : ℝ) - r - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          (2 : ℝ) ^ 2 * ((r : ℝ) * ((N : ℝ) - r - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne'])
      rw [ht1, hB2]; ring
    · have ht2 := hsmul (by positivity) (by positivity : 0 ≤ ((N : ℝ) - r) * ((r : ℝ) - 1))
        (show ((r : ℝ) - 1) / ((r : ℝ) + 1) *
            (2 * ((N : ℝ) - r) * ((r : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          (((N : ℝ) - r) * ((r : ℝ) - 1)) ^ 2 *
            (2 / (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne'])
      have hrhs := hsmul (by positivity) (by positivity : 0 ≤ (r : ℝ) * ((N : ℝ) - r - 1))
        (show (r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((N : ℝ) - ((r : ℝ) + 1)) * ((r : ℝ) + 1 - 1) / ((N : ℝ) * ((N : ℝ) - 2))) =
          ((r : ℝ) * ((N : ℝ) - r - 1)) ^ 2 *
            (2 / (((N : ℝ) - r) * ((r : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN0.ne', hN2.ne']; ring)
      rw [ht2, hrhs, hB1]; ring
  · intro i; fin_cases i <;>
      simp only [Fin.sum_univ_three, D, hahnCoeff2, hσ₂, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, add_zero, zero_add]
    · have ht1 := hsmul (by positivity) (by positivity : 0 ≤ (r : ℝ) + 1)
        (show ((N : ℝ) - r - 2) / ((N : ℝ) - r) * (((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) /
            (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      have ht2 := hsmul_neg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) * (2 * ((r : ℝ) + 1 - 1) *
            ((N : ℝ) - ((r : ℝ) + 1) - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          (2 : ℝ) ^ 2 * ((r : ℝ) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      have hrhs := hsmul (by positivity) (by positivity : 0 ≤ (r : ℝ) - 1)
        (show ((r : ℝ) - 1) * ((N : ℝ) - r - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            ((r : ℝ) * ((r : ℝ) - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((r : ℝ) - 1) ^ 2 * ((r : ℝ) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      rw [ht1, ht2, hrhs]; ring
    · have ht1 := hsmul_neg (by positivity) (by positivity : 0 ≤ (r : ℝ))
        (show (r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((r : ℝ) + 1 - 1) * ((N : ℝ) - ((r : ℝ) + 1) - 1) /
              (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          (r : ℝ) ^ 2 * (2 * ((N : ℝ) - r - 1) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      have ht2 := hsmul (by positivity) zero_le_one
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) * (((N : ℝ) - ((r : ℝ) + 1)) *
            ((N : ℝ) - ((r : ℝ) + 1) - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          (1 : ℝ) ^ 2 * (2 * ((N : ℝ) - r - 1) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      have hrhs := hsmul_neg (by positivity) (by positivity : 0 ≤ (r : ℝ) - 1)
        (show ((r : ℝ) - 1) * ((N : ℝ) - r - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((r : ℝ) - 1) * ((N : ℝ) - r - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((r : ℝ) - 1) ^ 2 * (2 * ((N : ℝ) - r - 1) * ((N : ℝ) - r - 2) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      rw [ht1, ht2, hrhs]; ring
    · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring
  · intro k; fin_cases k <;>
      simp only [Fin.sum_univ_three, D, hahnCoeff2, hσ₂, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, add_zero, zero_add]
    · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring
    · have ht1 := hsmul (by positivity) zero_le_one
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            ((r : ℝ) * ((r : ℝ) - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          (1 : ℝ) ^ 2 * (2 * (r : ℝ) * ((r : ℝ) - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      have ht2 := hsmul_neg (by positivity) (by positivity : 0 ≤ (N : ℝ) - r - 1)
        (show (r : ℝ) * ((N : ℝ) - r - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((r : ℝ) - 1) * ((N : ℝ) - r - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((N : ℝ) - r - 1) ^ 2 * (2 * (r : ℝ) * ((r : ℝ) - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      have hrhs := hsmul_neg (by positivity) (by positivity : 0 ≤ (N : ℝ) - r - 2)
        (show ((r : ℝ) - 1) * ((N : ℝ) - r - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((r : ℝ) + 1 - 1) * ((N : ℝ) - ((r : ℝ) + 1) - 1) /
              (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((N : ℝ) - r - 2) ^ 2 * (2 * (r : ℝ) * ((r : ℝ) - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      rw [ht1, ht2, hrhs]; ring
    · have ht1 := hsmul_neg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (2 * ((r : ℝ) - 1) * ((N : ℝ) - r - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          (2 : ℝ) ^ 2 * (((r : ℝ) - 1) * ((N : ℝ) - r - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      have ht2 := hsmul (by positivity) (by positivity : 0 ≤ (N : ℝ) - r)
        (show ((r : ℝ) - 1) / ((r : ℝ) + 1) *
            (((N : ℝ) - r) * ((N : ℝ) - r - 1) / (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((N : ℝ) - r) ^ 2 * (((r : ℝ) - 1) * ((N : ℝ) - r - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne'])
      have hrhs := hsmul (by positivity) (by positivity : 0 ≤ (N : ℝ) - r - 2)
        (show ((r : ℝ) - 1) * ((N : ℝ) - r - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) *
            (((N : ℝ) - ((r : ℝ) + 1)) * ((N : ℝ) - ((r : ℝ) + 1) - 1) /
              (((N : ℝ) - 1) * ((N : ℝ) - 2))) =
          ((N : ℝ) - r - 2) ^ 2 * (((r : ℝ) - 1) * ((N : ℝ) - r - 1) /
            (((N : ℝ) - r) * ((r : ℝ) + 1) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) by
          field_simp [hNr.ne', hr1.ne', hN1.ne', hN2.ne']; ring)
      rw [ht1, ht2, hrhs]; ring

private theorem hahn_span_top {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    Submodule.span ℂ ({vw5Init N r, hahnA1 N r, hahnA2 N r, hahnB1 N r, hahnB2 N r} :
      Set (EuclideanSpace ℂ (Fin 5))) = ⊤ := by
  set S : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) :=
    Submodule.span ℂ ({vw5Init N r, hahnA1 N r, hahnA2 N r, hahnB1 N r, hahnB2 N r} :
      Set (EuclideanSpace ℂ (Fin 5)))
  have hmem0 : vw5Init N r ∈ S := Submodule.subset_span (by simp)
  have hmemA1 : hahnA1 N r ∈ S := Submodule.subset_span (by simp)
  have hmemA2 : hahnA2 N r ∈ S := Submodule.subset_span (by simp)
  have hmemB1 : hahnB1 N r ∈ S := Submodule.subset_span (by simp)
  have hmemB2 : hahnB2 N r ∈ S := Submodule.subset_span (by simp)
  have horth3 : ∀ (e : Fin 3 → EuclideanSpace ℂ (Fin 5)) (N' r' : ℝ), 2 ≤ r' → r' + 2 ≤ N' →
      (∑ i : Fin 3, (hahnCoeff0 N' r' i : ℂ) • e i) ∈ S →
      (∑ i : Fin 3, (hahnCoeff1 N' r' i : ℂ) • e i) ∈ S →
      (∑ i : Fin 3, (hahnCoeff2 N' r' i : ℂ) • e i) ∈ S → ∀ j : Fin 3, e j ∈ S := by
    intro e N' r' hr' hN' h0 h1 h2 j; have ho := hahnCoeff_ortho hr' hN'
    let Q : Matrix (Fin 3) (Fin 3) ℝ := fun m i ↦ match m.1 with
      | 0 => hahnCoeff0 N' r' i | 1 => hahnCoeff1 N' r' i | _ => hahnCoeff2 N' r' i
    have hQQ : Q * Q.transpose = 1 := by
      ext m n; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.transpose_apply]
      fin_cases m <;> fin_cases n <;> simp only [Q, ↓reduceIte, Fin.mk.injEq] <;>
        first | exact ho.1 | exact ho.2.1 | exact ho.2.2.1 | exact ho.2.2.2.1 |
          exact ho.2.2.2.2.1 | exact ho.2.2.2.2.2 | simpa [mul_comm] using ho.2.2.2.1 |
          simpa [mul_comm] using ho.2.2.2.2.1 | simpa [mul_comm] using ho.2.2.2.2.2
    have hQtQ : Q.transpose * Q = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hQQ
    have hcomb : (hahnCoeff0 N' r' j : ℂ) • (∑ i : Fin 3, (hahnCoeff0 N' r' i : ℂ) • e i) +
        (hahnCoeff1 N' r' j : ℂ) • (∑ i : Fin 3, (hahnCoeff1 N' r' i : ℂ) • e i) +
        (hahnCoeff2 N' r' j : ℂ) • (∑ i : Fin 3, (hahnCoeff2 N' r' i : ℂ) • e i) = e j := by
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
      rw [Finset.sum_eq_single j]
      · have hjj := congrFun (congrFun hQtQ j) j
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at hjj
        simp only [Q, Fin.val_zero, Fin.val_one, Fin.val_two] at hjj
        rw [show (hahnCoeff0 N' r' j : ℂ) * (hahnCoeff0 N' r' j : ℂ) +
            (hahnCoeff1 N' r' j : ℂ) * (hahnCoeff1 N' r' j : ℂ) +
            (hahnCoeff2 N' r' j : ℂ) * (hahnCoeff2 N' r' j : ℂ) = 1 by exact_mod_cast hjj, one_smul]
      · intro i _ hij
        have hji := congrFun (congrFun hQtQ j) i
        rw [Matrix.mul_apply, Matrix.one_apply_ne hij.symm, Fin.sum_univ_three] at hji
        simp only [Q, Fin.val_zero, Fin.val_one, Fin.val_two] at hji
        rw [show (hahnCoeff0 N' r' j : ℂ) * (hahnCoeff0 N' r' i : ℂ) +
            (hahnCoeff1 N' r' j : ℂ) * (hahnCoeff1 N' r' i : ℂ) +
            (hahnCoeff2 N' r' j : ℂ) * (hahnCoeff2 N' r' i : ℂ) = 0 by exact_mod_cast hji,
          zero_smul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hcomb]; exact S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)) (S.smul_mem _ h2)
  have hColA := horth3 (vw5ColA N r) (N : ℝ) (r : ℝ) (by exact_mod_cast hr)
    (by exact_mod_cast (by omega : r + 2 ≤ N)) (vw5Init_eq_hahnA0 hr hN ▸ hmem0) hmemA1 hmemA2
  have hColB := horth3 (vw5ColB N r) (N : ℝ) ((r : ℝ) + 1)
    (by exact_mod_cast (by omega : 2 ≤ r + 1)) (by exact_mod_cast (by omega : r + 1 + 2 ≤ N))
    (vw5Init_eq_hahnB0 hr hN ▸ hmem0) hmemB1 hmemB2
  have hNr_pos : (0 : ℝ) < (N : ℝ) - r := by
    have : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith only [this]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have he0 : EuclideanSpace.single (0 : Fin 5) (1 : ℂ) ∈ S := by
    convert hColB 0 using 1; ext i; fin_cases i <;> simp [vw5ColB_zero, EuclideanSpace.single]
  have he4 : EuclideanSpace.single (4 : Fin 5) (1 : ℂ) ∈ S := by
    convert hColA 2 using 1; ext i; fin_cases i <;> simp [vw5ColA_two, EuclideanSpace.single]
  have he1 : EuclideanSpace.single (1 : Fin 5) (1 : ℂ) ∈ S := by
    set c : ℂ := ((Real.sqrt (2 / ((N : ℝ) - r)) : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    convert S.smul_mem c⁻¹ (S.sub_mem (hColA 0)
      (S.smul_mem ((Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℝ) : ℂ) he0)) using 1
    ext i; fin_cases i <;> simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv,
      vw5ColA_zero, EuclideanSpace.single, c, inv_mul_cancel₀ hc]
  have he2 : EuclideanSpace.single (2 : Fin 5) (1 : ℂ) ∈ S := by
    set c : ℂ := ((Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    convert S.smul_mem c⁻¹ (S.sub_mem (hColB 1)
      (S.smul_mem ((Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ) he1)) using 1
    ext i; fin_cases i <;> simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv,
      vw5ColB_one, EuclideanSpace.single, c, inv_mul_cancel₀ hc]
  have he3 : EuclideanSpace.single (3 : Fin 5) (1 : ℂ) ∈ S := by
    set c : ℂ := ((Real.sqrt (1 / ((N : ℝ) - r)) : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    convert S.smul_mem c⁻¹ (S.sub_mem (hColA 1)
      (S.smul_mem ((Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℝ) : ℂ) he2)) using 1
    ext i; fin_cases i <;> simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv,
      vw5ColA_one, EuclideanSpace.single, c, inv_mul_cancel₀ hc]
  rw [eq_top_iff]; intro v _
  have hv : v = ∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j; simp [eucl_sum_apply, EuclideanSpace.single]
  rw [hv]; refine S.sum_mem fun i _ ↦ S.smul_mem (v i) ?_
  fin_cases i <;> assumption

/-! ### 2. Parameter Bounds, Quantitative Limit, and Lemma 1 (`lem:eedp`) -/

private theorem one_sub_cos_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 := one_sub_cos_eq_two_sin_sq x
  have hsin_le : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith only [hx0])
  have hsin_nn : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx0])
      (by linarith only [hx1, Real.pi_gt_three])
  constructor
  · by_cases hx : x = 0
    · subst hx; simp
    · have hge := (Real.sin_gt_sub_cube (by positivity : 0 < x / 2)).le
      have hsq1 : (x / 2) ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      have hge0 : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith only [hx0, hsq1]
      have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
        pow_le_pow_left₀ hge0 hge 2
      have h6 : 0 ≤ (x / 2) ^ 6 := by positivity
      nlinarith only [h1, hsq, h6]
  · nlinarith only [h1, hsin_le, hsin_nn]

/-- Parameter validity and angle bounds for Lemma 1 (`lem:eedp`):
`cos γ = X`, `cos δ = Z`, and `β ∈ (0.04π, 1.6π) ⊆ (0, 2π)`. -/
theorem vwEedp_param_bounds {N r : ℕ} (hN10 : 10 ≤ N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    let t : ℝ := (vwEedpT r : ℝ)
    let ω₁ : ℝ := 8 * Real.pi / t
    let ω₂ : ℝ := 10 * Real.pi / t
    let X : ℝ := (2 * ((N : ℝ) - 1) * Real.cos ω₁ - (N : ℝ) * Real.cos ω₂) / ((N : ℝ) - 2)
    let Z : ℝ := X + (Real.cos ω₂ - Real.cos ω₁) / (vwMu2 N r - vwMu1 N r)
    Real.cos (vwEedpGamma N r) = X ∧
    Real.cos (vwEedpDelta N r) = Z ∧
    0.04 * Real.pi < vwEedpBeta N r ∧ vwEedpBeta N r < 1.6 * Real.pi := by
  intro t ω₁ ω₂ X Z
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht64 : (64 : ℝ) ≤ t := by
    dsimp only [t, vwEedpT]; exact_mod_cast le_max_left 64 _
  have ht_ge : 16 * Real.sqrt ((r : ℝ) + 1) ≤ t :=
    le_trans (Nat.le_ceil _) (by
      dsimp only [t, vwEedpT]; exact_mod_cast le_max_right 64 _)
  have ht2_ge : 256 * ((r : ℝ) + 1) ≤ t ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq]
  have ht2_4096 : (4096 : ℝ) ≤ t ^ 2 := by nlinarith only [ht64]
  have hNR10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNsub : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hω₁_pos : 0 < ω₁ := by positivity
  have hω₁_le : ω₁ ≤ 2 / 5 := by
    rw [show ω₁ = 8 * Real.pi / t from rfl, div_le_iff₀ (by linarith only [ht64])]
    linarith only [ht64, hpi_hi]
  have hω₂_pos : 0 < ω₂ := by positivity
  have hω₂_le : ω₂ ≤ 1 / 2 := by
    rw [show ω₂ = 10 * Real.pi / t from rfl, div_le_iff₀ (by linarith only [ht64])]
    linarith only [ht64, hpi_hi]
  have hb1 := one_sub_cos_bounds hω₁_pos.le (by linarith only [hω₁_le])
  have hb2 := one_sub_cos_bounds hω₂_pos.le (by linarith only [hω₂_le])
  set u₁ := 1 - Real.cos ω₁; set u₂ := 1 - Real.cos ω₂
  have hω₁_sq : ω₁ ^ 2 = 64 * Real.pi ^ 2 / t ^ 2 := by simp only [ω₁]; ring
  have hω₂_sq : ω₂ ^ 2 = 100 * Real.pi ^ 2 / t ^ 2 := by simp only [ω₂]; ring
  have hu₁_lo : 31.5 * Real.pi ^ 2 / t ^ 2 ≤ u₁ := by
    have h4 : ω₁ ^ 4 ≤ (4 / 25 : ℝ) * ω₁ ^ 2 := by
      have hsq : ω₁ ^ 2 ≤ 4 / 25 := by nlinarith only [hω₁_pos, hω₁_le]
      nlinarith only [hsq, sq_nonneg ω₁]
    have : 31.5 * Real.pi ^ 2 / t ^ 2 ≤ ω₁ ^ 2 / 2 - (4 / 25 : ℝ) * ω₁ ^ 2 / 24 := by
      rw [hω₁_sq]; field_simp [(by linarith only [ht64] : t ≠ 0)]
      nlinarith only [sq_nonneg Real.pi]
    linarith only [hb1.1, h4, this]
  have hu₁_hi : u₁ ≤ 32 * Real.pi ^ 2 / t ^ 2 := by
    have h := hb1.2; rw [hω₁_sq] at h
    have heq : 64 * Real.pi ^ 2 / t ^ 2 / 2 = 32 * Real.pi ^ 2 / t ^ 2 := by ring
    linarith only [h, heq]
  have hu₂_lo : 48.5 * Real.pi ^ 2 / t ^ 2 ≤ u₂ := by
    have h4 : ω₂ ^ 4 ≤ (1 / 4 : ℝ) * ω₂ ^ 2 := by
      have hsq : ω₂ ^ 2 ≤ 1 / 4 := by nlinarith only [hω₂_pos, hω₂_le]
      nlinarith only [hsq, sq_nonneg ω₂]
    have : 48.5 * Real.pi ^ 2 / t ^ 2 ≤ ω₂ ^ 2 / 2 - (1 / 4 : ℝ) * ω₂ ^ 2 / 24 := by
      rw [hω₂_sq]; field_simp [(by linarith only [ht64] : t ≠ 0)]
      nlinarith only [sq_nonneg Real.pi]
    linarith only [hb2.1, h4, this]
  have hu₂_hi : u₂ ≤ 50 * Real.pi ^ 2 / t ^ 2 := by
    have h := hb2.2; rw [hω₂_sq] at h
    have heq : 100 * Real.pi ^ 2 / t ^ 2 / 2 = 50 * Real.pi ^ 2 / t ^ 2 := by ring
    linarith only [h, heq]
  have h1X_eq : 1 - X = (2 * ((N : ℝ) - 1) * u₁ - (N : ℝ) * u₂) / ((N : ℝ) - 2) := by
    simp only [X, u₁, u₂]; field_simp [(by linarith only [hNR10] : (N : ℝ) - 2 ≠ 0)]; ring
  have hpi_t : 0 < Real.pi ^ 2 / t ^ 2 := by positivity
  have h1X_lo : 8.3 * Real.pi ^ 2 / t ^ 2 ≤ 1 - X := by
    rw [h1X_eq, le_div_iff₀ (by linarith only [hNR10])]
    have hmul1 : 2 * ((N : ℝ) - 1) * (31.5 * Real.pi ^ 2 / t ^ 2) ≤ 2 * ((N : ℝ) - 1) * u₁ :=
      mul_le_mul_of_nonneg_left hu₁_lo (by linarith only [hNR10])
    have hmul2 : (N : ℝ) * u₂ ≤ (N : ℝ) * (50 * Real.pi ^ 2 / t ^ 2) :=
      mul_le_mul_of_nonneg_left hu₂_hi (by linarith only [hNR10])
    have hstep := mul_le_mul_of_nonneg_right
      (by linarith only [hNR10] : 8.3 * ((N : ℝ) - 2) ≤ 2 * ((N : ℝ) - 1) * 31.5 - (N : ℝ) * 50)
      hpi_t.le
    linarith only [hmul1, hmul2, hstep,
      show 8.3 * Real.pi ^ 2 / t ^ 2 * ((N : ℝ) - 2) =
        8.3 * ((N : ℝ) - 2) * (Real.pi ^ 2 / t ^ 2) by ring,
      show (2 * ((N : ℝ) - 1) * 31.5 - (N : ℝ) * 50) * (Real.pi ^ 2 / t ^ 2) =
        2 * ((N : ℝ) - 1) * (31.5 * Real.pi ^ 2 / t ^ 2) -
          (N : ℝ) * (50 * Real.pi ^ 2 / t ^ 2) by ring]
  have h1X_hi : 1 - X ≤ 15.5 * Real.pi ^ 2 / t ^ 2 := by
    rw [h1X_eq, div_le_iff₀ (by linarith only [hNR10])]
    have hmul1 : 2 * ((N : ℝ) - 1) * u₁ ≤ 2 * ((N : ℝ) - 1) * (32 * Real.pi ^ 2 / t ^ 2) :=
      mul_le_mul_of_nonneg_left hu₁_hi (by linarith only [hNR10])
    have hmul2 : (N : ℝ) * (48.5 * Real.pi ^ 2 / t ^ 2) ≤ (N : ℝ) * u₂ :=
      mul_le_mul_of_nonneg_left hu₂_lo (by linarith only [hNR10])
    have hstep := mul_le_mul_of_nonneg_right
      (by linarith only [hNR10] : 2 * ((N : ℝ) - 1) * 32 - (N : ℝ) * 48.5 ≤ 15.5 * ((N : ℝ) - 2))
      hpi_t.le
    linarith only [hmul1, hmul2, hstep,
      show 15.5 * Real.pi ^ 2 / t ^ 2 * ((N : ℝ) - 2) =
        15.5 * ((N : ℝ) - 2) * (Real.pi ^ 2 / t ^ 2) by ring,
      show (2 * ((N : ℝ) - 1) * 32 - (N : ℝ) * 48.5) * (Real.pi ^ 2 / t ^ 2) =
        2 * ((N : ℝ) - 1) * (32 * Real.pi ^ 2 / t ^ 2) -
          (N : ℝ) * (48.5 * Real.pi ^ 2 / t ^ 2) by ring]
  have h1X_small : 1 - X ≤ 1 / 25 := by
    have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi_lo, hpi_hi]
    have hfrac : 15.5 * Real.pi ^ 2 / t ^ 2 ≤ 1 / 25 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi2, ht2_4096]
    linarith only [h1X_hi, hfrac]
  have hX_mem : -1 ≤ X ∧ X ≤ 1 := by
    have h83 : 0 < 8.3 * Real.pi ^ 2 / t ^ 2 := by positivity
    exact ⟨by linarith only [h1X_small], by linarith only [h1X_lo, h83]⟩
  have hcosG : Real.cos (vwEedpGamma N r) = X := Real.cos_arccos hX_mem.1 hX_mem.2
  have hmu_diff : vwMu2 N r - vwMu1 N r = ((N : ℝ) - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) := by
    simp only [vwMu1, vwMu2]; ring
  have hmu_pos : 0 < vwMu2 N r - vwMu1 N r := by
    rw [hmu_diff]
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith only [hNR10]
    have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNsub]
    positivity
  have hinv_le : (vwMu2 N r - vwMu1 N r)⁻¹ ≤ (r : ℝ) + 1 := by
    rw [hmu_diff, inv_div, div_le_iff₀ (by linarith only [hNR10])]
    nlinarith only [hrR, hNsub]
  have hZ_diff_pos : 0 < u₂ - u₁ := by
    have h16 : (0 : ℝ) < 16.5 * Real.pi ^ 2 / t ^ 2 := by positivity
    have heq : 48.5 * Real.pi ^ 2 / t ^ 2 - 32 * Real.pi ^ 2 / t ^ 2 =
        16.5 * Real.pi ^ 2 / t ^ 2 := by ring
    linarith only [hu₁_hi, hu₂_lo, h16, heq]
  have hZ_diff_le : (u₂ - u₁) / (vwMu2 N r - vwMu1 N r) ≤ 4 / 5 := by
    have hu_diff : u₂ - u₁ ≤ 18.5 * Real.pi ^ 2 / t ^ 2 := by
      have heq : 50 * Real.pi ^ 2 / t ^ 2 - 31.5 * Real.pi ^ 2 / t ^ 2 =
          18.5 * Real.pi ^ 2 / t ^ 2 := by ring
      linarith only [hu₁_lo, hu₂_hi, heq]
    rw [div_eq_mul_inv]
    have h1 : (u₂ - u₁) * (vwMu2 N r - vwMu1 N r)⁻¹ ≤
        (18.5 * Real.pi ^ 2 / t ^ 2) * ((r : ℝ) + 1) :=
      mul_le_mul hu_diff hinv_le (inv_nonneg.mpr hmu_pos.le) (by positivity)
    have h2 : (18.5 * Real.pi ^ 2 / t ^ 2) * ((r : ℝ) + 1) ≤ 4 / 5 := by
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi_lo, hpi_hi]
      rw [mul_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hpi2, ht2_ge, hrR]
    linarith only [h1, h2]
  have hZ_eq : Z = X - (u₂ - u₁) / (vwMu2 N r - vwMu1 N r) := by simp only [Z, u₁, u₂]; ring
  have hZ_mem : -1 ≤ Z ∧ Z ≤ 1 := by
    have hpos_div : 0 ≤ (u₂ - u₁) / (vwMu2 N r - vwMu1 N r) := div_nonneg hZ_diff_pos.le hmu_pos.le
    exact ⟨by linarith only [hZ_eq, hX_mem.1, h1X_small, hZ_diff_le],
      by linarith only [hZ_eq, hX_mem.2, hpos_div]⟩
  have hcosD : Real.cos (vwEedpDelta N r) = Z := Real.cos_arccos hZ_mem.1 hZ_mem.2
  set γ := vwEedpGamma N r
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg X
  have hγ_le : γ ≤ 3 / 10 := by
    have hb := one_sub_cos_bounds (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num)
    have hcos_le : Real.cos (3 / 10) ≤ Real.cos γ := by linarith only [hb.1, hcosG, h1X_small]
    have h1 := Real.arccos_le_arccos hcos_le
    rw [Real.arccos_cos hγ0 (Real.arccos_le_pi X),
      Real.arccos_cos (by norm_num) (by linarith only [hpi_lo])] at h1
    exact h1
  have hbG := one_sub_cos_bounds hγ0 (by linarith only [hγ_le])
  refine ⟨hcosG, hcosD, ?_, ?_⟩
  · have hsq_lo : (4.04 * Real.pi) ^ 2 < (t * γ) ^ 2 := by
      have h1 : 8.3 * Real.pi ^ 2 / t ^ 2 ≤ γ ^ 2 / 2 := by linarith only [h1X_lo, hcosG, hbG.2]
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 : 16.6 * Real.pi ^ 2 ≤ (t * γ) ^ 2 := by
        linarith only [h1, show (t * γ) ^ 2 = γ ^ 2 * t ^ 2 by ring]
      nlinarith only [h2, hpi_lo]
    have htg_gt : 4.04 * Real.pi < t * γ := by
      nlinarith only [hsq_lo, mul_nonneg (by linarith only [ht64]) hγ0, hpi_lo]
    unfold vwEedpBeta; linarith only [htg_gt]
  · have hγ4 : γ ^ 4 ≤ (9 / 100 : ℝ) * γ ^ 2 := by
      have hsq : γ ^ 2 ≤ 9 / 100 := by nlinarith only [hγ0, hγ_le]
      nlinarith only [hsq, sq_nonneg γ]
    have hlo_g : 0.495 * γ ^ 2 ≤ 1 - X := by linarith only [hbG.1, hγ4, hcosG, sq_nonneg γ]
    have hsq_hi : (t * γ) ^ 2 < (5.6 * Real.pi) ^ 2 := by
      have h1 : 0.495 * γ ^ 2 ≤ 15.5 * Real.pi ^ 2 / t ^ 2 := by linarith only [hlo_g, h1X_hi]
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0.495 * (t * γ) ^ 2 ≤ 15.5 * Real.pi ^ 2 := by
        linarith only [h1, show 0.495 * (t * γ) ^ 2 = 0.495 * γ ^ 2 * t ^ 2 by ring]
      nlinarith only [h2, hpi_lo]
    have htg_lt : t * γ < 5.6 * Real.pi := by nlinarith only [hsq_hi, hγ0, ht64, hpi_lo]
    unfold vwEedpBeta; linarith only [htg_lt]

/-- Quantitative asymptotic approximation for Lemma 1 (`main.tex:325`):
`|β(N, r) - (2√7 - 4)π| ≤ 40 / N + 20 / r`, so `β(N, r) → (2√7 - 4)π ≈ 1.2915π` as `N, r → ∞`. -/
theorem vwEedpBeta_approx {N r : ℕ} (hN10 : 10 ≤ N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    |vwEedpBeta N r - (2 * Real.sqrt 7 - 4) * Real.pi| ≤ 40 / (N : ℝ) + 20 / (r : ℝ) := by
  have hpb := vwEedp_param_bounds hN10 hr hN
  set t : ℝ := (vwEedpT r : ℝ)
  set ω₁ : ℝ := 8 * Real.pi / t
  set ω₂ : ℝ := 10 * Real.pi / t
  set X : ℝ := (2 * ((N : ℝ) - 1) * Real.cos ω₁ - (N : ℝ) * Real.cos ω₂) / ((N : ℝ) - 2)
  set γ : ℝ := vwEedpGamma N r
  have hcosG : Real.cos γ = X := hpb.1
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht64 : (64 : ℝ) ≤ t := by
    dsimp only [t, vwEedpT]; exact_mod_cast le_max_left 64 _
  have ht_ge : 16 * Real.sqrt ((r : ℝ) + 1) ≤ t :=
    le_trans (Nat.le_ceil _) (by
      dsimp only [t, vwEedpT]; exact_mod_cast le_max_right 64 _)
  have ht2_ge : 256 * ((r : ℝ) + 1) ≤ t ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith only [hsq]
  have hNR10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hω₁_le : ω₁ ≤ 2 := by
    rw [show ω₁ = 8 * Real.pi / t from rfl, div_le_iff₀ (by linarith only [ht64])]
    linarith only [ht64, hpi_hi]
  have hω₂_le : ω₂ ≤ 2 := by
    rw [show ω₂ = 10 * Real.pi / t from rfl, div_le_iff₀ (by linarith only [ht64])]
    linarith only [ht64, hpi_hi]
  have hb1 := one_sub_cos_bounds (by positivity : 0 ≤ ω₁) hω₁_le
  have hb2 := one_sub_cos_bounds (by positivity : 0 ≤ ω₂) hω₂_le
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg X
  have hγ_le : γ ≤ 2 := by
    have htg : t * γ < 5.6 * Real.pi := by unfold vwEedpBeta at hpb; linarith only [hpb.2.2.2]
    nlinarith only [htg, ht64, hpi_hi]
  have hbG := one_sub_cos_bounds hγ0 hγ_le
  set u₁ := 1 - Real.cos ω₁; set u₂ := 1 - Real.cos ω₂
  have h1X_eq : 1 - X = (2 * ((N : ℝ) - 1) * u₁ - (N : ℝ) * u₂) / ((N : ℝ) - 2) := by
    simp only [X, u₁, u₂]; field_simp [(by linarith only [hNR10] : (N : ℝ) - 2 ≠ 0)]; ring
  have hω₁_sq : ω₁ ^ 2 / 2 = 32 * Real.pi ^ 2 / t ^ 2 := by simp only [ω₁]; ring
  have hω₂_sq : ω₂ ^ 2 / 2 = 50 * Real.pi ^ 2 / t ^ 2 := by simp only [ω₂]; ring
  have ht_ne : t ≠ 0 := by linarith only [ht64]
  have hpi_ne : Real.pi ≠ 0 := by linarith only [hpi_lo]
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith only [hNR10]
  have he1 : 0 ≤ 32 * Real.pi ^ 2 / t ^ 2 - u₁ ∧
      32 * Real.pi ^ 2 / t ^ 2 - u₁ ≤ 171 * Real.pi ^ 4 / t ^ 4 := by
    have h4 : ω₁ ^ 4 / 24 ≤ 171 * Real.pi ^ 4 / t ^ 4 := by
      rw [show ω₁ ^ 4 / 24 = (4096 / 24 : ℝ) * Real.pi ^ 4 / t ^ 4 by simp only [ω₁]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (Real.pi ^ 2)]) (by positivity)
    exact ⟨by linarith only [hb1.2, hω₁_sq], by linarith only [hb1.1, hω₁_sq, h4]⟩
  have he2 : 0 ≤ 50 * Real.pi ^ 2 / t ^ 2 - u₂ ∧
      50 * Real.pi ^ 2 / t ^ 2 - u₂ ≤ 417 * Real.pi ^ 4 / t ^ 4 := by
    have h4 : ω₂ ^ 4 / 24 ≤ 417 * Real.pi ^ 4 / t ^ 4 := by
      rw [show ω₂ ^ 4 / 24 = (10000 / 24 : ℝ) * Real.pi ^ 4 / t ^ 4 by simp only [ω₂]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (Real.pi ^ 2)]) (by positivity)
    exact ⟨by linarith only [hb2.2, hω₂_sq], by linarith only [hb2.1, hω₂_sq, h4]⟩
  set e₁ := 32 * Real.pi ^ 2 / t ^ 2 - u₁; set e₂ := 50 * Real.pi ^ 2 / t ^ 2 - u₂
  have hdiffX : 1 - X - 14 * Real.pi ^ 2 / t ^ 2 =
      (-36 * (Real.pi ^ 2 / t ^ 2) + ((N : ℝ) * e₂ - 2 * ((N : ℝ) - 1) * e₁)) / ((N : ℝ) - 2) := by
    rw [h1X_eq]; simp only [e₁, e₂]; field_simp [hN2_ne]; ring
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi_lo, hpi_hi]
  have hinv_t2 : Real.pi ^ 2 / t ^ 2 ≤ 1 / (25 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hpi2, ht2_ge, hrR]
  have hsq_diff : |(t * γ / Real.pi) ^ 2 - 28| ≤ 100 / (N : ℝ) + 50 / (r : ℝ) := by
    set S := 2 * t ^ 2 / Real.pi ^ 2
    have hmul_scale : (t * γ / Real.pi) ^ 2 - 28 =
        S * (1 - X - 14 * Real.pi ^ 2 / t ^ 2) + S * (γ ^ 2 / 2 - (1 - Real.cos γ)) := by
      rw [hcosG]; simp only [S]; field_simp [ht_ne, hpi_ne]; ring
    have hterm1 : |S * (1 - X - 14 * Real.pi ^ 2 / t ^ 2)| ≤ 90 / (N : ℝ) + 45 / (r : ℝ) := by
      rw [hdiffX]
      have hsimp : S * ((-36 * (Real.pi ^ 2 / t ^ 2) +
          ((N : ℝ) * e₂ - 2 * ((N : ℝ) - 1) * e₁)) / ((N : ℝ) - 2)) =
          (-72 + S * ((N : ℝ) * e₂ - 2 * ((N : ℝ) - 1) * e₁)) / ((N : ℝ) - 2) := by
        simp only [S]; field_simp [ht_ne, hpi_ne, hN2_ne]; ring
      rw [hsimp, abs_div, abs_of_pos (by linarith only [hNR10] : (0 : ℝ) < (N : ℝ) - 2)]
      have hbd_e : S * ((N : ℝ) * e₂) ≤ 834 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) := by
        have h1 : S * ((N : ℝ) * e₂) ≤ S * ((N : ℝ) * (417 * Real.pi ^ 4 / t ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left he2.2 (by positivity)) (by positivity)
        have h2 : S * ((N : ℝ) * (417 * Real.pi ^ 4 / t ^ 4)) =
            834 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) := by
          simp only [S]; field_simp [ht_ne, hpi_ne]; ring
        linarith only [h1, h2]
      have hbd_e1 : S * (2 * ((N : ℝ) - 1) * e₁) ≤ 684 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) := by
        have h1 : S * (2 * ((N : ℝ) - 1) * e₁) ≤
            S * (2 * (N : ℝ) * (171 * Real.pi ^ 4 / t ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith only [hNR10]) he1.2 he1.1 (by positivity)) (by positivity)
        have h2 : S * (2 * (N : ℝ) * (171 * Real.pi ^ 4 / t ^ 4)) =
            684 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) := by
          simp only [S]; field_simp [ht_ne, hpi_ne]; ring
        linarith only [h1, h2]
      have habs_num : |-72 + S * ((N : ℝ) * e₂ - 2 * ((N : ℝ) - 1) * e₁)| ≤
          72 + 834 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) := by
        have hnn1 : 0 ≤ S * ((N : ℝ) * e₂) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) he2.1)
        have hnn2 : 0 ≤ S * (2 * ((N : ℝ) - 1) * e₁) :=
          mul_nonneg (by positivity) (mul_nonneg (by linarith only [hNR10]) he1.1)
        rw [mul_sub, abs_le]; constructor <;> linarith only [hbd_e, hbd_e1, hnn1, hnn2]
      have hdiv1 : 72 ≤ 90 / (N : ℝ) * ((N : ℝ) - 2) := by
        rw [← div_le_iff₀ (by linarith only [hNR10]),
          div_le_div_iff₀ (by linarith only [hNR10]) (by positivity)]; linarith only [hNR10]
      have hdiv2 : 834 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) ≤ 45 / (r : ℝ) * ((N : ℝ) - 2) := by
        rw [← div_le_iff₀ (by linarith only [hNR10])]
        have hNfrac : (N : ℝ) / ((N : ℝ) - 2) ≤ 5 / 4 := by
          rw [div_le_iff₀ (by linarith only [hNR10])]; linarith only [hNR10]
        rw [show 834 * (N : ℝ) * (Real.pi ^ 2 / t ^ 2) / ((N : ℝ) - 2) =
            834 * ((N : ℝ) / ((N : ℝ) - 2)) * (Real.pi ^ 2 / t ^ 2) by ring]
        have hprod : 834 * ((N : ℝ) / ((N : ℝ) - 2)) * (Real.pi ^ 2 / t ^ 2) ≤
            834 * (5 / 4) * (1 / (25 * (r : ℝ))) :=
          mul_le_mul (by linarith only [hNfrac]) hinv_t2 (by positivity) (by positivity)
        have hconst : 834 * (5 / 4 : ℝ) * (1 / (25 * (r : ℝ))) ≤ 45 / (r : ℝ) := by
          rw [show 834 * (5 / 4 : ℝ) * (1 / (25 * (r : ℝ))) = (834 * 5 / 100) / (r : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [hprod, hconst]
      rw [div_le_iff₀ (by linarith only [hNR10]), add_mul]
      linarith only [habs_num, hdiv1, hdiv2]
    have hterm2 : |S * (γ ^ 2 / 2 - (1 - Real.cos γ))| ≤ 5 / (r : ℝ) := by
      have hnn : 0 ≤ γ ^ 2 / 2 - (1 - Real.cos γ) := by linarith only [hbG.2]
      have hle : γ ^ 2 / 2 - (1 - Real.cos γ) ≤ γ ^ 4 / 24 := by linarith only [hbG.1]
      rw [abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      have htg : t * γ ≤ 5.6 * Real.pi := by
        have h := hpb.2.2.2; unfold vwEedpBeta at h; linarith only [h]
      have htg4 : (t * γ) ^ 4 ≤ (5.6 * Real.pi) ^ 4 := pow_le_pow_left₀ (by positivity) htg 4
      have h1 : S * (γ ^ 2 / 2 - (1 - Real.cos γ)) ≤ (t * γ) ^ 4 / (12 * Real.pi ^ 2 * t ^ 2) := by
        have h2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ S)
        have h3 : S * (γ ^ 4 / 24) = (t * γ) ^ 4 / (12 * Real.pi ^ 2 * t ^ 2) := by
          simp only [S]; field_simp [ht_ne, hpi_ne]; ring
        linarith only [h2, h3]
      have h2 : (t * γ) ^ 4 / (12 * Real.pi ^ 2 * t ^ 2) ≤
          (5.6 ^ 4 / 12) * (Real.pi ^ 2 / t ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have heq : (5.6 ^ 4 / 12) * (Real.pi ^ 2 / t ^ 2) * (12 * Real.pi ^ 2 * t ^ 2) =
            (5.6 * Real.pi) ^ 4 := by field_simp [ht_ne, hpi_ne]
        linarith only [htg4, heq]
      have h3 : (5.6 ^ 4 / 12 : ℝ) * (Real.pi ^ 2 / t ^ 2) ≤ 5 / (r : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left hinv_t2 (by norm_num : (0 : ℝ) ≤ 5.6 ^ 4 / 12)
        have h5 : (5.6 ^ 4 / 12 : ℝ) * (1 / (25 * (r : ℝ))) ≤ 5 / (r : ℝ) := by
          rw [show (5.6 ^ 4 / 12 : ℝ) * (1 / (25 * (r : ℝ))) = (5.6 ^ 4 / 300) / (r : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h4, h5]
      linarith only [h1, h2, h3]
    rw [hmul_scale]
    have hN0 : (0 : ℝ) ≤ 10 / (N : ℝ) := by positivity
    have hNid : 90 / (N : ℝ) + 10 / (N : ℝ) = 100 / (N : ℝ) := by ring
    have hrid : 45 / (r : ℝ) + 5 / (r : ℝ) = 50 / (r : ℝ) := by ring
    exact le_trans (abs_add_le _ _) (by linarith only [hterm1, hterm2, hN0, hNid, hrid])
  have hβ_lo : 0.04 * Real.pi < t * γ - 4 * Real.pi := hpb.2.2.1
  have htg_pos : 4 < t * γ / Real.pi := by
    rw [lt_div_iff₀ (by linarith only [hpi_lo])]; linarith only [hβ_lo, hpi_lo]
  have hfac : |vwEedpBeta N r - (2 * Real.sqrt 7 - 4) * Real.pi| =
      Real.pi * |(t * γ / Real.pi) ^ 2 - 28| / (t * γ / Real.pi + 2 * Real.sqrt 7) := by
    have hden_pos : 0 < t * γ / Real.pi + 2 * Real.sqrt 7 := by positivity
    have hdiff : vwEedpBeta N r - (2 * Real.sqrt 7 - 4) * Real.pi =
        Real.pi * (t * γ / Real.pi - 2 * Real.sqrt 7) := by
      unfold vwEedpBeta; field_simp [hpi_ne]; ring
    have hsq_id : (t * γ / Real.pi) ^ 2 - 28 =
        (t * γ / Real.pi - 2 * Real.sqrt 7) * (t * γ / Real.pi + 2 * Real.sqrt 7) := by
      have h7 : (2 * Real.sqrt 7) ^ 2 = 28 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linear_combination h7
    rw [hdiff, hsq_id, abs_mul, abs_mul, abs_of_pos (by linarith only [hpi_lo]),
      abs_of_pos hden_pos]
    field_simp [hden_pos.ne']
  rw [hfac]
  have hden_ge : 9 ≤ t * γ / Real.pi + 2 * Real.sqrt 7 := by
    have hs7 : (5 / 2 : ℝ) ≤ Real.sqrt 7 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith only [htg_pos, hs7]
  have hnum : Real.pi * |(t * γ / Real.pi) ^ 2 - 28| ≤ 3.15 * (100 / (N : ℝ) + 50 / (r : ℝ)) :=
    mul_le_mul hpi_hi.le hsq_diff (abs_nonneg _) (by positivity)
  rw [div_le_iff₀ (by linarith only [hden_ge])]
  have h9 : 3.15 * (100 / (N : ℝ) + 50 / (r : ℝ)) ≤ (40 / (N : ℝ) + 20 / (r : ℝ)) * 9 := by
    linarith only [(by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ)),
      show (100 : ℝ) / (N : ℝ) = 100 * (1 / (N : ℝ)) by ring,
      show (50 : ℝ) / (r : ℝ) = 50 * (1 / (r : ℝ)) by ring,
      show (40 : ℝ) / (N : ℝ) = 40 * (1 / (N : ℝ)) by ring,
      show (20 : ℝ) / (r : ℝ) = 20 * (1 / (r : ℝ)) by ring]
  nlinarith only [hnum, h9, hden_ge, (by positivity : 0 ≤ 40 / (N : ℝ) + 20 / (r : ℝ))]

/-- **Lemma 1 (`lem:eedp`, 5D form)**: On the 5-dimensional invariant subspace `ℋ₀`, with
`t = vwEedpT r = O(√r)` and `(θ₁, θ₂) = (vwEedpTheta1 N r, vwEedpTheta2 N r)`, the `t`-th power
of the rescaled walk `e^{-iγ} U` is identically `phaseShift (ℂ ∙ ψ₀) β`, and the unmodified
walk satisfies `U^[t] v = e^{iβ} • phaseShift (ℂ ∙ ψ₀) β v`. -/
theorem vertexWalk_eedp_5d {N r : ℕ} (hN10 : 10 ≤ N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    let t := vwEedpT r
    let θ₁ := vwEedpTheta1 N r
    let θ₂ := vwEedpTheta2 N r
    let γ := vwEedpGamma N r
    let β := vwEedpBeta N r
    (∀ v : EuclideanSpace ℂ (Fin 5),
      (Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) •
        (vw5Step N r θ₁ θ₂).toLinearEquiv.toLinearMap)^[t] v =
        phaseShift (ℂ ∙ vw5Init N r) β v) ∧
    (∀ v : EuclideanSpace ℂ (Fin 5),
      (vw5Step N r θ₁ θ₂)^[t] v =
        Complex.exp (Complex.I * (β : ℂ)) • phaseShift (ℂ ∙ vw5Init N r) β v) := by
  intro t θ₁ θ₂ γ β
  set U := vw5Step N r θ₁ θ₂
  set T : EuclideanSpace ℂ (Fin 5) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5) :=
    Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • U.toLinearEquiv.toLinearMap
  have hpb := vwEedp_param_bounds hN10 hr hN
  have hsvd := hahn_svd_equations hr hN
  have horth := hahn_orth_init hr hN
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left 64 _)
  have ht64 : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left 64 _
  have hγ_eq : (θ₁ + θ₂) / 2 = γ := by simp only [θ₁, θ₂, vwEedpTheta1, vwEedpTheta2]; ring
  have hδ_eq : (θ₁ - θ₂) / 2 = vwEedpDelta N r := by
    simp only [θ₁, θ₂, vwEedpTheta1, vwEedpTheta2]; ring
  have hcosG : Real.cos γ =
      (2 * ((N : ℝ) - 1) * Real.cos (8 * Real.pi / t) -
        (N : ℝ) * Real.cos (10 * Real.pi / t)) / ((N : ℝ) - 2) := hpb.1
  have hcosD : Real.cos (vwEedpDelta N r) =
      Real.cos γ + (Real.cos (10 * Real.pi / t) - Real.cos (8 * Real.pi / t)) /
        (vwMu2 N r - vwMu1 N r) := by rw [hpb.2.1, hcosG]
  have hNR10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hmu_diff : vwMu2 N r - vwMu1 N r = ((N : ℝ) - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) := by
    simp only [vwMu1, vwMu2]; ring
  have htr : ∀ (μ : ℝ) (c : ℝ), μ ≤ 1 →
      (c = Real.cos (8 * Real.pi / t) ∧ μ = vwMu1 N r ∨
       c = Real.cos (10 * Real.pi / t) ∧ μ = vwMu2 N r) →
      Real.cos γ + (Real.cos (vwEedpDelta N r) - Real.cos γ) * (1 - Real.sqrt (1 - μ) ^ 2) = c := by
    intro μ c hμ hcase
    rw [Real.sq_sqrt (by linarith only [hμ]), hcosD]
    have h1 : Real.cos γ + (Real.cos γ + (Real.cos (10 * Real.pi / t) -
        Real.cos (8 * Real.pi / t)) / (vwMu2 N r - vwMu1 N r) - Real.cos γ) * (1 - (1 - μ)) =
      Real.cos γ + (Real.cos (10 * Real.pi / t) - Real.cos (8 * Real.pi / t)) *
        (μ / (vwMu2 N r - vwMu1 N r)) := by ring
    rw [h1, hcosG, hmu_diff]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [vwMu1, vwMu2]
        field_simp [hNr.ne', hr1.ne', (by linarith only [hNR10] : (N : ℝ) - 2 ≠ 0)]; ring
  have htr1 := htr (vwMu1 N r) (Real.cos (8 * Real.pi / t)) (by
    simp only [vwMu1]; rw [div_le_one (by positivity)]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith only [hr2, hNR]) (Or.inl ⟨rfl, rfl⟩)
  have htr2 := htr (vwMu2 N r) (Real.cos (10 * Real.pi / t)) (by
    simp only [vwMu2]; rw [div_le_one (by positivity)]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith only [hr2, hNR]) (Or.inr ⟨rfl, rfl⟩)
  have hA1_mem : hahnA1 N r ∈ vw5SubA N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hB1_mem : hahnB1 N r ∈ vw5SubB N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hA2_mem : hahnA2 N r ∈ vw5SubA N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hB2_mem : hahnB2 N r ∈ vw5SubB N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hq1 := twoProj_quadratic (vw5SubA N r) (vw5SubB N r) θ₁ θ₂ (Real.sqrt (1 - vwMu1 N r))
    hA1_mem hB1_mem hsvd.1 hsvd.2.1
  have hq2 := twoProj_quadratic (vw5SubA N r) (vw5SubB N r) θ₁ θ₂ (Real.sqrt (1 - vwMu2 N r))
    hA2_mem hB2_mem hsvd.2.2.1 hsvd.2.2.2
  simp only [hγ_eq, hδ_eq, htr1, htr2] at hq1 hq2
  have hsin1 : Real.sin (8 * Real.pi / t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [ht64, Real.pi_pos])).ne'
  have hsin2 : Real.sin (10 * Real.pi / t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith only [ht64, Real.pi_pos])).ne'
  have htω1 : (t : ℝ) * (8 * Real.pi / t) = (4 : ℤ) * (2 * Real.pi) := by
    field_simp [(by linarith only [ht64] : (t : ℝ) ≠ 0)]; ring
  have htω2 : (t : ℝ) * (10 * Real.pi / t) = (5 : ℤ) * (2 * Real.pi) := by
    field_simp [(by linarith only [ht64] : (t : ℝ) ≠ 0)]; ring
  have hsin_t1 : Real.sin ((t : ℝ) * (8 * Real.pi / t)) = 0 := by
    rw [htω1, show ((4 : ℤ) : ℝ) * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 8
  have hcos_t1 : Real.cos ((t : ℝ) * (8 * Real.pi / t)) = 1 := by
    rw [htω1]; exact Real.cos_int_mul_two_pi 4
  have hsin_t2 : Real.sin ((t : ℝ) * (10 * Real.pi / t)) = 0 := by
    rw [htω2, show ((5 : ℤ) : ℝ) * (2 * Real.pi) = ((10 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 10
  have hcos_t2 : Real.cos ((t : ℝ) * (10 * Real.pi / t)) = 1 := by
    rw [htω2]; exact Real.cos_int_mul_two_pi 5
  have hTA1 := iterate_eq_self_of_quadratic T (hahnA1 N r) (8 * Real.pi / t) ht_pos hq1.1
    hsin1 hsin_t1 hcos_t1
  have hTB1 := iterate_eq_self_of_quadratic T (hahnB1 N r) (8 * Real.pi / t) ht_pos hq1.2
    hsin1 hsin_t1 hcos_t1
  have hTA2 := iterate_eq_self_of_quadratic T (hahnA2 N r) (10 * Real.pi / t) ht_pos hq2.1
    hsin2 hsin_t2 hcos_t2
  have hTB2 := iterate_eq_self_of_quadratic T (hahnB2 N r) (10 * Real.pi / t) ht_pos hq2.2
    hsin2 hsin_t2 hcos_t2
  have hinitA : vw5Init N r ∈ vw5SubA N r := by
    rw [vw5Init_eq_hahnA0 hr hN]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinitB : vw5Init N r ∈ vw5SubB N r := by
    rw [vw5Init_eq_hahnB0 hr hN]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hTinit1 : T (vw5Init N r) = Complex.exp (Complex.I * (γ : ℂ)) • vw5Init N r := by
    change Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) •
      phaseShift (vw5SubB N r) θ₂ (phaseShift (vw5SubA N r) θ₁ (vw5Init N r)) = _
    rw [phaseShift_of_mem _ _ hinitA, map_smul, phaseShift_of_mem _ _ hinitB, smul_smul, smul_smul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; simp only [θ₁, θ₂, vwEedpTheta1, vwEedpTheta2]; push_cast; ring
  have hTinit : T^[t] (vw5Init N r) = Complex.exp (Complex.I * (β : ℂ)) • vw5Init N r := by
    have hpow : ∀ n : ℕ, T^[n] (vw5Init N r) =
        Complex.exp (Complex.I * (((n : ℝ) * γ : ℝ) : ℂ)) • vw5Init N r := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, hTinit1, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    rw [hpow t]; congr 1
    have h4pi : Complex.I * ((((t : ℝ) * γ : ℝ) : ℂ)) =
        Complex.I * (β : ℂ) + (2 : ℕ) * (2 * Real.pi * Complex.I) := by
      simp only [β, vwEedpBeta]; push_cast; ring
    rw [h4pi, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have horth_mem : ∀ w : EuclideanSpace ℂ (Fin 5), ⟪vw5Init N r, w⟫_ℂ = 0 →
      w ∈ (ℂ ∙ vw5Init N r)ᗮ := fun w hw ↦ by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; rw [inner_smul_left, hw, mul_zero]
  have hT_add : ∀ x y, T^[t] (x + y) = T^[t] x + T^[t] y := fun x y ↦ by
    induction t with | zero => rfl | succ _ ih =>
      simp only [Function.iterate_succ_apply', ih, map_add]
  have hT_smul : ∀ (c : ℂ) x, T^[t] (c • x) = c • T^[t] x := fun c x ↦ by
    induction t with | zero => rfl | succ _ ih =>
      simp only [Function.iterate_succ_apply', ih, map_smul]
  have hT_zero : T^[t] 0 = 0 := by
    induction t with | zero => rfl | succ _ ih =>
      simp only [Function.iterate_succ_apply', ih, map_zero]
  have hT_eq : ∀ v : EuclideanSpace ℂ (Fin 5), T^[t] v = phaseShift (ℂ ∙ vw5Init N r) β v := by
    intro v
    have hv_mem : v ∈ Submodule.span ℂ
        ({vw5Init N r, hahnA1 N r, hahnA2 N r, hahnB1 N r, hahnB2 N r} :
          Set (EuclideanSpace ℂ (Fin 5))) := by rw [hahn_span_top hr hN]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hTinit, phaseShift_of_mem _ _ (Submodule.mem_span_singleton_self _)]
      · rw [hTA1, phaseShift_of_mem_orthogonal _ _ (horth_mem _ horth.1)]
      · rw [hTA2, phaseShift_of_mem_orthogonal _ _ (horth_mem _ horth.2.1)]
      · rw [hTB1, phaseShift_of_mem_orthogonal _ _ (horth_mem _ horth.2.2.1)]
      · rw [hTB2, phaseShift_of_mem_orthogonal _ _ (horth_mem _ horth.2.2.2)]
    · rw [hT_zero, map_zero]
    · intro x y _ _ hx hy; rw [hT_add, map_add, hx, hy]
    · intro c x _ hx; rw [hT_smul, map_smul, hx]
  refine ⟨hT_eq, fun v ↦ ?_⟩
  have hscale : T^[t] v = Complex.exp (Complex.I * ((-(t : ℝ) * γ : ℝ) : ℂ)) • U^[t] v := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, LinearMap.smul_apply, map_smul, smul_smul,
        ← Complex.exp_add, Function.iterate_succ_apply']
      change Complex.exp _ • U (U^[k] v) = Complex.exp _ • U (U^[k] v)
      congr 2; push_cast; ring
  have hU_eq : U^[t] v = Complex.exp (Complex.I * (((t : ℝ) * γ : ℝ) : ℂ)) • T^[t] v := by
    rw [hscale, smul_smul, ← Complex.exp_add,
      show Complex.I * (((t : ℝ) * γ : ℝ) : ℂ) + Complex.I * ((-(t : ℝ) * γ : ℝ) : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, one_smul]
  rw [hU_eq, hT_eq v]; congr 1
  rw [show Complex.I * (((t : ℝ) * γ : ℝ) : ℂ) =
      Complex.I * (β : ℂ) + (2 : ℕ) * (2 * Real.pi * Complex.I) by
    simp only [β, vwEedpBeta]; push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private theorem vertexWalkEmbed_single {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i : Fin 5) :
    vertexWalkEmbed N r K hK hr hN (EuclideanSpace.single i (1 : ℂ)) = vw5BasisVec N r K i := by
  rw [vertexWalkEmbed_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Lemma 1 (`lem:eedp`, full Johnson vertex-walk form, `main.tex:319-326`)**:
For any 2-element subset `K ⊆ Fin N` (`10 ≤ N`, `2 ≤ r`, `r + 3 ≤ N`), with
`t = vwEedpT r ≤ 16 √(r + 1) + 64` (`O(√r)`) and `(θ₁, θ₂) = (vwEedpTheta1 N r, vwEedpTheta2 N r)`:
1. On the 5-dimensional invariant subspace `ℋ₀ = vw5Subspace N r K`,
   `U^[t] x = e^{iβ} • phaseShift (ℂ ∙ vertexWalkInit N r) β x`, and equivalently
   `(e^{-iγ} U)^[t] x = phaseShift (ℂ ∙ vertexWalkInit N r) β x`;
2. `β = t (θ₁ + θ₂) / 2 - 4π ∈ (0.04π, 1.6π) ⊆ (0, 2π)` satisfies
   `|β - (2√7 - 4)π| ≤ 40 / N + 20 / r`. -/
theorem vertexWalk_eedp {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hN10 : 10 ≤ N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    let t := vwEedpT r
    let θ₁ := vwEedpTheta1 N r
    let θ₂ := vwEedpTheta2 N r
    let β := vwEedpBeta N r
    (t : ℝ) ≤ 16 * Real.sqrt ((r : ℝ) + 1) + 64 ∧
    0.04 * Real.pi < β ∧ β < 1.6 * Real.pi ∧
    |β - (2 * Real.sqrt 7 - 4) * Real.pi| ≤ 40 / (N : ℝ) + 20 / (r : ℝ) ∧
    ∀ x ∈ vw5Subspace N r K,
      (vertexWalkStep N r θ₁ θ₂)^[t] x =
        Complex.exp (Complex.I * (β : ℂ)) • phaseShift (ℂ ∙ vertexWalkInit N r) β x := by
  intro t θ₁ θ₂ β
  have h1 : (t : ℝ) = max (64 : ℝ) ((Nat.ceil (16 * Real.sqrt ((r : ℝ) + 1)) : ℕ) : ℝ) := by
    simp only [t, vwEedpT, Nat.cast_max, Nat.cast_ofNat]
  have ht_le : (t : ℝ) ≤ 16 * Real.sqrt ((r : ℝ) + 1) + 64 := by
    rw [h1, max_le_iff]
    exact ⟨by linarith only [Real.sqrt_nonneg ((r : ℝ) + 1)],
      by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * Real.sqrt ((r : ℝ) + 1))]⟩
  have hpb := vwEedp_param_bounds hN10 hr hN
  refine ⟨ht_le, hpb.2.2.1, hpb.2.2.2, vwEedpBeta_approx hN10 hr hN, ?_⟩
  have h5 := (vertexWalk_eedp_5d hN10 hr hN).2; let E := vertexWalkEmbed N r K hK hr hN
  have hrange : ∀ x ∈ vw5Subspace N r K, ∃ v : EuclideanSpace ℂ (Fin 5), E v = x := fun x hx ↦
    Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩; exact ⟨EuclideanSpace.single i 1, vertexWalkEmbed_single hK hr hN i⟩)
      ⟨0, map_zero E⟩ (fun _ _ _ _ ⟨va, hva⟩ ⟨vb, hvb⟩ ↦ ⟨va + vb, by rw [map_add, hva, hvb]⟩)
      (fun c _ _ ⟨va, hva⟩ ↦ ⟨c • va, by rw [map_smul, hva]⟩) hx
  have hinit_norm : ‖vertexWalkInit N r‖ = 1 := by
    rw [← vertexWalkEmbed_init hK hr hN, LinearIsometry.norm_map, norm_vw5Init hr hN]
  intro x hx; obtain ⟨v, rfl⟩ := hrange x hx
  rw [vertexWalkStep_embed hK hr hN, h5 v, map_smul]; congr 1
  rw [phaseShift_span_singleton (norm_vw5Init hr hN), phaseShift_span_singleton hinit_norm,
    map_add, map_smul, ← vertexWalkEmbed_init hK hr hN, LinearIsometry.inner_map_map]

/-! ### 3. Exact Condition-1 and Layer-2 Vertex-Walk Search (`main.tex:734-746`) -/

/-- Exact phase-shift symmetry `phaseShift S (-(2π - β)) = phaseShift S β`. -/
theorem phaseShift_neg_two_pi_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (β : ℝ) (x : E) :
    phaseShift S (-(2 * Real.pi - β)) x = phaseShift S β x := by
  simp only [phaseShift_apply,
    show Complex.exp (Complex.I * ((-(2 * Real.pi - β) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (β : ℂ)) by
      rw [show Complex.I * ((-(2 * Real.pi - β) : ℝ) : ℂ) =
          Complex.I * (β : ℂ) - 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]

/-- Marked subspace `span { |s⟩ : s ∈ S_{j₀}^{l₀} }` for a Condition-1 target class `i₀ : Fin 5`. -/
noncomputable def vwClassSubspace (N r : ℕ) (K : Finset (Fin N)) (i₀ : Fin 5) :
    Submodule ℂ (VertexWalkSpace N r) :=
  Submodule.span ℂ ((fun s ↦ vwKet s) '' (vertexWalkClass N r K i₀ : Set (VertexWalkState N r)))

private theorem markedPhaseShift_vwClass_embed {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i₀ : Fin 5) (α : ℝ) (v : EuclideanSpace ℂ (Fin 5)) :
    markedPhaseShift (vwClassSubspace N r K i₀) α (vertexWalkEmbed N r K hK hr hN v) =
      vertexWalkEmbed N r K hK hr hN
        (markedPhaseShift (ℂ ∙ EuclideanSpace.single i₀ (1 : ℂ)) α v) := by
  have hv : v = ∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j; simp [eucl_sum_apply, EuclideanSpace.single]
  have hmem_full : vw5BasisVec N r K i₀ ∈ vwClassSubspace N r K i₀ :=
    vw5BasisVec_mem_of_vwKet_mem fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩
  have horth_full : ∀ i : Fin 5, i ≠ i₀ → vw5BasisVec N r K i ∈ (vwClassSubspace N r K i₀)ᗮ := by
    intro i hi; rw [vwClassSubspace, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨s, hs, rfl⟩
    rw [PiLp.inner_apply, Finset.sum_eq_single s]
    · have hsnot : s ∉ vertexWalkClass N r K i :=
        Finset.disjoint_left.mp (vertexWalkClass_disjoint K hi.symm) hs
      simp [vwKet_apply, vw5BasisVec_apply, hsnot]
    · intro s' _ hne; simp [vwKet_apply, hne]
    · intro hs'; exact absurd (Finset.mem_univ s) hs'
  have horth_5 : ∀ i : Fin 5, i ≠ i₀ →
      EuclideanSpace.single i (1 : ℂ) ∈ (ℂ ∙ EuclideanSpace.single i₀ (1 : ℂ))ᗮ := fun i hi ↦ by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single, hi]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, vertexWalkEmbed_single hK hr hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; rw [markedPhaseShift_of_mem _ hmem_full,
      markedPhaseShift_of_mem _ (Submodule.mem_span_singleton_self _), map_smul,
      vertexWalkEmbed_single hK hr hN]
  · rw [markedPhaseShift_of_mem_orthogonal _ (horth_full i hi),
      markedPhaseShift_of_mem_orthogonal _ (horth_5 i hi), vertexWalkEmbed_single hK hr hN]

/-- **Exact Quantum Vertex-Walk Search under Condition 1** (`main.tex:328-335`, `734-746`):
For any 2-element `K ⊆ Fin N` (`10 ≤ N`, `2 ≤ r`, `r + 3 ≤ N`) and any target class `i₀ : Fin 5`
with marked fraction `λ = vw5Prob N r i₀ ≤ 1 / 16`, for EVERY `k ≥ ⌈14 / √λ⌉ + 1` (in particular
`k = O(1 / √λ)`), there exist phases `α₁, α₂ : ℝ` such that `k` alternating rounds of
`(U^[t] ∘ S_M(α₁)) ∘ (U^[t] ∘ S_M(α₂))` map `vertexWalkInit N r` to `vw5BasisVec N r K i₀`
with **exact amplitude `1`**. -/
theorem vertexWalk_exact_search {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hN10 : 10 ≤ N) (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i₀ : Fin 5)
    (hlam_le : vw5Prob N r i₀ ≤ 1 / 16)
    (k : ℕ) (hk : 14 / Real.sqrt (vw5Prob N r i₀) < (k : ℝ)) :
    let t := vwEedpT r
    let U := iterLinearIsometryEquiv (vertexWalkStep N r (vwEedpTheta1 N r) (vwEedpTheta2 N r)) t
    let M := vwClassSubspace N r K i₀
    ∃ α₁ α₂ : ℝ,
      ‖⟪vw5BasisVec N r K i₀,
          (((markedPhaseShift M α₂).trans U).trans
            ((markedPhaseShift M α₁).trans U))^[k] (vertexWalkInit N r)⟫_ℂ‖ = 1 := by
  intro t U M
  set lam := vw5Prob N r i₀
  have hlam_pos : 0 < lam := vw5Prob_pos hr hN i₀
  set β := vwEedpBeta N r
  set β' := 2 * Real.pi - β
  have hpb := vwEedp_param_bounds hN10 hr hN
  have hβ'_0 : 0 < β' := by linarith only [hpb.2.2.2, Real.pi_pos]
  have hβ'_2pi : β' < 2 * Real.pi := by linarith only [hpb.2.2.1, Real.pi_pos]
  have hsin_eq : Real.sin (β' / 2) = Real.sin (β / 2) := by
    rw [show β' / 2 = Real.pi - β / 2 by simp only [β']; ring, Real.sin_pi_sub]
  have hsin_ge : 0.06 ≤ Real.sin (β' / 2) := by
    rw [hsin_eq]
    have h1 : 0.02 * Real.pi < β / 2 := by linarith only [hpb.2.2.1]
    have h2 : β / 2 < 0.8 * Real.pi := by linarith only [hpb.2.2.2]
    have hsin002 : 0.06 ≤ Real.sin (0.02 * Real.pi) := by
      have hgt := (Real.sin_gt_sub_cube (by positivity : 0 < 0.02 * Real.pi)).le
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : (0.02 * Real.pi) ^ 2 ≤ 0.004 := by nlinarith only [hpi_lo, hpi_hi]
      have h3 : (0.02 * Real.pi) ^ 3 ≤ 0.001 := by nlinarith only [h2, hpi_lo, hpi_hi]
      linarith only [hgt, hpi_lo, h3]
    by_cases hmid : β / 2 ≤ Real.pi / 2
    · exact le_trans hsin002 (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [Real.pi_pos]) hmid h1.le)
    · push Not at hmid
      rw [← Real.sin_pi_sub]
      exact le_trans hsin002 (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [Real.pi_pos]) (by linarith only [hmid])
        (by linarith only [h2, Real.pi_pos]))
  have hsin_pos : 0 < Real.sin (β' / 2) := by linarith only [hsin_ge]
  have harg_le : Real.sqrt lam * Real.sin (β' / 2) ≤ 1 / 4 := by
    have hslam : Real.sqrt lam ≤ 1 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith only [hlam_le]
    nlinarith only [hslam, hsin_pos, Real.sin_le_one (β' / 2)]
  set a := Real.sqrt lam * Real.sin (β' / 2)
  have harcsin_pos : 0 < Real.arcsin a :=
    Real.arcsin_pos.mpr (mul_pos (Real.sqrt_pos.mpr hlam_pos) hsin_pos)
  have harcsin_lt : 4 * Real.arcsin a < Real.pi / 2 := by
    have h14 : Real.arcsin (1 / 4) < Real.pi / 8 := by
      rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩]
      have hgt := Real.sin_gt_sub_cube (by positivity : 0 < Real.pi / 8)
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : (Real.pi / 8) ^ 2 ≤ 0.16 := by nlinarith only [hpi_lo, hpi_hi]
      have h3 : (Real.pi / 8) ^ 3 ≤ 0.07 := by nlinarith only [h2, hpi_lo, hpi_hi]
      linarith only [hgt, hpi_lo, h3]
    linarith only [Real.arcsin_le_arcsin harg_le, h14]
  have hmod_eq : modPiHalf (4 * Real.arcsin a) = 4 * Real.arcsin a :=
    modPiHalf_eq_self (by linarith only [harcsin_pos, Real.pi_pos]) (by linarith only [harcsin_lt])
  have hmod_ne : modPiHalf (4 * Real.arcsin a) ≠ 0 := by rw [hmod_eq]; linarith only [harcsin_pos]
  have hk_lower : betaFixedKLower lam β' < (k : ℝ) := by
    rw [betaFixedKLower_eq_of_pos_lt (by linarith only [harcsin_pos])
      (by linarith only [harcsin_lt])]
    have hge : a ≤ Real.arcsin a := by
      have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg lam) hsin_pos.le
      have hsin_le := Real.sin_le (Real.arcsin_nonneg.mpr ha0)
      rwa [Real.sin_arcsin (by linarith only [ha0]) (by linarith only [harg_le])] at hsin_le
    have hden_ge : 0.24 * Real.sqrt lam ≤ 4 * Real.arcsin a := by
      nlinarith only [hge, hsin_ge, Real.sqrt_nonneg lam]
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hfrac : Real.pi / (4 * Real.arcsin a) ≤ 14 / Real.sqrt lam := by
      rw [div_le_div_iff₀ (by linarith only [harcsin_pos]) (Real.sqrt_pos.mpr hlam_pos)]
      nlinarith only [hden_ge, hpi_hi, Real.sqrt_nonneg lam]
    linarith only [hfrac, hk]
  set M₅ : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) := ℂ ∙ EuclideanSpace.single i₀ (1 : ℂ)
  set ψ₅ := vw5Init N r
  have he_norm : ‖EuclideanSpace.single i₀ (1 : ℂ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hproj5 : (M₅.starProjection ψ₅ : EuclideanSpace ℂ (Fin 5)) =
      (Real.sqrt lam : ℂ) • EuclideanSpace.single i₀ (1 : ℂ) := by
    have hinner : ⟪EuclideanSpace.single i₀ (1 : ℂ), ψ₅⟫_ℂ = (Real.sqrt lam : ℂ) := by
      rw [EuclideanSpace.inner_single_left]; simp [ψ₅, vw5Init_apply, lam]
    have hker : M₅.starProjection
        (ψ₅ - (Real.sqrt lam : ℂ) • EuclideanSpace.single i₀ (1 : ℂ)) = 0 := by
      refine LinearMap.mem_ker.mp ((Submodule.ker_starProjection M₅).symm ▸ ?_)
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hinner, inner_self_eq_norm_sq_to_K,
        he_norm]; simp
    conv_lhs =>
      rw [show ψ₅ = (Real.sqrt lam : ℂ) • EuclideanSpace.single i₀ (1 : ℂ) +
        (ψ₅ - (Real.sqrt lam : ℂ) • EuclideanSpace.single i₀ (1 : ℂ)) by abel]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), hker, add_zero]
  have hproj_sq : ‖(M₅.starProjection ψ₅ : EuclideanSpace ℂ (Fin 5))‖ ^ 2 = lam := by
    rw [hproj5, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm,
      mul_one, Real.sq_sqrt hlam_pos.le]
  have hket_eq : ketTarget M₅ ψ₅ = EuclideanSpace.single i₀ (1 : ℂ) :=
    ketTarget_eq_of_proj_eq_smul hproj5 (Real.sqrt_pos.mpr hlam_pos) he_norm
  obtain ⟨α₁, α₂, hsearch⟩ := fixed_beta_exact_search (M := M₅) (ψ₀ := ψ₅) (norm_vw5Init hr hN)
    (by rw [hproj_sq]; exact hlam_pos) hβ'_0 hβ'_2pi (by rw [hproj_sq]; exact hmod_ne)
    (by rw [hproj_sq]; exact hk_lower)
  refine ⟨α₁, α₂, ?_⟩
  let E := vertexWalkEmbed N r K hK hr hN
  set U₅ := iterLinearIsometryEquiv (vw5Step N r (vwEedpTheta1 N r) (vwEedpTheta2 N r)) t
  set Q₅ := (genGrover M₅ ψ₅ α₂ β').trans (genGrover M₅ ψ₅ α₁ β')
  set W₅ := ((markedPhaseShift M₅ α₂).trans U₅).trans ((markedPhaseShift M₅ α₁).trans U₅)
  set Wfull := ((markedPhaseShift M α₂).trans U).trans ((markedPhaseShift M α₁).trans U)
  have h5_eedp := (vertexWalk_eedp_5d hN10 hr hN).2
  have hW₅_step : ∀ v : EuclideanSpace ℂ (Fin 5),
      W₅ v = Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) • Q₅ v := fun v ↦ by
    simp only [W₅, U₅, Q₅, LinearIsometryEquiv.trans_apply, iterLinearIsometryEquiv_apply,
      genGrover_apply, β', ψ₅, β, initPhaseShift_two_pi_sub]
    rw [h5_eedp, h5_eedp, map_smul, map_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hW₅_iter : ∀ n : ℕ, W₅^[n] ψ₅ =
      Complex.exp (Complex.I * (((n : ℝ) * (2 * β) : ℝ) : ℂ)) • Q₅^[n] ψ₅ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul, hW₅_step,
        smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hinter : ∀ n : ℕ, Wfull^[n] (E ψ₅) = E (W₅^[n] ψ₅) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [Wfull, W₅, U, U₅, LinearIsometryEquiv.trans_apply, iterLinearIsometryEquiv_apply]
      rw [markedPhaseShift_vwClass_embed hK hr hN, vertexWalkStep_embed hK hr hN,
        markedPhaseShift_vwClass_embed hK hr hN, vertexWalkStep_embed hK hr hN]
  rw [← vertexWalkEmbed_init hK hr hN, ← vertexWalkEmbed_single hK hr hN i₀, hinter k,
    LinearIsometry.inner_map_map, hW₅_iter k, inner_smul_right, norm_mul,
    show ‖Complex.exp (Complex.I * (((k : ℝ) * (2 * β) : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, one_mul, ← hket_eq]
  exact hsearch

/-- **Layer-2 exact search** (`main.tex:734-746`):
On `J(n₁, r₂)` with `10 ≤ n₁`, `2 ≤ r₂`, `32 * r₂ ≤ n₁`, the target `|1, 0⟩` (`i₀ = 2`) has
marked fraction `ε₂ = 2 (r₂ / n₁) (1 - r₂ / (n₁ - 1)) ≤ 1 / 16`, so `k = O(√(n₁ / r₂))` outer
iterations (each using `2 * vwEedpT r₂ = O(√r₂)` vertex-walk steps) reach `|1, 0⟩` with **exact
amplitude `1`**. -/
theorem layer2_exact_search {n₁ r₂ : ℕ} {K : Finset (Fin n₁)} (hK : K.card = 2)
    (hr₂ : 2 ≤ r₂) (hscale : 32 * r₂ ≤ n₁)
    (k : ℕ) (hk : 14 / Real.sqrt (2 * ((r₂ : ℝ) / (n₁ : ℝ)) * (1 - (r₂ : ℝ) / ((n₁ : ℝ) - 1))) <
      (k : ℝ)) :
    let t := vwEedpT r₂
    let U :=
      iterLinearIsometryEquiv (vertexWalkStep n₁ r₂ (vwEedpTheta1 n₁ r₂) (vwEedpTheta2 n₁ r₂)) t
    let M := vwClassSubspace n₁ r₂ K 2
    ∃ α₁ α₂ : ℝ,
      ‖⟪vw5BasisVec n₁ r₂ K 2,
          (((markedPhaseShift M α₂).trans U).trans
            ((markedPhaseShift M α₁).trans U))^[k] (vertexWalkInit n₁ r₂)⟫_ℂ‖ = 1 := by
  have hfrac := layer2_marked_fraction (n₁ := n₁) (r₂ := r₂) (by omega)
  have hle : vw5Prob n₁ r₂ 2 ≤ 1 / 16 := by
    rw [hfrac]
    have h1 : 1 - (r₂ : ℝ) / ((n₁ : ℝ) - 1) ≤ 1 := by
      have : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ n₁)
      have hpos : (0 : ℝ) ≤ (r₂ : ℝ) / ((n₁ : ℝ) - 1) :=
        div_nonneg (by positivity) (by linarith only [this])
      linarith only [hpos]
    have h2 : 2 * ((r₂ : ℝ) / (n₁ : ℝ)) ≤ 1 / 16 := by
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
      rw [show 2 * ((r₂ : ℝ) / (n₁ : ℝ)) = (2 * (r₂ : ℝ)) / (n₁ : ℝ) by ring,
        div_le_iff₀ hn1_pos]
      have : 32 * (r₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hscale
      linarith only [this]
    nlinarith only [h1, h2, (by positivity : 0 ≤ 2 * ((r₂ : ℝ) / (n₁ : ℝ)))]
  exact vertexWalk_exact_search hK (by omega) hr₂ (by omega) 2 hle k (hfrac.symm ▸ hk)

end Papers.arxiv_2309_13268
