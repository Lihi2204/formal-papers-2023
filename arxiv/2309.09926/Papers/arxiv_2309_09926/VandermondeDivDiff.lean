module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Generalized Undivided Differences and Factorial Vandermonde Taylor Analysis

Formalization of the generalized undivided difference operators, factorial Vandermonde linear
systems, and arbitrary-order Taylor accuracy analysis from Section 3 of Salian and Rathan
(`arXiv:2309.09926`).

## Main declarations

* Vandermonde systems & undivided differences: `Papers.arxiv_2309_09926.factorialVandermonde`,
  `Papers.arxiv_2309_09926.det_factorialVandermonde`,
  `Papers.arxiv_2309_09926.det_factorialVandermonde_ne_zero`,
  `Papers.arxiv_2309_09926.existsUnique_factorialVandermonde_mulVec_single`,
  `Papers.arxiv_2309_09926.subStencilShift`,
  `Papers.arxiv_2309_09926.subStencilShift_zero`–`Papers.arxiv_2309_09926.subStencilShift_two`,
  `Papers.arxiv_2309_09926.subStencilShift_injective`,
  `Papers.arxiv_2309_09926.dmCoeffs3`, `Papers.arxiv_2309_09926.dmCoeffs4`,
  `Papers.arxiv_2309_09926.factorialVandermonde_mulVec_dmCoeffs3`,
  `Papers.arxiv_2309_09926.factorialVandermonde_mulVec_dmCoeffs4`,
  `Papers.arxiv_2309_09926.eq_dmCoeffs3_of_factorialVandermonde_mulVec`,
  `Papers.arxiv_2309_09926.eq_dmCoeffs4_of_factorialVandermonde_mulVec`,
  `Papers.arxiv_2309_09926.divDiff3`, `Papers.arxiv_2309_09926.divDiff4`,
  `Papers.arxiv_2309_09926.divDiff3_zero`–`Papers.arxiv_2309_09926.divDiff4_two`,
  `Papers.arxiv_2309_09926.divDiff3_zero_eq_one`.
* Taylor convergence & expansions: `Papers.arxiv_2309_09926.linearComb_taylor_isBigO`,
  `Papers.arxiv_2309_09926.linearComb_taylor_coeffs_isBigO`,
  `Papers.arxiv_2309_09926.vandermonde_divDiff_isBigO`,
  `Papers.arxiv_2309_09926.vandermonde_divDiff_unique_isBigO`,
  `Papers.arxiv_2309_09926.divDiff3_tendsto_taylor`,
  `Papers.arxiv_2309_09926.divDiff4_tendsto_taylor`,
  `Papers.arxiv_2309_09926.divDiff3_taylor_isBigO`,
  `Papers.arxiv_2309_09926.divDiff4_taylor_isBigO`,
  `Papers.arxiv_2309_09926.divDiff3_zero_taylor6`–
  `Papers.arxiv_2309_09926.divDiff4_two_taylor6`.

## Source correspondence

`Dispersive_LR.tex` (Section 3, lines 519–576):
`\label{eqn:Dnm}` (lines 519–532), `\label{Dm}` (lines 533–542), Theorem 1 (lines 544–549),
and $\mathcal{O}(\Delta x^6)$ expansions (lines 566–576).

## Formalization Notes

None (see `SmoothnessWeights.lean` for Errata 4 and 5).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics Matrix Topology

/-! ### 1. Generalized Undivided Differences and Factorial Vandermonde Systems -/

section VandermondeSystems

/-- Scaled Vandermonde matrix $V_{l,j} = s_j^l / l!$ for generalized undivided differences. -/
noncomputable def factorialVandermonde {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (l j : Fin n) ↦ s j ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)

theorem factorialVandermonde_def {n : ℕ} (s : Fin n → ℝ) :
    factorialVandermonde s =
      Matrix.of fun (l j : Fin n) ↦ s j ^ (l : ℕ) / ((l : ℕ).factorial : ℝ) := by rfl

@[simp, grind =] theorem factorialVandermonde_apply {n : ℕ} (s : Fin n → ℝ) (l j : Fin n) :
    factorialVandermonde s l j = s j ^ (l : ℕ) / ((l : ℕ).factorial : ℝ) := by rfl

/-- Factorization of `factorialVandermonde s` via `(Matrix.vandermonde s)ᵀ`. -/
theorem factorialVandermonde_eq_diagonal_mul_vandermonde_transpose {n : ℕ} (s : Fin n → ℝ) :
    factorialVandermonde s =
      Matrix.diagonal (fun l : Fin n ↦ ((l : ℕ).factorial : ℝ)⁻¹) * (Matrix.vandermonde s)ᵀ := by
  ext l j; simp [factorialVandermonde_apply, Matrix.diagonal_mul, div_eq_inv_mul]

/-- Determinant formula for `factorialVandermonde s` via `Matrix.vandermonde`. -/
theorem det_factorialVandermonde {n : ℕ} (s : Fin n → ℝ) :
    (factorialVandermonde s).det =
      (∏ l : Fin n, ((l : ℕ).factorial : ℝ)⁻¹) * (Matrix.vandermonde s).det := by
  rw [factorialVandermonde_eq_diagonal_mul_vandermonde_transpose, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose]

/-- For any injective shift vector `s : Fin n → ℝ`, `factorialVandermonde s` is nonsingular. -/
theorem det_factorialVandermonde_ne_zero {n : ℕ} {s : Fin n → ℝ} (hs : Function.Injective s) :
    (factorialVandermonde s).det ≠ 0 := by
  rw [det_factorialVandermonde]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l : ℕ))))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hs)

/-- Existence and uniqueness of the generalized undivided difference weight vector solving
`factorialVandermonde s *ᵥ a = Pi.single n 1` on any injective node shift vector `s`. -/
theorem existsUnique_factorialVandermonde_mulVec_single {m : ℕ} {s : Fin m → ℝ}
    (hs : Function.Injective s) (n : Fin m) :
    ∃! a : Fin m → ℝ, factorialVandermonde s *ᵥ a = Pi.single n 1 := by
  have hdet : IsUnit (factorialVandermonde s).det :=
    isUnit_iff_ne_zero.mpr (det_factorialVandermonde_ne_zero hs)
  refine ⟨(factorialVandermonde s)⁻¹ *ᵥ Pi.single n 1, ?_, ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro a ha; rw [← ha, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Substencil node shifts relative to $x_{i+1/2}$: $S_0 = \{-5/2,\dots,3/2\}$,
$S_1 = \{-3/2,\dots,5/2\}$, $S_2 = \{-1/2,\dots,7/2\}$. -/
noncomputable def subStencilShift (m : Fin 3) : Fin 5 → ℝ :=
  fun (j : Fin 5) ↦ (m : ℝ) + (j : ℝ) - 5 / 2

theorem subStencilShift_def (m : Fin 3) :
    subStencilShift m = fun (j : Fin 5) ↦ (m : ℝ) + (j : ℝ) - 5 / 2 := by rfl

@[simp, grind =] theorem subStencilShift_apply (m : Fin 3) (j : Fin 5) :
    subStencilShift m j = (m : ℝ) + (j : ℝ) - 5 / 2 := by rfl

/-- Explicit node shift vector for $S_0$. -/
theorem subStencilShift_zero : subStencilShift 0 = ![-5 / 2, -3 / 2, -1 / 2, 1 / 2, 3 / 2] := by
  ext j; fin_cases j <;> norm_num

/-- Explicit node shift vector for $S_1$. -/
theorem subStencilShift_one : subStencilShift 1 = ![-3 / 2, -1 / 2, 1 / 2, 3 / 2, 5 / 2] := by
  ext j; fin_cases j <;> norm_num

/-- Explicit node shift vector for $S_2$. -/
theorem subStencilShift_two : subStencilShift 2 = ![-1 / 2, 1 / 2, 3 / 2, 5 / 2, 7 / 2] := by
  ext j; fin_cases j <;> norm_num

/-- Each substencil shift vector `subStencilShift m` has pairwise distinct nodes. -/
theorem subStencilShift_injective (m : Fin 3) : Function.Injective (subStencilShift m) := by
  intro i j hij; simp only [subStencilShift_apply] at hij
  exact Fin.ext (Nat.cast_injective (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ)))

/-- Third-order generalized undivided difference coefficient vector on substencil $S_m$. -/
noncomputable def dmCoeffs3 : Fin 3 → Fin 5 → ℝ
  | 0 => ![0, -1, 3, -3, 1] | 1 => ![-1, 3, -3, 1, 0] | 2 => ![-2, 7, -9, 5, -1]

/-- Fourth-order generalized undivided difference coefficient vector on substencil $S_m$. -/
noncomputable def dmCoeffs4 (_ : Fin 3) : Fin 5 → ℝ := ![1, -4, 6, -4, 1]

theorem dmCoeffs3_def (m : Fin 3) :
    dmCoeffs3 m = match m with
      | 0 => ![0, -1, 3, -3, 1] | 1 => ![-1, 3, -3, 1, 0] | 2 => ![-2, 7, -9, 5, -1] := by
  fin_cases m <;> rfl

theorem dmCoeffs4_def (m : Fin 3) : dmCoeffs4 m = ![1, -4, 6, -4, 1] := by rfl
@[simp, grind =] theorem dmCoeffs3_zero : dmCoeffs3 0 = ![0, -1, 3, -3, 1] := by rfl
@[simp, grind =] theorem dmCoeffs3_one : dmCoeffs3 1 = ![-1, 3, -3, 1, 0] := by rfl
@[simp, grind =] theorem dmCoeffs3_two : dmCoeffs3 2 = ![-2, 7, -9, 5, -1] := by rfl
@[simp, grind =] theorem dmCoeffs4_eq (m : Fin 3) : dmCoeffs4 m = ![1, -4, 6, -4, 1] := by rfl

/-- `dmCoeffs3 m` solves the $5 \times 5$ factorial Vandermonde system for order $n = 3$. -/
theorem factorialVandermonde_mulVec_dmCoeffs3 (m : Fin 3) :
    factorialVandermonde (subStencilShift m) *ᵥ dmCoeffs3 m = Pi.single 3 1 := by
  ext l; rw [Matrix.mulVec, dotProduct]
  fin_cases m <;> fin_cases l <;> simp [Fin.sum_univ_five, Nat.factorial] <;> norm_num

/-- `dmCoeffs4 m` solves the $5 \times 5$ factorial Vandermonde system for order $n = 4$. -/
theorem factorialVandermonde_mulVec_dmCoeffs4 (m : Fin 3) :
    factorialVandermonde (subStencilShift m) *ᵥ dmCoeffs4 m = Pi.single 4 1 := by
  ext l; rw [Matrix.mulVec, dotProduct]
  fin_cases m <;> fin_cases l <;> simp [Fin.sum_univ_five, Nat.factorial] <;> norm_num

/-- Uniqueness of `dmCoeffs3 m` as a solution to `factorialVandermonde *ᵥ a = Pi.single 3 1`. -/
theorem eq_dmCoeffs3_of_factorialVandermonde_mulVec {m : Fin 3} {a : Fin 5 → ℝ}
    (ha : factorialVandermonde (subStencilShift m) *ᵥ a = Pi.single 3 1) : a = dmCoeffs3 m := by
  obtain ⟨_, _, huniq⟩ := existsUnique_factorialVandermonde_mulVec_single
    (subStencilShift_injective m) 3
  exact (huniq a ha).trans (huniq (dmCoeffs3 m) (factorialVandermonde_mulVec_dmCoeffs3 m)).symm

/-- Uniqueness of `dmCoeffs4 m` as a solution to `factorialVandermonde *ᵥ a = Pi.single 4 1`. -/
theorem eq_dmCoeffs4_of_factorialVandermonde_mulVec {m : Fin 3} {a : Fin 5 → ℝ}
    (ha : factorialVandermonde (subStencilShift m) *ᵥ a = Pi.single 4 1) : a = dmCoeffs4 m := by
  obtain ⟨_, _, huniq⟩ := existsUnique_factorialVandermonde_mulVec_single
    (subStencilShift_injective m) 4
  exact (huniq a ha).trans (huniq (dmCoeffs4 m) (factorialVandermonde_mulVec_dmCoeffs4 m)).symm

/-- Third-order generalized undivided difference $\mathcal{D}_m^3 F$ centered at $x_0$. -/
noncomputable def divDiff3 (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  ∑ j : Fin 5, dmCoeffs3 m j * F (x₀ + subStencilShift m j * Δx)

/-- Fourth-order generalized undivided difference $\mathcal{D}_m^4 F$ centered at $x_0$. -/
noncomputable def divDiff4 (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  ∑ j : Fin 5, dmCoeffs4 m j * F (x₀ + subStencilShift m j * Δx)

theorem divDiff3_def (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3 m F x₀ Δx = ∑ j : Fin 5, dmCoeffs3 m j * F (x₀ + subStencilShift m j * Δx) := by
  rfl

theorem divDiff4_def (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff4 m F x₀ Δx = ∑ j : Fin 5, dmCoeffs4 m j * F (x₀ + subStencilShift m j * Δx) := by
  rfl

/-- Explicit formula for $\mathcal{D}_0^3 F$ matching the stencil $S_0$. -/
theorem divDiff3_zero (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3 0 F x₀ Δx = -F (x₀ - (3 / 2 : ℝ) * Δx) + 3 * F (x₀ - (1 / 2 : ℝ) * Δx) -
      3 * F (x₀ + (1 / 2 : ℝ) * Δx) + F (x₀ + (3 / 2 : ℝ) * Δx) := by
  rw [divDiff3_def, Fin.sum_univ_five]
  simp only [dmCoeffs3_zero, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Explicit formula for $\mathcal{D}_1^3 F$ matching the stencil $S_1$. -/
theorem divDiff3_one (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3 1 F x₀ Δx = -F (x₀ - (3 / 2 : ℝ) * Δx) + 3 * F (x₀ - (1 / 2 : ℝ) * Δx) -
      3 * F (x₀ + (1 / 2 : ℝ) * Δx) + F (x₀ + (3 / 2 : ℝ) * Δx) := by
  rw [divDiff3_def, Fin.sum_univ_five]
  simp only [dmCoeffs3_one, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Explicit formula for $\mathcal{D}_2^3 F$ matching the stencil $S_2$. -/
theorem divDiff3_two (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3 2 F x₀ Δx = -2 * F (x₀ - (1 / 2 : ℝ) * Δx) + 7 * F (x₀ + (1 / 2 : ℝ) * Δx) -
      9 * F (x₀ + (3 / 2 : ℝ) * Δx) + 5 * F (x₀ + (5 / 2 : ℝ) * Δx) -
      F (x₀ + (7 / 2 : ℝ) * Δx) := by
  rw [divDiff3_def, Fin.sum_univ_five]
  simp only [dmCoeffs3_two, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Explicit formula for $\mathcal{D}_0^4 F$ matching the stencil $S_0$. -/
theorem divDiff4_zero (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff4 0 F x₀ Δx = F (x₀ - (5 / 2 : ℝ) * Δx) - 4 * F (x₀ - (3 / 2 : ℝ) * Δx) +
      6 * F (x₀ - (1 / 2 : ℝ) * Δx) - 4 * F (x₀ + (1 / 2 : ℝ) * Δx) +
      F (x₀ + (3 / 2 : ℝ) * Δx) := by
  rw [divDiff4_def, Fin.sum_univ_five]
  simp only [dmCoeffs4_eq, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Explicit formula for $\mathcal{D}_1^4 F$ matching the stencil $S_1$. -/
theorem divDiff4_one (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff4 1 F x₀ Δx = F (x₀ - (3 / 2 : ℝ) * Δx) - 4 * F (x₀ - (1 / 2 : ℝ) * Δx) +
      6 * F (x₀ + (1 / 2 : ℝ) * Δx) - 4 * F (x₀ + (3 / 2 : ℝ) * Δx) +
      F (x₀ + (5 / 2 : ℝ) * Δx) := by
  rw [divDiff4_def, Fin.sum_univ_five]
  simp only [dmCoeffs4_eq, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Explicit formula for $\mathcal{D}_2^4 F$ matching the stencil $S_2$. -/
theorem divDiff4_two (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff4 2 F x₀ Δx = F (x₀ - (1 / 2 : ℝ) * Δx) - 4 * F (x₀ + (1 / 2 : ℝ) * Δx) +
      6 * F (x₀ + (3 / 2 : ℝ) * Δx) - 4 * F (x₀ + (5 / 2 : ℝ) * Δx) +
      F (x₀ + (7 / 2 : ℝ) * Δx) := by
  rw [divDiff4_def, Fin.sum_univ_five]
  simp only [dmCoeffs4_eq, subStencilShift_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Coincidence $\mathcal{D}_0^3 F = \mathcal{D}_1^3 F$. -/
theorem divDiff3_zero_eq_one (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    divDiff3 0 F x₀ Δx = divDiff3 1 F x₀ Δx := by rw [divDiff3_zero, divDiff3_one]

private theorem sum_dmCoeffs3 (m : Fin 3) : ∑ j : Fin 5, dmCoeffs3 m j = 0 := by
  fin_cases m <;>
    (rw [Fin.sum_univ_five]; norm_num [dmCoeffs3_zero, dmCoeffs3_one, dmCoeffs3_two])

private theorem sum_dmCoeffs4 (m : Fin 3) : ∑ j : Fin 5, dmCoeffs4 m j = 0 := by
  rw [Fin.sum_univ_five, dmCoeffs4_eq]; norm_num

@[simp] theorem divDiff3_const (m : Fin 3) (c x₀ Δx : ℝ) : divDiff3 m (fun _ ↦ c) x₀ Δx = 0 := by
  rw [divDiff3_def, ← Finset.sum_mul, sum_dmCoeffs3 m, zero_mul]

@[simp] theorem divDiff4_const (m : Fin 3) (c x₀ Δx : ℝ) : divDiff4 m (fun _ ↦ c) x₀ Δx = 0 := by
  rw [divDiff4_def, ← Finset.sum_mul, sum_dmCoeffs4 m, zero_mul]

@[simp, grind =] theorem divDiff3_zero_step (m : Fin 3) (F : ℝ → ℝ) (x₀ : ℝ) :
    divDiff3 m F x₀ 0 = 0 := by
  rw [divDiff3_def]; simp only [mul_zero, add_zero, ← Finset.sum_mul, sum_dmCoeffs3 m, zero_mul]

@[simp, grind =] theorem divDiff4_zero_step (m : Fin 3) (F : ℝ → ℝ) (x₀ : ℝ) :
    divDiff4 m F x₀ 0 = 0 := by
  rw [divDiff4_def]; simp only [mul_zero, add_zero, ← Finset.sum_mul, sum_dmCoeffs4 m, zero_mul]

end VandermondeSystems

/-! ### 2. General Vandermonde Convergence Theorem and `O(Δx^6)` Taylor Expansions -/

section TaylorAnalysis

theorem isBigO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

/-- Monotonicity of polynomial order near zero: `Δx ^ n = O(Δx ^ m)` as `Δx → 0` when `m ≤ n`. -/
theorem isBigO_pow_le_of_nhds_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun Δx : ℝ ↦ Δx ^ n) =O[𝓝 0] fun Δx ↦ Δx ^ m := by
  have h1 : (fun Δx : ℝ ↦ Δx ^ (n - m)) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with Δx hΔx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_pow]
    exact pow_le_one₀ (abs_nonneg Δx) hΔx.le
  simpa [← pow_add, Nat.sub_add_cancel hmn] using
    h1.mul (Asymptotics.isBigO_refl (fun Δx : ℝ ↦ Δx ^ m) (𝓝 0))

theorem taylor_trunc_isBigO_of_contDiffOn_Ioo {α β x₀ : ℝ} {N : ℕ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ N F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ F (x₀ + c * Δx) -
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * iteratedDeriv k F x₀) * (c * Δx) ^ k)
      =O[𝓝 0] fun Δx ↦ Δx ^ N := by
  have htay_nhds : (fun x : ℝ ↦ F x - taylorWithinEval F N (Set.Ioo α β) x₀ x) =o[𝓝 x₀]
      fun x ↦ (x - x₀) ^ N := by
    simpa only [IsOpen.nhdsWithin_eq isOpen_Ioo hx₀] using
      taylor_isLittleO (convex_Ioo α β) hx₀ hF
  have htay_O : (fun x : ℝ ↦ F x -
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * iteratedDeriv k F x₀) * (x - x₀) ^ k) =O[𝓝 x₀]
      fun x ↦ (x - x₀) ^ N := by
    refine (htay_nhds.isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      ((N.factorial : ℝ)⁻¹ * iteratedDeriv N F x₀))).congr_left fun x ↦ ?_
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hcongr : ∑ k ∈ Finset.range N,
          ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDerivWithin k F (Set.Ioo α β) x₀ =
        ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * iteratedDeriv k F x₀) * (x - x₀) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx₀, smul_eq_mul]; ring
    rw [hcongr, iteratedDerivWithin_of_isOpen isOpen_Ioo hx₀, smul_eq_mul]; ring
  have htend : Tendsto (fun Δx : ℝ ↦ x₀ + c * Δx) (𝓝 0) (𝓝 x₀) := by
    have hc : Continuous (fun Δx : ℝ ↦ x₀ + c * Δx) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun Δx : ℝ ↦ (x₀ + c * Δx - x₀) ^ N) =O[𝓝 0] fun Δx ↦ Δx ^ N := by
    rw [show (fun Δx : ℝ ↦ (x₀ + c * Δx - x₀) ^ N) = fun Δx ↦ c ^ N * Δx ^ N by
      ext Δx; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun Δx ↦ ?_
  simp only [Function.comp_apply, add_sub_cancel_left]

/-- Arbitrary-order Taylor expansion of a finite linear combination `∑ j, a j * F (x₀ + s j * Δx)`
around `x₀ ∈ Set.Ioo α β` under `ContDiffOn ℝ N F (Set.Ioo α β)`. -/
theorem linearComb_taylor_isBigO {n_m N : ℕ} (s a : Fin n_m → ℝ)
    {α β x₀ : ℝ} {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hF : ContDiffOn ℝ N F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (∑ j : Fin n_m, a j * F (x₀ + s j * Δx)) -
      ∑ k ∈ Finset.range N,
        ((k.factorial : ℝ)⁻¹ * (∑ j : Fin n_m, a j * s j ^ k) * iteratedDeriv k F x₀) *
          Δx ^ k) =O[𝓝 0] fun Δx ↦ Δx ^ N := by
  refine (isBigO_fun_sum (s := Finset.univ) fun j _ ↦
    (taylor_trunc_isBigO_of_contDiffOn_Ioo hx₀ hF (s j)).const_mul_left (a j)).congr_left
    fun Δx ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]; ring

/-- General Vandermonde convergence theorem: for any `n_m`, shift vector `s : Fin n_m → ℝ`, and
solution `a : Fin n_m → ℝ` of `factorialVandermonde s *ᵥ a = Pi.single n 1`, evaluating on any
`F ∈ C^{n_m}(Ioo α β)` gives `Δx ^ n * F^{(n)}(x₀) + O(Δx ^ n_m)`. -/
theorem vandermonde_divDiff_isBigO {n_m : ℕ} {s a : Fin n_m → ℝ} {n : Fin n_m}
    (ha : factorialVandermonde s *ᵥ a = Pi.single n 1)
    {α β x₀ : ℝ} {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hF : ContDiffOn ℝ n_m F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (∑ j : Fin n_m, a j * F (x₀ + s j * Δx)) -
      Δx ^ (n : ℕ) * iteratedDeriv (n : ℕ) F x₀) =O[𝓝 0] fun Δx ↦ Δx ^ n_m := by
  refine (linearComb_taylor_isBigO s a hx₀ hF).congr_left fun Δx ↦ ?_
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ l : Fin n_m,
      (((l : ℕ).factorial : ℝ)⁻¹ * (∑ j : Fin n_m, a j * s j ^ (l : ℕ)) *
          iteratedDeriv (l : ℕ) F x₀) * Δx ^ (l : ℕ) =
        if l = n then Δx ^ (n : ℕ) * iteratedDeriv (n : ℕ) F x₀ else 0 := by
    intro l
    have hl := congrFun ha l
    rw [Matrix.mulVec, dotProduct] at hl
    have hcoeff : ((l : ℕ).factorial : ℝ)⁻¹ * ∑ j : Fin n_m, a j * s j ^ (l : ℕ) =
        (Pi.single n 1 : Fin n_m → ℝ) l := by
      rw [← hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [factorialVandermonde_apply, div_eq_inv_mul]; ring
    rw [hcoeff]
    by_cases hln : l = n
    · subst hln; simp; ring
    · simp [hln]
  simp_rw [hterm]; simp

/-- Unique-solution form of `vandermonde_divDiff_isBigO` for any injective shift vector `s` and
order `n : Fin n_m`. -/
theorem vandermonde_divDiff_unique_isBigO {n_m : ℕ} {s : Fin n_m → ℝ}
    (hs : Function.Injective s) (n : Fin n_m)
    {α β x₀ : ℝ} {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hF : ContDiffOn ℝ n_m F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦
      (∑ j : Fin n_m, ((factorialVandermonde s)⁻¹ *ᵥ Pi.single n 1) j * F (x₀ + s j * Δx)) -
        Δx ^ (n : ℕ) * iteratedDeriv (n : ℕ) F x₀) =O[𝓝 0] fun Δx ↦ Δx ^ n_m := by
  have hdet : IsUnit (factorialVandermonde s).det :=
    isUnit_iff_ne_zero.mpr (det_factorialVandermonde_ne_zero hs)
  have ha : factorialVandermonde s *ᵥ ((factorialVandermonde s)⁻¹ *ᵥ Pi.single n 1) =
      Pi.single n 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact vandermonde_divDiff_isBigO ha hx₀ hF

/-- Fifth-order accuracy of $\mathcal{D}_m^3 F$ around $x_0 \in (\alpha, \beta)$ for
$F \in C^5(\alpha, \beta)$. -/
theorem divDiff3_tendsto_taylor (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff3 m F x₀ Δx - Δx ^ 3 * iteratedDeriv 3 F x₀) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 := by
  rw [show (fun Δx ↦ divDiff3 m F x₀ Δx - Δx ^ 3 * iteratedDeriv 3 F x₀) =
    fun Δx ↦ (∑ j : Fin 5, dmCoeffs3 m j * F (x₀ + subStencilShift m j * Δx)) -
      Δx ^ 3 * iteratedDeriv 3 F x₀ from funext fun Δx ↦ by rw [divDiff3_def]]
  exact vandermonde_divDiff_isBigO (factorialVandermonde_mulVec_dmCoeffs3 m) hx₀ hF

/-- Fifth-order accuracy of $\mathcal{D}_m^4 F$ around $x_0 \in (\alpha, \beta)$ for
$F \in C^5(\alpha, \beta)$. -/
theorem divDiff4_tendsto_taylor (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff4 m F x₀ Δx - Δx ^ 4 * iteratedDeriv 4 F x₀) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 := by
  rw [show (fun Δx ↦ divDiff4 m F x₀ Δx - Δx ^ 4 * iteratedDeriv 4 F x₀) =
    fun Δx ↦ (∑ j : Fin 5, dmCoeffs4 m j * F (x₀ + subStencilShift m j * Δx)) -
      Δx ^ 4 * iteratedDeriv 4 F x₀ from funext fun Δx ↦ by rw [divDiff4_def]]
  exact vandermonde_divDiff_isBigO (factorialVandermonde_mulVec_dmCoeffs4 m) hx₀ hF

/-- Exact Taylor moment coefficients for `divDiff3 m` through order 8. -/
noncomputable def dm3TaylorCoeff (m : Fin 3) (k : ℕ) : ℝ :=
  match m, k with
  | _, 3 => 1 | 0, 5 | 1, 5 => 1 / 8 | 0, 7 | 1, 7 => 13 / 1920
  | 2, 5 => -7 / 8 | 2, 6 => -1 | 2, 7 => -449 / 640 | 2, 8 => -3 / 8
  | _, _ => 0

/-- Exact Taylor moment coefficients for `divDiff4 m` through order 8. -/
noncomputable def dm4TaylorCoeff (m : Fin 3) (k : ℕ) : ℝ :=
  match m, k with
  | _, 4 => 1 | 0, 5 => -1 / 2 | 1, 5 => 1 / 2 | 2, 5 => 3 / 2
  | 0, 6 | 1, 6 => 7 / 24 | 2, 6 => 31 / 24
  | 0, 7 => -5 / 48 | 1, 7 => 5 / 48 | 2, 7 => 13 / 16
  | 0, 8 | 1, 8 => 23 / 640 | 2, 8 => 263 / 640
  | _, _ => 0

theorem dm3TaylorCoeff_def (m : Fin 3) (k : ℕ) :
    dm3TaylorCoeff m k = match m, k with
      | _, 3 => 1 | 0, 5 | 1, 5 => 1 / 8 | 0, 7 | 1, 7 => 13 / 1920
      | 2, 5 => -7 / 8 | 2, 6 => -1 | 2, 7 => -449 / 640 | 2, 8 => -3 / 8
      | _, _ => 0 := by rfl

theorem dm4TaylorCoeff_def (m : Fin 3) (k : ℕ) :
    dm4TaylorCoeff m k = match m, k with
      | _, 4 => 1 | 0, 5 => -1 / 2 | 1, 5 => 1 / 2 | 2, 5 => 3 / 2
      | 0, 6 | 1, 6 => 7 / 24 | 2, 6 => 31 / 24
      | 0, 7 => -5 / 48 | 1, 7 => 5 / 48 | 2, 7 => 13 / 16
      | 0, 8 | 1, 8 => 23 / 640 | 2, 8 => 263 / 640
      | _, _ => 0 := by rfl

private theorem divDiff3_moment (m : Fin 3) {k : ℕ} (hk : k < 9) :
    (k.factorial : ℝ)⁻¹ * ∑ j : Fin 5, dmCoeffs3 m j * subStencilShift m j ^ k =
      dm3TaylorCoeff m k := by
  rw [Fin.sum_univ_five]; simp only [subStencilShift_apply]
  fin_cases m <;> dsimp <;> interval_cases k <;>
    norm_num [dmCoeffs3_zero, dmCoeffs3_one, dmCoeffs3_two, dm3TaylorCoeff_def, Nat.factorial]

private theorem divDiff4_moment (m : Fin 3) {k : ℕ} (hk : k < 9) :
    (k.factorial : ℝ)⁻¹ * ∑ j : Fin 5, dmCoeffs4 m j * subStencilShift m j ^ k =
      dm4TaylorCoeff m k := by
  rw [Fin.sum_univ_five]; simp only [subStencilShift_apply, dmCoeffs4_eq]
  fin_cases m <;> interval_cases k <;> norm_num [dm4TaylorCoeff_def, Nat.factorial]

/-- Coefficient-table form of `linearComb_taylor_isBigO` for arbitrary `c : ℕ → ℝ`. -/
theorem linearComb_taylor_coeffs_isBigO {n_m N : ℕ} (s a : Fin n_m → ℝ)
    {α β x₀ : ℝ} {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hF : ContDiffOn ℝ N F (Set.Ioo α β)) (c : ℕ → ℝ)
    (hc : ∀ k < N, (k.factorial : ℝ)⁻¹ * ∑ j : Fin n_m, a j * s j ^ k = c k) :
    (fun Δx : ℝ ↦ (∑ j : Fin n_m, a j * F (x₀ + s j * Δx)) -
      ∑ k ∈ Finset.range N, (c k * iteratedDeriv k F x₀) * Δx ^ k) =O[𝓝 0] fun Δx ↦ Δx ^ N := by
  refine (linearComb_taylor_isBigO s a hx₀ hF).congr_left fun Δx ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [hc k (Finset.mem_range.mp hk)]

/-- Taylor expansion of `divDiff3 m F x₀ Δx` through order `N ≤ 9`. -/
theorem divDiff3_taylor_isBigO (m : Fin 3) {N : ℕ} (hN : N ≤ 9) {α β x₀ : ℝ}
    {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ N F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff3 m F x₀ Δx -
      ∑ k ∈ Finset.range N, (dm3TaylorCoeff m k * iteratedDeriv k F x₀) * Δx ^ k) =O[𝓝 0]
      fun Δx ↦ Δx ^ N :=
  (linearComb_taylor_coeffs_isBigO (subStencilShift m) (dmCoeffs3 m) hx₀ hF
    (dm3TaylorCoeff m) fun _ hk ↦ divDiff3_moment m (lt_of_lt_of_le hk hN)).congr_left
    fun Δx ↦ by rw [divDiff3_def]

/-- Taylor expansion of `divDiff4 m F x₀ Δx` through order `N ≤ 9`. -/
theorem divDiff4_taylor_isBigO (m : Fin 3) {N : ℕ} (hN : N ≤ 9) {α β x₀ : ℝ}
    {F : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ N F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff4 m F x₀ Δx -
      ∑ k ∈ Finset.range N, (dm4TaylorCoeff m k * iteratedDeriv k F x₀) * Δx ^ k) =O[𝓝 0]
      fun Δx ↦ Δx ^ N :=
  (linearComb_taylor_coeffs_isBigO (subStencilShift m) (dmCoeffs4 m) hx₀ hF
    (dm4TaylorCoeff m) fun _ hk ↦ divDiff4_moment m (lt_of_lt_of_le hk hN)).congr_left
    fun Δx ↦ by rw [divDiff4_def]

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_0^3 F$. -/
theorem divDiff3_zero_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff3 0 F x₀ Δx -
      (Δx ^ 3 * iteratedDeriv 3 F x₀ + (1 / 8 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  refine (divDiff3_taylor_isBigO 0 (N := 6) (by decide) hx₀ hF).congr_left fun _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dm3TaylorCoeff_def]; ring

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_1^3 F$. -/
theorem divDiff3_one_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff3 1 F x₀ Δx -
      (Δx ^ 3 * iteratedDeriv 3 F x₀ + (1 / 8 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  simpa only [← divDiff3_zero_eq_one] using divDiff3_zero_taylor6 hx₀ hF

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_2^3 F$. -/
theorem divDiff3_two_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff3 2 F x₀ Δx -
      (Δx ^ 3 * iteratedDeriv 3 F x₀ - (7 / 8 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  refine (divDiff3_taylor_isBigO 2 (N := 6) (by decide) hx₀ hF).congr_left fun _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dm3TaylorCoeff_def]; ring

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_0^4 F$. -/
theorem divDiff4_zero_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff4 0 F x₀ Δx -
      (Δx ^ 4 * iteratedDeriv 4 F x₀ - (1 / 2 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  refine (divDiff4_taylor_isBigO 0 (N := 6) (by decide) hx₀ hF).congr_left fun _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dm4TaylorCoeff_def]; ring

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_1^4 F$. -/
theorem divDiff4_one_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff4 1 F x₀ Δx -
      (Δx ^ 4 * iteratedDeriv 4 F x₀ + (1 / 2 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  refine (divDiff4_taylor_isBigO 1 (N := 6) (by decide) hx₀ hF).congr_left fun _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dm4TaylorCoeff_def]; ring

/-- Higher-order $\mathcal{O}(\Delta x^6)$ expansion for $\mathcal{D}_2^4 F$. -/
theorem divDiff4_two_taylor6 {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ divDiff4 2 F x₀ Δx -
      (Δx ^ 4 * iteratedDeriv 4 F x₀ + (3 / 2 : ℝ) * Δx ^ 5 * iteratedDeriv 5 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 6 := by
  refine (divDiff4_taylor_isBigO 2 (N := 6) (by decide) hx₀ hF).congr_left fun _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dm4TaylorCoeff_def]; ring

end TaylorAnalysis

end Papers.arxiv_2309_09926
