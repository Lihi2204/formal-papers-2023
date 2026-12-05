module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Biperiodic Kernels and Normalized Norms for Finite Field van der Corput Differencing

This module develops two-variable `c`-periodicity and the normalized `ℓ²` and `(2, ∞)` row norms
from Section 1 of Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing"
(`arXiv:2312.02525v1`):

1. Two-variable `c`-periodicity (`Papers.arxiv_2312_02525.IsBiperiodic`) for complex kernels
   `K : ℤ → ℤ → ℂ`.
2. The `1 / N`-normalized dyadic `ℓ²` norm (`Papers.arxiv_2312_02525.dyadicL2Norm`) on
   `[N, 2N)`.
3. Row mean-squares modulo `c` (`Papers.arxiv_2312_02525.rowMeanSq`), together with both the
   coprime-restricted row `(2, ∞)` norm (`Papers.arxiv_2312_02525.coprimeRowNorm`) and the
   unrestricted row `(2, ∞)` norm (`Papers.arxiv_2312_02525.fullRowNorm`).

## Main declarations

- `Papers.arxiv_2312_02525.IsBiperiodic`: two-variable `c`-periodicity of `K : ℤ → ℤ → ℂ`.
- `Papers.arxiv_2312_02525.dyadicL2Norm`: normalized dyadic `ℓ²` norm on `[N, 2N)`.
- `Papers.arxiv_2312_02525.rowMeanSq`: normalized row `ℓ²` mean-square modulo `c`.
- `Papers.arxiv_2312_02525.coprimeRowNorm`: coprime-restricted row `(2, ∞)` norm modulo `c`.
- `Papers.arxiv_2312_02525.fullRowNorm`: unrestricted row `(2, ∞)` norm modulo `c`.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), `\label{introduction}`:
  normalized dyadic norm `‖α‖₂` (line 70, `dyadicL2Norm`) and row `(2, ∞)` norm `\label{eq:K-norm}`
  (line 74, `coprimeRowNorm` and `fullRowNorm`).

## Formalization Notes

In `arXiv:2312.02525v1`, `\label{eq:K-norm}` (line 74) restricts the supremum in `‖K‖_{2,∞}` to
rows `m` satisfying `(m, c) = 1`, matching the reduction in Section 3 (line 134). For general
sequences `α` supported on integers sharing a common factor with `c > 1` (permitted by
`\label{thm:main}`, lines 85–92), controlling the diagonal terms requires bounding `rowMeanSq c K m`
across non-coprime rows as well. Both `coprimeRowNorm` and `fullRowNorm` (supremum over all
`m : ℤ`) are developed here.
-/

public section

namespace Papers.arxiv_2312_02525

/-! ### 1. Two-variable `c`-periodicity -/

/-- A two-variable kernel `K : ℤ → ℤ → ℂ` is `c`-periodic in both arguments if shifting either
argument by `(c : ℤ)` leaves `K` unchanged. -/
def IsBiperiodic (c : ℕ) (K : ℤ → ℤ → ℂ) : Prop :=
  (∀ m n : ℤ, K (m + (c : ℤ)) n = K m n) ∧ (∀ m n : ℤ, K m (n + (c : ℤ)) = K m n)

/-- Definitional equality for `IsBiperiodic`. -/
theorem isBiperiodic_def (c : ℕ) (K : ℤ → ℤ → ℂ) :
    IsBiperiodic c K =
      ((∀ m n : ℤ, K (m + (c : ℤ)) n = K m n) ∧ (∀ m n : ℤ, K m (n + (c : ℤ)) = K m n)) := by
  rfl

@[simp, grind =]
theorem isBiperiodic_iff {c : ℕ} {K : ℤ → ℤ → ℂ} :
    IsBiperiodic c K ↔
      (∀ m n : ℤ, K (m + (c : ℤ)) n = K m n) ∧ (∀ m n : ℤ, K m (n + (c : ℤ)) = K m n) := by
  rfl

/-- Every two-variable kernel is `0`-biperiodic. -/
theorem isBiperiodic_zero (K : ℤ → ℤ → ℂ) : IsBiperiodic 0 K := by
  simp [IsBiperiodic]

/-- Left periodicity of a biperiodic kernel `K` for fixed second argument `n`. -/
theorem IsBiperiodic.periodic_left {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (n : ℤ) :
    Function.Periodic (fun m ↦ K m n) (c : ℤ) :=
  fun m ↦ hK.1 m n

/-- Right periodicity of a biperiodic kernel `K` for fixed first argument `m`. -/
theorem IsBiperiodic.periodic_right {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (m : ℤ) :
    Function.Periodic (K m) (c : ℤ) :=
  hK.2 m

/-- Shifting the first argument of a `c`-biperiodic kernel by an integer multiple of `c`. -/
theorem IsBiperiodic.add_int_mul_left {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (m n k : ℤ) : K (m + k * (c : ℤ)) n = K m n :=
  (hK.periodic_left n).int_mul k m

/-- Shifting the second argument of a `c`-biperiodic kernel by an integer multiple of `c`. -/
theorem IsBiperiodic.add_int_mul_right {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (m n k : ℤ) : K m (n + k * (c : ℤ)) = K m n :=
  (hK.periodic_right m).int_mul k n

/-- Reducing the first argument modulo `c` preserves a `c`-biperiodic kernel. -/
theorem IsBiperiodic.emod_left {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (m n : ℤ) :
    K (m % (c : ℤ)) n = K m n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv m (c : ℤ), mul_comm (c : ℤ)]
  exact (hK.add_int_mul_left (m % (c : ℤ)) n (m / (c : ℤ))).symm

/-- Reducing the second argument modulo `c` preserves a `c`-biperiodic kernel. -/
theorem IsBiperiodic.emod_right {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (m n : ℤ) :
    K m (n % (c : ℤ)) = K m n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n (c : ℤ), mul_comm (c : ℤ)]
  exact (hK.add_int_mul_right m (n % (c : ℤ)) (n / (c : ℤ))).symm

/-- Constant kernels are `c`-biperiodic for every modulus `c`. -/
theorem isBiperiodic_const (c : ℕ) (z : ℂ) : IsBiperiodic c (fun _ _ ↦ z) := by
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Pointwise sum of two `c`-biperiodic kernels is `c`-biperiodic. -/
theorem IsBiperiodic.add {c : ℕ} {K₁ K₂ : ℤ → ℤ → ℂ}
    (h₁ : IsBiperiodic c K₁) (h₂ : IsBiperiodic c K₂) :
    IsBiperiodic c (fun m n ↦ K₁ m n + K₂ m n) :=
  ⟨fun m n ↦ by simp [h₁.1 m n, h₂.1 m n], fun m n ↦ by simp [h₁.2 m n, h₂.2 m n]⟩

/-- Pointwise difference of two `c`-biperiodic kernels is `c`-biperiodic. -/
theorem IsBiperiodic.sub {c : ℕ} {K₁ K₂ : ℤ → ℤ → ℂ}
    (h₁ : IsBiperiodic c K₁) (h₂ : IsBiperiodic c K₂) :
    IsBiperiodic c (fun m n ↦ K₁ m n - K₂ m n) :=
  ⟨fun m n ↦ by simp [h₁.1 m n, h₂.1 m n], fun m n ↦ by simp [h₁.2 m n, h₂.2 m n]⟩

/-- Scalar multiple of a `c`-biperiodic kernel is `c`-biperiodic. -/
theorem IsBiperiodic.smul {R : Type*} [SMul R ℂ] {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (r : R) : IsBiperiodic c (fun m n ↦ r • K m n) :=
  ⟨fun m n ↦ by simp [hK.1 m n], fun m n ↦ by simp [hK.2 m n]⟩

/-- Constant complex multiple of a `c`-biperiodic kernel is `c`-biperiodic. -/
theorem IsBiperiodic.const_mul {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (z : ℂ) : IsBiperiodic c (fun m n ↦ z * K m n) :=
  hK.smul z

/-- Pointwise complex conjugate of a `c`-biperiodic kernel is `c`-biperiodic. -/
theorem IsBiperiodic.conj {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    IsBiperiodic c (fun m n ↦ starRingEnd ℂ (K m n)) :=
  ⟨fun m n ↦ by simp [hK.1 m n], fun m n ↦ by simp [hK.2 m n]⟩

/-! ### 2. Normalized dyadic `ℓ²` norm -/

private lemma card_dyadicIco (N : ℕ) : (Finset.Ico (N : ℤ) (2 * (N : ℤ))).card = N := by
  rw [Int.card_Ico]
  omega

/-- The `1 / N`-normalized dyadic `ℓ²` norm of a sequence `α : ℤ → ℂ` on `[N, 2N)`, defined by
`√(N⁻¹ * ∑ n ∈ [N, 2N), ‖α n‖ ^ 2)`. -/
noncomputable def dyadicL2Norm (N : ℕ) (α : ℤ → ℂ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2)

/-- Definitional equality for `dyadicL2Norm`. -/
theorem dyadicL2Norm_def (N : ℕ) (α : ℤ → ℂ) :
    dyadicL2Norm N α =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem dyadicL2Norm_zero_left (α : ℤ → ℂ) : dyadicL2Norm 0 α = 0 := by
  simp [dyadicL2Norm]

@[simp, grind =]
theorem dyadicL2Norm_zero_right (N : ℕ) : dyadicL2Norm N (fun _ ↦ (0 : ℂ)) = 0 := by
  simp [dyadicL2Norm]

/-- Nonnegativity of `dyadicL2Norm`. -/
theorem dyadicL2Norm_nonneg (N : ℕ) (α : ℤ → ℂ) : 0 ≤ dyadicL2Norm N α :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_dyadicL2Norm (N : ℕ) (α : ℤ → ℂ) :
    dyadicL2Norm N α ^ 2 = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2 := by
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unnormalized dyadic sum of squares expressed via `dyadicL2Norm`. -/
theorem sum_norm_sq_eq_mul_sq_dyadicL2Norm (N : ℕ) (α : ℤ → ℂ) :
    (∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2) = (N : ℝ) * dyadicL2Norm N α ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [sq_dyadicL2Norm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

@[simp]
theorem dyadicL2Norm_conj (N : ℕ) (α : ℤ → ℂ) :
    dyadicL2Norm N (fun n ↦ starRingEnd ℂ (α n)) = dyadicL2Norm N α := by
  simp [dyadicL2Norm]

/-- Scaling homogeneity of `dyadicL2Norm` under multiplication by a complex constant. -/
theorem dyadicL2Norm_const_mul (N : ℕ) (z : ℂ) (α : ℤ → ℂ) :
    dyadicL2Norm N (fun n ↦ z * α n) = ‖z‖ * dyadicL2Norm N α := by
  rw [dyadicL2Norm_def, dyadicL2Norm_def]
  have hsum :
      (∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖z * α n‖ ^ 2) =
        ‖z‖ ^ 2 * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, mul_pow]
  rw [hsum, show (N : ℝ)⁻¹ * (‖z‖ ^ 2 * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2) =
      ‖z‖ ^ 2 * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z)]

/-- Evaluation of `dyadicL2Norm` on a constant sequence when `0 < N`. -/
theorem dyadicL2Norm_const {N : ℕ} (hN : 0 < N) (z : ℂ) :
    dyadicL2Norm N (fun _ ↦ z) = ‖z‖ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [dyadicL2Norm_def, Finset.sum_const, card_dyadicIco, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN', one_mul, Real.sqrt_sq (norm_nonneg z)]

/-- `dyadicL2Norm` depends only on the values of `α` on `Finset.Ico (N : ℤ) (2 * N)`. -/
theorem dyadicL2Norm_congr {N : ℕ} {α β : ℤ → ℂ}
    (h : ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), α n = β n) :
    dyadicL2Norm N α = dyadicL2Norm N β := by
  rw [dyadicL2Norm_def, dyadicL2Norm_def]
  congr 2
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- Pointwise norm monotonicity for `dyadicL2Norm` on `[N, 2N)`. -/
theorem dyadicL2Norm_mono {N : ℕ} {α β : ℤ → ℂ}
    (h : ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ≤ ‖β n‖) :
    dyadicL2Norm N α ≤ dyadicL2Norm N β := by
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2

@[simp]
theorem dyadicL2Norm_eq_zero_iff {N : ℕ} {α : ℤ → ℂ} :
    dyadicL2Norm N α = 0 ↔ ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), α n = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [dyadicL2Norm_def, Real.sqrt_eq_zero (mul_nonneg hNpos.le hsum_nonneg),
      mul_eq_zero, or_iff_right hNpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp

/-- Cauchy–Schwarz bound for the `ℓ¹` sum over `[N, 2N)` in terms of `dyadicL2Norm`. -/
theorem sum_norm_Ico_le_dyadicL2Norm (N : ℕ) (α : ℤ → ℂ) :
    ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ≤ (N : ℝ) * dyadicL2Norm N α := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico (N : ℤ) (2 * (N : ℤ)))
      (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖α n‖)
    simp only [one_mul, one_pow, Finset.sum_const, card_dyadicIco, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans_eq ?_
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hNne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc
      Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2) =
          (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            ((Real.sqrt (N : ℝ))⁻¹ *
              Real.sqrt (∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖α n‖ ^ 2)) := by
        field_simp [hNne]
      _ = (N : ℝ) * dyadicL2Norm N α := by
        rw [Real.mul_self_sqrt hNpos.le, dyadicL2Norm_def,
          Real.sqrt_mul (inv_nonneg.mpr hNpos.le), Real.sqrt_inv]

/-! ### 3. Row mean-square and `(2, ∞)` norms -/

/-- The normalized row `ℓ²` mean-square of `K : ℤ → ℤ → ℂ` at row `m` modulo `c`:
`c⁻¹ * ∑ x ∈ Finset.range c, ‖K m x‖ ^ 2`. -/
noncomputable def rowMeanSq (c : ℕ) (K : ℤ → ℤ → ℂ) (m : ℤ) : ℝ :=
  (c : ℝ)⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2

/-- Definitional equality for `rowMeanSq`. -/
theorem rowMeanSq_def (c : ℕ) (K : ℤ → ℤ → ℂ) (m : ℤ) :
    rowMeanSq c K m = (c : ℝ)⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem rowMeanSq_zero_mod (K : ℤ → ℤ → ℂ) (m : ℤ) : rowMeanSq 0 K m = 0 := by
  simp [rowMeanSq]

/-- Nonnegativity of `rowMeanSq`. -/
theorem rowMeanSq_nonneg (c : ℕ) (K : ℤ → ℤ → ℂ) (m : ℤ) : 0 ≤ rowMeanSq c K m :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg c)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unnormalized row sum of squares modulo `c` expressed via `rowMeanSq`. -/
theorem sum_range_norm_sq_eq_mul_rowMeanSq (c : ℕ) (K : ℤ → ℤ → ℂ) (m : ℤ) :
    (∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2) = (c : ℝ) * rowMeanSq c K m := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [rowMeanSq_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc), one_mul]

/-- Periodicity of `rowMeanSq c K` for a `c`-biperiodic kernel `K`. -/
theorem IsBiperiodic.rowMeanSq_periodic {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    Function.Periodic (rowMeanSq c K) (c : ℤ) := by
  intro m
  simp only [rowMeanSq, hK.1 m]

/-- Reducing `m` modulo `c` preserves `rowMeanSq c K` for a `c`-biperiodic kernel `K`. -/
theorem IsBiperiodic.rowMeanSq_emod {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (m : ℤ) :
    rowMeanSq c K (m % (c : ℤ)) = rowMeanSq c K m := by
  simp only [rowMeanSq, hK.emod_left m]

@[simp]
theorem rowMeanSq_const {c : ℕ} (hc : 0 < c) (z : ℂ) (m : ℤ) :
    rowMeanSq c (fun _ _ ↦ z) m = ‖z‖ ^ 2 := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [rowMeanSq_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc', one_mul]

/-- Pointwise bound on `rowMeanSq c K m` from a uniform bound on `‖K m (x : ℤ)‖`. -/
theorem rowMeanSq_le_of_norm_le {c : ℕ} {K : ℤ → ℤ → ℂ} {m : ℤ} {B : ℝ}
    (hK : ∀ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ≤ B) : rowMeanSq c K m ≤ B ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [sq_nonneg B]
  · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [rowMeanSq_def]
    calc
      (c : ℝ)⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 ≤
          (c : ℝ)⁻¹ * ∑ _x ∈ Finset.range c, B ^ 2 := by
        gcongr with x hx
        exact hK x hx
      _ = B ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hc_pos.ne', one_mul]

/-- Vanishing of `rowMeanSq c K m` implies `K m x = 0` for all `x ∈ Finset.range c` (and hence all
`x : ℤ` when `K` is `c`-biperiodic). -/
theorem eq_zero_of_rowMeanSq_eq_zero {c : ℕ} {K : ℤ → ℤ → ℂ} {m : ℤ}
    (hzero : rowMeanSq c K m = 0) {x : ℕ} (hx : x ∈ Finset.range c) : K m (x : ℤ) = 0 := by
  have hsum : ∑ y ∈ Finset.range c, ‖K m (y : ℤ)‖ ^ 2 = 0 := by
    rw [sum_range_norm_sq_eq_mul_rowMeanSq, hzero, mul_zero]
  have hsq : ‖K m (x : ℤ)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The coprime-restricted row `(2, ∞)` norm of `K` modulo `c`, taking the square root of the
supremum of `rowMeanSq c K m` over integers `m` coprime to `c`. -/
noncomputable def coprimeRowNorm (c : ℕ) (K : ℤ → ℤ → ℂ) : ℝ :=
  Real.sqrt (sSup (rowMeanSq c K '' {m : ℤ | IsCoprime m (c : ℤ)}))

/-- Definitional equality for `coprimeRowNorm`. -/
theorem coprimeRowNorm_def (c : ℕ) (K : ℤ → ℤ → ℂ) :
    coprimeRowNorm c K = Real.sqrt (sSup (rowMeanSq c K '' {m : ℤ | IsCoprime m (c : ℤ)})) := by
  rfl

/-- The unrestricted row `(2, ∞)` norm of `K` modulo `c`, taking the square root of the supremum
of `rowMeanSq c K m` over all integers `m`. -/
noncomputable def fullRowNorm (c : ℕ) (K : ℤ → ℤ → ℂ) : ℝ :=
  Real.sqrt (sSup (Set.range (rowMeanSq c K)))

/-- Definitional equality for `fullRowNorm`. -/
theorem fullRowNorm_def (c : ℕ) (K : ℤ → ℤ → ℂ) :
    fullRowNorm c K = Real.sqrt (sSup (Set.range (rowMeanSq c K))) := by
  rfl

private lemma nonempty_coprime_image_rowMeanSq (c : ℕ) (K : ℤ → ℤ → ℂ) :
    (rowMeanSq c K '' {m : ℤ | IsCoprime m (c : ℤ)}).Nonempty :=
  ⟨rowMeanSq c K 1, 1, isCoprime_one_left, rfl⟩

/-- If `K` is `c`-biperiodic, the range of `rowMeanSq c K` is bounded above (finite). -/
theorem bddAbove_range_rowMeanSq_of_isBiperiodic {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    BddAbove (Set.range (rowMeanSq c K)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    simp
  · have hc_pos : (0 : ℤ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    refine ((Finset.range c).image (fun a : ℕ ↦ rowMeanSq c K (a : ℤ))).bddAbove.mono ?_
    rintro _ ⟨m, rfl⟩
    rw [← hK.rowMeanSq_emod m]
    have hnonneg : 0 ≤ m % (c : ℤ) := Int.emod_nonneg m hc_pos.ne'
    have hlt : m % (c : ℤ) < c := Int.emod_lt_of_pos m hc_pos
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m % (c : ℤ)).toNat, ?_, ?_⟩)
    · rw [Finset.mem_range]
      omega
    · rw [Int.toNat_of_nonneg hnonneg]

/-- If `K` is `c`-biperiodic, the coprime-restricted image of `rowMeanSq c K` is bounded above. -/
theorem bddAbove_image_coprime_rowMeanSq_of_isBiperiodic {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) : BddAbove (rowMeanSq c K '' {m : ℤ | IsCoprime m (c : ℤ)}) :=
  (bddAbove_range_rowMeanSq_of_isBiperiodic hK).mono (Set.image_subset_range _ _)

@[simp, grind =]
theorem coprimeRowNorm_zero_mod (K : ℤ → ℤ → ℂ) : coprimeRowNorm 0 K = 0 := by
  have himg : rowMeanSq 0 K '' {m : ℤ | IsCoprime m ((0 : ℕ) : ℤ)} = {0} := by
    ext y
    constructor
    · rintro ⟨m, _, rfl⟩
      simp
    · rintro rfl
      exact ⟨1, isCoprime_one_left, by simp⟩
  rw [coprimeRowNorm_def, himg, csSup_singleton, Real.sqrt_zero]

@[simp, grind =]
theorem fullRowNorm_zero_mod (K : ℤ → ℤ → ℂ) : fullRowNorm 0 K = 0 := by
  have hrng : Set.range (rowMeanSq 0 K) = {0} := by
    ext y
    simp [eq_comm]
  rw [fullRowNorm_def, hrng, csSup_singleton, Real.sqrt_zero]

/-- Nonnegativity of `coprimeRowNorm`. -/
theorem coprimeRowNorm_nonneg (c : ℕ) (K : ℤ → ℤ → ℂ) : 0 ≤ coprimeRowNorm c K :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `fullRowNorm`. -/
theorem fullRowNorm_nonneg (c : ℕ) (K : ℤ → ℤ → ℂ) : 0 ≤ fullRowNorm c K :=
  Real.sqrt_nonneg _

/-- Square of `coprimeRowNorm` for a `c`-biperiodic kernel. -/
theorem sq_coprimeRowNorm_of_isBiperiodic {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    coprimeRowNorm c K ^ 2 = sSup (rowMeanSq c K '' {m : ℤ | IsCoprime m (c : ℤ)}) := by
  apply Real.sq_sqrt
  exact (rowMeanSq_nonneg c K 1).trans
    (le_csSup (bddAbove_image_coprime_rowMeanSq_of_isBiperiodic hK)
      ⟨1, isCoprime_one_left, rfl⟩)

/-- Square of `fullRowNorm` for a `c`-biperiodic kernel. -/
theorem sq_fullRowNorm_of_isBiperiodic {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    fullRowNorm c K ^ 2 = sSup (Set.range (rowMeanSq c K)) := by
  apply Real.sq_sqrt
  exact (rowMeanSq_nonneg c K 0).trans
    (le_csSup (bddAbove_range_rowMeanSq_of_isBiperiodic hK) ⟨0, rfl⟩)

/-- Every coprime row mean-square is bounded by `coprimeRowNorm c K ^ 2`. -/
theorem rowMeanSq_le_sq_coprimeRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    {m : ℤ} (hm : IsCoprime m (c : ℤ)) :
    rowMeanSq c K m ≤ coprimeRowNorm c K ^ 2 := by
  rw [sq_coprimeRowNorm_of_isBiperiodic hK]
  exact le_csSup (bddAbove_image_coprime_rowMeanSq_of_isBiperiodic hK) ⟨m, hm, rfl⟩

/-- Unnormalized row sum of squares on a coprime row bounded by `c * coprimeRowNorm c K ^ 2`. -/
theorem sum_range_norm_sq_le_coprimeRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    {m : ℤ} (hm : IsCoprime m (c : ℤ)) :
    ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 ≤ (c : ℝ) * coprimeRowNorm c K ^ 2 := by
  rw [sum_range_norm_sq_eq_mul_rowMeanSq]
  exact mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_coprimeRowNorm hK hm) (Nat.cast_nonneg c)

/-- Every row mean-square is bounded by `fullRowNorm c K ^ 2`. -/
theorem rowMeanSq_le_sq_fullRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (m : ℤ) :
    rowMeanSq c K m ≤ fullRowNorm c K ^ 2 := by
  rw [sq_fullRowNorm_of_isBiperiodic hK]
  exact le_csSup (bddAbove_range_rowMeanSq_of_isBiperiodic hK) ⟨m, rfl⟩

/-- Unnormalized row sum of squares on any row bounded by `c * fullRowNorm c K ^ 2`. -/
theorem sum_range_norm_sq_le_fullRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (m : ℤ) : ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 ≤ (c : ℝ) * fullRowNorm c K ^ 2 := by
  rw [sum_range_norm_sq_eq_mul_rowMeanSq]
  exact mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_fullRowNorm hK m) (Nat.cast_nonneg c)

/-- Upper-bound criterion for `coprimeRowNorm` from rowwise bounds on coprime rows. -/
theorem coprimeRowNorm_le_of_rowMeanSq_le {c : ℕ} {K : ℤ → ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m : ℤ, IsCoprime m (c : ℤ) → rowMeanSq c K m ≤ B ^ 2) :
    coprimeRowNorm c K ≤ B := by
  rw [coprimeRowNorm_def, Real.sqrt_le_iff]
  refine ⟨hB, csSup_le (nonempty_coprime_image_rowMeanSq c K) ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact h m hm

/-- Upper-bound criterion for `fullRowNorm` from rowwise bounds on all rows. -/
theorem fullRowNorm_le_of_rowMeanSq_le {c : ℕ} {K : ℤ → ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m : ℤ, rowMeanSq c K m ≤ B ^ 2) :
    fullRowNorm c K ≤ B := by
  rw [fullRowNorm_def, Real.sqrt_le_iff]
  refine ⟨hB, csSup_le ⟨rowMeanSq c K 0, 0, rfl⟩ ?_⟩
  rintro _ ⟨m, rfl⟩
  exact h m

/-- Upper-bound criterion for `coprimeRowNorm` from a uniform pointwise bound on coprime rows. -/
theorem coprimeRowNorm_le_of_norm_le {c : ℕ} {K : ℤ → ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m : ℤ, IsCoprime m (c : ℤ) → ∀ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ≤ B) :
    coprimeRowNorm c K ≤ B :=
  coprimeRowNorm_le_of_rowMeanSq_le hB fun m hm ↦ rowMeanSq_le_of_norm_le (h m hm)

/-- Upper-bound criterion for `fullRowNorm` from a uniform pointwise bound on all rows. -/
theorem fullRowNorm_le_of_norm_le {c : ℕ} {K : ℤ → ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m : ℤ, ∀ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ≤ B) :
    fullRowNorm c K ≤ B :=
  fullRowNorm_le_of_rowMeanSq_le hB fun m ↦ rowMeanSq_le_of_norm_le (h m)

/-- The coprime-restricted row `(2, ∞)` norm is at most the unrestricted row `(2, ∞)` norm. -/
theorem coprimeRowNorm_le_fullRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    coprimeRowNorm c K ≤ fullRowNorm c K :=
  coprimeRowNorm_le_of_rowMeanSq_le (fullRowNorm_nonneg c K)
    fun m _ ↦ rowMeanSq_le_sq_fullRowNorm hK m

@[simp]
theorem coprimeRowNorm_one_eq_fullRowNorm (K : ℤ → ℤ → ℂ) :
    coprimeRowNorm 1 K = fullRowNorm 1 K := by
  simp [coprimeRowNorm, fullRowNorm, isCoprime_one_right]

/-- Evaluation of `coprimeRowNorm` on a constant kernel when `0 < c`. -/
theorem coprimeRowNorm_const {c : ℕ} (hc : 0 < c) (z : ℂ) :
    coprimeRowNorm c (fun _ _ ↦ z) = ‖z‖ := by
  apply le_antisymm
  · exact coprimeRowNorm_le_of_rowMeanSq_le (norm_nonneg z) fun m _ ↦ by
      rw [rowMeanSq_const hc]
  · have hsq := rowMeanSq_le_sq_coprimeRowNorm (isBiperiodic_const c z)
      (m := 1) isCoprime_one_left
    rw [rowMeanSq_const hc] at hsq
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (coprimeRowNorm_nonneg c _)]
    exact Real.sqrt_le_sqrt hsq

/-- Evaluation of `fullRowNorm` on a constant kernel when `0 < c`. -/
theorem fullRowNorm_const {c : ℕ} (hc : 0 < c) (z : ℂ) :
    fullRowNorm c (fun _ _ ↦ z) = ‖z‖ := by
  apply le_antisymm
  · exact fullRowNorm_le_of_rowMeanSq_le (norm_nonneg z) fun m ↦ by
      rw [rowMeanSq_const hc]
  · exact (coprimeRowNorm_const hc z).symm.trans_le
      (coprimeRowNorm_le_fullRowNorm (isBiperiodic_const c z))

end Papers.arxiv_2312_02525

end
