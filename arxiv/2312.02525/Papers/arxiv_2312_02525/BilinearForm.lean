module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.PeriodicPoisson
public import Papers.arxiv_2312_02525.Differencing

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Dyadic Bilinear Forms, Periodic Poisson Summation, and Trivial Bounds

This module develops the dyadic bilinear form `S_K(M, N; c)`, its diagonal and off-diagonal
decomposition, Cauchy–Schwarz bounds, and the periodic Poisson summation machinery from Sections 1–3
of Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing" (`arXiv:2312.02525v1`):

1. Dyadic bilinear forms `dyadicBilinearForm`, diagonal/off-diagonal splitting
   (`dyadicDiagForm`, `dyadicOffDiagForm`), and algebraic/Cauchy–Schwarz identities.
2. Correlation identities linking `dyadicBilinearForm M M α (conj ∘ α) (shiftCorr c ℓ K)` and
   `shiftCorr c ℓ K m m` to `ZMod.periodicDFT`.
3. Section 2 Fouvry–Kowalski–Michel periodic Poisson summation bridges and the band-limited
   Fejér–Schwartz upper bound `sum_Ico_nonneg_le_periodicDFT_dyadicBand`.
4. The Section 3 Poisson-smoothed trivial bounds (`norm_dyadicBilinearForm_le_trivial_coprime`,
   `norm_dyadicBilinearForm_le_trivial_full`, and their `M = N` specializations).

## Main declarations

- `Papers.arxiv_2312_02525.dyadicBilinearForm`: dyadic bilinear form `S_K(M, N; c)`.
- `Papers.arxiv_2312_02525.dyadicDiagForm`, `Papers.arxiv_2312_02525.dyadicOffDiagForm`:
  diagonal (`m₁ = m₂`) and off-diagonal (`m₁ ≠ m₂`) parts of `S_K(M, M; c)` at `β = conj ∘ α`.
- `Papers.arxiv_2312_02525.dyadicBilinearForm_conj_shiftCorr`: squaring-out and shift-correlation
  identity for `shiftCorr c ℓ K`.
- `Papers.arxiv_2312_02525.sum_Ico_nonneg_le_periodicDFT_dyadicBand`: band-limited periodic
  Poisson upper bound on dyadic sums of nonnegative `c`-periodic functions.
- `Papers.arxiv_2312_02525.norm_dyadicBilinearForm_le_trivial_coprime` and
  `Papers.arxiv_2312_02525.norm_dyadicBilinearForm_le_trivial_full`: Poisson-smoothed trivial
  bounds for `S_K(M, N; c)`.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), Section 1, Eq. (1.2): `dyadicBilinearForm`.
- Section 2, Lemma 2.1: `periodicDFT_norm_row_sq_eq`, `fouvry_kowalski_michel_bilateral`,
  `fouvry_kowalski_michel_pos_support`.
- Section 3, Cauchy–Schwarz, diagonal/off-diagonal split, and trivial bound:
  `norm_dyadicBilinearForm_le_weighted_sq`, `dyadicBilinearForm_conj_eq_diag_add_offDiag`,
  `norm_dyadicDiagForm_shiftCorr_le_coprimeRowNorm`, `norm_dyadicDiagForm_shiftCorr_le_fullRowNorm`,
  `norm_dyadicBilinearForm_le_trivial_coprime`, `norm_dyadicBilinearForm_le_trivial_full`.

## Formalization notes

- Lemma 2.1 omits `n ≤ 0` on the LHS for general even `V ∈ C_c^∞(ℝ)`. Repaired bilateral
  (`fouvry_kowalski_michel_bilateral`) and positively supported
  (`fouvry_kowalski_michel_pos_support`) identities are stated here.
- Section 3's trivial bound assumes `N ≪ c` (omitting the `1 + N / c` contribution from `ℓ = 0`)
  and writes `min (√M) (√N)` using Poisson summation in `n` alone (without a column `(2, ∞)` norm
  hypothesis when `N < M`). Unconditional bounds include `√(1 / 2 + N / c)` and `√M` (matching
  `min (√M) (√N)` whenever `M = N` or `M ≤ N`).
-/

public section

open scoped ContDiff FourierTransform SchwartzMap

namespace Papers.arxiv_2312_02525

/-! ### 1. Dyadic bilinear form and diagonal/off-diagonal decomposition -/

/-- The dyadic bilinear form `S_K(M, N; c)` over `[M, 2M) × [N, 2N)`:
`∑ m ∈ [M, 2M), ∑ n ∈ [N, 2N), α m * β n * K m n`. -/
def dyadicBilinearForm (M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
    ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), α m * β n * K m n

/-- Definitional equality for `dyadicBilinearForm`. -/
theorem dyadicBilinearForm_def (M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N α β K =
      ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
        ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), α m * β n * K m n := by
  rfl

@[simp, grind =]
theorem dyadicBilinearForm_zero_left (N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm 0 N α β K = 0 := by
  simp [dyadicBilinearForm]

@[simp, grind =]
theorem dyadicBilinearForm_zero_right (M : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M 0 α β K = 0 := by
  simp [dyadicBilinearForm]

/-- Left scalar linearity of `dyadicBilinearForm`. -/
theorem dyadicBilinearForm_const_mul_left (M N : ℕ) (z : ℂ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N (fun m ↦ z * α m) β K = z * dyadicBilinearForm M N α β K := by
  simp only [dyadicBilinearForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Right scalar linearity of `dyadicBilinearForm`. -/
theorem dyadicBilinearForm_const_mul_right (M N : ℕ) (z : ℂ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N α (fun n ↦ z * β n) K = z * dyadicBilinearForm M N α β K := by
  simp only [dyadicBilinearForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Additivity of `dyadicBilinearForm` in the kernel `K`. -/
theorem dyadicBilinearForm_add_kernel (M N : ℕ) (α β : ℤ → ℂ) (K₁ K₂ : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N α β (fun m n ↦ K₁ m n + K₂ m n) =
      dyadicBilinearForm M N α β K₁ + dyadicBilinearForm M N α β K₂ := by
  simp only [dyadicBilinearForm_def, ← Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `dyadicBilinearForm` in the kernel `K`. -/
theorem dyadicBilinearForm_sub_kernel (M N : ℕ) (α β : ℤ → ℂ) (K₁ K₂ : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N α β (fun m n ↦ K₁ m n - K₂ m n) =
      dyadicBilinearForm M N α β K₁ - dyadicBilinearForm M N α β K₂ := by
  simp only [dyadicBilinearForm_def, ← Finset.sum_sub_distrib, mul_sub]

/-- Swapping summation variables in `dyadicBilinearForm` transposes the kernel. -/
theorem dyadicBilinearForm_swap (M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M N α β K = dyadicBilinearForm N M β α (fun n m ↦ K m n) := by
  rw [dyadicBilinearForm_def, dyadicBilinearForm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Congruence for `dyadicBilinearForm` on `[M, 2M) × [N, 2N)`. -/
theorem dyadicBilinearForm_congr {M N : ℕ} {α₁ α₂ β₁ β₂ : ℤ → ℂ} {K₁ K₂ : ℤ → ℤ → ℂ}
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α₁ m = α₂ m)
    (hβ : ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), β₁ n = β₂ n)
    (hK : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
      ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), K₁ m n = K₂ m n) :
    dyadicBilinearForm M N α₁ β₁ K₁ = dyadicBilinearForm M N α₂ β₂ K₂ :=
  Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ by
    rw [hα m hm, hβ n hn, hK m hm n hn]

/-- The diagonal part `m₁ = m₂` of `S_K(M, M; c)` with `β = conj ∘ α`:
`∑ m ∈ [M, 2M), ‖α m‖ ^ 2 * K m m`. -/
noncomputable def dyadicDiagForm (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ((‖α m‖ ^ 2 : ℝ) : ℂ) * K m m

/-- Definitional equality for `dyadicDiagForm`. -/
theorem dyadicDiagForm_def (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicDiagForm M α K =
      ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ((‖α m‖ ^ 2 : ℝ) : ℂ) * K m m := by
  rfl

@[simp, grind =]
theorem dyadicDiagForm_zero (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) : dyadicDiagForm 0 α K = 0 := by
  simp [dyadicDiagForm]

/-- The off-diagonal part `m₁ ≠ m₂` of `S_K(M, M; c)` with `β = conj ∘ α`:
`∑ m₁ ∈ [M, 2M), ∑ m₂ ∈ ([M, 2M)).erase m₁, α m₁ * conj (α m₂) * K m₁ m₂`. -/
def dyadicOffDiagForm (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) : ℂ :=
  ∑ m₁ ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
    ∑ m₂ ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).erase m₁,
      α m₁ * starRingEnd ℂ (α m₂) * K m₁ m₂

/-- Definitional equality for `dyadicOffDiagForm`. -/
theorem dyadicOffDiagForm_def (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicOffDiagForm M α K =
      ∑ m₁ ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
        ∑ m₂ ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).erase m₁,
          α m₁ * starRingEnd ℂ (α m₂) * K m₁ m₂ := by
  rfl

@[simp, grind =]
theorem dyadicOffDiagForm_zero (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) : dyadicOffDiagForm 0 α K = 0 := by
  simp [dyadicOffDiagForm]

/-- Decomposition of `dyadicBilinearForm M M α (conj ∘ α) K` into diagonal and off-diagonal sums. -/
theorem dyadicBilinearForm_conj_eq_diag_add_offDiag (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) K =
      dyadicDiagForm M α K + dyadicOffDiagForm M α K := by
  rw [dyadicBilinearForm_def, dyadicDiagForm_def, dyadicOffDiagForm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [← Finset.add_sum_erase _ _ hm₁]
  congr 1
  rw [Complex.mul_conj', ← Complex.ofReal_pow]

/-- Representation of `dyadicOffDiagForm` as a `dyadicBilinearForm` with zeroed diagonal kernel. -/
theorem dyadicOffDiagForm_eq_dyadicBilinearForm (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    dyadicOffDiagForm M α K =
      dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
        (fun m₁ m₂ ↦ if m₁ = m₂ then 0 else K m₁ m₂) := by
  rw [dyadicOffDiagForm_def, dyadicBilinearForm_def]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [← Finset.add_sum_erase _ _ hm₁]
  simp only [↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  simp [(Finset.ne_of_mem_erase hm₂).symm]

/-- Triangle-inequality bound for `dyadicDiagForm`. -/
theorem norm_dyadicDiagForm_le (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    ‖dyadicDiagForm M α K‖ ≤
      ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * ‖K m m‖ := by
  rw [dyadicDiagForm_def]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]

/-- Diagonal bound for `shiftCorr c ℓ K` in terms of `rowMeanSq`. -/
theorem norm_dyadicDiagForm_shiftCorr_le (c : ℕ) (ℓ : ℤ) (M : ℕ) (α : ℤ → ℂ)
    (K : ℤ → ℤ → ℂ) :
    ‖dyadicDiagForm M α (shiftCorr c ℓ K)‖ ≤
      Real.sqrt (c : ℝ) * ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m := by
  refine (norm_dyadicDiagForm_le M α (shiftCorr c ℓ K)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc
    ‖α m‖ ^ 2 * ‖shiftCorr c ℓ K m m‖ ≤
        ‖α m‖ ^ 2 * (Real.sqrt (c : ℝ) * rowMeanSq c K m) :=
      mul_le_mul_of_nonneg_left (norm_shiftCorr_diag_le_rowMeanSq c ℓ K m) (sq_nonneg _)
    _ = Real.sqrt (c : ℝ) * (‖α m‖ ^ 2 * rowMeanSq c K m) := by ring

/-- Diagonal bound for `shiftCorr c ℓ K` on coprime-supported `α` via `coprimeRowNorm`. -/
theorem norm_dyadicDiagForm_shiftCorr_le_coprimeRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (ℓ : ℤ) (M : ℕ) {α : ℤ → ℂ}
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ‖dyadicDiagForm M α (shiftCorr c ℓ K)‖ ≤
      Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * coprimeRowNorm c K ^ 2 := by
  refine (norm_dyadicDiagForm_shiftCorr_le c ℓ M α K).trans ?_
  have hsum : ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
      (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * coprimeRowNorm c K ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    by_cases h0 : α m = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_coprimeRowNorm hK (hα m hm h0))
        (sq_nonneg _)
  calc
    Real.sqrt (c : ℝ) * ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
        Real.sqrt (c : ℝ) *
          ((∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * coprimeRowNorm c K ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * coprimeRowNorm c K ^ 2 := by
      rw [sum_norm_sq_eq_mul_sq_dyadicL2Norm]
      ring

/-- Diagonal bound for `shiftCorr c ℓ K` on arbitrary `α` via `fullRowNorm`. -/
theorem norm_dyadicDiagForm_shiftCorr_le_fullRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (ℓ : ℤ) (M : ℕ) (α : ℤ → ℂ) :
    ‖dyadicDiagForm M α (shiftCorr c ℓ K)‖ ≤
      Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * fullRowNorm c K ^ 2 := by
  refine (norm_dyadicDiagForm_shiftCorr_le c ℓ M α K).trans ?_
  have hsum : ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
      (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * fullRowNorm c K ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_fullRowNorm hK m) (sq_nonneg _)
  calc
    Real.sqrt (c : ℝ) * ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
        Real.sqrt (c : ℝ) *
          ((∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * fullRowNorm c K ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * fullRowNorm c K ^ 2 := by
      rw [sum_norm_sq_eq_mul_sq_dyadicL2Norm]
      ring

/-! ### 2. Correlation and discrete Fourier transform identities -/

/-- Squaring-out and correlation identity relating `dyadicBilinearForm M M α (conj ∘ α)` of
`shiftCorr c ℓ K` to the discrete Fourier transform of `x ↦ ‖∑ m ∈ [M, 2M), α m * K m x‖ ^ 2`. -/
theorem dyadicBilinearForm_conj_shiftCorr (c : ℕ) (ℓ : ℤ) (M : ℕ) (α : ℤ → ℂ)
    (K : ℤ → ℤ → ℂ) :
    dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K) =
      ((Real.sqrt (c : ℝ))⁻¹ : ℂ) *
        ∑ x ∈ Finset.range c,
          ((‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m (x : ℤ)‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)) := by
  have hsq : ∀ x : ℕ,
      ((‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m (x : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ m₂ ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
            α m₁ * (starRingEnd ℂ) (α m₂) * (K m₁ (x : ℤ) * (starRingEnd ℂ) (K m₂ (x : ℤ))) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [map_mul]
    ring
  simp_rw [dyadicBilinearForm_def, shiftCorr_def, hsq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- `ZMod.periodicDFT` of the squared dyadic exponential sum equals
`√c * dyadicBilinearForm M M α (conj ∘ α) (shiftCorr c ℓ K)`. -/
theorem periodicDFT_norm_dyadic_sq_eq (c : ℕ) (ℓ : ℤ) (M : ℕ) (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    ZMod.periodicDFT c
        (fun x ↦ ((‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m x‖ ^ 2 : ℝ) : ℂ)) ℓ =
      (Real.sqrt (c : ℝ) : ℂ) *
        dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsqrt : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))).ne'
    rw [ZMod.periodicDFT_apply, dyadicBilinearForm_conj_shiftCorr, ← mul_assoc]
    have hmul : (Real.sqrt (c : ℝ) : ℂ) * ((Real.sqrt (c : ℝ))⁻¹ : ℂ) = 1 :=
      mul_inv_cancel₀ hsqrt
    rw [hmul, one_mul]

/-- `ZMod.periodicDFT` of a row square-modulus `x ↦ ‖K m x‖ ^ 2` equals
`√c * shiftCorr c ℓ K m m`. -/
theorem periodicDFT_norm_row_sq_eq (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m : ℤ) :
    ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ =
      (Real.sqrt (c : ℝ) : ℂ) * shiftCorr c ℓ K m m := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsqrt : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))).ne'
    rw [ZMod.periodicDFT_apply, shiftCorr_def, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']

/-! ### 3. Cauchy–Schwarz bounds for `dyadicBilinearForm` -/

/-- Double-sum Cauchy–Schwarz `L²` bound for `dyadicBilinearForm`. -/
theorem norm_dyadicBilinearForm_le_sqrt_sum_sq (M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        Real.sqrt (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖K m n‖ ^ 2) := by
  let sM := Finset.Ico (M : ℤ) (2 * (M : ℤ))
  let sN := Finset.Ico (N : ℤ) (2 * (N : ℤ))
  have hprod : dyadicBilinearForm M N α β K = ∑ p ∈ sM ×ˢ sN, α p.1 * β p.2 * K p.1 p.2 := by
    rw [dyadicBilinearForm_def, Finset.sum_product]
  have htri : ‖dyadicBilinearForm M N α β K‖ ≤
      ∑ p ∈ sM ×ˢ sN, (‖α p.1‖ * ‖β p.2‖) * ‖K p.1 p.2‖ := by
    rw [hprod]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_mul, norm_mul]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (sM ×ˢ sN)
    (fun p ↦ ‖α p.1‖ * ‖β p.2‖) (fun p ↦ ‖K p.1 p.2‖)
  refine (htri.trans hcs).trans_eq ?_
  have hfac : (∑ p ∈ sM ×ˢ sN, (‖α p.1‖ * ‖β p.2‖) ^ 2) =
      ((M : ℝ) * (N : ℝ)) * (dyadicL2Norm M α * dyadicL2Norm N β) ^ 2 := by
    have h1 : (∑ p ∈ sM ×ˢ sN, (‖α p.1‖ * ‖β p.2‖) ^ 2) =
        (∑ m ∈ sM, ‖α m‖ ^ 2) * (∑ n ∈ sN, ‖β n‖ ^ 2) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
    rw [h1, sum_norm_sq_eq_mul_sq_dyadicL2Norm M α, sum_norm_sq_eq_mul_sq_dyadicL2Norm N β]
    ring
  have hKsum : (∑ p ∈ sM ×ˢ sN, ‖K p.1 p.2‖ ^ 2) =
      ∑ m ∈ sM, ∑ n ∈ sN, ‖K m n‖ ^ 2 := Finset.sum_product ..
  rw [hfac, hKsum, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N)),
    Real.sqrt_sq (mul_nonneg (dyadicL2Norm_nonneg M α) (dyadicL2Norm_nonneg N β))]
  ring

/-- Relational-support double-sum Cauchy–Schwarz `L²` bound for `dyadicBilinearForm`, restricting
the kernel `L²` sum to pairs `(m, n)` satisfying `R m n`. -/
theorem norm_dyadicBilinearForm_le_sqrt_sum_sq_relFilter {M N : ℕ} (α β : ℤ → ℂ)
    (K : ℤ → ℤ → ℂ) {R : ℤ → ℤ → Prop} [DecidableRel R]
    (hsupp : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
      ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ¬ R m n → α m * β n * K m n = 0) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        Real.sqrt (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ n ∈ (Finset.Ico (N : ℤ) (2 * (N : ℤ))).filter (R m), ‖K m n‖ ^ 2) := by
  let K' : ℤ → ℤ → ℂ := fun m n ↦ if R m n then K m n else 0
  have heq : dyadicBilinearForm M N α β K = dyadicBilinearForm M N α β K' := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    by_cases hR : R m n
    · simp [K', hR]
    · simp [K', hR, hsupp m hm n hn hR]
  rw [heq]
  refine (norm_dyadicBilinearForm_le_sqrt_sum_sq M N α β K').trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp [K', *]

/-- Product-support double-sum Cauchy–Schwarz `L²` bound for `dyadicBilinearForm` when `α` is
supported on `P` and `β` is supported on `Q`. -/
theorem norm_dyadicBilinearForm_le_sqrt_sum_sq_filter {M N : ℕ} (α β : ℤ → ℂ)
    (K : ℤ → ℤ → ℂ) {P Q : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ¬ P m → α m = 0)
    (hβ : ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ¬ Q n → β n = 0) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        Real.sqrt (∑ m ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter P,
          ∑ n ∈ (Finset.Ico (N : ℤ) (2 * (N : ℤ))).filter Q, ‖K m n‖ ^ 2) := by
  refine (norm_dyadicBilinearForm_le_sqrt_sum_sq_relFilter α β K
    (R := fun m n ↦ P m ∧ Q n) ?_).trans_eq ?_
  · intro m hm n hn hPQ
    rw [not_and_or] at hPQ
    rcases hPQ with hP | hQ
    · simp [hα m hm hP]
    · simp [hβ n hn hQ]
  · congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hP : P m <;> simp [hP]

/-- First-step Cauchy–Schwarz bound in `n` with majorant weight `w` satisfying `1 ≤ w n` on
`[N, 2N)`. -/
theorem norm_dyadicBilinearForm_le_weighted_sq {M N : ℕ} (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ)
    {w : ℤ → ℝ} (hw1 : ∀ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), 1 ≤ w n) {S : ℝ}
    (hS : ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)),
      ‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m n‖ ^ 2 * w n ≤ S) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      (N : ℝ) * dyadicL2Norm N β * Real.sqrt ((N : ℝ)⁻¹ * S) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · let sM := Finset.Ico (M : ℤ) (2 * (M : ℤ))
    let sN := Finset.Ico (N : ℤ) (2 * (N : ℤ))
    have hswap : dyadicBilinearForm M N α β K = ∑ n ∈ sN, β n * ∑ m ∈ sM, α m * K m n := by
      rw [dyadicBilinearForm_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have htri : ‖dyadicBilinearForm M N α β K‖ ≤
        ∑ n ∈ sN, ‖β n‖ * ‖∑ m ∈ sM, α m * K m n‖ := by
      rw [hswap]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt sN
      (fun n ↦ ‖β n‖) (fun n ↦ ‖∑ m ∈ sM, α m * K m n‖)
    have hsum_le : ∑ n ∈ sN, ‖∑ m ∈ sM, α m * K m n‖ ^ 2 ≤ S := by
      refine (Finset.sum_le_sum fun n hn ↦ ?_).trans hS
      simpa using mul_le_mul_of_nonneg_left (hw1 n hn) (sq_nonneg _)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc
      ‖dyadicBilinearForm M N α β K‖ ≤
          Real.sqrt (∑ n ∈ sN, ‖β n‖ ^ 2) *
            Real.sqrt (∑ n ∈ sN, ‖∑ m ∈ sM, α m * K m n‖ ^ 2) := htri.trans hcs
      _ = Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt ((N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ sN, ‖∑ m ∈ sM, α m * K m n‖ ^ 2)) := by
        rw [sum_norm_sq_eq_mul_sq_dyadicL2Norm N β, Real.sqrt_mul hNpos.le,
          Real.sqrt_sq (dyadicL2Norm_nonneg N β), ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      _ ≤ Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt ((N : ℝ) * ((N : ℝ)⁻¹ * S)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)) hNpos.le))
          (mul_nonneg (Real.sqrt_nonneg _) (dyadicL2Norm_nonneg N β))
      _ = (N : ℝ) * dyadicL2Norm N β * Real.sqrt ((N : ℝ)⁻¹ * S) := by
        rw [Real.sqrt_mul hNpos.le]
        calc
          Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹ * S)) =
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * dyadicL2Norm N β *
                Real.sqrt ((N : ℝ)⁻¹ * S) := by ring
          _ = (N : ℝ) * dyadicL2Norm N β * Real.sqrt ((N : ℝ)⁻¹ * S) := by
            rw [Real.mul_self_sqrt hNpos.le]

/-- Unweighted first-step Cauchy–Schwarz bound in `n` for `dyadicBilinearForm`. -/
theorem norm_dyadicBilinearForm_le_sq {M N : ℕ} (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) {S : ℝ}
    (hS : ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)),
      ‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m n‖ ^ 2 ≤ S) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      (N : ℝ) * dyadicL2Norm N β * Real.sqrt ((N : ℝ)⁻¹ * S) :=
  norm_dyadicBilinearForm_le_weighted_sq α β K (w := fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    (by simpa using hS)

/-! ### 4. Section 2 periodic Poisson summation and Section 3 trivial bounds -/

/-- Bilateral Fouvry–Kowalski–Michel periodic Poisson summation for an even smooth compactly
supported envelope `V : ℝ → ℂ` and `c`-periodic kernel `K : ℤ → ℂ` with `0 < c`. -/
theorem fouvry_kowalski_michel_bilateral {c : ℕ} (hc : 0 < c) {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (hcpt : HasCompactSupport V) (heven : Function.Even V) :
    (∑' n : ℤ, K n * V (n : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, ZMod.periodicDFT c K ℓ * 𝓕 V ((ℓ : ℝ) / (c : ℝ)) := by
  have hNe : NeZero c := ⟨hc.ne'⟩
  exact ZMod.tsum_periodic_mul_of_hasCompactSupport_of_even hK hV hcpt heven

/-- One-sided Fouvry–Kowalski–Michel periodic Poisson summation over `n ≥ 1` for a smooth compactly
supported envelope `V : ℝ → ℂ` vanishing on `(-∞, 0]`. -/
theorem fouvry_kowalski_michel_pos_support {c : ℕ} (hc : 0 < c) {K : ℤ → ℂ}
    (hK : Function.Periodic K (c : ℤ)) {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (hcpt : HasCompactSupport V) (hsupp : ∀ x : ℝ, x ≤ 0 → V x = 0) :
    (∑' n : ℕ, K (n + 1 : ℤ) * V (n + 1 : ℝ)) =
      (c : ℂ)⁻¹ * ∑' ℓ : ℤ, ZMod.periodicDFT c K ℓ * 𝓕 V (-(ℓ : ℝ) / (c : ℝ)) := by
  have hNe : NeZero c := ⟨hc.ne'⟩
  exact ZMod.tsum_nat_succ_periodic_mul_of_hasCompactSupport hK hV hcpt hsupp

/-- Upper bound on the cardinality of the dual frequency cutoff interval `Icc (-⌊x⌋) ⌊x⌋`
for `0 ≤ x`. -/
theorem card_Icc_neg_floor_le {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℝ) ≤ 2 * x + 1 := by
  have hL : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hcard : ((Finset.Icc (-⌊x⌋) ⌊x⌋).card : ℝ) = 2 * (⌊x⌋ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have htoNat : ((⌊x⌋ + 1 - -⌊x⌋).toNat : ℤ) = 2 * ⌊x⌋ + 1 := by omega
    exact_mod_cast htoNat
  rw [hcard]
  linarith [Int.floor_le x]

/-- Band-limited periodic Poisson upper bound for a nonnegative `c`-periodic sequence `f : ℤ → ℝ`
summed over `[N, 2N)`, truncating the dual sum to `|ℓ| ≤ ⌊c / (4 * N)⌋`. -/
theorem sum_Ico_nonneg_le_periodicDFT_dyadicBand {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    {f : ℤ → ℝ} (hf_per : Function.Periodic f (c : ℤ)) (hf_nn : ∀ n : ℤ, 0 ≤ f n) :
    ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), f n ≤
      (N : ℝ) / (c : ℝ) *
        ‖∑ ℓ ∈ Finset.Icc (-⌊(c : ℝ) / (4 * (N : ℝ))⌋) ⌊(c : ℝ) / (4 * (N : ℝ))⌋,
          ZMod.periodicDFT c (fun x ↦ (f x : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ := by
  have hNe : NeZero c := ⟨hc.ne'⟩
  let V : 𝓢(ℝ, ℂ) := SchwartzMap.dyadicBandMajorant
  let K : ℤ → ℂ := fun n ↦ (f n : ℂ)
  have hK : Function.Periodic K (c : ℤ) := fun n ↦ by simp [K, hf_per n]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hsummC : Summable (fun n : ℤ ↦ K n * V ((n : ℝ) / (N : ℝ))) :=
    ZMod.summable_periodic_mul_schwartz_div hK V hNpos
  have hre_eq (n : ℤ) :
      Complex.reCLM (K n * V ((n : ℝ) / (N : ℝ))) = f n * (V ((n : ℝ) / (N : ℝ))).re := by
    simp [K, Complex.mul_re]
  have hsummR : Summable (fun n : ℤ ↦ f n * (V ((n : ℝ) / (N : ℝ))).re) := by
    simpa only [hre_eq] using Complex.reCLM.summable hsummC
  have htsumR :
      (∑' n : ℤ, f n * (V ((n : ℝ) / (N : ℝ))).re) =
        (∑' n : ℤ, K n * V ((n : ℝ) / (N : ℝ))).re := by
    simpa only [hre_eq, Complex.reCLM_apply] using (Complex.reCLM.map_tsum hsummC).symm
  have h1 :
      ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), f n ≤
        ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), f n * (V ((n : ℝ) / (N : ℝ))).re := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hNpos, one_mul]
        exact_mod_cast hn.1
      · rw [div_le_iff₀ hNpos]
        exact_mod_cast hn.2.le
    exact le_mul_of_one_le_right (hf_nn n) (SchwartzMap.one_le_dyadicBandMajorant_re hmem)
  have h2 :
      ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), f n * (V ((n : ℝ) / (N : ℝ))).re ≤
        ∑' n : ℤ, f n * (V ((n : ℝ) / (N : ℝ))).re :=
    hsummR.sum_le_tsum _ fun n _ ↦
      mul_nonneg (hf_nn n) (SchwartzMap.dyadicBandMajorant_re_nonneg _)
  have h3 : (∑' n : ℤ, K n * V ((n : ℝ) / (N : ℝ))).re ≤
      ‖∑' n : ℤ, K n * V ((n : ℝ) / (N : ℝ))‖ := Complex.re_le_norm _
  have hpoisson := ZMod.tsum_periodic_mul_schwartz_div_eq_finset_sum hK V hNpos
    SchwartzMap.dyadicBandCutoff_pos.le
    (fun _ hξ ↦ SchwartzMap.fourier_dyadicBandMajorant_eq_zero hξ)
  have hcut : SchwartzMap.dyadicBandCutoff * (c : ℝ) / (N : ℝ) = (c : ℝ) / (4 * (N : ℝ)) := by
    rw [SchwartzMap.dyadicBandCutoff_def]
    ring
  rw [hcut] at hpoisson
  refine ((h1.trans h2).trans_eq htsumR).trans (h3.trans_eq ?_)
  rw [hpoisson, norm_mul, Complex.norm_of_nonneg (div_nonneg hNpos.le hcpos.le)]

/-- Poisson-smoothed dyadic sum of squares along row `m` of a `c`-biperiodic kernel `K`. -/
theorem sum_Ico_norm_sq_le {c N : ℕ} (hc : 0 < c) (hN : 0 < N) {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (m : ℤ) :
    ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖K m n‖ ^ 2 ≤
      SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ)) *
        (c : ℝ) * rowMeanSq c K m := by
  have hper : Function.Periodic (fun n : ℤ ↦ ‖K m n‖ ^ 2) (c : ℤ) := fun n ↦ by
    dsimp only
    rw [hK.periodic_right m n]
  have hpois := sum_Ico_nonneg_le_periodicDFT_dyadicBand hc hN hper (fun _ ↦ sq_nonneg _)
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let L : ℤ := ⌊(c : ℝ) / (4 * (N : ℝ))⌋
  have hterm (ℓ : ℤ) :
      ‖ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ *
          𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
        (c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound := by
    rw [norm_mul]
    have hdft : ‖ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ‖ ≤
        (c : ℝ) * rowMeanSq c K m := by
      refine (ZMod.norm_periodicDFT_le_sum_range c _ ℓ).trans_eq ?_
      rw [← sum_range_norm_sq_eq_mul_rowMeanSq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hdft (SchwartzMap.norm_fourier_dyadicBandMajorant_le _)
      (norm_nonneg _) (mul_nonneg hcpos.le (rowMeanSq_nonneg c K m))
  have hsum_le :
      ‖∑ ℓ ∈ Finset.Icc (-L) L,
          ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
        ((Finset.Icc (-L) L).card : ℝ) *
          ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ ℓ ∈ Finset.Icc (-L) L,
          ‖ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
          ∑ _ℓ ∈ Finset.Icc (-L) L,
            ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound) :=
        Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = ((Finset.Icc (-L) L).card : ℝ) *
          ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc (-L) L).card : ℝ) ≤ (c : ℝ) / (2 * (N : ℝ)) + 1 := by
    have h0 : (0 : ℝ) ≤ (c : ℝ) / (4 * (N : ℝ)) := by positivity
    simpa [L, mul_div_assoc', show 2 * ((c : ℝ) / (4 * (N : ℝ))) = (c : ℝ) / (2 * (N : ℝ)) by
      ring] using card_Icc_neg_floor_le h0
  refine hpois.trans ?_
  calc
    (N : ℝ) / (c : ℝ) *
        ‖∑ ℓ ∈ Finset.Icc (-L) L,
          ZMod.periodicDFT c (fun x ↦ ((‖K m x‖ ^ 2 : ℝ) : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
        (N : ℝ) / (c : ℝ) *
          (((Finset.Icc (-L) L).card : ℝ) *
            ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound)) :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg hNpos.le hcpos.le)
    _ = ((N : ℝ) / (c : ℝ) * ((Finset.Icc (-L) L).card : ℝ)) *
          ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound) := by ring
    _ ≤ ((N : ℝ) / (c : ℝ) * ((c : ℝ) / (2 * (N : ℝ)) + 1)) *
          ((c : ℝ) * rowMeanSq c K m * SchwartzMap.dyadicBandFourierBound) := by
      gcongr
      exact mul_nonneg (mul_nonneg hcpos.le (rowMeanSq_nonneg c K m))
        SchwartzMap.dyadicBandFourierBound_pos.le
    _ = SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ)) *
          (c : ℝ) * rowMeanSq c K m := by
      field_simp [hcpos.ne', hNpos.ne']

/-- Poisson-smoothed trivial bound for `dyadicBilinearForm` when `α` is supported on integers
coprime to `c`, expressed via `coprimeRowNorm`. -/
theorem norm_dyadicBilinearForm_le_trivial_coprime {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))) *
        Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
        dyadicL2Norm M α * dyadicL2Norm N β * coprimeRowNorm c K := by
  have hcs := norm_dyadicBilinearForm_le_sqrt_sum_sq_filter (M := M) (N := N) α β K
    (P := fun m ↦ IsCoprime m (c : ℤ)) (Q := fun _ ↦ True)
    (fun m hm hnc ↦ by_contra fun hnz ↦ hnc (hα m hm hnz)) (fun _ _ h ↦ (h True.intro).elim)
  let B : ℝ := SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))
  have hB : 0 ≤ B := mul_nonneg SchwartzMap.dyadicBandFourierBound_pos.le (by positivity)
  have hsum :
      ∑ m ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter (fun m ↦ IsCoprime m (c : ℤ)),
          ∑ n ∈ (Finset.Ico (N : ℤ) (2 * (N : ℤ))).filter (fun _ ↦ True), ‖K m n‖ ^ 2 ≤
        B * (c : ℝ) * (M : ℝ) * coprimeRowNorm c K ^ 2 := by
    calc
      ∑ m ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter (fun m ↦ IsCoprime m (c : ℤ)),
          ∑ n ∈ (Finset.Ico (N : ℤ) (2 * (N : ℤ))).filter (fun _ ↦ True), ‖K m n‖ ^ 2 ≤
          ∑ m ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter (fun m ↦ IsCoprime m (c : ℤ)),
            B * (c : ℝ) * coprimeRowNorm c K ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.filter_true]
        rw [Finset.mem_filter] at hm
        refine (sum_Ico_norm_sq_le hc hN hK m).trans ?_
        dsimp only [B]
        exact mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_coprimeRowNorm hK hm.2) (by positivity)
      _ ≤ ∑ _m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
            B * (c : ℝ) * coprimeRowNorm c K ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro _ _ _; positivity
      _ = B * (c : ℝ) * (M : ℝ) * coprimeRowNorm c K ^ 2 := by
        have hcard : (Finset.Ico (M : ℤ) (2 * (M : ℤ))).card = M := by rw [Int.card_Ico]; omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
  refine hcs.trans ?_
  calc
    Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        Real.sqrt (∑ m ∈ (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter (fun m ↦ IsCoprime m (c : ℤ)),
          ∑ n ∈ (Finset.Ico (N : ℤ) (2 * (N : ℤ))).filter (fun _ ↦ True), ‖K m n‖ ^ 2) ≤
        Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          Real.sqrt (B * (c : ℝ) * (M : ℝ) * coprimeRowNorm c K ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) ?_
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (dyadicL2Norm_nonneg _ _))
        (dyadicL2Norm_nonneg _ _)
    _ = Real.sqrt B * Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm N β * coprimeRowNorm c K := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M),
        Real.sqrt_mul (mul_nonneg (mul_nonneg hB (Nat.cast_nonneg c)) (Nat.cast_nonneg M)),
        Real.sqrt_mul (mul_nonneg hB (Nat.cast_nonneg c)),
        Real.sqrt_mul hB, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg M)),
        Real.sqrt_mul (Nat.cast_nonneg c),
        Real.sqrt_sq (coprimeRowNorm_nonneg c K)]
      ring

/-- Unconditional Poisson-smoothed trivial bound for `dyadicBilinearForm` without coprime support
assumptions, expressed via `fullRowNorm`. -/
theorem norm_dyadicBilinearForm_le_trivial_full {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))) *
        Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
        dyadicL2Norm M α * dyadicL2Norm N β * fullRowNorm c K := by
  have hcs := norm_dyadicBilinearForm_le_sqrt_sum_sq M N α β K
  let B : ℝ := SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))
  have hB : 0 ≤ B := mul_nonneg SchwartzMap.dyadicBandFourierBound_pos.le (by positivity)
  have hsum :
      ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖K m n‖ ^ 2 ≤
        B * (c : ℝ) * (M : ℝ) * fullRowNorm c K ^ 2 := by
    calc
      ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖K m n‖ ^ 2 ≤
          ∑ _m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), B * (c : ℝ) * fullRowNorm c K ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (sum_Ico_norm_sq_le hc hN hK m).trans ?_
        dsimp only [B]
        exact mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_fullRowNorm hK m) (by positivity)
      _ = B * (c : ℝ) * (M : ℝ) * fullRowNorm c K ^ 2 := by
        have hcard : (Finset.Ico (M : ℤ) (2 * (M : ℤ))).card = M := by rw [Int.card_Ico]; omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
  refine hcs.trans ?_
  calc
    Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        Real.sqrt (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)),
          ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖K m n‖ ^ 2) ≤
        Real.sqrt ((M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          Real.sqrt (B * (c : ℝ) * (M : ℝ) * fullRowNorm c K ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) ?_
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (dyadicL2Norm_nonneg _ _))
        (dyadicL2Norm_nonneg _ _)
    _ = Real.sqrt B * Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm N β * fullRowNorm c K := by
      rw [Real.sqrt_mul (Nat.cast_nonneg M),
        Real.sqrt_mul (mul_nonneg (mul_nonneg hB (Nat.cast_nonneg c)) (Nat.cast_nonneg M)),
        Real.sqrt_mul (mul_nonneg hB (Nat.cast_nonneg c)),
        Real.sqrt_mul hB, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg M)),
        Real.sqrt_mul (Nat.cast_nonneg c),
        Real.sqrt_sq (fullRowNorm_nonneg c K)]
      ring

end Papers.arxiv_2312_02525

end
