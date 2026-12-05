module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02525.Norms

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Finite-Field Shift-Correlation Differencing and `k`-Fold Iteration

This module develops the finite-field van der Corput differencing operator `Λ_ℓ K`
(`Papers.arxiv_2312_02525.shiftCorr`) and its `k`-fold tuple iteration
(`Papers.arxiv_2312_02525.iterShiftCorr`) from Section 1 of Ikuya Kaneko, "On a Finite Field
Analogue of van der Corput Differencing" (`arXiv:2312.02525v1`):

- `c`-periodicity in `ℓ`, conjugation symmetry, preservation of two-variable `c`-periodicity,
  triangle and diagonal bounds, constant-kernel evaluations, and Parseval identity over
  `Finset.range c`.
- Tuple recursion (`zero`, `succ`, `one`, `cons`, `snoc`, `succ_eq_shiftCorr_init`), biperiodicity
  preservation, constant-kernel bounds, and coprime-norm vanishing propagation for
  `iterShiftCorr`.

## Main declarations

- `Papers.arxiv_2312_02525.shiftCorr`: van der Corput differencing operator `Λ_ℓ K`.
- `Papers.arxiv_2312_02525.iterShiftCorr`: `k`-fold iterated differencing operator
  `Λ_{ℓ_{k-1}} ⋯ Λ_{ℓ_0} K`.
- `Papers.arxiv_2312_02525.sum_range_norm_shiftCorr_sq`: Parseval identity for `shiftCorr`
  modulo `c`.
- `Papers.arxiv_2312_02525.norm_iterShiftCorr_const_one_le`: uniform `c^((2^k - 1)/2)` bound for
  `iterShiftCorr` on the unit constant kernel.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), `\label{introduction}`:
  differencing operator `Λ_ℓ K` (line 78, `shiftCorr`) and its `k`-fold iteration
  `Λ_{ℓ_k} ⋯ Λ_{ℓ_1} K` (lines 89–91, `iterShiftCorr`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level discrepancies.
-/

public section

namespace Papers.arxiv_2312_02525

/-! ### 1. Shift-correlation operator `Λ_ℓ K` -/

private lemma norm_exp_neg_two_pi_I_div (c x : ℕ) (ℓ : ℤ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ) =
      (((-2 * Real.pi * (x : ℝ) * (ℓ : ℝ) / (c : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma sum_range_exp_neg_two_pi_I_div {c : ℕ} [NeZero c] (ℓ : ℤ) :
    (∑ x ∈ Finset.range c,
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ))) =
      if (c : ℤ) ∣ ℓ then (c : ℂ) else 0 := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hpi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) / (c : ℂ))
  have hpow : ∀ x : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)) = ζ ^ x := by
    intro x
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hζ_pow : ζ ^ c = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (c : ℂ) * (-2 * Real.pi * Complex.I * (ℓ : ℂ) / (c : ℂ)) =
        ((-ℓ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hc_ne]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I (-ℓ)
  have hζ_one : ζ = 1 ↔ (c : ℤ) ∣ ℓ := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : (-(ℓ : ℂ)) = (k : ℂ) * (c : ℂ) := by
        have h1 : -2 * Real.pi * Complex.I * (ℓ : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (c : ℂ) :=
          (div_eq_iff hc_ne).mp hk
        have h2 : (2 * Real.pi * Complex.I) * (-(ℓ : ℂ)) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (c : ℂ)) := by
          linear_combination h1
        exact mul_left_cancel₀ hpi_ne h2
      have hk_int : -ℓ = k * (c : ℤ) := by exact_mod_cast hk'
      exact ⟨-k, by linear_combination -hk_int⟩
    · rintro ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      push_cast
      field_simp [hc_ne]
  split_ifs with hdvd
  · rw [hζ_one.mpr hdvd]
    simp
  · rw [geom_sum_eq (mt hζ_one.mp hdvd), hζ_pow, sub_self, zero_div]

/-- The finite-field van der Corput shift-correlation (differencing) operator `Λ_ℓ K` modulo `c`,
defined by `(√c)⁻¹ * ∑ x ∈ Finset.range c, K m x * conj (K n x) * exp (-2πi x ℓ / c)`. -/
noncomputable def shiftCorr (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((Real.sqrt (c : ℝ))⁻¹ : ℂ) *
    ∑ x ∈ Finset.range c,
      K m (x : ℤ) * starRingEnd ℂ (K n (x : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ))

/-- Definitional equality for `shiftCorr`. -/
theorem shiftCorr_def (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m n : ℤ) :
    shiftCorr c ℓ K m n =
      ((Real.sqrt (c : ℝ))⁻¹ : ℂ) *
        ∑ x ∈ Finset.range c,
          K m (x : ℤ) * starRingEnd ℂ (K n (x : ℤ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)) := by
  rfl

@[simp, grind =]
theorem shiftCorr_zero_mod (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m n : ℤ) : shiftCorr 0 ℓ K m n = 0 := by
  simp [shiftCorr]

/-- Periodicity of `shiftCorr c ℓ K` with respect to shifting the frequency `ℓ` by `c`. -/
theorem shiftCorr_periodic_shift (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) :
    shiftCorr c (ℓ + (c : ℤ)) K = shiftCorr c ℓ K := by
  ext m n
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    simp only [shiftCorr_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    let k : ℤ := -(x : ℤ)
    have hexp : -2 * Real.pi * Complex.I * (x : ℂ) * ((ℓ + (c : ℤ) : ℤ) : ℂ) / (c : ℂ) =
        -2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [k]
      push_cast
      field_simp [hc_ne]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex conjugation of `shiftCorr` swaps `(m, n)` and negates the shift `ℓ`. -/
theorem conj_shiftCorr (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m n : ℤ) :
    starRingEnd ℂ (shiftCorr c ℓ K m n) = shiftCorr c (-ℓ) K n m := by
  rw [shiftCorr_def, shiftCorr_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)) =
      -2 * Real.pi * Complex.I * (x : ℂ) * ((-ℓ : ℤ) : ℂ) / (c : ℂ) := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj]
  ring

/-- `shiftCorr c ℓ K` preserves two-variable `c`-periodicity. -/
theorem IsBiperiodic.shiftCorr {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) (ℓ : ℤ) :
    IsBiperiodic c (shiftCorr c ℓ K) := by
  rw [isBiperiodic_iff]
  have h1 := (isBiperiodic_iff.mp hK).1
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
  · simp only [shiftCorr_def, h1 m]
  · simp only [shiftCorr_def, h1 n]

/-- Triangle-inequality bound for `‖shiftCorr c ℓ K m n‖`. -/
theorem norm_shiftCorr_le (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m n : ℤ) :
    ‖shiftCorr c ℓ K m n‖ ≤
      (Real.sqrt (c : ℝ))⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ * ‖K n (x : ℤ)‖ := by
  rw [shiftCorr_def, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_exp_neg_two_pi_I_div, mul_one]

/-- Diagonal bound for `‖shiftCorr c ℓ K m m‖` in terms of the row sum of squares. -/
theorem norm_shiftCorr_diag_le (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m : ℤ) :
    ‖shiftCorr c ℓ K m m‖ ≤
      (Real.sqrt (c : ℝ))⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 := by
  refine (norm_shiftCorr_le c ℓ K m m).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Diagonal bound for `‖shiftCorr c ℓ K m m‖` in terms of `rowMeanSq`. -/
theorem norm_shiftCorr_diag_le_rowMeanSq (c : ℕ) (ℓ : ℤ) (K : ℤ → ℤ → ℂ) (m : ℤ) :
    ‖shiftCorr c ℓ K m m‖ ≤ Real.sqrt (c : ℝ) * rowMeanSq c K m := by
  refine (norm_shiftCorr_diag_le c ℓ K m).trans_eq ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsqrt : Real.sqrt (c : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))).ne'
    calc
      (Real.sqrt (c : ℝ))⁻¹ * ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 =
          (Real.sqrt (c : ℝ))⁻¹ *
            ((Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) * rowMeanSq c K m) := by
        rw [sum_range_norm_sq_eq_mul_rowMeanSq, Real.mul_self_sqrt (Nat.cast_nonneg c)]
      _ = Real.sqrt (c : ℝ) * rowMeanSq c K m := by field_simp [hsqrt]

/-- Diagonal bound for `‖shiftCorr c ℓ K m m‖` on a coprime row via `coprimeRowNorm`. -/
theorem norm_shiftCorr_diag_le_coprimeRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (ℓ : ℤ) {m : ℤ} (hm : IsCoprime m (c : ℤ)) :
    ‖shiftCorr c ℓ K m m‖ ≤ Real.sqrt (c : ℝ) * coprimeRowNorm c K ^ 2 :=
  (norm_shiftCorr_diag_le_rowMeanSq c ℓ K m).trans
    (mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_coprimeRowNorm hK hm) (Real.sqrt_nonneg _))

/-- Diagonal bound for `‖shiftCorr c ℓ K m m‖` on any row via `fullRowNorm`. -/
theorem norm_shiftCorr_diag_le_fullRowNorm {c : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (ℓ m : ℤ) : ‖shiftCorr c ℓ K m m‖ ≤ Real.sqrt (c : ℝ) * fullRowNorm c K ^ 2 :=
  (norm_shiftCorr_diag_le_rowMeanSq c ℓ K m).trans
    (mul_le_mul_of_nonneg_left (rowMeanSq_le_sq_fullRowNorm hK m) (Real.sqrt_nonneg _))

/-- Evaluation of `shiftCorr` on a constant kernel `fun _ _ ↦ z` modulo `c > 0`. -/
theorem shiftCorr_const {c : ℕ} [NeZero c] (ℓ : ℤ) (z : ℂ) (m n : ℤ) :
    shiftCorr c ℓ (fun _ _ ↦ z) m n =
      if (c : ℤ) ∣ ℓ then ((Real.sqrt (c : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hsqrt : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c)))).ne'
  rw [shiftCorr_def]
  have hsum :
      (∑ x ∈ Finset.range c,
          z * (starRingEnd ℂ) z *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ))) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) *
          ∑ x ∈ Finset.range c,
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hsum, sum_range_exp_neg_two_pi_I_div]
  split_ifs with hdvd
  · have hc_eq : (c : ℂ) = (Real.sqrt (c : ℝ) : ℂ) * (Real.sqrt (c : ℝ) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg c)).symm
    rw [hc_eq]
    push_cast
    field_simp [hsqrt]
  · simp

/-- Evaluation of `shiftCorr` on the unit constant kernel `fun _ _ ↦ 1` modulo `c > 0`. -/
theorem shiftCorr_const_one {c : ℕ} [NeZero c] (ℓ m n : ℤ) :
    shiftCorr c ℓ (fun _ _ ↦ (1 : ℂ)) m n =
      if (c : ℤ) ∣ ℓ then (Real.sqrt (c : ℝ) : ℂ) else 0 := by
  simpa using shiftCorr_const ℓ (1 : ℂ) m n

/-- Parseval identity for `shiftCorr` summed over a complete set of frequencies modulo `c`. -/
theorem sum_range_norm_shiftCorr_sq (c : ℕ) (K : ℤ → ℤ → ℂ) (m n : ℤ) :
    ∑ ℓ ∈ Finset.range c, ‖shiftCorr c (ℓ : ℤ) K m n‖ ^ 2 =
      ∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 * ‖K n (x : ℤ)‖ ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hNe : NeZero c := ⟨hc⟩
    have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    let f : ℕ → ℂ := fun x ↦ K m (x : ℤ) * starRingEnd ℂ (K n (x : ℤ))
    let E : ℕ → ℕ → ℕ → ℂ := fun ℓ x y ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * ((x : ℤ) - (y : ℤ) : ℤ) / (c : ℂ))
    have hterm : ∀ ℓ : ℕ, ((‖shiftCorr c (ℓ : ℤ) K m n‖ ^ 2 : ℝ) : ℂ) =
        (c : ℂ)⁻¹ * ∑ x ∈ Finset.range c, ∑ y ∈ Finset.range c,
          f x * starRingEnd ℂ (f y) * E ℓ x y := by
      intro ℓ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [shiftCorr_def, map_mul, map_inv₀, map_sum, Complex.conj_ofReal]
      have hinv : ((Real.sqrt (c : ℝ) : ℂ))⁻¹ * ((Real.sqrt (c : ℝ) : ℂ))⁻¹ = (c : ℂ)⁻¹ := by
        rw [← mul_inv]
        congr 1
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg c)
      rw [mul_mul_mul_comm, hinv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [f, map_mul]
      rw [← Complex.exp_conj]
      let ux : ℂ := -2 * Real.pi * Complex.I * (x : ℂ) * (ℓ : ℂ) / (c : ℂ)
      let uy : ℂ := -2 * Real.pi * Complex.I * (y : ℂ) * (ℓ : ℂ) / (c : ℂ)
      have hexp : Complex.exp ux * Complex.exp ((starRingEnd ℂ) uy) = E ℓ x y := by
        rw [← Complex.exp_add]
        congr 1
        simp only [ux, uy, Complex.conj_ofReal, map_mul, map_neg, map_div₀, map_ofNat,
          Complex.conj_I, Complex.conj_natCast]
        push_cast
        ring
      linear_combination
        K m (x : ℤ) * (starRingEnd ℂ) (K n (x : ℤ)) *
          ((starRingEnd ℂ) (K m (y : ℤ)) * (starRingEnd ℂ) ((starRingEnd ℂ) (K n (y : ℤ)))) *
          hexp
    have hdvd_iff : ∀ x ∈ Finset.range c, ∀ y ∈ Finset.range c,
        ((c : ℤ) ∣ ((x : ℤ) - (y : ℤ))) ↔ x = y := by
      intro x hx y hy
      rw [Finset.mem_range] at hx hy
      constructor
      · rintro ⟨k, hk⟩
        rcases lt_trichotomy k 0 with hk0 | rfl | hk0
        · exfalso
          nlinarith
        · omega
        · exfalso
          nlinarith
      · rintro rfl
        simp
    have hcast : ((∑ ℓ ∈ Finset.range c, ‖shiftCorr c (ℓ : ℤ) K m n‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x ∈ Finset.range c, ‖K m (x : ℤ)‖ ^ 2 * ‖K n (x : ℤ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun ℓ _ ↦ hterm ℓ), ← Finset.mul_sum,
        Finset.sum_comm]
      have hxy : (∑ x ∈ Finset.range c, ∑ ℓ ∈ Finset.range c, ∑ y ∈ Finset.range c,
            f x * (starRingEnd ℂ) (f y) * E ℓ x y) =
          ∑ x ∈ Finset.range c, f x * (starRingEnd ℂ) (f x) * (c : ℂ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.sum_comm]
        have hy : (∑ y ∈ Finset.range c, ∑ ℓ ∈ Finset.range c,
              f x * (starRingEnd ℂ) (f y) * E ℓ x y) =
            ∑ y ∈ Finset.range c, if x = y then f x * (starRingEnd ℂ) (f y) * (c : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [← Finset.mul_sum]
          have hE : (∑ ℓ ∈ Finset.range c, E ℓ x y) =
              if (c : ℤ) ∣ ((x : ℤ) - (y : ℤ)) then (c : ℂ) else 0 :=
            sum_range_exp_neg_two_pi_I_div ((x : ℤ) - (y : ℤ))
          rw [hE]
          by_cases hxy_eq : x = y
          · subst hxy_eq
            simp
          · have hndvd : ¬ ((c : ℤ) ∣ ((x : ℤ) - (y : ℤ))) :=
              mt (hdvd_iff x hx y hy).mp hxy_eq
            simp [hxy_eq, hndvd]
        simp [hy, hx]
      rw [hxy, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcinv : (c : ℂ)⁻¹ * (c : ℂ) = 1 := inv_mul_cancel₀ hc_ne
      have hfnorm : f x * (starRingEnd ℂ) (f x) =
          ((‖K m (x : ℤ)‖ ^ 2 * ‖K n (x : ℤ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]
        congr 1
        simp only [f, norm_mul, RCLike.norm_conj, mul_pow]
      calc
        (c : ℂ)⁻¹ * (f x * (starRingEnd ℂ) (f x) * (c : ℂ)) =
            (f x * (starRingEnd ℂ) (f x)) * ((c : ℂ)⁻¹ * (c : ℂ)) := by ring
        _ = ((‖K m (x : ℤ)‖ ^ 2 * ‖K n (x : ℤ)‖ ^ 2 : ℝ) : ℂ) := by rw [hcinv, mul_one, hfnorm]
    exact Complex.ofReal_injective hcast

/-! ### 2. `k`-fold iterated shift-correlation operator -/

/-- The `k`-fold iterated shift-correlation operator `Λ_{ℓ_{k-1}} ⋯ Λ_{ℓ_0} K` along a shift tuple
`ℓ : Fin k → ℤ`, applying `shiftCorr c (ℓ 0)` first and `shiftCorr c (ℓ (k - 1))` last. -/
noncomputable def iterShiftCorr (c : ℕ) : {k : ℕ} → (Fin k → ℤ) → (ℤ → ℤ → ℂ) → (ℤ → ℤ → ℂ)
  | 0, _, K => K
  | _ + 1, ℓ, K => iterShiftCorr c (Fin.tail ℓ) (shiftCorr c (ℓ 0) K)

@[simp, grind =]
theorem iterShiftCorr_zero (c : ℕ) (ℓ : Fin 0 → ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c ℓ K = K := by
  rfl

/-- Step unfolding of `iterShiftCorr` peeling off the inner shift `ℓ 0`. -/
theorem iterShiftCorr_succ (c : ℕ) {k : ℕ} (ℓ : Fin (k + 1) → ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c ℓ K = iterShiftCorr c (Fin.tail ℓ) (shiftCorr c (ℓ 0) K) := by
  rfl

@[simp, grind =]
theorem iterShiftCorr_one (c : ℕ) (ℓ : Fin 1 → ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c ℓ K = shiftCorr c (ℓ 0) K := by
  rfl

@[simp, grind =]
theorem iterShiftCorr_cons (c : ℕ) {k : ℕ} (t : ℤ) (ℓ : Fin k → ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c (Fin.cons t ℓ) K = iterShiftCorr c ℓ (shiftCorr c t K) := by
  simp [iterShiftCorr]

@[simp, grind =]
theorem iterShiftCorr_snoc (c : ℕ) {k : ℕ} (ℓ : Fin k → ℤ) (t : ℤ) (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c (Fin.snoc ℓ t) K = shiftCorr c t (iterShiftCorr c ℓ K) := by
  induction k generalizing K with
  | zero =>
    rw [iterShiftCorr_one, iterShiftCorr_zero]
    have h0 : Fin.snoc (α := fun _ ↦ ℤ) ℓ t 0 = t := rfl
    exact congrArg (fun x ↦ shiftCorr c x K) h0
  | succ k ih =>
    have h0 : Fin.snoc (α := fun _ ↦ ℤ) ℓ t 0 = ℓ 0 := by
      rw [← Fin.castSucc_zero]
      simp
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℤ) ℓ t) =
        Fin.snoc (α := fun _ ↦ ℤ) (Fin.tail ℓ) t := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.tail]
      · simp only [Fin.tail, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [iterShiftCorr_succ, h0, htail, ih, iterShiftCorr_succ]

/-- Outer-step unfolding of `iterShiftCorr` separating the last shift `ℓ (Fin.last k)` from
`Fin.init ℓ`. -/
theorem iterShiftCorr_succ_eq_shiftCorr_init (c : ℕ) {k : ℕ} (ℓ : Fin (k + 1) → ℤ)
    (K : ℤ → ℤ → ℂ) :
    iterShiftCorr c ℓ K = shiftCorr c (ℓ (Fin.last k)) (iterShiftCorr c (Fin.init ℓ) K) := by
  conv_lhs => rw [← Fin.snoc_init_self ℓ]
  rw [iterShiftCorr_snoc]

/-- `iterShiftCorr` preserves two-variable `c`-periodicity for any shift tuple `ℓ : Fin k → ℤ`. -/
theorem IsBiperiodic.iterShiftCorr {c k : ℕ} {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (ℓ : Fin k → ℤ) : IsBiperiodic c (iterShiftCorr c ℓ K) := by
  induction k generalizing K with
  | zero => exact hK
  | succ k ih => exact ih (hK.shiftCorr (ℓ 0)) (Fin.tail ℓ)

/-- Evaluation of `iterShiftCorr` at zero shifts on the unit constant kernel `fun _ _ ↦ 1`. -/
theorem iterShiftCorr_const_one_zero {c : ℕ} [NeZero c] (k : ℕ) (m n : ℤ) :
    iterShiftCorr c (fun _ : Fin k ↦ (0 : ℤ)) (fun _ _ ↦ (1 : ℂ)) m n =
      ((Real.sqrt (c : ℝ)) ^ (2 ^ k - 1) : ℂ) := by
  have hfn : iterShiftCorr c (fun _ : Fin k ↦ (0 : ℤ)) (fun _ _ ↦ (1 : ℂ)) =
      fun _ _ ↦ ((Real.sqrt (c : ℝ)) ^ (2 ^ k - 1) : ℂ) := by
    induction k with
    | zero =>
      ext
      simp
    | succ k ih =>
      have hinit : Fin.init (fun _ : Fin (k + 1) ↦ (0 : ℤ)) = fun _ : Fin k ↦ (0 : ℤ) := rfl
      rw [iterShiftCorr_succ_eq_shiftCorr_init, hinit, ih]
      ext a b
      rw [shiftCorr_const]
      simp only [dvd_zero, ↓reduceIte]
      have hnonneg : 0 ≤ Real.sqrt (c : ℝ) ^ (2 ^ k - 1) := pow_nonneg (Real.sqrt_nonneg _) _
      have hnorm : ‖((Real.sqrt (c : ℝ) ^ (2 ^ k - 1) : ℝ) : ℂ)‖ =
          Real.sqrt (c : ℝ) ^ (2 ^ k - 1) := by
        exact_mod_cast Real.norm_of_nonneg hnonneg
      have hexp : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      push_cast at hnorm ⊢
      rw [← Complex.ofReal_pow, hnorm]
      norm_cast
      rw [← pow_mul, ← pow_succ', hexp]
  exact congr_fun (congr_fun hfn m) n

/-- Uniform pointwise norm bound for `iterShiftCorr c ℓ (fun _ _ ↦ 1)` across arbitrary shift
tuples `ℓ : Fin k → ℤ` when `0 < c`. -/
theorem norm_iterShiftCorr_const_one_le {c : ℕ} (hc : 0 < c) :
    ∀ (k : ℕ) (ℓ : Fin k → ℤ) (m n : ℤ),
      ‖iterShiftCorr c ℓ (fun _ _ ↦ (1 : ℂ)) m n‖ ≤ Real.sqrt (c : ℝ) ^ (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro ℓ m n
    simp
  | succ k ih =>
    intro ℓ m n
    rw [iterShiftCorr_succ_eq_shiftCorr_init]
    refine (norm_shiftCorr_le c (ℓ (Fin.last k)) _ m n).trans ?_
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
    let B : ℝ := Real.sqrt (c : ℝ) ^ (2 ^ k - 1)
    have hsum :
        ∑ x ∈ Finset.range c,
            ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) m (x : ℤ)‖ *
              ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) n (x : ℤ)‖ ≤
          (c : ℝ) * B ^ 2 := by
      calc
        ∑ x ∈ Finset.range c,
            ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) m (x : ℤ)‖ *
              ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) n (x : ℤ)‖ ≤
            ∑ _x ∈ Finset.range c, B * B := by
          gcongr with x _
          · exact ih (Fin.init ℓ) m (x : ℤ)
          · exact ih (Fin.init ℓ) n (x : ℤ)
        _ = (c : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    calc
      (Real.sqrt (c : ℝ))⁻¹ *
          ∑ x ∈ Finset.range c,
            ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) m (x : ℤ)‖ *
              ‖iterShiftCorr c (Fin.init ℓ) (fun _ _ ↦ (1 : ℂ)) n (x : ℤ)‖ ≤
          (Real.sqrt (c : ℝ))⁻¹ * ((c : ℝ) * B ^ 2) := by
        gcongr
      _ = Real.sqrt (c : ℝ) * B ^ 2 := by
        conv_lhs =>
          rhs
          lhs
          rw [← Real.sq_sqrt hc_pos.le]
        field_simp [hsqrt_pos.ne']
      _ = Real.sqrt (c : ℝ) ^ (2 ^ (k + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hexp : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by omega
        dsimp [B]
        rw [← pow_mul, ← pow_succ', hexp]

/-- Uniform `coprimeRowNorm` bound for `iterShiftCorr c ℓ (fun _ _ ↦ 1)` when `0 < c`. -/
theorem coprimeRowNorm_iterShiftCorr_const_one_le {c : ℕ} (hc : 0 < c) {k : ℕ}
    (ℓ : Fin k → ℤ) :
    coprimeRowNorm c (iterShiftCorr c ℓ (fun _ _ ↦ (1 : ℂ))) ≤
      Real.sqrt (c : ℝ) ^ (2 ^ k - 1) :=
  coprimeRowNorm_le_of_norm_le (pow_nonneg (Real.sqrt_nonneg _) _) fun m _ x _ ↦
    norm_iterShiftCorr_const_one_le hc k ℓ m (x : ℤ)

/-- If a `c`-biperiodic kernel has `coprimeRowNorm c K = 0`, then `shiftCorr c ℓ K` also has
`coprimeRowNorm c (shiftCorr c ℓ K) = 0`. -/
theorem coprimeRowNorm_shiftCorr_eq_zero {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (h0 : coprimeRowNorm c K = 0) (ℓ : ℤ) :
    coprimeRowNorm c (shiftCorr c ℓ K) = 0 := by
  refine le_antisymm ?_ (coprimeRowNorm_nonneg _ _)
  refine coprimeRowNorm_le_of_norm_le le_rfl fun m hm x _ ↦ ?_
  have hrm : rowMeanSq c K m = 0 := by
    have hle := rowMeanSq_le_sq_coprimeRowNorm hK hm
    rw [h0, zero_pow two_ne_zero] at hle
    exact le_antisymm hle (rowMeanSq_nonneg c K m)
  have hKm : ∀ y ∈ Finset.range c, K m (y : ℤ) = 0 := fun y hy ↦
    eq_zero_of_rowMeanSq_eq_zero hrm hy
  have hzero : shiftCorr c ℓ K m (x : ℤ) = 0 := by
    rw [shiftCorr_def]
    have hsum : ∑ y ∈ Finset.range c, K m (y : ℤ) * starRingEnd ℂ (K (x : ℤ) (y : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (ℓ : ℂ) / (c : ℂ)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hKm y hy]
    rw [hsum, mul_zero]
  simp [hzero]

/-- If a `c`-biperiodic kernel has `coprimeRowNorm c K = 0`, then every `k`-fold iterated
shift-correlation `iterShiftCorr c ℓ K` also has `coprimeRowNorm = 0`. -/
theorem coprimeRowNorm_iterShiftCorr_eq_zero {c : ℕ} {K : ℤ → ℤ → ℂ}
    (hK : IsBiperiodic c K) (h0 : coprimeRowNorm c K = 0) {k : ℕ} (ℓ : Fin k → ℤ) :
    coprimeRowNorm c (iterShiftCorr c ℓ K) = 0 := by
  induction k generalizing K with
  | zero => simpa using h0
  | succ k ih =>
    rw [iterShiftCorr_succ]
    exact ih (hK.shiftCorr (ℓ 0)) (coprimeRowNorm_shiftCorr_eq_zero hK h0 (ℓ 0)) (Fin.tail ℓ)

end Papers.arxiv_2312_02525

end
