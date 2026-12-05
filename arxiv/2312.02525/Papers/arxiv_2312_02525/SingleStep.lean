module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2312_02525.BilinearForm

/-!
# Smoothed Second Moment and Single-Step Finite Field van der Corput Differencing

This module formalizes the single differencing step in Section 3 of Ikuya Kaneko, "On a Finite
Field Analogue of van der Corput Differencing" (`arXiv:2312.02525v1`):

1. The dyadic Poisson prefactor `dyadicPoissonConst c N` and symmetric integer shift window
   `shiftWindow B := Finset.Icc (-⌊B⌋) ⌊B⌋`.
2. Applying Cauchy–Schwarz in `n` and band-limited periodic Poisson summation
   (`sum_Ico_nonneg_le_periodicDFT_dyadicBand`) to express the smoothed second moment in terms of
   `∑ ℓ, ‖S_{Λ_ℓ K}(M, M; α, conj ∘ α)‖`.
3. Splitting into diagonal (`m₁ = m₂`) and off-diagonal (`m₁ ≠ m₂`) contributions to prove the
   single-step van der Corput inequality for both `dyadicOffDiagForm` and `dyadicBilinearForm`
   (in both coprime-supported and unrestricted `fullRowNorm` versions).

## Main declarations

- `Papers.arxiv_2312_02525.dyadicPoissonConst`: explicit Poisson cutoff constant
  `√(dyadicBandFourierBound * (1 / 2 + N / c))`.
- `Papers.arxiv_2312_02525.shiftWindow`: symmetric integer window `Icc (-⌊B⌋) ⌊B⌋`.
- `Papers.arxiv_2312_02525.sum_Ico_norm_dyadic_sq_le_sum_shiftCorr`: Fourier dual sum bound
  for the dyadic second moment.
- `Papers.arxiv_2312_02525.single_step_offDiag_exists_coprime`,
  `Papers.arxiv_2312_02525.single_step_offDiag_exists_full`: single-step differencing bounds
  with off-diagonal remainder `dyadicOffDiagForm`.
- `Papers.arxiv_2312_02525.single_step_bilinear_exists_coprime`,
  `Papers.arxiv_2312_02525.single_step_bilinear_exists_full`: single-step differencing bounds
  returning a full `dyadicBilinearForm` at shifted `c`-biperiodic kernel `shiftCorr c ℓ K`.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), Section 3 (lines 136–168):
  `sum_Ico_norm_dyadic_sq_le_sum_shiftCorr` (lines 138–149),
  `single_step_offDiag_exists_coprime` / `single_step_offDiag_exists_full` (lines 151–167), and
  `single_step_bilinear_exists_coprime` / `single_step_bilinear_exists_full` (ready for iteration).

## Formalization Notes

See `README.md#formalization-notes`. Here `dyadicPoissonConst c N` retains the exact
`1 / 2 + N / c` contribution from `ℓ = 0` unconditionally, and both coprime-restricted
(`coprimeRowNorm`) and unrestricted (`fullRowNorm`) versions are proved.
-/

public section

open scoped FourierTransform SchwartzMap

namespace Papers.arxiv_2312_02525

/-! ### 1. Poisson prefactor and symmetric shift window -/

/-- Explicit prefactor `√(dyadicBandFourierBound * (1 / 2 + N / c))` arising from band-limited
periodic Poisson summation on `[N, 2N)` modulo `c`. -/
noncomputable def dyadicPoissonConst (c N : ℕ) : ℝ :=
  Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ)))

/-- Definitional equality for `dyadicPoissonConst`. -/
theorem dyadicPoissonConst_def (c N : ℕ) :
    dyadicPoissonConst c N =
      Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))) := by
  rfl

/-- Strict positivity of `dyadicPoissonConst c N` for all `c, N : ℕ`. -/
theorem dyadicPoissonConst_pos (c N : ℕ) : 0 < dyadicPoissonConst c N := by
  rw [dyadicPoissonConst_def]
  apply Real.sqrt_pos.mpr
  exact mul_pos SchwartzMap.dyadicBandFourierBound_pos (by positivity)

/-- Nonnegativity of `dyadicPoissonConst c N`. -/
theorem dyadicPoissonConst_nonneg (c N : ℕ) : 0 ≤ dyadicPoissonConst c N :=
  (dyadicPoissonConst_pos c N).le

/-- Uniform upper bound on `dyadicPoissonConst c N` when `N ≤ R * c` and `0 < c`. -/
theorem dyadicPoissonConst_le_of_div_le {c N : ℕ} (hc : 0 < c) {R : ℝ}
    (hdiv : (N : ℝ) ≤ R * (c : ℝ)) :
    dyadicPoissonConst c N ≤ Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R)) := by
  rw [dyadicPoissonConst_def]
  apply Real.sqrt_le_sqrt
  gcongr
  · exact SchwartzMap.dyadicBandFourierBound_pos.le
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hc)).mpr hdiv

/-- Growth separation bound `dyadicPoissonConst c N ≤ √C_V * √(1 + N / c)`. -/
theorem dyadicPoissonConst_le_mul_sqrt_one_add (c N : ℕ) :
    dyadicPoissonConst c N ≤
      Real.sqrt SchwartzMap.dyadicBandFourierBound * Real.sqrt (1 + (N : ℝ) / (c : ℝ)) := by
  rw [dyadicPoissonConst_def,
    ← Real.sqrt_mul SchwartzMap.dyadicBandFourierBound_pos.le]
  apply Real.sqrt_le_sqrt
  gcongr
  · exact SchwartzMap.dyadicBandFourierBound_pos.le
  · linarith

/-- Symmetric integer interval `Finset.Icc (-⌊B⌋) ⌊B⌋` representing `{ℓ : ℤ | |(ℓ : ℝ)| ≤ B}`
for `0 ≤ B`. -/
noncomputable def shiftWindow (B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B⌋) ⌊B⌋

/-- Definitional equality for `shiftWindow`. -/
theorem shiftWindow_def (B : ℝ) : shiftWindow B = Finset.Icc (-⌊B⌋) ⌊B⌋ := by
  rfl

/-- Membership characterization for `shiftWindow B`. -/
theorem mem_shiftWindow (B : ℝ) (ℓ : ℤ) :
    ℓ ∈ shiftWindow B ↔ |(ℓ : ℝ)| ≤ B := by
  rw [shiftWindow_def, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    have hlo : (-(⌊B⌋ : ℝ)) ≤ (ℓ : ℝ) := by exact_mod_cast h1
    have hhi : (ℓ : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Int.le_floor.mpr h2⟩
    have hneg : -ℓ ≤ ⌊B⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega

/-- Zero belongs to `shiftWindow B` whenever `0 ≤ B`. -/
theorem zero_mem_shiftWindow {B : ℝ} (hB : 0 ≤ B) : (0 : ℤ) ∈ shiftWindow B :=
  (mem_shiftWindow B 0).mpr (by simpa using hB)

/-- Nonemptiness of `shiftWindow B` whenever `0 ≤ B`. -/
theorem shiftWindow_nonempty {B : ℝ} (hB : 0 ≤ B) : (shiftWindow B).Nonempty :=
  ⟨0, zero_mem_shiftWindow hB⟩

/-- Monotonicity of `shiftWindow B` in `B`. -/
theorem shiftWindow_mono {B₁ B₂ : ℝ} (h12 : B₁ ≤ B₂) :
    shiftWindow B₁ ⊆ shiftWindow B₂ := by
  intro ℓ hℓ
  exact (mem_shiftWindow B₂ ℓ).mpr (((mem_shiftWindow B₁ ℓ).mp hℓ).trans h12)

/-- Cardinality bound for `shiftWindow B` when `0 ≤ B`. -/
theorem card_shiftWindow_le {B : ℝ} (hB : 0 ≤ B) :
    ((shiftWindow B).card : ℝ) ≤ 2 * B + 1 := by
  rw [shiftWindow_def]
  exact card_Icc_neg_floor_le hB

/-! ### 2. Smoothed second moment and Fourier dual sum -/

/-- Smoothed second-moment Poisson bound: for `0 < c`, `0 < N`, and `c`-biperiodic `K`,
`∑ n ∈ [N, 2N), ‖∑ m ∈ [M, 2M), α m * K m n‖ ^ 2` is bounded by
`(N / √c) * dyadicBandFourierBound * ∑ ℓ ∈ shiftWindow (c / (4 * N)),`
`‖S_{Λ_ℓ K}(M, M; α, conj α)‖`. -/
theorem sum_Ico_norm_dyadic_sq_le_sum_shiftCorr {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (M : ℕ) (α : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)),
        ‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m n‖ ^ 2 ≤
      (N : ℝ) / Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
        ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
          ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ := by
  let F : ℤ → ℝ := fun n ↦ ‖∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m * K m n‖ ^ 2
  have hper : Function.Periodic F (c : ℤ) := by
    intro n
    dsimp only [F]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hK.periodic_right m n]
  have hpois := sum_Ico_nonneg_le_periodicDFT_dyadicBand hc hN hper (fun _ ↦ sq_nonneg _)
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcpos
  let L : ℤ := ⌊(c : ℝ) / (4 * (N : ℝ))⌋
  have hsum_le :
      ‖∑ ℓ ∈ Finset.Icc (-L) L,
          ZMod.periodicDFT c (fun x ↦ (F x : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
        Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
          ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
            ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ := by
    rw [shiftWindow_def]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [norm_mul, periodicDFT_norm_dyadic_sq_eq, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (c : ℝ) *
          ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ *
          ‖𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
          Real.sqrt (c : ℝ) *
            ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ *
            SchwartzMap.dyadicBandFourierBound :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_fourier_dyadicBandMajorant_le _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
            ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ := by
        ring
  refine hpois.trans ?_
  calc
    (N : ℝ) / (c : ℝ) *
        ‖∑ ℓ ∈ Finset.Icc (-L) L,
          ZMod.periodicDFT c (fun x ↦ (F x : ℂ)) ℓ *
            𝓕 (SchwartzMap.dyadicBandMajorant : ℝ → ℂ) (-((N : ℝ) * (ℓ : ℝ) / (c : ℝ)))‖ ≤
        (N : ℝ) / (c : ℝ) *
          (Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
            ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖) :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg hNpos.le hcpos.le)
    _ = (N : ℝ) / Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
          ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
            ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ := by
      have hdiv_sqrt : (N : ℝ) / (c : ℝ) * Real.sqrt (c : ℝ) = (N : ℝ) / Real.sqrt (c : ℝ) := by
        conv_lhs =>
          lhs
          rhs
          rw [← Real.sq_sqrt hcpos.le]
        field_simp [hsqrt_pos.ne']
      calc
        (N : ℝ) / (c : ℝ) *
            (Real.sqrt (c : ℝ) * SchwartzMap.dyadicBandFourierBound *
              ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖) =
            ((N : ℝ) / (c : ℝ) * Real.sqrt (c : ℝ)) * SchwartzMap.dyadicBandFourierBound *
              ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
                ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ := by
          ring
        _ = _ := by rw [hdiv_sqrt]

/-- First-step Cauchy–Schwarz and Poisson dual-sum inequality for `dyadicBilinearForm`. -/
theorem norm_dyadicBilinearForm_le_sqrt_sum_shiftCorr {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ‖dyadicBilinearForm M N α β K‖ ≤
      (N : ℝ) * dyadicL2Norm N β *
        Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
          ∑ ℓ ∈ shiftWindow ((c : ℝ) / (4 * (N : ℝ))),
            ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖) := by
  have hcs := norm_dyadicBilinearForm_le_sq α β K
    (sum_Ico_norm_dyadic_sq_le_sum_shiftCorr hc hN M α hK)
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  refine hcs.trans_eq ?_
  congr 2
  field_simp [hNne]

/-! ### 3. Single-step differencing with diagonal/off-diagonal split -/

private lemma sqrt_add_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma c_quarter_rpow_eq_sqrt_sqrt (c : ℕ) :
    (c : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (c : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg c)]
  norm_num

private lemma single_step_prefactor_simplify {c N : ℕ} (hc : 0 < c) (hN : 0 < N) (Y : ℝ) :
    (N : ℝ) * Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
        (((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * Y)) =
      dyadicPoissonConst c N * ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt Y) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcpos
  have hc_id : (Real.sqrt (c : ℝ))⁻¹ * (c : ℝ) = Real.sqrt (c : ℝ) := by
    calc
      (Real.sqrt (c : ℝ))⁻¹ * (c : ℝ) =
          (Real.sqrt (c : ℝ))⁻¹ * (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) := by
        rw [Real.mul_self_sqrt hcpos.le]
      _ = Real.sqrt (c : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hinside :
      (Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
          (((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * Y) =
        (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))) *
          ((Real.sqrt (c : ℝ) / (N : ℝ)) * Y) := by
    calc
      (Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
          (((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * Y) =
          (SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ))) *
            ((((Real.sqrt (c : ℝ))⁻¹ * (c : ℝ)) / (N : ℝ)) * Y) := by ring
      _ = _ := by rw [hc_id]
  have hmul1 : 0 ≤ SchwartzMap.dyadicBandFourierBound * (1 / 2 + (N : ℝ) / (c : ℝ)) :=
    mul_nonneg SchwartzMap.dyadicBandFourierBound_pos.le (by positivity)
  have hmul2 : 0 ≤ Real.sqrt (c : ℝ) / (N : ℝ) := div_nonneg (Real.sqrt_nonneg _) hNpos.le
  rw [hinside, Real.sqrt_mul hmul1, Real.sqrt_mul hmul2,
    Real.sqrt_div (Real.sqrt_nonneg _), ← dyadicPoissonConst_def, ← c_quarter_rpow_eq_sqrt_sqrt]
  have hN_eq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt hNpos.le).symm
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  calc
    (N : ℝ) * (dyadicPoissonConst c N * ((c : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (N : ℝ) * Real.sqrt Y)) =
        dyadicPoissonConst c N * ((c : ℝ) ^ (1 / 4 : ℝ) *
          ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ)) * Real.sqrt Y) := by
      conv_lhs => lhs; rw [hN_eq]
      ring
    _ = dyadicPoissonConst c N * ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt Y) := by
      rw [mul_div_cancel_right₀ _ hNsqrt_ne]

private lemma norm_dyadicDiagForm_shiftCorr_le_of_rowMeanSq_le (c : ℕ) (ℓ : ℤ) (M : ℕ)
    (α : ℤ → ℂ) (K : ℤ → ℤ → ℂ) {R : ℝ}
    (hR : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → rowMeanSq c K m ≤ R ^ 2) :
    ‖dyadicDiagForm M α (shiftCorr c ℓ K)‖ ≤
      Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2 := by
  refine (norm_dyadicDiagForm_shiftCorr_le c ℓ M α K).trans ?_
  have hsum : ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
      (∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * R ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    by_cases h0 : α m = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hR m hm h0) (sq_nonneg _)
  calc
    Real.sqrt (c : ℝ) * ∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2 * rowMeanSq c K m ≤
        Real.sqrt (c : ℝ) *
          ((∑ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), ‖α m‖ ^ 2) * R ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2 := by
      rw [sum_norm_sq_eq_mul_sq_dyadicL2Norm]
      ring

private lemma quarter_sqrt_diag_mul_eq (c M N : ℕ) (α β : ℤ → ℂ) {R : ℝ} (hR0 : 0 ≤ R) :
    (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
        Real.sqrt (Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2) =
      Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β * R := by
  have hD_sqrt :
      Real.sqrt (Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2) =
        (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M : ℝ) * dyadicL2Norm M α * R := by
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg M))
        (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg M)),
      Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq (dyadicL2Norm_nonneg M α),
      Real.sqrt_sq hR0, ← c_quarter_rpow_eq_sqrt_sqrt]
  have hc_id : (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (c : ℝ) := by
    rw [c_quarter_rpow_eq_sqrt_sqrt, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hcMN : Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) =
      Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg M)),
      Real.sqrt_mul (Nat.cast_nonneg c)]
  rw [hD_sqrt, hcMN, ← hc_id]
  ring

private lemma single_step_offDiag_exists_of_rowMeanSq_le {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → rowMeanSq c K m ≤ R ^ 2) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β * R +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hB0 : (0 : ℝ) ≤ (c : ℝ) / (4 * (N : ℝ)) := by positivity
  let win := shiftWindow ((c : ℝ) / (4 * (N : ℝ)))
  have hwin_ne : win.Nonempty := shiftWindow_nonempty hB0
  let D : ℝ := Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Nat.cast_nonneg M)) (sq_nonneg _)) (sq_nonneg R)
  let S_off : ℝ := win.sup' hwin_ne (fun ℓ ↦ ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖)
  have hS_off : 0 ≤ S_off := (norm_nonneg _).trans
    (Finset.le_sup' (fun ℓ ↦ ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖)
      (zero_mem_shiftWindow hB0))
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_eq⟩ :=
    Finset.exists_mem_eq_sup' hwin_ne (fun ℓ ↦ ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖)
  refine ⟨ℓ₀, (mem_shiftWindow _ _).mp hℓ₀_mem, ?_⟩
  have hterm (ℓ : ℤ) (hℓ : ℓ ∈ win) :
      ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ ≤ D + S_off := by
    rw [dyadicBilinearForm_conj_eq_diag_add_offDiag]
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (norm_dyadicDiagForm_shiftCorr_le_of_rowMeanSq_le c ℓ M α K hR)
      (Finset.le_sup' (fun t ↦ ‖dyadicOffDiagForm M α (shiftCorr c t K)‖) hℓ)
  have hcard : (win.card : ℝ) ≤ (c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ)) := by
    have h1 := card_shiftWindow_le hB0
    have h2 : 2 * ((c : ℝ) / (4 * (N : ℝ))) + 1 =
        (c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ)) := by
      field_simp [hcpos.ne', hNpos.ne']
      ring
    linarith
  have hsum :
      ∑ ℓ ∈ win, ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ ≤
        ((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * (D + S_off) := by
    calc
      ∑ ℓ ∈ win, ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ ≤
          ∑ _ℓ ∈ win, (D + S_off) := Finset.sum_le_sum hterm
      _ = (win.card : ℝ) * (D + S_off) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * (D + S_off) :=
        mul_le_mul_of_nonneg_right hcard (add_nonneg hD hS_off)
  have hpre_nn : 0 ≤ (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
      (dyadicL2Norm_nonneg N β)
  refine (norm_dyadicBilinearForm_le_sqrt_sum_shiftCorr hc hN α β hK).trans ?_
  calc
    (N : ℝ) * dyadicL2Norm N β *
        Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
          ∑ ℓ ∈ win, ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
            (shiftCorr c ℓ K)‖) ≤
        dyadicL2Norm N β * ((N : ℝ) *
          Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
            (((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * (D + S_off)))) := by
      have hsqrt_le :
          Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
              ∑ ℓ ∈ win, ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖) ≤
            Real.sqrt ((Real.sqrt (c : ℝ))⁻¹ * SchwartzMap.dyadicBandFourierBound *
              (((c : ℝ) / (N : ℝ) * (1 / 2 + (N : ℝ) / (c : ℝ))) * (D + S_off))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            SchwartzMap.dyadicBandFourierBound_pos.le))
      calc
        (N : ℝ) * dyadicL2Norm N β * Real.sqrt _ =
            dyadicL2Norm N β * ((N : ℝ) * Real.sqrt _) := by ring
        _ ≤ dyadicL2Norm N β * ((N : ℝ) * Real.sqrt _) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hNpos.le)
            (dyadicL2Norm_nonneg N β)
    _ = dyadicPoissonConst c N *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt (D + S_off)) := by
      rw [single_step_prefactor_simplify hc hN (D + S_off)]
      ring
    _ ≤ dyadicPoissonConst c N *
          ((c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            (Real.sqrt D + Real.sqrt S_off)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sqrt_add_le_of_nonneg hD hS_off) hpre_nn)
        (dyadicPoissonConst_nonneg c N)
    _ = dyadicPoissonConst c N *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β * R +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ₀ K)‖) := by
      have hq := quarter_sqrt_diag_mul_eq c M N α β hR0
      dsimp only [S_off, D] at hℓ₀_eq ⊢
      rw [← hℓ₀_eq]
      linear_combination dyadicPoissonConst c N * hq

/-- Single-step van der Corput differencing bound (coprime-supported `α`, with explicit
off-diagonal remainder `dyadicOffDiagForm`). -/
theorem single_step_offDiag_exists_coprime {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              coprimeRowNorm c K +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖) :=
  single_step_offDiag_exists_of_rowMeanSq_le hc hN α β hK (coprimeRowNorm_nonneg c K)
    fun m hm hnz ↦ rowMeanSq_le_sq_coprimeRowNorm hK (hα m hm hnz)

/-- Single-step van der Corput differencing bound (unconditional on `α`, using `fullRowNorm`,
with explicit off-diagonal remainder `dyadicOffDiagForm`). -/
theorem single_step_offDiag_exists_full {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              fullRowNorm c K +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖) :=
  single_step_offDiag_exists_of_rowMeanSq_le hc hN α β hK (fullRowNorm_nonneg c K)
    fun m _ _ ↦ rowMeanSq_le_sq_fullRowNorm hK m

private lemma single_step_bilinear_exists_of_rowMeanSq_le {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → rowMeanSq c K m ≤ R ^ 2) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R) +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖) := by
  obtain ⟨ℓ, hℓ, hstep⟩ := single_step_offDiag_exists_of_rowMeanSq_le hc hN α β hK hR0 hR
  refine ⟨ℓ, hℓ, hstep.trans ?_⟩
  let D : ℝ := Real.sqrt (c : ℝ) * (M : ℝ) * dyadicL2Norm M α ^ 2 * R ^ 2
  have hdiag : ‖dyadicDiagForm M α (shiftCorr c ℓ K)‖ ≤ D :=
    norm_dyadicDiagForm_shiftCorr_le_of_rowMeanSq_le c ℓ M α K hR
  have hoff : ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖ ≤
      ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K)‖ + D := by
    have heq : dyadicOffDiagForm M α (shiftCorr c ℓ K) =
        dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m)) (shiftCorr c ℓ K) -
          dyadicDiagForm M α (shiftCorr c ℓ K) := by
      rw [dyadicBilinearForm_conj_eq_diag_add_offDiag]
      ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add_right hdiag _)
  have hsqrt_off :
      Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖ ≤
        Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
          (shiftCorr c ℓ K)‖ + Real.sqrt D :=
    (Real.sqrt_le_sqrt hoff).trans (sqrt_add_le_of_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg M))
        (sq_nonneg _)) (sq_nonneg R)))
  have hpre_nn : 0 ≤ (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
      (dyadicL2Norm_nonneg N β)
  calc
    dyadicPoissonConst c N *
        (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β * R +
          (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
            Real.sqrt ‖dyadicOffDiagForm M α (shiftCorr c ℓ K)‖) ≤
        dyadicPoissonConst c N *
          (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β * R +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              (Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖ + Real.sqrt D)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hsqrt_off hpre_nn) _)
        (dyadicPoissonConst_nonneg c N)
    _ = dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              R) +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖) := by
      have hD_term := quarter_sqrt_diag_mul_eq c M N α β hR0
      dsimp only [D]
      linear_combination dyadicPoissonConst c N * hD_term

/-- Single-step van der Corput differencing bound (coprime-supported `α`), returning a full
`dyadicBilinearForm` at `shiftCorr c ℓ K` ready for iteration. -/
theorem single_step_bilinear_exists_coprime {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              coprimeRowNorm c K) +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖) :=
  single_step_bilinear_exists_of_rowMeanSq_le hc hN α β hK (coprimeRowNorm_nonneg c K)
    fun m hm hnz ↦ rowMeanSq_le_sq_coprimeRowNorm hK (hα m hm hnz)

/-- Single-step van der Corput differencing bound (unconditional on `α`, using `fullRowNorm`),
returning a full `dyadicBilinearForm` at `shiftCorr c ℓ K` ready for iteration. -/
theorem single_step_bilinear_exists_full {c M N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∃ ℓ : ℤ, |(ℓ : ℝ)| ≤ (c : ℝ) / (4 * (N : ℝ)) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        dyadicPoissonConst c N *
          (2 * (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
              fullRowNorm c K) +
            (c : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) * dyadicL2Norm N β *
              Real.sqrt ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (shiftCorr c ℓ K)‖) :=
  single_step_bilinear_exists_of_rowMeanSq_le hc hN α β hK (fullRowNorm_nonneg c K)
    fun m _ _ ↦ rowMeanSq_le_sq_fullRowNorm hK m

end Papers.arxiv_2312_02525

end
