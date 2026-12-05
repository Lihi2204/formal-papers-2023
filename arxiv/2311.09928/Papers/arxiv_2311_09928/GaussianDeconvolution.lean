module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.GaussianKernelBounds
public import Papers.arxiv_2311_09928.TranslationInvariantMain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian Deconvolution Sparsistency (Theorem 4) and Non-Vacuity Witnesses

Formalizes **Theorem 4** (`thm:Gaussian`, `sections/trans-inv-kernels.tex`: L269–276) by
instantiating Theorem 3 (`thm_G_uniform`) on the genuine `L²(ℝ)` Gaussian deconvolution operator
`φ(x) = (2 / (π σ²))^{1/4} exp(-(x - ·)² / σ²)` (`gaussianAtom σ hσ : ℝ → Lp ℝ 2 volume`) using
Lemmas 7–8 (`isKernelDecayBound_gaussianKernel_of_le_one`, `gaussian_lemma8`), together with the
on-grid corollary and explicit joint non-vacuity witnesses for Theorems 3 and 4 on a signed
two-spike deconvolution problem in `L²(ℝ)`. All proofs use only standard Lean axioms.

## Main declarations

- `thm_Gaussian`: **Theorem 4** (`thm:Gaussian`), establishing off-grid stable support recovery
  for Gaussian deconvolution on `L²(ℝ)` for `τ ∈ (4/5, 1)` under the separation condition
  `Δ_min ≥ 20 σ √(log (1 / (1 - τ²)))` and grid bound `h ≤ c_h σ`, with uniform scaling constants
  `(c_t, c_lam_lo, c_lam_hi, C)` depending only on `(c_h, m_min, A_max)` such that
  `|t_i| ≤ c_t h (1 - τ²)` and `λ ∈ [c_lam_lo (1 - τ²) h / σ, c_lam_hi (1 - τ²) h / σ]`.
- `thm_Gaussian_on_grid`: on-grid (`t = 0`) literal Definition 1 `StableSupportRecovery` corollary
  for Gaussian deconvolution on `L²(ℝ)`.
- `thm_Gaussian_nonvacuous`: explicit two-spike signed witness in `L²(ℝ)` showing that all
  hypotheses of Theorems 3 and 4 hold jointly on a non-degenerate instance (`I.card = 2`,
  `I ⊂ Fin 3` properly, off-grid shifts, `σ = 1`, `τ = 9/10`).

## Source correspondence

- `arXiv:2311.09928`, Section 5.3 (`sections/trans-inv-kernels.tex`: Theorem `thm:Gaussian`,
  L261–327).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

section GaussianDeconvolutionMain

universe u

private lemma gaussian_deltaThreshold_lower {τ : ℝ} (hτ0 : 4 / 5 < τ) (hτ1 : τ < 1) :
    (1 - τ ^ 2) / 1000000 ≤ thmGDeltaThreshold τ (9 / 10 : ℝ) (38 / 10000 : ℝ) 6 := by
  rw [thmGDeltaThreshold_def]
  have hτ_pos : 0 < τ := by linarith
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have h1τ_ub : 1 - τ ^ 2 < 9 / 25 := by nlinarith
  have hinv_le : τ⁻¹ ≤ 5 / 4 := by
    rw [inv_le_comm₀ hτ_pos (by norm_num)]
    linarith
  have hinv1_sq : (1 + τ⁻¹) ^ 2 ≤ 81 / 16 := by
    have : 0 ≤ 1 + τ⁻¹ := by positivity
    nlinarith
  have hτ2_le : 1 + τ ^ 2 ≤ 2 := by nlinarith
  refine le_min (by linarith) (le_min ?_ ?_)
  · have hden_pos :
        0 < 16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * (6 : ℝ)) * (1 + 3 * (6 : ℝ)) := by
      positivity
    have hden_le :
        16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * (6 : ℝ)) * (1 + 3 * (6 : ℝ)) ≤ 40014 := by
      nlinarith [sq_nonneg (1 + τ⁻¹)]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) hden_pos]
    nlinarith
  · have hden_pos :
        0 < 6 * (1 + τ ^ 2) * (2 * (6 : ℝ) + 1) ^ 2 * (1 + τ⁻¹) ^ 2 := by positivity
    have hden_le :
        6 * (1 + τ ^ 2) * (2 * (6 : ℝ) + 1) ^ 2 * (1 + τ⁻¹) ^ 2 ≤ 41067 / 4 := by
      nlinarith [sq_nonneg (1 + τ⁻¹)]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) hden_pos]
    nlinarith

private lemma one_lt_log_inv_one_sub_sq {τ : ℝ} (hτ0 : 4 / 5 < τ) (hτ1 : τ < 1) :
    1 < Real.log (1 / (1 - τ ^ 2)) := by
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have h1τ_ub : 1 - τ ^ 2 < 9 / 25 := by nlinarith
  have hgt : Real.exp 1 < 1 / (1 - τ ^ 2) := by
    have he := Real.exp_one_lt_d9
    have h25 : (25 / 9 : ℝ) < 1 / (1 - τ ^ 2) := by
      rw [lt_div_iff₀ h1τ]; nlinarith
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (1 / (1 - τ ^ 2)) := Real.log_lt_log (Real.exp_pos 1) hgt

private lemma gaussian_decay_of_sep {σ τ Δmin : ℝ} (hσ : 0 < σ) (hτ0 : 4 / 5 < τ) (hτ1 : τ < 1)
    (hΔ : 20 * σ * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) ≤ Δmin) :
    IsKernelDecayBound (gaussianKernel σ) Δmin ((1 - τ ^ 2) / 1000000) ∧
      (3 / 10 : ℝ) * σ ≤ Δmin / 2 := by
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have hc_pos : 0 < (1 - τ ^ 2) / 1000000 := by positivity
  have hc_le_one : (1 - τ ^ 2) / 1000000 ≤ 1 := by nlinarith
  have hlog_gt : 1 < Real.log (1 / (1 - τ ^ 2)) := one_lt_log_inv_one_sub_sq hτ0 hτ1
  have hsqrt_gt : 1 < Real.sqrt (Real.log (1 / (1 - τ ^ 2))) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Real.log (1 / (1 - τ ^ 2))) := Real.sqrt_lt_sqrt zero_le_one hlog_gt
  have hr_le : (3 / 10 : ℝ) * σ ≤ Δmin / 2 := by nlinarith
  have hlog_const : Real.log (128000000 : ℝ) ≤ 21 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (5 / 2 : ℝ) ^ 21 ≤ Real.exp 21 := by
      rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he 21
    have hnum : (128000000 : ℝ) ≤ (5 / 2 : ℝ) ^ 21 := by norm_num
    exact hnum.trans hpow
  have hlog_eq : Real.log (128 / ((1 - τ ^ 2) / 1000000)) =
      Real.log (128000000 : ℝ) + Real.log (1 / (1 - τ ^ 2)) := by
    have hrew : (128 : ℝ) / ((1 - τ ^ 2) / 1000000) = 128000000 * (1 / (1 - τ ^ 2)) := by
      field_simp [h1τ.ne']; norm_num
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
  have hlog_le : Real.log (128 / ((1 - τ ^ 2) / 1000000)) ≤
      25 * Real.log (1 / (1 - τ ^ 2)) := by
    rw [hlog_eq]; linarith
  have hsqrt_le : Real.sqrt (Real.log (128 / ((1 - τ ^ 2) / 1000000))) ≤
      5 * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) := by
    calc Real.sqrt (Real.log (128 / ((1 - τ ^ 2) / 1000000)))
        ≤ Real.sqrt (25 * Real.log (1 / (1 - τ ^ 2))) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt 25 * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) :=
          Real.sqrt_mul (by norm_num) _
      _ = 5 * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) := by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΔ' : 4 * σ * Real.sqrt (Real.log (128 / ((1 - τ ^ 2) / 1000000))) ≤ Δmin := by
    nlinarith
  exact ⟨isKernelDecayBound_gaussianKernel_of_le_one hσ hc_pos hc_le_one hΔ', hr_le⟩

/-- **Theorem 4** (`thm:Gaussian`, `sections/trans-inv-kernels.tex`: L269–276): for the `L²(ℝ)`
Gaussian deconvolution operator `φ(x) = (2 / (π σ²))^{1/4} exp(-(x - ·)² / σ²)` with width
`σ > 0` and parameter `τ ∈ (4/5, 1)`, there exist uniform scaling constants `c_t > 0`,
`0 < c_lam_lo < c_lam_hi`, and `C ≥ 0` depending only on `(c_h, m_min, A_max)` such that
whenever the active grid points `{x_i}_{i ∈ I}` satisfy `Δ_min ≥ 20 σ √(log (1 / (1 - τ²)))`,
off-support grid spacing `0 < h ≤ c_h σ`, and amplitude bounds `m_min ≤ |a_i|` (`i ∈ I`) and
`∑_{i ∈ I} |a_i| ≤ A_max`, SR-Lasso achieves `StableSupportRecoveryAt` for
`y = ∑_{i ∈ I} a_i φ(x_i + t_i)` with target shift parameters `b_i = a_i t_i / (σ τ)` for every
shift `|t_i| ≤ c_t h (1 - τ²)` and `λ ∈ [c_lam_lo (1 - τ²) h / σ, c_lam_hi (1 - τ²) h / σ]`. -/
theorem thm_Gaussian {c_h m_min A_max : ℝ} (hc_h : 0 < c_h) (hm_min : 0 < m_min)
    (hA_max : 0 ≤ A_max) :
    ∃ c_t > 0, ∃ c_lam_lo > 0, ∃ c_lam_hi > 0, ∃ C ≥ 0,
      c_lam_lo < c_lam_hi ∧
      ∀ {ι : Type u} [Fintype ι] {σ τ Δmin h : ℝ} (hσ : 0 < σ),
        4 / 5 < τ → τ < 1 → 0 < h → h ≤ c_h * σ →
        20 * σ * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) ≤ Δmin →
        ∀ {I : Finset ι} {xGrid a : ι → ℝ},
          (∀ i ∈ I, m_min ≤ |a i|) → (∑ i ∈ I, |a i| ≤ A_max) → (∀ i ∉ I, a i = 0) →
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|) →
          (∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|) →
          ∀ t : ι → ℝ, (∀ i ∈ I, |t i| ≤ c_t * h * (1 - τ ^ 2)) →
            ∀ lam : ℝ,
              c_lam_lo * (1 - τ ^ 2) * h / σ ≤ lam →
              lam ≤ c_lam_hi * (1 - τ ^ 2) * h / σ →
              StableSupportRecoveryAt (gaussianAtom σ hσ) xGrid τ
                (∑ i ∈ I, a i • gaussianAtom σ hσ (xGrid i + t i)) I a
                (fun i ↦ a i * t i / (σ * τ)) lam C := by
  obtain ⟨c_t, hc_t, c_lam_lo, hc_lo, c_lam_hi, hc_hi, C, hC, hlo_lt_hi, hrec⟩ :=
    thm_G_uniform.{0, u} (τ_lo := 4 / 5) (δ := 9 / 10) (μ := 38 / 10000)
      (m₂ := Real.sqrt 3) (m₃ := Real.sqrt 15) (γ_max := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Real.sqrt_nonneg 3) (by norm_num) hc_h hm_min hA_max
  refine ⟨c_t, hc_t, c_lam_lo, hc_lo, c_lam_hi, hc_hi, C, hC, hlo_lt_hi, ?_⟩
  intro ι _ σ τ Δmin h hσ hτ0 hτ1 hh_pos hh_le hΔ I xGrid a
    ha_min ha_sum ha_zero hsep hgrid t ht lam hlam_lo hlam_hi
  have hτ_pos : 0 < τ := by linarith
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have hκ2neg : iteratedDeriv 2 (gaussianKernel σ) 0 < 0 := by
    rw [iteratedDeriv_two_gaussianKernel_zero hσ]
    exact neg_lt_zero.mpr (div_pos one_pos (sq_pos_of_pos hσ))
  have hτ_lo :
      iteratedDeriv 2 (gaussianKernel σ) 0 ^ 2 / iteratedDeriv 4 (gaussianKernel σ) 0 ≤ τ ^ 2 := by
    rw [gaussianKernel_curvature_ratio hσ]; nlinarith
  obtain ⟨hdec, hr_le⟩ := gaussian_decay_of_sep hσ hτ0 hτ1 hΔ
  have hδmin_le := gaussian_deltaThreshold_lower hτ0 hτ1
  have hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 (gaussianAtom σ hσ) x‖ ≤
      Real.sqrt 3 * |iteratedDeriv 2 (gaussianKernel σ) 0| := fun x ↦ by
    rw [abs_iteratedDeriv_two_gaussianKernel_zero hσ, mul_one_div]
    exact norm_iteratedDeriv_two_gaussianAtom_le hσ x
  have hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 (gaussianAtom σ hσ) x‖ ≤
      Real.sqrt 15 * |iteratedDeriv 2 (gaussianKernel σ) 0| *
        Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| := fun x ↦ by
    rw [sqrt_abs_iteratedDeriv_two_gaussianKernel_zero hσ,
      abs_iteratedDeriv_two_gaussianKernel_zero hσ, norm_iteratedDeriv_three_gaussianAtom hσ x,
      mul_assoc, one_div_mul_one_div, show σ ^ 2 * σ = σ ^ 3 by ring, mul_one_div]
  have hh_le' : h * Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| ≤ c_h := by
    rw [sqrt_abs_iteratedDeriv_two_gaussianKernel_zero hσ, mul_one_div]
    exact (div_le_iff₀ hσ).mpr hh_le
  have hK_near : ∀ γ : ℝ, |γ| ≤ (1 / 4 : ℝ) * (1 - τ ^ 2) →
      ∀ x ∈ Set.Icc (-((3 / 10 : ℝ) * σ)) ((3 / 10 : ℝ) * σ),
        iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x -
            2 * γ * iteratedDeriv 2 (kernelK1 (gaussianKernel σ) τ) x ≤
          (1 - (9 / 10 : ℝ)) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 ∧
        iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x ≤
          (1 - (9 / 10 : ℝ)) * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 := by
    intro γ hγ x hx
    have hγ_min : |-γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by
      rw [abs_neg]
      have h1τ_ub : 1 - τ ^ 2 < 9 / 25 := by nlinarith
      exact le_min (by linarith) (by linarith)
    have hx' : |x| ≤ (3 / 10 : ℝ) * σ := abs_le.mpr hx
    have h01 := gaussian_kernelK0_K1_secondDeriv_le hσ hτ0.le hτ1.le hγ_min hx'
    have h2 := (gaussian_kernelK2_secondDeriv_lt hσ hτ0.le hτ1.le hx').1.le
    have h10 : (1 - (9 / 10 : ℝ)) = 1 / 10 := by norm_num
    rw [h10]
    exact ⟨by linarith, h2⟩
  have hK_far : ∀ γ : ℝ, |γ| ≤ (1 / 4 : ℝ) * (1 - τ ^ 2) →
      ∀ x : ℝ, (3 / 10 : ℝ) * σ ≤ |x| →
        |kernelK0 (gaussianKernel σ) τ x - 2 * γ * kernelK1 (gaussianKernel σ) τ x| ≤
          1 - (38 / 10000 : ℝ) ∧
        |kernelK2 (gaussianKernel σ) τ x| ≤ 1 - (38 / 10000 : ℝ) := by
    intro γ hγ x hx
    have hγ_min : |-γ| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by
      rw [abs_neg]
      have h1τ_ub : 1 - τ ^ 2 < 9 / 25 := by nlinarith
      exact le_min (by linarith) (by linarith)
    have h01 := (gaussian_kernelK0_K1_abs_lt hσ hτ0.le hτ1.le hγ_min hx).le
    have h2 := (gaussian_kernelK2_abs_le hσ hτ0.le hτ1.le hx).trans
      (by norm_num : (8854 / 10000 : ℝ) ≤ 9962 / 10000)
    have hsub : (1 - (38 / 10000 : ℝ)) = 9962 / 10000 := by norm_num
    rw [hsub]
    refine ⟨?_, h2⟩
    rw [show kernelK0 (gaussianKernel σ) τ x - 2 * γ * kernelK1 (gaussianKernel σ) τ x =
      kernelK0 (gaussianKernel σ) τ x + 2 * (-γ) * kernelK1 (gaussianKernel σ) τ x by ring]
    exact h01
  have hsqrt := sqrt_abs_iteratedDeriv_two_gaussianKernel_zero hσ
  have hlam_lo' : c_lam_lo * (1 - τ ^ 2) * h *
      Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| ≤ lam := by
    rw [hsqrt, mul_one_div]; exact hlam_lo
  have hlam_hi' : lam ≤ c_lam_hi * (1 - τ ^ 2) * h *
      Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| := by
    rw [hsqrt, mul_one_div]; exact hlam_hi
  have hb_eq : (fun i ↦ Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| * a i * t i / τ) =
      fun i ↦ a i * t i / (σ * τ) := by
    ext i; rw [hsqrt]; field_simp [hσ.ne', hτ_pos.ne']
  rw [← hb_eq]
  exact hrec (isTranslationInvariantKernel_gaussianAtom hσ) (contDiff_three_gaussianAtom hσ)
    (contDiff_four_gaussianKernel σ) (gaussianKernel_neg σ) (gaussianKernel_zero σ) hκ2neg
    hτ0.le hτ_lo hτ1 (show (0 : ℝ) ≤ 6 by norm_num)
    (fun m hm y ↦ normKernel_gaussianKernel_bound hσ hm y) hM₂ hM₃
    (show 0 < (3 / 10 : ℝ) * σ by positivity) hr_le hh_pos hh_le' hdec hδmin_le
    ha_min ha_sum ha_zero hsep hgrid hK_near hK_far t ht lam hlam_lo' hlam_hi'

/-- On-grid (`t = 0`) corollary of **Theorem 4** (`thm:Gaussian`): literal Definition 1
`StableSupportRecovery` holds for Gaussian deconvolution on `L²(ℝ)` when `τ ∈ (4/5, 1)` and
`Δ_min ≥ 20 σ √(log (1 / (1 - τ²)))`. -/
theorem thm_Gaussian_on_grid {ι : Type u} [Fintype ι] {σ τ Δmin h : ℝ} (hσ : 0 < σ)
    (hτ0 : 4 / 5 < τ) (hτ1 : τ < 1) (hh_pos : 0 < h)
    (hΔ : 20 * σ * Real.sqrt (Real.log (1 / (1 - τ ^ 2))) ≤ Δmin)
    {I : Finset ι} {xGrid a : ι → ℝ}
    (ha_ne : ∀ i ∈ I, a i ≠ 0) (ha_zero : ∀ i ∉ I, a i = 0)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|) :
    StableSupportRecovery (gaussianAtom σ hσ) xGrid τ
      (∑ i ∈ I, a i • gaussianAtom σ hσ (xGrid i)) I a 0 := by
  have hτ_pos : 0 < τ := by linarith
  have hκ2neg : iteratedDeriv 2 (gaussianKernel σ) 0 < 0 := by
    rw [iteratedDeriv_two_gaussianKernel_zero hσ]
    exact neg_lt_zero.mpr (div_pos one_pos (sq_pos_of_pos hσ))
  have hτ_lo :
      iteratedDeriv 2 (gaussianKernel σ) 0 ^ 2 / iteratedDeriv 4 (gaussianKernel σ) 0 ≤ τ ^ 2 := by
    rw [gaussianKernel_curvature_ratio hσ]; nlinarith
  obtain ⟨hdec, hr_le⟩ := gaussian_decay_of_sep hσ hτ0 hτ1 hΔ
  have hδmin_le := gaussian_deltaThreshold_lower hτ0 hτ1
  have h0_bound : |(0 : ℝ)| ≤ min (1 / 10 : ℝ) ((1 - τ ^ 2) / 2) := by
    rw [abs_zero]; exact le_min (by norm_num) (by nlinarith)
  have hK_near : ∀ x ∈ Set.Icc (-((3 / 10 : ℝ) * σ)) ((3 / 10 : ℝ) * σ),
      iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) x ≤
        (1 - (9 / 10 : ℝ)) * iteratedDeriv 2 (kernelK0 (gaussianKernel σ) τ) 0 ∧
      iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) x ≤
        (1 - (9 / 10 : ℝ)) * iteratedDeriv 2 (kernelK2 (gaussianKernel σ) τ) 0 := by
    intro x hx
    have hx' : |x| ≤ (3 / 10 : ℝ) * σ := abs_le.mpr hx
    have h0 := gaussian_kernelK0_K1_secondDeriv_le hσ hτ0.le hτ1.le h0_bound hx'
    have h2 := (gaussian_kernelK2_secondDeriv_lt hσ hτ0.le hτ1.le hx').1.le
    have h10 : (1 - (9 / 10 : ℝ)) = 1 / 10 := by norm_num
    rw [h10]
    exact ⟨by simpa using h0, h2⟩
  have hK_far : ∀ x : ℝ, (3 / 10 : ℝ) * σ ≤ |x| →
      |kernelK0 (gaussianKernel σ) τ x| ≤ 1 - (38 / 10000 : ℝ) ∧
      |kernelK2 (gaussianKernel σ) τ x| ≤ 1 - (38 / 10000 : ℝ) := by
    intro x hx
    have h0 := (gaussian_kernelK0_K1_abs_lt hσ hτ0.le hτ1.le h0_bound hx).le
    have h2 := (gaussian_kernelK2_abs_le hσ hτ0.le hτ1.le hx).trans
      (by norm_num : (8854 / 10000 : ℝ) ≤ 9962 / 10000)
    have hsub : (1 - (38 / 10000 : ℝ)) = 9962 / 10000 := by norm_num
    rw [hsub]
    exact ⟨by simpa using h0, h2⟩
  exact thm_G_on_grid (isTranslationInvariantKernel_gaussianAtom hσ)
    (contDiff_three_gaussianAtom hσ) (contDiff_four_gaussianKernel σ) (gaussianKernel_neg σ)
    (gaussianKernel_zero σ) hκ2neg hτ_pos hτ_lo hτ1 (by norm_num : (0 : ℝ) ≤ 6)
    (fun m hm y ↦ normKernel_gaussianKernel_bound hσ hm y)
    (norm_iteratedDeriv_two_gaussianAtom_le hσ)
    (fun x ↦ (norm_iteratedDeriv_three_gaussianAtom hσ x).le)
    (by positivity : 0 < (3 / 10 : ℝ) * σ) hr_le
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 38 / 10000) (by norm_num : (38 / 10000 : ℝ) < 1)
    hh_pos hdec hδmin_le ha_ne ha_zero hsep hgrid hK_near hK_far

end GaussianDeconvolutionMain

section NonVacuityWitness

/-- Joint non-vacuity witness for **Theorems 3 and 4** (`thm_G` and `thm:Gaussian`): on the
genuine infinite-dimensional Hilbert space `L²(ℝ)` (`MeasureTheory.Lp ℝ 2 MeasureTheory.volume`)
with `σ = 1`, `τ = 9/10`, a 3-point grid `xGrid = ![0, 100, 50]` (`h = 1`, `Δ_min = 100`), and
two signed spikes on `I = {0, 1}` with amplitudes `a = ![1, -1, 0]` (`I.card = 2`, `2 ∉ I`), all
hypotheses of Theorems 3 and 4 hold jointly and yield off-grid `StableSupportRecoveryAt`. -/
theorem thm_Gaussian_nonvacuous :
    let hσ : (0 : ℝ) < 1 := zero_lt_one
    let I : Finset (Fin 3) := {0, 1}
    let xGrid : Fin 3 → ℝ := ![0, 100, 50]
    let a : Fin 3 → ℝ := ![1, -1, 0]
    I.card = 2 ∧ (2 : Fin 3) ∉ I ∧
      ∃ c_t > 0, ∃ c_lam_lo > 0, ∃ c_lam_hi > 0, ∃ C ≥ 0,
        c_lam_lo < c_lam_hi ∧
        ∀ t : Fin 3 → ℝ, (∀ i ∈ I, |t i| ≤ c_t * 1 * (1 - (9 / 10 : ℝ) ^ 2)) →
          ∀ lam : ℝ,
            c_lam_lo * (1 - (9 / 10 : ℝ) ^ 2) * 1 / 1 ≤ lam →
            lam ≤ c_lam_hi * (1 - (9 / 10 : ℝ) ^ 2) * 1 / 1 →
            StableSupportRecoveryAt (gaussianAtom 1 hσ) xGrid (9 / 10 : ℝ)
              (∑ i ∈ I, a i • gaussianAtom 1 hσ (xGrid i + t i)) I a
              (fun i ↦ a i * t i / (1 * (9 / 10 : ℝ))) lam C := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  have hΔ : 20 * (1 : ℝ) * Real.sqrt (Real.log (1 / (1 - (9 / 10 : ℝ) ^ 2))) ≤ 100 := by
    have hlog_le : Real.log (1 / (1 - (9 / 10 : ℝ) ^ 2)) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hsqrt_le : Real.sqrt (Real.log (1 / (1 - (9 / 10 : ℝ) ^ 2))) ≤ 5 := by
      calc Real.sqrt (Real.log (1 / (1 - (9 / 10 : ℝ) ^ 2)))
          ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by linarith)
        _ = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  have ha_min : ∀ i ∈ ({0, 1} : Finset (Fin 3)), (1 : ℝ) ≤ |(![1, -1, 0] : Fin 3 → ℝ) i| := by
    intro i hi; fin_cases i <;> simp at hi ⊢
  have ha_sum : ∑ i ∈ ({0, 1} : Finset (Fin 3)), |(![1, -1, 0] : Fin 3 → ℝ) i| ≤ 2 := by
    rw [Finset.sum_pair (by decide)]
    have h0 : (![1, -1, 0] : Fin 3 → ℝ) 0 = 1 := by simp
    have h1 : (![1, -1, 0] : Fin 3 → ℝ) 1 = -1 := by simp
    rw [h0, h1]
    norm_num
  have ha_zero : ∀ i ∉ ({0, 1} : Finset (Fin 3)), (![1, -1, 0] : Fin 3 → ℝ) i = 0 := by
    intro i hi; fin_cases i <;> simp at hi ⊢
  have hsep : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j ∈ ({0, 1} : Finset (Fin 3)),
      i ≠ j → (100 : ℝ) ≤ |(![0, 100, 50] : Fin 3 → ℝ) i - (![0, 100, 50] : Fin 3 → ℝ) j| := by
    intro i hi j hj hij
    fin_cases i <;> fin_cases j <;> simp at hi hj hij ⊢
  have hgrid : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j ∉ ({0, 1} : Finset (Fin 3)),
      (1 : ℝ) ≤ |(![0, 100, 50] : Fin 3 → ℝ) j - (![0, 100, 50] : Fin 3 → ℝ) i| := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢; norm_num
  obtain ⟨c_t, hc_t, c_lam_lo, hc_lo, c_lam_hi, hc_hi, C, hC, hlo_lt_hi, hrec⟩ :=
    thm_Gaussian.{0} (c_h := 1) (m_min := 1) (A_max := 2) zero_lt_one zero_lt_one
      (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨c_t, hc_t, c_lam_lo, hc_lo, c_lam_hi, hc_hi, C, hC, hlo_lt_hi, ?_⟩
  exact hrec (ι := Fin 3) (σ := 1) (τ := 9 / 10) (Δmin := 100) (h := 1) zero_lt_one
    (show (4 / 5 : ℝ) < 9 / 10 by norm_num) (show (9 / 10 : ℝ) < 1 by norm_num) zero_lt_one
    (show (1 : ℝ) ≤ 1 * 1 by norm_num) hΔ
    (I := {0, 1}) (xGrid := ![0, 100, 50]) (a := ![1, -1, 0])
    ha_min ha_sum ha_zero hsep hgrid

end NonVacuityWitness

end

end Papers.arxiv_2311_09928
