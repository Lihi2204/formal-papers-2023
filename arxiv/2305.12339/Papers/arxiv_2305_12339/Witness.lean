module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12339.BilinearEstimate

/-!
# Explicit Disjoint-Fourier-Support Non-Vacuity Witness

This module constructs an explicit non-degenerate pair of $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
initial wavepackets $f_1, f_2 : \mathbb{R} \to \mathbb{C}$ whose Fourier transforms
$\widehat{f_1}(\xi) = \max(0, 1 - |\xi + 2|)$ and
$\widehat{f_2}(\xi) = \max(0, 1 - |\xi - 2|)$ are supported on the disjoint intervals $(-3, -1)$
and $(1, 3)$, verifying that all hypotheses of `chen_huang_xu_bilinear_estimate` and
`ozawa_rogers_bilinear_estimate` hold simultaneously with
strictly positive right-hand sides.

## Main declarations

* `Papers.arxiv_2305_12339.witnessHatNeg`, `Papers.arxiv_2305_12339.witnessHatPos`:
  triangular Fourier profiles supported on $(-3, -1)$ and $(1, 3)$.
* `Papers.arxiv_2305_12339.witnessWaveNeg`, `Papers.arxiv_2305_12339.witnessWavePos`:
  corresponding $L^1 \cap L^2$ spatial wavepackets.
* `Papers.arxiv_2305_12339.fourierHat_witnessWaveNeg`,
  `Papers.arxiv_2305_12339.fourierHat_witnessWavePos`: exact Fourier transform identities via
  the 1D Bochner–Plancherel theorem.
* `Papers.arxiv_2305_12339.exists_disjoint_fourier_witness`: joint satisfaction of all
  hypotheses of both bilinear estimates with strictly positive right-hand side.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_12339

section NonVacuityWitness

/-- Triangular Fourier profile supported on $(-3, -1)$, centered at $\xi = -2$. -/
def witnessHatNeg (ξ : ℝ) : ℂ :=
  ((max 0 (1 - |ξ + 2|) : ℝ) : ℂ)

/-- Triangular Fourier profile supported on $(1, 3)$, centered at $\xi = 2$. -/
def witnessHatPos (ξ : ℝ) : ℂ :=
  ((max 0 (1 - |ξ - 2|) : ℝ) : ℂ)

/-- Explicit spatial wavepacket whose Fourier transform is `witnessHatNeg`:
$$f_1(x) = \frac{1}{2\pi} \int_{\mathbb{R}} \max(0, 1 - |\xi + 2|) e^{ix\xi}\,d\xi.$$ -/
def witnessWaveNeg (x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, witnessHatNeg ξ * Complex.exp (Complex.I * x * ξ)

/-- Explicit spatial wavepacket whose Fourier transform is `witnessHatPos`:
$$f_2(x) = \frac{1}{2\pi} \int_{\mathbb{R}} \max(0, 1 - |\xi - 2|) e^{ix\xi}\,d\xi.$$ -/
def witnessWavePos (x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, witnessHatPos ξ * Complex.exp (Complex.I * x * ξ)

private theorem integrable_witnessHatNeg : Integrable witnessHatNeg := by
  have hcont : Continuous witnessHatNeg := by
    unfold witnessHatNeg
    fun_prop
  have hsupp : Function.support witnessHatNeg ⊆ Set.Icc (-3) (-1) := by
    intro ξ hξ
    rw [Function.mem_support, witnessHatNeg, ne_eq, Complex.ofReal_eq_zero,
      max_eq_left_iff, not_le] at hξ
    have habs : |ξ + 2| < 1 := by linarith
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hcont.integrableOn_Icc

private theorem integrable_witnessHatPos : Integrable witnessHatPos := by
  have hcont : Continuous witnessHatPos := by
    unfold witnessHatPos
    fun_prop
  have hsupp : Function.support witnessHatPos ⊆ Set.Icc 1 3 := by
    intro ξ hξ
    rw [Function.mem_support, witnessHatPos, ne_eq, Complex.ofReal_eq_zero,
      max_eq_left_iff, not_le] at hξ
    have habs : |ξ - 2| < 1 := by linarith
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hcont.integrableOn_Icc

private theorem witnessWaveNeg_norm_le_one (x : ℝ) : ‖witnessWaveNeg x‖ ≤ 1 := by
  unfold witnessWaveNeg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound : ‖∫ ξ : ℝ, witnessHatNeg ξ * Complex.exp (Complex.I * x * ξ)‖ ≤
      ∫ ξ : ℝ, ‖witnessHatNeg ξ‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul]
    have hre : (Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hint_le : ∫ ξ : ℝ, ‖witnessHatNeg ξ‖ ≤ 2 := by
    have hsupp_eq : (fun ξ : ℝ ↦ ‖witnessHatNeg ξ‖) =
        (Set.Icc (-3 : ℝ) (-1)).indicator (fun ξ : ℝ ↦ ‖witnessHatNeg ξ‖) := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-3 : ℝ) (-1)
      · simp [hξ]
      · rw [Set.indicator_of_notMem hξ]
        simp only [Set.mem_Icc, not_and_or, not_le] at hξ
        have h0 : max 0 (1 - |ξ + 2|) = 0 := by
          rw [max_eq_left_iff]
          rcases hξ with hlt | hgt
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        simp [witnessHatNeg, h0]
    rw [hsupp_eq, integral_indicator measurableSet_Icc]
    calc
      ∫ ξ in Set.Icc (-3 : ℝ) (-1), ‖witnessHatNeg ξ‖ ≤
          ∫ _ in Set.Icc (-3 : ℝ) (-1), (1 : ℝ) := by
        refine setIntegral_mono_on integrable_witnessHatNeg.norm.integrableOn
          (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc fun ξ _ ↦ ?_
        simp only [witnessHatNeg, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
          max_le_iff, zero_le_one, true_and]
        linarith [abs_nonneg (ξ + 2)]
      _ = 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.two_le_pi]
  nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private theorem witnessWavePos_norm_le_one (x : ℝ) : ‖witnessWavePos x‖ ≤ 1 := by
  unfold witnessWavePos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound : ‖∫ ξ : ℝ, witnessHatPos ξ * Complex.exp (Complex.I * x * ξ)‖ ≤
      ∫ ξ : ℝ, ‖witnessHatPos ξ‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul]
    have hre : (Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hint_le : ∫ ξ : ℝ, ‖witnessHatPos ξ‖ ≤ 2 := by
    have hsupp_eq : (fun ξ : ℝ ↦ ‖witnessHatPos ξ‖) =
        (Set.Icc (1 : ℝ) 3).indicator (fun ξ : ℝ ↦ ‖witnessHatPos ξ‖) := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (1 : ℝ) 3
      · simp [hξ]
      · rw [Set.indicator_of_notMem hξ]
        simp only [Set.mem_Icc, not_and_or, not_le] at hξ
        have h0 : max 0 (1 - |ξ - 2|) = 0 := by
          rw [max_eq_left_iff]
          rcases hξ with hlt | hgt
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        simp [witnessHatPos, h0]
    rw [hsupp_eq, integral_indicator measurableSet_Icc]
    calc
      ∫ ξ in Set.Icc (1 : ℝ) 3, ‖witnessHatPos ξ‖ ≤
          ∫ _ in Set.Icc (1 : ℝ) 3, (1 : ℝ) := by
        refine setIntegral_mono_on integrable_witnessHatPos.norm.integrableOn
          (integrableOn_const (hs := by simp [Real.volume_Icc])) measurableSet_Icc fun ξ _ ↦ ?_
        simp only [witnessHatPos, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
          max_le_iff, zero_le_one, true_and]
        linarith [abs_nonneg (ξ - 2)]
      _ = 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.two_le_pi]
  nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private theorem tent_fourier_decay {x : ℝ} (hx : x ≠ 0) :
    ‖∫ u : ℝ, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)‖ ≤ 4 / x ^ 2 := by
  have hsupp : (fun u : ℝ ↦ ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) =
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun u : ℝ ↦ ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) := by
    ext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [hu]
    · rw [Set.indicator_of_notMem hu]
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      have h0 : max 0 (1 - |u|) = 0 := by
        rw [max_eq_left_iff]
        rcases hu with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      simp [h0]
  rw [hsupp, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hsplit : ∫ u in (-1 : ℝ)..1,
      ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) =
      (∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) +
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) := by
    have h1 : ∫ u in (-1 : ℝ)..0, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) =
        ∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hmax : max 0 (1 - |u|) = 1 + u := by
        rw [abs_of_nonpos hu.2, max_eq_right (by linarith [hu.1, hu.2])]
        ring
      rw [hmax]
    have h2 : ∫ u in (0 : ℝ)..1, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) =
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hmax : max 0 (1 - |u|) = 1 - u := by
        rw [abs_of_nonneg hu.1, max_eq_right (by linarith [hu.1, hu.2])]
      rw [hmax]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), h1, h2]
  have hrefl : ∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) =
      ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-Complex.I * x * u) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) (a := 0) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 : ((1 + -u : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : Complex.exp (Complex.I * (x : ℂ) * ((-u : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [h1, h2]
  have hsum_cos :
      (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-Complex.I * x * u)) +
        (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) =
      ((2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (x * u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hpt : (fun u : ℝ ↦
        ((1 - u : ℝ) : ℂ) * Complex.exp (-Complex.I * x * u) +
          ((1 - u : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)) =
        fun u : ℝ ↦ ((2 * ((1 - u) * Real.cos (x * u)) : ℝ) : ℂ) := by
      ext u
      have heul1 : Complex.exp (Complex.I * x * u) =
          Complex.cos (x * u) + Complex.I * Complex.sin (x * u) := by
        rw [show Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        push_cast
        ring
      have heul2 : Complex.exp (-Complex.I * x * u) =
          Complex.cos (x * u) - Complex.I * Complex.sin (x * u) := by
        rw [show -Complex.I * (x : ℂ) * (u : ℂ) = ((- (x * u) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [heul1, heul2]
      push_cast
      ring
    rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun u ↦ (1 - u) * Real.sin (x * u) / x - Real.cos (x * u) / x ^ 2
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - u) * Real.cos (x * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hxu : HasDerivAt (fun t : ℝ ↦ x * t) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (x * t)) (Real.cos (x * u) * x) u :=
      (Real.hasDerivAt_sin (x * u)).comp u hxu
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (x * t)) (-Real.sin (x * u) * x) u :=
      (Real.hasDerivAt_cos (x * u)).comp u hxu
    have hterm1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.sin (x * t) / x)
        (((-1) * Real.sin (x * u) + (1 - u) * (Real.cos (x * u) * x)) / x) u :=
      (h1.mul hsin).div_const x
    have hterm2 : HasDerivAt (fun t : ℝ ↦ Real.cos (x * t) / x ^ 2)
        ((-Real.sin (x * u) * x) / x ^ 2) u :=
      hcos.div_const (x ^ 2)
    refine (hterm1.sub hterm2).congr_deriv ?_
    field_simp [hx]
    ring
  have hftc : ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (x * u) = (1 - Real.cos x) / x ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp only [F]
    simp only [sub_self, zero_mul, zero_div, mul_one, zero_sub, mul_zero,
      Real.cos_zero, Real.sin_zero]
    field_simp [hx]
    ring
  rw [hsplit, hrefl, hsum_cos, hftc, Complex.norm_real,
    Real.norm_of_nonneg (by
      have := Real.cos_le_one x
      positivity), mul_div_assoc']
  have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg x)

private theorem witnessWaveNeg_norm_le_div_sq {x : ℝ} (hx : x ≠ 0) :
    ‖witnessWaveNeg x‖ ≤ 4 / x ^ 2 := by
  unfold witnessWaveNeg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hshift : ∫ ξ : ℝ, witnessHatNeg ξ * Complex.exp (Complex.I * x * ξ) =
      Complex.exp (-Complex.I * x * 2) *
        ∫ u : ℝ, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) := by
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ witnessHatNeg u * Complex.exp (Complex.I * x * u)) (-2 : ℝ)
    rw [← hcomp, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [witnessHatNeg]
    have hadd : u + (-2 : ℝ) + 2 = u := by ring
    rw [hadd]
    have hexp : Complex.exp (Complex.I * x * ((u + (-2 : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * x * 2) * Complex.exp (Complex.I * x * u) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [hshift, norm_mul]
  have hre : (-Complex.I * (x : ℂ) * 2).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have hpi_ge : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi_ge
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ u : ℝ, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)‖
      ≤ 1 * (4 / x ^ 2) :=
        mul_le_mul hinv_le (tent_fourier_decay hx) (norm_nonneg _) zero_le_one
    _ = 4 / x ^ 2 := one_mul _

private theorem witnessWavePos_norm_le_div_sq {x : ℝ} (hx : x ≠ 0) :
    ‖witnessWavePos x‖ ≤ 4 / x ^ 2 := by
  unfold witnessWavePos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hshift : ∫ ξ : ℝ, witnessHatPos ξ * Complex.exp (Complex.I * x * ξ) =
      Complex.exp (Complex.I * x * 2) *
        ∫ u : ℝ, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u) := by
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ witnessHatPos u * Complex.exp (Complex.I * x * u)) (2 : ℝ)
    rw [← hcomp, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [witnessHatPos]
    have hsub : u + (2 : ℝ) - 2 = u := by ring
    rw [hsub]
    have hexp : Complex.exp (Complex.I * x * ((u + (2 : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * x * 2) * Complex.exp (Complex.I * x * u) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [hshift, norm_mul]
  have hre : (Complex.I * (x : ℂ) * 2).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have hpi_ge : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi_ge
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ u : ℝ, ((max 0 (1 - |u|) : ℝ) : ℂ) * Complex.exp (Complex.I * x * u)‖
      ≤ 1 * (4 / x ^ 2) :=
        mul_le_mul hinv_le (tent_fourier_decay hx) (norm_nonneg _) zero_le_one
    _ = 4 / x ^ 2 := one_mul _

private def tentDecayBound (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 else 4 / x ^ 2

private theorem integrable_tentDecayBound : Integrable tentDecayBound := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ Set.Ioi 1 ∪ Set.Iio (-1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, true_iff]
    by_cases h1 : x ≤ 1
    · by_cases h2 : -1 ≤ x
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (by linarith)
    · exact Or.inl (Or.inr (by linarith))
  rw [huniv]
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc])).congr_fun
    (fun x hx ↦ ?_) measurableSet_Icc).union ?_ |>.union ?_
  · simp [tentDecayBound, abs_le.mpr hx]
  · have hpow : IntegrableOn (fun x : ℝ ↦ 4 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 4
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hnot : ¬ |x| ≤ 1 := not_le.mpr (lt_of_lt_of_le hx (le_abs_self x))
    simp [tentDecayBound, hnot, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
  · have hpow : IntegrableOn (fun x : ℝ ↦ 4 * (-x) ^ (-2 : ℝ)) (Set.Iio (-1)) := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 1)
        (f := fun x : ℝ ↦ 4 * x ^ (-2 : ℝ))
      have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
        ext x
        simp [lt_neg]
      rw [hpre] at hcomp
      exact hcomp.mpr ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 4)
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    have hx_neg : x < 0 := lt_trans hx (by norm_num)
    have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have hnot : ¬ |x| ≤ 1 := by
      rw [abs_of_neg hx_neg]
      linarith [Set.mem_Iio.mp hx]
    simp [tentDecayBound, hnot, Real.rpow_neg hneg_pos.le, div_eq_mul_inv]

private theorem continuous_witnessWaveNeg : Continuous witnessWaveNeg := by
  unfold witnessWaveNeg
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ : ℝ ↦ ‖witnessHatNeg ξ‖) ?_ ?_
    integrable_witnessHatNeg.norm ?_
  · intro x
    exact (integrable_witnessHatNeg.aestronglyMeasurable.mul (by fun_prop))
  · intro x
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul]
    have hre : (Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  · refine .of_forall fun ξ ↦ ?_
    fun_prop

private theorem continuous_witnessWavePos : Continuous witnessWavePos := by
  unfold witnessWavePos
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ : ℝ ↦ ‖witnessHatPos ξ‖) ?_ ?_
    integrable_witnessHatPos.norm ?_
  · intro x
    exact (integrable_witnessHatPos.aestronglyMeasurable.mul (by fun_prop))
  · intro x
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul]
    have hre : (Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  · refine .of_forall fun ξ ↦ ?_
    fun_prop

private theorem integrable_witnessWaveNeg : Integrable witnessWaveNeg := by
  refine integrable_tentDecayBound.mono' continuous_witnessWaveNeg.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  dsimp only [tentDecayBound]
  split_ifs with hle
  · exact witnessWaveNeg_norm_le_one x
  · have hx : x ≠ 0 := by
      intro h0
      subst h0
      simp at hle
    exact witnessWaveNeg_norm_le_div_sq hx

private theorem integrable_witnessWavePos : Integrable witnessWavePos := by
  refine integrable_tentDecayBound.mono' continuous_witnessWavePos.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  dsimp only [tentDecayBound]
  split_ifs with hle
  · exact witnessWavePos_norm_le_one x
  · have hx : x ≠ 0 := by
      intro h0
      subst h0
      simp at hle
    exact witnessWavePos_norm_le_div_sq hx

private theorem memLp_witnessWaveNeg : MemLp witnessWaveNeg 2 := by
  have hsq : Integrable (fun x : ℝ ↦ ‖witnessWaveNeg x‖ ^ 2) := by
    refine integrable_witnessWaveNeg.norm.mono'
      (continuous_witnessWaveNeg.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (witnessWaveNeg_norm_le_one x)
  exact (memLp_two_iff_integrable_sq_norm continuous_witnessWaveNeg.aestronglyMeasurable).mpr hsq

private theorem memLp_witnessWavePos : MemLp witnessWavePos 2 := by
  have hsq : Integrable (fun x : ℝ ↦ ‖witnessWavePos x‖ ^ 2) := by
    refine integrable_witnessWavePos.norm.mono'
      (continuous_witnessWavePos.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (witnessWavePos_norm_le_one x)
  exact (memLp_two_iff_integrable_sq_norm continuous_witnessWavePos.aestronglyMeasurable).mpr hsq

private theorem fourierHat_eq_of_inv_bochner {f g : ℝ → ℂ} (hf_int : Integrable f)
    (hf₂ : MemLp f 2) (hg_int : Integrable g) (hg_cont : Continuous g)
    (hg_bound : ∀ ξ : ℝ, ‖g ξ‖ ≤ 1)
    (hinv : ∀ x : ℝ, f x = (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, g ξ * Complex.exp (Complex.I * x * ξ)) :
    fourierHat f = g := by
  have hg₂ : MemLp g 2 := by
    have hsq : Integrable (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) := by
      refine hg_int.norm.mono' (hg_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg_bound ξ)
    exact (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr hsq
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let c : ℂ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have h_eq_inv : f = fun x : ℝ ↦ c * bochnerFourierInv g x := by
    ext x
    rw [hinv x, bochnerFourierInv_def, Module.finrank_self, Complex.real_smul, ← mul_assoc]
    have hpow : (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) =
        (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
      rw [Real.rpow_neg_one]
      ring
    have hc_prod : c * (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      dsimp only [c]
      rw [← Complex.ofReal_mul]
      congr 1
      simpa using hpow
    rw [hc_prod]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hLp_eq : hf₂.toLp f = c • (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg₂.toLp g) := by
    apply Lp.ext_iff.mpr
    have h1 := hf₂.coeFn_toLp
    have h2 := hg_int.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂
    have h3 := Lp.coeFn_smul c ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg₂.toLp g))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, hx2]
    exact congrFun h_eq_inv x
  have hLp_fwd : Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f) = c • hg₂.toLp g := by
    rw [hLp_eq, map_smul, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
  have hae_bochner : bochnerFourier f =ᵐ[volume] fun ξ : ℝ ↦ c * g ξ := by
    have h1 := hf_int.coeFn_bochnerPlancherelEquiv_toLp hf₂
    have h2 := Lp.coeFn_smul c (hg₂.toLp g)
    have h3 := hg₂.coeFn_toLp
    have h4 : (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f)) : ℝ → ℂ) =
        ⇑(c • hg₂.toLp g) := by
      rw [hLp_fwd]
    filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
    rw [← hξ1, h4, hξ2, Pi.smul_apply, smul_eq_mul, hξ3]
  have hae_hat : fourierHat f =ᵐ[volume] g := by
    filter_upwards [hae_bochner] with ξ hξ
    have hhat_boch : fourierHat f ξ =
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier f ξ := by
      rw [fourierHat_def, bochnerFourier_def, Module.finrank_self, Complex.real_smul, ← mul_assoc]
      have hpow : (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hpi_pos]
        norm_num
      have hc1 : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        exact mod_cast hpow
      rw [hc1, one_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    have hc_inv : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * c = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpi_pos]
      norm_num
    rw [hhat_boch, hξ, ← mul_assoc, hc_inv, one_mul]
  have hhat_cont : Continuous (fourierHat f) := by
    have hfun : fourierHat f = fun ξ : ℝ ↦ ∫ x : ℝ, f x * Complex.exp (-Complex.I * x * ξ) := by
      ext ξ
      exact fourierHat_def f ξ
    rw [hfun]
    refine continuous_of_dominated (bound := fun x : ℝ ↦ ‖f x‖) ?_ ?_ hf_int.norm ?_
    · intro ξ
      exact (hf_int.aestronglyMeasurable.mul (by fun_prop))
    · intro ξ
      refine .of_forall fun x ↦ ?_
      rw [norm_mul]
      have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
    · refine .of_forall fun x ↦ ?_
      fun_prop
  exact Measure.eq_of_ae_eq hae_hat hhat_cont hg_cont

/-- Exact Fourier transform of `witnessWaveNeg`: $\widehat{f_1}(\xi) = \max(0, 1 - |\xi + 2|)$. -/
theorem fourierHat_witnessWaveNeg : fourierHat witnessWaveNeg = witnessHatNeg := by
  refine fourierHat_eq_of_inv_bochner integrable_witnessWaveNeg memLp_witnessWaveNeg
    integrable_witnessHatNeg (by unfold witnessHatNeg; fun_prop)
    (fun ξ ↦ ?_) (fun _ ↦ rfl)
  simp only [witnessHatNeg, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
    max_le_iff, zero_le_one, true_and]
  linarith [abs_nonneg (ξ + 2)]

/-- Exact Fourier transform of `witnessWavePos`: $\widehat{f_2}(\xi) = \max(0, 1 - |\xi - 2|)$. -/
theorem fourierHat_witnessWavePos : fourierHat witnessWavePos = witnessHatPos := by
  refine fourierHat_eq_of_inv_bochner integrable_witnessWavePos memLp_witnessWavePos
    integrable_witnessHatPos (by unfold witnessHatPos; fun_prop)
    (fun ξ ↦ ?_) (fun _ ↦ rfl)
  simp only [witnessHatPos, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
    max_le_iff, zero_le_one, true_and]
  linarith [abs_nonneg (ξ - 2)]

/-- **Non-vacuity witness**: `witnessWaveNeg` and `witnessWavePos` are non-zero $L^1 \cap L^2$
functions with disjoint Fourier supports on $(-3, -1)$ and $(1, 3)$, satisfying every hypothesis
of both `chen_huang_xu_bilinear_estimate` and
`ozawa_rogers_bilinear_estimate` with strictly positive right-hand sides. -/
theorem exists_disjoint_fourier_witness :
    ∃ f₁ f₂ : ℝ → ℂ,
      Disjoint (Function.support (fourierHat f₁)) (Function.support (fourierHat f₂)) ∧
      Integrable (fourierHat f₁) ∧ Integrable (fourierHat f₂) ∧
      Integrable (fun p : ℝ × ℝ ↦
        ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
          (1 - ((1 : ℝ) + p.1 * p.2) /
            (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) ∧
      Integrable (fun p : ℝ × ℝ ↦
        ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
          (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) ∧
      0 < ∫ p : ℝ × ℝ,
        ‖fourierHat f₁ p.1‖ ^ 2 * ‖fourierHat f₂ p.2‖ ^ 2 *
          (1 - ((1 : ℝ) + p.1 * p.2) /
            (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ := by
  refine ⟨witnessWaveNeg, witnessWavePos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fourierHat_witnessWaveNeg, fourierHat_witnessWavePos, Set.disjoint_left]
    intro ξ h1 h2
    rw [Function.mem_support, witnessHatNeg, ne_eq, Complex.ofReal_eq_zero,
      max_eq_left_iff, not_le] at h1
    rw [Function.mem_support, witnessHatPos, ne_eq, Complex.ofReal_eq_zero,
      max_eq_left_iff, not_le] at h2
    rcases abs_lt.mp (by linarith : |ξ + 2| < 1) with ⟨_, h1u⟩
    rcases abs_lt.mp (by linarith : |ξ - 2| < 1) with ⟨h2l, _⟩
    linarith
  · rw [fourierHat_witnessWaveNeg]
    exact integrable_witnessHatNeg
  · rw [fourierHat_witnessWavePos]
    exact integrable_witnessHatPos
  · rw [fourierHat_witnessWaveNeg, fourierHat_witnessWavePos]
    have hsupp : Function.support (fun p : ℝ × ℝ ↦
        ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
          (1 - ((1 : ℝ) + p.1 * p.2) /
            (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹) ⊆
        Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3 := by
      intro p hp
      rw [Function.mem_support] at hp
      have h1 : witnessHatNeg p.1 ≠ 0 := by
        intro h0
        simp [h0] at hp
      have h2 : witnessHatPos p.2 ≠ 0 := by
        intro h0
        simp [h0] at hp
      rw [witnessHatNeg, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h1
      rw [witnessHatPos, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h2
      rcases abs_lt.mp (by linarith : |p.1 + 2| < 1) with ⟨h1l, h1u⟩
      rcases abs_lt.mp (by linarith : |p.2 - 2| < 1) with ⟨h2l, h2u⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
          (1 - ((1 : ℝ) + p.1 * p.2) /
            (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹)
        (Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3) := by
      have hnum : Continuous
          (fun p : ℝ × ℝ ↦ ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2) := by
        unfold witnessHatNeg witnessHatPos
        fun_prop
      have hden : ContinuousOn (fun p : ℝ × ℝ ↦
          1 - ((1 : ℝ) + p.1 * p.2) /
            (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))
          (Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3) := by
        refine (continuous_const.sub ?_).continuousOn
        refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℝ) + p.1 * p.2).div
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.1 ^ 2)).mul
            (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.2 ^ 2))) fun p ↦ ?_
        exact (mul_pos (sqrt_one_add_sq_pos p.1) (sqrt_one_add_sq_pos p.2)).ne'
      refine hnum.continuousOn.mul (hden.inv₀ fun p hp ↦ ?_)
      have hne : p.1 ≠ p.2 := by linarith [hp.1.2, hp.2.1]
      have hlt := inner_kgUnitVec_lt_one_of_ne hne
      rw [inner_kgUnitVec] at hlt
      linarith
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  · rw [fourierHat_witnessWaveNeg, fourierHat_witnessWavePos]
    have hsupp : Function.support (fun p : ℝ × ℝ ↦
        ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
          (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|) ⊆
        Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3 := by
      intro p hp
      rw [Function.mem_support] at hp
      have h1 : witnessHatNeg p.1 ≠ 0 := by
        intro h0
        simp [h0] at hp
      have h2 : witnessHatPos p.2 ≠ 0 := by
        intro h0
        simp [h0] at hp
      rw [witnessHatNeg, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h1
      rw [witnessHatPos, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h2
      rcases abs_lt.mp (by linarith : |p.1 + 2| < 1) with ⟨h1l, h1u⟩
      rcases abs_lt.mp (by linarith : |p.2 - 2| < 1) with ⟨h2l, h2u⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
          (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4) / |p.2 - p.1|)
        (Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3) := by
      have hnum : Continuous (fun p : ℝ × ℝ ↦
          ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
            (1 + p.1 ^ 2) ^ ((3 : ℝ) / 4) * (1 + p.2 ^ 2) ^ ((3 : ℝ) / 4)) := by
        unfold witnessHatNeg witnessHatPos
        fun_prop
      refine hnum.continuousOn.div (by fun_prop) fun p hp ↦ ?_
      have hpos : 0 < p.2 - p.1 := by linarith [hp.1.2, hp.2.1]
      exact abs_ne_zero.mpr hpos.ne'
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  · rw [fourierHat_witnessWaveNeg, fourierHat_witnessWavePos]
    let Φ : ℝ × ℝ → ℝ := fun p ↦
      ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2 *
        (1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹
    have hΦ_int : Integrable Φ := by
      have hsupp : Function.support Φ ⊆ Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3 := by
        intro p hp
        rw [Function.mem_support] at hp
        have h1 : witnessHatNeg p.1 ≠ 0 := by
          intro h0
          simp [Φ, h0] at hp
        have h2 : witnessHatPos p.2 ≠ 0 := by
          intro h0
          simp [Φ, h0] at hp
        rw [witnessHatNeg, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h1
        rw [witnessHatPos, ne_eq, Complex.ofReal_eq_zero, max_eq_left_iff, not_le] at h2
        rcases abs_lt.mp (by linarith : |p.1 + 2| < 1) with ⟨h1l, h1u⟩
        rcases abs_lt.mp (by linarith : |p.2 - 2| < 1) with ⟨h2l, h2u⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hcont : ContinuousOn Φ (Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3) := by
        have hnum : Continuous (fun p : ℝ × ℝ ↦
            ‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2) := by
          unfold witnessHatNeg witnessHatPos
          fun_prop
        have hden : ContinuousOn (fun p : ℝ × ℝ ↦
            1 - ((1 : ℝ) + p.1 * p.2) /
              (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))
            (Set.Icc (-3) (-1) ×ˢ Set.Icc 1 3) := by
          refine (continuous_const.sub ?_).continuousOn
          refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℝ) + p.1 * p.2).div
            ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.1 ^ 2)).mul
              (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.2 ^ 2))) fun p ↦ ?_
          exact (mul_pos (sqrt_one_add_sq_pos p.1) (sqrt_one_add_sq_pos p.2)).ne'
        refine hnum.continuousOn.mul (hden.inv₀ fun p hp ↦ ?_)
        have hne : p.1 ≠ p.2 := by linarith [hp.1.2, hp.2.1]
        have hlt := inner_kgUnitVec_lt_one_of_ne hne
        rw [inner_kgUnitVec] at hlt
        linarith
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    have hΦ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ Φ p := by
      intro p
      dsimp only [Φ]
      have hle := inner_kgUnitVec_le_one p.1 p.2
      rw [inner_kgUnitVec] at hle
      have hinv_nonneg : 0 ≤ (1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ :=
        inv_nonneg.mpr (by linarith)
      positivity
    let B : Set (ℝ × ℝ) := Set.Ioo (-(5 / 2 : ℝ)) (-(3 / 2 : ℝ)) ×ˢ Set.Ioo (3 / 2 : ℝ) (5 / 2 : ℝ)
    have hB_meas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hB_low : ∀ p ∈ B, (1 / 32 : ℝ) ≤ Φ p := by
      intro p hp
      dsimp only [Φ]
      have h1_abs : |p.1 + 2| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have h2_abs : |p.2 - 2| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hn1 : (1 / 2 : ℝ) ≤ ‖witnessHatNeg p.1‖ := by
        simp only [witnessHatNeg, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
          le_max_iff]
        right
        linarith
      have hn2 : (1 / 2 : ℝ) ≤ ‖witnessHatPos p.2‖ := by
        simp only [witnessHatPos, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _),
          le_max_iff]
        right
        linarith
      have hden_le : 1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)) ≤ 2 := by
        have hge : -(1 : ℝ) ≤ ⟪kgUnitVec p.1, kgUnitVec p.2⟫_ℝ := by
          have h := neg_le_of_abs_le (abs_real_inner_le_norm (kgUnitVec p.1) (kgUnitVec p.2))
          rw [norm_kgUnitVec, norm_kgUnitVec, mul_one] at h
          exact h
        rw [inner_kgUnitVec] at hge
        linarith
      have hden_pos : 0 < 1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)) := by
        have hne : p.1 ≠ p.2 := by linarith [hp.1.2, hp.2.1]
        have hlt := inner_kgUnitVec_lt_one_of_ne hne
        rw [inner_kgUnitVec] at hlt
        linarith
      have hinv_ge : (1 / 2 : ℝ) ≤ (1 - ((1 : ℝ) + p.1 * p.2) /
          (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hden_pos hden_le
      have hsq1 : (1 / 4 : ℝ) ≤ ‖witnessHatNeg p.1‖ ^ 2 := by nlinarith
      have hsq2 : (1 / 4 : ℝ) ≤ ‖witnessHatPos p.2‖ ^ 2 := by nlinarith
      calc
        (1 / 32 : ℝ) = ((1 / 4 : ℝ) * (1 / 4 : ℝ)) * (1 / 2 : ℝ) := by norm_num
        _ ≤ (‖witnessHatNeg p.1‖ ^ 2 * ‖witnessHatPos p.2‖ ^ 2) *
              (1 - ((1 : ℝ) + p.1 * p.2) /
                (Real.sqrt (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2)))⁻¹ := by
            refine mul_le_mul (mul_le_mul hsq1 hsq2 (by norm_num) (sq_nonneg _))
              hinv_ge (by norm_num) (by positivity)
    have hvolB : volume.real B = 1 := by
      dsimp only [B]
      rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hB_int : (1 / 32 : ℝ) ≤ ∫ p in B, Φ p := by
      calc
        (1 / 32 : ℝ) = ∫ _ in B, (1 / 32 : ℝ) := by
          rw [setIntegral_const, hvolB, smul_eq_mul, one_mul]
        _ ≤ ∫ p in B, Φ p := by
          refine setIntegral_mono_on (integrableOn_const (hs := by
            dsimp only [B]
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
            hΦ_int.integrableOn hB_meas hB_low
    have hset_le : ∫ p in B, Φ p ≤ ∫ p : ℝ × ℝ, Φ p :=
      setIntegral_le_integral hΦ_int (.of_forall hΦ_nonneg)
    linarith

end NonVacuityWitness

end Papers.arxiv_2305_12339
