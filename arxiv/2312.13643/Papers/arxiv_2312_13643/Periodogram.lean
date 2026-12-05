module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.SpectralDensity
public import PaperLib.Statistics.SpatialPeriodogram.Multivariate.Basic

/-!
# Untapered and Tapered Periodograms, Fejér Kernel, Data Tapers, and Spectral Windows

Definitions and exact finite-sample identities for periodograms, sample autocovariance
correlograms, unit data tapers, spectral windows, and the Fejér kernel from Section 2.1
(Equations (3)–(4)) of Lachlan C. Astfalck, Adam M. Sykulski, and Edward J. Cripps, *Debiasing
Welch's Method for Spectral Density Estimation* (`arXiv:2312.13643v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2312.13643».sum_range_mul_range_eq_two_mul_sum_range_sub`.
- `Papers.«arxiv-2312.13643».rawDFT`, `Papers.«arxiv-2312.13643».rawPeriodogram`,
  `Papers.«arxiv-2312.13643».biasedSampleAutocov`,
  `Papers.«arxiv-2312.13643».rawPeriodogram_eq_sum_biasedSampleAutocov_cos`,
  `Papers.«arxiv-2312.13643».ofReal_rawPeriodogram_eq_sum_biasedSampleAutocov_exp`.
- `Papers.«arxiv-2312.13643».fejerKernel`,
  `Papers.«arxiv-2312.13643».fejerKernel_eq_sin_sq_div_sin_sq`,
  `Papers.«arxiv-2312.13643».fejerKernel_le_div_mul_sin_sq`,
  `Papers.«arxiv-2312.13643».integral_fejerKernel`.
- `Papers.«arxiv-2312.13643».IsUnitTaper`, `Papers.«arxiv-2312.13643».uniformTaper`,
  `Papers.«arxiv-2312.13643».taperedDFT`, `Papers.«arxiv-2312.13643».taperedPeriodogram`,
  `Papers.«arxiv-2312.13643».taperedPeriodogram_eq_double_sum`.
- `Papers.«arxiv-2312.13643».spectralWindow`, `Papers.«arxiv-2312.13643».rawSpectralWindow`,
  `Papers.«arxiv-2312.13643».rawSpectralWindow_uniformTaper_ne_fejerKernel`,
  `Papers.«arxiv-2312.13643».taperAutocorrLag`,
  `Papers.«arxiv-2312.13643».spectralWindow_eq_sum_taperAutocorrLag`,
  `Papers.«arxiv-2312.13643».integral_spectralWindow`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 2.1 (`\label{sec:spec_anal}`,
lines 84–107, Equations (3)–(4): `\label{eqn:periodogram}`, `\label{eqn:fejer}`).

## Formalization notes

In Section 2.1 (lines 103–106), the unnumbered display omits $(2\pi)^{-1}$ (`rawSpectralWindow`),
whereas Equation (4) includes $(2\pi)^{-1}$ in $\mathcal{F}_n(\omega)$ (`fejerKernel`); see
`rawSpectralWindow_eq_two_pi_mul_spectralWindow`, `rawSpectralWindow_uniformTaper_ne_fejerKernel`,
`spectralWindow_uniformTaper`, and `README.md#formalization-notes`.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Finite double-sum and complex norm-squared identities -/

section FiniteSumHelpers

private lemma exp_neg_I_add_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]; ring

private lemma norm_sq_sum_ofReal_mul_exp (Δ : ℝ) (n : ℕ) (a : ℕ → ℝ) (ω : ℝ) :
    ‖∑ t ∈ Finset.range n,
        (a t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 =
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
        a t₁ * a t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by
  let z : ℂ := ∑ t ∈ Finset.range n,
    (a t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))
  have hz : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change ‖z‖ ^ 2 = _; rw [hz]; dsimp only [z]
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hterm :
      (a t₁ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ) * (Δ : ℂ)) *
          conj ((a t₂ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t₂ : ℂ) * (Δ : ℂ))) =
        ((a t₁ * a t₂ : ℝ) : ℂ) *
          Complex.exp (((-(ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : conj (-Complex.I * (ω : ℂ) * (t₂ : ℂ) * (Δ : ℂ)) =
        Complex.I * (ω : ℂ) * (t₂ : ℂ) * (Δ : ℂ) := by simp
    rw [hconj]
    calc (a t₁ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ) * (Δ : ℂ)) *
            ((a t₂ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ) * (Δ : ℂ)))
        = ((a t₁ * a t₂ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ) * (Δ : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ) * (Δ : ℂ))) := by push_cast; ring
      _ = ((a t₁ * a t₂ : ℝ) : ℂ) *
            Complex.exp (((-(ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma sum_range_mul_range_eq_sum_Icc (n : ℕ) (a : ℕ → ℝ) (g : ℤ → ℝ) :
    ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n, a t₁ * a t₂ * g ((t₁ : ℤ) - (t₂ : ℤ)) =
      ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (∑ t ∈ Finset.range (n - τ.natAbs), a (t + τ.natAbs) * a t) * g τ := by
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.range n ×ˢ Finset.range n,
      (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) := by
    intro p hp; simp only [mem_product, mem_range] at hp; simp only [mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [Finset.sum_mul]
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun t ht ↦ ⟨(t + τ.natAbs, t), ?_, rfl⟩) (fun p hp ↦ ?_)
    · simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega
    · simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂; exact Prod.ext (by omega) h
    · simp only [mem_range, mem_filter, mem_product] at ht ⊢; omega
    · simp only [mem_filter] at hp
      have hp1 : p.1 = p.2 + τ.natAbs := by omega
      rw [hp.2, hp1]
  · refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun t ht ↦ ⟨(t, t + τ.natAbs), ?_, rfl⟩) (fun p hp ↦ ?_)
    · simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega
    · simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂; exact Prod.ext h (by omega)
    · simp only [mem_range, mem_filter, mem_product] at ht ⊢; omega
    · simp only [mem_filter] at hp
      have hp2 : p.2 = p.1 + τ.natAbs := by omega
      rw [hp.2, hp2, mul_comm (a p.1)]

/-- Folding a two-sided double sum on $\{0, \dots, n - 1\}^2$ with an even lag kernel
$g(-\tau) = g(\tau)$ into a one-sided lag sum over $\tau \in \{0, \dots, n - 1\}$. -/
theorem sum_range_mul_range_eq_two_mul_sum_range_sub (n : ℕ) (a : ℕ → ℝ) {g : ℤ → ℝ}
    (hg : ∀ τ : ℤ, g (-τ) = g τ) :
    ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n, a t₁ * a t₂ * g ((t₁ : ℤ) - (t₂ : ℤ)) =
      2 * (∑ τ ∈ Finset.range n, (∑ t ∈ Finset.range (n - τ), a t * a (t + τ)) * g (τ : ℤ)) -
        (∑ t ∈ Finset.range n, a t * a t) * g 0 := by
  rw [sum_range_mul_range_eq_sum_Icc n a g]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let F : ℤ → ℝ := fun τ ↦ (∑ t ∈ Finset.range (n - τ.natAbs), a t * a (t + τ.natAbs)) * g τ
    have hF_eq (τ : ℤ) :
        (∑ t ∈ Finset.range (n - τ.natAbs), a (t + τ.natAbs) * a t) * g τ = F τ := by
      dsimp only [F]; congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    simp_rw [hF_eq]
    have hF_even (τ : ℤ) : F (-τ) = F τ := by dsimp only [F]; rw [Int.natAbs_neg, hg]
    have hdisj :
        Disjoint (Finset.Icc (-((n : ℤ) - 1)) (-1)) (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) := by
      simp only [Finset.disjoint_left, mem_Icc]; omega
    have hunion : Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) =
        Finset.Icc (-((n : ℤ) - 1)) (-1) ∪ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
      ext τ; simp only [mem_Icc, mem_union]; omega
    have hpos :
        ∑ τ ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), F τ = ∑ k ∈ Finset.range n, F (k : ℤ) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun τ hτ ↦ ⟨τ.natAbs, ?_, by simp only [mem_Icc] at hτ; omega⟩) (fun _ _ ↦ rfl)
      · simp only [mem_range, mem_Icc] at hk ⊢; omega
      · simp only [mem_Icc, mem_range] at hτ ⊢; omega
    have hneg : ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) (-1), F τ =
        (∑ k ∈ Finset.range n, F (k : ℤ)) - F 0 := by
      have hbij :
          ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) (-1), F τ = ∑ k ∈ Finset.Ico 1 n, F (k : ℤ) := by
        symm
        refine Finset.sum_bij (fun k _ ↦ -(k : ℤ)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun τ hτ ↦ ⟨τ.natAbs, ?_, by simp only [mem_Icc] at hτ; omega⟩)
          (fun k _ ↦ (hF_even (k : ℤ)).symm)
        · simp only [mem_Ico, mem_Icc] at hk ⊢; omega
        · simp only [mem_Icc, mem_Ico] at hτ ⊢; omega
      rw [hbij]
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ' (fun k ↦ F (k : ℤ)) m,
        Nat.succ_sub_one, Nat.cast_zero, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
    rw [hunion, Finset.sum_union hdisj, hneg, hpos]; dsimp only [F]
    simp only [Int.natAbs_natCast, Int.natAbs_zero, Nat.sub_zero, add_zero]; ring

end FiniteSumHelpers

/-! ### Section 2.1: Periodogram, biased sample autocovariance, and Fejér kernel -/

section PeriodogramAndFejer

/-- The untapered discrete Fourier transform
$J_n(\omega) = \Delta^{1/2} n^{-1/2} \sum_{t=0}^{n-1} x_t e^{-i \omega t \Delta}$. -/
noncomputable def rawDFT (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) : ℂ :=
  ((Real.sqrt Δ * (Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
    ∑ t ∈ Finset.range n,
      (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))

/-- Function-level definitional equality for `rawDFT`. -/
lemma rawDFT_def (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) :
    rawDFT Δ n x = fun ω : ℝ ↦ ((Real.sqrt Δ * (Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ t ∈ Finset.range n,
        (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ)) := by rfl

/-- Pointwise evaluation of `rawDFT` at frequency $\omega$. -/
@[simp, grind =]
lemma rawDFT_apply (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    rawDFT Δ n x ω = ((Real.sqrt Δ * (Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ t ∈ Finset.range n,
        (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ)) := by rfl

/-- The untapered periodogram $I_n(\omega) = |J_n(\omega)|^2$. -/
noncomputable def rawPeriodogram (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) : ℝ :=
  ‖rawDFT Δ n x ω‖ ^ 2

/-- Function-level definitional equality for `rawPeriodogram`. -/
lemma rawPeriodogram_def (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) :
    rawPeriodogram Δ n x = fun ω : ℝ ↦ ‖rawDFT Δ n x ω‖ ^ 2 := by rfl

/-- Pointwise evaluation of `rawPeriodogram` at frequency $\omega$. -/
@[simp, grind =]
lemma rawPeriodogram_apply (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    rawPeriodogram Δ n x ω = ‖rawDFT Δ n x ω‖ ^ 2 := by rfl

/-- Nonnegativity of the periodogram: $0 \le I_n(\omega)$. -/
theorem rawPeriodogram_nonneg (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    0 ≤ rawPeriodogram Δ n x ω := sq_nonneg _

/-- The biased sample autocovariance
$\check{\gamma}(\tau) = \frac{1}{n} \sum_{t=0}^{n - |\tau| - 1} x_{t + |\tau|} x_t$, realized via
`ProbabilityTheory.sampleAutocov`. -/
noncomputable def biasedSampleAutocov (n : ℕ) (x : ℤ → ℝ) (τ : ℤ) : ℝ :=
  ProbabilityTheory.sampleAutocov (fun t : Fin n ↦ x (t : ℤ)) τ

/-- Function-level definitional equality for `biasedSampleAutocov`. -/
lemma biasedSampleAutocov_def (n : ℕ) (x : ℤ → ℝ) :
    biasedSampleAutocov n x = fun τ : ℤ ↦
      ProbabilityTheory.sampleAutocov (fun t : Fin n ↦ x (t : ℤ)) τ := by rfl

/-- Pointwise evaluation of `biasedSampleAutocov` via `ProbabilityTheory.sampleAutocov`. -/
@[simp, grind =]
lemma biasedSampleAutocov_apply (n : ℕ) (x : ℤ → ℝ) (τ : ℤ) :
    biasedSampleAutocov n x τ =
      ProbabilityTheory.sampleAutocov (fun t : Fin n ↦ x (t : ℤ)) τ := by rfl

/-- Evenness of the biased sample autocovariance: $\check{\gamma}(-\tau) = \check{\gamma}(\tau)$.
-/
@[grind =]
theorem biasedSampleAutocov_neg (n : ℕ) (x : ℤ → ℝ) (τ : ℤ) :
    biasedSampleAutocov n x (-τ) = biasedSampleAutocov n x τ :=
  ProbabilityTheory.sampleAutocov_neg (fun t : Fin n ↦ x (t : ℤ)) τ

/-- The biased sample autocovariance vanishes for lags $|\tau| \ge n$. -/
theorem biasedSampleAutocov_eq_zero_of_le (n : ℕ) (x : ℤ → ℝ) {τ : ℤ}
    (hτ : n ≤ τ.natAbs) : biasedSampleAutocov n x τ = 0 :=
  ProbabilityTheory.sampleAutocov_eq_zero_of_le_natAbs (fun t : Fin n ↦ x (t : ℤ)) hτ

private lemma biasedSampleAutocov_eq_sum_range_nonneg (n : ℕ) (x : ℤ → ℝ) {τ : ℤ}
    (hτ : 0 ≤ τ) :
    biasedSampleAutocov n x τ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range (n - τ.natAbs), x ((t + τ.natAbs : ℕ) : ℤ) * x (t : ℤ) := by
  rw [biasedSampleAutocov_apply, ProbabilityTheory.sampleAutocov_apply]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ (p.2 : ℕ)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun t ht ↦ ⟨(⟨t + τ.natAbs, by rw [mem_range] at ht; omega⟩,
      ⟨t, by rw [mem_range] at ht; omega⟩), ?_, rfl⟩) (fun p hp ↦ ?_)
  · simp only [mem_filter, mem_product, mem_univ, true_and] at hp
    have hp1 : p.1.1 < n := p.1.isLt
    have hp2 : p.2.1 < n := p.2.isLt
    exact mem_range.mpr (by omega)
  · simp only [mem_filter, mem_product, mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
  · simp only [mem_filter, mem_product, mem_univ, true_and]
    rw [mem_range] at ht; omega
  · simp only [mem_filter, mem_product, mem_univ, true_and] at hp
    have hp1 : p.1.1 = p.2.1 + τ.natAbs := by omega
    rw [hp1]

/-- Explicit lag-sum expansion of `biasedSampleAutocov` matching Equation (3). -/
theorem biasedSampleAutocov_eq_sum_range (n : ℕ) (x : ℤ → ℝ) (τ : ℤ) :
    biasedSampleAutocov n x τ =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range (n - τ.natAbs), x ((t + τ.natAbs : ℕ) : ℤ) * x (t : ℤ) := by
  rcases le_total 0 τ with hτ | hτ
  · exact biasedSampleAutocov_eq_sum_range_nonneg n x hτ
  · rw [← biasedSampleAutocov_neg, biasedSampleAutocov_eq_sum_range_nonneg n x (neg_nonneg.mpr hτ),
      Int.natAbs_neg]

/-- **Correlogram identity for the periodogram (cosine form).** -/
theorem rawPeriodogram_eq_sum_biasedSampleAutocov_cos {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ)
    (x : ℤ → ℝ) (ω : ℝ) :
    rawPeriodogram Δ n x ω =
      Δ * ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        biasedSampleAutocov n x τ * Real.cos (ω * (τ : ℝ) * Δ) := by
  rw [rawPeriodogram_apply, rawDFT_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt hΔ, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    norm_sq_sum_ofReal_mul_exp Δ n (fun t ↦ x (t : ℤ)) ω]
  have hcast :
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          x (t₁ : ℤ) * x (t₂ : ℤ) * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) =
        ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          x (t₁ : ℤ) * x (t₂ : ℤ) * Real.cos (ω * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℝ) * Δ) :=
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by push_cast; rfl
  rw [hcast, sum_range_mul_range_eq_sum_Icc n (fun t ↦ x (t : ℤ))
    (fun τ : ℤ ↦ Real.cos (ω * (τ : ℝ) * Δ)), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [biasedSampleAutocov_eq_sum_range]; ring

/-- **Correlogram identity for the periodogram (complex exponential form).** -/
theorem ofReal_rawPeriodogram_eq_sum_biasedSampleAutocov_exp {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    (rawPeriodogram Δ n x ω : ℂ) =
      (Δ : ℂ) * ∑ τ ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (biasedSampleAutocov n x τ : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ)) := by
  rw [rawPeriodogram_eq_sum_biasedSampleAutocov_cos hΔ n x ω, Complex.ofReal_mul]; congr 1
  let S := Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)
  let g : ℤ → ℂ := fun τ ↦
    (biasedSampleAutocov n x τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ))
  have hneg : ∑ τ ∈ S, g (-τ) = ∑ τ ∈ S, g τ := by
    refine Finset.sum_bij (fun τ _ ↦ -τ) (fun τ hτ ↦ ?_) (fun a _ b _ h ↦ neg_inj.mp h)
      (fun τ hτ ↦ ⟨-τ, ?_, neg_neg τ⟩) (fun _ _ ↦ rfl)
    · simp only [S, mem_Icc] at hτ ⊢; omega
    · simp only [S, mem_Icc] at hτ ⊢; omega
  have hpair (τ : ℤ) :
      g τ + g (-τ) =
        2 * ((biasedSampleAutocov n x τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
    dsimp only [g]; rw [biasedSampleAutocov_neg, Int.cast_neg,
      show -Complex.I * (ω : ℂ) * -(τ : ℂ) * (Δ : ℂ) =
        Complex.I * ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (ω : ℂ) * (τ : ℂ) * (Δ : ℂ) =
        -Complex.I * ((ω * (τ : ℝ) * Δ : ℝ) : ℂ) by push_cast; ring,
      ← mul_add, exp_neg_I_add_exp_I, Complex.ofReal_mul]; ring
  have htwo : 2 * ∑ τ ∈ S, g τ =
      2 * ((∑ τ ∈ S, biasedSampleAutocov n x τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
    calc 2 * ∑ τ ∈ S, g τ = (∑ τ ∈ S, g τ) + (∑ τ ∈ S, g (-τ)) := by rw [hneg, two_mul]
      _ = ∑ τ ∈ S, (g τ + g (-τ)) := Finset.sum_add_distrib.symm
      _ = ∑ τ ∈ S,
          2 * ((biasedSampleAutocov n x τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun τ _ ↦ hpair τ
      _ = 2 * ((∑ τ ∈ S, biasedSampleAutocov n x τ * Real.cos (ω * (τ : ℝ) * Δ) : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, Complex.ofReal_sum]
  exact (mul_left_cancel₀ two_ne_zero htwo).symm

/-- The Fejér kernel
$\mathcal{F}_n(\omega)
= \frac{\Delta}{2\pi n} \left|\sum_{t=0}^{n-1} e^{-i \omega t \Delta}\right|^2$, realized via
`ProbabilityTheory.fejerKernel1D`. -/
noncomputable abbrev fejerKernel (Δ : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  ProbabilityTheory.fejerKernel1D n Δ ω

/-- Function-level definitional equality for `fejerKernel`. -/
lemma fejerKernel_def (Δ : ℝ) (n : ℕ) :
    fejerKernel Δ n = fun ω : ℝ ↦ ProbabilityTheory.fejerKernel1D n Δ ω := by rfl

/-- Pointwise evaluation of `fejerKernel` at frequency $\omega$. -/
@[simp, grind =]
lemma fejerKernel_apply (Δ : ℝ) (n : ℕ) (ω : ℝ) :
    fejerKernel Δ n ω = ProbabilityTheory.fejerKernel1D n Δ ω := by rfl

/-- Exponential sum expansion of `fejerKernel` matching Equation (4). -/
theorem fejerKernel_eq_sum_exp (Δ : ℝ) (n : ℕ) (ω : ℝ) :
    fejerKernel Δ n ω = (Δ / (2 * Real.pi * (n : ℝ))) *
      ‖∑ t ∈ Finset.range n, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 := by
  rw [fejerKernel_apply, ProbabilityTheory.fejerKernel1D_def]
  congr 1
  rw [← RCLike.norm_conj, ProbabilityTheory.conj_dirichletSum1D,
    ProbabilityTheory.dirichletSum1D_def,
    Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
      Complex.exp ((((t : ℝ) * Δ * -ω : ℝ) : ℂ) * Complex.I)) n]
  congr 1; refine congrArg (‖·‖) (Finset.sum_congr rfl fun t _ ↦ ?_)
  congr 1; push_cast; ring

private lemma norm_sq_exp_neg_I_sub_one (α : ℝ) :
    ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (α / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq (α / 2)
  have h3 : Real.cos α = Real.cos (2 * (α / 2)) := by ring_nf
  rw [h3, Real.cos_two_mul] at h1 ⊢; nlinarith

/-- **Trigonometric closed form of the Fejér kernel.** -/
theorem fejerKernel_eq_sin_sq_div_sin_sq (Δ : ℝ) (n : ℕ) {ω : ℝ}
    (hsin : Real.sin (ω * Δ / 2) ≠ 0) :
    fejerKernel Δ n ω =
      (Δ / (2 * Real.pi * (n : ℝ))) *
        (Real.sin ((n : ℝ) * ω * Δ / 2) ^ 2 / Real.sin (ω * Δ / 2) ^ 2) := by
  rw [fejerKernel_eq_sum_exp]; congr 1
  let r : ℂ := Complex.exp (-Complex.I * ((ω * Δ : ℝ) : ℂ))
  have hpow (t : ℕ) : Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ)) = r ^ t := by
    dsimp only [r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hnorm : ‖∑ t ∈ Finset.range n, r ^ t‖ ^ 2 * ‖r - 1‖ ^ 2 = ‖r ^ n - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, geom_sum_mul r n]
  have hr1 : ‖r - 1‖ ^ 2 = 4 * Real.sin (ω * Δ / 2) ^ 2 := norm_sq_exp_neg_I_sub_one (ω * Δ)
  have hrn : ‖r ^ n - 1‖ ^ 2 = 4 * Real.sin ((n : ℝ) * ω * Δ / 2) ^ 2 := by
    rw [show r ^ n = Complex.exp (-Complex.I * (((n : ℝ) * ω * Δ : ℝ) : ℂ)) by
      rw [← hpow n]; congr 1; push_cast; ring, norm_sq_exp_neg_I_sub_one ((n : ℝ) * ω * Δ)]
  rw [hr1, hrn] at hnorm
  apply eq_div_of_mul_eq (pow_ne_zero 2 hsin); linarith

/-- Classical tail upper bound $\mathcal{F}_n(\omega) \le \frac{\Delta}{2\pi n \sin^2(\omega
\Delta / 2)}$ when $\Delta \ge 0$ and $\sin(\omega \Delta / 2) \ne 0$. -/
theorem fejerKernel_le_div_mul_sin_sq {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) {ω : ℝ}
    (hsin : Real.sin (ω * Δ / 2) ≠ 0) :
    fejerKernel Δ n ω ≤ Δ / (2 * Real.pi * (n : ℝ) * Real.sin (ω * Δ / 2) ^ 2) := by
  rw [fejerKernel_eq_sin_sq_div_sin_sq Δ n hsin]
  have hsin_sq : Real.sin ((n : ℝ) * ω * Δ / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  calc (Δ / (2 * Real.pi * (n : ℝ))) *
        (Real.sin ((n : ℝ) * ω * Δ / 2) ^ 2 / Real.sin (ω * Δ / 2) ^ 2)
      ≤ (Δ / (2 * Real.pi * (n : ℝ))) * (1 / Real.sin (ω * Δ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsin_sq (sq_nonneg _))
          (by positivity)
    _ = Δ / (2 * Real.pi * (n : ℝ) * Real.sin (ω * Δ / 2) ^ 2) := by ring

/-- Evaluation of the Fejér kernel at $\omega = 0$ for $n > 0$:
$\mathcal{F}_n(0) = \frac{\Delta n}{2\pi}$. -/
theorem fejerKernel_zero (Δ : ℝ) {n : ℕ} (hn : 0 < n) :
    fejerKernel Δ n 0 = Δ * (n : ℝ) / (2 * Real.pi) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fejerKernel_eq_sum_exp]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
    card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  field_simp [hn0]

/-- Nonnegativity of the Fejér kernel for $\Delta \ge 0$: $0 \le \mathcal{F}_n(\omega)$. -/
theorem fejerKernel_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (ω : ℝ) :
    0 ≤ fejerKernel Δ n ω :=
  ProbabilityTheory.fejerKernel1D_nonneg n hΔ ω

/-- Evenness of the Fejér kernel: $\mathcal{F}_n(-\omega) = \mathcal{F}_n(\omega)$. -/
@[grind =]
theorem fejerKernel_neg (Δ : ℝ) (n : ℕ) (ω : ℝ) :
    fejerKernel Δ n (-ω) = fejerKernel Δ n ω :=
  ProbabilityTheory.fejerKernel1D_neg n Δ ω

end PeriodogramAndFejer

/-! ### Section 2.1: Data tapers, tapered periodograms, and normalized spectral windows -/

section TapersAndWindows

/-- A length-$n$ data taper $h : \mathbb{N} \to \mathbb{R}$ is unit-normalized if
$\sum_{t=0}^{n-1} h_t^2 = 1$. -/
def IsUnitTaper (n : ℕ) (h : ℕ → ℝ) : Prop := ∑ t ∈ Finset.range n, h t ^ 2 = 1

/-- Definitional equality for `IsUnitTaper`. -/
lemma isUnitTaper_def (n : ℕ) (h : ℕ → ℝ) :
    IsUnitTaper n h = (∑ t ∈ Finset.range n, h t ^ 2 = 1) := by rfl

/-- Unfolding equivalence characterizing `IsUnitTaper`. -/
@[simp, grind =]
lemma isUnitTaper_iff {n : ℕ} {h : ℕ → ℝ} :
    IsUnitTaper n h ↔ ∑ t ∈ Finset.range n, h t ^ 2 = 1 := by rfl

/-- The rectangular (uniform) data taper $h_t = n^{-1/2}$. -/
noncomputable def uniformTaper (n : ℕ) : ℕ → ℝ := fun _ ↦ (Real.sqrt (n : ℝ))⁻¹

/-- Function-level definitional equality for `uniformTaper`. -/
lemma uniformTaper_def (n : ℕ) : uniformTaper n = fun _ : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ := by rfl

/-- Pointwise evaluation of `uniformTaper`. -/
@[simp, grind =]
lemma uniformTaper_apply (n : ℕ) (t : ℕ) : uniformTaper n t = (Real.sqrt (n : ℝ))⁻¹ := by rfl

/-- For $n > 0$, the uniform taper $h_t = n^{-1/2}$ satisfies $\sum_{t=0}^{n-1} h_t^2 = 1$. -/
theorem isUnitTaper_uniformTaper {n : ℕ} (hn : 0 < n) : IsUnitTaper n (uniformTaper n) := by
  rw [isUnitTaper_iff]
  simp only [uniformTaper_apply, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const,
    card_range, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]

/-- The tapered discrete Fourier transform
$J_n(\omega; h) = \Delta^{1/2} \sum_{t=0}^{n-1} h_t x_t e^{-i \omega t \Delta}$. -/
noncomputable def taperedDFT (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) : ℂ :=
  (Real.sqrt Δ : ℂ) * ∑ t ∈ Finset.range n,
    (h t : ℂ) * (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))

/-- Function-level definitional equality for `taperedDFT`. -/
lemma taperedDFT_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) :
    taperedDFT Δ n h x = fun ω : ℝ ↦ (Real.sqrt Δ : ℂ) * ∑ t ∈ Finset.range n,
      (h t : ℂ) * (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ)) := by rfl

/-- Pointwise evaluation of `taperedDFT` at frequency $\omega$. -/
@[simp, grind =]
lemma taperedDFT_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    taperedDFT Δ n h x ω = (Real.sqrt Δ : ℂ) * ∑ t ∈ Finset.range n,
      (h t : ℂ) * (x (t : ℤ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ)) := by rfl

/-- The tapered (modified) periodogram $I_n(\omega; h) = |J_n(\omega; h)|^2$. -/
noncomputable def taperedPeriodogram (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) : ℝ :=
  ‖taperedDFT Δ n h x ω‖ ^ 2

/-- Function-level definitional equality for `taperedPeriodogram`. -/
lemma taperedPeriodogram_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) :
    taperedPeriodogram Δ n h x = fun ω : ℝ ↦ ‖taperedDFT Δ n h x ω‖ ^ 2 := by rfl

/-- Pointwise evaluation of `taperedPeriodogram` at frequency $\omega$. -/
@[simp, grind =]
lemma taperedPeriodogram_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    taperedPeriodogram Δ n h x ω = ‖taperedDFT Δ n h x ω‖ ^ 2 := by rfl

/-- Nonnegativity of the tapered periodogram: $0 \le I_n(\omega; h)$. -/
theorem taperedPeriodogram_nonneg (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (x : ℤ → ℝ) (ω : ℝ) :
    0 ≤ taperedPeriodogram Δ n h x ω := sq_nonneg _

/-- Setting $h_t = n^{-1/2}$ (`uniformTaper n`) in `taperedDFT` recovers `rawDFT`. -/
@[grind =]
theorem taperedDFT_uniformTaper (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    taperedDFT Δ n (uniformTaper n) x ω = rawDFT Δ n x ω := by
  rw [taperedDFT_apply, rawDFT_apply, Complex.ofReal_mul]
  simp only [uniformTaper_apply, mul_assoc, ← Finset.mul_sum]

/-- Setting $h_t = n^{-1/2}$ (`uniformTaper n`) in `taperedPeriodogram` recovers
`rawPeriodogram`. -/
@[grind =]
theorem taperedPeriodogram_uniformTaper (Δ : ℝ) (n : ℕ) (x : ℤ → ℝ) (ω : ℝ) :
    taperedPeriodogram Δ n (uniformTaper n) x ω = rawPeriodogram Δ n x ω := by
  rw [taperedPeriodogram_apply, rawPeriodogram_apply, taperedDFT_uniformTaper]

/-- Deterministic double-sum expansion of `taperedPeriodogram` for $\Delta \ge 0$. -/
theorem taperedPeriodogram_eq_double_sum {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (h : ℕ → ℝ)
    (x : ℤ → ℝ) (ω : ℝ) :
    taperedPeriodogram Δ n h x ω = Δ * ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
      h t₁ * h t₂ * (x (t₁ : ℤ) * x (t₂ : ℤ)) * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by
  rw [taperedPeriodogram_apply, taperedDFT_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hΔ]; congr 1
  simp_rw [← Complex.ofReal_mul]
  rw [norm_sq_sum_ofReal_mul_exp Δ n (fun t ↦ h t * x (t : ℤ)) ω]
  exact Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by ring

/-- The $(2\pi)^{-1}$-normalized spectral window
$\mathcal{H}_n(\omega)
= \frac{\Delta}{2\pi} \left|\sum_{t=0}^{n-1} h_t e^{-i \omega t \Delta}\right|^2$. -/
noncomputable def spectralWindow (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) : ℝ :=
  (Δ / (2 * Real.pi)) * ‖∑ t ∈ Finset.range n,
    (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2

/-- Function-level definitional equality for `spectralWindow`. -/
lemma spectralWindow_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) :
    spectralWindow Δ n h = fun ω : ℝ ↦ (Δ / (2 * Real.pi)) * ‖∑ t ∈ Finset.range n,
      (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 := by rfl

/-- Pointwise evaluation of `spectralWindow` at frequency $\omega$. -/
@[simp, grind =]
lemma spectralWindow_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    spectralWindow Δ n h ω = (Δ / (2 * Real.pi)) * ‖∑ t ∈ Finset.range n,
      (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 := by rfl

/-- Nonnegativity of the spectral window for $\Delta \ge 0$. -/
theorem spectralWindow_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    0 ≤ spectralWindow Δ n h ω := by rw [spectralWindow_apply]; positivity

/-- Evenness of the spectral window: $\mathcal{H}_n(-\omega) = \mathcal{H}_n(\omega)$. -/
@[grind =]
theorem spectralWindow_neg (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    spectralWindow Δ n h (-ω) = spectralWindow Δ n h ω := by
  rw [spectralWindow_apply, spectralWindow_apply,
    norm_sq_sum_ofReal_mul_exp Δ n h (-ω), norm_sq_sum_ofReal_mul_exp Δ n h ω]
  congr 1; refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [show -ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ = -(ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) by ring,
    Real.cos_neg]

/-- The unnormalized spectral window expression
$\Delta \left|\sum_{t=0}^{n-1} h_t e^{-i \omega t \Delta}\right|^2$. -/
noncomputable def rawSpectralWindow (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) : ℝ :=
  Δ * ‖∑ t ∈ Finset.range n,
    (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2

/-- Function-level definitional equality for `rawSpectralWindow`. -/
lemma rawSpectralWindow_def (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) :
    rawSpectralWindow Δ n h = fun ω : ℝ ↦ Δ * ‖∑ t ∈ Finset.range n,
      (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 := by rfl

/-- Pointwise evaluation of `rawSpectralWindow` at frequency $\omega$. -/
@[simp, grind =]
lemma rawSpectralWindow_apply (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    rawSpectralWindow Δ n h ω = Δ * ‖∑ t ∈ Finset.range n,
      (h t : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ) * (Δ : ℂ))‖ ^ 2 := by rfl

/-- The unnormalized `rawSpectralWindow` equals $2\pi$ times `spectralWindow`. -/
theorem rawSpectralWindow_eq_two_pi_mul_spectralWindow (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    rawSpectralWindow Δ n h ω = 2 * Real.pi * spectralWindow Δ n h ω := by
  rw [rawSpectralWindow_apply, spectralWindow_apply, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]

/-- For the uniform taper $h_t = n^{-1/2}$ (`uniformTaper n`), the normalized spectral window
coincides with the Fejér kernel $\mathcal{F}_n(\omega)$. -/
@[grind =]
theorem spectralWindow_uniformTaper (Δ : ℝ) (n : ℕ) (ω : ℝ) :
    spectralWindow Δ n (uniformTaper n) ω = fejerKernel Δ n ω := by
  rw [spectralWindow_apply, fejerKernel_eq_sum_exp]
  simp only [uniformTaper_apply, ← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Concrete discrepancy witness between `rawSpectralWindow` at $h_t = n^{-1/2}$ and
`fejerKernel` at $\Delta = 1, n = 1, \omega = 0$: $\mathrm{rawSpectralWindow}(1, 1, h, 0) = 1 \ne
(2\pi)^{-1}$. -/
theorem rawSpectralWindow_uniformTaper_ne_fejerKernel :
    rawSpectralWindow 1 1 (uniformTaper 1) 0 = 1 ∧
      fejerKernel 1 1 0 = (2 * Real.pi)⁻¹ ∧
      rawSpectralWindow 1 1 (uniformTaper 1) 0 ≠ fejerKernel 1 1 0 := by
  have hraw : rawSpectralWindow 1 1 (uniformTaper 1) 0 = 1 := by
    simp [rawSpectralWindow_apply, uniformTaper_apply]
  have hfej : fejerKernel 1 1 0 = (2 * Real.pi)⁻¹ := by
    rw [fejerKernel_zero 1 one_pos]; simp
  refine ⟨hraw, hfej, ?_⟩; rw [hraw, hfej]
  exact ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi]))

/-- The lag-$\tau$ discrete autocorrelation of a length-$n$ data taper $h$:
$c_h(\tau) = \sum_{t=0}^{n - \tau - 1} h_t h_{t + \tau}$. -/
noncomputable def taperAutocorrLag (n : ℕ) (h : ℕ → ℝ) (τ : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (n - τ), h t * h (t + τ)

/-- Function-level definitional equality for `taperAutocorrLag`. -/
lemma taperAutocorrLag_def (n : ℕ) (h : ℕ → ℝ) :
    taperAutocorrLag n h = fun τ : ℕ ↦ ∑ t ∈ Finset.range (n - τ), h t * h (t + τ) := by rfl

/-- Pointwise evaluation of `taperAutocorrLag` at lag $\tau$. -/
@[simp, grind =]
lemma taperAutocorrLag_apply (n : ℕ) (h : ℕ → ℝ) (τ : ℕ) :
    taperAutocorrLag n h τ = ∑ t ∈ Finset.range (n - τ), h t * h (t + τ) := by rfl

/-- At lag $\tau = 0$, `taperAutocorrLag` is the sum of squares $\sum_{t=0}^{n-1} h_t^2$. -/
@[grind =]
theorem taperAutocorrLag_zero (n : ℕ) (h : ℕ → ℝ) :
    taperAutocorrLag n h 0 = ∑ t ∈ Finset.range n, h t ^ 2 := by simp [taperAutocorrLag_apply, sq]

/-- For a unit data taper (`IsUnitTaper n h`), `taperAutocorrLag n h 0 = 1`. -/
theorem taperAutocorrLag_zero_of_isUnitTaper {n : ℕ} {h : ℕ → ℝ} (hh : IsUnitTaper n h) :
    taperAutocorrLag n h 0 = 1 := by rw [taperAutocorrLag_zero, isUnitTaper_iff.mp hh]

/-- For the uniform taper $h_t = n^{-1/2}$ with $n > 0$ and $\tau \le n$,
$\sum_{t=0}^{n - \tau - 1} h_t h_{t + \tau} = 1 - \tau / n$. -/
theorem taperAutocorrLag_uniformTaper {n : ℕ} (hn : 0 < n) {τ : ℕ} (hτ : τ ≤ n) :
    taperAutocorrLag n (uniformTaper n) τ = 1 - (τ : ℝ) / (n : ℝ) := by
  rw [taperAutocorrLag_apply]
  simp only [uniformTaper_apply, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hτ]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Double-sum cosine expansion of `spectralWindow`. -/
theorem spectralWindow_eq_double_sum (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    spectralWindow Δ n h ω = (Δ / (2 * Real.pi)) *
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
        h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) := by
  rw [spectralWindow_apply, norm_sq_sum_ofReal_mul_exp]

/-- Folded one-sided lag expansion of `spectralWindow` in terms of `taperAutocorrLag`. -/
theorem spectralWindow_eq_sum_taperAutocorrLag (Δ : ℝ) (n : ℕ) (h : ℕ → ℝ) (ω : ℝ) :
    spectralWindow Δ n h ω = (Δ / (2 * Real.pi)) *
      (2 * (∑ τ ∈ Finset.range n, taperAutocorrLag n h τ * Real.cos (ω * (τ : ℝ) * Δ)) -
        taperAutocorrLag n h 0) := by
  rw [spectralWindow_eq_double_sum]; congr 1
  have hcast :
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ) =
        ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * Real.cos (ω * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℝ) * Δ) :=
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by push_cast; rfl
  rw [hcast,
    sum_range_mul_range_eq_two_mul_sum_range_sub n h (g := fun τ : ℤ ↦ Real.cos (ω * (τ : ℝ) * Δ))
      (fun τ ↦ by
        rw [show ω * ((-τ : ℤ) : ℝ) * Δ = -(ω * (τ : ℝ) * Δ) by push_cast; ring, Real.cos_neg])]
  simp only [taperAutocorrLag_apply, Nat.sub_zero, add_zero, Int.cast_zero, mul_zero, zero_mul,
    Real.cos_zero, mul_one, Int.cast_natCast]

/-- **Integral of the spectral window over $[-\pi/\Delta, \pi/\Delta]$.** -/
theorem integral_spectralWindow {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (h : ℕ → ℝ) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), spectralWindow Δ n h ω) =
      ∑ t ∈ Finset.range n, h t ^ 2 := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp_rw [spectralWindow_eq_double_sum]
  have hint_col (t₁ t₂ : ℕ) : IntervalIntegrable
      (fun ω : ℝ ↦ h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ))
      volume (-Real.pi / Δ) (Real.pi / Δ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_row (t₁ : ℕ) : IntervalIntegrable
      (fun ω : ℝ ↦ ∑ t₂ ∈ Finset.range n,
        h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ))
      volume (-Real.pi / Δ) (Real.pi / Δ) := by
    simpa only [one_mul, Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.range n) fun t₂ _ ↦ hint_col t₁ t₂).const_mul 1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun t₁ _ ↦ hint_row t₁]
  have hinner (t₁ : ℕ) :
      (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ),
          ∑ t₂ ∈ Finset.range n, h t₁ * h t₂ * Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) =
        ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * if ((t₁ : ℤ) - (t₂ : ℤ)) = 0 then 2 * Real.pi / Δ else 0 := by
    rw [intervalIntegral.integral_finsetSum fun t₂ _ ↦ hint_col t₁ t₂]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hcos : (fun ω : ℝ ↦ Real.cos (ω * ((t₁ : ℝ) - (t₂ : ℝ)) * Δ)) =
        fun ω : ℝ ↦ Real.cos (0 - ω * (((t₁ : ℤ) - (t₂ : ℤ) : ℤ) : ℝ) * Δ) := by
      ext ω; rw [zero_sub, Real.cos_neg]; push_cast; rfl
    rw [hcos, intervalIntegral_cos_phase_sub 0 hΔ ((t₁ : ℤ) - (t₂ : ℤ)), Real.cos_zero, mul_one]
  simp_rw [hinner]
  have hdiag :
      ∑ t₁ ∈ Finset.range n, ∑ t₂ ∈ Finset.range n,
          h t₁ * h t₂ * (if ((t₁ : ℤ) - (t₂ : ℤ)) = 0 then 2 * Real.pi / Δ else 0) =
        (2 * Real.pi / Δ) * ∑ t₁ ∈ Finset.range n, h t₁ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
    rw [Finset.sum_eq_single t₁]
    · simp [sq, mul_comm]
    · intro t₂ _ ht₂; simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
    · intro hnot; exact (hnot ht₁).elim
  rw [hdiag]; field_simp [hΔ0, hpi]

/-- For a unit data taper (`IsUnitTaper n h`) and $\Delta > 0$, the spectral window integrates to
$1$ on $[-\pi/\Delta, \pi/\Delta]$. -/
theorem integral_spectralWindow_of_isUnitTaper {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} {h : ℕ → ℝ}
    (hh : IsUnitTaper n h) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), spectralWindow Δ n h ω) = 1 := by
  rw [integral_spectralWindow hΔ n h, isUnitTaper_iff.mp hh]

/-- For $\Delta > 0$ and $n > 0$, the Fejér kernel $\mathcal{F}_n(\omega)$ integrates to $1$ on
$[-\pi/\Delta, \pi/\Delta]$, derived from `ProbabilityTheory.integral_fejerKernel1D_Icc`. -/
theorem integral_fejerKernel {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 0 < n) :
    (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), fejerKernel Δ n ω) = 1 := by
  rw [show (∫ ω in (-Real.pi / Δ)..(Real.pi / Δ), fejerKernel Δ n ω) =
      ∫ ω in Set.Icc (-Real.pi / Δ) (Real.pi / Δ),
        ProbabilityTheory.fejerKernel1D n Δ ω by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by rw [neg_div]; linarith [div_pos Real.pi_pos hΔ])]]
  exact ProbabilityTheory.integral_fejerKernel1D_Icc hn hΔ

end TapersAndWindows

end Papers.arxiv_2312_13643
