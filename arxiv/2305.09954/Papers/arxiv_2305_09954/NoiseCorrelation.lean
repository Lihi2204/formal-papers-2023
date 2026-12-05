module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2305_09954.MatchedFilter
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Matched-Filter Noise Sample Correlation, Covariance, and Whitening (`arXiv:2305.09954`)

Formalization of matched-filter noise samples, sample correlation coefficients, Gram covariance
matrix `Σ`, proper complex Gaussian noise distribution, strict positive definiteness under
distinct sorted user delays, distributional covariance whitening, and general joint likelihood
non-factorization from Sections III-B and IV-F of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li,
Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with
Partially Uni-Directional Message Passing and Interference Suppression Analysis"*,
`arXiv:2305.09954v1` (`WCL.tex`, CC0 1.0).

## Main declarations

- `Papers.arxiv_2305_09954.shiftedWaveform`, `Papers.arxiv_2305_09954.noiseSample`,
  `Papers.arxiv_2305_09954.noiseCorrEntry`, `Papers.arxiv_2305_09954.noiseCorrMatrixReal`,
  `Papers.arxiv_2305_09954.noiseCorrMatrix`, `Papers.arxiv_2305_09954.noiseCovMatrix`:
  shifted pulse-shaping waveform basis `s(t - l T_s - τ_k)`, matched-filter noise samples
  `n^m_k(l)` (Eq. `\label{noise_sample}`), pairwise correlation entries, real and complex Gram
  correlation matrices `Σ`, and scaled complex noise covariance matrix `σ_n^2 Σ`.
- `Papers.arxiv_2305_09954.noiseCorrEntry_eq_autocorr`,
  `Papers.arxiv_2305_09954.noiseCorrEntry_symm`,
  `Papers.arxiv_2305_09954.noiseCorrEntry_same_filter`,
  `Papers.arxiv_2305_09954.noiseCorrEntry_cross_filter_same_idx`,
  `Papers.arxiv_2305_09954.noiseCorrEntry_cross_filter_next_idx`,
  `Papers.arxiv_2305_09954.noiseCorrEntry_cross_filter_other_idx`: exact correlation formulas in
  terms of `PulseWaveform.autocorr`, intra-filter whiteness, and cross-filter structure.
- `Papers.arxiv_2305_09954.noiseCorrMatrixReal_isSymm`,
  `Papers.arxiv_2305_09954.noiseCorrMatrixReal_posSemidef`,
  `Papers.arxiv_2305_09954.noiseCorrMatrix_posSemidef`,
  `Papers.arxiv_2305_09954.noiseCovMatrix_posSemidef`,
  `Papers.arxiv_2305_09954.noiseCovMatrix_properComplexGaussian`,
  `Papers.arxiv_2305_09954.noiseSample_corrCoeff_eq_noiseCorrEntry`,
  `Papers.arxiv_2305_09954.noiseSample_corrCoeff_cross_filter_same_idx`,
  `Papers.arxiv_2305_09954.noiseSample_corrCoeff_cross_filter_next_idx`,
  `Papers.arxiv_2305_09954.noiseCovMatrix_properComplexGaussian_withDensity`: Gram positive
  semidefiniteness, zero-mean proper complex Gaussian law with covariance `σ_n^2 Σ`, Pearson
  correlation coefficient identities (Eq. `\label{cor_noise_sample}`), and quadratic-form density.
- `Papers.arxiv_2305_09954.noiseCorrMatrixReal_posDef_of_strictMono`,
  `Papers.arxiv_2305_09954.noiseCorrMatrix_posDef`,
  `Papers.arxiv_2305_09954.noiseCovMatrix_posDef`,
  `Papers.arxiv_2305_09954.noiseCorrMatrixReal_whitening`,
  `Papers.arxiv_2305_09954.map_whitening_noiseCovMatrix_properComplexGaussian`,
  `Papers.arxiv_2305_09954.whitenedLinearModel_eq`,
  `Papers.arxiv_2305_09954.rectWaveform_noiseCorrMatrixReal_posDef`,
  `Papers.arxiv_2305_09954.noiseCorrMatrix_det_eq_one_iff`,
  `Papers.arxiv_2305_09954.jointLikelihood_eq_prod_filterLikelihood_at_mean_iff`,
  `Papers.arxiv_2305_09954.jointLikelihood_ne_prod_filterLikelihood_of_crossCorr`,
  `Papers.arxiv_2305_09954.jointLikelihood_ne_prod_filterLikelihood`,
  `Papers.arxiv_2305_09954.noiseCorrelation_concrete_witness`: strict positive definiteness of
  `Σ`, algebraic and distributional whitening, whitened linear mixing model, general likelihood
  factorization vs. cross-filter correlation, and concrete witnesses.

## Source correspondence

- `WCL.tex` (`arXiv:2305.09954v1`):
  - Section III-B (`\label{samcorpro}`, lines
    198–216): `shiftedWaveform`, `noiseSample`, `noiseCorrEntry`, `noiseCorrEntry_eq_autocorr`,
    `noiseCorrEntry_same_filter`, `noiseCorrEntry_cross_filter_same_idx`,
    `noiseCorrEntry_cross_filter_next_idx`, `noiseCorrEntry_cross_filter_other_idx`,
    `noiseSample_corrCoeff_eq_noiseCorrEntry`, `noiseSample_corrCoeff_cross_filter_same_idx`,
    `noiseSample_corrCoeff_cross_filter_next_idx`, `noiseCorrMatrix_det_eq_one_iff`,
    `jointLikelihood_eq_prod_filterLikelihood_at_mean_iff`,
    `jointLikelihood_ne_prod_filterLikelihood_of_crossCorr`,
    `jointLikelihood_ne_prod_filterLikelihood`.
  - Section IV-F (`\label{tot}`, lines 605–611): `noiseCorrMatrixReal`, `noiseCorrMatrix`,
    `noiseCovMatrix`, `noiseCorrMatrixReal_posSemidef`, `noiseCovMatrix_posSemidef`,
    `noiseCovMatrix_properComplexGaussian`, `noiseCorrMatrixReal_posDef_of_strictMono`,
    `noiseCorrMatrixReal_whitening`, `map_whitening_noiseCovMatrix_properComplexGaussian`,
    `whitenedLinearModel_eq`, `rectWaveform_noiseCorrMatrixReal_posDef`,
    `noiseCorrelation_concrete_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2305_09954

/-! ### Shifted waveform basis functions, noise samples, and Gram covariance matrices -/

/-- The shifted pulse-shaping waveform `t ↦ w.s (t - l * T_s - τ_k)` for user delay `τ_k` and
pilot symbol index `l`. -/
def shiftedWaveform {T_s : ℝ} (w : PulseWaveform T_s) (τ_k : ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  w.s (t - (l : ℝ) * T_s - τ_k)

/-- Unfolding lemma for `shiftedWaveform`. -/
theorem shiftedWaveform_def {T_s : ℝ} (w : PulseWaveform T_s) (τ_k : ℝ) (l : ℕ) (t : ℝ) :
    shiftedWaveform w τ_k l t = w.s (t - (l : ℝ) * T_s - τ_k) :=
  rfl

/-- Matched-filter noise sample
`n^m_k(l) = ∫_{l T_s + τ_k}^{(l + 1) T_s + τ_k} n^m(t) s(t - l T_s - τ_k) dt`
(Eq. `\label{noise_sample}`, line 204 of `WCL.tex`). -/
noncomputable def noiseSample {T_s : ℝ} (w : PulseWaveform T_s) (τ_k : ℝ) (l : ℕ)
    (n : ℝ → ℂ) : ℂ :=
  matchedFilterSample w τ_k l n

/-- Unfolding lemma for `noiseSample`. -/
theorem noiseSample_def {T_s : ℝ} (w : PulseWaveform T_s) (τ_k : ℝ) (l : ℕ)
    (n : ℝ → ℂ) :
    noiseSample w τ_k l n = matchedFilterSample w τ_k l n :=
  rfl

/-- Entry `Σ_{(k, l), (k', l')} = ∫ t, s(t - l T_s - τ_k) s(t - l' T_s - τ_{k'}) dt` of the
normalized noise Gram correlation matrix. -/
noncomputable def noiseCorrEntry {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) : ℝ :=
  ∫ t : ℝ, shiftedWaveform w (τ i.1) i.2 t * shiftedWaveform w (τ j.1) j.2 t

/-- Unfolding lemma for `noiseCorrEntry`. -/
theorem noiseCorrEntry_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) :
    noiseCorrEntry w τ i j =
      ∫ t : ℝ, shiftedWaveform w (τ i.1) i.2 t * shiftedWaveform w (τ j.1) j.2 t :=
  rfl

/-- Real-valued normalized noise Gram correlation matrix `Σ` indexed by `(k, l) : Fin K × Fin L_p`.
-/
noncomputable def noiseCorrMatrixReal {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℝ :=
  Matrix.of (noiseCorrEntry w τ)

/-- Unfolding lemma for `noiseCorrMatrixReal`. -/
theorem noiseCorrMatrixReal_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) :
    noiseCorrMatrixReal (L_p := L_p) w τ = Matrix.of (noiseCorrEntry w τ) :=
  rfl

/-- Entrywise evaluation of `noiseCorrMatrixReal`. -/
@[simp, grind =]
theorem noiseCorrMatrixReal_apply {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) :
    noiseCorrMatrixReal w τ i j = noiseCorrEntry w τ i j :=
  rfl

/-- Complex-valued normalized noise correlation matrix `Σ` obtained by embedding
`noiseCorrMatrixReal` into `ℂ`. -/
noncomputable def noiseCorrMatrix {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ :=
  (noiseCorrMatrixReal w τ).map Complex.ofReal

/-- Unfolding lemma for `noiseCorrMatrix`. -/
theorem noiseCorrMatrix_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) :
    noiseCorrMatrix (L_p := L_p) w τ =
      (noiseCorrMatrixReal (L_p := L_p) w τ).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `noiseCorrMatrix`. -/
@[simp, grind =]
theorem noiseCorrMatrix_apply {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) :
    noiseCorrMatrix w τ i j = (noiseCorrEntry w τ i j : ℂ) :=
  rfl

/-- Complex noise covariance matrix `σ_n^2 Σ` for noise variance `σ_sq` and normalized correlation
matrix `Σ`. -/
noncomputable def noiseCovMatrix {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (σ_sq : ℝ) : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ :=
  (σ_sq : ℂ) • noiseCorrMatrix (L_p := L_p) w τ

/-- Unfolding lemma for `noiseCovMatrix`. -/
theorem noiseCovMatrix_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (σ_sq : ℝ) :
    noiseCovMatrix (L_p := L_p) w τ σ_sq = (σ_sq : ℂ) • noiseCorrMatrix (L_p := L_p) w τ :=
  rfl

/-- Entrywise evaluation of `noiseCovMatrix`. -/
@[simp, grind =]
theorem noiseCovMatrix_apply {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (σ_sq : ℝ) (i j : Fin K × Fin L_p) :
    noiseCovMatrix w τ σ_sq i j = (σ_sq : ℂ) * (noiseCorrEntry w τ i j : ℂ) := by
  simp [noiseCovMatrix]

/-! ### Exact correlation formulas -/

/-- Expresses any Gram correlation entry `Σ_{(k, l), (k', l')}` via `w.autocorr`. -/
theorem noiseCorrEntry_eq_autocorr {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) (k' : Fin K) (l' : Fin L_p) :
    noiseCorrEntry w τ (k, l) (k', l') =
      w.autocorr (((l' : ℝ) - (l : ℝ)) * T_s + (τ k' - τ k)) := by
  rw [noiseCorrEntry_def, w.autocorr_eq_integral_univ]
  let c : ℝ := (l : ℝ) * T_s + τ k
  rw [← integral_add_right_eq_self
    (fun t ↦ shiftedWaveform w (τ k) l t * shiftedWaveform w (τ k') l' t) c]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [shiftedWaveform_def, c]
  have h1 : t + ((l : ℝ) * T_s + τ k) - (l : ℝ) * T_s - τ k = t := by ring
  have h2 : t + ((l : ℝ) * T_s + τ k) - (l' : ℝ) * T_s - τ k' =
      t - (((l' : ℝ) - (l : ℝ)) * T_s + (τ k' - τ k)) := by ring
  rw [h1, h2]

/-- Symmetry of the Gram noise correlation entry `Σ_{i, j} = Σ_{j, i}`. -/
theorem noiseCorrEntry_symm {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) :
    noiseCorrEntry w τ i j = noiseCorrEntry w τ j i := by
  rw [noiseCorrEntry_def, noiseCorrEntry_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)

/-- Noise samples from the same matched filter `k` across distinct pilot symbol indices `l ≠ l'`
are uncorrelated, while same-index samples have unit correlation. -/
theorem noiseCorrEntry_same_filter {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (k : Fin K) (l l' : Fin L_p) :
    noiseCorrEntry w τ (k, l) (k, l') = if l = l' then 1 else 0 := by
  rw [noiseCorrEntry_eq_autocorr]
  by_cases hll' : l = l'
  · subst hll'
    simp
  · rw [ite_eq_right hll']
    have hne : (l : ℤ) ≠ (l' : ℤ) := fun h ↦ hll' (Fin.ext (Int.ofNat.inj h))
    have habs : (1 : ℝ) ≤ |(l' : ℝ) - (l : ℝ)| := by
      have hz : (1 : ℤ) ≤ |(l' : ℤ) - (l : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne.symm)
      exact_mod_cast hz
    have hge : T_s ≤ |((l' : ℝ) - (l : ℝ)) * T_s + (τ k - τ k)| := by
      rw [sub_self, add_zero, abs_mul, abs_of_pos w.period_pos]
      nlinarith [w.period_pos]
    exact w.autocorr_eq_zero_of_abs_ge hge

/-- Cross-filter noise correlation at the same pilot index `l` for `Monotone τ` and `k' ≤ k`
with `τ k - τ k' < T_s` equals `ρ_{τ_k - τ_{k'}}`. -/
theorem noiseCorrEntry_cross_filter_same_idx {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (_hτ : Monotone τ) {k k' : Fin K} (_hk : k' ≤ k)
    (_hdiff : τ k - τ k' < T_s) (l : Fin L_p) :
    noiseCorrEntry w τ (k, l) (k', l) = w.autocorr (τ k - τ k') := by
  rw [noiseCorrEntry_eq_autocorr, sub_self, zero_mul, zero_add,
    show τ k' - τ k = -(τ k - τ k') by ring, w.autocorr_neg]

/-- Cross-filter noise correlation at adjacent pilot indices `l' = l + 1` for `Monotone τ` and
`k' < k` with `τ k - τ k' < T_s` equals `ρ_{T_s - (τ_k - τ_{k'})}`. -/
theorem noiseCorrEntry_cross_filter_next_idx {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (_hτ : Monotone τ) {k k' : Fin K} (_hk : k' < k)
    (_hdiff : τ k - τ k' < T_s) {l l' : Fin L_p} (hl : (l' : ℕ) = (l : ℕ) + 1) :
    noiseCorrEntry w τ (k, l) (k', l') = w.autocorr (T_s - (τ k - τ k')) := by
  have hl' : (l' : ℝ) = (l : ℝ) + 1 := by exact_mod_cast hl
  rw [noiseCorrEntry_eq_autocorr, hl']
  congr 1
  ring

/-- Cross-filter noise correlation vanishes for `Monotone τ`, `k' < k`, and `τ k - τ k' < T_s`
whenever `l' ≠ l` and `l' ≠ l + 1`. -/
theorem noiseCorrEntry_cross_filter_other_idx {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (hτ : Monotone τ) {k k' : Fin K} (hk : k' < k)
    (hdiff : τ k - τ k' < T_s) {l l' : Fin L_p} (hl0 : (l' : ℤ) ≠ (l : ℤ))
    (hl1 : (l' : ℤ) ≠ (l : ℤ) + 1) :
    noiseCorrEntry w τ (k, l) (k', l') = 0 := by
  rw [noiseCorrEntry_eq_autocorr]
  refine w.autocorr_eq_zero_of_abs_ge ?_
  have hτ_le : τ k' ≤ τ k := hτ hk.le
  set m : ℤ := (l' : ℤ) - (l : ℤ)
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hl0
  have hm1 : m ≠ 1 := by omega
  have hcast : ((l' : ℝ) - (l : ℝ)) * T_s + (τ k' - τ k) =
      (m : ℝ) * T_s - (τ k - τ k') := by
    have hm : (m : ℝ) = (l' : ℝ) - (l : ℝ) := by push_cast [m]; rfl
    rw [hm]
    ring
  rw [hcast]
  rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
  · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have hle_neg : (m : ℝ) * T_s - (τ k - τ k') ≤ -T_s := by
      nlinarith [w.period_pos]
    exact le_trans (by linarith) (neg_le_abs _)
  · have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hge_pos : T_s ≤ (m : ℝ) * T_s - (τ k - τ k') := by
      nlinarith [w.period_pos]
    exact le_trans hge_pos (le_abs_self _)

/-! ### Gram positive semidefiniteness and proper complex Gaussian noise law -/

private lemma integrable_sq_shiftedWaveform {T_s : ℝ} (w : PulseWaveform T_s)
    (τ_k : ℝ) (l : ℕ) :
    Integrable (fun t ↦ (shiftedWaveform w τ_k l t) ^ 2) := by
  have heq : (fun t ↦ (shiftedWaveform w τ_k l t) ^ 2) =
      fun t ↦ (w.s (t - ((l : ℝ) * T_s + τ_k))) ^ 2 := by
    ext t; simp only [shiftedWaveform_def, sub_sub]
  rw [heq]
  exact (measurePreserving_sub_right volume ((l : ℝ) * T_s + τ_k)).integrable_comp_emb
    (MeasurableEquiv.subRight _).measurableEmbedding |>.mpr
    (Integrable.of_integral_ne_zero (by rw [w.integral_sq_univ]; exact one_ne_zero))

private lemma integrable_mul_shiftedWaveform {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (i j : Fin K × Fin L_p) :
    Integrable (fun t ↦ shiftedWaveform w (τ i.1) i.2 t * shiftedWaveform w (τ j.1) j.2 t) := by
  have hdom : Integrable (fun t ↦
      ((shiftedWaveform w (τ i.1) i.2 t) ^ 2 + (shiftedWaveform w (τ j.1) j.2 t) ^ 2) / 2) :=
    ((integrable_sq_shiftedWaveform w (τ i.1) i.2).add
      (integrable_sq_shiftedWaveform w (τ j.1) j.2)).div_const 2
  refine Integrable.mono' hdom
    (((w.measurable.comp ((measurable_id.sub_const _).sub_const _)).mul
      (w.measurable.comp ((measurable_id.sub_const _).sub_const _))).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (shiftedWaveform w (τ i.1) i.2 t - shiftedWaveform w (τ j.1) j.2 t),
      sq_nonneg (shiftedWaveform w (τ i.1) i.2 t + shiftedWaveform w (τ j.1) j.2 t)]

private lemma sq_sum_shiftedWaveform_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (x : Fin K × Fin L_p → ℝ) :
    (fun t ↦ (∑ i, x i * shiftedWaveform w (τ i.1) i.2 t) ^ 2) =
      fun t ↦ ∑ i, ∑ j, (x i * x j) *
        (shiftedWaveform w (τ i.1) i.2 t * shiftedWaveform w (τ j.1) j.2 t) := by
  ext t
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_sq_sum_shiftedWaveform {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (x : Fin K × Fin L_p → ℝ) :
    Integrable (fun t ↦ (∑ i, x i * shiftedWaveform w (τ i.1) i.2 t) ^ 2) := by
  rw [sq_sum_shiftedWaveform_eq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_shiftedWaveform w τ i j).const_mul (x i * x j)

private lemma dotProduct_mulVec_noiseCorrMatrixReal {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (x : Fin K × Fin L_p → ℝ) :
    x ⬝ᵥ (noiseCorrMatrixReal w τ *ᵥ x) =
      ∫ t, (∑ i, x i * shiftedWaveform w (τ i.1) i.2 t) ^ 2 := by
  rw [sq_sum_shiftedWaveform_eq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_mul_shiftedWaveform w τ i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, noiseCorrMatrixReal_apply, noiseCorrEntry_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_mul_shiftedWaveform w τ i j).const_mul (x i * x j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring

/-- Symmetry of the real normalized noise correlation matrix `Σ`. -/
theorem noiseCorrMatrixReal_isSymm {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) :
    (noiseCorrMatrixReal (L_p := L_p) w τ).IsSymm := by
  ext i j
  simp [noiseCorrEntry_symm]

/-- Positive semidefiniteness of the real normalized noise Gram correlation matrix `Σ`. -/
theorem noiseCorrMatrixReal_posSemidef {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) :
    (noiseCorrMatrixReal (L_p := L_p) w τ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨noiseCorrMatrixReal_isSymm w τ, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_noiseCorrMatrixReal]
  exact integral_nonneg fun t ↦ sq_nonneg _

private lemma re_star_dotProduct_map_ofReal_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (A *ᵥ (fun i ↦ (z i).re)) +
      (fun i ↦ (z i).im) ⬝ᵥ (A *ᵥ (fun i ↦ (z i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, sub_zero, zero_mul, add_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_map_ofReal {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hHerm : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    simpa [Matrix.IsHermitian] using congrArg Complex.ofReal (hA.isHermitian.apply i j)
  refine .of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  rw [Complex.nonneg_iff, re_star_dotProduct_map_ofReal_mulVec]
  exact ⟨add_nonneg (hA.dotProduct_mulVec_nonneg _) (hA.dotProduct_mulVec_nonneg _),
    (Complex.conj_eq_iff_im.mp (hHerm.star_dotProduct_mulVec_comm z z)).symm⟩

private lemma posDef_map_ofReal {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : (A.map Complex.ofReal).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  refine (posSemidef_map_ofReal hA.posSemidef).posDef_iff_det_ne_zero.mpr ?_
  have hdet : (A.map Complex.ofReal).det = (A.det : ℂ) := by
    simpa using (RingHom.map_det (algebraMap ℝ ℂ) A).symm
  rw [hdet]
  exact Complex.ofReal_ne_zero.mpr hA.det_pos.ne'

/-- Positive semidefiniteness of the complex normalized noise correlation matrix `Σ`. -/
theorem noiseCorrMatrix_posSemidef {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) :
    (noiseCorrMatrix (L_p := L_p) w τ).PosSemidef :=
  posSemidef_map_ofReal (noiseCorrMatrixReal_posSemidef w τ)

/-- Positive semidefiniteness of the complex noise covariance matrix `σ_n^2 Σ` for `0 ≤ σ_sq`. -/
theorem noiseCovMatrix_posSemidef {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (noiseCovMatrix (L_p := L_p) w τ σ_sq).PosSemidef := by
  rw [noiseCovMatrix_def]
  exact (noiseCorrMatrix_posSemidef w τ).smul (by exact_mod_cast hσ)

/-- For `0 ≤ σ_sq`, the proper complex Gaussian law with mean `0` and covariance
`noiseCovMatrix w τ σ_sq` has zero mean and complex covariance `σ_sq * Σ_{i, j}`. -/
theorem noiseCovMatrix_properComplexGaussian {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (∫ z : Fin K × Fin L_p → ℂ, z
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (noiseCovMatrix w τ σ_sq) = 0) ∧
    (∀ i j : Fin K × Fin L_p,
      ∫ z : Fin K × Fin L_p → ℂ, z i * star (z j)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (noiseCovMatrix w τ σ_sq) =
        (σ_sq : ℂ) * (noiseCorrEntry w τ i j : ℂ)) := by
  refine ⟨TauCeti.Probability.integral_id_properComplexGaussianMeasure 0 _, fun i j ↦ ?_⟩
  have hcov := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix_posSemidef w τ hσ) i j
  simpa using hcov

/-! ### Strict positive definiteness and covariance whitening -/

private lemma startTime_strictMono_lex {K L_p : ℕ} {T_s : ℝ} (hT : 0 < T_s)
    (τ : Fin K → ℝ) (hτ_mono : StrictMono τ)
    (hτ_diff : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    {k k' : Fin K} {l l' : Fin L_p} (hlex : l < l' ∨ (l = l' ∧ k < k')) :
    (l : ℝ) * T_s + τ k < (l' : ℝ) * T_s + τ k' := by
  rcases hlex with hll' | ⟨rfl, hkk'⟩
  · have hl_le : (l : ℝ) + 1 ≤ (l' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hll'
    have hdiff : τ k - τ k' < T_s := (abs_lt.mp (hτ_diff k k')).2
    nlinarith
  · linarith [hτ_mono hkk']

private lemma lexRank_lt_iff {K L_p : ℕ} (k k' : Fin K) (l l' : Fin L_p) :
    (l' : ℕ) * K + (k' : ℕ) < (l : ℕ) * K + (k : ℕ) ↔ l' < l ∨ (l' = l ∧ k' < k) := by
  constructor
  · intro h
    rcases lt_trichotomy l' l with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · have hle : (l : ℕ) + 1 ≤ (l' : ℕ) := Nat.succ_le_of_lt hgt
      nlinarith [k.isLt, k'.isLt]
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have hle : (l' : ℕ) + 1 ≤ (l : ℕ) := Nat.succ_le_of_lt hlt
      nlinarith [k.isLt, k'.isLt]
    · omega

private lemma ae_sum_eq_zero_implies_zero {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (hτ_mono : StrictMono τ)
    (hτ_diff : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (hw_pos : ∀ t ∈ Set.Ioo 0 T_s, 0 < w.s t) (x : Fin K × Fin L_p → ℝ)
    (hae : ∀ᵐ t ∂volume, ∑ i : Fin K × Fin L_p, x i * shiftedWaveform w (τ i.1) i.2 t = 0) :
    ∀ r : ℕ, ∀ (l : Fin L_p) (k : Fin K), (l : ℕ) * K + (k : ℕ) = r → x (k, l) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro l k hr
    let a : Fin K → Fin L_p → ℝ := fun k' l' ↦ (l' : ℝ) * T_s + τ k'
    let above : Finset (Fin L_p × Fin K) :=
      Finset.univ.filter fun p : Fin L_p × Fin K ↦ l < p.1 ∨ (l = p.1 ∧ k < p.2)
    let U : Finset ℝ := insert (a k l + T_s) (above.image fun p ↦ a p.2 p.1)
    let b : ℝ := U.min' (Finset.insert_nonempty _ _)
    have hab : a k l < b := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy_img
      · linarith [w.period_pos]
      · obtain ⟨⟨l', k'⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hy_img
        exact startTime_strictMono_lex w.period_pos τ hτ_mono hτ_diff
          (Finset.mem_filter.mp hp_mem).2
    have hb_le_end : b ≤ a k l + T_s := Finset.min'_le U _ (Finset.mem_insert_self _ _)
    have hb_le_above : ∀ (l' : Fin L_p) (k' : Fin K),
        l < l' ∨ (l = l' ∧ k < k') → b ≤ a k' l' := fun l' k' hlex ↦
      Finset.min'_le U _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(l', k'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlex⟩, rfl⟩))
    have hvol_ne : volume (Set.Ioo (a k l) b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
    have hne_bot : (ae ((volume : Measure ℝ).restrict (Set.Ioo (a k l) b))).NeBot := by
      rw [ae_neBot]
      simpa using hvol_ne
    obtain ⟨t, ht_sum, ht_mem⟩ :=
      @Filter.Eventually.exists _ _ _ hne_bot
        ((ae_restrict_of_ae hae).and (ae_restrict_mem measurableSet_Ioo))
    have hsum_single :
        ∑ i : Fin K × Fin L_p, x i * shiftedWaveform w (τ i.1) i.2 t =
          x (k, l) * shiftedWaveform w (τ k) l t := by
      refine Finset.sum_eq_single (k, l) (fun ⟨k', l'⟩ _ hne ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
      rcases lt_trichotomy ((l' : ℕ) * K + (k' : ℕ)) ((l : ℕ) * K + (k : ℕ)) with
        hlt | heq | hgt
      · rw [ih _ (hr ▸ hlt) l' k' rfl, zero_mul]
      · exfalso
        have hl_eq : l' = l := by
          rcases lt_trichotomy l' l with h1 | h2 | h3
          · have := (lexRank_lt_iff k k' l l').mpr (Or.inl h1); omega
          · exact h2
          · have := (lexRank_lt_iff k' k l' l).mpr (Or.inl h3); omega
        subst hl_eq
        exact hne (Prod.ext (Fin.ext (Nat.add_left_cancel heq)) rfl)
      · have hlex : l < l' ∨ (l = l' ∧ k < k') := (lexRank_lt_iff k' k l' l).mp hgt
        have ht_lt : t < a k' l' := lt_of_lt_of_le ht_mem.2 (hb_le_above l' k' hlex)
        rw [shiftedWaveform_def, w.s_eq_zero_of_lt (by linarith), mul_zero]
    rw [hsum_single] at ht_sum
    have hb_end : t < a k l + T_s := lt_of_lt_of_le ht_mem.2 hb_le_end
    have hpos : 0 < shiftedWaveform w (τ k) l t :=
      hw_pos _ ⟨by linarith [ht_mem.1], by linarith⟩
    exact (mul_eq_zero.mp ht_sum).resolve_right hpos.ne'

/-- Strict positive definiteness of `noiseCorrMatrixReal w τ` when user delays are strictly
increasing (`StrictMono τ`), pairwise separated by less than `T_s`, and `w.s` is strictly positive
on `(0, T_s)`. -/
theorem noiseCorrMatrixReal_posDef_of_strictMono {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (hτ_mono : StrictMono τ)
    (hτ_diff : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (hw_pos : ∀ t ∈ Set.Ioo 0 T_s, 0 < w.s t) :
    (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨noiseCorrMatrixReal_isSymm w τ, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hnonneg : 0 ≤ x ⬝ᵥ (noiseCorrMatrixReal w τ *ᵥ x) :=
    (noiseCorrMatrixReal_posSemidef w τ).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun heq ↦ hx ?_
  have hint0 : ∫ t, (∑ i, x i * shiftedWaveform w (τ i.1) i.2 t) ^ 2 = 0 := by
    rw [← dotProduct_mulVec_noiseCorrMatrixReal, ← heq]
  have hae_sq : ∀ᵐ t ∂volume, (∑ i, x i * shiftedWaveform w (τ i.1) i.2 t) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_sq_sum_shiftedWaveform w τ x)).mp hint0
  have hae : ∀ᵐ t ∂volume, ∑ i, x i * shiftedWaveform w (τ i.1) i.2 t = 0 :=
    hae_sq.mono fun t ht ↦ sq_eq_zero_iff.mp ht
  ext ⟨k, l⟩
  exact ae_sum_eq_zero_implies_zero w τ hτ_mono hτ_diff hw_pos x hae _ l k rfl

/-- Strict positive definiteness of the complex normalized noise correlation matrix `Σ` whenever
`noiseCorrMatrixReal w τ` is positive definite. -/
theorem noiseCorrMatrix_posDef {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    (noiseCorrMatrix (L_p := L_p) w τ).PosDef :=
  posDef_map_ofReal hPos

/-- Strict positive definiteness of the complex noise covariance matrix `σ_n^2 Σ` when `0 < σ_sq`
and `noiseCorrMatrixReal w τ` is positive definite. -/
theorem noiseCovMatrix_posDef {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    (noiseCovMatrix (L_p := L_p) w τ σ_sq).PosDef := by
  rw [noiseCovMatrix_def]
  exact (noiseCorrMatrix_posDef w τ hPos).smul (by exact_mod_cast hσ)

/-- When `0 < σ_sq` and `noiseCorrMatrixReal w τ` is positive definite, the proper complex
Gaussian noise law has density `properComplexGaussianPDF 0 (noiseCovMatrix w τ σ_sq)` with
respect to Lebesgue volume. -/
theorem noiseCovMatrix_properComplexGaussian_withDensity {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin L_p → ℂ)
        (noiseCovMatrix w τ σ_sq) =
      volume.withDensity
        (TauCeti.Probability.properComplexGaussianPDF 0 (noiseCovMatrix w τ σ_sq)) :=
  TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0
    (noiseCovMatrix_posDef w τ hσ hPos)

/-- When `noiseCorrMatrixReal w τ` is positive definite, `Matrix.posDefInvSqrt` gives a valid
whitening matrix (`W * Σ * Wᵀ = 1`). -/
theorem noiseCorrMatrixReal_whitening {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    Matrix.IsWhiteningMatrix (noiseCorrMatrixReal (L_p := L_p) w τ)
      (Matrix.posDefInvSqrt (noiseCorrMatrixReal (L_p := L_p) w τ)) := by
  rw [hPos.isWhiteningMatrix_iff_transpose_mul_self_eq_inv,
    hPos.isSymm_posDefInvSqrt.eq, hPos.posDefInvSqrt_mul_self]

/-- Strict positive definiteness of the real noise correlation matrix for the rectangular
pulse-shaping waveform `rectWaveform T_s hT` under strictly ordered user delays within `T_s`. -/
theorem rectWaveform_noiseCorrMatrixReal_posDef {K L_p : ℕ} {T_s : ℝ}
    (hT : 0 < T_s) (τ : Fin K → ℝ) (hτ_mono : StrictMono τ)
    (hτ_diff : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s) :
    (noiseCorrMatrixReal (L_p := L_p) (rectWaveform T_s hT) τ).PosDef := by
  refine noiseCorrMatrixReal_posDef_of_strictMono (rectWaveform T_s hT) τ hτ_mono hτ_diff
    fun t ht ↦ ?_
  rw [rectWaveform_s, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Set.Ioo_subset_Icc_self ht)))]
  positivity

/-- Normalized Pearson correlation coefficient identity for matched-filter noise samples
(Eq. `\label{cor_noise_sample}`, lines 209–213 of `WCL.tex`): for `0 < σ_sq`, under
`P = properComplexGaussianMeasure 0 (noiseCovMatrix w τ σ_sq)`, the centered correlation
`E[(n_i - E[n_i]) conj(n_j - E[n_j])] / sqrt(Var(n_i) Var(n_j))` equals `noiseCorrEntry w τ i j`. -/
theorem noiseSample_corrCoeff_eq_noiseCorrEntry {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (i j : Fin K × Fin L_p) :
    let P := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix w τ σ_sq)
    (∫ z, (z i - ∫ w', w' i ∂P) * star (z j - ∫ w', w' j ∂P) ∂P) /
      ((Real.sqrt ((∫ z, ‖z i - ∫ w', w' i ∂P‖ ^ 2 ∂P) *
        (∫ z, ‖z j - ∫ w', w' j ∂P‖ ^ 2 ∂P)) : ℝ) : ℂ) =
      (noiseCorrEntry w τ i j : ℂ) := by
  intro P
  have hpsd := noiseCovMatrix_posSemidef (L_p := L_p) w τ hσ.le
  have hint_id : Integrable (fun z : Fin K × Fin L_p → ℂ ↦ z) P :=
    integrable_pi_iff.mpr fun idx ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
        (noiseCovMatrix w τ σ_sq) idx 1 ENNReal.one_ne_top).integrable le_rfl
  have hmean : ∀ idx : Fin K × Fin L_p, ∫ w', w' idx ∂P = 0 := by
    intro idx
    have hcomm := (ContinuousLinearMap.proj (R := ℂ) idx).integral_comp_comm hint_id
    dsimp only [ContinuousLinearMap.proj_apply] at hcomm
    rw [hcomm, TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    rfl
  have hvar : ∀ idx : Fin K × Fin L_p, ∫ z, ‖z idx - (0 : ℂ)‖ ^ 2 ∂P = σ_sq := by
    intro idx
    have hv := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin K × Fin L_p → ℂ) hpsd idx
    simpa [noiseCovMatrix_apply, noiseCorrEntry_same_filter w τ idx.1 idx.2 idx.2] using hv
  rw [hmean i, hmean j, hvar i, hvar j, Real.sqrt_mul_self hσ.le]
  have hnum := (noiseCovMatrix_properComplexGaussian w τ hσ.le).2 i j
  simp only [sub_zero]
  rw [hnum, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hσ.ne')]

/-- Direct cross-filter Pearson correlation coefficient at the same pilot index `l` for
`Monotone τ` and `k' ≤ k` with `τ k - τ k' < T_s` (Eq. `\label{cor_noise_sample}`, line 211). -/
theorem noiseSample_corrCoeff_cross_filter_same_idx {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (hτ : Monotone τ)
    {k k' : Fin K} (hk : k' ≤ k) (hdiff : τ k - τ k' < T_s) (l : Fin L_p)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let P := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix w τ σ_sq)
    (∫ z, (z (k, l) - ∫ w', w' (k, l) ∂P) * star (z (k', l) - ∫ w', w' (k', l) ∂P) ∂P) /
      ((Real.sqrt ((∫ z, ‖z (k, l) - ∫ w', w' (k, l) ∂P‖ ^ 2 ∂P) *
        (∫ z, ‖z (k', l) - ∫ w', w' (k', l) ∂P‖ ^ 2 ∂P)) : ℝ) : ℂ) =
      (w.autocorr (τ k - τ k') : ℂ) := by
  intro P
  rw [noiseSample_corrCoeff_eq_noiseCorrEntry w τ hσ (k, l) (k', l),
    noiseCorrEntry_cross_filter_same_idx w τ hτ hk hdiff l]

/-- Direct cross-filter Pearson correlation coefficient at adjacent pilot indices `l' = l + 1` for
`Monotone τ` and `k' < k` with `τ k - τ k' < T_s` (Eq. `\label{cor_noise_sample}`, line 212). -/
theorem noiseSample_corrCoeff_cross_filter_next_idx {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (hτ : Monotone τ)
    {k k' : Fin K} (hk : k' < k) (hdiff : τ k - τ k' < T_s)
    {l l' : Fin L_p} (hl : (l' : ℕ) = (l : ℕ) + 1)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let P := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix w τ σ_sq)
    (∫ z, (z (k, l) - ∫ w', w' (k, l) ∂P) * star (z (k', l') - ∫ w', w' (k', l') ∂P) ∂P) /
      ((Real.sqrt ((∫ z, ‖z (k, l) - ∫ w', w' (k, l) ∂P‖ ^ 2 ∂P) *
        (∫ z, ‖z (k', l') - ∫ w', w' (k', l') ∂P‖ ^ 2 ∂P)) : ℝ) : ℂ) =
      (w.autocorr (T_s - (τ k - τ k')) : ℂ) := by
  intro P
  rw [noiseSample_corrCoeff_eq_noiseCorrEntry w τ hσ (k, l) (k', l'),
    noiseCorrEntry_cross_filter_next_idx w τ hτ hk hdiff hl]

/-- Distributional noise whitening (`WCL.tex`, Section IV-F, line 609, `UAMP-SBL-Whitening`):
pushing forward `properComplexGaussianMeasure 0 (noiseCovMatrix w τ σ_sq)` under `z ↦ W *ᵥ z`
for `W = (Matrix.posDefInvSqrt (noiseCorrMatrixReal w τ)).map Complex.ofReal` yields the isotropic
white proper complex Gaussian law with covariance `σ_sq • 1`. -/
theorem map_whitening_noiseCovMatrix_properComplexGaussian {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    let W : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ :=
      (Matrix.posDefInvSqrt (noiseCorrMatrixReal (L_p := L_p) w τ)).map Complex.ofReal
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix w τ σ_sq)).map (fun z ↦ W *ᵥ z) =
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin L_p → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ)) := by
  intro W
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin K × Fin L_p → ℂ) (noiseCovMatrix_posSemidef (L_p := L_p) w τ hσ) W 0
  simp only [add_zero, Matrix.mulVec_zero] at haff
  rw [haff]
  congr 1
  let W_R := Matrix.posDefInvSqrt (noiseCorrMatrixReal (L_p := L_p) w τ)
  let S_R := noiseCorrMatrixReal (L_p := L_p) w τ
  have hWhiten : W_R * S_R * W_Rᵀ = 1 := noiseCorrMatrixReal_whitening w τ hPos
  have hW_conj : Wᴴ = W_Rᵀ.map Complex.ofReal := by
    ext i j
    simp [W, W_R]
  have hprod : W * noiseCorrMatrix (L_p := L_p) w τ * Wᴴ = 1 := by
    rw [hW_conj, noiseCorrMatrix_def]
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hWhiten i) j)
    by_cases hij_eq : i = j <;>
      simpa [W, W_R, S_R, Matrix.mul_apply, Matrix.one_apply, hij_eq] using hij
  rw [noiseCovMatrix_def, Matrix.mul_smul, Matrix.smul_mul, hprod]

/-- Left-multiplying the stacked linear mixing model `Ȳ = P̄ H + N̄` (Eq. 36) by a whitening
matrix `W` yields `W Ȳ = (W P̄) H + W N̄` (`WCL.tex`, Section IV-F, line 609). -/
theorem whitenedLinearModel_eq {K M L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (Y N : Fin M → Fin K → Fin L_p → ℂ) (H : Matrix (Fin K) (Fin M) ℂ)
    (W : Matrix (Fin K × Fin L_p) (Fin K × Fin L_p) ℂ)
    (hModel : stackedBlockMatrix Y = stackedPilotMatrix w p τ * H + stackedBlockMatrix N) :
    W * stackedBlockMatrix Y = (W * stackedPilotMatrix w p τ) * H + W * stackedBlockMatrix N := by
  rw [hModel, Matrix.mul_add, Matrix.mul_assoc]

/-- Determinant characterization of cross-filter independence: when `noiseCorrMatrixReal w τ` is
positive definite, `det Σ = 1` holds if and only if all cross-filter noise correlation entries
`Σ_{(k, l), (k', l')}` (`k ≠ k'`) vanish (`WCL.tex`, Section III-B, line 215). -/
theorem noiseCorrMatrix_det_eq_one_iff {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef) :
    (noiseCorrMatrix (L_p := L_p) w τ).det = 1 ↔
      ∀ i j : Fin K × Fin L_p, i.1 ≠ j.1 → noiseCorrEntry w τ i j = 0 := by
  have hdet := Matrix.PosDef.det_eq_prod_submatrix_iff
    (Prod.fst : Fin K × Fin L_p → Fin K) (noiseCorrMatrix_posDef w τ hPos)
  have hprod :
      (∏ k : Fin K, ((noiseCorrMatrix (L_p := L_p) w τ).submatrix
        (fun x : {i : Fin K × Fin L_p // i.1 = k} ↦ x.1)
        (fun x : {i : Fin K × Fin L_p // i.1 = k} ↦ x.1)).det) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    suffices hblk : ((noiseCorrMatrix (L_p := L_p) w τ).submatrix
        (fun x : {i : Fin K × Fin L_p // i.1 = k} ↦ x.1)
        (fun x : {i : Fin K × Fin L_p // i.1 = k} ↦ x.1)) = 1 by rw [hblk, Matrix.det_one]
    ext a b
    simp only [Matrix.submatrix_apply, noiseCorrMatrix_apply, Matrix.one_apply]
    rw [show a.1 = (k, a.1.2) from Prod.ext a.2 rfl, show b.1 = (k, b.1.2) from Prod.ext b.2 rfl,
      noiseCorrEntry_same_filter]
    by_cases hll : a.1.2 = b.1.2
    · simp [(Subtype.ext (Prod.ext (a.2.trans b.2.symm) hll) : a = b)]
    · rw [ite_eq_right hll, Complex.ofReal_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hll (congrArg (fun x ↦ x.1.2) h))).symm
  rw [← hprod]
  refine hdet.trans ⟨fun h i j hij ↦ Complex.ofReal_eq_zero.mp (h i j hij), fun h i j hij ↦ ?_⟩
  simp [h i j hij]

/-- Exact characterization of joint likelihood factorization at the conditional mean
`y k l = ∑ k', Pbar k l k' * h k'` (`WCL.tex`, Section III-B, line 215): the joint proper complex
Gaussian likelihood equals the product of per-filter marginal likelihoods if and only if all
cross-filter noise correlation entries vanish. -/
theorem jointLikelihood_eq_prod_filterLikelihood_at_mean_iff {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ) (h : Fin K → ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    let y : Fin K → Fin L_p → ℂ := fun k l ↦ ∑ k' : Fin K, Pbar k l k' * h k'
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun kl ↦ y kl.1 kl.2) (noiseCovMatrix w τ lam⁻¹) (fun kl ↦ y kl.1 kl.2) =
      ∏ k : Fin K, TauCeti.Probability.properComplexGaussianPDFReal
        (y k) ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)) (y k) ↔
      ∀ i j : Fin K × Fin L_p, i.1 ≠ j.1 → noiseCorrEntry w τ i j = 0 := by
  intro y
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hposC : (noiseCorrMatrix (L_p := L_p) w τ).PosDef := noiseCorrMatrix_posDef w τ hPos
  have hcov_pos : (noiseCovMatrix (L_p := L_p) w τ lam⁻¹).PosDef :=
    noiseCovMatrix_posDef w τ hinv_pos hPos
  have hiso_pos : ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hinv_pos)
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hcov_pos,
    ← noiseCorrMatrix_det_eq_one_iff w τ hPos]
  simp_rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hiso_pos]
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re, neg_zero,
    Real.exp_zero, noiseCovMatrix_def, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ, one_div,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hden_rhs : (Real.pi ^ L_p * (lam⁻¹) ^ L_p)⁻¹ ^ K =
      (Real.pi ^ (K * L_p) * (lam⁻¹) ^ (K * L_p))⁻¹ := by
    rw [inv_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm L_p K]
  rw [hden_rhs, inv_inj, mul_eq_mul_left_iff, or_iff_left (pow_ne_zero _ Real.pi_ne_zero)]
  have hlam_ne : (lam⁻¹) ^ (K * L_p) ≠ 0 := pow_ne_zero _ hinv_pos.ne'
  rw [show (lam⁻¹) ^ (K * L_p) * (noiseCorrMatrix (L_p := L_p) w τ).det.re =
      (lam⁻¹) ^ (K * L_p) ↔ (noiseCorrMatrix (L_p := L_p) w τ).det.re = 1 from
    ⟨fun h ↦ mul_left_cancel₀ hlam_ne (h.trans (mul_one _).symm), fun h ↦ by rw [h, mul_one]⟩]
  have him : (noiseCorrMatrix (L_p := L_p) w τ).det.im = 0 :=
    (Complex.pos_iff.mp hposC.det_pos).2.symm
  exact ⟨fun hre ↦ Complex.ext hre him, fun h1 ↦ by rw [h1, Complex.one_re]⟩

/-- General non-factorization of the joint multi-filter likelihood whenever
`noiseCorrMatrixReal w τ` is positive definite and at least one cross-filter correlation entry
is nonzero (`WCL.tex`, Section III-B, line 215). -/
theorem jointLikelihood_ne_prod_filterLikelihood_of_crossCorr {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ)
    (hPos : (noiseCorrMatrixReal (L_p := L_p) w τ).PosDef)
    (hCross : ∃ i j : Fin K × Fin L_p, i.1 ≠ j.1 ∧ noiseCorrEntry w τ i j ≠ 0)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ) (h : Fin K → ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    let y : Fin K → Fin L_p → ℂ := fun k l ↦ ∑ k' : Fin K, Pbar k l k' * h k'
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun kl ↦ y kl.1 kl.2) (noiseCovMatrix w τ lam⁻¹) (fun kl ↦ y kl.1 kl.2) ≠
      ∏ k : Fin K, TauCeti.Probability.properComplexGaussianPDFReal
        (y k) ((lam⁻¹ : ℂ) • (1 : Matrix (Fin L_p) (Fin L_p) ℂ)) (y k) := by
  intro y heq
  obtain ⟨i, j, hij, hne⟩ := hCross
  exact hne
    ((jointLikelihood_eq_prod_filterLikelihood_at_mean_iff w τ hPos Pbar h hlam).mp heq i j hij)

/-- Non-factorization of the joint multi-filter likelihood under asynchronous cross-filter noise
correlation (`WCL.tex`, Section III-B, line 215): for `rectWaveform 1 one_pos`, `K = 2` users,
`L_p = 1` pilot, and strictly monotone delays `τ = ![0, 1 / 2]` within `[0, 1)`, the joint noise
density `p(Y^m | h^m, λ)` does not equal the product `∏_k p(y^m_k | h^m, λ)` of per-filter marginal
densities. -/
theorem jointLikelihood_ne_prod_filterLikelihood :
    let w := rectWaveform 1 one_pos
    let τ : Fin 2 → ℝ := ![0, 1 / 2]
    StrictMono τ ∧
      (∀ k₁ k₂ : Fin 2, |τ k₁ - τ k₂| < 1) ∧
      (noiseCorrMatrixReal (L_p := 1) w τ).PosDef ∧
      TauCeti.Probability.properComplexGaussianPDFReal
          (0 : Fin 2 × Fin 1 → ℂ) (noiseCovMatrix w τ 1) 0 ≠
        ∏ _k : Fin 2, TauCeti.Probability.properComplexGaussianPDFReal
          (0 : Fin 1 → ℂ) 1 0 := by
  intro w τ
  have hmono : StrictMono τ := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [τ]
  have hdiff : ∀ k₁ k₂ : Fin 2, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hposR : (noiseCorrMatrixReal (L_p := 1) w τ).PosDef :=
    rectWaveform_noiseCorrMatrixReal_posDef one_pos τ hmono hdiff
  have hcross : noiseCorrEntry (L_p := 1) w τ (1, 0) (0, 0) ≠ 0 := by
    rw [noiseCorrEntry_cross_filter_same_idx w τ hmono.monotone (by decide : (0 : Fin 2) ≤ 1)
      (by simp [τ]; norm_num) 0, show τ 1 - τ 0 = 1 / 2 by simp [τ],
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hmono, hdiff, hposR, ?_⟩
  have hnonfac := jointLikelihood_ne_prod_filterLikelihood_of_crossCorr w τ hposR
    ⟨(1, 0), (0, 0), by decide, hcross⟩ (fun _ _ _ ↦ 0) (0 : Fin 2 → ℂ) one_pos
  dsimp only at hnonfac
  simp only [zero_mul, Finset.sum_const_zero, inv_one, Complex.ofReal_one, one_smul] at hnonfac
  exact hnonfac

/-- Unconditional non-degenerate concrete witness (`K = 3`, `L_p = 2`, `τ = ![0, 1/3, 2/3]`,
`σ_sq = 1/2` on `rectWaveform 1 one_pos`) verifying strict positive definiteness of `Σ`,
whitening matrix validity, cross-filter Pearson correlation coefficients `2 / 3` and `1 / 3`, and
joint likelihood non-factorization. -/
theorem noiseCorrelation_concrete_witness :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    let σ_sq : ℝ := 1 / 2
    let P := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 3 × Fin 2 → ℂ) (noiseCovMatrix w τ σ_sq)
    (noiseCorrMatrixReal (L_p := 2) w τ).PosDef ∧
      Matrix.IsWhiteningMatrix (noiseCorrMatrixReal (L_p := 2) w τ)
        (Matrix.posDefInvSqrt (noiseCorrMatrixReal (L_p := 2) w τ)) ∧
      ((∫ z, (z (1, 0) - ∫ w', w' (1, 0) ∂P) *
          star (z (0, 0) - ∫ w', w' (0, 0) ∂P) ∂P) /
        ((Real.sqrt ((∫ z, ‖z (1, 0) - ∫ w', w' (1, 0) ∂P‖ ^ 2 ∂P) *
          (∫ z, ‖z (0, 0) - ∫ w', w' (0, 0) ∂P‖ ^ 2 ∂P)) : ℝ) : ℂ) = (2 / 3 : ℂ)) ∧
      ((∫ z, (z (1, 0) - ∫ w', w' (1, 0) ∂P) *
          star (z (0, 1) - ∫ w', w' (0, 1) ∂P) ∂P) /
        ((Real.sqrt ((∫ z, ‖z (1, 0) - ∫ w', w' (1, 0) ∂P‖ ^ 2 ∂P) *
          (∫ z, ‖z (0, 1) - ∫ w', w' (0, 1) ∂P‖ ^ 2 ∂P)) : ℝ) : ℂ) = (1 / 3 : ℂ)) ∧
      (TauCeti.Probability.properComplexGaussianPDFReal
          (0 : Fin 3 × Fin 2 → ℂ) (noiseCovMatrix w τ σ_sq) 0 ≠
        ∏ _k : Fin 3, TauCeti.Probability.properComplexGaussianPDFReal
          (0 : Fin 2 → ℂ) ((σ_sq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0) := by
  intro w τ σ_sq P
  have hmono : StrictMono τ := fun a b hab ↦ by
    (fin_cases a <;> fin_cases b <;> simp_all [τ]); norm_num
  have hdiff : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hposR : (noiseCorrMatrixReal (L_p := 2) w τ).PosDef :=
    rectWaveform_noiseCorrMatrixReal_posDef one_pos τ hmono hdiff
  have hτsub : τ 1 - τ 0 = 1 / 3 := by simp [τ]
  have hσ : (0 : ℝ) < σ_sq := by norm_num [σ_sq]
  have hcross : noiseCorrEntry (L_p := 2) w τ (1, 0) (0, 0) ≠ 0 := by
    rw [noiseCorrEntry_cross_filter_same_idx w τ hmono.monotone (by decide : (0 : Fin 3) ≤ 1)
      (by linarith) 0, hτsub,
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hposR, noiseCorrMatrixReal_whitening w τ hposR, ?_, ?_, ?_⟩
  · rw [noiseSample_corrCoeff_cross_filter_same_idx w τ hmono.monotone (by decide : (0 : Fin 3) ≤ 1)
      (by linarith) 0 hσ, hτsub,
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    norm_num
  · rw [noiseSample_corrCoeff_cross_filter_next_idx w τ hmono.monotone (by decide : (0 : Fin 3) < 1)
      (by linarith) (rfl : ((1 : Fin 2) : ℕ) = ((0 : Fin 2) : ℕ) + 1) hσ, hτsub,
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    norm_num
  · have hnonfac := jointLikelihood_ne_prod_filterLikelihood_of_crossCorr w τ hposR
      ⟨(1, 0), (0, 0), by decide, hcross⟩ (fun _ _ _ ↦ 0) (0 : Fin 3 → ℂ)
      (by norm_num : (0 : ℝ) < 2)
    have hlamC : (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((σ_sq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by norm_num [σ_sq]
    dsimp only at hnonfac
    simp only [zero_mul, Finset.sum_const_zero, show ((2 : ℝ)⁻¹ : ℝ) = σ_sq by norm_num [σ_sq],
      hlamC] at hnonfac
    exact hnonfac

end Papers.arxiv_2305_09954
