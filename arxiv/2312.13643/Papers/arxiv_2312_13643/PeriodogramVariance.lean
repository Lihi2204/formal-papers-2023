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

public import Papers.arxiv_2312_13643.WelchAsymptotics
public import PaperLib.Statistics.SpatialPeriodogram.PeriodogramVariance
import PaperLib.Statistics.TimeSeries.MixingMoments
import PaperLib.Probability.Ergodic.StationaryProcess

/-!
# Periodogram Variance Approximation, Bounded-Variation Tapers, and Concrete Witnesses

Formalization of Theorem 2 (`\label{the:variance}`, Section 3.3) for general bounded-variation
unit data tapers and the uniform and Hann taper specializations, together with concrete
non-degenerate Gaussian white noise, Rademacher white noise (both Theorem 2b and Theorem 1c
separation), and constant Gaussian (Section 2.1 line 76 counterexample) witnesses for Lachlan C.
Astfalck, Adam M. Sykulski, and Edward J. Cripps, *Debiasing Welch's Method for Spectral Density
Estimation* (`arXiv:2312.13643v1`), proved under standard Lean axioms.

## Main declarations

All main declarations live in `namespace Papers.«arxiv-2312.13643»`:

- `theorem2a_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar`,
  `theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant_of_boundedVar`,
  `theorem2b_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar`,
  `theorem2b_variance_sub_welchEstimator_sq_general_cumulant_of_boundedVar`.
- `Papers.«arxiv-2312.13643».theorem2a_abs_variance_sub_sq_integral_welchEstimator_le`,
  `Papers.«arxiv-2312.13643».theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant`,
  `Papers.«arxiv-2312.13643».theorem2b_abs_variance_sub_sq_integral_welchEstimator_le`,
  `Papers.«arxiv-2312.13643».theorem2b_variance_sub_welchEstimator_sq_general_cumulant`.
- `Papers.«arxiv-2312.13643».gaussianWhiteNoiseProcess`,
  `Papers.«arxiv-2312.13643».processAutocov_gaussianWhiteNoiseProcess`,
  `Papers.«arxiv-2312.13643».theorem2a_gaussianWhiteNoiseProcess`,
  `Papers.«arxiv-2312.13643».theorem2a_gaussianWhiteNoiseProcess_hannTaper`,
  `Papers.«arxiv-2312.13643».theorem1b_not_exists_const_twoPointUnitTaper_gaussian`,
  `Papers.«arxiv-2312.13643».theorem1b_not_exists_const_oscTwoPointTaper_gaussian`,
  `Papers.«arxiv-2312.13643».deltaZeroTaper`,
  `Papers.«arxiv-2312.13643».isUnitTaper_deltaZeroTaper`,
  `Papers.«arxiv-2312.13643».theorem2a_not_isBigOInProb_deltaZeroTaper_gaussian`,
  `Papers.«arxiv-2312.13643».theorem2b_not_isBigOInProb_deltaZeroTaper_gaussian`.
- `Papers.«arxiv-2312.13643».rademacherWhiteNoiseProcess`,
  `Papers.«arxiv-2312.13643».theorem2b_rademacherWhiteNoiseProcess`,
  `Papers.«arxiv-2312.13643».theorem2b_rademacherWhiteNoiseProcess_hannTaper`,
  `Papers.«arxiv-2312.13643».theorem1c_rademacher_witness`.
- `Papers.«arxiv-2312.13643».constGaussianProcess`,
  `Papers.«arxiv-2312.13643».isFourthOrderStationary_constGaussianProcess`,
  `Papers.«arxiv-2312.13643».fourthCumulant_constGaussianProcess_eq_zero`,
  `Papers.«arxiv-2312.13643».processAutocov_constGaussianProcess_eq_one`,
  `Papers.«arxiv-2312.13643».not_summable_abs_processAutocov_constGaussianProcess`.

## Source correspondence

Section 2.1 (line 76), Section 2.3 (lines 146–157: Theorem 1 `\label{the:welch_var}` parts (b)–(c)),
and Section 3.3 (lines 220–229: Theorem 2 `\label{the:variance}`) of
`arxiv.tex`.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_13643

/-! ### Periodogram variance approximation for bounded-variation and uniform tapers -/

section PeriodogramVariance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_integral_welchEstimator_le_of_isUnitTaper {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ) {M L : ℕ}
    (hM : 0 < M) (S : ℕ) {h : ℕ → ℝ} (hh : IsUnitTaper L h)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|)) (ω : ℝ) :
    |∫ ω', welchEstimator Δ M L S h (fun t ↦ X t ω') ω ∂P| ≤
      Δ * ∑' τ : ℤ, |processAutocov X P τ| := by
  let a : ℝ := Real.pi / Δ
  let C : ℝ := Δ * ∑' τ : ℤ, |processAutocov X P τ|
  have ha_pos : 0 < a := div_pos Real.pi_pos hΔ
  have hf_cont : Continuous (spectralDensity Δ (processAutocov X P)) :=
    continuous_spectralDensity Δ hγ
  have hwin_cont : Continuous (spectralWindow Δ L h) := by rw [spectralWindow_def]; fun_prop
  have hint_abs : IntervalIntegrable
      (fun u ↦ |spectralDensity Δ (processAutocov X P) (ω - u) * spectralWindow Δ L h u|)
      volume (-a) a :=
    (((hf_cont.comp (continuous_const.sub continuous_id)).mul hwin_cont).abs).intervalIntegrable
      (-a) a
  have hint_rhs : IntervalIntegrable (fun u ↦ C * spectralWindow Δ L h u) volume (-a) a :=
    (continuous_const.mul hwin_cont).intervalIntegrable (-a) a
  rw [integral_welchEstimator_eq_conv_spectralWindow hX hΔ hM S hh hγ ω,
    show -Real.pi / Δ = -a by dsimp [a]; ring]
  refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
  calc
    ∫ u in (-a)..a, |spectralDensity Δ (processAutocov X P) (ω - u) * spectralWindow Δ L h u|
        ≤ ∫ u in (-a)..a, C * spectralWindow Δ L h u :=
          intervalIntegral.integral_mono_on (by linarith) hint_abs hint_rhs fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (spectralWindow_nonneg hΔ.le L h u)]
            exact mul_le_mul_of_nonneg_right (abs_spectralDensity_le hΔ.le hγ (ω - u))
              (spectralWindow_nonneg hΔ.le L h u)
    _ = C * ∫ u in (-a)..a, spectralWindow Δ L h u := intervalIntegral.integral_const_mul C _
    _ = C := by
          simpa [a, neg_div] using congrArg (C * ·) (integral_spectralWindow_of_isUnitTaper hΔ hh)

private lemma isBigOInProb_sq_integral_sub_welchEstimator_sq_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) (ω : ℝ) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        (∫ u, welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t u) ω ∂P) ^ 2 -
          (welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ)) := by
  rcases isBoundedVarTaperFamily_iff.mp hh with ⟨hCsup_nn, _, hh_unit, _, _⟩
  let W (p : ℕ × ℕ) (ω' : Ω) : ℝ := welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω
  let μ (p : ℕ × ℕ) : ℝ := ∫ u, W p u ∂P
  let Sγ : ℝ := ∑' τ : ℤ, |processAutocov X P τ|
  let SK : ℝ := ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|
  have hSγ_nn : 0 ≤ Sγ := tsum_nonneg fun _ ↦ abs_nonneg _
  have hSK_nn : 0 ≤ SK := tsum_nonneg fun _ ↦ abs_nonneg _
  have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := (Nat.cast_pos.mpr hκ).le
  let C_κ : ℝ := 2 * (κ : ℝ) * C_sup ^ 4 * (Δ * Sγ) ^ 2 + Δ ^ 2 * C_sup ^ 4 * SK
  have hC_nn : 0 ≤ C_κ := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ_nn)
    (pow_nonneg hCsup_nn 4)) (sq_nonneg _)) (mul_nonneg (mul_nonneg (sq_nonneg Δ)
    (pow_nonneg hCsup_nn 4)) hSK_nn)
  have h11 : ∀ᶠ p : ℕ × ℕ in atTop, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_ge_atTop (1, 1)).mono fun p hp ↦ ⟨hp.1, hp.2⟩
  have hW : IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ)) (fun p ω' ↦ W p ω' - μ p)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ)) := by
    refine isBigOInProb_of_L2_bound
      (Eventually.of_forall fun p ↦ ((hX.memLp_two_welchEstimator hΔ.le p.1 p.2 (S p.2)
        (h p.2) ω).sub (memLp_const (μ p))).integrable_sq)
      (h11.mono fun p hp ↦ one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.1)).ne')
      ⟨C_κ, hC_nn, h11.mono fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp1
    rw [← variance_eq_integral (hX.memLp_two_welchEstimator hΔ.le p.1 p.2 (S p.2)
        (h p.2) ω).aemeasurable, one_div, inv_pow, Real.sq_sqrt hp1_pos.le, ← div_eq_mul_inv]
    exact variance_welchEstimator_le_div_M_of_boundedVar hX hΔ.le hp1 hp2 (hS_pos p.2)
      (hS_ov p.2) hh hγ hK ω
  have hsq := (hW.sq_sub_sq
    ⟨Δ * Sγ, mul_nonneg hΔ.le hSγ_nn, h11.mono fun p ⟨hp1, hp2⟩ ↦
      abs_integral_welchEstimator_le_of_isUnitTaper hX hΔ hp1 (S p.2) (hh_unit p.2 hp2) hγ ω⟩
    ⟨1, zero_le_one, h11.mono fun p ⟨hp1, _⟩ ↦ by
      rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp1))),
        div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp1)), one_mul]
      exact Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hp1)⟩).neg
  exact hsq.congr (fun _ _ ↦ by dsimp [W, μ]; ring) (fun _ ↦ rfl)

/-- Deterministic $O(1/L^2)$ bound on $|\mathrm{Var}[I_L(\omega; h_L)] -
(\mathbb{E}[\bar{I}_L(\omega; h_L)])^2|$ for bounded-variation unit data tapers when
$\mathcal{K} \equiv 0$ and $\sin(\omega \Delta) \ne 0$. -/
theorem theorem2a_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (S : ℕ) {h : ℕ → ℕ → ℝ}
    {C_sup C_tv : ℝ} (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    |Var[fun ω' ↦ taperedPeriodogram Δ L (h L) (fun t ↦ X t ω') ω; P] -
      (∫ ω', welchEstimator Δ M L S (h L) (fun t ↦ X t ω') ω ∂P) ^ 2| ≤
      ((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|) *
        ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 / (L : ℝ) ^ 2 := by
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S (h L) ω,
    hX.variance_taperedPeriodogram_eq hΔ L S (h L) ω]
  have hcum0 : blockCumulantCov Δ L S 0 (h L) (fourthCumulant X P) ω = 0 := by
    simp only [blockCumulantCov_apply, hK0, mul_zero, sum_const_zero]
  rw [hcum0, add_zero, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _), ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_blockCompCovDFT_boundedVar_le hh hΔ hL S 0 hγ hsin) 2

/-- Stochastic approximation $\mathrm{Var}[I_L(\omega; h_L)] - \bar{I}_L(\omega; h_L)^2 =
\mathcal{O}_p(M^{-1/2} + L^{-2}\log^2 L)$ jointly in $(M, L)$ for bounded-variation unit data
tapers under vanishing fourth cumulant and bounded block-overlap ratio $L \le \kappa S_L$. -/
theorem theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant_of_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P] -
          (welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) := by
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|) := by
    simp_rw [hK0, abs_zero]; exact summable_zero
  let v (p : ℕ × ℕ) : ℝ := Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P]
  let μ (p : ℕ × ℕ) : ℝ := ∫ u, welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t u) ω ∂P
  let r₂ (p : ℕ × ℕ) : ℝ := (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2
  let C₂ : ℝ := ((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|) *
    ∑' τ : ℤ, |processAutocov X P τ|) ^ 2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num)
      (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (2 : ℝ)⁻¹ ≤ Real.exp (-1 / 2))
    rw [Real.log_inv, Real.log_exp] at h1; linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hlog_ge (L : ℕ) (hL : 4 ≤ L) : 1 ≤ Real.log (L : ℝ) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
  have h14 : ∀ᶠ p : ℕ × ℕ in atTop, 1 ≤ p.1 ∧ 4 ≤ p.2 := eventually_ge_atTop (1, 4)
  have hdet : IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ)) (fun p (_ : Ω) ↦ v p - (μ p) ^ 2)
      r₂ := by
    refine isBigOInProb_of_deterministic_le (h14.mono fun p ⟨_, hp2⟩ ↦ div_ne_zero
        (pow_ne_zero 2 (by linarith [hlog_ge p.2 hp2]))
        (pow_ne_zero 2 (by exact_mod_cast (by omega : 0 < p.2) : (0 : ℝ) < p.2).ne'))
      ⟨C₂, sq_nonneg _, h14.mono fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    have hlog_sq : 1 ≤ (Real.log (p.2 : ℝ)) ^ 2 := by nlinarith [hlog_ge p.2 hp2]
    rw [abs_of_nonneg (by dsimp [r₂]; positivity : 0 ≤ r₂ p)]
    refine (theorem2a_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar hX hΔ.le hp1
      (by omega) (S p.2) hh hγ hK0 hsin).trans ?_
    change C₂ / (p.2 : ℝ) ^ 2 ≤ C₂ * r₂ p
    dsimp only [r₂]; rw [← mul_div_assoc C₂]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hlog_sq) (sq_nonneg _)
  have hsq := isBigOInProb_sq_integral_sub_welchEstimator_sq_boundedVar hX hΔ hκ hS_pos hS_ov hh
    hγ hK ω
  refine ((hsq.add hdet).of_le (Eventually.of_forall fun p ↦ ?_)).congr
    (fun p ω' ↦ by dsimp [v, μ]; ring) (fun _ ↦ rfl)
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (p.1 : ℝ)),
    abs_of_nonneg (by dsimp [r₂]; positivity : 0 ≤ r₂ p),
    abs_of_nonneg (by dsimp [r₂]; positivity : 0 ≤ 1 / Real.sqrt (p.1 : ℝ) + r₂ p)]

/-- Deterministic $O(1/L)$ bound on $|\mathrm{Var}[I_L(\omega; h_L)] -
(\mathbb{E}[\bar{I}_L(\omega; h_L)])^2|$ for bounded-variation unit data tapers and general
summable fourth cumulant when $\sin(\omega \Delta) \ne 0$. -/
theorem theorem2b_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (S : ℕ) {h : ℕ → ℕ → ℝ}
    {C_sup C_tv : ℝ} (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    |Var[fun ω' ↦ taperedPeriodogram Δ L (h L) (fun t ↦ X t ω') ω; P] -
      (∫ ω', welchEstimator Δ M L S (h L) (fun t ↦ X t ω') ω ∂P) ^ 2| ≤
      ((((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|) *
        ∑' τ : ℤ, |processAutocov X P τ|) ^ 2) +
        Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|) /
        (L : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX hΔ hM L S (h L) ω,
    hX.variance_taperedPeriodogram_eq hΔ L S (h L) ω, add_assoc, add_sub_cancel_left]
  have h1 : ‖blockCompCovDFT Δ L S 0 (h L) (processAutocov X P) ω‖ ^ 2 ≤
      ((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|) *
        ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 / (L : ℝ) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_blockCompCovDFT_boundedVar_le hh hΔ hL S 0 hγ hsin) 2
    rw [div_pow] at hsq
    exact hsq.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith))
  have htri := abs_add_le
    (‖blockCompCovDFT Δ L S 0 (h L) (processAutocov X P) ω‖ ^ 2)
    (blockCumulantCov Δ L S 0 (h L) (fourthCumulant X P) ω)
  rw [abs_of_nonneg (sq_nonneg ‖blockCompCovDFT Δ L S 0 (h L) (processAutocov X P) ω‖)] at htri
  exact (htri.trans (add_le_add h1
    (abs_blockCumulantCov_boundedVar_le hh Δ hL S 0 hK ω))).trans_eq (add_div _ _ _).symm

/-- Stochastic approximation $\mathrm{Var}[I_L(\omega; h_L)] - \bar{I}_L(\omega; h_L)^2 =
\mathcal{O}_p(M^{-1/2} + L^{-1})$ jointly in $(M, L)$ for bounded-variation unit data tapers
and general summable fourth cumulant under bounded block-overlap ratio $L \le \kappa S_L$. -/
theorem theorem2b_variance_sub_welchEstimator_sq_general_cumulant_of_boundedVar {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {h : ℕ → ℕ → ℝ} {C_sup C_tv : ℝ}
    (hh : IsBoundedVarTaperFamily h C_sup C_tv)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P] -
          (welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) := by
  let v (p : ℕ × ℕ) : ℝ := Var[fun u ↦ taperedPeriodogram Δ p.2 (h p.2) (fun t ↦ X t u) ω; P]
  let μ (p : ℕ × ℕ) : ℝ := ∫ u, welchEstimator Δ p.1 p.2 (S p.2) (h p.2) (fun t ↦ X t u) ω ∂P
  let C₂' : ℝ :=
    ((C_sup ^ 2 + 2 * C_sup * C_tv) * (Δ / |Real.sin (ω * Δ)|) *
      ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 +
      Δ ^ 2 * C_sup ^ 4 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|
  have hSK_nn : 0 ≤ ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  have h11 : ∀ᶠ p : ℕ × ℕ in atTop, 1 ≤ p.1 ∧ 1 ≤ p.2 := eventually_ge_atTop (1, 1)
  have hdet : IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ)) (fun p (_ : Ω) ↦ v p - (μ p) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / (p.2 : ℝ)) := by
    refine isBigOInProb_of_deterministic_le
      (h11.mono fun p ⟨_, hp2⟩ ↦ one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      ⟨C₂', by positivity, h11.mono fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p.2 : ℝ)), mul_one_div]
    exact theorem2b_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar hX hΔ.le hp1 hp2
      (S p.2) hh hγ hK hsin
  have hsq := isBigOInProb_sq_integral_sub_welchEstimator_sq_boundedVar hX hΔ hκ hS_pos hS_ov hh
    hγ hK ω
  refine ((hsq.add hdet).of_le (Eventually.of_forall fun p ↦ ?_)).congr
    (fun p ω' ↦ by dsimp [v, μ]; ring) (fun _ ↦ rfl)
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (p.1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 1 / (p.2 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ))]

/-- Deterministic $O(1/L^2)$ bound on $|\mathrm{Var}[I_L(\omega)] -
(\mathbb{E}[\bar{I}_L(\omega)])^2|$ for the uniform taper when $\mathcal{K} \equiv 0$ and
$\sin(\omega \Delta) \ne 0$. -/
theorem theorem2a_abs_variance_sub_sq_integral_welchEstimator_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (S : ℕ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    |Var[fun ω' ↦ taperedPeriodogram Δ L (uniformTaper L) (fun t ↦ X t ω') ω; P] -
      (∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω ∂P) ^ 2| ≤
      ((Δ / |Real.sin (ω * Δ)|) * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 / (L : ℝ) ^ 2 := by
  simpa only [one_pow, mul_zero, add_zero, one_mul] using
    theorem2a_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar hX hΔ hM hL S
      isBoundedVarTaperFamily_uniformTaper hγ hK0 hsin

/-- Stochastic approximation $\mathrm{Var}[I_L(\omega)] - \bar{I}_L(\omega)^2 =
\mathcal{O}_p(M^{-1/2} + L^{-2}\log^2 L)$ jointly in $(M, L)$ for the uniform taper under
vanishing fourth cumulant and bounded block-overlap ratio $L \le \kappa S_L$. -/
theorem theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant {X : ℤ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ}
    (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (uniformTaper p.2) (fun t ↦ X t u) ω; P] -
          (welchEstimator Δ p.1 p.2 (S p.2) (uniformTaper p.2) (fun t ↦ X t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) :=
  theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant_of_boundedVar hX hΔ hκ hS_pos
    hS_ov isBoundedVarTaperFamily_uniformTaper hγ hK0 hsin

/-- Deterministic $O(1/L)$ bound on $|\mathrm{Var}[I_L(\omega)] -
(\mathbb{E}[\bar{I}_L(\omega)])^2|$ for the uniform taper and general summable fourth cumulant
when $\sin(\omega \Delta) \ne 0$. -/
theorem theorem2b_abs_variance_sub_sq_integral_welchEstimator_le {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (S : ℕ)
    (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    |Var[fun ω' ↦ taperedPeriodogram Δ L (uniformTaper L) (fun t ↦ X t ω') ω; P] -
      (∫ ω', welchEstimator Δ M L S (uniformTaper L) (fun t ↦ X t ω') ω ∂P) ^ 2| ≤
      (((Δ / |Real.sin (ω * Δ)|) * ∑' τ : ℤ, |processAutocov X P τ|) ^ 2 +
        Δ ^ 2 * ∑' q : ℤ × ℤ × ℤ, |fourthCumulant X P q.1 q.2.1 q.2.2|) / (L : ℝ) := by
  simpa only [one_pow, mul_zero, add_zero, one_mul, mul_one] using
    theorem2b_abs_variance_sub_sq_integral_welchEstimator_le_of_boundedVar hX hΔ hM hL S
      isBoundedVarTaperFamily_uniformTaper hγ hK hsin

/-- Stochastic approximation $\mathrm{Var}[I_L(\omega)] - \bar{I}_L(\omega)^2 =
\mathcal{O}_p(M^{-1/2} + L^{-1})$ jointly in $(M, L)$ for the uniform taper and general
summable fourth cumulant under bounded block-overlap ratio $L \le \kappa S_L$. -/
theorem theorem2b_variance_sub_welchEstimator_sq_general_cumulant {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P) {Δ : ℝ} (hΔ : 0 < Δ)
    {S : ℕ → ℕ} {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L)
    (hS_ov : ∀ L : ℕ, L ≤ κ * S L) (hγ : Summable (fun τ : ℤ ↦ |processAutocov X P τ|))
    (hK : Summable (fun q : ℤ × ℤ × ℤ ↦ |fourthCumulant X P q.1 q.2.1 q.2.2|)) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (uniformTaper p.2) (fun t ↦ X t u) ω; P] -
          (welchEstimator Δ p.1 p.2 (S p.2) (uniformTaper p.2) (fun t ↦ X t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) :=
  theorem2b_variance_sub_welchEstimator_sq_general_cumulant_of_boundedVar hX hΔ hκ hS_pos hS_ov
    isBoundedVarTaperFamily_uniformTaper hγ hK hsin

end PeriodogramVariance

/-! ### Concrete non-degenerate white-noise, CLT, and constant-process witnesses -/

section ConcreteWitnesses

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma vec2_zero_eq_iff (a b : ℤ) : (![a, (0 : ℤ)] = ![b, 0]) ↔ a = b :=
  ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by subst h; rfl⟩

private lemma isFourthOrderStationary_of_isSpatialWhiteNoiseL4 {F : (Fin 2 → ℤ) → Ω → ℝ}
    {P : Measure Ω} {σSq μ4 : ℝ} (hF : IsSpatialWhiteNoiseL4 F P σSq μ4) :
    IsFourthOrderStationary (fun t ω' ↦ F ![t, 0] ω') P := by
  classical
  refine isFourthOrderStationary_iff.mpr ⟨fun t ↦ hF.memLp_four ![t, 0],
    fun t ↦ hF.integral_eq_zero ![t, 0], fun t s ↦ ?_, fun t a b c ↦ ?_⟩
  · rw [hF.integral_mul_two ![t, 0] ![s, 0], hF.integral_mul_two ![t - s, 0] ![0, 0]]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, vec2_zero_eq_iff, sub_eq_zero]
  · have hta (x : ℤ) : (t = t + x) ↔ x = 0 := by omega
    rw [hF.integral_mul_four ![t, 0] ![t + a, 0] ![t + b, 0] ![t + c, 0],
      hF.integral_mul_four ![0, 0] ![a, 0] ![b, 0] ![c, 0]]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, vec2_zero_eq_iff, hta,
      add_right_inj, eq_comm (a := (0 : ℤ))]

private lemma processAutocov_of_isSpatialWhiteNoiseL4 {F : (Fin 2 → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hF : IsSpatialWhiteNoiseL4 F P σSq μ4) (τ : ℤ) :
    processAutocov (fun t ω' ↦ F ![t, 0] ω') P τ = if τ = 0 then σSq else 0 := by
  classical
  rw [processAutocov_apply, hF.integral_mul_two ![τ, 0] ![0, 0]]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, vec2_zero_eq_iff]

private lemma fourthCumulant_of_isSpatialWhiteNoiseL4 {F : (Fin 2 → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hF : IsSpatialWhiteNoiseL4 F P σSq μ4) (τ₁ τ₂ τ₃ : ℤ) :
    fourthCumulant (fun t ω' ↦ F ![t, 0] ω') P τ₁ τ₂ τ₃ =
      if τ₁ = 0 ∧ τ₂ = 0 ∧ τ₃ = 0 then μ4 - 3 * σSq ^ 2 else 0 := by
  classical
  rw [fourthCumulant_apply, hF.integral_mul_four ![0, 0] ![τ₁, 0] ![τ₂, 0] ![τ₃, 0]]
  simp_rw [processAutocov_of_isSpatialWhiteNoiseL4 hF, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply, vec2_zero_eq_iff, sub_eq_zero]
  by_cases h1 : τ₁ = 0 <;> by_cases h2 : τ₂ = 0 <;> by_cases h3 : τ₃ = 0
  · subst h1 h2 h3; simp; ring
  all_goals
    by_cases h12 : τ₁ = τ₂ <;> by_cases h13 : τ₁ = τ₃ <;> by_cases h23 : τ₂ = τ₃ <;> try omega
    all_goals simp [h1, h2, h3, h12, h13, h23, eq_comm, sq]

/-- Standard i.i.d. $\mathcal{N}(0, 1)$ discrete-time white noise process. -/
def gaussianWhiteNoiseProcess (t : ℤ) (ω' : (Fin 2 → ℤ) → ℝ) : ℝ :=
  gaussianSpatialField ![t, 0] ω'

/-- Definitional equality for `gaussianWhiteNoiseProcess`. -/
lemma gaussianWhiteNoiseProcess_def (t : ℤ) : gaussianWhiteNoiseProcess t =
    fun ω' : (Fin 2 → ℤ) → ℝ ↦ gaussianSpatialField ![t, 0] ω' := by rfl

/-- Pointwise evaluation of `gaussianWhiteNoiseProcess`. -/
@[simp, grind =]
lemma gaussianWhiteNoiseProcess_apply (t : ℤ) (ω' : (Fin 2 → ℤ) → ℝ) :
    gaussianWhiteNoiseProcess t ω' = gaussianSpatialField ![t, 0] ω' := by rfl

/-- `gaussianWhiteNoiseProcess` is fourth-order stationary under `stdGaussianSpatialMeasure`. -/
theorem isFourthOrderStationary_gaussianWhiteNoiseProcess :
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure :=
  isFourthOrderStationary_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_gaussianSpatialField

/-- The fourth-order cumulant of `gaussianWhiteNoiseProcess` vanishes identically. -/
theorem fourthCumulant_gaussianWhiteNoiseProcess (τ₁ τ₂ τ₃ : ℤ) :
    fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ₁ τ₂ τ₃ = 0 := by
  rw [show gaussianWhiteNoiseProcess = fun t ω' ↦ gaussianSpatialField ![t, 0] ω' from rfl,
    fourthCumulant_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_gaussianSpatialField]; norm_num

/-- The autocovariance of `gaussianWhiteNoiseProcess` equals $1$ at lag $0$ and $0$ otherwise. -/
theorem processAutocov_gaussianWhiteNoiseProcess (τ : ℤ) :
    processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ =
      if τ = 0 then 1 else 0 :=
  processAutocov_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_gaussianSpatialField τ

/-- Absolute summability of the autocovariance of `gaussianWhiteNoiseProcess`. -/
theorem summable_abs_processAutocov_gaussianWhiteNoiseProcess :
    Summable (fun τ : ℤ ↦
      |processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ|) :=
  summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ by
    rw [show gaussianWhiteNoiseProcess = fun t ω' ↦ gaussianSpatialField ![t, 0] ω' from rfl,
      processAutocov_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_gaussianSpatialField]
    simp [Finset.notMem_singleton.mp hτ]

/-- Concrete instantiation of the vanishing-cumulant periodogram variance approximation on
`gaussianWhiteNoiseProcess` with the uniform data taper. -/
theorem theorem2a_gaussianWhiteNoiseProcess {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ}
    (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L) (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb stdGaussianSpatialMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (uniformTaper p.2)
          (fun t ↦ gaussianWhiteNoiseProcess t u) ω; stdGaussianSpatialMeasure] -
          (welchEstimator Δ p.1 p.2 (S p.2) (uniformTaper p.2)
            (fun t ↦ gaussianWhiteNoiseProcess t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) :=
  theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant
    isFourthOrderStationary_gaussianWhiteNoiseProcess hΔ hκ hS_pos hS_ov
    summable_abs_processAutocov_gaussianWhiteNoiseProcess
    fourthCumulant_gaussianWhiteNoiseProcess hsin

/-- Concrete instantiation of the vanishing-cumulant periodogram variance approximation on
`gaussianWhiteNoiseProcess` with the Hann data taper. -/
theorem theorem2a_gaussianWhiteNoiseProcess_hannTaper {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ}
    (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L) (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb stdGaussianSpatialMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (hannTaper p.2)
          (fun t ↦ gaussianWhiteNoiseProcess t u) ω; stdGaussianSpatialMeasure] -
          (welchEstimator Δ p.1 p.2 (S p.2) (hannTaper p.2)
            (fun t ↦ gaussianWhiteNoiseProcess t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) :=
  theorem2a_variance_sub_welchEstimator_sq_vanishing_cumulant_of_boundedVar
    isFourthOrderStationary_gaussianWhiteNoiseProcess hΔ hκ hS_pos hS_ov
    isBoundedVarTaperFamily_hannTaper summable_abs_processAutocov_gaussianWhiteNoiseProcess
    fourthCumulant_gaussianWhiteNoiseProcess hsin

/-- Standard i.i.d. Rademacher ($\pm 1$) discrete-time white noise process. -/
def rademacherWhiteNoiseProcess (t : ℤ) (ω' : (Fin 2 → ℤ) → Bool) : ℝ :=
  rademacherSpatialField ![t, 0] ω'

/-- Definitional equality for `rademacherWhiteNoiseProcess`. -/
lemma rademacherWhiteNoiseProcess_def (t : ℤ) : rademacherWhiteNoiseProcess t =
    fun ω' : (Fin 2 → ℤ) → Bool ↦ rademacherSpatialField ![t, 0] ω' := by rfl

/-- Pointwise evaluation of `rademacherWhiteNoiseProcess`. -/
@[simp, grind =]
lemma rademacherWhiteNoiseProcess_apply (t : ℤ) (ω' : (Fin 2 → ℤ) → Bool) :
    rademacherWhiteNoiseProcess t ω' = rademacherSpatialField ![t, 0] ω' := by rfl

/-- `rademacherWhiteNoiseProcess` is fourth-order stationary under `spatialFairCoinMeasure`. -/
theorem isFourthOrderStationary_rademacherWhiteNoiseProcess :
    IsFourthOrderStationary rademacherWhiteNoiseProcess spatialFairCoinMeasure :=
  isFourthOrderStationary_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField

/-- The fourth-order cumulant of `rademacherWhiteNoiseProcess` at lag $(0, 0, 0)$ equals $-2$. -/
theorem fourthCumulant_rademacherWhiteNoiseProcess_zero :
    fourthCumulant rademacherWhiteNoiseProcess spatialFairCoinMeasure 0 0 0 = -2 := by
  rw [show rademacherWhiteNoiseProcess = fun t ω' ↦ rademacherSpatialField ![t, 0] ω' from rfl,
    fourthCumulant_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField]
  norm_num

/-- Absolute summability of the autocovariance of `rademacherWhiteNoiseProcess`. -/
theorem summable_abs_processAutocov_rademacherWhiteNoiseProcess :
    Summable (fun τ : ℤ ↦
      |processAutocov rademacherWhiteNoiseProcess spatialFairCoinMeasure τ|) :=
  summable_of_ne_finset_zero (s := {0}) fun τ hτ ↦ by
    rw [show rademacherWhiteNoiseProcess = fun t ω' ↦ rademacherSpatialField ![t, 0] ω' from rfl,
      processAutocov_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField]
    simp [Finset.notMem_singleton.mp hτ]

/-- Absolute summability of the fourth-order cumulant of `rademacherWhiteNoiseProcess`. -/
theorem summable_abs_fourthCumulant_rademacherWhiteNoiseProcess :
    Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant rademacherWhiteNoiseProcess spatialFairCoinMeasure q.1 q.2.1 q.2.2|) :=
  summable_of_ne_finset_zero (s := {(0, 0, 0)}) fun q hq ↦ by
    have hne : ¬(q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 = 0) := by
      rintro ⟨h1, h2, h3⟩; exact hq (Finset.mem_singleton.mpr (Prod.ext h1 (Prod.ext h2 h3)))
    rw [show rademacherWhiteNoiseProcess = fun t ω' ↦ rademacherSpatialField ![t, 0] ω' from rfl,
      fourthCumulant_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField]
    simp [hne]

/-- Concrete instantiation of the general-cumulant periodogram variance approximation on
`rademacherWhiteNoiseProcess` with the uniform data taper. -/
theorem theorem2b_rademacherWhiteNoiseProcess {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ} {κ : ℕ}
    (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L) (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb spatialFairCoinMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (uniformTaper p.2)
          (fun t ↦ rademacherWhiteNoiseProcess t u) ω; spatialFairCoinMeasure] -
          (welchEstimator Δ p.1 p.2 (S p.2) (uniformTaper p.2)
            (fun t ↦ rademacherWhiteNoiseProcess t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) :=
  theorem2b_variance_sub_welchEstimator_sq_general_cumulant
    isFourthOrderStationary_rademacherWhiteNoiseProcess hΔ hκ hS_pos hS_ov
    summable_abs_processAutocov_rademacherWhiteNoiseProcess
    summable_abs_fourthCumulant_rademacherWhiteNoiseProcess hsin

/-- Concrete instantiation of the general-cumulant periodogram variance approximation on
`rademacherWhiteNoiseProcess` with the Hann data taper. -/
theorem theorem2b_rademacherWhiteNoiseProcess_hannTaper {Δ : ℝ} (hΔ : 0 < Δ) {S : ℕ → ℕ}
    {κ : ℕ} (hκ : 0 < κ) (hS_pos : ∀ L : ℕ, 0 < S L) (hS_ov : ∀ L : ℕ, L ≤ κ * S L) {ω : ℝ}
    (hsin : Real.sin (ω * Δ) ≠ 0) :
    IsBigOInProb spatialFairCoinMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram Δ p.2 (hannTaper p.2)
          (fun t ↦ rademacherWhiteNoiseProcess t u) ω; spatialFairCoinMeasure] -
          (welchEstimator Δ p.1 p.2 (S p.2) (hannTaper p.2)
            (fun t ↦ rademacherWhiteNoiseProcess t ω') ω) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) :=
  theorem2b_variance_sub_welchEstimator_sq_general_cumulant_of_boundedVar
    isFourthOrderStationary_rademacherWhiteNoiseProcess hΔ hκ hS_pos hS_ov
    isBoundedVarTaperFamily_hannTaper summable_abs_processAutocov_rademacherWhiteNoiseProcess
    summable_abs_fourthCumulant_rademacherWhiteNoiseProcess hsin

private lemma map_infinitePi_comp_inj {α ι β : Type*} [MeasurableSpace β]
    (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] {f : α → ι}
    (hf : Function.Injective f) :
    (Measure.infinitePi μ).map (fun ω a ↦ ω (f a)) = Measure.infinitePi fun a ↦ μ (f a) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (f a))
    (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let t' : ι → Set β := fun i ↦ if h : ∃ a ∈ s, f a = i then t h.choose else Set.univ
  have hpre : (fun ω (a : α) ↦ ω (f a)) ⁻¹' ((s : Set α).pi t) =
      ((s.image f : Finset ι) : Set ι).pi t' := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, t']
    refine ⟨fun h i hi ↦ ?_, fun h a ha ↦ ?_⟩
    · rcases hi with ⟨a, ha, rfl⟩; split_ifs with hex
      · rw [hf hex.choose_spec.2]; exact h a ha
      · exact (hex ⟨a, ha, rfl⟩).elim
    · have hi := h (f a) ⟨a, ha, rfl⟩; split_ifs at hi with hex
      · rwa [hf hex.choose_spec.2] at hi
      · exact (hex ⟨a, ha, rfl⟩).elim
  have ht' : ∀ i ∈ s.image f, MeasurableSet (t' i) := fun i _ ↦ by
    dsimp only [t']; split_ifs with h; exacts [ht h.choose, .univ]
  rw [hpre, Measure.infinitePi_pi _ ht', Finset.prod_image fun a₁ _ a₂ _ h ↦ hf h]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  dsimp only [t']; split_ifs with hex
  · rw [hf hex.choose_spec.2]
  · exact (hex ⟨a, ha, rfl⟩).elim

/-- Concrete non-degenerate Rademacher witness satisfying all hypotheses of the centered
$\alpha$-mixing Gaussian limit theorem at $\Delta = 1, L = 4, S = 4, \omega = \pi / 2$ with
uniform taper and $\sigma = 1 / \sqrt{2}$, while refuting weak convergence to any non-degenerate
Gaussian under uncentered $M^{-1/2}$ scaling. -/
theorem theorem1c_rademacher_witness :
    Nontrivial ((Fin 2 → ℤ) → Bool) ∧
    IsFourthOrderStationary rademacherWhiteNoiseProcess spatialFairCoinMeasure ∧
    (∀ t : ℤ, Measurable (rademacherWhiteNoiseProcess t)) ∧
    IsStationaryProcess
      (centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
        rademacherWhiteNoiseProcess (Real.pi / 2))
      spatialFairCoinMeasure ∧
    MemLp
      (centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
        rademacherWhiteNoiseProcess (Real.pi / 2) 0)
      12 spatialFairCoinMeasure ∧
    ((natProcessAlphaMixing
      (centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
        rademacherWhiteNoiseProcess (Real.pi / 2))
      spatialFairCoinMeasure) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) ∧
    Var[centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
      rademacherWhiteNoiseProcess (Real.pi / 2) 0; spatialFairCoinMeasure] = 1 / 2 ∧
    (∀ k : ℕ, cov[centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
      rademacherWhiteNoiseProcess (Real.pi / 2) 0,
      centeredBlockPeriodogram spatialFairCoinMeasure 1 4 4 (uniformTaper 4)
        rademacherWhiteNoiseProcess (Real.pi / 2) (k + 1); spatialFairCoinMeasure] = 0) ∧
    (∫ u, taperedPeriodogram 1 4 (uniformTaper 4)
      (fun t ↦ rademacherWhiteNoiseProcess t u) (Real.pi / 2) ∂spatialFairCoinMeasure) = 1 ∧
    TendstoInDistribution
      (fun (M : ℕ) ω' ↦ Real.sqrt (M : ℝ) * (welchEstimator 1 M 4 4 (uniformTaper 4)
        (fun t ↦ rademacherWhiteNoiseProcess t ω') (Real.pi / 2) -
          ∫ u, taperedPeriodogram 1 4 (uniformTaper 4)
            (fun t ↦ rademacherWhiteNoiseProcess t u) (Real.pi / 2) ∂spatialFairCoinMeasure) /
        (1 / Real.sqrt 2))
      atTop (id : ℝ → ℝ) (fun _ ↦ spatialFairCoinMeasure) (gaussianReal 0 1) ∧
    (∀ (μ : ℝ) (v : ℝ≥0), 0 < v →
      ¬ TendstoInDistribution
        (fun (M : ℕ) ω' ↦ ((M : ℝ) ^ (-(1 / 2 : ℝ))) * welchEstimator 1 M 4 4 (uniformTaper 4)
          (fun t ↦ rademacherWhiteNoiseProcess t ω') (Real.pi / 2))
        atTop (id : ℝ → ℝ) (fun _ ↦ spatialFairCoinMeasure) (gaussianReal μ v)) := by
  let P := spatialFairCoinMeasure
  let X := rademacherWhiteNoiseProcess
  let Y := centeredBlockPeriodogram P 1 4 4 (uniformTaper 4) X (Real.pi / 2)
  let c : ℝ := ∫ u, taperedPeriodogram 1 4 (uniformTaper 4) (fun t ↦ X t u) (Real.pi / 2) ∂P
  let ν : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let φ : ℕ → Fin 4 → (Fin 2 → ℤ) := fun m j ↦ ![4 * (m : ℤ) + (j : ℤ), 0]
  let Φ : ℕ × Fin 4 → (Fin 2 → ℤ) := fun p ↦ φ p.1 p.2
  let B : ℕ → ((Fin 2 → ℤ) → Bool) → (Fin 4 → Bool) := fun m ω' j ↦ ω' (φ m j)
  let rval : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ψ : (Fin 4 → Bool) → ℝ := fun v ↦
    (∑ t₁ : Fin 4, ∑ t₂ : Fin 4, uniformTaper 4 t₁ * uniformTaper 4 t₂ *
      (rval (v t₁) * rval (v t₂)) *
      Real.cos (Real.pi / 2 * (((t₁ : ℕ) : ℝ) - ((t₂ : ℕ) : ℝ)) * 1)) - c
  have hX := isFourthOrderStationary_rademacherWhiteNoiseProcess
  have hX_meas : ∀ t : ℤ, Measurable (X t) := fun t ↦ by
    change Measurable fun ω' : (Fin 2 → ℤ) → Bool ↦ rademacherSpatialField ![t, 0] ω'
    simp_rw [rademacherSpatialField_apply]
    exact (Measurable.of_discrete : Measurable rval).comp (measurable_pi_apply ![t, 0])
  have hφ_inj (m : ℕ) : Function.Injective (φ m) := fun j₁ j₂ h ↦ by
    have h0 := congr_fun h 0; simp only [φ, Matrix.cons_val_zero] at h0; exact Fin.ext (by omega)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ h
    have h0 : 4 * (m₁ : ℤ) + (j₁ : ℤ) = 4 * (m₂ : ℤ) + (j₂ : ℤ) := by
      simpa [Φ, φ] using congr_fun h 0
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    exact Prod.ext (by dsimp; omega) (Fin.ext (by dsimp; omega))
  have hB_meas (m : ℕ) : Measurable (B m) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (φ m j)
  have hB_law (m : ℕ) : P.map (B m) = Measure.infinitePi fun _ : Fin 4 ↦ ν := by
    dsimp only [P, B]; rw [spatialFairCoinMeasure_def]; exact map_infinitePi_comp_inj _ (hφ_inj m)
  have hB_ident (m : ℕ) : IdentDistrib (B m) (B 0) P P :=
    ⟨(hB_meas m).aemeasurable, (hB_meas 0).aemeasurable, (hB_law m).trans (hB_law 0).symm⟩
  have hB_indep : iIndepFun B P := by
    have h_joint : P.map (fun ω' m ↦ B m ω') =
        Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 4 ↦ ν := by
      have hcomp : (fun ω' m ↦ B m ω') =
          ⇑(MeasurableEquiv.curry ℕ (Fin 4) Bool) ∘ (fun ω' (p : ℕ × Fin 4) ↦ ω' (Φ p)) := rfl
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 4) Bool).measurable
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Φ p))]
      have hP_def : P = Measure.infinitePi fun _ : Fin 2 → ℤ ↦ ν := spatialFairCoinMeasure_def
      rw [hP_def, map_infinitePi_comp_inj _ hΦ_inj]
      exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 4) ↦ ν)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let sets' : ℕ → Set (Fin 4 → Bool) := fun i ↦ if i ∈ S then sets i else Set.univ
    have hsets' : ∀ i ∈ S, MeasurableSet (sets' i) := fun i hi ↦ by
      dsimp only [sets']; split_ifs; exact hsets i hi
    have hpre : (⋂ i ∈ S, B i ⁻¹' sets i) = (fun ω' m ↦ B m ω') ⁻¹' ((S : Set ℕ).pi sets') := by
      ext ω'; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, sets']
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · split_ifs; exact h i hi
      · have := h i hi; split_ifs at this; exact this
    rw [hpre, ← Measure.map_apply (measurable_pi_iff.mpr hB_meas) (.pi S.countable_toSet hsets'),
      h_joint, Measure.infinitePi_pi _ hsets']
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp only [sets']; split_ifs; rw [← hB_law i, Measure.map_apply (hB_meas i) (hsets i hi)]
  have hψ_meas : Measurable ψ := by
    refine (Finset.measurable_sum Finset.univ fun t₁ _ ↦
      Finset.measurable_sum Finset.univ fun t₂ _ ↦ ?_).sub measurable_const
    have h1 : Measurable fun v : Fin 4 → Bool ↦ rval (v t₁) :=
      (Measurable.of_discrete : Measurable rval).comp (measurable_pi_apply t₁)
    have h2 : Measurable fun v : Fin 4 → Bool ↦ rval (v t₂) :=
      (Measurable.of_discrete : Measurable rval).comp (measurable_pi_apply t₂)
    exact ((h1.mul h2).const_mul _).mul measurable_const
  have hY_eq (m : ℕ) : Y m = ψ ∘ B m := by
    ext ω'; dsimp only [Y, Function.comp_apply, ψ]
    rw [centeredBlockPeriodogram_apply,
      blockPeriodogram_eq_double_sum zero_le_one 4 4 m (uniformTaper 4) (fun t ↦ X t ω')
        (Real.pi / 2), one_mul]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    have hX_shift (t : Fin 4) :
        X (((t : ℕ) : ℤ) + ((m * 4 : ℕ) : ℤ)) ω' = rval (B m ω' t) := by
      simp only [X, rademacherWhiteNoiseProcess_apply, rademacherSpatialField_apply, B, φ, rval]
      rw [show ((t : ℕ) : ℤ) + ((m * 4 : ℕ) : ℤ) = 4 * (m : ℤ) + ((t : ℕ) : ℤ) by
        push_cast; ring]
    exact Finset.sum_congr rfl fun t₁ _ ↦
      (Fin.sum_univ_eq_sum_range _ _).symm.trans (Finset.sum_congr rfl fun t₂ _ ↦ by
        rw [hX_shift t₁, hX_shift t₂])
  have hY_meas (m : ℕ) : Measurable (Y m) := by rw [hY_eq m]; exact hψ_meas.comp (hB_meas m)
  have hY_indep : iIndepFun Y P :=
    (show Y = fun m ↦ ψ ∘ B m from funext hY_eq) ▸ hB_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
  have hY_ident (m : ℕ) : IdentDistrib (Y m) (Y 0) P P := by
    rw [hY_eq m, hY_eq 0]; exact (hB_ident m).comp hψ_meas
  have hY_stat : IsStationaryProcess Y P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hY_indep hY_ident).isStationaryProcess
  have hu4 (t : ℕ) : uniformTaper 4 t = 1 / 2 := by
    rw [uniformTaper_apply, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hY_Lp12 (m : ℕ) : MemLp (Y m) 12 P := by
    refine MemLp.of_bound (hY_meas m).aestronglyMeasurable (4 + |c|) (.of_forall fun ω' ↦ ?_)
    rw [Real.norm_eq_abs, hY_eq m, Function.comp_apply]; dsimp only [ψ]
    have hr : ∀ b : Bool, |rval b| = 1 := fun b ↦ by cases b <;> simp [rval]
    have hsum_le : |∑ t₁ : Fin 4, ∑ t₂ : Fin 4, uniformTaper 4 t₁ * uniformTaper 4 t₂ *
        (rval (B m ω' t₁) * rval (B m ω' t₂)) *
        Real.cos (Real.pi / 2 * (((t₁ : ℕ) : ℝ) - ((t₂ : ℕ) : ℝ)) * 1)| ≤ 4 := by
      have hterm : ∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
          |uniformTaper 4 t₁ * uniformTaper 4 t₂ * (rval (B m ω' t₁) * rval (B m ω' t₂)) *
            Real.cos (Real.pi / 2 * (((t₁ : ℕ) : ℝ) - ((t₂ : ℕ) : ℝ)) * 1)| ≤
          ∑ _t₁ : Fin 4, ∑ _t₂ : Fin 4, (1 / 4 : ℝ) := by
        refine sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₂ _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hu4, hu4, hr, hr, abs_of_pos (by norm_num),
          mul_one]
        exact (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)).trans_eq
          (by norm_num)
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦
        abs_sum_le_sum_abs _ _).trans (hterm.trans_eq ?_))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    exact (abs_sub _ _).trans (add_le_add hsum_le le_rfl)
  have hα : (natProcessAlphaMixing Y P) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [natProcessAlphaMixing_eq_zero_of_iIndepFun hY_meas hY_indep hn]; simp
  have hγ_rw (τ : ℤ) : processAutocov rademacherWhiteNoiseProcess spatialFairCoinMeasure τ =
      if τ = 0 then 1 else 0 :=
    processAutocov_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField τ
  have hK_rw (τ₁ τ₂ τ₃ : ℤ) :
      fourthCumulant rademacherWhiteNoiseProcess spatialFairCoinMeasure τ₁ τ₂ τ₃ =
        if τ₁ = 0 ∧ τ₂ = 0 ∧ τ₃ = 0 then -2 else 0 := by
    rw [show rademacherWhiteNoiseProcess = fun t ω' ↦ rademacherSpatialField ![t, 0] ω' from rfl,
      fourthCumulant_of_isSpatialWhiteNoiseL4 isSpatialWhiteNoiseL4_rademacherSpatialField]
    norm_num
  have hc_eq : c = 1 := by
    dsimp only [c]
    rw [integral_taperedPeriodogram_eq_double_sum hX zero_le_one 4 (uniformTaper 4) (Real.pi / 2),
      one_mul]; simp_rw [hγ_rw, hu4]
    have hinner (t₁ : ℕ) (ht₁ : t₁ ∈ range 4) :
        (∑ t₂ ∈ range 4, (1 / 2 : ℝ) * (1 / 2) *
          (if (t₁ : ℤ) - (t₂ : ℤ) = 0 then (1 : ℝ) else 0) *
          Real.cos (Real.pi / 2 * ((t₁ : ℝ) - (t₂ : ℝ)) * 1)) = 1 / 4 := by
      rw [Finset.sum_eq_single t₁]
      · simp; norm_num
      · exact fun t₂ _ hne ↦ by simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁).elim
    rw [Finset.sum_congr rfl hinner]; simp
  have hcomp_eq :
      blockCompCovDFT 1 4 4 0 (uniformTaper 4) (processAutocov X P) (Real.pi / 2) = 0 := by
    dsimp only [X, P]; rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul]
    simp only [hγ_rw, hu4, zero_mul, sub_zero]
    have hinner (t₁ : ℕ) (ht₁ : t₁ ∈ range 4) :
        (∑ t₂ ∈ range 4, ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) *
          ((if (t₁ : ℤ) - (t₂ : ℤ) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            (((t₁ : ℤ) + (t₂ : ℤ) : ℤ) : ℂ) * (1 : ℂ))) =
          (1 / 4 : ℂ) * Complex.exp (-Complex.I * (((t₁ : ℝ) * Real.pi : ℝ) : ℂ)) := by
      rw [Finset.sum_eq_single t₁]
      · simp only [sub_self, ↓reduceIte, Complex.ofReal_one]
        rw [show ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * 1 = (1 / 4 : ℂ) by
            push_cast; norm_num,
          show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((t₁ : ℤ) + (t₁ : ℤ) : ℤ) : ℂ) *
            (1 : ℂ) = -Complex.I * (((t₁ : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring]
      · exact fun t₂ _ hne ↦ by simp [show (t₁ : ℤ) - (t₂ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁).elim
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hexp_pi (k : ℕ) :
        Complex.exp (-Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [show -Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) =
        (k : ℕ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_ofReal_mul_I]; simp [Real.cos_pi, Real.sin_pi]
    simp_rw [hexp_pi, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hcum_eq : blockCumulantCov 1 4 4 0 (uniformTaper 4) (fourthCumulant X P) (Real.pi / 2) =
      -(1 / 2) := by
    dsimp only [X, P]; rw [blockCumulantCov_apply, one_pow, one_mul]
    simp only [hK_rw, hu4, zero_mul, add_zero]
    have hinner (t₁ : ℕ) (ht₁ : t₁ ∈ range 4) :
        (∑ t₂ ∈ range 4, ∑ t₃ ∈ range 4, ∑ t₄ ∈ range 4,
          (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2) *
          Real.cos (Real.pi / 2 * ((t₁ : ℝ) - (t₂ : ℝ)) * 1) *
          Real.cos (Real.pi / 2 * ((t₃ : ℝ) - (t₄ : ℝ)) * 1) *
          if (t₂ : ℤ) - (t₁ : ℤ) = 0 ∧ (t₃ : ℤ) - (t₁ : ℤ) = 0 ∧
            (t₄ : ℤ) - (t₁ : ℤ) = 0 then (-2 : ℝ) else 0) = -(1 / 8) := by
      rw [Finset.sum_eq_single t₁]
      · rw [Finset.sum_eq_single t₁]
        · rw [Finset.sum_eq_single t₁]
          · simp; norm_num
          · exact fun t₄ _ hne ↦ by simp [show (t₄ : ℤ) - (t₁ : ℤ) ≠ 0 by omega]
          · exact fun hnot ↦ (hnot ht₁).elim
        · exact fun t₃ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [show (t₃ : ℤ) - (t₁ : ℤ) ≠ 0 by omega]
        · exact fun hnot ↦ (hnot ht₁).elim
      · exact fun t₂ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [show (t₂ : ℤ) - (t₁ : ℤ) ≠ 0 by omega]
      · exact fun hnot ↦ (hnot ht₁).elim
    rw [Finset.sum_congr rfl hinner]; simp; norm_num
  have hvar0 : Var[Y 0; P] = 1 / 2 := by
    have hsub : Var[Y 0; P] =
        Var[fun ω' ↦ taperedPeriodogram 1 4 (uniformTaper 4) (fun t ↦ X t ω') (Real.pi / 2);
          P] := by
      simpa only [Y, centeredBlockPeriodogram_def, blockPeriodogram_zero, c] using
        variance_sub_const (hX.memLp_two_taperedPeriodogram zero_le_one 4 (uniformTaper 4)
          (Real.pi / 2)).aemeasurable.aestronglyMeasurable c
    rw [hsub, hX.variance_taperedPeriodogram_eq zero_le_one 4 4 (uniformTaper 4) (Real.pi / 2),
      show (∫ ω', taperedPeriodogram 1 4 (uniformTaper 4) (fun t ↦ X t ω') (Real.pi / 2) ∂P) = c
        from rfl, hc_eq, hcomp_eq, norm_zero, hcum_eq]; norm_num
  have hcov_zero (k : ℕ) : cov[Y 0, Y (k + 1); P] = 0 :=
    (hY_indep.indepFun (by omega : 0 ≠ k + 1)).covariance_eq_zero
      ((hY_Lp12 0).mono_exponent (by norm_num)) ((hY_Lp12 (k + 1)).mono_exponent (by norm_num))
  have hσ_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hσ_sq : (1 / Real.sqrt 2) ^ 2 = Var[Y 0; P] + 2 * ∑' k : ℕ, cov[Y 0, Y (k + 1); P] := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, hvar0]; simp [hcov_zero]
  exact ⟨inferInstance, hX, hX_meas, hY_stat, hY_Lp12 0, hα, hvar0, hcov_zero, hc_eq,
    theorem1c_tendstoInDistribution_centered_welchEstimator_gaussian zero_le_one hX hX_meas
      hY_stat (hY_Lp12 0) hα hσ_pos hσ_sq ⟨aemeasurable_id, Measure.map_id⟩,
    fun μ v hv ↦ theorem1c_not_tendstoInDistribution_nondegenerate_gaussian hX zero_le_one 4
      (by omega : 0 < 4) (isUnitTaper_uniformTaper (by omega : 0 < 4))
      summable_abs_processAutocov_rademacherWhiteNoiseProcess
      summable_abs_fourthCumulant_rademacherWhiteNoiseProcess (Real.pi / 2) hv
      ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- Spatially constant standard Gaussian discrete-time process $X_t(\omega) = \omega(0)$ with
vanishing fourth cumulant $\mathcal{K} \equiv 0$ and non-summable autocovariance
$\gamma(\tau) = 1$. -/
def constGaussianProcess (t : ℤ) (ω' : (Fin 2 → ℤ) → ℝ) : ℝ :=
  constGaussianSpatialField ![t, 0] ω'

/-- Definitional equality for `constGaussianProcess`. -/
lemma constGaussianProcess_def (t : ℤ) : constGaussianProcess t =
    fun ω' : (Fin 2 → ℤ) → ℝ ↦ constGaussianSpatialField ![t, 0] ω' := by rfl

/-- Pointwise evaluation of `constGaussianProcess`. -/
@[simp, grind =]
lemma constGaussianProcess_apply (t : ℤ) (ω' : (Fin 2 → ℤ) → ℝ) :
    constGaussianProcess t ω' = constGaussianSpatialField ![t, 0] ω' := by rfl

/-- `constGaussianProcess` is fourth-order stationary under `stdGaussianSpatialMeasure`. -/
theorem isFourthOrderStationary_constGaussianProcess :
    IsFourthOrderStationary constGaussianProcess stdGaussianSpatialMeasure := by
  have hg := isSpatialWhiteNoiseL4_gaussianSpatialField
  have ht_eq (t : ℤ) : constGaussianProcess t = gaussianSpatialField 0 := funext fun _ ↦ by simp
  refine isFourthOrderStationary_iff.mpr ⟨fun t ↦ ht_eq t ▸ hg.memLp_four 0,
    fun t ↦ ht_eq t ▸ hg.integral_eq_zero 0, fun _ _ ↦ by simp_rw [ht_eq],
    fun _ _ _ _ ↦ by simp_rw [ht_eq]⟩

/-- The autocovariance of `constGaussianProcess` equals $1$ at every lag $\tau \in \mathbb{Z}$. -/
theorem processAutocov_constGaussianProcess_eq_one (τ : ℤ) :
    processAutocov constGaussianProcess stdGaussianSpatialMeasure τ = 1 := by
  rw [processAutocov_apply]
  simpa only [constGaussianProcess_apply, constGaussianSpatialField_apply,
    gaussianSpatialField_apply, ← sq] using
    isSpatialWhiteNoiseL4_gaussianSpatialField.integral_sq_eq 0

/-- The fourth-order cumulant of `constGaussianProcess` vanishes identically at all lags. -/
theorem fourthCumulant_constGaussianProcess_eq_zero (τ₁ τ₂ τ₃ : ℤ) :
    fourthCumulant constGaussianProcess stdGaussianSpatialMeasure τ₁ τ₂ τ₃ = 0 := by
  rw [fourthCumulant_apply]; simp_rw [processAutocov_constGaussianProcess_eq_one]
  have h4 : (∫ ω', constGaussianProcess 0 ω' * constGaussianProcess τ₁ ω' *
      constGaussianProcess τ₂ ω' * constGaussianProcess τ₃ ω' ∂stdGaussianSpatialMeasure) =
      3 := by
    simpa only [constGaussianProcess_apply, constGaussianSpatialField_apply,
      gaussianSpatialField_apply, show ∀ r : ℝ, r * r * r * r = r ^ 4 from fun _ ↦ by ring] using
      isSpatialWhiteNoiseL4_gaussianSpatialField.integral_pow_four_eq 0
  rw [h4]; norm_num

/-- Absolute summability of the fourth-order cumulant of `constGaussianProcess`. -/
theorem summable_abs_fourthCumulant_constGaussianProcess :
    Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant constGaussianProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) := by
  simp_rw [fourthCumulant_constGaussianProcess_eq_zero, abs_zero]; exact summable_zero

/-- The autocovariance of `constGaussianProcess` is not absolutely summable over $\mathbb{Z}$,
refuting the claim that absolute convergence of the fourth-order cumulant implies absolute
summability of the autocovariance sequence. -/
theorem not_summable_abs_processAutocov_constGaussianProcess :
    ¬ Summable (fun τ : ℤ ↦
      |processAutocov constGaussianProcess stdGaussianSpatialMeasure τ|) := by
  intro hsum; simp_rw [processAutocov_constGaussianProcess_eq_one, abs_one] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_cofinite_zero)

/-- Concrete Gaussian white-noise refutation of Theorem 1b under `IsUnitTaper` alone using
`twoPointUnitTaper`: no $\omega$-independent constant $c$ satisfies $\mathrm{Var}[\bar{I}_L] -
c\,\mathrm{Var}[I_L] \to 0$. -/
theorem theorem1b_not_exists_const_twoPointUnitTaper_gaussian :
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure ∧
    (∀ L : ℕ, 2 ≤ L → IsUnitTaper L twoPointUnitTaper) ∧
    Summable (fun τ : ℤ ↦ |processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ|) ∧
    Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) ∧
    Real.sin (Real.pi / 2 * 1) ≠ 0 ∧ Real.sin (Real.pi / 4 * 1) ≠ 0 ∧
    ¬ ∃ c : ℝ,
      Tendsto (fun L : ℕ ↦
        Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper
          (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2); stdGaussianSpatialMeasure] -
          c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper
            (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2);
            stdGaussianSpatialMeasure]) atTop (nhds 0) ∧
      Tendsto (fun L : ℕ ↦
        Var[fun ω' ↦ welchEstimator 1 2 L 1 twoPointUnitTaper
          (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 4); stdGaussianSpatialMeasure] -
          c * Var[fun ω' ↦ taperedPeriodogram 1 L twoPointUnitTaper
            (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 4);
            stdGaussianSpatialMeasure]) atTop (nhds 0) := by
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) := by
    simp_rw [fourthCumulant_gaussianWhiteNoiseProcess, abs_zero]; exact summable_zero
  exact ⟨isFourthOrderStationary_gaussianWhiteNoiseProcess,
    fun _ hL ↦ isUnitTaper_twoPointUnitTaper hL,
    summable_abs_processAutocov_gaussianWhiteNoiseProcess, hK,
    by simp [Real.sin_pi_div_two],
    by rw [mul_one, Real.sin_pi_div_four]; positivity,
    theorem1b_not_exists_const_twoPointUnitTaper isFourthOrderStationary_gaussianWhiteNoiseProcess
      processAutocov_gaussianWhiteNoiseProcess fourthCumulant_gaussianWhiteNoiseProcess⟩

/-- Concrete Gaussian white-noise refutation of Theorem 1b under `IsUnitTaper` alone at fixed
frequency $\omega = \pi/2$ and $50\%$ overlap using `oscTwoPointTaper`. -/
theorem theorem1b_not_exists_const_oscTwoPointTaper_gaussian :
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure ∧
    (∀ L : ℕ, 0 < L → IsUnitTaper L (oscTwoPointTaper L)) ∧
    Summable (fun τ : ℤ ↦ |processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ|) ∧
    Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) ∧
    Real.sin (Real.pi / 2 * 1) ≠ 0 ∧
    ¬ ∃ c : ℝ, Tendsto (fun L : ℕ ↦
      Var[fun ω' ↦ welchEstimator 1 2 L (L / 2) (oscTwoPointTaper L)
        (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2); stdGaussianSpatialMeasure] -
        c * Var[fun ω' ↦ taperedPeriodogram 1 L (oscTwoPointTaper L)
          (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2);
          stdGaussianSpatialMeasure]) atTop (nhds 0) := by
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) := by
    simp_rw [fourthCumulant_gaussianWhiteNoiseProcess, abs_zero]; exact summable_zero
  exact ⟨isFourthOrderStationary_gaussianWhiteNoiseProcess,
    fun _ hL ↦ isUnitTaper_oscTwoPointTaper hL,
    summable_abs_processAutocov_gaussianWhiteNoiseProcess, hK,
    by simp [Real.sin_pi_div_two],
    theorem1b_not_exists_const_oscTwoPointTaper isFourthOrderStationary_gaussianWhiteNoiseProcess
      processAutocov_gaussianWhiteNoiseProcess fourthCumulant_gaussianWhiteNoiseProcess⟩

/-- Dirac-delta point-mass unit taper $h_t = \mathbf{1}_{t=0}$. -/
def deltaZeroTaper (t : ℕ) : ℝ := if t = 0 then 1 else 0

/-- Function-level definitional equality for `deltaZeroTaper`. -/
lemma deltaZeroTaper_def : deltaZeroTaper = fun t : ℕ ↦ if t = 0 then 1 else 0 := by rfl

/-- Pointwise evaluation of `deltaZeroTaper`. -/
@[simp, grind =] lemma deltaZeroTaper_apply (t : ℕ) :
    deltaZeroTaper t = if t = 0 then 1 else 0 := by rfl

/-- `deltaZeroTaper` is a unit data taper for every positive block length $L > 0$. -/
theorem isUnitTaper_deltaZeroTaper {L : ℕ} (hL : 0 < L) : IsUnitTaper L deltaZeroTaper := by
  rw [isUnitTaper_iff, Finset.sum_eq_single 0]
  · simp
  · exact fun t _ ht ↦ by simp [ht]
  · exact fun h0 ↦ (h0 (mem_range.mpr hL)).elim

private lemma variance_deltaZeroTaper_eval {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0)
    {M L S : ℕ} (hM : 0 < M) (hL : 0 < L) (hS : 0 < S) (ω : ℝ) :
    Var[fun ω' ↦ taperedPeriodogram 1 L deltaZeroTaper (fun t ↦ X t ω') ω; P] = 2 ∧
      (∫ ω', welchEstimator 1 M L S deltaZeroTaper (fun t ↦ X t ω') ω ∂P) = 1 ∧
      Var[fun ω' ↦ welchEstimator 1 M L S deltaZeroTaper (fun t ↦ X t ω') ω; P] =
        2 / (M : ℝ) := by
  have h0_mem : 0 ∈ range L := mem_range.mpr hL
  have h_int_single :
      (∫ ω', taperedPeriodogram 1 L deltaZeroTaper (fun t ↦ X t ω') ω ∂P) = 1 := by
    rw [integral_taperedPeriodogram_eq_double_sum hX zero_le_one L deltaZeroTaper ω, one_mul,
      Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
    · rw [Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
      · rw [sub_self, hγ0]; simp
      · exact fun t₂ _ ht₂ ↦ by simp [ht₂]
    · exact fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun t₂ _ ↦ by simp [ht₁]
  have h_int_welch :
      (∫ ω', welchEstimator 1 M L S deltaZeroTaper (fun t ↦ X t ω') ω ∂P) = 1 := by
    rw [integral_welchEstimator_eq_integral_taperedPeriodogram hX zero_le_one hM L S deltaZeroTaper
      ω, h_int_single]
  have hcross (d : ℕ) :
      blockCrossCovDFT 1 L S (d : ℤ) deltaZeroTaper (processAutocov X P) ω =
        if d = 0 then 1 else 0 := by
    rw [blockCrossCovDFT_apply, Complex.ofReal_one, one_mul,
      Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
    · rw [Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
      · rcases eq_or_ne d 0 with rfl | hd
        · rw [hγ0]; simp
        · have hlag : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - ((d : ℕ) : ℤ) * (S : ℤ) ≠ 0 := by
            simp only [Nat.cast_zero, sub_self, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero,
              Int.natCast_eq_zero]
            rintro (rfl | hs0)
            · exact hd rfl
            · exact hS.ne' hs0
          rw [hγ0, ite_eq_right hlag]; simp [hd]
      · exact fun t₂ _ ht₂ ↦ by simp [ht₂]
    · exact fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun t₂ _ ↦ by simp [ht₁]
  have hcomp (d : ℕ) :
      blockCompCovDFT 1 L S (d : ℤ) deltaZeroTaper (processAutocov X P) ω =
        if d = 0 then 1 else 0 := by
    rw [blockCompCovDFT_apply, Complex.ofReal_one, one_mul,
      Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
    · rw [Finset.sum_eq_single 0 _ (fun h ↦ (h h0_mem).elim)]
      · rcases eq_or_ne d 0 with rfl | hd
        · rw [hγ0]; simp
        · have hlag : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - ((d : ℕ) : ℤ) * (S : ℤ) ≠ 0 := by
            simp only [Nat.cast_zero, sub_self, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero,
              Int.natCast_eq_zero]
            rintro (rfl | hs0)
            · exact hd rfl
            · exact hS.ne' hs0
          rw [hγ0, ite_eq_right hlag]; simp [hd]
      · exact fun t₂ _ ht₂ ↦ by simp [ht₂]
    · exact fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun t₂ _ ↦ by simp [ht₁]
  have hcum (d : ℤ) : blockCumulantCov 1 L S d deltaZeroTaper (fourthCumulant X P) ω = 0 := by
    simp only [blockCumulantCov_apply, hK0, mul_zero, sum_const_zero]
  have hvar_single :
      Var[fun ω' ↦ taperedPeriodogram 1 L deltaZeroTaper (fun t ↦ X t ω') ω; P] = 2 := by
    rw [hX.variance_taperedPeriodogram_eq zero_le_one L S deltaZeroTaper ω, h_int_single]
    have hcomp0 := hcomp 0; simp only [Nat.cast_zero, ↓reduceIte] at hcomp0
    rw [hcomp0, hcum, norm_one]; norm_num
  have hvar_welch :
      Var[fun ω' ↦ welchEstimator 1 M L S deltaZeroTaper (fun t ↦ X t ω') ω; P] =
        2 / (M : ℝ) := by
    rw [variance_welchEstimator_eq_sum_add_two_sum_cov hX zero_le_one M L S deltaZeroTaper ω]
    have hsum_d :
        ∑ m ∈ range M, Var[fun ω' ↦ blockPeriodogram 1 L S m deltaZeroTaper
          (fun t ↦ X t ω') ω; P] = 2 * (M : ℝ) := by
      simp_rw [hX.variance_blockPeriodogram_eq zero_le_one L S _ deltaZeroTaper ω, hvar_single,
        sum_const, card_range, nsmul_eq_mul]; ring
    have hsum_od :
        ∑ m ∈ range M, ∑ m' ∈ Ioo m M, cov[fun ω' ↦ blockPeriodogram 1 L S m deltaZeroTaper
          (fun t ↦ X t ω') ω, fun ω' ↦ blockPeriodogram 1 L S m' deltaZeroTaper
          (fun t ↦ X t ω') ω; P] = 0 :=
      sum_eq_zero fun m _ ↦ sum_eq_zero fun m' hm' ↦ by
        have hmm' : m < m' := (mem_Ioo.mp hm').1
        rw [hX.covariance_blockPeriodogram_eq zero_le_one L S m m' deltaZeroTaper ω,
          show (m' : ℤ) - (m : ℤ) = (((m' - m : ℕ) : ℤ)) by omega,
          hcross (m' - m), hcomp (m' - m), hcum]
        simp [show m' - m ≠ 0 by omega]
    rw [hsum_d, hsum_od, mul_zero, add_zero]
    field_simp [(Nat.cast_pos.mpr hM).ne']
  exact ⟨hvar_single, h_int_welch, hvar_welch⟩

private lemma not_isBigOInProb_deltaZeroTaper_of_tendsto {X : ℤ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsFourthOrderStationary X P)
    (hγ0 : ∀ τ : ℤ, processAutocov X P τ = if τ = 0 then 1 else 0)
    (hK0 : ∀ τ₁ τ₂ τ₃ : ℤ, fourthCumulant X P τ₁ τ₂ τ₃ = 0)
    {S : ℕ → ℕ} (hS_pos : ∀ L : ℕ, 0 < S L) (ω : ℝ) {r : ℕ × ℕ → ℝ}
    (hr : Tendsto r (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0)) :
    ¬ IsBigOInProb P (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram 1 p.2 deltaZeroTaper (fun t ↦ X t u) ω; P] -
          (welchEstimator 1 p.1 p.2 (S p.2) deltaZeroTaper (fun t ↦ X t ω') ω) ^ 2) r := by
  rw [isBigOInProb_iff]; intro hbig
  rcases hbig (1 / 2) (by norm_num) with ⟨C, hC_pos, hev⟩
  have hsmall : ∀ᶠ p : ℕ × ℕ in atTop, C * |r p| ≤ 7 / 16 := by
    filter_upwards [Metric.tendsto_nhds.mp (hr.abs.const_mul C) (7 / 16) (by norm_num)] with p hp
    rw [Real.dist_eq, abs_zero, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hC_pos.le (abs_nonneg _))] at hp
    exact hp.le
  rcases (hev.and (hsmall.and (eventually_ge_atTop (65, 1)))).exists with
    ⟨p, hp_prob, hCr_le, hp1, hp2⟩
  have hM : 0 < p.1 := by omega
  have hL : 0 < p.2 := by omega
  rcases variance_deltaZeroTaper_eval hX hγ0 hK0 hM hL (hS_pos p.2) ω with
    ⟨hvar_s, hmean, hvar_w⟩
  let W : Ω → ℝ := fun ω' ↦ welchEstimator 1 p.1 p.2 (S p.2) deltaZeroTaper (fun t ↦ X t ω') ω
  have hmem := hX.memLp_two_welchEstimator zero_le_one p.1 p.2 (S p.2) deltaZeroTaper ω
  have hsq : Integrable (fun ω' ↦ (W ω' - 1) ^ 2) P := (hmem.sub (memLp_const 1)).integrable_sq
  have h_int_sq : (∫ ω', (W ω' - 1) ^ 2 ∂P) = 2 / (p.1 : ℝ) := by
    rw [← hvar_w, variance_eq_integral hmem.aemeasurable, hmean]
  have hsub_w : {ω' : Ω | (1 / 4 : ℝ) ≤ |W ω' - 1|} ⊆
      {x : Ω | ENNReal.ofReal ((1 / 4 : ℝ) ^ 2) ≤ ENNReal.ofReal ((W x - 1) ^ 2)} :=
    fun ω' (hω' : (1 / 4 : ℝ) ≤ |W ω' - 1|) ↦ ENNReal.ofReal_le_ofReal (by
      rw [← sq_abs (W ω' - 1)]; exact pow_le_pow_left₀ (by norm_num) hω' 2)
  have hmk := (mul_le_mul_of_nonneg_left (measure_mono hsub_w) (by positivity)).trans
    (mul_meas_ge_le_lintegral₀ hsq.aemeasurable.ennreal_ofReal (ENNReal.ofReal ((1 / 4 : ℝ) ^ 2)))
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    h_int_sq] at hmk
  have hr_prob := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def,
    ENNReal.toReal_ofReal (by positivity)] at hr_prob
  have h_tail : P.real {ω' : Ω | (1 / 4 : ℝ) ≤ |W ω' - 1|} < 1 / 2 := by
    have hp1_real : (65 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have hdiv : 2 / (p.1 : ℝ) ≤ 2 / 65 :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hp1_real
    linarith
  have huniv : Set.univ ⊆
      {ω' : Ω | C * |r p| ≤
        |Var[fun u ↦ taperedPeriodogram 1 p.2 deltaZeroTaper (fun t ↦ X t u) ω; P] -
          W ω' ^ 2|} ∪ {ω' : Ω | (1 / 4 : ℝ) ≤ |W ω' - 1|} := fun ω' _ ↦ by
    rw [hvar_s]; by_cases hw : (1 / 4 : ℝ) ≤ |W ω' - 1|
    · exact Or.inr hw
    · left; push Not at hw; rw [abs_lt] at hw
      have hWsq : W ω' ^ 2 < 25 / 16 := by nlinarith
      exact hCr_le.trans (le_abs.mpr (Or.inl (by linarith)))
  have h_sum : (1 : ℝ) ≤
      P.real {ω' : Ω | C * |r p| ≤
        |Var[fun u ↦ taperedPeriodogram 1 p.2 deltaZeroTaper (fun t ↦ X t u) ω; P] -
          W ω' ^ 2|} +
      P.real {ω' : Ω | (1 / 4 : ℝ) ≤ |W ω' - 1|} := by
    simpa only [probReal_univ] using
      (measureReal_mono huniv (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

private lemma tendsto_prod_fst_atTop :
    Tendsto (Prod.fst : ℕ × ℕ → ℕ) (Filter.atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun N ↦ (eventually_ge_atTop (N, 0)).mono fun _ h ↦ h.1

private lemma tendsto_prod_snd_atTop :
    Tendsto (Prod.snd : ℕ × ℕ → ℕ) (Filter.atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun N ↦ (eventually_ge_atTop (0, N)).mono fun _ h ↦ h.2

/-- **Refutation of Theorem 2a under `IsUnitTaper` alone** on `gaussianWhiteNoiseProcess` at
$\Delta = 1$, $S_L = \max(1, L)$, $\omega = \pi/2$, using `deltaZeroTaper`. -/
theorem theorem2a_not_isBigOInProb_deltaZeroTaper_gaussian :
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure ∧
    (0 : ℝ) < 1 ∧ (0 : ℕ) < 1 ∧ (∀ L : ℕ, 0 < max 1 L) ∧ (∀ L : ℕ, L ≤ 1 * max 1 L) ∧
    (∀ L : ℕ, 0 < L → IsUnitTaper L deltaZeroTaper) ∧
    Summable (fun τ : ℤ ↦ |processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ|) ∧
    (∀ τ₁ τ₂ τ₃ : ℤ,
      fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ₁ τ₂ τ₃ = 0) ∧
    Real.sin (Real.pi / 2 * 1) ≠ 0 ∧
    ¬ IsBigOInProb stdGaussianSpatialMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram 1 p.2 deltaZeroTaper
          (fun t ↦ gaussianWhiteNoiseProcess t u) (Real.pi / 2); stdGaussianSpatialMeasure] -
          (welchEstimator 1 p.1 p.2 (max 1 p.2) deltaZeroTaper
            (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2)) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2) := by
  have h1 : Tendsto (fun M : ℕ ↦ 1 / Real.sqrt (M : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div, ← Real.sqrt_inv]
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun L : ℕ ↦ (Real.log (L : ℝ)) ^ 2 / (L : ℝ) ^ 2) atTop (nhds 0) := by
    have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).pow 2
    simpa only [Function.comp_def, id_eq, div_pow, zero_pow two_ne_zero] using hlog
  have hrate : Tendsto
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + (Real.log (p.2 : ℝ)) ^ 2 / (p.2 : ℝ) ^ 2)
      (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0) := by
    simpa only [Function.comp_def, add_zero] using
      (h1.comp tendsto_prod_fst_atTop).add (h2.comp tendsto_prod_snd_atTop)
  exact ⟨isFourthOrderStationary_gaussianWhiteNoiseProcess, zero_lt_one, one_pos,
    fun L ↦ lt_max_of_lt_left one_pos, fun L ↦ by omega,
    fun _ hL ↦ isUnitTaper_deltaZeroTaper hL,
    summable_abs_processAutocov_gaussianWhiteNoiseProcess,
    fourthCumulant_gaussianWhiteNoiseProcess, by simp [Real.sin_pi_div_two],
    not_isBigOInProb_deltaZeroTaper_of_tendsto isFourthOrderStationary_gaussianWhiteNoiseProcess
      processAutocov_gaussianWhiteNoiseProcess fourthCumulant_gaussianWhiteNoiseProcess
      (S := fun L ↦ max 1 L) (fun L ↦ lt_max_of_lt_left one_pos) (Real.pi / 2) hrate⟩

/-- **Refutation of Theorem 2b under `IsUnitTaper` alone** on `gaussianWhiteNoiseProcess` at
$\Delta = 1$, $S_L = \max(1, L)$, $\omega = \pi/2$, using `deltaZeroTaper`. -/
theorem theorem2b_not_isBigOInProb_deltaZeroTaper_gaussian :
    IsFourthOrderStationary gaussianWhiteNoiseProcess stdGaussianSpatialMeasure ∧
    (0 : ℝ) < 1 ∧ (0 : ℕ) < 1 ∧ (∀ L : ℕ, 0 < max 1 L) ∧ (∀ L : ℕ, L ≤ 1 * max 1 L) ∧
    (∀ L : ℕ, 0 < L → IsUnitTaper L deltaZeroTaper) ∧
    Summable (fun τ : ℤ ↦ |processAutocov gaussianWhiteNoiseProcess stdGaussianSpatialMeasure τ|) ∧
    Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) ∧
    Real.sin (Real.pi / 2 * 1) ≠ 0 ∧
    ¬ IsBigOInProb stdGaussianSpatialMeasure (Filter.atTop : Filter (ℕ × ℕ))
      (fun p ω' ↦
        Var[fun u ↦ taperedPeriodogram 1 p.2 deltaZeroTaper
          (fun t ↦ gaussianWhiteNoiseProcess t u) (Real.pi / 2); stdGaussianSpatialMeasure] -
          (welchEstimator 1 p.1 p.2 (max 1 p.2) deltaZeroTaper
            (fun t ↦ gaussianWhiteNoiseProcess t ω') (Real.pi / 2)) ^ 2)
      (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ)) := by
  have h1 : Tendsto (fun M : ℕ ↦ 1 / Real.sqrt (M : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div, ← Real.sqrt_inv]
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (nhds 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun p : ℕ × ℕ ↦ 1 / Real.sqrt (p.1 : ℝ) + 1 / (p.2 : ℝ))
      (Filter.atTop : Filter (ℕ × ℕ)) (nhds 0) := by
    simpa only [Function.comp_def, add_zero] using
      (h1.comp tendsto_prod_fst_atTop).add (h2.comp tendsto_prod_snd_atTop)
  have hK : Summable (fun q : ℤ × ℤ × ℤ ↦
      |fourthCumulant gaussianWhiteNoiseProcess stdGaussianSpatialMeasure q.1 q.2.1 q.2.2|) := by
    simp_rw [fourthCumulant_gaussianWhiteNoiseProcess, abs_zero]; exact summable_zero
  exact ⟨isFourthOrderStationary_gaussianWhiteNoiseProcess, zero_lt_one, one_pos,
    fun L ↦ lt_max_of_lt_left one_pos, fun L ↦ by omega,
    fun _ hL ↦ isUnitTaper_deltaZeroTaper hL,
    summable_abs_processAutocov_gaussianWhiteNoiseProcess, hK,
    by simp [Real.sin_pi_div_two],
    not_isBigOInProb_deltaZeroTaper_of_tendsto isFourthOrderStationary_gaussianWhiteNoiseProcess
      processAutocov_gaussianWhiteNoiseProcess fourthCumulant_gaussianWhiteNoiseProcess
      (S := fun L ↦ max 1 L) (fun L ↦ lt_max_of_lt_left one_pos) (Real.pi / 2) hrate⟩

end ConcreteWitnesses

end Papers.arxiv_2312_13643
