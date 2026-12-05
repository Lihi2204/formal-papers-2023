module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "On Delay-Doppler
   Plane Orthogonal Pulse", arXiv:2301.06721 (v1), https://arxiv.org/abs/2301.06721, DOI:
   https://doi.org/10.1109/GLOBECOM48099.2022.10001406. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2301_06721.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frequency-Domain Representation of the Delay-Doppler Plane Orthogonal Pulse

This module formalizes the frequency-domain representation of the delay-Doppler plane orthogonal
pulse (DDOP) from Hai Lin and Jinhong Yuan, *"On Delay-Doppler Plane Orthogonal Pulse"*
(`arXiv:2301.06721v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.06721».ddChannelSpread`, `Papers.«arxiv-2301.06721».ddChannelSpread_apply`,
  `Papers.«arxiv-2301.06721».oddm_dof_eq`: equivalent delay-Doppler channel spreading distribution
  $h(\tau, \nu) = \sum_{p=1}^P h_p \delta(\tau - \tau_p)\delta(\nu - \nu_p)$ in `𝓢'(ℝ × ℝ, ℂ)` and
  time-frequency degrees-of-freedom identity $W_0 T_0 = M N$.
- `Papers.«arxiv-2301.06721».diracComb`, `Papers.«arxiv-2301.06721».diracComb_apply`,
  `Papers.«arxiv-2301.06721».fourier_diracComb`: impulse train $\dot{u}(t)$ in `𝓢'(ℝ, ℂ)` and
  distributional Poisson summation $\dot{U}(f) = \frac{1}{T}\sum_{n} \delta(f - \frac{n}{T})$.
- `Papers.«arxiv-2301.06721».unitRectWindow`, `Papers.«arxiv-2301.06721».windowedDiracComb`,
  `Papers.«arxiv-2301.06721».ddop_shift_half_eq_sum_sym`,
  `Papers.«arxiv-2301.06721».ddop_shift_half_eq_tsum_unitRectWindow`,
  `Papers.«arxiv-2301.06721».fourierIntegral_unitRectWindow_shift`: unit-amplitude rectangular
  window, windowed impulse-train convolution, and window Fourier transform.
- `Papers.«arxiv-2301.06721».fourierIntegral_ddop_eq_sum`,
  `Papers.«arxiv-2301.06721».fourierIntegral_ddop_of_mul_not_int`,
  `Papers.«arxiv-2301.06721».fourierIntegral_ddop_of_mul_eq_int`,
  `Papers.«arxiv-2301.06721».ddop_sinc_series_tendsto`,
  `Papers.«arxiv-2301.06721».ddop_fourier_conv_window_tendsto`: closed-form DDOP spectrum $U(f)$
  and symmetric partial-sum sinc-series convergence via Mittag-Leffler cosecant expansion.
- `Papers.«arxiv-2301.06721».literalPaperUfeq`,
  `Papers.«arxiv-2301.06721».literal_ufeq_counterexample`,
  `Papers.«arxiv-2301.06721».rectPulse_window_normalization_counterexample`: intended-domain SRN
  pulse counterexamples for the literal prefactor and window-amplitude conventions.

## Source correspondence

- Section III-A, Eq. (5) `\label{ddchannel}` and Section VI-B DoF relation:
  `ddChannelSpread`, `ddChannelSpread_apply`, `oddm_dof_eq`.
- Section VI-A impulse train $\dot{u}(t)$ and $\dot{U}(f)$: `diracComb`, `fourier_diracComb`.
- Section VI-A, Eq. (21) and first line of Eq. (22): `unitRectWindow`, `windowedDiracComb`,
  `ddop_shift_half_eq_sum_sym`, `ddop_shift_half_eq_tsum_unitRectWindow`,
  `fourierIntegral_unitRectWindow_shift`.
- Section VI-A, Eq. (22) `\label{ufeq}`: `fourierIntegral_ddop_eq_sum`,
  `fourierIntegral_ddop_of_mul_not_int`, `fourierIntegral_ddop_of_mul_eq_int`,
  `ddop_sinc_series_tendsto`, `ddop_fourier_conv_window_tendsto`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter
open scoped BigOperators FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2301_06721

/-! ### Delay-Doppler Channel Spreading Model and Time-Frequency Degrees of Freedom -/

/-- Equivalent discrete delay-Doppler channel spreading distribution
$h(\tau, \nu) = \sum_{p=1}^{P} h_p \delta(\tau - \tau_p)\delta(\nu - \nu_p)$ with
$\tau_p = l_p / W_0$ and $\nu_p = k_p / T_0$ from Eq. (5) (`\label{ddchannel}`). -/
def ddChannelSpread {P : ℕ} (W₀ T₀ : ℝ) (h : Fin P → ℂ) (l k : Fin P → ℤ) : 𝓢'(ℝ × ℝ, ℂ) :=
  ∑ p : Fin P, h p • TemperedDistribution.delta ((l p : ℝ) / W₀, (k p : ℝ) / T₀)

theorem ddChannelSpread_def {P : ℕ} (W₀ T₀ : ℝ) (h : Fin P → ℂ) (l k : Fin P → ℤ) :
    ddChannelSpread W₀ T₀ h l k =
      ∑ p : Fin P, h p • TemperedDistribution.delta ((l p : ℝ) / W₀, (k p : ℝ) / T₀) := by rfl

@[simp]
theorem ddChannelSpread_apply {P : ℕ} (W₀ T₀ : ℝ) (h : Fin P → ℂ) (l k : Fin P → ℤ)
    (φ : 𝓢(ℝ × ℝ, ℂ)) :
    ddChannelSpread W₀ T₀ h l k φ =
      ∑ p : Fin P, h p * φ ((l p : ℝ) / W₀, (k p : ℝ) / T₀) := by
  simp [ddChannelSpread_def]

/-- For ODDM sampling rate $W_0 = M / T$ and frame duration $T_0 = N T$ ($T \ne 0$), the
time-bandwidth degrees-of-freedom product satisfies $W_0 T_0 = M N$ (Section VI-B). -/
theorem oddm_dof_eq {T : ℝ} (hT : T ≠ 0) (M N : ℕ) :
    ((M : ℝ) / T) * ((N : ℝ) * T) = (M : ℝ) * (N : ℝ) := by
  field_simp [hT]

/-! ### Impulse Train (Dirac Comb) in `𝓢'(ℝ, ℂ)` and Distributional Poisson Summation -/

private lemma summable_inv_one_add_abs_sq :
    Summable (fun n : ℤ ↦ 1 / (1 + |(n : ℝ)|) ^ 2) := by
  have hdom : Summable (fun n : ℤ ↦ |(n : ℝ)| ^ (-2 : ℝ)) :=
    Real.summable_abs_int_rpow one_lt_two
  have h0 : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hdom.add h0)
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hrpow : |(n : ℝ)| ^ (-2 : ℝ) = 1 / |(n : ℝ)| ^ 2 := by
      rw [Real.rpow_neg hpos.le, one_div]; norm_cast
    simp only [hn, ↓reduceIte, add_zero, hrpow]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) (by nlinarith)

private lemma norm_schwartz_int_le (φ : 𝓢(ℝ, ℂ)) (n : ℤ) :
    ‖φ (n : ℝ)‖ ≤ 4 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) *
      (1 / (1 + |(n : ℝ)|) ^ 2) := by
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, 0)) (k := 2) (n := 0)
    le_rfl le_rfl φ (n : ℝ)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  change (1 + |(n : ℝ)|) ^ 2 * ‖φ (n : ℝ)‖ ≤
    2 ^ 2 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) at h1
  norm_num at h1
  exact ((le_div_iff₀' (by positivity : 0 < (1 + |(n : ℝ)|) ^ 2)).mpr h1).trans_eq (by ring)

private lemma summable_schwartz_int (φ : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ ↦ φ (n : ℝ)) :=
  Summable.of_norm_bounded (summable_inv_one_add_abs_sq.mul_left _) (norm_schwartz_int_le φ)

private def unitDiracCombCLM : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ : 𝓢(ℝ, ℂ) ↦ ∑' n : ℤ, φ (n : ℝ))
    (fun φ ψ ↦ (summable_schwartz_int φ).tsum_add (summable_schwartz_int ψ))
    (fun c φ ↦ by simp [tsum_mul_left])
    ⟨Finset.Iic (2, 0), 4 * ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 2,
      mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity), fun φ ↦ by
        have hnorm := (summable_schwartz_int φ).norm
        refine (norm_tsum_le_tsum_norm hnorm).trans ((Summable.tsum_le_tsum
          (norm_schwartz_int_le φ) hnorm (summable_inv_one_add_abs_sq.mul_left _)).trans_eq ?_)
        rw [tsum_mul_left]; ring⟩

private def scaleRealCLE (T : ℝ) (hT : T ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := x * T
  map_add' x y := add_mul x y T
  map_smul' _ _ := by simp [mul_assoc]
  invFun x := x / T
  left_inv x := mul_div_cancel_right₀ x hT
  right_inv x := div_mul_cancel₀ x hT
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def diracCombAux (T : ℝ) (hT : T ≠ 0) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    (unitDiracCombCLM.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE T hT)))

private lemma hasSum_delta_diracCombAux {T : ℝ} (hT : T ≠ 0) :
    HasSum (fun n : ℤ ↦ TemperedDistribution.delta ((n : ℝ) * T)) (diracCombAux T hT) := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]; intro φ
  have heval : ∀ s : Finset ℤ,
      (∑ n ∈ s, TemperedDistribution.delta ((n : ℝ) * T)) φ = ∑ n ∈ s, φ ((n : ℝ) * T) :=
    fun s ↦ map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ) _ s
  simp_rw [heval]
  exact (summable_schwartz_int
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE T hT) φ)).hasSum

private lemma tsum_int_const {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] (c : G) : (∑' _ : ℤ, c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine tsum_eq_zero_of_not_summable fun hsum ↦ hc ?_
    exact tendsto_nhds_unique (l := (cofinite : Filter ℤ)) (f := fun _ : ℤ ↦ c)
      tendsto_const_nhds hsum.tendsto_cofinite_zero

/-- Impulse train (Dirac comb) $\dot{u}(t) = \sum_{n=-\infty}^{\infty} \delta(t - nT)$ as a
tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def diracComb (T : ℝ) : 𝓢'(ℝ, ℂ) :=
  ∑' n : ℤ, TemperedDistribution.delta ((n : ℝ) * T)

theorem diracComb_def (T : ℝ) :
    diracComb T = ∑' n : ℤ, TemperedDistribution.delta ((n : ℝ) * T) := by rfl

/-- For `T ≠ 0`, the bi-infinite family of Dirac deltas `δ(· - nT)` converges unconditionally in
`𝓢'(ℝ, ℂ)` to `diracComb T`. -/
theorem hasSum_delta_diracComb {T : ℝ} (hT : T ≠ 0) :
    HasSum (fun n : ℤ ↦ TemperedDistribution.delta ((n : ℝ) * T)) (diracComb T) := by
  rw [diracComb_def, (hasSum_delta_diracCombAux hT).tsum_eq]
  exact hasSum_delta_diracCombAux hT

@[simp]
theorem diracComb_zero : diracComb 0 = 0 := by
  simp only [diracComb_def, mul_zero]
  exact tsum_int_const (TemperedDistribution.delta (0 : ℝ))

@[simp]
theorem diracComb_apply (T : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    diracComb T φ = ∑' n : ℤ, φ ((n : ℝ) * T) := by
  by_cases hT : T = 0
  · subst hT; simp only [diracComb_zero, zero_apply, mul_zero]; exact (tsum_int_const (φ 0)).symm
  · rw [diracComb_def, (hasSum_delta_diracCombAux hT).tsum_eq]; rfl

/-- Distributional Poisson summation: for $T > 0$, the Fourier transform of the impulse train
$\dot{u}(t) = \sum_{n=-\infty}^{\infty} \delta(t - nT)$ is
$\dot{U}(f) = \frac{1}{T}\sum_{n=-\infty}^{\infty} \delta(f - \frac{n}{T})$. -/
theorem fourier_diracComb {T : ℝ} (hT : 0 < T) :
    𝓕 (diracComb T) = ((1 / T : ℝ) : ℂ) • diracComb (1 / T) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, smul_apply, diracComb_apply, diracComb_apply, smul_eq_mul]
  have hT_ne : T ≠ 0 := hT.ne'
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE (1 / T) (one_div_ne_zero hT_ne)) φ
  have hψ_apply : ∀ x : ℝ, ψ x = φ (x / T) := fun x ↦ by
    change φ (x * (1 / T)) = φ (x / T); rw [mul_one_div]
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier ψ 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoisson
  have hψ_ft : ∀ n : ℤ, (𝓕 ψ : 𝓢(ℝ, ℂ)) (n : ℝ) = (T : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) ((n : ℝ) * T) := by
    intro n
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    let g : ℝ → ℂ := fun y ↦
      Complex.exp (((-2 * Real.pi * y * ((n : ℝ) * T) : ℝ) : ℂ) * Complex.I) • (φ : ℝ → ℂ) y
    have hfun : (fun v : ℝ ↦
        Complex.exp (((-2 * Real.pi * v * (n : ℝ) : ℝ) : ℂ) * Complex.I) • (ψ : ℝ → ℂ) v) =
        fun v : ℝ ↦ g (v / T) := by
      ext v; dsimp [g]; rw [hψ_apply]; congr 2; push_cast; field_simp [hT_ne]
    rw [hfun, Measure.integral_comp_div g T, abs_of_pos hT, Complex.real_smul]
  have hlhs : (∑' n : ℤ, ψ (n : ℝ)) = ∑' n : ℤ, φ ((n : ℝ) * (1 / T)) :=
    tsum_congr fun n ↦ by rw [hψ_apply, mul_one_div]
  rw [hlhs] at hpoisson
  simp_rw [hψ_ft, tsum_mul_left] at hpoisson
  rw [hpoisson, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hT_ne, Complex.ofReal_one,
    one_mul]

/-! ### Unit-Amplitude Rectangular Window, Windowed Impulse Train, and Window Spectrum -/

/-- Explicit integral formula for the Fourier transform `𝓕 g f` matching
$G(f) = \int_{\mathbb{R}} g(t) e^{-j 2\pi f t}\,dt$. -/
theorem fourier_eq_integral_exp (g : ℝ → ℂ) (f : ℝ) :
    𝓕 g f = ∫ t : ℝ, g t * Complex.exp (-2 * Real.pi * Complex.I * f * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-- Unit-amplitude rectangular window $\mathbf{1}_{[0, W]}(t)$ of width $W$, distinct from the
unit-energy pulse `rectPulse W` of amplitude $1/\sqrt{W}$. -/
def unitRectWindow (W t : ℝ) : ℂ :=
  if t ∈ Set.Icc 0 W then 1 else 0

theorem unitRectWindow_def (W t : ℝ) :
    unitRectWindow W t = if t ∈ Set.Icc 0 W then 1 else 0 := by rfl

theorem unitRectWindow_of_mem {W t : ℝ} (ht : t ∈ Set.Icc 0 W) :
    unitRectWindow W t = 1 := by simp [unitRectWindow, ht]

theorem unitRectWindow_of_not_mem {W t : ℝ} (ht : t ∉ Set.Icc 0 W) :
    unitRectWindow W t = 0 := by simp [unitRectWindow, ht]

/-- Relation between the unit-energy rectangular pulse `rectPulse W` and `unitRectWindow W`. -/
theorem rectPulse_eq_div_sqrt_mul_unitRectWindow (W t : ℝ) :
    rectPulse W t = ((1 / Real.sqrt W : ℝ) : ℂ) * unitRectWindow W t := by
  rw [rectPulse_def, unitRectWindow_def]; split_ifs <;> simp

/-- For $T > 0$, the shifted window $\mathbf{1}_{[0, NT]}(t + T/2)$ at $t = nT$ ($n \in \mathbb{Z}$)
selects precisely $0 \le n < N$. -/
theorem unitRectWindow_shift_lattice {T : ℝ} (hT : 0 < T) (N : ℕ) (n : ℤ) :
    unitRectWindow ((N : ℝ) * T) ((n : ℝ) * T + T / 2) =
      if 0 ≤ n ∧ n < (N : ℤ) then 1 else 0 := by
  rw [unitRectWindow_def]
  have hmem : (n : ℝ) * T + T / 2 ∈ Set.Icc 0 ((N : ℝ) * T) ↔ 0 ≤ n ∧ n < (N : ℤ) := by
    rw [Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have hint1 : (-1 : ℤ) < n := by
        exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * T < (n : ℝ) * T) hT.le
      have hint2 : n < (N : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * T < (N : ℝ) * T) hT.le
      omega
    · rintro ⟨h1, h2⟩
      have hr1 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have hr2 : (n : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast (by omega : n ≤ (N : ℤ) - 1)
      exact ⟨by nlinarith, by nlinarith⟩
  simp [hmem]

/-- Windowed impulse train $\sum_{n=0}^{N-1} \delta(t - nT)$ in `𝓢'(ℝ, ℂ)`. -/
def windowedDiracComb (T : ℝ) (N : ℕ) : 𝓢'(ℝ, ℂ) :=
  ∑ n ∈ Finset.range N, TemperedDistribution.delta ((n : ℝ) * T)

theorem windowedDiracComb_def (T : ℝ) (N : ℕ) :
    windowedDiracComb T N = ∑ n ∈ Finset.range N, TemperedDistribution.delta ((n : ℝ) * T) := by
  rfl

@[simp]
theorem windowedDiracComb_apply (T : ℝ) (N : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    windowedDiracComb T N φ = ∑ n ∈ Finset.range N, φ ((n : ℝ) * T) := by
  simp [windowedDiracComb_def]

/-- Weighting the Dirac comb at $nT$ by $\mathbf{1}_{[0, NT]}(nT + T/2)$ yields
`windowedDiracComb T N`. -/
theorem tsum_unitRectWindow_smul_delta_eq_windowedDiracComb {T : ℝ} (hT : 0 < T) (N : ℕ) :
    (∑' n : ℤ, unitRectWindow ((N : ℝ) * T) ((n : ℝ) * T + T / 2) •
        TemperedDistribution.delta ((n : ℝ) * T)) = windowedDiracComb T N := by
  rw [tsum_eq_sum (s := Finset.Ico 0 (N : ℤ))]
  · rw [windowedDiracComb_def]
    refine Finset.sum_bij (fun (n : ℤ) _ ↦ n.toNat)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
      (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
      (fun k hk ↦ ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        Int.toNat_natCast k⟩) fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [unitRectWindow_shift_lattice hT N n, ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim, one_smul]
    exact congrArg (fun x : ℝ ↦ TemperedDistribution.delta (x * T))
      (by exact_mod_cast (Int.toNat_of_nonneg hn.1).symm)
  · intro n hn; rw [Finset.mem_Ico] at hn
    rw [unitRectWindow_shift_lattice hT N n, ite_eq_right_iff.mpr fun hc ↦ (hn hc).elim]
    exact zero_smul ℂ _

/-- Centered time-domain representation of the DDOP: for causal sub-pulse
$a(t) = a_{\mathrm{sym}}(t - T_a/2)$, $u(t + T_a/2) = \sum_{n=0}^{N-1} a_{\mathrm{sym}}(t - nT)$. -/
theorem ddop_shift_half_eq_sum_sym (a_sym : ℝ → ℂ) (T_a T : ℝ) (N : ℕ) (t : ℝ) :
    ddop (fun s ↦ a_sym (s - T_a / 2)) T N (t + T_a / 2) =
      ∑ n ∈ Finset.range N, a_sym (t - (n : ℝ) * T) := by
  rw [ddop_apply]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg a_sym (by ring)

/-- Windowed impulse-train convolution representation: for $T > 0$,
$u(t + T_a/2) = \sum_{n \in \mathbb{Z}} \mathbf{1}_{[0, NT]}(nT + T/2)\,a_{\mathrm{sym}}(t - nT)$.
-/
theorem ddop_shift_half_eq_tsum_unitRectWindow (a_sym : ℝ → ℂ) (T_a : ℝ) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (t : ℝ) :
    ddop (fun s ↦ a_sym (s - T_a / 2)) T N (t + T_a / 2) =
      ∑' n : ℤ, unitRectWindow ((N : ℝ) * T) ((n : ℝ) * T + T / 2) * a_sym (t - (n : ℝ) * T) := by
  rw [ddop_shift_half_eq_sum_sym, tsum_eq_sum (s := Finset.Ico 0 (N : ℤ))]
  · refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ by exact_mod_cast h)
      (fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        exact ⟨n.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hn.1⟩) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_mem : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (N : ℤ) := ⟨by omega, by omega⟩
    rw [unitRectWindow_shift_lattice hT N (k : ℤ), ite_eq_left_iff.mpr fun hc ↦ (hc hk_mem).elim,
      one_mul, Int.cast_natCast]
  · intro n hn; rw [Finset.mem_Ico] at hn
    rw [unitRectWindow_shift_lattice hT N n, ite_eq_right_iff.mpr fun hc ↦ (hn hc).elim, zero_mul]

private lemma exp_neg_two_pi_I_sub_one (x : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) - 1 =
      Complex.exp (-Real.pi * Complex.I * (x : ℂ)) *
        (-2 * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  set E := Complex.exp (Real.pi * Complex.I * (x : ℂ))
  set Em := Complex.exp (-Real.pi * Complex.I * (x : ℂ))
  have hEE : Em * E = 1 := by rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hEm2 : Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) = Em * Em := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show -((Real.pi * x : ℝ) : ℂ) * Complex.I = -Real.pi * Complex.I * (x : ℂ) by push_cast; ring,
    show ((Real.pi * x : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (x : ℂ) by push_cast; ring,
    hEm2]
  change Em * Em - 1 = Em * (-2 * Complex.I * ((Em - E) * Complex.I / 2))
  linear_combination Em * (Em - E) * Complex.I_mul_I + hEE

/-- Fourier transform of the unit-amplitude rectangular window $\mathbf{1}_{[0, W]}$ ($W \ge 0$). -/
theorem fourier_unitRectWindow {W : ℝ} (hW : 0 ≤ W) (f : ℝ) :
    𝓕 (unitRectWindow W) f =
      (W : ℂ) * Complex.exp (-Real.pi * Complex.I * f * W) * (normalizedSinc (f * W) : ℂ) := by
  rw [fourier_eq_integral_exp]
  have hind : (fun t : ℝ ↦ unitRectWindow W t * Complex.exp (-2 * Real.pi * Complex.I * f * t)) =
      (Set.Icc 0 W).indicator (fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * f * t)) := by
    ext t; rw [unitRectWindow_def]; split_ifs with ht
    · rw [one_mul, Set.indicator_of_mem ht]
    · rw [zero_mul, Set.indicator_of_notMem ht]
  rw [hind, integral_indicator measurableSet_Icc]
  rcases eq_or_lt_of_le hW with rfl | hW_pos
  · simp [Set.Icc_self]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW]
    by_cases hf : f = 0
    · subst hf; simp
    · set c : ℂ := -2 * Real.pi * Complex.I * f
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hf_ne : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
      have hW_ne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
      have hc : c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero) hf_ne
      have hderiv : ∀ t ∈ Set.uIcc 0 W,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (c * x) / c) (Complex.exp (c * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_mul c
        simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
      have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * t)) volume 0 W :=
        (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * t)).intervalIntegrable 0 W
      have heq : (∫ t in (0 : ℝ)..W, Complex.exp (-2 * Real.pi * Complex.I * f * t)) =
          ∫ t in (0 : ℝ)..W, Complex.exp (c * t) := intervalIntegral.integral_congr fun _ _ ↦ rfl
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        normalizedSinc_of_ne_zero (mul_ne_zero hf hW_pos.ne')]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div]
      have hnum : Complex.exp (c * W) - 1 =
          Complex.exp (-Real.pi * Complex.I * f * W) *
            (-2 * Complex.I * ((Real.sin (Real.pi * (f * W)) : ℝ) : ℂ)) := by
        rw [show c * (W : ℂ) = -2 * Real.pi * Complex.I * ((f * W : ℝ) : ℂ) by
          dsimp [c]; push_cast; ring, exp_neg_two_pi_I_sub_one (f * W)]
        congr 2; push_cast; ring
      rw [hnum, Complex.ofReal_div]
      push_cast [c]
      field_simp [hpi_ne, hf_ne, hW_ne, Complex.I_ne_zero]

/-- Fourier transform of the shifted rectangular window $t \mapsto \mathbf{1}_{[0, NT]}(t + T/2)$
for $T \ge 0$: $N T\,e^{-j 2\pi f \frac{(N - 1)T}{2}}\,\mathrm{Sinc}(f N T)$. -/
theorem fourierIntegral_unitRectWindow_shift {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (f : ℝ) :
    𝓕 (fun t ↦ unitRectWindow ((N : ℝ) * T) (t + T / 2)) f =
      ((N : ℝ) * T : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * ((((N : ℝ) - 1) * T) / 2)) *
        (normalizedSinc (f * (N : ℝ) * T) : ℂ) := by
  have hshift :
      𝓕 (fun t ↦ unitRectWindow ((N : ℝ) * T) (t + T / 2)) f =
        Complex.exp (Real.pi * Complex.I * f * T) * 𝓕 (unitRectWindow ((N : ℝ) * T)) f := by
    rw [fourier_eq_integral_exp, fourier_eq_integral_exp, ← integral_const_mul,
      ← integral_add_right_eq_self
        (fun s : ℝ ↦ Complex.exp (Real.pi * Complex.I * f * T) *
          (unitRectWindow ((N : ℝ) * T) s * Complex.exp (-2 * Real.pi * Complex.I * f * s)))
        (T / 2)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hshift, fourier_unitRectWindow (mul_nonneg (Nat.cast_nonneg N) hT)]
  have hexp :
      Complex.exp (Real.pi * Complex.I * f * T) *
          Complex.exp (-Real.pi * Complex.I * f * (((N : ℝ) * T : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * f * ((((N : ℝ) - 1) * T) / 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul : ∀ a b c d : ℂ, a * (b * c * d) = b * (a * c) * d := fun _ _ _ _ ↦ by ring
  rw [show f * ((N : ℝ) * T) = f * (N : ℝ) * T by ring, hmul, hexp]
  push_cast; rfl

/-! ### Closed-Form DDOP Spectrum $U(f)$ and Sinc Series Convergence -/

private lemma integrable_shift_mul_exp {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume) (c f : ℝ) :
    Integrable (fun t : ℝ ↦ a_sym (t - c) * Complex.exp (-2 * Real.pi * Complex.I * f * t))
      volume := by
  have h1 : Integrable (fun t : ℝ ↦ a_sym (t - c)) volume := ha.comp_sub_right c
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * f * t)) := by
    fun_prop
  refine h1.norm.mono' (h1.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (f : ℂ) * (t : ℂ) =
    ((-2 * Real.pi * f * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Finite-sum representation of the DDOP Fourier transform $U(f)$:
$U(f) = e^{-j\pi f T_a} A(f) \sum_{\dot{n}=0}^{N-1} e^{-j 2\pi f T \dot{n}}$. -/
theorem fourierIntegral_ddop_eq_sum {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume)
    (T_a T : ℝ) (N : ℕ) (f : ℝ) :
    𝓕 (ddop (fun t ↦ a_sym (t - T_a / 2)) T N) f =
      Complex.exp (-Real.pi * Complex.I * f * T_a) * 𝓕 a_sym f *
        ∑ n' ∈ Finset.range N, Complex.exp (-2 * Real.pi * Complex.I * f * T * (n' : ℝ)) := by
  rw [fourier_eq_integral_exp, fourier_eq_integral_exp]
  have hsum_fun :
      (fun t : ℝ ↦ ddop (fun s ↦ a_sym (s - T_a / 2)) T N t *
          Complex.exp (-2 * Real.pi * Complex.I * f * t)) =
      fun t : ℝ ↦ ∑ n' ∈ Finset.range N,
        a_sym (t - ((n' : ℝ) * T + T_a / 2)) * Complex.exp (-2 * Real.pi * Complex.I * f * t) := by
    ext t; rw [ddop_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring
  rw [hsum_fun, integral_finsetSum (Finset.range N)
    (fun n' _ ↦ integrable_shift_mul_exp ha ((n' : ℝ) * T + T_a / 2) f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [← integral_add_right_eq_self
    (fun s : ℝ ↦
      a_sym (s - ((n' : ℝ) * T + T_a / 2)) * Complex.exp (-2 * Real.pi * Complex.I * f * s))
    ((n' : ℝ) * T + T_a / 2), mul_right_comm _ (∫ t : ℝ, _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only; rw [add_sub_cancel_right]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * f * ((s + ((n' : ℝ) * T + T_a / 2) : ℝ) : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * f * T_a) *
          Complex.exp (-2 * Real.pi * Complex.I * f * T * (n' : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * f * s) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Closed-form Dirichlet-kernel expression for $U(f)$ when $f T \notin \mathbb{Z}$:
$U(f) = e^{-j 2\pi f \tilde{T}} A(f) \frac{\sin(\pi f N T)}{\sin(\pi f T)}$ with
$\tilde{T} = (T_a + (N - 1)T)/2$. -/
theorem fourierIntegral_ddop_of_mul_not_int {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume)
    (T_a T : ℝ) (N : ℕ) {f : ℝ} (hf : ∀ k : ℤ, f * T ≠ (k : ℝ)) :
    𝓕 (ddop (fun t ↦ a_sym (t - T_a / 2)) T N) f =
      Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
        𝓕 a_sym f *
        ((Real.sin (Real.pi * f * (N : ℝ) * T) / Real.sin (Real.pi * f * T) : ℝ) : ℂ) := by
  rw [fourierIntegral_ddop_eq_sum ha T_a T N f]
  set r : ℂ := Complex.exp (-2 * Real.pi * Complex.I * f * T)
  have hpow : ∀ n' : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * f * T * (n' : ℝ)) = r ^ n' := fun n' ↦ by
    dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hr1 : r ≠ 1 := fun hr ↦ by
    rcases Complex.exp_eq_one_iff.mp hr with ⟨m, hm⟩
    have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h1 : (-(f * T : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [← hm]; push_cast; ring
    have h2 : ((f * T : ℝ) : ℂ) = ((-m : ℤ) : ℂ) := by
      have := mul_right_cancel₀ hpiI h1; push_cast at this ⊢; linear_combination -this
    exact hf (-m) (Complex.ofReal_injective h2)
  rw [geom_sum_eq hr1]
  have hrN : r ^ N = Complex.exp (-2 * Real.pi * Complex.I * f * ((N : ℝ) : ℂ) * T) := by
    dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hnum : Complex.exp (-2 * Real.pi * Complex.I * f * ((N : ℝ) : ℂ) * T) - 1 =
      Complex.exp (-Real.pi * Complex.I * f * ((N : ℝ) : ℂ) * T) *
        (-2 * Complex.I * ((Real.sin (Real.pi * f * (N : ℝ) * T) : ℝ) : ℂ)) := by
    simpa [mul_assoc] using exp_neg_two_pi_I_sub_one (f * (N : ℝ) * T)
  have hden : r - 1 =
      Complex.exp (-Real.pi * Complex.I * f * T) *
        (-2 * Complex.I * ((Real.sin (Real.pi * f * T) : ℝ) : ℂ)) := by
    dsimp [r]; simpa [mul_assoc] using exp_neg_two_pi_I_sub_one (f * T)
  have hsin_ne : ((Real.sin (Real.pi * f * T) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_sin, show ((Real.pi * f * T : ℝ) : ℂ) =
      (Real.pi : ℂ) * ((f * T : ℝ) : ℂ) by push_cast; ring]
    exact sin_pi_mul_ne_zero (Complex.mem_integerComplement_iff.mpr fun ⟨k, hk⟩ ↦
      hf k (Complex.ofReal_injective hk.symm))
  have hphase :
      Complex.exp (-Real.pi * Complex.I * f * T_a) *
          (Complex.exp (-Real.pi * Complex.I * f * ((N : ℝ) : ℂ) * T) /
            Complex.exp (-Real.pi * Complex.I * f * T)) =
        Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) := by
    rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrN, hnum, hden, Complex.ofReal_div, ← hphase]
  field_simp [Complex.exp_ne_zero (-Real.pi * Complex.I * f * T), hsin_ne, Complex.I_ne_zero]

/-- Closed-form expression for $U(f)$ at harmonic frequencies $f T = k \in \mathbb{Z}$:
$U(f) = N (-1)^{k(N - 1)} e^{-j 2\pi f \tilde{T}} A(f)$. -/
theorem fourierIntegral_ddop_of_mul_eq_int {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume)
    (T_a T : ℝ) (N : ℕ) {f : ℝ} {k : ℤ} (hf : f * T = (k : ℝ)) :
    𝓕 (ddop (fun t ↦ a_sym (t - T_a / 2)) T N) f =
      (N : ℂ) * (-1 : ℂ) ^ (k * ((N : ℤ) - 1)) *
        Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
        𝓕 a_sym f := by
  rw [fourierIntegral_ddop_eq_sum ha T_a T N f]
  have hfc : (f : ℂ) * (T : ℂ) = (k : ℂ) := by exact_mod_cast hf
  have hterm : ∀ n' : ℕ, Complex.exp (-2 * Real.pi * Complex.I * f * T * (n' : ℝ)) = 1 :=
    fun n' ↦ by
      rw [← Complex.exp_int_mul_two_pi_mul_I (-(k * (n' : ℤ)))]
      congr 1; push_cast; linear_combination -2 * Real.pi * Complex.I * (n' : ℂ) * hfc
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsign :
      (-1 : ℂ) ^ (k * ((N : ℤ) - 1)) *
          Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) =
        Complex.exp (-Real.pi * Complex.I * f * T_a) := by
    rw [show (-1 : ℂ) ^ (k * ((N : ℤ) - 1)) =
        Complex.exp (((k * ((N : ℤ) - 1) : ℤ) : ℂ) * (Real.pi * Complex.I)) by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I], ← Complex.exp_add]
    congr 1; push_cast; linear_combination -Real.pi * Complex.I * ((N : ℂ) - 1) * hfc
  rw [← hsign]; ring

private lemma sum_Icc_neg_succ {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℤ → M) :
    (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), g n) =
      (∑ n ∈ Finset.Icc (-(K : ℤ)) K, g n) + (g ((K + 1 : ℕ) : ℤ) + g (-((K + 1 : ℕ) : ℤ))) := by
  have hsplit : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
      insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : -((K + 1 : ℕ) : ℤ) ∉ insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) K := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2]; abel

private lemma symmetric_sum_inv_sub_eq_cotTerm (z : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.Icc (-(K : ℤ)) K, (1 / (z - (n : ℂ)))) =
      1 / z + ∑ j ∈ Finset.range K, cotTerm z j := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_Icc_neg_succ, ih, Finset.sum_range_succ, cotTerm]; push_cast; ring

private lemma tendsto_symmetric_sum_inv_sub {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) K, (1 / (z - (n : ℂ)))) atTop
      (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))) := by
  simp_rw [symmetric_sum_inv_sub_eq_cotTerm]
  simpa [add_sub_cancel] using
    (tendsto_const_nhds (x := 1 / z)).add (tendsto_logDeriv_euler_cot_sub hz)

private lemma one_div_half_sub_eq_two_div (z w : ℂ) :
    1 / (z / 2 - w) = 2 / (z - 2 * w) := by
  rw [show z - 2 * w = 2 * (z / 2 - w) by ring]
  by_cases hw : z / 2 - w = 0
  · rw [hw]; simp
  · field_simp [hw]

private lemma symmetric_alt_sum_two_mul (z : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), (-1 : ℂ) ^ n / (z - (n : ℂ))) =
      (∑ m ∈ Finset.Icc (-(M : ℤ)) M, 1 / (z / 2 - (m : ℂ))) -
        ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), 1 / (z - (n : ℂ)) := by
  induction M with
  | zero =>
    simp only [mul_zero, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zpow_zero,
      Int.cast_zero, sub_zero]
    have h0 := one_div_half_sub_eq_two_div z 0
    simp only [sub_zero, mul_zero] at h0; rw [h0]; ring
  | succ M ih =>
    have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by ring
    rw [h2M, sum_Icc_neg_succ (2 * M + 1), sum_Icc_neg_succ (2 * M), ih,
      symmetric_sum_inv_sub_eq_cotTerm z ((2 * M + 1) + 1),
      symmetric_sum_inv_sub_eq_cotTerm z (2 * M),
      Finset.sum_range_succ, Finset.sum_range_succ, sum_Icc_neg_succ M]
    have hodd : (-1 : ℂ) ^ ((2 * M + 1 : ℕ) : ℤ) = -1 := by
      norm_cast; exact Odd.neg_one_pow ⟨M, rfl⟩
    have heven : (-1 : ℂ) ^ ((2 * M + 1 + 1 : ℕ) : ℤ) = 1 := by
      norm_cast; exact Even.neg_one_pow ⟨M + 1, by ring⟩
    simp only [zpow_neg, hodd, heven, inv_neg, inv_one, cotTerm, Int.cast_neg, Int.cast_natCast]
    rw [one_div_half_sub_eq_two_div z ((M + 1 : ℕ) : ℂ),
      one_div_half_sub_eq_two_div z (-((M + 1 : ℕ) : ℂ)),
      show z - 2 * ((M + 1 : ℕ) : ℂ) = z - ((2 * M + 1 + 1 : ℕ) : ℂ) by push_cast; ring,
      show z - 2 * -((M + 1 : ℕ) : ℂ) = z + ((2 * M + 1 + 1 : ℕ) : ℂ) by push_cast; ring]
    push_cast; ring

private lemma cot_half_sub_cot {w : ℂ} (hsin_half : Complex.sin w ≠ 0)
    (hcos_half : Complex.cos w ≠ 0) :
    Complex.cot w - Complex.cot (2 * w) = 1 / Complex.sin (2 * w) := by
  rw [Complex.cot, Complex.cot, Complex.sin_two_mul, Complex.cos_two_mul]
  field_simp [hsin_half, hcos_half, (by norm_num : (2 : ℂ) ≠ 0)]; ring

private lemma tendsto_cosecant_series_real {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℝ) ^ n / (x - (n : ℝ))) atTop
      (𝓝 (Real.pi / Real.sin (Real.pi * x))) := by
  set z : ℂ := (x : ℂ)
  have hz : z ∈ Complex.integerComplement :=
    Complex.mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hx n (Complex.ofReal_injective hn.symm)
  have hz2 : z / 2 ∈ Complex.integerComplement :=
    Complex.mem_integerComplement_iff.mpr fun ⟨m, hm⟩ ↦
      hx (2 * m) (Complex.ofReal_injective (by push_cast; linear_combination -2 * hm))
  have hsub2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M two_pos) tendsto_id
  have heven : Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        (-1 : ℂ) ^ n / (z - (n : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) := by
    simp_rw [symmetric_alt_sum_two_mul]
    have hlim := (tendsto_symmetric_sum_inv_sub hz2).sub
      ((tendsto_symmetric_sum_inv_sub hz).comp hsub2)
    have hsin_full : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_mul_ne_zero hz
    have htwo : 2 * ((Real.pi : ℂ) * (z / 2)) = (Real.pi : ℂ) * z := by ring
    have hcos_half : Complex.cos ((Real.pi : ℂ) * (z / 2)) ≠ 0 := fun hcos ↦ by
      rw [← htwo, Complex.sin_two_mul, hcos, mul_zero] at hsin_full; exact hsin_full rfl
    have hcot := cot_half_sub_cot (sin_pi_mul_ne_zero hz2) hcos_half
    rw [htwo] at hcot
    rwa [← mul_sub, hcot, mul_one_div] at hlim
  have hodd : Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
        (-1 : ℂ) ^ n / (z - (n : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) := by
    have hstep : ∀ M : ℕ,
        (∑ n ∈ Finset.Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
          (-1 : ℂ) ^ n / (z - (n : ℂ))) =
        (∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
          (-1 : ℂ) ^ n / (z - (n : ℂ))) - cotTerm z (2 * M) := fun M ↦ by
      rw [sum_Icc_neg_succ (2 * M)]
      have ho : (-1 : ℂ) ^ ((2 * M + 1 : ℕ) : ℤ) = -1 := by
        norm_cast; exact Odd.neg_one_pow ⟨M, rfl⟩
      simp only [zpow_neg, ho, inv_neg, inv_one, cotTerm, Int.cast_neg, Int.cast_natCast]
      push_cast; ring
    simp_rw [hstep]
    simpa using heven.sub ((summable_cotTerm hz).tendsto_atTop_zero.comp hsub2)
  have hcomplex : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℂ) ^ n / (z - (n : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) := by
    rw [Metric.tendsto_atTop] at heven hodd ⊢
    intro ε hε
    rcases heven ε hε with ⟨M₁, hM₁⟩
    rcases hodd ε hε with ⟨M₂, hM₂⟩
    refine ⟨2 * max M₁ M₂ + 1, fun K hK ↦ ?_⟩
    rcases Nat.even_or_odd' K with ⟨M, rfl | rfl⟩
    · exact hM₁ M (by omega)
    · exact hM₂ M (by omega)
  have hre := (Complex.continuous_re.tendsto _).comp hcomplex
  rw [show Real.pi / Real.sin (Real.pi * x) =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)).re by
    dsimp [z]; rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re]]
  refine hre.congr fun K ↦ ?_
  dsimp [Function.comp, z]
  rw [show (∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℂ) ^ n / ((x : ℂ) - (n : ℂ))) =
    ((∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℝ) ^ n / (x - (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- With the window factor $NT$ included, the symmetric partial sums $\sum_{n=-K}^{K}$ of the sinc
series converge to the DDOP spectrum $U(f)$ at every frequency $f \in \mathbb{R}$. -/
theorem ddop_sinc_series_tendsto {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume)
    (T_a T : ℝ) (N : ℕ) (f : ℝ) :
    Filter.Tendsto
      (fun K : ℕ ↦
        (N : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
          𝓕 a_sym f *
          ∑ n ∈ Finset.Icc (-(K : ℤ)) K,
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
              (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ))
      Filter.atTop
      (nhds (𝓕 (ddop (fun t ↦ a_sym (t - T_a / 2)) T N) f)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hzero : ddop (fun t ↦ a_sym (t - T_a / 2)) T 0 = 0 := by ext t; exact ddop_zero _ _ _
    simp [hzero, fourier_eq_integral_exp]
  · have hphase_int : ∀ n : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) =
          (-1 : ℂ) ^ (n * ((N : ℤ) - 1)) := fun n ↦ by
      rw [show (-1 : ℂ) ^ (n * ((N : ℤ) - 1)) =
          Complex.exp (((n * ((N : ℤ) - 1) : ℤ) : ℂ) * (Real.pi * Complex.I)) by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]]
      congr 1; push_cast; ring
    by_cases h_int : ∃ k : ℤ, f * T = (k : ℝ)
    · rcases h_int with ⟨k, hk⟩
      rw [fourierIntegral_ddop_of_mul_eq_int ha T_a T N hk]
      refine tendsto_atTop_of_eventually_const (i₀ := k.natAbs) fun K hK ↦ ?_
      have hk_mem : k ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum :
          (∑ n ∈ Finset.Icc (-(K : ℤ)) K,
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
              (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ)) =
          (-1 : ℂ) ^ (k * ((N : ℤ) - 1)) := by
        rw [Finset.sum_eq_single k]
        · rw [show f * (N : ℝ) * T - (k : ℝ) * (N : ℝ) = 0 by linear_combination (N : ℝ) * hk,
            normalizedSinc_zero, Complex.ofReal_one, mul_one, hphase_int]
        · intro n _ hnk
          rw [show f * (N : ℝ) * T - (n : ℝ) * (N : ℝ) = (((k - n) * (N : ℤ) : ℤ) : ℝ) by
            push_cast; linear_combination (N : ℝ) * hk,
            normalizedSinc_int (mul_ne_zero (sub_ne_zero.mpr hnk.symm) (by omega)),
            Complex.ofReal_zero, mul_zero]
        · intro hk_not; exact (hk_not hk_mem).elim
      rw [hsum]; ring
    · push Not at h_int
      rw [fourierIntegral_ddop_of_mul_not_int ha T_a T N h_int]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hterm : ∀ n : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
              (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ) =
            ((Real.sin (Real.pi * f * (N : ℝ) * T) / (Real.pi * (N : ℝ)) : ℝ) : ℂ) *
              (((-1 : ℝ) ^ n / (f * T - (n : ℝ)) : ℝ) : ℂ) := fun n ↦ by
        have hne : f * (N : ℝ) * T - (n : ℝ) * (N : ℝ) ≠ 0 := by
          rw [show f * (N : ℝ) * T - (n : ℝ) * (N : ℝ) = (N : ℝ) * (f * T - (n : ℝ)) by ring]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr hN_pos.ne') (sub_ne_zero.mpr (h_int n))
        have hsin : Real.sin (Real.pi * (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ))) =
            (-1 : ℝ) ^ (n * (N : ℤ)) * Real.sin (Real.pi * f * (N : ℝ) * T) := by
          rw [show Real.pi * (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) =
            Real.pi * f * (N : ℝ) * T - ((n * (N : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring,
            Real.sin_sub_int_mul_pi]
        have hsigns : (-1 : ℂ) ^ (n * ((N : ℤ) - 1)) * (((-1 : ℝ) ^ (n * (N : ℤ)) : ℝ) : ℂ) =
            (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
          push_cast
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            show n * ((N : ℤ) - 1) + n * (N : ℤ) = 2 * (n * (N : ℤ)) - n by ring,
            zpow_sub₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, one_div, ← inv_zpow, inv_neg, inv_one]
        have hsub_ne : (f : ℂ) * (T : ℂ) - (n : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr (h_int n)
        rw [hphase_int, normalizedSinc_of_ne_zero hne, hsin, Complex.ofReal_div,
          Complex.ofReal_mul, show ((Real.pi * (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℝ) : ℂ) =
            (Real.pi : ℂ) * (N : ℂ) * ((f : ℂ) * (T : ℂ) - (n : ℂ)) by push_cast; ring,
          show ∀ a b c d : ℂ, a * (b * c / d) = (a * b) * c / d from fun _ _ _ _ ↦ by ring,
          hsigns]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_zpow,
          Complex.ofReal_neg, Complex.ofReal_one]
        field_simp [hpi_ne, hN_ne, hsub_ne]
      have hlim_c : Tendsto
          (fun K : ℕ ↦
            ((∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℝ) ^ n / (f * T - (n : ℝ)) : ℝ) : ℂ))
          atTop (𝓝 (((Real.pi / Real.sin (Real.pi * (f * T)) : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_cosecant_series_real h_int)
      set P : ℂ := Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
        𝓕 a_sym f
      have hrew : ∀ K : ℕ,
          (N : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
            𝓕 a_sym f *
            (∑ n ∈ Finset.Icc (-(K : ℤ)) K,
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
                (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ)) =
          (P * ((Real.sin (Real.pi * f * (N : ℝ) * T) / Real.pi : ℝ) : ℂ)) *
            ((∑ n ∈ Finset.Icc (-(K : ℤ)) K, (-1 : ℝ) ^ n / (f * T - (n : ℝ)) : ℝ) : ℂ) := by
        intro K; simp_rw [hterm, ← Finset.mul_sum]; dsimp [P]
        simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_natCast]
        field_simp [hN_ne, hpi_ne]
      simp_rw [hrew]
      have hmul := hlim_c.const_mul
        (P * ((Real.sin (Real.pi * f * (N : ℝ) * T) / Real.pi : ℝ) : ℂ))
      have htarget :
          (P * ((Real.sin (Real.pi * f * (N : ℝ) * T) / Real.pi : ℝ) : ℂ)) *
              ((Real.pi / Real.sin (Real.pi * (f * T)) : ℝ) : ℂ) =
            P * ((Real.sin (Real.pi * f * (N : ℝ) * T) /
              Real.sin (Real.pi * f * T) : ℝ) : ℂ) := by
        rw [show Real.pi * (f * T) = Real.pi * f * T by ring]
        simp only [Complex.ofReal_div]; field_simp [hpi_ne]
      rwa [htarget] at hmul

/-- Frequency-domain impulse-train convolution representation: for $T > 0$, multiplying
$e^{-j\pi f T_a} A(f)$ by $\frac{1}{T}\sum_{n=-K}^{K} W(f - \frac{n}{T})$ converges to $U(f)$ as
$K \to \infty$. -/
theorem ddop_fourier_conv_window_tendsto {a_sym : ℝ → ℂ} (ha : Integrable a_sym volume)
    (T_a : ℝ) {T : ℝ} (hT : 0 < T) (N : ℕ) (f : ℝ) :
    Filter.Tendsto
      (fun K : ℕ ↦
        Complex.exp (-2 * Real.pi * Complex.I * f * (T_a / 2)) * 𝓕 a_sym f *
          (((1 / T : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc (-(K : ℤ)) K,
              𝓕 (fun t ↦ unitRectWindow ((N : ℝ) * T) (t + T / 2)) (f - (n : ℝ) / T)))
      Filter.atTop
      (nhds (𝓕 (ddop (fun t ↦ a_sym (t - T_a / 2)) T N) f)) := by
  refine (ddop_sinc_series_tendsto ha T_a T N f).congr fun K ↦ ?_
  have hT_ne : T ≠ 0 := hT.ne'
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_ne
  simp_rw [fourierIntegral_unitRectWindow_shift hT.le N]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) =
        Complex.exp (-2 * Real.pi * Complex.I * f * (T_a / 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((f - (n : ℝ) / T : ℝ) : ℂ) *
            ((((N : ℝ) - 1) * T) / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [hTc]; ring
  rw [show (f - (n : ℝ) / T) * (N : ℝ) * T = f * (N : ℝ) * T - (n : ℝ) * (N : ℝ) by
    field_simp [hT_ne],
    show ∀ a b c d e : ℂ, a * b * c * (d * e) = a * c * (b * d) * e from fun _ _ _ _ _ ↦ by ring,
    hexp]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp [hTc]

/-! ### Prefactor and Window-Normalization Counterexamples -/

/-- Unscaled sinc-series expression with prefactor $e^{-j 2\pi f \tilde{T}} / T$ in place of
$N e^{-j 2\pi f \tilde{T}}$. -/
def literalPaperUfeq (a_sym : ℝ → ℂ) (T_a T : ℝ) (N : ℕ) (f : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) / (T : ℂ) *
    𝓕 a_sym f *
    ∑' n : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
        (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ)

theorem literalPaperUfeq_def (a_sym : ℝ → ℂ) (T_a T : ℝ) (N : ℕ) (f : ℝ) :
    literalPaperUfeq a_sym T_a T N f =
      Complex.exp (-2 * Real.pi * Complex.I * f * ((T_a + ((N : ℝ) - 1) * T) / 2)) / (T : ℂ) *
        𝓕 a_sym f *
        ∑' n : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((N : ℝ) - 1) / 2)) *
            (normalizedSinc (f * (N : ℝ) * T - (n : ℝ) * (N : ℝ)) : ℂ) := by rfl

/-- Symmetric unit-amplitude box pulse $\mathbf{1}_{[-W/2, W/2]}(t)$ supported on $[-W/2, W/2]$,
used as a concrete intended-domain SRN pulse witness. -/
def symUnitBoxPulse (W t : ℝ) : ℂ :=
  if t ∈ Set.Icc (-W / 2) (W / 2) then 1 else 0

theorem symUnitBoxPulse_def (W t : ℝ) :
    symUnitBoxPulse W t = if t ∈ Set.Icc (-W / 2) (W / 2) then 1 else 0 := by rfl

private lemma symUnitBoxPulse_eq_indicator (W : ℝ) :
    symUnitBoxPulse W = (Set.Icc (-W / 2) (W / 2)).indicator (fun _ ↦ (1 : ℂ)) := by
  ext t; rw [symUnitBoxPulse_def]; split_ifs with ht
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]

private lemma integrable_symUnitBoxPulse (W : ℝ) : Integrable (symUnitBoxPulse W) volume := by
  rw [symUnitBoxPulse_eq_indicator]
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

private lemma fourier_symUnitBoxPulse_zero {W : ℝ} (hW : 0 ≤ W) :
    𝓕 (symUnitBoxPulse W) 0 = (W : ℂ) := by
  rw [fourier_eq_integral_exp]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    symUnitBoxPulse_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith : -W / 2 ≤ W / 2), Complex.real_smul]
  congr 1; ring

private lemma isSrnPulse_symUnitBoxPulse {W T_res : ℝ} (hW : 0 ≤ W) (hle : W ≤ T_res) :
    IsSrnPulse (symUnitBoxPulse W) T_res (W : ℂ) := by
  rw [isSrnPulse_def]; intro m; rw [l2Inner_def]
  by_cases hm : m = 0
  · subst hm; rw [kroneckerDelta_zero, mul_one]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [show (fun t : ℝ ↦ symUnitBoxPulse W t * starRingEnd ℂ (symUnitBoxPulse W t)) =
      symUnitBoxPulse W by ext t; rw [symUnitBoxPulse_def]; split_ifs <;> simp]
    have h0 := fourier_symUnitBoxPulse_zero hW
    rw [fourier_eq_integral_exp] at h0; simpa using h0
  · rw [kroneckerDelta_of_ne hm, mul_zero]
    have hsub : {t : ℝ |
        symUnitBoxPulse W t * starRingEnd ℂ (symUnitBoxPulse W (t - (m : ℝ) * T_res)) ≠ 0} ⊆
        {-W / 2, W / 2} := fun t ht ↦ by
      change symUnitBoxPulse W t *
        starRingEnd ℂ (symUnitBoxPulse W (t - (m : ℝ) * T_res)) ≠ 0 at ht
      rw [symUnitBoxPulse_def, symUnitBoxPulse_def] at ht
      by_cases h1 : t ∈ Set.Icc (-W / 2) (W / 2)
      · by_cases h2 : t - (m : ℝ) * T_res ∈ Set.Icc (-W / 2) (W / 2)
        · rw [Set.mem_Icc] at h1 h2
          have hT_nonneg : 0 ≤ T_res := le_trans hW hle
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            have : W ≤ -(m : ℝ) * T_res := by nlinarith
            simp [show t = -W / 2 by linarith]
          · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
            have : W ≤ (m : ℝ) * T_res := by nlinarith
            simp [show t = W / 2 by linarith]
        · simp [h2] at ht
      · simp [h1] at ht
    have hmeas0 : volume ({-W / 2, W / 2} : Set ℝ) = 0 :=
      ((Set.finite_singleton (W / 2)).insert (-W / 2)).measure_zero volume
    refine integral_eq_zero_of_ae (eventually_iff_exists_mem.mpr
      ⟨({-W / 2, W / 2} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using hmeas0), fun t ht ↦ ?_⟩)
    by_contra hne; exact ht (hsub hne)

/-- For even $M = 4$, $N = 2$, $T = 2$, $T_a = 1/2$, $f = 0$ ($\mathcal{R}_{\mathrm{DD}} = 1/8 <
1$), and the intended-domain SRN sub-pulse $a_{\mathrm{sym}} = \mathbf{1}_{[-1/4, 1/4]}$ (energy
$1/N = 1/2$ for symbol interval $T/M = 1/2$), the DDOP spectrum satisfies $U(0) = 1$ whereas
`literalPaperUfeq` evaluates to $1/4 \ne 1$. -/
theorem literal_ufeq_counterexample :
    Even (4 : ℕ) ∧
      jtfr ((2 : ℝ) / (4 : ℕ)) (1 / (((2 : ℕ) : ℝ) * 2)) = 1 / 8 ∧
      IsSrnPulse (symUnitBoxPulse (1 / 2)) ((2 : ℝ) / (4 : ℕ)) ((1 : ℂ) / (2 : ℕ)) ∧
      (∀ t : ℝ, t ∉ Set.Icc (-(1 / 2 : ℝ) / 2) ((1 / 2 : ℝ) / 2) →
        symUnitBoxPulse (1 / 2) t = 0) ∧
      𝓕 (ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 2 2) 0 = 1 ∧
      literalPaperUfeq (symUnitBoxPulse (1 / 2)) (1 / 2) 2 2 0 = 1 / 4 ∧
      literalPaperUfeq (symUnitBoxPulse (1 / 2)) (1 / 2) 2 2 0 ≠
        𝓕 (ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 2 2) 0 := by
  have heven : Even (4 : ℕ) := ⟨2, rfl⟩
  have hjtfr : jtfr ((2 : ℝ) / (4 : ℕ)) (1 / (((2 : ℕ) : ℝ) * 2)) = 1 / 8 := by
    rw [jtfr_def]; norm_num
  have hsrn : IsSrnPulse (symUnitBoxPulse (1 / 2)) ((2 : ℝ) / (4 : ℕ)) ((1 : ℂ) / (2 : ℕ)) := by
    have h1 : (2 : ℝ) / (4 : ℕ) = 1 / 2 := by norm_num
    have h2 : (1 : ℂ) / (2 : ℕ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h1, h2]
    exact isSrnPulse_symUnitBoxPulse (W := 1 / 2) (T_res := 1 / 2) (by norm_num) le_rfl
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-(1 / 2 : ℝ) / 2) ((1 / 2 : ℝ) / 2) →
      symUnitBoxPulse (1 / 2) t = 0 :=
    fun t ht ↦ by rw [symUnitBoxPulse_def]; exact ite_eq_right_iff.mpr fun hc ↦ (ht hc).elim
  have ha0 : 𝓕 (symUnitBoxPulse (1 / 2)) 0 = 1 / 2 := by
    simpa using fourier_symUnitBoxPulse_zero (W := 1 / 2) (by norm_num)
  have hu0 : 𝓕 (ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 2 2) 0 = 1 := by
    rw [fourierIntegral_ddop_eq_sum (integrable_symUnitBoxPulse (1 / 2)) (1 / 2) 2 2 0, ha0]
    norm_num
  have hlit : literalPaperUfeq (symUnitBoxPulse (1 / 2)) (1 / 2) 2 2 0 = 1 / 4 := by
    rw [literalPaperUfeq_def, ha0]
    have htsum : (∑' n : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2)) *
          (normalizedSinc (0 * ((2 : ℕ) : ℝ) * 2 - (n : ℝ) * ((2 : ℕ) : ℝ)) : ℂ)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        rw [show (0 : ℝ) * ((2 : ℕ) : ℝ) * 2 - (n : ℝ) * ((2 : ℕ) : ℝ) = ((-(2 * n) : ℤ) : ℝ) by
          push_cast; ring,
          normalizedSinc_int (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hn)),
          Complex.ofReal_zero, mul_zero]
    rw [htsum]; norm_num
  refine ⟨heven, hjtfr, hsrn, hsupp, hu0, hlit, ?_⟩
  rw [hlit, hu0]; norm_num

/-- Scaling relation when the unit-energy pulse `rectPulse (N * T)` (amplitude $1/\sqrt{NT}$) is
used in place of the unit-amplitude window `unitRectWindow (N * T)`. -/
theorem tsum_rectPulse_shift_mul_eq_div_sqrt_ddop (a_sym : ℝ → ℂ) (T_a : ℝ) {T : ℝ}
    (hT : 0 < T) (N : ℕ) (t : ℝ) :
    (∑' n : ℤ, rectPulse ((N : ℝ) * T) ((n : ℝ) * T + T / 2) * a_sym (t - (n : ℝ) * T)) =
      ((1 / Real.sqrt ((N : ℝ) * T) : ℝ) : ℂ) *
        ddop (fun s ↦ a_sym (s - T_a / 2)) T N (t + T_a / 2) := by
  simp_rw [rectPulse_eq_div_sqrt_mul_unitRectWindow, mul_assoc, tsum_mul_left,
    ← ddop_shift_half_eq_tsum_unitRectWindow a_sym T_a hT N t]

/-- Using the unit-energy pulse `rectPulse (N * T)` (amplitude $1/\sqrt{NT}$) in place of
`unitRectWindow (N * T)` scales $u(t + T_a/2)$ by $1/\sqrt{NT} \ne 1$ when $NT \ne 1$
(instantiated at $N = 2$, $M = 2$, $T = 1$, $T_a = 1/2$ on `symUnitBoxPulse (1 / 2)`). -/
theorem rectPulse_window_normalization_counterexample :
    IsSrnPulse (symUnitBoxPulse (1 / 2)) ((1 : ℝ) / (2 : ℕ)) ((1 : ℂ) / (2 : ℕ)) ∧
      ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 1 2
        (0 + (1 / 2 : ℝ) / 2) = 1 ∧
      (∑' n : ℤ, rectPulse (((2 : ℕ) : ℝ) * 1) ((n : ℝ) * 1 + (1 : ℝ) / 2) *
          symUnitBoxPulse (1 / 2) (0 - (n : ℝ) * 1)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∧
      (∑' n : ℤ, rectPulse (((2 : ℕ) : ℝ) * 1) ((n : ℝ) * 1 + (1 : ℝ) / 2) *
          symUnitBoxPulse (1 / 2) (0 - (n : ℝ) * 1)) ≠
        ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 1 2
          (0 + (1 / 2 : ℝ) / 2) := by
  have hsrn : IsSrnPulse (symUnitBoxPulse (1 / 2)) ((1 : ℝ) / (2 : ℕ)) ((1 : ℂ) / (2 : ℕ)) := by
    simpa using isSrnPulse_symUnitBoxPulse (W := 1 / 2) (T_res := 1 / 2) (by norm_num) le_rfl
  have hddop : ddop (fun t ↦ symUnitBoxPulse (1 / 2) (t - (1 / 2 : ℝ) / 2)) 1 2
      (0 + (1 / 2 : ℝ) / 2) = 1 := by
    rw [ddop_shift_half_eq_sum_sym, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : symUnitBoxPulse (1 / 2) (0 - ((0 : ℕ) : ℝ) * 1) = 1 := by
      rw [symUnitBoxPulse_def]
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim
    have h1 : symUnitBoxPulse (1 / 2) (0 - ((1 : ℕ) : ℝ) * 1) = 0 := by
      rw [symUnitBoxPulse_def]
      exact ite_eq_right_iff.mpr fun h ↦ by norm_num [Set.mem_Icc] at h
    rw [h0, h1, add_zero]
  have hrect : (∑' n : ℤ, rectPulse (((2 : ℕ) : ℝ) * 1) ((n : ℝ) * 1 + (1 : ℝ) / 2) *
      symUnitBoxPulse (1 / 2) (0 - (n : ℝ) * 1)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [tsum_rectPulse_shift_mul_eq_div_sqrt_ddop (symUnitBoxPulse (1 / 2)) (1 / 2) zero_lt_one 2 0,
      hddop, mul_one]; norm_num
  refine ⟨hsrn, hddop, hrect, ?_⟩
  rw [hrect, hddop]; intro heq
  have hsq2 : (1 : ℝ) = Real.sqrt 2 :=
    (div_eq_one_iff_eq (Real.sqrt_ne_zero'.mpr (by norm_num))).mp (by exact_mod_cast heq)
  have h2 : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) hsq2
  rw [Real.sq_sqrt (by norm_num)] at h2; norm_num at h2

end Papers.arxiv_2301_06721
