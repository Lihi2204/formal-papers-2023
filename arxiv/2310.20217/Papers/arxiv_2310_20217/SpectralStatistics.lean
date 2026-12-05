module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Statistics and Adjacent Gap-Ratio Distributions

This module formalizes the nearest-neighbor level spacing statistics and adjacent energy-gap
ratio distributions used in Section III.B.2 ("Level statistics & Gap-ratio distribution") of
Ghosh and Ghosh (`arXiv:2310.20217v1`) to characterize the integrability-to-chaos transition of
the three-particle periodic Toda lattice with balanced loss-gain:

- **Poisson and Wigner–Dyson (GOE) spacing densities**: $P_P(s) = e^{-s}$ and
  $P_W(s) = \frac{\pi s}{2} e^{-\pi s^2 / 4}$, with non-negativity, level repulsion
  $P_W(0) = 0 < 1 = P_P(0)$, exact unit probability normalization on $(0, \infty)$, and exact
  unit mean spacing on $(0, \infty)$.
- **Spectral staircase function and spacing intersection**: the cumulative level-counting
  function $N(E) = \sum_n \Theta(E - E_n)$, monotonicity, unfolded spacings, and existence,
  uniqueness, and decimal enclosure $0.47 < s_0 < 0.48$ ($s_0 = 0.4729\ldots$) of the unique
  crossing $P_P(s_0) = P_W(s_0)$ in $(0, 1)$.
- **Chaos-to-integrability indicator $\eta$**: non-negativity, strict positivity of the
  normalization denominator, boundary evaluations $\eta(P_P) = 1$ and $\eta(P_W) = 0$, and linear
  interpolation along convex mixtures $(1 - \alpha) P_W + \alpha P_P$.
- **Adjacent gap ratios and Poisson / GOE densities**: scale invariance, bounds
  $0 \le \tilde{r}_n \le 1$, exact normalization and mean $2\ln 2 - 1$ for
  $P_P(\tilde{r}) = 2 / (1 + \tilde{r})^2$, exact normalization and mean $4 - 2\sqrt{3}$ for the
  Atas–Bogomolny–Giraud–Roux GOE surmise
  $P_{\mathrm{GOE}}(\tilde{r}) =
  \frac{27}{4}\frac{\tilde{r} + \tilde{r}^2}{(1 + \tilde{r} + \tilde{r}^2)^{5/2}}$,
  and comparison with the paper's misprinted denominator exponent $2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open Filter MeasureTheory Set Topology intervalIntegral

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ y, g y = f y) : HasDerivAt g f' x := by
  rwa [show g = f from funext hfg]

private theorem continuous_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt

/-! ### 1. Nearest-Neighbor Level Spacing Distributions -/

/-- The Poisson nearest-neighbor level spacing probability density $P_P(s) = e^{-s}$
characteristic of classically integrable quantum systems. -/
@[expose]
def poissonSpacingPDF (s : ℝ) : ℝ := Real.exp (-s)

@[simp]
theorem poissonSpacingPDF_apply (s : ℝ) : poissonSpacingPDF s = Real.exp (-s) := rfl

theorem poissonSpacingPDF_def : poissonSpacingPDF = fun s ↦ Real.exp (-s) := rfl

/-- The Wigner–Dyson (GOE) nearest-neighbor level spacing probability density
$P_W(s) = \frac{\pi s}{2} \exp(-\pi s^2 / 4)$ characteristic of time-reversal-invariant
chaotic quantum systems. -/
@[expose]
def wignerSpacingPDF (s : ℝ) : ℝ :=
  (Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4)

@[simp]
theorem wignerSpacingPDF_apply (s : ℝ) :
    wignerSpacingPDF s = (Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4) := rfl

theorem wignerSpacingPDF_def :
    wignerSpacingPDF = fun s ↦ (Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4) := rfl

theorem poissonSpacingPDF_pos (s : ℝ) : 0 < poissonSpacingPDF s :=
  Real.exp_pos (-s)

theorem poissonSpacingPDF_nonneg (s : ℝ) : 0 ≤ poissonSpacingPDF s :=
  (poissonSpacingPDF_pos s).le

theorem wignerSpacingPDF_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ wignerSpacingPDF s := by
  rw [wignerSpacingPDF_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le hs) (by norm_num))
    (Real.exp_pos _).le

theorem wignerSpacingPDF_pos {s : ℝ} (hs : 0 < s) : 0 < wignerSpacingPDF s := by
  rw [wignerSpacingPDF_apply]
  exact mul_pos (div_pos (mul_pos Real.pi_pos hs) (by norm_num)) (Real.exp_pos _)

theorem wignerSpacingPDF_zero : wignerSpacingPDF 0 = 0 := by
  simp [wignerSpacingPDF_apply]

theorem poissonSpacingPDF_zero : poissonSpacingPDF 0 = 1 := by
  simp [poissonSpacingPDF_apply]

/-- Level repulsion at zero spacing: $P_W(0) = 0 < 1 = P_P(0)$. -/
theorem wignerSpacingPDF_zero_lt_poissonSpacingPDF_zero :
    wignerSpacingPDF 0 < poissonSpacingPDF 0 := by
  simp

/-- Exact unit probability normalization of the Poisson spacing density on $(0, \infty)$:
$\int_0^\infty P_P(s)\,ds = 1$. -/
theorem integral_poissonSpacingPDF :
    ∫ s in Ioi (0 : ℝ), poissonSpacingPDF s = 1 := by
  simpa [poissonSpacingPDF_def] using integral_exp_neg_Ioi_zero

private theorem hasDerivAt_neg_exp_wigner (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-Real.pi * t ^ 2 / 4)) (wignerSpacingPDF s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2 / 4) (-Real.pi * (2 * s) / 4) s := by
    simpa using (((hasDerivAt_pow 2 s).const_mul (-Real.pi)).div_const 4)
  have h2 := ((Real.hasDerivAt_exp (-Real.pi * s ^ 2 / 4)).comp s h1).neg
  refine (hasDerivAt_of_eq h2 fun _ ↦ rfl).congr_deriv ?_
  rw [wignerSpacingPDF_apply]
  ring

private theorem tendsto_neg_exp_wigner_atTop :
    Tendsto (fun s : ℝ ↦ -Real.exp (-Real.pi * s ^ 2 / 4)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have harg : Tendsto (fun s : ℝ ↦ -Real.pi * s ^ 2 / 4) atTop atBot := by
    have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hpow
    simpa [div_eq_mul_inv] using hmul.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
  simpa using (Real.tendsto_exp_atBot.comp harg).neg

/-- Exact unit probability normalization of the Wigner–Dyson spacing density on $(0, \infty)$:
$\int_0^\infty P_W(s)\,ds = 1$. -/
theorem integral_wignerSpacingPDF :
    ∫ s in Ioi (0 : ℝ), wignerSpacingPDF s = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ hasDerivAt_neg_exp_wigner s)
    (fun s hs ↦ wignerSpacingPDF_nonneg hs.le)
    tendsto_neg_exp_wigner_atTop
  simpa using h

private theorem hasDerivAt_mean_poisson (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (s * poissonSpacingPDF s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) s :=
    hasDerivAt_of_eq ((hasDerivAt_id s).add_const (1 : ℝ)).neg fun _ ↦ rfl
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
    refine (hasDerivAt_of_eq
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)) fun _ ↦ rfl).congr_deriv ?_
    ring
  refine (hasDerivAt_of_eq (h1.mul h2) fun _ ↦ rfl).congr_deriv ?_
  rw [poissonSpacingPDF_apply]
  ring

private theorem tendsto_mean_poisson_atTop :
    Tendsto (fun s : ℝ ↦ -(s + 1) * Real.exp (-s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsum : Tendsto (fun s : ℝ ↦ -(s * Real.exp (-s) + Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (h1.add h2).neg
  refine hsum.congr fun s ↦ ?_
  ring

/-- Unit mean nearest-neighbor spacing for the Poisson distribution on $(0, \infty)$:
$\int_0^\infty s P_P(s)\,ds = 1$. -/
theorem mean_poissonSpacingPDF :
    ∫ s in Ioi (0 : ℝ), s * poissonSpacingPDF s = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ hasDerivAt_mean_poisson s)
    (fun s hs ↦ mul_nonneg hs.le (poissonSpacingPDF_nonneg s))
    tendsto_mean_poisson_atTop
  simpa using h

private def wignerMeanAntideriv (s : ℝ) : ℝ :=
  -s * Real.exp (-(Real.pi / 4) * s ^ 2) +
    ∫ t in (0 : ℝ)..s, Real.exp (-(Real.pi / 4) * t ^ 2)

private theorem hasDerivAt_wignerMeanAntideriv (s : ℝ) :
    HasDerivAt wignerMeanAntideriv (s * wignerSpacingPDF s) s := by
  set b : ℝ := Real.pi / 4 with hb_def
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) := by fun_prop
  have hint : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.exp (-b * t ^ 2))
      (Real.exp (-b * s ^ 2)) s :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-b * u ^ 2))
      (Real.exp (-b * s ^ 2) * (-b * (2 * s))) s := by
    have hq : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (-b)
    exact (Real.hasDerivAt_exp (-b * s ^ 2)).comp s hq
  have hlin : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := hasDerivAt_neg s
  have hcomb := hasDerivAt_of_eq ((hlin.mul hexp).add hint) fun _ ↦ rfl
  refine hcomb.congr_deriv ?_
  rw [hb_def, wignerSpacingPDF_apply]
  have harg : -(Real.pi / 4) * s ^ 2 = -Real.pi * s ^ 2 / 4 := by ring
  rw [harg]
  ring

private theorem tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun s : ℝ ↦ s * Real.exp (-b * s ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun s : ℝ ↦ b * s ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hb (tendsto_pow_atTop (by norm_num))
  have h0 : Tendsto (fun s : ℝ ↦ (1 / b) * ((b * s ^ 2) ^ 1 * Real.exp (-(b * s ^ 2))))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq).const_mul (1 / b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact mul_nonneg hs (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hle : s ≤ s ^ 2 := by nlinarith
    have harg : -(b * s ^ 2) = -b * s ^ 2 := by ring
    rw [pow_one, harg]
    have hmul : (1 / b) * (b * s ^ 2 * Real.exp (-b * s ^ 2)) =
        s ^ 2 * Real.exp (-b * s ^ 2) := by
      field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private theorem tendsto_wignerMeanAntideriv_atTop :
    Tendsto wignerMeanAntideriv atTop (𝓝 1) := by
  set b : ℝ := Real.pi / 4 with hb_def
  have hb : 0 < b := by positivity
  have h1 : Tendsto (fun s : ℝ ↦ -s * Real.exp (-b * s ^ 2)) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_mul_exp_neg_mul_sq_atTop hb).neg
  have h2 : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.exp (-b * t ^ 2))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-b * t ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq hb).integrableOn tendsto_id
  have hval : 0 + ∫ t in Ioi (0 : ℝ), Real.exp (-b * t ^ 2) = 1 := by
    rw [zero_add, integral_gaussian_Ioi b, hb_def]
    have hpi : Real.pi / (Real.pi / 4) = 4 := by field_simp
    rw [hpi, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [← hval]
  exact h1.add h2

/-- Unit mean nearest-neighbor spacing for the Wigner–Dyson (GOE) distribution on $(0, \infty)$:
$\int_0^\infty s P_W(s)\,ds = 1$. -/
theorem mean_wignerSpacingPDF :
    ∫ s in Ioi (0 : ℝ), s * wignerSpacingPDF s = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ hasDerivAt_wignerMeanAntideriv s)
    (fun s hs ↦ mul_nonneg hs.le (wignerSpacingPDF_nonneg hs.le))
    tendsto_wignerMeanAntideriv_atTop
  have h0 : wignerMeanAntideriv 0 = 0 := by
    simp [wignerMeanAntideriv]
  simpa [h0] using h

/-! ### 2. Spectral Staircase Function, Unfolding, and Intersection Point $s_0$ -/

/-- The cumulative spectral staircase function $N(E) = \sum_{n} \Theta(E - E_n)$ counting the
number of energy levels with $E_n \le E$ (`toda.tex:834`). -/
@[expose]
def spectralStaircase {N : ℕ} (E_levels : Fin N → ℝ) (E : ℝ) : ℕ :=
  (Finset.univ.filter fun n ↦ E_levels n ≤ E).card

@[simp]
theorem spectralStaircase_apply {N : ℕ} (E_levels : Fin N → ℝ) (E : ℝ) :
    spectralStaircase E_levels E = (Finset.univ.filter fun n ↦ E_levels n ≤ E).card := rfl

theorem spectralStaircase_def {N : ℕ} (E_levels : Fin N → ℝ) :
    spectralStaircase E_levels = fun E ↦ (Finset.univ.filter fun n ↦ E_levels n ≤ E).card := rfl

theorem spectralStaircase_mono {N : ℕ} (E_levels : Fin N → ℝ) :
    Monotone (spectralStaircase E_levels) := by
  intro E₁ E₂ hE
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.trans hE⟩

theorem spectralStaircase_le {N : ℕ} (E_levels : Fin N → ℝ) (E : ℝ) :
    spectralStaircase E_levels E ≤ N := by
  simpa [spectralStaircase_apply] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun n ↦ E_levels n ≤ E))

theorem spectralStaircase_eq_zero_of_lt {N : ℕ} {E_levels : Fin N → ℝ} {E : ℝ}
    (h : ∀ n, E < E_levels n) : spectralStaircase E_levels E = 0 := by
  rw [spectralStaircase_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _
  exact not_le.mpr (h n)

theorem spectralStaircase_eq_card_of_le {N : ℕ} {E_levels : Fin N → ℝ} {E : ℝ}
    (h : ∀ n, E_levels n ≤ E) : spectralStaircase E_levels E = N := by
  rw [spectralStaircase_apply, Finset.filter_true_of_mem fun n _ ↦ h n, Finset.card_univ,
    Fintype.card_fin]

/-- Unfolded eigenvalues $x_i = N_{\mathrm{sm}}(E_i)$ obtained via a smooth cumulative level
density $N_{\mathrm{sm}}$ (`toda.tex:838-839`). -/
@[expose]
def unfoldedLevels {N : ℕ} (N_sm : ℝ → ℝ) (E_levels : Fin N → ℝ) (n : Fin N) : ℝ :=
  N_sm (E_levels n)

@[simp]
theorem unfoldedLevels_apply {N : ℕ} (N_sm : ℝ → ℝ) (E_levels : Fin N → ℝ) (n : Fin N) :
    unfoldedLevels N_sm E_levels n = N_sm (E_levels n) := rfl

theorem unfoldedLevels_def {N : ℕ} (N_sm : ℝ → ℝ) (E_levels : Fin N → ℝ) :
    unfoldedLevels N_sm E_levels = fun n ↦ N_sm (E_levels n) := rfl

/-- Nearest-neighbor level spacings $s_i = x_{i+1} - x_i$ of an unfolded spectrum
(`toda.tex:840`). -/
@[expose]
def levelSpacings {N : ℕ} (x : Fin (N + 1) → ℝ) (n : Fin N) : ℝ :=
  x n.succ - x n.castSucc

@[simp]
theorem levelSpacings_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (n : Fin N) :
    levelSpacings x n = x n.succ - x n.castSucc := rfl

theorem levelSpacings_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    levelSpacings x = fun n ↦ x n.succ - x n.castSucc := rfl

theorem levelSpacings_nonneg {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Monotone x) (n : Fin N) :
    0 ≤ levelSpacings x n :=
  sub_nonneg.mpr (hx (Fin.castSucc_le_succ n))

private def spacingRatioFn (s : ℝ) : ℝ :=
  (Real.pi * s / 2) * Real.exp (s - Real.pi * s ^ 2 / 4)

private theorem spacing_eq_iff_ratio_eq_one (s : ℝ) :
    poissonSpacingPDF s = wignerSpacingPDF s ↔ spacingRatioFn s = 1 := by
  rw [poissonSpacingPDF_apply, wignerSpacingPDF_apply, spacingRatioFn]
  have hexp : Real.exp (s - Real.pi * s ^ 2 / 4) =
      Real.exp s * Real.exp (-Real.pi * s ^ 2 / 4) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  constructor
  · intro h
    calc (Real.pi * s / 2) * (Real.exp s * Real.exp (-Real.pi * s ^ 2 / 4))
        = Real.exp s * ((Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4)) := by ring
      _ = Real.exp s * Real.exp (-s) := by rw [← h]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · intro h
    have hmul : Real.exp (-s) * ((Real.pi * s / 2) *
        (Real.exp s * Real.exp (-Real.pi * s ^ 2 / 4))) = Real.exp (-s) * 1 := by rw [h]
    have hcancel : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-s)
        = (Real.exp (-s) * Real.exp s) * ((Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4)) := by
          linarith
      _ = (Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4) := by rw [hcancel, one_mul]

private theorem hasDerivAt_spacingRatioFn (s : ℝ) :
    HasDerivAt spacingRatioFn
      ((Real.pi / 2) * Real.exp (s - Real.pi * s ^ 2 / 4) *
        (1 + s - Real.pi * s ^ 2 / 2)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const 2
  have harg : HasDerivAt (fun t : ℝ ↦ t - Real.pi * t ^ 2 / 4) (1 - Real.pi * (2 * s) / 4) s := by
    have hq := (((hasDerivAt_pow 2 s).const_mul Real.pi).div_const 4)
    refine (hasDerivAt_of_eq ((hasDerivAt_id s).sub hq) fun _ ↦ rfl).congr_deriv ?_
    ring
  have hexp := (Real.hasDerivAt_exp (s - Real.pi * s ^ 2 / 4)).comp s harg
  refine (hasDerivAt_of_eq (hlin.mul hexp) fun _ ↦ rfl).congr_deriv ?_
  dsimp [Function.comp]
  ring

private theorem strictMonoOn_spacingRatioFn : StrictMonoOn spacingRatioFn (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_of_hasDerivAt hasDerivAt_spacingRatioFn).continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_spacingRatioFn s).deriv]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hsq : s ^ 2 < s := by nlinarith [hs.1, hs.2]
  have hquad : 0 < 1 + s - Real.pi * s ^ 2 / 2 := by nlinarith [hs.1, hs.2]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) hquad

private theorem spacingRatioFn_lower_lt_one : spacingRatioFn (47 / 100) < 1 := by
  rw [spacingRatioFn]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  set x : ℝ := (47 / 100 : ℝ) - Real.pi * (47 / 100 : ℝ) ^ 2 / 4
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith
  have hx1 : x ≤ 297 / 1000 := by dsimp [x]; nlinarith
  have hb := Real.exp_bound (x := x) (n := 3)
    (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  have hsum : ∑ i ∈ Finset.range 3, x ^ i / (Nat.factorial i : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_sub_le_iff] at hb
  have hexp_le : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * (4 / 18) := by
    have hnum : ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) = 4 / 18 := by
      simp [Nat.factorial]
      norm_num
    rw [abs_of_nonneg hx0, hnum] at hb
    linarith [hb.1]
  have hexp_bound : Real.exp x < 1348 / 1000 := by
    have hx2 : x ^ 2 ≤ (297 / 1000 : ℝ) ^ 2 := by nlinarith
    have hx3 : x ^ 3 ≤ (297 / 1000 : ℝ) ^ 3 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      nlinarith
    linarith
  have hpref_pos : 0 < Real.pi * (47 / 100 : ℝ) / 2 := by positivity
  have hpref_lt : Real.pi * (47 / 100 : ℝ) / 2 < 741 / 1000 := by linarith
  nlinarith [Real.exp_pos x]

private theorem one_lt_spacingRatioFn_upper : 1 < spacingRatioFn (48 / 100) := by
  rw [spacingRatioFn]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  set x : ℝ := (48 / 100 : ℝ) - Real.pi * (48 / 100 : ℝ) ^ 2 / 4
  have hx_lo : (298 / 1000 : ℝ) < x := by dsimp [x]; nlinarith
  have hx0 : 0 ≤ x := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx0 3
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    convert hsum using 1
    simp [Finset.sum_range_succ, Nat.factorial]
  have hexp_gt : (1342 / 1000 : ℝ) < Real.exp x := by
    have hx2 : (298 / 1000 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    linarith
  have hpref_gt : (753 / 1000 : ℝ) < Real.pi * (48 / 100 : ℝ) / 2 := by linarith
  nlinarith

/-- Enclosure of any intersection $s_0 \in (0, 1)$ of $P_P(s)$ and $P_W(s)$:
$0.47 < s_0 < 0.48$ (matching $s_0 = 0.4729\ldots$ in `toda.tex:1012`). -/
theorem spacing_intersection_bounds {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀) :
    (47 / 100 : ℝ) < s₀ ∧ s₀ < 48 / 100 := by
  have hrat : spacingRatioFn s₀ = 1 := (spacing_eq_iff_ratio_eq_one s₀).mp heq
  have hs₀_icc : s₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₀
  constructor
  · by_contra hle
    push Not at hle
    have hmono := strictMonoOn_spacingRatioFn.monotoneOn hs₀_icc
      ⟨by norm_num, by norm_num⟩ hle
    linarith [spacingRatioFn_lower_lt_one]
  · by_contra hge
    push Not at hge
    have hmono := strictMonoOn_spacingRatioFn.monotoneOn
      ⟨by norm_num, by norm_num⟩ hs₀_icc hge
    linarith [one_lt_spacingRatioFn_upper]

/-- Existence and uniqueness of the intersection point $s_0 \in (0, 1)$ where
$P_P(s_0) = P_W(s_0)$ (`toda.tex:1012`), together with $0.47 < s_0 < 0.48$. -/
theorem existsUnique_spacing_intersection :
    ∃! s₀ : ℝ, s₀ ∈ Ioo (0 : ℝ) 1 ∧ poissonSpacingPDF s₀ = wignerSpacingPDF s₀ := by
  have hcont : ContinuousOn spacingRatioFn (Icc (47 / 100 : ℝ) (48 / 100)) :=
    (continuous_of_hasDerivAt hasDerivAt_spacingRatioFn).continuousOn
  have hmem : (1 : ℝ) ∈ Icc (spacingRatioFn (47 / 100)) (spacingRatioFn (48 / 100)) :=
    ⟨spacingRatioFn_lower_lt_one.le, one_lt_spacingRatioFn_upper.le⟩
  obtain ⟨s₀, hs₀_sub, hs₀_val⟩ :=
    intermediate_value_Icc (by norm_num : (47 / 100 : ℝ) ≤ 48 / 100) hcont hmem
  have hs₀_ioo : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs₀_sub.1], by linarith [hs₀_sub.2]⟩
  have hs₀_eq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀ :=
    (spacing_eq_iff_ratio_eq_one s₀).mpr hs₀_val
  refine ⟨s₀, ⟨hs₀_ioo, hs₀_eq⟩, ?_⟩
  intro s₁ ⟨hs₁_ioo, hs₁_eq⟩
  have hs₁_val : spacingRatioFn s₁ = 1 := (spacing_eq_iff_ratio_eq_one s₁).mp hs₁_eq
  exact strictMonoOn_spacingRatioFn.injOn (Ioo_subset_Icc_self hs₁_ioo)
    (Ioo_subset_Icc_self hs₀_ioo) (hs₁_val.trans hs₀_val.symm)

/-! ### 3. Chaos-to-Integrability Indicator $\eta$ -/

/-- The chaos-to-integrability indicator $\eta$ defined in `toda.tex:1008-1011`:
$$\eta(P) = \left| \frac{\int_0^{s_0} (P(s) - P_W(s))\,ds}
{\int_0^{s_0} (P_P(s) - P_W(s))\,ds} \right|.$$ -/
@[expose]
def chaosIndicatorEta (s₀ : ℝ) (P : ℝ → ℝ) : ℝ :=
  |∫ s in (0 : ℝ)..s₀, (P s - wignerSpacingPDF s)| /
    |∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s)|

@[simp]
theorem chaosIndicatorEta_apply (s₀ : ℝ) (P : ℝ → ℝ) :
    chaosIndicatorEta s₀ P =
      |∫ s in (0 : ℝ)..s₀, (P s - wignerSpacingPDF s)| /
        |∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s)| := rfl

theorem chaosIndicatorEta_def :
    chaosIndicatorEta = fun s₀ P ↦
      |∫ s in (0 : ℝ)..s₀, (P s - wignerSpacingPDF s)| /
        |∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s)| := rfl

theorem chaosIndicatorEta_nonneg (s₀ : ℝ) (P : ℝ → ℝ) :
    0 ≤ chaosIndicatorEta s₀ P :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- For $s_0 \in (0, 1)$ with $P_P(s_0) = P_W(s_0)$, $P_W(s) < P_P(s)$ for all $s \in [0, s_0)$. -/
theorem wignerSpacingPDF_lt_poissonSpacingPDF_of_lt {s₀ s : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀)
    (hs0 : 0 ≤ s) (hss₀ : s < s₀) :
    wignerSpacingPDF s < poissonSpacingPDF s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  · have hlt : spacingRatioFn s < spacingRatioFn s₀ :=
      strictMonoOn_spacingRatioFn ⟨hs0, by linarith [hs₀.2]⟩ (Ioo_subset_Icc_self hs₀) hss₀
    rw [(spacing_eq_iff_ratio_eq_one s₀).mp heq] at hlt
    have hexp : Real.exp (s - Real.pi * s ^ 2 / 4) =
        Real.exp s * Real.exp (-Real.pi * s ^ 2 / 4) := by
      rw [← Real.exp_add]
      ring_nf
    rw [spacingRatioFn, hexp] at hlt
    have hcancel : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [wignerSpacingPDF_apply, poissonSpacingPDF_apply]
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-s))
    calc (Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4)
        = (Real.exp (-s) * Real.exp s) *
            ((Real.pi * s / 2) * Real.exp (-Real.pi * s ^ 2 / 4)) := by rw [hcancel, one_mul]
      _ = Real.exp (-s) *
            ((Real.pi * s / 2) * (Real.exp s * Real.exp (-Real.pi * s ^ 2 / 4))) := by ring
      _ < Real.exp (-s) * 1 := hmul
      _ = Real.exp (-s) := mul_one _

/-- Strict positivity of the normalization denominator $\int_0^{s_0} (P_P(s) - P_W(s))\,ds > 0$
at the unique intersection point $s_0 \in (0, 1)$. -/
theorem chaosIndicatorEta_denom_pos {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀) :
    0 < ∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s) := by
  refine intervalIntegral.integral_pos hs₀.1 ?_ ?_ ⟨0, ⟨le_rfl, hs₀.1.le⟩, by simp⟩
  · unfold poissonSpacingPDF wignerSpacingPDF
    fun_prop
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [heq, sub_self]
    · exact (sub_pos.mpr (wignerSpacingPDF_lt_poissonSpacingPDF_of_lt hs₀ heq hs.1.le hlt)).le

/-- At the Poisson limit $P = P_P$, $\eta(P_P) = 1$ (`toda.tex:1013`). -/
theorem chaosIndicatorEta_poisson {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀) :
    chaosIndicatorEta s₀ poissonSpacingPDF = 1 := by
  rw [chaosIndicatorEta_apply]
  exact div_self (abs_ne_zero.mpr (chaosIndicatorEta_denom_pos hs₀ heq).ne')

/-- At the Wigner–Dyson limit $P = P_W$, $\eta(P_W) = 0$ (`toda.tex:1013`). -/
theorem chaosIndicatorEta_wigner (s₀ : ℝ) :
    chaosIndicatorEta s₀ wignerSpacingPDF = 0 := by
  simp [chaosIndicatorEta_apply]

/-- Linear interpolation along convex combinations $P_\alpha = (1 - \alpha) P_W + \alpha P_P$
with $\alpha \ge 0$: $\eta(P_\alpha) = \alpha$. -/
theorem chaosIndicatorEta_convex_comb {s₀ α : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀)
    (hα : 0 ≤ α) :
    chaosIndicatorEta s₀
      (fun s ↦ (1 - α) * wignerSpacingPDF s + α * poissonSpacingPDF s) = α := by
  rw [chaosIndicatorEta_apply]
  have hsub : (fun s ↦ (1 - α) * wignerSpacingPDF s + α * poissonSpacingPDF s -
      wignerSpacingPDF s) =
      fun s ↦ α * (poissonSpacingPDF s - wignerSpacingPDF s) := by
    ext s
    ring
  rw [hsub, intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hα]
  have hden := chaosIndicatorEta_denom_pos hs₀ heq
  rw [abs_of_pos hden]
  field_simp

/-- Monotonicity enclosure $0 \le \eta(P) \le 1$ whenever $P_W(s) \le P(s) \le P_P(s)$ holds on
$[0, s_0]$ (`toda.tex:1013`). -/
theorem chaosIndicatorEta_le_one_of_between {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (heq : poissonSpacingPDF s₀ = wignerSpacingPDF s₀) {P : ℝ → ℝ}
    (hP_int : IntervalIntegrable P volume 0 s₀)
    (h_lower : ∀ s ∈ Icc (0 : ℝ) s₀, wignerSpacingPDF s ≤ P s)
    (h_upper : ∀ s ∈ Icc (0 : ℝ) s₀, P s ≤ poissonSpacingPDF s) :
    chaosIndicatorEta s₀ P ≤ 1 := by
  rw [chaosIndicatorEta_apply]
  have hw_cont : Continuous wignerSpacingPDF := by
    unfold wignerSpacingPDF
    fun_prop
  have hp_cont : Continuous poissonSpacingPDF := by
    unfold poissonSpacingPDF
    fun_prop
  have hnum_nonneg : 0 ≤ ∫ s in (0 : ℝ)..s₀, (P s - wignerSpacingPDF s) :=
    intervalIntegral.integral_nonneg hs₀.1.le fun s hs ↦ sub_nonneg.mpr (h_lower s hs)
  have hnum_le_den :
      (∫ s in (0 : ℝ)..s₀, (P s - wignerSpacingPDF s)) ≤
        ∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s) :=
    intervalIntegral.integral_mono_on hs₀.1.le
      (hP_int.sub (hw_cont.intervalIntegrable 0 s₀))
      ((hp_cont.sub hw_cont).intervalIntegrable 0 s₀)
      fun s hs ↦ sub_le_sub_right (h_upper s hs) _
  have hden_pos : 0 < ∫ s in (0 : ℝ)..s₀, (poissonSpacingPDF s - wignerSpacingPDF s) :=
    chaosIndicatorEta_denom_pos hs₀ heq
  rw [abs_of_nonneg hnum_nonneg, abs_of_pos hden_pos]
  exact (div_le_one hden_pos).mpr hnum_le_den

/-! ### 4. Adjacent Gap-Ratio Statistic and Poisson / GOE Distributions -/

/-- The ratio of two adjacent energy gaps
$\tilde{r} = \min(\delta_1, \delta_2) / \max(\delta_1, \delta_2)$ (`toda.tex:1042-1044`). -/
@[expose]
def gapRatio (δ₁ δ₂ : ℝ) : ℝ :=
  min δ₁ δ₂ / max δ₁ δ₂

@[simp]
theorem gapRatio_apply (δ₁ δ₂ : ℝ) :
    gapRatio δ₁ δ₂ = min δ₁ δ₂ / max δ₁ δ₂ := rfl

theorem gapRatio_def :
    gapRatio = fun δ₁ δ₂ ↦ min δ₁ δ₂ / max δ₁ δ₂ := rfl

/-- The adjacent gap ratio
$\tilde{r}_n = \min(\delta_n, \delta_{n-1}) / \max(\delta_n, \delta_{n-1})$
for ordered eigenvalues $E_0, \dots, E_{N+1}$ (`toda.tex:1042-1044`). -/
@[expose]
def adjacentGapRatio {N : ℕ} (E : Fin (N + 2) → ℝ) (n : Fin N) : ℝ :=
  gapRatio (E n.succ.succ - E n.succ.castSucc) (E n.succ.castSucc - E n.castSucc.castSucc)

@[simp]
theorem adjacentGapRatio_apply {N : ℕ} (E : Fin (N + 2) → ℝ) (n : Fin N) :
    adjacentGapRatio E n =
      gapRatio (E n.succ.succ - E n.succ.castSucc)
        (E n.succ.castSucc - E n.castSucc.castSucc) := rfl

theorem adjacentGapRatio_def {N : ℕ} (E : Fin (N + 2) → ℝ) :
    adjacentGapRatio E = fun n ↦
      gapRatio (E n.succ.succ - E n.succ.castSucc)
        (E n.succ.castSucc - E n.castSucc.castSucc) := rfl

theorem gapRatio_comm (δ₁ δ₂ : ℝ) : gapRatio δ₁ δ₂ = gapRatio δ₂ δ₁ := by
  simp [gapRatio_apply, min_comm, max_comm]

theorem gapRatio_nonneg {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    0 ≤ gapRatio δ₁ δ₂ :=
  div_nonneg (le_min h₁ h₂) (le_trans h₂ (le_max_right δ₁ δ₂))

theorem gapRatio_le_one {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    gapRatio δ₁ δ₂ ≤ 1 := by
  rw [gapRatio_apply]
  have hmin : 0 ≤ min δ₁ δ₂ := le_min h₁ h₂
  exact div_le_one_of_le₀ min_le_max (hmin.trans min_le_max)

theorem adjacentGapRatio_mem_Icc {N : ℕ} {E : Fin (N + 2) → ℝ} (hE : Monotone E) (n : Fin N) :
    adjacentGapRatio E n ∈ Icc (0 : ℝ) 1 := by
  have h₁ : 0 ≤ E n.succ.succ - E n.succ.castSucc :=
    sub_nonneg.mpr (hE (Fin.castSucc_le_succ n.succ))
  have h₂ : 0 ≤ E n.succ.castSucc - E n.castSucc.castSucc :=
    sub_nonneg.mpr (hE (Fin.castSucc_le_succ n.castSucc))
  exact ⟨gapRatio_nonneg h₁ h₂, gapRatio_le_one h₁ h₂⟩

theorem gapRatio_eq_min_div {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    gapRatio δ₁ δ₂ = min (δ₁ / δ₂) (δ₂ / δ₁) := by
  rw [gapRatio_apply]
  rcases le_total δ₁ δ₂ with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_left]
    rw [div_le_div_iff₀ h₂ h₁]
    nlinarith
  · rw [min_eq_right h, max_eq_left h, min_eq_right]
    rw [div_le_div_iff₀ h₁ h₂]
    nlinarith

/-- Unfolding-invariance of the adjacent gap ratio under positive rescaling (`toda.tex:1039`). -/
theorem gapRatio_scale {c δ₁ δ₂ : ℝ} (hc : 0 < c) :
    gapRatio (c * δ₁) (c * δ₂) = gapRatio δ₁ δ₂ := by
  rw [gapRatio_apply, gapRatio_apply, ← mul_min_of_nonneg _ _ hc.le,
    ← mul_max_of_nonneg _ _ hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- The Poisson adjacent gap-ratio probability density $P_P(\tilde{r}) = 2 / (1 + \tilde{r})^2$
on $[0, 1]$ (`toda.tex:1047`). -/
@[expose]
def poissonGapRatioPDF (r : ℝ) : ℝ :=
  2 / (1 + r) ^ 2

@[simp]
theorem poissonGapRatioPDF_apply (r : ℝ) :
    poissonGapRatioPDF r = 2 / (1 + r) ^ 2 := rfl

theorem poissonGapRatioPDF_def :
    poissonGapRatioPDF = fun r ↦ 2 / (1 + r) ^ 2 := rfl

theorem poissonGapRatioPDF_pos {r : ℝ} (hr : -1 < r) : 0 < poissonGapRatioPDF r := by
  rw [poissonGapRatioPDF_apply]
  have h1 : 0 < 1 + r := by linarith
  positivity

theorem poissonGapRatioPDF_nonneg (r : ℝ) : 0 ≤ poissonGapRatioPDF r := by
  rw [poissonGapRatioPDF_apply]
  positivity

/-- Exact unit probability normalization of $P_P(\tilde{r})$ on $[0, 1]$:
$\int_0^1 \frac{2}{(1 + r)^2}\,dr = 1$. -/
theorem integral_poissonGapRatioPDF :
    ∫ r in (0 : ℝ)..1, poissonGapRatioPDF r = 1 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -2 / (1 + x)) (poissonGapRatioPDF r) r := by
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    have hne : 1 + r ≠ 0 := by linarith [hr.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
      simpa using (hasDerivAt_id r).const_add (1 : ℝ)
    refine (hasDerivAt_of_eq ((h1.inv hne).const_mul (-2 : ℝ)) fun x ↦ by
      simp [div_eq_mul_inv, mul_comm]).congr_deriv ?_
    rw [poissonGapRatioPDF_apply]
    field_simp
  have hint : IntervalIntegrable poissonGapRatioPDF volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine continuousOn_const.div (by fun_prop) fun r hr ↦ ?_
    have : 1 + r ≠ 0 := by linarith [hr.1]
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

/-- Exact mean adjacent gap ratio in the Poisson regime (`toda.tex:1047-1048`):
$\langle \tilde{r} \rangle_P = \int_0^1 r P_P(r)\,dr = 2 \ln 2 - 1$. -/
theorem mean_poissonGapRatioPDF :
    ∫ r in (0 : ℝ)..1, r * poissonGapRatioPDF r = 2 * Real.log 2 - 1 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 2 * Real.log (1 + x) + 2 / (1 + x))
        (r * poissonGapRatioPDF r) r := by
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    have hpos : 0 < 1 + r := by linarith [hr.1]
    have hne : 1 + r ≠ 0 := hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
      simpa using (hasDerivAt_id r).const_add (1 : ℝ)
    have hlog := (h1.log hne).const_mul (2 : ℝ)
    have hinv := (h1.inv hne).const_mul (2 : ℝ)
    refine (hasDerivAt_of_eq (hlog.add hinv) fun x ↦ by
      simp [div_eq_mul_inv, mul_comm]).congr_deriv ?_
    rw [poissonGapRatioPDF_apply]
    field_simp
    ring
  have hint : IntervalIntegrable (fun r ↦ r * poissonGapRatioPDF r) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine continuousOn_id.mul (continuousOn_const.div (by fun_prop) fun r hr ↦ ?_)
    have : 1 + r ≠ 0 := by linarith [hr.1]
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num
  ring

/-- The Atas–Bogomolny–Giraud–Roux Wigner-surmise GOE adjacent gap-ratio probability density
$P_{\mathrm{GOE}}(\tilde{r}) =
\frac{27}{4} \frac{\tilde{r} + \tilde{r}^2}{(1 + \tilde{r} + \tilde{r}^2)^{5/2}}$
on $[0, 1]$ (with the standard exponent $5/2$; compare `toda.tex:1049-1050`). -/
@[expose]
def goeGapRatioPDF (r : ℝ) : ℝ :=
  (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ ((5 : ℝ) / 2)

@[simp]
theorem goeGapRatioPDF_apply (r : ℝ) :
    goeGapRatioPDF r = (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ ((5 : ℝ) / 2) := rfl

theorem goeGapRatioPDF_def :
    goeGapRatioPDF =
      fun r ↦ (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ ((5 : ℝ) / 2) := rfl

theorem goeGapRatioPDF_zero : goeGapRatioPDF 0 = 0 := by
  simp [goeGapRatioPDF_apply]

theorem goeGapRatioPDF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ goeGapRatioPDF r := by
  rw [goeGapRatioPDF_apply]
  have hq : 0 ≤ 1 + r + r ^ 2 := by positivity
  exact div_nonneg (mul_nonneg (by norm_num) (by positivity)) (Real.rpow_nonneg hq _)

private theorem quad_pos (r : ℝ) : 0 < 1 + r + r ^ 2 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private theorem quad_rpow_five_halves (r : ℝ) :
    (1 + r + r ^ 2) ^ ((5 : ℝ) / 2) = (1 + r + r ^ 2) ^ 2 * Real.sqrt (1 + r + r ^ 2) := by
  have hq := quad_pos r
  have h5 : (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 := by norm_num
  rw [h5, Real.rpow_add hq, Real.rpow_two, Real.sqrt_eq_rpow]

private theorem hasDerivAt_quad (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2) (2 * r + 1) r := by
  have h1 := ((hasDerivAt_id r).const_add (1 : ℝ)).add (hasDerivAt_pow 2 r)
  refine (hasDerivAt_of_eq h1 fun _ ↦ rfl).congr_deriv ?_
  ring

private def goeNormAntideriv (r : ℝ) : ℝ :=
  ((2 * r + 1) * (r ^ 2 + r - 2)) / (2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2))

private theorem hasDerivAt_goeNormAntideriv (r : ℝ) :
    HasDerivAt goeNormAntideriv (goeGapRatioPDF r) r := by
  have hq : 0 < 1 + r + r ^ 2 := quad_pos r
  have hq_ne : 1 + r + r ^ 2 ≠ 0 := hq.ne'
  have hsq_ne : Real.sqrt (1 + r + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hq_deriv := hasDerivAt_quad r
  have hsqrt_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x + x ^ 2))
      ((2 * r + 1) / (2 * Real.sqrt (1 + r + r ^ 2))) r :=
    hq_deriv.sqrt hq_ne
  have hnum_deriv : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) * (x ^ 2 + x - 2))
      (2 * (r ^ 2 + r - 2) + (2 * r + 1) * (2 * r + 1)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x - 2) (2 * r + 1) r := by
      simpa using ((hasDerivAt_pow 2 r).add (hasDerivAt_id r)).sub_const (2 : ℝ)
    exact h1.mul h2
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2))
      ((2 * (2 * r + 1)) * Real.sqrt (1 + r + r ^ 2) +
        2 * (1 + r + r ^ 2) * ((2 * r + 1) / (2 * Real.sqrt (1 + r + r ^ 2)))) r :=
    (hq_deriv.const_mul 2).mul hsqrt_deriv
  have hden_ne : 2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2) ≠ 0 := by positivity
  refine (hasDerivAt_of_eq (hnum_deriv.div hden_deriv hden_ne) fun _ ↦ rfl).congr_deriv ?_
  rw [goeGapRatioPDF_apply, quad_rpow_five_halves]
  have hsq_sq : Real.sqrt (1 + r + r ^ 2) ^ 2 = 1 + r + r ^ 2 := Real.sq_sqrt hq.le
  field_simp
  rw [hsq_sq]
  ring

private theorem continuous_goeGapRatioPDF : Continuous goeGapRatioPDF := by
  unfold goeGapRatioPDF
  refine (continuous_const.mul (continuous_id.add (continuous_id.pow 2))).div ?_
    fun r ↦ (Real.rpow_pos_of_pos (quad_pos r) _).ne'
  exact ((continuous_const.add continuous_id).add (continuous_id.pow 2)).rpow_const
    fun r ↦ Or.inl (quad_pos r).ne'

/-- Exact unit probability normalization of the GOE gap-ratio density on $[0, 1]$:
$\int_0^1 P_{\mathrm{GOE}}(r)\,dr = 1$. -/
theorem integral_goeGapRatioPDF :
    ∫ r in (0 : ℝ)..1, goeGapRatioPDF r = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_goeNormAntideriv r) (continuous_goeGapRatioPDF.intervalIntegrable 0 1)]
  simp [goeNormAntideriv]
  norm_num

private def goeMeanAntideriv (r : ℝ) : ℝ :=
  (-r ^ 3 - 15 * r ^ 2 - 12 * r - 8) /
    (2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2))

private theorem hasDerivAt_goeMeanAntideriv (r : ℝ) :
    HasDerivAt goeMeanAntideriv (r * goeGapRatioPDF r) r := by
  have hq : 0 < 1 + r + r ^ 2 := quad_pos r
  have hq_ne : 1 + r + r ^ 2 ≠ 0 := hq.ne'
  have hsq_ne : Real.sqrt (1 + r + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hq_deriv := hasDerivAt_quad r
  have hsqrt_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x + x ^ 2))
      ((2 * r + 1) / (2 * Real.sqrt (1 + r + r ^ 2))) r :=
    hq_deriv.sqrt hq_ne
  have hnum_deriv : HasDerivAt (fun x : ℝ ↦ -x ^ 3 - 15 * x ^ 2 - 12 * x - 8)
      (-3 * r ^ 2 - 30 * r - 12) r := by
    have h1 := (hasDerivAt_pow 3 r).neg
    have h2 := (hasDerivAt_pow 2 r).const_mul (15 : ℝ)
    have h3 := (hasDerivAt_id r).const_mul (12 : ℝ)
    refine (hasDerivAt_of_eq (((h1.sub h2).sub h3).sub_const (8 : ℝ)) fun _ ↦ rfl).congr_deriv ?_
    ring
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2))
      ((2 * (2 * r + 1)) * Real.sqrt (1 + r + r ^ 2) +
        2 * (1 + r + r ^ 2) * ((2 * r + 1) / (2 * Real.sqrt (1 + r + r ^ 2)))) r :=
    (hq_deriv.const_mul 2).mul hsqrt_deriv
  have hden_ne : 2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2) ≠ 0 := by positivity
  refine (hasDerivAt_of_eq (hnum_deriv.div hden_deriv hden_ne) fun _ ↦ rfl).congr_deriv ?_
  rw [goeGapRatioPDF_apply, quad_rpow_five_halves]
  have hsq_sq : Real.sqrt (1 + r + r ^ 2) ^ 2 = 1 + r + r ^ 2 := Real.sq_sqrt hq.le
  field_simp
  rw [hsq_sq]
  ring

/-- Exact analytical mean adjacent gap ratio in the GOE regime:
$\langle \tilde{r} \rangle_{\mathrm{GOE}} = \int_0^1 r P_{\mathrm{GOE}}(r)\,dr = 4 - 2\sqrt{3}
\approx 0.5359$. -/
theorem mean_goeGapRatioPDF :
    ∫ r in (0 : ℝ)..1, r * goeGapRatioPDF r = 4 - 2 * Real.sqrt 3 := by
  have hint : IntervalIntegrable (fun r ↦ r * goeGapRatioPDF r) volume 0 1 :=
    (continuous_id.mul continuous_goeGapRatioPDF).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_goeMeanAntideriv r) hint]
  simp only [goeMeanAntideriv]
  norm_num
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination 12 * hsq3_sq

/-- Comparison of the GOE gap-ratio mean with the Poisson mean:
$\langle \tilde{r} \rangle_P = 2 \ln 2 - 1 < 4 - 2\sqrt{3} =
\langle \tilde{r} \rangle_{\mathrm{GOE}}$. -/
theorem mean_poissonGapRatioPDF_lt_mean_goeGapRatioPDF :
    (∫ r in (0 : ℝ)..1, r * poissonGapRatioPDF r) <
      ∫ r in (0 : ℝ)..1, r * goeGapRatioPDF r := by
  rw [mean_poissonGapRatioPDF, mean_goeGapRatioPDF]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq2_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hsq2_pos
  have hlog : Real.log 2 < 76 / 100 := by
    have h2 : Real.log 2 = Real.log (Real.sqrt 2 * Real.sqrt 2) := by
      congr 1
      exact (Real.mul_self_sqrt (by norm_num)).symm
    have h2' : Real.log (Real.sqrt 2) =
        Real.log (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt 2)) := by
      congr 1
      exact (Real.mul_self_sqrt hsq2_pos.le).symm
    rw [h2, Real.log_mul hsq2_pos.ne' hsq2_pos.ne', h2', Real.log_mul hq2_pos.ne' hq2_pos.ne']
    have h3 : Real.sqrt (Real.sqrt 2) < 119 / 100 := by
      rw [Real.sqrt_lt' (by norm_num), Real.sqrt_lt' (by norm_num)]
      norm_num
    have h4 := Real.log_le_sub_one_of_pos hq2_pos
    linarith
  have hsq3 : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Comparison of the exact Wigner-surmise GOE mean adjacent gap ratio
$\langle \tilde{r} \rangle_{\mathrm{GOE}} = 4 - 2\sqrt{3} \approx 0.5359$ with the large-$N$
numerical benchmark $0.5295 + 0.0006 = 0.5301$ quoted in `toda.tex:1050-1051`. -/
theorem mean_goeGapRatioPDF_gt_numeric_quote :
    (5301 / 10000 : ℝ) < ∫ r in (0 : ℝ)..1, r * goeGapRatioPDF r := by
  rw [mean_goeGapRatioPDF]
  have hsq3 : Real.sqrt 3 < 1734 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The literal expression written in `toda.tex:1049-1050` with denominator exponent $2$
instead of $5/2$:
$P_{\mathrm{GOE}}^{\mathrm{lit}}(\tilde{r}) =
\frac{27}{4} \frac{\tilde{r} + \tilde{r}^2}{(1 + \tilde{r} + \tilde{r}^2)^2}$. -/
@[expose]
def paperLiteralGoeGapRatioPDF (r : ℝ) : ℝ :=
  (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ 2

@[simp]
theorem paperLiteralGoeGapRatioPDF_apply (r : ℝ) :
    paperLiteralGoeGapRatioPDF r = (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ 2 := rfl

theorem paperLiteralGoeGapRatioPDF_def :
    paperLiteralGoeGapRatioPDF =
      fun r ↦ (27 / 4) * (r + r ^ 2) / (1 + r + r ^ 2) ^ 2 := rfl

private def paperLiteralGoeAntideriv (r : ℝ) : ℝ :=
  -(9 * (2 * r + 1)) / (4 * (1 + r + r ^ 2)) +
    (3 * Real.sqrt 3 / 2) * Real.arctan ((2 * r + 1) / Real.sqrt 3)

private theorem hasDerivAt_paperLiteralGoeAntideriv (r : ℝ) :
    HasDerivAt paperLiteralGoeAntideriv (paperLiteralGoeGapRatioPDF r) r := by
  have hq : 0 < 1 + r + r ^ 2 := quad_pos r
  have hq_ne : 1 + r + r ^ 2 ≠ 0 := hq.ne'
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum : HasDerivAt (fun x : ℝ ↦ -(9 * (2 * x + 1))) (-18) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).add_const (1 : ℝ)
    refine (hasDerivAt_of_eq (h1.const_mul (9 : ℝ)).neg fun _ ↦ rfl).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x + x ^ 2)) (4 * (2 * r + 1)) r :=
    (hasDerivAt_quad r).const_mul 4
  have hrat := hnum.div hden (by positivity)
  have harg : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) / Real.sqrt 3) (2 / Real.sqrt 3) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact h1.div_const (Real.sqrt 3)
  have harc := (Real.hasDerivAt_arctan ((2 * r + 1) / Real.sqrt 3)).comp r harg
  refine (hasDerivAt_of_eq (hrat.add (harc.const_mul (3 * Real.sqrt 3 / 2)))
    fun _ ↦ rfl).congr_deriv ?_
  rw [paperLiteralGoeGapRatioPDF_apply]
  have hquad_arc : 1 + ((2 * r + 1) / Real.sqrt 3) ^ 2 = 4 * (1 + r + r ^ 2) / 3 := by
    field_simp
    rw [hsq3_sq]
    ring
  rw [hquad_arc]
  field_simp
  ring

private theorem continuous_paperLiteralGoeGapRatioPDF : Continuous paperLiteralGoeGapRatioPDF := by
  unfold paperLiteralGoeGapRatioPDF
  exact (continuous_const.mul (continuous_id.add (continuous_id.pow 2))).div
    (((continuous_const.add continuous_id).add (continuous_id.pow 2)).pow 2)
    fun r ↦ pow_ne_zero 2 (quad_pos r).ne'

/-- Evaluation of the integral of `toda.tex:1049-1050`'s literal expression with exponent $2$:
$\int_0^1 \frac{27}{4} \frac{r + r^2}{(1 + r + r^2)^2}\,dr = \frac{\sqrt{3}\pi}{4} \ne 1$, showing
that the missing half-power in `(1 + \tilde{r} + \tilde{r}^2)^2` spoils probability
normalization on $[0, 1]$. -/
theorem integral_paperLiteralGoeGapRatioPDF :
    ∫ r in (0 : ℝ)..1, paperLiteralGoeGapRatioPDF r = Real.sqrt 3 * Real.pi / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_paperLiteralGoeAntideriv r)
    (continuous_paperLiteralGoeGapRatioPDF.intervalIntegrable 0 1)]
  simp only [paperLiteralGoeAntideriv]
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
    field_simp
    linarith
  have h0 : (2 * (0 : ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by
    field_simp
    ring
  rw [h1, h0, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]
  ring

theorem integral_paperLiteralGoeGapRatioPDF_ne_one :
    ∫ r in (0 : ℝ)..1, paperLiteralGoeGapRatioPDF r ≠ 1 := by
  rw [integral_paperLiteralGoeGapRatioPDF]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hgt : 1 < Real.sqrt 3 * Real.pi / 4 := by nlinarith
  exact hgt.ne'

end Papers.arxiv_2310_20217
