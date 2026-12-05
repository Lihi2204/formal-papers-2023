module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Rothermel, Thomas Schuster,
   "Development of a photothermal measurement model to determine layer thickness of
   multi-layered coating systems with unknown thermal properties", arXiv:2301.10050v1,
   https://arxiv.org/abs/2301.10050. Original paper Copyright (c) 2023 Dimitri Rothermel,
   Thomas Schuster, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties of any kind (Section 5 of CC BY 4.0; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_10050.ScalingSmoothness

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# One-Layered and Two-Layered Coating Thermal-Wave Interference

Formalization of the one-layer and two-layer coating thermal-wave interference models and the
specializations of the general multi-layer equations from Sections 3.3.1, 3.3.2, and 3.4 of
Dimitri Rothermel and Thomas Schuster, *"Development of a photothermal measurement model to
determine layer thickness of multi-layered coating systems with unknown thermal properties"*
(`arXiv:2301.10050v1`), under standard Lean axioms:

1. **One-layered coatings on a thermally thick substrate**:
   multiple-reflection wave-train families `oneLayerFirstWave` ($a_k$) and `oneLayerSecondWave`
   ($b_k$), strict sub-unitary damping `norm_oneLayer_roundTrip_lt_one`, geometric series
   summations `oneLayer_firstSeries_eq` and `oneLayer_secondSeries_eq`, surface superposition
   `oneLayer_superposition_eq` and `oneLayer_phasor_eq`, time-dependent surface field
   `oneLayer_surfaceTemp_eq`, Cartesian real/imaginary parts `oneLayer_re_phasor_eq` and
   `oneLayer_im_phasor_eq` with positive denominator `oneLayer_denom_pos`, closed-form amplitude
   `oneLayer_amplitude_eq` and phase `oneLayer_phase_eq`, polar form `oneLayer_polar_eq`, and
   unconditional multi-frequency identifiability of thickness
   (`oneLayer_thickness_identifiable_of_all_freq`) and diffusivity
   (`oneLayer_diffusivity_identifiable_of_all_freq`) when $e_1 \neq e_2$.
2. **Two-layered coatings and multi-layer specializations**:
   multiple-reflection series `twoLayer_effectiveGamma_eq_tsum`, rational Möbius formula
   `twoLayer_effectiveGamma_eq`, thick-second-layer limits `twoLayer_effectiveGamma_tendsto` and
   `twoLayer_surfacePhasor_tendsto_oneLayer`, two-layer surface field `twoLayer_surfaceTemp_eq`,
   amplitude `twoLayer_amplitude_eq_sqrt`, phase `twoLayer_phase_eq_arctan`, polar form
   `twoLayer_polar_eq`, and specializations `multiLayer_spec_one` and `multiLayer_spec_two`.

## Main declarations

* `Papers.arxiv_2301_10050.oneLayerFirstWave`, `Papers.arxiv_2301_10050.oneLayerSecondWave`,
  `Papers.arxiv_2301_10050.norm_oneLayer_roundTrip_lt_one`,
  `Papers.arxiv_2301_10050.oneLayer_firstSeries_eq`,
  `Papers.arxiv_2301_10050.oneLayer_secondSeries_eq`,
  `Papers.arxiv_2301_10050.oneLayer_superposition_eq`,
  `Papers.arxiv_2301_10050.oneLayer_surfaceTemp_eq`.
* `Papers.arxiv_2301_10050.oneLayer_denom_pos`, `Papers.arxiv_2301_10050.oneLayer_re_phasor_eq`,
  `Papers.arxiv_2301_10050.oneLayer_im_phasor_eq`,
  `Papers.arxiv_2301_10050.oneLayer_amplitude_eq`, `Papers.arxiv_2301_10050.oneLayer_phase_eq`,
  `Papers.arxiv_2301_10050.oneLayer_polar_eq`,
  `Papers.arxiv_2301_10050.oneLayer_thickness_identifiable_of_all_freq`,
  `Papers.arxiv_2301_10050.oneLayer_diffusivity_identifiable_of_all_freq`.
* `Papers.arxiv_2301_10050.twoLayer_effectiveGamma_eq_tsum`,
  `Papers.arxiv_2301_10050.twoLayer_effectiveGamma_eq`,
  `Papers.arxiv_2301_10050.twoLayer_effectiveGamma_tendsto`,
  `Papers.arxiv_2301_10050.twoLayer_surfacePhasor_tendsto_oneLayer`,
  `Papers.arxiv_2301_10050.twoLayer_surfaceTemp_eq`,
  `Papers.arxiv_2301_10050.twoLayer_amplitude_eq_sqrt`,
  `Papers.arxiv_2301_10050.twoLayer_phase_eq_arctan`,
  `Papers.arxiv_2301_10050.twoLayer_polar_eq`,
  `Papers.arxiv_2301_10050.multiLayer_spec_one`, `Papers.arxiv_2301_10050.multiLayer_spec_two`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 3.3.1 (`\eqref{X}`, `\eqref{temperatur}`, `\eqref{temp}`, `\eqref{amplitude}`,
    `\eqref{phase}`, lines 467–562): `oneLayerFirstWave`, `oneLayerSecondWave`,
    `norm_oneLayer_roundTrip_lt_one`, `oneLayer_firstSeries_eq`, `oneLayer_secondSeries_eq`,
    `oneLayer_superposition_eq`, `oneLayer_phasor_eq`, `oneLayer_surfaceTemp_eq`,
    `oneLayer_denom_pos`, `oneLayer_re_phasor_eq`, `oneLayer_im_phasor_eq`,
    `oneLayer_amplitude_eq`, `oneLayer_phase_eq`, `oneLayer_polar_eq`,
    `oneLayer_thickness_identifiable_of_all_freq`, `oneLayer_diffusivity_identifiable_of_all_freq`.
  - Section 3.3.2 (`\label{fig:ngleich2Fall}`, `\eqref{3}`, lines 620–658):
    `twoLayer_effectiveGamma_eq_tsum`, `twoLayer_effectiveGamma_eq`,
    `twoLayer_effectiveGamma_tendsto`, `twoLayer_surfacePhasor_tendsto_oneLayer`,
    `twoLayer_surfaceTemp_eq`, `twoLayer_amplitude_eq_sqrt`, `twoLayer_phase_eq_arctan`,
    `twoLayer_polar_eq`.
  - Section 3.4 (`\eqref{finalFormula}`, specializations to $n = 1$ and $n = 2$):
    `multiLayer_spec_one`, `multiLayer_spec_two`.

## Formalization Notes

In Section 3.3.1, `\eqref{X}` (line 468) and line 505 write the zeroth-order constant $1$ inside
$\sum_{n=1}^{\infty}$ rather than outside (and line 509 prints $T_0 A R_1$ for $T_0 A_0 R_1$); the
displayed expressions for $\mathrm{Re}[\tilde{T}(x=0)]$ and $\mathrm{Im}[\tilde{T}(x=0)]$ (lines
537 and 544) omit $T_0 A_0$, print $R_0^2 R_1^2$ for $R_0 R_1$ in the first squared denominator
term, and print $-R_0^2 R_1^2$ and $(1 - R_1)$ for $-R_0 R_1^2$ and $(1 - R_0)$ in the real
numerator; and `\eqref{amplitude}` (line 551) omits $T_0 A_0$. This module proves the exact
repaired identities, while counterexamples to the literal printed expressions are given in
`Papers/arxiv_2301_10050/Errata.lean`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

private lemma fin1_pos {a : ℝ} (ha : 0 < a) : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i :=
  fun i ↦ by fin_cases i; exact ha

private lemma fin2_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> assumption

private lemma fin3_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i : Fin 3, 0 < (![a, b, c] : Fin 3 → ℝ) i :=
  fun i ↦ by fin_cases i <;> assumption

section OneLayerCoating

/-- The $k$-th reflection-order thermal wave train
$a_k = T_0 A_0 \bigl(R_0 R_1 \exp(-2\sigma_1 L_1)\bigr)^k$ in a one-layer coating system among
waves reflected first at the top interface $M_0$–$M_1$. -/
noncomputable def oneLayerFirstWave (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ) (k : ℕ) : ℂ :=
  ((T₀ * A₀ : ℝ) : ℂ) * ((R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) ^ k

/-- Definitional unfolding for `oneLayerFirstWave`. -/
theorem oneLayerFirstWave_def (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ) (k : ℕ) :
    oneLayerFirstWave T₀ A₀ R₀ R₁ σ₁ L₁ k =
      ((T₀ * A₀ : ℝ) : ℂ) * ((R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) ^ k := by
  rfl

/-- The $k$-th reflection-order thermal wave train
$b_k = T_0 A_0 R_1 \exp(-2\sigma_1 L_1) \bigl(R_0 R_1 \exp(-2\sigma_1 L_1)\bigr)^k$ in a one-layer
coating system among waves reflected first at the coating-substrate interface $M_1$–$M_2$. -/
noncomputable def oneLayerSecondWave (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ) (k : ℕ) : ℂ :=
  ((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) *
    ((R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) ^ k

/-- Definitional unfolding for `oneLayerSecondWave`. -/
theorem oneLayerSecondWave_def (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ) (k : ℕ) :
    oneLayerSecondWave T₀ A₀ R₀ R₁ σ₁ L₁ k =
      ((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) *
        ((R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) ^ k := by
  rfl

private lemma norm_refl_mul_exp_lt_one {R₀ R₁ α₁ L₁ ω : ℝ}
    (hR₀ : |R₀| < 1) (hR₁ : |R₁| < 1) (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    ‖(R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))‖ < 1 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hexp := norm_exp_neg_two_mul_waveNumber_lt_one hα₁ hω hL₁
  have hprod : |R₀| * |R₁| < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg R₀) hR₁.le) hR₀
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hprod.le) hexp

/-- Strict sub-unitary bound $\|R_0 R_1 \exp(-2\sigma_1 L_1)\| < 1$ on the one-layer round-trip
reflection-propagation factor for positive thermophysical parameters, thickness, and frequency. -/
theorem norm_oneLayer_roundTrip_lt_one {e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    ‖(reflectionCoeff e₁ e₀ : ℂ) * (reflectionCoeff e₁ e₂ : ℂ) *
      Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))‖ < 1 :=
  norm_refl_mul_exp_lt_one (abs_reflection_lt_one he₁ he₀) (abs_reflection_lt_one he₁ he₂)
    hα₁ hL₁ hω

/-- Closed-form geometric series summation for the first family of multiple-reflection wave trains
in a one-layer coating:
$\sum_{k=0}^{\infty} a_k = \frac{T_0 A_0}{1 - R_0 R_1 \exp(-2\sigma_1 L_1)}$. -/
theorem oneLayer_firstSeries_eq (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ)
    (h : ‖(R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))‖ < 1) :
    ∑' k : ℕ, oneLayerFirstWave T₀ A₀ R₀ R₁ σ₁ L₁ k =
      ((T₀ * A₀ : ℝ) : ℂ) / (1 - (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) := by
  simp_rw [oneLayerFirstWave_def]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h, div_eq_mul_inv]

/-- Closed-form geometric series summation for the second family of multiple-reflection wave trains
in a one-layer coating:
$\sum_{k=0}^{\infty} b_k =
\frac{T_0 A_0 R_1 \exp(-2\sigma_1 L_1)}{1 - R_0 R_1 \exp(-2\sigma_1 L_1)}$. -/
theorem oneLayer_secondSeries_eq (T₀ A₀ R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ)
    (h : ‖(R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))‖ < 1) :
    ∑' k : ℕ, oneLayerSecondWave T₀ A₀ R₀ R₁ σ₁ L₁ k =
      ((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) /
        (1 - (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) := by
  simp_rw [oneLayerSecondWave_def]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h, div_eq_mul_inv]

/-- Explicit rational representation of the one-layer complex surface temperature phasor
$\tilde{T}(x = 0) = T_0 A_0 \frac{1 + R_1 \exp(-2\sigma_1 L_1)}
{1 - R_0 R_1 \exp(-2\sigma_1 L_1)}$. -/
theorem oneLayer_phasor_eq (A₀ e₀ e₁ e₂ α₁ L₁ ω : ℝ) :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let σ₁ : ℂ := waveNumber α₁ ω
    surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      ((T₀ * A₀ : ℝ) : ℂ) *
        ((1 + (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) /
          (1 - (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)))) := by
  intro R₀ R₁ T₀ σ₁
  rw [surfacePhasor_def, surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
  change ((T₀ * A₀ : ℝ) : ℂ) *
      ((1 + (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) /
        (1 - (R₀ : ℂ) * ((R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))))) = _
  ring

/-- Superposition of both multiple-reflection wave-train families at the surface $x = 0$ of a
one-layer coating system equals `surfacePhasor`:
$\sum_{k=0}^{\infty} a_k + \sum_{k=0}^{\infty} b_k = \tilde{T}(x = 0)$. -/
theorem oneLayer_superposition_eq (A₀ : ℝ) {e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let σ₁ : ℂ := waveNumber α₁ ω
    (∑' k : ℕ, oneLayerFirstWave T₀ A₀ R₀ R₁ σ₁ L₁ k) +
        (∑' k : ℕ, oneLayerSecondWave T₀ A₀ R₀ R₁ σ₁ L₁ k) =
      surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω := by
  intro R₀ R₁ T₀ σ₁
  have hnorm : ‖(R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))‖ < 1 :=
    norm_oneLayer_roundTrip_lt_one he₀ he₁ he₂ hα₁ hL₁ hω
  rw [oneLayer_firstSeries_eq T₀ A₀ R₀ R₁ σ₁ L₁ hnorm,
    oneLayer_secondSeries_eq T₀ A₀ R₀ R₁ σ₁ L₁ hnorm,
    oneLayer_phasor_eq A₀ e₀ e₁ e₂ α₁ L₁ ω]
  dsimp only [R₀, R₁, T₀, σ₁]
  push_cast; ring

/-- Time-dependent complex surface temperature $T(x = 0, t) = \tilde{T}(x = 0)
\exp\bigl[i(\omega t - \pi / 4)\bigr]$ for a one-layer coating system. -/
theorem oneLayer_surfaceTemp_eq (A₀ e₀ e₁ e₂ α₁ L₁ ω t : ℝ) :
    surfaceField 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω t =
      surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω *
        Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [surfaceField_def]

private lemma exp_neg_two_mul_waveNumber_eq (α₁ L₁ ω : ℝ) :
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ)) =
      ((Real.exp x : ℝ) : ℂ) * (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I) := by
  intro x
  rw [waveNumber_eq_inv_diffusionLength]
  have harg : -2 * (((1 : ℂ) + Complex.I) * ((diffusionLength α₁ ω : ℝ) : ℂ)⁻¹) *
      (L₁ : ℂ) = (x : ℂ) + (x : ℂ) * Complex.I := by dsimp only [x]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_ofReal_mul_I]

private lemma oneLayer_normSq_eq (R₀ R₁ x : ℝ) :
    Complex.normSq (1 - (R₀ : ℂ) * ((R₁ : ℂ) *
      (((Real.exp x : ℝ) : ℂ) * (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)))) =
      (1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
        (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
    Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Complex.I_im, mul_one,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, zero_add, add_zero, zero_sub]
  ring

/-- Strict positivity of the Cartesian common denominator
$(1 - R_0 R_1 e^x \cos x)^2 + (R_0 R_1 e^x \sin x)^2 > 0$ for a one-layer coating system with
positive parameters. -/
theorem oneLayer_denom_pos {e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    0 < (1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
      (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2 := by
  intro R₀ R₁ x
  have hnorm := norm_oneLayer_roundTrip_lt_one he₀ he₁ he₂ hα₁ hL₁ hω
  have hne : 1 - (R₀ : ℂ) * ((R₁ : ℂ) * Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))) ≠ 0 := by
    intro h
    have heq : (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ)) = 1 := by
      have hmul := (sub_eq_zero.mp h).symm
      simpa only [mul_assoc] using hmul
    rw [heq, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hnsq := Complex.normSq_pos.mpr hne
  rwa [exp_neg_two_mul_waveNumber_eq, oneLayer_normSq_eq] at hnsq

/-- Exact real part of the one-layer complex surface temperature phasor $\tilde{T}(x = 0)$ in terms
of $x = -2 L_1 / \mu_1$, $R_0 = R(e_1, e_0)$, $R_1 = R(e_1, e_2)$, and $T_0 = T(e_1, e_0)$. -/
theorem oneLayer_re_phasor_eq (A₀ : ℝ) {e₀ e₁ e₂ α₁ L₁ ω : ℝ} :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re =
      T₀ * A₀ * (1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x -
        R₁ ^ 2 * R₀ * Real.exp (2 * x)) /
        ((1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
          (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2) := by
  intro R₀ R₁ T₀ x
  rw [surfacePhasor_def, surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
  change (((T₀ * A₀ : ℝ) : ℂ) * ((1 + (R₁ : ℂ) *
      Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))) /
      (1 - (R₀ : ℂ) * ((R₁ : ℂ) * Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ)))))).re = _
  rw [exp_neg_two_mul_waveNumber_eq, Complex.re_ofReal_mul, Complex.div_re, ← add_div,
    oneLayer_normSq_eq]
  set u : ℂ := 1 + (R₁ : ℂ) * (((Real.exp x : ℝ) : ℂ) *
    (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I))
  set v : ℂ := 1 - (R₀ : ℂ) * ((R₁ : ℂ) * (((Real.exp x : ℝ) : ℂ) *
    (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)))
  have hnum : u.re * v.re + u.im * v.im =
      1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x) := by
    dsimp only [u, v]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Complex.I_im, mul_one,
      Complex.add_im, Complex.one_im, Complex.sub_im, Complex.mul_im, zero_add, add_zero, zero_sub]
    have hexp2 : Real.exp x * Real.exp x = Real.exp (2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (1 + R₁ * (Real.exp x * Real.cos x)) * (1 - R₀ * (R₁ * (Real.exp x * Real.cos x))) +
          R₁ * (Real.exp x * Real.sin x) * -(R₀ * (R₁ * (Real.exp x * Real.sin x)))
          = 1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x -
              R₁ ^ 2 * R₀ * (Real.exp x * Real.exp x) * (Real.cos x ^ 2 + Real.sin x ^ 2) := by
              ring
      _ = 1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x) := by
            rw [hexp2, Real.cos_sq_add_sin_sq x, mul_one]
  rw [hnum, mul_div_assoc']

/-- Exact imaginary part of the one-layer complex surface temperature phasor $\tilde{T}(x = 0)$ in
terms of $x = -2 L_1 / \mu_1$, $R_0 = R(e_1, e_0)$, $R_1 = R(e_1, e_2)$, and $T_0 = T(e_1, e_0)$. -/
theorem oneLayer_im_phasor_eq (A₀ : ℝ) {e₀ e₁ e₂ α₁ L₁ ω : ℝ} :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im =
      T₀ * A₀ * ((1 + R₀) * (R₁ * Real.exp x * Real.sin x)) /
        ((1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
          (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2) := by
  intro R₀ R₁ T₀ x
  rw [surfacePhasor_def, surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
  change (((T₀ * A₀ : ℝ) : ℂ) * ((1 + (R₁ : ℂ) *
      Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))) /
      (1 - (R₀ : ℂ) * ((R₁ : ℂ) * Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ)))))).im = _
  rw [exp_neg_two_mul_waveNumber_eq, Complex.im_ofReal_mul, Complex.div_im, ← sub_div,
    oneLayer_normSq_eq]
  set u : ℂ := 1 + (R₁ : ℂ) * (((Real.exp x : ℝ) : ℂ) *
    (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I))
  set v : ℂ := 1 - (R₀ : ℂ) * ((R₁ : ℂ) * (((Real.exp x : ℝ) : ℂ) *
    (((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)))
  have hnum : u.im * v.re - u.re * v.im = (1 + R₀) * (R₁ * Real.exp x * Real.sin x) := by
    dsimp only [u, v]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, Complex.I_im, mul_one,
      Complex.add_im, Complex.one_im, Complex.sub_im, Complex.mul_im, zero_add, add_zero, zero_sub]
    ring
  rw [hnum, mul_div_assoc']

/-- Exact closed-form real surface temperature oscillation amplitude $A_{\tilde{T}}$ for a one-layer
coating system in terms of $x = -2 L_1 / \mu_1$, $R_0$, $R_1$, and $T_0 A_0$. -/
theorem oneLayer_amplitude_eq {A₀ e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    surfaceAmplitude 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      T₀ * A₀ * Real.sqrt
        ((1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x)) ^ 2 +
          (R₁ * (1 + R₀) * Real.exp x * Real.sin x) ^ 2) /
        ((1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
          (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2) := by
  intro R₀ R₁ T₀ x
  rw [surfaceAmplitude_eq_sqrt, oneLayer_re_phasor_eq A₀, oneLayer_im_phasor_eq A₀]
  set Nre : ℝ := 1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x)
  set Nim : ℝ := R₁ * (1 + R₀) * Real.exp x * Real.sin x
  set D : ℝ := (1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
    (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2
  have hNim_eq : (1 + R₀) * (R₁ * Real.exp x * Real.sin x) = Nim := by dsimp only [Nim]; ring
  rw [hNim_eq]
  have hD : 0 < D := oneLayer_denom_pos he₀ he₁ he₂ hα₁ hL₁ hω
  have hscale : 0 < T₀ * A₀ / D := div_pos (mul_pos (transmissionCoeff_pos he₁ he₀) hA₀) hD
  have hsq : (T₀ * A₀ * Nre / D) ^ 2 + (T₀ * A₀ * Nim / D) ^ 2 =
      (T₀ * A₀ / D) ^ 2 * (Nre ^ 2 + Nim ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale.le]
  ring

/-- Exact closed-form surface phase angle $\varphi_{\tilde{T}}$ for a one-layer coating system in
terms of $x = -2 L_1 / \mu_1$, $R_0 = R(e_1, e_0)$, and $R_1 = R(e_1, e_2)$. -/
theorem oneLayer_phase_eq {e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      Real.arctan (((1 + R₀) * (R₁ * Real.exp x * Real.sin x)) /
        (1 + (1 - R₀) * R₁ * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x))) := by
  intro R₀ R₁ x
  have he := fin2_pos he₁ he₂
  rw [surfacePhase_eq_arctan_phasor 0 ![α₁] ![L₁] ω one_pos he₀ he]
  have hre_pos : 0 < (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re :=
    multiLayer_re_phasor_pos 0 one_pos he₀ he (fin1_pos hα₁) (fin1_pos hL₁) hω
  set T₀ : ℝ := transmissionCoeff e₁ e₀
  set Nre : ℝ := 1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x)
  set Nim : ℝ := (1 + R₀) * (R₁ * Real.exp x * Real.sin x)
  set D : ℝ := (1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
    (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2
  have hre_eq : (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re = T₀ * 1 * Nre / D :=
    oneLayer_re_phasor_eq 1
  have him_eq : (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im = T₀ * 1 * Nim / D :=
    oneLayer_im_phasor_eq 1
  rw [hre_eq] at hre_pos
  rw [hre_eq, him_eq]
  have hD : D ≠ 0 := (oneLayer_denom_pos he₀ he₁ he₂ hα₁ hL₁ hω).ne'
  have hT₀ : T₀ ≠ 0 := (transmissionCoeff_pos he₁ he₀).ne'
  have hNre : Nre ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, zero_div] at hre_pos; exact hre_pos.false
  congr 1
  have hden_eq : 1 + (1 - R₀) * R₁ * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x) =
      Nre := by dsimp only [Nre]; ring
  rw [hden_eq]
  field_simp

/-- Polar coordinate factorization $\tilde{T}(x = 0) = A_{\tilde{T}} \exp(i\varphi_{\tilde{T}})$
for the one-layer complex surface temperature phasor. -/
theorem oneLayer_polar_eq {A₀ e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      ((surfaceAmplitude 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω : ℝ) : ℂ) *
        Complex.exp ((surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω : ℝ) * Complex.I) :=
  (multiLayer_polar_eq 0 0 hA₀ he₀ (fin2_pos he₁ he₂) (fin1_pos hα₁) (fin1_pos hL₁) hω).1

private lemma oneLayer_surfacePhase_eq_zero_iff {e₀ e₁ e₂ α₁ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hne : e₁ ≠ e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω = 0 ↔
      Real.sin (-2 * L₁ / diffusionLength α₁ ω) = 0 := by
  have he := fin2_pos he₁ he₂
  rw [surfacePhase_eq_arctan_phasor 0 ![α₁] ![L₁] ω one_pos he₀ he]
  have hre_pos : 0 < (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re :=
    multiLayer_re_phasor_pos 0 one_pos he₀ he (fin1_pos hα₁) (fin1_pos hL₁) hω
  have harctan :
      Real.arctan
          ((surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im /
            (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re) = 0 ↔
        (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_div, Real.arctan_zero]⟩
    have hdiv :
        (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im /
          (surfacePhasor 0 1 e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re = 0 :=
      Real.arctan_strictMono.injective (h.trans Real.arctan_zero.symm)
    exact (div_eq_zero_iff.mp hdiv).resolve_right hre_pos.ne'
  rw [harctan, oneLayer_im_phasor_eq 1, div_eq_zero_iff]
  set R₀ : ℝ := reflectionCoeff e₁ e₀
  set R₁ : ℝ := reflectionCoeff e₁ e₂
  set T₀ : ℝ := transmissionCoeff e₁ e₀
  set x : ℝ := -2 * L₁ / diffusionLength α₁ ω
  have hD : (1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
      (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2 ≠ 0 :=
    (oneLayer_denom_pos he₀ he₁ he₂ hα₁ hL₁ hω).ne'
  have hT₀ : T₀ ≠ 0 := (transmissionCoeff_pos he₁ he₀).ne'
  have h1R₀ : 1 + R₀ ≠ 0 := by rw [← transmissionCoeff_def]; exact hT₀
  have hR₁ : R₁ ≠ 0 := fun h0 ↦ hne ((reflection_zero_iff he₁ he₂).mp h0)
  have hpref : T₀ * 1 ≠ 0 := mul_ne_zero hT₀ one_ne_zero
  have hRE : R₁ * Real.exp x ≠ 0 := mul_ne_zero hR₁ (Real.exp_ne_zero x)
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · have hrest := (mul_eq_zero.mp (h.resolve_right hD)).resolve_left hpref
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hrest).resolve_left h1R₀)).resolve_left hRE
  · rw [h, mul_zero, mul_zero, mul_zero]

private lemma oneLayer_thickness_lt_absurd {e₀ e₁ e₂ α₁ L₁ L₁' : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hne : e₁ ≠ e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hlt : L₁ < L₁')
    (hφ : ∀ ω > 0,
      surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
        surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁'] ω) :
    False := by
  have hL₁' : 0 < L₁' := hL₁.trans hlt
  set ω : ℝ := Real.pi ^ 2 * α₁ / (2 * L₁' ^ 2)
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hL_ne : L₁' ≠ 0 := hL₁'.ne'
  have hμ : diffusionLength α₁ ω = 2 * L₁' / Real.pi := by
    rw [diffusionLength_def]
    have harg : 2 * α₁ / ω = (2 * L₁' / Real.pi) ^ 2 := by
      dsimp only [ω]; have hα_ne : α₁ ≠ 0 := hα₁.ne'; field_simp
    rw [harg, Real.sqrt_sq (by positivity)]
  have hφ' : surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁'] ω = 0 := by
    rw [oneLayer_surfacePhase_eq_zero_iff he₀ he₁ he₂ hne hα₁ hL₁' hω, hμ]
    have hx' : -2 * L₁' / (2 * L₁' / Real.pi) = -Real.pi := by field_simp
    rw [hx', Real.sin_neg, Real.sin_pi, neg_zero]
  have hφ₁ : surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω = 0 := by rw [hφ ω hω, hφ']
  have hsin := (oneLayer_surfacePhase_eq_zero_iff he₀ he₁ he₂ hne hα₁ hL₁ hω).mp hφ₁
  have hx : -2 * L₁ / (2 * L₁' / Real.pi) = -(Real.pi * (L₁ / L₁')) := by field_simp
  rw [hμ, hx, Real.sin_neg, neg_eq_zero] at hsin
  have hpos_arg : 0 < Real.pi * (L₁ / L₁') := mul_pos Real.pi_pos (div_pos hL₁ hL₁')
  have hlt_pi : Real.pi * (L₁ / L₁') < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ((div_lt_one hL₁').mpr hlt) Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi).ne' hsin

/-- Multi-frequency thickness identifiability for a one-layer coating on a substrate with nonzero
thermal effusivity contrast ($e_1 \neq e_2$): if two positive thicknesses $L_1, L_1' > 0$ produce
identical surface phase angles at all positive modulation frequencies $\omega > 0$, then
$L_1 = L_1'$. -/
theorem oneLayer_thickness_identifiable_of_all_freq {e₀ e₁ e₂ α₁ L₁ L₁' : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hne : e₁ ≠ e₂)
    (hα₁ : 0 < α₁) (hL₁ : 0 < L₁) (hL₁' : 0 < L₁')
    (hφ : ∀ ω > 0,
      surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
        surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁'] ω) :
    L₁ = L₁' := by
  rcases lt_trichotomy L₁ L₁' with hlt | rfl | hgt
  · exact False.elim (oneLayer_thickness_lt_absurd he₀ he₁ he₂ hne hα₁ hL₁ hlt hφ)
  · rfl
  · exact False.elim
      (oneLayer_thickness_lt_absurd he₀ he₁ he₂ hne hα₁ hL₁' hgt fun ω hω ↦ (hφ ω hω).symm)

/-- Multi-frequency thermal diffusivity identifiability for a one-layer coating of known positive
thickness $L_1 > 0$ on a substrate with nonzero thermal effusivity contrast ($e_1 \neq e_2$): if
two positive diffusivities $\alpha_1, \alpha_1' > 0$ produce identical surface phase angles at all
positive modulation frequencies $\omega > 0$, then $\alpha_1 = \alpha_1'$. -/
theorem oneLayer_diffusivity_identifiable_of_all_freq {e₀ e₁ e₂ α₁ α₁' L₁ : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hne : e₁ ≠ e₂)
    (hα₁ : 0 < α₁) (hα₁' : 0 < α₁') (hL₁ : 0 < L₁)
    (hφ : ∀ ω > 0,
      surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
        surfacePhase 0 e₀ ![e₁, e₂] ![α₁'] ![L₁] ω) :
    α₁ = α₁' := by
  set c : ℝ := Real.sqrt (α₁ / α₁')
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hα₁ hα₁')
  have hc_sq : c ^ 2 * α₁' = α₁ := by
    dsimp only [c]
    rw [Real.sq_sqrt (div_pos hα₁ hα₁').le, div_mul_cancel₀ α₁ hα₁'.ne']
  have hα_vec : (fun i : Fin 1 ↦ c ^ 2 * (![α₁'] : Fin 1 → ℝ) i) = ![α₁] := by
    ext i; fin_cases i; simp [hc_sq]
  have hL_vec : (fun i : Fin 1 ↦ c * (![L₁] : Fin 1 → ℝ) i) = ![c * L₁] := by
    ext i; fin_cases i; simp
  have hφ_scaled : ∀ ω > 0,
      surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
        surfacePhase 0 e₀ ![e₁, e₂] ![α₁] ![c * L₁] ω := by
    intro ω hω
    have hsc := surfacePhase_scale_diffusivity_thickness 0 e₀ ![e₁, e₂] ![α₁'] ![L₁] ω hc
    rw [hα_vec, hL_vec] at hsc
    rw [hφ ω hω, ← hsc]
  have hL_eq : L₁ = c * L₁ :=
    oneLayer_thickness_identifiable_of_all_freq he₀ he₁ he₂ hne hα₁ hL₁ (mul_pos hc hL₁) hφ_scaled
  have hc_one : c = 1 := mul_right_cancel₀ hL₁.ne' (by linarith)
  calc
    α₁ = c ^ 2 * α₁' := hc_sq.symm
    _ = 1 ^ 2 * α₁' := by rw [hc_one]
    _ = α₁' := by ring

end OneLayerCoating

section TwoLayerCoating

/-- Multiple-reflection geometric series expansion of the effective reflection coefficient
$\Gamma_1$ at the $M_1$–$M_2$ interface of a two-layer coating system in both Stokes-transmission
and reflection-contrast forms. -/
theorem twoLayer_effectiveGamma_eq_tsum (α₁ L₁ : ℝ) {e₁ e₂ e₃ α₂ L₂ ω : ℝ}
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃)
    (hα₂ : 0 < α₂) (hL₂ : 0 < L₂) (hω : 0 < ω) :
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let R₁' : ℝ := reflectionCoeff e₂ e₁
    let T₁ : ℝ := transmissionCoeff e₁ e₂
    let T₁' : ℝ := transmissionCoeff e₂ e₁
    let R₂ : ℝ := reflectionCoeff e₂ e₃
    let σ₂ : ℂ := waveNumber α₂ ω
    effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
        (R₁ : ℂ) + ((T₁ * T₁' * R₂ : ℝ) : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ)) *
          ∑' k : ℕ, (((R₁' * R₂ : ℝ) : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) ^ k ∧
      effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
        (R₁ : ℂ) + (((1 - R₁ ^ 2) * R₂ : ℝ) : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ)) *
          ∑' k : ℕ, (((-R₁ * R₂ : ℝ) : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) ^ k := by
  intro R₁ R₁' T₁ T₁' R₂ σ₂
  set E : ℂ := Complex.exp (-2 * σ₂ * (L₂ : ℂ))
  have hm : effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      mobiusReflect R₁ ((R₂ : ℂ) * E) := by
    rw [effectiveGamma_succ, effectiveGamma_zero]; rfl
  have hR₁ : |R₁| < 1 := abs_reflection_lt_one he₁ he₂
  have hw : ‖(R₂ : ℂ) * E‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg E) (abs_reflection_lt_one he₂ he₃).le)
      (norm_exp_neg_two_mul_waveNumber_lt_one hα₂ hω hL₂)
  have hbase : effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      (R₁ : ℂ) + (((1 - R₁ ^ 2) * R₂ : ℝ) : ℂ) * E *
        ∑' k : ℕ, (((-R₁ * R₂ : ℝ) : ℂ) * E) ^ k := by
    rw [hm, mobiusReflect_eq_tsum hR₁ hw]
    have hterm : (fun k : ℕ ↦ (-(R₁ : ℂ)) ^ k * ((R₂ : ℂ) * E) ^ (k + 1)) =
        fun k : ℕ ↦ ((R₂ : ℂ) * E) * (((-R₁ * R₂ : ℝ) : ℂ) * E) ^ k := by
      ext k; push_cast; ring
    rw [hterm, tsum_mul_left]; push_cast; ring
  refine ⟨?_, hbase⟩
  rw [hbase, ← transmission_reciprocity he₁.ne' he₂.ne',
    ← reflection_upward_eq_neg he₁.ne' he₂.ne']

/-- Closed-form rational Möbius representation of the effective reflection coefficient $\Gamma_1$
for a two-layer coating system:
$\Gamma_1 = \frac{R_1 + R_2 \exp(-2\sigma_2 L_2)}{1 + R_1 R_2 \exp(-2\sigma_2 L_2)}$. -/
theorem twoLayer_effectiveGamma_eq (e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω : ℝ) :
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let R₂ : ℝ := reflectionCoeff e₂ e₃
    let σ₂ : ℂ := waveNumber α₂ ω
    effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      ((R₁ : ℂ) + (R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) /
        (1 + (R₁ : ℂ) * (R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) := by
  intro R₁ R₂ σ₂
  rw [effectiveGamma_succ, effectiveGamma_zero, mobiusReflect_def]
  change ((R₁ : ℂ) + (R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) /
      (1 + (R₁ : ℂ) * ((R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ)))) = _
  ring

/-- Thick-layer limit $\lim_{L_2 \to +\infty} \Gamma_1 = R_1$ of the two-layer effective reflection
coefficient as the second coating thickness grows without bound. -/
theorem twoLayer_effectiveGamma_tendsto (e₁ e₂ e₃ α₁ L₁ : ℝ) {α₂ ω : ℝ}
    (hα₂ : 0 < α₂) (hω : 0 < ω) :
    Tendsto (fun L₂ : ℝ ↦ effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω)
      atTop (𝓝 (reflectionCoeff e₁ e₂ : ℂ)) := by
  simp_rw [twoLayer_effectiveGamma_eq]
  set R₁ : ℂ := (reflectionCoeff e₁ e₂ : ℂ)
  set R₂ : ℂ := (reflectionCoeff e₂ e₃ : ℂ)
  have hexp := tendsto_exp_neg_two_mul_waveNumber hα₂ hω
  have hnum : Tendsto
      (fun L₂ : ℝ ↦ R₁ + R₂ * Complex.exp (-2 * waveNumber α₂ ω * (L₂ : ℂ)))
      atTop (𝓝 (R₁ + R₂ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hden : Tendsto
      (fun L₂ : ℝ ↦ (1 : ℂ) + R₁ * R₂ * Complex.exp (-2 * waveNumber α₂ ω * (L₂ : ℂ)))
      atTop (𝓝 (1 + R₁ * R₂ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hlim : (R₁ + R₂ * 0) / (1 + R₁ * R₂ * 0) = R₁ := by ring
  have hdiv := hnum.div hden (by simp)
  rwa [hlim] at hdiv

/-- Asymptotic convergence of the two-layer complex surface temperature phasor to the one-layer
surface temperature phasor as the second coating thickness $L_2 \to +\infty$. -/
theorem twoLayer_surfacePhasor_tendsto_oneLayer (A₀ : ℝ) {e₀ e₁ e₂ : ℝ} (e₃ : ℝ)
    {α₁ α₂ L₁ ω : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    Tendsto
      (fun L₂ : ℝ ↦ surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω)
      atTop
      (𝓝 (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω)) := by
  have hγ := twoLayer_effectiveGamma_tendsto e₁ e₂ e₃ α₁ L₁ hα₂ hω
  set R₀ : ℝ := reflectionCoeff e₁ e₀
  set R₁ : ℝ := reflectionCoeff e₁ e₂
  set T₀ : ℝ := transmissionCoeff e₁ e₀
  set E₁ : ℂ := Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))
  have hfn : (fun L₂ : ℝ ↦ surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω) =
      fun L₂ : ℝ ↦ ((T₀ * A₀ : ℝ) : ℂ) *
        ((1 + effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω * E₁) /
          (1 - (R₀ : ℂ) * (effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω * E₁))) := by
    ext L₂
    rw [surfacePhasor_def, surfaceResponse_def, surfaceTransfer_def]
    dsimp only [R₀, R₁, T₀, E₁]; simp only [Matrix.cons_val_zero]
  have hlim : surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      ((T₀ * A₀ : ℝ) : ℂ) * ((1 + (R₁ : ℂ) * E₁) / (1 - (R₀ : ℂ) * ((R₁ : ℂ) * E₁))) := by
    rw [surfacePhasor_def, surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
    dsimp only [R₀, R₁, T₀, E₁]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfn, hlim]
  have hw := hγ.mul (tendsto_const_nhds (x := E₁))
  have hne : 1 - (R₀ : ℂ) * ((R₁ : ℂ) * E₁) ≠ 0 := by
    refine one_sub_mul_ne_zero_of_lt_one (abs_reflection_lt_one he₁ he₀) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg E₁) (abs_reflection_lt_one he₁ he₂).le)
      (norm_exp_neg_two_mul_waveNumber_lt_one hα₁ hω hL₁)
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.add hw).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hw)) hne)

/-- Time-dependent complex surface temperature $T(x = 0, t)$ for a two-layer coating system in
terms of the effective reflection coefficient $\Gamma_1$. -/
theorem twoLayer_surfaceTemp_eq (A₀ e₀ e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω t : ℝ) :
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let σ₁ : ℂ := waveNumber α₁ ω
    let Γ₁ : ℂ := effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω
    surfaceField 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω t =
      ((T₀ * A₀ : ℝ) : ℂ) *
        ((1 + Γ₁ * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) /
          (1 - (R₀ : ℂ) * Γ₁ * Complex.exp (-2 * σ₁ * (L₁ : ℂ)))) *
        Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  intro T₀ R₀ σ₁ Γ₁
  rw [surfaceField_def, surfacePhasor_def, surfaceResponse_def, surfaceTransfer_def]
  change ((T₀ * A₀ : ℝ) : ℂ) *
      ((1 + Γ₁ * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) /
        (1 - (R₀ : ℂ) * (Γ₁ * Complex.exp (-2 * σ₁ * (L₁ : ℂ))))) *
      Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) = _
  ring

/-- Euclidean square-root representation
$A_{\tilde{T}} = \sqrt{\mathrm{Re}[\tilde{T}(x = 0)]^2 + \mathrm{Im}[\tilde{T}(x = 0)]^2}$ of the
two-layer surface temperature oscillation amplitude. -/
theorem twoLayer_amplitude_eq_sqrt (A₀ e₀ e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω : ℝ) :
    surfaceAmplitude 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      Real.sqrt
        ((surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω).re ^ 2 +
          (surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω).im ^ 2) :=
  surfaceAmplitude_eq_sqrt 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω

/-- Arctangent representation
$\varphi_{\tilde{T}} = \arctan(\mathrm{Im}[\tilde{T}(x = 0)] / \mathrm{Re}[\tilde{T}(x = 0)])$ of
the two-layer surface temperature phase angle. -/
theorem twoLayer_phase_eq_arctan {A₀ e₀ e₁ e₂ e₃ : ℝ} (α₁ α₂ L₁ L₂ ω : ℝ)
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    surfacePhase 1 e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      Real.arctan
        ((surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω).im /
          (surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω).re) :=
  surfacePhase_eq_arctan_phasor 1 ![α₁, α₂] ![L₁, L₂] ω hA₀ he₀ (fin3_pos he₁ he₂ he₃)

/-- Polar coordinate factorization $\tilde{T}(x = 0) = A_{\tilde{T}} \exp(i\varphi_{\tilde{T}})$
for the two-layer complex surface temperature phasor. -/
theorem twoLayer_polar_eq {A₀ e₀ e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω : ℝ}
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hω : 0 < ω) :
    surfacePhasor 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
      ((surfaceAmplitude 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω : ℝ) : ℂ) *
        Complex.exp
          ((surfacePhase 1 e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω : ℝ) * Complex.I) :=
  (multiLayer_polar_eq 1 0 hA₀ he₀ (fin3_pos he₁ he₂ he₃)
    (fin2_pos hα₁ hα₂) (fin2_pos hL₁ hL₂) hω).1

/-- Specialization of the general multi-layer thermal-wave formulas to $m = 0$ (a one-layer coating
system on a thermally thick substrate). -/
theorem multiLayer_spec_one (A₀ e₀ e₁ e₂ α₁ L₁ ω t : ℝ) :
    let T₀ : ℝ := transmissionCoeff e₁ e₀
    let R₀ : ℝ := reflectionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let σ₁ : ℂ := waveNumber α₁ ω
    effectiveGamma 0 ![e₁, e₂] ![α₁] ![L₁] ω = (R₁ : ℂ) ∧
      surfaceField 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω t =
        ((T₀ * A₀ : ℝ) : ℂ) *
          ((1 + (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) /
            (1 - (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)))) *
          Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  intro T₀ R₀ R₁ σ₁
  refine ⟨effectiveGamma_zero ![e₁, e₂] ![α₁] ![L₁] ω, ?_⟩
  have h := multiLayer_surfaceTemp_eq 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω t
  dsimp only [T₀, R₀, R₁, σ₁] at h ⊢
  rw [effectiveGamma_zero] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, mul_comm A₀]

/-- Specialization of the general multi-layer thermal-wave formulas to $m = 1$ (a two-layer coating
system on a thermally thick substrate). -/
theorem multiLayer_spec_two (A₀ e₀ e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω t : ℝ) :
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let R₂ : ℝ := reflectionCoeff e₂ e₃
    let σ₂ : ℂ := waveNumber α₂ ω
    effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω =
        ((R₁ : ℂ) + (R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) /
          (1 + (R₁ : ℂ) * (R₂ : ℂ) * Complex.exp (-2 * σ₂ * (L₂ : ℂ))) ∧
      surfaceField 1 A₀ e₀ ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω t =
        ((transmissionCoeff e₁ e₀ * A₀ : ℝ) : ℂ) *
          ((1 + effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω *
              Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ))) /
            (1 - (reflectionCoeff e₁ e₀ : ℂ) *
              effectiveGamma 1 ![e₁, e₂, e₃] ![α₁, α₂] ![L₁, L₂] ω *
              Complex.exp (-2 * waveNumber α₁ ω * (L₁ : ℂ)))) *
          Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) :=
  ⟨twoLayer_effectiveGamma_eq e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω,
    twoLayer_surfaceTemp_eq A₀ e₀ e₁ e₂ e₃ α₁ α₂ L₁ L₂ ω t⟩

end TwoLayerCoating

end Papers.arxiv_2301_10050
