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

public import Papers.arxiv_2301_10050.ForwardInverse
public import Papers.arxiv_2301_10050.OneTwoLayer

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Statement Discrepancies and Repaired Theorems (`arXiv:2301.10050v1`)

Formal counterexamples on genuine thermophysical carriers and sharp repaired theorems, proved under
standard Lean axioms, for the four compiled mathematical statement discrepancies in Dimitri
Rothermel and Thomas Schuster, *"Development of a photothermal measurement model to determine layer
thickness of multi-layered coating systems with unknown thermal properties"* (`arXiv:2301.10050v1`):

1. **One-layer phasor real and imaginary parts**:
   `erratum_oneLayer_re_im_counterexample` exhibits a positive physical configuration with
   $e_1 \neq e_2$ and unit normalization $T_0 A_0 = 1$ on which both literal printed component
   expressions differ from the real and imaginary parts of `surfacePhasor`;
   `erratum_oneLayer_re_im_repaired` proves strict denominator positivity and the repaired
   Cartesian component formulas.
2. **One-layer oscillation amplitude**:
   `erratum_oneLayer_amplitude_counterexample` exhibits a positive physical configuration with
   $e_1 \neq e_2$ and $T_0 A_0 \neq 1$ on which the unscaled amplitude expression differs from
   `surfaceAmplitude`; `erratum_oneLayer_amplitude_repaired` proves the repaired closed-form
   amplitude formula restoring $T_0 A_0$.
3. **All-at-once objective scaling symmetry**:
   `erratum_allAtOnce_scaling_counterexample` exhibits a positive coating-on-substrate stack with
   $e_1 \neq e_2$, exact noiseless phase data $\varphi_{\mathrm{meas}} = F_{m+1}(p, L)$, and
   $\tilde{c} > 0$ ($\tilde{c} \neq 1$) for which rescaling $(p, L) \mapsto (\tilde{c}^2 p,
   \tilde{c} L)$ at fixed ambient air effusivity $e_0 > 0$ breaks zero-residual optimality and
   alters $\|F_{m+1}(p, L) - \varphi_{\mathrm{meas}}\|_2$; `erratum_allAtOnce_scaling_repaired`
   proves exact invariance under iso-effusive scaling $(\alpha, e, L) \mapsto (\tilde{c}^2 \alpha,
   e, \tilde{c} L)$ for all $e_0$, under joint air-and-stack scaling $(e_0, p, L) \mapsto
   (\tilde{c}^2 e_0, \tilde{c}^2 p, \tilde{c} L)$, and in the adiabatic $e_0 = 0$ limit.
4. **Multiple-reflection geometric series indexing**:
   `erratum_geometricSeries_index_counterexample` proves that placing the zeroth-order constant $1$
   inside $\sum_{n=1}^{\infty}$ produces a non-summable series whose partial sums diverge in norm
   to $+\infty$ for every positive physical configuration; `erratum_geometricSeries_index_repaired`
   proves the shifted geometric series identity $1 + \sum_{n=1}^{\infty} z^n = \sum_{n=0}^{\infty}
   z^n = (1 - z)^{-1}$ and exact summation of `oneLayerFirstWave` and `oneLayerSecondWave` to
   `surfacePhasor`.

## Main declarations

* `Papers.arxiv_2301_10050.erratum_oneLayer_re_im_counterexample`,
  `Papers.arxiv_2301_10050.erratum_oneLayer_re_im_repaired`.
* `Papers.arxiv_2301_10050.erratum_oneLayer_amplitude_counterexample`,
  `Papers.arxiv_2301_10050.erratum_oneLayer_amplitude_repaired`.
* `Papers.arxiv_2301_10050.erratum_allAtOnce_scaling_counterexample`,
  `Papers.arxiv_2301_10050.erratum_allAtOnce_scaling_repaired`.
* `Papers.arxiv_2301_10050.erratum_geometricSeries_index_counterexample`,
  `Papers.arxiv_2301_10050.erratum_geometricSeries_index_repaired`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 3.3.1, unnumbered displays following Eq. (3.12) (lines 536–546):
    `erratum_oneLayer_re_im_counterexample`, `erratum_oneLayer_re_im_repaired`.
  - Section 3.3.1, Eq. (3.13) (lines 550–552):
    `erratum_oneLayer_amplitude_counterexample`, `erratum_oneLayer_amplitude_repaired`.
  - Section 4.2, unnumbered display following Eq. (4.4) (line 807):
    `erratum_allAtOnce_scaling_counterexample`, `erratum_allAtOnce_scaling_repaired`.
  - Section 3.3.1, Eq. (3.9) and second wave-train display (lines 468, 505, and 509):
    `erratum_geometricSeries_index_counterexample`, `erratum_geometricSeries_index_repaired`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

section OneLayerPhasorAndAmplitude

private lemma oneLayer_re_counterexample_ineq {E : ℝ} (hE_pos : 0 < E) (hE_lt : E < 1) :
    (1 - E / 4 + E ^ 2 / 18) / (1 - E / 6 + E ^ 2 / 36) ≠
      (1 - 2 * E / 9 - E ^ 2 / 36) / (1 - E / 36 + 109 * E ^ 2 / 5184) := by
  have hdenom_pos : 0 < 1 - E / 6 + E ^ 2 / 36 := by nlinarith
  have hlit_pos : 0 < 1 - E / 36 + 109 * E ^ 2 / 5184 := by nlinarith
  intro heq
  rw [div_eq_div_iff hdenom_pos.ne' hlit_pos.ne'] at heq
  have hdiff :
      (1 - E / 4 + E ^ 2 / 18) * (1 - E / 36 + 109 * E ^ 2 / 5184) -
        (1 - 2 * E / 9 - E ^ 2 / 36) * (1 - E / 6 + E ^ 2 / 36) =
        E * ((1 / 9 - 109 / 20736 * E ^ 2) + 241 / 5184 * E + 181 / 93312 * E ^ 3) := by ring
  have h1 : 0 < 1 / 9 - 109 / 20736 * E ^ 2 := by nlinarith
  have h2 : 0 ≤ 241 / 5184 * E := by positivity
  have h3 : 0 ≤ 181 / 93312 * E ^ 3 := by positivity
  have hpos :
      0 < E * ((1 / 9 - 109 / 20736 * E ^ 2) + 241 / 5184 * E + 181 / 93312 * E ^ 3) :=
    mul_pos hE_pos (by linarith)
  linarith

private lemma oneLayer_im_counterexample_ineq {E s3 : ℝ}
    (hE_pos : 0 < E) (hE_lt : E < 1) (hs3 : 0 < s3) :
    (s3 * E / 12) / (1 - E / 6 + E ^ 2 / 36) ≠
      (s3 * E / 12) / (1 - E / 36 + 109 * E ^ 2 / 5184) := by
  have hdenom_pos : 0 < 1 - E / 6 + E ^ 2 / 36 := by nlinarith
  have hlit_pos : 0 < 1 - E / 36 + 109 * E ^ 2 / 5184 := by nlinarith
  intro heq
  rw [div_eq_div_iff hdenom_pos.ne' hlit_pos.ne'] at heq
  have hdiff :
      (s3 * E / 12) * (1 - E / 36 + 109 * E ^ 2 / 5184) -
        (s3 * E / 12) * (1 - E / 6 + E ^ 2 / 36) =
        (s3 * E ^ 2 / 12) * (5 / 36 - 35 / 5184 * E) := by ring
  have hpos : 0 < (s3 * E ^ 2 / 12) * (5 / 36 - 35 / 5184 * E) :=
    mul_pos (by positivity) (by linarith)
  linarith

/-- Repaired real and imaginary part formulas for the one-layer complex surface temperature phasor
$\tilde{T}(x = 0)$ on a thermally thick substrate, establishing strict positivity of the common
denominator and restoring the prefactor $T_0 A_0$ together with the interfacial reflection factors
$R_0 R_1$, $-R_0 R_1^2$, and $1 - R_0$. -/
theorem erratum_oneLayer_re_im_repaired {k₁ c₁ k₂ c₂ e₀ L₁ ω : ℝ} (A₀ : ℝ)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) (hk₂ : 0 < k₂) (hc₂ : 0 < c₂)
    (he₀ : 0 < e₀) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let α₁ : ℝ := diffusivity k₁ c₁; let μ₁ : ℝ := diffusionLength α₁ ω
    let e₁ : ℝ := effusivity k₁ c₁; let e₂ : ℝ := effusivity k₂ c₂
    let R₀ : ℝ := reflectionCoeff e₁ e₀; let T₀ : ℝ := transmissionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let denom : ℝ :=
      (1 - R₀ * R₁ * Real.exp (-2 * L₁ / μ₁) * Real.cos (-2 * L₁ / μ₁)) ^ 2 +
        (R₀ * R₁ * Real.exp (-2 * L₁ / μ₁) * Real.sin (-2 * L₁ / μ₁)) ^ 2
    0 < denom ∧
      (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re =
        T₀ * A₀ * (1 - R₀ * R₁ ^ 2 * Real.exp (-4 * L₁ / μ₁) +
          R₁ * (1 - R₀) * Real.exp (-2 * L₁ / μ₁) * Real.cos (-2 * L₁ / μ₁)) / denom ∧
      (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im =
        T₀ * A₀ * ((1 + R₀) * (R₁ * Real.exp (-2 * L₁ / μ₁) * Real.sin (-2 * L₁ / μ₁))) /
          denom := by
  intro α₁ μ₁ e₁ e₂ R₀ T₀ R₁ denom
  have hdenom : 0 < denom :=
    oneLayer_denom_pos he₀ (effusivity_pos hk₁ hc₁) (effusivity_pos hk₂ hc₂)
      (diffusivity_pos hk₁ hc₁) hL₁ hω
  have hre := oneLayer_re_phasor_eq A₀ (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
    (α₁ := α₁) (L₁ := L₁) (ω := ω)
  have him := oneLayer_im_phasor_eq A₀ (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
    (α₁ := α₁) (L₁ := L₁) (ω := ω)
  dsimp only at hre him
  have h2x : (2 * (-2 * L₁ / μ₁) : ℝ) = -4 * L₁ / μ₁ := by ring
  refine ⟨hdenom, ?_, him⟩
  rw [hre]
  dsimp only [α₁, μ₁, e₁, e₂, R₀, T₀, R₁, denom] at h2x ⊢
  rw [h2x]; ring

/-- Concrete positive physical configuration (normalized with $T_0 A_0 = 1$ and nonzero thermal
effusivity contrast $e_1 \neq e_2$) on which both literal displayed real-part and imaginary-part
expressions for the one-layer complex surface temperature phasor $\tilde{T}(x = 0)$ differ from the
actual real and imaginary parts of `surfacePhasor`. -/
theorem erratum_oneLayer_re_im_counterexample :
    ∃ (k₁ c₁ k₂ c₂ e₀ L₁ ω A₀ : ℝ),
      0 < k₁ ∧ 0 < c₁ ∧ 0 < k₂ ∧ 0 < c₂ ∧ 0 < e₀ ∧ 0 < L₁ ∧ 0 < ω ∧ 0 < A₀ ∧
      let α₁ : ℝ := diffusivity k₁ c₁; let μ₁ : ℝ := diffusionLength α₁ ω
      let e₁ : ℝ := effusivity k₁ c₁; let e₂ : ℝ := effusivity k₂ c₂
      let R₀ : ℝ := reflectionCoeff e₁ e₀; let R₁ : ℝ := reflectionCoeff e₁ e₂
      let litDenom : ℝ :=
        (1 - R₀ ^ 2 * R₁ ^ 2 * Real.exp (-2 * L₁ / μ₁) * Real.cos (-2 * L₁ / μ₁)) ^ 2 +
          (R₀ * R₁ * Real.exp (-2 * L₁ / μ₁) * Real.sin (-2 * L₁ / μ₁)) ^ 2
      e₁ ≠ e₂ ∧
      transmissionCoeff e₁ e₀ * A₀ = 1 ∧
      (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).re ≠
        (1 - R₀ ^ 2 * R₁ ^ 2 * Real.exp (-4 * L₁ / μ₁) +
          R₁ * Real.exp (-2 * L₁ / μ₁) * Real.cos (-2 * L₁ / μ₁) * (1 - R₁)) / litDenom ∧
      (surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω).im ≠
        ((1 + R₀) * (R₁ * Real.exp (-2 * L₁ / μ₁) * Real.sin (-2 * L₁ / μ₁))) / litDenom := by
  refine ⟨1, 1, 4, 1, 3, Real.pi / 6, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by positivity, by norm_num, by norm_num, ?_⟩
  have hrep := erratum_oneLayer_re_im_repaired (2 : ℝ) (k₁ := 1) (c₁ := 1) (k₂ := 4) (c₂ := 1)
    (e₀ := 3) (L₁ := Real.pi / 6) (ω := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by norm_num)
  dsimp only at hrep ⊢
  have hα₁ : diffusivity 1 1 = 1 := by rw [diffusivity_def]; norm_num
  have he₁ : effusivity 1 1 = 1 := by rw [effusivity_def]; norm_num
  have he₂ : effusivity 4 1 = 2 := by
    rw [effusivity_def, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hμ₁ : diffusionLength 1 2 = 1 := by rw [diffusionLength_def]; norm_num
  have hR₀ : reflectionCoeff 1 3 = -1 / 2 := by rw [reflectionCoeff_eq_div one_ne_zero]; norm_num
  have hT₀ : transmissionCoeff 1 3 = 1 / 2 := by
    rw [transmissionCoeff_eq_div one_pos (by norm_num)]; norm_num
  have hR₁ : reflectionCoeff 1 2 = -1 / 3 := by rw [reflectionCoeff_eq_div one_ne_zero]; norm_num
  rw [hα₁, he₁, he₂, hμ₁, hR₀, hT₀, hR₁] at hrep ⊢
  have harg2 : -2 * (Real.pi / 6) / 1 = -(Real.pi / 3) := by ring
  have harg4 : -4 * (Real.pi / 6) / 1 = -(Real.pi / 3) + -(Real.pi / 3) := by ring
  have hcos : Real.cos (-2 * (Real.pi / 6) / 1) = 1 / 2 := by
    rw [harg2, Real.cos_neg, Real.cos_pi_div_three]
  have hsin : Real.sin (-2 * (Real.pi / 6) / 1) = -(Real.sqrt 3 / 2) := by
    rw [harg2, Real.sin_neg, Real.sin_pi_div_three]
  have hsin_sq : Real.sin (-2 * (Real.pi / 6) / 1) ^ 2 = 3 / 4 := by
    rw [hsin, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hexp2 : Real.exp (-4 * (Real.pi / 6) / 1) = Real.exp (-(Real.pi / 3)) ^ 2 := by
    rw [harg4, Real.exp_add, sq]
  have hexp1 : Real.exp (-2 * (Real.pi / 6) / 1) = Real.exp (-(Real.pi / 3)) := by rw [harg2]
  have hE_pos : 0 < Real.exp (-(Real.pi / 3)) := Real.exp_pos _
  have hE_lt : Real.exp (-(Real.pi / 3)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlit_den :
      (1 - (-1 / 2 : ℝ) ^ 2 * (-1 / 3) ^ 2 * Real.exp (-2 * (Real.pi / 6) / 1) *
          Real.cos (-2 * (Real.pi / 6) / 1)) ^ 2 +
        ((-1 / 2 : ℝ) * (-1 / 3) * Real.exp (-2 * (Real.pi / 6) / 1) *
          Real.sin (-2 * (Real.pi / 6) / 1)) ^ 2 =
        1 - Real.exp (-(Real.pi / 3)) / 36 + 109 * Real.exp (-(Real.pi / 3)) ^ 2 / 5184 := by
    rw [hexp1, hcos]; linear_combination (Real.exp (-(Real.pi / 3)) ^ 2 / 36) * hsin_sq
  have hex_den :
      (1 - (-1 / 2 : ℝ) * (-1 / 3) * Real.exp (-2 * (Real.pi / 6) / 1) *
          Real.cos (-2 * (Real.pi / 6) / 1)) ^ 2 +
        ((-1 / 2 : ℝ) * (-1 / 3) * Real.exp (-2 * (Real.pi / 6) / 1) *
          Real.sin (-2 * (Real.pi / 6) / 1)) ^ 2 =
        1 - Real.exp (-(Real.pi / 3)) / 6 + Real.exp (-(Real.pi / 3)) ^ 2 / 36 := by
    rw [hexp1, hcos]; linear_combination (Real.exp (-(Real.pi / 3)) ^ 2 / 36) * hsin_sq
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hrep.2.1, hex_den, hlit_den, hexp1, hexp2, hcos]
    convert oneLayer_re_counterexample_ineq hE_pos hE_lt using 2 <;> ring
  · rw [hrep.2.2, hex_den, hlit_den, hexp1, hsin]
    convert oneLayer_im_counterexample_ineq hE_pos hE_lt hs3 using 2 <;> ring

/-- Repaired closed-form amplitude formula for the one-layer surface temperature oscillation
$A_{\tilde{T}} = |\tilde{T}(x = 0)|$ on a thermally thick substrate, restoring the positive
prefactor $T_0 A_0$. -/
theorem erratum_oneLayer_amplitude_repaired {k₁ c₁ k₂ c₂ e₀ L₁ ω A₀ : ℝ}
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) (hk₂ : 0 < k₂) (hc₂ : 0 < c₂)
    (he₀ : 0 < e₀) (hL₁ : 0 < L₁) (hω : 0 < ω) (hA₀ : 0 < A₀) :
    let α₁ : ℝ := diffusivity k₁ c₁; let e₁ : ℝ := effusivity k₁ c₁; let e₂ : ℝ := effusivity k₂ c₂
    let R₀ : ℝ := reflectionCoeff e₁ e₀; let T₀ : ℝ := transmissionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂; let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
    surfaceAmplitude 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω =
      T₀ * A₀ * Real.sqrt
        ((1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x)) ^ 2 +
          (R₁ * (1 + R₀) * Real.exp x * Real.sin x) ^ 2) /
        ((1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
          (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2) :=
  oneLayer_amplitude_eq hA₀ he₀ (effusivity_pos hk₁ hc₁) (effusivity_pos hk₂ hc₂)
    (diffusivity_pos hk₁ hc₁) hL₁ hω

/-- Concrete positive physical configuration with nonzero thermal effusivity contrast $e_1 \neq e_2$
and $T_0 A_0 \neq 1$ on which the unscaled fractional expression for the one-layer oscillation
amplitude $A_{\tilde{T}}$ differs from `surfaceAmplitude`. -/
theorem erratum_oneLayer_amplitude_counterexample :
    ∃ (k₁ c₁ k₂ c₂ e₀ L₁ ω A₀ : ℝ),
      0 < k₁ ∧ 0 < c₁ ∧ 0 < k₂ ∧ 0 < c₂ ∧ 0 < e₀ ∧ 0 < L₁ ∧ 0 < ω ∧ 0 < A₀ ∧
      let α₁ : ℝ := diffusivity k₁ c₁; let e₁ : ℝ := effusivity k₁ c₁
      let e₂ : ℝ := effusivity k₂ c₂; let R₀ : ℝ := reflectionCoeff e₁ e₀
      let R₁ : ℝ := reflectionCoeff e₁ e₂; let x : ℝ := -2 * L₁ / diffusionLength α₁ ω
      e₁ ≠ e₂ ∧
      transmissionCoeff e₁ e₀ * A₀ ≠ 1 ∧
      surfaceAmplitude 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω ≠
        Real.sqrt
          ((1 + R₁ * (1 - R₀) * Real.exp x * Real.cos x - R₁ ^ 2 * R₀ * Real.exp (2 * x)) ^ 2 +
            (R₁ * (1 + R₀) * Real.exp x * Real.sin x) ^ 2) /
          ((1 - R₀ * R₁ * Real.exp x * Real.cos x) ^ 2 +
            (R₀ * R₁ * Real.exp x * Real.sin x) ^ 2) := by
  refine ⟨1, 1, 4, 1, 3, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hrep := erratum_oneLayer_amplitude_repaired (k₁ := 1) (c₁ := 1) (k₂ := 4) (c₂ := 1)
    (e₀ := 3) (L₁ := 1) (ω := 2) (A₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hrep ⊢
  have he₁ : effusivity 1 1 = 1 := by rw [effusivity_def]; norm_num
  have he₂ : effusivity 4 1 = 2 := by
    rw [effusivity_def, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hT₀ : transmissionCoeff 1 3 = 1 / 2 := by
    rw [transmissionCoeff_eq_div one_pos (by norm_num)]; norm_num
  have hpos : 0 < surfaceAmplitude 0 1 3 ![effusivity 1 1, effusivity 4 1]
      ![diffusivity 1 1] ![1] 2 := by
    refine multiLayer_amplitude_pos 0 one_pos (by norm_num) ?_ ?_ ?_ (by norm_num)
    · intro i; fin_cases i
      · exact effusivity_pos one_pos one_pos
      · exact effusivity_pos (by norm_num) one_pos
    · intro i; fin_cases i; exact diffusivity_pos one_pos one_pos
    · intro i; fin_cases i; exact one_pos
  rw [he₁, he₂] at hpos
  rw [he₁, he₂, hT₀] at hrep ⊢
  refine ⟨by norm_num, by norm_num, fun heq ↦ ?_⟩
  rw [heq, mul_one, mul_div_assoc] at hrep
  rw [heq] at hpos
  linarith

end OneLayerPhasorAndAmplitude

section AllAtOnceScaling

/-- Concrete positive coating-on-substrate configuration with $e_1 \neq e_2$, exact noiseless
phase-angle data $\varphi_{\mathrm{meas}} = F_{m+1}(p, L)$, and scaling factor $\tilde{c} > 0$
($\tilde{c} \neq 1$) showing that rescaling the entire packed thermal parameter vector
$p = (\alpha, e)$ to $\tilde{c}^2 p$ and thicknesses $L$ to $\tilde{c} L$ while keeping ambient air
effusivity $e_0 > 0$ fixed strictly increases `allAtOnceMisfit` above zero and alters the Euclidean
phase-residual norm $\|F_{m+1}(p, L) - \varphi_{\mathrm{meas}}\|_2$. -/
theorem erratum_allAtOnce_scaling_counterexample :
    ∃ (m q : ℕ) (e₀ : ℝ) (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ)
      (L : Fin (m + 1) → ℝ) (ω : Fin q → ℝ) (c : ℝ),
      0 < q ∧ 0 < e₀ ∧ α ∈ posOrthant (m + 1) ∧ e ∈ posOrthant (m + 2) ∧
      e 0 ≠ e 1 ∧ L ∈ posOrthant (m + 1) ∧ (∀ r, 0 < ω r) ∧ 0 < c ∧ c ≠ 1 ∧
      let p : Fin (2 * m + 3) → ℝ := packThermalParams α e
      let φ_meas : EuclideanSpace ℝ (Fin q) := forwardOp m q e₀ p ω L
      ‖forwardOp m q e₀ (c ^ 2 • p) ω (c • L) - φ_meas‖ ≠
        ‖forwardOp m q e₀ p ω L - φ_meas‖ ∧
      allAtOnceMisfit m q e₀ ω φ_meas p L = 0 ∧
      0 < allAtOnceMisfit m q e₀ ω φ_meas (c ^ 2 • p) (c • L) := by
  have hwit := oneLayer_inverseMinimizer_witness
  have hp_orth := (mem_posOrthant_packThermalParams_iff (m := 0)).mp hwit.1
  refine ⟨0, 1, 1, ![1], ![1, 2], ![1], ![Real.pi ^ 2 / 8], Real.sqrt 2,
    one_pos, one_pos, hp_orth.1, hp_orth.2, by norm_num, hwit.2.1, hwit.2.2.1,
    by positivity, ?_, ?_⟩
  · intro hc1
    have hsq : Real.sqrt 2 ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hc1
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · set α : Fin 1 → ℝ := ![1]; set e : Fin 2 → ℝ := ![1, 2]; set L : Fin 1 → ℝ := ![1]
    set ω0 : ℝ := Real.pi ^ 2 / 8; set ω : Fin 1 → ℝ := ![ω0]; set c : ℝ := Real.sqrt 2
    set p : Fin 3 → ℝ := packThermalParams α e
    set φ_meas : EuclideanSpace ℝ (Fin 1) := forwardOp 0 1 1 p ω L
    have hc : 0 < c := by positivity
    have hc2 : c ^ 2 = 2 := by dsimp only [c]; rw [Real.sq_sqrt (by norm_num)]
    have hc2_smul : c ^ 2 • e = ![2, 4] := by
      ext i; fin_cases i
      · simp [e, hc2]
      · simp [e, hc2]; norm_num
    have hφ0 : φ_meas 0 = Real.arctan (Real.exp (-(Real.pi / 2)) / 3) := hwit.2.2.2.1
    have hscaled_fwd :
        forwardOp 0 1 1 (c ^ 2 • p) ω (c • L) =
          forwardOp 0 1 1 (packThermalParams α ![2, 4]) ω L := by
      dsimp only [p]; rw [smul_packThermalParams, hc2_smul]
      exact forwardOp_diffusivity_thickness_scaling 0 1 1 α ![2, 4] ω L hc
    set E : ℝ := Real.exp (-(Real.pi / 2))
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_lt : E < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hexp : Complex.exp (-2 * waveNumber 1 ω0 * ((1 : ℝ) : ℂ)) = -(E : ℂ) * Complex.I := by
      have hsqrt : Real.sqrt (ω0 / (2 * 1)) = Real.pi / 4 := by
        rw [show ω0 / (2 * 1) = (Real.pi / 4) ^ 2 by dsimp only [ω0]; ring,
          Real.sqrt_sq (by positivity)]
      have harg : -2 * waveNumber 1 ω0 * ((1 : ℝ) : ℂ) =
          (-(Real.pi / 2) : ℝ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        rw [waveNumber_def, hsqrt]; push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      dsimp only [E]; push_cast; ring
    have hscaled0 :
        forwardOp 0 1 1 (c ^ 2 • p) ω (c • L) 0 =
          Real.arctan ((4 * E / 9) / (1 - E ^ 2 / 27)) := by
      rw [hscaled_fwd, forwardOp_apply, thermalEffusivities_packThermalParams,
        thermalDiffusivities_packThermalParams, surfacePhase_def, surfaceResponse_def,
        effectiveGamma_zero, surfaceTransfer_def]
      simp only [α, L, ω, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr0 : reflectionCoeff 2 1 = 1 / 3 := by
        rw [reflectionCoeff_eq_div (by norm_num)]; norm_num
      have hr1 : reflectionCoeff 2 4 = -1 / 3 := by
        rw [reflectionCoeff_eq_div (by norm_num)]; norm_num
      rw [hr0, hr1, hexp]
      set u : ℂ := 1 + ((E / 3 : ℝ) : ℂ) * Complex.I
      set v : ℂ := 1 - ((E / 9 : ℝ) : ℂ) * Complex.I
      have hu : 1 + ((-1 / 3 : ℝ) : ℂ) * (-(E : ℂ) * Complex.I) = u := by
        dsimp only [u]; push_cast; ring
      have hv : 1 - ((1 / 3 : ℝ) : ℂ) * (((-1 / 3 : ℝ) : ℂ) * (-(E : ℂ) * Complex.I)) = v := by
        dsimp only [v]; push_cast; ring
      rw [hu, hv, Complex.div_im, Complex.div_re, ← sub_div, ← add_div]
      have hnsq_pos : 0 < Complex.normSq v := by
        dsimp only [v]; rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
          add_zero, zero_sub]
        nlinarith
      rw [div_div_div_cancel_right₀ hnsq_pos.ne']
      congr 1
      have hure : u.re = 1 := by simp [u]
      have huim : u.im = E / 3 := by simp [u]
      have hvre : v.re = 1 := by simp [v]
      have hvim : v.im = -(E / 9) := by simp [v]
      rw [hure, huim, hvre, hvim]; ring
    have hlt_coord : φ_meas 0 < forwardOp 0 1 1 (c ^ 2 • p) ω (c • L) 0 := by
      rw [hφ0, hscaled0]
      refine Real.arctan_strictMono ?_
      rw [lt_div_iff₀ (by nlinarith : 0 < 1 - E ^ 2 / 27)]
      have hdiff : 4 * E / 9 - E / 3 * (1 - E ^ 2 / 27) = E / 9 + E ^ 3 / 81 := by ring
      linarith [show 0 < E / 9 + E ^ 3 / 81 by positivity]
    have hsub_ne : forwardOp 0 1 1 (c ^ 2 • p) ω (c • L) - φ_meas ≠ 0 := fun hzero ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
      simp only [PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero] at h0
      exact hlt_coord.ne' h0
    have hnorm_pos : 0 < ‖forwardOp 0 1 1 (c ^ 2 • p) ω (c • L) - φ_meas‖ :=
      norm_pos_iff.mpr hsub_ne
    have hnorm_zero : ‖forwardOp 0 1 1 p ω L - φ_meas‖ = 0 := by
      dsimp only [φ_meas]; rw [sub_self, norm_zero]
    exact ⟨by rw [hnorm_zero]; exact hnorm_pos.ne',
      by rw [allAtOnceMisfit_def, hnorm_zero, zero_pow two_ne_zero],
      by rw [allAtOnceMisfit_def]; exact sq_pos_of_pos hnorm_pos⟩

/-- Repaired scaling symmetries of the multi-frequency Euclidean phase-residual norm and
`allAtOnceMisfit`: exact invariance holds for every ambient effusivity $e_0$ under iso-effusive
diffusivity-thickness scaling $(\alpha, e, L) \mapsto (\tilde{c}^2 \alpha, e, \tilde{c} L)$, under
joint ambient-and-stack scaling $(e_0, p, L) \mapsto (\tilde{c}^2 e_0, \tilde{c}^2 p, \tilde{c} L)$,
and in the adiabatic limit $e_0 = 0$ under $(p, L) \mapsto (\tilde{c}^2 p, \tilde{c} L)$. -/
theorem erratum_allAtOnce_scaling_repaired (m q : ℕ) (e₀ : ℝ)
    (α : Fin (m + 1) → ℝ) (e : Fin (m + 2) → ℝ) (ω : Fin q → ℝ)
    (L : Fin (m + 1) → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) {c : ℝ} (hc : 0 < c) :
    let p : Fin (2 * m + 3) → ℝ := packThermalParams α e
    ‖forwardOp m q e₀ (packThermalParams (c ^ 2 • α) e) ω (c • L) - φ_meas‖ =
        ‖forwardOp m q e₀ p ω L - φ_meas‖ ∧
      allAtOnceMisfit m q e₀ ω φ_meas (packThermalParams (c ^ 2 • α) e) (c • L) =
        allAtOnceMisfit m q e₀ ω φ_meas p L ∧
      ‖forwardOp m q (c ^ 2 * e₀) (c ^ 2 • p) ω (c • L) - φ_meas‖ =
        ‖forwardOp m q e₀ p ω L - φ_meas‖ ∧
      allAtOnceMisfit m q (c ^ 2 * e₀) ω φ_meas (c ^ 2 • p) (c • L) =
        allAtOnceMisfit m q e₀ ω φ_meas p L ∧
      ‖forwardOp m q 0 (c ^ 2 • p) ω (c • L) - φ_meas‖ =
        ‖forwardOp m q 0 p ω L - φ_meas‖ ∧
      allAtOnceMisfit m q 0 ω φ_meas (c ^ 2 • p) (c • L) =
        allAtOnceMisfit m q 0 ω φ_meas p L := by
  intro p
  have hiso := forwardOp_diffusivity_thickness_scaling m q e₀ α e ω L hc
  have hjoint := forwardOp_joint_scaling m q e₀ p ω L hc
  have hvac := forwardOp_vacuum_scaling m q p ω L hc
  refine ⟨by rw [hiso],
    allAtOnceMisfit_diffusivity_thickness_scaling m q e₀ ω φ_meas α e L hc,
    by rw [hjoint], ?_, by rw [hvac], ?_⟩
  · rw [allAtOnceMisfit_def, allAtOnceMisfit_def, hjoint]
  · rw [allAtOnceMisfit_def, allAtOnceMisfit_def, hvac]

end AllAtOnceScaling

section GeometricSeriesIndexing

private lemma roundTrip_pow_succ_eq (R₀ R₁ : ℝ) (σ₁ : ℂ) (L₁ : ℝ) (n : ℕ) :
    (R₀ : ℂ) ^ (n + 1) * (R₁ : ℂ) ^ (n + 1) *
        Complex.exp (-2 * ((n + 1 : ℕ) : ℂ) * σ₁ * (L₁ : ℂ)) =
      ((R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))) ^ (n + 1) := by
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring

/-- Divergence of the literal wave-train series with the zeroth-order constant $1$ placed inside
$\sum_{n=1}^{\infty}$: for every positive physical configuration (including when $e_1 \neq e_2$),
the round-trip factor satisfies $\|R_0 R_1 \exp(-2\sigma_1 L_1)\| < 1$, the general term converges
to $1 \neq 0$, the series is not summable, and its partial sums diverge in norm to $+\infty$. -/
theorem erratum_geometricSeries_index_counterexample {k₁ c₁ k₂ c₂ e₀ L₁ ω : ℝ}
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) (hk₂ : 0 < k₂) (hc₂ : 0 < c₂)
    (he₀ : 0 < e₀) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let σ₁ : ℂ := waveNumber (diffusivity k₁ c₁) ω
    let e₁ : ℝ := effusivity k₁ c₁; let e₂ : ℝ := effusivity k₂ c₂
    let R₀ : ℝ := reflectionCoeff e₁ e₀; let R₁ : ℝ := reflectionCoeff e₁ e₂
    let term : ℕ → ℂ := fun n ↦
      (1 : ℂ) + (R₀ : ℂ) ^ (n + 1) * (R₁ : ℂ) ^ (n + 1) *
        Complex.exp (-2 * ((n + 1 : ℕ) : ℂ) * σ₁ * (L₁ : ℂ))
    ‖(R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))‖ < 1 ∧
      Tendsto term atTop (𝓝 (1 : ℂ)) ∧
      ¬ Summable term ∧
      Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, term n‖) atTop atTop := by
  intro σ₁ e₁ e₂ R₀ R₁ term
  set z : ℂ := (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))
  have hz : ‖z‖ < 1 := norm_oneLayer_roundTrip_lt_one he₀ (effusivity_pos hk₁ hc₁)
    (effusivity_pos hk₂ hc₂) (diffusivity_pos hk₁ hc₁) hL₁ hω
  have hterm : ∀ n : ℕ, term n = (1 : ℂ) + z ^ (n + 1) := fun n ↦ by
    dsimp only [term, z]; exact congrArg ((1 : ℂ) + ·) (roundTrip_pow_succ_eq R₀ R₁ σ₁ L₁ n)
  have hz_tendsto : Tendsto (fun n : ℕ ↦ z ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz)
  have hterm_tendsto : Tendsto term atTop (𝓝 (1 : ℂ)) := by
    have hfn : term = fun n : ℕ ↦ (1 : ℂ) + z ^ (n + 1) := funext hterm
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℂ) + z ^ (n + 1)) atTop (𝓝 ((1 : ℂ) + 0)) :=
      tendsto_const_nhds.add hz_tendsto
    rw [add_zero] at hadd; rwa [hfn]
  refine ⟨hz, hterm_tendsto, fun hsum ↦
    one_ne_zero (tendsto_nhds_unique hterm_tendsto hsum.tendsto_atTop_zero), ?_⟩
  have hbound : ∀ N : ℕ, (N : ℝ) - (1 - ‖z‖)⁻¹ ≤ ‖∑ n ∈ Finset.range N, term n‖ := fun N ↦ by
    have hsum_eq : ∑ n ∈ Finset.range N, term n =
        (N : ℂ) + ∑ n ∈ Finset.range N, z ^ (n + 1) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    have htri : (N : ℝ) ≤ ‖∑ n ∈ Finset.range N, term n‖ +
        ‖∑ n ∈ Finset.range N, z ^ (n + 1)‖ := by
      have hN : (N : ℂ) = ∑ n ∈ Finset.range N, term n - ∑ n ∈ Finset.range N, z ^ (n + 1) := by
        rw [hsum_eq]; ring
      calc
        (N : ℝ) = ‖(N : ℂ)‖ := by rw [Complex.norm_natCast]
        _ = ‖∑ n ∈ Finset.range N, term n - ∑ n ∈ Finset.range N, z ^ (n + 1)‖ := by rw [hN]
        _ ≤ ‖∑ n ∈ Finset.range N, term n‖ + ‖∑ n ∈ Finset.range N, z ^ (n + 1)‖ :=
            norm_sub_le _ _
    have hsum_le : ∑ n ∈ Finset.range N, ‖z‖ ^ n ≤ (1 - ‖z‖)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hz), Finset.sum_mul]
      have hmul : ∑ n ∈ Finset.range N, ‖z‖ ^ n * (1 - ‖z‖) =
          ∑ n ∈ Finset.range N, (‖z‖ ^ n - ‖z‖ ^ (n + 1)) :=
        Finset.sum_congr rfl fun n hn ↦ by ring
      rw [hmul, Finset.sum_range_sub' (fun n ↦ ‖z‖ ^ n) N, pow_zero]
      linarith [pow_nonneg (norm_nonneg z) N]
    have hgeom : ‖∑ n ∈ Finset.range N, z ^ (n + 1)‖ ≤ (1 - ‖z‖)⁻¹ :=
      calc
        ‖∑ n ∈ Finset.range N, z ^ (n + 1)‖
            ≤ ∑ n ∈ Finset.range N, ‖z ^ (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖z‖ ^ (n + 1) := by simp only [norm_pow]
        _ ≤ ∑ n ∈ Finset.range N, ‖z‖ ^ n :=
            Finset.sum_le_sum fun n hn ↦
              pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_succ n)
        _ ≤ (1 - ‖z‖)⁻¹ := hsum_le
    linarith
  exact tendsto_atTop_mono hbound (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Repaired shifted geometric series identity $1 + \sum_{n=1}^{\infty} z^n = \sum_{n=0}^{\infty}
z^n = (1 - z)^{-1}$ for the one-layer round-trip factor $z = R_0 R_1 \exp(-2\sigma_1 L_1)$,
identifying the repaired multiple-reflection wave-train series with `oneLayerFirstWave` and
`oneLayerSecondWave` and proving their superposition equals `surfacePhasor`. -/
theorem erratum_geometricSeries_index_repaired {k₁ c₁ k₂ c₂ e₀ L₁ ω : ℝ} (A₀ : ℝ)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) (hk₂ : 0 < k₂) (hc₂ : 0 < c₂)
    (he₀ : 0 < e₀) (hL₁ : 0 < L₁) (hω : 0 < ω) :
    let α₁ : ℝ := diffusivity k₁ c₁; let σ₁ : ℂ := waveNumber α₁ ω
    let e₁ : ℝ := effusivity k₁ c₁; let e₂ : ℝ := effusivity k₂ c₂
    let R₀ : ℝ := reflectionCoeff e₁ e₀; let T₀ : ℝ := transmissionCoeff e₁ e₀
    let R₁ : ℝ := reflectionCoeff e₁ e₂
    let z : ℂ := (R₀ : ℂ) * (R₁ : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ))
    Summable (fun n : ℕ ↦ z ^ n) ∧
      ((1 : ℂ) + ∑' n : ℕ, (R₀ : ℂ) ^ (n + 1) * (R₁ : ℂ) ^ (n + 1) *
        Complex.exp (-2 * ((n + 1 : ℕ) : ℂ) * σ₁ * (L₁ : ℂ)) = ∑' n : ℕ, z ^ n) ∧
      (∑' n : ℕ, z ^ n = (1 - z)⁻¹) ∧
      (((T₀ * A₀ : ℝ) : ℂ) * ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) =
        ∑' k : ℕ, oneLayerFirstWave T₀ A₀ R₀ R₁ σ₁ L₁ k) ∧
      (((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) *
          ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) =
        ∑' k : ℕ, oneLayerSecondWave T₀ A₀ R₀ R₁ σ₁ L₁ k) ∧
      (((T₀ * A₀ : ℝ) : ℂ) * ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) +
        ((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) *
          ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) =
        surfacePhasor 0 A₀ e₀ ![e₁, e₂] ![α₁] ![L₁] ω) := by
  intro α₁ σ₁ e₁ e₂ R₀ T₀ R₁ z
  have he₁ : 0 < e₁ := effusivity_pos hk₁ hc₁
  have he₂ : 0 < e₂ := effusivity_pos hk₂ hc₂
  have hα₁ : 0 < α₁ := diffusivity_pos hk₁ hc₁
  have hz : ‖z‖ < 1 := norm_oneLayer_roundTrip_lt_one he₀ he₁ he₂ hα₁ hL₁ hω
  have hsum : Summable (fun n : ℕ ↦ z ^ n) := summable_geometric_of_norm_lt_one hz
  have hshift : (1 : ℂ) + ∑' n : ℕ, z ^ (n + 1) = ∑' n : ℕ, z ^ n := by
    rw [← pow_zero z]; exact hsum.tsum_eq_zero_add.symm
  have htsum_eq : ∑' n : ℕ, z ^ n = (1 - z)⁻¹ := tsum_geometric_of_norm_lt_one hz
  have hfirst : ((T₀ * A₀ : ℝ) : ℂ) * ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) =
      ∑' k : ℕ, oneLayerFirstWave T₀ A₀ R₀ R₁ σ₁ L₁ k := by
    rw [hshift, htsum_eq, oneLayer_firstSeries_eq T₀ A₀ R₀ R₁ σ₁ L₁ hz, div_eq_mul_inv]
  have hsecond : ((T₀ * A₀ * R₁ : ℝ) : ℂ) * Complex.exp (-2 * σ₁ * (L₁ : ℂ)) *
        ((1 : ℂ) + ∑' n : ℕ, z ^ (n + 1)) =
      ∑' k : ℕ, oneLayerSecondWave T₀ A₀ R₀ R₁ σ₁ L₁ k := by
    rw [hshift, htsum_eq, oneLayer_secondSeries_eq T₀ A₀ R₀ R₁ σ₁ L₁ hz, div_eq_mul_inv]
  refine ⟨hsum, ?_, htsum_eq, hfirst, hsecond, ?_⟩
  · rw [tsum_congr fun n ↦ roundTrip_pow_succ_eq R₀ R₁ σ₁ L₁ n, hshift]
  · rw [hfirst, hsecond]; exact oneLayer_superposition_eq A₀ he₀ he₁ he₂ hα₁ hL₁ hω

end GeometricSeriesIndexing

end Papers.arxiv_2301_10050
