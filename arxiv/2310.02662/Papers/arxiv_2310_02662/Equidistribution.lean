module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.TorusEquidistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2310_02662.NormalEvolution
public import TauCeti.Probability.Distributions.Arcsine.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Equidistribution of Precession, Phase-Time Limits, and Nutation Analysis

Formalization of Section 4 (`\label{sec::probability}`, Lemmas 4.1–4.3) of Shilun Li, *"Dynamics
and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density"* (`arXiv:2310.02662v1`),
under standard Lean axioms.

## Mathematical overview

1. **Trajectory scaling and uniform-coin linear phases**: `coinPhi_eq_one_mul`,
   `coinTheta_eq_one_mul`, `coinPsi_eq_one_mul`, and exact linear formulas for uniform coins.
2. **High-dispersion equidistribution (Lemma `\label{lem::limit lemma}`)**: `limit_lemma_fract`,
   `limit_lemma_modPos_twoPi`, and `limit_lemma_schwartz`, plus full uniform-coin joint
   equidistribution (`uniform_coin_psi_tendstoInDistribution`,
   `uniform_coin_joint_tendstoInDistribution`) outside a measure-zero resonant `θ₀` set
   (`uniform_coin_resonant_theta_null`).
3. **Non-uniform orbit periodicity, Eq. (25), and time-period equidistribution**: `coinPeriod`,
   exact algebraic invariant `csc_sq_coinTheta_eq` (Eqs. (25) and (36)), global
   `coinPeriod`-periodicity
   of `coinAngMomUnit c 1` and `coinTheta c 1`, half-period antiperiodicity in the fair region,
   quasi-periodicity of `coinPsi c 1`, general periodic time-averaging
   `tendsto_integral_periodic_mul_of_tendsto_charFun_zero`, and joint equidistribution
   `tendstoInDistribution_coinPsi_and_timeMod_of_irrational` of precession and normalized period
    time under non-resonance.

## Main declarations

- `coinAngles_eq_one_mul`, `coinPhi_eq_one_mul`, `coinTheta_eq_one_mul`, `coinPsi_eq_one_mul`,
  `coinAngles_of_isUniform`, `coinTheta_of_isUniform`, `coinPhi_of_isUniform`,
  `coinPsi_of_isUniform`.
- `uniformTwoPiMeasure`, `limit_lemma_fract`, `limit_lemma_modPos_twoPi`, `limit_lemma_schwartz`.
- `uniform_coin_psi_tendstoInDistribution`, `uniform_coin_joint_tendstoInDistribution`,
  `uniform_coin_resonant_theta_null`.
- `coinA0`, `cscK1`, `cscK2`, `csc_sq_coinTheta_eq`, `cscK_endpoints_eq_of_nutationC1_pos`,
  `coinPeriod`, `coinPeriod_pos`, `coinAngMomUnit_periodic`,
  `coinAngMomUnit_halfPeriod_of_nutationC1_neg`, `coinTheta_and_trigPhi_periodic`,
  `coinPsi_add_coinPeriod`, `coinPsi_coinPeriod_pos`.
- `tendsto_integral_periodic_mul_of_tendsto_charFun_zero`,
  `tendstoInDistribution_coinPsi_and_timeMod_of_irrational`.

## Source correspondence

- Section 4 (`\label{sec::probability}`):
  - Lemma `\label{lem::limit lemma}`: `limit_lemma_fract`, `limit_lemma_modPos_twoPi`,
    `limit_lemma_schwartz`.
  - Lemma `\label{lem::limit distribution phi psi}` (uniform case & repaired non-uniform phase-time
    limit): `uniform_coin_joint_tendstoInDistribution`, `uniform_coin_resonant_theta_null`,
    `tendstoInDistribution_coinPsi_and_timeMod_of_irrational`.
  - Eq. (25) (`\label{sin theta_t}`): `sin_sq_coinTheta_mul_eq_coinA0`, `csc_sq_coinTheta_eq`,
    `cscK_endpoints_eq_of_nutationC1_pos`.

## Formalization notes

See `Papers/arxiv-2310.02662/NutationQuadrature.lean` and `README.md#formalization-notes` for
the Section 4 non-uniform counterexamples to Lemmas `\label{lem::limit distribution phi psi}` and
`\label{lem::limit distribution theta}` and Eq. (27) / Eqs. (29)–(31).
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Real SchwartzMap Topology

/-! ### 1. Trajectory Scaling and Uniform-Coin Closed Forms -/

section ScalingAndUniform

/-- Global scaling of Euler-angle trajectories by $\|\bm{L}\|$:
$\varphi_t(\|\bm{L}\|) = \varphi_{\|\bm{L}\| t}(1)$,
$\theta_t(\|\bm{L}\|) = \theta_{\|\bm{L}\| t}(1)$, and
$\psi_t(\|\bm{L}\|) = \psi_0 + \psi_{\|\bm{L}\| t}(1)\big|_{\psi_0 = 0}$. -/
theorem coinAngles_eq_one_mul {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ t : ℝ) :
    coinPhi c normL φ₀ θ₀ t = coinPhi c 1 φ₀ θ₀ (normL * t) ∧
      coinTheta c normL φ₀ θ₀ t = coinTheta c 1 φ₀ θ₀ (normL * t) ∧
      coinPsi c normL φ₀ θ₀ ψ₀ t = ψ₀ + coinPsi c 1 φ₀ θ₀ 0 (normL * t) := by
  obtain ⟨hsol1, _, _⟩ := isEulerAngleSolution_coinAngles hc 1 φ₀ hθ₀ 0
  let φ' : ℝ → ℝ := fun s ↦ coinPhi c 1 φ₀ θ₀ (normL * s)
  let θ' : ℝ → ℝ := fun s ↦ coinTheta c 1 φ₀ θ₀ (normL * s)
  let ψ' : ℝ → ℝ := fun s ↦ ψ₀ + coinPsi c 1 φ₀ θ₀ 0 (normL * s)
  have hsol' : IsEulerAngleSolution c normL φ' θ' ψ' := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · have hm := ((hsol1.1 (normL * s)).comp s ((hasDerivAt_id s).const_mul normL)).const_add ψ₀
      refine hm.congr_deriv ?_
      simp only [φ', one_mul]; ring
    · have hm := (hsol1.2.1 (normL * s)).comp s ((hasDerivAt_id s).const_mul normL)
      refine hm.congr_deriv ?_
      simp only [φ', θ', one_mul]; ring
    · have hm := (hsol1.2.2 (normL * s)).comp s ((hasDerivAt_id s).const_mul normL)
      refine hm.congr_deriv ?_
      simp only [φ', θ']; ring
  have h0 : φ' 0 = φ₀ ∧ θ' 0 = θ₀ ∧ ψ' 0 = ψ₀ := by
    have hz := coinAngles_zero c 1 φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ 0
    simp only [φ', θ', ψ', mul_zero, hz.1, hz.2.1, hz.2.2, add_zero, and_self]
  have heq := eq_coinAngles_of_isEulerAngleSolution hc hθ₀ hsol' h0 t
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

theorem coinPhi_eq_one_mul {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    coinPhi c normL φ₀ θ₀ t = coinPhi c 1 φ₀ θ₀ (normL * t) :=
  (coinAngles_eq_one_mul hc normL φ₀ hθ₀ 0 t).1

theorem coinTheta_eq_one_mul {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    coinTheta c normL φ₀ θ₀ t = coinTheta c 1 φ₀ θ₀ (normL * t) :=
  (coinAngles_eq_one_mul hc normL φ₀ hθ₀ 0 t).2.1

theorem coinPsi_eq_one_mul {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ t : ℝ) :
    coinPsi c normL φ₀ θ₀ ψ₀ t = ψ₀ + coinPsi c 1 φ₀ θ₀ 0 (normL * t) :=
  (coinAngles_eq_one_mul hc normL φ₀ hθ₀ ψ₀ t).2.2

/-- Exact closed-form Euler-angle trajectory for a uniform coin ($I_x = I_y < I_z$):
$\theta_t = \theta_0$, $\varphi_t = \varphi_0 + \|\bm{L}\|\cos\theta_0(I_x^{-1} - I_z^{-1}) t$,
and $\psi_t = \psi_0 + \|\bm{L}\| I_x^{-1} t$. -/
theorem coinAngles_of_isUniform {c : CoinInertia} (hc : c.IsUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ t : ℝ) :
    coinPhi c normL φ₀ θ₀ t = φ₀ + normL * Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹) * t ∧
      coinTheta c normL φ₀ θ₀ t = θ₀ ∧
      coinPsi c normL φ₀ θ₀ ψ₀ t = ψ₀ + normL * c.Ix⁻¹ * t := by
  let φ : ℝ → ℝ := fun s ↦ φ₀ + normL * Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹) * s
  let θ : ℝ → ℝ := fun _ ↦ θ₀
  let ψ : ℝ → ℝ := fun s ↦ ψ₀ + normL * c.Ix⁻¹ * s
  have hsol : IsEulerAngleSolution c normL φ θ ψ := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · have hd := ((hasDerivAt_id s).const_mul (normL * c.Ix⁻¹)).const_add ψ₀
      refine hd.congr_deriv ?_
      have hsc := Real.cos_sq_add_sin_sq (φ s)
      simp only [mul_one, ← hc.2.1, div_eq_mul_inv]
      linear_combination -normL * c.Ix⁻¹ * hsc
    · have hd := ((hasDerivAt_id s).const_mul
        (normL * Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹))).const_add φ₀
      refine hd.congr_deriv ?_
      have hsc := Real.cos_sq_add_sin_sq (φ s)
      simp only [θ, mul_one, ← hc.2.1, div_eq_mul_inv]
      linear_combination -normL * Real.cos θ₀ * c.Ix⁻¹ * hsc
    · have hd := hasDerivAt_const s θ₀
      refine hd.congr_deriv ?_
      simp only [θ, ← hc.2.1, div_eq_mul_inv, sub_self, zero_mul, mul_zero]
  have h0 : φ 0 = φ₀ ∧ θ 0 = θ₀ ∧ ψ 0 = ψ₀ := by simp [φ, θ, ψ]
  have heq := eq_coinAngles_of_isEulerAngleSolution (Or.inl hc) hθ₀ hsol h0 t
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

theorem coinPhi_of_isUniform {c : CoinInertia} (hc : c.IsUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    coinPhi c normL φ₀ θ₀ t = φ₀ + normL * Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹) * t :=
  (coinAngles_of_isUniform hc normL φ₀ hθ₀ 0 t).1

theorem coinTheta_of_isUniform {c : CoinInertia} (hc : c.IsUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    coinTheta c normL φ₀ θ₀ t = θ₀ :=
  (coinAngles_of_isUniform hc normL φ₀ hθ₀ 0 t).2.1

theorem coinPsi_of_isUniform {c : CoinInertia} (hc : c.IsUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ t : ℝ) :
    coinPsi c normL φ₀ θ₀ ψ₀ t = ψ₀ + normL * c.Ix⁻¹ * t :=
  (coinAngles_of_isUniform hc normL φ₀ hθ₀ ψ₀ t).2.2

end ScalingAndUniform

/-! ### 2. Lemma 4.1 (`lem::limit lemma`) and Uniform-Coin Equidistribution -/

section LimitLemmaAndUniform

/-- Canonical bundled `ProbabilityMeasure ℝ` for `uniformMeasure 0 (2 * π)`. -/
noncomputable def uniformTwoPiMeasure : ProbabilityMeasure ℝ :=
  ⟨uniformMeasure 0 (2 * Real.pi), isProbabilityMeasure_uniformMeasure Real.two_pi_pos⟩

theorem uniformTwoPiMeasure_def :
    (uniformTwoPiMeasure : Measure ℝ) = uniformMeasure 0 (2 * Real.pi) := rfl

@[simp, grind =]
theorem coe_uniformTwoPiMeasure :
    (uniformTwoPiMeasure : Measure ℝ) = uniformMeasure 0 (2 * Real.pi) := rfl

/-- **Lemma 4.1 (`\label{lem::limit lemma}`), `[0, 1)^n` fractional form**: if $X$ has
characteristic function vanishing at infinity and $|\sum_i m_i g_i(t)| \to \infty$ for every
nonzero $m \in \mathbb{Z}^n$, then $(g_1(t) X \bmod 1, \dots, g_n(t) X \bmod 1)$ converges in
distribution to $\mathcal{U}[0, 1]^n$. -/
theorem limit_lemma_fract {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {g : Fin n → ℝ → ℝ}
    (hdiv : ∀ m : Fin n → ℤ, m ≠ 0 →
      Tendsto (fun t : ℝ ↦ |∑ i : Fin n, (m i : ℝ) * g i t|) atTop atTop) :
    TendstoInDistribution (fun (t : ℝ) ω i ↦ Int.fract (g i t * X ω)) atTop id
      (fun _ ↦ P) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  simpa only [zero_add] using
    tendstoInDistribution_fract_add_mul_of_tendsto_charFun_zero hX hchar
      (fun _ _ ↦ 0) hdiv

/-- **Lemma 4.1, `[0, 2π)^n` modular form**: under the hypotheses of Lemma 4.1 and any base
phases $x_0 \in \mathbb{R}^n$, $(x_{0,i} + g_i(t) X) \bmod 2\pi$ converges in distribution to
$\mathcal{U}[0, 2\pi]^n$. -/
theorem limit_lemma_modPos_twoPi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    (x₀ : Fin n → ℝ) {g : Fin n → ℝ → ℝ}
    (hdiv : ∀ m : Fin n → ℤ, m ≠ 0 →
      Tendsto (fun t : ℝ ↦ |∑ i : Fin n, (m i : ℝ) * g i t|) atTop atTop) :
    TendstoInDistribution (fun (t : ℝ) ω i ↦ Real.modPos (2 * Real.pi) (x₀ i + g i t * X ω))
      atTop id (fun _ ↦ P)
      (uniformBoxProbabilityMeasure (Fin n) Real.two_pi_pos : Measure (Fin n → ℝ)) :=
  tendstoInDistribution_modPos_add_mul_of_tendsto_charFun_zero hX hchar
    (fun _ ↦ x₀) Real.two_pi_pos hdiv

/-- **Lemma 4.1 for Schwartz densities**: every nonnegative unit-integral `f : SchwartzMap ℝ ℝ`
defines a probability measure whose characteristic function vanishes at infinity, yielding
convergence in distribution on `[0, 2π)^n`. -/
theorem limit_lemma_schwartz {n : ℕ} (f : SchwartzMap ℝ ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x = 1) (x₀ : Fin n → ℝ) {g : Fin n → ℝ → ℝ}
    (hdiv : ∀ m : Fin n → ℤ, m ≠ 0 →
      Tendsto (fun t : ℝ ↦ |∑ i : Fin n, (m i : ℝ) * g i t|) atTop atTop) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_schwartz f hf_nn hf_int
    TendstoInDistribution (fun (t : ℝ) x i ↦ Real.modPos (2 * Real.pi) (x₀ i + g i t * x))
      atTop id (fun _ ↦ μ)
      (uniformBoxProbabilityMeasure (Fin n) Real.two_pi_pos : Measure (Fin n → ℝ)) := by
  intro μ hμ
  have hchar : Tendsto (charFun (μ.map id)) (cocompact ℝ) (𝓝 0) := by
    rw [Measure.map_id]
    exact tendsto_charFun_withDensity_schwartz_cocompact f hf_nn
  exact limit_lemma_modPos_twoPi measurable_id.aemeasurable hchar x₀ hdiv

/-- For a uniform coin ($I_x = I_y < I_z$) and any random angular-momentum magnitude `L` whose
characteristic function vanishes at infinity, `coinPsi c (L ω) φ₀ θ₀ ψ₀ t mod 2π` converges in
distribution as $t \to \infty$ to $\mathcal{U}[0, 2\pi]$. -/
theorem uniform_coin_psi_tendstoInDistribution {c : CoinInertia} (hc : c.IsUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    TendstoInDistribution (fun (t : ℝ) ω ↦ Real.modPos (2 * Real.pi)
      (coinPsi c (L ω) φ₀ θ₀ ψ₀ t)) atTop id (fun _ ↦ P) (uniformTwoPiMeasure : Measure ℝ) := by
  have hxpos : 0 < c.Ix := hc.isPhysical.1
  have hbox := limit_lemma_modPos_twoPi (n := 1) hL hchar (fun _ ↦ ψ₀)
    (g := fun _ t ↦ c.Ix⁻¹ * t) fun m hm ↦ by
      have hm0 : m 0 ≠ 0 := fun h0 ↦ hm (funext fun i ↦ by fin_cases i; exact h0)
      have hpos : 0 < |(m 0 : ℝ) * c.Ix⁻¹| :=
        abs_pos.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hm0) (inv_ne_zero hxpos.ne'))
      have hrew : (fun t : ℝ ↦ |∑ _ : Fin 1, (m 0 : ℝ) * (c.Ix⁻¹ * t)|) =ᶠ[atTop]
          fun t : ℝ ↦ |(m 0 : ℝ) * c.Ix⁻¹| * t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [← mul_assoc, abs_mul, abs_of_nonneg ht]
      exact (tendsto_id.const_mul_atTop hpos).congr' hrew.symm
  have hpi : (uniformBoxProbabilityMeasure (Fin 1) Real.two_pi_pos : Measure (Fin 1 → ℝ)).map
      (fun v : Fin 1 → ℝ ↦ v 0) = (uniformTwoPiMeasure : Measure ℝ) := by
    have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
      isProbabilityMeasure_uniformMeasure Real.two_pi_pos
    rw [coe_uniformBoxProbabilityMeasure, coe_uniformTwoPiMeasure]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ uniformMeasure 0 (2 * Real.pi)) 0).map_eq
  have heval := hbox.continuous_comp (continuous_apply 0)
  have hfn_eq : (fun (t : ℝ) ω ↦ Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t)) =
      fun t ↦ (fun v : Fin 1 → ℝ ↦ v 0) ∘
        (fun ω (_ : Fin 1) ↦ Real.modPos (2 * Real.pi) (ψ₀ + c.Ix⁻¹ * t * L ω)) := by
    ext t ω
    simp [coinPsi_of_isUniform hc (L ω) φ₀ hθ₀ ψ₀ t]
    ring_nf
  rw [hfn_eq]
  refine ⟨heval.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hmap_eq : (uniformTwoPiMeasure : Measure ℝ).map id =
      (uniformBoxProbabilityMeasure (Fin 1) Real.two_pi_pos : Measure (Fin 1 → ℝ)).map
        ((fun v : Fin 1 → ℝ ↦ v 0) ∘ id) := by
    rw [Measure.map_id, Function.comp_id, hpi]
  have hpm : (⟨(uniformTwoPiMeasure : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(uniformBoxProbabilityMeasure (Fin 1) Real.two_pi_pos : Measure (Fin 1 → ℝ)).map
        ((fun v : Fin 1 → ℝ ↦ v 0) ∘ id), inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [hpm]
  exact heval.tendsto

/-- For a uniform coin ($I_x = I_y < I_z$) and any non-resonant $\theta_0 \in (0, \pi)$
with `Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))`, the pair
`(ψ_t mod 2π, φ_t mod 2π)` converges in distribution to $\mathcal{U}[0, 2\pi]^2$. -/
theorem uniform_coin_joint_tendstoInDistribution {c : CoinInertia} (hc : c.IsUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hirr : Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))) (ψ₀ : ℝ) :
    TendstoInDistribution (fun (t : ℝ) ω (i : Fin 2) ↦
      Real.modPos (2 * Real.pi) (if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t
        else coinPhi c (L ω) φ₀ θ₀ t))
      atTop id (fun _ ↦ P)
      (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)) := by
  have hxpos : 0 < c.Ix := hc.isPhysical.1
  have hxz_lt : c.Ix < c.Iz := hc.2.1 ▸ hc.2.2
  have hxz_ne : c.Ix⁻¹ - c.Iz⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (inv_strictAnti₀ hxpos hxz_lt))
  have hcos_ne : Real.cos θ₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul, div_zero] at hirr; exact hirr.ne_rat 0 (by simp)
  let α : ℝ := c.Ix⁻¹
  let β : ℝ := Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)
  have hβ_ne : β ≠ 0 := mul_ne_zero hcos_ne hxz_ne
  have hbox := limit_lemma_modPos_twoPi (n := 2) hL hchar ![ψ₀, φ₀]
    (g := fun i t ↦ if i = 0 then α * t else β * t) fun m hm ↦ by
      have hcoef : (m 0 : ℝ) * α + (m 1 : ℝ) * β ≠ 0 := by
        intro hz
        by_cases hm0 : m 0 = 0
        · have hm1 : m 1 ≠ 0 := fun h1 ↦ hm (funext fun i ↦ by fin_cases i <;> assumption)
          rw [hm0, Int.cast_zero, zero_mul, zero_add] at hz
          exact (mul_ne_zero (Int.cast_ne_zero.mpr hm1) hβ_ne) hz
        · by_cases hm1 : m 1 = 0
          · rw [hm1, Int.cast_zero, zero_mul, add_zero] at hz
            exact (mul_ne_zero (Int.cast_ne_zero.mpr hm0) (inv_ne_zero hxpos.ne')) hz
          · have hrat : α / β = (-(m 1 : ℚ) : ℚ) / (m 0 : ℚ) := by
              have hm0R : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
              push_cast
              rw [div_eq_div_iff hβ_ne hm0R]
              linarith
            exact hirr ⟨(-(m 1 : ℚ)) / (m 0 : ℚ), by simpa [α, β] using hrat.symm⟩
      have hpos : 0 < |(m 0 : ℝ) * α + (m 1 : ℝ) * β| := abs_pos.mpr hcoef
      have hrew : (fun t : ℝ ↦ |∑ i : Fin 2,
          (m i : ℝ) * (if i = 0 then α * t else β * t)|) =ᶠ[atTop]
          fun t : ℝ ↦ |(m 0 : ℝ) * α + (m 1 : ℝ) * β| * t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
        rw [show (m 0 : ℝ) * (α * t) + (m 1 : ℝ) * (β * t) =
            ((m 0 : ℝ) * α + (m 1 : ℝ) * β) * t by ring, abs_mul, abs_of_nonneg ht]
      exact (tendsto_id.const_mul_atTop hpos).congr' hrew.symm
  convert hbox using 4 with t ω i
  · fin_cases i <;> simp [coinPsi_of_isUniform hc (L ω) φ₀ hθ₀ ψ₀ t,
      coinPhi_of_isUniform hc (L ω) φ₀ hθ₀ t, α, β] <;> ring_nf

/-- The set of resonant initial nutation angles $\theta_0 \in (0, \pi)$ for a uniform coin
(where `c.Ix⁻¹ / (cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹))` fails to be irrational) is countable and hence has
Lebesgue measure zero. -/
theorem uniform_coin_resonant_theta_null {c : CoinInertia} (hc : c.IsUniform) :
    (volume : Measure ℝ) {θ₀ ∈ Set.Ioo 0 Real.pi |
      ¬ Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))} = 0 := by
  have hxz_ne : c.Ix⁻¹ - c.Iz⁻¹ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (inv_strictAnti₀ hc.isPhysical.1 (hc.2.1 ▸ hc.2.2)))
  have hcountable : {θ₀ ∈ Set.Ioo 0 Real.pi |
      ¬ Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))}.Countable := by
    let S : Set ℝ :=
      insert (0 : ℝ) ((fun q : ℚ ↦ c.Ix⁻¹ / ((q : ℝ) * (c.Ix⁻¹ - c.Iz⁻¹))) '' univ)
    have hS : S.Countable := (Set.countable_univ.image _).insert 0
    have hmaps : Set.MapsTo Real.cos {θ₀ ∈ Set.Ioo 0 Real.pi |
        ¬ Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))} S := by
      intro θ₀ ⟨_, hni⟩
      by_cases hcos : Real.cos θ₀ = 0
      · exact Or.inl hcos
      · right
        rw [Irrational, not_not] at hni
        obtain ⟨q, hq⟩ := hni
        refine ⟨q, Set.mem_univ q, ?_⟩
        have hq_ne : (q : ℝ) ≠ 0 := by
          intro hq0; rw [hq0] at hq
          exact (div_ne_zero (inv_ne_zero hc.isPhysical.1.ne')
            (mul_ne_zero hcos hxz_ne)) hq.symm
        field_simp [hq_ne, hxz_ne, hcos] at hq ⊢
        linarith
    have hinj : Set.InjOn Real.cos {θ₀ ∈ Set.Ioo 0 Real.pi |
        ¬ Irrational (c.Ix⁻¹ / (Real.cos θ₀ * (c.Ix⁻¹ - c.Iz⁻¹)))} :=
      (Real.strictAntiOn_cos.mono (Set.sep_subset _ _ |>.trans Set.Ioo_subset_Icc_self)).injOn
    exact hmaps.countable_of_injOn hinj hS
  exact hcountable.measure_zero volume

end LimitLemmaAndUniform

/-! ### 3. Non-Uniform Orbit Periodicity, Eq. (25), and Time-Period Equidistribution -/

section NonUniformPeriodic

/-- Energy-sphere constant $a_0 = \sin^2\theta_0 [I_x^{-1} - I_z^{-1} -
(I_x^{-1} - I_y^{-1}) \sin^2\varphi_0]$ from Eq. (25) / Eq. (27). -/
noncomputable def coinA0 (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  Real.sin θ₀ ^ 2 * (c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin φ₀ ^ 2)

theorem coinA0_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    coinA0 c φ₀ θ₀ = Real.sin θ₀ ^ 2 *
      (c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin φ₀ ^ 2) := rfl

theorem coinA0_pos {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) : 0 < coinA0 c φ₀ θ₀ := by
  have hsin_pos : 0 < Real.sin θ₀ ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
  have hrem : 0 < c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin φ₀ ^ 2 := by
    have hle := mul_le_of_le_one_right hc.inv_ix_sub_inv_iy_pos.le (Real.sin_sq_le_one φ₀)
    linarith [hc.inv_iy_sub_inv_iz_pos]
  exact mul_pos hsin_pos hrem

/-- **Eq. (25) (`\label{sin theta_t}`)**: along any trajectory of a uniform or non-uniform coin,
$\sin^2\theta_t \,[I_x^{-1} - I_z^{-1} - (I_x^{-1} - I_y^{-1})\sin^2\varphi_t] = a_0$. -/
theorem sin_sq_coinTheta_mul_eq_coinA0 {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    Real.sin (coinTheta c normL φ₀ θ₀ t) ^ 2 *
      (c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (coinPhi c normL φ₀ θ₀ t) ^ 2) =
      coinA0 c φ₀ θ₀ := by
  obtain ⟨_, _, hrecon⟩ := isEulerAngleSolution_coinAngles hc normL φ₀ hθ₀ 0
  let l₁ := coinAngMomUnit c 1 φ₀ θ₀
  obtain ⟨hl₁_sol, _, _⟩ := isBodyAngMomSolution_smul_coinAngMomUnit hc 1 φ₀ θ₀
  have hl₁_sol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hl₁_sol
  have hE : rotEnergy c (unitAngMomBody (coinPhi c normL φ₀ θ₀ t) (coinTheta c normL φ₀ θ₀ t)) =
      rotEnergy c (unitAngMomBody φ₀ θ₀) := by
    rw [hrecon t, coinAngMomUnit_eq_one_mul]
    simpa [l₁, coinAngMomUnit_zero] using hl₁_sol'.rotEnergy_const (normL * t) 0
  simp only [rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two,
    div_eq_mul_inv, mul_pow, Real.cos_sq'] at hE
  rw [coinA0_def]
  linear_combination 2 * hE

/-- Affine $\cos(2\varphi)$ coefficient $k_1 = (I_x^{-1} - I_y^{-1}) / (2 a_0)$ in Eq. (36). -/
noncomputable def cscK1 (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  (c.Ix⁻¹ - c.Iy⁻¹) / (2 * coinA0 c φ₀ θ₀)

/-- Constant offset $k_2 = (I_x^{-1} + I_y^{-1} - 2 I_z^{-1}) / (2 a_0)$ in Eq. (36). -/
noncomputable def cscK2 (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  (c.Ix⁻¹ + c.Iy⁻¹ - 2 * c.Iz⁻¹) / (2 * coinA0 c φ₀ θ₀)

theorem cscK1_pos {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) : 0 < cscK1 c φ₀ θ₀ :=
  div_pos hc.inv_ix_sub_inv_iy_pos (mul_pos two_pos (coinA0_pos hc φ₀ hθ₀))

/-- Exact affine representation of $\csc^2\theta_t = k_1 \cos(2\varphi_t) + k_2$ from Eqs. (25)
and (36). -/
theorem csc_sq_coinTheta_eq {c : CoinInertia} (hc : c.IsNonUniform) (normL φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    (Real.sin (coinTheta c normL φ₀ θ₀ t) ^ 2)⁻¹ =
      cscK1 c φ₀ θ₀ * Real.cos (2 * coinPhi c normL φ₀ θ₀ t) + cscK2 c φ₀ θ₀ := by
  have ha0 := coinA0_pos hc φ₀ hθ₀
  have hθ_mem := (isEulerAngleSolution_coinAngles (Or.inr hc) normL φ₀ hθ₀ 0).2.1 t
  have hsin_single : Real.sin (coinTheta c normL φ₀ θ₀ t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 hθ_mem.2).ne'
  have hid := sin_sq_coinTheta_mul_eq_coinA0 (Or.inr hc) normL φ₀ hθ₀ t
  have hcos2 : Real.cos (2 * coinPhi c normL φ₀ θ₀ t) =
      1 - 2 * Real.sin (coinPhi c normL φ₀ θ₀ t) ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [cscK1, cscK2, hcos2, ← hid]
  have hden : c.Ix⁻¹ - c.Iz⁻¹ -
      (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (coinPhi c normL φ₀ θ₀ t) ^ 2 ≠ 0 :=
    ne_of_gt (by
      have hle := mul_le_of_le_one_right hc.inv_ix_sub_inv_iy_pos.le
        (Real.sin_sq_le_one (coinPhi c normL φ₀ θ₀ t))
      linarith [hc.inv_iy_sub_inv_iz_pos])
  field_simp [hsin_single, hden]
  ring

/-- Endpoint identity relating $(k_2 - k_1, k_2 + k_1)$ to $(\csc^2\theta_M, \csc^2\theta_m)$ when
$0 < c_1$. -/
theorem cscK_endpoints_eq_of_nutationC1_pos {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hc1 : 0 < nutationC1 c φ₀ θ₀) :
    (cscK2 c φ₀ θ₀ - cscK1 c φ₀ θ₀ = (1 - nutationC1 c φ₀ θ₀)⁻¹ ∧
      cscK2 c φ₀ θ₀ + cscK1 c φ₀ θ₀ = (1 - nutationC2 c φ₀ θ₀)⁻¹) ∧
      (θ₀ ≤ Real.pi / 2 →
        cscK2 c φ₀ θ₀ - cscK1 c φ₀ θ₀ = (Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ ∧
        cscK2 c φ₀ θ₀ + cscK1 c φ₀ θ₀ = (Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹) := by
  have ha0 := coinA0_pos hc φ₀ hθ₀
  have hc2 : 0 < nutationC2 c φ₀ θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1)
  have h1c1_eq : 1 - nutationC1 c φ₀ θ₀ = coinA0 c φ₀ θ₀ / (c.Iy⁻¹ - c.Iz⁻¹) := by
    rw [nutationC1_def, coinA0_def, Real.cos_sq' θ₀, Real.cos_sq' φ₀]
    field_simp [hc.inv_iy_sub_inv_iz_pos.ne']
    ring
  have h1c2_eq : 1 - nutationC2 c φ₀ θ₀ = coinA0 c φ₀ θ₀ / (c.Ix⁻¹ - c.Iz⁻¹) := by
    rw [nutationC2_def, coinA0_def, Real.cos_sq' θ₀]
    field_simp [hc.inv_ix_sub_inv_iz_pos.ne']
    ring
  have hk12 : cscK2 c φ₀ θ₀ - cscK1 c φ₀ θ₀ = (1 - nutationC1 c φ₀ θ₀)⁻¹ ∧
      cscK2 c φ₀ θ₀ + cscK1 c φ₀ θ₀ = (1 - nutationC2 c φ₀ θ₀)⁻¹ := by
    rw [h1c1_eq, h1c2_eq, inv_div, inv_div, cscK1, cscK2]
    refine ⟨?_, ?_⟩ <;> field_simp [ha0.ne'] <;> ring
  refine ⟨hk12, fun hle ↦ ?_⟩
  have hc1_le1 : nutationC1 c φ₀ θ₀ ≤ 1 :=
    (nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      ((nutationC1_le_nutationC2 hc φ₀ θ₀).2.1.trans (nutationC1_le_nutationC2 hc φ₀ θ₀).2.2.2)
  have hc2_le1 : nutationC2 c φ₀ θ₀ ≤ 1 := (nutationC1_le_nutationC2 hc φ₀ θ₀).2.2.2
  have hmin : Real.sin (thetaMin c φ₀ θ₀) ^ 2 = 1 - nutationC2 c φ₀ θ₀ := by
    rw [thetaMin_def]
    simp only [not_lt.mpr hc1.le, ↓reduceIte, hle]
    rw [Real.sin_arccos, Real.sq_sqrt (sub_nonneg.mpr (by
      rw [Real.sq_sqrt hc2.le]; exact hc2_le1)), Real.sq_sqrt hc2.le]
  have hmax : Real.sin (thetaMax c φ₀ θ₀) ^ 2 = 1 - nutationC1 c φ₀ θ₀ := by
    rw [thetaMax_def]
    simp only [not_lt.mpr hc1.le, ↓reduceIte, hle]
    rw [Real.sin_arccos, Real.sq_sqrt (sub_nonneg.mpr (by
      rw [Real.sq_sqrt hc1.le]; exact hc1_le1)), Real.sq_sqrt hc1.le]
  rw [hmin, hmax]
  exact hk12

/-- Fundamental period $T_1(c, \varphi_0, \theta_0)$ of the unit-speed body angular-momentum
trajectory `coinAngMomUnit c 1 φ₀ θ₀` for a non-uniform coin away from the separatrix and minor
axis equilibria ($c_1 \neq 0$, $c_2 > 0$). -/
noncomputable def coinPeriod (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  let twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
  let k := Dynamics.ellipticModulus c.vec twoK 1
  let α₀ := Dynamics.eulerRate c.vec twoK 1
  if 0 < nutationC1 c φ₀ θ₀ then 4 * TauCeti.Real.legendreK k / α₀
  else 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)

theorem coinPeriod_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    coinPeriod c φ₀ θ₀ =
      let twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
      let k := Dynamics.ellipticModulus c.vec twoK 1
      let α₀ := Dynamics.eulerRate c.vec twoK 1
      if 0 < nutationC1 c φ₀ θ₀ then 4 * TauCeti.Real.legendreK k / α₀
      else 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀) := rfl

private lemma coin_twoK_eq {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (φ₀ θ₀ : ℝ) :
    Dynamics.rotKineticEnergyTwo c.vec (fun i ↦ coinAngMomUnit c 1 φ₀ θ₀ 0 i / c.vec i) =
      2 * rotEnergy c (unitAngMomBody φ₀ θ₀) := by
  have hx := hc.elim CoinInertia.IsUniform.isPhysical CoinInertia.IsNonUniform.isPhysical
  simp only [Dynamics.rotKineticEnergyTwo_apply, CoinInertia.vec_zero, CoinInertia.vec_one,
    CoinInertia.vec_two, rotEnergy_apply, coinAngMomUnit_zero, div_eq_mul_inv]
  field_simp [hx.1.ne', hx.2.1.ne', hx.2.2.ne']

private lemma coin_euler_params {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) :
    let twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
    let k := Dynamics.ellipticModulus c.vec twoK 1
    let α₀ := Dynamics.eulerRate c.vec twoK 1
    ∃ sx sz u₀ : ℝ, sx ^ 2 = 1 ∧ sz ^ 2 = 1 ∧
      c.vec 0 * twoK < 1 ∧ 1 < c.vec 2 * twoK ∧
      0 < α₀ ∧ 0 < k ∧
      (0 < nutationC1 c φ₀ θ₀ ↔ k ^ 2 < 1) ∧
      (nutationC1 c φ₀ θ₀ < 0 ↔ 1 < k ^ 2) ∧
      ∀ t : ℝ, (fun i ↦ coinAngMomUnit c 1 φ₀ θ₀ t i / c.vec i) =
        Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ t := by
  intro twoK k α₀
  obtain ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh, _, hk_lt, hk_gt, hcurve⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc φ₀ θ₀ hθ₀ hc1 hc2
  have h2K := coin_twoK_eq (Or.inr hc) φ₀ θ₀
  rw [h2K] at hlow hhigh hk_lt hk_gt
  refine ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh,
    Dynamics.eulerRate_pos hc.isPhysical.1 hc.2.1 hc.2.2 hlow,
    Dynamics.ellipticModulus_pos hc.2.1 hc.2.2 hlow hhigh, hk_lt, hk_gt, ?_⟩
  intro t
  simpa only [h2K] using hcurve t

theorem coinPeriod_pos {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) :
    0 < coinPeriod c φ₀ θ₀ := by
  obtain ⟨_, _, _, _, _, _, _, hα_pos, hk_pos, hk_lt, hk_gt, _⟩ :=
    coin_euler_params hc φ₀ hθ₀ hc1 hc2
  set twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  rw [coinPeriod_def]
  change 0 < if 0 < nutationC1 c φ₀ θ₀ then 4 * TauCeti.Real.legendreK k / α₀
    else 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)
  split_ifs with hpos
  · exact div_pos (mul_pos (by norm_num) (TauCeti.Real.legendreK_pos (hk_lt.mp hpos))) hα_pos
  · have hk1 : 1 < k ^ 2 := hk_gt.mp (lt_of_le_of_ne (not_lt.mp hpos) hc1)
    have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk1
    exact div_pos (mul_pos (by norm_num) (TauCeti.Real.legendreK_pos hkinv)) (mul_pos hk_pos hα_pos)

private lemma periodic_neg_shift {f : ℝ → ℝ} {p : ℝ} (hf : Function.Periodic f p)
    (s x : ℝ) (hs : s ^ 2 = 1) : f (x + s * p) = f x := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simpa using hf x
  · simpa [neg_one_mul, ← sub_eq_add_neg] using hf.sub_eq x

/-- Global periodicity of `coinAngMomUnit c 1 φ₀ θ₀` with period `coinPeriod c φ₀ θ₀`. -/
theorem coinAngMomUnit_periodic {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) :
    Function.Periodic (coinAngMomUnit c 1 φ₀ θ₀) (coinPeriod c φ₀ θ₀) := by
  obtain ⟨sx, sz, u₀, hsx, hsz, _, _, hα_pos, hk_pos, hk_lt, hk_gt, hcurve⟩ :=
    coin_euler_params hc φ₀ hθ₀ hc1 hc2
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  set twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  have hls : ∀ t i, coinAngMomUnit c 1 φ₀ θ₀ t i =
      c.vec i * Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ t i := fun t i ↦ by
    have h := congrFun (hcurve t) i
    have hi : c.vec i ≠ 0 := by fin_cases i <;> [exact hx.ne'; exact hy.ne'; exact hz.ne']
    rw [(div_eq_iff hi).mp h, mul_comm]
  intro t
  ext i
  rw [hls (t + coinPeriod c φ₀ θ₀) i, hls t i]
  congr 1
  have hss : (sx * sz) ^ 2 = 1 := by rw [mul_pow, hsx, hsz, one_mul]
  rw [coinPeriod_def]
  change Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀
      (t + if 0 < nutationC1 c φ₀ θ₀ then 4 * TauCeti.Real.legendreK k / α₀
        else 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)) i =
    Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ t i
  split_ifs with hpos
  · have hk2 : k ^ 2 < 1 := hk_lt.mp hpos
    have harg : sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k / α₀) + u₀ =
        (sx * sz * α₀ * t + u₀) + (sx * sz) * (4 * TauCeti.Real.legendreK k) := by
      field_simp [hα_pos.ne']; ring
    have hdn_per : Function.Periodic (TauCeti.Real.jacobiDn k) (4 * TauCeti.Real.legendreK k) := by
      have h := (TauCeti.Real.jacobiDn_periodic hk2).nsmul 2
      rwa [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h
    fin_cases i
    · change sx * Dynamics.eulerAmp₀ c.vec twoK 1 *
          TauCeti.Real.jacobiCnExt k (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k / α₀) + u₀) =
        sx * Dynamics.eulerAmp₀ c.vec twoK 1 * TauCeti.Real.jacobiCnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2, TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2,
        harg, periodic_neg_shift (TauCeti.Real.jacobiCn_periodic hk2) _ _ hss]
    · change Dynamics.eulerAmp₁ c.vec twoK 1 *
          TauCeti.Real.jacobiSnExt k (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k / α₀) + u₀) =
        Dynamics.eulerAmp₁ c.vec twoK 1 * TauCeti.Real.jacobiSnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiSnExt_of_sq_lt_one hk2, TauCeti.Real.jacobiSnExt_of_sq_lt_one hk2,
        harg, periodic_neg_shift (TauCeti.Real.jacobiSn_periodic hk2) _ _ hss]
    · change sz * Dynamics.eulerAmp₂ c.vec twoK 1 *
          TauCeti.Real.jacobiDnExt k (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k / α₀) + u₀) =
        sz * Dynamics.eulerAmp₂ c.vec twoK 1 * TauCeti.Real.jacobiDnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiDnExt_of_sq_lt_one hk2, TauCeti.Real.jacobiDnExt_of_sq_lt_one hk2,
        harg, periodic_neg_shift hdn_per _ _ hss]
  · have hk2 : 1 < k ^ 2 := hk_gt.mp (lt_of_le_of_ne (not_lt.mp hpos) hc1)
    have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
    have harg : k * (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)) + u₀) =
        k * (sx * sz * α₀ * t + u₀) + (sx * sz) * (4 * TauCeti.Real.legendreK k⁻¹) := by
      field_simp [hk_pos.ne', hα_pos.ne']; ring
    have hdn_per : Function.Periodic (TauCeti.Real.jacobiDn k⁻¹)
        (4 * TauCeti.Real.legendreK k⁻¹) := by
      have h := (TauCeti.Real.jacobiDn_periodic hkinv).nsmul 2
      rwa [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h
    fin_cases i
    · change sx * Dynamics.eulerAmp₀ c.vec twoK 1 * TauCeti.Real.jacobiCnExt k
          (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)) + u₀) =
        sx * Dynamics.eulerAmp₀ c.vec twoK 1 * TauCeti.Real.jacobiCnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiCnExt_of_one_lt_sq hk2, TauCeti.Real.jacobiCnExt_of_one_lt_sq hk2,
        harg, periodic_neg_shift hdn_per _ _ hss]
    · change Dynamics.eulerAmp₁ c.vec twoK 1 * TauCeti.Real.jacobiSnExt k
          (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)) + u₀) =
        Dynamics.eulerAmp₁ c.vec twoK 1 * TauCeti.Real.jacobiSnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiSnExt_of_one_lt_sq hk2, TauCeti.Real.jacobiSnExt_of_one_lt_sq hk2,
        harg, periodic_neg_shift (TauCeti.Real.jacobiSn_periodic hkinv) _ _ hss]
    · change sz * Dynamics.eulerAmp₂ c.vec twoK 1 *
          TauCeti.Real.jacobiDnExt k
            (sx * sz * α₀ * (t + 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀)) + u₀) =
        sz * Dynamics.eulerAmp₂ c.vec twoK 1 * TauCeti.Real.jacobiDnExt k (sx * sz * α₀ * t + u₀)
      rw [TauCeti.Real.jacobiDnExt_of_one_lt_sq hk2, TauCeti.Real.jacobiDnExt_of_one_lt_sq hk2,
        harg, periodic_neg_shift (TauCeti.Real.jacobiCn_periodic hkinv) _ _ hss]

/-- Half-period antiperiodicity in the fair region ($c_1 < 0$): shifting by $T_1 / 2$ preserves
$l_x^b$ and negates $(l_y^b, l_z^b)$, sending $\theta_1(t)$ to $\pi - \theta_1(t)$ while
preserving the precession speed $\dot{\psi}_1(t)$. -/
theorem coinAngMomUnit_halfPeriod_of_nutationC1_neg {c : CoinInertia} (hc : c.IsNonUniform)
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hc1 : nutationC1 c φ₀ θ₀ < 0)
    (hc2 : 0 < nutationC2 c φ₀ θ₀) (t : ℝ) :
    let T₁ := coinPeriod c φ₀ θ₀
    coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 0 = coinAngMomUnit c 1 φ₀ θ₀ t 0 ∧
      coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 1 = -coinAngMomUnit c 1 φ₀ θ₀ t 1 ∧
      coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 2 = -coinAngMomUnit c 1 φ₀ θ₀ t 2 ∧
      coinTheta c 1 φ₀ θ₀ (t + T₁ / 2) = Real.pi - coinTheta c 1 φ₀ θ₀ t ∧
      Real.cos (coinPhi c 1 φ₀ θ₀ (t + T₁ / 2)) ^ 2 = Real.cos (coinPhi c 1 φ₀ θ₀ t) ^ 2 ∧
      Real.sin (coinPhi c 1 φ₀ θ₀ (t + T₁ / 2)) ^ 2 = Real.sin (coinPhi c 1 φ₀ θ₀ t) ^ 2 := by
  intro T₁
  obtain ⟨sx, sz, u₀, hsx, hsz, _, _, hα_pos, hk_pos, _, hk_gt, hcurve⟩ :=
    coin_euler_params hc φ₀ hθ₀ hc1.ne hc2
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  set twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  have hk2 : 1 < k ^ 2 := hk_gt.mp hc1
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  have hT1 : T₁ = 4 * TauCeti.Real.legendreK k⁻¹ / (k * α₀) := by
    simp only [T₁, coinPeriod_def, twoK, k, α₀, hc1.not_gt, ↓reduceIte]
  have hls : ∀ s i, coinAngMomUnit c 1 φ₀ θ₀ s i =
      c.vec i * Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ s i := fun s i ↦ by
    have h := congrFun (hcurve s) i
    have hi : c.vec i ≠ 0 := by fin_cases i <;> [exact hx.ne'; exact hy.ne'; exact hz.ne']
    rw [(div_eq_iff hi).mp h, mul_comm]
  have hss : (sx * sz) ^ 2 = 1 := by rw [mul_pow, hsx, hsz, one_mul]
  have harg : k * (sx * sz * α₀ * (t + T₁ / 2) + u₀) =
      k * (sx * sz * α₀ * t + u₀) + (sx * sz) * (2 * TauCeti.Real.legendreK k⁻¹) := by
    rw [hT1]; field_simp [hk_pos.ne', hα_pos.ne']; ring
  have hanti : ∀ {f : ℝ → ℝ} (hf : Function.Antiperiodic f (2 * TauCeti.Real.legendreK k⁻¹)) v,
      f (v + (sx * sz) * (2 * TauCeti.Real.legendreK k⁻¹)) = -f v := fun hf v ↦ by
    rcases sq_eq_one_iff.mp hss with h1 | hm1
    · rw [h1, one_mul]; exact hf v
    · rw [hm1, neg_one_mul, ← sub_eq_add_neg]; exact hf.sub_eq v
  have h0 : coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 0 = coinAngMomUnit c 1 φ₀ θ₀ t 0 := by
    rw [hls _ 0, hls _ 0, Dynamics.eulerJacobiCurve_apply_zero,
      Dynamics.eulerJacobiCurve_apply_zero, TauCeti.Real.jacobiCnExt_of_one_lt_sq hk2,
      TauCeti.Real.jacobiCnExt_of_one_lt_sq hk2, harg,
      periodic_neg_shift (TauCeti.Real.jacobiDn_periodic hkinv) _ _ hss]
  have h1 : coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 1 = -coinAngMomUnit c 1 φ₀ θ₀ t 1 := by
    rw [hls _ 1, hls _ 1, Dynamics.eulerJacobiCurve_apply_one,
      Dynamics.eulerJacobiCurve_apply_one, TauCeti.Real.jacobiSnExt_of_one_lt_sq hk2,
      TauCeti.Real.jacobiSnExt_of_one_lt_sq hk2, harg,
      hanti (TauCeti.Real.jacobiSn_antiperiodic hkinv)]
    ring
  have h2 : coinAngMomUnit c 1 φ₀ θ₀ (t + T₁ / 2) 2 = -coinAngMomUnit c 1 φ₀ θ₀ t 2 := by
    rw [hls _ 2, hls _ 2, Dynamics.eulerJacobiCurve_apply_two,
      Dynamics.eulerJacobiCurve_apply_two, TauCeti.Real.jacobiDnExt_of_one_lt_sq hk2,
      TauCeti.Real.jacobiDnExt_of_one_lt_sq hk2, harg,
      hanti (TauCeti.Real.jacobiCn_antiperiodic hkinv)]
    ring
  have hθ : coinTheta c 1 φ₀ θ₀ (t + T₁ / 2) = Real.pi - coinTheta c 1 φ₀ θ₀ t := by
    rw [coinTheta_def, coinTheta_def, h2, Real.arccos_neg]
  have hrecon := (isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).2.2
  have hθ_mem := (isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).2.1
  have hsin_eq : Real.sin (coinTheta c 1 φ₀ θ₀ (t + T₁ / 2)) =
      Real.sin (coinTheta c 1 φ₀ θ₀ t) := by rw [hθ, Real.sin_pi_sub]
  have hsin_ne : Real.sin (coinTheta c 1 φ₀ θ₀ t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2).ne'
  have hcosφ : Real.cos (coinPhi c 1 φ₀ θ₀ (t + T₁ / 2)) =
      Real.cos (coinPhi c 1 φ₀ θ₀ t) := by
    have ha := congrFun (hrecon (t + T₁ / 2)) 0
    have hb := congrFun (hrecon t) 0
    rw [unitAngMomBody_zero, hsin_eq] at ha
    rw [unitAngMomBody_zero] at hb
    rw [← ha, ← hb] at h0
    exact mul_right_cancel₀ hsin_ne h0
  have hsinφ : Real.sin (coinPhi c 1 φ₀ θ₀ (t + T₁ / 2)) =
      -Real.sin (coinPhi c 1 φ₀ θ₀ t) := by
    have ha := congrFun (hrecon (t + T₁ / 2)) 1
    have hb := congrFun (hrecon t) 1
    rw [unitAngMomBody_one, hsin_eq] at ha
    rw [unitAngMomBody_one] at hb
    rw [← ha, ← hb] at h1
    exact mul_right_cancel₀ hsin_ne (by linarith)
  exact ⟨h0, h1, h2, hθ, by rw [hcosφ], by rw [hsinφ, neg_sq]⟩

/-- Full periodicity of $\theta_1$, $(\cos\varphi_1, \sin\varphi_1)$, $\cos(2\varphi_1)$, and
$\dot{\psi}_1$ with period $T_1 = \mathrm{coinPeriod}\,c\,\varphi_0\,\theta_0$. -/
theorem coinTheta_and_trigPhi_periodic {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) :
    let T₁ := coinPeriod c φ₀ θ₀
    Function.Periodic (coinTheta c 1 φ₀ θ₀) T₁ ∧
      Function.Periodic (fun t ↦ Real.cos (coinPhi c 1 φ₀ θ₀ t)) T₁ ∧
      Function.Periodic (fun t ↦ Real.sin (coinPhi c 1 φ₀ θ₀ t)) T₁ ∧
      Function.Periodic (fun t ↦ Real.cos (2 * coinPhi c 1 φ₀ θ₀ t)) T₁ ∧
      Function.Periodic (fun t ↦ Real.cos (coinPhi c 1 φ₀ θ₀ t) ^ 2 / c.Ix +
        Real.sin (coinPhi c 1 φ₀ θ₀ t) ^ 2 / c.Iy) T₁ := by
  intro T₁
  have hlper := coinAngMomUnit_periodic hc φ₀ hθ₀ hc1 hc2
  have hrecon := (isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).2.2
  have hθ_mem := (isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).2.1
  have hθ : Function.Periodic (coinTheta c 1 φ₀ θ₀) T₁ := fun t ↦ by
    rw [coinTheta_def, coinTheta_def, congrFun (hlper t) 2]
  have hcos : Function.Periodic (fun t ↦ Real.cos (coinPhi c 1 φ₀ θ₀ t)) T₁ := fun t ↦ by
    have ha := congrFun (hrecon (t + T₁)) 0
    have hb := congrFun (hrecon t) 0
    have h0 := congrFun (hlper t) 0
    rw [unitAngMomBody_zero, hθ t] at ha
    rw [unitAngMomBody_zero] at hb
    rw [← ha, ← hb] at h0
    exact mul_right_cancel₀ (Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2).ne' h0
  have hsin : Function.Periodic (fun t ↦ Real.sin (coinPhi c 1 φ₀ θ₀ t)) T₁ := fun t ↦ by
    have ha := congrFun (hrecon (t + T₁)) 1
    have hb := congrFun (hrecon t) 1
    have h1 := congrFun (hlper t) 1
    rw [unitAngMomBody_one, hθ t] at ha
    rw [unitAngMomBody_one] at hb
    rw [← ha, ← hb] at h1
    exact mul_right_cancel₀ (Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2).ne' h1
  refine ⟨hθ, hcos, hsin, fun t ↦ ?_, fun t ↦ ?_⟩
  · change Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t + T₁)) = Real.cos (2 * coinPhi c 1 φ₀ θ₀ t)
    have hc_eq : Real.cos (coinPhi c 1 φ₀ θ₀ (t + T₁)) = Real.cos (coinPhi c 1 φ₀ θ₀ t) := hcos t
    rw [Real.cos_two_mul, Real.cos_two_mul, hc_eq]
  · change Real.cos (coinPhi c 1 φ₀ θ₀ (t + T₁)) ^ 2 / c.Ix +
        Real.sin (coinPhi c 1 φ₀ θ₀ (t + T₁)) ^ 2 / c.Iy =
      Real.cos (coinPhi c 1 φ₀ θ₀ t) ^ 2 / c.Ix + Real.sin (coinPhi c 1 φ₀ θ₀ t) ^ 2 / c.Iy
    have hc_eq : Real.cos (coinPhi c 1 φ₀ θ₀ (t + T₁)) = Real.cos (coinPhi c 1 φ₀ θ₀ t) := hcos t
    have hs_eq : Real.sin (coinPhi c 1 φ₀ θ₀ (t + T₁)) = Real.sin (coinPhi c 1 φ₀ θ₀ t) := hsin t
    rw [hc_eq, hs_eq]

/-- Quasi-periodicity of `coinPsi c 1 φ₀ θ₀ 0`:
$\psi_1(t + T_1) = \psi_1(t) + \Delta_\psi$, where $\Delta_\psi = \psi_1(T_1) > 0$. -/
theorem coinPsi_add_coinPeriod {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) (t : ℝ) :
    let T₁ := coinPeriod c φ₀ θ₀
    coinPsi c 1 φ₀ θ₀ 0 (t + T₁) = coinPsi c 1 φ₀ θ₀ 0 t + coinPsi c 1 φ₀ θ₀ 0 T₁ := by
  intro T₁
  let g' : ℝ → ℝ := fun s ↦ Real.cos (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Ix +
    Real.sin (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Iy
  have hper : Function.Periodic g' T₁ :=
    (coinTheta_and_trigPhi_periodic hc φ₀ hθ₀ hc1 hc2).2.2.2.2
  have hcont_φ : Continuous (coinPhi c 1 φ₀ θ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).1.2.1 s).continuousAt
  have hcont_g : Continuous g' :=
    (((Real.continuous_cos.comp hcont_φ).pow 2).div_const c.Ix).add
      (((Real.continuous_sin.comp hcont_φ).pow 2).div_const c.Iy)
  have hsplit : (∫ s in (0 : ℝ)..t + T₁, g' s) =
      (∫ s in (0 : ℝ)..t, g' s) + ∫ s in t..t + T₁, g' s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 t) (hcont_g.intervalIntegrable t (t + T₁))).symm
  have hshift : (∫ s in t..t + T₁, g' s) = ∫ s in (0 : ℝ)..T₁, g' s := by
    simpa using hper.intervalIntegral_add_eq t 0
  simp only [coinPsi_def, one_mul, zero_add]
  change (∫ s in (0 : ℝ)..t + T₁, g' s) = (∫ s in (0 : ℝ)..t, g' s) + ∫ s in (0 : ℝ)..T₁, g' s
  rw [hsplit, hshift]

theorem coinPsi_coinPeriod_pos {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ : ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀) :
    0 < coinPsi c 1 φ₀ θ₀ 0 (coinPeriod c φ₀ θ₀) := by
  have hT := coinPeriod_pos hc φ₀ hθ₀ hc1 hc2
  obtain ⟨hsol, _, _⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0
  have hderiv : ∀ s, HasDerivAt (coinPsi c 1 φ₀ θ₀ 0)
      (Real.cos (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Ix +
        Real.sin (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Iy) s := fun s ↦ by
    simpa [one_mul] using hsol.1 s
  have hpos_d : ∀ s, 0 < Real.cos (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Ix +
      Real.sin (coinPhi c 1 φ₀ θ₀ s) ^ 2 / c.Iy := fun s ↦ by
    have hb := (hsol.deriv_psi_bounds_of_isNonUniform hc zero_le_one s).1
    rw [one_mul, (hsol.1 s).deriv, one_mul] at hb
    exact lt_of_lt_of_le (inv_pos.mpr hc.isPhysical.2.1) hb
  have hstrict : StrictMono (coinPsi c 1 φ₀ θ₀ 0) :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hderiv s).deriv]; exact hpos_d s
  simpa [(coinAngles_zero c 1 φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ 0).2.2] using hstrict hT

/-- **Periodic time-averaging theorem**: for any $T > 0$, any continuous $T$-periodic function
$F : \mathbb{R} \to \mathbb{R}$, and any real random variable $X$ whose characteristic function
vanishes at infinity, $\lim_{t \to \infty} \mathbb{E}[F(t X)] = \frac{1}{T}\int_0^T F(u)\,du$. -/
theorem tendsto_integral_periodic_mul_of_tendsto_charFun_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F T) :
    Tendsto (fun t : ℝ ↦ ∫ ω, F (t * X ω) ∂P) atTop
      (𝓝 (T⁻¹ * ∫ u in (0 : ℝ)..T, F u)) := by
  have hweak := tendsto_modPos_add_mul_of_tendsto_charFun_zero (d := Unit) hX hchar
    (fun _ _ ↦ 0) hT fun m hm ↦ by
      have hm0 : m () ≠ 0 := fun h0 ↦ hm (funext fun u ↦ by cases u; exact h0)
      have hpos : 0 < |(m () : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
      have hrew : (fun t : ℝ ↦ |∑ _ : Unit, (m () : ℝ) * t|) =ᶠ[atTop]
          fun t : ℝ ↦ |(m () : ℝ)| * t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [abs_mul, abs_of_nonneg ht]
      exact (tendsto_id.const_mul_atTop hpos).congr' hrew.symm
  have hF_mod : ∀ x, F (Real.modPos T x) = F x := fun x ↦ by
    have hsplit : x = Real.modPos T x + (⌊x / T⌋ : ℤ) • T := by
      rw [Real.modPos_def, Int.fract, zsmul_eq_mul]
      field_simp [hT.ne']; ring
    conv_rhs => rw [hsplit]
    exact (hF_per.zsmul ⌊x / T⌋ (Real.modPos T x)).symm
  have hbdd : ∃ C : ℝ, ∀ x : ℝ, |F x| ≤ C := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image hF_cont.abs).bddAbove
    refine ⟨max M 0, fun x ↦ ?_⟩
    have hmod : Real.modPos T x ∈ Set.Icc 0 T := by
      have hm := Real.modPos_mem_Ico hT x
      exact ⟨hm.1, hm.2.le⟩
    rw [← hF_mod x]
    exact le_trans (hM ⟨Real.modPos T x, hmod, rfl⟩) (le_max_left M 0)
  obtain ⟨C, hC⟩ := hbdd
  let F_bcf : (Unit → ℝ) →ᵇ ℝ :=
    { toFun := fun v ↦ F (v ())
      continuous_toFun := hF_cont.comp (continuous_apply ())
      map_bounded' := ⟨2 * C, fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hC (x ()), hC (y ())])⟩ }
  have hint_tendsto :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) F_bcf
  have hlim_eq : ∫ v : Unit → ℝ, F_bcf v ∂((uniformBoxProbabilityMeasure Unit hT :
      ProbabilityMeasure (Unit → ℝ)) : Measure (Unit → ℝ)) =
      T⁻¹ * ∫ u in (0 : ℝ)..T, F u := by
    have hmap_eval : ((uniformBoxProbabilityMeasure Unit hT : ProbabilityMeasure (Unit → ℝ)) :
        Measure (Unit → ℝ)).map (fun v : Unit → ℝ ↦ v ()) = uniformMeasure 0 T := by
      have : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
      exact (measurePreserving_eval (fun _ : Unit ↦ uniformMeasure 0 T) ()).map_eq
    have heq : ∫ v : Unit → ℝ, F_bcf v ∂((uniformBoxProbabilityMeasure Unit hT :
        ProbabilityMeasure (Unit → ℝ)) : Measure (Unit → ℝ)) =
        ∫ u : ℝ, F u ∂uniformMeasure 0 T := by
      change ∫ v : Unit → ℝ, F (v ()) ∂_ = _
      rw [← integral_map (continuous_apply ()).aemeasurable
        hF_cont.aestronglyMeasurable, hmap_eval]
    rw [heq, integral_uniformMeasure hT.le, sub_zero, smul_eq_mul]
  rw [hlim_eq] at hint_tendsto
  refine hint_tendsto.congr fun t ↦ ?_
  have hm_mod : AEMeasurable (fun ω (_ : Unit) ↦ Real.modPos T (0 + t * X ω)) P :=
    AEMeasurable.of_eval fun _ ↦
      (Real.measurable_modPos T).comp_aemeasurable (aemeasurable_const.add (hX.const_mul t))
  change (∫ v, F_bcf v ∂(Measure.map (fun ω (_ : Unit) ↦ Real.modPos T (0 + t * X ω)) P)) = _
  rw [integral_map hm_mod F_bcf.continuous.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [F_bcf, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
  rw [zero_add, hF_mod]

private lemma periodic_lift_addCircle_approx {T : ℝ} (hT : 0 < T) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℤ →₀ ℂ) (δ : ℝ), δ < ε ∧ ∀ u : ℝ, ‖g u - ∑ n ∈ c.support,
      c n * Complex.exp (2 * Real.pi * Complex.I * n * u / T)‖ ≤ δ := by
  have : Fact (0 < T) := ⟨hT⟩
  have hcomp : hg_per.lift ∘ ((↑) : ℝ → AddCircle T) = g :=
    funext fun u ↦ Function.Periodic.lift_coe hg_per u
  have hcont_lift : Continuous (hg_per.lift ∘ ((↑) : ℝ → AddCircle T)) := by
    rw [hcomp]; exact hg_cont
  let G : C(AddCircle T, ℂ) := ⟨hg_per.lift, continuous_coinduced_dom.mpr hcont_lift⟩
  have hdense := span_fourier_closure_eq_top (T := T)
  have hmem : G ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure := by
    rw [hdense]; trivial
  obtain ⟨Q, hQ_mem, hQ_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  change Q ∈ Submodule.span ℂ (Set.range (@fourier T)) at hQ_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hQ_mem
  obtain ⟨c, rfl⟩ := hQ_mem
  refine ⟨c, dist G (c.sum fun n a ↦ a • fourier (T := T) n), by simpa [dist_comm] using hQ_dist,
    fun u ↦ ?_⟩
  have heval : ‖G (u : AddCircle T) -
      ((c.sum fun n a ↦ a • fourier (T := T) n) : C(AddCircle T, ℂ)) (u : AddCircle T)‖ ≤
      dist G (c.sum fun n a ↦ a • fourier (T := T) n) := by
    rw [dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (G - c.sum fun n a ↦ a • fourier (T := T) n)
      (u : AddCircle T)
  refine le_trans (le_of_eq (congrArg norm (congrArg₂ (· - ·) ?_ ?_))) heval
  · exact (Function.Periodic.lift_coe hg_per u).symm
  · rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
    congr 1; ext n
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_coe_apply]

/-- **Repaired joint phase-time equidistribution for non-uniform coins**: for any non-uniform coin,
$c_1 \neq 0$, $0 < c_2$, any random variable $L$ with `charFun (P.map L) → 0`, and any
non-resonant parameter tuple (`Irrational (coinPsi c 1 φ₀ θ₀ 0 T₁ / (2 * π))`), the pair
$(\psi_t \bmod 2\pi, \frac{2\pi}{T_1} t L \bmod 2\pi)$ converges in distribution as $t \to \infty$
to $\mathcal{U}[0, 2\pi)^2$. -/
theorem tendstoInDistribution_coinPsi_and_timeMod_of_irrational {c : CoinInertia}
    (hc : c.IsNonUniform) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀)
    (hirr : Irrational (coinPsi c 1 φ₀ θ₀ 0 (coinPeriod c φ₀ θ₀) / (2 * Real.pi)))
    (ψ₀ : ℝ) :
    let T₁ := coinPeriod c φ₀ θ₀
    TendstoInDistribution (fun (t : ℝ) ω (i : Fin 2) ↦
      Real.modPos (2 * Real.pi) (if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t
        else (2 * Real.pi / T₁) * (t * L ω)))
      atTop id (fun _ ↦ P)
      (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)) := by
  intro T₁
  have hT := coinPeriod_pos hc φ₀ hθ₀ hc1 hc2
  set Δψ := coinPsi c 1 φ₀ θ₀ 0 T₁
  let rψ : ℝ → ℝ := fun u ↦ coinPsi c 1 φ₀ θ₀ 0 u - (Δψ / T₁) * u
  have hcont_ψ1 : Continuous (coinPsi c 1 φ₀ θ₀ 0) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0).1.1 s).continuousAt
  have hrψ_cont : Continuous rψ := hcont_ψ1.sub (continuous_const.mul continuous_id)
  have hrψ_per : Function.Periodic rψ T₁ := fun u ↦ by
    dsimp only [rψ]
    rw [coinPsi_add_coinPeriod hc φ₀ hθ₀ hc1 hc2 u]
    change coinPsi c 1 φ₀ θ₀ 0 u + Δψ - Δψ / T₁ * (u + T₁) = _
    have hTne : T₁ ≠ 0 := hT.ne'
    field_simp [hTne]
    ring
  have hψ_decomp : ∀ t ω, coinPsi c (L ω) φ₀ θ₀ ψ₀ t =
      ψ₀ + (Δψ / T₁) * (t * L ω) + rψ (t * L ω) := fun t ω ↦ by
    rw [coinPsi_eq_one_mul (Or.inr hc) (L ω) φ₀ hθ₀ ψ₀ t]
    dsimp only [rψ]
    rw [mul_comm (L ω) t]; ring
  have hY_meas : ∀ t : ℝ, AEMeasurable (fun ω (i : Fin 2) ↦
      if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t else (2 * Real.pi / T₁) * (t * L ω)) P := fun t ↦
    AEMeasurable.of_eval fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        have heq : (fun ω ↦ coinPsi c (L ω) φ₀ θ₀ ψ₀ t) =
            fun ω ↦ ψ₀ + (Δψ / T₁) * (t * L ω) + rψ (t * L ω) := funext (hψ_decomp t)
        rw [heq]
        exact (aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_const.mul hL))).add
          (hrψ_cont.measurable.comp_aemeasurable (aemeasurable_const.mul hL))
      · simp only [Fin.mk_one, Fin.isValue, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
        exact aemeasurable_const.mul (aemeasurable_const.mul hL)
  have hweyl : ∀ m : Fin 2 → ℤ, m ≠ 0 →
      Tendsto (fun t : ℝ ↦ ∫ ω, Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin 2, (m i : ℝ) * ((if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t
          else (2 * Real.pi / T₁) * (t * L ω)) / (2 * Real.pi))) ∂P) atTop (𝓝 0) := by
    intro m hm
    by_cases hm0 : m 0 = 0
    · have hm1 : m 1 ≠ 0 := fun h1 ↦ hm (funext fun i ↦ by fin_cases i <;> assumption)
      have hfreq : 0 < |((m 1 : ℝ) * (2 * Real.pi / T₁))| :=
        abs_pos.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hm1) (div_pos Real.two_pi_pos hT).ne')
      have hchar_abs : Tendsto (charFun (P.map L)) (comap abs atTop) (𝓝 0) :=
        (tendsto_charFun_cocompact_iff_comap_abs (P.map L)).mp hchar
      have hlim : Tendsto (fun t : ℝ ↦ charFun (P.map L) ((m 1 : ℝ) * (2 * Real.pi / T₁) * t))
          atTop (𝓝 0) := by
        refine hchar_abs.comp (tendsto_comap_iff.mpr ?_)
        have hrew : (fun t : ℝ ↦ |(m 1 : ℝ) * (2 * Real.pi / T₁) * t|) =ᶠ[atTop]
            fun t : ℝ ↦ |(m 1 : ℝ) * (2 * Real.pi / T₁)| * t := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [abs_mul, abs_of_nonneg ht]
        exact (tendsto_id.const_mul_atTop hfreq).congr' hrew.symm
      refine hlim.congr fun t ↦ ?_
      rw [charFun_apply_real, integral_map hL (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Fin.sum_univ_two, Fin.isValue, hm0, Int.cast_zero, zero_mul, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), zero_add]
      congr 1; push_cast
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [h2pi]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      let g : ℝ → ℂ := fun u ↦ Complex.exp ((m 0 : ℂ) * rψ u * Complex.I)
      have hg_cont : Continuous g := by
        dsimp only [g]; fun_prop (disch := exact hrψ_cont)
      have hg_per : Function.Periodic g T₁ := fun u ↦ by
        dsimp only [g]; rw [hrψ_per u]
      obtain ⟨c_trig, δ, hδ_lt, hc_approx⟩ :=
        periodic_lift_addCircle_approx hT hg_cont hg_per (half_pos hε)
      have hterm_tendsto : ∀ n ∈ c_trig.support,
          Tendsto (fun t : ℝ ↦ ‖c_trig n‖ * ‖charFun (P.map L)
            ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t)‖) atTop (𝓝 0) := by
        intro n _
        have hfreq_nz : ((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁ ≠ 0 := by
          intro hz
          have hnum : (m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n) = 0 :=
            (div_eq_zero_iff.mp hz).resolve_right hT.ne'
          have hrat : Δψ / (2 * Real.pi) =
              (((-(m 1 : ℚ) - (n : ℚ)) / (m 0 : ℚ) : ℚ) : ℝ) := by
            have hm0R : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
            push_cast
            rw [div_eq_div_iff Real.two_pi_pos.ne' hm0R]
            linarith
          exact hirr ⟨(-(m 1 : ℚ) - (n : ℚ)) / (m 0 : ℚ), hrat.symm⟩
        have hpos : 0 < |((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁| :=
          abs_pos.mpr hfreq_nz
        have hchar_abs : Tendsto (charFun (P.map L)) (comap abs atTop) (𝓝 0) :=
          (tendsto_charFun_cocompact_iff_comap_abs (P.map L)).mp hchar
        have hvan : Tendsto (fun t : ℝ ↦ charFun (P.map L)
            ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t)) atTop (𝓝 0) := by
          refine hchar_abs.comp (tendsto_comap_iff.mpr ?_)
          have hrew : (fun t : ℝ ↦ |(((m 0 : ℝ) * Δψ +
              2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t|) =ᶠ[atTop]
              fun t : ℝ ↦ |((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁| * t := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            rw [abs_mul, abs_of_nonneg ht]
          exact (tendsto_id.const_mul_atTop hpos).congr' hrew.symm
        simpa using (hvan.norm).const_mul ‖c_trig n‖
      have hsum_tendsto : Tendsto (fun t : ℝ ↦ ∑ n ∈ c_trig.support,
          ‖c_trig n‖ * ‖charFun (P.map L)
            ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t)‖) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum c_trig.support hterm_tendsto
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) (ε / 2) (half_pos hε)
      refine ⟨M, fun t ht ↦ ?_⟩
      rw [dist_zero_right]
      let base : Ω → ℂ := fun ω ↦ Complex.exp
        ((m 0 : ℂ) * ψ₀ * Complex.I +
          ((((m 0 : ℝ) * Δψ + 2 * Real.pi * (m 1 : ℝ)) / T₁) * t) * L ω * Complex.I)
      have hbase_norm : ∀ ω, ‖base ω‖ = 1 := fun ω ↦ by
        dsimp only [base]
        have hexp : ((m 0 : ℂ) * ψ₀ * Complex.I +
            ((((m 0 : ℝ) * Δψ + 2 * Real.pi * (m 1 : ℝ)) / T₁) * t) * L ω * Complex.I) =
            ↑((m 0 : ℝ) * ψ₀ +
              (((m 0 : ℝ) * Δψ + 2 * Real.pi * (m 1 : ℝ)) / T₁) * t * L ω) * Complex.I := by
          push_cast; ring
        rw [hexp, Complex.norm_exp_ofReal_mul_I]
      have hbase_meas : Measurable (fun x : ℝ ↦ Complex.exp
          ((m 0 : ℂ) * ψ₀ * Complex.I +
            ((((m 0 : ℝ) * Δψ + 2 * Real.pi * (m 1 : ℝ)) / T₁) * t) * x * Complex.I)) := by
        fun_prop
      have heq_integrand : ∀ ω, Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin 2, (m i : ℝ) * ((if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t
            else (2 * Real.pi / T₁) * (t * L ω)) / (2 * Real.pi))) =
          base ω * g (t * L ω) := fun ω ↦ by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
        rw [hψ_decomp t ω]
        dsimp only [base, g]
        rw [← Complex.exp_add]
        congr 1
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        have hT' : (T₁ : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
        push_cast
        field_simp [h2pi, hT']
        ring
      simp_rw [heq_integrand]
      let approx : Ω → ℂ := fun ω ↦ ∑ n ∈ c_trig.support, c_trig n * (base ω *
        Complex.exp (2 * Real.pi * Complex.I * n * (t * L ω) / T₁))
      have hint1 : Integrable (fun ω ↦ base ω * g (t * L ω)) P :=
        Integrable.of_bound (by
          have ha : AEStronglyMeasurable base P :=
            (hbase_meas.comp_aemeasurable hL).aestronglyMeasurable
          have hb : AEStronglyMeasurable (fun ω ↦ g (t * L ω)) P :=
            (hg_cont.measurable.comp_aemeasurable (aemeasurable_const.mul hL)).aestronglyMeasurable
          exact ha.mul hb) 1 (ae_of_all _ fun ω ↦ by
            have hg_n : ‖g (t * L ω)‖ = 1 := by
              dsimp only [g]
              have harg : (m 0 : ℂ) * rψ (t * L ω) * Complex.I =
                  ↑((m 0 : ℝ) * rψ (t * L ω)) * Complex.I := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hbase_norm ω, hg_n, one_mul])
      have hint_term : ∀ n ∈ c_trig.support, Integrable (fun ω ↦ c_trig n * (base ω *
          Complex.exp (2 * Real.pi * Complex.I * n * (t * L ω) / T₁))) P := fun n _ ↦ by
        refine Integrable.const_mul (Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)) _
        · have ha : AEStronglyMeasurable base P :=
            (hbase_meas.comp_aemeasurable hL).aestronglyMeasurable
          have hc_exp : Measurable (fun x : ℝ ↦
              Complex.exp (2 * Real.pi * Complex.I * n * (t * x) / T₁)) := by fun_prop
          exact ha.mul (hc_exp.comp_aemeasurable hL).aestronglyMeasurable
        · rw [norm_mul, hbase_norm ω, one_mul]
          have harg : 2 * Real.pi * Complex.I * n * (t * L ω) / T₁ =
              ↑(2 * Real.pi * n * (t * L ω) / T₁) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hint2 : Integrable approx P := integrable_finsetSum c_trig.support hint_term
      have hdiff_bound : ∀ ω, ‖base ω * g (t * L ω) - approx ω‖ ≤ δ := fun ω ↦ by
        have hfac : base ω * g (t * L ω) - approx ω =
            base ω * (g (t * L ω) - ∑ n ∈ c_trig.support,
              c_trig n * Complex.exp (2 * Real.pi * Complex.I * n * (t * L ω) / T₁)) := by
          dsimp only [approx]
          rw [mul_sub, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hfac, norm_mul, hbase_norm ω, one_mul]
        simpa only [Complex.ofReal_mul] using hc_approx (t * L ω)
      have htri : ‖∫ ω, base ω * g (t * L ω) ∂P‖ ≤
          ‖∫ ω, (base ω * g (t * L ω) - approx ω) ∂P‖ + ‖∫ ω, approx ω ∂P‖ := by
        have hsum_eq : (∫ ω, base ω * g (t * L ω) ∂P) =
            (∫ ω, (base ω * g (t * L ω) - approx ω) ∂P) + ∫ ω, approx ω ∂P := by
          change (∫ ω, base ω * g (t * L ω) ∂P) =
            (∫ ω, ((fun ω ↦ base ω * g (t * L ω)) - approx) ω ∂P) + ∫ ω, approx ω ∂P
          rw [← integral_add (hint1.sub hint2) hint2]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [Pi.sub_apply]; ring
        rw [hsum_eq]; exact norm_add_le _ _
      have herr_lt : ‖∫ ω, (base ω * g (t * L ω) - approx ω) ∂P‖ < ε / 2 :=
        (norm_integral_le_of_norm_le_const (ae_of_all _ hdiff_bound)).trans_lt (by
          simpa [probReal_univ] using hδ_lt)
      have happrox_lt : ‖∫ ω, approx ω ∂P‖ < ε / 2 := by
        have hsum_int : (∫ ω, approx ω ∂P) = ∑ n ∈ c_trig.support, c_trig n *
            (Complex.exp ((m 0 : ℂ) * ψ₀ * Complex.I) * charFun (P.map L)
              ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t)) := by
          dsimp only [approx]
          rw [integral_finsetSum c_trig.support hint_term]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [integral_const_mul]
          congr 1
          rw [charFun_apply_real, integral_map hL (by fun_prop), ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [base]
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hT' : (T₁ : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
          push_cast; field_simp [hT']; ring
        rw [hsum_int]
        have hle_sum : ‖∑ n ∈ c_trig.support, c_trig n *
            (Complex.exp ((m 0 : ℂ) * ψ₀ * Complex.I) * charFun (P.map L)
              ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t))‖ ≤
            ∑ n ∈ c_trig.support, ‖c_trig n‖ * ‖charFun (P.map L)
              ((((m 0 : ℝ) * Δψ + 2 * Real.pi * ((m 1 : ℝ) + n)) / T₁) * t)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          rw [norm_mul, norm_mul]
          have hexp_n : ‖Complex.exp ((m 0 : ℂ) * ψ₀ * Complex.I)‖ = 1 := by
            have harg : (m 0 : ℂ) * ψ₀ * Complex.I = ↑((m 0 : ℝ) * ψ₀) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [hexp_n, one_mul]
        have hM_t := hM t ht
        rw [dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hM_t
        exact hle_sum.trans_lt hM_t
      linarith [htri, herr_lt, happrox_lt]
  exact tendstoInDistribution_modPos_of_weyl Real.two_pi_pos hY_meas hweyl

end NonUniformPeriodic

end Papers.arxiv_2310_02662
