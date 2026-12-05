module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Cluster Expansion Proof
   That The Stochastic Exponential Of A Brownian Motion Is A Martingale", arXiv:2302.01087 (v1),
   https://arxiv.org/abs/2302.01087v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01087.ClusterExpansion
public import Papers.arxiv_2302_01087.WhiteNoise

import PaperLib.Probability.StochasticCalculus.Novikov
import Mathlib.Probability.Independence.Integration

/-!
# Cluster-Expansion Martingale Proof, Divergent-Energy Collapse, and Power Submartingales

This module formalizes under standard Lean axioms the cluster-expansion martingale theorem,
conditional real-power moment calculus, necessary and sufficient martingale characterization,
divergent-energy collapse in probability, and submartingale/supermartingale power regimes for the
Brownian Doléans–Dade stochastic exponential in `arXiv:2302.01087v1`:

1. **Integrated weighted white-noise cumulant truncation**: evaluates the first, second, and
   higher-order classical and combinatorial diagonal cumulants of `horizonWhiteNoiseL2` and proves
   that its cumulant-generating series `cgfSeriesTerm` truncates after second order to
   `β^2 * energyPhi ψ t / 2`.
2. **Direct cluster-expansion proof of the martingale theorem**: proves directly from the
   Itô–Wiener white-noise representation and the Gaussian MGF–CGF cluster expansion (without
   invoking `Novikov.lean`) the full chain of expectation, raw-moment series, cumulant-series, and
   quadratic-energy cancellation identities, the general conditional `p`-th power identity on `ℱ s`
   for every `p : ℝ`, and the true `(ℱ, P)`-martingale property of
   `hW.stochasticExp (detProcess Ω ψ)`.
3. **Necessary and sufficient martingale criterion, random Novikov sufficient condition, errata
   witnesses, and divergent-energy collapse**: establishes the global equivalence between the
   martingale property of `hW.stochasticExp H` and unit expectation at all finite horizons, derives
   the random-integrand Novikov martingale theorem under integrable `exp(itoQuadVar H t)`, provides
   Wiener-space counterexamples for the global `L²(ℝ)` norm conflation in the source, and proves
   that divergent quadratic energy forces convergence in probability to `0` along clamped
   approximants despite each approximant having unit expectation.
4. **Power moments and submartingale/supermartingale regimes**: defines
   `stochasticExpMoment ψ t p = exp((1 / 2) * p * (p - 1) * energyPhi ψ t)`, proves unconditional
   real-power moment identities for all `p : ℝ` without boundedness restrictions on `energyPhi ψ`,
   establishes the `p ≥ 1` submartingale and `0 ≤ p ≤ 1` supermartingale regimes together with
   monotonicity and strict monotonicity of `stochasticExpMoment`, and proves sharpness on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2302_01087.cumulant_horizonWhiteNoiseL2_one`,
  `Papers.arxiv_2302_01087.cumulant_horizonWhiteNoiseL2_two`,
  `Papers.arxiv_2302_01087.cumulant_horizonWhiteNoiseL2_of_three_le`,
  `Papers.arxiv_2302_01087.diagCumulant_horizonWhiteNoiseL2_of_three_le`,
  `Papers.arxiv_2302_01087.hasSum_cgfSeriesTerm_horizonWhiteNoiseL2`.
* `Papers.arxiv_2302_01087.cluster_expansion_identity_detStochasticExp`,
  `Papers.arxiv_2302_01087.integral_detStochasticExp_eq_one_via_cluster`,
  `Papers.arxiv_2302_01087.integrable_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.integrable_abs_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.condExp_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.condExp_abs_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.martingale_detStochasticExp_via_cluster`.
* `Papers.arxiv_2302_01087.martingale_stochasticExp_iff_forall_integral_eq_one`,
  `Papers.arxiv_2302_01087.martingale_stochasticExp_of_exp_quadVar_integrable`,
  `Papers.arxiv_2302_01087.errata_eq_2_25_exp_norm_sq_ne_exp_half_energyPhi`,
  `Papers.arxiv_2302_01087.errata_eq_2_25_martingale_const_one_not_memLp_nnvolume`,
  `Papers.arxiv_2302_01087.errata_eq_2_26_wiener_extra_factorial_ne_mgf`,
  `Papers.arxiv_2302_01087.tendstoInMeasure_detStochasticExp_zero_of_tendsto_energyPhi`,
  `Papers.arxiv_2302_01087.tendstoInMeasure_clamp_detStochasticExp_zero_of_lintegral_sq_eq_top`,
  `Papers.arxiv_2302_01087.wiener_inv_clamp_detStochasticExp_tendstoInMeasure_zero`.
* `Papers.arxiv_2302_01087.stochasticExpMoment`,
  `Papers.arxiv_2302_01087.integral_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.integral_abs_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.monotone_stochasticExpMoment`,
  `Papers.arxiv_2302_01087.strictMono_stochasticExpMoment`,
  `Papers.arxiv_2302_01087.submartingale_abs_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.submartingale_const_stochasticExpMoment`,
  `Papers.arxiv_2302_01087.supermartingale_abs_rpow_detStochasticExp`,
  `Papers.arxiv_2302_01087.strictAnti_stochasticExpMoment_of_Ioo`,
  `Papers.arxiv_2302_01087.not_submartingale_abs_rpow_detStochasticExp_of_Ioo`.

## Source correspondence

* `arXiv:2302.01087v1`, Section 1, Eqs. (1.5)–(1.8):
  `integral_detStochasticExp_eq_one_via_cluster`, `martingale_detStochasticExp_via_cluster`,
  `martingale_stochasticExp_iff_forall_integral_eq_one`,
  `martingale_stochasticExp_of_exp_quadVar_integrable`.
* `arXiv:2302.01087v1`, Section 2.1, Eqs. (2.5)–(2.6) & Section 2.2, Eqs. (2.30)–(2.32):
  `cumulant_horizonWhiteNoiseL2_one`, `cumulant_horizonWhiteNoiseL2_two`,
  `cumulant_horizonWhiteNoiseL2_of_three_le`, `diagCumulant_horizonWhiteNoiseL2_of_three_le`,
  `hasSum_cgfSeriesTerm_horizonWhiteNoiseL2`.
* `arXiv:2302.01087v1`, Section 2.2, Theorem 2.8, Eqs. (2.24)–(2.33), and line 318:
  `cluster_expansion_identity_detStochasticExp`, `integral_detStochasticExp_eq_one_via_cluster`,
  `condExp_rpow_detStochasticExp`, `martingale_detStochasticExp_via_cluster`,
  `martingale_stochasticExp_iff_forall_integral_eq_one`,
  `errata_eq_2_25_exp_norm_sq_ne_exp_half_energyPhi`,
  `errata_eq_2_25_martingale_const_one_not_memLp_nnvolume`,
  `errata_eq_2_26_wiener_extra_factorial_ne_mgf`,
  `tendstoInMeasure_detStochasticExp_zero_of_tendsto_energyPhi`,
  `tendstoInMeasure_clamp_detStochasticExp_zero_of_lintegral_sq_eq_top`.
* `arXiv:2302.01087v1`, Abstract (line 57) & Section 2.2, Corollary 2.9, Eqs. (2.34)–(2.36)
  (generalized to arbitrary measurable `IsLocallyL2 ψ` without requiring global boundedness of
  `energyPhi ψ`): `stochasticExpMoment`, `integral_rpow_detStochasticExp`,
  `integral_abs_rpow_detStochasticExp`, `monotone_stochasticExpMoment`,
  `strictMono_stochasticExpMoment`, `submartingale_abs_rpow_detStochasticExp`,
  `submartingale_const_stochasticExpMoment`, `supermartingale_abs_rpow_detStochasticExp`,
  `strictAnti_stochasticExpMoment_of_Ioo`, `not_submartingale_abs_rpow_detStochasticExp_of_Ioo`.

## Formalization Notes

* `arXiv:2302.01087v1`, Section 2.1, Definition 2.3, Eq. (2.7) and Section 2.2, Proof of
  Theorem 2.8, Eq. (2.26) (line 262): retaining `1 / m!` alongside the ordered `m`-simplex integral
  divides the `m`-th moment of `horizonWhiteNoiseL2` by `(m!)^2`, yielding a value strictly below
  `1 = E[Z(t)]` on standard Wiener space for `ψ(u) = exp(-u)`
  (`errata_eq_2_26_wiener_extra_factorial_ne_mgf`).
* `arXiv:2302.01087v1`, Section 1, line 86 and Section 2.2, Theorem 2.8, Eq. (2.25): the source
  equates `exp(‖ψ‖_{L^2(ℝ)}^2)` with `exp((1 / 2) ∫_0^t |ψ(u)|^2 du)` and states global `L²`
  integrability as required for the martingale property. Even for smooth, strictly positive
  `ψ(u) = 2 exp(-u) ∈ L²(ℝ≥0)`, `exp(∫_0^∞ ψ(u)^2 du) ≠ exp((1 / 2) ∫_0^1 ψ(u)^2 du)`
  (`errata_eq_2_25_exp_norm_sq_ne_exp_half_energyPhi`), while the constant function `ψ(u) = 1`
  satisfies `IsLocallyL2 ψ` and yields a true martingale `Z(t) = exp(B(t) - t / 2)` with
  `E[Z(t)] = 1` for all `t ≥ 0` despite `ψ ∉ L²(ℝ≥0)` and `∫_0^∞ |ψ(u)|^2 du = ∞`
  (`errata_eq_2_25_martingale_const_one_not_memLp_nnvolume`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2302_01087

/-! ### 1. Integrated Weighted White-Noise Cumulant Truncation -/

section WhiteNoiseCumulantTruncation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The first classical cumulant of finite-horizon integrated weighted white noise vanishes. -/
@[grind =]
theorem cumulant_horizonWhiteNoiseL2_one (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    cumulant (horizonWhiteNoiseL2 hB hψ t) 1 P = 0 :=
  cumulant_of_hasLaw_gaussianReal_one (hasLaw_horizonWhiteNoiseL2 hB hψ t)

/-- The second classical cumulant of finite-horizon integrated weighted white noise equals the
cumulative quadratic energy `energyPhi ψ t`. -/
@[grind =]
theorem cumulant_horizonWhiteNoiseL2_two (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    cumulant (horizonWhiteNoiseL2 hB hψ t) 2 P = energyPhi ψ t := by
  rw [cumulant_of_hasLaw_gaussianReal_two (hasLaw_horizonWhiteNoiseL2 hB hψ t),
    Real.coe_toNNReal _ (energyPhi_nonneg ψ t)]

/-- Every classical cumulant of order `m ≥ 3` of `horizonWhiteNoiseL2 hB hψ t` vanishes. -/
theorem cumulant_horizonWhiteNoiseL2_of_three_le (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) {m : ℕ} (hm : 3 ≤ m) :
    cumulant (horizonWhiteNoiseL2 hB hψ t) m P = 0 :=
  cumulant_of_hasLaw_gaussianReal_of_three_le (hasLaw_horizonWhiteNoiseL2 hB hψ t) hm

/-- Every combinatorial diagonal cumulant `diagCumulant m` of order `m ≥ 3` of
`horizonWhiteNoiseL2 hB hψ t` vanishes. -/
theorem diagCumulant_horizonWhiteNoiseL2_of_three_le (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) {m : ℕ} (hm : 3 ≤ m) :
    diagCumulant m (horizonWhiteNoiseL2 hB hψ t) P = 0 :=
  diagCumulant_eq_zero_of_three_le_of_gaussian (hasLaw_horizonWhiteNoiseL2 hB hψ t) hm

/-- **Cumulant-series quadratic truncation for integrated weighted white noise**: for every
`β : ℝ`, the cumulant-generating power series `cgfSeriesTerm (horizonWhiteNoiseL2 hB hψ t) P β`
sums to `β ^ 2 * energyPhi ψ t / 2`. -/
theorem hasSum_cgfSeriesTerm_horizonWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) (β : ℝ) :
    HasSum (cgfSeriesTerm (horizonWhiteNoiseL2 hB hψ t) P β) (β ^ 2 * energyPhi ψ t / 2) := by
  have h := (hasSum_cgfSeriesTerm_of_gaussian (hasLaw_horizonWhiteNoiseL2 hB hψ t) β).1
  rwa [mul_zero, zero_add, Real.coe_toNNReal _ (energyPhi_nonneg ψ t)] at h

end WhiteNoiseCumulantTruncation

/-! ### 2. Direct Cluster-Expansion Proof of the Martingale Theorem -/

section DirectClusterExpansionMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Full cluster-expansion chain for the deterministic stochastic exponential**: proves directly
from the white-noise representation `detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2` and the
centered Gaussian MGF–CGF cluster expansion `centered_gaussian_cluster_expansion` that:
1. `∫ Z_t dP = exp(-(1 / 2) * energyPhi ψ t) * ∫ exp(horizonWhiteNoiseL2 ...) dP`,
2. `∫ exp(horizonWhiteNoiseL2 ...) dP = ∑' m, (1 / m!) * moment (horizonWhiteNoiseL2 ...) m P`,
3. the raw-moment series equals `exp(∑' m, cgfSeriesTerm (horizonWhiteNoiseL2 ...) P 1 m)`,
4. the exponentiated cumulant series evaluates to `exp((1 / 2) * energyPhi ψ t)`, and
5. the two quadratic-energy exponentials cancel to give `∫ Z_t dP = 1`. -/
theorem cluster_expansion_identity_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    ((∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P) =
        Real.exp (-(1 / 2) * energyPhi ψ t) *
          ∫ ω, Real.exp (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t ω) ∂P) ∧
      ((∫ ω, Real.exp (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t ω) ∂P) =
        ∑' m : ℕ, (1 / (m.factorial : ℝ)) *
          moment (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t) m P) ∧
      ((∑' m : ℕ, (1 / (m.factorial : ℝ)) *
          moment (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t) m P) =
        Real.exp
          (∑' m : ℕ, cgfSeriesTerm (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t) P 1 m)) ∧
      (Real.exp
          (∑' m : ℕ, cgfSeriesTerm (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t) P 1 m) =
        Real.exp ((1 / 2) * energyPhi ψ t)) ∧
      (∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P) = 1 := by
  let X := horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hX := hasLaw_horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hae : hW.stochasticExp (detProcess Ω ψ) t =ᵐ[P]
      fun ω ↦ Real.exp (-(1 / 2) * energyPhi ψ t) * Real.exp (X ω) := by
    filter_upwards [detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2 hW hc hψm hψ t] with ω hω
    rw [hω, ← Real.exp_add]; congr 1; ring
  have hstep1 : (∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P) =
      Real.exp (-(1 / 2) * energyPhi ψ t) * ∫ ω, Real.exp (X ω) ∂P := by
    rw [integral_congr_ae hae, integral_const_mul]
  obtain ⟨hIM, hMC, hCE⟩ := centered_gaussian_cluster_expansion hX
  rw [Real.coe_toNNReal _ (energyPhi_nonneg ψ t)] at hCE
  have hunit : (∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P) = 1 := by
    rw [hstep1, hIM, hMC, hCE, ← Real.exp_add]
    have hzero : -(1 / 2 : ℝ) * energyPhi ψ t + 1 / 2 * energyPhi ψ t = 0 := by ring
    rw [hzero, Real.exp_zero]
  exact ⟨hstep1, hIM, hMC, hCE, hunit⟩

/-- **Unit expectation of the deterministic stochastic exponential via cluster expansion**: for
every measurable `IsLocallyL2` integrand `ψ` and horizon `t : ℝ≥0`,
`∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P = 1`. -/
theorem integral_detStochasticExp_eq_one_via_cluster
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    ∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P = 1 :=
  (cluster_expansion_identity_detStochasticExp hW hc hψm hψ t).2.2.2.2

private lemma integrable_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (β : ℝ) :
    Integrable (fun ω ↦ Real.exp (β * X ω)) P := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (β * x)) (P.map X) :=
    hX.map_eq ▸ integrable_exp_mul_gaussianReal β
  exact (integrable_map_measure hint.aestronglyMeasurable hX.aemeasurable).mp hint

/-- Every real power `(Z_t)^p` (`p : ℝ`) of `hW.stochasticExp (detProcess Ω ψ) t` is integrable
under `P`. -/
theorem integrable_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) (p : ℝ) :
    Integrable (fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p) P := by
  let X := horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hX := hasLaw_horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hae : (fun ω ↦ Real.exp (-(1 / 2) * p * energyPhi ψ t) * Real.exp (p * X ω)) =ᵐ[P]
      fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p := by
    filter_upwards [detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2 hW hc hψm hψ t] with ω hω
    rw [hω, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  exact ((integrable_exp_mul_of_hasLaw_gaussianReal hX p).const_mul _).congr hae

/-- Every absolute real power `|Z_t|^p` (`p : ℝ`) of `hW.stochasticExp (detProcess Ω ψ) t` is
integrable under `P`. -/
theorem integrable_abs_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) (p : ℝ) :
    Integrable (fun ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) P := by
  have heq : (fun ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) =
      fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p := by
    ext ω; rw [abs_of_nonneg (hW.stochasticExp_nonneg _ t ω)]
  rw [heq]
  exact integrable_rpow_detStochasticExp hW hc hψm hψ t p

/-- **Conditional real-power expectation identity via cluster expansion**: for `s ≤ t` and every
exponent `p : ℝ`, `(Z_t)^p` is `P`-integrable and its conditional expectation given `ℱ s` equals
`exp((1 / 2) * p * (p - 1) * (energyPhi ψ t - energyPhi ψ s)) * (Z_s)^p` almost surely, proved
directly from the multiplicative increment decomposition, independent Gaussian increments, and
`gaussian_cluster_expansion_mgf_eq_exp_cgf`. -/
theorem condExp_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {s t : ℝ≥0} (hst : s ≤ t)
    (p : ℝ) :
    Integrable (fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p) P ∧
      (P[fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p | ℱ s] =ᵐ[P]
        fun ω ↦ Real.exp ((1 / 2) * p * (p - 1) * (energyPhi ψ t - energyPhi ψ s)) *
          (hW.stochasticExp (detProcess Ω ψ) s ω) ^ p) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z := hW.stochasticExp (detProcess Ω ψ)
  let ΔI : Ω → ℝ := fun ω ↦
    hW.localItoIntegral (detProcess Ω ψ) t ω - hW.localItoIntegral (detProcess Ω ψ) s ω
  let Δφ : ℝ := energyPhi ψ t - energyPhi ψ s
  let c : ℝ := Real.exp ((1 / 2) * p * (p - 1) * Δφ)
  let V : Ω → ℝ := fun ω ↦ Real.exp (-(1 / 2) * p * Δφ) * Real.exp (p * ΔI ω)
  have hint_t := integrable_rpow_detStochasticExp hW hc hψm hψ t p
  have hint_s := integrable_rpow_detStochasticExp hW hc hψm hψ s p
  have hLawΔ := hasLaw_localItoIntegral_detProcess_sub hW hc hψm hψ hst
  have hΔφ_nn : 0 ≤ Δφ := sub_nonneg.mpr (monotone_energyPhi hψ hst)
  have hint_V_val : ∫ ω, V ω ∂P = c := by
    dsimp only [V, c]
    rw [integral_const_mul, (gaussian_cluster_expansion_mgf_eq_exp_cgf hLawΔ p).2.2,
      Real.coe_toNNReal _ hΔφ_nn, ← Real.exp_add]
    congr 1; ring
  have hZs_sm : StronglyMeasurable[ℱ s] (fun ω ↦ (Z s ω) ^ p) :=
    (((hW.stronglyAdapted_stochasticExp (isStronglyPredictable_detProcess hψm) s).measurable
      |>.pow_const p)).stronglyMeasurable
  have hV_aesm : AEStronglyMeasurable V P :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
      |>.comp_aemeasurable hLawΔ.aemeasurable |>.aestronglyMeasurable
  have hmul_ae : (fun ω ↦ (Z t ω) ^ p) =ᵐ[P] fun ω ↦ (Z s ω) ^ p * V ω := by
    filter_upwards [detStochasticExp_eq_mul_incr_ae hW ψ s t] with ω hω
    dsimp only [Z]
    rw [hω, Real.mul_rpow (hW.stochasticExp_nonneg _ s ω) (Real.exp_pos _).le]
    congr 1
    dsimp only [V, ΔI, Δφ]
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  refine ⟨hint_t, ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hint_t
    (fun _ _ _ ↦ (hint_s.const_mul c).integrableOn) (fun A hA _ ↦ ?_)
    (hZs_sm.const_mul c).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := ℱ.le s A hA
  let U : Ω → ℝ := A.indicator (fun ω ↦ (Z s ω) ^ p)
  have hU_meas : Measurable[ℱ s] U := hZs_sm.measurable.indicator hA
  let g_inc : ℝ → ℝ := fun y ↦ Real.exp (-(1 / 2) * p * Δφ) * Real.exp (p * y)
  have hg_meas : Measurable g_inc := by fun_prop
  have hind : IndepFun U V P :=
    (indepFun_localItoIntegral_detProcess_sub hW hc hψm hψ hst hU_meas).comp measurable_id hg_meas
  have hind_ae : A.indicator (fun ω ↦ (Z t ω) ^ p) =ᵐ[P] fun ω ↦ U ω * V ω := by
    filter_upwards [hmul_ae] with ω hω
    by_cases hωA : ω ∈ A
    · simp only [U, indicator_of_mem hωA, hω]
    · simp only [U, indicator_of_notMem hωA, zero_mul]
  calc ∫ ω in A, c * (Z s ω) ^ p ∂P
      = c * ∫ ω in A, (Z s ω) ^ p ∂P := integral_const_mul c _
    _ = (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) := by
        rw [integral_indicator hAm, hint_V_val, mul_comm]
    _ = ∫ ω, U ω * V ω ∂P :=
        (hind.integral_fun_mul_eq_mul_integral
          (hU_meas.mono (ℱ.le s) le_rfl).aestronglyMeasurable hV_aesm).symm
    _ = ∫ ω, A.indicator (fun ω' ↦ (Z t ω') ^ p) ω ∂P := integral_congr_ae hind_ae.symm
    _ = ∫ ω in A, (Z t ω) ^ p ∂P := integral_indicator hAm

/-- Absolute-value form of `condExp_rpow_detStochasticExp` for `s ≤ t` and every `p : ℝ`. -/
theorem condExp_abs_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {s t : ℝ≥0} (hst : s ≤ t)
    (p : ℝ) :
    Integrable (fun ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) P ∧
      (P[fun ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p | ℱ s] =ᵐ[P]
        fun ω ↦ Real.exp ((1 / 2) * p * (p - 1) * (energyPhi ψ t - energyPhi ψ s)) *
          |hW.stochasticExp (detProcess Ω ψ) s ω| ^ p) := by
  have habs (u : ℝ≥0) (ω : Ω) :
      |hW.stochasticExp (detProcess Ω ψ) u ω| ^ p =
        (hW.stochasticExp (detProcess Ω ψ) u ω) ^ p := by
    rw [abs_of_nonneg (hW.stochasticExp_nonneg _ u ω)]
  simp_rw [habs]
  exact condExp_rpow_detStochasticExp hW hc hψm hψ hst p

/-- **Cluster-expansion martingale theorem**: for every measurable `IsLocallyL2` integrand `ψ`,
`hW.stochasticExp (detProcess Ω ψ)` is a true `(ℱ, P)`-martingale, deduced directly from
`condExp_rpow_detStochasticExp` at `p = 1` via the Gaussian cluster expansion. -/
theorem martingale_detStochasticExp_via_cluster
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) :
    Martingale (hW.stochasticExp (detProcess Ω ψ)) ℱ P := by
  refine ⟨hW.stronglyAdapted_stochasticExp (isStronglyPredictable_detProcess hψm),
    fun s t hst ↦ ?_⟩
  have h1 := (condExp_rpow_detStochasticExp hW hc hψm hψ hst 1).2
  simpa only [Real.rpow_one, sub_self, mul_zero, zero_mul, Real.exp_zero, one_mul] using h1

end DirectClusterExpansionMartingale

/-! ### 3. Necessary & Sufficient Martingale Criterion, Random Novikov, Errata, and Collapse -/

section MartingaleCharacterizationAndCollapse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Necessary and sufficient true-martingale characterization**: for any locally
Brownian-integrable predictable process `H`, `hW.stochasticExp H` is a global `(ℱ, P)`-martingale
if and only if `∫ ω, hW.stochasticExp H t ω ∂P = 1` for every finite horizon `t : ℝ≥0`. -/
theorem martingale_stochasticExp_iff_forall_integral_eq_one
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    Martingale (hW.stochasticExp H) ℱ P ↔
      ∀ t : ℝ≥0, ∫ ω, hW.stochasticExp H t ω ∂P = 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  constructor
  · intro hmart t
    have h0 := hmart.setIntegral_eq (i := 0) (j := t) bot_le MeasurableSet.univ
    simp only [setIntegral_univ] at h0
    rw [← h0, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]; simp
  · intro h1
    refine ⟨hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable, fun s t hst ↦ ?_⟩
    have hm :=
      ((hW.martingale_stochasticExp_min_iff_integral_eq_one hc hH t).mpr (h1 t)).condExp_ae_eq hst
    simpa only [min_self, min_eq_left hst] using hm

/-- **Random-process exponential quadratic-variation martingale theorem**: if a locally
Brownian-integrable process `H` satisfies `Integrable (fun ω ↦ exp (itoQuadVar H t ω)) P` for all
`t : ℝ≥0`, then Novikov's half-energy integrability condition holds at every horizon, and
`hW.stochasticExp H` is a true `(ℱ, P)`-martingale with unit expectation at all `t : ℝ≥0`. -/
theorem martingale_stochasticExp_of_exp_quadVar_integrable
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hExp : ∀ t : ℝ≥0, Integrable (fun ω ↦ Real.exp (itoQuadVar H t ω)) P) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H t ω)) P) ∧
      Martingale (hW.stochasticExp H) ℱ P ∧
      ∀ t : ℝ≥0, ∫ ω, hW.stochasticExp H t ω ∂P = 1 := by
  have hNov (t : ℝ≥0) : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H t ω)) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H t ω)) P :=
      Real.continuous_exp.comp_aestronglyMeasurable
        ((((isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted t).mono
          (ℱ.le t)).aestronglyMeasurable.const_mul (1 / 2))
    refine (hExp t).mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [itoQuadVar_nonneg H t ω]
  exact ⟨hNov, hW.martingale_stochasticExp_of_novikov hc hH hNov,
    fun t ↦ hW.integral_stochasticExp_eq_one_of_novikov hc hH (hNov t)⟩

/-- Concrete counterexample for `README.md#formalization-notes` on the conflation of
`exp(‖ψ‖_{L^2(ℝ)}^2)` with
`exp((1 / 2) * energyPhi ψ t)`: for the smooth, strictly positive, globally `L²(ℝ≥0)` function
`ψ(u) = 2 * exp(-u)`, `exp(∫ u, (ψ u)^2 ∂nnvolume) ≠ exp((1 / 2) * energyPhi ψ 1)`. -/
theorem errata_eq_2_25_exp_norm_sq_ne_exp_half_energyPhi :
    let ψ : ℝ≥0 → ℝ := fun u ↦ 2 * Real.exp (-(u : ℝ))
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧
      Real.exp (∫ u, (ψ u) ^ 2 ∂nnvolume) ≠ Real.exp ((1 / 2) * energyPhi ψ 1) := by
  intro ψ
  obtain ⟨hcont, hpos, hmem, -, -⟩ := errata_lemma_2_6_missing_sq_counterexample
  have hmono := strictMono_energyPhi_of_continuous_pos hcont hpos
  have hphi1_pos : 0 < energyPhi ψ 1 := by
    simpa only [energyPhi_zero] using hmono (by norm_num : (0 : ℝ≥0) < 1)
  have hphi2_le : energyPhi ψ 2 ≤ ∫ u, (ψ u) ^ 2 ∂nnvolume := by
    rw [energyPhi_def]
    exact setIntegral_le_integral hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  have hlt : (1 / 2) * energyPhi ψ 1 < ∫ u, (ψ u) ^ 2 ∂nnvolume := by
    linarith [hmono (by norm_num : (1 : ℝ≥0) < 2)]
  exact ⟨hcont, hpos, hmem, Real.exp_injective.ne hlt.ne'⟩

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` showing that global
`L²(ℝ≥0)` membership
is not required for `stochasticExp (detProcess Ω ψ)` to be a true martingale: on
`stdWienerInfinitePi` driven by `gluedWienerProcess` with constant integrand `ψ(u) = 1`,
`IsLocallyL2 ψ` holds and `stochasticExp (detProcess Ω ψ)` is a true martingale with unit
expectation at every time `t`, whereas `ψ ∉ L²(ℝ≥0, nnvolume)` and
`∫⁻ u, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤`. -/
theorem errata_eq_2_25_martingale_const_one_not_memLp_nnvolume :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun _ ↦ 1
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ IsLocallyL2 ψ ∧
      Martingale (hW.stochasticExp (detProcess Ω ψ)) ℱ stdWienerInfinitePi ∧
      (∀ t, ∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂stdWienerInfinitePi = 1) ∧
      ¬ MemLp ψ 2 nnvolume ∧
      (∫⁻ u, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤) := by
  intro Ω hmeas ℱ hW ψ
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hlint : ∫⁻ u, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤ := by
    have huniv : nnvolume (Set.univ : Set ℝ≥0) = ⊤ := by
      simpa using nnvolume_setOf_coe_le ⊤
    simp [ψ, huniv]
  have hnot_mem : ¬ MemLp ψ 2 nnvolume := fun hm ↦ by
    have he : eLpNorm ψ 2 nnvolume < ⊤ := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat] at he
    have hcongr : (∫⁻ u, ‖ψ u‖ₑ ^ (2 : ℝ) ∂nnvolume) = ⊤ := by
      simpa only [ENNReal.rpow_two] using hlint
    rw [hcongr, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl ⊤ he
  exact ⟨continuous_const, fun _ ↦ zero_lt_one, .const 1,
    martingale_detStochasticExp_via_cluster hW hc measurable_const (.const 1),
    integral_detStochasticExp_eq_one_via_cluster hW hc measurable_const (.const 1),
    hnot_mem, hlint⟩

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` on the extra `1 / m!`
prefactor in the
simplex-expanded moment series (Eq. (2.7) and Theorem 2.8, Eq. (2.26)): on `stdWienerInfinitePi`
driven by `gluedWienerProcess` with smooth, strictly positive `ψ(u) = exp(-u) ∈ L²(ℝ≥0, nnvolume)`
and `X = horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ 1` at `t = 1`, dividing `moment X m` by
`(m!)^2` yields a summable series strictly less than `mgf X stdWienerInfinitePi 1`, so multiplying
by `exp(-(1 / 2) * energyPhi ψ 1)` is strictly less than `1 = ∫ Z(1)`. -/
theorem errata_eq_2_26_wiener_extra_factorial_ne_mgf :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas := fun t : ℝ≥0 ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    let hψ : IsLocallyL2 ψ := .of_continuous (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    let X := horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ 1
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧
      Summable (fun m : ℕ ↦ (1 / ((m.factorial : ℝ) ^ 2)) * moment X m stdWienerInfinitePi) ∧
      (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m stdWienerInfinitePi) <
        mgf X stdWienerInfinitePi 1 ∧
      Real.exp (-(1 / 2) * energyPhi ψ 1) *
          (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m stdWienerInfinitePi) ≠
        ∫ ω, hW.stochasticExp (detProcess Ω ψ) 1 ω ∂stdWienerInfinitePi := by
  intro Ω hmeas hW ψ hψ X
  obtain ⟨hcont, hpos, hmem, -, -⟩ := errata_eq_1_2_stochasticExp_zero_ne_zero
  have hphi_pos : 0 < energyPhi ψ 1 := by
    simpa only [energyPhi_zero] using
      strictMono_energyPhi_of_continuous_pos hcont hpos (by norm_num : (0 : ℝ≥0) < 1)
  have hv_ne : (energyPhi ψ 1).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hphi_pos).ne'
  obtain ⟨hsum, hlt, -, hmgf⟩ := errata_eq_2_7_gaussian_extra_factorial_ne_mgf
    (hasLaw_horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ 1) hv_ne
  have hZ1 : ∫ ω, hW.stochasticExp (detProcess Ω ψ) 1 ω ∂stdWienerInfinitePi = 1 :=
    integral_detStochasticExp_eq_one_via_cluster hW (.of_forall continuous_gluedWienerProcess)
      hcont.measurable hψ 1
  have hprod_lt : Real.exp (-(1 / 2) * energyPhi ψ 1) *
      (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m stdWienerInfinitePi) < 1 := by
    calc Real.exp (-(1 / 2) * energyPhi ψ 1) *
          (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m stdWienerInfinitePi)
        < Real.exp (-(1 / 2) * energyPhi ψ 1) * mgf X stdWienerInfinitePi 1 :=
          mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
      _ = 1 := by
          rw [hmgf, Real.coe_toNNReal _ hphi_pos.le, ← Real.exp_add]
          have hzero : -(1 / 2 : ℝ) * energyPhi ψ 1 + 1 / 2 * energyPhi ψ 1 = 0 := by ring
          rw [hzero, Real.exp_zero]
  exact ⟨hcont, hpos, hmem, hsum, hlt, hZ1 ▸ hprod_lt.ne⟩

/-- **Divergent-energy collapse in probability**: if a sequence of measurable `IsLocallyL2`
integrands `ψ_seq n` and horizons `t_seq n` satisfies
`Tendsto (fun n ↦ energyPhi (ψ_seq n) (t_seq n)) atTop atTop`, then
`hW.stochasticExp (detProcess Ω (ψ_seq n)) (t_seq n)` converges in `P`-measure to `0` as
`n → ∞` (despite having expectation `1` at every stage `n`). -/
theorem tendstoInMeasure_detStochasticExp_zero_of_tendsto_energyPhi
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ_seq : ℕ → ℝ≥0 → ℝ} (hψm : ∀ n, Measurable (ψ_seq n))
    (hψ : ∀ n, IsLocallyL2 (ψ_seq n)) {t_seq : ℕ → ℝ≥0}
    (hdiv : Tendsto (fun n ↦ energyPhi (ψ_seq n) (t_seq n)) atTop atTop) :
    TendstoInMeasure P
      (fun n ω ↦ hW.stochasticExp (detProcess Ω (ψ_seq n)) (t_seq n) ω) atTop 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z (n : ℕ) : Ω → ℝ := hW.stochasticExp (detProcess Ω (ψ_seq n)) (t_seq n)
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal (1 / 2)) hp_pos.ne' ?_
  have hrew (n : ℕ) : eLpNorm ((fun ω ↦ Z n ω) - 0) (ENNReal.ofReal (1 / 2)) P =
      (ENNReal.ofReal (Real.exp (-(1 / 8) * energyPhi (ψ_seq n) (t_seq n)))) ^ (2 : ℝ) := by
    have haesm : AEStronglyMeasurable (Z n) P :=
      ((hW.stronglyAdapted_stochasticExp (isStronglyPredictable_detProcess (hψm n))
        (t_seq n)).mono (ℱ.le (t_seq n))).aestronglyMeasurable
    rw [sub_zero]
    change eLpNorm (Z n) (ENNReal.ofReal (1 / 2)) P = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' ENNReal.ofReal_ne_top haesm,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    congr 1
    have hint_half := integrable_rpow_detStochasticExp hW hc (hψm n) (hψ n) (t_seq n) (1 / 2)
    have hval_half : ∫ ω, (Z n ω) ^ (1 / 2 : ℝ) ∂P =
        Real.exp (-(1 / 8) * energyPhi (ψ_seq n) (t_seq n)) := by
      let X := horizonWhiteNoiseL2 hW.toIsPreBrownianReal (hψ n) (t_seq n)
      have hX := hasLaw_horizonWhiteNoiseL2 hW.toIsPreBrownianReal (hψ n) (t_seq n)
      have hae : (fun ω ↦ (Z n ω) ^ (1 / 2 : ℝ)) =ᵐ[P]
          fun ω ↦ Real.exp (-(1 / 4) * energyPhi (ψ_seq n) (t_seq n)) *
            Real.exp ((1 / 2 : ℝ) * X ω) := by
        filter_upwards [detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2 hW hc (hψm n) (hψ n)
          (t_seq n)] with ω hω
        dsimp only [Z]
        rw [hω, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      rw [integral_congr_ae hae, integral_const_mul,
        (gaussian_cluster_expansion_mgf_eq_exp_cgf hX (1 / 2)).2.2,
        Real.coe_toNNReal _ (energyPhi_nonneg _ _), ← Real.exp_add]
      congr 1; ring
    rw [lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg _ _ _),
          ENNReal.ofReal_rpow_of_pos (hW.stochasticExp_pos _ _ _)],
      ← ofReal_integral_eq_lintegral_ofReal hint_half
        (.of_forall fun ω ↦ Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) _),
      hval_half]
  refine (tendsto_congr hrew).mpr ?_
  have hexp_lim : Tendsto (fun n ↦ Real.exp (-(1 / 8) * energyPhi (ψ_seq n) (t_seq n)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hdiv)
  have hof_lim : Tendsto
      (fun n ↦ ENNReal.ofReal (Real.exp (-(1 / 8) * energyPhi (ψ_seq n) (t_seq n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hexp_lim
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos two_pos] using
    ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp hof_lim

private lemma abs_clamp_eq_min_abs {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    |max (-K) (min K x)| = min K |x| := by
  rcases le_or_gt K x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hK,
      abs_of_nonneg (hK.trans h1), min_eq_left h1]
  · rw [min_eq_right h1.le]
    rcases le_or_gt x (-K) with h2 | h2
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hK, abs_of_nonpos (by linarith),
        min_eq_left (by linarith)]
    · rw [max_eq_right h2.le, min_eq_right (abs_le.mpr ⟨h2.le, h1.le⟩)]

/-- **Clamped divergent-energy collapse at a singular finite horizon**: if a measurable function
`ψ : ℝ≥0 → ℝ` has infinite quadratic energy `∫⁻ u in Ioc 0 T, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤` on `(0, T]`,
then its symmetric truncations `ψ_clamp n u = max (-n) (min n (ψ u))` are measurable `IsLocallyL2`
integrands whose stochastic exponentials satisfy `∫ Z_n(T) dP = 1` for every `n`, while
`energyPhi (ψ_clamp n) T → ∞` and `Z_n(T) → 0` in `P`-measure. -/
theorem tendstoInMeasure_clamp_detStochasticExp_zero_of_lintegral_sq_eq_top
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) {T : ℝ≥0}
    (htop : ∫⁻ u in Ioc 0 T, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤) :
    let ψ_clamp : ℕ → ℝ≥0 → ℝ := fun n u ↦ max (-(n : ℝ)) (min (n : ℝ) (ψ u))
    (∀ n, Measurable (ψ_clamp n)) ∧
      (∀ n, IsLocallyL2 (ψ_clamp n)) ∧
      (∀ n, ∫ ω, hW.stochasticExp (detProcess Ω (ψ_clamp n)) T ω ∂P = 1) ∧
      Tendsto (fun n ↦ energyPhi (ψ_clamp n) T) atTop atTop ∧
      TendstoInMeasure P
        (fun n ω ↦ hW.stochasticExp (detProcess Ω (ψ_clamp n)) T ω) atTop 0 := by
  intro ψ_clamp
  have hcm (n : ℕ) : Measurable (ψ_clamp n) :=
    measurable_const.sup (measurable_const.inf hψm)
  have hc_abs (n : ℕ) (u : ℝ≥0) : |ψ_clamp n u| = min (n : ℝ) |ψ u| :=
    abs_clamp_eq_min_abs (Nat.cast_nonneg n) (ψ u)
  have hcl2 (n : ℕ) : IsLocallyL2 (ψ_clamp n) := isLocallyL2_iff.mpr fun t ↦
    MemLp.of_bound (hcm n).aestronglyMeasurable (n : ℝ) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, hc_abs n u]; exact min_le_left _ _)
  have hmono_enorm (u : ℝ≥0) : Monotone (fun n : ℕ ↦ ‖ψ_clamp n u‖ₑ ^ 2) := fun m n hmn ↦ by
    refine pow_le_pow_left' ?_ 2
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, hc_abs m u, hc_abs n u]
    exact ENNReal.ofReal_le_ofReal (min_le_min_right |ψ u| (Nat.cast_le.mpr hmn))
  have hiSup_pt (u : ℝ≥0) : (⨆ n : ℕ, ‖ψ_clamp n u‖ₑ ^ 2) = ‖ψ u‖ₑ ^ 2 := by
    refine le_antisymm (iSup_le fun n ↦ pow_le_pow_left' ?_ 2) ?_
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, hc_abs n u]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |ψ u|
      refine le_iSup_of_le N ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, hc_abs N u, min_eq_right hN]
  have hiSup_lint : (⨆ n : ℕ, ENNReal.ofReal (energyPhi (ψ_clamp n) T)) = ⊤ := by
    have hrew (n : ℕ) : ENNReal.ofReal (energyPhi (ψ_clamp n) T) =
        ∫⁻ u in Ioc 0 T, ‖ψ_clamp n u‖ₑ ^ 2 ∂nnvolume := by
      rw [energyPhi_def,
        ofReal_integral_eq_lintegral_ofReal ((hcl2 n).integrableOn_sq T)
          (.of_forall fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
    simp_rw [hrew]
    rw [← lintegral_iSup (fun n ↦ (hcm n).eNorm.pow_const 2) fun m n hmn u ↦ hmono_enorm u hmn]
    simpa only [hiSup_pt] using htop
  have hmono_phi : Monotone (fun n : ℕ ↦ energyPhi (ψ_clamp n) T) := fun m n hmn ↦ by
    dsimp only; rw [energyPhi_def, energyPhi_def]
    refine setIntegral_mono_on ((hcl2 m).integrableOn_sq T) ((hcl2 n).integrableOn_sq T)
      measurableSet_Ioc fun u _ ↦ ?_
    rw [← sq_abs (ψ_clamp m u), ← sq_abs (ψ_clamp n u), hc_abs m u, hc_abs n u]
    exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg m) (abs_nonneg _))
      (min_le_min_right |ψ u| (Nat.cast_le.mpr hmn)) 2
  have hdiv : Tendsto (fun n ↦ energyPhi (ψ_clamp n) T) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    let b' : ℝ := max b 0
    have hb'_lt : ENNReal.ofReal b' < ⨆ n : ℕ, ENNReal.ofReal (energyPhi (ψ_clamp n) T) := by
      rw [hiSup_lint]; exact ENNReal.ofReal_lt_top
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hb'_lt
    have hlt_real : b' < energyPhi (ψ_clamp N) T :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right b 0)).mp hN
    exact eventually_atTop.mpr ⟨N, fun n hn ↦
      ((le_max_left b 0).trans hlt_real.le).trans (hmono_phi hn)⟩
  exact ⟨hcm, hcl2,
    fun n ↦ integral_detStochasticExp_eq_one_via_cluster hW hc (hcm n) (hcl2 n) T,
    hdiv, tendstoInMeasure_detStochasticExp_zero_of_tendsto_energyPhi hW hc hcm hcl2 hdiv⟩

/-- Domain-authentic Wiener-space witness for divergent-energy collapse: on `stdWienerInfinitePi`
driven by `gluedWienerProcess`, the singular measurable integrand `ψ(u) = (u : ℝ)⁻¹` has
`∫⁻ u in Ioc 0 1, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤`, so its clamped stochastic exponentials at `T = 1`
each have expectation `1` yet converge in probability to `0`. -/
theorem wiener_inv_clamp_detStochasticExp_tendstoInMeasure_zero :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ (u : ℝ)⁻¹
    let ψ_clamp : ℕ → ℝ≥0 → ℝ := fun n u ↦ max (-(n : ℝ)) (min (n : ℝ) (ψ u))
    (∫⁻ u in Ioc 0 1, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤) ∧
      (∀ n, ∫ ω, hW.stochasticExp (detProcess Ω (ψ_clamp n)) 1 ω ∂stdWienerInfinitePi = 1) ∧
      TendstoInMeasure stdWienerInfinitePi
        (fun n ω ↦ hW.stochasticExp (detProcess Ω (ψ_clamp n)) 1 ω) atTop 0 := by
  intro Ω hmeas ℱ hW ψ ψ_clamp
  have hψm : Measurable ψ := NNReal.continuous_coe.measurable.inv
  have htop : ∫⁻ u in Ioc 0 1, ‖ψ u‖ₑ ^ 2 ∂nnvolume = ⊤ := by
    have hlim_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0) : ℝ≥0∞) / 2) atTop (𝓝 ⊤) := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) / 2) atTop (𝓝 ⊤) := by
        simpa only [Function.comp_def, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] using
          ENNReal.Tendsto.div_const
            (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)) (Or.inr two_ne_zero)
      exact hnat.congr fun n ↦ by push_cast; rfl
    refine eq_top_iff.mpr (le_of_tendsto_of_tendsto' hlim_top tendsto_const_nhds fun n ↦ ?_)
    let a : ℝ≥0 := (2 * (n + 1 : ℝ≥0))⁻¹
    let b : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹
    have hn_pos : (0 : ℝ≥0) < n + 1 := by positivity
    have ha_pos : 0 < a := inv_pos.mpr (mul_pos two_pos hn_pos)
    have hb_le1 : b ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 n)
    have hsub : Ioc a b ⊆ Ioc 0 1 := fun u hu ↦ ⟨ha_pos.trans hu.1, hu.2.trans hb_le1⟩
    have hba : b - a = a := by
      apply NNReal.eq
      have hab : a ≤ b := inv_anti₀ hn_pos (le_mul_of_one_le_left hn_pos.le one_le_two)
      rw [NNReal.coe_sub hab]; dsimp only [a, b]; push_cast
      have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    calc ((n + 1 : ℝ≥0) : ℝ≥0∞) / 2
        = ((n + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * (a : ℝ≥0∞) := by
          have ha_nn : ((n + 1 : ℝ≥0) ^ 2 * a : ℝ≥0) = (n + 1 : ℝ≥0) / 2 := by
            apply NNReal.eq; dsimp only [a]; push_cast
            have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
          rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ha_nn, ENNReal.coe_div two_ne_zero,
            ENNReal.coe_ofNat]
      _ = ∫⁻ _ in Ioc a b, ((n + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂nnvolume := by
          rw [setLIntegral_const, nnvolume_Ioc, hba]
      _ ≤ ∫⁻ u in Ioc a b, ‖ψ u‖ₑ ^ 2 ∂nnvolume := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ pow_le_pow_left' ?_ 2
          have hu_pos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr (ha_pos.trans hu.1)
          have hub : (u : ℝ) ≤ ((n + 1 : ℝ≥0) : ℝ)⁻¹ := by
            simpa only [b, NNReal.coe_inv] using NNReal.coe_le_coe.mpr hu.2
          have hle_inv : ((n + 1 : ℝ≥0) : ℝ) ≤ (u : ℝ)⁻¹ :=
            (le_inv_comm₀ (by positivity) hu_pos).mpr hub
          rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr u.coe_nonneg), ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hle_inv
      _ ≤ ∫⁻ u in Ioc 0 1, ‖ψ u‖ₑ ^ 2 ∂nnvolume := lintegral_mono_set hsub
  obtain ⟨-, -, h1, -, hconv⟩ :=
    tendstoInMeasure_clamp_detStochasticExp_zero_of_lintegral_sq_eq_top hW
      (.of_forall continuous_gluedWienerProcess) hψm htop
  exact ⟨htop, h1, hconv⟩

end MartingaleCharacterizationAndCollapse

/-! ### 4. Power Moments `M(t, p)` and Submartingale / Supermartingale Regimes -/

section PowerMomentsAndSubmartingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Closed-form real-power moment `M(t, p) = exp((1 / 2) * p * (p - 1) * energyPhi ψ t)` of the
deterministic Brownian stochastic exponential at horizon `t` and exponent `p : ℝ`. -/
def stochasticExpMoment (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (p : ℝ) : ℝ :=
  Real.exp ((1 / 2) * p * (p - 1) * energyPhi ψ t)

/-- Definitional unfolding lemma for `stochasticExpMoment`. -/
theorem stochasticExpMoment_def (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (p : ℝ) :
    stochasticExpMoment ψ t p = Real.exp ((1 / 2) * p * (p - 1) * energyPhi ψ t) := by rfl

/-- At horizon `t = 0`, `stochasticExpMoment ψ 0 p = 1` for every `p : ℝ`. -/
@[simp, grind =]
theorem stochasticExpMoment_zero_time (ψ : ℝ≥0 → ℝ) (p : ℝ) :
    stochasticExpMoment ψ 0 p = 1 := by
  simp [stochasticExpMoment]

/-- At exponent `p = 0`, `stochasticExpMoment ψ t 0 = 1` for every `t : ℝ≥0`. -/
@[simp, grind =]
theorem stochasticExpMoment_zero_exp (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stochasticExpMoment ψ t 0 = 1 := by
  simp [stochasticExpMoment]

/-- At exponent `p = 1`, `stochasticExpMoment ψ t 1 = 1` for every `t : ℝ≥0`. -/
@[simp, grind =]
theorem stochasticExpMoment_one (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stochasticExpMoment ψ t 1 = 1 := by
  simp [stochasticExpMoment]

/-- `stochasticExpMoment ψ t p` is strictly positive everywhere. -/
theorem stochasticExpMoment_pos (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (p : ℝ) :
    0 < stochasticExpMoment ψ t p := Real.exp_pos _

/-- **Unconditional real-power moment identity**: for every measurable `IsLocallyL2` integrand `ψ`,
every horizon `t : ℝ≥0`, and every real exponent `p : ℝ` (with no boundedness assumption on
`energyPhi ψ`), `∫ ω, (Z_t ω)^p ∂P = stochasticExpMoment ψ t p`. -/
theorem integral_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) (p : ℝ) :
    ∫ ω, (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p ∂P = stochasticExpMoment ψ t p := by
  let X := horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hX := hasLaw_horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t
  have hae : (fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p) =ᵐ[P]
      fun ω ↦ Real.exp (-(1 / 2) * p * energyPhi ψ t) * Real.exp (p * X ω) := by
    filter_upwards [detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2 hW hc hψm hψ t] with ω hω
    rw [hω, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  rw [integral_congr_ae hae, integral_const_mul,
    (gaussian_cluster_expansion_mgf_eq_exp_cgf hX p).2.2,
    Real.coe_toNNReal _ (energyPhi_nonneg ψ t), ← Real.exp_add, stochasticExpMoment_def]
  congr 1; ring

/-- **Unconditional absolute real-power moment identity**: for every measurable `IsLocallyL2`
integrand `ψ`, every horizon `t : ℝ≥0`, and every `p : ℝ`,
`∫ ω, |Z_t ω|^p ∂P = stochasticExpMoment ψ t p`. -/
theorem integral_abs_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) (p : ℝ) :
    ∫ ω, |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p ∂P = stochasticExpMoment ψ t p := by
  have habs : (fun ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) =
      fun ω ↦ (hW.stochasticExp (detProcess Ω ψ) t ω) ^ p := by
    ext ω; rw [abs_of_nonneg (hW.stochasticExp_nonneg _ t ω)]
  rw [habs]
  exact integral_rpow_detStochasticExp hW hc hψm hψ t p

/-- For `1 ≤ p` and `IsLocallyL2 ψ`, `t ↦ stochasticExpMoment ψ t p` is monotone nondecreasing on
`ℝ≥0`. -/
theorem monotone_stochasticExpMoment {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) {p : ℝ} (hp : 1 ≤ p) :
    Monotone fun t ↦ stochasticExpMoment ψ t p := by
  intro s t hst
  dsimp only
  rw [stochasticExpMoment_def, stochasticExpMoment_def, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (monotone_energyPhi hψ hst) (by nlinarith)

/-- For `1 < p` and `StrictMono (energyPhi ψ)`, `t ↦ stochasticExpMoment ψ t p` is strictly
increasing on `ℝ≥0`. -/
theorem strictMono_stochasticExpMoment {ψ : ℝ≥0 → ℝ} (hφ : StrictMono (energyPhi ψ)) {p : ℝ}
    (hp : 1 < p) : StrictMono fun t ↦ stochasticExpMoment ψ t p := by
  intro s t hst
  dsimp only
  rw [stochasticExpMoment_def, stochasticExpMoment_def, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (hφ hst) (by nlinarith)

/-- **Power submartingale theorem (`p ≥ 1`)**: for every measurable `IsLocallyL2` integrand `ψ` and
every `p ≥ 1` (with no boundedness assumption on `energyPhi ψ`),
`(t, ω) ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p` is a `(ℱ, P)`-submartingale. -/
theorem submartingale_abs_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {p : ℝ} (hp : 1 ≤ p) :
    Submartingale (fun t ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) ℱ P := by
  refine ⟨fun t ↦ ((((hW.stronglyAdapted_stochasticExp
      (isStronglyPredictable_detProcess hψm) t).norm).measurable).pow_const p).stronglyMeasurable,
    fun s t hst ↦ ?_,
    fun t ↦ integrable_abs_rpow_detStochasticExp hW hc hψm hψ t p⟩
  filter_upwards [(condExp_abs_rpow_detStochasticExp hW hc hψm hψ hst p).2] with ω hce
  rw [hce]
  have h1 : 1 ≤ Real.exp ((1 / 2) * p * (p - 1) * (energyPhi ψ t - energyPhi ψ s)) :=
    Real.one_le_exp (mul_nonneg (by nlinarith) (sub_nonneg.mpr (monotone_energyPhi hψ hst)))
  exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) p) h1

/-- Viewing the deterministic moment function `(t, ω) ↦ stochasticExpMoment ψ t p` as a constant
adapted process on a finite measure space, it forms a `(ℱ, P)`-submartingale whenever `1 ≤ p` and
`IsLocallyL2 ψ`. -/
theorem submartingale_const_stochasticExpMoment [IsFiniteMeasure P] {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) {p : ℝ} (hp : 1 ≤ p) :
    Submartingale (fun t (_ : Ω) ↦ stochasticExpMoment ψ t p) ℱ P := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun s t hst ↦ ?_, fun _ ↦ integrable_const _⟩
  rw [condExp_const (ℱ.le s)]
  exact .of_forall fun _ ↦ monotone_stochasticExpMoment hψ hp hst

/-- **Fractional-power supermartingale regime (`0 ≤ p ≤ 1`)**: for every measurable `IsLocallyL2`
integrand `ψ` and every `p ∈ [0, 1]`, `(t, ω) ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p` is a
`(ℱ, P)`-supermartingale. -/
theorem supermartingale_abs_rpow_detStochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Supermartingale (fun t ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) ℱ P := by
  refine ⟨fun t ↦ ((((hW.stronglyAdapted_stochasticExp
      (isStronglyPredictable_detProcess hψm) t).norm).measurable).pow_const p).stronglyMeasurable,
    fun s t hst ↦ ?_,
    fun t ↦ integrable_abs_rpow_detStochasticExp hW hc hψm hψ t p⟩
  filter_upwards [(condExp_abs_rpow_detStochasticExp hW hc hψm hψ hst p).2] with ω hce
  rw [hce]
  have h1 : Real.exp ((1 / 2) * p * (p - 1) * (energyPhi ψ t - energyPhi ψ s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sub_nonneg.mpr (monotone_energyPhi hψ hst)))
  exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) p) h1

/-- **Strict decay in the open fractional regime `0 < p < 1`**: if `StrictMono (energyPhi ψ)` and
`0 < p < 1`, then `t ↦ stochasticExpMoment ψ t p` is strictly decreasing on `ℝ≥0`. -/
theorem strictAnti_stochasticExpMoment_of_Ioo {ψ : ℝ≥0 → ℝ} (hφ : StrictMono (energyPhi ψ))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAnti fun t ↦ stochasticExpMoment ψ t p := by
  intro s t hst
  dsimp only
  rw [stochasticExpMoment_def, stochasticExpMoment_def, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left (hφ hst) (by nlinarith)

/-- **Sharpness of `1 ≤ p` for the power submartingale theorem**: if `StrictMono (energyPhi ψ)` and
`0 < p < 1`, then `(t, ω) ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p` is **not** a
`(ℱ, P)`-submartingale. -/
theorem not_submartingale_abs_rpow_detStochasticExp_of_Ioo
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (hφ : StrictMono (energyPhi ψ))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Submartingale (fun t ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro hsub
  have hle := hsub.setIntegral_le (i := 0) (j := 1) zero_le_one MeasurableSet.univ
  simp only [setIntegral_univ, integral_abs_rpow_detStochasticExp hW hc hψm hψ] at hle
  exact (strictAnti_stochasticExpMoment_of_Ioo hφ hp0 hp1 zero_lt_one).not_ge hle

end PowerMomentsAndSubmartingales

end Papers.arxiv_2302_01087

end
end
