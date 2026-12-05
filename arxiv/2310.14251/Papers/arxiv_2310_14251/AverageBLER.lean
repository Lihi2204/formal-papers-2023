module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2310_14251.CorrelatedRayleighCDF
public import Papers.arxiv_2310_14251.JakesModel
public import Papers.arxiv_2310_14251.LinearBLERApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Induced SINR/SNR CDFs, Gauss--Chebyshev Quadrature, and Average BLER Analysis

This module formalizes under standard Lean axioms the induced cumulative distribution functions
(CDFs) of the FAS-assisted NOMA instantaneous SNR $\gamma_{cc}$ and SINRs $\gamma_{ce}$,
$\gamma_e$, their multivariate correlated Rayleigh series expansions, the Gauss--Chebyshev
quadrature nodes, weights, polynomial exactness, asymptotic convergence as $U_p \to \infty$,
and central-user (CU) average BLER bounds from Section 3 (eqs. (27)–(41)) and Appendix A
(eqs. (45)–(47)) of Zheng et al., "FAS-assisted NOMA Short-Packet Communication Systems"
(`arXiv:2310.14251v1`).

## Main declarations

- Induced CDFs and series expansions: `cdfSnrCC`, `cdfSinrCE`, `cdfSnrCC_eq_zero_of_nonpos`,
  `hasSum_cdfSnrCC`, `tendsto_cdfPartialSum_cdfSnrCC`, `cdfSinrCE_eq_zero_of_nonpos`,
  `cdfSinrCE_eq_one_of_div_le`, `hasSum_cdfSinrCE`, `monotone_cdfSnrCC`, `monotone_cdfSinrCE`,
  `continuous_cdfSnrCC`, `continuous_cdfSinrCE`.
- Gauss--Chebyshev quadrature and BLER approximations: `chebyshevNode`, `quadratureNodePoint`,
  `gaussChebyshevQuadrature`, `approxBLERCC`, `approxBLERCE`, `approxBLERE`,
  `chebyshevNode_mem_Ioo`, `quadratureNodePoint_mem_Ioo`,
  `gaussChebyshevQuadrature_chebyshevT_eq_zero`, `gaussChebyshevQuadrature_poly_exact`,
  `approxBLERCC_eq_tsum`, `approxBLERCE_eq_tsum_of_le_div`,
  `approxBLERCE_eq_quadrature_one_of_div_le`, `tendsto_gaussChebyshevQuadrature_atTop`,
  `tendsto_approxBLERCC_atTop`, `tendsto_approxBLERCE_atTop`, `tendsto_approxBLERE_atTop`.
- CU average BLER bounds: `cuAverageBLER_bounds`, `cuAverageBLERLinear_bounds`.

## Source correspondence

`CL2023-FAS-URLLC-v2.tex` (Section 3 and Appendix A):
- Lemma 1, Eqs. `\eqref{q27}`–`\eqref{q30}`, Appendix A Eqs. `\eqref{aq1}`–`\eqref{aq2}`:
  `cdfSnrCC`, `cdfSnrCC_eq_zero_of_nonpos`, `hasSum_cdfSnrCC`, `tendsto_cdfPartialSum_cdfSnrCC`.
- Eqs. `\eqref{q31}`–`\eqref{q32}`: `chebyshevNode`, `quadratureNodePoint`,
  `gaussChebyshevQuadrature`, `approxBLERCC`, `approxBLERCC_eq_tsum`.
- Eqs. `\eqref{q33}`–`\eqref{q37}`, `\eqref{q39}`–`\eqref{q41}`: `cdfSinrCE`,
  `cdfSinrCE_eq_one_of_div_le`, `hasSum_cdfSinrCE`, `approxBLERCE`, `approxBLERE`,
  `approxBLERCE_eq_tsum_of_le_div`, `approxBLERCE_eq_quadrature_one_of_div_le`.
- Eq. `\eqref{q38}`: `cuAverageBLER_bounds`, `cuAverageBLERLinear_bounds`.

## Formalization notes

- See `Papers/arxiv_2310_14251/CorrelatedRayleighSeries.lean` and `## Formalization Notes` in
  `Papers/arxiv_2310_14251/README.md` for the four index/factor repairs in `cdfSeriesTerm` and
  `cdfPartialSum` used in `hasSum_cdfSnrCC` and `hasSum_cdfSinrCE`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ComplexOrder Matrix Real Topology

namespace Papers.arxiv_2310_14251

/-! ### Induced CDFs and Series Expansions for $\gamma_{cc}$, $\gamma_{ce}$, and $\gamma_e$ -/

/-- Induced cumulative distribution function $F_{\gamma_{cc}}(\tau) = \Pr(\gamma_{cc} < \tau)$
under $\mathcal{CN}(0, \mathbf{J})$. -/
def cdfSnrCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc ρ d a τ : ℝ) : ℝ :=
  (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
    {g : Fin N → ℂ | snrCC αc ρ d a g < τ}

/-- Defining formula for `cdfSnrCC`. -/
theorem cdfSnrCC_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc ρ d a τ : ℝ) :
    cdfSnrCC J αc ρ d a τ =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | snrCC αc ρ d a g < τ} := by rfl

/-- Induced cumulative distribution function $F_{\gamma_{ce}}(\tau) = \Pr(\gamma_{ce} < \tau)$
(and $F_{\gamma_e}(\tau)$ when $d = d_e$) under $\mathcal{CN}(0, \mathbf{J})$. -/
def cdfSinrCE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc αe ρ d a τ : ℝ) : ℝ :=
  (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
    {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ}

/-- Defining formula for `cdfSinrCE`. -/
theorem cdfSinrCE_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc αe ρ d a τ : ℝ) :
    cdfSinrCE J αc αe ρ d a τ =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ} := by rfl

/-- Vanishing of `cdfSnrCC` for nonpositive thresholds $\tau \le 0$. -/
theorem cdfSnrCC_eq_zero_of_nonpos {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc ρ d a τ : ℝ} (hαc : 0 ≤ αc) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (hτ : τ ≤ 0) :
    cdfSnrCC J αc ρ d a τ = 0 := by
  rw [cdfSnrCC_def]
  have hemp : {g : Fin N → ℂ | snrCC αc ρ d a g < τ} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hτ.trans (snrCC_nonneg hαc hρ hd g)
  rw [hemp, measureReal_empty]

/-- Vanishing of `cdfSinrCE` for nonpositive thresholds $\tau \le 0$. -/
theorem cdfSinrCE_eq_zero_of_nonpos {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc αe ρ d a τ : ℝ} (hαc : 0 ≤ αc) (hαe : 0 ≤ αe) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    (hτ : τ ≤ 0) : cdfSinrCE J αc αe ρ d a τ = 0 := by
  rw [cdfSinrCE_def]
  have hemp : {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hτ.trans (sinrCE_nonneg hαc hαe hρ hd g)
  rw [hemp, measureReal_empty]

/-- Saturation `cdfSinrCE = 1` for thresholds $\tau \ge \alpha_e / \alpha_c$. -/
theorem cdfSinrCE_eq_one_of_div_le {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc αe ρ d a τ : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hτ : αe / αc ≤ τ) : cdfSinrCE J αc αe ρ d a τ = 1 := by
  rw [cdfSinrCE_def]
  have huniv : {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact sinrCE_lt_of_div_le hαc hαe hρ hd hτ g
  rw [huniv]
  simp [Measure.real]

/-- Unconditional correlated Rayleigh series expansion for $F_{\gamma_{cc}}(\tau)$ when
$\tau \ge 0$ (Lemma 1 / eq. (27) and Appendix A eqs. (46)–(47)). -/
theorem hasSum_cdfSnrCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc ρ d a τ : ℝ}
    (hαc : 0 < αc) (hρ : 0 < ρ) (hd : 0 < d) (hτ : 0 ≤ τ) :
    HasSum (cdfSeriesTerm J (fun _ ↦ Real.sqrt (d ^ a * τ / (αc * ρ))))
      (cdfSnrCC J αc ρ d a τ) := by
  rw [cdfSnrCC_def]
  have heq :
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
          {g : Fin N → ℂ | snrCC αc ρ d a g < τ} =
        (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
          {g : Fin N → ℂ | ∀ n : Fin N, ‖g n‖ < Real.sqrt (d ^ a * τ / (αc * ρ))} := by
    rw [← properComplexGaussianMeasure_sup_norm_lt_eq J (Real.sqrt (d ^ a * τ / (αc * ρ)))]
    congr 1
    ext g
    simpa only [Set.mem_ofPred_eq, fasChannelGain_def] using snrCC_lt_iff hαc hρ hd hτ g
  rw [heq]
  exact hasSum_jointRayleighCDF J hJsym hJpd _ (fun _ ↦ Real.sqrt_nonneg _)

/-- Convergence of the finite triangular partial sums `cdfPartialSum` to $F_{\gamma_{cc}}(\tau)$
for $\tau \ge 0$. -/
theorem tendsto_cdfPartialSum_cdfSnrCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc ρ d a τ : ℝ}
    (hαc : 0 < αc) (hρ : 0 < ρ) (hd : 0 < d) (hτ : 0 ≤ τ) :
    Tendsto (cdfPartialSum J (fun _ ↦ Real.sqrt (d ^ a * τ / (αc * ρ)))) atTop
      (𝓝 (cdfSnrCC J αc ρ d a τ)) := by
  have hsum := hasSum_cdfSnrCC J hJsym hJpd (a := a) hαc hρ hd hτ
  have hcof : Tendsto (fun s₀ ↦ boundedExponentFinset (N * (N - 1) / 2) s₀) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun S ↦ ⟨S.sup (fun sStar ↦ ∑ t, sStar t), fun s₀ hs₀ sStar hsStar ↦ ?_⟩
    rw [mem_boundedExponentFinset]
    exact (Finset.le_sup (f := fun sStar ↦ ∑ t, sStar t) hsStar).trans hs₀
  have hfun : (fun s₀ ↦ ∑ b ∈ boundedExponentFinset (N * (N - 1) / 2) s₀,
        cdfSeriesTerm J (fun _ ↦ Real.sqrt (d ^ a * τ / (αc * ρ))) b) =
      cdfPartialSum J (fun _ ↦ Real.sqrt (d ^ a * τ / (αc * ρ))) := by
    ext s₀
    rw [cdfPartialSum_def]
  simpa only [Function.comp_def, hfun] using hsum.comp hcof

/-- Unconditional correlated Rayleigh series expansion for $F_{\gamma_{ce}}(\tau)$ (and
$F_{\gamma_e}(\tau)$ when $d = d_e$) for $0 \le \tau < \alpha_e / \alpha_c$
(eqs. (33) and (39)). -/
theorem hasSum_cdfSinrCE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe ρ d a τ : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hd : 0 < d)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < αe / αc) :
    HasSum (cdfSeriesTerm J (fun _ ↦ Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))))
      (cdfSinrCE J αc αe ρ d a τ) := by
  rw [cdfSinrCE_def]
  have heq :
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
          {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ} =
        (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
          {g : Fin N → ℂ |
            ∀ n : Fin N, ‖g n‖ < Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))} := by
    rw [← properComplexGaussianMeasure_sup_norm_lt_eq J
      (Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ)))]
    congr 1
    ext g
    simpa only [Set.mem_ofPred_eq, fasChannelGain_def] using
      sinrCE_lt_iff hαc hαe hρ hd hτ0 hτ1 g
  rw [heq]
  exact hasSum_jointRayleighCDF J hJsym hJpd _ (fun _ ↦ Real.sqrt_nonneg _)

/-- Monotonicity of `cdfSnrCC` on $\mathbb{R}$. -/
theorem monotone_cdfSnrCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc ρ d a : ℝ) :
    Monotone (cdfSnrCC J αc ρ d a) := fun _ _ hτ ↦
  measureReal_mono fun _ (hg : snrCC αc ρ d a _ < _) ↦ hg.trans_le hτ

/-- Monotonicity of `cdfSinrCE` on $\mathbb{R}$. -/
theorem monotone_cdfSinrCE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (αc αe ρ d a : ℝ) :
    Monotone (cdfSinrCE J αc αe ρ d a) := fun _ _ hτ ↦
  measureReal_mono fun _ (hg : sinrCE αc αe ρ d a _ < _) ↦ hg.trans_le hτ

private lemma posDef_map_ofReal_avg {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) : (J.map Complex.ofReal).PosDef := by
  have hH : (J.map Complex.ofReal).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, hJsym.apply i j,
      Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let x : Fin N → ℝ := fun i ↦ (z i).re
  let y : Fin N → ℝ := fun i ↦ (z i).im
  have hz_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hquad : star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z = ((x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y : ℝ) : ℂ) := by
    have hre : (star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z).re = x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply]
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      dsimp [x, y]
      ring
    have him : (star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z).im = 0 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum]
      have hterm_im (i j : Fin N) :
          (star (z i) * ((J.map Complex.ofReal) i j * z j)).im =
            x i * J i j * y j - y i * J i j * x j := by
        rw [Matrix.map_apply]
        simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        dsimp [x, y]
        ring
      have hsum_im :
          (∑ i : Fin N, ∑ j : Fin N, (star (z i) * ((J.map Complex.ofReal) i j * z j)).im) =
            ∑ i : Fin N, ∑ j : Fin N, (x i * J i j * y j - y i * J i j * x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_im i j
      refine hsum_im.trans ?_
      simp_rw [Finset.sum_sub_distrib]
      have hswap :
          (∑ i : Fin N, ∑ j : Fin N, y i * J i j * x j) =
            ∑ i : Fin N, ∑ j : Fin N, x i * J i j * y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hJsym.apply i j]
        ring
      linarith
    exact Complex.ext hre him
  have hx_nn : 0 ≤ x ⬝ᵥ J *ᵥ x := by
    simpa only [star_trivial] using hJpd.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ J *ᵥ y := by
    simpa only [star_trivial] using hJpd.posSemidef.dotProduct_mulVec_nonneg y
  have hpos_re : 0 < x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y := by
    rcases hz_ne with hx | hy
    · have := hJpd.dotProduct_mulVec_pos hx
      simp only [star_trivial] at this
      linarith
    · have := hJpd.dotProduct_mulVec_pos hy
      simp only [star_trivial] at this
      linarith
  rw [hquad]
  exact_mod_cast hpos_re

private lemma continuous_cdf_of_atomless_level {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hatom : ∀ τ : ℝ, μ {ω | X ω = τ} = 0) :
    Continuous fun τ : ℝ ↦ μ.real {ω | X ω < τ} := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  have hleft : Tendsto (fun τ : ℝ ↦ μ.real {ω | X ω < τ}) (𝓝[<] τ₀)
      (𝓝 (μ.real {ω | X ω < τ₀})) := by
    let s : ℕ → Set Ω := fun n ↦ {ω | X ω < τ₀ - 1 / ((n : ℝ) + 1)}
    have hs_mono : Monotone s := fun m n hmn ω (hω : X ω < τ₀ - 1 / ((m : ℝ) + 1)) ↦ by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      change X ω < τ₀ - 1 / ((n : ℝ) + 1)
      linarith
    have hunion : (⋃ n : ℕ, s n) = {ω | X ω < τ₀} := by
      ext ω
      simp only [s, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hω ↦ ?_⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
        exact ⟨n, by linarith⟩
    have ht_seq : Tendsto (fun n : ℕ ↦ μ.real (s n)) atTop (𝓝 (μ.real {ω | X ω < τ₀})) := by
      have hm := tendsto_measure_iUnion_atTop (μ := μ) hs_mono
      rw [hunion] at hm
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hm
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_seq) ε hε
    set r0 : ℝ := 1 / ((N₀ : ℝ) + 1)
    refine ⟨r0, by positivity, fun {τ} hτ hdist ↦ ?_⟩
    rw [Set.mem_Iio] at hτ
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ)] at hdist
    have hle1 : μ.real (s N₀) ≤ μ.real {ω | X ω < τ} :=
      measureReal_mono fun ω (hω : X ω < τ₀ - r0) ↦ by
        change X ω < τ
        linarith [hdist, hω]
    have hle2 : μ.real {ω | X ω < τ} ≤ μ.real {ω | X ω < τ₀} :=
      measureReal_mono fun ω (hω : X ω < τ) ↦ hω.trans hτ
    have h0 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle1.trans hle2))] at h0
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2)]
    linarith
  have hright : Tendsto (fun τ : ℝ ↦ μ.real {ω | X ω < τ}) (𝓝[>] τ₀)
      (𝓝 (μ.real {ω | X ω < τ₀})) := by
    let s : ℕ → Set Ω := fun n ↦ {ω | X ω < τ₀ + 1 / ((n : ℝ) + 1)}
    have hs_anti : Antitone s := fun m n hmn ω (hω : X ω < τ₀ + 1 / ((n : ℝ) + 1)) ↦ by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      change X ω < τ₀ + 1 / ((m : ℝ) + 1)
      linarith
    have hinter : (⋂ n : ℕ, s n) = {ω | X ω ≤ τ₀} := by
      ext ω
      simp only [s, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun hω n ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        exact (h n).le.trans (by linarith)
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmeas_le : μ {ω | X ω ≤ τ₀} = μ {ω | X ω < τ₀} := by
      have hsplit : {ω | X ω ≤ τ₀} = {ω | X ω < τ₀} ∪ {ω | X ω = τ₀} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq]
      rw [hsplit]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hatom τ₀, add_zero]))
        (measure_mono Set.subset_union_left)
    have ht_seq : Tendsto (fun n : ℕ ↦ μ.real (s n)) atTop (𝓝 (μ.real {ω | X ω < τ₀})) := by
      have hm := tendsto_measure_iInter_atTop (μ := μ)
        (fun n ↦ (measurableSet_Iio.preimage hX).nullMeasurableSet) hs_anti ⟨0, measure_ne_top μ _⟩
      change Tendsto (fun n : ℕ ↦ μ (s n)) atTop (𝓝 (μ (⋂ n : ℕ, s n))) at hm
      rw [hinter, hmeas_le] at hm
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hm
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_seq) ε hε
    set r0 : ℝ := 1 / ((N₀ : ℝ) + 1)
    refine ⟨r0, by positivity, fun {τ} hτ hdist ↦ ?_⟩
    rw [Set.mem_Ioi] at hτ
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ)] at hdist
    have hle1 : μ.real {ω | X ω < τ₀} ≤ μ.real {ω | X ω < τ} :=
      measureReal_mono fun ω (hω : X ω < τ₀) ↦ hω.trans hτ
    have hle2 : μ.real {ω | X ω < τ} ≤ μ.real (s N₀) :=
      measureReal_mono fun ω (hω : X ω < τ) ↦ by
        change X ω < τ₀ + r0
        linarith
    have h0 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle1.trans hle2))] at h0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩

private lemma properComplexGaussianMeasure_fasChannelGain_eq_zero {N : ℕ} [NeZero N]
    {J : Matrix (Fin N) (Fin N) ℝ} (hJsym : J.IsSymm) (hJpd : J.PosDef) (r : ℝ) :
    TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)
      {g : Fin N → ℂ | fasChannelGain g = r} = 0 := by
  have hJℂ : (J.map Complex.ofReal).PosDef := posDef_map_ofReal_avg hJsym hJpd
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hJℂ]
  refine withDensity_absolutelyContinuous volume _ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : {g : Fin N → ℂ | fasChannelGain g = r} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ne_of_gt (hr.trans_le (fasChannelGain_nonneg g))
    rw [hemp, measure_empty]
  · have hsphere : {g : Fin N → ℂ | fasChannelGain g = r} = Metric.sphere (0 : Fin N → ℂ) r := by
      ext g
      simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
      refine ⟨fun h ↦ le_antisymm
        ((pi_norm_le_iff_of_nonneg hr).mpr fun n ↦ h ▸ norm_le_fasChannelGain g n) ?_,
        fun h ↦ le_antisymm
          ((fasChannelGain_le_iff g r).mpr fun n ↦ h ▸ norm_le_pi_norm g n) ?_⟩
      · by_contra hlt
        push Not at hlt
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · linarith [norm_nonneg g]
        · have := (fasChannelGain_lt_iff g r).mpr ((pi_norm_lt_iff hr_pos).mp hlt)
          linarith
      · by_contra hlt
        push Not at hlt
        have hall := (fasChannelGain_lt_iff g r).mp hlt
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · linarith [hall 0, norm_nonneg (g 0)]
        · have hlt_norm : ‖g‖ < r := (pi_norm_lt_iff hr_pos).mpr hall
          linarith
    have hsphere_null : volume (Metric.sphere (0 : Fin N → ℂ) r) = 0 :=
      Measure.addHaar_sphere (μ := volume) (0 : Fin N → ℂ) r
    rwa [hsphere]

/-- Continuity of `cdfSnrCC` on $\mathbb{R}$ when $\mathbf{J}$ is symmetric positive definite
and $\alpha_c, \rho, d > 0$. -/
theorem continuous_cdfSnrCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc ρ d : ℝ}
    (hαc : 0 < αc) (hρ : 0 < ρ) (hd : 0 < d) (a : ℝ) :
    Continuous (cdfSnrCC J αc ρ d a) := by
  have hfun : cdfSnrCC J αc ρ d a = fun τ ↦
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | snrCC αc ρ d a g < τ} := funext (cdfSnrCC_def J αc ρ d a)
  rw [hfun]
  refine continuous_cdf_of_atomless_level (measurable_snrCC αc ρ d a) fun τ ↦ ?_
  rcases lt_or_ge τ 0 with hτ | hτ
  · have hemp : {g : Fin N → ℂ | snrCC αc ρ d a g = τ} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ne_of_gt (hτ.trans_le (snrCC_nonneg hαc.le hρ.le hd.le g))
    rw [hemp, measure_empty]
  · set r : ℝ := Real.sqrt (d ^ a * τ / (αc * ρ))
    have hsub : {g : Fin N → ℂ | snrCC αc ρ d a g = τ} ⊆
        {g : Fin N → ℂ | fasChannelGain g = r} := by
      intro g hg
      simp only [Set.mem_ofPred_eq] at hg ⊢
      rw [snrCC_def] at hg
      have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
      have hsq : fasChannelGain g ^ 2 = d ^ a * τ / (αc * ρ) := by
        rw [Real.rpow_neg hd.le a] at hg
        field_simp [hda.ne', hαc.ne', hρ.ne'] at hg ⊢
        linarith
      rw [← Real.sqrt_sq (fasChannelGain_nonneg g), hsq]
    exact measure_mono_null hsub (properComplexGaussianMeasure_fasChannelGain_eq_zero hJsym hJpd r)

/-- Continuity of `cdfSinrCE` on $\mathbb{R}$ when $\mathbf{J}$ is symmetric positive definite
and $\alpha_c, \alpha_e, \rho, d > 0$. -/
theorem continuous_cdfSinrCE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe ρ d : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hd : 0 < d) (a : ℝ) :
    Continuous (cdfSinrCE J αc αe ρ d a) := by
  have hfun : cdfSinrCE J αc αe ρ d a = fun τ ↦
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ} := funext (cdfSinrCE_def J αc αe ρ d a)
  rw [hfun]
  refine continuous_cdf_of_atomless_level (measurable_sinrCE αc αe ρ d a) fun τ ↦ ?_
  rcases lt_or_ge τ 0 with hτ0 | hτ0
  · have hemp : {g : Fin N → ℂ | sinrCE αc αe ρ d a g = τ} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ne_of_gt (hτ0.trans_le (sinrCE_nonneg hαc.le hαe.le hρ.le hd.le g))
    rw [hemp, measure_empty]
  · rcases lt_or_ge τ (αe / αc) with hτ1 | hτ1
    · set r : ℝ := Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))
      have hsub : {g : Fin N → ℂ | sinrCE αc αe ρ d a g = τ} ⊆
          {g : Fin N → ℂ | fasChannelGain g = r} := by
        intro g hg
        simp only [Set.mem_ofPred_eq] at hg ⊢
        rw [sinrCE_def] at hg
        have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
        have hdiff : 0 < αe - αc * τ := by
          have := (lt_div_iff₀ hαc).mp hτ1
          linarith
        have hdiff' : αe - τ * αc ≠ 0 := by linarith
        have hden : 0 < αc * ρ * d ^ (-a) * fasChannelGain g ^ 2 + 1 := by
          have : 0 ≤ d ^ (-a) := (Real.rpow_pos_of_pos hd (-a)).le
          positivity
        have hsq : fasChannelGain g ^ 2 = d ^ a * τ / ((αe - αc * τ) * ρ) := by
          rw [div_eq_iff hden.ne', Real.rpow_neg hd.le a] at hg
          field_simp [hda.ne', hdiff.ne', hdiff', hρ.ne'] at hg ⊢
          linarith
        rw [← Real.sqrt_sq (fasChannelGain_nonneg g), hsq]
      exact measure_mono_null hsub
        (properComplexGaussianMeasure_fasChannelGain_eq_zero hJsym hJpd r)
    · have hemp : {g : Fin N → ℂ | sinrCE αc αe ρ d a g = τ} = ∅ := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact ne_of_lt (sinrCE_lt_of_div_le hαc hαe hρ.le hd hτ1 g)
      rw [hemp, measure_empty]

/-! ### Gauss--Chebyshev Quadrature Nodes, Polynomial Exactness, and BLER Approximations -/

/-- $p$-th Gauss--Chebyshev quadrature node on $(-1, 1)$ (for $0$-based $p \in \{0, \dots, U_p-1\}$,
matching 1-based $\eta_{p'} = \cos\left(\frac{(2p'-1)\pi}{2 U_p}\right)$). -/
def chebyshevNode (Up p : ℕ) : ℝ :=
  Real.cos ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))

/-- Defining formula for `chebyshevNode`. -/
theorem chebyshevNode_def (Up p : ℕ) :
    chebyshevNode Up p = Real.cos ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) := by rfl

/-- Affine-mapped Gauss--Chebyshev quadrature evaluation node
$y_p = \frac{\eta_p}{2\delta_{N_b, L}\sqrt{L}} + \beta_{N_b, L}$ on $(v_{N_b, L}, u_{N_b, L})$. -/
def quadratureNodePoint (Nb L Up : ℕ) (p : Fin Up) : ℝ :=
  chebyshevNode Up p / (2 * blerDelta Nb L * Real.sqrt L) + blerBeta Nb L

/-- Defining formula for `quadratureNodePoint`. -/
theorem quadratureNodePoint_def (Nb L Up : ℕ) (p : Fin Up) :
    quadratureNodePoint Nb L Up p =
      chebyshevNode Up p / (2 * blerDelta Nb L * Real.sqrt L) + blerBeta Nb L := by rfl

/-- $U_p$-point Gauss--Chebyshev quadrature approximation to
$\delta_{N_b, L} \sqrt{L} \int_{v_{N_b, L}}^{u_{N_b, L}} f(\tau)\,d\tau$:
$$\frac{\pi}{2 U_p} \sum_{p=0}^{U_p - 1} \sqrt{1 - \eta_p^2}\, f(y_p).$$ -/
def gaussChebyshevQuadrature (f : ℝ → ℝ) (Nb L Up : ℕ) : ℝ :=
  (Real.pi / (2 * (Up : ℝ))) *
    ∑ p : Fin Up, Real.sqrt (1 - chebyshevNode Up p ^ 2) * f (quadratureNodePoint Nb L Up p)

/-- Defining formula for `gaussChebyshevQuadrature`. -/
theorem gaussChebyshevQuadrature_def (f : ℝ → ℝ) (Nb L Up : ℕ) :
    gaussChebyshevQuadrature f Nb L Up =
      (Real.pi / (2 * (Up : ℝ))) *
        ∑ p : Fin Up,
          Real.sqrt (1 - chebyshevNode Up p ^ 2) * f (quadratureNodePoint Nb L Up p) := by rfl

/-- Gauss--Chebyshev quadrature approximation to $\mathbb{E}[\epsilon_{cc}]$ (eq. (31)). -/
def approxBLERCC {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc ρ dc a : ℝ) (Nc L Up : ℕ) : ℝ :=
  gaussChebyshevQuadrature (fun τ ↦ cdfSnrCC J αc ρ dc a τ) Nc L Up

/-- Defining formula for `approxBLERCC`. -/
theorem approxBLERCC_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc ρ dc a : ℝ) (Nc L Up : ℕ) :
    approxBLERCC J αc ρ dc a Nc L Up =
      gaussChebyshevQuadrature (fun τ ↦ cdfSnrCC J αc ρ dc a τ) Nc L Up := by rfl

/-- Gauss--Chebyshev quadrature approximation to $\mathbb{E}[\epsilon_{ce}]$ (eqs. (36)–(37)). -/
def approxBLERCE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ dc a : ℝ) (Ne L Up : ℕ) : ℝ :=
  gaussChebyshevQuadrature (fun τ ↦ cdfSinrCE J αc αe ρ dc a τ) Ne L Up

/-- Defining formula for `approxBLERCE`. -/
theorem approxBLERCE_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ dc a : ℝ) (Ne L Up : ℕ) :
    approxBLERCE J αc αe ρ dc a Ne L Up =
      gaussChebyshevQuadrature (fun τ ↦ cdfSinrCE J αc αe ρ dc a τ) Ne L Up := by rfl

/-- Gauss--Chebyshev quadrature approximation to $\mathbb{E}[\epsilon_e]$ (eq. (41)). -/
def approxBLERE {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ de a : ℝ) (Ne L Up : ℕ) : ℝ :=
  gaussChebyshevQuadrature (fun τ ↦ cdfSinrCE J αc αe ρ de a τ) Ne L Up

/-- Defining formula for `approxBLERE`. -/
theorem approxBLERE_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ de a : ℝ) (Ne L Up : ℕ) :
    approxBLERE J αc αe ρ de a Ne L Up =
      gaussChebyshevQuadrature (fun τ ↦ cdfSinrCE J αc αe ρ de a τ) Ne L Up := by rfl

private lemma chebyshevAngle_mem_Ioo {Up : ℕ} (hUp : 0 < Up) (p : Fin Up) :
    0 < (2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)) ∧
      (2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)) < Real.pi := by
  have hUp_pos : (0 : ℝ) < Up := Nat.cast_pos.mpr hUp
  have hp_lt : (p : ℝ) + 1 ≤ (Up : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- Each Gauss--Chebyshev node $\eta_p$ lies strictly inside $(-1, 1)$ when $U_p > 0$. -/
theorem chebyshevNode_mem_Ioo {Up : ℕ} (hUp : 0 < Up) (p : Fin Up) :
    -1 < chebyshevNode Up p ∧ chebyshevNode Up p < 1 := by
  rw [chebyshevNode_def]
  obtain ⟨h0, hpi⟩ := chebyshevAngle_mem_Ioo hUp p
  refine ⟨?_, ?_⟩
  · have hlt := Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
    rwa [Real.cos_pi] at hlt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
    rwa [Real.cos_zero] at hlt

/-- Each affine-mapped quadrature point $y_p$ lies strictly inside $(v_{N_b, L}, u_{N_b, L})$
when $N_b, L, U_p > 0$. -/
theorem quadratureNodePoint_mem_Ioo {Nb L Up : ℕ} (hNb : 0 < Nb) (hL : 0 < L) (hUp : 0 < Up)
    (p : Fin Up) :
    blerLowerThresh Nb L < quadratureNodePoint Nb L Up p ∧
      quadratureNodePoint Nb L Up p < blerUpperThresh Nb L := by
  rw [quadratureNodePoint_def, blerLowerThresh_def, blerUpperThresh_def]
  obtain ⟨hlo, hhi⟩ := chebyshevNode_mem_Ioo hUp p
  have hδ : 0 < blerDelta Nb L := blerDelta_pos hNb hL
  have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hden : 0 < 2 * blerDelta Nb L * Real.sqrt L := by positivity
  have h1 : -(2 * blerDelta Nb L * Real.sqrt L)⁻¹ <
      chebyshevNode Up p / (2 * blerDelta Nb L * Real.sqrt L) := by
    rw [div_eq_mul_inv, ← neg_one_mul]
    exact mul_lt_mul_of_pos_right hlo (inv_pos.mpr hden)
  have h2 : chebyshevNode Up p / (2 * blerDelta Nb L * Real.sqrt L) <
      (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by
    rw [div_eq_mul_inv]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hhi (inv_pos.mpr hden)
  exact ⟨by linarith, by linarith⟩

/-- Discrete orthogonality of Chebyshev polynomials at the Gauss--Chebyshev nodes:
$\sum_{p=0}^{U_p - 1} T_k(\eta_p) = 0$ for every $1 \le k < 2 U_p$. -/
theorem gaussChebyshevQuadrature_chebyshevT_eq_zero {Up k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < 2 * Up) :
    ∑ p : Fin Up, (Polynomial.Chebyshev.T ℝ k).eval (chebyshevNode Up p) = 0 := by
  have hUp : 0 < Up := by omega
  have hUp_ne : (Up : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hUp.ne'
  set β : ℝ := (k : ℝ) * Real.pi / (2 * (Up : ℝ))
  set α : ℝ := (k : ℝ) * Real.pi / (Up : ℝ)
  have hterm (p : Fin Up) :
      (Polynomial.Chebyshev.T ℝ k).eval (chebyshevNode Up p) =
        (Complex.exp (Complex.I * (β : ℂ)) *
          (Complex.exp (Complex.I * (α : ℂ))) ^ (p : ℕ)).re := by
    rw [chebyshevNode_def, Polynomial.Chebyshev.T_real_cos]
    have hang :
        ((k : ℤ) : ℝ) * ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) = β + (p : ℝ) * α := by
      dsimp [β, α]
      push_cast
      ring
    rw [hang, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : Complex.I * (β : ℂ) + (p : ℕ) * (Complex.I * (α : ℂ)) =
        ((β + (p : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm, ← Complex.re_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  set z : ℂ := Complex.exp (Complex.I * (β : ℂ))
  set w : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hw_eq : w = z ^ 2 := by
    dsimp [w, z, α, β]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw_ne : w ≠ 1 := by
    intro hw1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hw1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at hm
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, zero_add, mul_zero] at him
    have hk_eq : (k : ℝ) = (m : ℝ) * 2 * (Up : ℝ) := by
      dsimp [α] at him
      have hdiv : (k : ℝ) * Real.pi = ((m : ℝ) * 2 * (Up : ℝ)) * Real.pi := by
        rw [div_eq_iff hUp_ne] at him
        linarith
      exact mul_right_cancel₀ Real.pi_ne_zero hdiv
    have hk_int : (k : ℤ) = m * 2 * (Up : ℤ) := by exact_mod_cast hk_eq
    have hUp_int : (0 : ℤ) < (Up : ℤ) := by exact_mod_cast hUp
    have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk1
    have hk_lt : (k : ℤ) < 2 * (Up : ℤ) := by exact_mod_cast hk2
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  rw [geom_sum_eq hw_ne]
  have hw_pow : w ^ Up = ((-1 : ℝ) ^ k : ℝ) := by
    dsimp [w, α]
    rw [← Complex.exp_nat_mul]
    have harg : (Up : ℕ) * (Complex.I * (((k : ℝ) * Real.pi / (Up : ℝ) : ℝ) : ℂ)) =
        (k : ℕ) * (Real.pi * Complex.I) := by
      push_cast
      field_simp [hUp_ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hsub : w - 1 = z * (2 * (Real.sin β : ℂ) * Complex.I) := by
    rw [hw_eq, sq]
    have hsin : (2 : ℂ) * (Real.sin β : ℂ) * Complex.I = z - z⁻¹ := by
      have h2s : (2 : ℂ) * Complex.sin (β : ℂ) * Complex.I =
          Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-(β : ℂ) * Complex.I) := by
        rw [Complex.two_sin]
        linear_combination
          (Complex.exp (-(β : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)) * Complex.I_sq
      rw [Complex.ofReal_sin, h2s]
      dsimp [z]
      rw [← Complex.exp_neg]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
    rw [hsin, mul_sub, mul_inv_cancel₀ hz_ne]
  have hβ0 : 0 < β := by
    dsimp [β]
    positivity
  have hβpi : β < Real.pi := by
    dsimp [β]
    rw [div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < 2 * (Up : ℝ) := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hsin_ne : (Real.sin β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi).ne'
  have hden_ne : (2 : ℂ) * (Real.sin β : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) Complex.I_ne_zero
  have hquot : z * ((w ^ Up - 1) / (w - 1)) =
      -(((((-1 : ℝ) ^ k - 1) / (2 * Real.sin β) : ℝ) : ℂ) * Complex.I) := by
    rw [hsub, hw_pow]
    apply mul_left_cancel₀ (mul_ne_zero hz_ne hden_ne)
    set num : ℂ := (((-1 : ℝ) ^ k - 1 : ℝ) : ℂ)
    set s : ℂ := (Real.sin β : ℂ)
    have h1 : (z * (2 * s * Complex.I)) * (z * (num / (z * (2 * s * Complex.I)))) = z * num := by
      rw [mul_comm z (num / _), ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hz_ne hden_ne),
        mul_comm]
    have h2 : (z * (2 * s * Complex.I)) * (-((num / (2 * s)) * Complex.I)) =
        -(z * (num * (Complex.I * Complex.I))) := by
      calc (z * (2 * s * Complex.I)) * (-((num / (2 * s)) * Complex.I)) =
            -(z * (((2 * s) * (num / (2 * s))) * (Complex.I * Complex.I))) := by ring
        _ = -(z * (num * (Complex.I * Complex.I))) := by
            rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hsin_ne)]
    have hcast1 : ((((-1 : ℝ) ^ k : ℝ) : ℂ) - 1) = num := by simp [num]
    have hcast2 : (((((-1 : ℝ) ^ k - 1) / (2 * Real.sin β) : ℝ) : ℂ)) = num / (2 * s) := by
      simp [num, s]
    rw [hcast1, hcast2, h1, h2, Complex.I_mul_I]
    ring
  rw [hquot]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma gaussChebyshevQuadrature_chebyshevT_exact {Up : ℕ} (hUp : 0 < Up)
    {k : ℕ} (hk : k < 2 * Up) :
    (Real.pi / (Up : ℝ)) *
        ∑ p : Fin Up, (Polynomial.Chebyshev.T ℝ k).eval (chebyshevNode Up p) =
      ∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ k).eval x * (Real.sqrt (1 - x ^ 2))⁻¹ := by
  simp_rw [← Real.sqrt_inv]
  rw [← Polynomial.Chebyshev.integral_measureT]
  revert hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · intro _
    rw [Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero]
    simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ Real.pi (Nat.cast_ne_zero.mpr hUp.ne')
  · intro hk
    rw [gaussChebyshevQuadrature_chebyshevT_eq_zero hk1 hk, mul_zero,
      Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by exact_mod_cast hk1.ne')]

/-- Exactness of $U_p$-point Gauss--Chebyshev quadrature for all polynomials $P \in \mathbb{R}[X]$
of degree $< 2 U_p$ (`\cite{Hildebrand87}`). -/
theorem gaussChebyshevQuadrature_poly_exact {Up : ℕ} (hUp : 0 < Up)
    (P : Polynomial ℝ) (hdeg : P.natDegree < 2 * Up) :
    (Real.pi / (Up : ℝ)) * ∑ p : Fin Up, P.eval (chebyshevNode Up p) =
      ∫ x in (-1 : ℝ)..1, P.eval x * (Real.sqrt (1 - x ^ 2))⁻¹ := by
  suffices h : ∀ d : ℕ, d < 2 * Up → ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
      (Real.pi / (Up : ℝ)) * ∑ p : Fin Up, Q.eval (chebyshevNode Up p) =
        ∫ x in (-1 : ℝ)..1, Q.eval x * (Real.sqrt (1 - x ^ 2))⁻¹ from
    h P.natDegree hdeg P le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd Q hQd
    by_cases hQ0 : Q = 0
    · subst hQ0
      simp
    · rcases lt_or_eq_of_le hQd with hlt | heq
      · exact ih Q.natDegree hlt (hlt.trans hd) Q le_rfl
      · set c : ℝ := Q.leadingCoeff / ((2 : ℝ) ^ (d - 1))
        let R : Polynomial ℝ := Q - Polynomial.C c * Polynomial.Chebyshev.T ℝ d
        have hT_lead : (Polynomial.Chebyshev.T ℝ (d : ℤ)).leadingCoeff = (2 : ℝ) ^ (d - 1) := by
          simp
        have hT_deg : (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree = d := by simp
        have hTc : (Polynomial.Chebyshev.T ℝ (d : ℤ)).coeff d = (2 : ℝ) ^ (d - 1) := by
          have h1 := hT_lead
          rwa [← Polynomial.coeff_natDegree, hT_deg] at h1
        have h2pow_ne : ((2 : ℝ) ^ (d - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
        have hR_eval :
            (Real.pi / (Up : ℝ)) * ∑ p : Fin Up, R.eval (chebyshevNode Up p) =
              ∫ x in (-1 : ℝ)..1, R.eval x * (Real.sqrt (1 - x ^ 2))⁻¹ := by
          by_cases hR0 : R = 0
          · simp [hR0]
          · have hR_lt : R.natDegree < d := by
              rw [Polynomial.natDegree_lt_iff_degree_lt hR0, Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              dsimp [R]
              rw [Polynomial.coeff_C_mul]
              rcases lt_or_eq_of_le hm with hgt | rfl
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (heq.trans_lt hgt),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (hT_deg.trans_lt hgt), mul_zero,
                  sub_zero]
              · rw [← heq, Polynomial.coeff_natDegree, heq, hTc]
                dsimp [c]
                rw [div_mul_cancel₀ _ h2pow_ne, sub_self]
            exact ih R.natDegree hR_lt (hR_lt.trans hd) R le_rfl
        have hInt_R :
            IntervalIntegrable (fun x ↦ R.eval x * (Real.sqrt (1 - x ^ 2))⁻¹) volume (-1) 1 := by
          simp_rw [← Real.sqrt_inv]
          exact Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
            R.continuous.continuousOn
        have hInt_T :
            IntervalIntegrable
              (fun x ↦ (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x * (Real.sqrt (1 - x ^ 2))⁻¹)
              volume (-1) 1 := by
          simp_rw [← Real.sqrt_inv]
          exact Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).continuous.continuousOn
        have hQ_eq : Q = R + Polynomial.C c * Polynomial.Chebyshev.T ℝ (d : ℤ) := by
          dsimp [R]
          ring
        rw [hQ_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, add_mul, mul_assoc]
        rw [intervalIntegral.integral_add hInt_R (hInt_T.const_mul c),
          intervalIntegral.integral_const_mul, hR_eval,
          mul_left_comm (Real.pi / (Up : ℝ)) c _,
          gaussChebyshevQuadrature_chebyshevT_exact hUp hd]

/-- Series representation of `approxBLERCC` (eq. (31)). -/
theorem approxBLERCC_eq_tsum {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc ρ dc a : ℝ}
    (hαc : 0 < αc) (hρ : 0 < ρ) (hdc : 0 < dc)
    {Nc L Up : ℕ} (hNc : 0 < Nc) (hL : 0 < L)
    (hlo : 0 ≤ blerLowerThresh Nc L) :
    approxBLERCC J αc ρ dc a Nc L Up =
      (Real.pi / (2 * (Up : ℝ))) *
        ∑ p : Fin Up, Real.sqrt (1 - chebyshevNode Up p ^ 2) *
          ∑' sStar, cdfSeriesTerm J
            (fun _ ↦ Real.sqrt (dc ^ a * quadratureNodePoint Nc L Up p / (αc * ρ))) sStar := by
  rw [approxBLERCC_def, gaussChebyshevQuadrature_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hy_nn : 0 ≤ quadratureNodePoint Nc L Up p :=
    hlo.trans (quadratureNodePoint_mem_Ioo hNc hL p.pos p).1.le
  rw [(hasSum_cdfSnrCC J hJsym hJpd hαc hρ hdc hy_nn).tsum_eq]

/-- Series representation of `approxBLERCE` in the sub-threshold regime
$u_{N_e, L} \le \alpha_e / \alpha_c$ (eqs. (36)–(37); also eq. (41) when $d_c = d_e$). -/
theorem approxBLERCE_eq_tsum_of_le_div {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe ρ dc a : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hdc : 0 < dc)
    {Ne L Up : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hlo : 0 ≤ blerLowerThresh Ne L) (hhi : blerUpperThresh Ne L ≤ αe / αc) :
    approxBLERCE J αc αe ρ dc a Ne L Up =
      (Real.pi / (2 * (Up : ℝ))) *
        ∑ p : Fin Up, Real.sqrt (1 - chebyshevNode Up p ^ 2) *
          ∑' sStar, cdfSeriesTerm J
            (fun _ ↦ Real.sqrt (dc ^ a * quadratureNodePoint Ne L Up p /
              ((αe - αc * quadratureNodePoint Ne L Up p) * ρ))) sStar := by
  rw [approxBLERCE_def, gaussChebyshevQuadrature_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨hylo, hyhi⟩ := quadratureNodePoint_mem_Ioo hNe hL p.pos p
  rw [(hasSum_cdfSinrCE J hJsym hJpd hαc hαe hρ hdc (hlo.trans hylo.le)
    (hyhi.trans_le hhi)).tsum_eq]

/-- Saturated-CDF evaluation of `approxBLERCE` when $\alpha_e / \alpha_c \le v_{N_e, L}$, where
every quadrature node satisfies $y_{pe} > \alpha_e / \alpha_c$ and $F_{\gamma_{ce}}(y_{pe}) = 1$
(eq. (37)). -/
theorem approxBLERCE_eq_quadrature_one_of_div_le {N : ℕ} [NeZero N]
    (J : Matrix (Fin N) (Fin N) ℝ) {αc αe ρ dc a : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 ≤ ρ) (hdc : 0 < dc)
    {Ne L Up : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hdiv : αe / αc ≤ blerLowerThresh Ne L) :
    approxBLERCE J αc αe ρ dc a Ne L Up =
      (Real.pi / (2 * (Up : ℝ))) *
        ∑ p : Fin Up, Real.sqrt (1 - chebyshevNode Up p ^ 2) := by
  rw [approxBLERCE_def, gaussChebyshevQuadrature_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hy : αe / αc ≤ quadratureNodePoint Ne L Up p :=
    hdiv.trans (quadratureNodePoint_mem_Ioo hNe hL p.pos p).1.le
  rw [cdfSinrCE_eq_one_of_div_le J hαc hαe hρ hdc hy, mul_one]

private lemma tendsto_midpoint_riemann_sum_zero_pi {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun Up : ℕ ↦
        (Real.pi / (Up : ℝ)) *
          ∑ p : Fin Up, g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))))
      atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, g θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / (2 * Real.pi))
    (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨max N₀ 1, fun Up hUp ↦ ?_⟩
  have hUp_pos : 0 < Up := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hUp)
  have hUp_ne : (Up : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hUp_pos.ne'
  have hstep_lt : Real.pi / (Up : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hUp_pos)]
    have hUp_gt : Real.pi / δ < (Up : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hUp)
    have := (div_lt_iff₀ hδ).mp hUp_gt
    linarith
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.pi / (Up : ℝ)
  have hlen (p : Fin Up) : a ((p : ℕ) + 1) - a p = Real.pi / (Up : ℝ) := by
    dsimp [a]
    push_cast
    ring
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      ∑ p : Fin Up, ∫ θ in a p..a (p + 1), g θ := by
    have ha0 : a 0 = 0 := by simp [a]
    have haUp : a Up = Real.pi := by
      dsimp [a]
      exact mul_div_cancel_left₀ Real.pi hUp_ne
    rw [← ha0, ← haUp, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable (a k) (a (k + 1))), ← Fin.sum_univ_eq_sum_range]
  have hsum_mid :
      (Real.pi / (Up : ℝ)) *
          ∑ p : Fin Up, g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) =
        ∑ p : Fin Up, ∫ _ in a p..a (p + 1),
          g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen p, mul_comm]
  rw [hsplit, hsum_mid, dist_comm, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hterm_bound (p : Fin Up) :
      |(∫ θ in a p..a (p + 1), g θ) -
        ∫ _ in a p..a (p + 1), g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))| ≤
        (ε / (2 * Real.pi)) * (Real.pi / (Up : ℝ)) := by
    have hab : a p ≤ a (p + 1) := by
      have : 0 < Real.pi / (Up : ℝ) := by positivity
      linarith [hlen p]
    rw [← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (intervalIntegrable_const (c := _))]
    have hnorm := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ ↦ g θ - g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))) (μ := volume) hab
    have hle_const :
        (∫ θ in a p..a (p + 1), |g θ - g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))|) ≤
          ∫ _ in a p..a (p + 1), (ε / (2 * Real.pi)) := by
      refine intervalIntegral.integral_mono_on hab
        ((hg.sub continuous_const).abs.intervalIntegrable _ _)
        (intervalIntegrable_const (c := ε / (2 * Real.pi))) fun θ hθ ↦ ?_
      have ha_nn : 0 ≤ a p := by
        dsimp [a]
        positivity
      have hb_le : a ((p : ℕ) + 1) ≤ Real.pi := by
        dsimp [a]
        rw [div_le_iff₀ (Nat.cast_pos.mpr hUp_pos)]
        have hp1 : (((p : ℕ) + 1 : ℕ) : ℝ) ≤ (Up : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt p.isLt
        nlinarith [Real.pi_pos]
      obtain ⟨hm0, hmpi⟩ := chebyshevAngle_mem_Ioo hUp_pos p
      have hmid_eq : (2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)) =
          (a p + a ((p : ℕ) + 1)) / 2 := by
        dsimp [a]
        push_cast
        ring
      have hdist_lt : dist θ ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) < δ := by
        rw [Real.dist_eq, hmid_eq, abs_lt]
        exact ⟨by linarith [hθ.1, hstep_lt, hlen p], by linarith [hθ.2, hstep_lt, hlen p]⟩
      exact (hδ_prop θ ⟨ha_nn.trans hθ.1, hθ.2.trans hb_le⟩ _ ⟨hm0.le, hmpi.le⟩ hdist_lt).le
    refine hnorm.trans (hle_const.trans ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen p, mul_comm]
  have hsum_le :
      |∑ p : Fin Up, ((∫ θ in a p..a (p + 1), g θ) -
          ∫ _ in a p..a (p + 1), g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))))| ≤ ε / 2 := by
    calc
      |∑ p : Fin Up, ((∫ θ in a p..a (p + 1), g θ) -
            ∫ _ in a p..a (p + 1), g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))))| ≤
          ∑ p : Fin Up, |(∫ θ in a p..a (p + 1), g θ) -
            ∫ _ in a p..a (p + 1), g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin Up, (ε / (2 * Real.pi)) * (Real.pi / (Up : ℝ)) :=
        Finset.sum_le_sum fun p _ ↦ hterm_bound p
      _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [Real.pi_pos.ne', hUp_ne]
  linarith [hsum_le, hε]

/-- Convergence of the $U_p$-point Gauss--Chebyshev quadrature approximation to the exact
ramp-BLER CDF integral as $U_p \to \infty$ for any continuous $F : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_gaussChebyshevQuadrature_atTop {F : ℝ → ℝ} (hF : Continuous F)
    {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    Tendsto (fun Up : ℕ ↦ gaussChebyshevQuadrature F Nb L Up) atTop
      (𝓝 (blerDelta Nb L * Real.sqrt L *
        ∫ τ in (blerLowerThresh Nb L)..(blerUpperThresh Nb L), F τ)) := by
  set k : ℝ := blerDelta Nb L * Real.sqrt L
  have hk : 0 < k := mul_pos (blerDelta_pos hNb hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL))
  let g : ℝ → ℝ := fun θ ↦ (1 / 2) * F (Real.cos θ / (2 * k) + blerBeta Nb L) * Real.sin θ
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hlim := tendsto_midpoint_riemann_sum_zero_pi hg
  have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      k * ∫ τ in (blerLowerThresh Nb L)..(blerUpperThresh Nb L), F τ := by
    let φ : ℝ → ℝ := fun θ ↦ Real.cos θ / (2 * k) + blerBeta Nb L
    have hφ_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt φ (-Real.sin θ / (2 * k)) θ := fun θ _ ↦ by
      have hd := ((Real.hasDerivAt_cos θ).div_const (2 * k)).add_const (blerBeta Nb L)
      convert hd using 1
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
        (-k) * ∫ θ in (0 : ℝ)..Real.pi, (F ∘ φ) θ * (-Real.sin θ / (2 * k)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [g, φ, Function.comp_def]
      field_simp [hk.ne']
    rw [hcongr, intervalIntegral.integral_comp_mul_deriv hφ_deriv
      (Real.continuous_sin.neg.div_const (2 * k)).continuousOn hF]
    have hφ0 : φ 0 = blerUpperThresh Nb L := by
      dsimp [φ, k]
      rw [Real.cos_zero, blerUpperThresh_def]
      ring
    have hφpi : φ Real.pi = blerLowerThresh Nb L := by
      dsimp [φ, k]
      rw [Real.cos_pi, blerLowerThresh_def]
      ring
    rw [hφ0, hφpi, intervalIntegral.integral_symm]
    ring
  rw [← hint_eq]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Up hUp
  rw [gaussChebyshevQuadrature_def]
  have hsum_eq :
      (∑ p : Fin Up,
          Real.sqrt (1 - chebyshevNode Up p ^ 2) * F (quadratureNodePoint Nb L Up p)) =
        2 * ∑ p : Fin Up, g ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain ⟨h0, hpi⟩ := chebyshevAngle_mem_Ioo hUp p
    have hsin : 0 ≤ Real.sin ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) :=
      (Real.sin_pos_of_pos_of_lt_pi h0 hpi).le
    have h1 : 1 - chebyshevNode Up p ^ 2 =
        Real.sin ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ))) ^ 2 := by
      rw [chebyshevNode_def]
      linarith [Real.sin_sq_add_cos_sq ((2 * (p : ℝ) + 1) * Real.pi / (2 * (Up : ℝ)))]
    rw [h1, Real.sqrt_sq hsin, quadratureNodePoint_def, chebyshevNode_def]
    dsimp [g, k]
    ring_nf
  rw [hsum_eq]
  ring

/-- Convergence of `approxBLERCC` as $U_p \to \infty$ to the exact linear-ramp average BLER
$\mathbb{E}[\Psi_{\mathrm{lin}}(\gamma_{cc}; N_c, L)]$. -/
theorem tendsto_approxBLERCC_atTop {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc ρ dc : ℝ}
    (hαc : 0 < αc) (hρ : 0 < ρ) (hdc : 0 < dc) (a : ℝ) {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) :
    Tendsto (fun Up : ℕ ↦ approxBLERCC J αc ρ dc a Nc L Up) atTop
      (𝓝 (∫ g, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))) := by
  have heq :
      (∫ g, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) =
      blerDelta Nc L * Real.sqrt L *
        ∫ τ in (blerLowerThresh Nc L)..(blerUpperThresh Nc L), cdfSnrCC J αc ρ dc a τ := by
    rw [integral_polyanskiyBLERLinear_eq (measurable_snrCC αc ρ dc a) hNc hL]
    rfl
  rw [heq]
  exact tendsto_gaussChebyshevQuadrature_atTop
    (continuous_cdfSnrCC J hJsym hJpd hαc hρ hdc a) hNc hL

/-- Convergence of `approxBLERCE` as $U_p \to \infty$ to the exact linear-ramp average BLER
$\mathbb{E}[\Psi_{\mathrm{lin}}(\gamma_{ce}; N_e, L)]$. -/
theorem tendsto_approxBLERCE_atTop {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe ρ dc : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hdc : 0 < dc) (a : ℝ)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) :
    Tendsto (fun Up : ℕ ↦ approxBLERCE J αc αe ρ dc a Ne L Up) atTop
      (𝓝 (∫ g, polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))) := by
  have heq :
      (∫ g, polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) =
      blerDelta Ne L * Real.sqrt L *
        ∫ τ in (blerLowerThresh Ne L)..(blerUpperThresh Ne L), cdfSinrCE J αc αe ρ dc a τ := by
    rw [integral_polyanskiyBLERLinear_eq (measurable_sinrCE αc αe ρ dc a) hNe hL]
    rfl
  rw [heq]
  exact tendsto_gaussChebyshevQuadrature_atTop
    (continuous_cdfSinrCE J hJsym hJpd hαc hαe hρ hdc a) hNe hL

/-- Convergence of `approxBLERE` as $U_p \to \infty$ to the exact linear-ramp average BLER
$\mathbb{E}[\Psi_{\mathrm{lin}}(\gamma_e; N_e, L)]$. -/
theorem tendsto_approxBLERE_atTop {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe ρ de : ℝ}
    (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hde : 0 < de) (a : ℝ)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) :
    Tendsto (fun Up : ℕ ↦ approxBLERE J αc αe ρ de a Ne L Up) atTop
      (𝓝 (∫ g, polyanskiyBLERLinear (sinrCE αc αe ρ de a g) Ne L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))) :=
  tendsto_approxBLERCE_atTop J hJsym hJpd hαc hαe hρ hde a hNe hL

/-! ### Central-User Average BLER Bounds (eq. (38)) -/

/-- Two-sided bounds for the central user's exact Polyanskiy average BLER under
$g \sim \mathcal{CN}(0, \mathbf{J})$, instantiating eq. (38):
$$\max(\mathbb{E}[\epsilon_{cc}], \mathbb{E}[\epsilon_{ce}]) \le \mathbb{E}[\epsilon_c] \le
  \mathbb{E}[\epsilon_{cc}] + \mathbb{E}[\epsilon_{ce}].$$ -/
theorem cuAverageBLER_bounds {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ dc a : ℝ) (Ne Nc L : ℕ) :
    let μ := TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)
    max (∫ g, polyanskiyBLER (snrCC αc ρ dc a g) Nc L ∂μ)
          (∫ g, polyanskiyBLER (sinrCE αc αe ρ dc a g) Ne L ∂μ) ≤
        ∫ g, cuTotalBLER (polyanskiyBLER (sinrCE αc αe ρ dc a g) Ne L)
          (polyanskiyBLER (snrCC αc ρ dc a g) Nc L) ∂μ ∧
      ∫ g, cuTotalBLER (polyanskiyBLER (sinrCE αc αe ρ dc a g) Ne L)
          (polyanskiyBLER (snrCC αc ρ dc a g) Nc L) ∂μ ≤
        ∫ g, polyanskiyBLER (snrCC αc ρ dc a g) Nc L ∂μ +
          ∫ g, polyanskiyBLER (sinrCE αc αe ρ dc a g) Ne L ∂μ :=
  max_le_integral_cuTotalBLER_polyanskiyBLER
    (measurable_sinrCE αc αe ρ dc a) (measurable_snrCC αc ρ dc a) Ne Nc L

/-- Two-sided bounds for the central user's linear-ramp average BLER under
$g \sim \mathcal{CN}(0, \mathbf{J})$ (eq. (38)). -/
theorem cuAverageBLERLinear_bounds {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (αc αe ρ dc a : ℝ) (Ne Nc L : ℕ) :
    let μ := TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)
    max (∫ g, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L ∂μ)
          (∫ g, polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L ∂μ) ≤
        ∫ g, cuTotalBLER (polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L)
          (polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L) ∂μ ∧
      ∫ g, cuTotalBLER (polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L)
          (polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L) ∂μ ≤
        ∫ g, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L ∂μ +
          ∫ g, polyanskiyBLERLinear (sinrCE αc αe ρ dc a g) Ne L ∂μ :=
  max_le_integral_cuTotalBLER_polyanskiyBLERLinear
    (measurable_sinrCE αc αe ρ dc a) (measurable_snrCC αc ρ dc a) Ne Nc L

end Papers.arxiv_2310_14251

end
