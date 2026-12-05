module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import Papers.arxiv_2308_14336.SupportingTangents
public import Papers.arxiv_2308_14336.SensingOptimalDist
public import Papers.arxiv_2308_14336.MimoDetection

/-!
# Sensing-Optimal Waveform Distribution for Colocated MIMO Radar Detection (`arXiv:2308.14336v1`)

This module formalizes the 1D power-level analysis of Section 3.2 (lines 304--380) of Yifeng Xiong,
Fan Liu, and Marco Lops, *"Generalized Deterministic-Random Tradeoff in Integrated Sensing and
Communications: The Sensing-Optimal Operating Point"* (`arXiv:2308.14336v1`):

1. **Detection Curve $f(P)$ and Bridge to `MimoDetection`** (lines 304--328): effective channel gain
   $\alpha = \frac{\overline{A^2}T}{N_0}\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}
   \mathbf{H}_{\mathrm{s}})$ via `Matrix.IsHermitian.maxEigenvalue`, detection curve
   $f(P) = P_{\mathrm{FA}}^{(1 + \alpha P)^{-1}}$, strict monotonicity (`maxDetectionCurve_lt_iff`,
   `maxDetectionCurve_le_iff`), and upper bound on `fixedPowerCovSet M P` attained by
   $P\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$.
2. **Derivatives, Inflection $P_*$, and Note 1** (Eq. (29), lines 328--332): closed-form $f'(P)$,
   $f''(P)$, exact $P_* = -\frac{\ln P_{\mathrm{FA}}}{2\alpha} - \frac{1}{\alpha}$ (vs. the
   $\alpha^3$ typo in Eq. (29), line 330), convexity/concavity regimes, and witness at $\alpha = 2$.
3. **Tangent Point $P_{\mathrm{t}}$ and Secant Envelope** ($0 < P_{\mathrm{FA}} < e^{-2}$,
   lines 333--340): residual $h(P)$ with $h'(P) = -P f''(P)$, existence/uniqueness of
   $P_{\mathrm{t}} > P_* > 0$, supporting secant-tangent envelope $f(P) \le f(0) +
   f'(P_{\mathrm{t}})P$ with contact set $\{0, P_{\mathrm{t}}\}$, and strict tangent bounds above
   $P_{\mathrm{t}}$.
4. **Scalarized Domain and Optimal 1D Power Distributions on `[0, ∞)`** (lines 313--380): exact
   domain $\widetilde{\mathcal{G}} = \{0\} \cup [P_{\mathrm{t}}, \infty)$ for
   $0 < P_{\mathrm{FA}} < e^{-2}$, optimality and full measure-level uniqueness of
   `optimalPowerDist` on `Set.Ici 0` for `IsSensingOptimalDist`.
5. **Global Concavity Regime** ($e^{-2} \le P_{\mathrm{FA}} < 1$): $P_* \le 0$, global strict
   concavity of $f$ on $[0, \infty)$, $\widetilde{\mathcal{G}} = [0, \infty)$, and optimality and
   uniqueness of `Measure.dirac P` for every $P \ge 0$.

## Main declarations

* `Papers.«arxiv-2308.14336».maxChannelGain`, `Papers.«arxiv-2308.14336».maxDetectionCurve`,
  `Papers.«arxiv-2308.14336».strictMonoOn_maxDetectionCurve`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_lt_iff`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_le_iff`,
  `Papers.«arxiv-2308.14336».detectionProb_le_maxDetectionCurve`,
  `Papers.«arxiv-2308.14336».exists_cov_detectionProb_eq_maxDetectionCurve`
* `Papers.«arxiv-2308.14336».maxDetectionCurveDeriv`,
  `Papers.«arxiv-2308.14336».maxDetectionCurveDeriv2`,
  `Papers.«arxiv-2308.14336».inflectionThreshold`,
  `Papers.«arxiv-2308.14336».paperInflectionThreshold`,
  `Papers.«arxiv-2308.14336».strictConvexOn_maxDetectionCurve_Icc`,
  `Papers.«arxiv-2308.14336».strictConcaveOn_maxDetectionCurve_Ici`,
  `Papers.«arxiv-2308.14336».erratum1_not_concave_above_paperInflectionThreshold`
* `Papers.«arxiv-2308.14336».IsTangentPoint`, `Papers.«arxiv-2308.14336».tangentResidual`,
  `Papers.«arxiv-2308.14336».existsUnique_isTangentPoint`,
  `Papers.«arxiv-2308.14336».tangentEnvelopeLine`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_le_tangentEnvelopeLine`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_eq_tangentEnvelopeLine_iff`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_lt_add_deriv_mul_of_gt`
* `Papers.«arxiv-2308.14336».detectionScalarizedDomain`,
  `Papers.«arxiv-2308.14336».detectionScalarizedDomain_eq`,
  `Papers.«arxiv-2308.14336».detectionTangentContactSet_eq_pair`,
  `Papers.«arxiv-2308.14336».detectionTangentContactSet_gt_eq_singleton`,
  `Papers.«arxiv-2308.14336».optimalPowerDist`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_optimalPowerDist_of_le`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_optimalPowerDist_of_ge`,
  `Papers.«arxiv-2308.14336».integral_maxDetectionCurve_le_optimalPowerDist`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_lt_integral_optimalPowerDist_of_lt`,
  `Papers.«arxiv-2308.14336».eq_optimalPowerDist_of_isSensingOptimalDist`
* `Papers.«arxiv-2308.14336».inflectionThreshold_nonpos_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».strictConcaveOn_maxDetectionCurve_Ici_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_lt_add_deriv_mul_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».maxDetectionCurve_le_add_deriv_mul_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».detectionScalarizedDomain_eq_Ici_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_dirac_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».eq_dirac_of_isSensingOptimalDist_of_exp_neg_two_le`

## Source correspondence

* Eq. (28) (Section 3.2, lines 304--328): `maxChannelGain`, `maxDetectionCurve`,
  `strictMonoOn_maxDetectionCurve`, `maxDetectionCurve_lt_iff`, `maxDetectionCurve_le_iff`,
  `detectionProb_le_maxDetectionCurve`, `detectionProb_rankOneOptCov_eq_maxDetectionCurve`,
  `exists_cov_detectionProb_eq_maxDetectionCurve`
* Eq. (29) and Note 1 (lines 328--332): `maxDetectionCurveDeriv`, `maxDetectionCurveDeriv2`,
  `inflectionThreshold`, `paperInflectionThreshold`, `maxDetectionCurveDeriv2_pos_iff`,
  `maxDetectionCurveDeriv2_neg_iff`, `maxDetectionCurveDeriv2_eq_zero_iff`,
  `strictConvexOn_maxDetectionCurve_Icc`, `strictConcaveOn_maxDetectionCurve_Ici`,
  `erratum1_not_concave_above_paperInflectionThreshold`,
  `inflectionThreshold_nonpos_of_exp_neg_two_le`,
  `strictConcaveOn_maxDetectionCurve_Ici_of_exp_neg_two_le`
* Eq. (31) (lines 333--340): `IsTangentPoint`, `tangentResidual`,
  `hasDerivAt_tangentResidual`, `existsUnique_isTangentPoint`, `tangentEnvelopeLine`,
  `maxDetectionCurve_le_tangentEnvelopeLine`, `maxDetectionCurve_eq_tangentEnvelopeLine_iff`,
  `maxDetectionCurve_lt_add_deriv_mul_of_gt`
* Eqs. (27), (30), (32) (lines 313--380): `detectionScalarizedDomain`,
  `detectionScalarizedDomain_eq_scalarizedDomain`, `detectionScalarizedDomain_eq`,
  `detectionTangentContactSet_eq_pair`, `detectionTangentContactSet_gt_eq_singleton`,
  `optimalPowerDist`, `isSensingOptimalDist_optimalPowerDist_of_le`,
  `isSensingOptimalDist_optimalPowerDist_of_ge`, `integral_maxDetectionCurve_le_optimalPowerDist`,
  `maxDetectionCurve_lt_integral_optimalPowerDist_of_lt`,
  `eq_optimalPowerDist_of_isSensingOptimalDist`,
  `detectionScalarizedDomain_eq_Ici_of_exp_neg_two_le`,
  `isSensingOptimalDist_dirac_of_exp_neg_two_le`,
  `eq_dirac_of_isSensingOptimalDist_of_exp_neg_two_le`

## Formalization notes

* **Note 1 (Eq. (29), line 330)**: The paper writes $P < -\frac{\ln P_{\mathrm{FA}}}{2\alpha^3} -
  \frac{1}{\alpha} = P_*$ for convexity of $f(P)$. Because $\alpha^2$ cancels in $f''(P) = 0$, the
  true inflection point is $P_* = -\frac{\ln P_{\mathrm{FA}}}{2\alpha} - \frac{1}{\alpha}$
  (`inflectionThreshold`), matching Eq. (29) at $\alpha = 1$
  (`paperInflectionThreshold_eq_inflectionThreshold_of_eq_one`) and witnessed for $\alpha = 2$,
  $P_{\mathrm{FA}} = e^{-8}$ by `erratum1_not_concave_above_paperInflectionThreshold`.
* **Note 2 (Eqs. (32)--(34), lines 341--376)**: For $P \le P_{\mathrm{t}}$, the displayed 1D
  distribution in Eq. (32) (line 346) swaps $(P_{\mathrm{t}} - P)/P_{\mathrm{t}}$ and
  $P/P_{\mathrm{t}}$ on $P_{\mathrm{t}}$ and $0$, and for $P \ge P_{\mathrm{t}}$ (line 347) writes
  $P_{\mathrm{t}}$ instead of $P$. `optimalPowerDist` uses `twoPointWeight₁ 0 Pt P` on $0$,
  `twoPointWeight₂ 0 Pt P` on $P_{\mathrm{t}}$, and places the $P \ge P_{\mathrm{t}}$ atom at $P$.
* **Note 4 ($0 < P_{\mathrm{FA}} < e^{-2}$)**: Positivity $P_* > 0$ and existence of a positive
  tangent point $P_{\mathrm{t}}$ require $P_{\mathrm{FA}} < e^{-2}$; the complementary global
  concavity regime $e^{-2} \le P_{\mathrm{FA}} < 1$ is proved in Section 5 below. See
  `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix

/-! ### 1. Maximum-Eigenvalue Detection Curve $f(P)$ and Bridge to `MimoDetection` -/

section MaxDetectionCurve

/-- The effective principal-eigenmode radar channel gain
$\alpha = \frac{\overline{A^2} T}{N_0}
\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}})$ (Eq. (28)). -/
noncomputable def maxChannelGain {Ns M : ℕ} [Nonempty (Fin M)] (A2Bar T N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) : ℝ :=
  (A2Bar * T / N0) * (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue

theorem maxChannelGain_def {Ns M : ℕ} [Nonempty (Fin M)] (A2Bar T N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    maxChannelGain A2Bar T N0 Hs =
      (A2Bar * T / N0) * (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue := by rfl

/-- `maxChannelGain` equals `radarSNR` evaluated at
$\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}})$. -/
theorem maxChannelGain_eq_radarSNR {Ns M : ℕ} [Nonempty (Fin M)] (A2Bar T N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    maxChannelGain A2Bar T N0 Hs =
      radarSNR A2Bar T N0 (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue := by
  rw [maxChannelGain_def, radarSNR_def]

/-- For $\overline{A^2}, T, N_0 \ge 0$, the effective channel gain $\alpha$ is nonnegative. -/
theorem maxChannelGain_nonneg {Ns M : ℕ} [Nonempty (Fin M)] {A2Bar T N0 : ℝ}
    (hA : 0 ≤ A2Bar) (hT : 0 ≤ T) (hN0 : 0 ≤ N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    0 ≤ maxChannelGain A2Bar T N0 Hs := by
  rw [maxChannelGain_def]
  let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  obtain ⟨i₀, hi₀⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hlam : 0 ≤ hG.maxEigenvalue := by
    rw [← hi₀]; exact (Matrix.posSemidef_conjTranspose_mul_self Hs).eigenvalues_nonneg i₀
  positivity

/-- The maximum fixed-power detection probability function
$f(P) = P_{\mathrm{d}}(\alpha P) = P_{\mathrm{FA}}^{(1 + \alpha P)^{-1}}$ (Eq. (28)). -/
noncomputable def maxDetectionCurve (pFA α P : ℝ) : ℝ := detectionProb pFA (α * P)

theorem maxDetectionCurve_def (pFA α P : ℝ) :
    maxDetectionCurve pFA α P = detectionProb pFA (α * P) := by rfl

/-- At zero transmit power ($P = 0$), $f(0) = P_{\mathrm{FA}}$. -/
@[simp, grind =]
theorem maxDetectionCurve_zero (pFA α : ℝ) : maxDetectionCurve pFA α 0 = pFA := by
  rw [maxDetectionCurve_def, mul_zero, detectionProb_zero]

/-- Exponential representation $f(P) = \exp\!\left(\frac{\ln P_{\mathrm{FA}}}{1 + \alpha P}\right)$
for $P_{\mathrm{FA}} > 0$. -/
theorem maxDetectionCurve_eq_exp {pFA : ℝ} (hp : 0 < pFA) (α P : ℝ) :
    maxDetectionCurve pFA α P = Real.exp (Real.log pFA / (1 + α * P)) := by
  rw [maxDetectionCurve_def, detectionProb_eq_exp hp]

/-- For $P_{\mathrm{FA}} > 0$, $f(P) > 0$. -/
theorem maxDetectionCurve_pos {pFA : ℝ} (hp : 0 < pFA) (α P : ℝ) :
    0 < maxDetectionCurve pFA α P :=
  detectionProb_pos hp (α * P)

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha P > -1$, $f(P) < 1$. -/
theorem maxDetectionCurve_lt_one {pFA α P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hαP : -1 < α * P) : maxDetectionCurve pFA α P < 1 :=
  detectionProb_lt_one hp0 hp1 hαP

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f(P)$ is strictly increasing on $[0, \infty)$
(line 328). -/
theorem strictMonoOn_maxDetectionCurve {pFA α : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) : StrictMonoOn (maxDetectionCurve pFA α) (Set.Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  rw [Set.mem_Ici] at hP₁ hP₂
  rw [maxDetectionCurve_def, maxDetectionCurve_def]
  have hρ₁ : -1 < α * P₁ := by linarith [mul_nonneg hα.le hP₁]
  have hρ₂ : -1 < α * P₂ := by linarith [mul_nonneg hα.le hP₂]
  exact (detectionProb_lt_detectionProb_iff hp0 hp1 hρ₁ hρ₂).mpr (mul_lt_mul_of_pos_left hlt hα)

/-- Strict monotonicity equivalence for $f$ on $[0, \infty)$: $f(P_1) < f(P_2) \iff P_1 < P_2$. -/
theorem maxDetectionCurve_lt_iff {pFA α P₁ P₂ : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    maxDetectionCurve pFA α P₁ < maxDetectionCurve pFA α P₂ ↔ P₁ < P₂ :=
  (strictMonoOn_maxDetectionCurve hp0 hp1 hα).lt_iff_lt hP₁ hP₂

/-- Monotonicity equivalence for $f$ on $[0, \infty)$: $f(P_1) \le f(P_2) \iff P_1 \le P_2$. -/
theorem maxDetectionCurve_le_iff {pFA α P₁ P₂ : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    maxDetectionCurve pFA α P₁ ≤ maxDetectionCurve pFA α P₂ ↔ P₁ ≤ P₂ :=
  (strictMonoOn_maxDetectionCurve hp0 hp1 hα).le_iff_le hP₁ hP₂

/-- For $\mathbf{R} \in \mathrm{fixedPowerCovSet}(M, P)$ and $\overline{A^2}, T, N_0 \ge 0$, the
radar SNR is bounded above by $\alpha P$. -/
theorem radarSNR_le_maxChannelGain_mul_power {Ns M : ℕ} [Nonempty (Fin M)]
    {A2Bar T N0 P : ℝ} (hA : 0 ≤ A2Bar) (hT : 0 ≤ T) (hN0 : 0 ≤ N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R ∈ fixedPowerCovSet M P) :
    radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re ≤
      maxChannelGain A2Bar T N0 Hs * P := by
  rw [mem_fixedPowerCovSet_iff] at hR
  rw [radarSNR_def, maxChannelGain_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (trace_channelCov_le_maxEigenvalue_mul_power Hs hR.1 hR.2) (by positivity)

/-- **Bridge upper bound (`MimoDetection` to `maxDetectionCurve`)**: for $0 < P_{\mathrm{FA}} < 1$,
$\overline{A^2} \ge 0$, $T > 0$, $N_0 > 0$, and $\mathbf{R} \in \mathrm{fixedPowerCovSet}(M, P)$,
the CFAR detection probability is bounded above by $f(P)$ (Eqs. (21)--(28)). -/
theorem detectionProb_le_maxDetectionCurve {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hA : 0 ≤ A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R ∈ fixedPowerCovSet M P) :
    detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re) ≤
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P := by
  have hR_mem := mem_fixedPowerCovSet_iff.mp hR
  have hP_nonneg : 0 ≤ P := by
    rw [← hR_mem.2]; exact (Complex.nonneg_iff.mp hR_mem.1.trace_nonneg).1
  have hρ_nonneg : 0 ≤ radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re :=
    radarSNR_nonneg hA hT.le hN0.le (trace_channelCov_re_nonneg Hs hR_mem.1)
  have hα_nonneg : 0 ≤ maxChannelGain A2Bar T N0 Hs := maxChannelGain_nonneg hA hT.le hN0.le Hs
  have hρ₁ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re := by linarith
  have hρ₂ : -1 < maxChannelGain A2Bar T N0 Hs * P := by linarith [mul_nonneg hα_nonneg hP_nonneg]
  rw [maxDetectionCurve_def, detectionProb_le_detectionProb_iff hp0 hp1 hρ₁ hρ₂]
  exact radarSNR_le_maxChannelGain_mul_power hA hT.le hN0.le Hs hR

/-- Along any unit principal eigenvector $\mathbf{u}_{\max}$ of
$\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$, the rank-one covariance matrix
$P\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$ attains detection probability $f(P)$. -/
theorem detectionProb_rankOneOptCov_eq_maxDetectionCurve {Ns M : ℕ} [Nonempty (Fin M)]
    (pFA A2Bar T N0 P : ℝ) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hs.conjTranspose * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    detectionProb pFA
        (radarSNR A2Bar T N0
          (Matrix.trace (Hs * rankOneOptCov P u_max * Hs.conjTranspose)).re) =
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P := by
  rw [maxDetectionCurve_def, trace_channelCov_re_eq,
    trace_mul_rankOneOptCov_re (Hs.conjTranspose * Hs) P
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue hu hGu,
    radarSNR_def, maxChannelGain_def, mul_assoc]

/-- For every transmit power $P \ge 0$, there exists $\mathbf{R} \in
\mathrm{fixedPowerCovSet}(M, P)$ attaining the maximum detection probability $f(P)$. -/
theorem exists_cov_detectionProb_eq_maxDetectionCurve {Ns M : ℕ} [Nonempty (Fin M)]
    (pFA A2Bar T N0 : ℝ) {P : ℝ} (hP : 0 ≤ P) (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    ∃ R ∈ fixedPowerCovSet M P,
      detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re) =
        maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  obtain ⟨i₀, hi₀⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u_max : Fin M → ℂ := fun j ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀
  have hu : star u_max ⬝ᵥ u_max = 1 :=
    dotProduct_star_eigenvectorUnitary_col_self (Hs.conjTranspose * Hs) hG i₀
  have hGu : (Hs.conjTranspose * Hs) *ᵥ u_max = (hG.maxEigenvalue : ℂ) • u_max := by
    rw [← hi₀]; exact mulVec_eigenvectorUnitary_col (Hs.conjTranspose * Hs) hG i₀
  exact ⟨rankOneOptCov P u_max, rankOneOptCov_mem_fixedPowerCovSet hP hu,
    detectionProb_rankOneOptCov_eq_maxDetectionCurve pFA A2Bar T N0 P Hs hu hGu⟩

end MaxDetectionCurve

/-! ### 2. First and Second Derivatives of $f(P)$, Inflection Point $P_*$, and Note 1 -/

section DerivativesAndInflection

/-- The first derivative $f'(P) = -\frac{\alpha \ln P_{\mathrm{FA}}}{(1 + \alpha P)^2} f(P)$. -/
noncomputable def maxDetectionCurveDeriv (pFA α P : ℝ) : ℝ :=
  -(α * Real.log pFA) / (1 + α * P) ^ 2 * maxDetectionCurve pFA α P

theorem maxDetectionCurveDeriv_def (pFA α P : ℝ) :
    maxDetectionCurveDeriv pFA α P =
      -(α * Real.log pFA) / (1 + α * P) ^ 2 * maxDetectionCurve pFA α P := by rfl

/-- The second derivative
$f''(P) = \frac{\alpha^2 (-\ln P_{\mathrm{FA}}) f(P)}{(1 + \alpha P)^4}
(-\ln P_{\mathrm{FA}} - 2(1 + \alpha P))$. -/
noncomputable def maxDetectionCurveDeriv2 (pFA α P : ℝ) : ℝ :=
  α ^ 2 * (-Real.log pFA) * maxDetectionCurve pFA α P / (1 + α * P) ^ 4 *
    (-Real.log pFA - 2 * (1 + α * P))

theorem maxDetectionCurveDeriv2_def (pFA α P : ℝ) :
    maxDetectionCurveDeriv2 pFA α P =
      α ^ 2 * (-Real.log pFA) * maxDetectionCurve pFA α P / (1 + α * P) ^ 4 *
        (-Real.log pFA - 2 * (1 + α * P)) := by rfl

private theorem hasDerivAt_one_add_mul (α P : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + α * x) α P :=
  (hasDerivAt_const_mul α).const_add 1

/-- For $P_{\mathrm{FA}} > 0$ and $1 + \alpha P \ne 0$, $f$ has derivative
`maxDetectionCurveDeriv pFA α P` at $P$. -/
theorem hasDerivAt_maxDetectionCurve {pFA α P : ℝ} (hp : 0 < pFA) (hdenom : 1 + α * P ≠ 0) :
    HasDerivAt (maxDetectionCurve pFA α) (maxDetectionCurveDeriv pFA α P) P := by
  have hfun : maxDetectionCurve pFA α = fun x ↦ Real.exp (Real.log pFA / (1 + α * x)) :=
    funext fun x ↦ maxDetectionCurve_eq_exp hp α x
  have hexp :=
    ((hasDerivAt_const P (Real.log pFA)).fun_div (hasDerivAt_one_add_mul α P) hdenom).exp
  rw [← hfun] at hexp
  refine hexp.congr_deriv ?_
  rw [maxDetectionCurveDeriv_def, maxDetectionCurve_eq_exp hp]
  ring

/-- Closed-form expression for `deriv (maxDetectionCurve pFA α) P`. -/
theorem deriv_maxDetectionCurve {pFA α P : ℝ} (hp : 0 < pFA) (hdenom : 1 + α * P ≠ 0) :
    deriv (maxDetectionCurve pFA α) P = maxDetectionCurveDeriv pFA α P :=
  (hasDerivAt_maxDetectionCurve hp hdenom).deriv

/-- For $0 < P_{\mathrm{FA}} < 1$, $\alpha > 0$, and $P \ge 0$, $f'(P) > 0$. -/
theorem maxDetectionCurveDeriv_pos {pFA α P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP : 0 ≤ P) : 0 < maxDetectionCurveDeriv pFA α P := by
  rw [maxDetectionCurveDeriv_def]
  have hlog : Real.log pFA < 0 := Real.log_neg hp0 hp1
  have hnum : 0 < -(α * Real.log pFA) := by nlinarith
  exact mul_pos (div_pos hnum (by positivity)) (maxDetectionCurve_pos hp0 α P)

/-- For $P_{\mathrm{FA}} > 0$ and $1 + \alpha P \ne 0$, $f'$ has derivative
`maxDetectionCurveDeriv2 pFA α P` at $P$. -/
theorem hasDerivAt_maxDetectionCurveDeriv {pFA α P : ℝ} (hp : 0 < pFA)
    (hdenom : 1 + α * P ≠ 0) :
    HasDerivAt (maxDetectionCurveDeriv pFA α) (maxDetectionCurveDeriv2 pFA α P) P := by
  have hpow := (hasDerivAt_one_add_mul α P).fun_pow 2
  have hquot := (hasDerivAt_const P (-(α * Real.log pFA))).fun_div hpow (pow_ne_zero 2 hdenom)
  have hprod := hquot.fun_mul (hasDerivAt_maxDetectionCurve hp hdenom)
  refine hprod.congr_deriv ?_
  rw [maxDetectionCurveDeriv_def, maxDetectionCurveDeriv2_def]
  field_simp; ring

/-- Closed-form expression for `deriv (maxDetectionCurveDeriv pFA α) P`. -/
theorem deriv_maxDetectionCurveDeriv {pFA α P : ℝ} (hp : 0 < pFA) (hdenom : 1 + α * P ≠ 0) :
    deriv (maxDetectionCurveDeriv pFA α) P = maxDetectionCurveDeriv2 pFA α P :=
  (hasDerivAt_maxDetectionCurveDeriv hp hdenom).deriv

/-- The exact inflection threshold $P_* = -\frac{\ln P_{\mathrm{FA}}}{2\alpha} - \frac{1}{\alpha}$
where $f''(P_*) = 0$ (corrected Eq. (29)). -/
noncomputable def inflectionThreshold (pFA α : ℝ) : ℝ := -Real.log pFA / (2 * α) - 1 / α

theorem inflectionThreshold_def (pFA α : ℝ) :
    inflectionThreshold pFA α = -Real.log pFA / (2 * α) - 1 / α := by rfl

/-- The paper's displayed threshold formula
$P_*^{\mathrm{paper}} = -\frac{\ln P_{\mathrm{FA}}}{2\alpha^3} - \frac{1}{\alpha}$ in Eq. (29). -/
noncomputable def paperInflectionThreshold (pFA α : ℝ) : ℝ := -Real.log pFA / (2 * α ^ 3) - 1 / α

theorem paperInflectionThreshold_def (pFA α : ℝ) :
    paperInflectionThreshold pFA α = -Real.log pFA / (2 * α ^ 3) - 1 / α := by rfl

/-- When $\alpha = 1$, the paper's Eq. (29) formula coincides with `inflectionThreshold`. -/
theorem paperInflectionThreshold_eq_inflectionThreshold_of_eq_one (pFA : ℝ) :
    paperInflectionThreshold pFA 1 = inflectionThreshold pFA 1 := by
  norm_num [paperInflectionThreshold_def, inflectionThreshold_def]

/-- Factorization of $f''(P)$ in terms of $P_* - P$. -/
theorem maxDetectionCurveDeriv2_eq_mul_sub {α : ℝ} (hα : α ≠ 0) (pFA P : ℝ) :
    maxDetectionCurveDeriv2 pFA α P =
      (2 * α ^ 3 * (-Real.log pFA) * maxDetectionCurve pFA α P / (1 + α * P) ^ 4) *
        (inflectionThreshold pFA α - P) := by
  rw [maxDetectionCurveDeriv2_def, inflectionThreshold_def]; field_simp; ring

private theorem maxDetectionCurveDeriv2_prefactor_pos {pFA α P : ℝ}
    (hp0 : 0 < pFA) (hp1 : pFA < 1) (hα : 0 < α) (hP : -1 / α < P) :
    0 < 2 * α ^ 3 * (-Real.log pFA) * maxDetectionCurve pFA α P / (1 + α * P) ^ 4 := by
  have hlog : 0 < -Real.log pFA := neg_pos.mpr (Real.log_neg hp0 hp1)
  have h1 : -1 < P * α := (div_lt_iff₀ hα).mp hP
  have hdenom : 0 < 1 + α * P := by linarith
  have hf : 0 < maxDetectionCurve pFA α P := maxDetectionCurve_pos hp0 α P
  positivity

/-- For $0 < P_{\mathrm{FA}} < 1$, $\alpha > 0$, and $P > -1/\alpha$, $f''(P) > 0 \iff P < P_*$. -/
theorem maxDetectionCurveDeriv2_pos_iff {pFA α P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP : -1 / α < P) :
    0 < maxDetectionCurveDeriv2 pFA α P ↔ P < inflectionThreshold pFA α := by
  rw [maxDetectionCurveDeriv2_eq_mul_sub hα.ne' pFA P,
    mul_pos_iff_of_pos_left (maxDetectionCurveDeriv2_prefactor_pos hp0 hp1 hα hP), sub_pos]

/-- For $0 < P_{\mathrm{FA}} < 1$, $\alpha > 0$, and $P > -1/\alpha$, $f''(P) < 0 \iff P > P_*$. -/
theorem maxDetectionCurveDeriv2_neg_iff {pFA α P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP : -1 / α < P) :
    maxDetectionCurveDeriv2 pFA α P < 0 ↔ inflectionThreshold pFA α < P := by
  have hpre := maxDetectionCurveDeriv2_prefactor_pos hp0 hp1 hα hP
  rw [maxDetectionCurveDeriv2_eq_mul_sub hα.ne' pFA P]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hpre.le),
    fun h ↦ mul_neg_of_pos_of_neg hpre (sub_neg.mpr h)⟩

/-- For $0 < P_{\mathrm{FA}} < 1$, $\alpha > 0$, and $P > -1/\alpha$, $f''(P) = 0 \iff P = P_*$. -/
theorem maxDetectionCurveDeriv2_eq_zero_iff {pFA α P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) (hP : -1 / α < P) :
    maxDetectionCurveDeriv2 pFA α P = 0 ↔ P = inflectionThreshold pFA α := by
  rw [maxDetectionCurveDeriv2_eq_mul_sub hα.ne' pFA P, mul_eq_zero,
    or_iff_right (maxDetectionCurveDeriv2_prefactor_pos hp0 hp1 hα hP).ne', sub_eq_zero, eq_comm]

private theorem one_add_mul_ne_zero_of_nonneg {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    1 + α * P ≠ 0 := by linarith [mul_nonneg hα.le hP]

private theorem continuousOn_maxDetectionCurve_Ici {pFA α : ℝ} (hp : 0 < pFA) (hα : 0 < α) :
    ContinuousOn (maxDetectionCurve pFA α) (Set.Ici 0) :=
  fun _ hP ↦ (hasDerivAt_maxDetectionCurve hp
    (one_add_mul_ne_zero_of_nonneg hα hP)).continuousAt.continuousWithinAt

private theorem continuousOn_maxDetectionCurveDeriv_Ici {pFA α : ℝ} (hp : 0 < pFA) (hα : 0 < α) :
    ContinuousOn (maxDetectionCurveDeriv pFA α) (Set.Ici 0) :=
  fun _ hP ↦ (hasDerivAt_maxDetectionCurveDeriv hp
    (one_add_mul_ne_zero_of_nonneg hα hP)).continuousAt.continuousWithinAt

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f'(P)$ is strictly increasing on $[0, P_*]$. -/
theorem strictMonoOn_maxDetectionCurveDeriv_Iic {pFA α : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) :
    StrictMonoOn (maxDetectionCurveDeriv pFA α) (Set.Icc 0 (inflectionThreshold pFA α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (inflectionThreshold pFA α))
    ((continuousOn_maxDetectionCurveDeriv_Ici hp0 hα).mono Set.Icc_subset_Ici_self) ?_
  intro P hP; rw [interior_Icc] at hP
  have hP_gt : -1 / α < P := by
    linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hα, hP.1]
  rw [deriv_maxDetectionCurveDeriv hp0 (one_add_mul_ne_zero_of_nonneg hα hP.1.le)]
  exact (maxDetectionCurveDeriv2_pos_iff hp0 hp1 hα hP_gt).mpr hP.2

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f(P)$ is strictly convex on $[0, P_*]$. -/
theorem strictConvexOn_maxDetectionCurve_Icc {pFA α : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Icc 0 (inflectionThreshold pFA α)) (maxDetectionCurve pFA α) := by
  have hcongr : Set.EqOn (deriv (maxDetectionCurve pFA α)) (maxDetectionCurveDeriv pFA α)
      (interior (Set.Icc 0 (inflectionThreshold pFA α))) := by
    intro P hP; rw [interior_Icc] at hP
    exact deriv_maxDetectionCurve hp0 (one_add_mul_ne_zero_of_nonneg hα hP.1.le)
  exact (((strictMonoOn_maxDetectionCurveDeriv_Iic hp0 hp1 hα).mono interior_subset).congr
    hcongr.symm).strictConvexOn_of_deriv (convex_Icc 0 (inflectionThreshold pFA α))
    ((continuousOn_maxDetectionCurve_Ici hp0 hα).mono Set.Icc_subset_Ici_self)

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f'(P)$ is strictly decreasing on
$[\max(0, P_*), \infty)$. -/
theorem strictAntiOn_maxDetectionCurveDeriv_Ici {pFA α : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) :
    StrictAntiOn (maxDetectionCurveDeriv pFA α) (Set.Ici (max 0 (inflectionThreshold pFA α))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (max 0 (inflectionThreshold pFA α)))
    ((continuousOn_maxDetectionCurveDeriv_Ici hp0 hα).mono
      (Set.Ici_subset_Ici.mpr (le_max_left 0 _))) ?_
  intro P hP; rw [interior_Ici, Set.mem_Ioi] at hP
  have hP0 : 0 < P := lt_of_le_of_lt (le_max_left 0 _) hP
  have hP_gt_inf : inflectionThreshold pFA α < P := lt_of_le_of_lt (le_max_right 0 _) hP
  have hP_gt : -1 / α < P := by linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hα]
  rw [deriv_maxDetectionCurveDeriv hp0 (one_add_mul_ne_zero_of_nonneg hα hP0.le)]
  exact (maxDetectionCurveDeriv2_neg_iff hp0 hp1 hα hP_gt).mpr hP_gt_inf

/-- For $0 < P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f(P)$ is strictly concave on
$[\max(0, P_*), \infty)$. -/
theorem strictConcaveOn_maxDetectionCurve_Ici {pFA α : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ici (max 0 (inflectionThreshold pFA α))) (maxDetectionCurve pFA α) := by
  have hcongr : Set.EqOn (deriv (maxDetectionCurve pFA α)) (maxDetectionCurveDeriv pFA α)
      (interior (Set.Ici (max 0 (inflectionThreshold pFA α)))) := by
    intro P hP; rw [interior_Ici, Set.mem_Ioi] at hP
    exact deriv_maxDetectionCurve hp0
      (one_add_mul_ne_zero_of_nonneg hα ((le_max_left 0 _).trans hP.le))
  exact (((strictAntiOn_maxDetectionCurveDeriv_Ici hp0 hp1 hα).mono interior_subset).congr
    hcongr.symm).strictConcaveOn_of_deriv (convex_Ici (max 0 (inflectionThreshold pFA α)))
    ((continuousOn_maxDetectionCurve_Ici hp0 hα).mono (Set.Ici_subset_Ici.mpr (le_max_left 0 _)))

private theorem maxDetectionCurve_lt_add_deriv_mul_of_ge_max {pFA α P Q : ℝ}
    (hp0 : 0 < pFA) (hp1 : pFA < 1) (hα : 0 < α)
    (hP : max 0 (inflectionThreshold pFA α) ≤ P)
    (hQ : max 0 (inflectionThreshold pFA α) ≤ Q) (hne : Q ≠ P) :
    maxDetectionCurve pFA α Q <
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (Q - P) := by
  have hP0 : 0 ≤ P := (le_max_left 0 _).trans hP
  have hanti := strictAntiOn_maxDetectionCurveDeriv_Ici hp0 hp1 hα
  let ψ : ℝ → ℝ := fun x ↦
    (maxDetectionCurve pFA α P - maxDetectionCurveDeriv pFA α P * P) +
      maxDetectionCurveDeriv pFA α P * x - maxDetectionCurve pFA α x
  have hψP : ψ P = 0 := by dsimp only [ψ]; ring
  have hderiv_ψ : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt ψ (maxDetectionCurveDeriv pFA α P - maxDetectionCurveDeriv pFA α x) x :=
    fun x hx ↦ ((hasDerivAt_const_mul (maxDetectionCurveDeriv pFA α P)).const_add
      (maxDetectionCurve pFA α P - maxDetectionCurveDeriv pFA α P * P)).sub
      (hasDerivAt_maxDetectionCurve hp0 (one_add_mul_ne_zero_of_nonneg hα hx))
  have hcont_ψ : ContinuousOn ψ (Set.Ici 0) :=
    fun x hx ↦ (hderiv_ψ x hx).continuousAt.continuousWithinAt
  have hψQ : 0 < ψ Q := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti_ψ : StrictAntiOn ψ (Set.Icc (max 0 (inflectionThreshold pFA α)) P) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc (max 0 (inflectionThreshold pFA α)) P)
          (hcont_ψ.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr (le_max_left 0 _)))) ?_
        intro x hx; rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := (le_max_left 0 _).trans hx.1.le
        rw [(hderiv_ψ x hx0).deriv, sub_neg]; exact hanti hx.1.le hP hx.2
      simpa only [hψP] using hanti_ψ ⟨hQ, hlt.le⟩ ⟨hP, le_rfl⟩ hlt
    · have hmono_ψ : StrictMonoOn ψ (Set.Ici P) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici P)
          (hcont_ψ.mono (Set.Ici_subset_Ici.mpr hP0)) ?_
        intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
        have hx0 : 0 ≤ x := hP0.trans hx.le
        rw [(hderiv_ψ x hx0).deriv, sub_pos]; exact hanti hP (hP.trans hx.le) hx
      simpa only [hψP] using hmono_ψ le_rfl hgt.le hgt
  dsimp only [ψ] at hψQ; linarith

/-- **Note 1 Witness (Eq. (29))**: for $\alpha = 2$ and $P_{\mathrm{FA}} = e^{-8}$,
$P_*^{\mathrm{paper}} = 0$ whereas $P_* = 3/2$, $f''(1) > 0$, $f$ is strictly convex on
$[0, 3/2]$, and $f$ is not concave on $(P_*^{\mathrm{paper}}, \infty) = (0, \infty)$. -/
theorem erratum1_not_concave_above_paperInflectionThreshold :
    let pFA := Real.exp (-8)
    let α := (2 : ℝ)
    0 < pFA ∧ pFA < 1 ∧ 0 < α ∧
      paperInflectionThreshold pFA α = 0 ∧
      inflectionThreshold pFA α = 3 / 2 ∧
      0 < maxDetectionCurveDeriv2 pFA α 1 ∧
      StrictConvexOn ℝ (Set.Icc 0 (3 / 2)) (maxDetectionCurve pFA α) ∧
      ¬ ConcaveOn ℝ (Set.Ioi (paperInflectionThreshold pFA α)) (maxDetectionCurve pFA α) := by
  intro pFA α
  have hp0 : 0 < pFA := Real.exp_pos (-8)
  have hp1 : pFA < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hα : 0 < α := by norm_num
  have hpaper : paperInflectionThreshold pFA α = 0 := by
    rw [paperInflectionThreshold_def, Real.log_exp]; norm_num [α]
  have htrue : inflectionThreshold pFA α = 3 / 2 := by
    rw [inflectionThreshold_def, Real.log_exp]; norm_num [α]
  have hderiv2 : 0 < maxDetectionCurveDeriv2 pFA α 1 := by
    refine (maxDetectionCurveDeriv2_pos_iff hp0 hp1 hα (by norm_num [α])).mpr ?_
    rw [htrue]; norm_num
  have hconv : StrictConvexOn ℝ (Set.Icc 0 (3 / 2)) (maxDetectionCurve pFA α) := by
    rw [← htrue]; exact strictConvexOn_maxDetectionCurve_Icc hp0 hp1 hα
  have hnot_conc :
      ¬ ConcaveOn ℝ (Set.Ioi (paperInflectionThreshold pFA α)) (maxDetectionCurve pFA α) := by
    rw [hpaper]; intro hconc
    have hlt :
        maxDetectionCurve pFA α ((1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (3 / 2 : ℝ)) <
          (1 / 2 : ℝ) • maxDetectionCurve pFA α (1 / 2) +
            (1 / 2 : ℝ) • maxDetectionCurve pFA α (3 / 2) :=
      hconv.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hle :
        (1 / 2 : ℝ) • maxDetectionCurve pFA α (1 / 2) +
            (1 / 2 : ℝ) • maxDetectionCurve pFA α (3 / 2) ≤
          maxDetectionCurve pFA α ((1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (3 / 2 : ℝ)) :=
      hconc.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨hp0, hp1, hα, hpaper, htrue, hderiv2, hconv, hnot_conc⟩

end DerivativesAndInflection

/-! ### 3. Tangent Equation (Eq. (31)), Unique Tangent Point $P_{\mathrm{t}}$,
and Supporting Envelope -/

section TangentPointAndEnvelope

/-- A positive transmit power $P_{\mathrm{t}} > 0$ satisfies the tangent equation Eq. (31)
(line 338): $f'(P_{\mathrm{t}})\,P_{\mathrm{t}} + f(0) = f(P_{\mathrm{t}})$. -/
def IsTangentPoint (pFA α Pt : ℝ) : Prop :=
  0 < Pt ∧
    maxDetectionCurveDeriv pFA α Pt * Pt + maxDetectionCurve pFA α 0 =
      maxDetectionCurve pFA α Pt

theorem isTangentPoint_def (pFA α Pt : ℝ) :
    IsTangentPoint pFA α Pt = (0 < Pt ∧
      maxDetectionCurveDeriv pFA α Pt * Pt + maxDetectionCurve pFA α 0 =
        maxDetectionCurve pFA α Pt) := by rfl

theorem isTangentPoint_iff (pFA α Pt : ℝ) :
    IsTangentPoint pFA α Pt ↔ 0 < Pt ∧
      maxDetectionCurveDeriv pFA α Pt * Pt + maxDetectionCurve pFA α 0 =
        maxDetectionCurve pFA α Pt := by rfl

/-- The tangent residual function $h(P) = f(P) - f(0) - P\,f'(P)$. -/
noncomputable def tangentResidual (pFA α P : ℝ) : ℝ :=
  maxDetectionCurve pFA α P - maxDetectionCurve pFA α 0 - P * maxDetectionCurveDeriv pFA α P

theorem tangentResidual_def (pFA α P : ℝ) :
    tangentResidual pFA α P = maxDetectionCurve pFA α P - maxDetectionCurve pFA α 0 -
      P * maxDetectionCurveDeriv pFA α P := by rfl

@[simp, grind =]
theorem tangentResidual_zero (pFA α : ℝ) : tangentResidual pFA α 0 = 0 := by
  simp [tangentResidual_def]

/-- Characterization of `IsTangentPoint` as a positive root of `tangentResidual`. -/
theorem isTangentPoint_iff_tangentResidual_eq_zero (pFA α Pt : ℝ) :
    IsTangentPoint pFA α Pt ↔ 0 < Pt ∧ tangentResidual pFA α Pt = 0 := by
  rw [isTangentPoint_iff, tangentResidual_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $P_{\mathrm{FA}} > 0$ and $1 + \alpha P \ne 0$, $h(P) = f(P) - f(0) - P\,f'(P)$ has
derivative $h'(P) = -P\,f''(P)$ at $P$. -/
theorem hasDerivAt_tangentResidual {pFA α P : ℝ} (hp : 0 < pFA) (hdenom : 1 + α * P ≠ 0) :
    HasDerivAt (tangentResidual pFA α) (-P * maxDetectionCurveDeriv2 pFA α P) P := by
  have hf := hasDerivAt_maxDetectionCurve hp hdenom
  have hf0 : HasDerivAt (fun _ : ℝ ↦ maxDetectionCurve pFA α 0) 0 P :=
    hasDerivAt_const P (maxDetectionCurve pFA α 0)
  have hmul : HasDerivAt (fun x : ℝ ↦ x * maxDetectionCurveDeriv pFA α x)
      (1 * maxDetectionCurveDeriv pFA α P + P * maxDetectionCurveDeriv2 pFA α P) P :=
    (hasDerivAt_id P).mul (hasDerivAt_maxDetectionCurveDeriv hp hdenom)
  refine ((hf.sub hf0).sub hmul).congr_deriv ?_; ring

/-- Closed-form expression for `deriv (tangentResidual pFA α) P`. -/
theorem deriv_tangentResidual {pFA α P : ℝ} (hp : 0 < pFA) (hdenom : 1 + α * P ≠ 0) :
    deriv (tangentResidual pFA α) P = -P * maxDetectionCurveDeriv2 pFA α P :=
  (hasDerivAt_tangentResidual hp hdenom).deriv

/-- When $0 < P_{\mathrm{FA}} < e^{-2}$, $P_{\mathrm{FA}} < 1$. -/
theorem lt_one_of_lt_exp_neg_two {pFA : ℝ} (hp2 : pFA < Real.exp (-2)) : pFA < 1 :=
  hp2.trans (Real.exp_lt_one_iff.mpr (by norm_num))

/-- When $0 < P_{\mathrm{FA}} < e^{-2}$ and $\alpha > 0$, $0 < P_*$. -/
theorem inflectionThreshold_pos {pFA α : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2))
    (hα : 0 < α) : 0 < inflectionThreshold pFA α := by
  have hlog : Real.log pFA < -2 := by
    simpa only [Real.log_exp] using Real.log_lt_log hp0 hp2
  have hrewrite : inflectionThreshold pFA α = (-Real.log pFA - 2) / (2 * α) := by
    rw [inflectionThreshold_def]; field_simp
  rw [hrewrite]; exact div_pos (by linarith) (by positivity)

private theorem continuousOn_tangentResidual_Ici {pFA α : ℝ} (hp : 0 < pFA) (hα : 0 < α) :
    ContinuousOn (tangentResidual pFA α) (Set.Ici 0) :=
  fun _ hP ↦ (hasDerivAt_tangentResidual hp
    (one_add_mul_ne_zero_of_nonneg hα hP)).continuousAt.continuousWithinAt

/-- For $0 < P_{\mathrm{FA}} < e^{-2}$ and $\alpha > 0$, $h(P)$ is strictly decreasing on
$[0, P_*]$. -/
theorem strictAntiOn_tangentResidual_Icc {pFA α : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) :
    StrictAntiOn (tangentResidual pFA α) (Set.Icc 0 (inflectionThreshold pFA α)) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (inflectionThreshold pFA α))
    ((continuousOn_tangentResidual_Ici hp0 hα).mono Set.Icc_subset_Ici_self) ?_
  intro P hP; rw [interior_Icc] at hP
  have hP_gt : -1 / α < P := by
    linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hα, hP.1]
  rw [deriv_tangentResidual hp0 (one_add_mul_ne_zero_of_nonneg hα hP.1.le)]
  have hf2 : 0 < maxDetectionCurveDeriv2 pFA α P :=
    (maxDetectionCurveDeriv2_pos_iff hp0 hp1 hα hP_gt).mpr hP.2
  nlinarith [hP.1]

/-- For $0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$, and $0 < P \le P_*$, $h(P) < 0$. -/
theorem tangentResidual_neg_of_le_inflectionThreshold {pFA α P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hP0 : 0 < P)
    (hP_le : P ≤ inflectionThreshold pFA α) : tangentResidual pFA α P < 0 := by
  simpa only [tangentResidual_zero] using
    strictAntiOn_tangentResidual_Icc hp0 hp2 hα ⟨le_rfl, hP0.le.trans hP_le⟩ ⟨hP0.le, hP_le⟩ hP0

/-- For $0 < P_{\mathrm{FA}} < e^{-2}$ and $\alpha > 0$, $h(P)$ is strictly increasing on
$[P_*, \infty)$. -/
theorem strictMonoOn_tangentResidual_Ici {pFA α : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) :
    StrictMonoOn (tangentResidual pFA α) (Set.Ici (inflectionThreshold pFA α)) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  have hPstar_pos : 0 < inflectionThreshold pFA α := inflectionThreshold_pos hp0 hp2 hα
  refine strictMonoOn_of_deriv_pos (convex_Ici (inflectionThreshold pFA α))
    ((continuousOn_tangentResidual_Ici hp0 hα).mono (Set.Ici_subset_Ici.mpr hPstar_pos.le)) ?_
  intro P hP; rw [interior_Ici, Set.mem_Ioi] at hP
  have hP0 : 0 < P := hPstar_pos.trans hP
  have hP_gt : -1 / α < P := by linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hα]
  rw [deriv_tangentResidual hp0 (one_add_mul_ne_zero_of_nonneg hα hP0.le)]
  have hf2 : maxDetectionCurveDeriv2 pFA α P < 0 :=
    (maxDetectionCurveDeriv2_neg_iff hp0 hp1 hα hP_gt).mpr hP
  nlinarith

/-- Any positive tangent point $P_{\mathrm{t}}$ satisfies $P_* < P_{\mathrm{t}}$. -/
theorem inflectionThreshold_lt_of_isTangentPoint {pFA α Pt : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) :
    inflectionThreshold pFA α < Pt := by
  rw [isTangentPoint_iff_tangentResidual_eq_zero] at hPt
  by_contra hnot
  have hneg := tangentResidual_neg_of_le_inflectionThreshold hp0 hp2 hα hPt.1 (not_lt.mp hnot)
  linarith [hPt.2]

private theorem exists_gt_inflectionThreshold_tangentResidual_pos {pFA α : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) :
    ∃ P_hi : ℝ, inflectionThreshold pFA α < P_hi ∧ 0 < tangentResidual pFA α P_hi := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  have h1mp : 0 < 1 - pFA := sub_pos.mpr hp1
  have hL_pos : 0 < -Real.log pFA := neg_pos.mpr (Real.log_neg hp0 hp1)
  let P_hi : ℝ := 4 * (-Real.log pFA) / (α * (1 - pFA))
  have hP_hi_pos : 0 < P_hi := by positivity
  have hαP_hi : α * P_hi = 4 * (-Real.log pFA) / (1 - pFA) := by dsimp only [P_hi]; field_simp
  have hαP_hi_ge : 4 * (-Real.log pFA) ≤ α * P_hi := by rw [hαP_hi, le_div_iff₀ h1mp]; nlinarith
  have h_gt_inf : inflectionThreshold pFA α < P_hi := by
    have h1 : α * inflectionThreshold pFA α = -Real.log pFA / 2 - 1 := by
      rw [inflectionThreshold_def]; field_simp
    exact lt_of_mul_lt_mul_left (by linarith : α * inflectionThreshold pFA α < α * P_hi) hα.le
  have h1add_pos : 0 < 1 + α * P_hi := by linarith [mul_pos hα hP_hi_pos]
  let u : ℝ := -Real.log pFA / (1 + α * P_hi)
  have hu_pos : 0 < u := div_pos hL_pos h1add_pos
  have hu_lt : u < (1 - pFA) / 4 := by
    dsimp only [u]; rw [div_lt_iff₀ h1add_pos]
    have h1 : (1 - pFA) / 4 * (α * P_hi) = -Real.log pFA := by rw [hαP_hi]; field_simp
    have h2 : 0 < (1 - pFA) / 4 := by positivity
    linarith
  have hf_ge : 1 - u ≤ maxDetectionCurve pFA α P_hi := by
    rw [maxDetectionCurve_eq_exp hp0]
    have hexp := Real.add_one_le_exp (Real.log pFA / (1 + α * P_hi))
    have h_neg_u : Real.log pFA / (1 + α * P_hi) = -u := by dsimp only [u]; ring
    linarith
  have hf_le_one : maxDetectionCurve pFA α P_hi ≤ 1 :=
    (maxDetectionCurve_lt_one hp0 hp1 (by linarith [mul_pos hα hP_hi_pos])).le
  have hPf'_le : P_hi * maxDetectionCurveDeriv pFA α P_hi ≤ u := by
    have h_eq : P_hi * maxDetectionCurveDeriv pFA α P_hi =
        u * (α * P_hi / (1 + α * P_hi)) * maxDetectionCurve pFA α P_hi := by
      rw [maxDetectionCurveDeriv_def]; dsimp only [u]; field_simp
    rw [h_eq]
    have hfrac_le : α * P_hi / (1 + α * P_hi) ≤ 1 := by rw [div_le_iff₀ h1add_pos]; linarith
    have hfrac_nonneg : 0 ≤ α * P_hi / (1 + α * P_hi) := by positivity
    have hf_nonneg : 0 ≤ maxDetectionCurve pFA α P_hi := (maxDetectionCurve_pos hp0 α P_hi).le
    have hprod_le : (α * P_hi / (1 + α * P_hi)) * maxDetectionCurve pFA α P_hi ≤ 1 := by nlinarith
    nlinarith
  have hres_pos : 0 < tangentResidual pFA α P_hi := by
    rw [tangentResidual_def, maxDetectionCurve_zero]; linarith
  exact ⟨P_hi, h_gt_inf, hres_pos⟩

/-- **Existence and uniqueness of the positive tangent point $P_{\mathrm{t}}$** (lines 336--340):
for $0 < P_{\mathrm{FA}} < e^{-2}$ and $\alpha > 0$, there exists a unique $P_{\mathrm{t}} \in
\mathbb{R}$ satisfying `IsTangentPoint pFA α Pt`. -/
theorem existsUnique_isTangentPoint {pFA α : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2))
    (hα : 0 < α) : ∃! Pt : ℝ, IsTangentPoint pFA α Pt := by
  have hPstar_pos : 0 < inflectionThreshold pFA α := inflectionThreshold_pos hp0 hp2 hα
  obtain ⟨P_hi, hP_hi_gt, hres_hi⟩ :=
    exists_gt_inflectionThreshold_tangentResidual_pos hp0 hp2 hα
  have hres_lo : tangentResidual pFA α (inflectionThreshold pFA α) < 0 :=
    tangentResidual_neg_of_le_inflectionThreshold hp0 hp2 hα hPstar_pos le_rfl
  have hcont : ContinuousOn (tangentResidual pFA α)
      (Set.Icc (inflectionThreshold pFA α) P_hi) :=
    (continuousOn_tangentResidual_Ici hp0 hα).mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hPstar_pos.le))
  obtain ⟨Pt, hPt_mem, hPt_zero⟩ :=
    intermediate_value_Icc hP_hi_gt.le hcont ⟨hres_lo.le, hres_hi.le⟩
  have hPt_tan : IsTangentPoint pFA α Pt :=
    (isTangentPoint_iff_tangentResidual_eq_zero pFA α Pt).mpr
      ⟨hPstar_pos.trans_le hPt_mem.1, hPt_zero⟩
  refine ⟨Pt, hPt_tan, fun Pt' hPt' ↦ ?_⟩
  have hPt'_gt : inflectionThreshold pFA α ≤ Pt' :=
    (inflectionThreshold_lt_of_isTangentPoint hp0 hp2 hα hPt').le
  have hPt'_zero : tangentResidual pFA α Pt' = 0 :=
    ((isTangentPoint_iff_tangentResidual_eq_zero pFA α Pt').mp hPt').2
  exact (strictMonoOn_tangentResidual_Ici hp0 hp2 hα).injOn hPt'_gt hPt_mem.1
    (hPt'_zero.trans hPt_zero.symm)

/-- The supporting tangent envelope line $L(P) = f(0) + f'(P_{\mathrm{t}})\,P$ (lines 338--340). -/
noncomputable def tangentEnvelopeLine (pFA α Pt P : ℝ) : ℝ :=
  maxDetectionCurve pFA α 0 + maxDetectionCurveDeriv pFA α Pt * P

theorem tangentEnvelopeLine_def (pFA α Pt P : ℝ) :
    tangentEnvelopeLine pFA α Pt P =
      maxDetectionCurve pFA α 0 + maxDetectionCurveDeriv pFA α Pt * P := by rfl

@[simp, grind =]
theorem tangentEnvelopeLine_zero (pFA α Pt : ℝ) : tangentEnvelopeLine pFA α Pt 0 = pFA := by
  simp [tangentEnvelopeLine_def]

/-- At a tangent point $P_{\mathrm{t}}$, the tangent envelope line touches $f(P_{\mathrm{t}})$. -/
theorem tangentEnvelopeLine_self_of_isTangentPoint {pFA α Pt : ℝ}
    (hPt : IsTangentPoint pFA α Pt) :
    tangentEnvelopeLine pFA α Pt Pt = maxDetectionCurve pFA α Pt := by
  rw [tangentEnvelopeLine_def, add_comm, hPt.2]

private noncomputable def tangentEnvelopeGap (pFA α Pt P : ℝ) : ℝ :=
  tangentEnvelopeLine pFA α Pt P - maxDetectionCurve pFA α P

private theorem hasDerivAt_tangentEnvelopeGap {pFA α Pt P : ℝ} (hp : 0 < pFA)
    (hdenom : 1 + α * P ≠ 0) :
    HasDerivAt (tangentEnvelopeGap pFA α Pt)
      (maxDetectionCurveDeriv pFA α Pt - maxDetectionCurveDeriv pFA α P) P :=
  ((hasDerivAt_const_mul (maxDetectionCurveDeriv pFA α Pt)).const_add
    (maxDetectionCurve pFA α 0)).sub (hasDerivAt_maxDetectionCurve hp hdenom)

private theorem continuousOn_tangentEnvelopeGap_Ici {pFA α Pt : ℝ} (hp : 0 < pFA) (hα : 0 < α) :
    ContinuousOn (tangentEnvelopeGap pFA α Pt) (Set.Ici 0) :=
  fun _ hP ↦ (hasDerivAt_tangentEnvelopeGap hp
    (one_add_mul_ne_zero_of_nonneg hα hP)).continuousAt.continuousWithinAt

private theorem tangentEnvelopeGap_pos_of_ge_inflectionThreshold {pFA α Pt P : ℝ}
    (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hα : 0 < α)
    (hPt : IsTangentPoint pFA α Pt) (hP : inflectionThreshold pFA α ≤ P) (hne : P ≠ Pt) :
    0 < tangentEnvelopeGap pFA α Pt P := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  have hPstar_pos : 0 < inflectionThreshold pFA α := inflectionThreshold_pos hp0 hp2 hα
  have hPstar_lt_Pt : inflectionThreshold pFA α < Pt :=
    inflectionThreshold_lt_of_isTangentPoint hp0 hp2 hα hPt
  have hmax_eq : max 0 (inflectionThreshold pFA α) = inflectionThreshold pFA α :=
    max_eq_right hPstar_pos.le
  have hanti : StrictAntiOn (maxDetectionCurveDeriv pFA α)
      (Set.Ici (inflectionThreshold pFA α)) := by
    rw [← hmax_eq]; exact strictAntiOn_maxDetectionCurveDeriv_Ici hp0 hp1 hα
  have hgap_Pt : tangentEnvelopeGap pFA α Pt Pt = 0 := by
    rw [tangentEnvelopeGap, tangentEnvelopeLine_self_of_isTangentPoint hPt, sub_self]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti_gap :
        StrictAntiOn (tangentEnvelopeGap pFA α Pt) (Set.Icc (inflectionThreshold pFA α) Pt) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (inflectionThreshold pFA α) Pt)
        ((continuousOn_tangentEnvelopeGap_Ici hp0 hα).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hPstar_pos.le))) ?_
      intro x hx; rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hPstar_pos.le.trans hx.1.le
      rw [(hasDerivAt_tangentEnvelopeGap hp0 (one_add_mul_ne_zero_of_nonneg hα hx0)).deriv,
        sub_neg]
      exact hanti hx.1.le hPstar_lt_Pt.le hx.2
    simpa only [hgap_Pt] using hanti_gap ⟨hP, hlt.le⟩ ⟨hPstar_lt_Pt.le, le_rfl⟩ hlt
  · have hmono_gap : StrictMonoOn (tangentEnvelopeGap pFA α Pt) (Set.Ici Pt) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici Pt)
        ((continuousOn_tangentEnvelopeGap_Ici hp0 hα).mono (Set.Ici_subset_Ici.mpr hPt.1.le)) ?_
      intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
      have hx0 : 0 ≤ x := hPt.1.le.trans hx.le
      rw [(hasDerivAt_tangentEnvelopeGap hp0 (one_add_mul_ne_zero_of_nonneg hα hx0)).deriv,
        sub_pos]
      exact hanti hPstar_lt_Pt.le (hPstar_lt_Pt.le.trans hx.le) hx
    simpa only [hgap_Pt] using hmono_gap le_rfl hgt.le hgt

/-- For $0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$, `IsTangentPoint pFA α Pt`, and $P > 0$ with
$P \ne P_{\mathrm{t}}$, $f(P) < f(0) + f'(P_{\mathrm{t}})\,P$. -/
theorem maxDetectionCurve_lt_tangentEnvelopeLine {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP : 0 < P) (hne : P ≠ Pt) :
    maxDetectionCurve pFA α P < tangentEnvelopeLine pFA α Pt P := by
  rw [← sub_pos]
  change 0 < tangentEnvelopeGap pFA α Pt P
  by_cases hge : inflectionThreshold pFA α ≤ P
  · exact tangentEnvelopeGap_pos_of_ge_inflectionThreshold hp0 hp2 hα hPt hge hne
  · have hlt_Pstar : P < inflectionThreshold pFA α := not_le.mp hge
    let Pstar := inflectionThreshold pFA α
    have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
    have hPstar_lt_Pt : Pstar < Pt := inflectionThreshold_lt_of_isTangentPoint hp0 hp2 hα hPt
    have hgap_Pstar : 0 < tangentEnvelopeGap pFA α Pt Pstar :=
      tangentEnvelopeGap_pos_of_ge_inflectionThreshold hp0 hp2 hα hPt le_rfl hPstar_lt_Pt.ne
    have hgap_zero : tangentEnvelopeGap pFA α Pt 0 = 0 := by
      rw [tangentEnvelopeGap, tangentEnvelopeLine_zero, maxDetectionCurve_zero, sub_self]
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (tangentEnvelopeGap pFA α Pt)
      (fun x ↦ maxDetectionCurveDeriv pFA α Pt - maxDetectionCurveDeriv pFA α x) hP
      ((continuousOn_tangentEnvelopeGap_Ici hp0 hα).mono Set.Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivAt_tangentEnvelopeGap hp0 (one_add_mul_ne_zero_of_nonneg hα hx.1.le))
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (tangentEnvelopeGap pFA α Pt)
      (fun x ↦ maxDetectionCurveDeriv pFA α Pt - maxDetectionCurveDeriv pFA α x) hlt_Pstar
      ((continuousOn_tangentEnvelopeGap_Ici hp0 hα).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hP.le)))
      (fun x hx ↦ hasDerivAt_tangentEnvelopeGap hp0
        (one_add_mul_ne_zero_of_nonneg hα (hP.le.trans hx.1.le)))
    have hf'_lt : maxDetectionCurveDeriv pFA α c₁ < maxDetectionCurveDeriv pFA α c₂ :=
      strictMonoOn_maxDetectionCurveDeriv_Iic hp0 hp1 hα
        ⟨hc₁_mem.1.le, hc₁_mem.2.le.trans hlt_Pstar.le⟩
        ⟨hP.le.trans hc₂_mem.1.le, hc₂_mem.2.le⟩ (hc₁_mem.2.trans hc₂_mem.1)
    have hslope_lt :
        (tangentEnvelopeGap pFA α Pt Pstar - tangentEnvelopeGap pFA α Pt P) / (Pstar - P) <
          tangentEnvelopeGap pFA α Pt P / P := by
      rw [hgap_zero, sub_zero, sub_zero] at hc₁_eq; linarith
    have h1 := (div_lt_div_iff₀ (sub_pos.mpr hlt_Pstar) hP).mp hslope_lt
    have hPstar_pos : 0 < Pstar := hP.trans hlt_Pstar
    have hprod_pos : 0 < tangentEnvelopeGap pFA α Pt Pstar * P := mul_pos hgap_Pstar hP
    have hPstar_mul : tangentEnvelopeGap pFA α Pt Pstar * P <
        tangentEnvelopeGap pFA α Pt P * Pstar := by linarith
    exact pos_of_mul_pos_left (hprod_pos.trans hPstar_mul) hPstar_pos.le

/-- **Global upper bound of the supporting tangent envelope line**: for $0 < P_{\mathrm{FA}} <
e^{-2}$, $\alpha > 0$, `IsTangentPoint pFA α Pt`, and any $P \ge 0$,
$f(P) \le f(0) + f'(P_{\mathrm{t}})\,P$. -/
theorem maxDetectionCurve_le_tangentEnvelopeLine {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) (hP : 0 ≤ P) :
    maxDetectionCurve pFA α P ≤ tangentEnvelopeLine pFA α Pt P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · rw [tangentEnvelopeLine_zero, maxDetectionCurve_zero]
  · by_cases hne : P = Pt
    · subst hne; rw [tangentEnvelopeLine_self_of_isTangentPoint hPt]
    · exact (maxDetectionCurve_lt_tangentEnvelopeLine hp0 hp2 hα hPt hP_pos hne).le

/-- **Two-point contact theorem for the supporting tangent envelope line**: for
$0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$, `IsTangentPoint pFA α Pt`, and $P \ge 0$,
$f(P) = f(0) + f'(P_{\mathrm{t}})\,P \iff P = 0 \lor P = P_{\mathrm{t}}$ (lines 338--340). -/
theorem maxDetectionCurve_eq_tangentEnvelopeLine_iff {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) (hP : 0 ≤ P) :
    maxDetectionCurve pFA α P = tangentEnvelopeLine pFA α Pt P ↔ P = 0 ∨ P = Pt := by
  constructor
  · intro heq; by_contra hnot
    rcases not_or.mp hnot with ⟨hne0, hnePt⟩
    have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hne0)
    linarith [maxDetectionCurve_lt_tangentEnvelopeLine hp0 hp2 hα hPt hP_pos hnePt]
  · rintro (rfl | rfl)
    · rw [tangentEnvelopeLine_zero, maxDetectionCurve_zero]
    · rw [tangentEnvelopeLine_self_of_isTangentPoint hPt]

/-- **Strict tangent inequality above $P_{\mathrm{t}}$**: for $0 < P_{\mathrm{FA}} < e^{-2}$,
$\alpha > 0$, `IsTangentPoint pFA α Pt`, $P_{\mathrm{t}} < P$, and $P' \ge 0$ with $P' \ne P$,
$f(P') < f(P) + f'(P)(P' - P)$. -/
theorem maxDetectionCurve_lt_add_deriv_mul_of_gt {pFA α Pt P P' : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hPtP : Pt < P) (hP' : 0 ≤ P') (hne : P' ≠ P) :
    maxDetectionCurve pFA α P' <
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  have hPstar_pos : 0 < inflectionThreshold pFA α := inflectionThreshold_pos hp0 hp2 hα
  have hPstar_lt_Pt : inflectionThreshold pFA α < Pt :=
    inflectionThreshold_lt_of_isTangentPoint hp0 hp2 hα hPt
  have hmax_eq : max 0 (inflectionThreshold pFA α) = inflectionThreshold pFA α :=
    max_eq_right hPstar_pos.le
  have hP_ge : max 0 (inflectionThreshold pFA α) ≤ P := by
    rw [hmax_eq]; exact hPstar_lt_Pt.le.trans hPtP.le
  have hPt_ge : max 0 (inflectionThreshold pFA α) ≤ Pt := by rw [hmax_eq]; exact hPstar_lt_Pt.le
  by_cases hP'_ge : Pt ≤ P'
  · have hP'_max : max 0 (inflectionThreshold pFA α) ≤ P' := by
      rw [hmax_eq]; exact hPstar_lt_Pt.le.trans hP'_ge
    exact maxDetectionCurve_lt_add_deriv_mul_of_ge_max hp0 hp1 hα hP_ge hP'_max hne
  · have hP'_lt : P' < Pt := not_le.mp hP'_ge
    have h1 := maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hP'
    have h2 : tangentEnvelopeLine pFA α Pt P' =
        maxDetectionCurve pFA α Pt + maxDetectionCurveDeriv pFA α Pt * (P' - Pt) := by
      have htan := hPt.2; rw [tangentEnvelopeLine_def]; linarith
    have hanti := strictAntiOn_maxDetectionCurveDeriv_Ici hp0 hp1 hα
    have hf'_le : maxDetectionCurveDeriv pFA α P ≤ maxDetectionCurveDeriv pFA α Pt :=
      hanti.antitoneOn hPt_ge hP_ge hPtP.le
    have h3 : maxDetectionCurveDeriv pFA α Pt * (P' - Pt) ≤
        maxDetectionCurveDeriv pFA α P * (P' - Pt) :=
      mul_le_mul_of_nonpos_right hf'_le (sub_nonpos.mpr hP'_lt.le)
    have h4 := maxDetectionCurve_lt_add_deriv_mul_of_ge_max hp0 hp1 hα hP_ge hPt_ge hPtP.ne
    linarith

/-- For $0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$, `IsTangentPoint pFA α Pt`, and
$P \ge P_{\mathrm{t}}$, the tangent line to $f$ at $P$ upper bounds $f(P')$ for all $P' \ge 0$. -/
theorem maxDetectionCurve_le_add_deriv_mul {pFA α Pt P P' : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP : Pt ≤ P) (hP' : 0 ≤ P') :
    maxDetectionCurve pFA α P' ≤
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P) := by
  rcases eq_or_lt_of_le hP with rfl | hPtP
  · have h1 := maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hP'
    have htan := hPt.2; rw [tangentEnvelopeLine_def] at h1; linarith
  · by_cases hne : P' = P
    · subst hne; rw [sub_self, mul_zero, add_zero]
    · exact (maxDetectionCurve_lt_add_deriv_mul_of_gt hp0 hp2 hα hPt hPtP hP' hne).le

end TangentPointAndEnvelope

/-! ### 4. Scalarized Pareto Domain $\widetilde{\mathcal{G}}$ and Sensing-Optimal Distributions -/

section ScalarizedDomainAndOptimalDistributions

/-- The 1D scalarized achievable power domain $\widetilde{\mathcal{G}}$ of Eq. (27). -/
def detectionScalarizedDomain (pFA α : ℝ) : Set ℝ :=
  {P : ℝ | 0 ≤ P ∧ ∃ lam ≥ 0, ∀ P' ≥ 0,
    maxDetectionCurve pFA α P' - lam * P' ≤ maxDetectionCurve pFA α P - lam * P}

theorem detectionScalarizedDomain_def (pFA α : ℝ) :
    detectionScalarizedDomain pFA α = {P : ℝ | 0 ≤ P ∧ ∃ lam ≥ 0, ∀ P' ≥ 0,
      maxDetectionCurve pFA α P' - lam * P' ≤ maxDetectionCurve pFA α P - lam * P} := by rfl

theorem mem_detectionScalarizedDomain_iff (pFA α P : ℝ) :
    P ∈ detectionScalarizedDomain pFA α ↔ 0 ≤ P ∧ ∃ lam ≥ 0, ∀ P' ≥ 0,
      maxDetectionCurve pFA α P' - lam * P' ≤ maxDetectionCurve pFA α P - lam * P := by rfl

/-- Equivalence between `detectionScalarizedDomain pFA α` (Eq. (27)) and
`GeneralTradeoff.scalarizedDomain` on `Set.Ici 0` with `e := fun ξ ↦ -maxDetectionCurve pFA α ξ`
and `c := id`. -/
theorem detectionScalarizedDomain_eq_scalarizedDomain (pFA α : ℝ) :
    detectionScalarizedDomain pFA α =
      scalarizedDomain (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id := by
  ext P
  rw [mem_detectionScalarizedDomain_iff, mem_scalarizedDomain_iff]
  constructor
  · rintro ⟨hP0, lam, hlam, hmax⟩
    refine ⟨P, hP0, rfl, lam, hlam, (isScalarizedOpt_iff _ _ _ _ _).mpr ⟨hP0, fun P' hP' ↦ ?_⟩⟩
    rw [scalarizedObj_def, scalarizedObj_def, id_eq, id_eq]
    linarith [hmax P' hP']
  · rintro ⟨x, hx0, rfl, lam, hlam, hopt⟩
    refine ⟨hx0, lam, hlam, fun P' hP' ↦ ?_⟩
    have hle := ((isScalarizedOpt_iff _ _ _ _ _).mp hopt).2 P' hP'
    rw [scalarizedObj_def, scalarizedObj_def, id_eq, id_eq] at hle
    simp only [id_eq]
    linarith

/-- **Exact characterization of the scalarized Pareto domain $\widetilde{\mathcal{G}}$
(Eq. (30))**: for $0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$, and `IsTangentPoint pFA α Pt`,
$\widetilde{\mathcal{G}} = \{P \in \mathbb{R} \mid P = 0 \lor P \ge P_{\mathrm{t}}\}$. -/
theorem detectionScalarizedDomain_eq {pFA α Pt : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) :
    detectionScalarizedDomain pFA α = {P : ℝ | P = 0 ∨ Pt ≤ P} := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  ext P; rw [mem_detectionScalarizedDomain_iff]; change _ ↔ P = 0 ∨ Pt ≤ P
  constructor
  · rintro ⟨hP0, lam, _, hopt⟩; by_contra hnot
    rcases not_or.mp hnot with ⟨hne0, hnot_le⟩
    have hP_pos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hne0)
    have hP_lt_Pt : P < Pt := not_le.mp hnot_le
    have hlt_env := maxDetectionCurve_lt_tangentEnvelopeLine hp0 hp2 hα hPt hP_pos hP_lt_Pt.ne
    have h0_le := hopt 0 le_rfl; have hPt_le := hopt Pt hPt.1.le
    have hw₁ : 0 < (Pt - P) / Pt := div_pos (sub_pos.mpr hP_lt_Pt) hPt.1
    have hw₂ : 0 < P / Pt := div_pos hP_pos hPt.1
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0_le hw₁.le)
      (mul_le_mul_of_nonneg_left hPt_le hw₂.le)
    have hPt_ne : Pt ≠ 0 := hPt.1.ne'; have htan := hPt.2
    have henv_eq : ((Pt - P) / Pt) * (maxDetectionCurve pFA α 0 - lam * 0) +
        (P / Pt) * (maxDetectionCurve pFA α Pt - lam * Pt) =
          tangentEnvelopeLine pFA α Pt P - lam * P := by
      rw [tangentEnvelopeLine_def, ← htan]; field_simp; ring
    have hrhs_eq : ((Pt - P) / Pt) * (maxDetectionCurve pFA α P - lam * P) +
        (P / Pt) * (maxDetectionCurve pFA α P - lam * P) =
          maxDetectionCurve pFA α P - lam * P := by field_simp; ring
    rw [henv_eq, hrhs_eq] at hcomb; linarith
  · rintro (rfl | hP_ge)
    · refine ⟨le_rfl, maxDetectionCurveDeriv pFA α Pt,
        (maxDetectionCurveDeriv_pos hp0 hp1 hα hPt.1.le).le, fun P' hP' ↦ ?_⟩
      have hle := maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hP'
      rw [tangentEnvelopeLine_def] at hle; linarith
    · have hP0 : 0 ≤ P := hPt.1.le.trans hP_ge
      refine ⟨hP0, maxDetectionCurveDeriv pFA α P,
        (maxDetectionCurveDeriv_pos hp0 hp1 hα hP0).le, fun P' hP' ↦ ?_⟩
      linarith [maxDetectionCurve_le_add_deriv_mul hp0 hp2 hα hPt hP_ge hP']

/-- **Two-point tangent contact set identity**: for $0 < P_{\mathrm{FA}} < e^{-2}$, $\alpha > 0$,
and `IsTangentPoint pFA α Pt`, $\mathcal{S}[-f, P] = \{0, P_{\mathrm{t}}\}$. -/
theorem detectionTangentContactSet_eq_pair {pFA α Pt : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) :
    tangentContactSet (fun ξ ↦ -maxDetectionCurve pFA α ξ) (Set.Ici 0)
        (maxDetectionCurve pFA α 0) (maxDetectionCurveDeriv pFA α Pt) = ({0, Pt} : Set ℝ) := by
  ext ξ
  rw [mem_tangentContactSet_iff, Set.mem_Ici, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [neg_neg, ← tangentEnvelopeLine_def]
  exact ⟨fun h ↦ (maxDetectionCurve_eq_tangentEnvelopeLine_iff hp0 hp2 hα hPt h.1).mp h.2,
    fun h ↦ by
      rcases h with rfl | rfl
      · exact ⟨le_rfl, by rw [tangentEnvelopeLine_zero, maxDetectionCurve_zero]⟩
      · exact ⟨hPt.1.le, (tangentEnvelopeLine_self_of_isTangentPoint hPt).symm⟩⟩

/-- **Singleton tangent contact set above $P_{\mathrm{t}}$**: for $0 < P_{\mathrm{FA}} < e^{-2}$,
$\alpha > 0$, `IsTangentPoint pFA α Pt`, and $P_{\mathrm{t}} < P$, the supporting tangent at $P$
touches $-f$ on $[0, \infty)$ uniquely at $\{P\}$. -/
theorem detectionTangentContactSet_gt_eq_singleton {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hPtP : Pt < P) :
    tangentContactSet (fun ξ ↦ -maxDetectionCurve pFA α ξ) (Set.Ici 0)
        (maxDetectionCurve pFA α P - maxDetectionCurveDeriv pFA α P * P)
        (maxDetectionCurveDeriv pFA α P) = {P} := by
  ext ξ; rw [mem_tangentContactSet_iff, Set.mem_Ici, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hξ0, heq⟩; by_contra hne
    have hlt := maxDetectionCurve_lt_add_deriv_mul_of_gt hp0 hp2 hα hPt hPtP hξ0 hne
    linarith
  · rintro rfl; exact ⟨hPt.1.le.trans hPtP.le, by ring⟩

/-- For $0 \le P \le P_{\mathrm{t}}$, $(\lambda, \mu) = (f(0), f'(P_{\mathrm{t}}))$ satisfies
`GeneralTradeoff.IsTangentSupport` for $g(\xi) = -f(\xi)$ on $[0, \infty)$. -/
theorem isTangentSupport_maxDetectionCurve {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP0 : 0 ≤ P) (hPPt : P ≤ Pt) :
    IsTangentSupport (fun ξ ↦ -maxDetectionCurve pFA α ξ) (Set.Ici 0) P
      (maxDetectionCurve pFA α 0) (maxDetectionCurveDeriv pFA α Pt) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  rw [isTangentSupport_iff]
  refine ⟨(maxDetectionCurve_pos hp0 α 0).le,
    (maxDetectionCurveDeriv_pos hp0 hp1 hα hPt.1.le).le, ?_, ?_⟩
  · intro ξ hξ; rw [neg_neg, ← tangentEnvelopeLine_def]
    exact maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hξ
  · rw [detectionTangentContactSet_eq_pair hp0 hp2 hα hPt]
    exact ⟨0, Set.mem_insert 0 {Pt}, Pt, Set.mem_insert_of_mem 0 rfl, hP0, hPPt⟩

/-- First barycentric weight `twoPointWeight₁ 0 Pt P = (Pt - P) / Pt` (repaired Eq. (32)). -/
@[simp, grind =]
theorem twoPointWeight₁_zero_left (Pt P : ℝ) : twoPointWeight₁ 0 Pt P = (Pt - P) / Pt := by
  rw [twoPointWeight₁_def, sub_zero]

/-- Second barycentric weight `twoPointWeight₂ 0 Pt P = P / Pt` (repaired Eq. (32)). -/
@[simp, grind =]
theorem twoPointWeight₂_zero_left (Pt P : ℝ) : twoPointWeight₂ 0 Pt P = P / Pt := by
  rw [twoPointWeight₂_def, sub_zero, sub_zero]

/-- The sensing-optimal transmit power distribution $p_{\mathrm{Tr}(\mathbf{R}_{\mathbf{X}})}$
under average power budget $P$ (repaired Eq. (32)). -/
noncomputable def optimalPowerDist (Pt P : ℝ) : Measure ℝ :=
  if P ≤ Pt then twoPointMixtureMeasure 0 Pt P (0 : ℝ) Pt else Measure.dirac P

theorem optimalPowerDist_def (Pt P : ℝ) :
    optimalPowerDist Pt P =
      if P ≤ Pt then twoPointMixtureMeasure 0 Pt P (0 : ℝ) Pt else Measure.dirac P := by rfl

theorem optimalPowerDist_of_le {Pt P : ℝ} (hP : P ≤ Pt) :
    optimalPowerDist Pt P = twoPointMixtureMeasure 0 Pt P (0 : ℝ) Pt :=
  ite_eq_left hP

theorem optimalPowerDist_of_gt {Pt P : ℝ} (hP : Pt < P) :
    optimalPowerDist Pt P = Measure.dirac P :=
  ite_eq_right hP.not_ge

/-- For any $P \ge P_{\mathrm{t}} > 0$, `optimalPowerDist Pt P = Measure.dirac P`. -/
theorem optimalPowerDist_of_ge {Pt P : ℝ} (hPt : 0 < Pt) (hP : Pt ≤ P) :
    optimalPowerDist Pt P = Measure.dirac P := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [optimalPowerDist_of_le le_rfl, twoPointMixtureMeasure_def, twoPointWeight₁_zero_left,
      twoPointWeight₂_zero_left, sub_self, zero_div, div_self hPt.ne', ENNReal.ofReal_zero,
      ENNReal.ofReal_one, zero_smul, one_smul, zero_add]
  · exact optimalPowerDist_of_gt hlt

private theorem isSensingOptimalDist_dirac_of_le_add_deriv_mul {pFA α P : ℝ} (hp0 : 0 < pFA)
    (hp1 : pFA < 1) (hα : 0 < α) (hP : 0 ≤ P)
    (hupper : ∀ P' ≥ 0, maxDetectionCurve pFA α P' ≤
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P)) :
    IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P
      (Measure.dirac P) := by
  have hscal : IsScalarizedOpt (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id
      (maxDetectionCurveDeriv pFA α P) P := by
    refine (isScalarizedOpt_iff _ _ _ _ _).mpr ⟨hP, fun ξ hξ ↦ ?_⟩
    rw [scalarizedObj_def, scalarizedObj_def, id_eq, id_eq]
    linarith [hupper ξ hξ]
  have hdom : P ∈ scalarizedDomain (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id :=
    (mem_scalarizedDomain_iff _ _ _ _).mpr
      ⟨P, hP, rfl, maxDetectionCurveDeriv pFA α P,
        (maxDetectionCurveDeriv_pos hp0 hp1 hα hP).le, hscal⟩
  have hslice : P ∈ optSliceSet (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P :=
    mem_optSliceSet_of_isScalarizedOpt hscal rfl
  have hsupp : ∀ᵐ ξ ∂Measure.dirac P,
      ξ ∈ optSliceSet (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P := by
    rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr hslice
  exact isSensingOptimalDist_of_mem_scalarizedDomain hdom Measure.dirac.isProbabilityMeasure hsupp

private theorem eq_dirac_of_ae_eq {P : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ ξ ∂μ, ξ = P) : μ = Measure.dirac P := by
  have hnull : μ {ξ : ℝ | ¬ ξ = P} = 0 := ae_iff.mp hae
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hP : P ∈ s
  · rw [Set.indicator_of_mem hP, Pi.one_apply]
    have hcompl : μ sᶜ = 0 :=
      measure_mono_null (t := {ξ : ℝ | ¬ ξ = P}) (fun ξ hξ hEq ↦ hξ (hEq ▸ hP)) hnull
    have huniv := measure_add_measure_compl (μ := μ) hs
    rwa [hcompl, add_zero, measure_univ] at huniv
  · rw [Set.indicator_of_notMem hP]
    exact measure_mono_null (t := {ξ : ℝ | ¬ ξ = P}) (fun ξ hξ hEq ↦ hP (hEq ▸ hξ)) hnull

private theorem eq_twoPointMixtureMeasure_of_ae_mem_pair {Pt P : ℝ} (hPt : 0 < Pt)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpair : ∀ᵐ ξ ∂μ, ξ = 0 ∨ ξ = Pt)
    (hmean : expectedResourceCost id μ = P) :
    μ = twoPointMixtureMeasure 0 Pt P (0 : ℝ) Pt := by
  have hsPt : MeasurableSet ({Pt} : Set ℝ) := measurableSet_singleton Pt
  have hs0Pt : MeasurableSet ({0, Pt} : Set ℝ) := hsPt.insert 0
  have hnull_compl : μ ({0, Pt} : Set ℝ)ᶜ = 0 := by
    rw [ae_iff] at hpair; convert hpair using 2; ext ξ; simp
  have hdecomp : μ = μ {0} • Measure.dirac 0 + μ {Pt} • Measure.dirac Pt := by
    ext s hs
    have hsplit : μ s = μ (s ∩ {0, Pt}) + μ (s \ {0, Pt}) :=
      (measure_inter_add_sdiff s hs0Pt).symm
    have hs_diff : μ (s \ {0, Pt}) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl s _)).trans_eq hnull_compl)
    have hinter_eq : s ∩ {0, Pt} = (s ∩ {0}) ∪ (s ∩ {Pt}) := by ext y; simp [and_or_left]
    have hinter_disj : Disjoint (s ∩ {0}) (s ∩ {Pt}) :=
      Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hPt.ne (hy₁.2.symm.trans hy₂.2)
    rw [hsplit, hs_diff, add_zero, hinter_eq, measure_union hinter_disj (hs.inter hsPt),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases hPt_s : Pt ∈ s <;>
      simp [h0, hPt_s, Set.inter_singleton_eq_empty.mpr]
  let p₁ : ℝ := (μ {0}).toReal
  let p₂ : ℝ := (μ {Pt}).toReal
  have hfin₁ : μ {0} ≠ ⊤ := measure_ne_top μ {0}
  have hfin₂ : μ {Pt} ≠ ⊤ := measure_ne_top μ {Pt}
  have hsum_enn : μ {0} + μ {Pt} = 1 := by
    have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) hdecomp
    simpa only [measure_univ, add_apply, smul_apply, smul_eq_mul, mul_one] using hu.symm
  have hsum_real : p₁ + p₂ = 1 := by
    have h := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_one] at h
  have hmean_p : p₁ * 0 + p₂ * Pt = P := by
    rw [← hmean, expectedResourceCost_def]
    conv_rhs => rw [hdecomp]
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hfin₁)
        ((integrable_dirac eNorm_lt_top).smul_measure hfin₂),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    simp [p₁, p₂]
  obtain ⟨hp₁_eq, hp₂_eq⟩ := unique_two_point_prob_weights hPt.ne hsum_real hmean_p
  rw [hdecomp, twoPointMixtureMeasure_def, ← hp₁_eq, ← hp₂_eq,
    ENNReal.ofReal_toReal hfin₁, ENNReal.ofReal_toReal hfin₂]

private theorem eq_dirac_of_isSensingOptimalDist_of_lt_add_deriv_mul {pFA α P : ℝ}
    (hp0 : 0 < pFA) (hp1 : pFA < 1) (hα : 0 < α) (hP : 0 ≤ P)
    (hstrict : ∀ P' ≥ 0, P' ≠ P → maxDetectionCurve pFA α P' <
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P))
    {μ : Measure ℝ}
    (hopt : IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P μ) :
    μ = Measure.dirac P := by
  have : IsProbabilityMeasure μ :=
    ((isSensingCostFeasible_iff _ _ _ _ _).mp
      ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
  let e : ℝ → ℝ := fun ξ ↦ -maxDetectionCurve pFA α ξ
  let lam : ℝ := maxDetectionCurve pFA α P - maxDetectionCurveDeriv pFA α P * P
  let slope : ℝ := maxDetectionCurveDeriv pFA α P
  have hslope : 0 ≤ slope := (maxDetectionCurveDeriv_pos hp0 hp1 hα hP).le
  have hupper : ∀ ξ ∈ Set.Ici (0 : ℝ), -e ξ ≤ lam + slope * id ξ := by
    intro ξ hξ; rw [Set.mem_Ici] at hξ
    dsimp only [e, lam, slope, id_eq]
    by_cases hne : ξ = P
    · subst hne; linarith
    · linarith [hstrict ξ hξ hne]
  have hfeas₀ : IsSensingCostFeasible (Set.Ici 0) e id P (Measure.dirac P) :=
    isSensingCostFeasible_dirac (Set.Ici 0) e id hP le_rfl
  have hval₀ : expectedSensingMetric e (Measure.dirac P) ≤ -(lam + slope * P) := by
    rw [expectedSensingMetric_dirac]; dsimp only [e, lam, slope]; linarith
  obtain ⟨_, _, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist hslope hupper hfeas₀ hval₀ hopt
  have hae_eq : ∀ᵐ ξ ∂μ, ξ = P := by
    filter_upwards [hae] with ξ ⟨hξ0, heq, _, _⟩
    rw [Set.mem_Ici] at hξ0; by_contra hne
    have hlt := hstrict ξ hξ0 hne
    dsimp only [e, lam, slope, id_eq] at heq; linarith
  exact eq_dirac_of_ae_eq hae_eq

/-- **Sensing optimality of the two-point power distribution for $0 \le P \le P_{\mathrm{t}}$
on `Set.Ici 0` (repaired Eq. (32) via `GeneralTradeoff.isSensingOptimalDist_twoPoint_mixture`)**.
-/
theorem isSensingOptimalDist_optimalPowerDist_of_le {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP0 : 0 ≤ P) (hPPt : P ≤ Pt) :
    IsProbabilityMeasure (optimalPowerDist Pt P) ∧
      expectedResourceCost id (optimalPowerDist Pt P) = P ∧
      (∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P) =
        ((Pt - P) / Pt) * maxDetectionCurve pFA α 0 +
          (P / Pt) * maxDetectionCurve pFA α Pt ∧
      (∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P) = tangentEnvelopeLine pFA α Pt P ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P
        (optimalPowerDist Pt P) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  rw [optimalPowerDist_of_le hPPt]
  have htwo := isSensingOptimalDist_twoPoint_mixture
    (S := Set.Ici (0 : ℝ)) (e := fun ξ ↦ -maxDetectionCurve pFA α ξ) (c := id)
    (ξ₁ := 0) (ξ₂ := Pt) (C := P)
    (lam := maxDetectionCurve pFA α 0) (mu := maxDetectionCurveDeriv pFA α Pt)
    (x₁ := 0) (x₂ := Pt) hPt.1 hP0 hPPt le_rfl hPt.1.le rfl rfl
    (maxDetectionCurveDeriv_pos hp0 hp1 hα hPt.1.le).le
    (fun ξ hξ ↦ by
      rw [neg_neg, ← tangentEnvelopeLine_def]
      exact maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hξ)
    (by rw [neg_neg, mul_zero, add_zero])
    (by rw [neg_neg, ← tangentEnvelopeLine_def, tangentEnvelopeLine_self_of_isTangentPoint hPt])
  have hint_pos :
      (∫ ξ, maxDetectionCurve pFA α ξ ∂twoPointMixtureMeasure 0 Pt P (0 : ℝ) Pt) =
        ((Pt - P) / Pt) * maxDetectionCurve pFA α 0 +
          (P / Pt) * maxDetectionCurve pFA α Pt := by
    rw [integral_twoPointMixtureMeasure hPt.1 hP0 hPPt (0 : ℝ) Pt (maxDetectionCurve pFA α),
      twoPointWeight₁_zero_left, twoPointWeight₂_zero_left]
  have hint_env : ((Pt - P) / Pt) * maxDetectionCurve pFA α 0 +
      (P / Pt) * maxDetectionCurve pFA α Pt = tangentEnvelopeLine pFA α Pt P := by
    have htan := hPt.2; have hPt_ne : Pt ≠ 0 := hPt.1.ne'
    rw [tangentEnvelopeLine_def, ← htan]; field_simp; ring
  exact ⟨htwo.1, htwo.2.1, hint_pos, hint_pos.trans hint_env, htwo.2.2.2.2⟩

/-- **Sensing optimality of the Dirac power distribution for $P \ge P_{\mathrm{t}}$
on `Set.Ici 0` (repaired Eq. (32) via `isSensingOptimalDist_of_mem_scalarizedDomain`)**. -/
theorem isSensingOptimalDist_optimalPowerDist_of_ge {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP : Pt ≤ P) :
    IsProbabilityMeasure (optimalPowerDist Pt P) ∧
      expectedResourceCost id (optimalPowerDist Pt P) = P ∧
      (∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P) = maxDetectionCurve pFA α P ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P
        (optimalPowerDist Pt P) := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  have hP0 : 0 ≤ P := hPt.1.le.trans hP
  rw [optimalPowerDist_of_ge hPt.1 hP]
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, integral_dirac (maxDetectionCurve pFA α) P,
    isSensingOptimalDist_dirac_of_le_add_deriv_mul hp0 hp1 hα hP0
      (fun _ hP' ↦ maxDetectionCurve_le_add_deriv_mul hp0 hp2 hα hPt hP hP')⟩
  rw [expectedResourceCost_dirac, id_eq]

/-- For any probability distribution $\mu$ on $[0, \infty)$ with expected power $\le P$,
`optimalPowerDist Pt P` maximizes expected detection probability. -/
theorem integral_maxDetectionCurve_le_optimalPowerDist {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) (hP0 : 0 ≤ P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ ξ ∂μ, 0 ≤ ξ)
    (hf : Integrable (maxDetectionCurve pFA α) μ) (hid : Integrable id μ)
    (hcost : (∫ ξ, ξ ∂μ) ≤ P) :
    (∫ ξ, maxDetectionCurve pFA α ξ ∂μ) ≤
      ∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P := by
  have hcost' : expectedResourceCost id μ ≤ P := by
    simpa only [expectedResourceCost_def, id_eq] using hcost
  have hfeas : IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P μ :=
    (isSensingCostFeasible_iff _ _ _ _ _).mpr
      ⟨‹IsProbabilityMeasure μ›, hsupp, hf.neg, hid, hcost'⟩
  have h_mu_eq : expectedSensingMetric (fun ξ ↦ -maxDetectionCurve pFA α ξ) μ =
      -∫ ξ, maxDetectionCurve pFA α ξ ∂μ := by rw [expectedSensingMetric_def, integral_neg]
  have h_opt_eq : expectedSensingMetric (fun ξ ↦ -maxDetectionCurve pFA α ξ)
      (optimalPowerDist Pt P) = -∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P := by
    rw [expectedSensingMetric_def, integral_neg]
  rcases le_or_gt P Pt with hPPt | hPtP
  · obtain ⟨_, _, _, _, hopt⟩ :=
      isSensingOptimalDist_optimalPowerDist_of_le hp0 hp2 hα hPt hP0 hPPt
    have hle := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).2 μ hfeas; linarith
  · obtain ⟨_, _, _, hopt⟩ := isSensingOptimalDist_optimalPowerDist_of_ge hp0 hp2 hα hPt hPtP.le
    have hle := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).2 μ hfeas; linarith

/-- Strict Jensen gain for $0 < P < P_{\mathrm{t}}$: the two-point mixture `optimalPowerDist Pt P`
strictly outperforms deterministic transmission at power $P$. -/
theorem maxDetectionCurve_lt_integral_optimalPowerDist_of_lt {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt)
    (hP0 : 0 < P) (hPPt : P < Pt) :
    maxDetectionCurve pFA α P < ∫ ξ, maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P := by
  obtain ⟨_, _, _, hint_env, _⟩ :=
    isSensingOptimalDist_optimalPowerDist_of_le hp0 hp2 hα hPt hP0.le hPPt.le
  rw [hint_env]
  exact maxDetectionCurve_lt_tangentEnvelopeLine hp0 hp2 hα hPt hP0 hPPt.ne

/-- **Full uniqueness of `optimalPowerDist Pt P` on `[0, ∞)`** for $0 < P_{\mathrm{FA}} < e^{-2}$:
every `IsSensingOptimalDist` on `Set.Ici 0` under budget $P \ge 0$ equals `optimalPowerDist Pt P`.
-/
theorem eq_optimalPowerDist_of_isSensingOptimalDist {pFA α Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hα : 0 < α) (hPt : IsTangentPoint pFA α Pt) (hP0 : 0 ≤ P)
    {μ : Measure ℝ}
    (hopt : IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P μ) :
    μ = optimalPowerDist Pt P := by
  have hp1 : pFA < 1 := lt_one_of_lt_exp_neg_two hp2
  rcases le_or_gt P Pt with hPPt | hPtP
  · have : IsProbabilityMeasure μ :=
      ((isSensingCostFeasible_iff _ _ _ _ _).mp
        ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
    obtain ⟨_, _, _, hint_env, hopt₀⟩ :=
      isSensingOptimalDist_optimalPowerDist_of_le hp0 hp2 hα hPt hP0 hPPt
    have hfeas₀ := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt₀).1
    let e : ℝ → ℝ := fun ξ ↦ -maxDetectionCurve pFA α ξ
    let lam : ℝ := maxDetectionCurve pFA α 0
    let slope : ℝ := maxDetectionCurveDeriv pFA α Pt
    have hslope_pos : 0 < slope := maxDetectionCurveDeriv_pos hp0 hp1 hα hPt.1.le
    have hupper : ∀ ξ ∈ Set.Ici (0 : ℝ), -e ξ ≤ lam + slope * id ξ := fun ξ hξ ↦ by
      rw [Set.mem_Ici] at hξ
      dsimp only [e, lam, slope, id_eq]
      rw [neg_neg, ← tangentEnvelopeLine_def]
      exact maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt hξ
    have hval₀ : expectedSensingMetric e (optimalPowerDist Pt P) ≤ -(lam + slope * P) := by
      rw [expectedSensingMetric_def]
      change (∫ ξ, -maxDetectionCurve pFA α ξ ∂optimalPowerDist Pt P) ≤ -(lam + slope * P)
      rw [integral_neg, hint_env, tangentEnvelopeLine_def]
    obtain ⟨_, hcomp, hae⟩ :=
      ae_mem_tangentContactSet_of_isSensingOptimalDist hslope_pos.le hupper hfeas₀ hval₀ hopt
    have hmean : expectedResourceCost id μ = P := by
      rcases mul_eq_zero.mp hcomp with h0 | hsub0
      · exact absurd h0 hslope_pos.ne'
      · exact sub_eq_zero.mp hsub0
    have hpair : ∀ᵐ ξ ∂μ, ξ = 0 ∨ ξ = Pt := by
      filter_upwards [hae] with ξ ⟨hξ0, heq, _, _⟩
      rw [Set.mem_Ici] at hξ0
      dsimp only [e, lam, slope, id_eq] at heq
      rw [neg_neg, ← tangentEnvelopeLine_def] at heq
      exact (maxDetectionCurve_eq_tangentEnvelopeLine_iff hp0 hp2 hα hPt hξ0).mp heq
    rw [optimalPowerDist_of_le hPPt]
    exact eq_twoPointMixtureMeasure_of_ae_mem_pair hPt.1 hpair hmean
  · have hP_pos : 0 ≤ P := hPt.1.le.trans hPtP.le
    rw [optimalPowerDist_of_gt hPtP]
    exact eq_dirac_of_isSensingOptimalDist_of_lt_add_deriv_mul hp0 hp1 hα hP_pos
      (fun _ hP' hne ↦ maxDetectionCurve_lt_add_deriv_mul_of_gt hp0 hp2 hα hPt hPtP hP' hne)
      hopt

end ScalarizedDomainAndOptimalDistributions

/-! ### 5. Global Concavity Regime ($e^{-2} \le P_{\mathrm{FA}} < 1$) -/

section GlobalConcavityRegime

/-- When $e^{-2} \le P_{\mathrm{FA}}$ and $\alpha > 0$, the inflection threshold satisfies
$P_* \le 0$. -/
theorem inflectionThreshold_nonpos_of_exp_neg_two_le {pFA α : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hα : 0 < α) : inflectionThreshold pFA α ≤ 0 := by
  have hlog : -2 ≤ Real.log pFA := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-2)) hp2
  have hrewrite : inflectionThreshold pFA α = (-Real.log pFA - 2) / (2 * α) := by
    rw [inflectionThreshold_def]; field_simp
  rw [hrewrite]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- When $e^{-2} \le P_{\mathrm{FA}} < 1$ and $\alpha > 0$, $f(P)$ is strictly concave on all of
$[0, \infty)$. -/
theorem strictConcaveOn_maxDetectionCurve_Ici_of_exp_neg_two_le {pFA α : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ici 0) (maxDetectionCurve pFA α) := by
  have hp0 : 0 < pFA := (Real.exp_pos (-2)).trans_le hp2
  have hmax : max 0 (inflectionThreshold pFA α) = 0 :=
    max_eq_left (inflectionThreshold_nonpos_of_exp_neg_two_le hp2 hα)
  simpa only [hmax] using strictConcaveOn_maxDetectionCurve_Ici hp0 hp1 hα

/-- Strict tangent inequality in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} < 1$):
for $\alpha > 0$, $P \ge 0$, $P' \ge 0$, and $P' \ne P$, $f(P') < f(P) + f'(P)(P' - P)$. -/
theorem maxDetectionCurve_lt_add_deriv_mul_of_exp_neg_two_le {pFA α P P' : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') (hne : P' ≠ P) :
    maxDetectionCurve pFA α P' <
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P) := by
  have hp0 : 0 < pFA := (Real.exp_pos (-2)).trans_le hp2
  have hmax : max 0 (inflectionThreshold pFA α) = 0 :=
    max_eq_left (inflectionThreshold_nonpos_of_exp_neg_two_le hp2 hα)
  exact maxDetectionCurve_lt_add_deriv_mul_of_ge_max hp0 hp1 hα
    (by rw [hmax]; exact hP) (by rw [hmax]; exact hP') hne

/-- Tangent inequality in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} < 1$): for
$\alpha > 0$, $P \ge 0$, and $P' \ge 0$, $f(P') \le f(P) + f'(P)(P' - P)$. -/
theorem maxDetectionCurve_le_add_deriv_mul_of_exp_neg_two_le {pFA α P P' : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    maxDetectionCurve pFA α P' ≤
      maxDetectionCurve pFA α P + maxDetectionCurveDeriv pFA α P * (P' - P) := by
  by_cases hne : P' = P
  · subst hne; rw [sub_self, mul_zero, add_zero]
  · exact (maxDetectionCurve_lt_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP hP' hne).le

/-- When $e^{-2} \le P_{\mathrm{FA}} < 1$ and $\alpha > 0$, the scalarized Pareto domain equals
all of $[0, \infty)$. -/
theorem detectionScalarizedDomain_eq_Ici_of_exp_neg_two_le {pFA α : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α) :
    detectionScalarizedDomain pFA α = Set.Ici 0 := by
  have hp0 : 0 < pFA := (Real.exp_pos (-2)).trans_le hp2
  ext P; rw [mem_detectionScalarizedDomain_iff, Set.mem_Ici]
  refine ⟨fun h ↦ h.1, fun hP0 ↦ ⟨hP0, maxDetectionCurveDeriv pFA α P,
    (maxDetectionCurveDeriv_pos hp0 hp1 hα hP0).le, fun P' hP' ↦ ?_⟩⟩
  linarith [maxDetectionCurve_le_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP0 hP']

/-- **Sensing optimality of `Measure.dirac P` in the global concavity regime
($e^{-2} \le P_{\mathrm{FA}} < 1$)**: for every $P \ge 0$, `Measure.dirac P` is sensing-optimal
on `Set.Ici 0`. -/
theorem isSensingOptimalDist_dirac_of_exp_neg_two_le {pFA α P : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α) (hP : 0 ≤ P) :
    IsProbabilityMeasure (Measure.dirac P) ∧
      expectedResourceCost id (Measure.dirac P) = P ∧
      (∫ ξ, maxDetectionCurve pFA α ξ ∂Measure.dirac P) = maxDetectionCurve pFA α P ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P
        (Measure.dirac P) := by
  have hp0 : 0 < pFA := (Real.exp_pos (-2)).trans_le hp2
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, integral_dirac (maxDetectionCurve pFA α) P,
    isSensingOptimalDist_dirac_of_le_add_deriv_mul hp0 hp1 hα hP
      (fun _ hP' ↦ maxDetectionCurve_le_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP hP')⟩
  rw [expectedResourceCost_dirac, id_eq]

/-- **Uniqueness of `Measure.dirac P` in the global concavity regime
($e^{-2} \le P_{\mathrm{FA}} < 1$)**: for every $P \ge 0$, every `IsSensingOptimalDist` on
`Set.Ici 0` equals `Measure.dirac P`. -/
theorem eq_dirac_of_isSensingOptimalDist_of_exp_neg_two_le {pFA α P : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hα : 0 < α) (hP : 0 ≤ P)
    {μ : Measure ℝ}
    (hopt : IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -maxDetectionCurve pFA α ξ) id P μ) :
    μ = Measure.dirac P :=
  eq_dirac_of_isSensingOptimalDist_of_lt_add_deriv_mul ((Real.exp_pos (-2)).trans_le hp2) hp1 hα hP
    (fun _ hP' hne ↦ maxDetectionCurve_lt_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP hP' hne)
    hopt

end GlobalConcavityRegime

end Papers.arxiv_2308_14336
