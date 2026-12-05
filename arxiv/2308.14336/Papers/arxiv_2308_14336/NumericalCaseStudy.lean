module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import Papers.arxiv_2308_14336.SensingOptimalDist
public import Papers.arxiv_2308_14336.MimoDetection
public import Papers.arxiv_2308_14336.OptimalWaveform
public import Papers.arxiv_2308_14336.MimoOptimalDist

/-!
# Numerical Case Study and Concrete Benchmark Analysis (`arXiv:2308.14336v1`, Section 3.2 & Fig. 2)

This module formalizes the concrete numerical case study in Section 3.2 and Figure 2 of Yifeng
Xiong, Fan Liu, and Marco Lops, *Generalized Deterministic-Random Tradeoff in Integrated Sensing
and Communications: The Sensing-Optimal Operating Point* (`arXiv:2308.14336v1`), together with
concrete witnesses on the Figure 2 benchmark illustrating the typographical discrepancies in
Eqs. (32)--(34) and line 253:

1. **Concrete $2 \times 2$ Colocated MIMO Radar System Achieving the Figure 2 Parameters**
   (Section 3.2, lines 404--409): explicit $2 \times 2$ radar sensing channel
   $\mathbf{H}_{\mathrm{s}} = \mathrm{diag}(1, 1/2)$ with Gram matrix
   $\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}} = \mathrm{diag}(1, 1/4)$, unique
   unit principal eigenvector $\mathbf{u}_{\max} = (1, 0)^{\mathrm{T}}$ with principal eigenvalue
   $\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}) = 1 > 1/4$,
   fading variance $\overline{A^2} = 1/2$, frame length $T = 2$, and noise power $N_0 = 1$
   satisfying `maxChannelGain` $= \frac{\overline{A^2} T}{N_0}
   \lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}) = 1$, false-alarm
   probability $P_{\mathrm{FA}} = 10^{-5}$, and detection probability curve
   $f(P) = (10^{-5})^{1/(1+P)}$ (Figure 2(a)), reusing `OptimalWaveform`.
2. **Inflection Point $P_*$, Uniqueness, and Rigorous Enclosure of the Tangent Point
   $P_{\mathrm{t}} \approx 9.4070$** (Section 3.2, lines 328--340 and 408): closed-form inflection
   point $P_* = \frac{5 \ln 10}{2} - 1 \in (4.756, 4.757)$, derivatives $f'(P)$ and $f''(P)$ and
   tangent residual $r(P) = f(P) - f(0) - P f'(P)$ delegated to `OptimalWaveform`, sign change on
   $(9.406, 9.408)$, and global uniqueness of `IsTangentPoint fig2FalseAlarmProb 1 Pt` inside
   $(9.406, 9.408)$.
3. **Full Multi-Level Certification of the Figure 2 Operating Regimes ($P = 1, 7, 15$)**
   (Section 3.2, lines 377--409, Figures 2(b)--2(d) and Remark 2): strict detection gains for
   $P \in \{1, 7\}$ and `IsSensingOptimalDist` + uniqueness certifications across 1D power
   (`Set.Ici 0`), $2 \times 2$ PSD covariance (`psdCovSet 2`), and $2 \times 2$ waveform matrices
   (`Set.univ`).
4. **Formalization Note Witnesses on the Figure 2 Benchmark** (lines 253 and 341--376):
   - **Note 2a (Swapped two-point weights for $P \le P_{\mathrm{t}}$)**: infeasibility at
     $P = 1$ and strict suboptimality at $P = 7$ on `Set.Ici 0` and `psdCovSet 2`.
   - **Note 2b (Clamped power $P_{\mathrm{t}}$ for $P \ge P_{\mathrm{t}}$)**: strict
     suboptimality of $\delta_{P_{\mathrm{t}}}$ and
     $\delta_{P_{\mathrm{t}}\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}}$ at $P = 15$ on
     `Set.Ici 0` and `psdCovSet 2`.
   - **Note 3 (Missing $N_0$ in $\mathbb{E}[Z \mid \mathcal{H}_1]$)**: witness on
     `fig2BenchmarkChannel` at $N_0 = 2$.

## Main declarations

* `Papers.«arxiv-2308.14336».fig2FadingMeanSq`, `Papers.«arxiv-2308.14336».fig2NumSlots`,
  `Papers.«arxiv-2308.14336».fig2NoisePower`, `Papers.«arxiv-2308.14336».fig2BenchmarkChannel`,
  `Papers.«arxiv-2308.14336».fig2PrincipalEigenvector`,
  `Papers.«arxiv-2308.14336».fig2SecondaryEigenvector`
* `Papers.«arxiv-2308.14336».fig2BenchmarkChannel_maxEigenvalue`,
  `Papers.«arxiv-2308.14336».fig2BenchmarkChannel_maxChannelGain`,
  `Papers.«arxiv-2308.14336».fig2BenchmarkChannel_unique_maxEigenvalue`
* `Papers.«arxiv-2308.14336».fig2FalseAlarmProb`, `Papers.«arxiv-2308.14336».fig2DetectionCurve`,
  `Papers.«arxiv-2308.14336».fig2InflectionPoint`,
  `Papers.«arxiv-2308.14336».fig2DetectionCurveDeriv`,
  `Papers.«arxiv-2308.14336».fig2DetectionCurveSecondDeriv`,
  `Papers.«arxiv-2308.14336».fig2TangentResidual`
* `Papers.«arxiv-2308.14336».exists_fig2TangentPoint_mem_Ioo`,
  `Papers.«arxiv-2308.14336».existsUnique_fig2TangentPoint_pos`,
  `Papers.«arxiv-2308.14336».fig2TangentPoint_mem_Ioo_of_isTangentPoint`
* `Papers.«arxiv-2308.14336».fig2OptimalSnrDist`,
  `Papers.«arxiv-2308.14336».fig2_power1_optimal`,
  `Papers.«arxiv-2308.14336».fig2_power7_optimal`,
  `Papers.«arxiv-2308.14336».fig2_power15_optimal`
* `Papers.«arxiv-2308.14336».erratum2DisplayedLowPowerSnrDist`,
  `Papers.«arxiv-2308.14336».erratum2_not_isSensingCostFeasible_displayedLowPowerSnrDist_power1`,
  `Papers.«arxiv-2308.14336».erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power1`,
  `Papers.«arxiv-2308.14336».erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power7`,
  `Papers.«arxiv-2308.14336».erratum2ClampedHighPowerSnrDist`,
  `Papers.«arxiv-2308.14336».erratum2_not_isSensingOptimalDist_clampedHighPowerSnrDist_power15`,
  `Papers.«arxiv-2308.14336».erratum2_not_isSensingOptimalDist_clampedHighPowerCov_power15`,
  `Papers.«arxiv-2308.14336».erratum3_fig2BenchmarkChannel_missing_N0_at_noise2`

## Source correspondence

* Concrete MIMO radar parameters and Figure 2 caption (lines 404--409):
  `fig2FadingMeanSq`, `fig2NumSlots`, `fig2NoisePower`, `fig2BenchmarkChannel`,
  `fig2PrincipalEigenvector`, `fig2SecondaryEigenvector`,
  `fig2BenchmarkChannel_conjTranspose_mul_self`, `fig2BenchmarkChannel_maxEigenvalue`,
  `fig2BenchmarkChannel_maxChannelGain`, `fig2BenchmarkChannel_unique_maxEigenvalue`,
  `fig2BenchmarkChannel_radarSNR_rankOneOptCov`, `fig2BenchmarkChannel_radarSNR_le_power`,
  `fig2FalseAlarmProb`, `fig2DetectionCurve`
* Inflection point (Eq. (29), line 330) and tangent point equation Eq. (31) with uniqueness
  (line 340) and numerical value $P_{\mathrm{t}} \approx 9.4070$ (lines 328--340, 408):
  `fig2InflectionPoint`, `fig2InflectionPoint_bounds`, `fig2DetectionCurveDeriv`,
  `hasDerivAt_fig2DetectionCurve`, `fig2DetectionCurveSecondDeriv`,
  `hasDerivAt_fig2DetectionCurveDeriv`, `fig2DetectionCurveSecondDeriv_pos_of_lt_inflection`,
  `fig2DetectionCurveSecondDeriv_neg_of_gt_inflection`, `fig2TangentResidual`,
  `hasDerivAt_fig2TangentResidual`, `fig2TangentResidual_nine_lt_zero`,
  `fig2TangentResidual_ten_gt_zero`, `fig2TangentResidual_9406_lt_zero`,
  `fig2TangentResidual_9408_gt_zero`, `exists_fig2TangentPoint_mem_Ioo`,
  `existsUnique_fig2TangentPoint_pos`, `isTangentPoint_fig2_iff`,
  `fig2TangentPoint_mem_Ioo_of_isTangentPoint`
* Operating points $P = 1 < P_{\mathrm{t}}$ (Figure 2(b)),
  $P = 7 < P_{\mathrm{t}}$ (Figure 2(c) and Remark 2), and
  $P = 15 > P_{\mathrm{t}}$ (Figure 2(d), lines 377--409):
  `fig2OptimalSnrDist`, `fig2OptimalCovMixture_trace_re`, `fig2_power1_weight1_bounds`,
  `fig2_power1_weight2_bounds`, `fig2_power7_weight1_bounds`, `fig2_power7_weight2_bounds`,
  `expectedResourceCost_fig2OptimalSnrDist_power1`,
  `expectedResourceCost_fig2OptimalSnrDist_power7`,
  `expectedResourceCost_fig2OptimalSnrDist_power15`, `fig2_power1_optimal`,
  `fig2_power7_optimal`, `fig2_power15_optimal`

## Formalization notes

* **Note 2a (Eqs. (32)--(34), lines 341--376)**:
  `erratum2DisplayedLowPowerSnrDist`, `expectedResourceCost_erratum2DisplayedLowPowerSnrDist`,
  `expectedResourceCost_erratum2DisplayedLowPowerSnrDist_eq_iff`,
  `erratum2_not_isSensingCostFeasible_displayedLowPowerSnrDist_power1`,
  `erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power1`,
  `erratum2_displayedLowPowerCovMixture_trace_re`,
  `erratum2_displayedLowPowerCovMixture_trace_gt_budget_power1`,
  `erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power7`
* **Note 2b (Eqs. (32)--(33), lines 341--366)**:
  `erratum2ClampedHighPowerSnrDist`,
  `erratum2_not_isSensingOptimalDist_clampedHighPowerSnrDist_power15`,
  `erratum2_clampedHighPowerCov_detectionProb_lt_power15`,
  `erratum2_not_isSensingOptimalDist_clampedHighPowerCov_power15`
* **Note 3 (line 253, missing $N_0$ in $\mathbb{E}[Z \mid \mathcal{H}_1]$)**:
  `erratum3_fig2BenchmarkChannel_missing_N0_at_noise2`. See
  `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix

/-! ### 1. Concrete $2 \times 2$ MIMO Radar System Witness Achieving the Figure 2 Parameters -/

/-- Mean squared target fading amplitude $\overline{A^2} = 1/2$ for the concrete $2 \times 2$
colocated MIMO radar witness realizing the Figure 2 normalization
$\frac{\overline{A^2} T}{N_0} \lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}
\mathbf{H}_{\mathrm{s}}) = 1$ (line 404). -/
noncomputable def fig2FadingMeanSq : ℝ := 1 / 2

theorem fig2FadingMeanSq_def : fig2FadingMeanSq = 1 / 2 := by rfl

theorem fig2FadingMeanSq_pos : 0 < fig2FadingMeanSq := by
  rw [fig2FadingMeanSq_def]
  norm_num

/-- Number of radar pulse slots $T = 2$ for the concrete $2 \times 2$ MIMO radar witness. -/
def fig2NumSlots : ℕ := 2

theorem fig2NumSlots_def : fig2NumSlots = 2 := by rfl

theorem fig2NumSlots_pos : 0 < fig2NumSlots := by decide

/-- Receiver noise power spectral density $N_0 = 1$ for the concrete $2 \times 2$ MIMO radar
witness. -/
def fig2NoisePower : ℝ := 1

theorem fig2NoisePower_def : fig2NoisePower = 1 := by rfl

theorem fig2NoisePower_pos : 0 < fig2NoisePower := by
  rw [fig2NoisePower_def]
  norm_num

/-- The SNR prefactor $\frac{\overline{A^2} T}{N_0}$ of the concrete Figure 2 MIMO radar witness
equals $1$. -/
@[simp]
theorem fig2_snr_prefactor :
    fig2FadingMeanSq * (fig2NumSlots : ℝ) / fig2NoisePower = 1 := by
  rw [fig2FadingMeanSq_def, fig2NumSlots_def, fig2NoisePower_def]
  norm_num

/-- Concrete non-degenerate $2 \times 2$ MIMO radar sensing channel matrix
$\mathbf{H}_{\mathrm{s}} = \mathrm{diag}(1, 1/2) \in \mathbb{C}^{2 \times 2}$ with distinct
singular values $1$ and $1/2$. -/
noncomputable def fig2BenchmarkChannel : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, (2⁻¹ : ℂ)]

theorem fig2BenchmarkChannel_def :
    fig2BenchmarkChannel = Matrix.diagonal ![1, (2⁻¹ : ℂ)] := by
  rfl

/-- The principal unit eigenvector $\mathbf{u}_{\max} = (1, 0)^{\mathrm{T}} \in \mathbb{C}^2$ of
$\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$ for the Figure 2 MIMO radar
channel. -/
def fig2PrincipalEigenvector : Fin 2 → ℂ := ![1, 0]

theorem fig2PrincipalEigenvector_def : fig2PrincipalEigenvector = ![1, 0] := by rfl

/-- The secondary unit eigenvector $\mathbf{u}_2 = (0, 1)^{\mathrm{T}} \in \mathbb{C}^2$ of
$\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$ corresponding to the strictly smaller
eigenvalue $1/4 < 1$. -/
def fig2SecondaryEigenvector : Fin 2 → ℂ := ![0, 1]

theorem fig2SecondaryEigenvector_def : fig2SecondaryEigenvector = ![0, 1] := by rfl

/-- The principal eigenvector $\mathbf{u}_{\max} = (1, 0)^{\mathrm{T}}$ has unit Euclidean norm
$\mathbf{u}_{\max}^{\mathrm{H}}\mathbf{u}_{\max} = 1$. -/
theorem dotProduct_star_fig2PrincipalEigenvector_self :
    star fig2PrincipalEigenvector ⬝ᵥ fig2PrincipalEigenvector = 1 := by
  simp [fig2PrincipalEigenvector_def, dotProduct, Fin.sum_univ_two]

/-- The secondary eigenvector $\mathbf{u}_2 = (0, 1)^{\mathrm{T}}$ has unit Euclidean norm
$\mathbf{u}_2^{\mathrm{H}}\mathbf{u}_2 = 1$. -/
theorem dotProduct_star_fig2SecondaryEigenvector_self :
    star fig2SecondaryEigenvector ⬝ᵥ fig2SecondaryEigenvector = 1 := by
  simp [fig2SecondaryEigenvector_def, dotProduct, Fin.sum_univ_two]

/-- The principal and secondary eigenvectors of the Figure 2 MIMO radar channel are mutually
orthogonal: $\mathbf{u}_{\max}^{\mathrm{H}}\mathbf{u}_2 = 0$. -/
theorem dotProduct_star_fig2PrincipalEigenvector_secondary :
    star fig2PrincipalEigenvector ⬝ᵥ fig2SecondaryEigenvector = 0 := by
  simp [fig2PrincipalEigenvector_def, fig2SecondaryEigenvector_def, dotProduct, Fin.sum_univ_two]

/-- The Gram matrix $\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$ of the Figure 2
benchmark channel equals $\mathrm{diag}(1, 1/4)$. -/
theorem fig2BenchmarkChannel_conjTranspose_mul_self :
    fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel =
      Matrix.diagonal ![1, (4⁻¹ : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fig2BenchmarkChannel_def, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The vector $\mathbf{u}_{\max} = (1, 0)^{\mathrm{T}}$ is an eigenvector of
$\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$ with principal eigenvalue $1$. -/
theorem fig2BenchmarkChannel_gram_mulVec_principal :
    (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) *ᵥ fig2PrincipalEigenvector =
      ((1 : ℝ) : ℂ) • fig2PrincipalEigenvector := by
  rw [fig2BenchmarkChannel_conjTranspose_mul_self]
  ext i
  fin_cases i <;>
    simp [fig2PrincipalEigenvector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The vector $\mathbf{u}_2 = (0, 1)^{\mathrm{T}}$ is an eigenvector of
$\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$ with secondary eigenvalue
$1/4 < 1$, confirming that the principal eigenvalue $1$ has multiplicity $1$. -/
theorem fig2BenchmarkChannel_gram_mulVec_secondary :
    (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) *ᵥ fig2SecondaryEigenvector =
      ((4⁻¹ : ℝ) : ℂ) • fig2SecondaryEigenvector := by
  rw [fig2BenchmarkChannel_conjTranspose_mul_self]
  ext i
  fin_cases i <;>
    simp [fig2SecondaryEigenvector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fig2BenchmarkChannel_gram_trace_re :
    (Matrix.trace (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel)).re = 5 / 4 := by
  rw [fig2BenchmarkChannel_conjTranspose_mul_self]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.one_re, Complex.inv_re,
    Complex.re_ofNat, Complex.normSq_ofNat]
  norm_num

/-- The largest eigenvalue of $\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}}$
for `fig2BenchmarkChannel` equals $1$. -/
theorem fig2BenchmarkChannel_maxEigenvalue :
    (Matrix.isHermitian_conjTranspose_mul_self fig2BenchmarkChannel).maxEigenvalue = 1 := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self fig2BenchmarkChannel
  have htr : RCLike.re (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel).trace = 5 / 4 :=
    fig2BenchmarkChannel_gram_trace_re
  have hdet :
      RCLike.re (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel).det = 1 / 4 := by
    rw [fig2BenchmarkChannel_conjTranspose_mul_self, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, RCLike.re_to_complex,
      Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat]
    norm_num
  rw [hG.maxEigenvalue_fin_two, htr, hdet]
  have hsq : (5 / 4 : ℝ) ^ 2 - 4 * (1 / 4) = (3 / 4) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The canonical maximum channel gain `maxChannelGain` of `fig2BenchmarkChannel` equals $1$,
realizing the Figure 2 benchmark normalization $\alpha = 1$. -/
theorem fig2BenchmarkChannel_maxChannelGain :
    maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower fig2BenchmarkChannel = 1 := by
  rw [maxChannelGain_def, fig2_snr_prefactor, fig2BenchmarkChannel_maxEigenvalue, one_mul]

private lemma fig2BenchmarkChannel_gram_mulVec_maxEigenvalue :
    (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) *ᵥ fig2PrincipalEigenvector =
      ((Matrix.isHermitian_conjTranspose_mul_self fig2BenchmarkChannel).maxEigenvalue : ℂ) •
        fig2PrincipalEigenvector := by
  rw [fig2BenchmarkChannel_maxEigenvalue]
  exact fig2BenchmarkChannel_gram_mulVec_principal

/-- Multiplicity-$1$ spectral certificate for `fig2BenchmarkChannel`: the principal eigenvalue
$1$ occurs at a unique eigenbasis index `i₀ : Fin 2`, all other eigenvalues are strictly below $1$,
and the rank-one optimal covariance generated by `eigenvectorUnitary` column `i₀` equals
`rankOneOptCov P fig2PrincipalEigenvector` for every $P \in \mathbb{R}$. -/
theorem fig2BenchmarkChannel_unique_maxEigenvalue :
    let hG := Matrix.isHermitian_conjTranspose_mul_self fig2BenchmarkChannel
    ∃ i₀ : Fin 2, hG.eigenvalues i₀ = 1 ∧ (∀ i ≠ i₀, hG.eigenvalues i < 1) ∧
      ∀ P : ℝ,
        rankOneOptCov P
            (fun j ↦ (hG.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) j i₀) =
          rankOneOptCov P fig2PrincipalEigenvector := by
  intro hG
  obtain ⟨i₀, hi₀⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [fig2BenchmarkChannel_maxEigenvalue] at hi₀
  have htr_eigs : hG.eigenvalues 0 + hG.eigenvalues 1 = 5 / 4 := by
    have htr := hG.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, RCLike.ofReal_eq_complex_ofReal] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith [fig2BenchmarkChannel_gram_trace_re]
  have h_lt : ∀ i ≠ i₀, hG.eigenvalues i < 1 := by
    intro i hi
    have hi₀_eq : i₀ = 0 ∨ i₀ = 1 := by omega
    have hi_eq : i = 0 ∨ i = 1 := by omega
    rcases hi₀_eq with rfl | rfl <;> rcases hi_eq with rfl | rfl
    · exact absurd rfl hi
    · linarith
    · linarith
    · exact absurd rfl hi
  let u₀ : Fin 2 → ℂ := fun j ↦ (hG.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) j i₀
  have hR1 : rankOneOptCov 1 fig2PrincipalEigenvector = rankOneOptCov 1 u₀ := by
    refine (eq_rankOneOptCov_of_unique_maxEigenvalue
      (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) hG
      (hi₀.trans fig2BenchmarkChannel_maxEigenvalue.symm)
      (fun i hi ↦ by rw [fig2BenchmarkChannel_maxEigenvalue]; exact h_lt i hi)
      (posSemidef_rankOneOptCov zero_le_one fig2PrincipalEigenvector)
      (trace_rankOneOptCov_re 1 dotProduct_star_fig2PrincipalEigenvector_self)).mp ?_
    rw [trace_mul_rankOneOptCov_re
        (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) 1 1
        dotProduct_star_fig2PrincipalEigenvector_self fig2BenchmarkChannel_gram_mulVec_principal,
      fig2BenchmarkChannel_maxEigenvalue]
  refine ⟨i₀, hi₀, h_lt, fun P ↦ ?_⟩
  have hrank_scale (u : Fin 2 → ℂ) : rankOneOptCov P u = (P : ℂ) • rankOneOptCov 1 u := by
    rw [rankOneOptCov_def, rankOneOptCov_def, Complex.ofReal_one, one_smul]
  rw [hrank_scale u₀, ← hR1, ← hrank_scale fig2PrincipalEigenvector]

/-- For the rank-one optimal transmit covariance matrix
$\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(P) = P \mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$,
the channel output trace $\mathrm{Re}\,\mathrm{Tr}(\mathbf{H}_{\mathrm{s}}
\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(P)\mathbf{H}_{\mathrm{s}}^{\mathrm{H}})$ equals $P$. -/
@[simp]
theorem fig2BenchmarkChannel_trace_rankOneOptCov_re (P : ℝ) :
    (Matrix.trace
      (fig2BenchmarkChannel * rankOneOptCov P fig2PrincipalEigenvector *
        fig2BenchmarkChannel.conjTranspose)).re = P := by
  rw [trace_channelCov_re_eq,
    trace_mul_rankOneOptCov_re (fig2BenchmarkChannel.conjTranspose * fig2BenchmarkChannel) P 1
      dotProduct_star_fig2PrincipalEigenvector_self fig2BenchmarkChannel_gram_mulVec_principal,
    one_mul]

/-- Along the rank-one optimal covariance family
$\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(P) = P \mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$,
the radar SNR $\rho$ equals the transmit power $P$, realizing the Figure 2 normalization
$\frac{\overline{A^2} T}{N_0}\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}
\mathbf{H}_{\mathrm{s}}) = 1$ (lines 326 and 404). -/
theorem fig2BenchmarkChannel_radarSNR_rankOneOptCov (P : ℝ) :
    radarSNR fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
      (Matrix.trace
        (fig2BenchmarkChannel * rankOneOptCov P fig2PrincipalEigenvector *
          fig2BenchmarkChannel.conjTranspose)).re = P := by
  rw [radarSNR_def, fig2_snr_prefactor, one_mul, fig2BenchmarkChannel_trace_rankOneOptCov_re]

/-- Explicit expansion of the channel output trace for any $2 \times 2$ covariance matrix
$\mathbf{R}$ under the Figure 2 benchmark channel:
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{H}_{\mathrm{s}}\mathbf{R}\mathbf{H}_{\mathrm{s}}^{\mathrm{H}})
= \mathrm{Re}(R_{0,0}) + \frac{1}{4}\mathrm{Re}(R_{1,1})$. -/
theorem fig2BenchmarkChannel_trace_re_eq (R : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace (fig2BenchmarkChannel * R * fig2BenchmarkChannel.conjTranspose)).re =
      (R 0 0).re + 4⁻¹ * (R 1 1).re := by
  rw [trace_channelCov_re_eq, fig2BenchmarkChannel_conjTranspose_mul_self]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diagonal_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, Complex.add_re,
    Complex.mul_re]
  norm_num

/-- For any positive semidefinite $2 \times 2$ transmit covariance matrix $\mathbf{R} \succeq 0$
with transmit power $\mathrm{Re}\,\mathrm{Tr}(\mathbf{R}) = P$, the radar SNR on the Figure 2
benchmark channel satisfies $\rho(\mathbf{R}) \le P$, with maximum value $P$ achieved by
`rankOneOptCov P fig2PrincipalEigenvector`. -/
theorem fig2BenchmarkChannel_radarSNR_le_power {R : Matrix (Fin 2) (Fin 2) ℂ} {P : ℝ}
    (hR : R ∈ fixedPowerCovSet 2 P) :
    radarSNR fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
      (Matrix.trace (fig2BenchmarkChannel * R * fig2BenchmarkChannel.conjTranspose)).re ≤ P := by
  rcases (mem_fixedPowerCovSet_iff.mp hR) with ⟨hpsd, htr⟩
  rw [radarSNR_def, fig2_snr_prefactor, one_mul, fig2BenchmarkChannel_trace_re_eq]
  have htr_expand : (Matrix.trace R).re = (R 0 0).re + (R 1 1).re := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdiag1 : 0 ≤ (R 1 1).re := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1
  linarith

/-! ### 2. Figure 2 False-Alarm Probability $P_{\mathrm{FA}} = 10^{-5}$ and Detection Curve -/

/-- The Figure 2 false-alarm probability $P_{\mathrm{FA}} = 10^{-5}$ (lines 404 and 408). -/
noncomputable def fig2FalseAlarmProb : ℝ := (10 : ℝ)⁻¹ ^ 5

theorem fig2FalseAlarmProb_def : fig2FalseAlarmProb = (10 : ℝ)⁻¹ ^ 5 := by rfl

theorem fig2FalseAlarmProb_eq_div : fig2FalseAlarmProb = 1 / 100000 := by
  rw [fig2FalseAlarmProb_def]
  norm_num

theorem fig2FalseAlarmProb_pos : 0 < fig2FalseAlarmProb := by
  rw [fig2FalseAlarmProb_eq_div]
  norm_num

theorem fig2FalseAlarmProb_lt_one : fig2FalseAlarmProb < 1 := by
  rw [fig2FalseAlarmProb_eq_div]
  norm_num

/-- The Figure 2 false-alarm probability satisfies $P_{\mathrm{FA}} = 10^{-5} < e^{-2}$, ensuring
that the inflection point $P_* = -\frac{\ln P_{\mathrm{FA}}}{2} - 1$ is strictly positive. -/
theorem fig2FalseAlarmProb_lt_exp_neg_two : fig2FalseAlarmProb < Real.exp (-2) := by
  have hexp1 : Real.exp (-1) > 1 / 3 := by
    linarith [Real.exp_neg_one_gt_d9]
  have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hmul : (1 / 3 : ℝ) * (1 / 3) < Real.exp (-1) * Real.exp (-1) :=
    mul_lt_mul hexp1 hexp1.le (by norm_num) (by positivity)
  rw [fig2FalseAlarmProb_eq_div, hexp2]
  linarith

/-- Exact logarithmic identity $\ln P_{\mathrm{FA}} = -5 \ln 10$ for $P_{\mathrm{FA}} = 10^{-5}$. -/
theorem log_fig2FalseAlarmProb : Real.log fig2FalseAlarmProb = -5 * Real.log 10 := by
  rw [fig2FalseAlarmProb_def, Real.log_pow, Real.log_inv]
  ring

private lemma log_ten_gt_d9 : (2.3025850926 : ℝ) < Real.log 10 := by
  linarith [Real.log_ten_eq, Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma log_ten_lt_d9 : Real.log 10 < (2.3025850934 : ℝ) := by
  linarith [Real.log_ten_eq, Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- The Figure 2 scalar detection probability curve
$f(P) = \mathrm{maxDetectionCurve}(P_{\mathrm{FA}}, 1, P) = (10^{-5})^{1/(1+P)}$ (Eq. (28) with
$\alpha = \frac{\overline{A^2} T}{N_0}\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}
\mathbf{H}_{\mathrm{s}}) = 1$, Figure 2(a)). -/
noncomputable def fig2DetectionCurve (P : ℝ) : ℝ :=
  maxDetectionCurve fig2FalseAlarmProb 1 P

theorem fig2DetectionCurve_def (P : ℝ) :
    fig2DetectionCurve P = maxDetectionCurve fig2FalseAlarmProb 1 P := by
  rfl

/-- `fig2DetectionCurve` coincides with `maxDetectionCurve` evaluated at `maxChannelGain` of the
concrete Figure 2 channel `fig2BenchmarkChannel`. -/
theorem fig2DetectionCurve_eq_channel (P : ℝ) :
    fig2DetectionCurve P =
      maxDetectionCurve fig2FalseAlarmProb
        (maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower fig2BenchmarkChannel)
        P := by
  rw [fig2DetectionCurve_def, fig2BenchmarkChannel_maxChannelGain]

/-- At $P = 0$, the Figure 2 detection probability curve equals $P_{\mathrm{FA}} = 10^{-5}$. -/
@[simp]
theorem fig2DetectionCurve_zero : fig2DetectionCurve 0 = fig2FalseAlarmProb := by
  rw [fig2DetectionCurve_def, maxDetectionCurve_zero]

/-- For every $P \in \mathbb{R}$, the Figure 2 detection probability $f(P)$ is strictly
positive. -/
theorem fig2DetectionCurve_pos (P : ℝ) : 0 < fig2DetectionCurve P :=
  maxDetectionCurve_pos fig2FalseAlarmProb_pos 1 P

/-- For every $P > -1$, the Figure 2 detection probability satisfies $f(P) < 1$. -/
theorem fig2DetectionCurve_lt_one {P : ℝ} (hP : -1 < P) : fig2DetectionCurve P < 1 := by
  rw [fig2DetectionCurve_def]
  exact maxDetectionCurve_lt_one fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_one
    (by simpa only [one_mul] using hP)

/-- Exponential representation $f(P) = \exp\!\left(-\frac{5 \ln 10}{1 + P}\right)$ of the Figure 2
detection probability curve. -/
theorem fig2DetectionCurve_eq_exp (P : ℝ) :
    fig2DetectionCurve P = Real.exp (-5 * Real.log 10 / (1 + P)) := by
  rw [fig2DetectionCurve_def, maxDetectionCurve_eq_exp fig2FalseAlarmProb_pos 1 P,
    log_fig2FalseAlarmProb, one_mul]

/-- At $P = 4$ (where $1 + P = 5$), the Figure 2 detection probability evaluates exactly to
$f(4) = (10^{-5})^{1/5} = 1/10$. -/
theorem fig2DetectionCurve_four : fig2DetectionCurve 4 = 1 / 10 := by
  rw [fig2DetectionCurve_eq_exp]
  have harg : -5 * Real.log 10 / (1 + (4 : ℝ)) = -Real.log 10 := by ring
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The Figure 2 detection probability curve $f(P)$ is strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_fig2DetectionCurve :
    StrictMonoOn fig2DetectionCurve (Set.Ioi (-1)) := by
  have hfun : fig2DetectionCurve = detectionProb fig2FalseAlarmProb :=
    funext fun P ↦ by rw [fig2DetectionCurve_def, maxDetectionCurve_def, one_mul]
  rw [hfun]
  exact strictMonoOn_detectionProb fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_one

/-- For $P_1, P_2 > -1$, $f(P_1) < f(P_2)$ if and only if $P_1 < P_2$. -/
theorem fig2DetectionCurve_lt_iff {P₁ P₂ : ℝ} (hP₁ : -1 < P₁) (hP₂ : -1 < P₂) :
    fig2DetectionCurve P₁ < fig2DetectionCurve P₂ ↔ P₁ < P₂ :=
  strictMonoOn_fig2DetectionCurve.lt_iff_lt hP₁ hP₂

/-- For $P_1, P_2 > -1$, $f(P_1) \le f(P_2)$ if and only if $P_1 \le P_2$. -/
theorem fig2DetectionCurve_le_iff {P₁ P₂ : ℝ} (hP₁ : -1 < P₁) (hP₂ : -1 < P₂) :
    fig2DetectionCurve P₁ ≤ fig2DetectionCurve P₂ ↔ P₁ ≤ P₂ :=
  strictMonoOn_fig2DetectionCurve.le_iff_le hP₁ hP₂

/-- The scalar curve `fig2DetectionCurve P` equals the MIMO radar detection probability achieved on
`fig2BenchmarkChannel` by the rank-one principal-eigenvector covariance matrix
`rankOneOptCov P fig2PrincipalEigenvector`. -/
theorem fig2DetectionCurve_eq_detectionProb_rankOneOptCov (P : ℝ) :
    fig2DetectionCurve P =
      detectionProb fig2FalseAlarmProb
        (radarSNR fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          (Matrix.trace
            (fig2BenchmarkChannel * rankOneOptCov P fig2PrincipalEigenvector *
              fig2BenchmarkChannel.conjTranspose)).re) := by
  have hGu := fig2BenchmarkChannel_gram_mulVec_maxEigenvalue
  rw [fig2DetectionCurve_eq_channel]
  exact (detectionProb_rankOneOptCov_eq_maxDetectionCurve fig2FalseAlarmProb fig2FadingMeanSq
    (fig2NumSlots : ℝ) fig2NoisePower P fig2BenchmarkChannel
    dotProduct_star_fig2PrincipalEigenvector_self hGu).symm

/-! ### 3. Inflection Point $P_*$ and Enclosure of the Tangent Point $P_{\mathrm{t}} \approx 9.4070$
-/

/-- The inflection point $P_* = \mathrm{inflectionThreshold}(P_{\mathrm{FA}}, 1) =
\frac{5 \ln 10}{2} - 1$ of the Figure 2 detection probability curve $f(P)$
(Eq. (29) with $\alpha = 1$). -/
noncomputable def fig2InflectionPoint : ℝ :=
  inflectionThreshold fig2FalseAlarmProb 1

theorem fig2InflectionPoint_def :
    fig2InflectionPoint = inflectionThreshold fig2FalseAlarmProb 1 := by
  rfl

theorem fig2InflectionPoint_eq :
    fig2InflectionPoint = 5 * Real.log 10 / 2 - 1 := by
  rw [fig2InflectionPoint_def, inflectionThreshold_def, log_fig2FalseAlarmProb]
  ring

/-- Rigorous enclosure $4.756 < P_* < 4.757$ of the Figure 2 inflection point
$P_* \approx 4.75646$. -/
theorem fig2InflectionPoint_bounds :
    (4756 / 1000 : ℝ) < fig2InflectionPoint ∧ fig2InflectionPoint < 4757 / 1000 := by
  rw [fig2InflectionPoint_eq]
  constructor
  · linarith [log_ten_gt_d9]
  · linarith [log_ten_lt_d9]

/-- The first derivative $f'(P) = \mathrm{maxDetectionCurveDeriv}(P_{\mathrm{FA}}, 1, P) =
\frac{5 \ln 10}{(1 + P)^2} f(P)$ of the Figure 2 detection probability curve. -/
noncomputable def fig2DetectionCurveDeriv (P : ℝ) : ℝ :=
  maxDetectionCurveDeriv fig2FalseAlarmProb 1 P

theorem fig2DetectionCurveDeriv_def (P : ℝ) :
    fig2DetectionCurveDeriv P = maxDetectionCurveDeriv fig2FalseAlarmProb 1 P := by
  rfl

theorem fig2DetectionCurveDeriv_eq (P : ℝ) :
    fig2DetectionCurveDeriv P = 5 * Real.log 10 / (1 + P) ^ 2 * fig2DetectionCurve P := by
  rw [fig2DetectionCurveDeriv_def, maxDetectionCurveDeriv_def, fig2DetectionCurve_def,
    log_fig2FalseAlarmProb, one_mul, one_mul]
  ring

/-- For every $P > -1$, the Figure 2 detection probability curve $f$ has derivative
`fig2DetectionCurveDeriv P` at $P$. -/
theorem hasDerivAt_fig2DetectionCurve {P : ℝ} (hP : -1 < P) :
    HasDerivAt fig2DetectionCurve (fig2DetectionCurveDeriv P) P := by
  have hfun : fig2DetectionCurve = maxDetectionCurve fig2FalseAlarmProb 1 :=
    funext fig2DetectionCurve_def
  rw [hfun, fig2DetectionCurveDeriv_def]
  exact hasDerivAt_maxDetectionCurve fig2FalseAlarmProb_pos (by linarith)

/-- For every $P > -1$, `deriv fig2DetectionCurve P = fig2DetectionCurveDeriv P`. -/
theorem deriv_fig2DetectionCurve {P : ℝ} (hP : -1 < P) :
    deriv fig2DetectionCurve P = fig2DetectionCurveDeriv P :=
  (hasDerivAt_fig2DetectionCurve hP).deriv

/-- The second derivative
$f''(P) = \mathrm{maxDetectionCurveDeriv2}(P_{\mathrm{FA}}, 1, P) =
\frac{10 \ln 10}{(1 + P)^4}(P_* - P) f(P)$ of the Figure 2 detection probability curve, whose sign
changes from positive on $(-1, P_*)$ to negative on $(P_*, \infty)$ (lines 328--332). -/
noncomputable def fig2DetectionCurveSecondDeriv (P : ℝ) : ℝ :=
  maxDetectionCurveDeriv2 fig2FalseAlarmProb 1 P

theorem fig2DetectionCurveSecondDeriv_def (P : ℝ) :
    fig2DetectionCurveSecondDeriv P = maxDetectionCurveDeriv2 fig2FalseAlarmProb 1 P := by
  rfl

/-- For every $P > -1$, `fig2DetectionCurveDeriv` has derivative
`fig2DetectionCurveSecondDeriv P` at $P$. -/
theorem hasDerivAt_fig2DetectionCurveDeriv {P : ℝ} (hP : -1 < P) :
    HasDerivAt fig2DetectionCurveDeriv (fig2DetectionCurveSecondDeriv P) P := by
  have hfun : fig2DetectionCurveDeriv = maxDetectionCurveDeriv fig2FalseAlarmProb 1 :=
    funext fig2DetectionCurveDeriv_def
  rw [hfun, fig2DetectionCurveSecondDeriv_def]
  exact hasDerivAt_maxDetectionCurveDeriv fig2FalseAlarmProb_pos (by linarith)

/-- For $-1 < P < P_*$, the second derivative $f''(P)$ is strictly positive, confirming that the
Figure 2 detection probability curve is strictly convex below the inflection point $P_*$
(Eq. (29)). -/
theorem fig2DetectionCurveSecondDeriv_pos_of_lt_inflection {P : ℝ} (hP : -1 < P)
    (hPI : P < fig2InflectionPoint) :
    0 < fig2DetectionCurveSecondDeriv P := by
  rw [fig2DetectionCurveSecondDeriv_def]
  exact (maxDetectionCurveDeriv2_pos_iff fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_one one_pos
    (by linarith)).mpr hPI

/-- For $P > P_*$, the second derivative $f''(P)$ is strictly negative, confirming that the
Figure 2 detection probability curve is strictly concave above the inflection point $P_*$
(line 332). -/
theorem fig2DetectionCurveSecondDeriv_neg_of_gt_inflection {P : ℝ}
    (hIP : fig2InflectionPoint < P) :
    fig2DetectionCurveSecondDeriv P < 0 := by
  rw [fig2DetectionCurveSecondDeriv_def]
  exact (maxDetectionCurveDeriv2_neg_iff fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_one one_pos
    (by linarith [fig2InflectionPoint_bounds.1])).mpr hIP

/-- The tangent residual function $r(P) = \mathrm{tangentResidual}(P_{\mathrm{FA}}, 1, P) =
f(P) - f(0) - P f'(P)$ whose positive zero defines the unique origin-tangent operating point
$P_{\mathrm{t}}$ via Eq. (31) ($f'(P_{\mathrm{t}}) P_{\mathrm{t}} + f(0) =
f(P_{\mathrm{t}})$, line 338). -/
noncomputable def fig2TangentResidual (P : ℝ) : ℝ :=
  tangentResidual fig2FalseAlarmProb 1 P

theorem fig2TangentResidual_def (P : ℝ) :
    fig2TangentResidual P = tangentResidual fig2FalseAlarmProb 1 P := by
  rfl

@[simp]
theorem fig2TangentResidual_zero : fig2TangentResidual 0 = 0 := by
  rw [fig2TangentResidual_def, tangentResidual_zero]

/-- For every $P > -1$, the Figure 2 tangent residual $r(P) = f(P) - f(0) - P f'(P)$ has
derivative $r'(P) = -P f''(P)$. -/
theorem hasDerivAt_fig2TangentResidual {P : ℝ} (hP : -1 < P) :
    HasDerivAt fig2TangentResidual (-P * fig2DetectionCurveSecondDeriv P) P := by
  have hfun : fig2TangentResidual = tangentResidual fig2FalseAlarmProb 1 :=
    funext fig2TangentResidual_def
  rw [hfun, fig2DetectionCurveSecondDeriv_def]
  exact hasDerivAt_tangentResidual fig2FalseAlarmProb_pos (by linarith)

/-- For every $P > -1$, `deriv fig2TangentResidual P = -P * fig2DetectionCurveSecondDeriv P`. -/
theorem deriv_fig2TangentResidual {P : ℝ} (hP : -1 < P) :
    deriv fig2TangentResidual P = -P * fig2DetectionCurveSecondDeriv P :=
  (hasDerivAt_fig2TangentResidual hP).deriv

/-- For $P > -1$, vanishing of `fig2TangentResidual P` is equivalent to the paper's tangent point
equation Eq. (31):
$\frac{\mathrm{d}f(P)}{\mathrm{d}P} P + f(0) = f(P)$. -/
theorem fig2TangentResidual_eq_zero_iff_deriv_eq {P : ℝ} (hP : -1 < P) :
    fig2TangentResidual P = 0 ↔
      deriv fig2DetectionCurve P * P + fig2DetectionCurve 0 = fig2DetectionCurve P := by
  simp_rw [fig2TangentResidual_def, tangentResidual_def, deriv_fig2DetectionCurve hP,
    fig2DetectionCurveDeriv_def, fig2DetectionCurve_def]
  constructor <;> intro h <;> linarith

/-- Factored representation of the Figure 2 tangent residual:
$r(P) = \left(1 - \frac{5 \ln 10 \cdot P}{(1 + P)^2}\right) f(P) - P_{\mathrm{FA}}$. -/
theorem fig2TangentResidual_eq_factor (P : ℝ) :
    fig2TangentResidual P =
      (1 - 5 * Real.log 10 * P / (1 + P) ^ 2) * fig2DetectionCurve P - fig2FalseAlarmProb := by
  rw [fig2TangentResidual_def, tangentResidual_def, maxDetectionCurve_zero,
    ← fig2DetectionCurveDeriv_def, fig2DetectionCurveDeriv_eq, ← fig2DetectionCurve_def]
  ring

/-- The Figure 2 tangent residual $r(P)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_fig2TangentResidual :
    ContinuousOn fig2TangentResidual (Set.Ici 0) :=
  fun _ hx ↦ (hasDerivAt_fig2TangentResidual
    (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt

/-- The Figure 2 tangent residual $r(P)$ is strictly decreasing on $[0, P_*]$ because
$r'(P) = -P f''(P) < 0$ on $(0, P_*)$. -/
theorem strictAntiOn_fig2TangentResidual_Icc :
    StrictAntiOn fig2TangentResidual (Set.Icc 0 fig2InflectionPoint) := by
  have hfun : fig2TangentResidual = tangentResidual fig2FalseAlarmProb 1 :=
    funext fig2TangentResidual_def
  rw [hfun, fig2InflectionPoint_def]
  exact strictAntiOn_tangentResidual_Icc fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_exp_neg_two
    one_pos

/-- The Figure 2 tangent residual $r(P)$ is strictly increasing on $[P_*, \infty)$ because
$r'(P) = -P f''(P) > 0$ on $(P_*, \infty)$. -/
theorem strictMonoOn_fig2TangentResidual_Ici :
    StrictMonoOn fig2TangentResidual (Set.Ici fig2InflectionPoint) := by
  have hfun : fig2TangentResidual = tangentResidual fig2FalseAlarmProb 1 :=
    funext fig2TangentResidual_def
  rw [hfun, fig2InflectionPoint_def]
  exact strictMonoOn_tangentResidual_Ici fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_exp_neg_two
    one_pos

/-- On $(0, P_*]$, the Figure 2 tangent residual is strictly negative: $r(P) < 0$. -/
theorem fig2TangentResidual_neg_of_mem_Ioc {P : ℝ}
    (hP : P ∈ Set.Ioc 0 fig2InflectionPoint) :
    fig2TangentResidual P < 0 := by
  rw [fig2TangentResidual_def]
  exact tangentResidual_neg_of_le_inflectionThreshold fig2FalseAlarmProb_pos
    fig2FalseAlarmProb_lt_exp_neg_two one_pos hP.1 hP.2

/-- At $P = 9$, the Figure 2 tangent residual is strictly negative: $r(9) < 0$. -/
theorem fig2TangentResidual_nine_lt_zero : fig2TangentResidual 9 < 0 := by
  rw [fig2TangentResidual_eq_factor]
  have hcoeff : 1 - 5 * Real.log 10 * 9 / (1 + (9 : ℝ)) ^ 2 < 0 := by
    linarith [log_ten_gt_d9]
  have hprod : (1 - 5 * Real.log 10 * 9 / (1 + (9 : ℝ)) ^ 2) * fig2DetectionCurve 9 < 0 :=
    mul_neg_of_neg_of_pos hcoeff (fig2DetectionCurve_pos 9)
  linarith [fig2FalseAlarmProb_pos]

/-- At $P = 9.406 = 9406 / 1000$, the Figure 2 tangent residual is strictly negative:
$r(9.406) < 0$. -/
theorem fig2TangentResidual_9406_lt_zero : fig2TangentResidual (9406 / 1000) < 0 := by
  rw [fig2TangentResidual_eq_factor]
  have hcoeff :
      1 - 5 * Real.log 10 * (9406 / 1000) / (1 + (9406 / 1000 : ℝ)) ^ 2 < 0 := by
    ring_nf
    linarith [log_ten_gt_d9]
  have hprod :
      (1 - 5 * Real.log 10 * (9406 / 1000) / (1 + (9406 / 1000 : ℝ)) ^ 2) *
        fig2DetectionCurve (9406 / 1000) < 0 :=
    mul_neg_of_neg_of_pos hcoeff (fig2DetectionCurve_pos (9406 / 1000))
  linarith [fig2FalseAlarmProb_pos]

/-- At $P = 9.408 = 9408 / 1000$, the Figure 2 tangent residual is strictly positive:
$0 < r(9.408)$. -/
theorem fig2TangentResidual_9408_gt_zero : 0 < fig2TangentResidual (9408 / 1000) := by
  rw [fig2TangentResidual_eq_factor, fig2FalseAlarmProb_eq_div]
  have hcoeff :
      (1 / 10000 : ℝ) <
        1 - 5 * Real.log 10 * (9408 / 1000) / (1 + (9408 / 1000 : ℝ)) ^ 2 := by
    ring_nf
    linarith [log_ten_lt_d9]
  have hcurve : (1 / 10 : ℝ) < fig2DetectionCurve (9408 / 1000) := by
    rw [← fig2DetectionCurve_four, fig2DetectionCurve_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have hmul :
      (1 / 10000 : ℝ) * (1 / 10) <
        (1 - 5 * Real.log 10 * (9408 / 1000) / (1 + (9408 / 1000 : ℝ)) ^ 2) *
          fig2DetectionCurve (9408 / 1000) :=
    mul_lt_mul hcoeff hcurve.le (by norm_num) (by linarith)
  linarith

/-- At $P = 10$, the Figure 2 tangent residual is strictly positive: $0 < r(10)$. -/
theorem fig2TangentResidual_ten_gt_zero : 0 < fig2TangentResidual 10 := by
  rw [fig2TangentResidual_eq_factor, fig2FalseAlarmProb_eq_div]
  have hcoeff :
      (1 / 10000 : ℝ) < 1 - 5 * Real.log 10 * 10 / (1 + (10 : ℝ)) ^ 2 := by
    linarith [log_ten_lt_d9]
  have hcurve : (1 / 10 : ℝ) < fig2DetectionCurve 10 := by
    rw [← fig2DetectionCurve_four, fig2DetectionCurve_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have hmul :
      (1 / 10000 : ℝ) * (1 / 10) <
        (1 - 5 * Real.log 10 * 10 / (1 + (10 : ℝ)) ^ 2) * fig2DetectionCurve 10 :=
    mul_lt_mul hcoeff hcurve.le (by norm_num) (by linarith)
  linarith

/-- **Existence and Tight Enclosure of the Figure 2 Tangent Point $P_{\mathrm{t}} \approx 9.4070$**
(Section 3.2, line 408): there exists a tangent operating point
$P_{\mathrm{t}} \in (9.406, 9.408)$ solving the tangent equation Eq. (31), i.e.,
`fig2TangentResidual Pt = 0` and
`deriv fig2DetectionCurve Pt * Pt + fig2DetectionCurve 0 = fig2DetectionCurve Pt`. -/
theorem exists_fig2TangentPoint_mem_Ioo :
    ∃ Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ),
      fig2TangentResidual Pt = 0 ∧
        deriv fig2DetectionCurve Pt * Pt + fig2DetectionCurve 0 = fig2DetectionCurve Pt := by
  have hcont : ContinuousOn fig2TangentResidual (Set.Icc (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :=
    continuousOn_fig2TangentResidual.mono fun x hx ↦ by
      rw [Set.mem_Ici]
      linarith [hx.1]
  have h0 : (0 : ℝ) ∈ Set.Ioo (fig2TangentResidual (9406 / 1000))
      (fig2TangentResidual (9408 / 1000)) :=
    ⟨fig2TangentResidual_9406_lt_zero, fig2TangentResidual_9408_gt_zero⟩
  obtain ⟨Pt, hPt_mem, hPt_eq⟩ := intermediate_value_Ioo (by norm_num) hcont h0
  have hPt_gt : -1 < Pt := by linarith [hPt_mem.1]
  exact ⟨Pt, hPt_mem, hPt_eq, (fig2TangentResidual_eq_zero_iff_deriv_eq hPt_gt).mp hPt_eq⟩

/-- Equivalence between `OptimalWaveform.IsTangentPoint fig2FalseAlarmProb 1 Pt` and being a
positive root of `fig2TangentResidual`. -/
theorem isTangentPoint_fig2_iff (Pt : ℝ) :
    IsTangentPoint fig2FalseAlarmProb 1 Pt ↔ 0 < Pt ∧ fig2TangentResidual Pt = 0 := by
  rw [fig2TangentResidual_def]
  exact isTangentPoint_iff_tangentResidual_eq_zero fig2FalseAlarmProb 1 Pt

/-- **Global Uniqueness and Enclosure of the Positive Figure 2 Tangent Point $P_{\mathrm{t}}$**
(Section 3.2, lines 337--340 and 408): there exists a unique positive solution $P_{\mathrm{t}} > 0$
to the tangent equation Eq. (31) (`fig2TangentResidual Pt = 0`). -/
theorem existsUnique_fig2TangentPoint_pos :
    ∃! Pt : ℝ, 0 < Pt ∧ fig2TangentResidual Pt = 0 := by
  simp_rw [← isTangentPoint_fig2_iff]
  exact existsUnique_isTangentPoint fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_exp_neg_two one_pos

/-- Any `Pt` satisfying `IsTangentPoint fig2FalseAlarmProb 1 Pt` automatically belongs to the
tight interval $(9.406, 9.408)$. -/
theorem fig2TangentPoint_mem_Ioo_of_isTangentPoint {Pt : ℝ}
    (hPt : IsTangentPoint fig2FalseAlarmProb 1 Pt) :
    Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ) := by
  obtain ⟨Pt₀, hPt₀_mem, hPt₀_res, _⟩ := exists_fig2TangentPoint_mem_Ioo
  have hPt₀_tan : IsTangentPoint fig2FalseAlarmProb 1 Pt₀ :=
    (isTangentPoint_fig2_iff Pt₀).mpr ⟨by linarith [hPt₀_mem.1], hPt₀_res⟩
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isTangentPoint fig2FalseAlarmProb_pos fig2FalseAlarmProb_lt_exp_neg_two one_pos
  have heq : Pt = Pt₀ := (huniq Pt hPt).trans (huniq Pt₀ hPt₀_tan).symm
  rwa [heq]

/-! ### 4. Verification of the Three Figure 2 Operating Regimes ($P = 1$, $P = 7$, $P = 15$) -/

/-- The true sensing-optimal radar SNR distribution portrayed in Figures 2(b)--2(d), defined via
`OptimalWaveform.optimalPowerDist`: for $P \le P_{\mathrm{t}}$, the two-point mixture
$\frac{P_{\mathrm{t}} - P}{P_{\mathrm{t}}} \delta_0 + \frac{P}{P_{\mathrm{t}}}
\delta_{P_{\mathrm{t}}}$; for $P > P_{\mathrm{t}}$, the deterministic Dirac measure $\delta_P$. -/
noncomputable def fig2OptimalSnrDist (Pt P : ℝ) : Measure ℝ :=
  optimalPowerDist Pt P

theorem fig2OptimalSnrDist_def (Pt P : ℝ) :
    fig2OptimalSnrDist Pt P = optimalPowerDist Pt P := by
  rfl

theorem fig2OptimalSnrDist_of_le {Pt P : ℝ} (h : P ≤ Pt) :
    fig2OptimalSnrDist Pt P = twoPointMixtureMeasure 0 Pt P 0 Pt := by
  rw [fig2OptimalSnrDist_def, optimalPowerDist_of_le h]

theorem fig2OptimalSnrDist_of_gt {Pt P : ℝ} (h : Pt < P) :
    fig2OptimalSnrDist Pt P = Measure.dirac P := by
  rw [fig2OptimalSnrDist_def, optimalPowerDist_of_gt h]

theorem fig2OptimalSnrDist_of_ge {Pt P : ℝ} (hPt : 0 < Pt) (h : Pt ≤ P) :
    fig2OptimalSnrDist Pt P = Measure.dirac P := by
  rw [fig2OptimalSnrDist_def, optimalPowerDist_of_ge hPt h]

/-- For $P_{\mathrm{t}} > 0$ and $P \ge 0$, `fig2OptimalSnrDist Pt P` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_fig2OptimalSnrDist {Pt P : ℝ} (hPt : 0 < Pt) (hP : 0 ≤ P) :
    IsProbabilityMeasure (fig2OptimalSnrDist Pt P) := by
  by_cases hle : P ≤ Pt
  · rw [fig2OptimalSnrDist_of_le hle]
    exact isProbabilityMeasure_twoPointMixtureMeasure hPt hP hle 0 Pt
  · rw [fig2OptimalSnrDist_of_gt (lt_of_not_ge hle)]
    exact Measure.dirac.isProbabilityMeasure

/-- For $P_{\mathrm{t}} > 0$ and $P \ge 0$, the expected SNR of `fig2OptimalSnrDist Pt P` equals the
power budget $P$. -/
theorem expectedResourceCost_fig2OptimalSnrDist {Pt P : ℝ} (hPt : 0 < Pt) (hP : 0 ≤ P) :
    expectedResourceCost id (fig2OptimalSnrDist Pt P) = P := by
  by_cases hle : P ≤ Pt
  · rw [fig2OptimalSnrDist_of_le hle, expectedResourceCost_def,
      integral_twoPointMixtureMeasure hPt hP hle 0 Pt id, id, id,
      twoPointWeight₁_mul_add_twoPointWeight₂_mul hPt.ne P]
  · rw [fig2OptimalSnrDist_of_gt (lt_of_not_ge hle), expectedResourceCost_dirac, id]

/-- Ordering of the Figure 2 benchmark power levels relative to the inflection point $P_*$ and any
tangent point $P_{\mathrm{t}} \in (9.406, 9.408)$:
$0 < 1 < P_* < 7 < P_{\mathrm{t}} < 15$. -/
theorem fig2_operating_points_ordering {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (1 : ℝ) < fig2InflectionPoint ∧
      fig2InflectionPoint < 7 ∧
      (7 : ℝ) < Pt ∧
      Pt < 15 := by
  obtain ⟨hI_lo, hI_hi⟩ := fig2InflectionPoint_bounds
  exact ⟨by linarith, by linarith, by linarith [hPt.1], by linarith [hPt.2]⟩

/-- **Figure 2(b) Operating Point ($P = 1 < P_{\mathrm{t}}$, line 388)**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the optimal two-point weight at $\rho = 0$ satisfies
$0.893 < \mathrm{twoPointWeight}_1(0, P_{\mathrm{t}}, 1) < 0.894$ (matching the spike of height
$\approx 0.8937$ at $\rho = 0$ in Figure 2(b)). -/
theorem fig2_power1_weight1_bounds {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (893 / 1000 : ℝ) < twoPointWeight₁ 0 Pt 1 ∧ twoPointWeight₁ 0 Pt 1 < 894 / 1000 := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  rw [twoPointWeight₁_zero_left]
  constructor
  · rw [lt_div_iff₀ hPt_pos]
    linarith [hPt.1]
  · rw [div_lt_iff₀ hPt_pos]
    linarith [hPt.2]

/-- **Figure 2(b) Operating Point ($P = 1 < P_{\mathrm{t}}$, line 388)**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the optimal two-point weight at $\rho = P_{\mathrm{t}}$
satisfies $0.106 < \mathrm{twoPointWeight}_2(0, P_{\mathrm{t}}, 1) < 0.107$ (matching the spike of
height $\approx 0.1063$ at $\rho = P_{\mathrm{t}}$ in Figure 2(b)). -/
theorem fig2_power1_weight2_bounds {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (106 / 1000 : ℝ) < twoPointWeight₂ 0 Pt 1 ∧ twoPointWeight₂ 0 Pt 1 < 107 / 1000 := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  rw [twoPointWeight₂_zero_left]
  constructor
  · rw [lt_div_iff₀ hPt_pos]
    linarith [hPt.2]
  · rw [div_lt_iff₀ hPt_pos]
    linarith [hPt.1]

/-- At the Figure 2(b) operating point $P = 1$, for any $P_{\mathrm{t}} \in (9.406, 9.408)$,
`fig2OptimalSnrDist Pt 1` is the two-point mixture on $\{0, P_{\mathrm{t}}\}$ with expected power
$1$ and expected detection probability $p_1 f(0) + p_2 f(P_{\mathrm{t}})$. -/
theorem expectedResourceCost_fig2OptimalSnrDist_power1 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    fig2OptimalSnrDist Pt 1 = twoPointMixtureMeasure 0 Pt 1 0 Pt ∧
      expectedResourceCost id (fig2OptimalSnrDist Pt 1) = 1 ∧
      (∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt 1) =
        twoPointWeight₁ 0 Pt 1 * fig2DetectionCurve 0 +
          twoPointWeight₂ 0 Pt 1 * fig2DetectionCurve Pt := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  have hle : (1 : ℝ) ≤ Pt := by linarith [hPt.1]
  refine ⟨fig2OptimalSnrDist_of_le hle,
    expectedResourceCost_fig2OptimalSnrDist hPt_pos (by norm_num), ?_⟩
  rw [fig2OptimalSnrDist_of_le hle,
    integral_twoPointMixtureMeasure hPt_pos (by norm_num) hle 0 Pt fig2DetectionCurve]

/-- **Figure 2(c) Operating Point ($P = 7 < P_{\mathrm{t}}$, line 393 and Remark 2)**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the optimal two-point weight at $\rho = 0$ satisfies
$0.255 < \mathrm{twoPointWeight}_1(0, P_{\mathrm{t}}, 7) < 0.256$ (matching the spike of height
$\approx 0.2559$ at $\rho = 0$ in Figure 2(c)). -/
theorem fig2_power7_weight1_bounds {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (255 / 1000 : ℝ) < twoPointWeight₁ 0 Pt 7 ∧ twoPointWeight₁ 0 Pt 7 < 256 / 1000 := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  rw [twoPointWeight₁_zero_left]
  constructor
  · rw [lt_div_iff₀ hPt_pos]
    linarith [hPt.1]
  · rw [div_lt_iff₀ hPt_pos]
    linarith [hPt.2]

/-- **Figure 2(c) Operating Point ($P = 7 < P_{\mathrm{t}}$, line 393 and Remark 2)**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the optimal two-point weight at $\rho = P_{\mathrm{t}}$
satisfies $0.744 < \mathrm{twoPointWeight}_2(0, P_{\mathrm{t}}, 7) < 0.745$ (matching the spike of
height $\approx 0.7441$ at $\rho = P_{\mathrm{t}}$ in Figure 2(c)). -/
theorem fig2_power7_weight2_bounds {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (744 / 1000 : ℝ) < twoPointWeight₂ 0 Pt 7 ∧ twoPointWeight₂ 0 Pt 7 < 745 / 1000 := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  rw [twoPointWeight₂_zero_left]
  constructor
  · rw [lt_div_iff₀ hPt_pos]
    linarith [hPt.2]
  · rw [div_lt_iff₀ hPt_pos]
    linarith [hPt.1]

/-- At the Figure 2(c) operating point $P = 7 \in (P_*, P_{\mathrm{t}})$, the optimal SNR
distribution is the two-point mixture on $\{0, P_{\mathrm{t}}\}$ with expected power $7$ and
expected detection probability $p_1 f(0) + p_2 f(P_{\mathrm{t}})$. -/
theorem expectedResourceCost_fig2OptimalSnrDist_power7 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    fig2OptimalSnrDist Pt 7 = twoPointMixtureMeasure 0 Pt 7 0 Pt ∧
      expectedResourceCost id (fig2OptimalSnrDist Pt 7) = 7 ∧
      (∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt 7) =
        twoPointWeight₁ 0 Pt 7 * fig2DetectionCurve 0 +
          twoPointWeight₂ 0 Pt 7 * fig2DetectionCurve Pt := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  have hle : (7 : ℝ) ≤ Pt := by linarith [hPt.1]
  refine ⟨fig2OptimalSnrDist_of_le hle,
    expectedResourceCost_fig2OptimalSnrDist hPt_pos (by norm_num), ?_⟩
  rw [fig2OptimalSnrDist_of_le hle,
    integral_twoPointMixtureMeasure hPt_pos (by norm_num) hle 0 Pt fig2DetectionCurve]

/-- **Figure 2(d) Operating Point ($P = 15 > P_{\mathrm{t}}$, line 398)**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the optimal SNR distribution is the deterministic Dirac
measure $\delta_{15}$ with expected power $15$ and detection probability $f(15)$. -/
theorem expectedResourceCost_fig2OptimalSnrDist_power15 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    fig2OptimalSnrDist Pt 15 = Measure.dirac 15 ∧
      expectedResourceCost id (fig2OptimalSnrDist Pt 15) = 15 ∧
      (∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt 15) = fig2DetectionCurve 15 := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  have hgt : Pt < (15 : ℝ) := by linarith [hPt.2]
  refine ⟨fig2OptimalSnrDist_of_gt hgt,
    expectedResourceCost_fig2OptimalSnrDist hPt_pos (by norm_num), ?_⟩
  rw [fig2OptimalSnrDist_of_gt hgt, integral_dirac]

/-- For $P_{\mathrm{t}} > 0$ and any power budget $P \in \mathbb{R}$, the true two-point
$2 \times 2$ MIMO covariance mixture placing weight
$\mathrm{twoPointWeight}_1(0, P_{\mathrm{t}}, P) = (P_{\mathrm{t}} - P)/P_{\mathrm{t}}$ at
$\mathbf{0}$ and weight
$\mathrm{twoPointWeight}_2(0, P_{\mathrm{t}}, P) = P/P_{\mathrm{t}}$ at
$P_{\mathrm{t}}\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$ (repaired Eq. (34),
lines 369--379) has expected trace equal to $P$. -/
theorem fig2OptimalCovMixture_trace_re {Pt : ℝ} (hPt : Pt ≠ 0) (P : ℝ) :
    twoPointWeight₁ 0 Pt P * (Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ)).re +
      twoPointWeight₂ 0 Pt P *
        (Matrix.trace (rankOneOptCov Pt fig2PrincipalEigenvector)).re = P := by
  rw [Matrix.trace_zero, Complex.zero_re,
    trace_rankOneOptCov_re Pt dotProduct_star_fig2PrincipalEigenvector_self,
    twoPointWeight₁_mul_add_twoPointWeight₂_mul hPt.symm P]

private lemma fig2_optimal_of_lt {Pt P : ℝ} (hPt : IsTangentPoint fig2FalseAlarmProb 1 Pt)
    (hP0 : 0 < P) (hPPt : P < Pt) :
    fig2DetectionCurve P < ∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt P ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id P
        (fig2OptimalSnrDist Pt P) ∧
      (∀ μ : Measure ℝ,
        IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id P μ →
          μ = fig2OptimalSnrDist Pt P) ∧
      IsSensingOptimalDist (psdCovSet 2)
        (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          fig2BenchmarkChannel)
        covPowerResource P (optimalRankOneCovDist Pt P fig2PrincipalEigenvector) ∧
      (∀ μ : Measure (Matrix (Fin 2) (Fin 2) ℂ),
        IsSensingOptimalDist (psdCovSet 2)
          (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
            fig2BenchmarkChannel)
          covPowerResource P μ →
          μ = optimalRankOneCovDist Pt P fig2PrincipalEigenvector) ∧
      IsSensingOptimalDist Set.univ
        (waveformDetectionCost fig2FalseAlarmProb fig2FadingMeanSq fig2NoisePower
          fig2BenchmarkChannel)
        waveformPowerCost P
        (optimalRankOneWaveformDist Pt P fig2PrincipalEigenvector :
          Measure (Matrix (Fin 2) (Fin fig2NumSlots) ℂ)) := by
  have hp0 := fig2FalseAlarmProb_pos
  have hp2 := fig2FalseAlarmProb_lt_exp_neg_two
  have hα_pos : 0 < maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
      fig2BenchmarkChannel := by
    rw [fig2BenchmarkChannel_maxChannelGain]
    exact zero_lt_one
  have hPt_ch : IsTangentPoint fig2FalseAlarmProb
      (maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
        fig2BenchmarkChannel) Pt := by
    rwa [fig2BenchmarkChannel_maxChannelGain]
  have hGu := fig2BenchmarkChannel_gram_mulVec_maxEigenvalue
  have hcurve_fun : fig2DetectionCurve = maxDetectionCurve fig2FalseAlarmProb 1 :=
    funext fig2DetectionCurve_def
  have hdist_fun : fig2OptimalSnrDist Pt P = optimalPowerDist Pt P :=
    fig2OptimalSnrDist_def Pt P
  obtain ⟨i₀, hi₀, h_unique, hcov_eq⟩ := fig2BenchmarkChannel_unique_maxEigenvalue
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcurve_fun, hdist_fun]
    exact maxDetectionCurve_lt_integral_optimalPowerDist_of_lt hp0 hp2 one_pos hPt hP0 hPPt
  · rw [hcurve_fun, hdist_fun]
    exact (isSensingOptimalDist_optimalPowerDist_of_le hp0 hp2 one_pos hPt hP0.le hPPt.le).2.2.2.2
  · intro μ hopt
    rw [hcurve_fun] at hopt
    rw [hdist_fun]
    exact eq_optimalPowerDist_of_isSensingOptimalDist hp0 hp2 one_pos hPt hP0.le hopt
  · exact (isSensingOptimalDist_optimalRankOneCovDist_of_le hp0 hp2 fig2FadingMeanSq_pos
      (Nat.cast_pos.mpr fig2NumSlots_pos) fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch
      hP0.le hPPt.le dotProduct_star_fig2PrincipalEigenvector_self hGu).2.2.2
  · intro μ hopt
    have huniq := (eq_optimalRankOneCovDist_of_isSensingOptimalDist hp0 hp2 fig2FadingMeanSq_pos
      (Nat.cast_pos.mpr fig2NumSlots_pos) fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch
      hP0.le (hi₀.trans fig2BenchmarkChannel_maxEigenvalue.symm)
      (fun i hi ↦ by rw [fig2BenchmarkChannel_maxEigenvalue]; exact h_unique i hi) hopt).2.2
    rw [huniq]
    simp only [optimalRankOneCovDist_def, hcov_eq Pt, hcov_eq P]
  · exact (isSensingOptimalDist_optimalRankOneWaveformDist fig2NumSlots_pos hp0 hp2
      fig2FadingMeanSq_pos fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch hP0.le
      dotProduct_star_fig2PrincipalEigenvector_self hGu).2.2

/-- **Figure 2(b) Full Optimality & Strict Gain Certification ($P = 1 < P_{\mathrm{t}}$)**:
for the Figure 2 tangent point $P_{\mathrm{t}}$, the two-point mixture achieves strictly higher
detection probability than deterministic power $P = 1$ and is uniquely sensing-optimal across 1D
power (`Set.Ici 0`), $2 \times 2$ PSD covariance (`psdCovSet 2`, Remark 2), and $2 \times 2$
waveform distributions (`Set.univ`). -/
theorem fig2_power1_optimal {Pt : ℝ} (hPt : IsTangentPoint fig2FalseAlarmProb 1 Pt) :
    fig2DetectionCurve 1 < ∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt 1 ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 1
        (fig2OptimalSnrDist Pt 1) ∧
      (∀ μ : Measure ℝ,
        IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 1 μ →
          μ = fig2OptimalSnrDist Pt 1) ∧
      IsSensingOptimalDist (psdCovSet 2)
        (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          fig2BenchmarkChannel)
        covPowerResource 1 (optimalRankOneCovDist Pt 1 fig2PrincipalEigenvector) ∧
      (∀ μ : Measure (Matrix (Fin 2) (Fin 2) ℂ),
        IsSensingOptimalDist (psdCovSet 2)
          (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
            fig2BenchmarkChannel)
          covPowerResource 1 μ →
          μ = optimalRankOneCovDist Pt 1 fig2PrincipalEigenvector) ∧
      IsSensingOptimalDist Set.univ
        (waveformDetectionCost fig2FalseAlarmProb fig2FadingMeanSq fig2NoisePower
          fig2BenchmarkChannel)
        waveformPowerCost 1
        (optimalRankOneWaveformDist Pt 1 fig2PrincipalEigenvector :
          Measure (Matrix (Fin 2) (Fin fig2NumSlots) ℂ)) :=
  fig2_optimal_of_lt hPt zero_lt_one
    (by linarith [(fig2TangentPoint_mem_Ioo_of_isTangentPoint hPt).1])

/-- **Figure 2(c) Full Optimality & Strict Gain Certification ($P_* < P = 7 < P_{\mathrm{t}}$)**:
for the Figure 2 tangent point $P_{\mathrm{t}}$, even though $P = 7$ lies in the locally concave
region $(P_*, \infty)$, the two-point mixture strictly outperforms deterministic power $P = 7$ and
is uniquely sensing-optimal across 1D power (`Set.Ici 0`), $2 \times 2$ PSD covariance
(`psdCovSet 2`, Remark 2), and $2 \times 2$ waveform distributions (`Set.univ`). -/
theorem fig2_power7_optimal {Pt : ℝ} (hPt : IsTangentPoint fig2FalseAlarmProb 1 Pt) :
    fig2DetectionCurve 7 < ∫ ρ, fig2DetectionCurve ρ ∂fig2OptimalSnrDist Pt 7 ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7
        (fig2OptimalSnrDist Pt 7) ∧
      (∀ μ : Measure ℝ,
        IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7 μ →
          μ = fig2OptimalSnrDist Pt 7) ∧
      IsSensingOptimalDist (psdCovSet 2)
        (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          fig2BenchmarkChannel)
        covPowerResource 7 (optimalRankOneCovDist Pt 7 fig2PrincipalEigenvector) ∧
      (∀ μ : Measure (Matrix (Fin 2) (Fin 2) ℂ),
        IsSensingOptimalDist (psdCovSet 2)
          (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
            fig2BenchmarkChannel)
          covPowerResource 7 μ →
          μ = optimalRankOneCovDist Pt 7 fig2PrincipalEigenvector) ∧
      IsSensingOptimalDist Set.univ
        (waveformDetectionCost fig2FalseAlarmProb fig2FadingMeanSq fig2NoisePower
          fig2BenchmarkChannel)
        waveformPowerCost 7
        (optimalRankOneWaveformDist Pt 7 fig2PrincipalEigenvector :
          Measure (Matrix (Fin 2) (Fin fig2NumSlots) ℂ)) :=
  fig2_optimal_of_lt hPt (by norm_num)
    (by linarith [(fig2TangentPoint_mem_Ioo_of_isTangentPoint hPt).1])

/-- **Figure 2(d) Full Optimality & Uniqueness Certification ($P = 15 > P_{\mathrm{t}}$)**:
at $P = 15$, the optimal power, covariance, and waveform distributions collapse to deterministic
Dirac measures at $\rho = 15$, $\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(15)$, and
$\mathbf{X}(15, \mathbf{u}_{\max})$, with uniqueness on `Set.Ici 0` and `psdCovSet 2`. -/
theorem fig2_power15_optimal {Pt : ℝ} (hPt : IsTangentPoint fig2FalseAlarmProb 1 Pt) :
    fig2OptimalSnrDist Pt 15 = Measure.dirac 15 ∧
      IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15 (Measure.dirac 15) ∧
      (∀ μ : Measure ℝ,
        IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15 μ →
          μ = Measure.dirac 15) ∧
      IsSensingOptimalDist (psdCovSet 2)
        (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          fig2BenchmarkChannel)
        covPowerResource 15 (Measure.dirac (rankOneOptCov 15 fig2PrincipalEigenvector)) ∧
      (∀ μ : Measure (Matrix (Fin 2) (Fin 2) ℂ),
        IsSensingOptimalDist (psdCovSet 2)
          (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
            fig2BenchmarkChannel)
          covPowerResource 15 μ →
          μ = Measure.dirac (rankOneOptCov 15 fig2PrincipalEigenvector)) ∧
      IsSensingOptimalDist Set.univ
        (waveformDetectionCost fig2FalseAlarmProb fig2FadingMeanSq fig2NoisePower
          fig2BenchmarkChannel)
        waveformPowerCost 15
        (Measure.dirac (rankOneOptWaveform 15 fig2PrincipalEigenvector) :
          Measure (Matrix (Fin 2) (Fin fig2NumSlots) ℂ)) := by
  have hp0 := fig2FalseAlarmProb_pos
  have hp2 := fig2FalseAlarmProb_lt_exp_neg_two
  have hIoo := fig2TangentPoint_mem_Ioo_of_isTangentPoint hPt
  have hPt_lt : Pt < (15 : ℝ) := by linarith [hIoo.2]
  have hα_pos : 0 < maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
      fig2BenchmarkChannel := by
    rw [fig2BenchmarkChannel_maxChannelGain]
    exact zero_lt_one
  have hPt_ch : IsTangentPoint fig2FalseAlarmProb
      (maxChannelGain fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
        fig2BenchmarkChannel) Pt := by
    rwa [fig2BenchmarkChannel_maxChannelGain]
  have hGu := fig2BenchmarkChannel_gram_mulVec_maxEigenvalue
  have hcurve_fun : fig2DetectionCurve = maxDetectionCurve fig2FalseAlarmProb 1 :=
    funext fig2DetectionCurve_def
  obtain ⟨i₀, hi₀, h_unique, hcov_eq⟩ := fig2BenchmarkChannel_unique_maxEigenvalue
  have h15_dirac : fig2OptimalSnrDist Pt 15 = Measure.dirac 15 := fig2OptimalSnrDist_of_gt hPt_lt
  have hcov_dirac : optimalRankOneCovDist Pt 15 fig2PrincipalEigenvector =
      Measure.dirac (rankOneOptCov 15 fig2PrincipalEigenvector) :=
    optimalRankOneCovDist_of_gt Pt 15 fig2PrincipalEigenvector hPt_lt
  have hwf_dirac :
      (optimalRankOneWaveformDist Pt 15 fig2PrincipalEigenvector :
        Measure (Matrix (Fin 2) (Fin fig2NumSlots) ℂ)) =
      Measure.dirac (rankOneOptWaveform 15 fig2PrincipalEigenvector) :=
    optimalRankOneWaveformDist_of_gt Pt 15 fig2PrincipalEigenvector hPt_lt
  refine ⟨h15_dirac, ?_, ?_, ?_, ?_, ?_⟩
  · have hopt := (isSensingOptimalDist_optimalPowerDist_of_ge hp0 hp2 one_pos hPt hPt_lt.le).2.2.2
    rw [optimalPowerDist_of_gt hPt_lt, ← hcurve_fun] at hopt
    exact hopt
  · intro μ hopt
    rw [hcurve_fun] at hopt
    have huniq := eq_optimalPowerDist_of_isSensingOptimalDist hp0 hp2 one_pos hPt (by norm_num) hopt
    rwa [optimalPowerDist_of_gt hPt_lt] at huniq
  · rw [← hcov_dirac]
    exact (isSensingOptimalDist_optimalRankOneCovDist_of_ge hp0 hp2 fig2FadingMeanSq_pos
      (Nat.cast_pos.mpr fig2NumSlots_pos) fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch
      hPt_lt.le dotProduct_star_fig2PrincipalEigenvector_self hGu).2.2.2
  · intro μ hopt
    have huniq := (eq_optimalRankOneCovDist_of_isSensingOptimalDist hp0 hp2 fig2FadingMeanSq_pos
      (Nat.cast_pos.mpr fig2NumSlots_pos) fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch
      (by norm_num) (hi₀.trans fig2BenchmarkChannel_maxEigenvalue.symm)
      (fun i hi ↦ by rw [fig2BenchmarkChannel_maxEigenvalue]; exact h_unique i hi) hopt).2.1
      hPt_lt.le
    rw [huniq, hcov_eq 15]
  · rw [← hwf_dirac]
    exact (isSensingOptimalDist_optimalRankOneWaveformDist fig2NumSlots_pos hp0 hp2
      fig2FadingMeanSq_pos fig2NoisePower_pos fig2BenchmarkChannel hα_pos hPt_ch (by norm_num)
      dotProduct_star_fig2PrincipalEigenvector_self hGu).2.2

/-! ### 5. Formalization Note Witnesses on the Figure 2 Benchmark (`erratum2_*`, `erratum3_*`) -/

/-- **Note 2a (Paper's displayed low-power two-point distribution, lines 346, 359--360,
371--372)**: in the $P \le P_{\mathrm{t}}$ branch of Eqs. (32), (33), and (34), the displayed
expression writes
$\frac{P_{\mathrm{t}} - P}{P_{\mathrm{t}}} \delta(\mathrm{Tr}(\mathbf{R}_{\mathbf{X}}) -
P_{\mathrm{t}}) + \frac{P}{P_{\mathrm{t}}} \delta(\mathrm{Tr}(\mathbf{R}_{\mathbf{X}}))$, attaching
weight $\mathrm{twoPointWeight}_1(0, P_{\mathrm{t}}, P) = (P_{\mathrm{t}} - P)/P_{\mathrm{t}}$ to
$P_{\mathrm{t}}$ and weight $\mathrm{twoPointWeight}_2(0, P_{\mathrm{t}}, P) = P/P_{\mathrm{t}}$
to $0$. -/
noncomputable def erratum2DisplayedLowPowerSnrDist (Pt P : ℝ) : Measure ℝ :=
  twoPointMixtureMeasure 0 Pt P Pt 0

theorem erratum2DisplayedLowPowerSnrDist_def (Pt P : ℝ) :
    erratum2DisplayedLowPowerSnrDist Pt P = twoPointMixtureMeasure 0 Pt P Pt 0 := by
  rfl

/-- For $0 \le P \le P_{\mathrm{t}}$ with $P_{\mathrm{t}} > 0$, the displayed low-power
distribution `erratum2DisplayedLowPowerSnrDist Pt P` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_erratum2DisplayedLowPowerSnrDist {Pt P : ℝ}
    (hPt : 0 < Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt) :
    IsProbabilityMeasure (erratum2DisplayedLowPowerSnrDist Pt P) :=
  isProbabilityMeasure_twoPointMixtureMeasure hPt hP0 hPPt Pt 0

/-- **Note 2a Mean Power Formula**: for $0 \le P \le P_{\mathrm{t}}$ with $P_{\mathrm{t}} > 0$,
the displayed low-power distribution in Eq. (32) (line 346) has expected power $P_{\mathrm{t}} - P$
rather than $P$. -/
theorem expectedResourceCost_erratum2DisplayedLowPowerSnrDist {Pt P : ℝ}
    (hPt : 0 < Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt) :
    expectedResourceCost id (erratum2DisplayedLowPowerSnrDist Pt P) = Pt - P := by
  rw [erratum2DisplayedLowPowerSnrDist_def, expectedResourceCost_def,
    integral_twoPointMixtureMeasure hPt hP0 hPPt Pt 0 id, id, id, mul_zero, add_zero,
    twoPointWeight₁_zero_left, div_mul_cancel₀ _ hPt.ne']

/-- **Note 2a Mean Power Equivalence**: for $0 \le P \le P_{\mathrm{t}}$ with
$P_{\mathrm{t}} > 0$, the displayed low-power distribution in Eq. (32) (line 346) satisfies the
active power constraint $\mathbb{E}[\rho] = P$ if and only if $P = P_{\mathrm{t}} / 2$. -/
theorem expectedResourceCost_erratum2DisplayedLowPowerSnrDist_eq_iff {Pt P : ℝ}
    (hPt : 0 < Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt) :
    expectedResourceCost id (erratum2DisplayedLowPowerSnrDist Pt P) = P ↔ P = Pt / 2 := by
  rw [expectedResourceCost_erratum2DisplayedLowPowerSnrDist hPt hP0 hPPt]
  constructor <;> intro h <;> linarith

/-- **Note 2a Witness 1 (Budget Infeasibility at the Figure 2(b) Operating Point
$P = 1 < P_{\mathrm{t}}$)**: for any $P_{\mathrm{t}} \in (9.406, 9.408)$, the displayed low-power
distribution at $P = 1$ has expected power $P_{\mathrm{t}} - 1 > 8.406 > 1$ and therefore violates
the power budget constraint `IsSensingCostFeasible` on `Set.Ici 0`. -/
theorem erratum2_not_isSensingCostFeasible_displayedLowPowerSnrDist_power1 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    ¬ IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 1
        (erratum2DisplayedLowPowerSnrDist Pt 1) := by
  intro hfeas
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  have hle : (1 : ℝ) ≤ Pt := by linarith [hPt.1]
  have hcost := (isSensingCostFeasible_iff (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 1
    (erratum2DisplayedLowPowerSnrDist Pt 1)).mp hfeas |>.2.2.2.2
  rw [expectedResourceCost_erratum2DisplayedLowPowerSnrDist hPt_pos (by norm_num) hle] at hcost
  linarith [hPt.1]

/-- **Note 2a Witness 1 (Non-Optimality at the Figure 2(b) Operating Point
$P = 1 < P_{\mathrm{t}}$)**: for any $P_{\mathrm{t}} \in (9.406, 9.408)$, the displayed low-power
distribution at $P = 1$ is not a sensing-optimal distribution on `Set.Ici 0` under power budget
$P = 1$. -/
theorem erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power1 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    ¬ IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 1
        (erratum2DisplayedLowPowerSnrDist Pt 1) := by
  intro hopt
  exact erratum2_not_isSensingCostFeasible_displayedLowPowerSnrDist_power1 hPt
    ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1

/-- **Note 2a ($2 \times 2$ MIMO covariance matrix mixture from Eq. (34), lines 371--372)**:
for $P_{\mathrm{t}} \ne 0$, the displayed low-power covariance weights
$\frac{P_{\mathrm{t}} - P}{P_{\mathrm{t}}}$ on
$P_{\mathrm{t}}\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$ and $\frac{P}{P_{\mathrm{t}}}$ on
$\mathbf{0}$ yield expected covariance trace $P_{\mathrm{t}} - P$ rather than $P$. -/
theorem erratum2_displayedLowPowerCovMixture_trace_re {Pt : ℝ} (hPt : Pt ≠ 0) (P : ℝ) :
    twoPointWeight₁ 0 Pt P *
        (Matrix.trace (rankOneOptCov Pt fig2PrincipalEigenvector)).re +
      twoPointWeight₂ 0 Pt P *
        (Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ)).re = Pt - P := by
  rw [trace_rankOneOptCov_re Pt dotProduct_star_fig2PrincipalEigenvector_self,
    Matrix.trace_zero, Complex.zero_re, mul_zero, add_zero,
    twoPointWeight₁_zero_left, div_mul_cancel₀ _ hPt]

/-- **Note 2a Covariance Witness at $P = 1 < P_{\mathrm{t}}$**: for any
$P_{\mathrm{t}} \in (9.406, 9.408)$, the displayed $2 \times 2$ MIMO covariance mixture in
Eq. (34) at $P = 1$ has expected trace $P_{\mathrm{t}} - 1 > 8.406 > 1$, strictly violating the
transmit power budget $P = 1$. -/
theorem erratum2_displayedLowPowerCovMixture_trace_gt_budget_power1 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    (1 : ℝ) <
      twoPointWeight₁ 0 Pt 1 *
          (Matrix.trace (rankOneOptCov Pt fig2PrincipalEigenvector)).re +
        twoPointWeight₂ 0 Pt 1 *
          (Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ)).re := by
  have hPt_ne : Pt ≠ 0 := by linarith [hPt.1]
  rw [erratum2_displayedLowPowerCovMixture_trace_re hPt_ne 1]
  linarith [hPt.1]

/-- **Note 2a Witness 2 (Strict Suboptimality at the Figure 2(c) Operating Point
$P = 7 < P_{\mathrm{t}}$)**: at $P = 7 \in (P_{\mathrm{t}}/2, P_{\mathrm{t}})$, the displayed
low-power distribution `erratum2DisplayedLowPowerSnrDist Pt 7` IS budget-feasible on `Set.Ici 0`
(its mean power is $P_{\mathrm{t}} - 7 \approx 2.407 < 7$), yet it places the smaller weight
$(P_{\mathrm{t}} - 7)/P_{\mathrm{t}} \approx 0.2559$ on $P_{\mathrm{t}}$ instead of the larger
weight $7 / P_{\mathrm{t}} \approx 0.7441$, and is therefore strictly outperformed by the feasible
true two-point mixture `fig2OptimalSnrDist Pt 7`. -/
theorem erratum2_not_isSensingOptimalDist_displayedLowPowerSnrDist_power7 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7
      (erratum2DisplayedLowPowerSnrDist Pt 7) ∧
      ¬ IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7
          (erratum2DisplayedLowPowerSnrDist Pt 7) := by
  have hPt_pos : 0 < Pt := by linarith [hPt.1]
  have hle : (7 : ℝ) ≤ Pt := by linarith [hPt.1]
  have hfeas_disp : IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7
      (erratum2DisplayedLowPowerSnrDist Pt 7) := by
    rw [isSensingCostFeasible_iff]
    refine ⟨isProbabilityMeasure_erratum2DisplayedLowPowerSnrDist hPt_pos (by norm_num) hle,
      ?_, integrable_twoPointMixtureMeasure 0 Pt 7 Pt 0 _,
      integrable_twoPointMixtureMeasure 0 Pt 7 Pt 0 _, ?_⟩
    · exact ae_mem_twoPointMixtureMeasure (S := Set.Ici (0 : ℝ)) hPt_pos.le le_rfl
    · rw [expectedResourceCost_erratum2DisplayedLowPowerSnrDist hPt_pos (by norm_num) hle]
      linarith [hPt.2]
  refine ⟨hfeas_disp, fun hopt ↦ ?_⟩
  have hfeas_true : IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 7
      (fig2OptimalSnrDist Pt 7) := by
    rw [isSensingCostFeasible_iff, fig2OptimalSnrDist_of_le hle]
    refine ⟨isProbabilityMeasure_twoPointMixtureMeasure hPt_pos (by norm_num) hle 0 Pt,
      ?_, integrable_twoPointMixtureMeasure 0 Pt 7 0 Pt _,
      integrable_twoPointMixtureMeasure 0 Pt 7 0 Pt _, ?_⟩
    · exact ae_mem_twoPointMixtureMeasure (S := Set.Ici (0 : ℝ)) le_rfl hPt_pos.le
    · have hcost := expectedResourceCost_fig2OptimalSnrDist hPt_pos (P := 7) (by norm_num)
      rw [fig2OptimalSnrDist_of_le hle] at hcost
      exact hcost.le
  have hcmp := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).2 (fig2OptimalSnrDist Pt 7)
    hfeas_true
  rw [expectedSensingMetric_def, expectedSensingMetric_def, erratum2DisplayedLowPowerSnrDist_def,
    fig2OptimalSnrDist_of_le hle,
    integral_twoPointMixtureMeasure hPt_pos (by norm_num) hle Pt 0
      (fun ξ ↦ -fig2DetectionCurve ξ),
    integral_twoPointMixtureMeasure hPt_pos (by norm_num) hle 0 Pt
      (fun ξ ↦ -fig2DetectionCurve ξ)] at hcmp
  have hw1 := (fig2_power7_weight1_bounds hPt).2
  have hw2 := (fig2_power7_weight2_bounds hPt).1
  have hw_lt : twoPointWeight₁ 0 Pt 7 < twoPointWeight₂ 0 Pt 7 := by linarith
  have hf_lt : fig2DetectionCurve 0 < fig2DetectionCurve Pt :=
    (fig2DetectionCurve_lt_iff (by norm_num) (by linarith)).mpr hPt_pos
  have hdiff : 0 < (twoPointWeight₂ 0 Pt 7 - twoPointWeight₁ 0 Pt 7) *
      (fig2DetectionCurve Pt - fig2DetectionCurve 0) :=
    mul_pos (sub_pos.mpr hw_lt) (sub_pos.mpr hf_lt)
  linarith

/-- **Note 2b (Paper's clamped high-power distribution in Eqs. (32) and (33), lines 347 and
361--362)**: the $P \ge P_{\mathrm{t}}$ branch of Eq. (32) writes
$\delta(\mathrm{Tr}(\mathbf{R}_{\mathbf{X}}) - P_{\mathrm{t}})$, clamping the transmit power at
$P_{\mathrm{t}}$ instead of using the available power budget $P$. -/
noncomputable def erratum2ClampedHighPowerSnrDist (Pt : ℝ) : Measure ℝ :=
  Measure.dirac Pt

theorem erratum2ClampedHighPowerSnrDist_def (Pt : ℝ) :
    erratum2ClampedHighPowerSnrDist Pt = Measure.dirac Pt := by
  rfl

/-- **Note 2b Witness (Strict Suboptimality of Power Clamping at the Figure 2(d)
Operating Point $P = 15 > P_{\mathrm{t}}$)**: for any $P_{\mathrm{t}} \in (9.406, 9.408)$, the
clamped distribution $\delta_{P_{\mathrm{t}}}$ from Eq. (32) (line 347) is budget-feasible on
`Set.Ici 0` under $P = 15$ but achieves detection probability $f(P_{\mathrm{t}}) < f(15)$, and is
therefore strictly outperformed by the true high-power Dirac distribution
$\delta_{15} = \mathrm{fig2OptimalSnrDist}(P_{\mathrm{t}}, 15)$ from Eq. (34) and Figure 2(d). -/
theorem erratum2_not_isSensingOptimalDist_clampedHighPowerSnrDist_power15 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    fig2DetectionCurve Pt < fig2DetectionCurve 15 ∧
      IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15
        (erratum2ClampedHighPowerSnrDist Pt) ∧
      ¬ IsSensingOptimalDist (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15
          (erratum2ClampedHighPowerSnrDist Pt) := by
  have hPt_pos : 0 ≤ Pt := by linarith [hPt.1]
  have hPt_lt : Pt < (15 : ℝ) := by linarith [hPt.2]
  have hPt_gt : -1 < Pt := by linarith [hPt.1]
  have hf_lt : fig2DetectionCurve Pt < fig2DetectionCurve 15 :=
    (fig2DetectionCurve_lt_iff hPt_gt (by norm_num)).mpr hPt_lt
  have hfeas_clamped : IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15
      (erratum2ClampedHighPowerSnrDist Pt) := by
    rw [erratum2ClampedHighPowerSnrDist_def]
    exact isSensingCostFeasible_dirac (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id
      hPt_pos hPt_lt.le
  refine ⟨hf_lt, hfeas_clamped, fun hopt ↦ ?_⟩
  have hfeas_15 : IsSensingCostFeasible (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id 15
      (Measure.dirac (15 : ℝ)) :=
    isSensingCostFeasible_dirac (Set.Ici 0) (fun ξ ↦ -fig2DetectionCurve ξ) id
      (by norm_num) le_rfl
  have hcmp := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).2 (Measure.dirac 15) hfeas_15
  rw [erratum2ClampedHighPowerSnrDist_def, expectedSensingMetric_dirac,
    expectedSensingMetric_dirac] at hcmp
  linarith

/-- **Note 2b ($2 \times 2$ MIMO covariance matrix strict suboptimality in Eq. (33), lines
361--362, at $P = 15 > P_{\mathrm{t}}$)**: on the $2 \times 2$ Figure 2 benchmark channel, clamping
the transmit covariance matrix at $\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(P_{\mathrm{t}}) =
P_{\mathrm{t}}\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$ instead of using
$\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}}(15) =
15\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}$ yields a strictly smaller MIMO radar detection
probability. -/
theorem erratum2_clampedHighPowerCov_detectionProb_lt_power15 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    detectionProb fig2FalseAlarmProb
        (radarSNR fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          (Matrix.trace
            (fig2BenchmarkChannel * rankOneOptCov Pt fig2PrincipalEigenvector *
              fig2BenchmarkChannel.conjTranspose)).re) <
      detectionProb fig2FalseAlarmProb
        (radarSNR fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          (Matrix.trace
            (fig2BenchmarkChannel * rankOneOptCov 15 fig2PrincipalEigenvector *
              fig2BenchmarkChannel.conjTranspose)).re) := by
  rw [← fig2DetectionCurve_eq_detectionProb_rankOneOptCov Pt,
    ← fig2DetectionCurve_eq_detectionProb_rankOneOptCov 15]
  exact (erratum2_not_isSensingOptimalDist_clampedHighPowerSnrDist_power15 hPt).1

/-- **Note 2b ($2 \times 2$ MIMO covariance non-optimality in Eq. (33), lines 361--362, at
$P = 15 > P_{\mathrm{t}}$)**: the clamped Dirac covariance measure
$\delta_{P_{\mathrm{t}}\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}}$ is not sensing-optimal
on `psdCovSet 2` under power budget $P = 15$. -/
theorem erratum2_not_isSensingOptimalDist_clampedHighPowerCov_power15 {Pt : ℝ}
    (hPt : Pt ∈ Set.Ioo (9406 / 1000 : ℝ) (9408 / 1000 : ℝ)) :
    ¬ IsSensingOptimalDist (psdCovSet 2)
        (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
          fig2BenchmarkChannel)
        covPowerResource 15 (Measure.dirac (rankOneOptCov Pt fig2PrincipalEigenvector)) := by
  intro hopt
  let R15 := rankOneOptCov 15 fig2PrincipalEigenvector
  have hfeas_15 : IsSensingCostFeasible (psdCovSet 2)
      (covSensingCost fig2FalseAlarmProb fig2FadingMeanSq (fig2NumSlots : ℝ) fig2NoisePower
        fig2BenchmarkChannel)
      covPowerResource 15 (Measure.dirac R15) := by
    refine isSensingCostFeasible_dirac (psdCovSet 2) _ covPowerResource
      ((mem_psdCovSet_iff).mpr (posSemidef_rankOneOptCov (by norm_num) fig2PrincipalEigenvector)) ?_
    rw [covPowerResource_def,
      trace_rankOneOptCov_re 15 dotProduct_star_fig2PrincipalEigenvector_self]
  have hcmp := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).2 (Measure.dirac R15) hfeas_15
  rw [expectedSensingMetric_dirac, expectedSensingMetric_dirac, covSensingCost_def,
    covSensingCost_def, ← fig2DetectionCurve_eq_detectionProb_rankOneOptCov Pt,
    ← fig2DetectionCurve_eq_detectionProb_rankOneOptCov 15] at hcmp
  linarith [(erratum2_not_isSensingOptimalDist_clampedHighPowerSnrDist_power15 hPt).1]

/-- **Note 3 Figure 2 Channel Witness (`sync_icassp.tex:253`, missing $N_0$)**: on
`fig2BenchmarkChannel` with unit-power rank-one waveform `rankOneOptWaveform 1
fig2PrincipalEigenvector`, `fig2FadingMeanSq = 1/2`, `fig2NumSlots = 2`, and `N0 = 2`, the true
expectation $\mathbb{E}[Z \mid \mathcal{H}_1]$ equals `testStatMeanH1` ($= 6$) and strictly
exceeds the paper's literal expression `paperTestStatMeanH1` ($= 4$). -/
theorem erratum3_fig2BenchmarkChannel_missing_N0_at_noise2 :
    let X : Matrix (Fin 2) (Fin fig2NumSlots) ℂ :=
      rankOneOptWaveform 1 fig2PrincipalEigenvector
    let tr :=
      (Matrix.trace (fig2BenchmarkChannel * Matrix.sampleCovariance X *
        fig2BenchmarkChannel.conjTranspose)).re
    (∫ ω : (Fin 1 ⊕ (Fin 2 × Fin fig2NumSlots)) → ℂ,
      cfarTestStatistic (rayleighReceivedSignal fig2BenchmarkChannel X ω) fig2BenchmarkChannel X
        ∂(rayleighH1Measure 2 fig2NumSlots fig2FadingMeanSq 2)) =
      testStatMeanH1 fig2FadingMeanSq (fig2NumSlots : ℝ) 2 tr ∧
    paperTestStatMeanH1 fig2FadingMeanSq (fig2NumSlots : ℝ) tr <
      ∫ ω : (Fin 1 ⊕ (Fin 2 × Fin fig2NumSlots)) → ℂ,
        cfarTestStatistic (rayleighReceivedSignal fig2BenchmarkChannel X ω) fig2BenchmarkChannel X
          ∂(rayleighH1Measure 2 fig2NumSlots fig2FadingMeanSq 2) := by
  dsimp only
  have hcov : Matrix.sampleCovariance
      (rankOneOptWaveform 1 fig2PrincipalEigenvector :
        Matrix (Fin 2) (Fin fig2NumSlots) ℂ) =
      rankOneOptCov 1 fig2PrincipalEigenvector :=
    sampleCovariance_rankOneOptWaveform fig2NumSlots_pos zero_le_one fig2PrincipalEigenvector
  have htr : 0 <
      (Matrix.trace (fig2BenchmarkChannel *
        Matrix.sampleCovariance
          (rankOneOptWaveform 1 fig2PrincipalEigenvector :
            Matrix (Fin 2) (Fin fig2NumSlots) ℂ) *
        fig2BenchmarkChannel.conjTranspose)).re := by
    rw [hcov, fig2BenchmarkChannel_trace_rankOneOptCov_re]
    exact zero_lt_one
  exact ⟨integral_cfarTestStatistic_H1 fig2NumSlots_pos fig2FadingMeanSq_pos.le (by norm_num)
      fig2BenchmarkChannel _ htr,
    integral_cfarTestStatistic_H1_gt_paperTestStatMeanH1 fig2NumSlots_pos fig2FadingMeanSq_pos.le
      one_lt_two fig2BenchmarkChannel _ htr⟩

end Papers.arxiv_2308_14336
