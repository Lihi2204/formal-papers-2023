module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Multiple Antennas", arXiv:2303.04321 (v1),
   https://arxiv.org/abs/2303.04321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04321.OptimalDesign
public import Papers.arxiv_2303_04321.CombiningSchemes

/-!
# High-SNR Mutual Information Performance Gain (`arXiv:2303.04321v1`, Section V & Notes)

Mutual information gain `G_{\mathrm{MI}}` of the multi-antenna ED-CD splitting receiver over the
conventional coherent-detection (CD) receiver, AWGN channel mutual information equivalence via
`InformationTheory.complexAWGNCapacityBits` and `InformationTheory.channelMutualInfo`, high-SNR
CD vs 1-DOF ED comparison (`journal_wanchun.tex:409`), unconditional high-SNR asymptotic limit
(`Corollary 3`, eqs. `(25)–(29)`), strict positivity and antenna-count
independence (`Remark 3`), Section VI operating-point verification, and formal counterexamples for
the compiled TeX discrepancies in Appendices A and B.

## Main declarations

- `Papers.arxiv_2303_04321.cdReceiverMI`, `Papers.arxiv_2303_04321.finiteSNRMIGain`,
  `Papers.arxiv_2303_04321.generalMIGain`,
  `Papers.arxiv_2303_04321.asymptoticMIGainFormula`,
  `Papers.arxiv_2303_04321.asymptoticMIGain`:
  CD receiver MI (`\eqref{equ:MICD}`), finite-SNR gain over CD (`\eqref{equ:MIgain2as}`),
  general MI gain over `\max(\mathrm{CD}, \mathrm{ED})` (`\eqref{equ:MIgain2g}`), asymptotic gain
  formula (`\eqref{equ:MIgain2a}`), and Corollary 3 piecewise gain (`\eqref{equ:MIgain2}`).
- `Papers.arxiv_2303_04321.cdReceiverMI_eq_complexAWGNCapacityBits`,
  `Papers.arxiv_2303_04321.cdReceiverMI_eq_channelMutualInfo`,
  `Papers.arxiv_2303_04321.cdReceiverMI_eq_canonical_channelMutualInfo`:
  Bridges equating `cdReceiverMI` to `InformationTheory.complexAWGNCapacityBits` and
  `InformationTheory.channelMutualInfo`.
- `Papers.arxiv_2303_04321.cdReceiverMI_sub_half_log_tendsto_atTop`,
  `Papers.arxiv_2303_04321.cdReceiverMI_eventually_gt_half_log`,
  `Papers.arxiv_2303_04321.generalMIGain_eventually_eq_finiteSNRMIGain`,
  `Papers.arxiv_2303_04321.tendsto_generalMIGain_atTop`:
  High-SNR dominance of 2-DOF CD over 1-DOF ED (`journal_wanchun.tex:409`) and convergence of the
  general eq. `(25)` MI gain to `asymptoticMIGain`.
- `Papers.arxiv_2303_04321.tendsto_finiteSNRMIGain_atTop`,
  `Papers.arxiv_2303_04321.tendsto_finiteSNRMIGain_atTop_of_le`,
  `Papers.arxiv_2303_04321.corollary3_asymptotic_mi_gain`,
  `Papers.arxiv_2303_04321.asymptoticMIGain_pos`:
  High-SNR convergence (`P \to \infty`) across both regimes, Corollary 3, and Remark 3 strict
  positivity (`G_{\mathrm{MI}} > 0` when
  `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`).
- `Papers.arxiv_2303_04321.nonvacuity_section6_witness`:
  Non-vacuity verification on the Section VI operating point (`\sigma_{\mathrm{cov}}^2 = 1`,
  `\sigma_{\mathrm{A}}^2 = \sigma_{\mathrm{rec}}^2 = 0.01`, `K = 2`, `|\tilde{h}_1| = 1`,
  `|\tilde{h}_2| = 3`, `P = 100`, `\Upsilon \approx 0.56`).
- `Papers.arxiv_2303_04321.erratum_A16_unvec_not_tangent`,
  `Papers.arxiv_2303_04321.erratum_B2_d_kappa_d_rho`,
  `Papers.arxiv_2303_04321.erratum_B20_second_deriv_S_typo`,
  `Papers.arxiv_2303_04321.erratum_B25_second_deriv_g_typo`,
  `Papers.arxiv_2303_04321.erratum_B26_hessian_offdiag_and_null_dir`:
  Formal counterexamples witnessing the compiled TeX discrepancies documented under
  `## Formalization Notes` in `Papers/arxiv_2303_04321/README.md`.

## Source correspondence

- **Section V (`journal_wanchun.tex:394–447`)**: Equations `\label{equ:MIgain2g}` (25),
  `\label{equ:MICD}` (26), `\label{equ:MIgain2as}` (27), `\label{equ:MIgain2a}` (28),
  Corollary 3 (`\label{corollary: coro3}`, eq. `(29)`), and Remark 3.
- **Section VI (`journal_wanchun.tex:448–512`)**: Physical parameter regime
  `\sigma_{\mathrm{cov}}^2 = 1`, `\sigma_{\mathrm{A}}^2 = \sigma_{\mathrm{rec}}^2 = 0.01`.
- **Appendices A–B (`journal_wanchun.tex:612–615, 673, 807, 841, 848–859`)**: Equations
  `\label{equ:unvec}` (A.16), `\label{equ:MIendsim32}` (B.2), `\label{equ:MIendsim24-1}` (B.20),
  `\label{equ:MIendsi31-1}` (B.25), and `\label{equ:Hess}` (B.26).
-/

public section

open Filter InformationTheory MeasureTheory Real
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2303_04321

/-- Achievable mutual information of the conventional multi-antenna coherent-detection (CD)
receiver (`\rho = 1`, `\eqref{equ:MICD}`, eq. (26)):
`\mathcal{I}(\tilde{X}; \tilde{R}_1, R_2)|_{\rho=1} =
\log_2(1 + \frac{\sum_{k=1}^K P|\tilde{h}_k|^2}{\sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2})`.
-/
noncomputable def cdReceiverMI {K : ℕ} (P σ_A σ_cov : ℝ) (hAbs : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + (∑ k : Fin K, P * hAbs k ^ 2) / (σ_cov ^ 2 + σ_A ^ 2))

theorem cdReceiverMI_def {K : ℕ} (P σ_A σ_cov : ℝ) (hAbs : Fin K → ℝ) :
    cdReceiverMI P σ_A σ_cov hAbs =
      Real.logb 2 (1 + (∑ k : Fin K, P * hAbs k ^ 2) / (σ_cov ^ 2 + σ_A ^ 2)) := by
  unfold cdReceiverMI; rfl

/-- Mutual information gain `G_{\mathrm{MI}}` of the optimal ED-CD splitting receiver over the
conventional CD receiver (`\eqref{equ:MIgain2as}`, eq. (27)):
`\mathcal{I}_{\max} - \mathcal{I}(\tilde{X}; \tilde{R}_1, R_2)|_{\rho=1}`. -/
noncomputable def finiteSNRMIGain {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) : ℝ :=
  maxApproxMI P σ_A σ_cov σ_rec hAbs - cdReceiverMI P σ_A σ_cov hAbs

theorem finiteSNRMIGain_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) :
    finiteSNRMIGain P σ_A σ_cov σ_rec hAbs =
      maxApproxMI P σ_A σ_cov σ_rec hAbs - cdReceiverMI P σ_A σ_cov hAbs := by
  unfold finiteSNRMIGain; rfl

/-- General mutual information gain of the optimal splitting receiver over the better of the
conventional CD (`\rho = 1`) and ED (`\rho = 0`) receivers (`\eqref{equ:MIgain2g}`, eq. (25)):
`\mathcal{I}_{\max} - \max\{\mathcal{I}|_{\rho=1}, \mathrm{edMI}\}`. -/
noncomputable def generalMIGain {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ)
    (edMI : ℝ) : ℝ :=
  maxApproxMI P σ_A σ_cov σ_rec hAbs - max (cdReceiverMI P σ_A σ_cov hAbs) edMI

theorem generalMIGain_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs : Fin K → ℝ) (edMI : ℝ) :
    generalMIGain P σ_A σ_cov σ_rec hAbs edMI =
      maxApproxMI P σ_A σ_cov σ_rec hAbs - max (cdReceiverMI P σ_A σ_cov hAbs) edMI := by
  unfold generalMIGain; rfl

/-- Closed-form high-SNR asymptotic mutual information gain expression (`\eqref{equ:MIgain2a}`,
eq. (28)):
`\frac{1}{2}\log_2\left(\frac{\rho^*((1-\rho^*)\sigma_{\mathrm{cov}}^2
+ 2\rho^*\sigma_{\mathrm{rec}}^2)(\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2}
{(\rho^*\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)(2\rho^*\sigma_{\mathrm{rec}}^2
\sigma_{\mathrm{A}}^2 + (1-\rho^*)\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{A}}^2
+ 2\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2)}\right)`. -/
noncomputable def asymptoticMIGainFormula (σ_A σ_cov σ_rec ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.logb 2
      ((ρ * ((1 - ρ) * σ_cov ^ 2 + 2 * ρ * σ_rec ^ 2) * (σ_A ^ 2 + σ_cov ^ 2) ^ 2) /
        ((ρ * σ_A ^ 2 + σ_cov ^ 2) *
          (2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
            2 * σ_cov ^ 2 * σ_rec ^ 2)))

theorem asymptoticMIGainFormula_def (σ_A σ_cov σ_rec ρ : ℝ) :
    asymptoticMIGainFormula σ_A σ_cov σ_rec ρ =
      (1 / 2 : ℝ) *
        Real.logb 2
          ((ρ * ((1 - ρ) * σ_cov ^ 2 + 2 * ρ * σ_rec ^ 2) * (σ_A ^ 2 + σ_cov ^ 2) ^ 2) /
            ((ρ * σ_A ^ 2 + σ_cov ^ 2) *
              (2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
                2 * σ_cov ^ 2 * σ_rec ^ 2))) := by
  unfold asymptoticMIGainFormula; rfl

/-- Piecewise high-SNR asymptotic mutual information gain (`Corollary 3`, `\eqref{equ:MIgain2}`,
eq. (29)). -/
noncomputable def asymptoticMIGain (σ_A σ_cov σ_rec : ℝ) : ℝ :=
  if σ_cov ^ 2 > 4 * σ_rec ^ 2 then
    asymptoticMIGainFormula σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec)
  else 0

theorem asymptoticMIGain_def (σ_A σ_cov σ_rec : ℝ) :
    asymptoticMIGain σ_A σ_cov σ_rec =
      if σ_cov ^ 2 > 4 * σ_rec ^ 2 then
        asymptoticMIGainFormula σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec)
      else 0 := by
  unfold asymptoticMIGain; rfl

/-- **AWGN capacity bridge for `cdReceiverMI` (`\eqref{equ:MICD}`, eq. (26))**:
for any complex scalar equivalent gain `g` with `‖g‖^2 = \sum_{k=1}^K |\tilde{h}_k|^2`,
`cdReceiverMI` equals `InformationTheory.complexAWGNCapacityBits g P (\sigma_{\mathrm{cov}}^2
+ \sigma_{\mathrm{A}}^2)`. -/
theorem cdReceiverMI_eq_complexAWGNCapacityBits {K : ℕ} {P σ_A σ_cov : ℝ}
    {hAbs : Fin K → ℝ} {g : ℂ} (hg : ‖g‖ ^ 2 = ∑ k : Fin K, hAbs k ^ 2) :
    cdReceiverMI P σ_A σ_cov hAbs =
      complexAWGNCapacityBits g P (σ_cov ^ 2 + σ_A ^ 2) := by
  rw [cdReceiverMI_def, complexAWGNCapacityBits_def, ← Finset.mul_sum, ← hg]

/-- **Channel mutual information bridge for `cdReceiverMI` (`\eqref{equ:MICD}`, eq. (26))**:
under `0 \le P`, `0 < \sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2`, and
`‖g‖^2 = \sum_{k=1}^K |\tilde{h}_k|^2`, `cdReceiverMI` equals the base-2 `channelMutualInfo`
of a standard complex Gaussian input `\mathcal{CN}(0, P)` through `complexAWGNKernel g
(\sigma_{\mathrm{cov}}^2 + \sigma_{\mathrm{A}}^2)`. -/
theorem cdReceiverMI_eq_channelMutualInfo {K : ℕ} {P σ_A σ_cov : ℝ}
    {hAbs : Fin K → ℝ} {g : ℂ} (hP : 0 ≤ P) (hσ : 0 < σ_cov ^ 2 + σ_A ^ 2)
    (hg : ‖g‖ ^ 2 = ∑ k : Fin K, hAbs k ^ 2) :
    cdReceiverMI P σ_A σ_cov hAbs =
      (channelMutualInfo (complexGaussian1D 0 P)
        (complexAWGNKernel g (σ_cov ^ 2 + σ_A ^ 2))).toReal / Real.log 2 := by
  rw [cdReceiverMI_eq_complexAWGNCapacityBits hg,
    toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two g hP hσ]

/-- **Canonical AWGN representation of `cdReceiverMI` (`\eqref{equ:MICD}`, eq. (26))**:
with `g = \sqrt{\sum_{k=1}^K |\tilde{h}_k|^2}`, `cdReceiverMI` equals the base-2
`channelMutualInfo` of `(complexGaussian1D 0 P, complexAWGNKernel g (\sigma_{\mathrm{cov}}^2 +
\sigma_{\mathrm{A}}^2))`. -/
theorem cdReceiverMI_eq_canonical_channelMutualInfo {K : ℕ} {P σ_A σ_cov : ℝ}
    {hAbs : Fin K → ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_cov ^ 2 + σ_A ^ 2) :
    cdReceiverMI P σ_A σ_cov hAbs =
      (channelMutualInfo (complexGaussian1D 0 P)
        (complexAWGNKernel ((Real.sqrt (∑ k : Fin K, hAbs k ^ 2) : ℝ) : ℂ)
          (σ_cov ^ 2 + σ_A ^ 2))).toReal / Real.log 2 := by
  refine cdReceiverMI_eq_channelMutualInfo hP hσ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (hAbs k))]

/-- **High-SNR CD dominance over 1-DOF ED (`Section V`, `journal_wanchun.tex:409`)**:
since `cdReceiverMI` scales as `\log_2 P` (2 real degrees of freedom) while any 1-DOF real ED
mutual information scales as `\frac{1}{2}\log_2(1 + P d) + c`, their gap diverges to `+\infty`
as `P \to \infty`. -/
theorem cdReceiverMI_sub_half_log_tendsto_atTop {K : ℕ} {σ_A σ_cov d : ℝ} {hAbs : Fin K → ℝ}
    (hσ : 0 < σ_cov ^ 2 + σ_A ^ 2) (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hd : 0 < d)
    (c : ℝ) :
    Tendsto
      (fun P : ℝ ↦ cdReceiverMI P σ_A σ_cov hAbs - ((1 / 2 : ℝ) * Real.logb 2 (1 + P * d) + c))
      atTop atTop := by
  set H : ℝ := ∑ k : Fin K, hAbs k ^ 2
  set N : ℝ := σ_cov ^ 2 + σ_A ^ 2
  set q : ℝ → ℝ := fun P ↦ (1 + P * H / N) ^ 2 / (1 + P * d)
  have hq : Tendsto q atTop atTop := by
    have hlin : Tendsto (fun P : ℝ ↦ P * ((H / N) ^ 2 / (1 + d))) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP1
    have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP1
    have hden_pos : 0 < 1 + P * d := by positivity
    have hden_le : 1 + P * d ≤ P * (1 + d) := by nlinarith
    have hnum_ge : P ^ 2 * (H / N) ^ 2 ≤ (1 + P * H / N) ^ 2 := by
      have h1 : 0 ≤ P * (H / N) := by positivity
      have h2 : P * (H / N) ≤ 1 + P * H / N := by linarith [show P * (H / N) = P * H / N by ring]
      calc
        P ^ 2 * (H / N) ^ 2 = (P * (H / N)) ^ 2 := by ring
        _ ≤ (1 + P * H / N) ^ 2 := pow_le_pow_left₀ h1 h2 2
    calc
      P * ((H / N) ^ 2 / (1 + d)) = (P ^ 2 * (H / N) ^ 2) / (P * (1 + d)) := by
        field_simp [hP0.ne', (show 0 < 1 + d by positivity).ne']
      _ ≤ (1 + P * H / N) ^ 2 / (P * (1 + d)) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (1 + P * H / N) ^ 2 / (1 + P * d) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hlog_q : Tendsto (fun P : ℝ ↦ Real.logb 2 (q P)) atTop atTop := by
    have h := (Real.tendsto_log_atTop.comp hq).atTop_mul_const
      (inv_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    simpa only [Function.comp_def, Real.logb, div_eq_mul_inv] using h
  have hhalf : Tendsto (fun P : ℝ ↦ (1 / 2 : ℝ) * Real.logb 2 (q P)) atTop atTop := by
    simpa only [mul_comm] using hlog_q.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have h_ev :
      (fun P : ℝ ↦ (1 / 2 : ℝ) * Real.logb 2 (q P) - c) =ᶠ[atTop]
        fun P : ℝ ↦
          cdReceiverMI P σ_A σ_cov hAbs - ((1 / 2 : ℝ) * Real.logb 2 (1 + P * d) + c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [cdReceiverMI_def, ← Finset.mul_sum]
    have hp1 : 0 < 1 + P * H / N := by positivity
    have hp2 : 0 < 1 + P * d := by positivity
    dsimp only [q]
    rw [Real.logb_div (sq_pos_of_pos hp1).ne' hp2.ne', Real.logb_pow]
    norm_num
    change (1 / 2 : ℝ) * (2 * Real.logb 2 (1 + P * H / N) - Real.logb 2 (1 + P * d)) - c =
      Real.logb 2 (1 + P * H / N) - (1 / 2 * Real.logb 2 (1 + P * d) + c)
    ring
  rw [tendsto_atTop] at hhalf ⊢
  intro b
  filter_upwards [hhalf (b + c), h_ev] with P hP heq
  linarith [heq]

/-- **High-SNR CD superiority over any 1-DOF ED benchmark (`journal_wanchun.tex:409`)**:
for sufficiently large `P`, `cdReceiverMI` strictly exceeds `(1/2) * log_2(1 + P d) + c`. -/
theorem cdReceiverMI_eventually_gt_half_log {K : ℕ} {σ_A σ_cov d : ℝ} {hAbs : Fin K → ℝ}
    (hσ : 0 < σ_cov ^ 2 + σ_A ^ 2) (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hd : 0 < d)
    (c : ℝ) :
    ∀ᶠ P in atTop,
      (1 / 2 : ℝ) * Real.logb 2 (1 + P * d) + c < cdReceiverMI P σ_A σ_cov hAbs := by
  have htop := (cdReceiverMI_sub_half_log_tendsto_atTop (hAbs := hAbs) hσ hH hd c)
  rw [tendsto_atTop] at htop
  filter_upwards [htop 1] with P hP
  linarith

/-- Algebraic identity equating
`\log_2(\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2) - \frac{1}{2}\log_2(s(\rho))`
to the asymptotic MI gain expression `\eqref{equ:MIgain2a}` (`(27) \to (28)`). -/
theorem asymptoticMIGainFormula_eq_log_sub {σ_A σ_cov σ_rec ρ : ℝ} (hA : 0 < σ_A)
    (hcov : 0 < σ_cov) (hrec : 0 < σ_rec) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.logb 2 (σ_A ^ 2 + σ_cov ^ 2) -
        (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ) =
      asymptoticMIGainFormula σ_A σ_cov σ_rec ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hS_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ := noiseFactorS_pos hA hcov hrec hρ0 hρ1
  have hsum_pos : 0 < σ_A ^ 2 + σ_cov ^ 2 := by positivity
  have hratio :
      (σ_A ^ 2 + σ_cov ^ 2) ^ 2 / noiseFactorS σ_A σ_cov σ_rec ρ =
        (ρ * ((1 - ρ) * σ_cov ^ 2 + 2 * ρ * σ_rec ^ 2) * (σ_A ^ 2 + σ_cov ^ 2) ^ 2) /
          ((ρ * σ_A ^ 2 + σ_cov ^ 2) *
            (2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
              2 * σ_cov ^ 2 * σ_rec ^ 2)) := by
    rw [noiseFactorS_eq_rational hcov hrec hρ0 hρ1]
    have hden : (-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2 ≠ 0 := by
      have h1 : (-1 + ρ) * σ_cov ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hcov)
      have h2 : 0 < 2 * ρ * σ_rec ^ 2 := by positivity
      linarith
    have hnum_ne :
        (-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 - 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 -
          2 * σ_cov ^ 2 * σ_rec ^ 2 ≠ 0 := by
      have h1 : (-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 < 0 := by
        have hA2 : 0 < σ_A ^ 2 := sq_pos_of_pos hA
        have hcov2 : 0 < σ_cov ^ 2 := sq_pos_of_pos hcov
        have hneg : -1 + ρ < 0 := by linarith
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hA2) hcov2
      have h2 : 0 < 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 := by positivity
      have h3 : 0 < 2 * σ_cov ^ 2 * σ_rec ^ 2 := by positivity
      linarith
    have hmul :
        (σ_A ^ 2 + σ_cov ^ 2) ^ 2 /
            (((ρ * σ_A ^ 2 + σ_cov ^ 2) *
                ((-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 - 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 -
                  2 * σ_cov ^ 2 * σ_rec ^ 2)) /
              (ρ * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2))) =
          (ρ * ((1 - ρ) * σ_cov ^ 2 + 2 * ρ * σ_rec ^ 2) * (σ_A ^ 2 + σ_cov ^ 2) ^ 2) /
            ((ρ * σ_A ^ 2 + σ_cov ^ 2) *
              (2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
                2 * σ_cov ^ 2 * σ_rec ^ 2)) := by
      have hsub1 :
          -((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) =
            (1 - ρ) * σ_cov ^ 2 + 2 * ρ * σ_rec ^ 2 := by ring
      have hsub2 :
          -((-1 + ρ) * σ_A ^ 2 * σ_cov ^ 2 - 2 * ρ * σ_A ^ 2 * σ_rec ^ 2 -
              2 * σ_cov ^ 2 * σ_rec ^ 2) =
            2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
              2 * σ_cov ^ 2 * σ_rec ^ 2 := by ring
      have hsum_A : ρ * σ_A ^ 2 + σ_cov ^ 2 ≠ 0 := by positivity
      have hden_full :
          (ρ * σ_A ^ 2 + σ_cov ^ 2) *
            (2 * ρ * σ_rec ^ 2 * σ_A ^ 2 + (1 - ρ) * σ_cov ^ 2 * σ_A ^ 2 +
              2 * σ_cov ^ 2 * σ_rec ^ 2) ≠ 0 := by positivity
      rw [div_div_eq_mul_div]
      rw [div_eq_div_iff (mul_ne_zero hsum_A hnum_ne) hden_full]
      rw [← hsub1, ← hsub2]
      ring
    exact hmul
  rw [asymptoticMIGainFormula_def, ← hratio,
    Real.logb_div (sq_pos_of_pos hsum_pos).ne' hS_pos.ne', Real.logb_pow]
  norm_num
  ring

/-- **High-SNR convergence of the mutual information gain in the splitting regime (`(27)–(28)`)**:
as `P \to \infty`, `G_{\mathrm{MI}}(P)` converges to `asymptoticMIGainFormula` at
`\rho^* = \Upsilon` when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2` and
`\sum_{k=1}^K |\tilde{h}_k|^2 > 0`. -/
theorem tendsto_finiteSNRMIGain_atTop {K : ℕ} {σ_A σ_cov σ_rec : ℝ} {hAbs : Fin K → ℝ}
    (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) :
    Tendsto (fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs) atTop
      (nhds (asymptoticMIGainFormula σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec))) := by
  obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have hρ_eq : optSplittingRatio σ_A σ_cov σ_rec = upsilonRoot σ_A σ_cov σ_rec :=
    optSplittingRatio_eq_upsilon hcond
  set H : ℝ := ∑ k : Fin K, hAbs k ^ 2
  set N : ℝ := σ_cov ^ 2 + σ_A ^ 2
  have hN_pos : 0 < N := by positivity
  have h_ev :
      (fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs) =ᶠ[atTop]
        (fun P : ℝ ↦
          -Real.logb 2 (1 / (P * H) + 1 / N) -
            (1 / 2 : ℝ) *
              Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [finiteSNRMIGain_def, cdReceiverMI_def, maxApproxMI_def, hρ_eq]
    have hPH : ∑ k : Fin K, P * hAbs k ^ 2 = P * H := by
      dsimp only [H]
      rw [← Finset.mul_sum]
    rw [hPH]
    have hpos2 : 0 < 1 / (P * H) + 1 / N := by positivity
    have hmul : (P * H) * (1 / (P * H) + 1 / N) = 1 + P * H / N := by
      field_simp [hP.ne', hH.ne', hN_pos.ne']
    rw [← hmul, Real.logb_mul (mul_pos hP hH).ne' hpos2.ne']
    ring
  rw [tendsto_congr' h_ev, ← asymptoticMIGainFormula_eq_log_sub hA hcov hrec hu0 hu1]
  have h_inv_tendsto : Tendsto (fun P : ℝ ↦ 1 / (P * H) + 1 / N) atTop (nhds (0 + 1 / N)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hH)
  rw [zero_add] at h_inv_tendsto
  have h_log_tendsto :
      Tendsto (fun P : ℝ ↦ -Real.logb 2 (1 / (P * H) + 1 / N)) atTop
        (nhds (-Real.logb 2 (1 / N))) := by
    refine Tendsto.neg ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (1 / N) := by
      simp only [Real.logb]
      exact (Real.continuousAt_log (one_div_ne_zero hN_pos.ne')).div_const _
    exact hcont.tendsto.comp h_inv_tendsto
  have h_const_eq : -Real.logb 2 (1 / N) = Real.logb 2 (σ_A ^ 2 + σ_cov ^ 2) := by
    rw [one_div, Real.logb_inv]
    dsimp only [N]
    rw [add_comm]
    ring
  rw [← h_const_eq]
  exact h_log_tendsto.sub_const _

/-- **High-SNR convergence of the mutual information gain in the non-splitting regime
(`\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`, `\eqref{equ:MIgain2}`, eq. (29))**:
when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`, `optSplittingRatio = 1` and
`finiteSNRMIGain P \to 0` as `P \to \infty`. -/
theorem tendsto_finiteSNRMIGain_atTop_of_le {K : ℕ} {σ_A σ_cov σ_rec : ℝ} {hAbs : Fin K → ℝ}
    (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) :
    Tendsto (fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs) atTop (nhds 0) := by
  have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
    rw [optSplittingRatio_def]
    exact ite_eq_right (not_lt.mpr hcond)
  set H : ℝ := ∑ k : Fin K, hAbs k ^ 2
  set N : ℝ := σ_cov ^ 2 + σ_A ^ 2
  have hN_pos : 0 < N := by positivity
  have h_ev :
      (fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs) =ᶠ[atTop]
        (fun P : ℝ ↦ -Real.logb 2 (1 / (P * H) + 1 / N) - Real.logb 2 N) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [finiteSNRMIGain_def, cdReceiverMI_def, maxApproxMI_def, hρ_opt, noiseFactorS_one]
    have hPH : ∑ k : Fin K, P * hAbs k ^ 2 = P * H := by
      dsimp only [H]
      rw [← Finset.mul_sum]
    have hpos2 : 0 < 1 / (P * H) + 1 / N := by positivity
    have hmul : (P * H) * (1 / (P * H) + 1 / N) = 1 + P * H / N := by
      field_simp [hP.ne', hH.ne', hN_pos.ne']
    rw [hPH, ← hmul, Real.logb_mul (mul_pos hP hH).ne' hpos2.ne', Real.logb_pow]
    dsimp only [N]
    norm_num
    ring
  rw [tendsto_congr' h_ev]
  have h_inv_tendsto : Tendsto (fun P : ℝ ↦ 1 / (P * H) + 1 / N) atTop (nhds (0 + 1 / N)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hH)
  rw [zero_add] at h_inv_tendsto
  have h_log_tendsto :
      Tendsto (fun P : ℝ ↦ -Real.logb 2 (1 / (P * H) + 1 / N)) atTop
        (nhds (-Real.logb 2 (1 / N))) := by
    refine Tendsto.neg ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (1 / N) := by
      simp only [Real.logb]
      exact (Real.continuousAt_log (one_div_ne_zero hN_pos.ne')).div_const _
    exact hcont.tendsto.comp h_inv_tendsto
  have hlim : -Real.logb 2 (1 / N) - Real.logb 2 N = 0 := by
    rw [one_div, Real.logb_inv]
    ring
  rw [← hlim]
  exact h_log_tendsto.sub_const _

/-- **Corollary 3 (`\label{corollary: coro3}`, `\eqref{equ:MIgain2}`, eq. (29))**:
in the high-SNR regime (`P \to \infty`), `finiteSNRMIGain` unconditionally converges to
`asymptoticMIGain σ_A σ_cov σ_rec` across both parameter regimes, and
`asymptoticMIGain σ_A σ_cov σ_rec = 0` whenever
`\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`. -/
theorem corollary3_asymptotic_mi_gain {K : ℕ} {σ_A σ_cov σ_rec : ℝ} {hAbs : Fin K → ℝ}
    (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) :
    Tendsto (fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs) atTop
        (nhds (asymptoticMIGain σ_A σ_cov σ_rec)) ∧
      (σ_cov ^ 2 ≤ 4 * σ_rec ^ 2 → asymptoticMIGain σ_A σ_cov σ_rec = 0) := by
  refine ⟨?_, ?_⟩
  · by_cases hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2
    · rw [asymptoticMIGain_def, ite_eq_left hcond]
      exact tendsto_finiteSNRMIGain_atTop hA hcov hrec hcond hH
    · have hle : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2 := not_lt.mp hcond
      rw [asymptoticMIGain_def, ite_eq_right hcond]
      exact tendsto_finiteSNRMIGain_atTop_of_le hA hcov hle hH
  · intro hle
    rw [asymptoticMIGain_def]
    exact ite_eq_right (not_lt.mpr hle)

/-- **High-SNR equivalence between general eq. `(25)` gain and CD-benchmark eq. `(27)` gain**
(`Section V`, `journal_wanchun.tex:398–416`): for any 1-DOF ED mutual information function
`edMI : ℝ → ℝ` eventually bounded by `(1 / 2) * log_2(1 + P d) + c` (`d > 0`),
`generalMIGain` eventually agrees with `finiteSNRMIGain`. -/
theorem generalMIGain_eventually_eq_finiteSNRMIGain {K : ℕ} {σ_A σ_cov σ_rec d : ℝ}
    {hAbs : Fin K → ℝ} {edMI : ℝ → ℝ} (hσ : 0 < σ_cov ^ 2 + σ_A ^ 2)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hd : 0 < d) (c : ℝ)
    (hed : ∀ᶠ P in atTop, edMI P ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + P * d) + c) :
    (fun P : ℝ ↦ generalMIGain P σ_A σ_cov σ_rec hAbs (edMI P)) =ᶠ[atTop]
      fun P : ℝ ↦ finiteSNRMIGain P σ_A σ_cov σ_rec hAbs := by
  have hcd := cdReceiverMI_eventually_gt_half_log (σ_A := σ_A) (σ_cov := σ_cov) (hAbs := hAbs)
    hσ hH hd c
  filter_upwards [hed, hcd] with P hedP hcdP
  rw [generalMIGain_def, finiteSNRMIGain_def, max_eq_left (le_trans hedP hcdP.le)]

/-- **High-SNR convergence of the general eq. `(25)` mutual information gain**
(`Section V`, `\eqref{equ:MIgain2g}`–`\eqref{equ:MIgain2}`): for any 1-DOF ED benchmark
eventually bounded by `(1 / 2) * log_2(1 + P d) + c`, `generalMIGain` converges as `P \to \infty`
to `asymptoticMIGain`. -/
theorem tendsto_generalMIGain_atTop {K : ℕ} {σ_A σ_cov σ_rec d : ℝ} {hAbs : Fin K → ℝ}
    {edMI : ℝ → ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hd : 0 < d) (c : ℝ)
    (hed : ∀ᶠ P in atTop, edMI P ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + P * d) + c) :
    Tendsto (fun P : ℝ ↦ generalMIGain P σ_A σ_cov σ_rec hAbs (edMI P)) atTop
      (nhds (asymptoticMIGain σ_A σ_cov σ_rec)) := by
  have h_ev := generalMIGain_eventually_eq_finiteSNRMIGain (σ_A := σ_A) (σ_cov := σ_cov)
    (σ_rec := σ_rec) (hAbs := hAbs) (by positivity) hH hd c hed
  rw [tendsto_congr' h_ev]
  exact (corollary3_asymptotic_mi_gain hA hcov hrec hH).1

/-- **Remark 3 (`Section V`, `journal_wanchun.tex:445`)**:
whenever `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2` and
`\sigma_{\mathrm{A}}, \sigma_{\mathrm{cov}}, \sigma_{\mathrm{rec}} > 0`,
the high-SNR asymptotic mutual information gain is strictly positive (`G_{\mathrm{MI}} > 0`) and
independent of the number of antennas `K`. -/
theorem asymptoticMIGain_pos {σ_A σ_cov σ_rec : ℝ} (hA : 0 < σ_A) (hcov : 0 < σ_cov)
    (hrec : 0 < σ_rec) (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) :
    0 < asymptoticMIGain σ_A σ_cov σ_rec := by
  obtain ⟨⟨hu0, hu1⟩, hphi1⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have hgain_eq :
      asymptoticMIGain σ_A σ_cov σ_rec =
        asymptoticMIGainFormula σ_A σ_cov σ_rec (upsilonRoot σ_A σ_cov σ_rec) := by
    rw [asymptoticMIGain_def]
    exact ite_eq_left hcond
  rw [hgain_eq, ← asymptoticMIGainFormula_eq_log_sub hA hcov hrec hu0 hu1]
  set υ := upsilonRoot σ_A σ_cov σ_rec
  have hS_pos : 0 < noiseFactorS σ_A σ_cov σ_rec υ := noiseFactorS_pos hA hcov hrec hu0 hu1
  have h_tendsto_one :
      Tendsto (noiseFactorS σ_A σ_cov σ_rec) (𝓝[<] 1) (nhds ((σ_A ^ 2 + σ_cov ^ 2) ^ 2)) := by
    simpa only [add_comm] using tendsto_noiseFactorS_nhdsLT_one (σ_A := σ_A) hcov hrec
  let ρ₁ : ℝ := (υ + 1) / 2
  have hρ₁_mem : ρ₁ ∈ Set.Ioo 0 1 :=
    ⟨by dsimp only [ρ₁]; linarith, by dsimp only [ρ₁]; linarith⟩
  have hρ₁_gt : υ < ρ₁ := by dsimp only [ρ₁]; linarith
  have hS_le : noiseFactorS σ_A σ_cov σ_rec υ ≤ noiseFactorS σ_A σ_cov σ_rec ρ₁ :=
    noiseFactorS_upsilon_le hA hcov hrec hcond hρ₁_mem.1 hρ₁_mem.2
  have h_strict_on :
      StrictMonoOn (noiseFactorS σ_A σ_cov σ_rec) (Set.Ico ρ₁ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico ρ₁ 1) ?_ ?_
    · intro x hx
      exact
        (hasDerivAt_noiseFactorS hcov hrec
          (hρ₁_mem.1.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hasDerivAt_noiseFactorS hcov hrec (hρ₁_mem.1.trans hx.1) hx.2).deriv,
        sDerivQuad_factor hA hcov hrec hcond x]
      have hx_phi : x - phiRoot σ_A σ_cov σ_rec < 0 := by linarith [hx.2, hphi1]
      have hx_u : 0 < x - υ := by linarith [hρ₁_gt, hx.1]
      have h_prod : (x - υ) * (x - phiRoot σ_A σ_cov σ_rec) < 0 :=
        mul_neg_of_pos_of_neg hx_u hx_phi
      have h1 : 0 < σ_cov ^ 2 - 4 * σ_rec ^ 2 := sub_pos.mpr hcond
      have h2 : 0 < σ_cov ^ 2 - 2 * σ_rec ^ 2 := by nlinarith [sq_nonneg σ_rec]
      have ha : 0 < σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) := by
        positivity
      have h_quad_neg :
          σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - phiRoot σ_A σ_cov σ_rec) < 0 := by
        rw [mul_assoc (σ_A ^ 2 * _ * _)]
        exact mul_neg_of_pos_of_neg ha h_prod
      have hnum : 0 < -σ_cov ^ 2 *
          (σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2) *
            (x - υ) * (x - phiRoot σ_A σ_cov σ_rec)) := by
        have hcov2 : 0 < σ_cov ^ 2 := sq_pos_of_pos hcov
        rw [neg_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hcov2 h_quad_neg)
      have hden_pos : 0 < x ^ 2 * ((-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2) ^ 2 := by
        have hd : (-1 + x) * σ_cov ^ 2 - 2 * x * σ_rec ^ 2 ≠ 0 := by
          have h1' : (-1 + x) * σ_cov ^ 2 < 0 :=
            mul_neg_of_neg_of_pos (by linarith [hx.2]) (sq_pos_of_pos hcov)
          have h2' : 0 < 2 * x * σ_rec ^ 2 := by
            have hx0 : 0 < x := hρ₁_mem.1.trans hx.1
            positivity
          linarith
        have hx0 : 0 < x := hρ₁_mem.1.trans hx.1
        exact mul_pos (sq_pos_of_pos hx0) (sq_pos_of_ne_zero hd)
      exact div_pos hnum hden_pos
  let ρ₂ : ℝ := (ρ₁ + 1) / 2
  have hρ₂_mem : ρ₂ ∈ Set.Ico ρ₁ 1 :=
    ⟨by dsimp only [ρ₂]; linarith [hρ₁_mem.2], by dsimp only [ρ₂]; linarith [hρ₁_mem.2]⟩
  have hρ₂_gt : ρ₁ < ρ₂ := by dsimp only [ρ₂]; linarith [hρ₁_mem.2]
  have hρ₂_lt : noiseFactorS σ_A σ_cov σ_rec ρ₁ < noiseFactorS σ_A σ_cov σ_rec ρ₂ :=
    h_strict_on ⟨le_rfl, hρ₁_mem.2⟩ hρ₂_mem hρ₂_gt
  have h_lim_ge :
      noiseFactorS σ_A σ_cov σ_rec ρ₂ ≤ (σ_A ^ 2 + σ_cov ^ 2) ^ 2 := by
    refine ge_of_tendsto h_tendsto_one ?_
    filter_upwards [Ioo_mem_nhdsLT hρ₂_mem.2] with ρ hρ
    exact le_of_lt (h_strict_on hρ₂_mem ⟨hρ₂_mem.1.trans hρ.1.le, hρ.2⟩ hρ.1)
  have hS_lt : noiseFactorS σ_A σ_cov σ_rec υ < (σ_A ^ 2 + σ_cov ^ 2) ^ 2 :=
    lt_of_le_of_lt hS_le (lt_of_lt_of_le hρ₂_lt h_lim_ge)
  have hlog_lt :
      Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec υ) < Real.logb 2 ((σ_A ^ 2 + σ_cov ^ 2) ^ 2) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hS_pos hS_lt
  rw [Real.logb_pow] at hlog_lt
  norm_num at hlog_lt
  linarith

/-- **Non-vacuity witness on the Section VI operating point (`journal_wanchun.tex:450–464, 487`)**:
for `\sigma_{\mathrm{cov}}^2 = 1`, `\sigma_{\mathrm{A}}^2 = \sigma_{\mathrm{rec}}^2 = 0.01`,
`K = 2`, `|\tilde{h}_1| = 1`, `|\tilde{h}_2| = 3`, and `P = 100`, all hypotheses of Propositions 1–2
and Corollaries 1–3 are jointly satisfied, `\Upsilon \in (0.55, 0.57)` (matching `\approx 0.56`
in Section VI), `\mathcal{I}_{\mathrm{EGC}} < \mathcal{I}_{\mathrm{MRC}} < \mathcal{I}_{\max}`,
and `G_{\mathrm{MI}} > 0`. -/
theorem nonvacuity_section6_witness :
    let σ_A : ℝ := 1 / 10
    let σ_cov : ℝ := 1
    let σ_rec : ℝ := 1 / 10
    let P : ℝ := 100
    let hAbs : Fin 2 → ℝ := ![1, 3]
    upsilonRoot σ_A σ_cov σ_rec ∈ Set.Ioo (55 / 100) (57 / 100) ∧
      egcApproxMI P σ_A σ_cov σ_rec hAbs < mrcApproxMI P σ_A σ_cov σ_rec hAbs ∧
      mrcApproxMI P σ_A σ_cov σ_rec hAbs < maxApproxMI P σ_A σ_cov σ_rec hAbs ∧
      0 < asymptoticMIGain σ_A σ_cov σ_rec := by
  dsimp only
  have hA : (0 : ℝ) < 1 / 10 := by norm_num
  have hcov : (0 : ℝ) < 1 := by norm_num
  have hrec : (0 : ℝ) < 1 / 10 := by norm_num
  have hcond : 4 * ((1 / 10 : ℝ)) ^ 2 < (1 : ℝ) ^ 2 := by norm_num
  have hpsi_val : 2 * psiParam (1 / 10) 1 (1 / 10) = 58212 / 100000000 := by
    rw [psiParam_def]
    norm_num
  have hsqrt_lo : (2412 / 100000 : ℝ) < Real.sqrt (2 * psiParam (1 / 10) 1 (1 / 10)) := by
    rw [hpsi_val]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt (2 * psiParam (1 / 10) 1 (1 / 10)) < (2413 / 100000 : ℝ) := by
    rw [hpsi_val]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hnum0 :
      (1 : ℝ) ^ 2 * (1 ^ 2 - 2 * (1 / 10) ^ 2) * ((1 / 10) ^ 2 + 2 * (1 / 10) ^ 2) =
        294 / 10000 := by
    norm_num
  have hden0 :
      (1 / 10 : ℝ) ^ 2 * (1 ^ 2 - 4 * (1 / 10) ^ 2) * (1 ^ 2 - 2 * (1 / 10) ^ 2) =
        9408 / 1000000 := by
    norm_num
  have hu_lo : (55 / 100 : ℝ) < upsilonRoot (1 / 10) 1 (1 / 10) := by
    rw [upsilonRoot_def, hnum0, hden0]
    linarith
  have hu_hi : upsilonRoot (1 / 10) 1 (1 / 10) < (57 / 100 : ℝ) := by
    rw [upsilonRoot_def, hnum0, hden0]
    linarith
  refine ⟨⟨hu_lo, hu_hi⟩, ?_, ?_, asymptoticMIGain_pos hA hcov hrec hcond⟩
  · rw [egcApproxMI_def, mrcApproxMI_def]
    have hsum1 : ∑ k : Fin 2, 1 / (![(1 : ℝ), 3] k) ^ 2 = 10 / 9 := by
      simp [Fin.sum_univ_two]
      norm_num
    have hsum2 : ∑ k : Fin 2, (![(1 : ℝ), 3] k) = 4 := by
      simp [Fin.sum_univ_two]
      norm_num
    rw [hsum1, hsum2]
    have hlt : (100 : ℝ) * 2 ^ 2 / (10 / 9) < 100 * 4 ^ 2 / 2 := by norm_num
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hlt
    linarith
  · rw [mrcApproxMI_def, maxApproxMI_def]
    have hsum2 : ∑ k : Fin 2, (![(1 : ℝ), 3] k) = 4 := by
      simp [Fin.sum_univ_two]
      norm_num
    have hsum3 : ∑ k : Fin 2, (100 : ℝ) * (![(1 : ℝ), 3] k) ^ 2 = 1000 := by
      simp [Fin.sum_univ_two]
      norm_num
    rw [hsum2, hsum3]
    have hlt : (100 : ℝ) * 4 ^ 2 / 2 < 1000 := by norm_num
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hlt
    linarith

/-- **Counterexample to compiled TeX equation `(A.16)` (`\eqref{equ:unvec}`,
`journal_wanchun.tex:612–615`)**: for `A = 2`, the vector
`\mathbf{i}_{IM}^{\mathrm{tex}} = (\frac{A}{\sqrt{1+A^2}}, 0, \frac{1}{\sqrt{1+A^2}})`
printed in `\eqref{equ:unvec}` has nonzero inner product `3 / \sqrt{5}` with the cone normal
`(A, 0, -1)` and is therefore not tangent to the cone `\mathcal{U}`, whereas
`coneTangentIM A = (\frac{1}{\sqrt{1+A^2}}, 0, \frac{A}{\sqrt{1+A^2}})` is tangent. -/
theorem erratum_A16_unvec_not_tangent :
    let A : ℝ := 2
    let printed_i_IM : EuclideanSpace ℝ (Fin 3) :=
      iqmPoint (A / Real.sqrt (1 + A ^ 2)) 0 (1 / Real.sqrt (1 + A ^ 2))
    let coneNorm : EuclideanSpace ℝ (Fin 3) := iqmPoint A 0 (-1)
    ⟪printed_i_IM, coneNorm⟫_ℝ = 3 / Real.sqrt 5 ∧
      3 / Real.sqrt 5 ≠ 0 ∧
      ⟪coneTangentIM A, coneNorm⟫_ℝ = 0 := by
  dsimp only
  refine ⟨?_, div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne', ?_⟩
  · rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, iqmPoint_apply_zero, iqmPoint_apply_one, iqmPoint_apply_two,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
    norm_num
    ring
  · rw [coneTangentIM_def]
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, iqmPoint_apply_zero, iqmPoint_apply_one, iqmPoint_apply_two,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
    ring

/-- **Counterexample to compiled TeX equation `(B.2)` (`\eqref{equ:MIendsim32}`,
`journal_wanchun.tex:673`)**: for `K = 1`, `P = 1`, `\beta_1 = 1`, `|\tilde{h}_1| = 1` at
`\rho_1 = 1/2`, the true derivative of `\kappa = \mathrm{edNoiseWeightSum}` with respect to
`\rho_1` equals `4`, whereas the printed `(1 - \rho_1^2)` denominator gives `4/3`. -/
theorem erratum_B2_d_kappa_d_rho :
    let ρ : ℝ := 1 / 2
    let β : Fin 1 → ℝ := ![1]
    let hAbs : Fin 1 → ℝ := ![1]
    HasDerivAt (fun r : ℝ ↦ edNoiseWeightSum 1 hAbs (fun _ ↦ r) β) 4 ρ ∧
      (∑ k : Fin 1, β k ^ 2 / ((1 - ρ ^ 2) * hAbs k ^ 2)) = 4 / 3 ∧
      (4 : ℝ) ≠ 4 / 3 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (1 / 2 : ℝ) := by
      convert (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1 using 1
      norm_num
    have hinv : HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) (-(-1 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2)
        (1 / 2 : ℝ) :=
      hsub.inv (by norm_num)
    have hval : -(-1 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [hval] at hinv
    have heq :
        (fun r : ℝ ↦ edNoiseWeightSum 1 ![1] (fun _ ↦ r) ![1]) = fun r : ℝ ↦ (1 - r)⁻¹ := by
      ext r
      rw [edNoiseWeightSum_def]
      simp
    rw [heq]
    exact hinv
  · simp
    norm_num

/-- **Counterexample to compiled TeX equation `(B.20)` (`\eqref{equ:MIendsim24-1}`,
`journal_wanchun.tex:807`)**: at the Section VI operating point `\sigma_{\mathrm{A}} = 1/10`,
`\sigma_{\mathrm{cov}} = 1`, `\sigma_{\mathrm{rec}} = 1/10`, `s(\rho) = \mathrm{noiseFactorS}`
and `S(\rho) = -\frac{1}{2}\log_2(s(\rho))` satisfy `s'(\Upsilon) = S'(\Upsilon) = 0`,
`s''(\Upsilon) > 0`, and `S''(\Upsilon) < 0`, whereas the printed line-1 expression
`-\frac{1}{2}\log_2(s(\Upsilon))` is strictly positive (`s(\Upsilon) < 1`). -/
theorem erratum_B20_second_deriv_S_typo :
    let σ_A : ℝ := 1 / 10
    let σ_cov : ℝ := 1
    let σ_rec : ℝ := 1 / 10
    let υ : ℝ := upsilonRoot σ_A σ_cov σ_rec
    let s : ℝ → ℝ := noiseFactorS σ_A σ_cov σ_rec
    let s' : ℝ → ℝ :=
      fun ρ ↦ -σ_cov ^ 2 * sDerivQuad σ_A σ_cov σ_rec ρ /
        (ρ ^ 2 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ^ 2)
    let S : ℝ → ℝ := fun ρ ↦ -(1 / 2 : ℝ) * Real.logb 2 (s ρ)
    let S' : ℝ → ℝ := fun ρ ↦ -(1 / (2 * Real.log 2)) * (s' ρ / s ρ)
    let D : ℝ := σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2)
    let s'' : ℝ :=
      (-σ_cov ^ 2 * D * (υ - phiRoot σ_A σ_cov σ_rec)) /
        (υ ^ 2 * ((-1 + υ) * σ_cov ^ 2 - 2 * υ * σ_rec ^ 2) ^ 2)
    let S'' : ℝ := -(1 / (2 * Real.log 2)) * ((s'' * s υ - s' υ ^ 2) / s υ ^ 2)
    (0 < σ_A ∧ 0 < σ_cov ∧ 0 < σ_rec ∧ 4 * σ_rec ^ 2 < σ_cov ^ 2) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (s' ρ) ρ) ∧
      s' υ = 0 ∧
      HasDerivAt s' s'' υ ∧ 0 < s'' ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt S (S' ρ) ρ) ∧
      S' υ = 0 ∧
      HasDerivAt S' S'' υ ∧ S'' < 0 ∧
      0 < S υ ∧ S'' ≠ S υ := by
  dsimp only
  set σ_A : ℝ := 1 / 10
  set σ_cov : ℝ := 1
  set σ_rec : ℝ := 1 / 10
  set υ : ℝ := upsilonRoot σ_A σ_cov σ_rec
  set φ : ℝ := phiRoot σ_A σ_cov σ_rec
  set s : ℝ → ℝ := noiseFactorS σ_A σ_cov σ_rec
  set s' : ℝ → ℝ :=
    fun ρ ↦ -σ_cov ^ 2 * sDerivQuad σ_A σ_cov σ_rec ρ /
      (ρ ^ 2 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ^ 2)
  set S : ℝ → ℝ := fun ρ ↦ -(1 / 2 : ℝ) * Real.logb 2 (s ρ)
  set S' : ℝ → ℝ := fun ρ ↦ -(1 / (2 * Real.log 2)) * (s' ρ / s ρ)
  set D : ℝ := σ_A ^ 2 * (σ_cov ^ 2 - 4 * σ_rec ^ 2) * (σ_cov ^ 2 - 2 * σ_rec ^ 2)
  set s'' : ℝ :=
    (-σ_cov ^ 2 * D * (υ - φ)) / (υ ^ 2 * ((-1 + υ) * σ_cov ^ 2 - 2 * υ * σ_rec ^ 2) ^ 2)
  set S'' : ℝ := -(1 / (2 * Real.log 2)) * ((s'' * s υ - s' υ ^ 2) / s υ ^ 2)
  have hA : 0 < σ_A := by dsimp only [σ_A]; norm_num
  have hcov : 0 < σ_cov := by dsimp only [σ_cov]; norm_num
  have hrec : 0 < σ_rec := by dsimp only [σ_rec]; norm_num
  have hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2 := by dsimp only [σ_cov, σ_rec]; norm_num
  obtain ⟨⟨hu0, hu1⟩, hphi1⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have hs_u_pos : 0 < s υ := noiseFactorS_pos hA hcov hrec hu0 hu1
  have hs_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (s' ρ) ρ :=
    fun ρ hρ ↦ hasDerivAt_noiseFactorS hcov hrec hρ.1 hρ.2
  have hs'_u : s' υ = 0 := by
    dsimp only [s']
    rw [sDerivQuad_factor hA hcov hrec hcond υ]
    simp [υ]
  have hD_pos : 0 < D := by dsimp only [D, σ_A, σ_cov, σ_rec]; norm_num
  have hden_ne : (-1 + υ) * σ_cov ^ 2 - 2 * υ * σ_rec ^ 2 ≠ 0 := by
    have h1 : (-1 + υ) * σ_cov ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hcov)
    have h2 : 0 < 2 * υ * σ_rec ^ 2 := by positivity
    linarith
  have hden_pos : 0 < υ ^ 2 * ((-1 + υ) * σ_cov ^ 2 - 2 * υ * σ_rec ^ 2) ^ 2 :=
    mul_pos (sq_pos_of_pos hu0) (sq_pos_of_ne_zero hden_ne)
  let qs : ℝ → ℝ :=
    fun ρ ↦ (-σ_cov ^ 2 * D * (ρ - φ)) / (ρ ^ 2 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ^ 2)
  have hs'_eq : s' = fun ρ ↦ (ρ - υ) * qs ρ := by
    ext ρ
    dsimp only [s', qs, D]
    rw [sDerivQuad_factor hA hcov hrec hcond ρ]
    ring
  have hqs_diff : DifferentiableAt ℝ qs υ := by
    have hnum : DifferentiableAt ℝ (fun ρ : ℝ ↦ -σ_cov ^ 2 * D * (ρ - φ)) υ :=
      ((differentiableAt_id.sub_const φ).const_mul (-σ_cov ^ 2 * D))
    have hden :
        DifferentiableAt ℝ (fun ρ : ℝ ↦ ρ ^ 2 * ((-1 + ρ) * σ_cov ^ 2 - 2 * ρ * σ_rec ^ 2) ^ 2)
          υ := by
      refine (differentiableAt_id.pow 2).mul ?_
      exact ((((differentiableAt_id.const_add (-1)).mul_const (σ_cov ^ 2)).sub
        ((differentiableAt_id.const_mul 2).mul_const (σ_rec ^ 2))).pow 2)
    exact hnum.div hden hden_pos.ne'
  have hs''_deriv : HasDerivAt s' s'' υ := by
    have h1 : HasDerivAt (fun ρ : ℝ ↦ (ρ - υ) * qs ρ) (1 * qs υ + (υ - υ) * deriv qs υ) υ :=
      ((hasDerivAt_id υ).sub_const υ).mul hqs_diff.hasDerivAt
    rw [← hs'_eq] at h1
    convert h1 using 1
    dsimp only [s'', qs]
    ring
  have hs''_pos : 0 < s'' := by
    have hnum_pos : 0 < -σ_cov ^ 2 * D * (υ - φ) := by
      have hu_phi : υ - φ < 0 := by linarith [hu1, hphi1]
      have hc : -σ_cov ^ 2 * D < 0 := by
        have : 0 < σ_cov ^ 2 * D := mul_pos (sq_pos_of_pos hcov) hD_pos
        linarith
      exact mul_pos_of_neg_of_neg hc hu_phi
    exact div_pos hnum_pos hden_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hS_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt S (S' ρ) ρ := by
    intro ρ hρ
    have hsρ := hs_deriv ρ hρ
    have hsρ_pos : 0 < s ρ := noiseFactorS_pos hA hcov hrec hρ.1 hρ.2
    have hlog := (hsρ.log hsρ_pos.ne').div_const (Real.log 2) |>.const_mul (-(1 / 2 : ℝ))
    have hS_eq : S = fun x : ℝ ↦ -(1 / 2 : ℝ) * (Real.log (s x) / Real.log 2) := by
      ext x
      dsimp only [S, Real.logb]
    rw [hS_eq]
    convert hlog using 1
    dsimp only [S']
    ring
  have hS'_u : S' υ = 0 := by dsimp only [S']; rw [hs'_u]; simp
  have hS''_deriv : HasDerivAt S' S'' υ := by
    have hs_u := hs_deriv υ ⟨hu0, hu1⟩
    have hq := (hs''_deriv.div hs_u hs_u_pos.ne').const_mul (-(1 / (2 * Real.log 2)))
    convert hq using 1
    dsimp only [S'']
    ring
  have hS''_neg : S'' < 0 := by
    dsimp only [S'']
    rw [hs'_u]
    have hfrac : 0 < (s'' * s υ - 0 ^ 2) / s υ ^ 2 := by
      have : s'' * s υ - 0 ^ 2 = s'' * s υ := by ring
      rw [this]
      exact div_pos (mul_pos hs''_pos hs_u_pos) (sq_pos_of_pos hs_u_pos)
    have hc : -(1 / (2 * Real.log 2)) < 0 := by
      have : 0 < 1 / (2 * Real.log 2) := by positivity
      linarith
    exact mul_neg_of_neg_of_pos hc hfrac
  have hs_lt_one : s υ < 1 := by
    have hle := noiseFactorS_upsilon_le hA hcov hrec hcond (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hhalf : noiseFactorS σ_A σ_cov σ_rec (1 / 2) < 1 := by
      rw [noiseFactorS_def _ _ _ _ (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      dsimp only [σ_A, σ_cov, σ_rec]
      norm_num
    exact lt_of_le_of_lt hle hhalf
  have hS_u_pos : 0 < S υ := by
    have hlog_neg : Real.logb 2 (s υ) < 0 := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_lt_logb (by norm_num) hs_u_pos hs_lt_one
    dsimp only [S]
    linarith
  exact ⟨⟨hA, hcov, hrec, hcond⟩, hs_deriv, hs'_u, hs''_deriv, hs''_pos, hS_deriv, hS'_u,
    hS''_deriv, hS''_neg, hS_u_pos, hS''_neg.trans hS_u_pos |>.ne⟩

/-- **Counterexample to compiled TeX equation `(B.25)` (`\eqref{equ:MIendsi31-1}`,
`journal_wanchun.tex:841`)**: for `K = 2`, `|\tilde{h}_1| = |\tilde{h}_2| = 1`, `c_\beta = 1`,
the true second partial derivative `\frac{\partial^2 g}{\partial \beta_1^2}` at `\beta^* = (1, 1)`
equals `-1 / (2 \ln 2)` (with `(\sum |\tilde{h}_{k'}|^2)^2` in the denominator), whereas the printed
formula without the square evaluates to `-1 / \ln 2`. -/
theorem erratum_B25_second_deriv_g_typo :
    let hAbs : Fin 2 → ℝ := ![1, 1]
    let gDeriv1 : ℝ → ℝ := fun t ↦ (-2 * t / (t ^ 2 + 1) + 2 / (t + 1)) / Real.log 2
    (∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        HasDerivAt (fun x : ℝ ↦ gCombiningGain hAbs ![x, 1]) (gDeriv1 t) t) ∧
      HasDerivAt gDeriv1 (-1 / (2 * Real.log 2)) 1 ∧
      (-2 / hAbs 0 ^ 2 * (∑ k : Fin 2, hAbs k ^ 2) + 2) /
          ((1 : ℝ) ^ 2 * (∑ k : Fin 2, hAbs k ^ 2) * Real.log 2) = -1 / Real.log 2 ∧
      (-1 / (2 * Real.log 2) ≠ -1 / Real.log 2) := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    have hsum1 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        ∑ k : Fin 2, (![x, (1 : ℝ)] k) ^ 2 / (![(1 : ℝ), 1] k) ^ 2 = x ^ 2 + 1 := by
      intro x _; simp [Fin.sum_univ_two]
    have hsum2 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        ∑ k : Fin 2, (![x, (1 : ℝ)] k) = x + 1 := by
      intro x _; simp [Fin.sum_univ_two]
    have hev :
        (fun x : ℝ ↦ gCombiningGain ![1, 1] ![x, 1]) =ᶠ[𝓝 t]
          fun x ↦ -Real.log (x ^ 2 + 1) / Real.log 2 + 2 * Real.log (x + 1) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [gCombiningGain_def, hsum1 x hx, hsum2 x hx, Real.logb, Real.logb]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const 1)
    have hd1_log : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 + 1)) (2 * t / (t ^ 2 + 1)) t := by
      simpa [div_eq_mul_inv, mul_comm] using hd1.log (by positivity)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hd2_log : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (t + 1)) t := by
      simpa [div_eq_mul_inv, mul_comm] using hd2.log (by positivity)
    convert ((hd1_log.neg.div_const (Real.log 2)).add
      ((hd2_log.const_mul 2).div_const (Real.log 2))) using 1
    field_simp [hlog2]
  · have hq1 : HasDerivAt (fun t : ℝ ↦ (-2 * t) / (t ^ 2 + 1)) 0 1 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (-2))
      have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) 2 1 := by
        simpa using ((hasDerivAt_pow 2 (1 : ℝ)).add_const 1)
      convert hnum.div hden (by norm_num) using 1
      norm_num
    have hq2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) / (t + 1)) (-1 / 2) 1 := by
      have hden : HasDerivAt (fun t : ℝ ↦ t + 1) 1 1 := (hasDerivAt_id (1 : ℝ)).add_const 1
      convert (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div hden (by norm_num) using 1
      norm_num
    convert (hq1.add hq2).div_const (Real.log 2) using 1
    field_simp [hlog2]
    ring
  · simp [Fin.sum_univ_two]
    field_simp [hlog2]
    ring
  · intro h
    have hmul := congrArg (· * Real.log 2) h
    field_simp [hlog2] at hmul
    norm_num at hmul

/-- **Counterexample to compiled TeX equation `(B.26)` (`\eqref{equ:Hess}`,
`journal_wanchun.tex:848–859`)**: for `K = 2`, `|\tilde{h}_1| = |\tilde{h}_2| = 1`, `c_\beta = 1`
at `\beta^* = (1, 1)`:
1. `gDerivAt1` equals `\frac{\partial g}{\partial \beta_1}|_{\beta_1=1}` on `(1/2, 3/2)` and its
   mixed partial derivative `\frac{\partial^2 g}{\partial \beta_2 \partial \beta_1}` at `(1, 1)`
   equals `1 / (2 \ln 2) \ne 0`, whereas `(B.26)` writes off-diagonal entries as `0`;
2. along the homogeneous scaling ray `t \mapsto t \beta^*`, `g(t, t) = 1` is constant (`t > 0`), so
   the directional derivative along `\beta^*` vanishes (`H` is negative semidefinite rather than
   negative definite). -/
theorem erratum_B26_hessian_offdiag_and_null_dir :
    let hAbs : Fin 2 → ℝ := ![1, 1]
    let gDerivAt1 : ℝ → ℝ := fun β₂ ↦ (-2 / (1 + β₂ ^ 2) + 2 / (1 + β₂)) / Real.log 2
    (∀ β₂ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        HasDerivAt (fun β₁ : ℝ ↦ gCombiningGain hAbs ![β₁, β₂]) (gDerivAt1 β₂) 1) ∧
      HasDerivAt gDerivAt1 (1 / (2 * Real.log 2)) 1 ∧
      (1 / (2 * Real.log 2) ≠ 0) ∧
      (∀ t : ℝ, 0 < t → gCombiningGain hAbs ![t, t] = 1) ∧
      HasDerivAt (fun t : ℝ ↦ gCombiningGain hAbs ![t, t]) 0 1 := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hray : ∀ t : ℝ, 0 < t → gCombiningGain ![1, 1] ![t, t] = 1 := by
    intro t ht
    rw [gCombiningGain_def]
    have hsum1 : ∑ k : Fin 2, (![t, t] k) ^ 2 / (![(1 : ℝ), 1] k) ^ 2 = 2 * t ^ 2 := by
      simp [Fin.sum_univ_two]; ring
    have hsum2 : ∑ k : Fin 2, (![t, t] k) = 2 * t := by
      simp [Fin.sum_univ_two]; ring
    rw [hsum1, hsum2, Real.logb_mul (by norm_num) (sq_pos_of_pos ht).ne',
      Real.logb_mul (by norm_num) ht.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, hray, ?_⟩
  · intro β₂ hβ₂
    have hβ₂_pos : 0 < β₂ := lt_trans (by norm_num) hβ₂.1
    have hsum1 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        ∑ k : Fin 2, (![x, β₂] k) ^ 2 / (![(1 : ℝ), 1] k) ^ 2 = x ^ 2 + β₂ ^ 2 := by
      intro x _; simp [Fin.sum_univ_two]
    have hsum2 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
        ∑ k : Fin 2, (![x, β₂] k) = x + β₂ := by
      intro x _; simp [Fin.sum_univ_two]
    have hev :
        (fun x : ℝ ↦ gCombiningGain ![1, 1] ![x, β₂]) =ᶠ[𝓝 1]
          fun x ↦ -Real.log (x ^ 2 + β₂ ^ 2) / Real.log 2 +
            2 * Real.log (x + β₂) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3 / 2)] with x hx
      rw [gCombiningGain_def, hsum1 x hx, hsum2 x hx, Real.logb, Real.logb]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + β₂ ^ 2) (2 * 1) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).add_const (β₂ ^ 2))
    have hd1_log :
        HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 + β₂ ^ 2)) ((2 * 1) / (1 ^ 2 + β₂ ^ 2)) 1 := by
      simpa [div_eq_mul_inv, mul_comm] using hd1.log (by positivity)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x + β₂) 1 1 := (hasDerivAt_id (1 : ℝ)).add_const β₂
    have hd2_log : HasDerivAt (fun x : ℝ ↦ Real.log (x + β₂)) (1 / (1 + β₂)) 1 := by
      simpa [div_eq_mul_inv, mul_comm] using hd2.log (by positivity)
    convert ((hd1_log.neg.div_const (Real.log 2)).add
      ((hd2_log.const_mul 2).div_const (Real.log 2))) using 1
    field_simp [hlog2]
  · have hq1 : HasDerivAt (fun β₂ : ℝ ↦ (-2 : ℝ) / (1 + β₂ ^ 2)) 1 1 := by
      have hden : HasDerivAt (fun β₂ : ℝ ↦ 1 + β₂ ^ 2) 2 1 := by
        simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_add 1)
      convert (hasDerivAt_const (1 : ℝ) (-2 : ℝ)).div hden (by norm_num) using 1
      norm_num
    have hq2 : HasDerivAt (fun β₂ : ℝ ↦ (2 : ℝ) / (1 + β₂)) (-1 / 2) 1 := by
      have hden : HasDerivAt (fun β₂ : ℝ ↦ 1 + β₂) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
      convert (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div hden (by norm_num) using 1
      norm_num
    convert (hq1.add hq2).div_const (Real.log 2) using 1
    field_simp [hlog2]
    ring
  · exact one_div_ne_zero (mul_ne_zero (by norm_num) hlog2)
  · have hev : (fun t : ℝ ↦ gCombiningGain ![1, 1] ![t, t]) =ᶠ[𝓝 1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hray t ht
    exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev

end Papers.arxiv_2303_04321
