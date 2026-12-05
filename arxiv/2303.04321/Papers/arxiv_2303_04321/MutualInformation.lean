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

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2303_04321.ReceiverModel

/-!
# High-SNR Mutual Information Approximation (`arXiv:2303.04321v1`, Section III & Appendix A)

Normalized combining parameters, in-phase-quadrature-magnitude (I-Q-M) cone-normal frame geometry,
data-processing mutual information invariance, Gaussian differential entropies via
`InformationTheory.diffEntropy` and `InformationTheory.relDiffEntropy`, and the closed-form
high-SNR mutual information approximation of Proposition 1 (`\eqref{equ:MIendm}`).

## Main declarations

- `Papers.arxiv_2303_04321.sumAlpha`, `Papers.arxiv_2303_04321.sumBeta`,
  `Papers.arxiv_2303_04321.gammaParam`, `Papers.arxiv_2303_04321.paramA`,
  `Papers.arxiv_2303_04321.paramB`, `Papers.arxiv_2303_04321.paramC`,
  `Papers.arxiv_2303_04321.paramB'`, `Papers.arxiv_2303_04321.paramC'`:
  Normalized parameters (`\eqref{equ:vagamma}`, Proposition 1, `(A.1)–(A.4)`).
- `Papers.arxiv_2303_04321.processingNoise_variance_balance`:
  Variance equalization `C'^2 \sigma_{\mathrm{rec}}^2 = C^2 \sigma_{\mathrm{cov}}^2 / 2`.
- `Papers.arxiv_2303_04321.iqmPoint`, `Papers.arxiv_2303_04321.OnIQMCone`,
  `Papers.arxiv_2303_04321.coneEmbedding`, `Papers.arxiv_2303_04321.mutualInfoRV_coneEmbedding`,
  `Papers.arxiv_2303_04321.mutualInfoRV_pair_norm`,
  `Papers.arxiv_2303_04321.coneTangentIM`, `Papers.arxiv_2303_04321.coneTangentQ`,
  `Papers.arxiv_2303_04321.coneNormalIQM`:
  I-Q-M cone embedding, mutual information invariance, and orthonormal tangent-normal frame
  (`(A.5)–(A.11)`).
- `Papers.arxiv_2303_04321.base2DiffEntropy`, `Papers.arxiv_2303_04321.coneSurfaceEntropy`,
  `Papers.arxiv_2303_04321.coneSurfaceEntropy_eq_relDiffEntropy_pi`,
  `Papers.arxiv_2303_04321.tangentPlaneCondEntropy`,
  `Papers.arxiv_2303_04321.tangentPlaneCondEntropy_eq_relDiffEntropy_pi`,
  `Papers.arxiv_2303_04321.approxMI`,
  `Papers.arxiv_2303_04321.proposition1_approxMI_derivation`:
  Differential entropy evaluation via `diffEntropy` / `relDiffEntropy_pi_gaussianReal` and
  Proposition 1 (`\label{proposition:prop3}`, `\eqref{equ:MIendm}`).

## Source correspondence

- **Section III (`journal_wanchun.tex:272–290`)**: Proposition 1,
  equations `\label{equ:MIendm}` (14) and `\label{equ:vagamma}` (15).
- **Appendix A (`journal_wanchun.tex:521–653`)**: Equations `\label{equ:CDreceivermED2}` (A.1)
  through `\label{equ:MIAxwznappED}` (A.13).

## Formalization notes

In Appendix A (`(A.16)`, `journal_wanchun.tex:612–615`), the paper swaps the first and
third coordinates of `\mathbf{i}_{IM}`; `coneTangentIM` uses the true unit cone-generator tangent
`(1/\sqrt{1+A^2}, 0, A/\sqrt{1+A^2})`. See `README.md#formalization-notes`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Complex
open scoped InnerProductSpace

namespace Papers.arxiv_2303_04321

/-- Sum of CD combining coefficients `A' = \sum_{k=1}^K \alpha_k` (`Section III`, p. 4). -/
noncomputable def sumAlpha {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, α k

theorem sumAlpha_def {K : ℕ} (α : Fin K → ℝ) : sumAlpha α = ∑ k : Fin K, α k := by
  unfold sumAlpha; rfl

/-- Sum of ED combining coefficients `\sum_{k=1}^K \beta_k` (`Section III`, p. 4). -/
noncomputable def sumBeta {K : ℕ} (β : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, β k

theorem sumBeta_def {K : ℕ} (β : Fin K → ℝ) : sumBeta β = ∑ k : Fin K, β k := by
  unfold sumBeta; rfl

/-- Weighted CD conversion-noise factor
`\sum_{k=1}^K \frac{\alpha_k^2}{\rho_k P |\tilde{h}_k|^2}`. -/
noncomputable def cdNoiseWeightSum {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2)

theorem cdNoiseWeightSum_def {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ) :
    cdNoiseWeightSum P hAbs ρ α = ∑ k : Fin K, α k ^ 2 / (ρ k * P * hAbs k ^ 2) := by
  unfold cdNoiseWeightSum; rfl

/-- Weighted ED rectifier-noise factor
`\sum_{k=1}^K \frac{\beta_k^2}{(1 - \rho_k) P |\tilde{h}_k|^2}`. -/
noncomputable def edNoiseWeightSum {K : ℕ} (P : ℝ) (hAbs ρ β : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2)

theorem edNoiseWeightSum_def {K : ℕ} (P : ℝ) (hAbs ρ β : Fin K → ℝ) :
    edNoiseWeightSum P hAbs ρ β = ∑ k : Fin K, β k ^ 2 / ((1 - ρ k) * P * hAbs k ^ 2) := by
  unfold edNoiseWeightSum; rfl

/-- Scaling parameter `\gamma` (`\eqref{equ:vagamma}`, eq. (15)) chosen to equalize the real
processing-noise variance in the CD and ED branches:
`\gamma = \frac{\sqrt{\sum_{k=1}^K \frac{\alpha_k^2}{\rho_k P |\tilde{h}_k|^2}}
\sigma_{\mathrm{cov}}}{\sqrt{2}
\sqrt{\sum_{k=1}^K \frac{\beta_k^2}{(1-\rho_k) P |\tilde{h}_k|^2}} A' \sigma_{\mathrm{rec}}}`. -/
noncomputable def gammaParam {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) : ℝ :=
  Real.sqrt (cdNoiseWeightSum P hAbs ρ α) * σ_cov /
    (Real.sqrt 2 * Real.sqrt (edNoiseWeightSum P hAbs ρ β) * sumAlpha α * σ_rec)

theorem gammaParam_def {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    gammaParam P σ_cov σ_rec hAbs ρ α β =
      Real.sqrt (cdNoiseWeightSum P hAbs ρ α) * σ_cov /
        (Real.sqrt 2 * Real.sqrt (edNoiseWeightSum P hAbs ρ β) * sumAlpha α * σ_rec) := by
  unfold gammaParam; rfl

/-- Normalized ED signal amplitude `A = \gamma \sum_{k=1}^K \beta_k` (`Section III`, p. 4). -/
noncomputable def paramA {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) : ℝ :=
  gammaParam P σ_cov σ_rec hAbs ρ α β * sumBeta β

theorem paramA_def {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    paramA P σ_cov σ_rec hAbs ρ α β = gammaParam P σ_cov σ_rec hAbs ρ α β * sumBeta β := by
  unfold paramA; rfl

/-- Normalized CD antenna-noise weight `B_k = \frac{\alpha_k}{A' \sqrt{P} |\tilde{h}_k|}`
(`Section III`, p. 4). -/
noncomputable def paramB {K : ℕ} (P : ℝ) (hAbs α : Fin K → ℝ) (k : Fin K) : ℝ :=
  α k / (sumAlpha α * Real.sqrt P * hAbs k)

theorem paramB_def {K : ℕ} (P : ℝ) (hAbs α : Fin K → ℝ) (k : Fin K) :
    paramB P hAbs α k = α k / (sumAlpha α * Real.sqrt P * hAbs k) := by
  unfold paramB; rfl

/-- Normalized CD conversion-noise weight
`C = \frac{\sqrt{\sum_{k=1}^K \frac{\alpha_k^2}{\rho_k P |\tilde{h}_k|^2}}}{A'}`
(`Section III`, p. 4). -/
noncomputable def paramC {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ) : ℝ :=
  Real.sqrt (cdNoiseWeightSum P hAbs ρ α) / sumAlpha α

theorem paramC_def {K : ℕ} (P : ℝ) (hAbs ρ α : Fin K → ℝ) :
    paramC P hAbs ρ α = Real.sqrt (cdNoiseWeightSum P hAbs ρ α) / sumAlpha α := by
  unfold paramC; rfl

/-- Normalized ED antenna-noise weight `B'_k = \frac{\gamma \beta_k}{\sqrt{P} |\tilde{h}_k|}`
(`Section III`, p. 4). -/
noncomputable def paramB' {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) (k : Fin K) : ℝ :=
  gammaParam P σ_cov σ_rec hAbs ρ α β * β k / (Real.sqrt P * hAbs k)

theorem paramB'_def {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) (k : Fin K) :
    paramB' P σ_cov σ_rec hAbs ρ α β k =
      gammaParam P σ_cov σ_rec hAbs ρ α β * β k / (Real.sqrt P * hAbs k) := by
  unfold paramB'; rfl

/-- Normalized ED rectifier-noise weight
`C' = \gamma \sqrt{\sum_{k=1}^K \frac{\beta_k^2}{(1-\rho_k) P |\tilde{h}_k|^2}}`
(`Section III`, p. 4). -/
noncomputable def paramC' {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) : ℝ :=
  gammaParam P σ_cov σ_rec hAbs ρ α β * Real.sqrt (edNoiseWeightSum P hAbs ρ β)

theorem paramC'_def {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    paramC' P σ_cov σ_rec hAbs ρ α β =
      gammaParam P σ_cov σ_rec hAbs ρ α β * Real.sqrt (edNoiseWeightSum P hAbs ρ β) := by
  unfold paramC'; rfl

/-- Normalized CD signal equation (`(A.1)`, `(A.3)`): dividing the CD signal with equivalent
conversion noise `\sqrt{\sum \frac{\alpha_k^2}{\rho_k P |\tilde{h}_k|^2}} \tilde{Z}` by `A'` yields
`\tilde{X} + \sum_{k=1}^K B_k \tilde{W}_k + C \tilde{Z}`. -/
theorem scaledCDSignal_eq {K : ℕ} {P : ℝ} {hAbs ρ α : Fin K → ℝ}
    (hA' : sumAlpha α ≠ 0) (X : ℂ) (W : Fin K → ℂ) (Z : ℂ) :
    ((sumAlpha α : ℂ) * X +
      ∑ k : Fin K, (α k : ℂ) * (W k / ((Real.sqrt P * hAbs k : ℝ) : ℂ)) +
      (Real.sqrt (cdNoiseWeightSum P hAbs ρ α) : ℂ) * Z) / (sumAlpha α : ℂ) =
    X + ∑ k : Fin K, (paramB P hAbs α k : ℂ) * W k + (paramC P hAbs ρ α : ℂ) * Z := by
  have hA'c : (sumAlpha α : ℂ) ≠ 0 := by exact_mod_cast hA'
  rw [add_div, add_div]
  congr 1
  · congr 1
    · exact mul_div_cancel_left₀ X hA'c
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [paramB, Complex.ofReal_div, Complex.ofReal_mul]
      ring
  · simp only [paramC, Complex.ofReal_div]
    ring

/-- Normalized linearized ED signal equation (`(A.2)`, `(A.4)`): scaling the linearized ED branch
signal by `\gamma` yields `A |\tilde{X}| + \sum_{k=1}^K B'_k W_{||k} + C' N`. -/
theorem scaledEDSignal_eq {K : ℕ} (P σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ)
    (X : ℂ) (W_par : Fin K → ℝ) (N : ℝ) :
    gammaParam P σ_cov σ_rec hAbs ρ α β *
      (sumBeta β * ‖X‖ +
        ∑ k : Fin K, β k * (W_par k / (Real.sqrt P * hAbs k)) +
        Real.sqrt (edNoiseWeightSum P hAbs ρ β) * N) =
    paramA P σ_cov σ_rec hAbs ρ α β * ‖X‖ +
      ∑ k : Fin K, paramB' P σ_cov σ_rec hAbs ρ α β k * W_par k +
      paramC' P σ_cov σ_rec hAbs ρ α β * N := by
  simp only [paramA, paramB', paramC', mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  · ring

/-- **Variance balance of normalized processing noises** (`Appendix A`, `journal_wanchun.tex:543`):
under `\gamma` from `\eqref{equ:vagamma}`,
`C'^2 \sigma_{\mathrm{rec}}^2 = C^2 \sigma_{\mathrm{cov}}^2 / 2`, so `C' N` and the real and
imaginary parts of `C \tilde{Z}` share variance `C^2 \sigma_{\mathrm{cov}}^2 / 2`. -/
theorem processingNoise_variance_balance {K : ℕ} {P σ_cov σ_rec : ℝ} {hAbs ρ α β : Fin K → ℝ}
    (h_ed : 0 < edNoiseWeightSum P hAbs ρ β) (h_rec : σ_rec ≠ 0) (hA' : sumAlpha α ≠ 0) :
    paramC' P σ_cov σ_rec hAbs ρ α β ^ 2 * σ_rec ^ 2 =
      paramC P hAbs ρ α ^ 2 * σ_cov ^ 2 / 2 := by
  have hsqrt_ed : Real.sqrt (edNoiseWeightSum P hAbs ρ β) ≠ 0 := (Real.sqrt_pos.mpr h_ed).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hC' :
      paramC' P σ_cov σ_rec hAbs ρ α β =
        Real.sqrt (cdNoiseWeightSum P hAbs ρ α) * σ_cov / (Real.sqrt 2 * sumAlpha α * σ_rec) := by
    unfold paramC' gammaParam
    field_simp [hsqrt_ed, hsqrt2, hA', h_rec]
  rw [hC']
  unfold paramC
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hsqrt2, hA', h_rec]
  rw [hsq2]

/-- Point `(c_I, c_Q, c_M)` in the 3-dimensional in-phase-quadrature-magnitude (I-Q-M) Euclidean
space `EuclideanSpace ℝ (Fin 3)` (`Appendix A`, `journal_wanchun.tex:559`). -/
noncomputable def iqmPoint (c_I c_Q c_M : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c_I, c_Q, c_M]

@[simp] theorem iqmPoint_apply_zero (c_I c_Q c_M : ℝ) : iqmPoint c_I c_Q c_M 0 = c_I := by
  simp [iqmPoint]

@[simp] theorem iqmPoint_apply_one (c_I c_Q c_M : ℝ) : iqmPoint c_I c_Q c_M 1 = c_Q := by
  simp [iqmPoint]

@[simp] theorem iqmPoint_apply_two (c_I c_Q c_M : ℝ) : iqmPoint c_I c_Q c_M 2 = c_M := by
  simp [iqmPoint]

/-- The I-Q-M signal cone `\mathcal{U}` defined by `c_M = A \sqrt{c_I^2 + c_Q^2}` (`(A.8)`,
`\eqref{equ:PN}`). -/
def OnIQMCone (A : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p 2 = A * Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

/-- Canonical embedding of a complex symbol `\tilde{X}` onto the cone `\mathcal{U}` via
`(\mathrm{Re}(\tilde{X}), \mathrm{Im}(\tilde{X}), A |\tilde{X}|)` (`(A.5)–(A.6)`). -/
noncomputable def coneEmbedding (A : ℝ) (X : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  iqmPoint X.re X.im (A * ‖X‖)

/-- Every point `coneEmbedding A X` lies on the cone `\mathcal{U}` (`Appendix A`,
`journal_wanchun.tex:565`). -/
theorem coneEmbedding_mem_cone (A : ℝ) (X : ℂ) : OnIQMCone A (coneEmbedding A X) := by
  simp only [OnIQMCone, coneEmbedding, iqmPoint_apply_zero, iqmPoint_apply_one, iqmPoint_apply_two]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- The I-Q-M cone embedding `\tilde{X} \mapsto (\mathrm{Re}(\tilde{X}), \mathrm{Im}(\tilde{X}),
A|\tilde{X}|)` is continuous. -/
theorem coneEmbedding_continuous (A : ℝ) : Continuous (coneEmbedding A) := by
  unfold coneEmbedding iqmPoint
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact continuous_const.mul continuous_norm

/-- The I-Q-M cone embedding `\tilde{X} \mapsto (\mathrm{Re}(\tilde{X}), \mathrm{Im}(\tilde{X}),
A|\tilde{X}|)` is measurable. -/
theorem coneEmbedding_measurable (A : ℝ) : Measurable (coneEmbedding A) :=
  (coneEmbedding_continuous A).measurable

/-- **Mutual information invariance under the I-Q-M cone embedding (`(A.5)–(A.10)`,
`journal_wanchun.tex:560–575`)**: since `\tilde{X} \mapsto (\mathrm{Re}(\tilde{X}),
\mathrm{Im}(\tilde{X}), A|\tilde{X}|)` is a measurable embedding with continuous inverse
`(c_I, c_Q, c_M) \mapsto c_I + j c_Q`,
`\mathcal{I}(\tilde{X}; R) = \mathcal{I}(\tilde{A}_{\tilde{X}}; R)` for any observation `R`. -/
theorem mutualInfoRV_coneEmbedding {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {R : Ω → β}
    (hX : AEMeasurable X P) (hR : AEMeasurable R P) (A : ℝ) :
    mutualInfoRV (fun ω ↦ coneEmbedding A (X ω)) R P = mutualInfoRV X R P := by
  let coneProj : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have h_proj_cont : Continuous coneProj :=
    (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).add
      ((Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).mul continuous_const)
  have h_eq2 : X = coneProj ∘ (fun ω ↦ coneEmbedding A (X ω)) := by
    ext ω
    simp [coneProj, coneEmbedding, Complex.re_add_im]
  refine le_antisymm ?_ ?_
  · change mutualInfoRV (coneEmbedding A ∘ X) (id ∘ R) P ≤ mutualInfoRV X R P
    exact mutualInfoRV_comp_le hX hR (coneEmbedding_measurable A) measurable_id
  · calc
      mutualInfoRV X R P
        = mutualInfoRV (coneProj ∘ (fun ω ↦ coneEmbedding A (X ω))) (id ∘ R) P := by
          rw [← h_eq2]; rfl
      _ ≤ mutualInfoRV (fun ω ↦ coneEmbedding A (X ω)) R P :=
          mutualInfoRV_comp_le ((coneEmbedding_measurable A).comp_aemeasurable hX) hR
            h_proj_cont.measurable measurable_id

/-- **Mutual information equivalence with the envelope-augmented input (`(A.6)–(A.7)`)**:
`\mathcal{I}(\tilde{X}, |\tilde{X}|; R) = \mathcal{I}(\tilde{X}; R)`. -/
theorem mutualInfoRV_pair_norm {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {R : Ω → β}
    (hX : AEMeasurable X P) (hR : AEMeasurable R P) :
    mutualInfoRV (fun ω ↦ (X ω, ‖X ω‖)) R P = mutualInfoRV X R P := by
  have h_pair_meas : Measurable (fun x : ℂ ↦ (x, ‖x‖)) :=
    measurable_id.prodMk continuous_norm.measurable
  refine le_antisymm ?_ ?_
  · change mutualInfoRV ((fun x : ℂ ↦ (x, ‖x‖)) ∘ X) (id ∘ R) P ≤ mutualInfoRV X R P
    exact mutualInfoRV_comp_le hX hR h_pair_meas measurable_id
  · calc
      mutualInfoRV X R P
        = mutualInfoRV (Prod.fst ∘ (fun ω ↦ (X ω, ‖X ω‖))) (id ∘ R) P := rfl
      _ ≤ mutualInfoRV (fun ω ↦ (X ω, ‖X ω‖)) R P :=
          mutualInfoRV_comp_le (h_pair_meas.comp_aemeasurable hX) hR measurable_fst measurable_id

/-- **Mutual information invariance under linear branch scaling (`(A.1)–(A.2)`)**:
scaling `R₁` by `(A')⁻¹` (`A' ≠ 0`) and `R₂` by `\gamma` (`\gamma ≠ 0`) preserves
`\mathcal{I}(X; R₁, R₂)` exactly. -/
theorem mutualInfoRV_scale_cd_ed {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {R₁ : Ω → ℂ} {R₂ : Ω → ℝ}
    (hX : AEMeasurable X P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P)
    {A' γ : ℝ} (hA' : A' ≠ 0) (hγ : γ ≠ 0) :
    mutualInfoRV X (fun ω ↦ (R₁ ω / (A' : ℂ), γ * R₂ ω)) P =
      mutualInfoRV X (fun ω ↦ (R₁ ω, R₂ ω)) P := by
  let scale : ℂ × ℝ → ℂ × ℝ := fun p ↦ (p.1 / (A' : ℂ), γ * p.2)
  let unscale : ℂ × ℝ → ℂ × ℝ := fun p ↦ ((A' : ℂ) * p.1, p.2 / γ)
  have hscale_meas : Measurable scale :=
    (measurable_fst.div_const (A' : ℂ)).prodMk (measurable_const_mul γ |>.comp measurable_snd)
  have hunscale_meas : Measurable unscale :=
    (measurable_const_mul (A' : ℂ) |>.comp measurable_fst).prodMk (measurable_snd.div_const γ)
  have hA'c : (A' : ℂ) ≠ 0 := by exact_mod_cast hA'
  have hR : AEMeasurable (fun ω ↦ (R₁ ω, R₂ ω)) P := hR₁.prodMk hR₂
  have hid : (fun ω ↦ (R₁ ω, R₂ ω)) = unscale ∘ fun ω ↦ (R₁ ω / (A' : ℂ), γ * R₂ ω) := by
    ext ω
    · simp [unscale, mul_div_cancel₀ _ hA'c]
    · simp [unscale, mul_div_cancel_left₀ _ hγ]
  refine le_antisymm ?_ ?_
  · change mutualInfoRV (id ∘ X) (scale ∘ fun ω ↦ (R₁ ω, R₂ ω)) P ≤
      mutualInfoRV X (fun ω ↦ (R₁ ω, R₂ ω)) P
    exact mutualInfoRV_comp_le hX hR measurable_id hscale_meas
  · calc
      mutualInfoRV X (fun ω ↦ (R₁ ω, R₂ ω)) P
        = mutualInfoRV (id ∘ X) (unscale ∘ fun ω ↦ (R₁ ω / (A' : ℂ), γ * R₂ ω)) P := by
          rw [← hid]; rfl
      _ ≤ mutualInfoRV X (fun ω ↦ (R₁ ω / (A' : ℂ), γ * R₂ ω)) P :=
          mutualInfoRV_comp_le hX (hscale_meas.comp_aemeasurable hR) measurable_id hunscale_meas

/-- Unit tangent vector `\mathbf{i}_{IM} = (\frac{1}{\sqrt{1+A^2}}, 0, \frac{A}{\sqrt{1+A^2}})`
along the cone generator through `(X_I, 0, A X_I)` (`(A.16)` corrected). -/
noncomputable def coneTangentIM (A : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  iqmPoint (1 / Real.sqrt (1 + A ^ 2)) 0 (A / Real.sqrt (1 + A ^ 2))

theorem coneTangentIM_def (A : ℝ) :
    coneTangentIM A = iqmPoint (1 / Real.sqrt (1 + A ^ 2)) 0 (A / Real.sqrt (1 + A ^ 2)) := by
  unfold coneTangentIM; rfl

/-- Unit tangent vector `\mathbf{i}_Q = (0, 1, 0)` in the quadrature direction (`(A.16)`). -/
noncomputable def coneTangentQ : EuclideanSpace ℝ (Fin 3) :=
  iqmPoint 0 1 0

/-- Unit normal vector `\mathbf{i}_{IQM} = (\frac{A}{\sqrt{1+A^2}}, 0, -\frac{1}{\sqrt{1+A^2}})`
orthogonal to the cone tangent plane `\mathcal{S} = \mathrm{span}\{\mathbf{i}_{IM}, \mathbf{i}_Q\}`
(`Appendix A`, `(A.17)`, `journal_wanchun.tex:618, 626`). -/
noncomputable def coneNormalIQM (A : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  iqmPoint (A / Real.sqrt (1 + A ^ 2)) 0 (-1 / Real.sqrt (1 + A ^ 2))

private lemma inner_iqmPoint (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    ⟪iqmPoint a₁ a₂ a₃, iqmPoint b₁ b₂ b₃⟫_ℝ = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

private lemma one_add_sq_pos (A : ℝ) : 0 < 1 + A ^ 2 := by positivity

/-- `\mathbf{i}_{IM}` has Euclidean norm `1`. -/
@[simp] theorem norm_coneTangentIM (A : ℝ) : ‖coneTangentIM A‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]
  unfold coneTangentIM
  rw [inner_iqmPoint]
  have hpos : 0 < 1 + A ^ 2 := one_add_sq_pos A
  have hsq : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt hpos.le
  have h1 :
      1 / Real.sqrt (1 + A ^ 2) * (1 / Real.sqrt (1 + A ^ 2)) + 0 * 0 +
        A / Real.sqrt (1 + A ^ 2) * (A / Real.sqrt (1 + A ^ 2)) = 1 := by
    field_simp [hpos.ne']
    nlinarith [hsq]
  rw [h1, Real.sqrt_one]

/-- `\mathbf{i}_Q` has Euclidean norm `1`. -/
@[simp] theorem norm_coneTangentQ : ‖coneTangentQ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]
  unfold coneTangentQ
  rw [inner_iqmPoint]
  norm_num

/-- `\mathbf{i}_{IQM}` has Euclidean norm `1`. -/
@[simp] theorem norm_coneNormalIQM (A : ℝ) : ‖coneNormalIQM A‖ = 1 := by
  rw [norm_eq_sqrt_real_inner]
  unfold coneNormalIQM
  rw [inner_iqmPoint]
  have hpos : 0 < 1 + A ^ 2 := one_add_sq_pos A
  have hsq : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt hpos.le
  have h1 :
      A / Real.sqrt (1 + A ^ 2) * (A / Real.sqrt (1 + A ^ 2)) + 0 * 0 +
        -1 / Real.sqrt (1 + A ^ 2) * (-1 / Real.sqrt (1 + A ^ 2)) = 1 := by
    field_simp [hpos.ne']
    nlinarith [hsq]
  rw [h1, Real.sqrt_one]

/-- `\mathbf{i}_{IM}` and `\mathbf{i}_Q` are orthogonal. -/
@[simp] theorem inner_coneTangentIM_coneTangentQ (A : ℝ) :
    ⟪coneTangentIM A, coneTangentQ⟫_ℝ = 0 := by
  unfold coneTangentIM coneTangentQ
  rw [inner_iqmPoint]
  ring

/-- `\mathbf{i}_{IM}` and `\mathbf{i}_{IQM}` are orthogonal. -/
@[simp] theorem inner_coneTangentIM_coneNormalIQM (A : ℝ) :
    ⟪coneTangentIM A, coneNormalIQM A⟫_ℝ = 0 := by
  unfold coneTangentIM coneNormalIQM
  rw [inner_iqmPoint]
  ring

/-- `\mathbf{i}_Q` and `\mathbf{i}_{IQM}` are orthogonal. -/
@[simp] theorem inner_coneTangentQ_coneNormalIQM (A : ℝ) :
    ⟪coneTangentQ, coneNormalIQM A⟫_ℝ = 0 := by
  unfold coneTangentQ coneNormalIQM
  rw [inner_iqmPoint]
  ring

/-- **Tangent-plane projection of antenna noise in I-Q-M space** (`(A.15)`, `(A.18)`):
for an antenna noise displacement `(B_k W_{||k}, B_k W_{\perp k}, B'_k W_{||k})`, its inner
product with `\mathbf{i}_{IM}` is
`(\frac{B_k}{\sqrt{1+A^2}} + \frac{B'_k A}{\sqrt{1+A^2}}) W_{||k}` and its inner product with
`\mathbf{i}_Q` is `B_k W_{\perp k}`. -/
theorem antennaNoise_tangent_coords (A B_k B'_k W_par W_perp : ℝ) :
    ⟪iqmPoint (B_k * W_par) (B_k * W_perp) (B'_k * W_par), coneTangentIM A⟫_ℝ =
      (B_k / Real.sqrt (1 + A ^ 2) + B'_k * A / Real.sqrt (1 + A ^ 2)) * W_par ∧
    ⟪iqmPoint (B_k * W_par) (B_k * W_perp) (B'_k * W_par), coneTangentQ⟫_ℝ =
      B_k * W_perp := by
  refine ⟨?_, ?_⟩
  · unfold coneTangentIM
    rw [inner_iqmPoint]
    ring
  · unfold coneTangentQ
    rw [inner_iqmPoint]
    ring

/-- Base-2 differential entropy `h_2(\mu) = h(\mu) / \ln 2` in bits, defined from the canonical
`InformationTheory.diffEntropy` carrier in `PaperLib.InformationTheory.Entropy.Differential`. -/
noncomputable def base2DiffEntropy (μ : Measure ℝ) : ℝ :=
  (diffEntropy μ).toReal / Real.log 2

/-- Closed-form base-2 differential entropy of a non-degenerate 1D real Gaussian
`\mathcal{N}(m, v)` (`v > 0`): `h_2(\mathcal{N}(m, v)) = \frac{1}{2} \log_2(2 \pi e v)`. -/
theorem base2DiffEntropy_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 < v) :
    base2DiffEntropy (gaussianReal m v.toNNReal) =
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * v) := by
  have hv_nn : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal v hv.le] at this
    exact hv.ne' this
  unfold base2DiffEntropy
  rw [diffEntropy_gaussianReal m hv_nn, EReal.toReal_coe, Real.coe_toNNReal v hv.le, Real.logb]
  ring

/-- Differential entropy `\mathcal{H}(\tilde{A}_{\tilde{X}, \tilde{W}})` of the cone-projected
input signal (`(A.11)`, `\eqref{equ:MIAxwED}`), represented via the two orthogonal 1D Gaussian
components of variances `(A^2 + 1)/2` and `1/2`. -/
noncomputable def coneSurfaceEntropy (A : ℝ) : ℝ :=
  base2DiffEntropy (gaussianReal 0 ((A ^ 2 + 1) / 2).toNNReal) +
    base2DiffEntropy (gaussianReal 0 (1 / 2 : ℝ).toNNReal)

/-- Exact closed-form evaluation of `\mathcal{H}(\tilde{A}_{\tilde{X}, \tilde{W}})` (`(A.11)`,
`\eqref{equ:MIAxwED}`):
`\mathcal{H}(\tilde{A}_{\tilde{X}, \tilde{W}}) = \frac{1}{\ln 2} + \log_2(\pi \sqrt{A^2 + 1})`. -/
theorem coneSurfaceEntropy_eq (A : ℝ) :
    coneSurfaceEntropy A = 1 / Real.log 2 + Real.logb 2 (Real.pi * Real.sqrt (A ^ 2 + 1)) := by
  have hv1 : 0 < (A ^ 2 + 1) / 2 := by positivity
  have hv2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hA1 : 0 < A ^ 2 + 1 := by positivity
  unfold coneSurfaceEntropy
  rw [base2DiffEntropy_gaussianReal 0 hv1, base2DiffEntropy_gaussianReal 0 hv2]
  have hprod :
      (2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2)) * (2 * Real.pi * Real.exp 1 * (1 / 2)) =
        (Real.pi * Real.sqrt (A ^ 2 + 1)) ^ 2 * Real.exp 1 ^ 2 := by
    have hsq : Real.sqrt (A ^ 2 + 1) ^ 2 = A ^ 2 + 1 := Real.sq_sqrt hA1.le
    calc
      (2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2)) * (2 * Real.pi * Real.exp 1 * (1 / 2))
        = Real.pi ^ 2 * (A ^ 2 + 1) * Real.exp 1 ^ 2 := by ring
      _ = (Real.pi * Real.sqrt (A ^ 2 + 1)) ^ 2 * Real.exp 1 ^ 2 := by
        rw [mul_pow, hsq]
  have hpos1 : 0 < 2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2) := by positivity
  have hpos2 : 0 < 2 * Real.pi * Real.exp 1 * (1 / 2) := by positivity
  have hpos_pi : 0 < Real.pi * Real.sqrt (A ^ 2 + 1) := by positivity
  calc
    (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2)) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * (1 / 2))
      = (1 / 2 : ℝ) * (Real.logb 2 (2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2)) +
          Real.logb 2 (2 * Real.pi * Real.exp 1 * (1 / 2))) := by ring
    _ = (1 / 2 : ℝ) *
          Real.logb 2 ((2 * Real.pi * Real.exp 1 * ((A ^ 2 + 1) / 2)) *
            (2 * Real.pi * Real.exp 1 * (1 / 2))) := by
        rw [← Real.logb_mul hpos1.ne' hpos2.ne']
    _ = (1 / 2 : ℝ) * Real.logb 2 ((Real.pi * Real.sqrt (A ^ 2 + 1)) ^ 2 * Real.exp 1 ^ 2) := by
        rw [hprod]
    _ = (1 / 2 : ℝ) *
          (Real.logb 2 ((Real.pi * Real.sqrt (A ^ 2 + 1)) ^ 2) +
            Real.logb 2 (Real.exp 1 ^ 2)) := by
        rw [Real.logb_mul (pow_ne_zero 2 hpos_pi.ne') (pow_ne_zero 2 (Real.exp_ne_zero 1))]
    _ = (1 / 2 : ℝ) *
          (2 * Real.logb 2 (Real.pi * Real.sqrt (A ^ 2 + 1)) + 2 * Real.logb 2 (Real.exp 1)) := by
        rw [Real.logb_pow, Real.logb_pow]
        norm_num
    _ = 1 / Real.log 2 + Real.logb 2 (Real.pi * Real.sqrt (A ^ 2 + 1)) := by
        simp only [Real.logb, Real.log_exp]
        ring

private lemma base2DiffEntropy_add_eq_relDiffEntropy_pi {v₀ v₁ : NNReal}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    base2DiffEntropy (gaussianReal 0 v₀) + base2DiffEntropy (gaussianReal 0 v₁) =
      (relDiffEntropy (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (Measure.pi fun i : Fin 2 ↦ gaussianReal 0 (![v₀, v₁] i))).toReal / Real.log 2 := by
  have hv : ∀ i : Fin 2, (![v₀, v₁] i) ≠ 0 := fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hpi := relDiffEntropy_pi_gaussianReal (fun _ : Fin 2 ↦ (0 : ℝ)) hv
  rw [hpi, EReal.toReal_coe, Fin.sum_univ_two]
  unfold base2DiffEntropy
  rw [diffEntropy_gaussianReal 0 hv₀, diffEntropy_gaussianReal 0 hv₁, EReal.toReal_coe,
    EReal.toReal_coe]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Joint 2D differential entropy identity for `coneSurfaceEntropy` (`(A.11)`,
`\eqref{equ:MIAxwED}`)**: `coneSurfaceEntropy A` equals the base-2 2D Lebesgue relative
differential entropy of the bivariate independent Gaussian distribution with variances
`(A^2 + 1)/2` and `1/2`, via `InformationTheory.relDiffEntropy_pi_gaussianReal`. -/
theorem coneSurfaceEntropy_eq_relDiffEntropy_pi (A : ℝ) :
    coneSurfaceEntropy A =
      (relDiffEntropy (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (Measure.pi fun i : Fin 2 ↦
          gaussianReal 0 (![((A ^ 2 + 1) / 2).toNNReal, (1 / 2 : ℝ).toNNReal] i))).toReal /
        Real.log 2 := by
  have hv₀ : ((A ^ 2 + 1) / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hv₁ : (1 / 2 : ℝ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by norm_num)).ne'
  exact base2DiffEntropy_add_eq_relDiffEntropy_pi hv₀ hv₁

/-- High-SNR conditional differential entropy
`\mathcal{H}(\tilde{A}_{\tilde{X}, \tilde{W}, \tilde{Z}, N} | \tilde{A}_{\tilde{X}})`
(`(A.19)–(A.20)`, `\eqref{equ:MIAxwznappED}`) on the 2D cone tangent plane `\mathcal{S}`
spanned by `(\mathbf{i}_{IM}, \mathbf{i}_Q)`. -/
noncomputable def tangentPlaneCondEntropy {K : ℕ} (σ_A σ_cov A : ℝ) (B B' : Fin K → ℝ)
    (C : ℝ) : ℝ :=
  base2DiffEntropy
      (gaussianReal 0 (((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal) +
    base2DiffEntropy
      (gaussianReal 0
        (((∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
          σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal)

/-- **Joint 2D differential entropy identity for `tangentPlaneCondEntropy` (`(A.19)–(A.20)`,
`\eqref{equ:MIAxwznappED}`)**: when the tangent-plane variances `V_Q, V_{IM}` are positive,
`tangentPlaneCondEntropy` equals the base-2 2D Lebesgue relative differential entropy of the
bivariate independent Gaussian distribution `N(0, V_Q/2) \otimes N(0, V_{IM}/2)`. -/
theorem tangentPlaneCondEntropy_eq_relDiffEntropy_pi {K : ℕ} {σ_A σ_cov A : ℝ}
    {B B' : Fin K → ℝ} {C : ℝ}
    (hvQ : 0 < (∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2)
    (hvIM :
      0 < (∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
        σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) :
    tangentPlaneCondEntropy σ_A σ_cov A B B' C =
      (relDiffEntropy (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (Measure.pi fun i : Fin 2 ↦
          gaussianReal 0
            (![(((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal,
              (((∑ k : Fin K,
                (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
                σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal] i))).toReal / Real.log 2 := by
  have hv₀ :
      (((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (half_pos hvQ)).ne'
  have hv₁ :
      (((∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
        σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (half_pos hvIM)).ne'
  exact base2DiffEntropy_add_eq_relDiffEntropy_pi hv₀ hv₁

/-- Exact closed-form evaluation of the tangent-plane conditional differential entropy (`(A.20)`,
`\eqref{equ:MIAxwznappED}`). -/
theorem tangentPlaneCondEntropy_eq {K : ℕ} {σ_A σ_cov A : ℝ} {B B' : Fin K → ℝ} {C : ℝ}
    (hvQ : 0 < (∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2)
    (hvIM :
      0 < (∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
        σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) :
    tangentPlaneCondEntropy σ_A σ_cov A B B' C =
      Real.logb 2 (Real.pi * Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 ((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) +
        (1 / 2 : ℝ) *
          Real.logb 2
            ((∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
              σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) := by
  set VQ : ℝ := (∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2
  set VIM : ℝ :=
    (∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
      σ_A ^ 2 + C ^ 2 * σ_cov ^ 2
  have hvQ2 : 0 < VQ / 2 := half_pos hvQ
  have hvIM2 : 0 < VIM / 2 := half_pos hvIM
  unfold tangentPlaneCondEntropy
  rw [base2DiffEntropy_gaussianReal 0 hvQ2, base2DiffEntropy_gaussianReal 0 hvIM2]
  have h1 : 2 * Real.pi * Real.exp 1 * (VQ / 2) = (Real.pi * Real.exp 1) * VQ := by ring
  have h2 : 2 * Real.pi * Real.exp 1 * (VIM / 2) = (Real.pi * Real.exp 1) * VIM := by ring
  have hpie : 0 < Real.pi * Real.exp 1 := by positivity
  rw [h1, h2, Real.logb_mul hpie.ne' hvQ.ne', Real.logb_mul hpie.ne' hvIM.ne']
  ring

/-- High-SNR approximated mutual information `\mathcal{I}(\tilde{X}; \tilde{R}_1, R_2)` of the
multi-antenna ED-CD splitting receiver (`Proposition 1`,
`\eqref{equ:MIendm}`, eq. (14)). -/
noncomputable def approxMI {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) : ℝ :=
  let A := paramA P σ_cov σ_rec hAbs ρ α β
  let B := paramB P hAbs α
  let C := paramC P hAbs ρ α
  let B' := paramB' P σ_cov σ_rec hAbs ρ α β
  (1 / 2 : ℝ) * Real.logb 2 (A ^ 2 + 1) -
    (1 / 2 : ℝ) * Real.logb 2 ((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) -
    (1 / 2 : ℝ) *
      Real.logb 2
        ((∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
          σ_A ^ 2 + C ^ 2 * σ_cov ^ 2)

theorem approxMI_def {K : ℕ} (P σ_A σ_cov σ_rec : ℝ) (hAbs ρ α β : Fin K → ℝ) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α β =
      (1 / 2 : ℝ) * Real.logb 2 (paramA P σ_cov σ_rec hAbs ρ α β ^ 2 + 1) -
        (1 / 2 : ℝ) *
          Real.logb 2
            ((∑ k : Fin K, paramB P hAbs α k ^ 2) * σ_A ^ 2 +
              paramC P hAbs ρ α ^ 2 * σ_cov ^ 2) -
        (1 / 2 : ℝ) *
          Real.logb 2
            ((∑ k : Fin K,
                (paramB P hAbs α k / Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2) +
                  paramB' P σ_cov σ_rec hAbs ρ α β k * paramA P σ_cov σ_rec hAbs ρ α β /
                    Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2)) ^ 2) *
                σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2) := by
  unfold approxMI
  dsimp only

/-- **Proposition 1 (`\label{proposition:prop3}`, `\eqref{equ:MIendm}`, Appendix A)**:
subtracting the tangent-plane conditional differential entropy `(A.20)` from the cone-surface
signal differential entropy `(A.11)` yields the exact high-SNR mutual information formula `(14)`. -/
theorem proposition1_approxMI_derivation {K : ℕ} {P σ_A σ_cov σ_rec : ℝ}
    {hAbs ρ α β : Fin K → ℝ}
    (hvQ :
      0 < (∑ k : Fin K, paramB P hAbs α k ^ 2) * σ_A ^ 2 +
        paramC P hAbs ρ α ^ 2 * σ_cov ^ 2)
    (hvIM :
      0 <
        (∑ k : Fin K,
          (paramB P hAbs α k / Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2) +
            paramB' P σ_cov σ_rec hAbs ρ α β k * paramA P σ_cov σ_rec hAbs ρ α β /
              Real.sqrt (1 + paramA P σ_cov σ_rec hAbs ρ α β ^ 2)) ^ 2) *
          σ_A ^ 2 + paramC P hAbs ρ α ^ 2 * σ_cov ^ 2) :
    coneSurfaceEntropy (paramA P σ_cov σ_rec hAbs ρ α β) -
      tangentPlaneCondEntropy σ_A σ_cov (paramA P σ_cov σ_rec hAbs ρ α β)
        (paramB P hAbs α) (paramB' P σ_cov σ_rec hAbs ρ α β) (paramC P hAbs ρ α) =
      approxMI P σ_A σ_cov σ_rec hAbs ρ α β := by
  set A := paramA P σ_cov σ_rec hAbs ρ α β
  have hA1 : 0 < A ^ 2 + 1 := by positivity
  rw [coneSurfaceEntropy_eq, tangentPlaneCondEntropy_eq hvQ hvIM]
  have h_log_surface :
      1 / Real.log 2 + Real.logb 2 (Real.pi * Real.sqrt (A ^ 2 + 1)) =
        Real.logb 2 (Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.logb 2 (A ^ 2 + 1) := by
    simp only [Real.logb]
    rw [Real.log_mul Real.pi_ne_zero (Real.sqrt_pos.mpr hA1).ne',
      Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero 1),
      Real.log_sqrt hA1.le, Real.log_exp]
    ring
  rw [h_log_surface]
  unfold approxMI
  dsimp only
  ring

/-- **Cone-surface Jacobian decomposition (`\eqref{equ:MIAxwED}`)**:
`\mathcal{H}(\tilde{A}_{\tilde{X}, \tilde{W}})` equals the base-2 differential entropy of the
complex Gaussian input `\tilde{X} \sim \mathcal{CN}(0, 1)` (two independent `\mathcal{N}(0, 1/2)`
components) plus the cone-surface area Jacobian term `\frac{1}{2}\log_2(A^2 + 1)`. -/
theorem coneSurfaceEntropy_eq_complexGaussian_add_half_log_jac (A : ℝ) :
    coneSurfaceEntropy A =
      2 * base2DiffEntropy (gaussianReal 0 (1 / 2 : ℝ).toNNReal) +
        (1 / 2 : ℝ) * Real.logb 2 (A ^ 2 + 1) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hA1 : 0 < A ^ 2 + 1 := by positivity
  rw [coneSurfaceEntropy_eq, base2DiffEntropy_gaussianReal 0 h12]
  have hmul_pi : 2 * Real.pi * Real.exp 1 * (1 / 2 : ℝ) = Real.pi * Real.exp 1 := by ring
  rw [hmul_pi]
  simp only [Real.logb]
  rw [Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero 1),
    Real.log_mul Real.pi_ne_zero (Real.sqrt_pos.mpr hA1).ne',
    Real.log_sqrt hA1.le, Real.log_exp]
  ring

/-- **Gaussian law of tangent-plane noise coordinates (`(A.17)–(A.19)`, `\eqref{equ:VarED}`)**:
given independent parallel/orthogonal antenna projections `W_{||k}, W_{\perp k} \sim \mathcal{N}(0,
\sigma_{\mathrm{A}}^2 / 2)` and independent processing noises `Z_1, Z_2 \sim \mathcal{N}(0,
C^2 \sigma_{\mathrm{cov}}^2 / 2)`, the `\mathbf{i}_Q` and `\mathbf{i}_{IM}` noise components on
the cone tangent plane `\mathcal{S}` follow zero-mean real Gaussian laws with variances matching the
diagonal entries of the covariance matrix `\mathcal{G}` (`\eqref{equ:VarED}`). -/
theorem hasLaw_tangentPlane_components {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {σ_A σ_cov A C : ℝ} {B B' : Fin K → ℝ}
    {W_par W_perp : Fin K → Ω → ℝ} {Z₁ Z₂ : Ω → ℝ}
    (h_ind_par : iIndepFun W_par μ) (h_meas_par : ∀ k, AEMeasurable (W_par k) μ)
    (h_law_par : ∀ k, HasLaw (W_par k) (gaussianReal 0 (σ_A ^ 2 / 2).toNNReal) μ)
    (h_ind_perp : iIndepFun W_perp μ) (h_meas_perp : ∀ k, AEMeasurable (W_perp k) μ)
    (h_law_perp : ∀ k, HasLaw (W_perp k) (gaussianReal 0 (σ_A ^ 2 / 2).toNNReal) μ)
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 (C ^ 2 * σ_cov ^ 2 / 2).toNNReal) μ)
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 (C ^ 2 * σ_cov ^ 2 / 2).toNNReal) μ)
    (h_ind_IM : IndepFun
      (fun ω ↦ ∑ k : Fin K, (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) *
        W_par k ω) Z₁ μ)
    (h_ind_Q : IndepFun (fun ω ↦ ∑ k : Fin K, B k * W_perp k ω) Z₂ μ) :
    HasLaw
        (fun ω ↦ ∑ k : Fin K, B k * W_perp k ω + Z₂ ω)
        (gaussianReal 0 (((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal)
        μ ∧
      HasLaw
        (fun ω ↦ ∑ k : Fin K,
          (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) * W_par k ω + Z₁ ω)
        (gaussianReal 0
          (((∑ k : Fin K,
            (B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)) ^ 2) *
            σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal) μ := by
  refine ⟨?_, ?_⟩
  · have hsum_Q := hasLaw_sum_mul_gaussianReal Finset.univ B (σ_A ^ 2 / 2).toNNReal
      h_ind_perp h_meas_perp fun k _ ↦ h_law_perp k
    have hadd_Q := gaussianReal_add_gaussianReal_of_indepFun h_ind_Q hsum_Q hZ₂
    have hvar_Q :
        NNReal.mk (∑ k : Fin K, B k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) *
            (σ_A ^ 2 / 2).toNNReal + (C ^ 2 * σ_cov ^ 2 / 2).toNNReal =
          (((∑ k : Fin K, B k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal := by
      ext
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      ring
    refine ⟨hsum_Q.aemeasurable.add hZ₂.aemeasurable, ?_⟩
    rw [zero_add, hvar_Q] at hadd_Q
    exact hadd_Q
  · let c : Fin K → ℝ :=
      fun k ↦ B k / Real.sqrt (1 + A ^ 2) + B' k * A / Real.sqrt (1 + A ^ 2)
    have hsum_IM := hasLaw_sum_mul_gaussianReal Finset.univ c (σ_A ^ 2 / 2).toNNReal
      h_ind_par h_meas_par fun k _ ↦ h_law_par k
    have hadd_IM := gaussianReal_add_gaussianReal_of_indepFun h_ind_IM hsum_IM hZ₁
    have hvar_IM :
        NNReal.mk (∑ k : Fin K, c k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) *
            (σ_A ^ 2 / 2).toNNReal + (C ^ 2 * σ_cov ^ 2 / 2).toNNReal =
          (((∑ k : Fin K, c k ^ 2) * σ_A ^ 2 + C ^ 2 * σ_cov ^ 2) / 2).toNNReal := by
      ext
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      ring
    refine ⟨hsum_IM.aemeasurable.add hZ₁.aemeasurable, ?_⟩
    rw [zero_add, hvar_IM] at hadd_IM
    exact hadd_IM

end Papers.arxiv_2303_04321
