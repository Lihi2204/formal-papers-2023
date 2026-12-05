module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhu Wang, Shuaishuai Guo, Yiqin Deng,
   Haixia Zhang, Yuguang Fang, "Privacy-Preserving Task-Oriented Semantic Communications Against
   Model Inversion Attacks", arXiv:2312.03252 (v1), https://arxiv.org/abs/2312.03252. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# System Model, Distortion Metrics, and IBAL Objectives

Formalization of the task-oriented semantic communication system model, model inversion attack
distortion metrics, Information Bottleneck (IB) objective, static IBAL objective, and
dynamic-channel IBAL-D objective from Section II and Section III.A–C of Wang, Guo, Deng, Zhang, and
Fang, *Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks*
(`arXiv:2312.03252v1`).

## Main declarations

- `Papers.arxiv_2312_03252.SemanticCommSystem`: encoder $T_\theta$, legitimate channel map,
  task-inference decoder $R_\phi$, adversary channel map, and model-inversion decoder $D_\gamma$.
- `Papers.arxiv_2312_03252.SatisfiesAvgPowerConstraint`: average transmit power constraint
  $\frac{1}{k} \sum_{i=1}^k \|z_i\|^2 \le 1$.
- `Papers.arxiv_2312_03252.mseLoss`, `Papers.arxiv_2312_03252.classificationAccuracy`,
  `Papers.arxiv_2312_03252.psnr`, `Papers.arxiv_2312_03252.ssim`: empirical reconstruction
  MSE, classification accuracy, peak signal-to-noise ratio, and structural similarity index.
- `Papers.arxiv_2312_03252.ibLoss`: Information Bottleneck objective
  $\mathcal{L}_{\mathrm{IB}} = -I(\hat{Z}; Y) + \beta I(\hat{Z}; S)$ defined via
  `InformationTheory.mutualInfo`.
- `Papers.arxiv_2312_03252.ibalObjective`, `Papers.arxiv_2312_03252.channelNoiseWeight`,
  `Papers.arxiv_2312_03252.ibaldObjective`: static IBAL objective, dynamic channel weight
  $(1 + \sigma^2)^{-1}$, and dynamic IBAL-D objective, with positivity, monotonicity, and
  intended-domain witnesses.

## Source correspondence

- `Main.tex` (`\label{eq_encoding}`–`\label{IBLoss}`, Eqs. (1)–(4)): `SemanticCommSystem`, `ibLoss`.
- `Main.tex` (`\label{adchannel}`–`\label{ssim}`, Eqs. (5)–(10)): `mseLoss`,
  `classificationAccuracy`, `psnr`, `ssim`.
- `Main.tex` (`\label{obj}`, Eq. (11); `\label{apc}`, Eq. (19); `\label{obj3}`, Eq. (20)):
  `ibalObjective`, `SatisfiesAvgPowerConstraint`, `channelNoiseWeight`, `ibaldObjective`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

/-! ### Task-oriented semantic communication system and power constraint -/

/-- A deterministic forward-pass model of a task-oriented semantic communication system with an
adversarial model-inversion decoder:
- `encoder : S → Z` ($T_\theta$) maps source data $s$ to channel symbols $z$;
- `legitChannel : Z → ZHat` models the legitimate physical channel $z \mapsto \hat{z}$;
- `inferenceDecoder : ZHat → YHat` ($R_\phi$) maps $\hat{z}$ to task predictions $\hat{y}$;
- `advChannel : Z → ZTilde` models the eavesdropper channel $z \mapsto \tilde{z}$;
- `advDecoder : ZTilde → S` ($D_\gamma$) attempts to reconstruct $s$ from $\tilde{z}$. -/
@[ext]
structure SemanticCommSystem (S Z ZHat YHat ZTilde : Type*) where
  /-- Transmitter joint source-channel encoder $T_\theta$. -/
  encoder : S → Z
  /-- Legitimate receiver channel realization $z \mapsto \hat{z}$. -/
  legitChannel : Z → ZHat
  /-- Receiver task-inference decoder $R_\phi$. -/
  inferenceDecoder : ZHat → YHat
  /-- Adversary channel realization $z \mapsto \tilde{z}$. -/
  advChannel : Z → ZTilde
  /-- Adversary model-inversion reconstruction decoder $D_\gamma$. -/
  advDecoder : ZTilde → S

section SystemOperations

variable {S Z ZHat YHat ZTilde : Type*} (sys : SemanticCommSystem S Z ZHat YHat ZTilde)

/-- Legitimate end-to-end task inference $\hat{y} = R_\phi(\mathrm{chan}(T_\theta(s)))$. -/
def SemanticCommSystem.infer (s : S) : YHat :=
  sys.inferenceDecoder (sys.legitChannel (sys.encoder s))

/-- Definitional unfolding of `SemanticCommSystem.infer`. -/
theorem SemanticCommSystem.infer_def (s : S) :
    sys.infer s = sys.inferenceDecoder (sys.legitChannel (sys.encoder s)) := rfl

/-- Adversarial model-inversion reconstruction
$\tilde{s} = D_\gamma(\mathrm{chan}_a(T_\theta(s)))$. -/
def SemanticCommSystem.reconstruct (s : S) : S :=
  sys.advDecoder (sys.advChannel (sys.encoder s))

/-- Definitional unfolding of `SemanticCommSystem.reconstruct`. -/
theorem SemanticCommSystem.reconstruct_def (s : S) :
    sys.reconstruct s = sys.advDecoder (sys.advChannel (sys.encoder s)) := rfl

end SystemOperations

/-- Average transmit power constraint $\frac{1}{k} \sum_{i=1}^k \|z_i\|^2 \le 1$ on a
$k$-dimensional complex symbol vector $z \in \mathbb{C}^k$ (`k > 0`). -/
def SatisfiesAvgPowerConstraint {k : ℕ} (z : EuclideanSpace ℂ (Fin k)) : Prop :=
  0 < k ∧ (∑ i : Fin k, ‖z.ofLp i‖ ^ 2) / (k : ℝ) ≤ 1

/-- Definitional characterization of `SatisfiesAvgPowerConstraint`. -/
@[simp, grind =]
theorem satisfiesAvgPowerConstraint_iff {k : ℕ} (z : EuclideanSpace ℂ (Fin k)) :
    SatisfiesAvgPowerConstraint z ↔ 0 < k ∧ (∑ i : Fin k, ‖z.ofLp i‖ ^ 2) / (k : ℝ) ≤ 1 :=
  Iff.rfl

/-- Equivalently, `SatisfiesAvgPowerConstraint z` holds iff `0 < k` and `‖z‖ ^ 2 ≤ k`. -/
theorem satisfiesAvgPowerConstraint_iff_norm_sq_le {k : ℕ} (z : EuclideanSpace ℂ (Fin k)) :
    SatisfiesAvgPowerConstraint z ↔ 0 < k ∧ ‖z‖ ^ 2 ≤ (k : ℝ) := by
  rw [satisfiesAvgPowerConstraint_iff, EuclideanSpace.norm_sq_eq]
  refine and_congr_right fun hk ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact div_le_one hk_pos

/-! ### Reconstruction distortion and image-quality metrics -/

/-- Empirical mean squared error $\mathcal{L}_{\mathrm{MSE}} = \frac{1}{M} \sum_{i=1}^M
\|s_i - \tilde{s}_i\|_2^2$ over $M$ sample pairs (`M > 0`; totalized to `0` at `M = 0`). -/
noncomputable def mseLoss {n : ℕ} (M : ℕ) (s sTilde : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin M, ‖s i - sTilde i‖ ^ 2) / (M : ℝ)

/-- Definitional unfolding of `mseLoss`. -/
theorem mseLoss_def {n : ℕ} (M : ℕ) (s sTilde : Fin M → EuclideanSpace ℝ (Fin n)) :
    mseLoss M s sTilde = (∑ i : Fin M, ‖s i - sTilde i‖ ^ 2) / (M : ℝ) := rfl

/-- Empirical MSE loss is always nonnegative. -/
theorem mseLoss_nonneg {n : ℕ} (M : ℕ) (s sTilde : Fin M → EuclideanSpace ℝ (Fin n)) :
    0 ≤ mseLoss M s sTilde :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)

/-- Empirical MSE loss vanishes when every sample is reconstructed identically. -/
@[simp, grind =]
theorem mseLoss_self {n : ℕ} (M : ℕ) (s : Fin M → EuclideanSpace ℝ (Fin n)) :
    mseLoss M s s = 0 := by
  simp [mseLoss_def]

/-- Classification accuracy $N_t / N_o$ (`N_o > 0`; totalized to `0` at `N_o = 0`). -/
noncomputable def classificationAccuracy (correct total : ℕ) : ℝ :=
  (correct : ℝ) / (total : ℝ)

/-- Classification accuracy lies in `[0, 1]` whenever `correct ≤ total`. -/
theorem classificationAccuracy_mem_Icc {correct total : ℕ} (h : correct ≤ total) :
    classificationAccuracy correct total ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos total with rfl | hpos
  · simp [classificationAccuracy]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr h)

/-- Peak signal-to-noise ratio $\mathrm{PSNR} = 10 \log_{10}(\mathrm{MaxValue}^2 / \mathrm{MSE})$
for positive pixel range `maxVal > 0` and positive distortion `mse > 0`. -/
noncomputable def psnr (maxVal mse : ℝ) : ℝ :=
  10 * Real.logb 10 (maxVal ^ 2 / mse)

/-- Definitional unfolding of `psnr`. -/
theorem psnr_def (maxVal mse : ℝ) :
    psnr maxVal mse = 10 * Real.logb 10 (maxVal ^ 2 / mse) := rfl

/-- Higher reconstruction distortion (`0 < mse₁ ≤ mse₂`) yields lower (or equal) PSNR when
`maxVal > 0`. -/
theorem psnr_antitone_mse {maxVal mse₁ mse₂ : ℝ} (hmax : 0 < maxVal)
    (hmse₁ : 0 < mse₁) (hle : mse₁ ≤ mse₂) :
    psnr maxVal mse₂ ≤ psnr maxVal mse₁ := by
  rw [psnr_def, psnr_def]
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpos1 : 0 < maxVal ^ 2 / mse₁ := div_pos (sq_pos_of_pos hmax) hmse₁
  have hpos2 : 0 < maxVal ^ 2 / mse₂ := div_pos (sq_pos_of_pos hmax) (hmse₁.trans_le hle)
  have hdiv : maxVal ^ 2 / mse₂ ≤ maxVal ^ 2 / mse₁ :=
    div_le_div_of_nonneg_left (sq_nonneg maxVal) hmse₁ hle
  exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb h10 hpos2 hpos1).mpr hdiv) (by norm_num)

/-- Structural similarity metric $\mathrm{SSIM}$ (Eq. (10)) combining luminance, contrast, and
structure terms with exponents `α₁, α₂, α₃` and stabilizing constants `c₁, c₂, c₃`. -/
noncomputable def ssim (μs μsTilde σs σsTilde cov α₁ α₂ α₃ c₁ c₂ c₃ : ℝ) : ℝ :=
  ((2 * μs * μsTilde + c₁) / (μs ^ 2 + μsTilde ^ 2 + c₁)) ^ α₁ +
    ((2 * σs * σsTilde + c₂) / (σs ^ 2 + σsTilde ^ 2 + c₂)) ^ α₂ +
    ((cov + c₃) / (σs * σsTilde + c₃)) ^ α₃

/-- For identical statistics (`μsTilde = μs`, `σsTilde = σs`, `cov = σs ^ 2`), unit exponents
`α₁ = α₂ = α₃ = 1`, and positive denominators, `ssim` equals `3`. -/
theorem ssim_self_unit_exponents {μs σs c₁ c₂ c₃ : ℝ}
    (h₁ : 2 * μs ^ 2 + c₁ ≠ 0) (h₂ : 2 * σs ^ 2 + c₂ ≠ 0) (h₃ : σs ^ 2 + c₃ ≠ 0) :
    ssim μs μs σs σs (σs ^ 2) 1 1 1 c₁ c₂ c₃ = 3 := by
  unfold ssim
  simp only [Real.rpow_one]
  have e₁ : (2 * μs * μs + c₁) / (μs ^ 2 + μs ^ 2 + c₁) = 1 := by
    rw [div_eq_one_iff_eq (by ring_nf at h₁ ⊢; exact h₁)]; ring
  have e₂ : (2 * σs * σs + c₂) / (σs ^ 2 + σs ^ 2 + c₂) = 1 := by
    rw [div_eq_one_iff_eq (by ring_nf at h₂ ⊢; exact h₂)]; ring
  have e₃ : (σs ^ 2 + c₃) / (σs * σs + c₃) = 1 := by
    rw [div_eq_one_iff_eq (by ring_nf at h₃ ⊢; exact h₃)]; ring
  rw [e₁, e₂, e₃]
  norm_num

/-! ### Information Bottleneck and IBAL / IBAL-D objectives -/

/-- Information Bottleneck objective
$\mathcal{L}_{\mathrm{IB}} = -I(\hat{Z}; Y) + \beta I(\hat{Z}; S)$ (Eq. (4)), evaluated on the
joint laws `ρZY` of $(\hat{Z}, Y)$ and `ρZS` of $(\hat{Z}, S)$ using
`InformationTheory.mutualInfo`. -/
noncomputable def ibLoss {𝒮 𝒴 𝒵 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] (β : ℝ) (ρZY : Measure (𝒵 × 𝒴)) (ρZS : Measure (𝒵 × 𝒮)) : ℝ :=
  -(InformationTheory.mutualInfo ρZY).toReal + β * (InformationTheory.mutualInfo ρZS).toReal

/-- Definitional unfolding of `ibLoss`. -/
theorem ibLoss_def {𝒮 𝒴 𝒵 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] (β : ℝ) (ρZY : Measure (𝒵 × 𝒴)) (ρZS : Measure (𝒵 × 𝒮)) :
    ibLoss β ρZY ρZS =
      -(InformationTheory.mutualInfo ρZY).toReal + β * (InformationTheory.mutualInfo ρZS).toReal :=
  rfl

/-- Static-channel IBAL privacy-utility objective
$\lambda \mathcal{L}_{\mathrm{IB}} - (1 - \lambda) \mathcal{L}_{\mathrm{MSE}}$ (Eq. (11)). -/
def ibalObjective (lam lIB lMSE : ℝ) : ℝ :=
  lam * lIB - (1 - lam) * lMSE

/-- Definitional unfolding of `ibalObjective`. -/
theorem ibalObjective_def (lam lIB lMSE : ℝ) :
    ibalObjective lam lIB lMSE = lam * lIB - (1 - lam) * lMSE := rfl

/-- Dynamic channel noise attenuation weight $w(\sigma^2) = \frac{1}{1 + \sigma^2}$ (Eq. (20)). -/
noncomputable def channelNoiseWeight (noiseVar : ℝ) : ℝ :=
  1 / (1 + noiseVar)

/-- Definitional unfolding of `channelNoiseWeight`. -/
theorem channelNoiseWeight_def (noiseVar : ℝ) :
    channelNoiseWeight noiseVar = 1 / (1 + noiseVar) := rfl

/-- For nonnegative noise variance `0 ≤ σ²`, `channelNoiseWeight σ²` lies in `(0, 1]`. -/
theorem channelNoiseWeight_mem_Ioc {noiseVar : ℝ} (h : 0 ≤ noiseVar) :
    channelNoiseWeight noiseVar ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [channelNoiseWeight_def, Set.mem_Ioc]
  exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- `channelNoiseWeight` is strictly decreasing in the channel noise variance `σ² ≥ 0`. -/
theorem channelNoiseWeight_strictAntiOn :
    StrictAntiOn channelNoiseWeight (Set.Ici (0 : ℝ)) := by
  intro σ₁ h₁ σ₂ h₂ hlt
  rw [channelNoiseWeight_def, channelNoiseWeight_def]
  exact one_div_lt_one_div_of_lt (by linarith [Set.mem_Ici.mp h₁]) (by linarith)

/-- Dynamic-channel IBAL-D objective
$\lambda \overline{\mathcal{L}}_{\mathrm{VIB}} - (1 - \lambda) \frac{1}{1 + \sigma^2}
\mathcal{L}_{\mathrm{MSE}}$ (Eq. (20)). -/
noncomputable def ibaldObjective (lam noiseVar lVIB lMSE : ℝ) : ℝ :=
  lam * lVIB - (1 - lam) * channelNoiseWeight noiseVar * lMSE

/-- Definitional unfolding of `ibaldObjective`. -/
theorem ibaldObjective_def (lam noiseVar lVIB lMSE : ℝ) :
    ibaldObjective lam noiseVar lVIB lMSE =
      lam * lVIB - (1 - lam) * channelNoiseWeight noiseVar * lMSE := rfl

/-- At zero noise variance `σ² = 0`, `ibaldObjective` coincides with `ibalObjective`. -/
@[simp, grind =]
theorem ibaldObjective_zero_noise (lam lVIB lMSE : ℝ) :
    ibaldObjective lam 0 lVIB lMSE = ibalObjective lam lVIB lMSE := by
  simp [ibaldObjective_def, ibalObjective_def, channelNoiseWeight_def]

/-! ### Intended-domain non-vacuity witness -/

/-- Concrete intended-domain witness of a semantic communication system on `Fin 2` real/complex
vectors satisfying the average transmit power constraint with nonzero MSE distortion. -/
theorem exists_semanticCommSystem_witness :
    ∃ (sys : SemanticCommSystem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))
      (s : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, SatisfiesAvgPowerConstraint (sys.encoder (s i))) ∧
        0 < mseLoss 2 s (fun i ↦ sys.reconstruct (s i)) := by
  let sys : SemanticCommSystem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
    { encoder := fun _ ↦ 0
      legitChannel := id
      inferenceDecoder := fun _ ↦ 0
      advChannel := id
      advDecoder := fun _ ↦ 0 }
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  refine ⟨sys, s, fun i ↦ ?_, ?_⟩
  · rw [satisfiesAvgPowerConstraint_iff]
    simp [sys]
  · rw [mseLoss_def]
    have hnorm : ∀ i : Fin 2, ‖s i - sys.reconstruct (s i)‖ ^ 2 = 1 := by
      intro i
      simp [s, sys, SemanticCommSystem.reconstruct_def, EuclideanSpace.norm_sq_eq]
    simp [hnorm]

end Papers.arxiv_2312_03252
