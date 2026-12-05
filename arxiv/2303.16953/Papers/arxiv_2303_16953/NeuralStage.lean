module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peijun Li, Ying Liang, Yuliang Wang, "A
   data-assisted two-stage method for the inverse random source problem", arXiv:2303.16953 (v1),
   https://arxiv.org/abs/2303.16953v1, DOI: https://doi.org/10.1137/23M1562561. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Convolution.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stage-Two Neural Network Architectures: U-Net and Pix2pix Conditional GAN

This module formalizes the convolutional neural network models of Sections 4.3 and 4.4 of
Peijun Li, Ying Liang, and Yuliang Wang, *A data-assisted two-stage method for the inverse random
source problem* (`arXiv:2303.16953v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16953.conv2d`,
  `Papers.arxiv_2303_16953.conv2d_row_singleChannel_eq_affineConvolution`,
  `Papers.arxiv_2303_16953.zeroPad2dAsym`, `Papers.arxiv_2303_16953.zeroPad2d`: multi-channel
  2D valid convolution bridged to `TauCeti.Neuromanifold.affineConvolution` and spatial padding.
- `Papers.arxiv_2303_16953.batchNorm`, `Papers.arxiv_2303_16953.batchNorm2d`,
  `Papers.arxiv_2303_16953.batchNorm_standardized`, `Papers.arxiv_2303_16953.reluMap`,
  `Papers.arxiv_2303_16953.relu2d`, `Papers.arxiv_2303_16953.upsampleNearest2x`,
  `Papers.arxiv_2303_16953.channelConcat`: Ioffe–Szegedy batch normalization, ReLU activation
  bridged to `TauCeti.Neuromanifold.reluActivation` and `NeuralNetwork.relu`, `2×` spatial
  upsampling, and skip-connection channel concatenation.
- `Papers.arxiv_2303_16953.ConvBnBlock`, `Papers.arxiv_2303_16953.UNetNetwork`,
  `Papers.arxiv_2303_16953.UNetNetwork.eval`: six-stage contracting (`1 → 64 → 128 → 256 → 512 →
  512 → 512`) and six-stage expansive (`512 → 512 → 512 → 256 → 128 → 64 → 1`) U-Net architecture
  with `4 × 4` kernels and five encoder-to-decoder skip concatenations (`512, 512, 256, 128, 64`).
- `Papers.arxiv_2303_16953.matrixL1Norm`, `Papers.arxiv_2303_16953.expectedL1Loss`,
  `Papers.arxiv_2303_16953.empiricalBatchL1Loss`: entrywise matrix `L¹` norm, population `L¹`
  training objective, and finite-batch empirical `L¹` loss.
- `Papers.arxiv_2303_16953.PatchGANDiscriminator`, `Papers.arxiv_2303_16953.cganLoss`,
  `Papers.arxiv_2303_16953.pix2pixLoss`,
  `Papers.arxiv_2303_16953.goodfellow_optimal_discriminator_maximizes`,
  `Papers.arxiv_2303_16953.IsPix2pixMinimaxSolution`,
  `Papers.arxiv_2303_16953.exists_pix2pix_minimax_solution`: PatchGAN conditional discriminator,
  binary cross-entropy cGAN and pix2pix objectives, Goodfellow's optimal discriminator `p/(p+q)`,
  minimax optimality, and global saddle-point instantiation on `UNetNetwork` and
  `PatchGANDiscriminator`.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 4.3 (U-Net based network, lines 530–550, and Figure 2 ):
    - Contracting `Conv + BatchNorm + ReLU` path, expansive `Up-Conv + BatchNorm + ReLU` path, and
      all five skip connections (`512, 512, 256, 128, 64` in `figure/Unet_0211.pdf`): `conv2d`,
      `batchNorm2d`, `relu2d`, `upsampleNearest2x`, `channelConcat`, `ConvBnBlock`,
      `convBnReluBlock`, `upConvBnReluBlock`, `unetEncoderChannels`, `unetDecoderChannels`,
      `unetSkipChannels`, `UNetNetwork`, `UNetNetwork.eval`.
    - Population and batch `L¹` training loss `ℒ_{L¹}(χ) = 𝔼(‖Y - χ(X; θ)‖_{L¹})` (lines 534–539):
      `matrixL1Norm`, `expectedL1Loss`, `expectedL1Loss_eq_zero_iff`, `empiricalBatchL1Loss`.
  - Section 4.4 (Pix2pix neural network, lines 552–586, and Figure 3 ):
    - Generator `G` and PatchGAN `(0, 1)`-valued discriminator `D` (lines 556–557, 577):
      `PatchGANDiscriminator`, `PatchGANDiscriminator.eval`, `PatchGANDiscriminator.eval_mem_Ioo`.
    - Adversarial loss `ℒ_{cGAN}`, reconstruction loss `ℒ_{L¹}`, total loss
      `ℒ = ℒ_{cGAN} + λ ℒ_{L¹}`, and minimax training `arg min_{θ_G} max_{θ_D} ℒ(G, D)`
      (lines 558–575): `cganLoss`, `pix2pixLoss`, `goodfellow_optimal_discriminator_maximizes`,
      `cganLoss_le_uniformHalf_of_ae_eq`, `IsPix2pixMinimaxSolution`,
      `exists_pix2pix_minimax_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16953

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Convolutional Building Blocks, Batch Normalization, ReLU, and U-Net Architecture -/

/-- Multi-channel 2D valid convolution on `Fin cIn → Fin hIn → Fin wIn → ℝ` with kernel
`Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ`, bias `Fin cOut → ℝ`, and stride `s`. -/
def conv2d {cIn cOut hIn wIn hOut wOut kH kW s : ℕ} (hH : hIn = s * (hOut - 1) + kH)
    (hW : wIn = s * (wOut - 1) + kW) (kernel : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ)
    (bias : Fin cOut → ℝ) (x : Fin cIn → Fin hIn → Fin wIn → ℝ) :
    Fin cOut → Fin hOut → Fin wOut → ℝ := fun co oh ow ↦
  (∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
    kernel co ci kh kw * x ci (TauCeti.Neuromanifold.convolutionIndex hH oh kh)
      (TauCeti.Neuromanifold.convolutionIndex hW ow kw)) + bias co

/-- Definitional expansion of `conv2d`. -/
theorem conv2d_def {cIn cOut hIn wIn hOut wOut kH kW s : ℕ} (hH : hIn = s * (hOut - 1) + kH)
    (hW : wIn = s * (wOut - 1) + kW) (kernel : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ)
    (bias : Fin cOut → ℝ) (x : Fin cIn → Fin hIn → Fin wIn → ℝ) :
    conv2d hH hW kernel bias x = fun co oh ow ↦ (∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
      kernel co ci kh kw * x ci (TauCeti.Neuromanifold.convolutionIndex hH oh kh)
        (TauCeti.Neuromanifold.convolutionIndex hW ow kw)) + bias co := by rfl

/-- Pointwise evaluation of `conv2d`. -/
@[simp, grind =]
theorem conv2d_apply {cIn cOut hIn wIn hOut wOut kH kW s : ℕ} (hH : hIn = s * (hOut - 1) + kH)
    (hW : wIn = s * (wOut - 1) + kW) (kernel : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ)
    (bias : Fin cOut → ℝ) (x : Fin cIn → Fin hIn → Fin wIn → ℝ)
    (co : Fin cOut) (oh : Fin hOut) (ow : Fin wOut) :
    conv2d hH hW kernel bias x co oh ow = (∑ ci : Fin cIn, ∑ kh : Fin kH, ∑ kw : Fin kW,
      kernel co ci kh kw * x ci (TauCeti.Neuromanifold.convolutionIndex hH oh kh)
        (TauCeti.Neuromanifold.convolutionIndex hW ow kw)) + bias co := by rfl

/-- Zero-kernel `conv2d` reduces identically to the channel bias. -/
theorem conv2d_zero_kernel {cIn cOut hIn wIn hOut wOut kH kW s : ℕ}
    (hH : hIn = s * (hOut - 1) + kH) (hW : wIn = s * (wOut - 1) + kW)
    (bias : Fin cOut → ℝ) (x : Fin cIn → Fin hIn → Fin wIn → ℝ) :
    conv2d hH hW 0 bias x = fun co _ _ ↦ bias co := by
  ext co oh ow; simp

/-- Algebraic bridge between `conv2d` on a single-channel single-row tensor and
`TauCeti.Neuromanifold.affineConvolution`. -/
theorem conv2d_row_singleChannel_eq_affineConvolution {wIn wOut kW s : ℕ}
    (hH : (1 : ℕ) = s * (1 - 1) + 1) (hW : wIn = s * (wOut - 1) + kW)
    (kernel : Fin 1 → Fin 1 → Fin 1 → Fin kW → ℝ) (bias : Fin 1 → ℝ)
    (x : Fin 1 → Fin 1 → Fin wIn → ℝ) (ow : Fin wOut) :
    conv2d hH hW kernel bias x 0 0 ow =
      TauCeti.Neuromanifold.affineConvolution hW (kernel 0 0 0, bias 0) (x 0 0) ow := by
  rw [conv2d_apply, TauCeti.Neuromanifold.affineConvolution_apply]
  simp only [Fin.sum_univ_one]
  rw [Subsingleton.elim (TauCeti.Neuromanifold.convolutionIndex hH (0 : Fin 1) (0 : Fin 1)) 0]

/-- Asymmetric zero-padding of a multi-channel 2D feature map `Fin c → Fin h → Fin w → ℝ`. -/
def zeroPad2dAsym {c h w : ℕ} (pTop pBottom pLeft pRight : ℕ) (x : Fin c → Fin h → Fin w → ℝ) :
    Fin c → Fin (pTop + h + pBottom) → Fin (pLeft + w + pRight) → ℝ := fun ch i j ↦
  if hi : pTop ≤ i.val ∧ i.val < pTop + h then
    if hj : pLeft ≤ j.val ∧ j.val < pLeft + w then
      x ch ⟨i.val - pTop, Nat.sub_lt_left_of_lt_add hi.1 hi.2⟩
        ⟨j.val - pLeft, Nat.sub_lt_left_of_lt_add hj.1 hj.2⟩
    else 0
  else 0

/-- Definitional expansion of `zeroPad2dAsym`. -/
theorem zeroPad2dAsym_def {c h w : ℕ} (pTop pBottom pLeft pRight : ℕ)
    (x : Fin c → Fin h → Fin w → ℝ) : zeroPad2dAsym pTop pBottom pLeft pRight x = fun ch i j ↦
      if hi : pTop ≤ i.val ∧ i.val < pTop + h then
        if hj : pLeft ≤ j.val ∧ j.val < pLeft + w then
          x ch ⟨i.val - pTop, Nat.sub_lt_left_of_lt_add hi.1 hi.2⟩
            ⟨j.val - pLeft, Nat.sub_lt_left_of_lt_add hj.1 hj.2⟩
        else 0
      else 0 := by rfl

/-- Interior evaluation of `zeroPad2dAsym` at shifted coordinates `(pTop + i, pLeft + j)`. -/
@[simp, grind =]
theorem zeroPad2dAsym_interior {c h w : ℕ} (pTop pBottom pLeft pRight : ℕ)
    (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) (i : Fin h) (j : Fin w) :
    zeroPad2dAsym pTop pBottom pLeft pRight x ch
        ⟨pTop + i.val, by omega⟩ ⟨pLeft + j.val, by omega⟩ = x ch i j := by
  rw [zeroPad2dAsym_def]; dsimp only; split_ifs with hi hj
  · congr 1 <;> ext <;> simp
  · exact False.elim (hj ⟨Nat.le_add_right _ _, by omega⟩)
  · exact False.elim (hi ⟨Nat.le_add_right _ _, by omega⟩)

/-- Symmetric zero-padding of a multi-channel 2D feature map by `pad` pixels on all four sides. -/
def zeroPad2d {c h w : ℕ} (pad : ℕ) (x : Fin c → Fin h → Fin w → ℝ) :
    Fin c → Fin (pad + h + pad) → Fin (pad + w + pad) → ℝ := zeroPad2dAsym pad pad pad pad x

/-- Definitional expansion of `zeroPad2d`. -/
theorem zeroPad2d_def {c h w : ℕ} (pad : ℕ) (x : Fin c → Fin h → Fin w → ℝ) :
    zeroPad2d pad x = zeroPad2dAsym pad pad pad pad x := by rfl

/-- Interior evaluation of `zeroPad2d`. -/
@[simp, grind =]
theorem zeroPad2d_interior {c h w : ℕ} (pad : ℕ) (x : Fin c → Fin h → Fin w → ℝ)
    (ch : Fin c) (i : Fin h) (j : Fin w) :
    zeroPad2d pad x ch ⟨pad + i.val, by omega⟩ ⟨pad + j.val, by omega⟩ = x ch i j :=
  zeroPad2dAsym_interior pad pad pad pad x ch i j

/-- Scalar Ioffe–Szegedy batch normalization `γ * ((x - μ) / √(σ² + ε)) + β`. -/
noncomputable def batchNorm (eps mean var gamma beta x : ℝ) : ℝ :=
  gamma * ((x - mean) / Real.sqrt (var + eps)) + beta

/-- Definitional expansion of `batchNorm`. -/
theorem batchNorm_def : batchNorm = fun eps mean var gamma beta x ↦
    gamma * ((x - mean) / Real.sqrt (var + eps)) + beta := by rfl

/-- Pointwise evaluation of `batchNorm`. -/
@[simp, grind =]
theorem batchNorm_apply (eps mean var gamma beta x : ℝ) :
    batchNorm eps mean var gamma beta x =
      gamma * ((x - mean) / Real.sqrt (var + eps)) + beta := by rfl

/-- Batch normalization maps `x = mean` to `β`. -/
theorem batchNorm_mean (eps mean var gamma beta : ℝ) :
    batchNorm eps mean var gamma beta mean = beta := by simp

/-- Empirical spatial mean of channel `ch` across an `h × w` feature map. -/
noncomputable def channelSpatialMean {c h w : ℕ}
    (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) : ℝ :=
  (∑ i : Fin h, ∑ j : Fin w, x ch i j) / ((h * w : ℕ) : ℝ)

/-- Definitional expansion of `channelSpatialMean`. -/
theorem channelSpatialMean_def {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) :
    channelSpatialMean x ch = (∑ i : Fin h, ∑ j : Fin w, x ch i j) / ((h * w : ℕ) : ℝ) := by rfl

/-- Empirical spatial variance of channel `ch` across an `h × w` feature map. -/
noncomputable def channelSpatialVar {c h w : ℕ}
    (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) : ℝ :=
  (∑ i : Fin h, ∑ j : Fin w, (x ch i j - channelSpatialMean x ch) ^ 2) / ((h * w : ℕ) : ℝ)

/-- Definitional expansion of `channelSpatialVar`. -/
theorem channelSpatialVar_def {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) :
    channelSpatialVar x ch =
      (∑ i : Fin h, ∑ j : Fin w, (x ch i j - channelSpatialMean x ch) ^ 2) /
        ((h * w : ℕ) : ℝ) := by rfl

/-- Empirical spatial variance is always nonnegative. -/
theorem channelSpatialVar_nonneg {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) :
    0 ≤ channelSpatialVar x ch :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Channel-wise 2D batch normalization applying per-channel statistics and affine parameters. -/
noncomputable def batchNorm2d {c h w : ℕ} (eps : ℝ) (mean var gamma beta : Fin c → ℝ)
    (x : Fin c → Fin h → Fin w → ℝ) : Fin c → Fin h → Fin w → ℝ :=
  fun ch i j ↦ batchNorm eps (mean ch) (var ch) (gamma ch) (beta ch) (x ch i j)

/-- Definitional expansion of `batchNorm2d`. -/
theorem batchNorm2d_def {c h w : ℕ} (eps : ℝ) (mean var gamma beta : Fin c → ℝ)
    (x : Fin c → Fin h → Fin w → ℝ) : batchNorm2d eps mean var gamma beta x = fun ch i j ↦
      batchNorm eps (mean ch) (var ch) (gamma ch) (beta ch) (x ch i j) := by rfl

/-- Pointwise evaluation of `batchNorm2d`. -/
@[simp, grind =]
theorem batchNorm2d_apply {c h w : ℕ} (eps : ℝ) (mean var gamma beta : Fin c → ℝ)
    (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) (i : Fin h) (j : Fin w) :
    batchNorm2d eps mean var gamma beta x ch i j =
      batchNorm eps (mean ch) (var ch) (gamma ch) (beta ch) (x ch i j) := by rfl

/-- Empirical standardization of `batchNorm`: when `0 < eps`, `0 < h`, `0 < w`, `γ = 1`, and
`β = 0`, the normalized channel has zero mean and variance `σ² / (σ² + ε) ≤ 1`. -/
theorem batchNorm_standardized {c h w : ℕ} (hh : 0 < h) (hw : 0 < w)
    {eps : ℝ} (heps : 0 < eps) (x : Fin c → Fin h → Fin w → ℝ) (ch : Fin c) :
    let μ := channelSpatialMean x ch; let σ2 := channelSpatialVar x ch
    let y : Fin c → Fin h → Fin w → ℝ := fun c' i j ↦ batchNorm eps μ σ2 1 0 (x c' i j)
    channelSpatialMean y ch = 0 ∧
      channelSpatialVar y ch = σ2 / (σ2 + eps) ∧ channelSpatialVar y ch ≤ 1 := by
  intro μ σ2 y
  have hhw_ne : ((h * w : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hh hw)).ne'
  have hden_pos : 0 < σ2 + eps := by linarith [channelSpatialVar_nonneg x ch]
  have hsum_zero : ∑ i : Fin h, ∑ j : Fin w, (x ch i j - μ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hμ : ((h : ℝ) * ((w : ℝ) * μ)) = ∑ i : Fin h, ∑ j : Fin w, x ch i j := by
      dsimp [μ, channelSpatialMean]; rw [Nat.cast_mul]; field_simp [hhw_ne]
    linarith
  have hy_mean : channelSpatialMean y ch = 0 := by
    unfold channelSpatialMean
    have heq : (∑ i : Fin h, ∑ j : Fin w, y ch i j) =
        (∑ i : Fin h, ∑ j : Fin w, (x ch i j - μ)) / Real.sqrt (σ2 + eps) := by
      simp only [y, batchNorm_apply, one_mul, add_zero, Finset.sum_div]
    rw [heq, hsum_zero, zero_div, zero_div]
  have hvar_eq : channelSpatialVar y ch = σ2 / (σ2 + eps) := by
    unfold channelSpatialVar; rw [hy_mean]
    have hterm : ∀ (i : Fin h) (j : Fin w),
        (y ch i j - 0) ^ 2 = (x ch i j - μ) ^ 2 / (σ2 + eps) := fun i j ↦ by
      simp only [y, batchNorm_apply, one_mul, add_zero, sub_zero, div_pow,
        Real.sq_sqrt hden_pos.le]
    simp_rw [hterm, ← Finset.sum_div]; rw [div_div, mul_comm (σ2 + eps), ← div_div]; rfl
  exact ⟨hy_mean, hvar_eq, hvar_eq ▸ (div_le_one hden_pos).mpr (by linarith)⟩

/-- Pointwise ReLU activation via `TauCeti.Neuromanifold.reluActivation`. -/
def reluMap {ι : Type*} : (ι → ℝ) → (ι → ℝ) :=
  TauCeti.Neuromanifold.reluActivation (PUnit.unit : PUnit.{0})

/-- Definitional expansion of `reluMap`. -/
theorem reluMap_def {ι : Type*} : (reluMap : (ι → ℝ) → (ι → ℝ)) =
    TauCeti.Neuromanifold.reluActivation (PUnit.unit : PUnit.{0}) := by rfl

/-- Pointwise evaluation of `reluMap`, matching `NeuralNetwork.relu`. -/
@[simp, grind =]
theorem reluMap_apply {ι : Type*} (x : ι → ℝ) (i : ι) : reluMap x i = max 0 (x i) :=
  TauCeti.Neuromanifold.reluActivation_apply (PUnit.unit : PUnit.{0}) x i

/-- Equivalence between `reluMap x i` and `NeuralNetwork.relu (x i)`. -/
theorem reluMap_apply_eq_neuralNetwork_relu {ι : Type*} (x : ι → ℝ) (i : ι) :
    reluMap x i = NeuralNetwork.relu (x i) := by
  rw [reluMap_apply, NeuralNetwork.relu_def, max_comm]

/-- Pointwise ReLU activation on a multi-channel 2D tensor `Fin c → Fin h → Fin w → ℝ`. -/
def relu2d {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) : Fin c → Fin h → Fin w → ℝ :=
  fun ch i j ↦ reluMap (x ch i) j

/-- Definitional expansion of `relu2d`. -/
theorem relu2d_def {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) :
    relu2d x = fun ch i j ↦ reluMap (x ch i) j := by rfl

/-- Pointwise evaluation of `relu2d`. -/
@[simp, grind =]
theorem relu2d_apply {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ)
    (ch : Fin c) (i : Fin h) (j : Fin w) : relu2d x ch i j = max 0 (x ch i j) := by
  simp [relu2d_def]

/-- Nearest-neighbor `2×` spatial upsampling of a multi-channel feature map. -/
def upsampleNearest2x {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) :
    Fin c → Fin (2 * h) → Fin (2 * w) → ℝ := fun ch i j ↦
  x ch ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩

/-- Definitional expansion of `upsampleNearest2x`. -/
theorem upsampleNearest2x_def {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ) :
    upsampleNearest2x x = fun ch i j ↦ x ch ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
      ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ := by rfl

/-- Pointwise evaluation of `upsampleNearest2x`. -/
@[simp, grind =]
theorem upsampleNearest2x_apply {c h w : ℕ} (x : Fin c → Fin h → Fin w → ℝ)
    (ch : Fin c) (i : Fin (2 * h)) (j : Fin (2 * w)) :
    upsampleNearest2x x ch i j = x ch ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
      ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ := by rfl

/-- Channel-wise concatenation of two multi-channel 2D feature maps. -/
def channelConcat {c₁ c₂ h w : ℕ}
    (x₁ : Fin c₁ → Fin h → Fin w → ℝ) (x₂ : Fin c₂ → Fin h → Fin w → ℝ) :
    Fin (c₁ + c₂) → Fin h → Fin w → ℝ := fun ch i j ↦
  if hlt : ch.val < c₁ then x₁ ⟨ch.val, hlt⟩ i j
  else x₂ ⟨ch.val - c₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) ch.isLt⟩ i j

/-- Definitional expansion of `channelConcat`. -/
theorem channelConcat_def {c₁ c₂ h w : ℕ}
    (x₁ : Fin c₁ → Fin h → Fin w → ℝ) (x₂ : Fin c₂ → Fin h → Fin w → ℝ) :
    channelConcat x₁ x₂ = fun ch i j ↦
      if hlt : ch.val < c₁ then x₁ ⟨ch.val, hlt⟩ i j
      else x₂ ⟨ch.val - c₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) ch.isLt⟩ i j := by
  rfl

/-- Evaluation of `channelConcat` on the first `c₁` channels. -/
@[simp, grind =]
theorem channelConcat_castAdd {c₁ c₂ h w : ℕ}
    (x₁ : Fin c₁ → Fin h → Fin w → ℝ) (x₂ : Fin c₂ → Fin h → Fin w → ℝ)
    (ch : Fin c₁) (i : Fin h) (j : Fin w) :
    channelConcat x₁ x₂ (Fin.castAdd c₂ ch) i j = x₁ ch i j := by
  rw [channelConcat_def]; dsimp only; split_ifs with hlt
  · rfl
  · exact False.elim (hlt ch.isLt)

/-- Evaluation of `channelConcat` on the trailing `c₂` skip-connection channels. -/
@[simp, grind =]
theorem channelConcat_natAdd {c₁ c₂ h w : ℕ}
    (x₁ : Fin c₁ → Fin h → Fin w → ℝ) (x₂ : Fin c₂ → Fin h → Fin w → ℝ)
    (ch : Fin c₂) (i : Fin h) (j : Fin w) :
    channelConcat x₁ x₂ (Fin.natAdd c₁ ch) i j = x₂ ch i j := by
  rw [channelConcat_def]; dsimp only; split_ifs with hlt
  · exact False.elim (Nat.not_lt.mpr (Nat.le_add_right c₁ ch.val) hlt)
  · congr 1; ext; simp

/-- Learnable weights of a convolutional + batch-normalization block (`Conv + BN + ReLU` or
`Up-Conv + BN + ReLU`) with `cIn` input channels, `cOut` output channels, and `kH × kW` kernel. -/
structure ConvBnBlock (cIn cOut kH kW : ℕ) : Type where
  /-- Convolutional filter weights `(cOut, cIn, kH, kW)`. -/
  kernel : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ
  /-- Convolutional channel biases `cOut`. -/
  bias : Fin cOut → ℝ
  /-- Batch-normalization channel means `cOut`. -/
  bnMean : Fin cOut → ℝ
  /-- Batch-normalization channel variances `cOut`. -/
  bnVar : Fin cOut → ℝ
  /-- Batch-normalization channel scale weights `γ`. -/
  bnGamma : Fin cOut → ℝ
  /-- Batch-normalization channel shift weights `β`. -/
  bnBeta : Fin cOut → ℝ
  /-- Batch-normalization numerical stability constant `ε > 0`. -/
  bnEps : ℝ

/-- Contracting U-Net layer `Conv + BN + ReLU` (`2m → m`). -/
noncomputable def convBnReluBlock {cIn cOut m : ℕ} (hm : 1 ≤ m)
    (blk : ConvBnBlock cIn cOut 4 4) (x : Fin cIn → Fin (2 * m) → Fin (2 * m) → ℝ) :
    Fin cOut → Fin m → Fin m → ℝ :=
  have hdim : 1 + 2 * m + 1 = 2 * (m - 1) + 4 := by omega
  relu2d (batchNorm2d blk.bnEps blk.bnMean blk.bnVar blk.bnGamma blk.bnBeta
    (conv2d hdim hdim blk.kernel blk.bias (zeroPad2d 1 x)))

/-- Definitional expansion of `convBnReluBlock`. -/
theorem convBnReluBlock_def {cIn cOut m : ℕ} (hm : 1 ≤ m)
    (blk : ConvBnBlock cIn cOut 4 4) (x : Fin cIn → Fin (2 * m) → Fin (2 * m) → ℝ) :
    convBnReluBlock hm blk x =
      relu2d (batchNorm2d blk.bnEps blk.bnMean blk.bnVar blk.bnGamma blk.bnBeta
        (conv2d (by omega : 1 + 2 * m + 1 = 2 * (m - 1) + 4)
          (by omega : 1 + 2 * m + 1 = 2 * (m - 1) + 4) blk.kernel blk.bias (zeroPad2d 1 x))) := by
  rfl

/-- Expansive U-Net layer `Up-Conv + BN + ReLU` (`m → 2m`). -/
noncomputable def upConvBnReluBlock {cIn cOut m : ℕ} (hm : 1 ≤ m)
    (blk : ConvBnBlock cIn cOut 4 4) (x : Fin cIn → Fin m → Fin m → ℝ) :
    Fin cOut → Fin (2 * m) → Fin (2 * m) → ℝ :=
  have hdim : 1 + 2 * m + 2 = 1 * (2 * m - 1) + 4 := by omega
  relu2d (batchNorm2d blk.bnEps blk.bnMean blk.bnVar blk.bnGamma blk.bnBeta
    (conv2d hdim hdim blk.kernel blk.bias (zeroPad2dAsym 1 2 1 2 (upsampleNearest2x x))))

/-- Definitional expansion of `upConvBnReluBlock`. -/
theorem upConvBnReluBlock_def {cIn cOut m : ℕ} (hm : 1 ≤ m)
    (blk : ConvBnBlock cIn cOut 4 4) (x : Fin cIn → Fin m → Fin m → ℝ) :
    upConvBnReluBlock hm blk x =
      relu2d (batchNorm2d blk.bnEps blk.bnMean blk.bnVar blk.bnGamma blk.bnBeta
        (conv2d (by omega : 1 + 2 * m + 2 = 1 * (2 * m - 1) + 4)
          (by omega : 1 + 2 * m + 2 = 1 * (2 * m - 1) + 4)
          blk.kernel blk.bias (zeroPad2dAsym 1 2 1 2 (upsampleNearest2x x)))) := by rfl

/-- Embed an `n × n` real matrix as a single-channel 2D tensor `Fin 1 → Fin n → Fin n → ℝ`. -/
def matrixToTensor1 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Fin 1 → Fin n → Fin n → ℝ := fun _ i j ↦ X i j

/-- Definitional expansion of `matrixToTensor1`. -/
theorem matrixToTensor1_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    matrixToTensor1 X = fun _ i j ↦ X i j := by rfl

/-- Pointwise evaluation of `matrixToTensor1`. -/
@[simp, grind =]
theorem matrixToTensor1_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (ch : Fin 1) (i j : Fin n) : matrixToTensor1 X ch i j = X i j := by rfl

/-- Extract an `n × n` real matrix from a single-channel 2D tensor. -/
def tensor1ToMatrix {n : ℕ} (T : Fin 1 → Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ T 0 i j

/-- Definitional expansion of `tensor1ToMatrix`. -/
theorem tensor1ToMatrix_def {n : ℕ} (T : Fin 1 → Fin n → Fin n → ℝ) :
    tensor1ToMatrix T = Matrix.of fun i j ↦ T 0 i j := by rfl

/-- Pointwise evaluation of `tensor1ToMatrix`. -/
@[simp, grind =]
theorem tensor1ToMatrix_apply {n : ℕ} (T : Fin 1 → Fin n → Fin n → ℝ) (i j : Fin n) :
    tensor1ToMatrix T i j = T 0 i j := by rfl

/-- Convolutional kernel side length (`4 × 4`) used in the stage-two U-Net. -/
def unetKernelSize : ℕ := 4

/-- Channel schedule along the `6`-layer U-Net contracting encoder. -/
def unetEncoderChannels : Fin 7 → ℕ := ![1, 64, 128, 256, 512, 512, 512]

/-- Channel schedule along the `6`-layer U-Net expansive decoder. -/
def unetDecoderChannels : Fin 7 → ℕ := ![512, 512, 512, 256, 128, 64, 1]

/-- Channel counts of the five encoder-to-decoder skip connections (`512, 512, 256, 128, 64`). -/
def unetSkipChannels : Fin 5 → ℕ := ![512, 512, 256, 128, 64]

/-- Full U-Net neural network architecture comprising six contracting `Conv + BN + ReLU` blocks
(`1 → 64 → 128 → 256 → 512 → 512 → 512`), five encoder-to-decoder skip concatenations
(`512, 512, 256, 128, 64`), and six expansive `Up-Conv + BN + ReLU` blocks
(`512 → 512`, `1024 → 512`, `1024 → 256`, `512 → 128`, `256 → 64`, `128 → 1`) with `4 × 4`
kernels. -/
structure UNetNetwork : Type where
  /-- Contracting block 1 (`1 → 64`). -/
  enc1 : ConvBnBlock 1 64 4 4
  /-- Contracting block 2 (`64 → 128`). -/
  enc2 : ConvBnBlock 64 128 4 4
  /-- Contracting block 3 (`128 → 256`). -/
  enc3 : ConvBnBlock 128 256 4 4
  /-- Contracting block 4 (`256 → 512`). -/
  enc4 : ConvBnBlock 256 512 4 4
  /-- Contracting block 5 (`512 → 512`). -/
  enc5 : ConvBnBlock 512 512 4 4
  /-- Bottleneck contracting block 6 (`512 → 512`). -/
  enc6 : ConvBnBlock 512 512 4 4
  /-- Expansive block 1 from bottleneck (`512 → 512`). -/
  dec1 : ConvBnBlock 512 512 4 4
  /-- Expansive block 2 after concatenating `enc5` (`512 + 512 → 512`). -/
  dec2 : ConvBnBlock 1024 512 4 4
  /-- Expansive block 3 after concatenating `enc4` (`512 + 512 → 256`). -/
  dec3 : ConvBnBlock 1024 256 4 4
  /-- Expansive block 4 after concatenating `enc3` (`256 + 256 → 128`). -/
  dec4 : ConvBnBlock 512 128 4 4
  /-- Expansive block 5 after concatenating `enc2` (`128 + 128 → 64`). -/
  dec5 : ConvBnBlock 256 64 4 4
  /-- Final expansive reconstruction block 6 after concatenating `enc1` (`64 + 64 → 1`). -/
  dec6 : ConvBnBlock 128 1 4 4

/-- Forward evaluation of a `UNetNetwork` on a `(64 * m) × (64 * m)` initial reconstruction image
(`m ≥ 1`, with `m = 1` giving the `64 × 64` grid). -/
noncomputable def UNetNetwork.eval (net : UNetNetwork) {m : ℕ} (hm : 1 ≤ m)
    (X : Matrix (Fin (64 * m)) (Fin (64 * m)) ℝ) : Matrix (Fin (64 * m)) (Fin (64 * m)) ℝ :=
  have hm32 : 1 ≤ 32 * m := by omega
  have hm16 : 1 ≤ 16 * m := by omega
  have hm8 : 1 ≤ 8 * m := by omega
  have hm4 : 1 ≤ 4 * m := by omega
  have hm2 : 1 ≤ 2 * m := by omega
  let e1 := convBnReluBlock hm32 net.enc1
    fun ch i j ↦ matrixToTensor1 X ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let e1' : Fin 64 → Fin (2 * (16 * m)) → Fin (2 * (16 * m)) → ℝ :=
    fun ch i j ↦ e1 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let e2 := convBnReluBlock hm16 net.enc2 e1'
  let e2' : Fin 128 → Fin (2 * (8 * m)) → Fin (2 * (8 * m)) → ℝ :=
    fun ch i j ↦ e2 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let e3 := convBnReluBlock hm8 net.enc3 e2'
  let e3' : Fin 256 → Fin (2 * (4 * m)) → Fin (2 * (4 * m)) → ℝ :=
    fun ch i j ↦ e3 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let e4 := convBnReluBlock hm4 net.enc4 e3'
  let e4' : Fin 512 → Fin (2 * (2 * m)) → Fin (2 * (2 * m)) → ℝ :=
    fun ch i j ↦ e4 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let e5 := convBnReluBlock hm2 net.enc5 e4'
  let e5' : Fin 512 → Fin (2 * m) → Fin (2 * m) → ℝ :=
    fun ch i j ↦ e5 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let s1 := channelConcat (upConvBnReluBlock hm net.dec1 (convBnReluBlock hm net.enc6 e5')) e5'
  let s2 := channelConcat
    (upConvBnReluBlock hm2 net.dec2 fun ch i j ↦ s1 ⟨ch.val, by omega⟩ i j) e4'
  let s3 := channelConcat (upConvBnReluBlock hm4 net.dec3
    fun ch i j ↦ s2 ⟨ch.val, by omega⟩ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) e3'
  let s4 := channelConcat (upConvBnReluBlock hm8 net.dec4
    fun ch i j ↦ s3 ⟨ch.val, by omega⟩ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) e2'
  let s5 := channelConcat (upConvBnReluBlock hm16 net.dec5
    fun ch i j ↦ s4 ⟨ch.val, by omega⟩ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) e1'
  let d6 := upConvBnReluBlock hm32 net.dec6
    fun ch i j ↦ s5 ⟨ch.val, by omega⟩ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  tensor1ToMatrix fun ch i j ↦ d6 ch ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Every entry produced by `UNetNetwork.eval` is nonnegative (output of final ReLU layer). -/
theorem UNetNetwork.eval_nonneg (net : UNetNetwork) {m : ℕ} (hm : 1 ≤ m)
    (X : Matrix (Fin (64 * m)) (Fin (64 * m)) ℝ) (i j : Fin (64 * m)) :
    0 ≤ net.eval hm X i j := by
  unfold UNetNetwork.eval
  simp [tensor1ToMatrix_apply, upConvBnReluBlock_def, relu2d_apply]

/-- Zero-kernel `ConvBnBlock` with unit scale `γ = 1`, zero variance `σ² = 0`, `ε = 1`, and
constant shift `β = shift`. -/
def ConvBnBlock.constantShift (cIn cOut : ℕ) (shift : ℝ) : ConvBnBlock cIn cOut 4 4 :=
  ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ shift, 1⟩

/-- Evaluation of `ConvBnBlock.constantShift` under `convBnReluBlock`. -/
theorem convBnReluBlock_constantShift {cIn cOut m : ℕ} (hm : 1 ≤ m) (shift : ℝ)
    (x : Fin cIn → Fin (2 * m) → Fin (2 * m) → ℝ) :
    convBnReluBlock hm (ConvBnBlock.constantShift cIn cOut shift) x =
      fun _ _ _ ↦ max 0 shift := by
  ext ch i j
  simp [convBnReluBlock_def, ConvBnBlock.constantShift, conv2d_zero_kernel, batchNorm_apply]

/-- Evaluation of `ConvBnBlock.constantShift` under `upConvBnReluBlock`. -/
theorem upConvBnReluBlock_constantShift {cIn cOut m : ℕ} (hm : 1 ≤ m) (shift : ℝ)
    (x : Fin cIn → Fin m → Fin m → ℝ) :
    upConvBnReluBlock hm (ConvBnBlock.constantShift cIn cOut shift) x =
      fun _ _ _ ↦ max 0 shift := by
  ext ch i j
  simp [upConvBnReluBlock_def, ConvBnBlock.constantShift, conv2d_zero_kernel, batchNorm_apply]

/-- Concrete instantiated `UNetNetwork` with output bias `shift` in its final decoder block. -/
def UNetNetwork.constantOutputNet (shift : ℝ) : UNetNetwork :=
  ⟨ConvBnBlock.constantShift 1 64 0, ConvBnBlock.constantShift 64 128 0,
    ConvBnBlock.constantShift 128 256 0, ConvBnBlock.constantShift 256 512 0,
    ConvBnBlock.constantShift 512 512 0, ConvBnBlock.constantShift 512 512 0,
    ConvBnBlock.constantShift 512 512 0, ConvBnBlock.constantShift 1024 512 0,
    ConvBnBlock.constantShift 1024 256 0, ConvBnBlock.constantShift 512 128 0,
    ConvBnBlock.constantShift 256 64 0, ConvBnBlock.constantShift 128 1 shift⟩

/-- Evaluation identity for `UNetNetwork.constantOutputNet`. -/
theorem UNetNetwork.eval_constantOutputNet (shift : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (X : Matrix (Fin (64 * m)) (Fin (64 * m)) ℝ) (i j : Fin (64 * m)) :
    (UNetNetwork.constantOutputNet shift).eval hm X i j = max 0 shift := by
  unfold UNetNetwork.eval UNetNetwork.constantOutputNet
  simp [tensor1ToMatrix_apply, upConvBnReluBlock_constantShift]

/-! ### 2. Matrix `L¹` Norm, Population `L¹` Loss, and Batch Empirical `L¹` Loss -/

/-- Discrete entrywise `L¹` norm `‖A‖_{L¹} = ∑_{i, j} |A_{i, j}|` on `n × n` real matrices. -/
def matrixL1Norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |A i j|

/-- Definitional expansion of `matrixL1Norm`. -/
theorem matrixL1Norm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixL1Norm A = ∑ i : Fin n, ∑ j : Fin n, |A i j| := by rfl

/-- Nonnegativity of `matrixL1Norm`. -/
theorem matrixL1Norm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matrixL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Zero matrix has `matrixL1Norm 0 = 0`. -/
@[simp]
theorem matrixL1Norm_zero (n : ℕ) : matrixL1Norm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [matrixL1Norm_def]

/-- Characterization `matrixL1Norm A = 0 ↔ A = 0`. -/
@[simp, grind =]
theorem matrixL1Norm_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    matrixL1Norm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixL1Norm_zero n⟩
  rw [matrixL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h
  ext i j
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hi
  exact abs_eq_zero.mp (hi j (Finset.mem_univ j))

/-- Expected `L¹` reconstruction loss `ℒ_{L¹}(χ) = 𝔼_{(X, Y) ~ P}[‖Y - χ(X)‖_{L¹}]`. -/
noncomputable def expectedL1Loss {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ p, matrixL1Norm (p.2 - χ p.1) ∂P

/-- Definitional expansion of `expectedL1Loss`. -/
theorem expectedL1Loss_def {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    expectedL1Loss P χ = ∫ p, matrixL1Norm (p.2 - χ p.1) ∂P := by rfl

/-- Nonnegativity of `expectedL1Loss` for every measure `P` and predictor `χ`. -/
theorem expectedL1Loss_nonneg {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : 0 ≤ expectedL1Loss P χ :=
  integral_nonneg fun p ↦ matrixL1Norm_nonneg (p.2 - χ p.1)

/-- Under integrability, `expectedL1Loss P χ = 0` holds iff `χ(X) = Y` a.e. under `P`. -/
theorem expectedL1Loss_eq_zero_iff {n : ℕ}
    {P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)}
    {χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hint : Integrable (fun p ↦ matrixL1Norm (p.2 - χ p.1)) P) :
    expectedL1Loss P χ = 0 ↔ ∀ᵐ p ∂P, χ p.1 = p.2 := by
  rw [expectedL1Loss_def, integral_eq_zero_iff_of_nonneg (fun p ↦ matrixL1Norm_nonneg _) hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  change matrixL1Norm (p.2 - χ p.1) = 0 ↔ χ p.1 = p.2
  rw [matrixL1Norm_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Empirical batch `L¹` loss `(B : ℝ)⁻¹ * ∑_{b < B} ‖Y_b - χ(X_b)‖_{L¹}`. -/
noncomputable def empiricalBatchL1Loss {n B : ℕ}
    (batch : Fin B → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, matrixL1Norm ((batch b).2 - χ (batch b).1)

/-- Definitional expansion of `empiricalBatchL1Loss`. -/
theorem empiricalBatchL1Loss_def {n B : ℕ}
    (batch : Fin B → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    empiricalBatchL1Loss batch χ =
      (B : ℝ)⁻¹ * ∑ b : Fin B, matrixL1Norm ((batch b).2 - χ (batch b).1) := by rfl

/-- Nonnegativity of `empiricalBatchL1Loss`. -/
theorem empiricalBatchL1Loss_nonneg {n B : ℕ}
    (batch : Fin B → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ empiricalBatchL1Loss batch χ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
    (Finset.sum_nonneg fun _ _ ↦ matrixL1Norm_nonneg _)

/-- For a nonempty batch (`0 < B`), `empiricalBatchL1Loss batch χ = 0` iff `χ` matches every sample
in the batch. -/
theorem empiricalBatchL1Loss_eq_zero_iff {n B : ℕ} (hB : 0 < B)
    (batch : Fin B → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)
    (χ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    empiricalBatchL1Loss batch χ = 0 ↔ ∀ b : Fin B, χ (batch b).1 = (batch b).2 := by
  have hBne : (B : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hB.ne')
  rw [empiricalBatchL1Loss_def, mul_eq_zero, or_iff_right hBne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ matrixL1Norm_nonneg _]
  refine ⟨fun h b ↦ ?_, fun h b _ ↦ by rw [h b, sub_self, matrixL1Norm_zero]⟩
  exact (sub_eq_zero.mp (matrixL1Norm_eq_zero_iff.mp (h b (Finset.mem_univ b)))).symm

/-! ### 3. Pix2pix Conditional GAN, PatchGAN Sigmoid Discriminator, and Minimax Objective -/

/-- PatchGAN conditional discriminator: concatenates `(X, Y)` along channels, extracts `cPatch`
batch-normalized patch score channels via a `4 × 4` convolution + batch-normalization block,
averages the patch scores across channels and spatial positions, and applies `Real.sigmoid` to
return a probability in `(0, 1)`. -/
structure PatchGANDiscriminator (cPatch : ℕ) : Type where
  /-- Patch feature extractor (`4 × 4` convolution + batch normalization) mapping `(X, Y)` to
  `cPatch` patch channels. -/
  patchConv : ConvBnBlock 2 cPatch 4 4
  /-- Final scalar logit bias added to the mean patch response before `Real.sigmoid`. -/
  logitBias : ℝ

/-- Forward evaluation of a `PatchGANDiscriminator` on `(m + 3) × (m + 3)` pairs (`1 ≤ cPatch`,
`1 ≤ m`). -/
noncomputable def PatchGANDiscriminator.eval {cPatch : ℕ} (disc : PatchGANDiscriminator cPatch)
    (hcPatch : 1 ≤ cPatch) {m : ℕ} (hm : 1 ≤ m)
    (pair : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ × Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) : ℝ :=
  have hdim : m + 3 = 1 * (m - 1) + 4 := by omega
  have hc : (cPatch - 1) + 1 = cPatch := by omega
  let inp := channelConcat (matrixToTensor1 pair.1) (matrixToTensor1 pair.2)
  let feat := batchNorm2d disc.patchConv.bnEps disc.patchConv.bnMean disc.patchConv.bnVar
    disc.patchConv.bnGamma disc.patchConv.bnBeta
    (conv2d hdim hdim disc.patchConv.kernel disc.patchConv.bias inp)
  Real.sigmoid ((∑ ch : Fin ((cPatch - 1) + 1), ∑ i : Fin m, ∑ j : Fin m,
      feat (Fin.cast hc ch) i j) /
    ((((cPatch - 1) + 1) * m * m : ℕ) : ℝ) + disc.logitBias)

/-- Every `PatchGANDiscriminator` output lies strictly in `(0, 1)`. -/
theorem PatchGANDiscriminator.eval_mem_Ioo {cPatch : ℕ} (disc : PatchGANDiscriminator cPatch)
    (hcPatch : 1 ≤ cPatch) {m : ℕ} (hm : 1 ≤ m)
    (pair : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ × Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) :
    disc.eval hcPatch hm pair ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold PatchGANDiscriminator.eval
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Evaluation of a `PatchGANDiscriminator` with `ConvBnBlock.constantShift 2 cPatch shift` and
logit bias `logitBias` equals `Real.sigmoid (shift + logitBias)` on every input pair. -/
theorem PatchGANDiscriminator.eval_constantShift {cPatch : ℕ} (hcPatch : 1 ≤ cPatch) {m : ℕ}
    (hm : 1 ≤ m) (shift logitBias : ℝ)
    (pair : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ × Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) :
    (PatchGANDiscriminator.mk (ConvBnBlock.constantShift 2 cPatch shift) logitBias).eval
      hcPatch hm pair = Real.sigmoid (shift + logitBias) := by
  have hden_ne : ((((cPatch - 1) + 1) * m * m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hm) hm).ne'
  unfold PatchGANDiscriminator.eval ConvBnBlock.constantShift
  simp only [conv2d_zero_kernel, batchNorm2d_apply, batchNorm_apply, sub_self, zero_div, mul_zero,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hcast : (((cPatch - 1) + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) * shift)) /
      ((((cPatch - 1) + 1) * m * m : ℕ) : ℝ) = shift := by
    rw [Nat.cast_mul, Nat.cast_mul] at hden_ne ⊢
    field_simp [hden_ne]
  linarith [hcast]

/-- Uniform `1/2`-output `PatchGANDiscriminator` (`logitBias = 0`, zero patch weights). -/
def PatchGANDiscriminator.uniformHalf (cPatch : ℕ) : PatchGANDiscriminator cPatch :=
  ⟨ConvBnBlock.constantShift 2 cPatch 0, 0⟩

/-- Evaluation of `PatchGANDiscriminator.uniformHalf` equals `1 / 2` on every input pair. -/
@[simp]
theorem PatchGANDiscriminator.eval_uniformHalf {cPatch : ℕ} (hcPatch : 1 ≤ cPatch) {m : ℕ}
    (hm : 1 ≤ m)
    (pair : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ × Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) :
    (PatchGANDiscriminator.uniformHalf cPatch).eval hcPatch hm pair = (2 : ℝ)⁻¹ := by
  rw [PatchGANDiscriminator.uniformHalf, PatchGANDiscriminator.eval_constantShift hcPatch hm 0 0,
    add_zero, Real.sigmoid_zero]

/-- Conditional GAN binary cross-entropy objective
`ℒ_{cGAN}(G, D) = 𝔼_{(X, Y)}[log D(X, Y)] + 𝔼_{(X, Y)}[log(1 - D(X, G(X)))]`. -/
noncomputable def cganLoss {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ) : ℝ :=
  (∫ p, Real.log (D p) ∂P) + ∫ p, Real.log (1 - D (p.1, G p.1)) ∂P

/-- Definitional expansion of `cganLoss`. -/
theorem cganLoss_def {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ) :
    cganLoss P G D = (∫ p, Real.log (D p) ∂P) + ∫ p, Real.log (1 - D (p.1, G p.1)) ∂P := by rfl

/-- Total pix2pix objective `ℒ(G, D) = ℒ_{cGAN}(G, D) + λ ℒ_{L¹}(G)`. -/
noncomputable def pix2pixLoss {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) (lam : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ) : ℝ :=
  cganLoss P G D + lam * expectedL1Loss P G

/-- Definitional expansion of `pix2pixLoss`. -/
theorem pix2pixLoss_def {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) (lam : ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ) :
    pix2pixLoss P lam G D = cganLoss P G D + lam * expectedL1Loss P G := by rfl

/-- Whenever `D` outputs probabilities in `(0, 1)`, `cganLoss P G D ≤ 0`. -/
theorem cganLoss_nonpos {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ))
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hD : ∀ q, D q ∈ Set.Ioo (0 : ℝ) 1) : cganLoss P G D ≤ 0 := by
  rw [cganLoss_def]
  have h1 : (∫ p, Real.log (D p) ∂P) ≤ 0 :=
    integral_nonpos fun p ↦ (Real.log_neg (hD p).1 (hD p).2).le
  have h2 : (∫ p, Real.log (1 - D (p.1, G p.1)) ∂P) ≤ 0 :=
    integral_nonpos fun p ↦
      (Real.log_neg (by linarith [(hD (p.1, G p.1)).2]) (by linarith [(hD (p.1, G p.1)).1])).le
  linarith

/-- For `λ ≥ 0`, `cganLoss P G D ≤ pix2pixLoss P lam G D`. -/
theorem cganLoss_le_pix2pixLoss {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ) :
    cganLoss P G D ≤ pix2pixLoss P lam G D := by
  rw [pix2pixLoss_def]
  linarith [mul_nonneg hlam (expectedL1Loss_nonneg P G)]

/-- On any probability space `[IsProbabilityMeasure P]`, the constant `1 / 2` discriminator
evaluates `cganLoss` to `-2 * Real.log 2` for every generator `G`. -/
theorem cganLoss_const_half {n : ℕ}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) [IsProbabilityMeasure P]
    (G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    cganLoss P G (fun _ ↦ (2 : ℝ)⁻¹) = -2 * Real.log 2 := by
  rw [cganLoss_def, show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
  simp only [integral_const, probReal_univ, one_smul, Real.log_inv]
  ring

/-- Goodfellow's exact pointwise optimal-discriminator theorem on `(0, 1)`: for any `p > 0` and
`q > 0`, `d ↦ p * log d + q * log (1 - d)` achieves its unique global maximum on `(0, 1)` at
`d* = p / (p + q)`. -/
theorem goodfellow_optimal_discriminator_maximizes {p q d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd0 : 0 < d) (hd1 : d < 1) :
    p * Real.log d + q * Real.log (1 - d) ≤
      p * Real.log (p / (p + q)) + q * Real.log (1 - p / (p + q)) ∧
    (p * Real.log d + q * Real.log (1 - d) =
      p * Real.log (p / (p + q)) + q * Real.log (1 - p / (p + q)) ↔ d = p / (p + q)) := by
  have hpq_pos : 0 < p + q := by linarith
  have hpq_ne : p + q ≠ 0 := hpq_pos.ne'
  have hdstar_pos : 0 < p / (p + q) := div_pos hp hpq_pos
  have hdstar_sub : 1 - p / (p + q) = q / (p + q) := by field_simp [hpq_ne]; ring
  have h1d_pos : 0 < 1 - d := by linarith
  have hr1 : 0 < d / (p / (p + q)) := div_pos hd0 hdstar_pos
  have hr2 : 0 < (1 - d) / (q / (p + q)) := div_pos h1d_pos (div_pos hq hpq_pos)
  have hdiff : (p * Real.log d + q * Real.log (1 - d)) -
      (p * Real.log (p / (p + q)) + q * Real.log (1 - p / (p + q))) =
      p * Real.log (d / (p / (p + q))) + q * Real.log ((1 - d) / (q / (p + q))) := by
    rw [hdstar_sub, Real.log_div hd0.ne' hdstar_pos.ne',
      Real.log_div h1d_pos.ne' (div_pos hq hpq_pos).ne']; ring
  have hlin : p * (d / (p / (p + q)) - 1) + q * ((1 - d) / (q / (p + q)) - 1) = 0 := by
    field_simp [hp.ne', hq.ne', hpq_ne]; ring
  have hle1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr1) hp.le
  have hle2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr2) hq.le
  refine ⟨by linarith [hdiff, hlin, hle1, hle2], ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  by_contra hne
  have hr1_ne : d / (p / (p + q)) ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hdstar_pos.ne').mp h1)
  have hlt1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hr1 hr1_ne) hp
  linarith [hdiff, hlin, hlt1, hle2]

/-- Sigmoid logit formula `p / (p + q) = Real.sigmoid (Real.log (p / q))` for `p, q > 0`. -/
theorem goodfellow_optimal_discriminator_eq_sigmoid {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p / (p + q) = Real.sigmoid (Real.log (p / q)) := by
  have hpq_pos : 0 < p + q := by linarith
  have hratio : (p / (p + q)) / (1 - p / (p + q)) = p / q := by
    field_simp [hpq_pos.ne', hq.ne']; ring
  rw [← hratio, Real.sigmoid_log_div_one_sub (div_pos hp hpq_pos)
    ((div_lt_one hpq_pos).mpr (by linarith))]

/-- When `G(X) = Y` `P`-almost everywhere on a probability space, the uniform `1 / 2`
discriminator maximizes `cganLoss P G` among all `(0, 1)`-valued discriminators with integrable
log-likelihoods. -/
theorem cganLoss_le_uniformHalf_of_ae_eq {n : ℕ}
    {P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)} [IsProbabilityMeasure P]
    {G : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hG : ∀ᵐ p ∂P, G p.1 = p.2)
    {D : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hD : ∀ q, D q ∈ Set.Ioo (0 : ℝ) 1)
    (hInt₁ : Integrable (fun p ↦ Real.log (D p)) P)
    (hInt₂ : Integrable (fun p ↦ Real.log (1 - D (p.1, G p.1))) P) :
    cganLoss P G D ≤ cganLoss P G (fun _ ↦ (2 : ℝ)⁻¹) := by
  rw [cganLoss_def, cganLoss_const_half, ← integral_add hInt₁ hInt₂]
  have hconst : -2 * Real.log 2 = ∫ _, (-2 * Real.log 2) ∂P := by
    simp [integral_const, probReal_univ]
  rw [hconst]
  refine integral_mono_ae (hInt₁.add hInt₂) (integrable_const _) ?_
  filter_upwards [hG] with p hp
  rw [hp, show (p.1, p.2) = p from Prod.eta p]
  have hopt := (goodfellow_optimal_discriminator_maximizes one_pos one_pos (hD p).1 (hD p).2).1
  have hrhs : 1 * Real.log (1 / (1 + 1)) + 1 * Real.log (1 - 1 / (1 + 1)) = -2 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num,
      show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  linarith [hopt, hrhs]

/-- Parametric pix2pix minimax optimization predicate
`arg min_{θ_G} max_{θ_D} ℒ(G_{θ_G}, D_{θ_D})`. -/
def IsPix2pixMinimaxSolution {n : ℕ} {ΘG ΘD : Type*}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) (lam : ℝ)
    (genFamily : ΘG → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (discFamily : ΘD → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (θGStar : ΘG) (θDStar : ΘD) : Prop :=
  (∀ θD, pix2pixLoss P lam (genFamily θGStar) (discFamily θD) ≤
    pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar)) ∧
  (∀ (θG : ΘG) (u : ℝ), (∀ θD, pix2pixLoss P lam (genFamily θG) (discFamily θD) ≤ u) →
    pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) ≤ u)

/-- Definitional expansion of `IsPix2pixMinimaxSolution`. -/
theorem isPix2pixMinimaxSolution_def {n : ℕ} {ΘG ΘD : Type*}
    (P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)) (lam : ℝ)
    (genFamily : ΘG → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (discFamily : ΘD → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (θGStar : ΘG) (θDStar : ΘD) :
    IsPix2pixMinimaxSolution P lam genFamily discFamily θGStar θDStar =
      ((∀ θD, pix2pixLoss P lam (genFamily θGStar) (discFamily θD) ≤
        pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar)) ∧
      (∀ (θG : ΘG) (u : ℝ), (∀ θD, pix2pixLoss P lam (genFamily θG) (discFamily θD) ≤ u) →
        pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) ≤ u)) := by rfl

/-- Characterization of `IsPix2pixMinimaxSolution`. -/
@[simp, grind =]
theorem isPix2pixMinimaxSolution_iff {n : ℕ} {ΘG ΘD : Type*}
    {P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)} {lam : ℝ}
    {genFamily : ΘG → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {discFamily : ΘD → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ}
    {θGStar : ΘG} {θDStar : ΘD} :
    IsPix2pixMinimaxSolution P lam genFamily discFamily θGStar θDStar ↔
      (∀ θD, pix2pixLoss P lam (genFamily θGStar) (discFamily θD) ≤
        pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar)) ∧
      (∀ (θG : ΘG) (u : ℝ), (∀ θD, pix2pixLoss P lam (genFamily θG) (discFamily θD) ≤ u) →
        pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) ≤ u) := by rfl

/-- Any saddle point `(θG*, θD*)` of `pix2pixLoss P lam` is an `IsPix2pixMinimaxSolution`. -/
theorem isPix2pixMinimaxSolution_of_saddle {n : ℕ} {ΘG ΘD : Type*}
    {P : Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)} {lam : ℝ}
    {genFamily : ΘG → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (discFamily : ΘD → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ)
    {θGStar : ΘG} {θDStar : ΘD}
    (hmax : ∀ θD, pix2pixLoss P lam (genFamily θGStar) (discFamily θD) ≤
      pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar))
    (hmin : ∀ θG, pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) ≤
      pix2pixLoss P lam (genFamily θG) (discFamily θDStar)) :
    IsPix2pixMinimaxSolution P lam genFamily discFamily θGStar θDStar :=
  ⟨hmax, fun θG _ hu ↦ le_trans (hmin θG) (hu θDStar)⟩

/-- **Global Pix2pix Minimax Instantiation on `UNetNetwork` and `PatchGANDiscriminator`**: for any
`lam ≥ 0`, `cPatch ≥ 1`, and `X₀ : Matrix (Fin 64) (Fin 64) ℝ` paired with a positive constant
ground-truth profile `Y₀ = fun _ _ ↦ v` (`v > 0`) under `P = Measure.dirac (X₀, Y₀)`, the U-Net
generator `UNetNetwork.constantOutputNet v` and PatchGAN discriminator
`PatchGANDiscriminator.uniformHalf cPatch` form a global `IsPix2pixMinimaxSolution` over the full
`UNetNetwork` and `PatchGANDiscriminator cPatch` parameter spaces with minimax value
`-2 * Real.log 2`. -/
theorem exists_pix2pix_minimax_solution {cPatch : ℕ} (hcPatch : 1 ≤ cPatch) {lam v : ℝ}
    (hlam : 0 ≤ lam) (hv : 0 < v) (X₀ : Matrix (Fin 64) (Fin 64) ℝ) :
    let Y₀ : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun _ _ ↦ v
    let P := Measure.dirac (X₀, Y₀)
    let genFamily : UNetNetwork → Matrix (Fin 64) (Fin 64) ℝ → Matrix (Fin 64) (Fin 64) ℝ :=
      fun net X ↦ net.eval (le_refl 1) X
    let discFamily : PatchGANDiscriminator cPatch →
        Matrix (Fin 64) (Fin 64) ℝ × Matrix (Fin 64) (Fin 64) ℝ → ℝ :=
      fun disc pair ↦ disc.eval hcPatch (by omega : 1 ≤ 61) pair
    ∃ (θGStar : UNetNetwork) (θDStar : PatchGANDiscriminator cPatch),
      genFamily θGStar X₀ = Y₀ ∧
      IsPix2pixMinimaxSolution P lam genFamily discFamily θGStar θDStar ∧
      pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) = -2 * Real.log 2 := by
  intro Y₀ P genFamily discFamily
  let θGStar := UNetNetwork.constantOutputNet v
  let θDStar := PatchGANDiscriminator.uniformHalf cPatch
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hGX : genFamily θGStar X₀ = Y₀ := by
    ext i j
    dsimp [genFamily, θGStar, Y₀]
    rw [UNetNetwork.eval_constantOutputNet, max_eq_right hv.le]
  have hDStar : discFamily θDStar = fun _ ↦ (2 : ℝ)⁻¹ := by
    ext pair; exact PatchGANDiscriminator.eval_uniformHalf hcPatch (by omega : 1 ≤ 61) pair
  have hL1_zero : expectedL1Loss P (genFamily θGStar) = 0 := by
    rw [expectedL1Loss_def, integral_dirac]
    simp [hGX]
  have hval : pix2pixLoss P lam (genFamily θGStar) (discFamily θDStar) = -2 * Real.log 2 := by
    rw [pix2pixLoss_def, hDStar, cganLoss_const_half, hL1_zero, mul_zero, add_zero]
  refine ⟨θGStar, θDStar, hGX, isPix2pixMinimaxSolution_of_saddle discFamily
    (fun θD ↦ ?_) (fun θG ↦ ?_), hval⟩
  · rw [hval, pix2pixLoss_def, hL1_zero, mul_zero, add_zero, cganLoss_def, integral_dirac,
      integral_dirac]
    dsimp only
    rw [hGX]
    have hd := θD.eval_mem_Ioo hcPatch (by omega : 1 ≤ 61) (X₀, Y₀)
    have hopt := (goodfellow_optimal_discriminator_maximizes one_pos one_pos hd.1 hd.2).1
    have hrhs : 1 * Real.log (1 / (1 + 1)) + 1 * Real.log (1 - 1 / (1 + 1)) =
        -2 * Real.log 2 := by
      rw [show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num,
        show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    change Real.log (θD.eval hcPatch (by omega : 1 ≤ 61) (X₀, Y₀)) +
      Real.log (1 - θD.eval hcPatch (by omega : 1 ≤ 61) (X₀, Y₀)) ≤ -2 * Real.log 2
    linarith [hopt, hrhs]
  · rw [hval, pix2pixLoss_def, hDStar, cganLoss_const_half]
    linarith [mul_nonneg hlam (expectedL1Loss_nonneg P (genFamily θG))]

end Papers.arxiv_2303_16953
