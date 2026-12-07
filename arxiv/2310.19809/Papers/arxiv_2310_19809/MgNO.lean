module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v3),
   https://arxiv.org/abs/2310.19809v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19809.Defs
public import Papers.arxiv_2310_19809.Conv2D

/-!
# Discrete MgNO Architecture, Complexity Bounds, and Boundary Preservation (`arXiv:2310.19809v3`)

This module formalizes the discretized Multigrid Neural Operator (`MgNO`) architecture, its total
parameter and inference complexity bounds, and boundary-preserving discretization theorems across
homogeneous Dirichlet, homogeneous Neumann, and periodic boundary conditions for Juncai He,
Xinliang Liu, and Jinchao Xu, *MgNO: Efficient Parameterization of Linear Operators via Multigrid*
(`arXiv:2310.19809v3`), under standard Lean axioms.

## Main declarations

- **Pointwise channel mixing, spatial bias, and grid activations**:
  `Papers.arxiv_2310_19809.channelMix`, `Papers.arxiv_2310_19809.channelMixLM`,
  `Papers.arxiv_2310_19809.biasGrid`, `Papers.arxiv_2310_19809.applyGridAct`.
- **Discrete MgNO hidden layers and multi-layer architecture**:
  `Papers.arxiv_2310_19809.MgNOLayer`, `Papers.arxiv_2310_19809.MgNOArch`,
  `Papers.arxiv_2310_19809.MgNOArch.eval`, `Papers.arxiv_2310_19809.MgNOArch.continuous_eval`.
- **Parameter and inference FLOP bounds**:
  `Papers.arxiv_2310_19809.MgNOArch.totalParamCount`,
  `Papers.arxiv_2310_19809.MgNOArch.totalFlopCount`,
  `Papers.arxiv_2310_19809.MgNOArch.totalParamCount_le`,
  `Papers.arxiv_2310_19809.MgNOArch.totalFlopCount_le`.
- **Boundary-preserving discretization and sharpness**:
  `Papers.arxiv_2310_19809.IsBoundaryNode`, `Papers.arxiv_2310_19809.VanishesOnBoundary`,
  `Papers.arxiv_2310_19809.dirichletMask`,
  `Papers.arxiv_2310_19809.padGrid2D_dirichlet_eq_zero_of_outside`,
  `Papers.arxiv_2310_19809.MgNOArch.vanishesOnBoundary_eval_of_b1_zero`,
  `Papers.arxiv_2310_19809.exists_b1_nonzero_breaks_dirichlet_bc`,
  `Papers.arxiv_2310_19809.HasZeroNormalDiff`, `Papers.arxiv_2310_19809.neumannReflectIdx`,
  `Papers.arxiv_2310_19809.MgNOArch.hasZeroNormalDiff_eval_of_b1_zero`,
  `Papers.arxiv_2310_19809.exists_b1_nonzero_breaks_neumann_bc`,
  `Papers.arxiv_2310_19809.shiftGrid2D`, `Papers.arxiv_2310_19809.padGrid2D_periodic_add_mul`,
  `Papers.arxiv_2310_19809.conv2DStride2_periodic_even_shiftGrid2D`,
  `Papers.arxiv_2310_19809.MgNOArch.eval_shiftGrid2D`.

## Source correspondence

- `NOwNeuron.tex` (Section 3.2, complexity
  discussion, and boundary-preserving discretization paragraph).
-/

public section

namespace Papers.arxiv_2310_19809

/-! ### 1. Pointwise Channel Mixing, Spatial Bias, and Grid Activations -/

section GridPrimitives

/-- Pointwise local linear channel-mixing operator `(B u) p i = ∑ j, B i j * u p j` on `Grid2D`.
-/
def channelMix {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (u : Grid2D h w cin) : Grid2D h w cout := fun p i ↦ ∑ j : Fin cin, B i j * u p j

theorem channelMix_def {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (u : Grid2D h w cin) : channelMix B u = fun p i ↦ ∑ j : Fin cin, B i j * u p j := by
  unfold channelMix; rfl

@[simp]
theorem channelMix_apply {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (u : Grid2D h w cin) (p : Fin h × Fin w) (i : Fin cout) :
    channelMix B u p i = ∑ j : Fin cin, B i j * u p j := by unfold channelMix; rfl

@[simp]
theorem channelMix_zero_matrix {h w cout cin : ℕ} (u : Grid2D h w cin) :
    channelMix (0 : Matrix (Fin cout) (Fin cin) ℝ) u = 0 := by ext p i; simp [channelMix_apply]

@[simp]
theorem channelMix_zero_grid {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ) :
    channelMix B (0 : Grid2D h w cin) = 0 := by ext p i; simp [channelMix_apply]

theorem channelMix_add {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (u v : Grid2D h w cin) : channelMix B (u + v) = channelMix B u + channelMix B v := by
  ext p i; simp [channelMix_apply, mul_add, Finset.sum_add_distrib]

theorem channelMix_smul {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (c : ℝ) (u : Grid2D h w cin) : channelMix B (c • u) = c • channelMix B u := by
  ext p i; simp only [channelMix_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise channel mixing packaged as an `ℝ`-linear map on `Grid2D`. -/
def channelMixLM {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ) :
    Grid2D h w cin →ₗ[ℝ] Grid2D h w cout :=
  { toFun := channelMix B, map_add' := channelMix_add B, map_smul' := channelMix_smul B }

@[simp]
theorem channelMixLM_apply {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (u : Grid2D h w cin) : channelMixLM (h := h) (w := w) B u = channelMix B u := by
  unfold channelMixLM; rfl

theorem continuous_channelMix {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ) :
    Continuous (channelMix (h := h) (w := w) B) :=
  (channelMixLM (h := h) (w := w) B).continuous_of_finiteDimensional

/-- Spatial bias field `(biasGrid b oneFn) p i = b i * oneFn p`, representing `b^ℓ · 1(x)` on a
discretized 2D grid where `oneFn` encodes the boundary-compatible unit function `1(x)`. -/
def biasGrid {h w n : ℕ} (b : Fin n → ℝ) (oneFn : Fin h × Fin w → ℝ) : Grid2D h w n :=
  fun p i ↦ b i * oneFn p

theorem biasGrid_def {h w n : ℕ} (b : Fin n → ℝ) (oneFn : Fin h × Fin w → ℝ) :
    biasGrid b oneFn = fun p i ↦ b i * oneFn p := by unfold biasGrid; rfl

@[simp]
theorem biasGrid_apply {h w n : ℕ} (b : Fin n → ℝ) (oneFn : Fin h × Fin w → ℝ)
    (p : Fin h × Fin w) (i : Fin n) : biasGrid b oneFn p i = b i * oneFn p := by
  unfold biasGrid; rfl

@[simp]
theorem biasGrid_zero_bias {h w n : ℕ} (oneFn : Fin h × Fin w → ℝ) :
    biasGrid (0 : Fin n → ℝ) oneFn = 0 := by ext p i; simp [biasGrid_apply]

@[simp]
theorem biasGrid_zero_fn {h w n : ℕ} (b : Fin n → ℝ) :
    biasGrid b (0 : Fin h × Fin w → ℝ) = 0 := by ext p i; simp [biasGrid_apply]

theorem biasGrid_add_bias {h w n : ℕ} (b₁ b₂ : Fin n → ℝ) (oneFn : Fin h × Fin w → ℝ) :
    biasGrid (b₁ + b₂) oneFn = biasGrid b₁ oneFn + biasGrid b₂ oneFn := by
  ext p i; simp [biasGrid_apply, add_mul]

/-- Pointwise scalar activation applied across all spatial nodes and channels of `Grid2D h w n`. -/
def applyGridAct {h w n : ℕ} (σ : ℝ → ℝ) (u : Grid2D h w n) : Grid2D h w n :=
  fun p i ↦ σ (u p i)

theorem applyGridAct_def {h w n : ℕ} (σ : ℝ → ℝ) (u : Grid2D h w n) :
    applyGridAct σ u = fun p i ↦ σ (u p i) := by unfold applyGridAct; rfl

@[simp]
theorem applyGridAct_apply {h w n : ℕ} (σ : ℝ → ℝ) (u : Grid2D h w n)
    (p : Fin h × Fin w) (i : Fin n) : applyGridAct σ u p i = σ (u p i) := by
  unfold applyGridAct; rfl

theorem applyGridAct_zero_of_map_zero {h w n : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0) :
    applyGridAct σ (0 : Grid2D h w n) = 0 := by ext p i; simp [applyGridAct_apply, hσ]

@[simp]
theorem applyGridAct_gelu_zero {h w n : ℕ} : applyGridAct gelu (0 : Grid2D h w n) = 0 :=
  applyGridAct_zero_of_map_zero gelu_zero

theorem continuous_applyGridAct {h w n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (applyGridAct (h := h) (w := w) (n := n) σ) :=
  continuous_pi fun p ↦ continuous_pi fun i ↦
    hσ.comp ((continuous_apply i).comp (continuous_apply p))

theorem continuous_layerNormGrid2D {h w c : ℕ} {ε : ℝ} (hε : 0 < ε) (γ β : Fin c → ℝ) :
    Continuous (layerNormGrid2D (h := h) (w := w) ε γ β) := by
  refine continuous_pi fun p ↦ continuous_pi fun k ↦ ?_
  simp only [layerNormGrid2D_apply]
  have hln : Continuous (NeuralNetwork.layerNormVec ε γ β) :=
    (NeuralNetwork.contDiff_layerNormVec hε γ β (k := 0)).continuous
  have htoLp : Continuous (fun v : Fin c → ℝ ↦ WithLp.toLp 2 v) :=
    (WithLp.linearEquiv 2 ℝ (Fin c → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional
  exact (PiLp.continuous_apply 2 (fun _ : Fin c ↦ ℝ) k).comp
    (hln.comp (htoLp.comp (continuous_apply p)))

end GridPrimitives

/-! ### 2. Discrete MgNO Hidden Layers and Multi-Layer Architecture -/

section Architecture

/-- A single nonlinear hidden layer of `MgNO` mapping `Grid2D h w cin` to `Grid2D h w cout`,
combining a linear multigrid operator `mgOp`, a pointwise channel-mixing matrix `localMix`, a
channel bias `bias`, and optional channelwise layer normalization on `mgOp u`. -/
structure MgNOLayer (h w cin cout : ℕ) where
  /-- Multi-channel linear multigrid operator `W^ℓ_{Mg}`. -/
  mgOp : Grid2D h w cin →ₗ[ℝ] Grid2D h w cout
  /-- Pointwise local channel-mixing matrix `B^ℓ`. -/
  localMix : Matrix (Fin cout) (Fin cin) ℝ
  /-- Channelwise scalar bias vector `b^ℓ`. -/
  bias : Fin cout → ℝ
  /-- Whether channelwise layer normalization is applied to `mgOp u`. -/
  useLayerNorm : Bool
  /-- Variance stabilization parameter `ε` for layer normalization. -/
  lnEps : ℝ
  /-- Channelwise affine scale `γ` for layer normalization. -/
  lnGamma : Fin cout → ℝ
  /-- Channelwise affine shift `β` for layer normalization. -/
  lnBeta : Fin cout → ℝ

/-- Construct a standard unnormalized `MgNOLayer` (`useLayerNorm = false`). -/
def MgNOLayer.mkStandard {h w cin cout : ℕ} (mgOp : Grid2D h w cin →ₗ[ℝ] Grid2D h w cout)
    (localMix : Matrix (Fin cout) (Fin cin) ℝ) (bias : Fin cout → ℝ) : MgNOLayer h w cin cout :=
  { mgOp := mgOp, localMix := localMix, bias := bias,
    useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }

/-- Pre-activation grid output of an `MgNOLayer`:
`(if useLayerNorm then layerNormGrid2D ... (mgOp u) else mgOp u) + channelMix localMix u +`
`biasGrid bias oneFn`. -/
noncomputable def MgNOLayer.preAct {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) : Grid2D h w cout :=
  (if layer.useLayerNorm then
      layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
    else layer.mgOp u) +
    channelMix layer.localMix u + biasGrid layer.bias oneFn

theorem MgNOLayer.preAct_def {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    layer.preAct oneFn u =
      (if layer.useLayerNorm then
          layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
        else layer.mgOp u) +
        channelMix layer.localMix u + biasGrid layer.bias oneFn := by
  unfold MgNOLayer.preAct; rfl

/-- Evaluate an `MgNOLayer` with scalar activation `σ` and spatial unit profile `oneFn`. -/
noncomputable def MgNOLayer.eval {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) : Grid2D h w cout :=
  applyGridAct σ (layer.preAct oneFn u)

theorem MgNOLayer.eval_def {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    layer.eval σ oneFn u = applyGridAct σ (layer.preAct oneFn u) := by unfold MgNOLayer.eval; rfl

@[simp]
theorem MgNOLayer.eval_apply {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin)
    (p : Fin h × Fin w) (i : Fin cout) :
    layer.eval σ oneFn u p i = σ (layer.preAct oneFn u p i) := by
  rw [MgNOLayer.eval_def, applyGridAct_apply]

theorem MgNOLayer.eval_of_useLayerNorm_false {h w cin cout : ℕ}
    (layer : MgNOLayer h w cin cout) (hln : layer.useLayerNorm = false)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    layer.eval σ oneFn u = applyGridAct σ
      (layer.mgOp u + channelMix layer.localMix u + biasGrid layer.bias oneFn) := by
  rw [MgNOLayer.eval_def, MgNOLayer.preAct_def, hln]; simp

theorem MgNOLayer.eval_of_useLayerNorm_true {h w cin cout : ℕ}
    (layer : MgNOLayer h w cin cout) (hln : layer.useLayerNorm = true)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    layer.eval σ oneFn u =
      applyGridAct σ (layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u) +
        channelMix layer.localMix u + biasGrid layer.bias oneFn) := by
  rw [MgNOLayer.eval_def, MgNOLayer.preAct_def, hln]; simp

@[simp]
theorem MgNOLayer.eval_mkStandard {h w cin cout : ℕ}
    (mgOp : Grid2D h w cin →ₗ[ℝ] Grid2D h w cout)
    (localMix : Matrix (Fin cout) (Fin cin) ℝ) (bias : Fin cout → ℝ)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    (MgNOLayer.mkStandard mgOp localMix bias).eval σ oneFn u =
      applyGridAct σ (mgOp u + channelMix localMix u + biasGrid bias oneFn) := by
  unfold MgNOLayer.mkStandard; exact MgNOLayer.eval_of_useLayerNorm_false _ rfl σ oneFn u

/-- Regularity condition for layer normalization in an `MgNOLayer`: either layer normalization is
disabled or its variance stabilization parameter `lnEps` is strictly positive. -/
def MgNOLayer.HasRegularNorm {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout) : Prop :=
  layer.useLayerNorm = false ∨ 0 < layer.lnEps

@[simp]
theorem MgNOLayer.hasRegularNorm_iff {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout) :
    layer.HasRegularNorm ↔ layer.useLayerNorm = false ∨ 0 < layer.lnEps := by
  unfold MgNOLayer.HasRegularNorm; rfl

theorem MgNOLayer.continuous_eval {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (hreg : layer.HasRegularNorm) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (oneFn : Fin h × Fin w → ℝ) :
    Continuous (layer.eval σ oneFn) := by
  have hmg : Continuous layer.mgOp := layer.mgOp.continuous_of_finiteDimensional
  have hmain : Continuous fun u : Grid2D h w cin ↦
      if layer.useLayerNorm then
        layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
      else layer.mgOp u := by
    cases hln : layer.useLayerNorm
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmg
    · rw [MgNOLayer.hasRegularNorm_iff, hln] at hreg
      rcases hreg with hfalse | heps
      · exact Bool.noConfusion hfalse
      · simp only [↓reduceIte]
        exact (continuous_layerNormGrid2D heps layer.lnGamma layer.lnBeta).comp hmg
  have hpre : Continuous (layer.preAct oneFn) := by
    rw [show layer.preAct oneFn = fun u ↦
        (if layer.useLayerNorm then
            layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
          else layer.mgOp u) +
          channelMix layer.localMix u + biasGrid layer.bias oneFn from
      funext (layer.preAct_def oneFn)]
    exact (hmain.add (continuous_channelMix layer.localMix)).add continuous_const
  rw [show layer.eval σ oneFn = applyGridAct σ ∘ layer.preAct oneFn from
    funext (layer.eval_def σ oneFn)]
  exact (continuous_applyGridAct hσ).comp hpre

/-- Complete multi-layer discrete `MgNO` architecture mapping `Grid2D h w cin` to
`Grid2D h w cout` via `L = hiddenLayers.length + 1` hidden layers of width `n` followed by a
linear multigrid readout `W^{L+1}_{Mg}`. -/
structure MgNOArch (h w cin n cout : ℕ) where
  /-- First hidden layer `ℓ = 1` mapping `cin` input channels to `n` hidden channels. -/
  firstLayer : MgNOLayer h w cin n
  /-- Subsequent hidden layers `ℓ = 2, ..., L` of width `n`. -/
  hiddenLayers : List (MgNOLayer h w n n)
  /-- Final linear multigrid readout operator `W^{L+1}_{Mg}` with no nonlinear activation. -/
  readoutOp : Grid2D h w n →ₗ[ℝ] Grid2D h w cout

/-- Total number `L = hiddenLayers.length + 1` of nonlinear hidden layers in an `MgNOArch`. -/
def MgNOArch.numHiddenLayers {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout) : ℕ :=
  M.hiddenLayers.length + 1

@[simp]
theorem MgNOArch.numHiddenLayers_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout) :
    M.numHiddenLayers = M.hiddenLayers.length + 1 := by
  unfold MgNOArch.numHiddenLayers; rfl

/-- Trajectory `[h^1(u), ..., h^L(u)]` of hidden states across all hidden layers of `MgNOArch`. -/
noncomputable def MgNOArch.hiddenStatesWithAct {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ)
    (u : Grid2D h w cin) : List (Grid2D h w n) :=
  M.hiddenLayers.scanl (fun state layer ↦ layer.eval σ oneFn state)
    (M.firstLayer.eval σ oneFn u)

theorem MgNOArch.hiddenStatesWithAct_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    M.hiddenStatesWithAct σ oneFn u = M.hiddenLayers.scanl
      (fun state layer ↦ layer.eval σ oneFn state) (M.firstLayer.eval σ oneFn u) := by
  unfold MgNOArch.hiddenStatesWithAct; rfl

@[simp]
theorem MgNOArch.hiddenStatesWithAct_length {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    (M.hiddenStatesWithAct σ oneFn u).length = M.numHiddenLayers := by
  rw [MgNOArch.hiddenStatesWithAct_def, MgNOArch.numHiddenLayers_def, List.length_scanl]

/-- Final hidden feature state `h^L(u)` of an `MgNOArch` under activation `σ`. -/
noncomputable def MgNOArch.finalHiddenWithAct {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) : Grid2D h w n :=
  M.hiddenLayers.foldl (fun state layer ↦ layer.eval σ oneFn state) (M.firstLayer.eval σ oneFn u)

theorem MgNOArch.finalHiddenWithAct_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    M.finalHiddenWithAct σ oneFn u = M.hiddenLayers.foldl
      (fun state layer ↦ layer.eval σ oneFn state) (M.firstLayer.eval σ oneFn u) := by
  unfold MgNOArch.finalHiddenWithAct; rfl

/-- Evaluate an `MgNOArch` with general activation `σ`: `G_θ(u) = W^{L+1}_{Mg}(h^L(u))`. -/
noncomputable def MgNOArch.evalWithAct {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) : Grid2D h w cout :=
  M.readoutOp (M.finalHiddenWithAct σ oneFn u)

theorem MgNOArch.evalWithAct_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (σ : ℝ → ℝ) (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    M.evalWithAct σ oneFn u = M.readoutOp (M.finalHiddenWithAct σ oneFn u) := by
  unfold MgNOArch.evalWithAct; rfl

/-- Evaluate an `MgNOArch` using the pointwise GELU activation `gelu`. -/
noncomputable def MgNOArch.eval {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) : Grid2D h w cout :=
  M.evalWithAct gelu oneFn u

theorem MgNOArch.eval_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (oneFn : Fin h × Fin w → ℝ) (u : Grid2D h w cin) :
    M.eval oneFn u = M.evalWithAct gelu oneFn u := by unfold MgNOArch.eval; rfl

@[simp]
theorem MgNOArch.eval_nil_hidden {h w cin n cout : ℕ} (firstLayer : MgNOLayer h w cin n)
    (readoutOp : Grid2D h w n →ₗ[ℝ] Grid2D h w cout) (oneFn : Fin h × Fin w → ℝ)
    (u : Grid2D h w cin) :
    (MgNOArch.mk firstLayer [] readoutOp).eval oneFn u =
      readoutOp (firstLayer.eval gelu oneFn u) := by
  rw [MgNOArch.eval_def, MgNOArch.evalWithAct_def, MgNOArch.finalHiddenWithAct_def]; rfl

private theorem continuous_foldl_layers {h w cin n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (oneFn : Fin h × Fin w → ℝ) :
    ∀ (layers : List (MgNOLayer h w n n)), (∀ layer ∈ layers, layer.HasRegularNorm) →
      ∀ (f : Grid2D h w cin → Grid2D h w n), Continuous f →
      Continuous (fun u ↦ layers.foldl (fun state layer ↦ layer.eval σ oneFn state) (f u))
  | [], _, _, hf => hf
  | layer :: rest, hreg, f, hf =>
      continuous_foldl_layers hσ oneFn rest (fun l hl ↦ hreg l (List.mem_cons_of_mem layer hl))
        (fun u ↦ layer.eval σ oneFn (f u))
        ((layer.continuous_eval (hreg layer List.mem_cons_self) hσ oneFn).comp hf)

theorem MgNOArch.continuous_evalWithAct {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (hfirst : M.firstLayer.HasRegularNorm) (hhidden : ∀ l ∈ M.hiddenLayers, l.HasRegularNorm)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (oneFn : Fin h × Fin w → ℝ) :
    Continuous (M.evalWithAct σ oneFn) := by
  have h1 : Continuous (M.firstLayer.eval σ oneFn) :=
    M.firstLayer.continuous_eval hfirst hσ oneFn
  have hfinal : Continuous (M.finalHiddenWithAct σ oneFn) := by
    rw [show M.finalHiddenWithAct σ oneFn = fun u ↦
        M.hiddenLayers.foldl (fun state layer ↦ layer.eval σ oneFn state)
          (M.firstLayer.eval σ oneFn u) from funext (M.finalHiddenWithAct_def σ oneFn)]
    exact continuous_foldl_layers hσ oneFn M.hiddenLayers hhidden (M.firstLayer.eval σ oneFn) h1
  rw [show M.evalWithAct σ oneFn = M.readoutOp ∘ M.finalHiddenWithAct σ oneFn from
    funext (M.evalWithAct_def σ oneFn)]
  exact M.readoutOp.continuous_of_finiteDimensional.comp hfinal

theorem MgNOArch.continuous_eval {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (hfirst : M.firstLayer.HasRegularNorm) (hhidden : ∀ l ∈ M.hiddenLayers, l.HasRegularNorm)
    (oneFn : Fin h × Fin w → ℝ) : Continuous (M.eval oneFn) := by
  rw [show M.eval oneFn = M.evalWithAct gelu oneFn from funext (M.eval_def oneFn)]
  exact M.continuous_evalWithAct hfirst hhidden continuous_gelu oneFn

end Architecture

/-! ### 3. Parameter and Inference Complexity Bounds -/

section Complexity

/-- Non-multigrid local parameter count of an `MgNOLayer`: `cout * cin` entries for `localMix`,
`cout` entries for `bias`, and `2 * cout` entries (`lnGamma`, `lnBeta`) when layer normalization
is enabled. -/
def MgNOLayer.localParamCount {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout) : ℕ :=
  cout * cin + cout + if layer.useLayerNorm then 2 * cout else 0

@[simp]
theorem MgNOLayer.localParamCount_def {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout) :
    layer.localParamCount = cout * cin + cout + if layer.useLayerNorm then 2 * cout else 0 := by
  unfold MgNOLayer.localParamCount; rfl

/-- Non-multigrid local multiply-add operation count of an `MgNOLayer` on a `d × d` spatial grid:
`d^2 * cout * cin` for `channelMix` plus `d^2 * cout` for `biasGrid`. -/
def MgNOLayer.localFlopCount {h w cin cout : ℕ} (d : ℕ) (_layer : MgNOLayer h w cin cout) : ℕ :=
  d ^ 2 * cout * cin + d ^ 2 * cout

@[simp]
theorem MgNOLayer.localFlopCount_def {h w cin cout : ℕ} (d : ℕ) (layer : MgNOLayer h w cin cout) :
    layer.localFlopCount d = d ^ 2 * cout * cin + d ^ 2 * cout := by
  unfold MgNOLayer.localFlopCount; rfl

/-- Total parameter count of an `MgNOArch` given the parameter counts of `W^1_{Mg}`, the hidden
multigrid operators `[W^2_{Mg}, ..., W^L_{Mg}]`, and `W^{L+1}_{Mg}`. -/
def MgNOArch.totalParamCount {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (mgFirstParams : ℕ) (mgHiddenParams : List ℕ) (mgReadoutParams : ℕ) : ℕ :=
  mgFirstParams + M.firstLayer.localParamCount +
    (List.zipWith (fun layer p ↦ p + layer.localParamCount) M.hiddenLayers mgHiddenParams).sum +
    mgReadoutParams

theorem MgNOArch.totalParamCount_def {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (mgFirstParams : ℕ) (mgHiddenParams : List ℕ) (mgReadoutParams : ℕ) :
    M.totalParamCount mgFirstParams mgHiddenParams mgReadoutParams =
      mgFirstParams + M.firstLayer.localParamCount +
        (List.zipWith (fun layer p ↦ p + layer.localParamCount)
          M.hiddenLayers mgHiddenParams).sum + mgReadoutParams := by
  unfold MgNOArch.totalParamCount; rfl

/-- Total multiply-add inference operation count of an `MgNOArch` on a `d × d` spatial grid. -/
def MgNOArch.totalFlopCount {h w cin n cout : ℕ} (d : ℕ) (M : MgNOArch h w cin n cout)
    (mgFirstFlops : ℕ) (mgHiddenFlops : List ℕ) (mgReadoutFlops : ℕ) : ℕ :=
  mgFirstFlops + M.firstLayer.localFlopCount d +
    (List.zipWith (fun layer f ↦ f + layer.localFlopCount d) M.hiddenLayers mgHiddenFlops).sum +
    mgReadoutFlops

theorem MgNOArch.totalFlopCount_def {h w cin n cout : ℕ} (d : ℕ) (M : MgNOArch h w cin n cout)
    (mgFirstFlops : ℕ) (mgHiddenFlops : List ℕ) (mgReadoutFlops : ℕ) :
    M.totalFlopCount d mgFirstFlops mgHiddenFlops mgReadoutFlops =
      mgFirstFlops + M.firstLayer.localFlopCount d +
        (List.zipWith (fun layer f ↦ f + layer.localFlopCount d)
          M.hiddenLayers mgHiddenFlops).sum + mgReadoutFlops := by
  unfold MgNOArch.totalFlopCount; rfl

private theorem zipWith_param_sum_le {h w n : ℕ} (hn : 1 ≤ n) (bound : ℕ) :
    ∀ (layers : List (MgNOLayer h w n n)) (ps : List ℕ),
      ps.length = layers.length → (∀ p ∈ ps, p ≤ bound) →
      (List.zipWith (fun layer p ↦ p + layer.localParamCount) layers ps).sum ≤
        layers.length * (bound + 4 * n ^ 2)
  | [], [], _, _ => by simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | layer :: layers, p :: ps, hlen, hp => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hp0 : p ≤ bound := hp p List.mem_cons_self
      have hih := zipWith_param_sum_le hn bound layers ps hlen
        fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
      have hloc : layer.localParamCount ≤ 4 * n ^ 2 := by
        rw [MgNOLayer.localParamCount_def]; split_ifs <;> nlinarith
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      nlinarith

private theorem zipWith_flop_sum_le {h w n : ℕ} (d : ℕ) (hn : 1 ≤ n) (bound : ℕ) :
    ∀ (layers : List (MgNOLayer h w n n)) (fs : List ℕ),
      fs.length = layers.length → (∀ f ∈ fs, f ≤ bound) →
      (List.zipWith (fun layer f ↦ f + layer.localFlopCount d) layers fs).sum ≤
        layers.length * (bound + 2 * d ^ 2 * n ^ 2)
  | [], [], _, _ => by simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | layer :: layers, f :: fs, hlen, hf => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hf0 : f ≤ bound := hf f List.mem_cons_self
      have hih := zipWith_flop_sum_le d hn bound layers fs hlen
        fun g hg ↦ hf g (List.mem_cons_of_mem f hg)
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have hdn : d ^ 2 * n ≤ d ^ 2 * n ^ 2 := Nat.mul_le_mul_left (d ^ 2) hn2
      have hloc : layer.localFlopCount d ≤ 2 * d ^ 2 * n ^ 2 := by
        rw [MgNOLayer.localFlopCount_def]; linarith [show d ^ 2 * n * n = d ^ 2 * n ^ 2 by ring]
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      nlinarith

/-- Total parameter bound `O((logLevels + 1) * n^2 * (L + 1))` for an `L`-hidden-layer `MgNOArch`
when each multigrid linear operator `W^ℓ_{Mg}` (`ℓ = 1, ..., L + 1`) uses at most
`C_W * logLevels * n^2` parameters. -/
theorem MgNOArch.totalParamCount_le {h w cin n cout : ℕ} (M : MgNOArch h w cin n cout)
    (hcin : cin ≤ n) (hn : 1 ≤ n)
    (C_W logLevels mgFirstParams : ℕ) (mgHiddenParams : List ℕ) (mgReadoutParams : ℕ)
    (hlen : mgHiddenParams.length = M.hiddenLayers.length)
    (hfirst : mgFirstParams ≤ C_W * logLevels * n ^ 2)
    (hhidden : ∀ p ∈ mgHiddenParams, p ≤ C_W * logLevels * n ^ 2)
    (hreadout : mgReadoutParams ≤ C_W * logLevels * n ^ 2) :
    M.totalParamCount mgFirstParams mgHiddenParams mgReadoutParams ≤
      (C_W * logLevels + 4) * n ^ 2 * (M.numHiddenLayers + 1) := by
  rw [MgNOArch.totalParamCount_def, MgNOArch.numHiddenLayers_def]
  have hloc1 : M.firstLayer.localParamCount ≤ 4 * n ^ 2 := by
    rw [MgNOLayer.localParamCount_def]; split_ifs <;> nlinarith
  have hsum := zipWith_param_sum_le hn (C_W * logLevels * n ^ 2)
    M.hiddenLayers mgHiddenParams hlen hhidden
  nlinarith

/-- Total inference operation bound `O(d^2 * n^2 * (L + 1))` for an `L`-hidden-layer `MgNOArch` on
a `d × d` spatial grid when each `W^ℓ_{Mg}` (`ℓ = 1, ..., L + 1`) requires at most
`C_F * d^2 * n^2` multiply-add operations. -/
theorem MgNOArch.totalFlopCount_le {h w cin n cout : ℕ} (d : ℕ) (M : MgNOArch h w cin n cout)
    (hcin : cin ≤ n) (hn : 1 ≤ n)
    (C_F mgFirstFlops : ℕ) (mgHiddenFlops : List ℕ) (mgReadoutFlops : ℕ)
    (hlen : mgHiddenFlops.length = M.hiddenLayers.length)
    (hfirst : mgFirstFlops ≤ C_F * d ^ 2 * n ^ 2)
    (hhidden : ∀ f ∈ mgHiddenFlops, f ≤ C_F * d ^ 2 * n ^ 2)
    (hreadout : mgReadoutFlops ≤ C_F * d ^ 2 * n ^ 2) :
    M.totalFlopCount d mgFirstFlops mgHiddenFlops mgReadoutFlops ≤
      (C_F + 2) * d ^ 2 * n ^ 2 * (M.numHiddenLayers + 1) := by
  rw [MgNOArch.totalFlopCount_def, MgNOArch.numHiddenLayers_def]
  have hloc1 : M.firstLayer.localFlopCount d ≤ 2 * d ^ 2 * n ^ 2 := by
    rw [MgNOLayer.localFlopCount_def]
    have h1 : n * cin ≤ n ^ 2 := by nlinarith
    have h2 : n ≤ n ^ 2 := by nlinarith
    nlinarith [sq_nonneg d]
  have hsum := zipWith_flop_sum_le d hn (C_F * d ^ 2 * n ^ 2)
    M.hiddenLayers mgHiddenFlops hlen hhidden
  nlinarith

end Complexity

/-! ### 4. Boundary-Preserving Discretization Theorems -/

/-! #### 4a. Homogeneous Dirichlet Boundary Condition and Sharpness of `B^1 = 0` -/

section DirichletBoundary

/-- Boundary node predicate on a 2D nodal grid `Fin h × Fin w`, identifying the four edges
`i = 0`, `i = h - 1`, `j = 0`, and `j = w - 1`. -/
def IsBoundaryNode {h w : ℕ} (p : Fin h × Fin w) : Prop :=
  p.1.1 = 0 ∨ p.1.1 + 1 = h ∨ p.2.1 = 0 ∨ p.2.1 + 1 = w

@[simp]
theorem isBoundaryNode_iff {h w : ℕ} (p : Fin h × Fin w) :
    IsBoundaryNode p ↔ p.1.1 = 0 ∨ p.1.1 + 1 = h ∨ p.2.1 = 0 ∨ p.2.1 + 1 = w := by
  unfold IsBoundaryNode; rfl

/-- Decidability of `IsBoundaryNode` on `Fin h × Fin w`. -/
instance instDecidablePredIsBoundaryNode {h w : ℕ} :
    DecidablePred (IsBoundaryNode (h := h) (w := w)) :=
  fun p ↦ by rw [isBoundaryNode_iff]; infer_instance

/-- Homogeneous Dirichlet boundary condition on `Grid2D h w c`: all channel values vanish at every
boundary node of `Fin h × Fin w`. -/
def VanishesOnBoundary {h w c : ℕ} (u : Grid2D h w c) : Prop :=
  ∀ p : Fin h × Fin w, IsBoundaryNode p → ∀ k : Fin c, u p k = 0

theorem vanishesOnBoundary_iff {h w c : ℕ} (u : Grid2D h w c) :
    VanishesOnBoundary u ↔ ∀ p : Fin h × Fin w, IsBoundaryNode p → ∀ k : Fin c, u p k = 0 := by
  unfold VanishesOnBoundary; rfl

theorem vanishesOnBoundary_zero {h w c : ℕ} :
    VanishesOnBoundary (0 : Grid2D h w c) := fun _ _ _ ↦ rfl

theorem vanishesOnBoundary_add {h w c : ℕ} {u v : Grid2D h w c}
    (hu : VanishesOnBoundary u) (hv : VanishesOnBoundary v) :
    VanishesOnBoundary (u + v) := fun p hp k ↦ by simp [hu p hp k, hv p hp k]

theorem vanishesOnBoundary_smul {h w c : ℕ} (a : ℝ) {u : Grid2D h w c}
    (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (a • u) := fun p hp k ↦ by simp [hu p hp k]

/-- Interior nodal unit mask `1_bc(x)` for homogeneous Dirichlet boundary conditions: equals `0`
on boundary nodes and `1` at every strict interior node. -/
def dirichletMask {h w : ℕ} (p : Fin h × Fin w) : ℝ :=
  if IsBoundaryNode p then 0 else 1

theorem dirichletMask_def {h w : ℕ} (p : Fin h × Fin w) :
    dirichletMask p = if IsBoundaryNode p then 0 else 1 := by
  unfold dirichletMask; rfl

theorem dirichletMask_of_isBoundaryNode {h w : ℕ} {p : Fin h × Fin w} (hp : IsBoundaryNode p) :
    dirichletMask p = 0 := by
  rw [dirichletMask_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

theorem dirichletMask_of_not_isBoundaryNode {h w : ℕ} {p : Fin h × Fin w}
    (hp : ¬ IsBoundaryNode p) :
    dirichletMask p = 1 := by
  rw [dirichletMask_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- Project a multi-channel grid onto interior Dirichlet degrees of freedom by zeroing boundary
nodes. -/
def maskDirichletGrid {h w c : ℕ} (u : Grid2D h w c) : Grid2D h w c :=
  fun p k ↦ dirichletMask p * u p k

@[simp]
theorem maskDirichletGrid_apply {h w c : ℕ} (u : Grid2D h w c)
    (p : Fin h × Fin w) (k : Fin c) :
    maskDirichletGrid u p k = dirichletMask p * u p k := by
  unfold maskDirichletGrid; rfl

/-- `maskDirichletGrid` as an `ℝ`-linear map on `Grid2D h w c`. -/
def maskDirichletGridLM {h w c : ℕ} : Grid2D h w c →ₗ[ℝ] Grid2D h w c where
  toFun := maskDirichletGrid
  map_add' u v := by ext p k; simp [mul_add]
  map_smul' a u := by ext p k; simp [mul_left_comm]

@[simp]
theorem maskDirichletGridLM_apply {h w c : ℕ} (u : Grid2D h w c) :
    maskDirichletGridLM u = maskDirichletGrid u := by
  unfold maskDirichletGridLM; rfl

theorem vanishesOnBoundary_maskDirichletGrid {h w c : ℕ} (u : Grid2D h w c) :
    VanishesOnBoundary (maskDirichletGrid u) :=
  fun p hp k ↦ by rw [maskDirichletGrid_apply, dirichletMask_of_isBoundaryNode hp, zero_mul]

/-- Ghost-cell zero-padding identity for `padGrid2D .dirichlet`: every out-of-bounds integer
coordinate `(r, s)` outside `[0, h) × [0, w)` evaluates to `0`. -/
theorem padGrid2D_dirichlet_eq_zero_of_outside {h w c : ℕ} (u : Grid2D h w c)
    (r s : ℤ) (k : Fin c) (hout : r < 0 ∨ (h : ℤ) ≤ r ∨ s < 0 ∨ (w : ℤ) ≤ s) :
    padGrid2D .dirichlet u r s k = 0 := by
  rw [padGrid2D_dirichlet_eq]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem vanishesOnBoundary_applyGridAct {h w c : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {u : Grid2D h w c} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (applyGridAct σ u) :=
  fun p hp k ↦ by rw [applyGridAct_apply, hu p hp k, hσ]

theorem vanishesOnBoundary_applyGridAct_gelu {h w c : ℕ}
    {u : Grid2D h w c} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (applyGridAct gelu u) :=
  vanishesOnBoundary_applyGridAct gelu_zero hu

theorem vanishesOnBoundary_channelMix {h w cout cin : ℕ}
    (B : Matrix (Fin cout) (Fin cin) ℝ) {u : Grid2D h w cin} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (channelMix B u) :=
  fun p hp i ↦ by
    rw [channelMix_apply]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hu p hp j, mul_zero]

theorem vanishesOnBoundary_biasGrid {h w n : ℕ} (b : Fin n → ℝ)
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0) :
    VanishesOnBoundary (biasGrid b oneFn) :=
  fun p hp i ↦ by rw [biasGrid_apply, hone p hp, mul_zero]

theorem MgNOLayer.vanishesOnBoundary_eval_first {h w cin n : ℕ}
    (layer : MgNOLayer h w cin n) (hln : layer.useLayerNorm = false) (hb1 : layer.localMix = 0)
    (hmg : ∀ u : Grid2D h w cin, VanishesOnBoundary (layer.mgOp u))
    {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0)
    (u : Grid2D h w cin) :
    VanishesOnBoundary (layer.eval σ oneFn u) := by
  rw [layer.eval_of_useLayerNorm_false hln, hb1, channelMix_zero_matrix, add_zero]
  exact vanishesOnBoundary_applyGridAct hσ
    (vanishesOnBoundary_add (hmg u) (vanishesOnBoundary_biasGrid layer.bias hone))

theorem MgNOLayer.vanishesOnBoundary_eval_step {h w n : ℕ}
    (layer : MgNOLayer h w n n) (hln : layer.useLayerNorm = false)
    (hmg : ∀ v : Grid2D h w n, VanishesOnBoundary v → VanishesOnBoundary (layer.mgOp v))
    {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0)
    {v : Grid2D h w n} (hv : VanishesOnBoundary v) :
    VanishesOnBoundary (layer.eval σ oneFn v) := by
  rw [layer.eval_of_useLayerNorm_false hln]
  exact vanishesOnBoundary_applyGridAct hσ
    (vanishesOnBoundary_add
      (vanishesOnBoundary_add (hmg v hv) (vanishesOnBoundary_channelMix layer.localMix hv))
      (vanishesOnBoundary_biasGrid layer.bias hone))

private theorem vanishesOnBoundary_foldl {h w n : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0) :
    ∀ (layers : List (MgNOLayer h w n n)) (state : Grid2D h w n),
      (∀ layer ∈ layers, layer.useLayerNorm = false) →
      (∀ layer ∈ layers, ∀ v, VanishesOnBoundary v → VanishesOnBoundary (layer.mgOp v)) →
      VanishesOnBoundary state →
      VanishesOnBoundary (layers.foldl (fun s l ↦ l.eval σ oneFn s) state)
  | [], _, _, _, hstate => hstate
  | layer :: rest, state, hln, hmg, hstate =>
      vanishesOnBoundary_foldl hσ hone rest (layer.eval σ oneFn state)
        (fun l hl ↦ hln l (List.mem_cons_of_mem layer hl))
        (fun l hl ↦ hmg l (List.mem_cons_of_mem layer hl))
        (layer.vanishesOnBoundary_eval_step (hln layer List.mem_cons_self)
          (hmg layer List.mem_cons_self) hσ hone hstate)

private theorem vanishesOnBoundary_scanl {h w n : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0) :
    ∀ (layers : List (MgNOLayer h w n n)) (state : Grid2D h w n),
      (∀ layer ∈ layers, layer.useLayerNorm = false) →
      (∀ layer ∈ layers, ∀ v, VanishesOnBoundary v → VanishesOnBoundary (layer.mgOp v)) →
      VanishesOnBoundary state →
      ∀ s ∈ layers.scanl (fun s l ↦ l.eval σ oneFn s) state, VanishesOnBoundary s
  | [], _, _, _, hstate, _, hs => by
      simp only [List.scanl_nil, List.mem_singleton] at hs; exact hs ▸ hstate
  | layer :: rest, state, hln, hmg, hstate, s, hs => by
      simp only [List.scanl_cons, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact hstate
      · exact vanishesOnBoundary_scanl hσ hone rest (layer.eval σ oneFn state)
          (fun l hl ↦ hln l (List.mem_cons_of_mem layer hl))
          (fun l hl ↦ hmg l (List.mem_cons_of_mem layer hl))
          (layer.vanishesOnBoundary_eval_step (hln layer List.mem_cons_self)
            (hmg layer List.mem_cons_self) hσ hone hstate) s hs'

/-- **Dirichlet Boundary Preservation Theorem (Hidden Trajectory)**: when `B^1 = 0`, `oneFn`
vanishes on boundary nodes, `W^1_{Mg}` maps arbitrary inputs to boundary-vanishing grids, and
subsequent `W^ℓ_{Mg}` preserve `VanishesOnBoundary`, every hidden state `h^1(u), ..., h^L(u)` of
`MgNOArch` vanishes on the boundary for **every** input `u` and **arbitrary** weights `B^2..B^L`
and `b^1..b^L`. -/
theorem MgNOArch.vanishesOnBoundary_hiddenStates_of_b1_zero {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (hln1 : M.firstLayer.useLayerNorm = false)
    (hlnH : ∀ l ∈ M.hiddenLayers, l.useLayerNorm = false) (hb1 : M.firstLayer.localMix = 0)
    (hmg1 : ∀ u : Grid2D h w cin, VanishesOnBoundary (M.firstLayer.mgOp u))
    (hmgH : ∀ l ∈ M.hiddenLayers, ∀ v, VanishesOnBoundary v → VanishesOnBoundary (l.mgOp v))
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0)
    (u : Grid2D h w cin) :
    ∀ s ∈ M.hiddenStatesWithAct gelu oneFn u, VanishesOnBoundary s := by
  rw [MgNOArch.hiddenStatesWithAct_def]
  exact vanishesOnBoundary_scanl gelu_zero hone M.hiddenLayers
    (M.firstLayer.eval gelu oneFn u) hlnH hmgH
    (M.firstLayer.vanishesOnBoundary_eval_first hln1 hb1 hmg1 gelu_zero hone u)

/-- **Dirichlet Boundary Preservation Theorem (`MgNO` Output)**: without training (`B^2..B^L` and
`b^1..b^L` arbitrary), setting `B^1 = 0` and choosing `oneFn` vanishing on the boundary ensures
that `M.eval oneFn u` satisfies homogeneous Dirichlet boundary conditions for **every** input `u`
(including PDE inputs that are strictly positive on `∂Ω`, such as Darcy permeability fields). -/
theorem MgNOArch.vanishesOnBoundary_eval_of_b1_zero {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (hln1 : M.firstLayer.useLayerNorm = false)
    (hlnH : ∀ l ∈ M.hiddenLayers, l.useLayerNorm = false) (hb1 : M.firstLayer.localMix = 0)
    (hmg1 : ∀ u : Grid2D h w cin, VanishesOnBoundary (M.firstLayer.mgOp u))
    (hmgH : ∀ l ∈ M.hiddenLayers, ∀ v, VanishesOnBoundary v → VanishesOnBoundary (l.mgOp v))
    (hreadout : ∀ v : Grid2D h w n, VanishesOnBoundary v → VanishesOnBoundary (M.readoutOp v))
    {oneFn : Fin h × Fin w → ℝ} (hone : ∀ p, IsBoundaryNode p → oneFn p = 0)
    (u : Grid2D h w cin) :
    VanishesOnBoundary (M.eval oneFn u) := by
  rw [MgNOArch.eval_def, MgNOArch.evalWithAct_def, MgNOArch.finalHiddenWithAct_def]
  exact hreadout _ (vanishesOnBoundary_foldl gelu_zero hone M.hiddenLayers
    (M.firstLayer.eval gelu oneFn u) hlnH hmgH
    (M.firstLayer.vanishesOnBoundary_eval_first hln1 hb1 hmg1 gelu_zero hone u))

/-- **Sharpness of `B^1 = 0` for Dirichlet Boundary Preservation**: there exist an explicit
`3 × 3` single-channel `MgNOArch` and a positive Darcy-like input `u = 1` satisfying every
hypothesis of `MgNOArch.vanishesOnBoundary_eval_of_b1_zero` *except* `B^1 = 0` (`B^1 = 1 ≠ 0`)
such that `G_θ(u)` is positive at boundary node `(0, 0)` and violates `VanishesOnBoundary`. -/
theorem exists_b1_nonzero_breaks_dirichlet_bc :
    ∃ (M : MgNOArch 3 3 1 1 1) (u : Grid2D 3 3 1),
      M.firstLayer.useLayerNorm = false ∧
      (∀ layer ∈ M.hiddenLayers, layer.useLayerNorm = false) ∧
      M.firstLayer.localMix ≠ 0 ∧
      (∀ v : Grid2D 3 3 1, VanishesOnBoundary (M.firstLayer.mgOp v)) ∧
      (∀ v : Grid2D 3 3 1, VanishesOnBoundary v → VanishesOnBoundary (M.readoutOp v)) ∧
      (∀ p : Fin 3 × Fin 3, ∀ k : Fin 1, 0 < u p k) ∧
      ¬ VanishesOnBoundary (M.eval dirichletMask u) := by
  let fl : MgNOLayer 3 3 1 1 :=
    { mgOp := 0, localMix := 1, bias := 0,
      useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
  let M : MgNOArch 3 3 1 1 1 :=
    { firstLayer := fl, hiddenLayers := [], readoutOp := LinearMap.id }
  let u : Grid2D 3 3 1 := fun _ _ ↦ 1
  refine ⟨M, u, rfl, by simp [M], ?_, fun _ ↦ vanishesOnBoundary_zero,
    fun _ hv ↦ hv, fun _ _ ↦ zero_lt_one, ?_⟩
  · intro hzero
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
      congrFun (congrFun hzero 0) 0
    norm_num at h10
  · intro hvan
    have hbnd : IsBoundaryNode ((0, 0) : Fin 3 × Fin 3) := Or.inl rfl
    have hval := hvan (0, 0) hbnd 0
    have heval : M.eval dirichletMask u (0, 0) 0 = gelu 1 := by
      change (MgNOArch.mk fl [] LinearMap.id).eval dirichletMask u (0, 0) 0 = gelu 1
      rw [MgNOArch.eval_nil_hidden, LinearMap.id_apply, fl.eval_of_useLayerNorm_false rfl]
      simp [fl, u, channelMix_apply]
    rw [heval] at hval
    exact (ne_of_gt (gelu_pos_of_pos zero_lt_one)) hval

end DirichletBoundary

/-! #### 4b. Homogeneous Neumann Boundary Condition and Reflection Indexing -/

section NeumannBoundary

/-- Boundary-adjacent normal index pair on `Fin h × Fin w` across the four boundary edges:
`((0, j), (1, j))`, `((h - 1, j), (h - 2, j))`, `((i, 0), (i, 1))`, and
`((i, w - 1), (i, w - 2))`. -/
def IsNeumannNormalPair {h w : ℕ} (p₀ p₁ : Fin h × Fin w) : Prop :=
  (p₀.2 = p₁.2 ∧ (p₀.1.1 = 0 ∧ p₁.1.1 = 1 ∨ p₀.1.1 + 1 = h ∧ p₁.1.1 + 2 = h)) ∨
  (p₀.1 = p₁.1 ∧ (p₀.2.1 = 0 ∧ p₁.2.1 = 1 ∨ p₀.2.1 + 1 = w ∧ p₁.2.1 + 2 = w))

@[simp]
theorem isNeumannNormalPair_iff {h w : ℕ} (p₀ p₁ : Fin h × Fin w) :
    IsNeumannNormalPair p₀ p₁ ↔
      (p₀.2 = p₁.2 ∧ (p₀.1.1 = 0 ∧ p₁.1.1 = 1 ∨ p₀.1.1 + 1 = h ∧ p₁.1.1 + 2 = h)) ∨
      (p₀.1 = p₁.1 ∧ (p₀.2.1 = 0 ∧ p₁.2.1 = 1 ∨ p₀.2.1 + 1 = w ∧ p₁.2.1 + 2 = w)) := by
  unfold IsNeumannNormalPair; rfl

/-- Discrete homogeneous Neumann (zero normal finite-difference) boundary condition on
`Grid2D h w c`: every boundary node agrees across all channels with its inward normal neighbor. -/
def HasZeroNormalDiff {h w c : ℕ} (u : Grid2D h w c) : Prop :=
  ∀ p₀ p₁ : Fin h × Fin w, IsNeumannNormalPair p₀ p₁ → u p₀ = u p₁

theorem hasZeroNormalDiff_iff {h w c : ℕ} (u : Grid2D h w c) :
    HasZeroNormalDiff u ↔ ∀ p₀ p₁ : Fin h × Fin w, IsNeumannNormalPair p₀ p₁ → u p₀ = u p₁ := by
  unfold HasZeroNormalDiff; rfl

/-- Four-edge characterization of `HasZeroNormalDiff` on grids of spatial size `h, w ≥ 2`. -/
theorem hasZeroNormalDiff_iff_edges {h w c : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (u : Grid2D h w c) :
    HasZeroNormalDiff u ↔
      (∀ (j : Fin w) (k : Fin c), u (⟨0, by omega⟩, j) k = u (⟨1, by omega⟩, j) k) ∧
      (∀ (j : Fin w) (k : Fin c), u (⟨h - 1, by omega⟩, j) k = u (⟨h - 2, by omega⟩, j) k) ∧
      (∀ (i : Fin h) (k : Fin c), u (i, ⟨0, by omega⟩) k = u (i, ⟨1, by omega⟩) k) ∧
      (∀ (i : Fin h) (k : Fin c), u (i, ⟨w - 1, by omega⟩) k = u (i, ⟨w - 2, by omega⟩) k) := by
  have hh0 : 0 < h := by omega
  have hh1 : 1 < h := by omega
  have hhm1 : h - 1 < h := by omega
  have hhm2 : h - 2 < h := by omega
  have hheq : (⟨h - 1, hhm1⟩ : Fin h).1 + 1 = h ∧ (⟨h - 2, hhm2⟩ : Fin h).1 + 2 = h :=
    ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hw0 : 0 < w := by omega
  have hw1 : 1 < w := by omega
  have hwm1 : w - 1 < w := by omega
  have hwm2 : w - 2 < w := by omega
  have hweq : (⟨w - 1, hwm1⟩ : Fin w).1 + 1 = w ∧ (⟨w - 2, hwm2⟩ : Fin w).1 + 2 = w :=
    ⟨by dsimp only; omega, by dsimp only; omega⟩
  rw [hasZeroNormalDiff_iff]
  constructor
  · intro hnd
    refine ⟨fun j k ↦ congrFun (hnd (⟨0, hh0⟩, j) (⟨1, hh1⟩, j)
        (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)) k,
      fun j k ↦ congrFun (hnd (⟨h - 1, hhm1⟩, j) (⟨h - 2, hhm2⟩, j)
        (Or.inl ⟨rfl, Or.inr hheq⟩)) k,
      fun i k ↦ congrFun (hnd (i, ⟨0, hw0⟩) (i, ⟨1, hw1⟩)
        (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)) k,
      fun i k ↦ congrFun (hnd (i, ⟨w - 1, hwm1⟩) (i, ⟨w - 2, hwm2⟩)
        (Or.inr ⟨rfl, Or.inr hweq⟩)) k⟩
  · rintro ⟨htop, hbot, hleft, hright⟩ ⟨i₀, j₀⟩ ⟨i₁, j₁⟩ (⟨hj, hrow⟩ | ⟨hi, hcol⟩)
    · dsimp only at hj hrow; subst hj; ext k
      rcases hrow with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩
      · have e0 : i₀ = ⟨0, hh0⟩ := Fin.ext hi0
        have e1 : i₁ = ⟨1, hh1⟩ := Fin.ext hi1
        rw [e0, e1]; exact htop j₀ k
      · have e0 : i₀ = ⟨h - 1, hhm1⟩ := Fin.ext (by dsimp only; omega)
        have e1 : i₁ = ⟨h - 2, hhm2⟩ := Fin.ext (by dsimp only; omega)
        rw [e0, e1]; exact hbot j₀ k
    · dsimp only at hi hcol; subst hi; ext k
      rcases hcol with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
      · have e0 : j₀ = ⟨0, hw0⟩ := Fin.ext hj0
        have e1 : j₁ = ⟨1, hw1⟩ := Fin.ext hj1
        rw [e0, e1]; exact hleft i₀ k
      · have e0 : j₀ = ⟨w - 1, hwm1⟩ := Fin.ext (by dsimp only; omega)
        have e1 : j₁ = ⟨w - 2, hwm2⟩ := Fin.ext (by dsimp only; omega)
        rw [e0, e1]; exact hright i₀ k

/-- Period-`2n` symmetric reflection coordinate map `ℤ → Fin n` underlying Neumann ghost-cell
padding (`-1 ↦ 0` and `n ↦ n - 1`). -/
def neumannReflectIdx (n : ℕ) [NeZero n] (r : ℤ) : Fin n :=
  let rr : ℕ := (r % (2 * n : ℤ)).toNat
  let r' : ℕ := if rr < n then rr else 2 * n - 1 - rr
  ⟨r', by
    dsimp [r', rr]
    have hpos : (0 : ℤ) < 2 * n := by have := NeZero.pos n; omega
    have h1 := Int.emod_nonneg r hpos.ne'
    have h2 := Int.emod_lt_of_pos r hpos
    split_ifs <;> omega⟩

theorem neumannReflectIdx_val (n : ℕ) [NeZero n] (r : ℤ) :
    (neumannReflectIdx n r).1 =
      let rr : ℕ := (r % (2 * n : ℤ)).toNat
      if rr < n then rr else 2 * n - 1 - rr := by
  unfold neumannReflectIdx; rfl

@[simp]
theorem neumannReflectIdx_natCast_fin (n : ℕ) [NeZero n] (i : Fin n) :
    neumannReflectIdx n (i.1 : ℤ) = i := by
  unfold neumannReflectIdx; ext
  have hrm : ((i.1 : ℤ) % (2 * n : ℤ)).toNat = i.1 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  simp [hrm, i.isLt]

/-- Left ghost-cell zero-flux reflection identity: `neumannReflectIdx n (-1) = 0`. -/
@[simp]
theorem neumannReflectIdx_neg_one (n : ℕ) [NeZero n] :
    neumannReflectIdx n (-1) = ⟨0, NeZero.pos n⟩ := by
  unfold neumannReflectIdx; ext
  have hn : 0 < n := NeZero.pos n
  have hmod : (-1 : ℤ) % (2 * n : ℤ) = 2 * (n : ℤ) - 1 := by
    rw [show (-1 : ℤ) = (2 * (n : ℤ) - 1) + (-1) * (2 * (n : ℤ)) by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hrr : ((-1 : ℤ) % (2 * n : ℤ)).toNat = 2 * n - 1 := by rw [hmod]; omega
  simp only [hrr]; split_ifs <;> omega

/-- Right ghost-cell zero-flux reflection identity: `neumannReflectIdx n n = n - 1`. -/
@[simp]
theorem neumannReflectIdx_natCast_self (n : ℕ) [NeZero n] :
    neumannReflectIdx n (n : ℤ) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  unfold neumannReflectIdx; ext
  have hn : 0 < n := NeZero.pos n
  have hrr : ((n : ℤ) % (2 * n : ℤ)).toNat = n := by
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  simp only [hrr, lt_irrefl, ↓reduceIte]; omega

theorem hasZeroNormalDiff_zero {h w c : ℕ} :
    HasZeroNormalDiff (0 : Grid2D h w c) := fun _ _ _ ↦ rfl

theorem hasZeroNormalDiff_add {h w c : ℕ} {u v : Grid2D h w c}
    (hu : HasZeroNormalDiff u) (hv : HasZeroNormalDiff v) :
    HasZeroNormalDiff (u + v) :=
  fun p₀ p₁ hp ↦ by ext k; simp [congrFun (hu p₀ p₁ hp) k, congrFun (hv p₀ p₁ hp) k]

theorem hasZeroNormalDiff_applyGridAct {h w c : ℕ} (σ : ℝ → ℝ)
    {u : Grid2D h w c} (hu : HasZeroNormalDiff u) :
    HasZeroNormalDiff (applyGridAct σ u) :=
  fun p₀ p₁ hp ↦ by ext k; simp [applyGridAct_apply, congrFun (hu p₀ p₁ hp) k]

theorem hasZeroNormalDiff_layerNormGrid2D {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    {u : Grid2D h w c} (hu : HasZeroNormalDiff u) :
    HasZeroNormalDiff (layerNormGrid2D ε γ β u) :=
  fun p₀ p₁ hp ↦ by ext k; simp [layerNormGrid2D_apply, hu p₀ p₁ hp]

theorem hasZeroNormalDiff_channelMix {h w cout cin : ℕ}
    (B : Matrix (Fin cout) (Fin cin) ℝ) {u : Grid2D h w cin} (hu : HasZeroNormalDiff u) :
    HasZeroNormalDiff (channelMix B u) :=
  fun p₀ p₁ hp ↦ by ext i; simp [channelMix_apply, hu p₀ p₁ hp]

theorem hasZeroNormalDiff_biasGrid_const {h w n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    HasZeroNormalDiff (biasGrid (h := h) (w := w) b (fun _ ↦ c)) :=
  fun _ _ _ ↦ by ext i; simp [biasGrid_apply]

theorem MgNOLayer.hasZeroNormalDiff_eval_first {h w cin n : ℕ}
    (layer : MgNOLayer h w cin n) (hb1 : layer.localMix = 0)
    (hmg : ∀ u : Grid2D h w cin, HasZeroNormalDiff (layer.mgOp u))
    (σ : ℝ → ℝ) (u : Grid2D h w cin) :
    HasZeroNormalDiff (layer.eval σ (fun _ ↦ 1) u) := by
  rw [MgNOLayer.eval_def, MgNOLayer.preAct_def, hb1, channelMix_zero_matrix, add_zero]
  have hmain : HasZeroNormalDiff
      (if layer.useLayerNorm then
          layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
        else layer.mgOp u) := by
    split_ifs
    · exact hasZeroNormalDiff_layerNormGrid2D _ _ _ (hmg u)
    · exact hmg u
  exact hasZeroNormalDiff_applyGridAct σ
    (hasZeroNormalDiff_add hmain (hasZeroNormalDiff_biasGrid_const layer.bias 1))

theorem MgNOLayer.hasZeroNormalDiff_eval_step {h w n : ℕ}
    (layer : MgNOLayer h w n n)
    (hmg : ∀ v : Grid2D h w n, HasZeroNormalDiff v → HasZeroNormalDiff (layer.mgOp v))
    (σ : ℝ → ℝ) {v : Grid2D h w n} (hv : HasZeroNormalDiff v) :
    HasZeroNormalDiff (layer.eval σ (fun _ ↦ 1) v) := by
  rw [MgNOLayer.eval_def, MgNOLayer.preAct_def]
  have hmain : HasZeroNormalDiff
      (if layer.useLayerNorm then
          layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp v)
        else layer.mgOp v) := by
    split_ifs
    · exact hasZeroNormalDiff_layerNormGrid2D _ _ _ (hmg v hv)
    · exact hmg v hv
  exact hasZeroNormalDiff_applyGridAct σ
    (hasZeroNormalDiff_add
      (hasZeroNormalDiff_add hmain (hasZeroNormalDiff_channelMix layer.localMix hv))
      (hasZeroNormalDiff_biasGrid_const layer.bias 1))

private theorem hasZeroNormalDiff_foldl {h w n : ℕ} (σ : ℝ → ℝ) :
    ∀ (layers : List (MgNOLayer h w n n)) (state : Grid2D h w n),
      (∀ layer ∈ layers, ∀ v, HasZeroNormalDiff v → HasZeroNormalDiff (layer.mgOp v)) →
      HasZeroNormalDiff state →
      HasZeroNormalDiff (layers.foldl (fun s l ↦ l.eval σ (fun _ ↦ 1) s) state)
  | [], _, _, hstate => hstate
  | layer :: rest, state, hmg, hstate =>
      hasZeroNormalDiff_foldl σ rest (layer.eval σ (fun _ ↦ 1) state)
        (fun l hl ↦ hmg l (List.mem_cons_of_mem layer hl))
        (layer.hasZeroNormalDiff_eval_step (hmg layer List.mem_cons_self) σ hstate)

/-- **Neumann Boundary Preservation Theorem (`MgNO` Output)**: with or without channelwise layer
normalization, setting `B^1 = 0` and taking the constant spatial bias profile `1(x) = 1` ensures
that `M.eval (fun _ ↦ 1) u` satisfies `HasZeroNormalDiff` for **every** input `u` and
**arbitrary** weights `B^2..B^L`, `b^1..b^L`, and LayerNorm affine parameters. -/
theorem MgNOArch.hasZeroNormalDiff_eval_of_b1_zero {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (hb1 : M.firstLayer.localMix = 0)
    (hmg1 : ∀ u : Grid2D h w cin, HasZeroNormalDiff (M.firstLayer.mgOp u))
    (hmgH : ∀ layer ∈ M.hiddenLayers, ∀ v, HasZeroNormalDiff v → HasZeroNormalDiff (layer.mgOp v))
    (hreadout : ∀ v : Grid2D h w n, HasZeroNormalDiff v → HasZeroNormalDiff (M.readoutOp v))
    (u : Grid2D h w cin) :
    HasZeroNormalDiff (M.eval (fun _ ↦ 1) u) := by
  rw [MgNOArch.eval_def, MgNOArch.evalWithAct_def, MgNOArch.finalHiddenWithAct_def]
  exact hreadout _ (hasZeroNormalDiff_foldl gelu M.hiddenLayers
    (M.firstLayer.eval gelu (fun _ ↦ 1) u) hmgH
    (M.firstLayer.hasZeroNormalDiff_eval_first hb1 hmg1 gelu u))

/-- **Sharpness of `B^1 = 0` for Neumann Boundary Preservation**: when `B^1 = 1 ≠ 0`, a linear
ramp input `u (i, j) 0 = i` causes `M.eval (fun _ ↦ 1) u` to violate `HasZeroNormalDiff` even
when `W^1_{Mg} = 0` and `W^2_{Mg} = id`. -/
theorem exists_b1_nonzero_breaks_neumann_bc :
    ∃ (M : MgNOArch 3 3 1 1 1) (u : Grid2D 3 3 1),
      M.firstLayer.localMix ≠ 0 ∧
      (∀ v : Grid2D 3 3 1, HasZeroNormalDiff (M.firstLayer.mgOp v)) ∧
      (∀ v : Grid2D 3 3 1, HasZeroNormalDiff v → HasZeroNormalDiff (M.readoutOp v)) ∧
      ¬ HasZeroNormalDiff (M.eval (fun _ ↦ 1) u) := by
  let fl : MgNOLayer 3 3 1 1 :=
    { mgOp := 0, localMix := 1, bias := 0,
      useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
  let M : MgNOArch 3 3 1 1 1 :=
    { firstLayer := fl, hiddenLayers := [], readoutOp := LinearMap.id }
  let u : Grid2D 3 3 1 := fun p _ ↦ (p.1.1 : ℝ)
  refine ⟨M, u, ?_, fun _ ↦ hasZeroNormalDiff_zero, fun _ hv ↦ hv, ?_⟩
  · intro hzero
    have h10 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
      congrFun (congrFun hzero 0) 0
    norm_num at h10
  · intro hnd
    have hpair : IsNeumannNormalPair ((0, 0) : Fin 3 × Fin 3) (1, 0) :=
      Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    have heq : M.eval (fun _ ↦ 1) u (0, 0) 0 = M.eval (fun _ ↦ 1) u (1, 0) 0 :=
      congrFun (hnd (0, 0) (1, 0) hpair) 0
    have h0 : M.eval (fun _ ↦ 1) u (0, 0) 0 = 0 := by
      change (MgNOArch.mk fl [] LinearMap.id).eval (fun _ ↦ 1) u (0, 0) 0 = 0
      rw [MgNOArch.eval_nil_hidden, LinearMap.id_apply, fl.eval_of_useLayerNorm_false rfl]
      simp [fl, u, channelMix_apply, gelu_zero]
    have h1 : M.eval (fun _ ↦ 1) u (1, 0) 0 = gelu 1 := by
      change (MgNOArch.mk fl [] LinearMap.id).eval (fun _ ↦ 1) u (1, 0) 0 = gelu 1
      rw [MgNOArch.eval_nil_hidden, LinearMap.id_apply, fl.eval_of_useLayerNorm_false rfl]
      simp [fl, u, channelMix_apply]
    rw [h0, h1] at heq
    exact (ne_of_gt (gelu_pos_of_pos zero_lt_one)) heq.symm

end NeumannBoundary

/-! #### 4c. Periodic Boundary Condition and 2D Translation Equivariance -/

section PeriodicEquivariance

/-- 2D circular translation on multi-channel grids `Grid2D h w c`. -/
def shiftGrid2D {h w c : ℕ} (s : Fin h × Fin w) (u : Grid2D h w c) : Grid2D h w c :=
  fun p k ↦ Matrix.circShift2D s (fun q ↦ u q k) p

theorem shiftGrid2D_def {h w c : ℕ} (s : Fin h × Fin w) (u : Grid2D h w c) :
    shiftGrid2D s u = fun p k ↦ Matrix.circShift2D s (fun q ↦ u q k) p := by
  unfold shiftGrid2D; rfl

@[simp]
theorem shiftGrid2D_apply {h w c : ℕ} (s : Fin h × Fin w) (u : Grid2D h w c)
    (p : Fin h × Fin w) (k : Fin c) :
    shiftGrid2D s u p k = u (p.1 - s.1, p.2 - s.2) k := by
  unfold shiftGrid2D; rw [Matrix.circShift2D_apply]

@[simp]
theorem shiftGrid2D_zero {h w c : ℕ} [NeZero h] [NeZero w] (u : Grid2D h w c) :
    shiftGrid2D (0, 0) u = u := by ext ⟨_, _⟩ _; simp [shiftGrid2D_apply]

theorem shiftGrid2D_add_shift {h w c : ℕ} [NeZero h] [NeZero w]
    (s t : Fin h × Fin w) (u : Grid2D h w c) :
    shiftGrid2D (s.1 + t.1, s.2 + t.2) u = shiftGrid2D s (shiftGrid2D t u) := by
  ext p k; simp only [shiftGrid2D_def]
  exact congrFun (Matrix.circShift2D_add s t (fun q ↦ u q k)) p

theorem shiftGrid2D_add_grid {h w c : ℕ} (s : Fin h × Fin w) (u v : Grid2D h w c) :
    shiftGrid2D s (u + v) = shiftGrid2D s u + shiftGrid2D s v := by
  ext p k; simp [shiftGrid2D_apply]

/-- Equivariance of a grid operator `T : Grid2D h w cin → Grid2D h w cout` under 2D circular
shift `s`. -/
def IsShiftEquivariant {h w cin cout : ℕ} (s : Fin h × Fin w)
    (T : Grid2D h w cin → Grid2D h w cout) : Prop :=
  ∀ u : Grid2D h w cin, T (shiftGrid2D s u) = shiftGrid2D s (T u)

theorem isShiftEquivariant_iff {h w cin cout : ℕ} (s : Fin h × Fin w)
    (T : Grid2D h w cin → Grid2D h w cout) :
    IsShiftEquivariant s T ↔ ∀ u : Grid2D h w cin, T (shiftGrid2D s u) = shiftGrid2D s (T u) := by
  unfold IsShiftEquivariant; rfl

private theorem padGrid2D_periodic_sub_row {h w c : ℕ} (hh : 2 ≤ h) (hw : 1 ≤ w)
    (u : Grid2D h w c) (r t : ℤ) (k : Fin c) :
    padGrid2D .periodic u (r - (h : ℤ)) t k = padGrid2D .periodic u r t k := by
  let s₁ : Fin h × Fin w := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hstep : ∀ (m : ℕ) (v : Grid2D h w c) (r' : ℤ),
      padGrid2D .periodic ((shiftGrid2D s₁)^[m] v) r' t k =
        padGrid2D .periodic v (r' - (m : ℤ)) t k := by
    intro m; induction m with
    | zero => intro v r'; simp
    | succ m ih =>
        intro v r'
        rw [Function.iterate_succ_apply, ih (shiftGrid2D s₁ v) r']
        have hs := padGrid2D_periodic_shift v s₁ (r' - (m : ℤ)) t k
        simp only [← shiftGrid2D_def, s₁, Nat.cast_zero, sub_zero] at hs
        rw [hs, show r' - (m : ℤ) - (1 : ℕ) = r' - ((m + 1 : ℕ) : ℤ) by push_cast; ring]
  have hiter : ∀ (m : ℕ) (p : Fin h × Fin w) (ch : Fin c),
      ((shiftGrid2D s₁)^[m] u) p ch =
        u (⟨(p.1.1 + m * (h - 1)) % h, Nat.mod_lt _ (by omega)⟩, p.2) ch := by
    intro m; induction m with
    | zero => intro p ch; simp [Nat.mod_eq_of_lt p.1.isLt]
    | succ m ih =>
        intro p ch; rw [Function.iterate_succ_apply', shiftGrid2D_apply, ih]; congr 1; ext
        · dsimp only
          have hsub : (p.1 - s₁.1).1 = (h - 1 + p.1.1) % h := rfl
          rw [hsub, Nat.mod_add_mod]; exact congrArg (· % h) (by ring)
        · dsimp only
          have hsub : (p.2 - s₁.2).1 = (w - 0 + p.2.1) % w := rfl
          rw [hsub, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt p.2.isLt]
  have hid : (shiftGrid2D s₁)^[h] u = u := by
    ext p ch; rw [hiter h p ch]; congr 1; ext
    · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · rfl
  have hmain := hstep h u r; rw [hid] at hmain; exact hmain.symm

private theorem padGrid2D_periodic_sub_col {h w c : ℕ} (hh : 1 ≤ h) (hw : 2 ≤ w)
    (u : Grid2D h w c) (r t : ℤ) (k : Fin c) :
    padGrid2D .periodic u r (t - (w : ℤ)) k = padGrid2D .periodic u r t k := by
  let s₂ : Fin h × Fin w := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hstep : ∀ (m : ℕ) (v : Grid2D h w c) (t' : ℤ),
      padGrid2D .periodic ((shiftGrid2D s₂)^[m] v) r t' k =
        padGrid2D .periodic v r (t' - (m : ℤ)) k := by
    intro m; induction m with
    | zero => intro v t'; simp
    | succ m ih =>
        intro v t'
        rw [Function.iterate_succ_apply, ih (shiftGrid2D s₂ v) t']
        have hs := padGrid2D_periodic_shift v s₂ r (t' - (m : ℤ)) k
        simp only [← shiftGrid2D_def, s₂, Nat.cast_zero, sub_zero] at hs
        rw [hs, show t' - (m : ℤ) - (1 : ℕ) = t' - ((m + 1 : ℕ) : ℤ) by push_cast; ring]
  have hiter : ∀ (m : ℕ) (p : Fin h × Fin w) (ch : Fin c),
      ((shiftGrid2D s₂)^[m] u) p ch =
        u (p.1, ⟨(p.2.1 + m * (w - 1)) % w, Nat.mod_lt _ (by omega)⟩) ch := by
    intro m; induction m with
    | zero => intro p ch; simp [Nat.mod_eq_of_lt p.2.isLt]
    | succ m ih =>
        intro p ch; rw [Function.iterate_succ_apply', shiftGrid2D_apply, ih]; congr 1; ext
        · dsimp only
          have hsub : (p.1 - s₂.1).1 = (h - 0 + p.1.1) % h := rfl
          rw [hsub, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt p.1.isLt]
        · dsimp only
          have hsub : (p.2 - s₂.2).1 = (w - 1 + p.2.1) % w := rfl
          rw [hsub, Nat.mod_add_mod]; exact congrArg (· % w) (by ring)
  have hid : (shiftGrid2D s₂)^[w] u = u := by
    ext p ch; rw [hiter w p ch]; congr 1; ext
    · rfl
    · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  have hmain := hstep w u t; rw [hid] at hmain; exact hmain.symm

private theorem periodic_int_add_mul {f : ℤ → ℝ} {p : ℤ} (hsub : ∀ x, f (x - p) = f x)
    (x m : ℤ) : f (x + m * p) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have hstep := hsub (x + ((n : ℤ) + 1) * p)
      rw [show x + ((n : ℤ) + 1) * p - p = x + (n : ℤ) * p by ring] at hstep
      rw [← hstep, ih]
  | pred n ih =>
      rw [show x + (-(n : ℤ) - 1) * p = x + (-(n : ℤ)) * p - p by ring, hsub, ih]

/-- Exact lattice periodicity of `padGrid2D .periodic` across arbitrary integer multiples of
`(h, w)` on nontrivial 2D torus grids (`h, w ≥ 2`). -/
theorem padGrid2D_periodic_add_mul {h w c : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (u : Grid2D h w c) (r t : ℤ) (m l : ℤ) (k : Fin c) :
    padGrid2D .periodic u (r + m * (h : ℤ)) (t + l * (w : ℤ)) k =
      padGrid2D .periodic u r t k := by
  rw [periodic_int_add_mul (f := fun a ↦ padGrid2D .periodic u a (t + l * (w : ℤ)) k)
      (fun a ↦ padGrid2D_periodic_sub_row hh (by omega) u a (t + l * (w : ℤ)) k) r m,
    periodic_int_add_mul (f := fun b ↦ padGrid2D .periodic u r b k)
      (fun b ↦ padGrid2D_periodic_sub_col (by omega) hw u r b k) t l]

theorem conv2D_periodic_shiftGrid2D {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (s : Fin h × Fin w) (u : Grid2D h w cin) :
    conv2D .periodic K (shiftGrid2D s u) = shiftGrid2D s (conv2D .periodic K u) := by
  ext ⟨i, j⟩ o
  rw [shiftGrid2D_def, shiftGrid2D_def]
  exact conv2D_periodic_circShift2D K s u i j o

theorem isShiftEquivariant_conv2D_periodic {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (s : Fin h × Fin w) :
    IsShiftEquivariant s (conv2D (h := h) (w := w) .periodic K) :=
  conv2D_periodic_shiftGrid2D K s

/-- Stride-2 periodic restriction commutes with even fine shifts `(2 • sc.1, 2 • sc.2)` when
`hf = 2 * hc` and `wf = 2 * wc`. -/
theorem conv2DStride2_periodic_even_shiftGrid2D {kh kw hc wc cout cin : ℕ}
    (hhc : 1 ≤ hc) (hwc : 1 ≤ wc) (pad : ℕ) (K : Kernel2D kh kw cout cin)
    (sc : Fin hc × Fin wc) (u : Grid2D (2 * hc) (2 * wc) cin) :
    conv2DStride2 .periodic pad hc wc K
        (shiftGrid2D (⟨2 * sc.1.1, by omega⟩, ⟨2 * sc.2.1, by omega⟩) u) =
      shiftGrid2D sc (conv2DStride2 .periodic pad hc wc K u) := by
  ext ⟨i, j⟩ o
  simp only [conv2DStride2_apply, shiftGrid2D_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  let sf : Fin (2 * hc) × Fin (2 * wc) := (⟨2 * sc.1.1, by omega⟩, ⟨2 * sc.2.1, by omega⟩)
  have hsh := padGrid2D_periodic_shift u sf
    ((2 * i.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ))
    ((2 * j.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) k
  simp only [← shiftGrid2D_def, sf] at hsh
  rw [hsh]
  have hsub_i : (i - sc.1).1 = (hc - sc.1.1 + i.1) % hc := rfl
  have hsub_j : (j - sc.2).1 = (wc - sc.2.1 + j.1) % wc := rfl
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      (2 * (i - sc.1).1 : ℤ) + (a.1 : ℤ) - (pad : ℤ) =
        ((2 * i.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ) - (2 * sc.1.1 : ℤ)) + m * (2 * hc : ℤ) := by
    by_cases hle : sc.1.1 ≤ i.1
    · refine ⟨0, ?_⟩
      have hval : (i - sc.1).1 = i.1 - sc.1.1 := by
        rw [hsub_i, show hc - sc.1.1 + i.1 = hc + (i.1 - sc.1.1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · refine ⟨1, ?_⟩
      have hval : (i - sc.1).1 = i.1 + hc - sc.1.1 := by
        rw [hsub_i, Nat.mod_eq_of_lt (by omega)]; omega
      omega
  obtain ⟨l, hl⟩ : ∃ l : ℤ,
      (2 * (j - sc.2).1 : ℤ) + (b.1 : ℤ) - (pad : ℤ) =
        ((2 * j.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ) - (2 * sc.2.1 : ℤ)) + l * (2 * wc : ℤ) := by
    by_cases hle : sc.2.1 ≤ j.1
    · refine ⟨0, ?_⟩
      have hval : (j - sc.2).1 = j.1 - sc.2.1 := by
        rw [hsub_j, show wc - sc.2.1 + j.1 = wc + (j.1 - sc.2.1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · refine ⟨1, ?_⟩
      have hval : (j - sc.2).1 = j.1 + wc - sc.2.1 := by
        rw [hsub_j, Nat.mod_eq_of_lt (by omega)]; omega
      omega
  symm; rw [hm, hl]
  exact padGrid2D_periodic_add_mul (by omega) (by omega) u _ _ m l k

theorem layerNormGrid2D_shiftGrid2D {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    (s : Fin h × Fin w) (u : Grid2D h w c) :
    layerNormGrid2D ε γ β (shiftGrid2D s u) = shiftGrid2D s (layerNormGrid2D ε γ β u) := by
  ext p k
  rw [shiftGrid2D_def, shiftGrid2D_def]
  exact layerNormGrid2D_circShift2D ε γ β s u p k

theorem channelMix_shiftGrid2D {h w cout cin : ℕ} (B : Matrix (Fin cout) (Fin cin) ℝ)
    (s : Fin h × Fin w) (u : Grid2D h w cin) :
    channelMix B (shiftGrid2D s u) = shiftGrid2D s (channelMix B u) := by
  ext p i; simp [channelMix_apply, shiftGrid2D_apply]

@[simp]
theorem biasGrid_const_shiftGrid2D {h w n : ℕ} (b : Fin n → ℝ)
    (s : Fin h × Fin w) (c : ℝ) :
    shiftGrid2D s (biasGrid b (fun _ ↦ c)) = biasGrid b (fun _ ↦ c) := by
  ext p i; simp [shiftGrid2D_apply, biasGrid_apply]

theorem applyGridAct_shiftGrid2D {h w n : ℕ} (σ : ℝ → ℝ)
    (s : Fin h × Fin w) (u : Grid2D h w n) :
    applyGridAct σ (shiftGrid2D s u) = shiftGrid2D s (applyGridAct σ u) := by
  ext p i; simp [applyGridAct_apply, shiftGrid2D_apply]

theorem MgNOLayer.eval_shiftGrid2D {h w cin cout : ℕ} (layer : MgNOLayer h w cin cout)
    (s : Fin h × Fin w) (hmg : IsShiftEquivariant s layer.mgOp)
    (σ : ℝ → ℝ) (c : ℝ) (u : Grid2D h w cin) :
    layer.eval σ (fun _ ↦ c) (shiftGrid2D s u) =
      shiftGrid2D s (layer.eval σ (fun _ ↦ c) u) := by
  rw [MgNOLayer.eval_def, MgNOLayer.eval_def, MgNOLayer.preAct_def, MgNOLayer.preAct_def, hmg u]
  have hmain :
      (if layer.useLayerNorm then
          layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (shiftGrid2D s (layer.mgOp u))
        else shiftGrid2D s (layer.mgOp u)) =
      shiftGrid2D s (if layer.useLayerNorm then
          layerNormGrid2D layer.lnEps layer.lnGamma layer.lnBeta (layer.mgOp u)
        else layer.mgOp u) := by
    split_ifs
    · exact layerNormGrid2D_shiftGrid2D _ _ _ s (layer.mgOp u)
    · rfl
  rw [hmain, channelMix_shiftGrid2D, ← shiftGrid2D_add_grid,
    ← biasGrid_const_shiftGrid2D layer.bias s c, ← shiftGrid2D_add_grid,
    biasGrid_const_shiftGrid2D, applyGridAct_shiftGrid2D]

private theorem foldl_eval_shiftGrid2D {h w n : ℕ} (s : Fin h × Fin w) (σ : ℝ → ℝ) (c : ℝ) :
    ∀ (layers : List (MgNOLayer h w n n)) (state : Grid2D h w n),
      (∀ layer ∈ layers, IsShiftEquivariant s layer.mgOp) →
      layers.foldl (fun st l ↦ l.eval σ (fun _ ↦ c) st) (shiftGrid2D s state) =
        shiftGrid2D s (layers.foldl (fun st l ↦ l.eval σ (fun _ ↦ c) st) state)
  | [], _, _ => rfl
  | layer :: rest, state, hmg => by
      simp only [List.foldl_cons,
        layer.eval_shiftGrid2D s (hmg layer List.mem_cons_self) σ c state]
      exact foldl_eval_shiftGrid2D s σ c rest (layer.eval σ (fun _ ↦ c) state)
        (fun l hl ↦ hmg l (List.mem_cons_of_mem layer hl))

/-- **Periodic Translation Equivariance Theorem (`MgNO` Output)**: on a periodic torus grid with
constant spatial bias profile `1(x) = 1`, if every linear multigrid operator `W^ℓ_{Mg}` in
`MgNOArch` commutes with `shiftGrid2D s`, then the entire `MgNOArch.eval` (with or without
LayerNorm, and for **arbitrary** `B^1..B^L` and `b^1..b^L`) commutes with `shiftGrid2D s`. -/
theorem MgNOArch.evalWithAct_shiftGrid2D {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (s : Fin h × Fin w)
    (hmg1 : IsShiftEquivariant s M.firstLayer.mgOp)
    (hmgH : ∀ layer ∈ M.hiddenLayers, IsShiftEquivariant s layer.mgOp)
    (hreadout : IsShiftEquivariant s M.readoutOp)
    (σ : ℝ → ℝ) (u : Grid2D h w cin) :
    M.evalWithAct σ (fun _ ↦ 1) (shiftGrid2D s u) =
      shiftGrid2D s (M.evalWithAct σ (fun _ ↦ 1) u) := by
  rw [MgNOArch.evalWithAct_def, MgNOArch.evalWithAct_def,
    MgNOArch.finalHiddenWithAct_def, MgNOArch.finalHiddenWithAct_def,
    M.firstLayer.eval_shiftGrid2D s hmg1 σ 1 u,
    foldl_eval_shiftGrid2D s σ 1 M.hiddenLayers _ hmgH, hreadout _]

/-- **Periodic Translation Equivariance Theorem (`MgNO` Output with GELU)**: specialization of
`MgNOArch.evalWithAct_shiftGrid2D` to the default GELU activation. -/
theorem MgNOArch.eval_shiftGrid2D {h w cin n cout : ℕ}
    (M : MgNOArch h w cin n cout) (s : Fin h × Fin w)
    (hmg1 : IsShiftEquivariant s M.firstLayer.mgOp)
    (hmgH : ∀ layer ∈ M.hiddenLayers, IsShiftEquivariant s layer.mgOp)
    (hreadout : IsShiftEquivariant s M.readoutOp)
    (u : Grid2D h w cin) :
    M.eval (fun _ ↦ 1) (shiftGrid2D s u) = shiftGrid2D s (M.eval (fun _ ↦ 1) u) :=
  M.evalWithAct_shiftGrid2D s hmg1 hmgH hreadout gelu u

end PeriodicEquivariance

end Papers.arxiv_2310_19809
