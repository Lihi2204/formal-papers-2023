module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, Kaushik
   Srinivasan, and James C. McWilliams, "The High-Frequency and Rare Events Barriers to Neural
   Closures of Atmospheric Dynamics", arXiv:2305.04331 (v3), https://arxiv.org/abs/2305.04331.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Neural Parameterizations, Empirical Loss Functionals, and Spherical Visualization Charts

This module formalizes the multilayer perceptron (MLP) architectures with linear/affine input
normalization and output reversal, the two-stage conditioned and single-stage vanilla empirical
$L^2$ training objectives, dataset split additivity, and spherical level-set visualization charts
for the nine-dimensional Lorenz 1980 (L80) atmospheric primitive-equation truncation studied in
Chekroun, Liu, Srinivasan, and McWilliams (`arXiv:2305.04331v3`).

## Main declarations

- **Uniform-width MLPs with input normalization and output reversal**:
  `Papers.arxiv_2305_04331.UniformHiddenChain`,
  `Papers.arxiv_2305_04331.UniformHiddenChain.toANNChain`,
  `Papers.arxiv_2305_04331.NormalizedMLP`, `Papers.arxiv_2305_04331.NormalizedMLP.toANN`,
  `Papers.arxiv_2305_04331.NormalizedMLP.evalCoord`,
  `Papers.arxiv_2305_04331.NormalizedMLP.evalEuclid`,
  `Papers.arxiv_2305_04331.NormalizedMLP.evalCoord_eq_comp_inNorm_outRev`,
  `Papers.arxiv_2305_04331.NormalizedMLP.contDiff_evalEuclid`,
  `Papers.arxiv_2305_04331.NormalizedMLP.exists_bound_norm_evalEuclid`,
  `Papers.arxiv_2305_04331.NormalizedMLP.exists_lipschitzWith_evalEuclid`.
- **Conditioned state concatenation and concrete paper MLP architectures**:
  `Papers.arxiv_2305_04331.pairEuclidEquiv`,
  `Papers.arxiv_2305_04331.norm_sq_pairEuclidEquiv`,
  `Papers.arxiv_2305_04331.evalConditionedMLP`,
  `Papers.arxiv_2305_04331.contDiff_evalConditionedMLP_comp`,
  `Papers.arxiv_2305_04331.exists_bound_norm_evalConditionedMLP_comp`,
  `Papers.arxiv_2305_04331.exists_lipschitzWith_evalConditionedMLP_comp`,
  `Papers.arxiv_2305_04331.mkSlowZMLP`, `Papers.arxiv_2305_04331.mkSlowXMLP`,
  `Papers.arxiv_2305_04331.mkVanillaSettingIMLP`,
  `Papers.arxiv_2305_04331.mkVanillaSettingIIMLP`,
  `Papers.arxiv_2305_04331.mkVanillaSettingIIIMLP`,
  `Papers.arxiv_2305_04331.mkVanillaSettingIVMLP`,
  `Papers.arxiv_2305_04331.mkVanillaNN5MLP`, together with non-constant inhabitants and
  exact architecture dimension and parameter-count verifications (`38`, `53`, `143`, `68`, `183`,
  `563`, and `1823`).
- **Empirical $L^2$ loss functionals and dataset split additivity**:
  `Papers.arxiv_2305_04331.stageOneZLoss`, `Papers.arxiv_2305_04331.stageTwoXLoss`,
  `Papers.arxiv_2305_04331.vanillaXLoss`, their nonnegativity, exact zero-loss characterizations,
  `IsMinOn` global optimality on zero-residual fits, scaling bridges to
  `NeuralNetwork.dataLoss`, disjoint training/validation/testing split additivity, and
  `Papers.arxiv_2305_04331.paper_split_ratios_sum_eq_one`.
- **Spherical visualization charts**:
  `Papers.arxiv_2305_04331.upperSphereLift`, `Papers.arxiv_2305_04331.lowerSphereLift`,
  `Papers.arxiv_2305_04331.norm_sq_upperSphereLift`,
  `Papers.arxiv_2305_04331.norm_sq_lowerSphereLift`,
  `Papers.arxiv_2305_04331.upperSphereLift_mem_sphere`,
  `Papers.arxiv_2305_04331.lowerSphereLift_mem_sphere`,
  `Papers.arxiv_2305_04331.upperSphereLift_eq_lowerSphereLift_iff`,
  `Papers.arxiv_2305_04331.sphereSurfaceUpper`, `Papers.arxiv_2305_04331.sphereSurfaceLower`,
  `Papers.arxiv_2305_04331.continuousOn_sphereSurfaceUpper`,
  `Papers.arxiv_2305_04331.continuousOn_sphereSurfaceLower`.

## Source correspondence

From `L80_arXiv_v3.tex` (`arXiv:2305.04331v3`):

- Section II (`\label{Sec_sensitivity}`), Eq. (2) (`\label{Eq_Z}`): `UniformHiddenChain`,
  `NormalizedMLP`, `NormalizedMLP.toANN`, `NormalizedMLP.evalCoord`, `NormalizedMLP.evalEuclid`,
  `NormalizedMLP.evalCoord_eq_comp_inNorm_outRev`, `NormalizedMLP.contDiff_evalEuclid`,
  `NormalizedMLP.exists_bound_norm_evalEuclid`, `NormalizedMLP.exists_lipschitzWith_evalEuclid`.
- Section II (`\label{Sec_sensitivity}`, Table I / `\label{tab_loss_func}`) and Section IV
  (`\label{Sec_highfreq}`, Fig. 6 / `\label{Fig_timeseries_vanilla_NN}`, Table II /
  `\label{tab_loss_func2}`, Fig. 9 / `\label{Fig_BigNN}`): `pairEuclidEquiv`,
  `evalConditionedMLP`, `mkSlowZMLP`, `mkSlowXMLP`, `mkVanillaSettingIMLP`, `mkVanillaSettingIIMLP`,
  `mkVanillaSettingIIIMLP`, `mkVanillaSettingIVMLP`, `mkVanillaNN5MLP`, and their dimension and
  parameter-count theorems.
- Eqs. (3), (4), (7) (`\label{Eq_loss1}`, `\label{Eq_loss2}`, `\label{Eq_loss_vanilla}`):
  `stageOneZLoss`, `stageTwoXLoss`, `vanillaXLoss`, `stageOneZLoss_nonneg`,
  `stageTwoXLoss_nonneg`, `vanillaXLoss_nonneg`, `stageOneZLoss_eq_zero_iff`,
  `stageTwoXLoss_eq_zero_iff`, `vanillaXLoss_eq_zero_iff`, `card_smul_dataLoss_eq_stageOneZLoss`,
  `card_smul_dataLoss_eq_stageTwoXLoss`, `card_smul_dataLoss_eq_vanillaXLoss`,
  `stageOneZLoss_union_split`, `stageTwoXLoss_union_split`, `vanillaXLoss_union_split`,
  `trainSplitRatio`, `valSplitRatio`, `testSplitRatio`, `paper_split_ratios_sum_eq_one`.
- Section II, Fig. 1 (`\label{Fig_sensitivity}`): `upperSphereLift`, `lowerSphereLift`,
  `sphereSurfaceUpper`, `sphereSurfaceLower`, `norm_sq_upperSphereLift`,
  `norm_sq_lowerSphereLift`, `upperSphereLift_mem_sphere`, `lowerSphereLift_mem_sphere`,
  `upperSphereLift_eq_lowerSphereLift_iff`, `continuousOn_sphereSurfaceUpper`,
  `continuousOn_sphereSurfaceLower`.
-/

@[expose] public section

namespace Papers.arxiv_2305_04331

/-! ### Analytic Helpers for Hyperbolic Tangent and Affine Layers -/

section TanhAndAffineHelpers

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  have hle : |Real.sinh x| ≤ |Real.cosh x| := sq_le_sq.mp hsq
  rwa [abs_of_pos (Real.cosh_pos x)] at hle

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, (hasDerivAt_tanh x).deriv, Real.norm_eq_abs]
  have hc : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ hc (by positivity)

private lemma lipschitzWith_multidimAct_tanh (d : ℕ) :
    LipschitzWith 1 (NeuralNetwork.multidimAct Real.tanh (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
  rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply]
  exact ((lipschitzWith_tanh.dist_le_mul (x i) (y i)).trans_eq (by simp)).trans
    (dist_le_pi_dist x y i)

private lemma exists_lipschitzWith_affineEval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    ∃ K : NNReal, LipschitzWith K L.eval := by
  let fCLM : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin L.weight).toContinuousLinearMap
  have hK : LipschitzWith ‖fCLM‖₊ fCLM := fCLM.lipschitzWith
  refine ⟨‖fCLM‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have heq : dist (L.eval x) (L.eval y) = dist (fCLM x) (fCLM y) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1; ext i
    simp only [Pi.sub_apply, NeuralNetwork.AffineLayer.eval_apply, fCLM,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    ring
  exact heq.trans_le (hK.dist_le_mul x y)

private lemma exists_lipschitzWith_chain_realize_tanh {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) :
    ∃ K : NNReal, LipschitzWith K (c.realize Real.tanh) := by
  induction c with
  | single L => exact exists_lipschitzWith_affineEval L
  | cons head tail ih =>
    obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_affineEval head
    obtain ⟨K₂, hK₂⟩ := ih
    exact ⟨K₂ * (1 * K₁), hK₂.comp ((lipschitzWith_multidimAct_tanh _).comp hK₁)⟩

private lemma exists_coord_bound_affineEval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    {C : ℝ} (hC : 0 ≤ C) {u : Type*} (g : u → Fin m → ℝ) (hg : ∀ x j, |g x j| ≤ C) :
    ∃ B ≥ 0, ∀ x i, |L.eval (g x) i| ≤ B := by
  refine ⟨∑ i : Fin n, ((∑ j : Fin m, |L.weight i j| * C) + |L.bias i|), ?_, fun x i ↦ ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦
      add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) hC) (abs_nonneg _)
  · have hi : |L.eval (g x) i| ≤ (∑ j : Fin m, |L.weight i j| * C) + |L.bias i| := by
      rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg x j) (abs_nonneg _)
    exact hi.trans (Finset.single_le_sum
      (fun k _ ↦ add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) hC)
        (abs_nonneg _))
      (Finset.mem_univ i))

end TanhAndAffineHelpers

/-! ### Uniform-Width Hidden Chains and Normalized Multilayer Perceptrons -/

section UniformMLP

/-- Sequence of `hiddenLayers` hidden affine layers of uniform neuron width `width` followed by a
final affine readout layer from `ℝ^inDim` to `ℝ^outDim`. -/
def UniformHiddenChain : ℕ → ℕ → ℕ → ℕ → Type
  | inDim, _, 0, outDim => NeuralNetwork.AffineLayer inDim outDim
  | inDim, width, L + 1, outDim =>
      NeuralNetwork.AffineLayer inDim width × UniformHiddenChain width width L outDim

/-- Closed-form scalar parameter count of a uniform-width MLP with input dimension `m`, hidden
width `p`, `L` hidden layers, and output dimension `n`. -/
def mlpParamCountFormula (m p L n : ℕ) : ℕ :=
  match L with
  | 0 => n * (m + 1)
  | k + 1 => p * (m + 1) + k * (p * (p + 1)) + n * (p + 1)

@[simp, grind =]
lemma mlpParamCountFormula_zero (m p n : ℕ) : mlpParamCountFormula m p 0 n = n * (m + 1) := rfl

@[simp, grind =]
lemma mlpParamCountFormula_succ (m p k n : ℕ) :
    mlpParamCountFormula m p (k + 1) n = p * (m + 1) + k * (p * (p + 1)) + n * (p + 1) := rfl

namespace UniformHiddenChain

/-- Convert a `UniformHiddenChain m p L n` into a bundled `NeuralNetwork.ANNChain m n`. -/
def toANNChain : {m p L n : ℕ} → UniformHiddenChain m p L n → NeuralNetwork.ANNChain m n
  | _, _, 0, _, layer => NeuralNetwork.ANNChain.single layer
  | _, _, _ + 1, _, (head, tail) => NeuralNetwork.ANNChain.cons head tail.toANNChain

@[simp, grind =]
lemma toANNChain_zero {m p n : ℕ} (layer : NeuralNetwork.AffineLayer m n) :
    toANNChain (m := m) (p := p) (L := 0) (n := n) layer =
      NeuralNetwork.ANNChain.single layer := rfl

@[simp, grind =]
lemma toANNChain_succ {m p L n : ℕ} (head : NeuralNetwork.AffineLayer m p)
    (tail : UniformHiddenChain p p L n) :
    toANNChain (m := m) (p := p) (L := L + 1) (n := n) (head, tail) =
      NeuralNetwork.ANNChain.cons head tail.toANNChain := rfl

/-- Depth of `c.toANNChain` is `L + 1`. -/
@[simp, grind =]
theorem length_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n) :
    c.toANNChain.length = L + 1 := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => rcases c with ⟨_, tail⟩; simp [ih tail]

/-- Hidden-layer count of `c.toANNChain` is `L`. -/
@[simp, grind =]
theorem hiddenLength_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n) :
    c.toANNChain.hiddenLength = L := by
  rw [NeuralNetwork.ANNChain.hiddenLength_def, length_toANNChain]; omega

/-- Full dimension tuple of `c.toANNChain` is `m :: (List.replicate L p ++ [n])`. -/
@[simp, grind =]
theorem dims_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n) :
    c.toANNChain.dims = m :: (List.replicate L p ++ [n]) := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => rcases c with ⟨_, tail⟩; simp [List.replicate_succ, ih tail]

/-- Hidden-layer dimension list of `c.toANNChain` is `List.replicate L p`. -/
@[simp, grind =]
theorem hiddenDim_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n) :
    c.toANNChain.hiddenDim = List.replicate L p := by
  rw [NeuralNetwork.ANNChain.hiddenDim_def, dims_toANNChain, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp)]
  simp

/-- Scalar parameter count of `c.toANNChain` equals `mlpParamCountFormula m p L n`. -/
theorem paramCount_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n) :
    c.toANNChain.paramCount = mlpParamCountFormula m p L n := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih =>
    rcases c with ⟨head, tail⟩
    cases L with
    | zero => simp [ih tail]
    | succ k =>
      simp only [toANNChain_succ, NeuralNetwork.ANNChain.paramCount_cons, ih tail,
        mlpParamCountFormula_succ]
      ring

/-- Every `UniformHiddenChain` with positive `m`, `p`, and `n` has strictly positive layer
dimensions. -/
theorem hasPosDims_toANNChain {m p L n : ℕ} (c : UniformHiddenChain m p L n)
    (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) : c.toANNChain.HasPosDims := by
  rw [NeuralNetwork.ANNChain.hasPosDims_def, dims_toANNChain]
  intro d hd
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | ⟨_, rfl⟩ | rfl
  · exact hm
  · exact hp
  · exact hn

/-- When `1 ≤ L`, the `Real.tanh` realization of `c.toANNChain` has uniformly bounded
coordinates across all inputs `x : Fin m → ℝ`. -/
theorem exists_coord_bound_realize_tanh {m p L n : ℕ} (c : UniformHiddenChain m p L n)
    (hL : 1 ≤ L) :
    ∃ B ≥ 0, ∀ (x : Fin m → ℝ) (i : Fin n), |c.toANNChain.realize Real.tanh x i| ≤ B := by
  induction L generalizing m with
  | zero => omega
  | succ L ih =>
    rcases c with ⟨head, tail⟩
    cases L with
    | zero =>
      refine exists_coord_bound_affineEval tail zero_le_one
        (fun x : Fin m → ℝ ↦ NeuralNetwork.multidimAct Real.tanh (head.eval x)) fun x j ↦ ?_
      rw [NeuralNetwork.multidimAct_apply]
      exact abs_tanh_le_one _
    | succ k =>
      obtain ⟨B, hB₀, hB⟩ := ih tail (Nat.succ_le_succ (Nat.zero_le k))
      exact ⟨B, hB₀, fun x i ↦ hB (NeuralNetwork.multidimAct Real.tanh (head.eval x)) i⟩

end UniformHiddenChain

/-- Feedforward multilayer perceptron `𝒩_out ∘ 𝒩_L ∘ ⋯ ∘ 𝒩_1 ∘ 𝒩_in` with affine input
normalization `inNorm`, a core of `hiddenLayers` uniform-width `Real.tanh` hidden layers of width
`width` plus affine readout, and affine output reversal `outRev`. -/
@[ext]
structure NormalizedMLP (inDim width hiddenLayers outDim : ℕ) where
  /-- Affine input normalization layer `𝒩_in : ℝ^inDim → ℝ^inDim`. -/
  inNorm : NeuralNetwork.AffineLayer inDim inDim
  /-- Core chain of `hiddenLayers` hidden layers of width `width` and affine readout to
  `ℝ^outDim`. -/
  core : UniformHiddenChain inDim width hiddenLayers outDim
  /-- Affine output reversal (denormalization) layer `𝒩_out : ℝ^outDim → ℝ^outDim`. -/
  outRev : NeuralNetwork.AffineLayer outDim outDim

namespace NormalizedMLP

section Architecture

variable {inDim width hiddenLayers outDim : ℕ}

/-- Compile a `NormalizedMLP` into a bundled `NeuralNetwork.ANN` by splicing `outRev` after and
`inNorm` before `core.toANNChain` via `NeuralNetwork.ANN.comp₃`. -/
def toANN (M : NormalizedMLP inDim width hiddenLayers outDim) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.comp₃
    (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias)
    ⟨inDim, outDim, M.core.toANNChain⟩
    (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias)
    rfl rfl

lemma toANN_def (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN =
      NeuralNetwork.ANN.comp₃
        (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias)
        ⟨inDim, outDim, M.core.toANNChain⟩
        (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias)
        rfl rfl := rfl

@[simp, grind =]
lemma inDim_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.inDim = inDim := rfl

@[simp, grind =]
lemma outDim_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.outDim = outDim := rfl

@[simp, grind =]
lemma length_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.length = hiddenLayers + 1 := by
  have h : M.toANN.length =
      (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias).length +
        (NeuralNetwork.ANN.mk inDim outDim M.core.toANNChain).length +
        (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias).length - 2 :=
    NeuralNetwork.ANN.length_comp₃
      (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias)
      ⟨inDim, outDim, M.core.toANNChain⟩
      (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias)
      (NeuralNetwork.ANN.inDim_affineANN _ _)
      (NeuralNetwork.ANN.outDim_affineANN _ _).symm
  rw [h, NeuralNetwork.ANN.length_affineANN, NeuralNetwork.ANN.length_mk,
    UniformHiddenChain.length_toANNChain, NeuralNetwork.ANN.length_affineANN]
  omega

@[simp, grind =]
lemma hiddenLength_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.hiddenLength = hiddenLayers := by
  rw [NeuralNetwork.ANN.hiddenLength_def, length_toANN]; omega

/-- Dimension tuple of the compiled network `M.toANN`:
`inDim :: (List.replicate hiddenLayers width ++ [outDim])`. -/
@[simp, grind =]
theorem dims_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.dims = inDim :: (List.replicate hiddenLayers width ++ [outDim]) := by
  let mid := (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias).comp
    ⟨inDim, outDim, M.core.toANNChain⟩ rfl
  have h₁ : M.toANN.dims =
      (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias).dims.dropLast ++
        mid.dims.tail :=
    NeuralNetwork.ANN.dims_comp mid
      (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias) rfl
  have h₂ : mid.dims =
      (NeuralNetwork.ANN.mk inDim outDim M.core.toANNChain).dims.dropLast ++
        (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias).dims.tail :=
    NeuralNetwork.ANN.dims_comp
      (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias)
      ⟨inDim, outDim, M.core.toANNChain⟩ rfl
  rw [h₁, h₂, NeuralNetwork.ANN.dims_affineANN, NeuralNetwork.ANN.dims_affineANN,
    NeuralNetwork.ANN.dims_mk, UniformHiddenChain.dims_toANNChain]
  simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.tail_cons, List.cons_append,
    List.nil_append]
  rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_append_of_ne_nil (by simp)]
  simp

/-- Hidden-layer dimension list of `M.toANN` is `List.replicate hiddenLayers width`. -/
@[simp, grind =]
theorem hiddenDim_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.hiddenDim = List.replicate hiddenLayers width := by
  rw [NeuralNetwork.ANN.hiddenDim_def, dims_toANN, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp)]
  simp

/-- Splicing `inNorm` and `outRev` preserves the total scalar parameter count of the core chain. -/
theorem paramCount_toANN_eq_core (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.paramCount = M.core.toANNChain.paramCount := by
  have hdims : M.toANN.dims = (NeuralNetwork.ANN.mk inDim outDim M.core.toANNChain).dims := by
    rw [dims_toANN, NeuralNetwork.ANN.dims_mk, UniformHiddenChain.dims_toANNChain]
  exact (NeuralNetwork.ANN.paramCount_eq_of_dims_eq hdims).trans
    (NeuralNetwork.ANN.paramCount_mk inDim outDim M.core.toANNChain)

/-- Closed-form scalar parameter count of `M.toANN`. -/
theorem paramCount_toANN (M : NormalizedMLP inDim width hiddenLayers outDim) :
    M.toANN.paramCount = mlpParamCountFormula inDim width hiddenLayers outDim :=
  (paramCount_toANN_eq_core M).trans (UniformHiddenChain.paramCount_toANNChain M.core)

/-- Strict positivity of layer dimensions for `M.toANN`. -/
theorem hasPosDims_toANN (M : NormalizedMLP inDim width hiddenLayers outDim)
    (hin : 0 < inDim) (hw : 0 < width) (hout : 0 < outDim) : M.toANN.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_toANN]
  intro d hd
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | ⟨_, rfl⟩ | rfl
  · exact hin
  · exact hw
  · exact hout

/-! #### Coordinate and Euclidean Realizations -/

/-- Coordinate-space `Real.tanh` realization `(Fin inDim → ℝ) → (Fin outDim → ℝ)` of a
`NormalizedMLP`. -/
noncomputable def evalCoord (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  M.toANN.realize Real.tanh x

lemma evalCoord_def (M : NormalizedMLP inDim width hiddenLayers outDim) (x : Fin inDim → ℝ) :
    M.evalCoord x = M.toANN.realize Real.tanh x := rfl

/-- Factored realization identity matching `𝒩_out ∘ (𝒩_L ∘ ⋯ ∘ 𝒩_1) ∘ 𝒩_in`: `M.evalCoord`
applies `M.inNorm.eval`, then realizes `M.core.toANNChain` under `Real.tanh`, and finally applies
`M.outRev.eval`. -/
theorem evalCoord_eq_comp_inNorm_outRev (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : Fin inDim → ℝ) :
    M.evalCoord x = M.outRev.eval (M.core.toANNChain.realize Real.tanh (M.inNorm.eval x)) := by
  have h := NeuralNetwork.ANN.realize_comp₃
    (NeuralNetwork.ANN.affineANN M.outRev.weight M.outRev.bias)
    ⟨inDim, outDim, M.core.toANNChain⟩
    (NeuralNetwork.ANN.affineANN M.inNorm.weight M.inNorm.bias)
    rfl rfl Real.tanh x
  simp only [NeuralNetwork.ANN.realize_affineANN, NeuralNetwork.ANN.realize_mk,
    ← NeuralNetwork.AffineLayer.eval_def] at h
  exact h

/-- Euclidean-space `Real.tanh` realization
`EuclideanSpace ℝ (Fin inDim) → EuclideanSpace ℝ (Fin outDim)` of a `NormalizedMLP`. -/
noncomputable def evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : EuclideanSpace ℝ (Fin inDim)) : EuclideanSpace ℝ (Fin outDim) :=
  WithLp.toLp 2 (M.evalCoord x.ofLp)

lemma evalEuclid_def (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : EuclideanSpace ℝ (Fin inDim)) :
    M.evalEuclid x = WithLp.toLp 2 (M.evalCoord x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : EuclideanSpace ℝ (Fin inDim)) : (M.evalEuclid x).ofLp = M.evalCoord x.ofLp := rfl

lemma evalEuclid_apply (M : NormalizedMLP inDim width hiddenLayers outDim)
    (x : EuclideanSpace ℝ (Fin inDim)) (i : Fin outDim) :
    M.evalEuclid x i = M.evalCoord x.ofLp i := rfl

/-- When `inDim = outDim`, `M.evalEuclid` coincides definitionally with
`M.toANN.realizeEuclidVec Real.tanh rfl rfl`. -/
@[simp, grind =]
theorem evalEuclid_eq_realizeEuclidVec {d : ℕ} (M : NormalizedMLP d width hiddenLayers d) :
    M.evalEuclid = M.toANN.realizeEuclidVec Real.tanh rfl rfl := rfl

/-! #### Smoothness, Global Boundedness, and Global Lipschitz Continuity -/

/-- Every `NormalizedMLP` with equal input and output dimension `d` has smooth (`C^∞`) Euclidean
realization directly via `NeuralNetwork.ANN.contDiff_realizeEuclidVec_tanh`. -/
theorem contDiff_evalEuclid_sq {d : ℕ} (M : NormalizedMLP d width hiddenLayers d) :
    ContDiff ℝ ⊤ M.evalEuclid :=
  M.toANN.contDiff_realizeEuclidVec_tanh rfl rfl

/-- Every `NormalizedMLP` defines a `C^∞`-smooth mapping
`EuclideanSpace ℝ (Fin inDim) → EuclideanSpace ℝ (Fin outDim)`. -/
theorem contDiff_evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim) :
    ContDiff ℝ ⊤ M.evalEuclid :=
  (PiLp.contDiff_toLp (p := 2)).comp
    (M.toANN.contDiff_realize_tanh.comp (PiLp.contDiff_ofLp (p := 2)))

/-- Every `NormalizedMLP` defines a continuous mapping between Euclidean spaces. -/
theorem continuous_evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim) :
    Continuous M.evalEuclid :=
  M.contDiff_evalEuclid.continuous

/-- When `1 ≤ hiddenLayers`, the Euclidean output norm `‖M.evalEuclid y‖` is uniformly bounded
over all `y : EuclideanSpace ℝ (Fin inDim)` because the hidden `Real.tanh` activations map into
`[-1, 1]^width`. -/
theorem exists_bound_norm_evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim)
    (hL : 1 ≤ hiddenLayers) :
    ∃ B ≥ 0, ∀ y : EuclideanSpace ℝ (Fin inDim), ‖M.evalEuclid y‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ := M.core.exists_coord_bound_realize_tanh hL
  obtain ⟨B₀, hB₀, hB⟩ := exists_coord_bound_affineEval M.outRev hC₀
    (fun y : EuclideanSpace ℝ (Fin inDim) ↦
      M.core.toANNChain.realize Real.tanh (M.inNorm.eval y.ofLp))
    (fun y j ↦ hC (M.inNorm.eval y.ofLp) j)
  refine ⟨Real.sqrt (outDim * B₀ ^ 2), Real.sqrt_nonneg _, fun y ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (M.evalEuclid y))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ i : Fin outDim, (M.evalEuclid y i) ^ 2 ≤ B₀ ^ 2 := fun i ↦ by
    rw [evalEuclid_apply, evalCoord_eq_comp_inNorm_outRev]
    exact sq_le_sq.mpr ((hB y i).trans_eq (abs_of_nonneg hB₀).symm)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [nsmul_eq_mul])

/-- Every `NormalizedMLP` is globally Lipschitz on `EuclideanSpace ℝ (Fin inDim)`. -/
theorem exists_lipschitzWith_evalEuclid (M : NormalizedMLP inDim width hiddenLayers outDim) :
    ∃ K : NNReal, LipschitzWith K M.evalEuclid := by
  obtain ⟨K_in, hK_in⟩ := exists_lipschitzWith_affineEval M.inNorm
  obtain ⟨K_core, hK_core⟩ := exists_lipschitzWith_chain_realize_tanh M.core.toANNChain
  obtain ⟨K_out, hK_out⟩ := exists_lipschitzWith_affineEval M.outRev
  let eIn := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin inDim ↦ ℝ).toContinuousLinearMap
  let eOut := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin outDim ↦ ℝ).symm.toContinuousLinearMap
  have hcoord : LipschitzWith (K_out * (K_core * K_in)) M.evalCoord := by
    have heq : M.evalCoord =
        M.outRev.eval ∘ M.core.toANNChain.realize Real.tanh ∘ M.inNorm.eval :=
      funext M.evalCoord_eq_comp_inNorm_outRev
    rw [heq]
    exact hK_out.comp (hK_core.comp hK_in)
  exact ⟨‖eOut‖₊ * ((K_out * (K_core * K_in)) * ‖eIn‖₊),
    eOut.lipschitzWith.comp (hcoord.comp eIn.lipschitzWith)⟩

end Architecture

end NormalizedMLP

end UniformMLP

/-! ### Conditioned Pair Concatenation and Paper MLP Architectures -/

section ConditionedAndPaperArchitectures

/-- Linear isometry equivalence concatenating a pair `(y, z)` of three-dimensional Euclidean
vectors into `(y 0, y 1, y 2, z 0, z 1, z 2) ∈ EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def pairEuclidEquiv :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 6) where
  toFun p := WithLp.toLp 2 fun i : Fin 6 ↦
    if h : i.val < 3 then p.ofLp.1 ⟨i.val, h⟩ else p.ofLp.2 ⟨i.val - 3, by omega⟩
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 fun j : Fin 3 ↦ w ⟨j.val, by omega⟩,
     WithLp.toLp 2 fun j : Fin 3 ↦ w ⟨j.val + 3, by omega⟩)
  map_add' p q := by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> rfl
  map_smul' c p := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  left_inv p := by
    rcases p with ⟨y, z⟩
    apply congrArg (WithLp.toLp 2)
    refine Prod.ext ?_ ?_ <;> (ext j; fin_cases j <;> rfl)
  right_inv w := by
    ext i; fin_cases i <;> rfl
  norm_map' p := by
    let v : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun i : Fin 6 ↦
      if h : i.val < 3 then p.ofLp.1 ⟨i.val, h⟩ else p.ofLp.2 ⟨i.val - 3, by omega⟩
    have hsq : ‖v‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [v]
      ring
    change ‖v‖ = ‖p‖
    nlinarith [norm_nonneg v, norm_nonneg p]

@[simp, grind =]
lemma pairEuclidEquiv_apply_castAdd (y z : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) (Fin.castAdd 3 j) = y j := by
  fin_cases j <;> simp [pairEuclidEquiv]

@[simp, grind =]
lemma pairEuclidEquiv_apply_natAdd (y z : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) (Fin.natAdd 3 j) = z j := by
  fin_cases j <;> simp [pairEuclidEquiv]

@[simp, grind =]
lemma pairEuclidEquiv_apply_zero (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 0 = y 0 :=
  pairEuclidEquiv_apply_castAdd y z 0

@[simp, grind =]
lemma pairEuclidEquiv_apply_one (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 1 = y 1 :=
  pairEuclidEquiv_apply_castAdd y z 1

@[simp, grind =]
lemma pairEuclidEquiv_apply_two (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 2 = y 2 :=
  pairEuclidEquiv_apply_castAdd y z 2

@[simp, grind =]
lemma pairEuclidEquiv_apply_three (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 3 = z 0 :=
  pairEuclidEquiv_apply_natAdd y z 0

@[simp, grind =]
lemma pairEuclidEquiv_apply_four (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 4 = z 1 :=
  pairEuclidEquiv_apply_natAdd y z 1

@[simp, grind =]
lemma pairEuclidEquiv_apply_five (y z : EuclideanSpace ℝ (Fin 3)) :
    pairEuclidEquiv (WithLp.toLp 2 (y, z)) 5 = z 2 :=
  pairEuclidEquiv_apply_natAdd y z 2

/-- Squared-norm identity `‖pairEuclidEquiv (WithLp.toLp 2 (y, z))‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2`. -/
theorem norm_sq_pairEuclidEquiv (y z : EuclideanSpace ℝ (Fin 3)) :
    ‖pairEuclidEquiv (WithLp.toLp 2 (y, z))‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [pairEuclidEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Evaluate a conditioned slow-closure MLP `M : NormalizedMLP 6 width hiddenLayers 3` on a pair
`(y, z)` of three-dimensional state vectors via `pairEuclidEquiv`. -/
noncomputable def evalConditionedMLP {width hiddenLayers : ℕ}
    (M : NormalizedMLP 6 width hiddenLayers 3)
    (y z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  M.evalEuclid (pairEuclidEquiv (WithLp.toLp 2 (y, z)))

lemma evalConditionedMLP_def {width hiddenLayers : ℕ}
    (M : NormalizedMLP 6 width hiddenLayers 3) (y z : EuclideanSpace ℝ (Fin 3)) :
    evalConditionedMLP M y z = M.evalEuclid (pairEuclidEquiv (WithLp.toLp 2 (y, z))) := rfl

/-- Uncurried evaluation `(y, z) ↦ evalConditionedMLP M y z` is `C^∞`-smooth. -/
theorem contDiff_evalConditionedMLP_uncurry {width hiddenLayers : ℕ}
    (M : NormalizedMLP 6 width hiddenLayers 3) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        evalConditionedMLP M p.1 p.2) :=
  M.contDiff_evalEuclid.comp
    (pairEuclidEquiv.contDiff.comp (WithLp.contDiff_toLp (p := 2)))

/-- Two-stage slow neural closure parameterization `y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)`
is `C^∞`-smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_evalConditionedMLP_comp {widthX hiddenLayersX widthZ hiddenLayersZ : ℕ}
    (Mx : NormalizedMLP 6 widthX hiddenLayersX 3)
    (Mz : NormalizedMLP 3 widthZ hiddenLayersZ 3) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)) :=
  (contDiff_evalConditionedMLP_uncurry Mx).comp (contDiff_id.prodMk Mz.contDiff_evalEuclid)

/-- When `1 ≤ hiddenLayersX`, the two-stage conditioned neural parameterization
`y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)` is uniformly bounded in Euclidean norm over all
`y : EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_bound_norm_evalConditionedMLP_comp
    {widthX hiddenLayersX widthZ hiddenLayersZ : ℕ}
    (Mx : NormalizedMLP 6 widthX hiddenLayersX 3)
    (Mz : NormalizedMLP 3 widthZ hiddenLayersZ 3) (hLx : 1 ≤ hiddenLayersX) :
    ∃ B ≥ 0, ∀ y : EuclideanSpace ℝ (Fin 3),
      ‖evalConditionedMLP Mx y (Mz.evalEuclid y)‖ ≤ B := by
  obtain ⟨B, hB₀, hB⟩ := Mx.exists_bound_norm_evalEuclid hLx
  exact ⟨B, hB₀, fun y ↦ hB (pairEuclidEquiv (WithLp.toLp 2 (y, Mz.evalEuclid y)))⟩

/-- Two-stage slow neural closure parameterization `y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)`
is globally Lipschitz on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_lipschitzWith_evalConditionedMLP_comp
    {widthX hiddenLayersX widthZ hiddenLayersZ : ℕ}
    (Mx : NormalizedMLP 6 widthX hiddenLayersX 3)
    (Mz : NormalizedMLP 3 widthZ hiddenLayersZ 3) :
    ∃ K : NNReal,
      LipschitzWith K
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)) := by
  obtain ⟨Kx, hKx⟩ := Mx.exists_lipschitzWith_evalEuclid
  obtain ⟨Kz, hKz⟩ := Mz.exists_lipschitzWith_evalEuclid
  have hpair : LipschitzWith (1 + Kz)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        pairEuclidEquiv (WithLp.toLp 2 (y, Mz.evalEuclid y))) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    let d : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 (y₁ - y₂, Mz.evalEuclid y₁ - Mz.evalEuclid y₂)
    change ‖pairEuclidEquiv d‖ ≤ _
    have hsq : ‖pairEuclidEquiv d‖ ^ 2 ≤ ((1 + (Kz : ℝ)) * ‖y₁ - y₂‖) ^ 2 := by
      rw [norm_sq_pairEuclidEquiv]
      have hz : ‖Mz.evalEuclid y₁ - Mz.evalEuclid y₂‖ ≤ (Kz : ℝ) * ‖y₁ - y₂‖ := by
        simpa [dist_eq_norm] using hKz.dist_le_mul y₁ y₂
      have hz_sq : ‖Mz.evalEuclid y₁ - Mz.evalEuclid y₂‖ ^ 2 ≤ ((Kz : ℝ) * ‖y₁ - y₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      nlinarith [mul_nonneg Kz.coe_nonneg (sq_nonneg ‖y₁ - y₂‖)]
    have hrhs_nn : 0 ≤ ((1 + Kz : NNReal) : ℝ) * ‖y₁ - y₂‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg (pairEuclidEquiv d))]
    simpa [NNReal.coe_add, NNReal.coe_one] using
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)
  exact ⟨Kx * (1 + Kz), hKx.comp hpair⟩

/-! #### Concrete Constructors and Parameter Counts for All Paper Architectures -/

/-- Identity affine normalization layer `x ↦ x` on `ℝ^d`. -/
def idAffineLayer (d : ℕ) : NeuralNetwork.AffineLayer d d := ⟨1, 0⟩

@[simp, grind =]
lemma eval_idAffineLayer {d : ℕ} (x : Fin d → ℝ) : (idAffineLayer d).eval x = x := by
  simp [idAffineLayer, NeuralNetwork.AffineLayer.eval_def]

/-- Elementary rank-one affine layer from `ℝ^m` to `ℝ^n` sending `x` to `(x 0, 0, ..., 0)` when
`m, n ≥ 1`, providing explicit non-constant weights in every paper architecture. -/
def cornerUnitLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

/-- Construct a slow `Z` parameterization (`NormalizedMLP 3 5 1 3`: 1 hidden layer, 5 neurons). -/
def mkSlowZMLP (inNorm : NeuralNetwork.AffineLayer 3 3) (h₁ : NeuralNetwork.AffineLayer 3 5)
    (ro : NeuralNetwork.AffineLayer 5 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 3 5 1 3 := ⟨inNorm, (h₁, ro), outRev⟩

/-- Construct a conditioned slow `X` parameterization (`NormalizedMLP 6 5 1 3`: 1 hidden layer,
5 neurons, taking `(y, z) ∈ ℝ^6`). -/
def mkSlowXMLP (inNorm : NeuralNetwork.AffineLayer 6 6) (h₁ : NeuralNetwork.AffineLayer 6 5)
    (ro : NeuralNetwork.AffineLayer 5 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 6 5 1 3 := ⟨inNorm, (h₁, ro), outRev⟩

/-- Construct a Vanilla Setting I parameterization (`NormalizedMLP 3 20 1 3`: 1 hidden layer,
20 neurons). -/
def mkVanillaSettingIMLP (inNorm : NeuralNetwork.AffineLayer 3 3)
    (h₁ : NeuralNetwork.AffineLayer 3 20) (ro : NeuralNetwork.AffineLayer 20 3)
    (outRev : NeuralNetwork.AffineLayer 3 3) : NormalizedMLP 3 20 1 3 := ⟨inNorm, (h₁, ro), outRev⟩

/-- Construct a Vanilla Setting II parameterization (`NormalizedMLP 3 5 2 3`: 2 hidden layers,
5 neurons per layer). -/
def mkVanillaSettingIIMLP (inNorm : NeuralNetwork.AffineLayer 3 3)
    (h₁ : NeuralNetwork.AffineLayer 3 5) (h₂ : NeuralNetwork.AffineLayer 5 5)
    (ro : NeuralNetwork.AffineLayer 5 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 3 5 2 3 := ⟨inNorm, (h₁, (h₂, ro)), outRev⟩

/-- Construct a Vanilla Setting III parameterization (`NormalizedMLP 3 10 2 3`: 2 hidden layers,
10 neurons per layer). -/
def mkVanillaSettingIIIMLP (inNorm : NeuralNetwork.AffineLayer 3 3)
    (h₁ : NeuralNetwork.AffineLayer 3 10) (h₂ : NeuralNetwork.AffineLayer 10 10)
    (ro : NeuralNetwork.AffineLayer 10 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 3 10 2 3 := ⟨inNorm, (h₁, (h₂, ro)), outRev⟩

/-- Construct a Vanilla Setting IV parameterization (`NormalizedMLP 3 20 2 3`: 2 hidden layers,
20 neurons per layer). -/
def mkVanillaSettingIVMLP (inNorm : NeuralNetwork.AffineLayer 3 3)
    (h₁ : NeuralNetwork.AffineLayer 3 20) (h₂ : NeuralNetwork.AffineLayer 20 20)
    (ro : NeuralNetwork.AffineLayer 20 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 3 20 2 3 := ⟨inNorm, (h₁, (h₂, ro)), outRev⟩

/-- Construct a deep Vanilla NN5 parameterization (`NormalizedMLP 3 20 5 3`: 5 hidden layers,
20 neurons per layer). -/
def mkVanillaNN5MLP (inNorm : NeuralNetwork.AffineLayer 3 3)
    (h₁ : NeuralNetwork.AffineLayer 3 20) (h₂ h₃ h₄ h₅ : NeuralNetwork.AffineLayer 20 20)
    (ro : NeuralNetwork.AffineLayer 20 3) (outRev : NeuralNetwork.AffineLayer 3 3) :
    NormalizedMLP 3 20 5 3 := ⟨inNorm, (h₁, (h₂, (h₃, (h₄, (h₅, ro))))), outRev⟩

/-- Concrete non-constant inhabitant of the slow `Z` architecture (`NormalizedMLP 3 5 1 3`). -/
def canonicalSlowZMLP : NormalizedMLP 3 5 1 3 :=
  mkSlowZMLP (idAffineLayer 3) (cornerUnitLayer 3 5) (cornerUnitLayer 5 3) (idAffineLayer 3)

/-- Concrete non-constant inhabitant of the conditioned slow `X` architecture
(`NormalizedMLP 6 5 1 3`). -/
def canonicalSlowXMLP : NormalizedMLP 6 5 1 3 :=
  mkSlowXMLP (idAffineLayer 6) (cornerUnitLayer 6 5) (cornerUnitLayer 5 3) (idAffineLayer 3)

/-- Concrete non-constant inhabitant of Vanilla Setting I (`NormalizedMLP 3 20 1 3`). -/
def canonicalVanillaSettingIMLP : NormalizedMLP 3 20 1 3 :=
  mkVanillaSettingIMLP (idAffineLayer 3) (cornerUnitLayer 3 20) (cornerUnitLayer 20 3)
    (idAffineLayer 3)

/-- Concrete non-constant inhabitant of Vanilla Setting II (`NormalizedMLP 3 5 2 3`). -/
def canonicalVanillaSettingIIMLP : NormalizedMLP 3 5 2 3 :=
  mkVanillaSettingIIMLP (idAffineLayer 3) (cornerUnitLayer 3 5) (cornerUnitLayer 5 5)
    (cornerUnitLayer 5 3) (idAffineLayer 3)

/-- Concrete non-constant inhabitant of Vanilla Setting III (`NormalizedMLP 3 10 2 3`). -/
def canonicalVanillaSettingIIIMLP : NormalizedMLP 3 10 2 3 :=
  mkVanillaSettingIIIMLP (idAffineLayer 3) (cornerUnitLayer 3 10) (cornerUnitLayer 10 10)
    (cornerUnitLayer 10 3) (idAffineLayer 3)

/-- Concrete non-constant inhabitant of Vanilla Setting IV (`NormalizedMLP 3 20 2 3`). -/
def canonicalVanillaSettingIVMLP : NormalizedMLP 3 20 2 3 :=
  mkVanillaSettingIVMLP (idAffineLayer 3) (cornerUnitLayer 3 20) (cornerUnitLayer 20 20)
    (cornerUnitLayer 20 3) (idAffineLayer 3)

/-- Concrete non-constant inhabitant of deep Vanilla NN5 (`NormalizedMLP 3 20 5 3`). -/
def canonicalVanillaNN5MLP : NormalizedMLP 3 20 5 3 :=
  mkVanillaNN5MLP (idAffineLayer 3) (cornerUnitLayer 3 20) (cornerUnitLayer 20 20)
    (cornerUnitLayer 20 20) (cornerUnitLayer 20 20) (cornerUnitLayer 20 20)
    (cornerUnitLayer 20 3) (idAffineLayer 3)

/-- Architecture invariants for every slow `Z` parameterization (`NormalizedMLP 3 5 1 3`):
`dims = [3, 5, 3]`, `hiddenLength = 1`, `hiddenDim = [5]`, and `paramCount = 38`. -/
theorem slowZ_arch_specs (M : NormalizedMLP 3 5 1 3) :
    M.toANN.dims = [3, 5, 3] ∧ M.toANN.hiddenLength = 1 ∧ M.toANN.hiddenDim = [5] ∧
      M.toANN.paramCount = 38 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for every conditioned slow `X` parameterization
(`NormalizedMLP 6 5 1 3`): `dims = [6, 5, 3]`, `hiddenLength = 1`, `hiddenDim = [5]`, and
`paramCount = 53`. -/
theorem slowX_arch_specs (M : NormalizedMLP 6 5 1 3) :
    M.toANN.dims = [6, 5, 3] ∧ M.toANN.hiddenLength = 1 ∧ M.toANN.hiddenDim = [5] ∧
      M.toANN.paramCount = 53 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for Vanilla Setting I (`NormalizedMLP 3 20 1 3`):
`dims = [3, 20, 3]`, `hiddenLength = 1`, `hiddenDim = [20]`, and `paramCount = 143`. -/
theorem vanillaSettingI_arch_specs (M : NormalizedMLP 3 20 1 3) :
    M.toANN.dims = [3, 20, 3] ∧ M.toANN.hiddenLength = 1 ∧ M.toANN.hiddenDim = [20] ∧
      M.toANN.paramCount = 143 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for Vanilla Setting II (`NormalizedMLP 3 5 2 3`):
`dims = [3, 5, 5, 3]`, `hiddenLength = 2`, `hiddenDim = [5, 5]`, and `paramCount = 68`. -/
theorem vanillaSettingII_arch_specs (M : NormalizedMLP 3 5 2 3) :
    M.toANN.dims = [3, 5, 5, 3] ∧ M.toANN.hiddenLength = 2 ∧ M.toANN.hiddenDim = [5, 5] ∧
      M.toANN.paramCount = 68 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for Vanilla Setting III (`NormalizedMLP 3 10 2 3`):
`dims = [3, 10, 10, 3]`, `hiddenLength = 2`, `hiddenDim = [10, 10]`, and `paramCount = 183`. -/
theorem vanillaSettingIII_arch_specs (M : NormalizedMLP 3 10 2 3) :
    M.toANN.dims = [3, 10, 10, 3] ∧ M.toANN.hiddenLength = 2 ∧ M.toANN.hiddenDim = [10, 10] ∧
      M.toANN.paramCount = 183 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for Vanilla Setting IV (`NormalizedMLP 3 20 2 3`):
`dims = [3, 20, 20, 3]`, `hiddenLength = 2`, `hiddenDim = [20, 20]`, and `paramCount = 563`. -/
theorem vanillaSettingIV_arch_specs (M : NormalizedMLP 3 20 2 3) :
    M.toANN.dims = [3, 20, 20, 3] ∧ M.toANN.hiddenLength = 2 ∧ M.toANN.hiddenDim = [20, 20] ∧
      M.toANN.paramCount = 563 ∧ M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

/-- Architecture invariants for deep Vanilla NN5 (`NormalizedMLP 3 20 5 3`):
`dims = [3, 20, 20, 20, 20, 20, 3]`, `hiddenLength = 5`, `hiddenDim = [20, 20, 20, 20, 20]`, and
`paramCount = 1823`. -/
theorem vanillaNN5_arch_specs (M : NormalizedMLP 3 20 5 3) :
    M.toANN.dims = [3, 20, 20, 20, 20, 20, 3] ∧ M.toANN.hiddenLength = 5 ∧
      M.toANN.hiddenDim = [20, 20, 20, 20, 20] ∧ M.toANN.paramCount = 1823 ∧
      M.toANN.HasPosDims :=
  ⟨by simp, by simp, by simp, M.paramCount_toANN,
    M.hasPosDims_toANN (by decide) (by decide) (by decide)⟩

private lemma eval_cornerUnitLayer_apply {m n : ℕ} (x : Fin m → ℝ) (hm : 0 < m) (i : Fin n) :
    (cornerUnitLayer m n).eval x i = if i.val = 0 then x ⟨0, hm⟩ else 0 := by
  simp only [cornerUnitLayer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    have hsum : (∑ j : Fin m, (if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0) * x j) =
        ∑ j : Fin m, if j = ⟨0, hm⟩ then x j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j.val = 0) ↔ j = ⟨0, hm⟩ := ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
      simp [hi, hj]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)

/-- Concrete non-constancy check: `canonicalSlowZMLP.evalEuclid` is genuinely nonlinear and
non-constant on `EuclideanSpace ℝ (Fin 3)`, and `canonicalSlowZMLP.toANN.paramCount = 38`. -/
theorem canonicalSlowZMLP_nonconstant :
    canonicalSlowZMLP.toANN.dims = [3, 5, 3] ∧
      canonicalSlowZMLP.toANN.paramCount = 38 ∧
      canonicalSlowZMLP.evalEuclid 0 ≠
        canonicalSlowZMLP.evalEuclid (WithLp.toLp 2 ![1, 0, 0]) := by
  refine ⟨(slowZ_arch_specs canonicalSlowZMLP).1, (slowZ_arch_specs canonicalSlowZMLP).2.2.2.1, ?_⟩
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  rw [NormalizedMLP.evalEuclid_apply, NormalizedMLP.evalEuclid_apply,
    NormalizedMLP.evalCoord_eq_comp_inNorm_outRev,
    NormalizedMLP.evalCoord_eq_comp_inNorm_outRev] at h0
  dsimp only [canonicalSlowZMLP, mkSlowZMLP, UniformHiddenChain.toANNChain] at h0
  simp only [eval_idAffineLayer, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, eval_cornerUnitLayer_apply _ (by decide : 0 < 5),
    eval_cornerUnitLayer_apply _ (by decide : 0 < 3), Fin.val_zero, ↓reduceIte,
    NeuralNetwork.multidimAct_apply] at h0
  change Real.tanh 0 = Real.tanh 1 at h0
  rw [Real.tanh_zero] at h0
  exact tanh_one_pos.ne h0

/-- Concrete parameter-count verification on all remaining canonical paper MLP constructors. -/
theorem canonicalPaperMLPs_paramCounts :
    canonicalSlowXMLP.toANN.paramCount = 53 ∧
      canonicalVanillaSettingIMLP.toANN.paramCount = 143 ∧
      canonicalVanillaSettingIIMLP.toANN.paramCount = 68 ∧
      canonicalVanillaSettingIIIMLP.toANN.paramCount = 183 ∧
      canonicalVanillaSettingIVMLP.toANN.paramCount = 563 ∧
      canonicalVanillaNN5MLP.toANN.paramCount = 1823 :=
  ⟨(slowX_arch_specs _).2.2.2.1, (vanillaSettingI_arch_specs _).2.2.2.1,
   (vanillaSettingII_arch_specs _).2.2.2.1, (vanillaSettingIII_arch_specs _).2.2.2.1,
   (vanillaSettingIV_arch_specs _).2.2.2.1, (vanillaNN5_arch_specs _).2.2.2.1⟩

end ConditionedAndPaperArchitectures

/-! ### Empirical $L^2$ Loss Functionals and Dataset Splits -/

section EmpiricalLosses

section GeneralIndex

variable {ι : Type*}

/-- Stage-one empirical $L^2$ loss `∑ j ∈ s, ‖zTarget j - Z (ySample j)‖ ^ 2` fitting the
low-pass-filtered `z` variable from unfiltered `y` samples. -/
noncomputable def stageOneZLoss (s : Finset ι) (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j ∈ s, ‖zTarget j - Z (ySample j)‖ ^ 2

lemma stageOneZLoss_def (s : Finset ι) (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageOneZLoss s zTarget ySample Z = ∑ j ∈ s, ‖zTarget j - Z (ySample j)‖ ^ 2 := rfl

/-- Stage-two empirical $L^2$ loss `∑ j ∈ s, ‖xTarget j - X (ySample j) (Z (ySample j))‖ ^ 2`
fitting the low-pass-filtered `x` variable conditioned on `(y, Z(y))`. -/
noncomputable def stageTwoXLoss (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j ∈ s, ‖xTarget j - X (ySample j) (Z (ySample j))‖ ^ 2

lemma stageTwoXLoss_def (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageTwoXLoss s xTarget ySample Z X =
      ∑ j ∈ s, ‖xTarget j - X (ySample j) (Z (ySample j))‖ ^ 2 := rfl

/-- Vanilla single-stage empirical $L^2$ loss `∑ j ∈ s, ‖xTarget j - V (ySample j)‖ ^ 2` fitting
the unfiltered `x` variable directly from unfiltered `y` samples without conditioning on `z`. -/
noncomputable def vanillaXLoss (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j ∈ s, ‖xTarget j - V (ySample j)‖ ^ 2

lemma vanillaXLoss_def (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vanillaXLoss s xTarget ySample V = ∑ j ∈ s, ‖xTarget j - V (ySample j)‖ ^ 2 := rfl

lemma stageTwoXLoss_eq_vanillaXLoss (s : Finset ι)
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageTwoXLoss s xTarget ySample Z X =
      vanillaXLoss s xTarget ySample (fun y ↦ X y (Z y)) := rfl

private lemma sumSqResidual_nonneg (s : Finset ι) (target sample : ι → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ j ∈ s, ‖target j - F (sample j)‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sumSqResidual_eq_zero_iff (s : Finset ι)
    (target sample : ι → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (∑ j ∈ s, ‖target j - F (sample j)‖ ^ 2) = 0 ↔ ∀ j ∈ s, F (sample j) = target j := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

@[simp, grind =]
lemma stageOneZLoss_empty (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageOneZLoss ∅ zTarget ySample Z = 0 := by simp [stageOneZLoss_def]

@[simp, grind =]
lemma stageTwoXLoss_empty (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageTwoXLoss ∅ xTarget ySample Z X = 0 := by simp [stageTwoXLoss_def]

@[simp, grind =]
lemma vanillaXLoss_empty (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vanillaXLoss ∅ xTarget ySample V = 0 := by simp [vanillaXLoss_def]

/-- Nonnegativity of `stageOneZLoss`. -/
theorem stageOneZLoss_nonneg (s : Finset ι) (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ stageOneZLoss s zTarget ySample Z := sumSqResidual_nonneg s zTarget ySample Z

/-- Nonnegativity of `stageTwoXLoss`. -/
theorem stageTwoXLoss_nonneg (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ stageTwoXLoss s xTarget ySample Z X :=
  sumSqResidual_nonneg s xTarget ySample (fun y ↦ X y (Z y))

/-- Nonnegativity of `vanillaXLoss`. -/
theorem vanillaXLoss_nonneg (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ vanillaXLoss s xTarget ySample V := sumSqResidual_nonneg s xTarget ySample V

/-- Zero-loss characterization for `stageOneZLoss`: the empirical loss vanishes iff `Z` matches
`zTarget` on every sample index `j ∈ s`. -/
theorem stageOneZLoss_eq_zero_iff (s : Finset ι) (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageOneZLoss s zTarget ySample Z = 0 ↔ ∀ j ∈ s, Z (ySample j) = zTarget j :=
  sumSqResidual_eq_zero_iff s zTarget ySample Z

/-- Zero-loss characterization for `stageTwoXLoss`: the empirical loss vanishes iff `X · (Z ·)`
matches `xTarget` on every sample index `j ∈ s`. -/
theorem stageTwoXLoss_eq_zero_iff (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stageTwoXLoss s xTarget ySample Z X = 0 ↔
      ∀ j ∈ s, X (ySample j) (Z (ySample j)) = xTarget j :=
  sumSqResidual_eq_zero_iff s xTarget ySample (fun y ↦ X y (Z y))

/-- Zero-loss characterization for `vanillaXLoss`: the empirical loss vanishes iff `V` matches
`xTarget` on every sample index `j ∈ s`. -/
theorem vanillaXLoss_eq_zero_iff (s : Finset ι) (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vanillaXLoss s xTarget ySample V = 0 ↔ ∀ j ∈ s, V (ySample j) = xTarget j :=
  sumSqResidual_eq_zero_iff s xTarget ySample V

/-- Global optimality (`IsMinOn`) of an exact sample fit for `stageOneZLoss`. -/
theorem isMinOn_stageOneZLoss_of_exact (s : Finset ι)
    (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    {Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hZ : ∀ j ∈ s, Z (ySample j) = zTarget j) :
    IsMinOn (stageOneZLoss s zTarget ySample) Set.univ Z := by
  intro Z' _
  change stageOneZLoss s zTarget ySample Z ≤ stageOneZLoss s zTarget ySample Z'
  rw [(stageOneZLoss_eq_zero_iff s zTarget ySample Z).mpr hZ]
  exact stageOneZLoss_nonneg s zTarget ySample Z'

/-- Global optimality (`IsMinOn`) of an exact sample fit for `stageTwoXLoss`. -/
theorem isMinOn_stageTwoXLoss_of_exact (s : Finset ι)
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ j ∈ s, X (ySample j) (Z (ySample j)) = xTarget j) :
    IsMinOn (stageTwoXLoss s xTarget ySample Z) Set.univ X := by
  intro X' _
  change stageTwoXLoss s xTarget ySample Z X ≤ stageTwoXLoss s xTarget ySample Z X'
  rw [(stageTwoXLoss_eq_zero_iff s xTarget ySample Z X).mpr hX]
  exact stageTwoXLoss_nonneg s xTarget ySample Z X'

/-- Global optimality (`IsMinOn`) of an exact sample fit for `vanillaXLoss`. -/
theorem isMinOn_vanillaXLoss_of_exact (s : Finset ι)
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ j ∈ s, V (ySample j) = xTarget j) :
    IsMinOn (vanillaXLoss s xTarget ySample) Set.univ V := by
  intro V' _
  change vanillaXLoss s xTarget ySample V ≤ vanillaXLoss s xTarget ySample V'
  rw [(vanillaXLoss_eq_zero_iff s xTarget ySample V).mpr hV]
  exact vanillaXLoss_nonneg s xTarget ySample V'

/-- Subtype scaling bridge between `NeuralNetwork.dataLoss` and `stageOneZLoss` on any finite
sample set `s : Finset ι`. -/
theorem card_smul_subtype_dataLoss_eq_stageOneZLoss (s : Finset ι)
    (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    s.card • NeuralNetwork.dataLoss (fun j : s ↦ ySample j.1) (fun j : s ↦ zTarget j.1) Z =
      stageOneZLoss s zTarget ySample Z := by
  rw [NeuralNetwork.dataLoss_def, stageOneZLoss_def, nsmul_eq_mul, Fintype.card_coe]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    rw [mul_div_cancel₀ _ hcard, Finset.univ_eq_attach, ← s.sum_attach]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]

/-- Subtype scaling bridge between `NeuralNetwork.dataLoss` and `stageTwoXLoss` on any finite
sample set `s : Finset ι`. -/
theorem card_smul_subtype_dataLoss_eq_stageTwoXLoss (s : Finset ι)
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    s.card • NeuralNetwork.dataLoss (fun j : s ↦ ySample j.1) (fun j : s ↦ xTarget j.1)
        (fun y ↦ X y (Z y)) = stageTwoXLoss s xTarget ySample Z X :=
  card_smul_subtype_dataLoss_eq_stageOneZLoss s xTarget ySample (fun y ↦ X y (Z y))

/-- Subtype scaling bridge between `NeuralNetwork.dataLoss` and `vanillaXLoss` on any finite
sample set `s : Finset ι`. -/
theorem card_smul_subtype_dataLoss_eq_vanillaXLoss (s : Finset ι)
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    s.card • NeuralNetwork.dataLoss (fun j : s ↦ ySample j.1) (fun j : s ↦ xTarget j.1) V =
      vanillaXLoss s xTarget ySample V :=
  card_smul_subtype_dataLoss_eq_stageOneZLoss s xTarget ySample V

end GeneralIndex

section FintypeBridge

variable {ι : Type*} [Fintype ι]

/-- On a `Fintype` sample index type `ι`, scaling `NeuralNetwork.dataLoss` by `Finset.univ.card`
recovers `stageOneZLoss Finset.univ`. -/
theorem card_smul_dataLoss_eq_stageOneZLoss (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (Finset.univ : Finset ι).card • NeuralNetwork.dataLoss ySample zTarget Z =
      stageOneZLoss Finset.univ zTarget ySample Z := by
  rw [NeuralNetwork.dataLoss_def, stageOneZLoss_def, Finset.card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ hcard]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]

/-- On a `Fintype` sample index type `ι`, scaling `NeuralNetwork.dataLoss` by `Finset.univ.card`
recovers `stageTwoXLoss Finset.univ`. -/
theorem card_smul_dataLoss_eq_stageTwoXLoss (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (Finset.univ : Finset ι).card •
        NeuralNetwork.dataLoss ySample xTarget (fun y ↦ X y (Z y)) =
      stageTwoXLoss Finset.univ xTarget ySample Z X :=
  card_smul_dataLoss_eq_stageOneZLoss xTarget ySample (fun y ↦ X y (Z y))

/-- On a `Fintype` sample index type `ι`, scaling `NeuralNetwork.dataLoss` by `Finset.univ.card`
recovers `vanillaXLoss Finset.univ`. -/
theorem card_smul_dataLoss_eq_vanillaXLoss (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (Finset.univ : Finset ι).card • NeuralNetwork.dataLoss ySample xTarget V =
      vanillaXLoss Finset.univ xTarget ySample V :=
  card_smul_dataLoss_eq_stageOneZLoss xTarget ySample V

end FintypeBridge

/-! #### Disjoint Training / Validation / Testing Split Additivity -/

section DatasetSplit

variable {ι : Type*} [DecidableEq ι]

private lemma sumSqResidual_union_split {sTrain sVal sTest : Finset ι}
    (hTV : Disjoint sTrain sVal) (hTT : Disjoint sTrain sTest) (hVT : Disjoint sVal sTest)
    (target sample : ι → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (∑ j ∈ sTrain ∪ sVal ∪ sTest, ‖target j - F (sample j)‖ ^ 2) =
      (∑ j ∈ sTrain, ‖target j - F (sample j)‖ ^ 2) +
        (∑ j ∈ sVal, ‖target j - F (sample j)‖ ^ 2) +
        (∑ j ∈ sTest, ‖target j - F (sample j)‖ ^ 2) := by
  have hdisj : Disjoint (sTrain ∪ sVal) sTest := Finset.disjoint_union_left.mpr ⟨hTT, hVT⟩
  rw [Finset.sum_union hdisj, Finset.sum_union hTV]

/-- Additivity of `stageOneZLoss` across pairwise disjoint training, validation, and testing
sample sets `(sTrain, sVal, sTest)`. -/
theorem stageOneZLoss_union_split {sTrain sVal sTest : Finset ι}
    (zTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hTV : Disjoint sTrain sVal) (hTT : Disjoint sTrain sTest) (hVT : Disjoint sVal sTest) :
    stageOneZLoss (sTrain ∪ sVal ∪ sTest) zTarget ySample Z =
      stageOneZLoss sTrain zTarget ySample Z + stageOneZLoss sVal zTarget ySample Z +
        stageOneZLoss sTest zTarget ySample Z :=
  sumSqResidual_union_split hTV hTT hVT zTarget ySample Z

/-- Additivity of `stageTwoXLoss` across pairwise disjoint training, validation, and testing
sample sets `(sTrain, sVal, sTest)`. -/
theorem stageTwoXLoss_union_split {sTrain sVal sTest : Finset ι}
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hTV : Disjoint sTrain sVal) (hTT : Disjoint sTrain sTest) (hVT : Disjoint sVal sTest) :
    stageTwoXLoss (sTrain ∪ sVal ∪ sTest) xTarget ySample Z X =
      stageTwoXLoss sTrain xTarget ySample Z X + stageTwoXLoss sVal xTarget ySample Z X +
        stageTwoXLoss sTest xTarget ySample Z X :=
  sumSqResidual_union_split hTV hTT hVT xTarget ySample (fun y ↦ X y (Z y))

/-- Additivity of `vanillaXLoss` across pairwise disjoint training, validation, and testing
sample sets `(sTrain, sVal, sTest)`. -/
theorem vanillaXLoss_union_split {sTrain sVal sTest : Finset ι}
    (xTarget ySample : ι → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hTV : Disjoint sTrain sVal) (hTT : Disjoint sTrain sTest) (hVT : Disjoint sVal sTest) :
    vanillaXLoss (sTrain ∪ sVal ∪ sTest) xTarget ySample V =
      vanillaXLoss sTrain xTarget ySample V + vanillaXLoss sVal xTarget ySample V +
        vanillaXLoss sTest xTarget ySample V :=
  sumSqResidual_union_split hTV hTT hVT xTarget ySample V

end DatasetSplit

section SplitRatios

/-- Training-set fraction `0.7 = 70 / 100` used for both random (`NN₁`) and predefined (`NN₂`)
dataset selection modalities. -/
noncomputable def trainSplitRatio : ℝ := (70 : ℝ) / 100

lemma trainSplitRatio_def : trainSplitRatio = (70 : ℝ) / 100 := rfl

/-- Validation-set fraction `0.15 = 15 / 100` used for both random (`NN₁`) and predefined (`NN₂`)
dataset selection modalities. -/
noncomputable def valSplitRatio : ℝ := (15 : ℝ) / 100

lemma valSplitRatio_def : valSplitRatio = (15 : ℝ) / 100 := rfl

/-- Testing-set fraction `0.15 = 15 / 100` used for both random (`NN₁`) and predefined (`NN₂`)
dataset selection modalities. -/
noncomputable def testSplitRatio : ℝ := (15 : ℝ) / 100

lemma testSplitRatio_def : testSplitRatio = (15 : ℝ) / 100 := rfl

/-- The paper's training (`70%`), validation (`15%`), and testing (`15%`) aspect ratios sum to
unity. -/
theorem paper_split_ratios_sum_eq_one : (70 : ℝ) / 100 + 15 / 100 + 15 / 100 = 1 := by norm_num

/-- Partition-of-unity identity for `trainSplitRatio`, `valSplitRatio`, and `testSplitRatio`. -/
@[simp, grind =]
theorem trainSplitRatio_add_valSplitRatio_add_testSplitRatio :
    trainSplitRatio + valSplitRatio + testSplitRatio = 1 := paper_split_ratios_sum_eq_one

end SplitRatios

end EmpiricalLosses

/-! ### Spherical Visualization Charts -/

section SphericalCharts

/-- Upper-hemisphere Monge lift `(y₁, y₂) ↦ (y₁, y₂, √(r² - y₁² - y₂²))` into
`EuclideanSpace ℝ (Fin 3)` for visualizing neural parameterizations on the sphere of radius `r`. -/
noncomputable def upperSphereLift (r : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.1, q.2, Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2)]

lemma upperSphereLift_def (r : ℝ) (q : ℝ × ℝ) :
    upperSphereLift r q = WithLp.toLp 2 ![q.1, q.2, Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2)] := rfl

/-- Lower-hemisphere Monge lift `(y₁, y₂) ↦ (y₁, y₂, -√(r² - y₁² - y₂²))` into
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lowerSphereLift (r : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.1, q.2, -Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2)]

lemma lowerSphereLift_def (r : ℝ) (q : ℝ × ℝ) :
    lowerSphereLift r q = WithLp.toLp 2 ![q.1, q.2, -Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2)] := rfl

@[simp, grind =]
lemma upperSphereLift_zero (r : ℝ) (q : ℝ × ℝ) : upperSphereLift r q 0 = q.1 := rfl

@[simp, grind =]
lemma upperSphereLift_one (r : ℝ) (q : ℝ × ℝ) : upperSphereLift r q 1 = q.2 := rfl

@[simp, grind =]
lemma upperSphereLift_two (r : ℝ) (q : ℝ × ℝ) :
    upperSphereLift r q 2 = Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2) := rfl

@[simp, grind =]
lemma lowerSphereLift_zero (r : ℝ) (q : ℝ × ℝ) : lowerSphereLift r q 0 = q.1 := rfl

@[simp, grind =]
lemma lowerSphereLift_one (r : ℝ) (q : ℝ × ℝ) : lowerSphereLift r q 1 = q.2 := rfl

@[simp, grind =]
lemma lowerSphereLift_two (r : ℝ) (q : ℝ × ℝ) :
    lowerSphereLift r q 2 = -Real.sqrt (r ^ 2 - q.1 ^ 2 - q.2 ^ 2) := rfl

/-- Over the closed disk `q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2`, `upperSphereLift r q` has squared Euclidean
norm equal to `r ^ 2`. -/
theorem norm_sq_upperSphereLift {r : ℝ} {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    ‖upperSphereLift r q‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [upperSphereLift_zero, upperSphereLift_one, upperSphereLift_two,
    Real.sq_sqrt (by linarith : 0 ≤ r ^ 2 - q.1 ^ 2 - q.2 ^ 2)]
  ring

/-- Over the closed disk `q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2`, `lowerSphereLift r q` has squared Euclidean
norm equal to `r ^ 2`. -/
theorem norm_sq_lowerSphereLift {r : ℝ} {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    ‖lowerSphereLift r q‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [lowerSphereLift_zero, lowerSphereLift_one, lowerSphereLift_two, neg_sq,
    Real.sq_sqrt (by linarith : 0 ≤ r ^ 2 - q.1 ^ 2 - q.2 ^ 2)]
  ring

/-- Whenever `0 ≤ r` and `q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2`, `upperSphereLift r q` lies on the centered
Euclidean sphere `Metric.sphere 0 r`. -/
theorem upperSphereLift_mem_sphere {r : ℝ} {q : ℝ × ℝ}
    (hr : 0 ≤ r) (hq : q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    upperSphereLift r q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_sq_upperSphereLift hq, norm_nonneg (upperSphereLift r q)]

/-- Whenever `0 ≤ r` and `q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2`, `lowerSphereLift r q` lies on the centered
Euclidean sphere `Metric.sphere 0 r`. -/
theorem lowerSphereLift_mem_sphere {r : ℝ} {q : ℝ × ℝ}
    (hr : 0 ≤ r) (hq : q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    lowerSphereLift r q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_sq_lowerSphereLift hq, norm_nonneg (lowerSphereLift r q)]

/-- Equator coincidence: on `q.1 ^ 2 + q.2 ^ 2 = r ^ 2`, the upper and lower hemisphere lifts
agree. -/
theorem upperSphereLift_eq_lowerSphereLift_of_eq {r : ℝ} {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 = r ^ 2) : upperSphereLift r q = lowerSphereLift r q := by
  have hsub : r ^ 2 - q.1 ^ 2 - q.2 ^ 2 = 0 := by linarith
  ext i; fin_cases i <;> simp [hsub]

/-- Exact equator characterization over the closed disk `q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2`: the upper
and lower lifts coincide if and only if `q.1 ^ 2 + q.2 ^ 2 = r ^ 2`. -/
theorem upperSphereLift_eq_lowerSphereLift_iff {r : ℝ} {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    upperSphereLift r q = lowerSphereLift r q ↔ q.1 ^ 2 + q.2 ^ 2 = r ^ 2 := by
  refine ⟨fun h ↦ ?_, upperSphereLift_eq_lowerSphereLift_of_eq⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp only [upperSphereLift_two, lowerSphereLift_two] at h2
  have h0 : r ^ 2 - q.1 ^ 2 - q.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by linarith)).mp (by linarith)
  linarith

/-- Every point `y` on the sphere `‖y‖ ^ 2 = r ^ 2` is recovered by `upperSphereLift r (y 0, y 1)`
when `0 ≤ y 2` and by `lowerSphereLift r (y 0, y 1)` when `y 2 ≤ 0`. -/
theorem sphere_eq_upperSphereLift_or_lowerSphereLift {r : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ‖y‖ ^ 2 = r ^ 2) :
    (0 ≤ y 2 → upperSphereLift r (y 0, y 1) = y) ∧
      (y 2 ≤ 0 → lowerSphereLift r (y 0, y 1) = y) := by
  have hsum : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = r ^ 2 := by
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hy
  have hsub : r ^ 2 - (y 0) ^ 2 - (y 1) ^ 2 = (y 2) ^ 2 := by linarith
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · ext i; fin_cases i
    · rfl
    · rfl
    · simp [hsub, Real.sqrt_sq hpos]
  · ext i; fin_cases i
    · rfl
    · rfl
    · simp [hsub, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]

/-- Continuity of `upperSphereLift r` on `ℝ × ℝ`. -/
theorem continuous_upperSphereLift (r : ℝ) : Continuous (upperSphereLift r) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact Real.continuous_sqrt.comp
      ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))

/-- Continuity of `lowerSphereLift r` on `ℝ × ℝ`. -/
theorem continuous_lowerSphereLift (r : ℝ) : Continuous (lowerSphereLift r) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact (Real.continuous_sqrt.comp
      ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))).neg

/-- Scalar 2D surface chart `(y₁, y₂) ↦ f (upperSphereLift r (y₁, y₂)) j` evaluating component `j`
of a parameterization `f : ℝ³ → ℝ³` on the upper hemisphere of radius `r`. -/
noncomputable def sphereSurfaceUpper (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : ℝ :=
  f (upperSphereLift r q) j

lemma sphereSurfaceUpper_def (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : sphereSurfaceUpper f r j q = f (upperSphereLift r q) j :=
  rfl

@[simp, grind =]
lemma sphereSurfaceUpper_apply (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : sphereSurfaceUpper f r j q = f (upperSphereLift r q) j :=
  rfl

/-- Scalar 2D surface chart `(y₁, y₂) ↦ f (lowerSphereLift r (y₁, y₂)) j` evaluating component `j`
of a parameterization `f : ℝ³ → ℝ³` on the lower hemisphere of radius `r`. -/
noncomputable def sphereSurfaceLower (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : ℝ :=
  f (lowerSphereLift r q) j

lemma sphereSurfaceLower_def (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : sphereSurfaceLower f r j q = f (lowerSphereLift r q) j :=
  rfl

@[simp, grind =]
lemma sphereSurfaceLower_apply (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (j : Fin 3) (q : ℝ × ℝ) : sphereSurfaceLower f r j q = f (lowerSphereLift r q) j :=
  rfl

/-- If `0 ≤ r` and `f` is continuous on the sphere `Metric.sphere 0 r`, then `sphereSurfaceUpper`
is continuous on the closed disk `{q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}`. -/
theorem continuousOn_sphereSurfaceUpper
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℝ} (j : Fin 3)
    (hr : 0 ≤ r) (hf : ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r)) :
    ContinuousOn (sphereSurfaceUpper f r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} := by
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  exact hproj.comp_continuousOn
    (hf.comp (continuous_upperSphereLift r).continuousOn fun _ hq ↦
      upperSphereLift_mem_sphere hr hq)

/-- If `0 ≤ r` and `f` is continuous on the sphere `Metric.sphere 0 r`, then `sphereSurfaceLower`
is continuous on the closed disk `{q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}`. -/
theorem continuousOn_sphereSurfaceLower
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℝ} (j : Fin 3)
    (hr : 0 ≤ r) (hf : ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r)) :
    ContinuousOn (sphereSurfaceLower f r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} := by
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  exact hproj.comp_continuousOn
    (hf.comp (continuous_lowerSphereLift r).continuousOn fun _ hq ↦
      lowerSphereLift_mem_sphere hr hq)

/-- Every globally continuous parameterization `f` induces continuous upper and lower spherical
surface charts on the closed disk `{q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}` for every radius `r`. -/
theorem continuousOn_sphereSurface_of_continuous
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (r : ℝ) (j : Fin 3)
    (hf : Continuous f) :
    ContinuousOn (sphereSurfaceUpper f r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} ∧
      ContinuousOn (sphereSurfaceLower f r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} := by
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  exact ⟨(hproj.comp (hf.comp (continuous_upperSphereLift r))).continuousOn,
    (hproj.comp (hf.comp (continuous_lowerSphereLift r))).continuousOn⟩

/-- Spherical visualization charts of any three-dimensional `NormalizedMLP` (including slow `Z`
and all vanilla `V` settings) are continuous on the closed disk of radius `r`. -/
theorem continuousOn_sphereSurface_evalEuclid {width hiddenLayers : ℕ}
    (M : NormalizedMLP 3 width hiddenLayers 3) (r : ℝ) (j : Fin 3) :
    ContinuousOn (sphereSurfaceUpper M.evalEuclid r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} ∧
      ContinuousOn (sphereSurfaceLower M.evalEuclid r j) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} :=
  continuousOn_sphereSurface_of_continuous r j M.continuous_evalEuclid

/-- Spherical visualization charts of the two-stage conditioned slow neural parameterization
`y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)` are continuous on the closed disk of radius `r`. -/
theorem continuousOn_sphereSurface_evalConditionedMLP
    {widthX hiddenLayersX widthZ hiddenLayersZ : ℕ}
    (Mx : NormalizedMLP 6 widthX hiddenLayersX 3) (Mz : NormalizedMLP 3 widthZ hiddenLayersZ 3)
    (r : ℝ) (j : Fin 3) :
    ContinuousOn
        (sphereSurfaceUpper (fun y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)) r j)
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} ∧
      ContinuousOn
        (sphereSurfaceLower (fun y ↦ evalConditionedMLP Mx y (Mz.evalEuclid y)) r j)
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} :=
  continuousOn_sphereSurface_of_continuous r j (contDiff_evalConditionedMLP_comp Mx Mz).continuous

end SphericalCharts

end Papers.arxiv_2305_04331
