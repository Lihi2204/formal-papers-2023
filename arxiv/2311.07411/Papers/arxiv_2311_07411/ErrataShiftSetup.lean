module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.LargeDeviations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Erratum 4 Companion Setup: State-Dependent Kernel and SPG Trajectory (`arXiv:2311.07411v3`)

This module constructs the `Fin 2 × Fin 2` MDP (`shiftP`, `shiftC`, `shiftRho`), the
state-dependent Rademacher Markov kernel `shiftKernel` (with `L_Λ = (1 / 1000)^2 > 0`,
`σ = 1 / 1000`, `condLMGF shiftKernel v 0 = 0 < condLMGF shiftKernel shiftDir shiftBase`),
the zero-mean Markov noise verification, the gradient Lipschitz estimate `L₁ = 64`, and the
scalar projected coordinate process `shiftX` for the Erratum 4 shift-invariance counterexample.

## Main declarations

- `Papers.arxiv_2311_07411.shiftP`, `Papers.arxiv_2311_07411.shiftC`,
  `Papers.arxiv_2311_07411.shiftRho`, `Papers.arxiv_2311_07411.shiftBase`,
  `Papers.arxiv_2311_07411.shiftDir`, `Papers.arxiv_2311_07411.shiftOmegaMeasure`,
  `Papers.arxiv_2311_07411.shiftKernel`, `Papers.arxiv_2311_07411.shiftθ₁`,
  `Papers.arxiv_2311_07411.shiftZ`, `Papers.arxiv_2311_07411.shiftθSeq`,
  `Papers.arxiv_2311_07411.shiftX`.
- `Papers.arxiv_2311_07411.shiftKernel_subGaussian_and_lipschitz`,
  `Papers.arxiv_2311_07411.shiftMdp_lipschitzWith_grad`,
  `Papers.arxiv_2311_07411.shift_isMarkovZeroMeanNoise`,
  `Papers.arxiv_2311_07411.shiftX_abs_le`, `Papers.arxiv_2311_07411.measurable_shiftX`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorems 1–2 (`lines 460–608`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2311_07411

section ShiftCounterexampleSetup

/-- Four-dimensional logit space on `Fin 2 × Fin 2`. -/
abbrev ShiftE : Type := EuclideanSpace ℝ (Fin 2 × Fin 2)

/-- Infinite Rademacher coin-flip sample space. -/
abbrev ShiftOmega : Type := ℕ → Bool

/-- Uniform initial state distribution on `Fin 2`. -/
def shiftRho : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- Exact probability weight `(shiftRho s).toReal = 1 / 2`. -/
lemma shiftRho_toReal (s : Fin 2) : (shiftRho s).toReal = 1 / 2 := by
  simp [shiftRho]

/-- Full-support positivity for `shiftRho`. -/
lemma shiftRho_pos (s : Fin 2) : 0 < (shiftRho s).toReal := by
  rw [shiftRho_toReal]; norm_num

/-- Uniform transition kernel on `Fin 2 × Fin 2`. -/
def shiftP : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ shiftRho

/-- Pointwise transition distribution `shiftP s a = shiftRho`. -/
@[simp]
lemma shiftP_apply (s a : Fin 2) : shiftP s a = shiftRho := by rfl

/-- Zero cost function on `Fin 2 × Fin 2`. -/
def shiftC : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0

/-- Pointwise zero cost `shiftC s a = 0`. -/
@[simp]
lemma shiftC_apply (s a : Fin 2) : shiftC s a = 0 := by rfl

/-- Standing discount factor lower bound `0 ≤ 1 / 2`. -/
lemma shiftγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num

/-- Standing discount factor upper bound `1 / 2 < 1`. -/
lemma shiftγ₁ : (1 / 2 : ℝ) < 1 := by norm_num

/-- Positive entropy temperature `τ = 32`. -/
lemma shiftτ : (0 : ℝ) < 32 := by norm_num

/-- Unit state-constant logit vector `shiftBase ∈ ker P₀`. -/
def shiftBase : ShiftE :=
  (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ))

/-- Unit row-centered direction `shiftDir ∈ im P₀`. -/
def shiftDir : ShiftE :=
  WithLp.toLp 2 (fun sa : Fin 2 × Fin 2 ↦ if sa.2 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

private lemma shiftBase_apply (s a : Fin 2) : shiftBase (s, a) = 1 / 2 := by
  simp [shiftBase]

/-- `shiftBase` lies in `ker rowCenterLogits`. -/
lemma rowCenterLogits_shiftBase : rowCenterLogits shiftBase = 0 :=
  rowCenterLogits_eq_zero_iff.mpr ⟨fun _ ↦ 1 / 2, shiftBase_apply⟩

private lemma norm_shiftBase : ‖shiftBase‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ sa : Fin 2 × Fin 2, ‖shiftBase sa‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [shiftBase_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hsq, Real.sqrt_one]

/-- `shiftDir` is invariant under row-centering. -/
lemma rowCenterLogits_shiftDir : rowCenterLogits shiftDir = shiftDir := by
  ext ⟨s, a⟩
  have hm : rowMeanLogits shiftDir s = 0 := by
    rw [rowMeanLogits_apply, Fin.sum_univ_two]
    simp [shiftDir]
  rw [rowCenterLogits_apply, hm, sub_zero]

/-- `shiftDir` has Euclidean norm `1`. -/
lemma norm_shiftDir : ‖shiftDir‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ sa : Fin 2 × Fin 2, ‖shiftDir sa‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [shiftDir, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hsq, Real.sqrt_one]

/-- Inner product with `shiftDir` computes half the sum of within-state action gaps. -/
lemma inner_shiftDir_eq (x : ShiftE) :
    ⟪shiftDir, x⟫_ℝ = (1 / 2 : ℝ) * ((x (0, 0) - x (0, 1)) + (x (1, 0) - x (1, 1))) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [shiftDir, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  norm_num; ring

/-- The canonical row-centered optimal logits equal `0` for `shiftP`, `shiftC`. -/
lemma shiftOptLogits_eq_zero :
    softmaxOptLogits shiftP shiftC shiftγ₀ shiftγ₁ shiftτ = 0 := by
  let cv : ℝ := (1 / 2 : ℝ) * ∑ s' : Fin 2,
    (shiftRho s').toReal * softOptValue shiftP (-shiftC) shiftγ₀ shiftγ₁ shiftτ s'
  have hconst : ∀ s a, bellmanActionVal shiftP (-shiftC) (1 / 2)
      (softOptValue shiftP (-shiftC) shiftγ₀ shiftγ₁ shiftτ) s a = cv := fun s a ↦ by
    rw [bellmanActionVal_def]; simp [shiftP, shiftC, cv]
  rw [softmaxOptLogits_def]
  ext sa
  simp only [PiLp.zero_apply, rowCenterLogits_apply, rowMeanLogits_apply, Fin.sum_univ_two,
    Fintype.card_fin, Nat.cast_ofNat, hconst]
  ring

/-- `shiftBase` lies in `optimalParamSet` because `rowCenterLogits shiftBase = 0`. -/
lemma shiftBase_mem_optimalParamSet :
    shiftBase ∈ optimalParamSet shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho := by
  have h0 := softmaxOptLogits_mem_optimalParamSet shiftP shiftC shiftγ₀ shiftγ₁ shiftτ shiftRho
  rw [shiftOptLogits_eq_zero] at h0
  have hpol : softmaxPolicy shiftBase = softmaxPolicy (0 : ShiftE) := by
    rw [← softmaxPolicy_rowCenterLogits shiftBase, rowCenterLogits_shiftBase]
  simpa [optimalParamSet_def, hpol] using h0

private def shiftScale (θ : ShiftE) : ℝ :=
  (1 / 1000 : ℝ) * min ‖θ - rowCenterLogits θ‖ 1

private lemma continuous_shiftScale : Continuous shiftScale :=
  continuous_const.mul ((continuous_id.sub rowCenterLogits.continuous).norm.min continuous_const)

private lemma shiftScale_nonneg (θ : ShiftE) : 0 ≤ shiftScale θ :=
  mul_nonneg (by norm_num) (le_min (norm_nonneg _) zero_le_one)

private lemma shiftScale_le (θ : ShiftE) : shiftScale θ ≤ 1 / 1000 := by
  have h1 : min ‖θ - rowCenterLogits θ‖ 1 ≤ 1 := min_le_right _ _
  rw [shiftScale]; linarith

private lemma shiftScale_zero : shiftScale 0 = 0 := by
  simp [shiftScale]

private lemma shiftScale_of_ker_eq_base {θ : ShiftE}
    (hker : θ - rowCenterLogits θ = shiftBase) : shiftScale θ = 1 / 1000 := by
  rw [shiftScale, hker, norm_shiftBase, min_self, mul_one]

private lemma abs_shiftScale_sub_le (θ₁ θ₂ : ShiftE) :
    |shiftScale θ₁ - shiftScale θ₂| ≤ (1 / 1000 : ℝ) * ‖θ₁ - θ₂‖ := by
  have hmin : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb]
    · exact le_rfl
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp
  have hker : ‖(θ₁ - rowCenterLogits θ₁) - (θ₂ - rowCenterLogits θ₂)‖ ≤ ‖θ₁ - θ₂‖ := by
    have hlin : (θ₁ - rowCenterLogits θ₁) - (θ₂ - rowCenterLogits θ₂) =
        (θ₁ - θ₂) - rowCenterLogits (θ₁ - θ₂) := by
      rw [map_sub]; abel
    rw [hlin]
    have hpyth := norm_sq_eq_norm_rowCenterLogits_sq_add (θ₁ - θ₂)
    exact le_of_sq_le_sq
      (by linarith [sq_nonneg ‖rowCenterLogits (θ₁ - θ₂)‖]) (norm_nonneg _)
  calc |shiftScale θ₁ - shiftScale θ₂|
      = (1 / 1000 : ℝ) *
          |min ‖θ₁ - rowCenterLogits θ₁‖ 1 - min ‖θ₂ - rowCenterLogits θ₂‖ 1| := by
        rw [shiftScale, shiftScale, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 1000 : ℝ) * |‖θ₁ - rowCenterLogits θ₁‖ - ‖θ₂ - rowCenterLogits θ₂‖| :=
        mul_le_mul_of_nonneg_left (hmin _ _) (by norm_num)
    _ ≤ (1 / 1000 : ℝ) * ‖(θ₁ - rowCenterLogits θ₁) - (θ₂ - rowCenterLogits θ₂)‖ :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)
    _ ≤ (1 / 1000 : ℝ) * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_left hker (by norm_num)

private def shiftBitProb : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private def shiftBitMeasure : Measure Bool := bernoulliMeasure true false shiftBitProb

private instance instIsProbShiftBit : IsProbabilityMeasure shiftBitMeasure := by
  rw [shiftBitMeasure]; infer_instance

/-- Infinite product symmetric Rademacher probability measure on `ℕ → Bool`. -/
def shiftOmegaMeasure : Measure ShiftOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ shiftBitMeasure)

private lemma shiftOmegaMeasure_def :
    shiftOmegaMeasure = Measure.infinitePi (fun _ : ℕ ↦ shiftBitMeasure) := rfl

instance instIsProbShiftOmega : IsProbabilityMeasure shiftOmegaMeasure := by
  rw [shiftOmegaMeasure_def]; infer_instance

private def shiftKernelMap (p : ShiftE × Bool) : ShiftE :=
  ((if p.2 then (1 : ℝ) else -1) * shiftScale p.1) • shiftDir

private lemma measurable_shiftKernelMap : Measurable shiftKernelMap := by
  have hflag : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1 := Measurable.of_discrete
  exact ((hflag.comp measurable_snd).mul
    (continuous_shiftScale.measurable.comp measurable_fst)).smul measurable_const

/-- State-dependent symmetric Rademacher Markov kernel along `shiftDir`. -/
def shiftKernel : Kernel ShiftE ShiftE :=
  (Kernel.id ×ₖ Kernel.const ShiftE shiftBitMeasure).map shiftKernelMap

private lemma shiftKernel_apply (θ : ShiftE) :
    shiftKernel θ = shiftBitMeasure.map (fun b ↦ shiftKernelMap (θ, b)) := by
  ext s hs
  have hs' : MeasurableSet (shiftKernelMap ⁻¹' s) := measurable_shiftKernelMap hs
  rw [shiftKernel, Kernel.map_apply _ measurable_shiftKernelMap,
    Measure.map_apply measurable_shiftKernelMap hs, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.prod_apply hs',
    lintegral_dirac' θ (measurable_measure_prodMk_left hs')]
  symm
  have hm : Measurable (fun b : Bool ↦ shiftKernelMap (θ, b)) :=
    measurable_shiftKernelMap.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm hs]
  rfl

private instance instIsMarkovShiftKernel : IsMarkovKernel shiftKernel :=
  ⟨fun θ ↦ by
    rw [shiftKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_shiftKernelMap.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr
      instIsProbShiftBit⟩

private lemma integral_shiftBitMeasure {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] (f : Bool → E') :
    ∫ b, f b ∂shiftBitMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [shiftBitMeasure, bernoulliMeasure_def,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  have hp1 : (unitInterval.toNNReal shiftBitProb : ℝ) = 1 / 2 := by simp [shiftBitProb]
  have hp2 : (unitInterval.toNNReal (unitInterval.symm shiftBitProb) : ℝ) = 1 / 2 := by
    simp [shiftBitProb]; norm_num
  rw [NNReal.smul_def, NNReal.smul_def, hp1, hp2]

/-- Symmetric bit-flip map `ω ↦ (fun k ↦ !(ω k))` preserves `shiftOmegaMeasure`. -/
lemma shiftOmegaMeasure_flip_mp :
    MeasurePreserving (fun (ω : ShiftOmega) k ↦ !(ω k)) shiftOmegaMeasure shiftOmegaMeasure := by
  have hflipB : MeasurePreserving Bool.not shiftBitMeasure shiftBitMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    have hsym : unitInterval.toNNReal (unitInterval.symm shiftBitProb) =
        unitInterval.toNNReal shiftBitProb := by
      rw [← NNReal.coe_inj]; simp [shiftBitProb]; norm_num
    have hnot : Measurable Bool.not := Measurable.of_discrete
    have hae : ∀ ν : Measure Bool, AEMeasurable Bool.not ν := fun _ ↦ hnot.aemeasurable
    rw [shiftBitMeasure, bernoulliMeasure_def]
    simp only [Measure.map_add _ _ hnot, Measure.map_smul _ (hae _),
      Measure.map_dirac' hnot true, Measure.map_dirac' hnot false,
      Bool.not_true, Bool.not_false, hsym, add_comm]
  refine ⟨measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := Bool.not)).comp (measurable_pi_apply k), ?_⟩
  change shiftOmegaMeasure.map (fun ω k ↦ !(ω k)) = shiftOmegaMeasure
  rw [shiftOmegaMeasure_def, Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ shiftBitMeasure)
    (fun _ ↦ hflipB.measurable)]
  simp_rw [hflipB.map_eq]

/-- Expectation of a single coordinate function `ω ↦ g (ω k)` under `shiftOmegaMeasure`. -/
lemma integral_shiftOmega_eval_bool (k : ℕ) (g : Bool → ℝ) :
    ∫ ω, g (ω k) ∂shiftOmegaMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have heval := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ shiftBitMeasure) k).map_eq
  have hg : AEStronglyMeasurable g shiftBitMeasure := Measurable.of_discrete.aestronglyMeasurable
  have hmap : ∫ b, g b ∂(shiftOmegaMeasure.map (Function.eval k)) =
      ∫ ω, g (ω k) ∂shiftOmegaMeasure :=
    integral_map (measurable_pi_apply k).aemeasurable (by rwa [shiftOmegaMeasure_def, heval])
  rw [← hmap, shiftOmegaMeasure_def, heval, integral_shiftBitMeasure]
  simp only [smul_eq_mul]

/-- Coordinate projections `(fun n ω ↦ ω n)` are mutually independent under `shiftOmegaMeasure`. -/
lemma iIndepFun_eval_shiftOmega :
    iIndepFun (fun n (ω : ShiftOmega) ↦ ω n) shiftOmegaMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ shiftBitMeasure) (X := fun _ b ↦ b)
    (fun _ ↦ measurable_id)

private lemma integrable_shiftKernel_of_continuous {E' : Type*} [NormedAddCommGroup E']
    {f : ShiftE → E'} (hf : Continuous f) (θ : ShiftE) :
    Integrable f (shiftKernel θ) := by
  rw [shiftKernel_apply]
  have hg : Measurable fun b : Bool ↦ shiftKernelMap (θ, b) :=
    measurable_shiftKernelMap.comp (measurable_const.prodMk measurable_id)
  exact (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mpr Integrable.of_finite

private lemma integral_shiftKernel_of_continuous {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {f : ShiftE → E'} (hf : Continuous f) (θ : ShiftE) :
    ∫ z, f z ∂(shiftKernel θ) =
      (1 / 2 : ℝ) • f (shiftScale θ • shiftDir) +
        (1 / 2 : ℝ) • f (-(shiftScale θ • shiftDir)) := by
  rw [shiftKernel_apply]
  have hg : Measurable fun b : Bool ↦ shiftKernelMap (θ, b) :=
    measurable_shiftKernelMap.comp (measurable_const.prodMk measurable_id)
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable, integral_shiftBitMeasure]
  simp only [shiftKernelMap, ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul,
    neg_smul]

private lemma condLMGF_shiftKernel (lam θ : ShiftE) :
    condLMGF shiftKernel lam θ = Real.log (Real.cosh (shiftScale θ * ⟪lam, shiftDir⟫_ℝ)) := by
  rw [condLMGF_def]
  have hf : Continuous fun z : ShiftE ↦ Real.exp ⟪lam, z⟫_ℝ :=
    Real.continuous_exp.comp (continuous_const.inner continuous_id)
  rw [integral_shiftKernel_of_continuous hf θ, inner_smul_right, inner_neg_right, inner_smul_right,
    Real.cosh_eq]
  simp only [smul_eq_mul]; congr 1; ring

private lemma abs_tanh_le_self (y : ℝ) : |Real.tanh y| ≤ |y| := by
  have hlip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
    rw [(Real.hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, abs_of_pos (by positivity)]
    have hc : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have hc2 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
    exact div_le_one_of_le₀ hc2 (by positivity)
  have hd := hlip.dist_le_mul y 0
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, Real.tanh_zero, sub_zero, sub_zero] at hd
  exact hd

/-- Global quadratic upper bound `Real.log (Real.cosh y) ≤ y ^ 2 / 2`. -/
lemma log_cosh_le_half_sq (y : ℝ) : Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → Real.log (Real.cosh t) ≤ t ^ 2 / 2 by
    simpa only [Real.cosh_abs, sq_abs] using hnn |y| (abs_nonneg y)
  intro t ht
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - Real.log (Real.cosh u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u - Real.tanh u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      have := ((hasDerivAt_id u).pow 2).div_const 2
      simpa using this
    exact h1.sub (Real.hasDerivAt_log_cosh u)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hg_deriv u).deriv]
    have hu0 : 0 ≤ u := interior_subset hu
    have htanh : Real.tanh u ≤ u :=
      (le_abs_self _).trans ((abs_tanh_le_self u).trans_eq (abs_of_nonneg hu0))
    linarith
  have h0t := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  dsimp only [g] at h0t
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cosh_zero,
    Real.log_one, sub_zero] at h0t
  linarith

private lemma abs_log_cosh_sub_le {u₁ u₂ a σ : ℝ}
    (hu₁ : u₁ ∈ Icc 0 σ) (hu₂ : u₂ ∈ Icc 0 σ) :
    |Real.log (Real.cosh (u₁ * a)) - Real.log (Real.cosh (u₂ * a))| ≤ σ * a ^ 2 * |u₁ - u₂| := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm (Real.log _), abs_sub_comm u₁ u₂]
    exact this hu₂ hu₁ (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun u ↦ Real.log (Real.cosh (u * a))
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (a * Real.tanh (u * a)) u := fun u ↦ by
    have hin : HasDerivAt (fun x : ℝ ↦ x * a) a u := by
      simpa using (hasDerivAt_id u).mul_const a
    refine ((Real.hasDerivAt_log_cosh (u * a)).comp u hin).congr_deriv ?_
    ring
  have hf_cont : ContinuousOn f (Icc u₁ u₂) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hf_deriv u).continuousAt).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont (fun u _ ↦ hf_deriv u)
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  have hc_pos : 0 ≤ c := hu₁.1.trans hc.1.le
  have hc_le : c ≤ σ := hc.2.le.trans hu₂.2
  have hderiv_bd : |a * Real.tanh (c * a)| ≤ σ * a ^ 2 := by
    rw [abs_mul]
    calc |a| * |Real.tanh (c * a)|
        ≤ |a| * |c * a| := mul_le_mul_of_nonneg_left (abs_tanh_le_self _) (abs_nonneg a)
      _ = c * a ^ 2 := by
          rw [abs_mul, abs_of_nonneg hc_pos]; ring_nf; rw [sq_abs]; ring
      _ ≤ σ * a ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg a)
  change |f u₁ - f u₂| ≤ σ * a ^ 2 * |u₁ - u₂|
  rw [abs_sub_comm (f u₁), ← hslope, abs_mul, abs_sub_comm u₁ u₂,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  exact mul_le_mul_of_nonneg_right hderiv_bd (sub_nonneg.mpr hle)

/-- `shiftKernel` is `(1 / 1000)`-sub-Gaussian, has `((1 / 1000)^2)`-Lipschitz conditional LMGF,
vanishes at `0`, and is strictly positive along `(shiftDir, shiftBase)`. -/
lemma shiftKernel_subGaussian_and_lipschitz :
    IsSubGaussianNoise shiftKernel (1 / 1000) ∧
    IsLipschitzCondLMGF shiftKernel ((1 / 1000 : ℝ) ^ 2) ∧
    (∀ v : ShiftE, condLMGF shiftKernel v 0 = 0) ∧
    0 < condLMGF shiftKernel shiftDir shiftBase := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSubGaussianNoise_iff]
    refine ⟨by norm_num, fun lam θ ↦ integrable_shiftKernel_of_continuous
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)) θ, fun lam θ ↦ ?_⟩
    rw [condLMGF_shiftKernel]
    have hlog := log_cosh_le_half_sq (shiftScale θ * ⟪lam, shiftDir⟫_ℝ)
    have hcs : |⟪lam, shiftDir⟫_ℝ| ≤ ‖lam‖ := by
      simpa [norm_shiftDir] using abs_real_inner_le_norm lam shiftDir
    have hcs_sq : ⟪lam, shiftDir⟫_ℝ ^ 2 ≤ ‖lam‖ ^ 2 :=
      sq_le_sq.mpr (hcs.trans_eq (abs_of_nonneg (norm_nonneg lam)).symm)
    have hs_sq : shiftScale θ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (shiftScale_nonneg θ),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]; exact shiftScale_le θ)
    calc Real.log (Real.cosh (shiftScale θ * ⟪lam, shiftDir⟫_ℝ))
        ≤ (shiftScale θ * ⟪lam, shiftDir⟫_ℝ) ^ 2 / 2 := hlog
      _ = (1 / 2 : ℝ) * shiftScale θ ^ 2 * ⟪lam, shiftDir⟫_ℝ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 * ‖lam‖ ^ 2 := by gcongr
  · rw [isLipschitzCondLMGF_iff]
    refine ⟨by positivity, fun lam θ₁ θ₂ ↦ ?_⟩
    rw [condLMGF_shiftKernel, condLMGF_shiftKernel]
    have hbd := abs_log_cosh_sub_le (σ := 1 / 1000)
      ⟨shiftScale_nonneg θ₁, shiftScale_le θ₁⟩ ⟨shiftScale_nonneg θ₂, shiftScale_le θ₂⟩
      (a := ⟪lam, shiftDir⟫_ℝ)
    have hcs : ⟪lam, shiftDir⟫_ℝ ^ 2 ≤ ‖lam‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm lam shiftDir
      rw [norm_shiftDir, mul_one] at h1
      exact sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (norm_nonneg lam)).symm)
    have hdiff := abs_shiftScale_sub_le θ₁ θ₂
    calc |Real.log (Real.cosh (shiftScale θ₁ * ⟪lam, shiftDir⟫_ℝ)) -
            Real.log (Real.cosh (shiftScale θ₂ * ⟪lam, shiftDir⟫_ℝ))|
        ≤ (1 / 1000 : ℝ) * ⟪lam, shiftDir⟫_ℝ ^ 2 * |shiftScale θ₁ - shiftScale θ₂| := hbd
      _ ≤ (1 / 1000 : ℝ) * ‖lam‖ ^ 2 * ((1 / 1000 : ℝ) * ‖θ₁ - θ₂‖) := by gcongr
      _ = (1 / 1000 : ℝ) ^ 2 * ‖lam‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring
  · intro v
    rw [condLMGF_shiftKernel, shiftScale_zero, zero_mul, Real.cosh_zero, Real.log_one]
  · rw [condLMGF_shiftKernel, shiftScale_of_ker_eq_base (by simp [rowCenterLogits_shiftBase]),
      real_inner_self_eq_norm_sq, norm_shiftDir, one_pow, mul_one]
    refine Real.log_pos ?_
    have hgt : 1 < (Real.exp (1 / 1000 : ℝ) + Real.exp (-(1 / 1000 : ℝ))) / 2 := by
      have h1 : 1 + (1 / 1000 : ℝ) ≤ Real.exp (1 / 1000) := by
        linarith [Real.add_one_le_exp (1 / 1000 : ℝ)]
      have h2 : 1 - (1 / 1000 : ℝ) < Real.exp (-(1 / 1000)) := by
        linarith [Real.add_one_lt_exp (by norm_num : -(1 / 1000 : ℝ) ≠ 0)]
      linarith
    rwa [← Real.cosh_eq] at hgt

end ShiftCounterexampleSetup

section ShiftTrajectory

private def shiftGradPhi (x : ℝ) : ℝ := x * Real.exp x / (1 + Real.exp x) ^ 2

private lemma shiftGradPhi_neg (x : ℝ) : shiftGradPhi (-x) = -shiftGradPhi x := by
  rw [shiftGradPhi, shiftGradPhi, Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [he, h1, h2]; ring

private lemma lipschitzWith_shiftGradPhi : LipschitzWith 1 shiftGradPhi := by
  let d : ℝ → ℝ := fun x ↦
    Real.exp x * (1 + Real.exp x + x * (1 - Real.exp x)) / (1 + Real.exp x) ^ 3
  have hd : ∀ x : ℝ, HasDerivAt shiftGradPhi (d x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp x + x * Real.exp x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) ^ 2)
        ((2 : ℕ) * (1 + Real.exp x) ^ (2 - 1) * (0 + Real.exp x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)).pow 2
    refine (h1.div h2 (pow_ne_zero 2 (by positivity))).congr_deriv ?_
    have hpos : 1 + Real.exp x ≠ 0 := by positivity
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul, zero_add, d]
    field_simp [hpos]; ring
  have hd_even : ∀ x : ℝ, d (-x) = d x := fun x ↦ by
    dsimp only [d]; rw [Real.exp_neg]
    have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have h2 : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [he, h1, h2]; ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
  rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
  suffices hnn : ∀ y : ℝ, 0 ≤ y → |d y| ≤ 1 by
    rcases le_total 0 x with hx | hx
    · exact hnn x hx
    · rw [← hd_even x]; exact hnn (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hpos : 0 < 1 + Real.exp y := by positivity
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_ge : 2 * y ≤ Real.exp y := by
    have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    have hsq : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (y / 2 - 1)]
  have h1 : |1 - Real.exp y| ≤ 1 + Real.exp y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum : |Real.exp y * (1 + Real.exp y + y * (1 - Real.exp y))| ≤
      Real.exp y * (1 + Real.exp y) * (1 + y) := by
    rw [abs_mul, abs_of_pos hexp_pos]
    calc Real.exp y * |1 + Real.exp y + y * (1 - Real.exp y)|
        ≤ Real.exp y * (|1 + Real.exp y| + |y * (1 - Real.exp y)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hexp_pos.le
      _ = Real.exp y * ((1 + Real.exp y) + y * |1 - Real.exp y|) := by
          rw [abs_of_pos hpos, abs_mul, abs_of_nonneg hy]
      _ ≤ Real.exp y * ((1 + Real.exp y) + y * (1 + Real.exp y)) := by gcongr
      _ = Real.exp y * (1 + Real.exp y) * (1 + y) := by ring
  have hA : Real.exp y / (1 + Real.exp y) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]; nlinarith [sq_nonneg (1 - Real.exp y)]
  have hB : y * Real.exp y / (1 + Real.exp y) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    nlinarith [hexp_ge, sq_nonneg (1 + Real.exp y)]
  have hC : Real.exp y * (1 + Real.exp y) * (1 + y) / (1 + Real.exp y) ^ 3 ≤ 1 := by
    have heq : Real.exp y * (1 + Real.exp y) * (1 + y) / (1 + Real.exp y) ^ 3 =
        Real.exp y / (1 + Real.exp y) ^ 2 + y * Real.exp y / (1 + Real.exp y) ^ 2 := by
      field_simp [hpos.ne']
    linarith
  dsimp only [d]; rw [abs_div, abs_of_pos (pow_pos hpos 3), div_le_one (pow_pos hpos 3)]
  exact hnum.trans ((div_le_one (pow_pos hpos 3)).mp hC)

/-- Constant state occupancy for every policy under `shiftP`, `shiftRho`, `γ = 1 / 2`. -/
lemma shiftMdp_stateOccupancy (π : Fin 2 → PMF (Fin 2)) (s : Fin 2) :
    stateOccupancy shiftP shiftγ₀ shiftγ₁ (fun s' ↦ (shiftRho s').toReal) π s = 1 := by
  have h := (stateOccupancy_unique shiftP shiftγ₀ shiftγ₁
    (fun s' ↦ (shiftRho s').toReal) π (ρ := fun _ ↦ (1 : ℝ)) ?_).symm
  · exact congr_fun h s
  · ext s'
    have h0 : (π 0 0).toReal + (π 0 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 0)
    have h1 : (π 1 0).toReal + (π 1 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 1)
    simp only [occupancyAdjointOp_apply, shiftP, shiftRho_toReal, Fin.sum_univ_two]
    linarith

private lemma shiftMdp_softmaxRegGrad_apply (θ : ShiftE) (s : Fin 2) :
    softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ (s, 0) =
      32 * shiftGradPhi (θ (s, 0) - θ (s, 1)) ∧
    softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ (s, 1) =
      -32 * shiftGradPhi (θ (s, 0) - θ (s, 1)) := by
  let π := softmaxPolicy θ
  let pAvg : ℝ := -16 * (mdpStateEntropy π 0 + mdpStateEntropy π 1)
  have hv : mdpRegCostVec shiftP shiftC 32 shiftγ₀ shiftγ₁ π =
      fun s' ↦ -32 * mdpStateEntropy π s' + pAvg := by
    rw [mdpRegCostVec_def]; symm
    refine randPolicyValue_unique shiftP _ shiftγ₀ shiftγ₁ π ?_
    ext s'
    simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, shiftP, shiftC, zero_sub,
      Fin.sum_univ_two, shiftRho_toReal]
    have hsum : (π s' 0).toReal + (π s' 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s')
    have hp_sum : (1 / 2 : ℝ) * (-32 * mdpStateEntropy π 0 + pAvg) +
        (1 / 2 : ℝ) * (-32 * mdpStateEntropy π 1 + pAvg) = 2 * pAvg := by
      dsimp only [pAvg]; ring
    rw [hp_sum]; norm_num
    linear_combination (-32 * mdpStateEntropy π s' + pAvg) * hsum
  have hq : mdpRegActionCost shiftP shiftC 32 shiftγ₀ shiftγ₁ π s 0 = pAvg := by
    rw [mdpRegActionCost_def, bellmanActionVal_def, hv]
    simp only [shiftP, shiftC, zero_add, Fin.sum_univ_two, shiftRho_toReal]
    dsimp only [pAvg]; ring
  have hsum : (π s 0).toReal + (π s 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s)
  have hlog : Real.log (π s 0).toReal - Real.log (π s 1).toReal = θ (s, 0) - θ (s, 1) := by
    rw [log_toReal_softmaxPolicy, log_toReal_softmaxPolicy]; ring
  have hadv0 : mdpRegAdvantage shiftP shiftC 32 shiftγ₀ shiftγ₁ π s 0 =
      32 * (π s 1).toReal * (θ (s, 0) - θ (s, 1)) := by
    rw [mdpRegAdvantage_def, hq, hv]; dsimp only
    rw [mdpStateEntropy_def, Fin.sum_univ_two, Real.negMulLog_def]; dsimp only
    have h1p : (π s 1).toReal = 1 - (π s 0).toReal := by linarith
    have heq : pAvg + 32 * Real.log (π s 0).toReal -
        (-32 * (-(π s 0).toReal * Real.log (π s 0).toReal +
          -(π s 1).toReal * Real.log (π s 1).toReal) + pAvg) =
        32 * (π s 1).toReal * (Real.log (π s 0).toReal - Real.log (π s 1).toReal) := by
      rw [h1p]; ring
    rw [heq, hlog]
  let x := θ (s, 0) - θ (s, 1)
  have hp0 : (π s 0).toReal = Real.exp x / (1 + Real.exp x) := by
    rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
    have hexp1 : Real.exp (θ (s, 0)) = Real.exp x * Real.exp (θ (s, 1)) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    have he1 : Real.exp (θ (s, 1)) ≠ 0 := (Real.exp_pos _).ne'
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    rw [hexp1]; field_simp [he1, hden1]; ring
  have hp1 : (π s 1).toReal = 1 / (1 + Real.exp x) := by
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    rw [show (π s 1).toReal = 1 - (π s 0).toReal by linarith, hp0]
    field_simp [hden1]; ring
  have hg0 : softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ (s, 0) =
      32 * shiftGradPhi x := by
    rw [softmaxRegGrad_apply_eq_stateOccupancy, shiftMdp_stateOccupancy, hadv0, hp0, hp1,
      shiftGradPhi]
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [hden1]; dsimp [x]
  have hsum_g : softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ (s, 0) +
      softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ (s, 1) = 0 := by
    simpa [Fin.sum_univ_two] using
      sum_softmaxRegGrad_eq_zero shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ s
  exact ⟨hg0, by linarith⟩

/-- Gradient Lipschitz bound `L₁ = 64` for `softmaxRegGrad shiftP shiftC 32`. -/
lemma shiftMdp_lipschitzWith_grad :
    LipschitzWith 64 (softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ₁ -
      softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ₂‖ ≤ (64 : ℝ) * ‖θ₁ - θ₂‖
  have hsq : ‖softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ₁ -
      softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho θ₂‖ ^ 2 ≤
      ((64 : ℝ) * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨h10, h11⟩ := shiftMdp_softmaxRegGrad_apply θ₁ s
    obtain ⟨h20, h21⟩ := shiftMdp_softmaxRegGrad_apply θ₂ s
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h10, h11, h20, h21]
    have hphi := lipschitzWith_shiftGradPhi.dist_le_mul
      (θ₁ (s, 0) - θ₁ (s, 1)) (θ₂ (s, 0) - θ₂ (s, 1))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hphi
    have hphi_sq : (shiftGradPhi (θ₁ (s, 0) - θ₁ (s, 1)) -
        shiftGradPhi (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 := by
      nlinarith [sq_abs (shiftGradPhi (θ₁ (s, 0) - θ₁ (s, 1)) -
          shiftGradPhi (θ₂ (s, 0) - θ₂ (s, 1))),
        sq_abs ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))), hphi,
        abs_nonneg (shiftGradPhi (θ₁ (s, 0) - θ₁ (s, 1)) -
          shiftGradPhi (θ₂ (s, 0) - θ₂ (s, 1)))]
    have hcs : ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        2 * ((θ₁ (s, 0) - θ₂ (s, 0)) ^ 2 + (θ₁ (s, 1) - θ₂ (s, 1)) ^ 2) := by
      nlinarith [sq_nonneg ((θ₁ (s, 0) - θ₂ (s, 0)) + (θ₁ (s, 1) - θ₂ (s, 1)))]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Step-size schedule `η_n = 2 / (n + 207)` (`η = 2, t₀ = 205`). -/
def shiftηSeq : ℕ → ℝ := spgStepSize 2 205

/-- Function-level expansion `shiftηSeq = spgStepSize 2 205`. -/
lemma shiftηSeq_def : shiftηSeq = spgStepSize 2 205 := by rfl

/-- Pointwise expansion `shiftηSeq n = spgStepSize 2 205 n`. -/
@[simp]
lemma shiftηSeq_apply (n : ℕ) : shiftηSeq n = spgStepSize 2 205 n := by rfl

/-- Deterministic initial iterate `θ₁ ≡ shiftBase ∈ ker P₀`. -/
def shiftθ₁ : ShiftOmega → ShiftE := fun _ ↦ shiftBase

/-- Pointwise constant initialization `shiftθ₁ ω = shiftBase`. -/
@[simp]
lemma shiftθ₁_apply (ω : ShiftOmega) : shiftθ₁ ω = shiftBase := by rfl

/-- Symmetric Rademacher gradient noise along `shiftDir`. -/
def shiftZ (n : ℕ) (ω : ShiftOmega) : ShiftE :=
  (if ω n then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) • shiftDir

/-- SPG iterate trajectory driven by `shiftηSeq`, `shiftθ₁`, and `shiftZ`. -/
def shiftθSeq : ℕ → ShiftOmega → ShiftE :=
  spgIterate shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho shiftηSeq shiftθ₁ shiftZ

/-- Definitional expansion of `shiftθSeq`. -/
lemma shiftθSeq_def :
    shiftθSeq = spgIterate shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho shiftηSeq shiftθ₁ shiftZ := by
  rfl

private lemma measurable_shiftZ (n : ℕ) : Measurable (shiftZ n) := by
  have hb : Measurable fun b : Bool ↦ if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ) :=
    Measurable.of_discrete
  exact ((hb.comp (measurable_pi_apply n)).smul measurable_const)

private lemma shiftθSeq_ker_eq (n : ℕ) (ω : ShiftOmega) :
    shiftθSeq n ω - rowCenterLogits (shiftθSeq n ω) = shiftBase := by
  induction n with
  | zero =>
    simp [shiftθSeq, shiftθ₁, rowCenterLogits_shiftBase]
  | succ n ih =>
    have hg_rc : rowCenterLogits (softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho
        (shiftθSeq n ω)) = softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho
          (shiftθSeq n ω) := by
      ext ⟨s, a⟩
      have hm : rowMeanLogits (softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho
          (shiftθSeq n ω)) s = 0 := by
        rw [rowMeanLogits_apply, sum_softmaxRegGrad_eq_zero, mul_zero]
      rw [rowCenterLogits_apply, hm, sub_zero]
    have hZ_rc : rowCenterLogits (shiftZ n ω) = shiftZ n ω := by
      rw [shiftZ, map_smul, rowCenterLogits_shiftDir]
    have hstep : shiftθSeq (n + 1) ω = shiftθSeq n ω -
        shiftηSeq n • softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) +
        shiftηSeq n • shiftZ n ω := spgIterate_succ _ _ _ _ _ _ _ _ _ n ω
    rw [hstep, map_add, map_sub, map_smul, map_smul, hg_rc, hZ_rc]
    calc (shiftθSeq n ω -
            shiftηSeq n • softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) +
            shiftηSeq n • shiftZ n ω) -
          (rowCenterLogits (shiftθSeq n ω) -
            shiftηSeq n • softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) +
            shiftηSeq n • shiftZ n ω)
        = shiftθSeq n ω - rowCenterLogits (shiftθSeq n ω) := by abel
      _ = shiftBase := ih

private lemma shiftKernel_at_seq (n : ℕ) (ω : ShiftOmega) :
    shiftKernel (shiftθSeq n ω) = shiftOmegaMeasure.map (shiftZ n) := by
  have heval := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ shiftBitMeasure) n).map_eq
  let g : Bool → ShiftE := fun b ↦ (if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) • shiftDir
  have hg : Measurable g :=
    (Measurable.of_discrete (f := fun b : Bool ↦
      if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))).smul measurable_const
  have hZ_eq : shiftZ n = g ∘ Function.eval n := funext fun _ ↦ rfl
  have hmapZ : shiftOmegaMeasure.map (shiftZ n) = shiftBitMeasure.map g := by
    rw [shiftOmegaMeasure_def, hZ_eq, ← Measure.map_map hg (measurable_pi_apply n), heval]
  rw [hmapZ, shiftKernel_apply]
  congr 1; funext b
  simp only [shiftKernelMap, shiftScale_of_ker_eq_base (shiftθSeq_ker_eq n ω), g]
  cases b <;> simp

/-- Verification of Assumption 2 (`IsMarkovZeroMeanNoise`) for `shiftZ` and `shiftKernel`. -/
lemma shift_isMarkovZeroMeanNoise :
    IsMarkovZeroMeanNoise shiftOmegaMeasure shiftθSeq shiftθ₁ shiftZ shiftKernel := by
  rw [isMarkovZeroMeanNoise_iff]
  refine ⟨instIsMarkovShiftKernel, measurable_const, measurable_shiftZ, ?_, ?_⟩
  · intro n φ hφ
    have hiid : iIndepFun shiftZ shiftOmegaMeasure := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ shiftBitMeasure)
      (X := fun _ (b : Bool) ↦ (if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) • shiftDir)
      (fun _ ↦ (Measurable.of_discrete (f := fun b : Bool ↦
        if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))).smul measurable_const)
    have hfin := hiid.indepFun_finset (Finset.range n) {n}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_shiftZ
    have hmL : Measurable (fun f : Finset.range n → ShiftE ↦
        (shiftBase, fun i : Fin n ↦ f ⟨i.1, Finset.mem_range.mpr i.isLt⟩)) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun i : Fin n ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.isLt⟩ : Finset.range n))
    have hmR : Measurable (fun g : ({n} : Finset ℕ) → ShiftE ↦
        g ⟨n, Finset.mem_singleton_self n⟩) :=
      measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
    have hindep : IndepFun (spgHistory shiftθ₁ shiftZ n) (shiftZ n) shiftOmegaMeasure := by
      rw [spgHistory_def]; exact hfin.comp hmL hmR
    have hH_meas := measurable_spgHistory (θ₁ := shiftθ₁) measurable_const measurable_shiftZ n
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hH_meas.aemeasurable
      (measurable_shiftZ n).aemeasurable).mp hindep
    calc ∫⁻ ω, φ (spgHistory shiftθ₁ shiftZ n ω, shiftZ n ω) ∂shiftOmegaMeasure
        = ∫⁻ p, φ p ∂(shiftOmegaMeasure.map
            (fun ω ↦ (spgHistory shiftθ₁ shiftZ n ω, shiftZ n ω))) :=
          (lintegral_map hφ (hH_meas.prodMk (measurable_shiftZ n))).symm
      _ = ∫⁻ p, φ p ∂((shiftOmegaMeasure.map (spgHistory shiftθ₁ shiftZ n)).prod
            (shiftOmegaMeasure.map (shiftZ n))) := by rw [hprod]
      _ = ∫⁻ h, (∫⁻ z, φ (h, z) ∂(shiftOmegaMeasure.map (shiftZ n)))
            ∂(shiftOmegaMeasure.map (spgHistory shiftθ₁ shiftZ n)) :=
          lintegral_prod φ hφ.aemeasurable
      _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory shiftθ₁ shiftZ n ω, z) ∂(shiftOmegaMeasure.map (shiftZ n)))
            ∂shiftOmegaMeasure :=
          lintegral_map hφ.lintegral_prod_right' hH_meas
      _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory shiftθ₁ shiftZ n ω, z) ∂(shiftKernel (shiftθSeq n ω)))
            ∂shiftOmegaMeasure := by
          refine lintegral_congr fun ω ↦ ?_
          rw [shiftKernel_at_seq]
  · intro θ
    have hint_id : Integrable (id : ShiftE → ShiftE) (shiftKernel θ) := by
      simpa using integrable_shiftKernel_of_continuous
        (continuous_id : Continuous (id : ShiftE → ShiftE)) θ
    refine ⟨hint_id, ?_⟩
    rw [integral_shiftKernel_of_continuous (f := fun z : ShiftE ↦ z) continuous_id θ]
    simp

/-- Both states agree identically along `shiftθSeq`. -/
lemma shiftθSeq_state_symm (n : ℕ) (ω : ShiftOmega) (a : Fin 2) :
    shiftθSeq n ω (0, a) = shiftθSeq n ω (1, a) := by
  induction n generalizing a with
  | zero => simp [shiftθSeq, shiftθ₁, shiftBase]
  | succ n ih =>
    have hstep : shiftθSeq (n + 1) ω = shiftθSeq n ω -
        shiftηSeq n • softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) +
        shiftηSeq n • shiftZ n ω := spgIterate_succ _ _ _ _ _ _ _ _ _ n ω
    have h0 := shiftMdp_softmaxRegGrad_apply (shiftθSeq n ω) 0
    have h1 := shiftMdp_softmaxRegGrad_apply (shiftθSeq n ω) 1
    have hdiff : shiftθSeq n ω (0, 0) - shiftθSeq n ω (0, 1) =
        shiftθSeq n ω (1, 0) - shiftθSeq n ω (1, 1) := by
      rw [ih 0, ih 1]
    have hg : softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) (0, a) =
        softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq n ω) (1, a) := by
      fin_cases a <;> dsimp
      · rw [h0.1, h1.1, hdiff]
      · rw [h0.2, h1.2, hdiff]
    have hz : shiftZ n ω (0, a) = shiftZ n ω (1, a) := by
      dsimp only [shiftZ]
      cases ω n <;> fin_cases a <;> simp [shiftDir]
    change shiftθSeq (n + 1) ω (0, a) = shiftθSeq (n + 1) ω (1, a)
    rw [hstep]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ih a, hg, hz]

/-- Scalar action-gap coordinate `shiftX n ω = shiftθSeq n ω (0, 0) - shiftθSeq n ω (0, 1)`. -/
def shiftX (n : ℕ) (ω : ShiftOmega) : ℝ :=
  shiftθSeq n ω (0, 0) - shiftθSeq n ω (0, 1)

/-- Pointwise expansion of `shiftX`. -/
lemma shiftX_apply (n : ℕ) (ω : ShiftOmega) :
    shiftX n ω = shiftθSeq n ω (0, 0) - shiftθSeq n ω (0, 1) := by rfl

/-- Deterministic one-step contraction map for `shiftX`. -/
def shiftStepF (k : ℕ) (x : ℝ) : ℝ :=
  x - 64 * shiftηSeq k * shiftGradPhi x

/-- Antisymmetry of `shiftStepF`. -/
lemma shiftStepF_neg (k : ℕ) (x : ℝ) : shiftStepF k (-x) = -shiftStepF k x := by
  rw [shiftStepF, shiftStepF, shiftGradPhi_neg]; ring

/-- Continuity of `shiftStepF`. -/
lemma continuous_shiftStepF (k : ℕ) : Continuous (shiftStepF k) :=
  continuous_id.sub (continuous_const.mul lipschitzWith_shiftGradPhi.continuous)

/-- Initial scalar coordinate vanishes (`shiftX 0 ω = 0`). -/
lemma shiftX_zero (ω : ShiftOmega) : shiftX 0 ω = 0 := by
  simp [shiftX, shiftθSeq, shiftθ₁, shiftBase]

/-- Exact scalar one-step update for `shiftX`. -/
lemma shiftX_succ (k : ℕ) (ω : ShiftOmega) :
    shiftX (k + 1) ω =
      shiftStepF k (shiftX k ω) +
        shiftηSeq k * (if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) := by
  have hstep : shiftθSeq (k + 1) ω = shiftθSeq k ω -
      shiftηSeq k • softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq k ω) +
      shiftηSeq k • shiftZ k ω := spgIterate_succ _ _ _ _ _ _ _ _ _ k ω
  obtain ⟨hg0, hg1⟩ := shiftMdp_softmaxRegGrad_apply (shiftθSeq k ω) 0
  have hZ0 : shiftZ k ω (0, 0) - shiftZ k ω (0, 1) =
      if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ) := by
    dsimp only [shiftZ]
    cases ω k <;> simp [shiftDir] <;> norm_num
  rw [shiftX, hstep]
  change (shiftθSeq k ω (0, 0) - shiftηSeq k *
      softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq k ω) (0, 0) +
      shiftηSeq k * shiftZ k ω (0, 0)) -
    (shiftθSeq k ω (0, 1) - shiftηSeq k *
      softmaxRegGrad shiftP shiftC 32 shiftγ₀ shiftγ₁ shiftRho (shiftθSeq k ω) (0, 1) +
      shiftηSeq k * shiftZ k ω (0, 1)) = _
  rw [hg0, hg1, shiftStepF]
  have hZ_eq : shiftηSeq k * shiftZ k ω (0, 0) - shiftηSeq k * shiftZ k ω (0, 1) =
      shiftηSeq k * (if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) := by
    rw [← mul_sub, hZ0]
  dsimp only [shiftX]; linear_combination hZ_eq

/-- Two-sided contraction envelope for `shiftStepF k` on `|x| ≤ 1 / 20`. -/
lemma shiftStepF_abs_bounds (k : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 20) :
    (1 - 16 * shiftηSeq k) * |x| ≤ |shiftStepF k x| ∧
    |shiftStepF k x| ≤ (1 - 12 * shiftηSeq k) * |x| := by
  let ck : ℝ := 64 * shiftηSeq k * (Real.exp x / (1 + Real.exp x) ^ 2)
  have hη_nn : 0 ≤ shiftηSeq k := (spgStepSize_pos (by norm_num) (by norm_num) k).le
  have hη_le : shiftηSeq k ≤ 2 / 207 := by
    rw [shiftηSeq, spgStepSize_apply]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h4 : Real.exp x / (1 + Real.exp x) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - Real.exp x)]
  have h5 : 1 / 5 ≤ Real.exp x / (1 + Real.exp x) ^ 2 := by
    have hxb := abs_le.mp hx
    have hex_lo : (19 : ℝ) / 20 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hex_hi : Real.exp x ≤ 20 / 19 := by
      have h1 : (19 : ℝ) / 20 ≤ (Real.exp x)⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
      have h2 := inv_anti₀ (by norm_num) h1; rw [inv_inv] at h2; exact h2.trans (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 + Real.exp x)]
  have hck_eq : shiftStepF k x = (1 - ck) * x := by
    rw [shiftStepF, shiftGradPhi]; dsimp only [ck]; ring
  have hck_lo : 12 * shiftηSeq k ≤ ck := by
    calc 12 * shiftηSeq k ≤ 64 * shiftηSeq k * (1 / 5) := by linarith
      _ ≤ ck := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hck_hi : ck ≤ 16 * shiftηSeq k := by
    calc ck = 64 * shiftηSeq k * (Real.exp x / (1 + Real.exp x) ^ 2) := rfl
      _ ≤ 64 * shiftηSeq k * (1 / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 16 * shiftηSeq k := by ring
  have h1m_nn : 0 ≤ 1 - ck := by linarith
  rw [hck_eq, abs_mul, abs_of_nonneg h1m_nn]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)⟩

/-- Uniform bound `|shiftX n ω| ≤ 1 / 20` across all `n` and `ω`. -/
lemma shiftX_abs_le (n : ℕ) (ω : ShiftOmega) : |shiftX n ω| ≤ 1 / 20 := by
  induction n with
  | zero => rw [shiftX_zero, abs_zero]; norm_num
  | succ k ih =>
    have hη_nn : 0 ≤ shiftηSeq k := (spgStepSize_pos (by norm_num) (by norm_num) k).le
    have hη_le : shiftηSeq k ≤ 2 / 207 := by
      rw [shiftηSeq, spgStepSize_apply]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hfl : |if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)| = 1 / 1000 := by
      cases ω k <;> norm_num
    rw [shiftX_succ]
    calc |shiftStepF k (shiftX k ω) +
            shiftηSeq k * (if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))|
        ≤ |shiftStepF k (shiftX k ω)| +
            |shiftηSeq k * (if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))| := abs_add_le _ _
      _ = |shiftStepF k (shiftX k ω)| + shiftηSeq k * (1 / 1000) := by
          rw [abs_mul, abs_of_nonneg hη_nn, hfl]
      _ ≤ (1 - 12 * shiftηSeq k) * |shiftX k ω| + shiftηSeq k * (1 / 1000) := by
          linarith [(shiftStepF_abs_bounds k ih).2]
      _ ≤ (1 - 12 * shiftηSeq k) * (1 / 20) + shiftηSeq k * (1 / 1000) := by
          gcongr
          linarith
      _ ≤ 1 / 20 := by linarith

/-- Factor `shiftX n` measurably through the first `n` coin flips. -/
lemma shiftX_factor_range (n : ℕ) :
    ∃ (fn : (Finset.range n → Bool) → ℝ), Measurable fn ∧
      ∀ ω : ShiftOmega, shiftX n ω = fn (fun i ↦ ω i.1) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, measurable_const, fun ω ↦ shiftX_zero ω⟩
  | succ k ih =>
    obtain ⟨fn, hfn, heq⟩ := ih
    let fn' : (Finset.range (k + 1) → Bool) → ℝ := fun g ↦
      shiftStepF k (fn (fun i ↦ g ⟨i.1, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)) +
        shiftηSeq k * (if g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ then 1 / 1000 else
          -(1 / 1000))
    have hm_sub : Measurable fun g : Finset.range (k + 1) → Bool ↦
        (fun i : Finset.range k ↦
          g ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hm_last : Measurable fun g : Finset.range (k + 1) → Bool ↦
        if g ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ then (1 / 1000 : ℝ) else
          -(1 / 1000) :=
      (Measurable.of_discrete (f := fun b : Bool ↦
        if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))).comp (measurable_pi_apply _)
    refine ⟨fn',
      ((continuous_shiftStepF k).measurable.comp (hfn.comp hm_sub)).add
        (measurable_const.mul hm_last),
      fun ω ↦ ?_⟩
    rw [shiftX_succ, heq ω]

/-- Measurability of `shiftX n`. -/
lemma measurable_shiftX (n : ℕ) : Measurable (shiftX n) := by
  obtain ⟨fn, hfn, heq⟩ := shiftX_factor_range n
  rw [show shiftX n = fun ω ↦ fn (fun i ↦ ω i.1) from funext heq]
  exact hfn.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

end ShiftTrajectory

end Papers.arxiv_2311_07411

end
end
