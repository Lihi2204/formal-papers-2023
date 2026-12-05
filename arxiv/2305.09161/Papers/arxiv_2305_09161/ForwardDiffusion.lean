module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09161.ChannelModel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# CDDM Forward Diffusion Process, KL Matching, and Training Objective

This module formalizes Section II.B of Tong Wu, Zhiyong Chen, Dazhi He, Liang Qian, Yin Xu,
Meixia Tao, and Wenjun Zhang, *CDDM: Channel Denoising Diffusion Models for Wireless
Communications* (`arXiv:2305.09161v1`), including the cumulative noise schedule
$\bar{\alpha}_t = \prod_{i=1}^t \alpha_i$, the forward diffusion kernels
$q(\mathbf{x}_t \mid \mathbf{x}_{t-1}, \mathbf{h_r})$ and
$q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})$, the iterated Markov chain equivalence, the
vanishing KL divergence
$D_{\mathrm{KL}}(q(\mathbf{x}_m \mid \mathbf{x}_0, \mathbf{h_r}) \,\|\,
p(\mathbf{y_r} \mid \mathbf{x}_0, \mathbf{h_c})) = 0$ at $\bar{\alpha}_m = (1 + \sigma^2)^{-1}$,
the variational bound decomposition, the expected CDDM loss, and Algorithm 1 (`trainCDDM`).

## Source correspondence

* `CDESC-v6.tex`, Section I (`\label{DDPMforward}`) and Section
  II.B (`\label{x_t}`, `\label{reforward}`, `\label{distributionforward}`, `\label{var-bound}`,
  `\label{selectm}`, `\label{simL}`, `\label{L_last}`, `\label{L_CDDM}`, `\label{trainCDDM}`),
  plus the linear schedule parameters in Section IV.

## Source Discrepancies

* In `CDESC-v6.tex:284-286` (`\label{var-bound}`), the variational bound writes both
  `-log p_\theta(x_0 | x_1, h_r)` (labeled `L_0`) and `\sum_{t=1}^m L_{t-1}`, whose `t = 1`
  summand repeats `L_0` instead of summing over `t ∈ {2, ..., m}`.
* In `CDESC-v6.tex:290` (`\label{selectm}`), the step-selection objective is written without an
  absolute value as `2\sigma^2 - (1 - \bar{\alpha}_m)/\bar{\alpha}_m`, which is monotone
  decreasing in `m` rather than minimized at `\bar{\alpha}_m = (1 + \sigma^2)^{-1}` where
  `(1 - \bar{\alpha}_m)/\bar{\alpha}_m = \sigma^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_09161

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MatrixOrder NNReal BigOperators

section NoiseSchedule

/-- Cumulative noise schedule product `\bar{\alpha}_t = \prod_{i=1}^t \alpha_i`. -/
def alphaBar (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, α i

theorem alphaBar_def (α : ℕ → ℝ) (t : ℕ) :
    alphaBar α t = ∏ i ∈ Finset.Icc 1 t, α i := by dsimp [alphaBar]

@[simp]
theorem alphaBar_zero (α : ℕ → ℝ) : alphaBar α 0 = 1 := by simp [alphaBar]

theorem alphaBar_succ (α : ℕ → ℝ) (t : ℕ) :
    alphaBar α (t + 1) = alphaBar α t * α (t + 1) := by
  have hmem : t + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have herase : (Finset.Icc 1 (t + 1)).erase (t + 1) = Finset.Icc 1 t := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [alphaBar, ← Finset.mul_prod_erase _ _ hmem, herase, mul_comm, alphaBar]

@[simp]
theorem alphaBar_one (α : ℕ → ℝ) : alphaBar α 1 = α 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, alphaBar_succ, alphaBar_zero, one_mul]

/-- A valid forward diffusion noise schedule on `{1, ..., T}` satisfies `0 < \alpha_t < 1` for
every step `t ∈ {1, ..., T}`. -/
def IsValidNoiseSchedule (α : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, 0 < α t ∧ α t < 1

theorem isValidNoiseSchedule_def (α : ℕ → ℝ) (T : ℕ) :
    IsValidNoiseSchedule α T ↔ ∀ t ∈ Finset.Icc 1 T, 0 < α t ∧ α t < 1 := by
  dsimp [IsValidNoiseSchedule]; exact Iff.rfl

theorem alphaBar_pos {α : ℕ → ℝ} {T : ℕ} (hα : IsValidNoiseSchedule α T)
    {t : ℕ} (ht : t ≤ T) : 0 < alphaBar α t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [alphaBar_succ]
    exact mul_pos (ih (Nat.le_of_succ_le ht))
      (hα (k + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).1

theorem alphaBar_le_one {α : ℕ → ℝ} {T : ℕ} (hα : IsValidNoiseSchedule α T)
    {t : ℕ} (ht : t ≤ T) : alphaBar α t ≤ 1 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [alphaBar_succ]
    have hk : k ≤ T := Nat.le_of_succ_le ht
    have hlt_one : α (k + 1) ≤ 1 := (hα (k + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).2.le
    exact le_trans (mul_le_mul_of_nonneg_left hlt_one (alphaBar_pos hα hk).le)
      (by simpa using ih hk)

theorem alphaBar_lt_one {α : ℕ → ℝ} {T : ℕ} (hα : IsValidNoiseSchedule α T)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : alphaBar α t < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [alphaBar_succ]
  have hk : k ≤ T := Nat.le_of_succ_le htT
  have hlt : α (k + 1) < 1 := (hα (k + 1) (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (alphaBar_pos hα hk))
    (by simpa using alphaBar_le_one hα hk)

theorem alphaBar_strictAnti {α : ℕ → ℝ} {T : ℕ} (hα : IsValidNoiseSchedule α T)
    {s t : ℕ} (hst : s < t) (ht : t ≤ T) : alphaBar α t < alphaBar α s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hst
  induction d with
  | zero =>
    rw [add_zero, alphaBar_succ]
    have hlt : α (s + 1) < 1 := (hα (s + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).2
    simpa using mul_lt_mul_of_pos_left hlt (alphaBar_pos hα (by omega))
  | succ k ih =>
    have h1 : s + k + 1 ≤ T := by omega
    have h3 : alphaBar α (s + (k + 1) + 1) < alphaBar α (s + k + 1) := by
      have heq : s + (k + 1) + 1 = (s + k + 1) + 1 := by omega
      rw [heq, alphaBar_succ]
      have hlt : α (s + k + 1 + 1) < 1 :=
        (hα (s + k + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).2
      simpa using mul_lt_mul_of_pos_left hlt (alphaBar_pos hα h1)
    exact lt_trans h3 (ih (by omega) h1)

/-- Linear noise schedule interpolating from `\alpha_1` at `t = 1` to `\alpha_T` at `t = T`
(Section IV, `T = 1000`, `\alpha_1 = 0.9999`, `\alpha_T = 0.98`). -/
def linearNoiseSchedule (T : ℕ) (α₁ α_T : ℝ) (t : ℕ) : ℝ :=
  α₁ - ((t - 1 : ℝ) / (T - 1 : ℝ)) * (α₁ - α_T)

theorem linearNoiseSchedule_def (T : ℕ) (α₁ α_T : ℝ) (t : ℕ) :
    linearNoiseSchedule T α₁ α_T t = α₁ - ((t - 1 : ℝ) / (T - 1 : ℝ)) * (α₁ - α_T) := by
  dsimp [linearNoiseSchedule]

/-- The paper's experimental linear schedule (`T = 1000`, `\alpha_1 = 0.9999`, `\alpha_T = 0.98`)
is a valid noise schedule on `{1, ..., 1000}`. -/
theorem isValidNoiseSchedule_paper_default :
    IsValidNoiseSchedule (linearNoiseSchedule 1000 0.9999 0.98) 1000 := by
  intro t ht; rw [Finset.mem_Icc] at ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
  have ht2 : (t : ℝ) ≤ (1000 : ℝ) := by exact_mod_cast ht.2
  dsimp [linearNoiseSchedule]; constructor <;> linarith

end NoiseSchedule

section ForwardProcess

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Initial forward-diffusion state `\mathbf{x}_0 = \mathbf{W_s}\mathbf{x}` (`eq. (15)`). -/
def cddmInitialState (W_s : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  W_s.toEuclideanLin x

theorem cddmInitialState_def (W_s : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    cddmInitialState W_s x = W_s.toEuclideanLin x := by dsimp [cddmInitialState]

/-- One-step CDDM forward diffusion transition (`\label{x_t}`):
`\mathbf{x}_t = \sqrt{\alpha_t}\mathbf{x}_{t-1} +
\sqrt{1 - \alpha_t}\mathbf{W_n}\mathbf{\epsilon}`. -/
def forwardStep (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_prev ε : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  Real.sqrt (α t) • x_prev + Real.sqrt (1 - α t) • W_n.toEuclideanLin ε

theorem forwardStep_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_prev ε : EuclideanSpace ℝ κ) :
    forwardStep α W_n t x_prev ε =
      Real.sqrt (α t) • x_prev + Real.sqrt (1 - α t) • W_n.toEuclideanLin ε := by
  dsimp [forwardStep]

/-- Direct `t`-step CDDM forward reparameterization (`\label{reforward}`):
`\mathbf{x}_t = \sqrt{\bar{\alpha}_t}\mathbf{x}_0 +
\sqrt{1 - \bar{\alpha}_t}\mathbf{W_n}\mathbf{\epsilon}`. -/
def forwardDirect (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 ε : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  Real.sqrt (alphaBar α t) • x_0 + Real.sqrt (1 - alphaBar α t) • W_n.toEuclideanLin ε

theorem forwardDirect_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 ε : EuclideanSpace ℝ κ) :
    forwardDirect α W_n t x_0 ε =
      Real.sqrt (alphaBar α t) • x_0 + Real.sqrt (1 - alphaBar α t) • W_n.toEuclideanLin ε := by
  dsimp [forwardDirect]

@[simp]
theorem forwardDirect_zero (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (x_0 ε : EuclideanSpace ℝ κ) :
    forwardDirect α W_n 0 x_0 ε = x_0 := by simp [forwardDirect]

/-- Conditional Gaussian transition kernel `q(\mathbf{x}_t \mid \mathbf{x}_{t-1}, \mathbf{h_r})`. -/
def forwardTransitionKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_prev : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian (Real.sqrt (α t) • x_prev) ((1 - α t) • W_n ^ 2)

theorem forwardTransitionKernel_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_prev : EuclideanSpace ℝ κ) :
    forwardTransitionKernel α W_n t x_prev =
      multivariateGaussian (Real.sqrt (α t) • x_prev) ((1 - α t) • W_n ^ 2) := by
  dsimp [forwardTransitionKernel]

/-- Conditional Gaussian marginal kernel `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})`
(`\label{distributionforward}`). -/
def forwardMarginalKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian (Real.sqrt (alphaBar α t) • x_0) ((1 - alphaBar α t) • W_n ^ 2)

theorem forwardMarginalKernel_def (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 : EuclideanSpace ℝ κ) :
    forwardMarginalKernel α W_n t x_0 =
      multivariateGaussian (Real.sqrt (alphaBar α t) • x_0) ((1 - alphaBar α t) • W_n ^ 2) := by
  dsimp [forwardMarginalKernel]

@[simp]
theorem forwardMarginalKernel_zero (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (x_0 : EuclideanSpace ℝ κ) :
    forwardMarginalKernel α W_n 0 x_0 = Measure.dirac x_0 := by
  simp [forwardMarginalKernel, TauCeti.Probability.multivariateGaussian_zero_right]

/-- Measurability of the one-step Gaussian forward transition kernel in the previous state. -/
theorem measurable_forwardTransitionKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ) :
    Measurable (forwardTransitionKernel α W_n t) := by
  have hfun : forwardTransitionKernel α W_n t =
      (Function.uncurry (multivariateGaussian (ι := κ))) ∘
        fun x : EuclideanSpace ℝ κ ↦ (Real.sqrt (α t) • x, (1 - α t) • W_n ^ 2) := rfl
  rw [hfun]
  exact ProbabilityTheory.measurable_multivariateGaussian.comp
    ((continuous_const_smul (Real.sqrt (α t))).measurable.prodMk measurable_const)

private theorem posSemidef_smul_sq_of_isSymm {W_n : Matrix κ κ ℝ} (hWn : W_n.IsSymm)
    {c : ℝ} (hc : 0 ≤ c) : (c • W_n ^ 2).PosSemidef := by
  have hsq : W_n ^ 2 = W_n.conjTranspose * W_n := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hWn.eq]
  rw [hsq]; exact (Matrix.posSemidef_conjTranspose_mul_self W_n).smul hc

/-- Pushing forward `\epsilon \sim \mathcal{N}(0, \mathbf{I})` along `forwardStep` gives
`forwardTransitionKernel`. -/
theorem map_forwardStep_stdGaussian (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm)
    {t : ℕ} (hα : α t ≤ 1) (x_prev : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map (forwardStep α W_n t x_prev) =
      forwardTransitionKernel α W_n t x_prev := by
  let L : Matrix κ κ ℝ := Real.sqrt (1 - α t) • W_n
  have hfun : forwardStep α W_n t x_prev =
      fun ε ↦ L.toEuclideanLin ε + Real.sqrt (α t) • x_prev := by
    ext ε; simp [forwardStep, L, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one]
  simp only [map_zero, zero_add, forwardTransitionKernel]
  congr 1
  simp only [L, Matrix.mul_one, Matrix.transpose_smul, hWn.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hα), sq]

/-- Pushing forward `\epsilon \sim \mathcal{N}(0, \mathbf{I})` along `forwardDirect` gives
`forwardMarginalKernel` (`\label{distributionforward}`). -/
theorem map_forwardDirect_stdGaussian (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm)
    {t : ℕ} (hα : alphaBar α t ≤ 1) (x_0 : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map (forwardDirect α W_n t x_0) =
      forwardMarginalKernel α W_n t x_0 := by
  let L : Matrix κ κ ℝ := Real.sqrt (1 - alphaBar α t) • W_n
  have hfun : forwardDirect α W_n t x_0 =
      fun ε ↦ L.toEuclideanLin ε + Real.sqrt (alphaBar α t) • x_0 := by
    ext ε; simp [forwardDirect, L, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one]
  simp only [map_zero, zero_add, forwardMarginalKernel]
  congr 1
  simp only [L, Matrix.mul_one, Matrix.transpose_smul, hWn.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hα), sq]

/-- Exact Gaussian Chapman–Kolmogorov step: if `\mathbf{x}_{t-1} \sim q(\cdot \mid \mathbf{x}_0,
\mathbf{h_r})` and `\mathbf{\epsilon}_t \sim \mathcal{N}(0, \mathbf{I})` are independent, then
`\mathbf{x}_t = \sqrt{\alpha_t}\mathbf{x}_{t-1} +
\sqrt{1 - \alpha_t}\mathbf{W_n}\mathbf{\epsilon}_t`
has marginal distribution `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})`. -/
theorem forwardStep_gaussian_composition (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm)
    {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    let mJoint : EuclideanSpace ℝ (κ ⊕ κ) :=
      WithLp.toLp 2 (Sum.elim (Real.sqrt (alphaBar α (t - 1)) • x_0) 0)
    let SJoint : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
      Matrix.fromBlocks ((1 - alphaBar α (t - 1)) • W_n ^ 2) 0 0 1
    (multivariateGaussian mJoint SJoint).map
        (fun z ↦
          forwardStep α W_n t
            (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)))
            (WithLp.toLp 2 (fun i ↦ z (Sum.inr i)))) =
      forwardMarginalKernel α W_n t x_0 := by
  intro mJoint SJoint
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let L : Matrix κ (κ ⊕ κ) ℝ :=
    Matrix.of fun i j ↦
      Sum.casesOn j
        (fun a ↦ Real.sqrt (α (k + 1)) * (1 : Matrix κ κ ℝ) i a)
        (fun b ↦ Real.sqrt (1 - α (k + 1)) * W_n i b)
  have hmem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htT⟩
  have hα_pos : 0 ≤ α (k + 1) := (hα (k + 1) hmem).1.le
  have hα_le1 : α (k + 1) ≤ 1 := (hα (k + 1) hmem).2.le
  have hbar_pos : 0 ≤ alphaBar α k := (alphaBar_pos hα (by omega)).le
  have hbar_le1 : alphaBar α k ≤ 1 := alphaBar_le_one hα (by omega)
  have hfun :
      (fun z : EuclideanSpace ℝ (κ ⊕ κ) ↦
          forwardStep α W_n (k + 1)
            (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)))
            (WithLp.toLp 2 (fun i ↦ z (Sum.inr i)))) =
        fun z ↦ L.toEuclideanLin z + 0 := by
    ext z i
    simp [L, forwardStep, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      Finset.mul_sum, mul_assoc]
  have hpsd : SJoint.PosSemidef := by
    let B₁ : Matrix κ (κ ⊕ κ) ℝ :=
      Matrix.of fun i j ↦ Sum.casesOn j (fun a ↦ Real.sqrt (1 - alphaBar α k) * W_n i a) (fun _ ↦ 0)
    let B₂ : Matrix κ (κ ⊕ κ) ℝ :=
      Matrix.of fun i j ↦ Sum.casesOn j (fun _ ↦ 0) (fun b ↦ (1 : Matrix κ κ ℝ) i b)
    have hS_eq : SJoint = B₁.conjTranspose * B₁ + B₂.conjTranspose * B₂ := by
      ext a b
      have htrans : W_n.transpose = W_n := hWn.eq
      rcases a with i | i <;> rcases b with j | j
      · suffices (1 - alphaBar α k) * ∑ x, W_n i x * W_n x j =
            ∑ x, Real.sqrt (1 - alphaBar α k) * W_n x i *
              (Real.sqrt (1 - alphaBar α k) * W_n x j) by
          simpa [SJoint, B₁, B₂, Matrix.mul_apply, sq] using this
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hw : W_n x i = W_n i x := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun htrans i) x
        rw [hw, ← mul_assoc, ← mul_assoc, mul_comm (Real.sqrt _ * W_n i x) (Real.sqrt _),
          ← mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr hbar_le1), mul_assoc]
      · simp [SJoint, B₁, B₂, Matrix.mul_apply]
      · simp [SJoint, B₁, B₂, Matrix.mul_apply]
      · simp [SJoint, B₁, B₂, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]
    rw [hS_eq]
    exact (Matrix.posSemidef_conjTranspose_mul_self B₁).add
      (Matrix.posSemidef_conjTranspose_mul_self B₂)
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hpsd]
  simp only [add_zero, forwardMarginalKernel]
  congr 1
  · ext i
    simp [L, mJoint, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      alphaBar_succ, Real.sqrt_mul hbar_pos]
    ring
  · ext i j
    have hcoeff :
        Real.sqrt (α (k + 1)) * Real.sqrt (α (k + 1)) * (1 - alphaBar α k) +
          Real.sqrt (1 - α (k + 1)) * Real.sqrt (1 - α (k + 1)) =
        1 - alphaBar α (k + 1) := by
      rw [Real.mul_self_sqrt hα_pos, Real.mul_self_sqrt (sub_nonneg.mpr hα_le1), alphaBar_succ]
      ring
    have htrans : W_n.transpose = W_n := hWn.eq
    simp only [L, SJoint, Nat.succ_sub_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul, Fintype.sum_sum_type, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one,
      Finset.sum_const_zero, add_zero, zero_add]
    have hsum :
        (∑ x, Real.sqrt (1 - α (k + 1)) * W_n i x *
          (Real.sqrt (1 - α (k + 1)) * W_n j x)) =
        (Real.sqrt (1 - α (k + 1)) * Real.sqrt (1 - α (k + 1))) *
          ∑ x, W_n i x * W_n x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hw : W_n j x = W_n x j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun htrans x) j
      rw [hw]; ring
    rw [hsum, ← hcoeff]
    simp only [sq, Matrix.mul_apply]; ring

/-- Measure-theoretic Chapman–Kolmogorov composition of the Gaussian forward marginal at step
`t - 1` with the one-step transition kernel at step `t`. -/
theorem bind_forwardMarginalKernel_forwardTransitionKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    (forwardMarginalKernel α W_n (t - 1) x_0).bind (forwardTransitionKernel α W_n t) =
      forwardMarginalKernel α W_n t x_0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hmem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htT⟩
  have hα_pos : 0 ≤ α (k + 1) := (hα (k + 1) hmem).1.le
  have hS_step : ((1 - α (k + 1)) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm hWn (sub_nonneg.mpr (hα (k + 1) hmem).2.le)
  have hS_prev : ((1 - alphaBar α k) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm hWn (sub_nonneg.mpr (alphaBar_le_one hα (by omega)))
  have hS_curr : ((1 - alphaBar α (k + 1)) • W_n ^ 2).PosSemidef :=
    posSemidef_smul_sq_of_isSymm hWn (sub_nonneg.mpr (alphaBar_le_one hα htT))
  have hmeas : AEMeasurable (forwardTransitionKernel α W_n (k + 1))
      (forwardMarginalKernel α W_n k x_0) :=
    (measurable_forwardTransitionKernel α W_n (k + 1)).aemeasurable
  have hprob_prev : IsProbabilityMeasure (forwardMarginalKernel α W_n k x_0) := by
    dsimp [forwardMarginalKernel]; infer_instance
  have hprob_curr : IsProbabilityMeasure (forwardMarginalKernel α W_n (k + 1) x_0) := by
    dsimp [forwardMarginalKernel]; infer_instance
  have hprob_bind :
      IsProbabilityMeasure
        ((forwardMarginalKernel α W_n k x_0).bind (forwardTransitionKernel α W_n (k + 1))) :=
    MeasureTheory.isProbabilityMeasure_bind hmeas
      (Filter.Eventually.of_forall fun x ↦ by dsimp [forwardTransitionKernel]; infer_instance)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [Measure.charFun_bind _ hmeas]
  have hchar_step : ∀ x : EuclideanSpace ℝ κ,
      charFun (forwardTransitionKernel α W_n (k + 1) x) u =
        Complex.exp (-(↑(u.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u.ofLp) / 2)) *
          Complex.exp (↑(inner ℝ x (Real.sqrt (α (k + 1)) • u)) * Complex.I) := by
    intro x
    rw [forwardTransitionKernel_def, ProbabilityTheory.charFun_multivariateGaussian hS_step u,
      ← Complex.exp_add, real_inner_smul_right, real_inner_comm, ← real_inner_smul_right]
    ring_nf
  simp_rw [hchar_step]
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.charFun_apply, forwardMarginalKernel_def,
    ProbabilityTheory.charFun_multivariateGaussian hS_prev, forwardMarginalKernel_def,
    ProbabilityTheory.charFun_multivariateGaussian hS_curr, ← Complex.exp_add]
  congr 1
  have hinner_m :
      inner ℝ (Real.sqrt (α (k + 1)) • u) (Real.sqrt (alphaBar α k) • x_0) =
        inner ℝ u (Real.sqrt (alphaBar α (k + 1)) • x_0) := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      alphaBar_succ, Real.sqrt_mul (alphaBar_pos hα (by omega)).le]
    ring
  have hquad :
      (u.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u.ofLp) +
        ((Real.sqrt (α (k + 1)) • u).ofLp ⬝ᵥ
          ((1 - alphaBar α k) • W_n ^ 2).mulVec (Real.sqrt (α (k + 1)) • u).ofLp) =
      u.ofLp ⬝ᵥ ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec u.ofLp := by
    simp only [WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hcoeff :
        (1 - α (k + 1)) + Real.sqrt (α (k + 1)) * (Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) =
          1 - alphaBar α (k + 1) := by
      rw [← mul_assoc, Real.mul_self_sqrt hα_pos, alphaBar_succ]; ring
    rw [← hcoeff]; ring
  have hquadC :
      (↑(u.ofLp ⬝ᵥ ((1 - α (k + 1)) • W_n ^ 2).mulVec u.ofLp) : ℂ) +
        ↑((Real.sqrt (α (k + 1)) • u).ofLp ⬝ᵥ
          ((1 - alphaBar α k) • W_n ^ 2).mulVec (Real.sqrt (α (k + 1)) • u).ofLp) =
      ↑(u.ofLp ⬝ᵥ ((1 - alphaBar α (k + 1)) • W_n ^ 2).mulVec u.ofLp) := by
    exact_mod_cast hquad
  rw [hinner_m]
  linear_combination -hquadC / 2

/-- Iterated Markov forward diffusion kernel obtained by composing `forwardTransitionKernel`
recursively starting from `Measure.dirac x_0`. -/
def forwardChainKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) :
    ℕ → EuclideanSpace ℝ κ → Measure (EuclideanSpace ℝ κ)
  | 0, x_0 => Measure.dirac x_0
  | t + 1, x_0 =>
      (forwardChainKernel α W_n t x_0).bind (forwardTransitionKernel α W_n (t + 1))

@[simp]
theorem forwardChainKernel_zero (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (x_0 : EuclideanSpace ℝ κ) :
    forwardChainKernel α W_n 0 x_0 = Measure.dirac x_0 := by
  dsimp [forwardChainKernel]

theorem forwardChainKernel_succ (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (t : ℕ)
    (x_0 : EuclideanSpace ℝ κ) :
    forwardChainKernel α W_n (t + 1) x_0 =
      (forwardChainKernel α W_n t x_0).bind (forwardTransitionKernel α W_n (t + 1)) := by
  dsimp [forwardChainKernel]

/-- Exact equivalence between the `t`-step iterated Markov forward chain and the closed-form
Gaussian marginal kernel `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h_r})` for every `t ≤ T`. -/
theorem forwardChainKernel_eq_forwardMarginalKernel (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (hWn : W_n.IsSymm) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (htT : t ≤ T)
    (x_0 : EuclideanSpace ℝ κ) :
    forwardChainKernel α W_n t x_0 = forwardMarginalKernel α W_n t x_0 := by
  induction t with
  | zero => rw [forwardChainKernel_zero, forwardMarginalKernel_zero]
  | succ k ih =>
    rw [forwardChainKernel_succ, ih (Nat.le_of_succ_le htT)]
    simpa using bind_forwardMarginalKernel_forwardTransitionKernel α W_n hWn hα
      (Nat.succ_pos k) htT x_0

end ForwardProcess

section KLMatchingAndStepSelection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact distribution match (`eq. (18)`): when `\bar{\alpha}_m = \frac{1}{1 + \sigma^2}`, the
forward diffusion marginal `q(\mathbf{x}_m \mid \mathbf{x}_0, \mathbf{h_r})` at `\mathbf{x}_0 =
\mathbf{W_s}\mathbf{x}` equals the post-equalization Rayleigh conditional distribution
`p(\mathbf{y_r} \mid \mathbf{x}, \mathbf{h_c})`. -/
theorem forwardMarginalKernel_rayleigh_eq_receivedLaw (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ)
    (m : ℕ) (hm : alphaBar α m = 1 / (1 + σ ^ 2)) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    forwardMarginalKernel α (noiseWeightMatrix h_c σ) m
        (cddmInitialState (signalWeightMatrix h_c σ) x) =
      rayleighReceivedLaw h_c σ x := by
  have hsqrt : Real.sqrt (alphaBar α m) = (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    rw [hm, one_div, Real.sqrt_inv]
  have hsub : 1 - alphaBar α m = σ ^ 2 / (1 + σ ^ 2) := by
    rw [hm]; have hne : 1 + σ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [forwardMarginalKernel, cddmInitialState, rayleighReceivedLaw_def, hsqrt, hsub]

/-- **Vanishing KL Divergence** (`eq. (19)`): when `\bar{\alpha}_m = \frac{1}{1 + \sigma^2}`,
`D_{\mathrm{KL}}(q(\mathbf{x}_m \mid \mathbf{x}_0, \mathbf{h_r}) \,\|\,
p(\mathbf{y_r} \mid \mathbf{x}_0, \mathbf{h_c})) = 0`. -/
theorem klDiv_forwardMarginalKernel_rayleigh_eq_zero (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ)
    (m : ℕ) (hm : alphaBar α m = 1 / (1 + σ ^ 2)) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    klDiv
        (forwardMarginalKernel α (noiseWeightMatrix h_c σ) m
          (cddmInitialState (signalWeightMatrix h_c σ) x))
        (rayleighReceivedLaw h_c σ x) = 0 := by
  rw [forwardMarginalKernel_rayleigh_eq_receivedLaw α h_c σ m hm x, rayleighReceivedLaw_def]
  exact klDiv_self _

/-- Vanishing KL divergence under the AWGN channel (`\mathbf{W_s} = \mathbf{I}_{2k}`,
`\mathbf{W_n} = \mathbf{I}_{2k}`) when `\bar{\alpha}_m = \frac{1}{1 + \sigma^2}`. -/
theorem klDiv_forwardMarginalKernel_awgn_eq_zero (α : ℕ → ℝ) (σ : ℝ)
    (m : ℕ) (hm : alphaBar α m = 1 / (1 + σ ^ 2)) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    klDiv (forwardMarginalKernel α 1 m x) (awgnReceivedLaw σ x) = 0 := by
  have hsqrt : Real.sqrt (alphaBar α m) = (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    rw [hm, one_div, Real.sqrt_inv]
  have hsub : 1 - alphaBar α m = σ ^ 2 / (1 + σ ^ 2) := by
    rw [hm]; have hne : 1 + σ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have heq : forwardMarginalKernel α 1 m x = awgnReceivedLaw σ x := by
    rw [forwardMarginalKernel, awgnReceivedLaw_def, hsqrt, hsub]; simp
  rw [heq, awgnReceivedLaw_def]
  exact klDiv_self _

/-- Effective forward diffusion noise-to-signal ratio `(1 - \bar{\alpha}_m) / \bar{\alpha}_m`. -/
def noiseToSignalRatio (α : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 - alphaBar α m) / alphaBar α m

theorem noiseToSignalRatio_def (α : ℕ → ℝ) (m : ℕ) :
    noiseToSignalRatio α m = (1 - alphaBar α m) / alphaBar α m := by dsimp [noiseToSignalRatio]

/-- Repaired step-selection discrepancy `|\sigma^2 - (1 - \bar{\alpha}_m) / \bar{\alpha}_m|`
corresponding to matching `\bar{\alpha}_m = \frac{1}{1 + \sigma^2}` (`\label{selectm}`). -/
def stepSelectionDiscrepancy (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) : ℝ :=
  |σ ^ 2 - noiseToSignalRatio α m|

theorem stepSelectionDiscrepancy_def (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) :
    stepSelectionDiscrepancy α σ m = |σ ^ 2 - noiseToSignalRatio α m| := by
  dsimp [stepSelectionDiscrepancy]

/-- The step-selection discrepancy vanishes if and only if
`\bar{\alpha}_m = \frac{1}{1 + \sigma^2}`. -/
theorem stepSelectionDiscrepancy_eq_zero_iff (α : ℕ → ℝ) (σ : ℝ) (m : ℕ)
    (hpos : 0 < alphaBar α m) :
    stepSelectionDiscrepancy α σ m = 0 ↔ alphaBar α m = 1 / (1 + σ ^ 2) := by
  have hne : alphaBar α m ≠ 0 := hpos.ne'
  have h1s : 1 + σ ^ 2 ≠ 0 := by positivity
  rw [stepSelectionDiscrepancy, abs_eq_zero, sub_eq_zero, noiseToSignalRatio]
  constructor
  · intro h
    have h1 : σ ^ 2 * alphaBar α m = 1 - alphaBar α m := (eq_div_iff hne).mp h
    exact eq_one_div_of_mul_eq_one_right (by linarith)
  · intro h; rw [h]; field_simp; ring

/-- For a valid noise schedule, `m ↦ (1 - \bar{\alpha}_m) / \bar{\alpha}_m` is strictly
increasing on `{0, ..., T}`. -/
theorem noiseToSignalRatio_strictMono {α : ℕ → ℝ} {T : ℕ} (hα : IsValidNoiseSchedule α T)
    {s t : ℕ} (hst : s < t) (ht : t ≤ T) :
    noiseToSignalRatio α s < noiseToSignalRatio α t := by
  have hs_pos : 0 < alphaBar α s := alphaBar_pos hα (by omega)
  have ht_pos : 0 < alphaBar α t := alphaBar_pos hα ht
  have hanti : alphaBar α t < alphaBar α s := alphaBar_strictAnti hα hst ht
  dsimp [noiseToSignalRatio]; rw [div_lt_div_iff₀ hs_pos ht_pos]; nlinarith

end KLMatchingAndStepSelection

section ELBOAndTraining

/-- Exact algebraic decomposition of the variational bound log-density ratio (`\label{var-bound}`):
splitting the reverse chain product `\prod_{t=1}^m p_\theta(\mathbf{x}_{t-1} \mid \mathbf{x}_t,
\mathbf{h_r})` at `t = 1` (`1 \le m`) separates `L_0 = -\log p_\theta(\mathbf{x}_0 \mid
\mathbf{x}_1, \mathbf{h_r})` from the remaining `m - 1` transition terms indexed by
`t \in \{2, \dots, m\}`. -/
theorem elbo_pointwise_log_ratio_identity (m : ℕ) (hm : 1 ≤ m)
    {q_yr p_yr q_xm p_xm : ℝ}
    {q_step p_step : ℕ → ℝ}
    (hq_yr : 0 < q_yr) (hp_yr : 0 < p_yr)
    (hq_xm : 0 < q_xm) (hp_xm : 0 < p_xm)
    (hq_step : ∀ t ∈ Finset.Icc 2 m, 0 < q_step t)
    (hp_step : ∀ t ∈ Finset.Icc 1 m, 0 < p_step t) :
    let q_joint := q_yr * q_xm * (∏ t ∈ Finset.Icc 2 m, q_step t);
    let p_joint := p_yr * p_xm * (∏ t ∈ Finset.Icc 1 m, p_step t);
    -Real.log (p_joint / q_joint) =
      Real.log (q_yr / p_yr) - Real.log (p_step 1) + Real.log (q_xm / p_xm) +
        (∑ t ∈ Finset.Icc 2 m, Real.log (q_step t / p_step t)) := by
  intro q_joint p_joint
  have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  have herase : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
    ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hp_split :
      ∏ t ∈ Finset.Icc 1 m, p_step t = p_step 1 * ∏ t ∈ Finset.Icc 2 m, p_step t := by
    rw [← Finset.mul_prod_erase _ _ h1_mem, herase]
  have hp1_pos : 0 < p_step 1 := hp_step 1 h1_mem
  have hp_tail : ∀ t ∈ Finset.Icc 2 m, 0 < p_step t := fun t ht ↦
    hp_step t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      (Finset.mem_Icc.mp ht).2⟩)
  have hq_prod : 0 < ∏ t ∈ Finset.Icc 2 m, q_step t := Finset.prod_pos fun t ht ↦ hq_step t ht
  have hp_prod : 0 < ∏ t ∈ Finset.Icc 2 m, p_step t := Finset.prod_pos fun t ht ↦ hp_tail t ht
  have hq_pos : 0 < q_joint := by positivity
  have hp_pos : 0 < p_joint := by dsimp [p_joint]; rw [hp_split]; positivity
  rw [← Real.log_inv, inv_div]
  have hratio :
      q_joint / p_joint =
        (q_yr / p_yr) * (p_step 1)⁻¹ * (q_xm / p_xm) *
          ∏ t ∈ Finset.Icc 2 m, (q_step t / p_step t) := by
    dsimp [q_joint, p_joint]; rw [hp_split, Finset.prod_div_distrib]; field_simp
  have hprod_ratio_pos : 0 < ∏ t ∈ Finset.Icc 2 m, (q_step t / p_step t) :=
    Finset.prod_pos fun t ht ↦ div_pos (hq_step t ht) (hp_tail t ht)
  rw [hratio, Real.log_mul (by positivity) hprod_ratio_pos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_prod]
  · ring
  · exact fun t ht ↦ ne_of_gt (div_pos (hq_step t ht) (hp_tail t ht))

/-- Weighted denoising score-matching loss (`\label{simL}`):
`\|\mathbf{W_n}\mathbf{\epsilon} - \mathbf{W_n}\mathbf{\epsilon}_\theta(\mathbf{x}_t,
\mathbf{h_r}, t)\|_2^2`. -/
def cddmWeightedSampleLoss {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (x_0 h_r ε : EuclideanSpace ℝ κ) (t : ℕ) : ℝ :=
  ‖W_n.toEuclideanLin ε - W_n.toEuclideanLin (ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t)‖ ^ 2

theorem cddmWeightedSampleLoss_def {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (x_0 h_r ε : EuclideanSpace ℝ κ) (t : ℕ) :
    cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t =
      ‖W_n.toEuclideanLin ε -
        W_n.toEuclideanLin (ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t)‖ ^ 2 := by
  dsimp [cddmWeightedSampleLoss]

/-- Simplified unweighted CDDM training loss (`\label{L_last}`, `\label{L_CDDM}`):
`\|\mathbf{\epsilon} - \mathbf{\epsilon}_\theta(\sqrt{\bar{\alpha}_t}\mathbf{x}_0 +
\sqrt{1 - \bar{\alpha}_t}\mathbf{W_n}\mathbf{\epsilon}, \mathbf{h_r}, t)\|_2^2`. -/
def cddmSampleLoss {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (x_0 h_r ε : EuclideanSpace ℝ κ) (t : ℕ) : ℝ :=
  ‖ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t‖ ^ 2

theorem cddmSampleLoss_def {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (x_0 h_r ε : EuclideanSpace ℝ κ) (t : ℕ) :
    cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t =
      ‖ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t‖ ^ 2 := by
  dsimp [cddmSampleLoss]

/-- Operator-norm domination relating the weighted objective (`\label{simL}`) to the simplified
loss (`\label{L_last}`). -/
theorem cddmWeightedSampleLoss_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (x_0 h_r ε : EuclideanSpace ℝ κ) (t : ℕ) :
    cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t ≤
      ‖W_n.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t := by
  dsimp [cddmWeightedSampleLoss, cddmSampleLoss]; rw [← map_sub]
  have hle :
      ‖W_n.toEuclideanLin (ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t)‖ ≤
        ‖W_n.toEuclideanLin.toContinuousLinearMap‖ *
          ‖ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t‖ :=
    W_n.toEuclideanLin.toContinuousLinearMap.le_opNorm _
  calc
    ‖W_n.toEuclideanLin (ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t)‖ ^ 2 ≤
        (‖W_n.toEuclideanLin.toContinuousLinearMap‖ *
          ‖ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t‖) ^ 2 := by gcongr
    _ = ‖W_n.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖ε - ε_θ θ (forwardDirect α W_n t x_0 ε) h_r t‖ ^ 2 := by ring

/-- Expected weighted CDDM denoising objective averaged uniformly over `t ∈ {1, ..., T}`,
standard Gaussian noise `\mathbf{\epsilon} \sim \mathcal{N}(0, \mathbf{I})`, and
`\mathbf{x}_0 \sim P_{x_0}`. -/
def cddmWeightedExpectedLoss {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (T : ℕ) (P_x0 : Measure (EuclideanSpace ℝ κ))
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (h_r : EuclideanSpace ℝ κ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
    ∫ x_0, (∫ ε, cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t
      ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) ∂P_x0

theorem cddmWeightedExpectedLoss_def {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (T : ℕ) (P_x0 : Measure (EuclideanSpace ℝ κ))
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (h_r : EuclideanSpace ℝ κ) :
    cddmWeightedExpectedLoss α W_n T P_x0 ε_θ θ h_r =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ∫ x_0, (∫ ε, cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t
          ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) ∂P_x0 := by
  dsimp [cddmWeightedExpectedLoss]

/-- Expected simplified CDDM training loss `L_{\mathrm{CDDM}}(\theta)` averaged uniformly over
`t ∈ {1, ..., T}`, `\mathbf{\epsilon} \sim \mathcal{N}(0, \mathbf{I})`, and
`\mathbf{x}_0 \sim P_{x_0}`. -/
def cddmExpectedLoss {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (T : ℕ) (P_x0 : Measure (EuclideanSpace ℝ κ))
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (h_r : EuclideanSpace ℝ κ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
    ∫ x_0, (∫ ε, cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t
      ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) ∂P_x0

theorem cddmExpectedLoss_def {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (T : ℕ) (P_x0 : Measure (EuclideanSpace ℝ κ))
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (h_r : EuclideanSpace ℝ κ) :
    cddmExpectedLoss α W_n T P_x0 ε_θ θ h_r =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ∫ x_0, (∫ ε, cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t
          ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) ∂P_x0 := by
  dsimp [cddmExpectedLoss]

/-- Expected operator-norm domination relating `cddmWeightedExpectedLoss` to `cddmExpectedLoss`. -/
theorem cddmWeightedExpectedLoss_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (T : ℕ) (P_x0 : Measure (EuclideanSpace ℝ κ))
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) (h_r : EuclideanSpace ℝ κ)
    (hIntW_ε : ∀ t ∈ Finset.Icc 1 T, ∀ x_0,
      Integrable (fun ε ↦ cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t)
        (multivariateGaussian 0 (1 : Matrix κ κ ℝ)))
    (hIntS_ε : ∀ t ∈ Finset.Icc 1 T, ∀ x_0,
      Integrable (fun ε ↦ cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t)
        (multivariateGaussian 0 (1 : Matrix κ κ ℝ)))
    (hIntW_x0 : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun x_0 ↦ ∫ ε, cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t
        ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) P_x0)
    (hIntS_x0 : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun x_0 ↦ ∫ ε, cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t
        ∂(multivariateGaussian 0 (1 : Matrix κ κ ℝ))) P_x0) :
    cddmWeightedExpectedLoss α W_n T P_x0 ε_θ θ h_r ≤
      ‖W_n.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
        cddmExpectedLoss α W_n T P_x0 ε_θ θ h_r := by
  let c : ℝ := ‖W_n.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  rw [cddmWeightedExpectedLoss_def, cddmExpectedLoss_def, mul_comm c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_mono (hIntW_x0 t ht) ((hIntS_x0 t ht).mul_const c) fun x_0 ↦ ?_
  rw [← MeasureTheory.integral_mul_const]
  exact MeasureTheory.integral_mono (hIntW_ε t ht x_0) ((hIntS_ε t ht x_0).mul_const c)
    fun ε ↦ by rw [mul_comm]; exact cddmWeightedSampleLoss_le α W_n ε_θ θ x_0 h_r ε t

/-- Single gradient-descent parameter update of Algorithm 1 (`\label{trainCDDM}`, line 6):
`\theta \leftarrow \theta - \eta \nabla_\theta \|\mathbf{\epsilon} -
\mathbf{\epsilon}_\theta(\sqrt{\bar{\alpha}_t}\mathbf{W_s}\mathbf{x} +
\sqrt{1 - \bar{\alpha}_t}\mathbf{W_n}\mathbf{\epsilon}, \mathbf{h_r}, t)\|_2^2`. -/
def trainCDDMStep {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (α : ℕ → ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (η : ℝ) (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι))
    (h_c : ι → ℂ) (σ : ℝ) (ε : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) : Θ :=
  let x_0 := cddmInitialState (signalWeightMatrix h_c σ) x
  let h_r : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (channelModulusVec h_c)
  θ - η • gradient
    (fun θ' ↦ cddmSampleLoss α (noiseWeightMatrix h_c σ) ε_θ θ' x_0 h_r ε t) θ

theorem trainCDDMStep_def {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (α : ℕ → ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (η : ℝ) (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι))
    (h_c : ι → ℂ) (σ : ℝ) (ε : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ) :
    trainCDDMStep α ε_θ η θ x h_c σ ε t =
      θ - η • gradient
        (fun θ' ↦ cddmSampleLoss α (noiseWeightMatrix h_c σ) ε_θ θ'
          (cddmInitialState (signalWeightMatrix h_c σ) x)
          (WithLp.toLp 2 (channelModulusVec h_c)) ε t) θ := by
  dsimp [trainCDDMStep]

theorem trainCDDMStep_fixed_of_hasGradientAt_zero {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (α : ℕ → ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (η : ℝ) (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι))
    (h_c : ι → ℂ) (σ : ℝ) (ε : EuclideanSpace ℝ (ι ⊕ ι)) (t : ℕ)
    (hgrad : HasGradientAt
      (fun θ' ↦ cddmSampleLoss α (noiseWeightMatrix h_c σ) ε_θ θ'
        (cddmInitialState (signalWeightMatrix h_c σ) x)
        (WithLp.toLp 2 (channelModulusVec h_c)) ε t) 0 θ) :
    trainCDDMStep α ε_θ η θ x h_c σ ε t = θ := by
  rw [trainCDDMStep_def, hgrad.gradient, smul_zero, sub_zero]

end ELBOAndTraining

end Papers.arxiv_2305_09161
