module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.CoordinateCalculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Probability.Process.Filtration

import Mathlib.Tactic.Positivity

/-!
# AdaSAM Algorithm, Adaptive Learning-Rate Bounds, and Filtration Measurability

Formalizes the AdaSAM optimizer (`Algorithm 1`) and the deterministic trajectory estimates from
`arXiv:2303.00565v1`:

1. Hyperparameters (`AdaSAMParams`, `AdaSAMParams.IsAdmissible`) and iterate state (`AdaSAMState`).
2. SAM perturbation `samPerturb`, mini-batch gradient `batchGrad`, AdaSAM transition `adaSAMStep`,
   and trajectory `adaSAMTraj`.
3. Uniform bounds on the first moment, second moment, and effective learning rate `η_t` (Lemma 3),
   together with `ℓ₁` and squared `ℓ₂` telescoping bounds (Lemma 4) and filtration measurability.

## Main declarations

- `Papers.arxiv_2303_00565.AdaSAMParams`, `Papers.arxiv_2303_00565.AdaSAMParams.IsAdmissible`
- `Papers.arxiv_2303_00565.AdaSAMState`, `Papers.arxiv_2303_00565.AdaSAMState.init`
- `Papers.arxiv_2303_00565.samPerturb`, `Papers.arxiv_2303_00565.batchGrad`,
  `Papers.arxiv_2303_00565.adaSAMStep`, `Papers.arxiv_2303_00565.adaSAMTraj`
- `Papers.arxiv_2303_00565.abs_adaSAMTraj_firstMoment_le`,
  `Papers.arxiv_2303_00565.adaSAMTraj_effStep_bounds`
- `Papers.arxiv_2303_00565.sum_l1Norm_effStep_sub_le`,
  `Papers.arxiv_2303_00565.integral_sum_l1Norm_effStep_sub_le`,
  `Papers.arxiv_2303_00565.sum_norm_sq_effStep_sub_le`
- `Papers.arxiv_2303_00565.measurable_adaSAMTraj`,
  `Papers.arxiv_2303_00565.norm_adaSAMTraj_params_succ_sub_le`,
  `Papers.arxiv_2303_00565.norm_adaSAMTraj_params_sub_init_le`

## Source correspondence

- `3-method.tex`, : `AdaSAMParams`, `AdaSAMState`, `samPerturb`,
  `batchGrad`, `adaSAMStep`, `adaSAMTraj`.
- `6-appendix.tex`, : `adaSAMTraj_effStep_bounds`.
- `6-appendix.tex`, Lemma 4 (lines 228–242): `sum_l1Norm_effStep_sub_le`,
  `integral_sum_l1Norm_effStep_sub_le`.
- `6-appendix.tex`, line 185: `sum_norm_sq_effStep_sub_le`.

## Formalization Notes

- None in the definitions and deterministic bounds formalized in this module; see
  `README.md#formalization-notes` for
  Lemma 10 and the auxiliary-sequence convention `x_{-1} = x_0`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00565

open MeasureTheory Finset
open scoped RealInnerProductSpace

/-! ### Hyperparameters and admissibility -/

/-- Hyperparameters of the AdaSAM optimizer: base learning rate `γ` (`lr`), perturbation radius `ρ`
(`rho`), first- and second-moment decay parameters `β₁, β₂` (`beta1, beta2`), and stabilizer `ε`
(`eps`, with `v̂_{-1} = ε²`). -/
@[ext]
structure AdaSAMParams where
  /-- Base learning rate `γ`. -/
  lr : ℝ
  /-- Perturbation neighborhood radius `ρ`. -/
  rho : ℝ
  /-- First-moment momentum parameter `β₁`. -/
  beta1 : ℝ
  /-- Second-moment exponential decay parameter `β₂`. -/
  beta2 : ℝ
  /-- Denominator stabilization scalar `ε` (`v̂_{-1} = ε²`). -/
  eps : ℝ

/-- Admissibility condition for AdaSAM hyperparameters: `0 < γ`, `0 ≤ ρ`, `0 ≤ β₁ < 1`,
`0 ≤ β₂ ≤ 1`, and `0 < ε`. -/
def AdaSAMParams.IsAdmissible (cfg : AdaSAMParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.rho ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧
    0 ≤ cfg.beta2 ∧ cfg.beta2 ≤ 1 ∧ 0 < cfg.eps

/-- Definitional unfolding of `AdaSAMParams.IsAdmissible`. -/
theorem AdaSAMParams.isAdmissible_def (cfg : AdaSAMParams) :
    cfg.IsAdmissible = (0 < cfg.lr ∧ 0 ≤ cfg.rho ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧
      0 ≤ cfg.beta2 ∧ cfg.beta2 ≤ 1 ∧ 0 < cfg.eps) :=
  rfl

/-- Characterization of `AdaSAMParams.IsAdmissible`. -/
@[simp, grind =]
theorem AdaSAMParams.isAdmissible_iff (cfg : AdaSAMParams) :
    cfg.IsAdmissible ↔ 0 < cfg.lr ∧ 0 ≤ cfg.rho ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧
      0 ≤ cfg.beta2 ∧ cfg.beta2 ≤ 1 ∧ 0 < cfg.eps :=
  Iff.rfl

namespace AdaSAMParams.IsAdmissible

/-- Base learning rate `γ` is strictly positive. -/
theorem lr_pos {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 < cfg.lr := h.1
/-- Perturbation radius `ρ` is nonnegative. -/
theorem rho_nonneg {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 ≤ cfg.rho := h.2.1
/-- Momentum parameter `β₁` is nonnegative. -/
theorem beta1_nonneg {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 ≤ cfg.beta1 := h.2.2.1
/-- Momentum parameter `β₁` is strictly less than `1`. -/
theorem beta1_lt_one {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : cfg.beta1 < 1 := h.2.2.2.1
/-- Second-moment parameter `β₂` is nonnegative. -/
theorem beta2_nonneg {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 ≤ cfg.beta2 := h.2.2.2.2.1
/-- Second-moment parameter `β₂` is at most `1`. -/
theorem beta2_le_one {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : cfg.beta2 ≤ 1 := h.2.2.2.2.2.1
/-- Stabilizer `ε` is strictly positive. -/
theorem eps_pos {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 < cfg.eps := h.2.2.2.2.2.2
/-- `1 - β₁` is strictly positive. -/
theorem one_sub_beta1_pos {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 < 1 - cfg.beta1 :=
  sub_pos.mpr h.beta1_lt_one
/-- `1 - β₁` is nonzero. -/
theorem one_sub_beta1_ne_zero {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 1 - cfg.beta1 ≠ 0 :=
  h.one_sub_beta1_pos.ne'
/-- `1 - β₂` is nonnegative. -/
theorem one_sub_beta2_nonneg {cfg : AdaSAMParams} (h : cfg.IsAdmissible) : 0 ≤ 1 - cfg.beta2 :=
  sub_nonneg.mpr h.beta2_le_one

end AdaSAMParams.IsAdmissible

/-! ### AdaSAM State, Perturbation, Mini-batch Gradient, and Trajectory -/

/-- Iterate state of the AdaSAM optimizer on `EuclideanSpace ℝ (Fin d)`: at step index `t`, stores
`(x_t, m_{t-1}, v_{t-1}, v̂_{t-1}, η_{t-1})`. -/
@[ext]
structure AdaSAMState (d : ℕ) where
  /-- Current parameter vector `x_t`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- Previous first-moment vector `m_{t-1}` (`m_{-1} = 0`). -/
  firstMoment : EuclideanSpace ℝ (Fin d)
  /-- Previous second-moment vector `v_{t-1}` (`v_{-1} = 0`). -/
  secondMoment : EuclideanSpace ℝ (Fin d)
  /-- Previous running maximum second-moment vector `v̂_{t-1}` (`v̂_{-1} = ε²`). -/
  maxSecondMoment : EuclideanSpace ℝ (Fin d)
  /-- Previous adaptive inverse-square-root scaling `η_{t-1} = 1 / √v̂_{t-1}`. -/
  effStep : EuclideanSpace ℝ (Fin d)

/-- Initial AdaSAM state before iteration `0`: `x₀`, `m_{-1} = 0`, `v_{-1} = 0`,
`v̂_{-1} = ε²`, `η_{-1} = (√(ε²))⁻¹`. -/
noncomputable def AdaSAMState.init {d : ℕ} (cfg : AdaSAMParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) : AdaSAMState d where
  params := x₀
  firstMoment := 0
  secondMoment := 0
  maxSecondMoment := WithLp.toLp 2 fun _ ↦ cfg.eps ^ 2
  effStep := WithLp.toLp 2 fun _ ↦ (Real.sqrt (cfg.eps ^ 2))⁻¹

section StateInitAPI

variable {d : ℕ} (cfg : AdaSAMParams) (x₀ : EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `AdaSAMState.init`. -/
theorem AdaSAMState.init_def :
    AdaSAMState.init cfg x₀ =
      { params := x₀
        firstMoment := 0
        secondMoment := 0
        maxSecondMoment := WithLp.toLp 2 fun _ ↦ cfg.eps ^ 2
        effStep := WithLp.toLp 2 fun _ ↦ (Real.sqrt (cfg.eps ^ 2))⁻¹ } := rfl

@[simp, grind =] theorem AdaSAMState.init_params :
    (AdaSAMState.init cfg x₀).params = x₀ := rfl
@[simp, grind =] theorem AdaSAMState.init_firstMoment :
    (AdaSAMState.init cfg x₀).firstMoment = 0 := rfl
@[simp, grind =] theorem AdaSAMState.init_secondMoment :
    (AdaSAMState.init cfg x₀).secondMoment = 0 := rfl
@[simp, grind =] theorem AdaSAMState.init_maxSecondMoment (j : Fin d) :
    (AdaSAMState.init cfg x₀).maxSecondMoment j = cfg.eps ^ 2 := rfl
@[simp, grind =] theorem AdaSAMState.init_effStep (j : Fin d) :
    (AdaSAMState.init cfg x₀).effStep j = (Real.sqrt (cfg.eps ^ 2))⁻¹ := rfl

end StateInitAPI

section AlgorithmDefs

variable {d : ℕ}

/-- SAM ascent perturbation `δ(s) = ρ • (‖s‖⁻¹ • s)` (returning `0` when `s = 0`). -/
noncomputable def samPerturb (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ρ • (‖s‖⁻¹ • s)

/-- Definitional unfolding of `samPerturb`. -/
theorem samPerturb_def (ρ : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    samPerturb ρ s = ρ • (‖s‖⁻¹ • s) := rfl

/-- At `s = 0`, `samPerturb ρ 0 = 0`. -/
@[simp, grind =]
theorem samPerturb_zero (ρ : ℝ) : samPerturb ρ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [samPerturb_def]

/-- Norm bound `‖samPerturb ρ s‖ ≤ ρ` for all `0 ≤ ρ` and `s`. -/
theorem norm_samPerturb_le {ρ : ℝ} (hρ : 0 ≤ ρ) (s : EuclideanSpace ℝ (Fin d)) :
    ‖samPerturb ρ s‖ ≤ ρ := by
  rw [samPerturb_def, norm_smul, Real.norm_of_nonneg hρ]
  by_cases hs : s = 0
  · simp [hs, hρ]
  · have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hns, mul_one]

/-- Measurability of `samPerturb ρ`. -/
theorem measurable_samPerturb (ρ : ℝ) :
    Measurable (samPerturb (d := d) ρ) :=
  (continuous_norm.measurable.inv.smul measurable_id).const_smul ρ

/-- Mini-batch stochastic gradient average `b⁻¹ • ∑ ℓ : Fin b, gradF (B ℓ) x`. -/
noncomputable def batchGrad {Ξ : Type*}
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : Fin b → Ξ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (b : ℝ)⁻¹ • ∑ ℓ : Fin b, gradF (B ℓ) x

/-- Definitional unfolding of `batchGrad`. -/
theorem batchGrad_def {Ξ : Type*}
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : Fin b → Ξ) (x : EuclideanSpace ℝ (Fin d)) :
    batchGrad gradF B x = (b : ℝ)⁻¹ • ∑ ℓ : Fin b, gradF (B ℓ) x := rfl

/-- Coordinatewise evaluation of `batchGrad`. -/
theorem batchGrad_apply {Ξ : Type*}
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : Fin b → Ξ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    batchGrad gradF B x j = (b : ℝ)⁻¹ * ∑ ℓ : Fin b, gradF (B ℓ) x j := by
  rw [batchGrad_def, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]

/-- Uniform coordinate bound `|batchGrad gradF B x j| ≤ G` when `0 < b` and `|gradF ξ x j| ≤ G`. -/
theorem abs_batchGrad_le {Ξ : Type*}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : ℕ} (hb : 0 < b) {G : ℝ} (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (B : Fin b → Ξ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |batchGrad gradF B x j| ≤ G := by
  rw [batchGrad_apply, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg b)]
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  calc (b : ℝ)⁻¹ * |∑ ℓ : Fin b, gradF (B ℓ) x j|
      ≤ (b : ℝ)⁻¹ * ∑ ℓ : Fin b, |gradF (B ℓ) x j| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (b : ℝ)⁻¹ * ∑ _ℓ : Fin b, G := by
          gcongr; exact hG _ x j
    _ = G := by
          simp [Finset.sum_const, nsmul_eq_mul, hbpos.ne']

/-- Single AdaSAM state transition given hyperparameters `cfg`, component gradient `gradF`,
mini-batch `B : Fin b → Ξ`, and current state `st`. -/
noncomputable def adaSAMStep {Ξ : Type*} (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : Fin b → Ξ) (st : AdaSAMState d) : AdaSAMState d :=
  let s := batchGrad gradF B st.params
  let g := batchGrad gradF B (st.params + samPerturb cfg.rho s)
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
    cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
    cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2
  let vHat : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
    max (st.maxSecondMoment j) (v j)
  let eta : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
    (Real.sqrt (vHat j))⁻¹
  { params := st.params - cfg.lr • hadamard m eta
    firstMoment := m
    secondMoment := v
    maxSecondMoment := vHat
    effStep := eta }

/-- Definitional unfolding of `adaSAMStep`. -/
theorem adaSAMStep_def {Ξ : Type*} (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : Fin b → Ξ) (st : AdaSAMState d) :
    adaSAMStep cfg gradF B st =
      let s := batchGrad gradF B st.params
      let g := batchGrad gradF B (st.params + samPerturb cfg.rho s)
      let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
        cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
        cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2
      let vHat : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
        max (st.maxSecondMoment j) (v j)
      let eta : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
        (Real.sqrt (vHat j))⁻¹
      { params := st.params - cfg.lr • hadamard m eta
        firstMoment := m
        secondMoment := v
        maxSecondMoment := vHat
        effStep := eta } := rfl

section StepAPI

variable {Ξ : Type*} (cfg : AdaSAMParams)
  (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  {b : ℕ} (B : Fin b → Ξ) (st : AdaSAMState d)

@[simp, grind =]
theorem adaSAMStep_firstMoment (j : Fin d) :
    (adaSAMStep cfg gradF B st).firstMoment j =
      cfg.beta1 * st.firstMoment j +
        (1 - cfg.beta1) *
          batchGrad gradF B (st.params + samPerturb cfg.rho (batchGrad gradF B st.params)) j :=
  rfl

@[simp, grind =]
theorem adaSAMStep_secondMoment (j : Fin d) :
    (adaSAMStep cfg gradF B st).secondMoment j =
      cfg.beta2 * st.secondMoment j +
        (1 - cfg.beta2) *
          (batchGrad gradF B
            (st.params + samPerturb cfg.rho (batchGrad gradF B st.params)) j) ^ 2 :=
  rfl

@[simp, grind =]
theorem adaSAMStep_maxSecondMoment (j : Fin d) :
    (adaSAMStep cfg gradF B st).maxSecondMoment j =
      max (st.maxSecondMoment j) ((adaSAMStep cfg gradF B st).secondMoment j) := rfl

@[simp, grind =]
theorem adaSAMStep_effStep (j : Fin d) :
    (adaSAMStep cfg gradF B st).effStep j =
      (Real.sqrt ((adaSAMStep cfg gradF B st).maxSecondMoment j))⁻¹ := rfl

@[simp, grind =]
theorem adaSAMStep_params :
    (adaSAMStep cfg gradF B st).params =
      st.params - cfg.lr • hadamard (adaSAMStep cfg gradF B st).firstMoment
        (adaSAMStep cfg gradF B st).effStep := rfl

end StepAPI

/-- Stochastic AdaSAM trajectory `t ↦ ω ↦ AdaSAMState d` under random mini-batches
`B : ℕ → Ω → Fin b → Ξ` starting from `AdaSAMState.init cfg x₀`. -/
noncomputable def adaSAMTraj {Ξ Ω : Type*} (cfg : AdaSAMParams)
    (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {b : ℕ} (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → AdaSAMState d
  | 0, _ => AdaSAMState.init cfg x₀
  | t + 1, ω => adaSAMStep cfg gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω)

section TrajAPI

variable {Ξ Ω : Type*} (cfg : AdaSAMParams)
  (gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  {b : ℕ} (B : ℕ → Ω → Fin b → Ξ) (x₀ : EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem adaSAMTraj_zero (ω : Ω) :
    adaSAMTraj cfg gradF B x₀ 0 ω = AdaSAMState.init cfg x₀ := rfl

@[simp, grind =]
theorem adaSAMTraj_succ (t : ℕ) (ω : Ω) :
    adaSAMTraj cfg gradF B x₀ (t + 1) ω =
      adaSAMStep cfg gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω) := rfl

end TrajAPI

end AlgorithmDefs

/-! ### Moment Bounds, Lemma 3 (`lemma:boundeta`), and Lemma 4 (`ℓ₁` and `ℓ₂²` telescoping) -/

section TrajectoryBounds

variable {d : ℕ} {Ξ Ω : Type*} {cfg : AdaSAMParams}
  {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℕ} {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}

/-- Uniform bound `|m_{t-1, j}| ≤ G` on the momentum vector along the trajectory. -/
theorem abs_adaSAMTraj_firstMoment_le (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hG0 : 0 ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    |(adaSAMTraj cfg gradF B x₀ t ω).firstMoment j| ≤ G := by
  induction t with
  | zero => simpa using hG0
  | succ t ih =>
    rw [adaSAMTraj_succ, adaSAMStep_firstMoment]
    set g := batchGrad gradF (B t ω)
      ((adaSAMTraj cfg gradF B x₀ t ω).params +
        samPerturb cfg.rho (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)) j
    have hg : |g| ≤ G := abs_batchGrad_le hb hG _ _ j
    have h1 : 0 ≤ 1 - cfg.beta1 := hcfg.one_sub_beta1_pos.le
    calc |cfg.beta1 * (adaSAMTraj cfg gradF B x₀ t ω).firstMoment j + (1 - cfg.beta1) * g|
        ≤ |cfg.beta1 * (adaSAMTraj cfg gradF B x₀ t ω).firstMoment j| +
            |(1 - cfg.beta1) * g| := abs_add_le _ _
      _ = cfg.beta1 * |(adaSAMTraj cfg gradF B x₀ t ω).firstMoment j| +
            (1 - cfg.beta1) * |g| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcfg.beta1_nonneg, abs_of_nonneg h1]
      _ ≤ cfg.beta1 * G + (1 - cfg.beta1) * G :=
          add_le_add (mul_le_mul_of_nonneg_left ih hcfg.beta1_nonneg)
            (mul_le_mul_of_nonneg_left hg h1)
      _ = G := by ring

/-- Nonnegativity and upper bound `0 ≤ v_{t-1, j} ≤ G²` on the second-moment accumulator. -/
theorem adaSAMTraj_secondMoment_bounds (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    0 ≤ (adaSAMTraj cfg gradF B x₀ t ω).secondMoment j ∧
      (adaSAMTraj cfg gradF B x₀ t ω).secondMoment j ≤ G ^ 2 := by
  induction t with
  | zero =>
    simp [sq_nonneg G]
  | succ t ih =>
    rw [adaSAMTraj_succ, adaSAMStep_secondMoment]
    set g := batchGrad gradF (B t ω)
      ((adaSAMTraj cfg gradF B x₀ t ω).params +
        samPerturb cfg.rho (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)) j
    have hg : |g| ≤ G := abs_batchGrad_le hb hG _ _ j
    have hg2 : g ^ 2 ≤ G ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg 2
    have h1 : 0 ≤ 1 - cfg.beta2 := hcfg.one_sub_beta2_nonneg
    refine ⟨add_nonneg (mul_nonneg hcfg.beta2_nonneg ih.1) (mul_nonneg h1 (sq_nonneg _)), ?_⟩
    calc cfg.beta2 * (adaSAMTraj cfg gradF B x₀ t ω).secondMoment j + (1 - cfg.beta2) * g ^ 2
        ≤ cfg.beta2 * G ^ 2 + (1 - cfg.beta2) * G ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hcfg.beta2_nonneg)
            (mul_le_mul_of_nonneg_left hg2 h1)
      _ = G ^ 2 := by ring

/-- Bounds `ε² ≤ v̂_{t-1, j} ≤ G²` when `0 < ε ≤ G`. -/
theorem adaSAMTraj_maxSecondMoment_bounds (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    cfg.eps ^ 2 ≤ (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j ∧
      (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j ≤ G ^ 2 := by
  induction t with
  | zero =>
    simp only [adaSAMTraj_zero, AdaSAMState.init_maxSecondMoment]
    exact ⟨le_rfl, pow_le_pow_left₀ hcfg.eps_pos.le hεG 2⟩
  | succ t ih =>
    rw [adaSAMTraj_succ, adaSAMStep_maxSecondMoment]
    have hv := (adaSAMTraj_secondMoment_bounds (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hG (t + 1) ω j).2
    rw [adaSAMTraj_succ] at hv
    exact ⟨le_max_of_le_left ih.1, max_le ih.2 hv⟩

/-- Monotonicity of `v̂`: `v̂_{t-1, j} ≤ v̂_{t, j}`. -/
theorem adaSAMTraj_maxSecondMoment_le_succ (t : ℕ) (ω : Ω) (j : Fin d) :
    (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j ≤
      (adaSAMTraj cfg gradF B x₀ (t + 1) ω).maxSecondMoment j := by
  rw [adaSAMTraj_succ, adaSAMStep_maxSecondMoment]
  exact le_max_left _ _

/-- Coordinatewise bounds `G⁻¹ ≤ (η_{t-1})_j ≤ ε⁻¹` on the effective step size for all
`t : ℕ`, `ω : Ω`, and `j : Fin d` when `cfg.IsAdmissible`, `0 < b`, `cfg.eps ≤ G`, and
`|gradF ξ x j| ≤ G`. -/
theorem adaSAMTraj_effStep_bounds (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    G⁻¹ ≤ (adaSAMTraj cfg gradF B x₀ t ω).effStep j ∧
      (adaSAMTraj cfg gradF B x₀ t ω).effStep j ≤ cfg.eps⁻¹ := by
  have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
  have hvHat := adaSAMTraj_maxSecondMoment_bounds (gradF := gradF) (B := B) (x₀ := x₀)
    hcfg hb hεG hG t ω j
  have hrt_lo : cfg.eps ≤ Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j) := by
    simpa [Real.sqrt_sq hcfg.eps_pos.le] using Real.sqrt_le_sqrt hvHat.1
  have hrt_hi : Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j) ≤ G := by
    simpa [Real.sqrt_sq hGpos.le] using Real.sqrt_le_sqrt hvHat.2
  have heta : (adaSAMTraj cfg gradF B x₀ t ω).effStep j =
      (Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j))⁻¹ := by
    cases t with
    | zero => simp
    | succ t => simp
  rw [heta]
  exact ⟨inv_anti₀ (hcfg.eps_pos.trans_le hrt_lo) hrt_hi, inv_anti₀ hcfg.eps_pos hrt_lo⟩

/-- Coordinatewise positivity of `η_{t-1}`. -/
theorem adaSAMTraj_effStep_nonneg (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    0 ≤ (adaSAMTraj cfg gradF B x₀ t ω).effStep j := by
  have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
  exact (inv_nonneg.mpr hGpos.le).trans
    (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).1

/-- Antitonicity of `η`: `(η_t)_j ≤ (η_{t-1})_j`. -/
theorem adaSAMTraj_effStep_succ_le (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) (j : Fin d) :
    (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j ≤
      (adaSAMTraj cfg gradF B x₀ t ω).effStep j := by
  have hv_lo : 0 < (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j :=
    lt_of_lt_of_le (sq_pos_of_pos hcfg.eps_pos)
      (adaSAMTraj_maxSecondMoment_bounds hcfg hb hεG hG t ω j).1
  have hv_le := adaSAMTraj_maxSecondMoment_le_succ (cfg := cfg) (gradF := gradF) (B := B)
    (x₀ := x₀) t ω j
  have hrt_pos : 0 < Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j) :=
    Real.sqrt_pos.mpr hv_lo
  have hrt_le : Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j) ≤
      Real.sqrt ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).maxSecondMoment j) :=
    Real.sqrt_le_sqrt hv_le
  have heta0 : (adaSAMTraj cfg gradF B x₀ t ω).effStep j =
      (Real.sqrt ((adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment j))⁻¹ := by
    cases t <;> simp
  have heta1 : (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j =
      (Real.sqrt ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).maxSecondMoment j))⁻¹ := by
    simp
  rw [heta0, heta1]
  exact inv_anti₀ hrt_pos hrt_le

/-- Pointwise `ℓ₁` telescoping bound on effective step changes:
`∑ t ∈ range T, ‖η_{t-1} - η_t‖₁ ≤ d * (ε⁻¹ - G⁻¹)`. -/
theorem sum_l1Norm_effStep_sub_le (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T,
        EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ≤
      (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by
  have hrew : ∀ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) =
      ∑ j : Fin d, ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) := fun t _ ↦
    l1Norm_sub_of_le (adaSAMTraj_effStep_succ_le hcfg hb hεG hG t ω)
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  calc ∑ j : Fin d, ∑ t ∈ Finset.range T,
          ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j)
      = ∑ j : Fin d, ((adaSAMTraj cfg gradF B x₀ 0 ω).effStep j -
          (adaSAMTraj cfg gradF B x₀ T ω).effStep j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_range_sub' (fun t ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep j) T
    _ ≤ ∑ _j : Fin d, (cfg.eps⁻¹ - G⁻¹) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h0 : (adaSAMTraj cfg gradF B x₀ 0 ω).effStep j = cfg.eps⁻¹ := by
          simp [Real.sqrt_sq hcfg.eps_pos.le]
        have hT := (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
          hcfg hb hεG hG T ω j).1
        linarith
    _ = (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Pointwise squared `ℓ₂` telescoping bound:
`∑ t ∈ range T, ‖η_t - η_{t-1}‖² ≤ d * ((ε²)⁻¹ - (G²)⁻¹)`. -/
theorem sum_norm_sq_effStep_sub_le (hcfg : cfg.IsAdmissible) (hb : 0 < b)
    (hεG : cfg.eps ≤ G) (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T,
        ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
          (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ≤
      (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by
  have hrew : ∀ t ∈ Finset.range T,
      ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
        (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 =
      ∑ j : Fin d, ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) ^ 2 := fun t _ ↦ by
    rw [norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sub_sq_comm]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hsq_le : ∀ j (t : ℕ),
      ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) ^ 2 ≤
      ((adaSAMTraj cfg gradF B x₀ t ω).effStep j) ^ 2 -
        ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) ^ 2 := by
    intro j t
    have h1 := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG (t + 1) ω j
    have h2 := adaSAMTraj_effStep_succ_le (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω j
    nlinarith
  calc ∑ j : Fin d, ∑ t ∈ Finset.range T,
          ((adaSAMTraj cfg gradF B x₀ t ω).effStep j -
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) ^ 2
      ≤ ∑ j : Fin d, ∑ t ∈ Finset.range T,
          (((adaSAMTraj cfg gradF B x₀ t ω).effStep j) ^ 2 -
            ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ hsq_le j t
    _ = ∑ j : Fin d, (((adaSAMTraj cfg gradF B x₀ 0 ω).effStep j) ^ 2 -
          ((adaSAMTraj cfg gradF B x₀ T ω).effStep j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_range_sub' (fun t ↦ ((adaSAMTraj cfg gradF B x₀ t ω).effStep j) ^ 2) T
    _ ≤ ∑ _j : Fin d, ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h0 : ((adaSAMTraj cfg gradF B x₀ 0 ω).effStep j) ^ 2 = (cfg.eps ^ 2)⁻¹ := by
          simp [Real.sqrt_sq hcfg.eps_pos.le, inv_pow]
        have hTlo : G⁻¹ ≤ (adaSAMTraj cfg gradF B x₀ T ω).effStep j :=
          (adaSAMTraj_effStep_bounds hcfg hb hεG hG T ω j).1
        have hGpos : 0 < G := hcfg.eps_pos.trans_le hεG
        have hTsq : (G ^ 2)⁻¹ ≤ ((adaSAMTraj cfg gradF B x₀ T ω).effStep j) ^ 2 := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hGpos.le) hTlo 2
        linarith
    _ = (d : ℝ) * ((cfg.eps ^ 2)⁻¹ - (G ^ 2)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TrajectoryBounds

/-! ### Filtration measurability and bounded displacement of trajectories -/

section TrajectoryMeasurability

/-- Uniform `batchGrad` measurability when `Function.uncurry gradF` is strongly measurable. -/
theorem measurable_batchGrad_comp {Ξ Ω : Type*} [MeasurableSpace Ξ] {m : MeasurableSpace Ω}
    {d b : ℕ} {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    {B : Ω → Fin b → Ξ} (hB : ∀ ℓ, Measurable[m] (B · ℓ))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable[m] X) :
    Measurable[m] (fun ω ↦ batchGrad gradF (B ω) (X ω)) := by
  have hterm : ∀ ℓ : Fin b, Measurable[m] (fun ω ↦ gradF (B ω ℓ) (X ω)) := fun ℓ ↦ by
    have hcomp : (fun ω ↦ gradF (B ω ℓ) (X ω)) =
        (Function.uncurry gradF) ∘ (fun ω ↦ (B ω ℓ, X ω)) := rfl
    rw [hcomp]
    exact hgradF.measurable.comp ((hB ℓ).prodMk hX)
  simp_rw [batchGrad_def]
  exact (Finset.measurable_fun_sum Finset.univ fun ℓ _ ↦ hterm ℓ).const_smul (b : ℝ)⁻¹

/-- `AdaSAMTraj` at time `t ≤ T` has `ℱ t`-measurable `params`, `firstMoment`, `secondMoment`,
`maxSecondMoment`, and `effStep` when `B s ℓ` is `ℱ (s + 1)`-measurable for all `s < T`. -/
theorem measurable_adaSAMTraj {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {d b T : ℕ} (ℱ : Filtration ℕ mΩ) (cfg : AdaSAMParams)
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    {B : ℕ → Ω → Fin b → Ξ}
    (hB : ∀ s < T, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t ≤ T,
      Measurable[ℱ t] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params) ∧
      Measurable[ℱ t] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).firstMoment) ∧
      Measurable[ℱ t] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).secondMoment) ∧
      Measurable[ℱ t] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment) ∧
      Measurable[ℱ t] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const⟩
  | succ t ih =>
    obtain ⟨hx, hm, hv, hvH, heta⟩ := ih (Nat.le_of_succ_le ht)
    have hle : ℱ t ≤ ℱ (t + 1) := ℱ.mono (Nat.le_succ t)
    have hx' : Measurable[ℱ (t + 1)] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params) :=
      hx.mono hle le_rfl
    have hm' : Measurable[ℱ (t + 1)] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).firstMoment) :=
      hm.mono hle le_rfl
    have hv' : Measurable[ℱ (t + 1)] (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).secondMoment) :=
      hv.mono hle le_rfl
    have hvH' : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).maxSecondMoment) :=
      hvH.mono hle le_rfl
    have hBt : ∀ ℓ, Measurable[ℱ (t + 1)] (fun ω ↦ B t ω ℓ) := hB t ht
    have hs : Measurable[ℱ (t + 1)]
        (fun ω ↦ batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params) :=
      measurable_batchGrad_comp hgradF hBt hx'
    have hpert : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params +
          samPerturb cfg.rho (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)) :=
      hx'.add ((measurable_samPerturb cfg.rho).comp hs)
    have hg : Measurable[ℱ (t + 1)]
        (fun ω ↦ batchGrad gradF (B t ω)
          ((adaSAMTraj cfg gradF B x₀ t ω).params +
            samPerturb cfg.rho (batchGrad gradF (B t ω)
              (adaSAMTraj cfg gradF B x₀ t ω).params))) :=
      measurable_batchGrad_comp hgradF hBt hpert
    have h_pi : ∀ {g : Ω → Fin d → ℝ},
        (∀ j, Measurable[ℱ (t + 1)] (fun ω ↦ g ω j)) →
          Measurable[ℱ (t + 1)] (fun ω ↦ WithLp.toLp 2 (g ω)) := by
      intro g hg_coord
      let : MeasurableSpace Ω := ℱ (t + 1)
      exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hg_coord)
    have hm_next : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).firstMoment) := by
      refine h_pi fun j ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hm'
        |>.const_mul cfg.beta1).add
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hg
          |>.const_mul (1 - cfg.beta1))
    have hv_next : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).secondMoment) := by
      refine h_pi fun j ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hv'
        |>.const_mul cfg.beta2).add
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hg).pow_const 2
          |>.const_mul (1 - cfg.beta2))
    have hvH_next : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).maxSecondMoment) := by
      refine h_pi fun j ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hvH').max
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hv_next)
    have heta_next : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) := by
      refine h_pi fun j ↦ ?_
      exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hvH_next).sqrt).inv
    have hx_next : Measurable[ℱ (t + 1)]
        (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).params) :=
      hx'.sub ((continuous_hadamard.measurable.comp (hm_next.prodMk heta_next)).const_smul cfg.lr)
    exact ⟨hx_next, hm_next, hv_next, hvH_next, heta_next⟩

/-- Expectation `ℓ₁` telescoping bound on effective step changes for `0 < T` under measurable
stochastic gradients `gradF` and measurable mini-batches `B`:
`T⁻¹ * ∫ ω, ∑ t ∈ range T, ‖η_{t-1} - η_t‖₁ ∂P ≤ (d / T) * (ε⁻¹ - G⁻¹)`. -/
theorem integral_sum_l1Norm_effStep_sub_le {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d b T : ℕ} {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hT : 0 < T) (hεG : cfg.eps ≤ G)
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hB : ∀ s < T, ∀ ℓ, Measurable (fun ω ↦ B s ω ℓ)) :
    (T : ℝ)⁻¹ * ∫ ω, (∑ t ∈ Finset.range T,
        EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) ∂P ≤
      (d : ℝ) / (T : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by
  let ℱ_top : Filtration ℕ mΩ :=
    { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have htraj := measurable_adaSAMTraj ℱ_top cfg hgradF (fun s hs ℓ ↦ hB s hs ℓ) x₀
  have hterm_meas : ∀ t ∈ Finset.range T,
      Measurable (fun ω ↦ EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) := fun t ht ↦ by
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hη0 : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) :=
      (htraj t ht_lt.le).2.2.2.2
    have hη1 : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) :=
      (htraj (t + 1) ht_lt).2.2.2.2
    simp_rw [EuclideanSpace.l1Norm_def]
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp (hη0.sub hη1)).norm
  have hsum_meas : Measurable (fun ω ↦ ∑ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) :=
    Finset.measurable_fun_sum (Finset.range T) hterm_meas
  have hle : ∀ ω, ∑ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) ≤
      (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := sum_l1Norm_effStep_sub_le hcfg hb hεG hG T
  have hnn : ∀ ω, 0 ≤ ∑ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ EuclideanSpace.l1Norm_nonneg _
  have hInt : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) P :=
    Integrable.of_bound hsum_meas.aestronglyMeasurable ((d : ℝ) * (cfg.eps⁻¹ - G⁻¹))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnn ω)]
        exact hle ω)
  have hint : ∫ ω, (∑ t ∈ Finset.range T,
      EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
        (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)) ∂P ≤
      (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by
    calc ∫ ω, _ ∂P
        ≤ ∫ _ω, ((d : ℝ) * (cfg.eps⁻¹ - G⁻¹)) ∂P :=
            integral_mono hInt (integrable_const _) hle
      _ = (d : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by simp
  have hT0 : (0 : ℝ) < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT)
  calc (T : ℝ)⁻¹ * ∫ ω, _ ∂P
      ≤ (T : ℝ)⁻¹ * ((d : ℝ) * (cfg.eps⁻¹ - G⁻¹)) := mul_le_mul_of_nonneg_left hint hT0.le
    _ = (d : ℝ) / (T : ℝ) * (cfg.eps⁻¹ - G⁻¹) := by ring

/-- Uniform bound on `‖x_{t+1} - x_t‖` along the trajectory. -/
theorem norm_adaSAMTraj_params_succ_sub_le {Ξ Ω : Type*} {d b : ℕ} {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) :
    ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).params -
        (adaSAMTraj cfg gradF B x₀ t ω).params‖ ≤
      cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps := by
  rw [adaSAMTraj_succ, adaSAMStep_params, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hcfg.lr_pos.le]
  have hm := abs_adaSAMTraj_firstMoment_le (gradF := gradF) (B := B) (x₀ := x₀)
    hcfg hb (hcfg.eps_pos.le.trans hεG) hG (t + 1) ω
  have heta := adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
    hcfg hb hεG hG (t + 1) ω
  have hprod : ∀ j, |hadamard (adaSAMTraj cfg gradF B x₀ (t + 1) ω).firstMoment
      (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep j| ≤ G / cfg.eps := fun j ↦ by
    rw [hadamard_apply, abs_mul, abs_of_nonneg
      (adaSAMTraj_effStep_nonneg hcfg hb hεG hG (t + 1) ω j), div_eq_mul_inv]
    exact mul_le_mul (hm j) (heta j).2
      (adaSAMTraj_effStep_nonneg hcfg hb hεG hG (t + 1) ω j) (hcfg.eps_pos.le.trans hεG)
  have hnorm := norm_le_sqrt_card_mul_of_abs_le
    (div_nonneg (hcfg.eps_pos.le.trans hεG) hcfg.eps_pos.le) hprod
  calc cfg.lr * ‖hadamard (adaSAMTraj cfg gradF B x₀ (t + 1) ω).firstMoment
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep‖
      ≤ cfg.lr * (Real.sqrt (d : ℝ) * (G / cfg.eps)) :=
        mul_le_mul_of_nonneg_left hnorm hcfg.lr_pos.le
    _ = cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps := by ring

/-- Uniform bound on `‖x_t - x₀‖` along the trajectory. -/
theorem norm_adaSAMTraj_params_sub_init_le {Ξ Ω : Type*} {d b : ℕ} {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) :
    ‖(adaSAMTraj cfg gradF B x₀ t ω).params - x₀‖ ≤
      (t : ℝ) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htri := norm_add_le
      ((adaSAMTraj cfg gradF B x₀ (t + 1) ω).params - (adaSAMTraj cfg gradF B x₀ t ω).params)
      ((adaSAMTraj cfg gradF B x₀ t ω).params - x₀)
    have hstep := norm_adaSAMTraj_params_succ_sub_le (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω
    rw [sub_add_sub_cancel] at htri
    push_cast
    linarith

end TrajectoryMeasurability

end Papers.arxiv_2303_00565

end
