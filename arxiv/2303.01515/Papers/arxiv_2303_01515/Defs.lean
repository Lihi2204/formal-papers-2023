module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shared Definitions for `arXiv:2303.01515v1`

Shared mathematical definitions and basic APIs for Wanyu Bian's dissertation
*Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction
and Synthesis* (`arXiv:2303.01515v1`).

## Main declarations

- Chapter 3 discrete-time optimal control rollout, Lagrangian, and backward adjoint:
  `ControlSeq`, `ocRollout`, `ocRolloutFrom`, `ocLagrangian`, `ocAdjoint`.
- Smooth ReLU activation and bias-free vanilla CNNs (with Mathlib's `Real.sigmoid` weighting):
  `smoothRelu`, `smoothReluDeriv`, `smoothReluVec`, `cnnHiddenLayers`, `vanillaCnn`.
- Chapter 4 group `ℓ_{2,1}` regularizer, smoothed regularizer, and LOA objectives:
  `groupL21Reg`, `smoothedGroupL21Reg`, `smoothedUnitVec`, `smoothedRegGrad`,
  `loaObjective`, `loaSmoothedObjective`, `loaSmoothedGrad`.
- Chapter 5 multimodal reconstruction and synthesis model:
  `MultimodalState`, `FeatureTensor`, `multimodalSynthMap`, `multimodalSmoothPart`,
  `multimodalRegFamily`, `multimodalRegPart`, `multimodalSmoothedRegPart`,
  `multimodalObjective`, `multimodalSmoothedObjective`.

## Source correspondence

- `tex/chapter3.tex`: Equations `(eq:bilevelconstraint)`, `(eq:init)`, `(eq:lag)`,
  `(eq:ut0)`–`(eq:lambdat)`.
- `tex/chapter4.tex`: Equations `(eq:r_chp4)`, `(eq:l21)`, `(model)`, `(our_model_chp4)`,
  `(eq:g_chp4)`, `(eq:sigma)`, `(eq:r_)`.
- `tex/chapter5.tex`: Equations `(our_model)`, `(eq:r_chp5)`, `(eq:h)`, `(eq:g_chp5)`,
  and smoothed `ℓ_{ε_{2,1}}`-norm (lines 95–97).

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in the smoothing offsets and
step-count / global-Lipschitz bounds in Chapters 4 and 5; the exact bounds
`r_ε ≤ r ≤ r_ε + |ι| ε`, `φ_ε ≤ φ ≤ φ_ε + κ m ε`, and `Ψ_ε ≤ Ψ ≤ Ψ_ε + 3 m ε` are
established here.
-/

open scoped InnerProductSpace

public section

namespace Papers.arxiv_2303_01515

/-! ### Chapter 3: Discrete-Time Optimal Control Rollout, Lagrangian, and Adjoint -/

/-- The finite-horizon control sequence space `Θ = (θ(0), …, θ(T))` endowed with the
Euclidean product `ℓ²` Hilbert structure. -/
abbrev ControlSeq (T : ℕ) (P : Type*) := PiLp 2 (fun _ : Fin (T + 1) ↦ P)

section OptimalControl

variable {H P : Type*}

/-- Forward state rollout `u(0) = g₀(θ(0))`, `u(t + 1) = g(u(t), θ(t + 1))` for a
`T`-phase discrete-time optimal control system (`eq:init`, `eq:bilevelconstraint`). -/
def ocRollout {T : ℕ} (g₀ : P → H) (g : H → P → H) (Θ : ControlSeq T P) :
    Fin (T + 1) → H :=
  Fin.induction (g₀ (Θ 0)) (fun t uPrev ↦ g uPrev (Θ t.succ))

theorem ocRollout_def {T : ℕ} (g₀ : P → H) (g : H → P → H) (Θ : ControlSeq T P) :
    ocRollout g₀ g Θ = Fin.induction (g₀ (Θ 0)) (fun t uPrev ↦ g uPrev (Θ t.succ)) := by
  rfl

@[simp]
theorem ocRollout_zero {T : ℕ} (g₀ : P → H) (g : H → P → H) (Θ : ControlSeq T P) :
    ocRollout g₀ g Θ 0 = g₀ (Θ 0) := by
  simp [ocRollout]

@[simp]
theorem ocRollout_succ {T : ℕ} (g₀ : P → H) (g : H → P → H) (Θ : ControlSeq T P)
    (t : Fin T) :
    ocRollout g₀ g Θ t.succ = g (ocRollout g₀ g Θ t.castSucc) (Θ t.succ) := by
  simp [ocRollout]

/-- Tail rollout from phase `t` with state `v` to the terminal phase `T`, holding controls
fixed at `Θ`. Used to express `u(T)` as a function of the intermediate state `u(t)`. -/
def ocRolloutFrom {T : ℕ} (g : H → P → H) (Θ : ControlSeq T P) :
    Fin (T + 1) → H → H :=
  Fin.reverseInduction (fun v ↦ v) (fun t tail v ↦ tail (g v (Θ t.succ)))

theorem ocRolloutFrom_def {T : ℕ} (g : H → P → H) (Θ : ControlSeq T P) :
    ocRolloutFrom g Θ =
      Fin.reverseInduction (fun v ↦ v) (fun t tail v ↦ tail (g v (Θ t.succ))) := by
  rfl

@[simp]
theorem ocRolloutFrom_last {T : ℕ} (g : H → P → H) (Θ : ControlSeq T P) (v : H) :
    ocRolloutFrom g Θ (Fin.last T) v = v := by
  simp [ocRolloutFrom]

@[simp]
theorem ocRolloutFrom_castSucc {T : ℕ} (g : H → P → H) (Θ : ControlSeq T P)
    (t : Fin T) (v : H) :
    ocRolloutFrom g Θ t.castSucc v = ocRolloutFrom g Θ t.succ (g v (Θ t.succ)) := by
  simp [ocRolloutFrom]

/-- Applying `ocRolloutFrom` at the rolled-out state `u(t)` recovers the terminal state `u(T)`. -/
theorem ocRolloutFrom_ocRollout {T : ℕ} (g₀ : P → H) (g : H → P → H)
    (Θ : ControlSeq T P) (t : Fin (T + 1)) :
    ocRolloutFrom g Θ t (ocRollout g₀ g Θ t) = ocRollout g₀ g Θ (Fin.last T) := by
  induction t using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [ocRolloutFrom_castSucc, ← ocRollout_succ g₀ g Θ t, ih]

/-- Discrete-time optimal control Lagrangian `L(U, Θ; Λ)` (`eq:lag` of Chapter 3). -/
noncomputable def ocLagrangian [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H) (g : H → P → H)
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H) : ℝ :=
  ℓ (U (Fin.last T)) + ⟪Λ 0, U 0 - g₀ (Θ 0)⟫_ℝ +
    ∑ t : Fin T, ⟪Λ t.succ, U t.succ - g (U t.castSucc) (Θ t.succ)⟫_ℝ

theorem ocLagrangian_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} (ℓ : H → ℝ) (g₀ : P → H) (g : H → P → H)
    (U : Fin (T + 1) → H) (Θ : ControlSeq T P) (Λ : Fin (T + 1) → H) :
    ocLagrangian ℓ g₀ g U Θ Λ =
      ℓ (U (Fin.last T)) + ⟪Λ 0, U 0 - g₀ (Θ 0)⟫_ℝ +
        ∑ t : Fin T, ⟪Λ t.succ, U t.succ - g (U t.castSucc) (Θ t.succ)⟫_ℝ := by
  rfl

/-- Backward adjoint multiplier sequence `Λ(T) = -grad_ℓ`,
`Λ(t) = (D_u g(u(t), θ(t + 1)))^* Λ(t + 1)` (`eq:lambdaT`, `eq:lambdat` of Chapter 3). -/
noncomputable def ocAdjoint [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℕ} (gradLoss : H) (stateDeriv : Fin T → (H →L[ℝ] H)) : Fin (T + 1) → H :=
  Fin.reverseInduction (-gradLoss) (fun t lamNext ↦ (stateDeriv t).adjoint lamNext)

theorem ocAdjoint_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℕ} (gradLoss : H) (stateDeriv : Fin T → (H →L[ℝ] H)) :
    ocAdjoint gradLoss stateDeriv =
      Fin.reverseInduction (-gradLoss) (fun t lamNext ↦ (stateDeriv t).adjoint lamNext) := by
  rfl

@[simp]
theorem ocAdjoint_last [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℕ} (gradLoss : H) (stateDeriv : Fin T → (H →L[ℝ] H)) :
    ocAdjoint gradLoss stateDeriv (Fin.last T) = -gradLoss := by
  simp [ocAdjoint]

@[simp]
theorem ocAdjoint_castSucc [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℕ} (gradLoss : H) (stateDeriv : Fin T → (H →L[ℝ] H)) (t : Fin T) :
    ocAdjoint gradLoss stateDeriv t.castSucc =
      (stateDeriv t).adjoint (ocAdjoint gradLoss stateDeriv t.succ) := by
  simp [ocAdjoint]

end OptimalControl

/-! ### Smooth ReLU Activation and Vanilla CNNs -/

/-- Smoothed rectified linear unit `φ` with smoothing parameter `δ > 0`
(`eq:sigma` of Chapter 4, also used in `eq:h` and `eq:g_chp5` of Chapter 5). -/
noncomputable def smoothRelu (δ x : ℝ) : ℝ :=
  if x ≤ -δ then 0
  else if x < δ then x ^ 2 / (4 * δ) + x / 2 + δ / 4
  else x

theorem smoothRelu_def (δ x : ℝ) :
    smoothRelu δ x =
      if x ≤ -δ then 0
      else if x < δ then x ^ 2 / (4 * δ) + x / 2 + δ / 4
      else x := by
  rfl

theorem smoothRelu_of_le_neg {δ x : ℝ} (hx : x ≤ -δ) : smoothRelu δ x = 0 := by
  simp [smoothRelu, hx]

theorem smoothRelu_of_mem_Ioo {δ x : ℝ} (h1 : -δ < x) (h2 : x < δ) :
    smoothRelu δ x = x ^ 2 / (4 * δ) + x / 2 + δ / 4 := by
  simp [smoothRelu, not_le.mpr h1, h2]

theorem smoothRelu_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : smoothRelu δ x = x := by
  have h1 : ¬ x ≤ -δ := not_le.mpr (by linarith)
  have h2 : ¬ x < δ := not_lt.mpr hx
  simp [smoothRelu, h1, h2]

/-- Derivative `φ'` of the smoothed ReLU activation `smoothRelu δ`. -/
noncomputable def smoothReluDeriv (δ x : ℝ) : ℝ :=
  if x ≤ -δ then 0
  else if x < δ then x / (2 * δ) + 1 / 2
  else 1

theorem smoothReluDeriv_def (δ x : ℝ) :
    smoothReluDeriv δ x =
      if x ≤ -δ then 0
      else if x < δ then x / (2 * δ) + 1 / 2
      else 1 := by
  rfl

theorem smoothReluDeriv_of_le_neg {δ x : ℝ} (hx : x ≤ -δ) : smoothReluDeriv δ x = 0 := by
  simp [smoothReluDeriv, hx]

theorem smoothReluDeriv_of_mem_Ioo {δ x : ℝ} (h1 : -δ < x) (h2 : x < δ) :
    smoothReluDeriv δ x = x / (2 * δ) + 1 / 2 := by
  simp [smoothReluDeriv, not_le.mpr h1, h2]

theorem smoothReluDeriv_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    smoothReluDeriv δ x = 1 := by
  have h1 : ¬ x ≤ -δ := not_le.mpr (by linarith)
  have h2 : ¬ x < δ := not_lt.mpr hx
  simp [smoothReluDeriv, h1, h2]

/-- Componentwise application of `smoothRelu δ` on `EuclideanSpace ℝ ι`. -/
noncomputable def smoothReluVec {ι : Type*} (δ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ smoothRelu δ (x i))

theorem smoothReluVec_def {ι : Type*} (δ : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothReluVec δ x = WithLp.toLp 2 (fun i ↦ smoothRelu δ (x i)) := by
  rfl

@[simp]
theorem smoothReluVec_apply {ι : Type*} (δ : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    smoothReluVec δ x i = smoothRelu δ (x i) := by
  rfl

/-- Chain of bias-free linear hidden layers with arbitrary per-layer Euclidean widths
`d_in → ⋯ → d_out` (`eq:g_chp4` of Chapter 4; `eq:h`, `eq:g_chp5` of Chapter 5). -/
inductive CnnHidden : ℕ → ℕ → Type
  | nil {d : ℕ} : CnnHidden d d
  | cons {d₁ d₂ d₃ : ℕ}
      (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
      (tail : CnnHidden d₂ d₃) : CnnHidden d₁ d₃

/-- Convert a uniform-width list of hidden linear layers into a `CnnHidden d d` chain. -/
def CnnHidden.ofList {d : ℕ} :
    List (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → CnnHidden d d
  | [] => .nil
  | W :: layers => .cons W (CnnHidden.ofList layers)

/-- Definitional equation for `CnnHidden.ofList`. -/
theorem CnnHidden.ofList_def {d : ℕ}
    (layers : List (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    CnnHidden.ofList layers =
      match layers with
      | [] => .nil
      | W :: tail => .cons W (CnnHidden.ofList tail) := by
  cases layers <;> rfl

@[simp]
theorem CnnHidden.ofList_nil {d : ℕ} :
    CnnHidden.ofList (d := d) [] = .nil := by
  rfl

@[simp]
theorem CnnHidden.ofList_cons {d : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (layers : List (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    CnnHidden.ofList (W :: layers) = .cons W (CnnHidden.ofList layers) := by
  rfl

/-- Iterated hidden layers `x ↦ φ(Wₖ(⋯ φ(W₁ x) ⋯))` of a bias-free CNN with arbitrary
per-layer widths `d₁ → ⋯ → d₂`. -/
noncomputable def cnnHiddenLayers {d₁ d₂ : ℕ} (δ : ℝ) :
    CnnHidden d₁ d₂ → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)
  | .nil, x => x
  | .cons W layers, x => cnnHiddenLayers δ layers (smoothReluVec δ (W x))

/-- Definitional equation for `cnnHiddenLayers`. -/
theorem cnnHiddenLayers_def {d₁ d₂ : ℕ} (δ : ℝ)
    (layers : CnnHidden d₁ d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    cnnHiddenLayers δ layers x =
      match layers with
      | .nil => x
      | .cons W tail => cnnHiddenLayers δ tail (smoothReluVec δ (W x)) := by
  cases layers <;> rfl

@[simp]
theorem cnnHiddenLayers_nil {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cnnHiddenLayers δ .nil x = x := by
  rfl

@[simp]
theorem cnnHiddenLayers_cons {d₁ d₂ d₃ : ℕ} (δ : ℝ)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (layers : CnnHidden d₂ d₃) (x : EuclideanSpace ℝ (Fin d₁)) :
    cnnHiddenLayers δ (.cons W layers) x = cnnHiddenLayers δ layers (smoothReluVec δ (W x)) := by
  rfl

/-- Vanilla bias-free multi-layer CNN `W_out ∘ φ ∘ W_{l-1} ∘ ⋯ ∘ φ ∘ W_in` with arbitrary
per-layer hidden widths (`eq:g_chp4` in Chapter 4; `eq:h`, `eq:g_chp5` in Chapter 5). -/
noncomputable def vanillaCnn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d_in d_out : ℕ} (δ : ℝ)
    (W_in : E →L[ℝ] EuclideanSpace ℝ (Fin d_in))
    (hidden : CnnHidden d_in d_out)
    (W_out : EuclideanSpace ℝ (Fin d_out) →L[ℝ] F) (x : E) : F :=
  W_out (cnnHiddenLayers δ hidden (smoothReluVec δ (W_in x)))

theorem vanillaCnn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d_in d_out : ℕ} (δ : ℝ)
    (W_in : E →L[ℝ] EuclideanSpace ℝ (Fin d_in))
    (hidden : CnnHidden d_in d_out)
    (W_out : EuclideanSpace ℝ (Fin d_out) →L[ℝ] F) (x : E) :
    vanillaCnn δ W_in hidden W_out x =
      W_out (cnnHiddenLayers δ hidden (smoothReluVec δ (W_in x))) := by
  rfl

/-! ### Chapter 4: Group `ℓ_{2,1}` Regularizer, Smoothing, and LOA Objectives -/

section GroupL21

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup F]

/-- Group `ℓ_{2,1}` regularizer `r(x) = ∑ j, ‖g_j(x)‖` (`eq:r_chp4`, `eq:r_chp5`). -/
noncomputable def groupL21Reg (g : ι → E → F) (x : E) : ℝ :=
  ∑ j : ι, ‖g j x‖

theorem groupL21Reg_def (g : ι → E → F) (x : E) :
    groupL21Reg g x = ∑ j : ι, ‖g j x‖ := by
  rfl

/-- `groupL21Reg g x` is nonnegative. -/
theorem groupL21Reg_nonneg (g : ι → E → F) (x : E) : 0 ≤ groupL21Reg g x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Smoothed group `ℓ_{2,1}` regularizer
`r_ε(x) = ∑ j, (√(‖g_j(x)‖² + ε²) - ε)` (`eq:l21`, `eq:r_`, and `‖·‖_{ε_{2,1}}` in Chp. 5),
expressed directly on canonical `Optimization.smoothedNorm`. -/
noncomputable def smoothedGroupL21Reg (g : ι → E → F) (ε : ℝ) (x : E) : ℝ :=
  ∑ j : ι, (Optimization.smoothedNorm (ε ^ 2) (g j x) - ε)

theorem smoothedGroupL21Reg_def (g : ι → E → F) (ε : ℝ) (x : E) :
    smoothedGroupL21Reg g ε x =
      ∑ j : ι, (Optimization.smoothedNorm (ε ^ 2) (g j x) - ε) := by
  rfl

/-- Explicit square-root form of `smoothedGroupL21Reg`. -/
theorem smoothedGroupL21Reg_eq_sum_sqrt (g : ι → E → F) (ε : ℝ) (x : E) :
    smoothedGroupL21Reg g ε x = ∑ j : ι, (Real.sqrt (‖g j x‖ ^ 2 + ε ^ 2) - ε) := by
  simp only [smoothedGroupL21Reg_def, Optimization.smoothedNorm_def, add_comm]

/-- Each summand `√(‖v‖² + ε²) - ε` is nonnegative for `ε ≥ 0`. -/
theorem smoothedNorm_sub_nonneg {ε : ℝ} (hε : 0 ≤ ε) (v : F) :
    0 ≤ Optimization.smoothedNorm (ε ^ 2) v - ε := by
  rw [Optimization.smoothedNorm_def, sub_nonneg]
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
    _ ≤ Real.sqrt (ε ^ 2 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- `smoothedGroupL21Reg g ε x ≥ 0` for `ε ≥ 0`. -/
theorem smoothedGroupL21Reg_nonneg (g : ι → E → F) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    0 ≤ smoothedGroupL21Reg g ε x :=
  Finset.sum_nonneg fun _ _ ↦ smoothedNorm_sub_nonneg hε _

/-- Single-term lower bound: `√(‖v‖² + ε²) - ε ≤ ‖v‖` for `ε ≥ 0`. -/
theorem smoothedNorm_sub_le_norm {ε : ℝ} (hε : 0 ≤ ε) (v : F) :
    Optimization.smoothedNorm (ε ^ 2) v - ε ≤ ‖v‖ := by
  rw [Optimization.smoothedNorm_def, sub_le_iff_le_add]
  have hsq : ε ^ 2 + ‖v‖ ^ 2 ≤ (‖v‖ + ε) ^ 2 := by
    have : 0 ≤ 2 * ‖v‖ * ε := by positivity
    nlinarith
  calc Real.sqrt (ε ^ 2 + ‖v‖ ^ 2) ≤ Real.sqrt ((‖v‖ + ε) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖v‖ + ε := Real.sqrt_sq (by positivity)

/-- Single-term upper bound: `‖v‖ ≤ √(‖v‖² + ε²)`. -/
theorem norm_le_smoothedNorm (ε : ℝ) (v : F) :
    ‖v‖ ≤ Optimization.smoothedNorm (ε ^ 2) v := by
  rw [Optimization.smoothedNorm_def]
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (ε ^ 2 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Lower smoothing envelope: `r_ε(x) ≤ r(x)` for `ε ≥ 0`. -/
theorem smoothedGroupL21Reg_le_groupL21Reg (g : ι → E → F) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    smoothedGroupL21Reg g ε x ≤ groupL21Reg g x :=
  Finset.sum_le_sum fun _ _ ↦ smoothedNorm_sub_le_norm hε _

/-- Upper smoothing envelope: `r(x) ≤ r_ε(x) + |ι| ε` for every `ε : ℝ`. -/
theorem groupL21Reg_le_smoothedGroupL21Reg_add (g : ι → E → F) (ε : ℝ) (x : E) :
    groupL21Reg g x ≤ smoothedGroupL21Reg g ε x + (Fintype.card ι : ℝ) * ε := by
  have hsum : smoothedGroupL21Reg g ε x + (Fintype.card ι : ℝ) * ε =
      ∑ j : ι, Optimization.smoothedNorm (ε ^ 2) (g j x) := by
    rw [smoothedGroupL21Reg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_add_cancel]
  rw [hsum, groupL21Reg_def]
  exact Finset.sum_le_sum fun _ _ ↦ norm_le_smoothedNorm ε _

/-- Monotonicity of `r_ε(x) + |ι| ε` in `ε ≥ 0`: if `0 ≤ ε₁ ≤ ε₂`, then
`r_{ε₁}(x) + |ι| ε₁ ≤ r_{ε₂}(x) + |ι| ε₂`. -/
theorem smoothedGroupL21Reg_add_mono (g : ι → E → F) {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (x : E) :
    smoothedGroupL21Reg g ε₁ x + (Fintype.card ι : ℝ) * ε₁ ≤
      smoothedGroupL21Reg g ε₂ x + (Fintype.card ι : ℝ) * ε₂ := by
  have hrewrite (ε : ℝ) :
      smoothedGroupL21Reg g ε x + (Fintype.card ι : ℝ) * ε =
        ∑ j : ι, Real.sqrt (ε ^ 2 + ‖g j x‖ ^ 2) := by
    rw [smoothedGroupL21Reg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_add_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Optimization.smoothedNorm_def (ε ^ 2) (g j x)
  rw [hrewrite ε₁, hrewrite ε₂]
  refine Finset.sum_le_sum fun j _ ↦ Real.sqrt_le_sqrt ?_
  have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := by nlinarith
  linarith

/-- Normalized smoothed vector `h_ε(v) = (√(ε² + ‖v‖²))⁻¹ • v` appearing in `∇ r_ε`
(`eq:h1-h2` of Chapter 4). -/
noncomputable def smoothedUnitVec [NormedSpace ℝ F] (ε : ℝ) (v : F) : F :=
  (Optimization.smoothedNorm (ε ^ 2) v)⁻¹ • v

theorem smoothedUnitVec_def [NormedSpace ℝ F] (ε : ℝ) (v : F) :
    smoothedUnitVec ε v = (Optimization.smoothedNorm (ε ^ 2) v)⁻¹ • v := by
  rfl

/-- `‖smoothedUnitVec ε v‖ < 1` for every `ε > 0` and `v : F`. -/
theorem norm_smoothedUnitVec_lt_one [NormedSpace ℝ F] {ε : ℝ} (hε : 0 < ε) (v : F) :
    ‖smoothedUnitVec ε v‖ < 1 := by
  rw [smoothedUnitVec_def, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (Optimization.smoothedNorm_nonneg _ _))]
  have hpos : 0 < Optimization.smoothedNorm (ε ^ 2) v :=
    Optimization.smoothedNorm_pos (sq_pos_of_pos hε) v
  rw [inv_mul_lt_iff₀ hpos, mul_one, Optimization.smoothedNorm_def]
  have hlt : ‖v‖ ^ 2 < ε ^ 2 + ‖v‖ ^ 2 := by linarith [sq_pos_of_pos hε]
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ < Real.sqrt (ε ^ 2 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- `‖smoothedUnitVec ε v‖ ≤ 1` for every `ε > 0` and `v : F`. -/
theorem norm_smoothedUnitVec_le_one [NormedSpace ℝ F] {ε : ℝ} (hε : 0 < ε) (v : F) :
    ‖smoothedUnitVec ε v‖ ≤ 1 :=
  (norm_smoothedUnitVec_lt_one hε v).le

/-- Explicit gradient of `smoothedGroupL21Reg g ε`:
`∇ r_ε(x) = ∑ j, (D g_j(x))^* (h_ε(g_j(x)))` (Chapter 4, Lemma 2 proof, line 1156). -/
noncomputable def smoothedRegGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [InnerProductSpace ℝ F] [CompleteSpace F] (g : ι → E → F) (ε : ℝ) (x : E) : E :=
  ∑ j : ι, (fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x))

theorem smoothedRegGrad_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [InnerProductSpace ℝ F] [CompleteSpace F] (g : ι → E → F) (ε : ℝ) (x : E) :
    smoothedRegGrad g ε x =
      ∑ j : ι, (fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x)) := by
  rfl

/-- Chapter 4 variational objective `φ(x) = f(x) + κ * r(x)` (`model`, `our_model_chp4`). -/
noncomputable def loaObjective (f : E → ℝ) (g : ι → E → F) (κ : ℝ) (x : E) : ℝ :=
  f x + κ * groupL21Reg g x

theorem loaObjective_def (f : E → ℝ) (g : ι → E → F) (κ : ℝ) (x : E) :
    loaObjective f g κ x = f x + κ * groupL21Reg g x := by
  rfl

/-- Chapter 4 smoothed variational objective `φ_ε(x) = f(x) + κ * r_ε(x)`. -/
noncomputable def loaSmoothedObjective (f : E → ℝ) (g : ι → E → F) (κ ε : ℝ) (x : E) : ℝ :=
  f x + κ * smoothedGroupL21Reg g ε x

theorem loaSmoothedObjective_def (f : E → ℝ) (g : ι → E → F) (κ ε : ℝ) (x : E) :
    loaSmoothedObjective f g κ ε x = f x + κ * smoothedGroupL21Reg g ε x := by
  rfl

/-- Explicit gradient `∇ φ_ε(x) = ∇ f(x) + κ • ∇ r_ε(x)`. -/
noncomputable def loaSmoothedGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (gradf : E → E) (g : ι → E → F) (κ ε : ℝ) (x : E) : E :=
  gradf x + κ • smoothedRegGrad g ε x

theorem loaSmoothedGrad_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (gradf : E → E) (g : ι → E → F) (κ ε : ℝ) (x : E) :
    loaSmoothedGrad gradf g κ ε x = gradf x + κ • smoothedRegGrad g ε x := by
  rfl

/-- Lower smoothing envelope for `φ_ε`: `φ_ε(x) ≤ φ(x)` for `κ ≥ 0, ε ≥ 0`. -/
theorem loaSmoothedObjective_le_loaObjective (f : E → ℝ) (g : ι → E → F)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (x : E) :
    loaSmoothedObjective f g κ ε x ≤ loaObjective f g κ x := by
  rw [loaSmoothedObjective_def, loaObjective_def]
  linarith [mul_le_mul_of_nonneg_left (smoothedGroupL21Reg_le_groupL21Reg g hε x) hκ]

/-- Upper smoothing envelope for `φ`: `φ(x) ≤ φ_ε(x) + κ |ι| ε` for `κ ≥ 0`. -/
theorem loaObjective_le_loaSmoothedObjective_add (f : E → ℝ) (g : ι → E → F)
    {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) (x : E) :
    loaObjective f g κ x ≤
      loaSmoothedObjective f g κ ε x + κ * (Fintype.card ι : ℝ) * ε := by
  rw [loaObjective_def, loaSmoothedObjective_def]
  have h := mul_le_mul_of_nonneg_left (groupL21Reg_le_smoothedGroupL21Reg_add g ε x) hκ
  linarith

/-- Monotonicity of `φ_ε(x) + κ |ι| ε` in `ε ≥ 0` for `κ ≥ 0`. -/
theorem loaSmoothedObjective_add_mono (f : E → ℝ) (g : ι → E → F)
    {κ ε₁ ε₂ : ℝ} (hκ : 0 ≤ κ) (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (x : E) :
    loaSmoothedObjective f g κ ε₁ x + κ * (Fintype.card ι : ℝ) * ε₁ ≤
      loaSmoothedObjective f g κ ε₂ x + κ * (Fintype.card ι : ℝ) * ε₂ := by
  rw [loaSmoothedObjective_def, loaSmoothedObjective_def]
  have h := mul_le_mul_of_nonneg_left (smoothedGroupL21Reg_add_mono g h1 h12 x) hκ
  linarith

end GroupL21

/-! ### Chapter 5: Joint Multimodal MRI Reconstruction and Synthesis Model -/

/-- Joint three-modality image state `X = (x₁, x₂, x₃)` endowed with the `ℓ²` product
Hilbert space structure (`our_model` of Chapter 5). -/
abbrev MultimodalState (E : Type*) := PiLp 2 (fun _ : Fin 3 ↦ E)

/-- Feature tensor space `FeatureTensor m F = (Fin m → F)` with `ℓ²` Hilbert norm. -/
abbrev FeatureTensor (m : ℕ) (F : Type*) := PiLp 2 (fun _ : Fin m ↦ F)

section MultimodalBasic

variable {E F : Type*} {m : ℕ}

/-- Concatenated feature-to-target synthesis map `X ↦ g_θ([h_{w₁}(x₁), h_{w₂}(x₂)])`
(`our_model` of Chapter 5). -/
def multimodalSynthMap (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (X : MultimodalState E) : E :=
  gSyn (WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ h 0 j (X 0)),
    WithLp.toLp 2 (fun j ↦ h 1 j (X 1))))

theorem multimodalSynthMap_def (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (X : MultimodalState E) :
    multimodalSynthMap h gSyn X =
      gSyn (WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ h 0 j (X 0)),
        WithLp.toLp 2 (fun j ↦ h 1 j (X 1)))) := by
  rfl

/-- Flattened family `(i, j) ↦ h_{w_i, j}(x_i)` indexing all `3 * m` feature vectors
of the three modalities. -/
def multimodalRegFamily (h : Fin 3 → Fin m → E → F) (k : Fin 3 × Fin m)
    (X : MultimodalState E) : F :=
  h k.1 k.2 (X k.1)

theorem multimodalRegFamily_def (h : Fin 3 → Fin m → E → F) (k : Fin 3 × Fin m)
    (X : MultimodalState E) :
    multimodalRegFamily h k X = h k.1 k.2 (X k.1) := by
  rfl

end MultimodalBasic

section MultimodalReg

variable {E F : Type*} {m : ℕ} [NormedAddCommGroup F]

/-- Total multimodal `ℓ_{2,1}` regularization `∑_{i=1}^3 ‖h_{w_i}(x_i)‖_{2,1}`. -/
noncomputable def multimodalRegPart (h : Fin 3 → Fin m → E → F)
    (X : MultimodalState E) : ℝ :=
  ∑ i : Fin 3, groupL21Reg (h i) (X i)

theorem multimodalRegPart_def (h : Fin 3 → Fin m → E → F) (X : MultimodalState E) :
    multimodalRegPart h X = ∑ i : Fin 3, groupL21Reg (h i) (X i) := by
  rfl

/-- `multimodalRegPart` coincides with `groupL21Reg` on the flattened family `Fin 3 × Fin m`. -/
theorem multimodalRegPart_eq_groupL21Reg (h : Fin 3 → Fin m → E → F)
    (X : MultimodalState E) :
    multimodalRegPart h X = groupL21Reg (multimodalRegFamily h) X := by
  rw [multimodalRegPart_def, groupL21Reg_def]
  simp only [groupL21Reg_def, multimodalRegFamily_def]
  exact (Fintype.sum_prod_type (fun k : Fin 3 × Fin m ↦ ‖h k.1 k.2 (X k.1)‖)).symm

/-- Total multimodal smoothed `ℓ_{ε_{2,1}}` regularization `∑_{i=1}^3 ‖h_{w_i}(x_i)‖_{ε_{2,1}}`. -/
noncomputable def multimodalSmoothedRegPart (h : Fin 3 → Fin m → E → F) (ε : ℝ)
    (X : MultimodalState E) : ℝ :=
  ∑ i : Fin 3, smoothedGroupL21Reg (h i) ε (X i)

theorem multimodalSmoothedRegPart_def (h : Fin 3 → Fin m → E → F) (ε : ℝ)
    (X : MultimodalState E) :
    multimodalSmoothedRegPart h ε X = ∑ i : Fin 3, smoothedGroupL21Reg (h i) ε (X i) := by
  rfl

/-- `multimodalSmoothedRegPart` coincides with `smoothedGroupL21Reg` on `Fin 3 × Fin m`. -/
theorem multimodalSmoothedRegPart_eq_smoothedGroupL21Reg (h : Fin 3 → Fin m → E → F) (ε : ℝ)
    (X : MultimodalState E) :
    multimodalSmoothedRegPart h ε X = smoothedGroupL21Reg (multimodalRegFamily h) ε X := by
  rw [multimodalSmoothedRegPart_def, smoothedGroupL21Reg_def]
  simp only [smoothedGroupL21Reg_def, multimodalRegFamily_def]
  exact (Fintype.sum_prod_type
    (fun k : Fin 3 × Fin m ↦ Optimization.smoothedNorm (ε ^ 2) (h k.1 k.2 (X k.1)) - ε)).symm

end MultimodalReg

section MultimodalObj

variable {E Y₁ Y₂ F : Type*} {m : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- Smooth part of the Chapter 5 multimodal objective: data fidelity of the two source
modalities plus the synthesis coupling term (`our_model` of Chapter 5). -/
noncomputable def multimodalSmoothPart
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X : MultimodalState E) : ℝ :=
  (1 / 2 : ℝ) * ‖A₁ (X 0) - f₁‖ ^ 2 + (1 / 2 : ℝ) * ‖A₂ (X 1) - f₂‖ ^ 2 +
    (γ / 2) * ‖multimodalSynthMap h gSyn X - X 2‖ ^ 2

theorem multimodalSmoothPart_def
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X : MultimodalState E) :
    multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X =
      (1 / 2 : ℝ) * ‖A₁ (X 0) - f₁‖ ^ 2 + (1 / 2 : ℝ) * ‖A₂ (X 1) - f₂‖ ^ 2 +
        (γ / 2) * ‖multimodalSynthMap h gSyn X - X 2‖ ^ 2 := by
  rfl

variable [NormedAddCommGroup F]

/-- Full Chapter 5 multimodal objective `Ψ_{Θ, γ}(X)` (`our_model`, lines 30–31). -/
noncomputable def multimodalObjective
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X : MultimodalState E) : ℝ :=
  multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X + multimodalRegPart h X

theorem multimodalObjective_def
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X : MultimodalState E) :
    multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X =
      multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X + multimodalRegPart h X := by
  rfl

/-- `multimodalObjective` is an instance of `loaObjective` with `κ = 1` on `Fin 3 × Fin m`. -/
theorem multimodalObjective_eq_loaObjective
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X : MultimodalState E) :
    multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X =
      loaObjective (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ)
        (multimodalRegFamily h) 1 X := by
  rw [multimodalObjective_def, loaObjective_def, one_mul, multimodalRegPart_eq_groupL21Reg]

/-- Smoothed Chapter 5 multimodal objective `Ψ^ε_{Θ, γ}(X)`. -/
noncomputable def multimodalSmoothedObjective
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ ε : ℝ) (X : MultimodalState E) : ℝ :=
  multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X + multimodalSmoothedRegPart h ε X

theorem multimodalSmoothedObjective_def
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ ε : ℝ) (X : MultimodalState E) :
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X =
      multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ X + multimodalSmoothedRegPart h ε X := by
  rfl

/-- `multimodalSmoothedObjective` is an instance of `loaSmoothedObjective` with `κ = 1`. -/
theorem multimodalSmoothedObjective_eq_loaSmoothedObjective
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ ε : ℝ) (X : MultimodalState E) :
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X =
      loaSmoothedObjective (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ)
        (multimodalRegFamily h) 1 ε X := by
  rw [multimodalSmoothedObjective_def, loaSmoothedObjective_def, one_mul,
    multimodalSmoothedRegPart_eq_smoothedGroupL21Reg]

/-- Lower smoothing envelope for Chapter 5: `Ψ^ε_{Θ, γ}(X) ≤ Ψ_{Θ, γ}(X)` for `ε ≥ 0`. -/
theorem multimodalSmoothedObjective_le_multimodalObjective
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (X : MultimodalState E) :
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X ≤
      multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X := by
  rw [multimodalSmoothedObjective_eq_loaSmoothedObjective, multimodalObjective_eq_loaObjective]
  exact loaSmoothedObjective_le_loaObjective _ _ zero_le_one hε X

/-- Sharp upper smoothing envelope for Chapter 5: `Ψ_{Θ, γ}(X) ≤ Ψ^ε_{Θ, γ}(X) + 3 m ε`. -/
theorem multimodalObjective_le_multimodalSmoothedObjective_add
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ ε : ℝ) (X : MultimodalState E) :
    multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X ≤
      multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X + 3 * (m : ℝ) * ε := by
  rw [multimodalObjective_eq_loaObjective, multimodalSmoothedObjective_eq_loaSmoothedObjective]
  have hle := loaObjective_le_loaSmoothedObjective_add
    (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ) (multimodalRegFamily h) zero_le_one ε X
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc] using hle

/-- Monotonicity of `Ψ^ε_{Θ, γ}(X) + 3 m ε` in `ε ≥ 0` (repaired Chapter 5 offset). -/
theorem multimodalSmoothedObjective_add_mono
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F)
    (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (X : MultimodalState E) :
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε₁ X + 3 * (m : ℝ) * ε₁ ≤
      multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε₂ X + 3 * (m : ℝ) * ε₂ := by
  rw [multimodalSmoothedObjective_eq_loaSmoothedObjective,
    multimodalSmoothedObjective_eq_loaSmoothedObjective]
  have hle := loaSmoothedObjective_add_mono
    (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ) (multimodalRegFamily h) zero_le_one h1 h12 X
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc] using hle

end MultimodalObj

end Papers.arxiv_2303_01515
