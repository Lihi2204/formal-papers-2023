module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2307_12044.Defs
public import Papers.arxiv_2307_12044.LeaderTransition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Asymptotic Nanbu-Type Algorithm (`arXiv:2307.12044`)

Formalization of the operator-splitting asymptotic Nanbu-type Monte Carlo algorithm from
Section 4.1 of Giacomo Albi and Federica Ferrarese, *Kinetic description of swarming dynamics with
topological interaction and transient leaders* (`AF_arxiv.tex`,
`arXiv:2307.12044`, 2023).

## Main declarations

- **Transport**: `transportStep`, `transportStepIter`,
  `transportStep_iterate_eq_transportStepIter`, `freeTransportSol`, `freeTransportSol_zero`,
  `hasDerivAt_freeTransportSol`, `freeTransportSol_pde`.
- **Labels switching**: `labelTransitionOp`, `labelTransitionOp_fst_eq_transitionOp_zero`,
  `labelTransitionOp_snd_eq_transitionOp_one`, `discreteLabelStep`,
  `discreteLabelStep_eq_add_transitionOp`, `discreteLabelStep_mass`,
  `iterate_discreteLabelStep_mass`, `discreteLabelStep_nonneg`,
  `iterate_discreteLabelStep_nonneg`, `labelTransitionMatrix`, `labelTransitionMatrix_nonneg`,
  `labelTransitionMatrix_le_one`, `labelTransitionMatrix_rowSum`,
  `vecMul_labelTransitionMatrix_eq`, `vecMul_labelTransitionMatrix_pow_eq`,
  `stationaryLabelState`, `discreteLabelStep_stationary`,
  `iterate_discreteLabelStep_sub_stationary`, `abs_sub_iterate_discreteLabelStep_eq`,
  `tendsto_iterate_discreteLabelStep`, `tendsto_iterate_discreteLabelStep_of_sum_eq_one`,
  `discreteLabelStep_sub_self`, `discreteLabelStep_div_dt`, `discreteLabelStep_consistent`.
- **Nanbu collision**: `nanbuCollisionStep`, `nanbuCollisionStep_nonneg`,
  `nanbuCollisionStep_integral_eq`, `nanbuCollisionStep_integral_volume`,
  `nanbuCollisionStep_eq_forwardEuler`, `nanbuCollisionStep_div_dt`,
  `nanbuCollisionStep_consistent`, `nanbuCollisionStep_eq_of_mul_eq`, `nanbuBinaryInteraction`,
  `nanbuBinaryInteraction_eq_binaryPostVel`, `binaryPostVel_inv_smul_sub`,
  `norm_binaryPostVel_sub`, `tendsto_binaryPostVel_inv_smul_sub`, `binaryPostVel_consistent`,
  `nanbuBinaryInteraction_sub_of_mul_eq`.

## Source correspondence (`AF_arxiv.tex`, `arXiv:2307.12044`)

- `\label{eq:boltz_transport}` (line 781) & `\label{eq:transport}` (line 802): free transport.
- `\label{eq:boltz_label}` (line 782), `\label{eq:lambda_evolution}` (lines 806–811), &
  `\label{alg_lambda}` (lines 815–831): labels switching, `transitionOp` bridge, and geometric
  convergence.
- `\label{eq:boltz_collision}` (line 783), `\label{eq:collision}` (lines 834–844),
  `\label{eq:binary_interaction}` (line 842), & `\label{alg_binary}` (lines 868–884): Nanbu
  collision step, `binaryPostVel` bridge, and grazing-scaling consistency (`\label{eq:scaling}`,
  lines 621–648).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12044

open Asymptotics Filter MeasureTheory
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. Explicit Euler Transport Step and Free-Transport Consistency -/

section Transport

variable {d : ℕ}

/-- Explicit Euler position update $x + \Delta t \, v$ for the free-transport step. -/
def transportStep (dt : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + dt • v
lemma transportStep_def (dt : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    transportStep dt x v = x + dt • v := by rfl
@[simp, grind =]
lemma transportStep_apply (dt : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    transportStep dt x v = x + dt • v := by rfl

/-- Closed-form $n$-step explicit Euler transport map $x + (n \Delta t) v$. -/
def transportStepIter (dt : ℝ) (n : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x + ((n : ℝ) * dt) • v
lemma transportStepIter_def (dt : ℝ) (n : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    transportStepIter dt n x v = x + ((n : ℝ) * dt) • v := by rfl
@[simp, grind =]
lemma transportStepIter_apply (dt : ℝ) (n : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    transportStepIter dt n x v = x + ((n : ℝ) * dt) • v := by rfl

/-- Iterating the explicit Euler transport step $n$ times with fixed velocity $v$ equals
`transportStepIter dt n x v`. -/
theorem transportStep_iterate_eq_transportStepIter (dt : ℝ) (n : ℕ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    Nat.iterate (fun y ↦ transportStep dt y v) n x = transportStepIter dt n x v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, transportStep_apply, transportStepIter_apply,
      transportStepIter_apply, add_assoc, ← add_smul]
    congr 2; push_cast; ring

/-- Characteristic solution $u(t, x, v) = f(x - t v, v)$ of the free-transport equation. -/
def freeTransportSol (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x - t • v, v)
lemma freeTransportSol_def (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    freeTransportSol f t x v = f (x - t • v, v) := by rfl
@[simp, grind =]
lemma freeTransportSol_apply (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    freeTransportSol f t x v = f (x - t • v, v) := by rfl

/-- At $t = 0$, the characteristic solution recovers the initial profile $f(x, v)$. -/
theorem freeTransportSol_zero (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    freeTransportSol f 0 x v = f (x, v) := by
  simp

private lemma hasDerivAt_freeTransportChar
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ f (x - s • v, v)) (fderiv ℝ f (x - t • v, v) (-v, 0)) t := by
  have hdiff : DifferentiableAt ℝ f (x - t • v, v) :=
    (hf.differentiable one_ne_zero) (x - t • v, v)
  have hpos : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_sub x
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (hpos.prodMk (hasDerivAt_const t v))

private lemma inner_v_gradient_freeTransportSol
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, gradient (fun y ↦ freeTransportSol f t y v) x⟫ = fderiv ℝ f (x - t • v, v) (v, 0) := by
  have hdiff : DifferentiableAt ℝ f (x - t • v, v) :=
    (hf.differentiable one_ne_zero) (x - t • v, v)
  have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - t • v, v))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (t • v)).prodMk (hasFDerivAt_const v x)
  have hcomp : HasFDerivAt (fun y ↦ freeTransportSol f t y v)
      ((fderiv ℝ f (x - t • v, v)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) x :=
    hdiff.hasFDerivAt.comp x hshift
  rw [inner_gradient_right, conj_trivial, hcomp.fderiv]
  rfl

/-- For any $C^1$ phase-space function $f$, the characteristic solution
$u(t, x, v) = f(x - t v, v)$ has time derivative $-\langle v, \nabla_x u(t, x, v) \rangle$. -/
theorem hasDerivAt_freeTransportSol {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ freeTransportSol f s x v)
      (-⟪v, gradient (fun y ↦ freeTransportSol f t y v) x⟫) t := by
  have hdt := hasDerivAt_freeTransportChar f hf t x v
  have hgrad := inner_v_gradient_freeTransportSol f hf t x v
  have hneg : fderiv ℝ f (x - t • v, v) (-v, 0) = -(fderiv ℝ f (x - t • v, v) (v, 0)) := by
    have heq : (-v, (0 : EuclideanSpace ℝ (Fin d))) = -(v, (0 : EuclideanSpace ℝ (Fin d))) := by
      ext <;> simp
    rw [heq, map_neg]
  rw [hgrad, ← hneg]
  exact hdt

/-- For any $C^1$ phase-space function $f$, the characteristic solution
$u(t, x, v) = f(x - t v, v)$ solves $\partial_t u + \langle v, \nabla_x u \rangle = 0$. -/
theorem freeTransportSol_pde {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ freeTransportSol f s x v) t +
      ⟪v, gradient (fun y ↦ freeTransportSol f t y v) x⟫ = 0 := by
  rw [(hasDerivAt_freeTransportSol hf t x v).deriv, neg_add_cancel]

end Transport

/-! ### 2. Discrete Labels-Switching Scheme and Geometric Convergence -/

section LabelSwitching

/-- Binary label transition operator $(\mathcal{T}_0[f], \mathcal{T}_1[f]) =
(\pi_{LF} f_1 - \pi_{FL} f_0, \pi_{FL} f_0 - \pi_{LF} f_1)$. -/
def labelTransitionOp (πFL πLF f₀ f₁ : ℝ) : ℝ × ℝ :=
  (πLF * f₁ - πFL * f₀, πFL * f₀ - πLF * f₁)
lemma labelTransitionOp_def (πFL πLF f₀ f₁ : ℝ) :
    labelTransitionOp πFL πLF f₀ f₁ = (πLF * f₁ - πFL * f₀, πFL * f₀ - πLF * f₁) := by rfl
@[simp, grind =]
lemma labelTransitionOp_fst (πFL πLF f₀ f₁ : ℝ) :
    (labelTransitionOp πFL πLF f₀ f₁).1 = πLF * f₁ - πFL * f₀ := by rfl
@[simp, grind =]
lemma labelTransitionOp_snd (πFL πLF f₀ f₁ : ℝ) :
    (labelTransitionOp πFL πLF f₀ f₁).2 = πFL * f₀ - πLF * f₁ := by rfl

/-- The follower component of `labelTransitionOp` agrees pointwise with `transitionOp` at
label `0`. -/
theorem labelTransitionOp_fst_eq_transitionOp_zero {d : ℕ}
    (πFL πLF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (labelTransitionOp (πFL p) (πLF p) (f 0 p) (f 1 p)).1 = transitionOp πFL πLF f 0 p := by
  rw [labelTransitionOp_fst, transitionOp_zero]

/-- The leader component of `labelTransitionOp` agrees pointwise with `transitionOp` at
label `1`. -/
theorem labelTransitionOp_snd_eq_transitionOp_one {d : ℕ}
    (πFL πLF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (labelTransitionOp (πFL p) (πLF p) (f 0 p) (f 1 p)).2 = transitionOp πFL πLF f 1 p := by
  rw [labelTransitionOp_snd, transitionOp_one]

/-- Discrete explicit Euler step for follower/leader label densities $(f_0, f_1)$ with step
$\Delta t$ and switching rates $\pi_{FL}, \pi_{LF}$. -/
def discreteLabelStep (dt πFL πLF f₀ f₁ : ℝ) : ℝ × ℝ :=
  ((1 - dt * πFL) * f₀ + dt * πLF * f₁, (1 - dt * πLF) * f₁ + dt * πFL * f₀)
lemma discreteLabelStep_def (dt πFL πLF f₀ f₁ : ℝ) :
    discreteLabelStep dt πFL πLF f₀ f₁ =
      ((1 - dt * πFL) * f₀ + dt * πLF * f₁, (1 - dt * πLF) * f₁ + dt * πFL * f₀) := by rfl
@[simp, grind =]
lemma discreteLabelStep_fst (dt πFL πLF f₀ f₁ : ℝ) :
    (discreteLabelStep dt πFL πLF f₀ f₁).1 = (1 - dt * πFL) * f₀ + dt * πLF * f₁ := by rfl
@[simp, grind =]
lemma discreteLabelStep_snd (dt πFL πLF f₀ f₁ : ℝ) :
    (discreteLabelStep dt πFL πLF f₀ f₁).2 = (1 - dt * πLF) * f₁ + dt * πFL * f₀ := by rfl

/-- Explicit Euler label step expressed pointwise in terms of `transitionOp`. -/
theorem discreteLabelStep_eq_add_transitionOp {d : ℕ} (dt : ℝ)
    (πFL πLF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    discreteLabelStep dt (πFL p) (πLF p) (f 0 p) (f 1 p) =
      (f 0 p + dt * transitionOp πFL πLF f 0 p,
        f 1 p + dt * transitionOp πFL πLF f 1 p) := by
  ext <;> simp only [discreteLabelStep_fst, discreteLabelStep_snd, transitionOp_zero,
    transitionOp_one] <;> ring

/-- Single-step exact mass conservation for `discreteLabelStep`. -/
theorem discreteLabelStep_mass (dt πFL πLF f₀ f₁ : ℝ) :
    (discreteLabelStep dt πFL πLF f₀ f₁).1 + (discreteLabelStep dt πFL πLF f₀ f₁).2 =
      f₀ + f₁ := by
  simp only [discreteLabelStep_fst, discreteLabelStep_snd]
  ring

/-- Multi-step exact mass conservation for iterated `discreteLabelStep`. -/
theorem iterate_discreteLabelStep_mass (dt πFL πLF : ℝ) (n : ℕ) (f₀ f₁ : ℝ) :
    let p := Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)
    p.1 + p.2 = f₀ + f₁ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [discreteLabelStep_mass]
    exact ih

/-- Single-step nonnegativity preservation for `discreteLabelStep` under the CFL conditions
$0 \le \Delta t \pi_{FL} \le 1$ and $0 \le \Delta t \pi_{LF} \le 1$. -/
theorem discreteLabelStep_nonneg {dt πFL πLF f₀ f₁ : ℝ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (hdt : 0 ≤ dt) (hFL : 0 ≤ πFL) (hLF : 0 ≤ πLF)
    (hcflFL : dt * πFL ≤ 1) (hcflLF : dt * πLF ≤ 1) :
    0 ≤ (discreteLabelStep dt πFL πLF f₀ f₁).1 ∧
      0 ≤ (discreteLabelStep dt πFL πLF f₀ f₁).2 := by
  have h1 : 0 ≤ 1 - dt * πFL := sub_nonneg.mpr hcflFL
  have h2 : 0 ≤ 1 - dt * πLF := sub_nonneg.mpr hcflLF
  simp only [discreteLabelStep_fst, discreteLabelStep_snd]
  exact ⟨by positivity, by positivity⟩

/-- Multi-step nonnegativity preservation for iterated `discreteLabelStep` under the CFL
conditions. -/
theorem iterate_discreteLabelStep_nonneg {dt πFL πLF : ℝ} (n : ℕ) {f₀ f₁ : ℝ}
    (hf₀ : 0 ≤ f₀) (hf₁ : 0 ≤ f₁) (hdt : 0 ≤ dt) (hFL : 0 ≤ πFL) (hLF : 0 ≤ πLF)
    (hcflFL : dt * πFL ≤ 1) (hcflLF : dt * πLF ≤ 1) :
    let p := Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  induction n with
  | zero => exact ⟨hf₀, hf₁⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact discreteLabelStep_nonneg ih.1 ih.2 hdt hFL hLF hcflFL hcflLF

/-- Two-state Markov transition matrix associated with the stochastic label-switching algorithm,
with switching probabilities $p_L = \Delta t \pi_{FL}$ ($0 \to 1$) and
$p_F = \Delta t \pi_{LF}$ ($1 \to 0$). -/
def labelTransitionMatrix (dt πFL πLF : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - dt * πFL else dt * πFL)
    else (if j = 0 then dt * πLF else 1 - dt * πLF)
lemma labelTransitionMatrix_def (dt πFL πLF : ℝ) :
    labelTransitionMatrix dt πFL πLF = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then 1 - dt * πFL else dt * πFL)
      else (if j = 0 then dt * πLF else 1 - dt * πLF)) := by rfl
@[simp, grind =]
lemma labelTransitionMatrix_apply_zero_zero (dt πFL πLF : ℝ) :
    labelTransitionMatrix dt πFL πLF 0 0 = 1 - dt * πFL := by rfl
@[simp, grind =]
lemma labelTransitionMatrix_apply_zero_one (dt πFL πLF : ℝ) :
    labelTransitionMatrix dt πFL πLF 0 1 = dt * πFL := by rfl
@[simp, grind =]
lemma labelTransitionMatrix_apply_one_zero (dt πFL πLF : ℝ) :
    labelTransitionMatrix dt πFL πLF 1 0 = dt * πLF := by rfl
@[simp, grind =]
lemma labelTransitionMatrix_apply_one_one (dt πFL πLF : ℝ) :
    labelTransitionMatrix dt πFL πLF 1 1 = 1 - dt * πLF := by rfl

/-- Under the CFL conditions, all entries of `labelTransitionMatrix` are nonnegative. -/
theorem labelTransitionMatrix_nonneg {dt πFL πLF : ℝ}
    (hdt : 0 ≤ dt) (hFL : 0 ≤ πFL) (hLF : 0 ≤ πLF)
    (hcflFL : dt * πFL ≤ 1) (hcflLF : dt * πLF ≤ 1) (i j : Fin 2) :
    0 ≤ labelTransitionMatrix dt πFL πLF i j := by
  fin_cases i <;> fin_cases j <;> simp <;> linarith [mul_nonneg hdt hFL, mul_nonneg hdt hLF]

/-- Under the CFL conditions, all entries of `labelTransitionMatrix` are bounded above by `1`. -/
theorem labelTransitionMatrix_le_one {dt πFL πLF : ℝ}
    (hdt : 0 ≤ dt) (hFL : 0 ≤ πFL) (hLF : 0 ≤ πLF)
    (hcflFL : dt * πFL ≤ 1) (hcflLF : dt * πLF ≤ 1) (i j : Fin 2) :
    labelTransitionMatrix dt πFL πLF i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp <;> linarith [mul_nonneg hdt hFL, mul_nonneg hdt hLF]

/-- Each row of `labelTransitionMatrix` sums to `1` (row-stochasticity). -/
theorem labelTransitionMatrix_rowSum (dt πFL πLF : ℝ) (i : Fin 2) :
    ∑ j : Fin 2, labelTransitionMatrix dt πFL πLF i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Left multiplication of `![f₀, f₁]` by `labelTransitionMatrix dt πFL πLF` reproduces
`discreteLabelStep dt πFL πLF f₀ f₁`. -/
theorem vecMul_labelTransitionMatrix_eq (dt πFL πLF f₀ f₁ : ℝ) :
    ![f₀, f₁] ᵥ* labelTransitionMatrix dt πFL πLF =
      ![(discreteLabelStep dt πFL πLF f₀ f₁).1,
        (discreteLabelStep dt πFL πLF f₀ f₁).2] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two] <;> ring

/-- Multi-step equivalence between matrix powers of `labelTransitionMatrix` and iterated
`discreteLabelStep`. -/
theorem vecMul_labelTransitionMatrix_pow_eq (dt πFL πLF : ℝ) (n : ℕ) (f₀ f₁ : ℝ) :
    ![f₀, f₁] ᵥ* (labelTransitionMatrix dt πFL πLF) ^ n =
      let p := Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)
      ![p.1, p.2] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    simpa [Function.iterate_succ_apply'] using
      vecMul_labelTransitionMatrix_eq dt πFL πLF
        (Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)).1
        (Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)).2

/-- Normalized stationary label distribution $(\pi_{LF}/(\pi_{LF}+\pi_{FL}),
\pi_{FL}/(\pi_{LF}+\pi_{FL}))$. -/
noncomputable def stationaryLabelState (πFL πLF : ℝ) : ℝ × ℝ :=
  (πLF / (πLF + πFL), πFL / (πLF + πFL))
lemma stationaryLabelState_def (πFL πLF : ℝ) :
    stationaryLabelState πFL πLF = (πLF / (πLF + πFL), πFL / (πLF + πFL)) := by rfl
@[simp, grind =]
lemma stationaryLabelState_fst (πFL πLF : ℝ) :
    (stationaryLabelState πFL πLF).1 = πLF / (πLF + πFL) := by rfl
@[simp, grind =]
lemma stationaryLabelState_snd (πFL πLF : ℝ) :
    (stationaryLabelState πFL πLF).2 = πFL / (πLF + πFL) := by rfl

/-- When $\pi_{LF} + \pi_{FL} \ne 0$, `stationaryLabelState πFL πLF` is a fixed point of
`discreteLabelStep`. -/
theorem discreteLabelStep_stationary (dt : ℝ) {πFL πLF : ℝ} (hS : πLF + πFL ≠ 0) :
    discreteLabelStep dt πFL πLF
        (stationaryLabelState πFL πLF).1 (stationaryLabelState πFL πLF).2 =
      stationaryLabelState πFL πLF := by
  ext <;> simp only [discreteLabelStep_fst, discreteLabelStep_snd, stationaryLabelState_fst,
    stationaryLabelState_snd] <;> field_simp <;> ring

private lemma discreteLabelStep_sub_scaled_stationary (dt πFL πLF f₀ f₁ : ℝ)
    (hS : πLF + πFL ≠ 0) :
    (discreteLabelStep dt πFL πLF f₀ f₁).1 - (f₀ + f₁) * (πLF / (πLF + πFL)) =
      (1 - dt * (πFL + πLF)) * (f₀ - (f₀ + f₁) * (πLF / (πLF + πFL))) ∧
    (discreteLabelStep dt πFL πLF f₀ f₁).2 - (f₀ + f₁) * (πFL / (πLF + πFL)) =
      (1 - dt * (πFL + πLF)) * (f₁ - (f₀ + f₁) * (πFL / (πLF + πFL))) := by
  constructor <;> simp only [discreteLabelStep_fst, discreteLabelStep_snd] <;> field_simp <;> ring

/-- Exact geometric error identity for iterated `discreteLabelStep` relative to the
mass-preserving stationary state. -/
theorem iterate_discreteLabelStep_sub_stationary (dt : ℝ) {πFL πLF : ℝ} (hS : πLF + πFL ≠ 0)
    (n : ℕ) (f₀ f₁ : ℝ) :
    let p := Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)
    p.1 - (f₀ + f₁) * (πLF / (πLF + πFL)) =
        (1 - dt * (πFL + πLF)) ^ n * (f₀ - (f₀ + f₁) * (πLF / (πLF + πFL))) ∧
      p.2 - (f₀ + f₁) * (πFL / (πLF + πFL)) =
        (1 - dt * (πFL + πLF)) ^ n * (f₁ - (f₀ + f₁) * (πFL / (πLF + πFL))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hmass := iterate_discreteLabelStep_mass dt πFL πLF n f₀ f₁
    dsimp only at hmass ih
    have hstep := discreteLabelStep_sub_scaled_stationary dt πFL πLF
      (Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)).1
      (Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)).2 hS
    rw [hmass] at hstep
    exact ⟨by rw [hstep.1, ih.1, pow_succ', mul_assoc],
      by rw [hstep.2, ih.2, pow_succ', mul_assoc]⟩

/-- Exact geometric distance decay with contraction factor $|1 - \Delta t (\pi_{FL} + \pi_{LF})|$
for iterated `discreteLabelStep`. -/
theorem abs_sub_iterate_discreteLabelStep_eq (dt : ℝ) {πFL πLF : ℝ} (hS : πLF + πFL ≠ 0)
    (n : ℕ) (f₀ f₁ : ℝ) :
    let p := Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁)
    |p.1 - (f₀ + f₁) * (πLF / (πLF + πFL))| =
        |1 - dt * (πFL + πLF)| ^ n * |f₀ - (f₀ + f₁) * (πLF / (πLF + πFL))| ∧
      |p.2 - (f₀ + f₁) * (πFL / (πLF + πFL))| =
        |1 - dt * (πFL + πLF)| ^ n * |f₁ - (f₀ + f₁) * (πFL / (πLF + πFL))| := by
  have h := iterate_discreteLabelStep_sub_stationary dt hS n f₀ f₁
  dsimp only at h ⊢
  exact ⟨by rw [h.1, abs_mul, abs_pow], by rw [h.2, abs_mul, abs_pow]⟩

private lemma tendsto_geom_shift {r L c : ℝ} (hr : |r| < 1) {seq : ℕ → ℝ}
    (hseq : ∀ n, seq n - L = r ^ n * c) : Tendsto seq atTop (𝓝 L) := by
  have hpow := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const c).add_const L
  rw [zero_mul, zero_add] at hpow
  exact hpow.congr fun n ↦ by linarith [hseq n]

/-- Geometric convergence of iterated `discreteLabelStep` to the mass-preserving stationary
state under $0 < \Delta t (\pi_{FL} + \pi_{LF}) < 2$. -/
theorem tendsto_iterate_discreteLabelStep {dt πFL πLF : ℝ}
    (hpos : 0 < dt * (πFL + πLF)) (hlt : dt * (πFL + πLF) < 2) (f₀ f₁ : ℝ) :
    |1 - dt * (πFL + πLF)| < 1 ∧
      Tendsto (fun n ↦ Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁))
        atTop (𝓝 ((f₀ + f₁) * (πLF / (πLF + πFL)), (f₀ + f₁) * (πFL / (πLF + πFL)))) := by
  have hS : πLF + πFL ≠ 0 := fun hzero ↦ by
    have hzero' : πFL + πLF = 0 := by linarith
    simp [hzero'] at hpos
  have habs : |1 - dt * (πFL + πLF)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨habs, Tendsto.prodMk_nhds ?_ ?_⟩
  · exact tendsto_geom_shift habs fun n ↦ (iterate_discreteLabelStep_sub_stationary dt hS n f₀ f₁).1
  · exact tendsto_geom_shift habs fun n ↦ (iterate_discreteLabelStep_sub_stationary dt hS n f₀ f₁).2

/-- When total initial mass equals `1`, iterated `discreteLabelStep` converges geometrically to
`stationaryLabelState πFL πLF`. -/
theorem tendsto_iterate_discreteLabelStep_of_sum_eq_one {dt πFL πLF : ℝ}
    (hpos : 0 < dt * (πFL + πLF)) (hlt : dt * (πFL + πLF) < 2)
    {f₀ f₁ : ℝ} (hmass : f₀ + f₁ = 1) :
    Tendsto (fun n ↦ Nat.iterate (fun q ↦ discreteLabelStep dt πFL πLF q.1 q.2) n (f₀, f₁))
      atTop (𝓝 (stationaryLabelState πFL πLF)) := by
  simpa [hmass, stationaryLabelState_def] using
    (tendsto_iterate_discreteLabelStep hpos hlt f₀ f₁).2

/-- Exact forward-Euler increment identity linking `discreteLabelStep` with `labelTransitionOp`. -/
theorem discreteLabelStep_sub_self (dt πFL πLF f₀ f₁ : ℝ) :
    (discreteLabelStep dt πFL πLF f₀ f₁).1 - f₀ =
        dt * (labelTransitionOp πFL πLF f₀ f₁).1 ∧
      (discreteLabelStep dt πFL πLF f₀ f₁).2 - f₁ =
        dt * (labelTransitionOp πFL πLF f₀ f₁).2 := by
  simp only [discreteLabelStep_fst, discreteLabelStep_snd,
    labelTransitionOp_fst, labelTransitionOp_snd]
  constructor <;> ring

/-- Finite-difference quotient identity showing exact consistency of `discreteLabelStep` with
`labelTransitionOp` for $\Delta t \ne 0$. -/
theorem discreteLabelStep_div_dt {dt : ℝ} (hdt : dt ≠ 0) (πFL πLF f₀ f₁ : ℝ) :
    ((discreteLabelStep dt πFL πLF f₀ f₁).1 - f₀) / dt =
        (labelTransitionOp πFL πLF f₀ f₁).1 ∧
      ((discreteLabelStep dt πFL πLF f₀ f₁).2 - f₁) / dt =
        (labelTransitionOp πFL πLF f₀ f₁).2 := by
  have h := discreteLabelStep_sub_self dt πFL πLF f₀ f₁
  exact ⟨by rw [h.1, mul_div_cancel_left₀ _ hdt], by rw [h.2, mul_div_cancel_left₀ _ hdt]⟩

/-- First-order time-step consistency: if $(f_0, f_1)$ is differentiable at $t$ with derivative
given by `labelTransitionOp`, then the one-step discrete label update has $o(\Delta t)$ local
truncation error as $\Delta t \to 0$. -/
theorem discreteLabelStep_consistent {f₀ f₁ : ℝ → ℝ} {πFL πLF t : ℝ}
    (hf₀ : HasDerivAt f₀ (labelTransitionOp πFL πLF (f₀ t) (f₁ t)).1 t)
    (hf₁ : HasDerivAt f₁ (labelTransitionOp πFL πLF (f₀ t) (f₁ t)).2 t) :
    ((fun dt ↦ (discreteLabelStep dt πFL πLF (f₀ t) (f₁ t)).1 - f₀ (t + dt)) =o[𝓝 0] id) ∧
      ((fun dt ↦ (discreteLabelStep dt πFL πLF (f₀ t) (f₁ t)).2 - f₁ (t + dt)) =o[𝓝 0] id) := by
  have h0 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hf₀).neg_left
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hf₁).neg_left
  refine ⟨h0.congr_left fun dt ↦ ?_, h1.congr_left fun dt ↦ ?_⟩
  · have hstep := (discreteLabelStep_sub_self dt πFL πLF (f₀ t) (f₁ t)).1
    dsimp only [smul_eq_mul]
    linarith
  · have hstep := (discreteLabelStep_sub_self dt πFL πLF (f₀ t) (f₁ t)).2
    dsimp only [smul_eq_mul]
    linarith

end LabelSwitching

/-! ### 3. Nanbu Binary Interaction Step -/

section NanbuCollision

/-- Nanbu convex-combination update for the binary collision step:
$(1 - \rho^* \Delta t / \varepsilon) f + (\rho^* \Delta t / \varepsilon) (Q^+ / \rho^*)$. -/
noncomputable def nanbuCollisionStep (dt eps ρStar f QPlus : ℝ) : ℝ :=
  (1 - ρStar * dt / eps) * f + (ρStar * dt / eps) * (QPlus / ρStar)
lemma nanbuCollisionStep_def (dt eps ρStar f QPlus : ℝ) :
    nanbuCollisionStep dt eps ρStar f QPlus =
      (1 - ρStar * dt / eps) * f + (ρStar * dt / eps) * (QPlus / ρStar) := by rfl
@[simp, grind =]
lemma nanbuCollisionStep_apply (dt eps ρStar f QPlus : ℝ) :
    nanbuCollisionStep dt eps ρStar f QPlus =
      (1 - ρStar * dt / eps) * f + (ρStar * dt / eps) * (QPlus / ρStar) := by rfl

/-- CFL nonnegativity preservation for `nanbuCollisionStep`. -/
theorem nanbuCollisionStep_nonneg {dt eps ρStar f QPlus : ℝ}
    (hcfl₀ : 0 ≤ ρStar * dt / eps) (hcfl₁ : ρStar * dt / eps ≤ 1)
    (hρ : 0 < ρStar) (heps : 0 < eps) (hf : 0 ≤ f) (hQ : 0 ≤ QPlus) :
    0 ≤ nanbuCollisionStep dt eps ρStar f QPlus := by
  have hcfl' : ρStar * dt ≤ eps := (div_le_one heps).mp hcfl₁
  have h1 : 0 ≤ 1 - ρStar * dt / eps := by
    rw [one_sub_div heps.ne']
    exact div_nonneg (sub_nonneg.mpr hcfl') heps.le
  have h2 : 0 ≤ QPlus / ρStar := div_nonneg hQ hρ.le
  simp only [nanbuCollisionStep_apply]
  positivity

/-- Exact integral mass conservation for `nanbuCollisionStep` over any measure space. -/
theorem nanbuCollisionStep_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {dt eps ρStar : ℝ} {f QPlus : α → ℝ}
    (hf : Integrable f μ) (hQ : Integrable QPlus μ)
    (hmass : ∫ p, QPlus p ∂μ = ρStar * ∫ p, f p ∂μ) :
    ∫ p, nanbuCollisionStep dt eps ρStar (f p) (QPlus p) ∂μ = ∫ p, f p ∂μ := by
  by_cases hρ : ρStar = 0
  · subst hρ
    simp [nanbuCollisionStep_apply]
  · have hfn : (fun p ↦ nanbuCollisionStep dt eps ρStar (f p) (QPlus p)) =
        fun p ↦ (1 - ρStar * dt / eps) * f p + (dt / eps) * QPlus p := by
      ext p
      simp only [nanbuCollisionStep_apply]
      field_simp
    rw [hfn, integral_add (hf.const_mul _) (hQ.const_mul _),
      integral_const_mul, integral_const_mul, hmass]
    field_simp
    ring

/-- Phase-space volume specialization of integral mass conservation for `nanbuCollisionStep` on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem nanbuCollisionStep_integral_volume {d : ℕ}
    {dt eps ρStar : ℝ} {f QPlus : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hQ : Integrable QPlus)
    (hmass : ∫ p, QPlus p = ρStar * ∫ p, f p) :
    ∫ p, nanbuCollisionStep dt eps ρStar (f p) (QPlus p) = ∫ p, f p :=
  nanbuCollisionStep_integral_eq hf hQ hmass

/-- Forward-Euler consistency identity rewriting `nanbuCollisionStep` in gain-loss form
$f + \Delta t (Q^+ - \rho^* f) / \varepsilon$. -/
theorem nanbuCollisionStep_eq_forwardEuler (dt eps : ℝ) {ρStar : ℝ} (hρ : ρStar ≠ 0)
    (f QPlus : ℝ) :
    nanbuCollisionStep dt eps ρStar f QPlus = f + dt * ((QPlus - ρStar * f) / eps) := by
  simp only [nanbuCollisionStep_apply]
  field_simp
  ring

/-- Finite-difference quotient identity showing consistency of `nanbuCollisionStep` with
$(Q^+ - \rho^* f) / \varepsilon$ for $\Delta t \ne 0$. -/
theorem nanbuCollisionStep_div_dt {dt : ℝ} (hdt : dt ≠ 0) (eps : ℝ) {ρStar : ℝ} (hρ : ρStar ≠ 0)
    (f QPlus : ℝ) :
    (nanbuCollisionStep dt eps ρStar f QPlus - f) / dt = (QPlus - ρStar * f) / eps := by
  rw [nanbuCollisionStep_eq_forwardEuler dt eps hρ f QPlus, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hdt]

/-- Time-step consistency of `nanbuCollisionStep`: if $f$ solves $f'(t) = (Q^+ - \rho^* f(t)) /
\varepsilon$ at time $t$, then the Nanbu collision step has $o(\Delta t)$ local truncation
error as $\Delta t \to 0$. -/
theorem nanbuCollisionStep_consistent {f : ℝ → ℝ} {eps ρStar QPlus t : ℝ} (hρ : ρStar ≠ 0)
    (hf : HasDerivAt f ((QPlus - ρStar * f t) / eps) t) :
    (fun dt ↦ nanbuCollisionStep dt eps ρStar (f t) QPlus - f (t + dt)) =o[𝓝 0] id := by
  have h0 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hf).neg_left
  refine h0.congr_left fun dt ↦ ?_
  have hstep := nanbuCollisionStep_eq_forwardEuler dt eps hρ (f t) QPlus
  dsimp only [smul_eq_mul]
  linarith

/-- Asymptotic Nanbu limit: when $\rho^* \Delta t = \varepsilon$ with $\varepsilon \ne 0$,
every particle interacts with probability `1` and `nanbuCollisionStep` reduces to $Q^+ / \rho^*$. -/
theorem nanbuCollisionStep_eq_of_mul_eq {dt eps ρStar : ℝ} (heps : eps ≠ 0)
    (hmul : ρStar * dt = eps) (f QPlus : ℝ) :
    nanbuCollisionStep dt eps ρStar f QPlus = QPlus / ρStar := by
  simp only [nanbuCollisionStep_apply, hmul, div_self heps, sub_self, zero_mul, zero_add, one_mul]

/-- Nanbu binary post-interaction velocity update
$v + \varepsilon \mathcal{F}_\lambda(x, x_*, v, v_*)$. -/
noncomputable def nanbuBinaryInteraction {d nSrc : ℕ} (P : SwarmParams d nSrc) (eps : ℝ)
    (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v + eps • binaryKernel P lam x xStar v vStar

/-- Unfolding lemma for `nanbuBinaryInteraction`. -/
lemma nanbuBinaryInteraction_def {d nSrc : ℕ} (P : SwarmParams d nSrc) (eps : ℝ) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    nanbuBinaryInteraction P eps lam x xStar v vStar =
      v + eps • binaryKernel P lam x xStar v vStar := by rfl

@[simp, grind =]
lemma nanbuBinaryInteraction_apply {d nSrc : ℕ} (P : SwarmParams d nSrc) (eps : ℝ)
    (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    nanbuBinaryInteraction P eps lam x xStar v vStar =
      v + eps • binaryKernel P lam x xStar v vStar := by rfl

/-- Identification of `nanbuBinaryInteraction` with the canonical post-interaction velocity
`binaryPostVel` at scaling parameter `eps`. -/
theorem nanbuBinaryInteraction_eq_binaryPostVel {d nSrc : ℕ} (P : SwarmParams d nSrc)
    (eps : ℝ) (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    nanbuBinaryInteraction P eps lam x xStar v vStar =
      binaryPostVel P eps lam x xStar v vStar := by
  rw [nanbuBinaryInteraction_def, binaryPostVel_def]

/-- Exact grazing-scaling increment identity: for `0 < eps`, dividing the velocity increment
`binaryPostVel P eps lam x xStar v vStar - v` by `eps` recovers `binaryKernel`. -/
theorem binaryPostVel_inv_smul_sub {d nSrc : ℕ} (P : SwarmParams d nSrc) {eps : ℝ}
    (heps : 0 < eps) (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    eps⁻¹ • (binaryPostVel P eps lam x xStar v vStar - v) =
      binaryKernel P lam x xStar v vStar := by
  rw [binaryPostVel_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ heps.ne', one_smul]

/-- Euclidean norm of the velocity jump `binaryPostVel P eps lam x xStar v vStar - v` for
`0 < eps`. -/
theorem norm_binaryPostVel_sub {d nSrc : ℕ} (P : SwarmParams d nSrc) {eps : ℝ}
    (heps : 0 < eps) (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    ‖binaryPostVel P eps lam x xStar v vStar - v‖ =
      eps * ‖binaryKernel P lam x xStar v vStar‖ := by
  rw [binaryPostVel_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg heps.le]

/-- Grazing-limit convergence as `eps → 0⁺` (`0 < eps`) of the rescaled velocity increment to
`binaryKernel`. -/
theorem tendsto_binaryPostVel_inv_smul_sub {d nSrc : ℕ} (P : SwarmParams d nSrc)
    (lam : Fin 2) (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ eps⁻¹ • (binaryPostVel P eps lam x xStar v vStar - v))
      (𝓝[>] 0) (𝓝 (binaryKernel P lam x xStar v vStar)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (binaryPostVel_inv_smul_sub P heps lam x xStar v vStar).symm

/-- Grazing-scaling local truncation consistency of `binaryPostVel` for `0 < eps`: along any
trajectory `v'(t) = binaryKernel P lam x xStar (v t) vStar`, the one-step velocity update has
`o(eps)` local truncation error on `𝓝[>] 0`. -/
theorem binaryPostVel_consistent {d nSrc : ℕ} {P : SwarmParams d nSrc} {lam : Fin 2}
    {x xStar vStar : EuclideanSpace ℝ (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hv : HasDerivAt v (binaryKernel P lam x xStar (v t) vStar) t) :
    (fun eps ↦ binaryPostVel P eps lam x xStar (v t) vStar - v (t + eps)) =o[𝓝[>] 0] id := by
  have h0 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hv).neg_left
  refine (h0.mono nhdsWithin_le_nhds).congr_left fun eps ↦ ?_
  rw [binaryPostVel_def]
  abel

/-- Under the Nanbu full-interaction scaling `ρStar * dt = eps` with `0 < eps`, the
time-rescaled velocity increment of `nanbuBinaryInteraction` equals `ρStar • binaryKernel`. -/
theorem nanbuBinaryInteraction_sub_of_mul_eq {d nSrc : ℕ} (P : SwarmParams d nSrc)
    {dt eps ρStar : ℝ} (heps : 0 < eps) (hmul : ρStar * dt = eps) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    dt⁻¹ • (nanbuBinaryInteraction P eps lam x xStar v vStar - v) =
      ρStar • binaryKernel P lam x xStar v vStar := by
  have hdt : dt ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ heps.ne')
  rw [nanbuBinaryInteraction_eq_binaryPostVel, binaryPostVel_def, add_sub_cancel_left,
    ← hmul, smul_smul, mul_comm ρStar dt, ← mul_assoc, inv_mul_cancel₀ hdt, one_mul]

end NanbuCollision

end Papers.arxiv_2307_12044
