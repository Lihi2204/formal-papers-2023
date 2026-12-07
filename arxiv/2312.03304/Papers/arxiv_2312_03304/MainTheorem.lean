module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Barreiro-Gomez, Jorge I. Poveda,
   "Recurrent Neural Network ODE Output for Classification Problems Follows the Replicator
   Dynamics", arXiv:2312.03304v2, https://arxiv.org/abs/2312.03304. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ReplicatorDynamics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2312_03304.RecurrentODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Main Result: Recurrent Neural Network ODE Output Follows the Replicator Dynamics

This module formalizes Section 3 (`\label{sec:bridge}`) of Barreiro-Gomez and Poveda
(`arXiv:2312.03304`):

1. **Theorem 1, Item 1 (`\label{propos:replicator1}` item 1, `lcsys.tex:290`)**:
   For $N \ge 1$ (`[NeZero N]`), the composition
   $y = \phi^{\mathrm{out}} \circ \xi^{\theta^*}_{[d_0, d_L]} \circ \phi^{\mathrm{in}}(x)$ with
   softmax output layer $\phi^{\mathrm{out}}(a) = \mathrm{softmax}(W_y a + b_y)$ returns a valid
   probability distribution (`ProbabilityTheory.IsProbDist y`) in the standard simplex $\Delta$
   (`theorem_one_part_one`).
2. **Theorem 1, Item 2 (`\label{propos:replicator1,firstRDs,adynamics1}`, `lcsys.tex:292-308`)**:
   Along any solution $t \mapsto a(t)$ to the RNN ODE $\dot{a}(t) = \tilde{\xi}^{\theta^*}(a(t))$
   with $a(0) = \phi^{\mathrm{in}}(x)$ (`theorem_one_part_two`, `theorem_one_part_two_global`, and
   `theorem_one_part_two_canonical` for the unique global trajectory under Assumption 1), the
   output trajectory $y(t) = \phi^{\mathrm{out}}(a(t))$ satisfies $y(t) \in \Delta$ for all $t$
   and solves the replicator system
   $\dot{y}(t) = \mathrm{diag}(y(t))\bigl(f(a(t)) - \mathbf{1}_N y(t)^\top f(a(t))\bigr)$
   with dynamic payoffs $f(a(t)) = W_y \tilde{\xi}^{\theta^*}(a(t))$.
3. **Theorem 1, Item 3 (`\label{propos:replicator1,timevaryingpayoffs}`, `lcsys.tex:311-320`)**:
   When $d_L = d_0 = N$ and the output weight matrix $W_y \in \mathbb{R}^{N \times N}$ is
   invertible (`IsUnit W_y`), defining $C(t) := \mathrm{LSE}(W_y a(t) + b_y)$ and
   $f(q, t) := W_y \tilde{\xi}^{\theta^*}\bigl(W_y^{-1}(\log q + \mathbf{1}_N C(t) - b_y)\bigr)$,
   we prove exact hidden-state reconstruction (`reconstructHiddenState_output_eq`), payoff
   matching (`timeVaryingPayoff_output_eq`), the closed non-autonomous replicator equation
   (`theorem_one_part_three`), and the autonomous reduction criterion when
   $\tilde{\xi}^{\theta^*}$ is translation-invariant along $W_y^{-1}\mathbf{1}_N$
   (`theorem_one_part_three_autonomous`).
4. **Integral-equation and coupled feedback remarks (`Remark 3` & `Remark 4`,
   `lcsys.tex:406-428`)**:
   `remark_three_integral_solution` derives the time-varying replicator system from the integral
   form $a(t) = \phi^{\mathrm{in}}(x) + \int_0^t \tilde{\xi}^\theta(a(s))\,ds$, and
   `remark_four_logPartition_ode` derives the coupled log-partition ODE
   $\dot{C}(t) = \sum_{i=1}^N y_i(t)(W_y \tilde{\xi}^\theta(a(t)))_i$.

## Main declarations

- `affineReadout`, `hasDerivWithinAt_affineReadout`, `hasDerivAt_affineReadout`
- `softmaxOutputLayer_isProbDist`, `softmaxOutputLayer_mem_range_stdSimplex`
- `theorem_one_part_one`
- `theorem_one_part_two`, `theorem_one_part_two_global`, `theorem_one_part_two_canonical`
- `logPartitionTraj`, `reconstructHiddenState`, `reconstructHiddenState_output_eq`,
  `timeVaryingPayoff`, `timeVaryingPayoff_output_eq`
- `theorem_one_part_three`, `theorem_one_part_three_autonomous`
- `remark_three_integral_solution`, `remark_four_logPartition_ode`

## Source correspondence

Anchored to `lcsys.tex` (`arXiv:2312.03304`):

- Theorem 1, Item 1 (`\label{propos:replicator1}`, `lcsys.tex:290`):
  `theorem_one_part_one`.
- Theorem 1, Item 2 (`\label{propos:replicator1,firstRDs,adynamics1}`, `lcsys.tex:292-308`):
  `theorem_one_part_two`, `theorem_one_part_two_global`, `theorem_one_part_two_canonical`.
- Theorem 1, Item 3 (`\label{propos:replicator1,timevaryingpayoffs}`, `lcsys.tex:311-320`,
  `380-405`):
  `reconstructHiddenState_output_eq`, `timeVaryingPayoff_output_eq`, `theorem_one_part_three`,
  `theorem_one_part_three_autonomous`.
- Remark 3 (`lcsys.tex:406-408`) and Remark 4 (`lcsys.tex:426-428`):
  `remark_three_integral_solution`, `remark_four_logPartition_ode`.

## Formalization notes

See `README.md#formalization-notes` for documentation of the vector-valued softmax output
layer (Eq. (17) in the proof of Theorem 1) versus coordinatewise scalar layers (Definition 1,
Eq. (1)) and the square invertibility hypothesis (`d_L = N`, `IsUnit W_y`) in Theorem 1,
Item 3.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2312_03304

/-! ### Affine readout differentiation and simplex membership -/

section AffineReadout

/-- Pre-softmax affine readout `z(a) = W_y a + b_y` (`\label{zform}`). -/
@[expose] def affineReadout {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) (a : Fin dOut → ℝ) : Fin N → ℝ :=
  wY *ᵥ a + bY

/-- Definitional unfolding of `affineReadout`. -/
lemma affineReadout_def {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) (a : Fin dOut → ℝ) :
    affineReadout wY bY a = wY *ᵥ a + bY :=
  rfl

/-- Coordinatewise evaluation of `affineReadout`. -/
@[simp, grind =]
lemma affineReadout_apply {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) (a : Fin dOut → ℝ) (i : Fin N) :
    affineReadout wY bY a i = (wY *ᵥ a + bY) i :=
  rfl

/-- Chain rule within `s : Set ℝ` for `r ↦ affineReadout wY bY (a r)`:
its derivative equals `wY *ᵥ a'` (`ż(t) = W_y ȧ(t)`). -/
theorem hasDerivWithinAt_affineReadout {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) {a : ℝ → Fin dOut → ℝ} {a' : Fin dOut → ℝ} {s : Set ℝ} {t : ℝ}
    (ha : HasDerivWithinAt a a' s t) :
    HasDerivWithinAt (fun r ↦ affineReadout wY bY (a r)) (wY *ᵥ a') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hcoord : ∀ j : Fin dOut, HasDerivWithinAt (fun r ↦ a r j) (a' j) s t :=
    hasDerivWithinAt_pi.mp ha
  have hsum : HasDerivWithinAt (fun r ↦ ∑ j : Fin dOut, wY i j * a r j)
      (∑ j : Fin dOut, wY i j * a' j) s t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).const_mul (wY i j)
  have hadd := hsum.add_const (bY i)
  have hfn : (fun r ↦ affineReadout wY bY (a r) i) =
      fun r ↦ (∑ j : Fin dOut, wY i j * a r j) + bY i := by
    ext r
    simp only [affineReadout_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  simpa only [hfn, Matrix.mulVec, dotProduct] using hadd

/-- Global chain rule for `r ↦ affineReadout wY bY (a r)`. -/
theorem hasDerivAt_affineReadout {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) {a : ℝ → Fin dOut → ℝ} {a' : Fin dOut → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun r ↦ affineReadout wY bY (a r)) (wY *ᵥ a') t := by
  rw [← hasDerivWithinAt_univ] at ha ⊢
  exact hasDerivWithinAt_affineReadout wY bY ha

/-- For `[NeZero N]`, `softmaxOutputLayer wY bY a` is a probability distribution on `Fin N`. -/
theorem softmaxOutputLayer_isProbDist {dOut N : ℕ} [NeZero N]
    (wY : Matrix (Fin N) (Fin dOut) ℝ) (bY : Fin N → ℝ) (a : Fin dOut → ℝ) :
    ProbabilityTheory.IsProbDist (softmaxOutputLayer wY bY a) :=
  Finset.isProbDist_softmax (wY *ᵥ a + bY)

/-- For `[NeZero N]`, `softmaxOutputLayer wY bY a` lies in the standard simplex `Δ ⊂ ℝ^N`. -/
theorem softmaxOutputLayer_mem_range_stdSimplex {dOut N : ℕ} [NeZero N]
    (wY : Matrix (Fin N) (Fin dOut) ℝ) (bY : Fin N → ℝ) (a : Fin dOut → ℝ) :
    softmaxOutputLayer wY bY a ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : Fin N → ℝ)) :=
  Finset.softmax_mem_range_stdSimplex (wY *ᵥ a + bY)

end AffineReadout

/-! ### Main Theorem (`\label{propos:replicator1}`, Items 1, 2, and 3) -/

section MainTheorem

/-- **Theorem 1, Item 1 (`\label{propos:replicator1}` item 1, `lcsys.tex:290`)**:
For any nonempty finite label set `Fin N` (`[NeZero N]`) and input `x ∈ ℝ^M`, the one-step
classification composition `y := softmaxOutputLayer p.wY p.bY (p.hiddenMap (p.inputLayer x))`
(`ϕ^{out} ∘ ξ^{θ*}_{[d₀, d_L]} ∘ ϕ^{in}(x)`) defines a probability distribution in the
standard unitary simplex `Δ ⊂ [0, 1]^N`. -/
theorem theorem_one_part_one {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) :
    let y := softmaxOutputLayer p.wY p.bY (p.hiddenMap (p.inputLayer x))
    ProbabilityTheory.IsProbDist y ∧
      y ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : Fin N → ℝ)) :=
  ⟨softmaxOutputLayer_isProbDist p.wY p.bY _, softmaxOutputLayer_mem_range_stdSimplex p.wY p.bY _⟩

/-- **Theorem 1, Item 2 (`\label{propos:replicator1,firstRDs,adynamics1}` item 2,
`lcsys.tex:292-308`)**:
Along any solution `a : ℝ → Fin (arch.widths 0) → ℝ` to the RNN ODE (`p.IsODESolution τ x T a`)
on `[0, T]`, the softmax output trajectory `y(t) := softmaxOutputLayer p.wY p.bY (a t)` satisfies:
1. `y(0) = softmaxOutputLayer p.wY p.bY (p.inputLayer x)` and `y(t) ∈ Δ` (`IsProbDist (y t)`) for
   every `t : ℝ`;
2. for every `t ∈ [0, T]`, `y` is differentiable within `[0, T]` with derivative given by the
   replicator dynamics `\label{firstRDs}` driven by the dynamic payoff vector
   `f(a(t)) := p.wY *ᵥ p.eulerVectorField τ (a t)`. -/
theorem theorem_one_part_two {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a) :
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    y 0 = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y
        (GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t) (y t))
        (Set.Icc 0 T) t := by
  dsimp only
  refine ⟨by rw [ha.1], fun t ↦ softmaxOutputLayer_isProbDist p.wY p.bY (a t), fun t ht ↦ ?_⟩
  have hz : HasDerivWithinAt (fun r ↦ affineReadout p.wY p.bY (a r))
      (p.wY *ᵥ p.eulerVectorField τ (a t)) (Set.Icc 0 T) t :=
    hasDerivWithinAt_affineReadout p.wY p.bY (ha.2 t ht)
  exact GameTheory.hasDerivWithinAt_softmax_replicator hz

/-- Global-time version of **Theorem 1, Item 2**: along any global solution `a` of the RNN ODE
(`p.IsGlobalODESolution τ x a`), `y(t) := softmaxOutputLayer p.wY p.bY (a t)` satisfies the
replicator ODE globally for all `t : ℝ`. -/
theorem theorem_one_part_two_global {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsGlobalODESolution τ x a) :
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    y 0 = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t : ℝ,
      HasDerivAt y
        (GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t) (y t))
        t := by
  dsimp only
  refine ⟨by rw [ha.1], fun t ↦ softmaxOutputLayer_isProbDist p.wY p.bY (a t), fun t ↦ ?_⟩
  have hz : HasDerivAt (fun r ↦ affineReadout p.wY p.bY (a r))
      (p.wY *ᵥ p.eulerVectorField τ (a t)) t :=
    hasDerivAt_affineReadout p.wY p.bY (ha.2 t)
  exact GameTheory.hasDerivAt_softmax_replicator hz

/-- **Theorem 1, Item 2** instantiated on the canonical unique global RNN ODE trajectory
`p.globalODESolution hreg τ x` under Assumption 1 (`p.IsRegular`). -/
theorem theorem_one_part_two_canonical {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (hreg : p.IsRegular) (τ : ℝ) (x : Fin M → ℝ) :
    let a := p.globalODESolution hreg τ x
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    y 0 = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t : ℝ,
      HasDerivAt y
        (GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t) (y t))
        t :=
  theorem_one_part_two_global p (p.isGlobalODESolution_globalODESolution hreg τ x)

/-! ### Invertible output layer and closed time-varying replicator system (Theorem 1, Item 3) -/

/-- Log-partition trajectory `C(t) := log (∑_{k=1}^N exp(z_k(t)))` (`lcsys.tex:383`) along a
hidden-state curve `a : ℝ → Fin dOut → ℝ`. -/
@[expose] noncomputable def logPartitionTraj {dOut N : ℕ} (wY : Matrix (Fin N) (Fin dOut) ℝ)
    (bY : Fin N → ℝ) (a : ℝ → Fin dOut → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N)).logSumExp (affineReadout wY bY (a t))

/-- Hidden-state reconstruction map (`lcsys.tex:389`):
`a_rec(q, C) := W_y⁻¹ *ᵥ (log q + C • 𝟏_N - b_y)`. -/
@[expose] noncomputable def reconstructHiddenState {N : ℕ} (wY : Matrix (Fin N) (Fin N) ℝ)
    (bY : Fin N → ℝ) (C : ℝ) (q : Fin N → ℝ) : Fin N → ℝ :=
  wY⁻¹ *ᵥ ((fun i ↦ Real.log (q i)) + (fun _ ↦ C) - bY)

/-- Exact hidden-state recovery (`lcsys.tex:386-390`): when `wY : Matrix (Fin N) (Fin N) ℝ` is
invertible (`IsUnit wY`), `reconstructHiddenState wY bY C (softmaxOutputLayer wY bY a) = a` for
`C = (Finset.univ : Finset (Fin N)).logSumExp (affineReadout wY bY a)`. -/
theorem reconstructHiddenState_output_eq {N : ℕ} [NeZero N]
    {wY : Matrix (Fin N) (Fin N) ℝ} (hwY : IsUnit wY) (bY : Fin N → ℝ) (a : Fin N → ℝ) :
    reconstructHiddenState wY bY
      ((Finset.univ : Finset (Fin N)).logSumExp (affineReadout wY bY a))
      (softmaxOutputLayer wY bY a) = a := by
  have hz : (fun i ↦ Real.log (softmaxOutputLayer wY bY a i)) +
      (fun _ ↦ (Finset.univ : Finset (Fin N)).logSumExp (affineReadout wY bY a)) - bY =
      wY *ᵥ a := by
    ext i
    change Real.log ((Finset.univ : Finset (Fin N)).softmax (affineReadout wY bY a) i) +
      (Finset.univ : Finset (Fin N)).logSumExp (affineReadout wY bY a) - bY i = (wY *ᵥ a) i
    have hlog := Finset.eq_log_softmax_add_logSumExp (Finset.univ_nonempty (α := Fin N))
      (affineReadout wY bY a) i
    rw [← hlog]
    simp only [affineReadout_apply, Pi.add_apply, add_sub_cancel_right]
  rw [reconstructHiddenState, hz, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul wY ((Matrix.isUnit_iff_isUnit_det wY).mp hwY), Matrix.one_mulVec]

/-- Time-varying payoff function `\label{timevaryingpayoffs}` (`lcsys.tex:401`):
`f(q, t) := W_y *ᵥ ξ̃^θ(W_y⁻¹ *ᵥ (log q + C(t) • 𝟏_N - b_y))`. -/
@[expose] noncomputable def timeVaryingPayoff {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (hDim : arch.widths 0 = N)
    (wY : Matrix (Fin N) (Fin N) ℝ) (bY : Fin N → ℝ) (C : ℝ → ℝ)
    (q : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  wY *ᵥ fun j : Fin N ↦
    p.eulerVectorField τ
      (fun i ↦ reconstructHiddenState wY bY (C t) q (Fin.cast hDim i)) (Fin.cast hDim.symm j)

/-- Exact evaluation of `timeVaryingPayoff` along the RNN output trajectory `y(t)` when `wY` is
invertible (`IsUnit wY`) and `C(t) = logPartitionTraj wY bY a t`. -/
theorem timeVaryingPayoff_output_eq {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (hDim : arch.widths 0 = N)
    {wY : Matrix (Fin N) (Fin N) ℝ} (hwY : IsUnit wY) (bY : Fin N → ℝ)
    (a : ℝ → Fin (arch.widths 0) → ℝ) (t : ℝ) :
    let aN : ℝ → Fin N → ℝ := fun s i ↦ a s (Fin.cast hDim.symm i)
    let y : ℝ → Fin N → ℝ := fun s ↦ softmaxOutputLayer wY bY (aN s)
    let C : ℝ → ℝ := logPartitionTraj wY bY aN
    timeVaryingPayoff p τ hDim wY bY C (y t) t =
      wY *ᵥ fun j : Fin N ↦ p.eulerVectorField τ (a t) (Fin.cast hDim.symm j) := by
  dsimp only [timeVaryingPayoff, logPartitionTraj]
  congr 1
  ext j
  congr 1
  ext i
  rw [reconstructHiddenState_output_eq hwY bY]
  simp only [Fin.cast_cast, Fin.cast_eq_self]

/-- **Theorem 1, Item 3 (`\label{propos:replicator1,timevaryingpayoffs}` item 3,
`lcsys.tex:311-320`, `380-405`)**:
Suppose `d_L = d_0 = N` (`hDim : arch.widths 0 = N`) and the output weight matrix
`wY : Matrix (Fin N) (Fin N) ℝ` is invertible (`IsUnit wY`), with
`p.wY = fun i j ↦ wY i (Fin.cast hDim j)`. Along any solution `a` of the RNN ODE
(`p.IsODESolution τ x T a`), the output trajectory `y(t) := softmaxOutputLayer p.wY p.bY (a t)`
satisfies the closed non-autonomous replicator system
`ẏ(t) = diag(y(t)) (f(y(t), t) - 𝟏_N f(y(t), t)ᵀ y(t))`
with initial condition `y(0) = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∈ Δ` and
time-varying payoff vector field `f := timeVaryingPayoff p τ hDim wY p.bY C`. -/
theorem theorem_one_part_three {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a)
    (hDim : arch.widths 0 = N) {wY : Matrix (Fin N) (Fin N) ℝ} (hwY : IsUnit wY)
    (hwY_eq : p.wY = fun i j ↦ wY i (Fin.cast hDim j)) :
    let aN : ℝ → Fin N → ℝ := fun s i ↦ a s (Fin.cast hDim.symm i)
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    let C : ℝ → ℝ := logPartitionTraj wY p.bY aN
    y 0 = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y
        (GameTheory.replicatorTimeField (timeVaryingPayoff p τ hDim wY p.bY C) (y t) t)
        (Set.Icc 0 T) t := by
  dsimp only
  obtain ⟨hy0, hy_prob, hy_deriv⟩ := theorem_one_part_two p ha
  refine ⟨hy0, hy_prob, fun t ht ↦ ?_⟩
  have hmv_eq : ∀ u : Fin (arch.widths 0) → ℝ,
      p.wY *ᵥ u = wY *ᵥ (fun j : Fin N ↦ u (Fin.cast hDim.symm j)) := by
    intro u
    ext r
    simp only [Matrix.mulVec, dotProduct, hwY_eq]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hDim j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact Fin.cast_injective hDim h
    · intro k _
      exact ⟨Fin.cast hDim.symm k, Finset.mem_univ _, by simp⟩
    · intro j _
      simp
  have haN_eq : softmaxOutputLayer p.wY p.bY (a t) =
      softmaxOutputLayer wY p.bY (fun i ↦ a t (Fin.cast hDim.symm i)) := by
    simp only [softmaxOutputLayer_def, hmv_eq]
  have hpay := timeVaryingPayoff_output_eq p τ hDim hwY p.bY a t
  dsimp only at hpay
  have hfield :
      GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t)
        (softmaxOutputLayer p.wY p.bY (a t)) =
      GameTheory.replicatorTimeField
        (timeVaryingPayoff p τ hDim wY p.bY
          (logPartitionTraj wY p.bY fun s i ↦ a s (Fin.cast hDim.symm i)))
        (softmaxOutputLayer p.wY p.bY (a t)) t := by
    ext i
    simp only [GameTheory.replicatorParamField_apply, GameTheory.replicatorTimeField_apply]
    conv_rhs => rw [haN_eq, hpay, ← hmv_eq, ← haN_eq]
  rw [← hfield]
  exact hy_deriv t ht

/-- **Autonomous Reduction Corollary**: in the setting of Theorem 1, Item 3, if the RNN vector
field `p.eulerVectorField τ` is invariant under shifts along `W_y⁻¹ *ᵥ 𝟏_N`, then
`timeVaryingPayoff p τ hDim wY p.bY C q t` is independent of `t` and equals the autonomous payoff
`f_aut(q)`, so `y(t)` solves the autonomous replicator ODE `GameTheory.replicatorField f_aut`. -/
theorem theorem_one_part_three_autonomous {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a)
    (hDim : arch.widths 0 = N) {wY : Matrix (Fin N) (Fin N) ℝ} (hwY : IsUnit wY)
    (hwY_eq : p.wY = fun i j ↦ wY i (Fin.cast hDim j))
    (hshift : ∀ (u : Fin (arch.widths 0) → ℝ) (c : ℝ),
      p.eulerVectorField τ (fun i ↦ u i + c * (wY⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) (Fin.cast hDim i)) =
        p.eulerVectorField τ u) :
    let fAut : (Fin N → ℝ) → (Fin N → ℝ) := fun q ↦
      wY *ᵥ fun j : Fin N ↦
        p.eulerVectorField τ
          (fun i ↦ (wY⁻¹ *ᵥ ((fun k ↦ Real.log (q k)) - p.bY)) (Fin.cast hDim i))
          (Fin.cast hDim.symm j)
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y (GameTheory.replicatorField fAut (y t)) (Set.Icc 0 T) t := by
  dsimp only
  intro t ht
  have h3 := (theorem_one_part_three p ha hDim hwY hwY_eq).2.2 t ht
  dsimp only at h3
  have hpay_eq : ∀ q : Fin N → ℝ,
      timeVaryingPayoff p τ hDim wY p.bY
        (logPartitionTraj wY p.bY fun s i ↦ a s (Fin.cast hDim.symm i)) q t =
      wY *ᵥ fun j : Fin N ↦
        p.eulerVectorField τ
          (fun i ↦ (wY⁻¹ *ᵥ ((fun k ↦ Real.log (q k)) - p.bY)) (Fin.cast hDim i))
          (Fin.cast hDim.symm j) := by
    intro q
    simp only [timeVaryingPayoff, reconstructHiddenState]
    congr 1
    ext j
    let c : ℝ := logPartitionTraj wY p.bY (fun s i ↦ a s (Fin.cast hDim.symm i)) t
    have hvec :
        (fun i ↦ (wY⁻¹ *ᵥ ((fun k ↦ Real.log (q k)) + (fun _ ↦ c) - p.bY)) (Fin.cast hDim i)) =
        fun i ↦ (wY⁻¹ *ᵥ ((fun k ↦ Real.log (q k)) - p.bY)) (Fin.cast hDim i) +
          c * (wY⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) (Fin.cast hDim i) := by
      ext i
      have hlin : ((fun k ↦ Real.log (q k)) + (fun _ ↦ c) - p.bY) =
          ((fun k ↦ Real.log (q k)) - p.bY) + c • (fun _ : Fin N ↦ (1 : ℝ)) := by
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        ring
      rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul]
      rfl
    rw [hvec, hshift _ c]
  have hfield_eq :
      GameTheory.replicatorTimeField
        (timeVaryingPayoff p τ hDim wY p.bY
          (logPartitionTraj wY p.bY fun s i ↦ a s (Fin.cast hDim.symm i)))
        (softmaxOutputLayer p.wY p.bY (a t)) t =
      GameTheory.replicatorField
        (fun q ↦ wY *ᵥ fun j : Fin N ↦
          p.eulerVectorField τ
            (fun i ↦ (wY⁻¹ *ᵥ ((fun k ↦ Real.log (q k)) - p.bY)) (Fin.cast hDim i))
            (Fin.cast hDim.symm j))
        (softmaxOutputLayer p.wY p.bY (a t)) := by
    ext i
    simp only [GameTheory.replicatorTimeField_apply, GameTheory.replicatorField_apply, hpay_eq]
  rwa [hfield_eq] at h3

end MainTheorem

/-! ### Integral-equation and coupled feedback dynamics remarks (`Remark 3` & `Remark 4`) -/

section Remarks

/-- **Remark 3 (`lcsys.tex:406-408`)**: if `a : ℝ → Fin (arch.widths 0) → ℝ` satisfies the
integral form `a(t) = ϕ^{in}(x) + ∫_{s=0}^t ξ̃^θ(a(s)) ds` for all `t ≥ 0` with continuous
integrand `s ↦ ξ̃^θ(a(s))`, then `y(t) := softmaxOutputLayer p.wY p.bY (a t)` satisfies the
standard time-varying replicator system on `[0, ∞)` with payoffs `f(t) = p.wY *ᵥ ξ̃^θ(a(t))`. -/
theorem remark_three_integral_solution {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ}
    (hcont : Continuous (fun s ↦ p.eulerVectorField τ (a s)))
    (hint : ∀ t : ℝ, 0 ≤ t → a t = p.inputLayer x + ∫ s in (0 : ℝ)..t, p.eulerVectorField τ (a s)) :
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    let fTime : ℝ → Fin N → ℝ := fun t ↦ p.wY *ᵥ p.eulerVectorField τ (a t)
    y 0 = softmaxOutputLayer p.wY p.bY (p.inputLayer x) ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (GameTheory.replicatorTimeField (fun _ s ↦ fTime s) (y t) t)
        (Set.Ici 0) t := by
  dsimp only
  have ha0 : a 0 = p.inputLayer x := by
    have h0 := hint 0 le_rfl
    simpa only [intervalIntegral.integral_same, add_zero] using h0
  refine ⟨by rw [ha0], fun t ↦ softmaxOutputLayer_isProbDist p.wY p.bY (a t), fun t ht ↦ ?_⟩
  have hftc : HasDerivAt (fun r ↦ p.inputLayer x + ∫ s in (0 : ℝ)..r, p.eulerVectorField τ (a s))
      (p.eulerVectorField τ (a t)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    simpa only [zero_add] using h1.const_add (p.inputLayer x)
  have hftc_within : HasDerivWithinAt a (p.eulerVectorField τ (a t)) (Set.Ici 0) t :=
    hftc.hasDerivWithinAt.congr (fun r hr ↦ hint r hr) (hint t ht)
  have hz : HasDerivWithinAt (fun r ↦ affineReadout p.wY p.bY (a r))
      (p.wY *ᵥ p.eulerVectorField τ (a t)) (Set.Ici 0) t :=
    hasDerivWithinAt_affineReadout p.wY p.bY hftc_within
  have hsm := GameTheory.hasDerivWithinAt_softmax_replicator hz
  have heq :
      GameTheory.replicatorParamField (fun v : Fin N → ℝ ↦ v)
        (p.wY *ᵥ p.eulerVectorField τ (a t)) (softmaxOutputLayer p.wY p.bY (a t)) =
      GameTheory.replicatorTimeField (fun _ s ↦ p.wY *ᵥ p.eulerVectorField τ (a s))
        (softmaxOutputLayer p.wY p.bY (a t)) t := by
    ext i
    simp only [GameTheory.replicatorParamField_apply, GameTheory.replicatorTimeField_apply]
  have hsm' :
      HasDerivWithinAt (fun r ↦ softmaxOutputLayer p.wY p.bY (a r))
        (GameTheory.replicatorParamField (fun v : Fin N → ℝ ↦ v)
          (p.wY *ᵥ p.eulerVectorField τ (a t)) (softmaxOutputLayer p.wY p.bY (a t)))
        (Set.Ici 0) t := hsm
  rwa [heq] at hsm'

/-- **Remark 4 (`lcsys.tex:426-428`)**: along any solution `a` of the RNN ODE on `[0, T]`, the
log-partition scalar `C(t) := logPartitionTraj p.wY p.bY a t` evolves according to the coupled
feedback ODE `Ċ(t) = ∑ i, y_i(t) * (p.wY *ᵥ p.eulerVectorField τ (a t))_i`. -/
theorem remark_four_logPartition_ode {M N L : ℕ} [NeZero N] {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} {x : Fin M → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a) :
    let y : ℝ → Fin N → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    let C : ℝ → ℝ := logPartitionTraj p.wY p.bY a
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt C
        (∑ i : Fin N, y t i * (p.wY *ᵥ p.eulerVectorField τ (a t)) i) (Set.Icc 0 T) t := by
  dsimp only [logPartitionTraj]
  intro t ht
  have hz : HasDerivWithinAt (fun r ↦ affineReadout p.wY p.bY (a r))
      (p.wY *ᵥ p.eulerVectorField τ (a t)) (Set.Icc 0 T) t :=
    hasDerivWithinAt_affineReadout p.wY p.bY (ha.2 t ht)
  have hpi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivWithinAt (fun r ↦ affineReadout p.wY p.bY (a r) i)
        ((p.wY *ᵥ p.eulerVectorField τ (a t)) i) (Set.Icc 0 T) t :=
    fun i _ ↦ (hasDerivWithinAt_pi.mp hz) i
  exact Finset.hasDerivWithinAt_logSumExp_comp Finset.univ_nonempty hpi

end Remarks

end Papers.arxiv_2312_03304
