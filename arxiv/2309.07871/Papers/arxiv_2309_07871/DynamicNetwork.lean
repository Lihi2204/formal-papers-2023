module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Kiran Rokade, and Francesca
   Parise, "Gradient Dynamics in Linear Quadratic Network Games with Time-Varying Connectivity
   and Population Fluctuation", arXiv:2309.07871 (v1), https://arxiv.org/abs/2309.07871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2309_07871.StaticGame
public import PaperLib.Probability.StochasticApproximation.StepSize
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.SubGaussian

/-!
# Linear Quadratic Games over Time-Varying Networks: Convergence and $\varepsilon$-Nash Guarantees

This module formalizes Section 3 (`\label{sec:dyn_net}`) of Al Taha, Rokade, and Parise
(`arXiv:2309.07871v1`), establishing almost sure convergence of diminishing-step projected gradient
dynamics over independent random network realizations $A^k$ and finite-sample high-probability
$\varepsilon$-Nash equilibrium guarantees for the expected-network equilibrium:

1. **Diminishing step-size schedule (Assumption 2, `\label{a:step_size}`)**:
   `Papers.arxiv_2309_07871.IsLQStepSizeAssump` formalizes $\tau^k > 0$, $\tau^k \to 0$,
   $\sum_{k=0}^\infty \tau^k = \infty$, and $\sum_{k=0}^\infty (\tau^k)^2 < \infty$, together with
   its bridge to `ProbabilityTheory.IsRobbinsMonroStepSize` and the harmonic schedule
   $\tau^k = 1 / (L(k+1))$ used in Section 5.
2. **Projected gradient dynamics over time-varying networks (`\label{eq:grad_for_dyn_net}`)**:
   `Papers.arxiv_2309_07871.dynNetGradDyn` defines the iteration
   $s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau^k F(s^k, A^k)]$, its coordinatewise update, strategy-set
   invariance, and reduction to `staticGradDyn` when the network and step size are constant.
3. **Almost sure convergence to the expected-network Nash equilibrium (Proposition 1,
   `\label{prop:dyn_net}`)**: `Papers.arxiv_2309_07871.tendsto_dynNetGradDyn_ae` proves that under
   Assumption 1 (for $\tilde{A} = \bar{A}$) and Assumption 2, for any $s^0 \in \mathcal{S}$, the
   iterates $s^k$ converge almost surely to the unique Nash equilibrium $\bar{s}$ of
   $\mathcal{G}(Q, \theta, \alpha, \bar{A})$.
4. **High-probability $\varepsilon$-Nash guarantee (Corollary 1, `\label{cor:epsilon_Nash}`)**:
   `Papers.arxiv_2309_07871.epsNashBound` defines
   $\varepsilon_{N,\delta} := 2 |\alpha| s_{\max}^2 \sqrt{\frac{n \ln(2 n N / \delta)}{2 N}}$, and
   `Papers.arxiv_2309_07871.epsNash_dynNet_real_le` proves via Hoeffding's inequality and a union
   bound that with probability at least $1 - \delta$, $\bar{s}$ is an $\varepsilon_{N,\delta}$-Nash
   equilibrium of the stage game $\mathcal{G}(Q, \theta, \alpha, A^k)$.

## Main declarations

* `Papers.arxiv_2309_07871.IsLQStepSizeAssump`: Assumption 2 (`\label{a:step_size}`).
* `Papers.arxiv_2309_07871.dynNetGradDyn`, `Papers.arxiv_2309_07871.dynNetGradDyn_apply`,
  `Papers.arxiv_2309_07871.dynNetGradDyn_mem`: projected gradient play over time-varying networks.
* `Papers.arxiv_2309_07871.tendsto_dynNetGradDyn_ae`: Proposition 1 (`\label{prop:dyn_net}`).
* `Papers.arxiv_2309_07871.epsNashBound`, `Papers.arxiv_2309_07871.epsNash_dynNet_real_le`:
  Corollary 1 (`\label{cor:epsilon_Nash}`).

## Source correspondence

Anchored to `ms.tex` (`arXiv:2309.07871v1`):

* `\label{a:step_size}`: `IsLQStepSizeAssump`, `isLQStepSizeAssump_def`,
  `isLQStepSizeAssump_iff`, `IsLQStepSizeAssump.isRobbinsMonroStepSize`,
  `isLQStepSizeAssump_iff_pos_and_robbinsMonro`, `isLQStepSizeAssump_one_div_mul_succ`.
* `\label{eq:grad_for_dyn_net}`: `dynNetGradDyn`, `dynNetGradDyn_def`, `dynNetGradDyn_zero`,
  `dynNetGradDyn_succ`, `dynNetGradDyn_apply`, `dynNetGradDyn_mem`,
  `dynNetGradDyn_eq_staticGradDyn`.
* `\label{prop:dyn_net}`: `tendsto_dynNetGradDyn_ae` (via the shared Robbins–Siegmund helper
  `ae_tendsto_of_perturbed_hilbertProjection_stepSize`).
* `\label{cor:epsilon_Nash}`: `epsNashBound`, `epsNashBound_nonneg`,
  `measureReal_epsNash_ge_of_entrywise_indep`, `epsNash_dynNet_real_le`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix Kronecker NNReal ENNReal InnerProductSpace Matrix.Norms.L2Operator
  ProbabilityTheory

namespace Papers.arxiv_2309_07871

/-! ### 1. Diminishing Step-Size Assumption (Assumption 2) -/

/-- Assumption 2 (`\label{a:step_size}`): the step-size sequence $\{\tau^k\}_{k \ge 0}$ satisfies
$\tau^k > 0$, $\tau^k \to 0$, $\sum_{k=0}^\infty \tau^k = \infty$, and
$\sum_{k=0}^\infty (\tau^k)^2 < \infty$. -/
def IsLQStepSizeAssump (τ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < τ k) ∧ Tendsto τ atTop (𝓝 0) ∧ ¬ Summable τ ∧ Summable (fun k ↦ τ k ^ 2)

/-- Definitional expansion of `IsLQStepSizeAssump`. -/
theorem isLQStepSizeAssump_def (τ : ℕ → ℝ) :
    IsLQStepSizeAssump τ =
      ((∀ k, 0 < τ k) ∧ Tendsto τ atTop (𝓝 0) ∧ ¬ Summable τ ∧ Summable (fun k ↦ τ k ^ 2)) :=
  rfl

/-- Logical characterization of `IsLQStepSizeAssump`. -/
@[grind =]
theorem isLQStepSizeAssump_iff {τ : ℕ → ℝ} :
    IsLQStepSizeAssump τ ↔
      (∀ k, 0 < τ k) ∧ Tendsto τ atTop (𝓝 0) ∧ ¬ Summable τ ∧ Summable (fun k ↦ τ k ^ 2) :=
  Iff.rfl

/-- Every step size satisfying `IsLQStepSizeAssump` is strictly positive. -/
theorem IsLQStepSizeAssump.pos {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) (k : ℕ) :
    0 < τ k :=
  hτ.1 k

/-- Every step size satisfying `IsLQStepSizeAssump` is nonnegative. -/
theorem IsLQStepSizeAssump.nonneg {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) (k : ℕ) :
    0 ≤ τ k :=
  (hτ.1 k).le

/-- Every step-size sequence satisfying `IsLQStepSizeAssump` converges to `0`. -/
theorem IsLQStepSizeAssump.tendsto_zero {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) :
    Tendsto τ atTop (𝓝 0) :=
  hτ.2.1

/-- Every step-size sequence satisfying `IsLQStepSizeAssump` has divergent series. -/
theorem IsLQStepSizeAssump.not_summable {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) :
    ¬ Summable τ :=
  hτ.2.2.1

/-- Every step-size sequence satisfying `IsLQStepSizeAssump` is square-summable. -/
theorem IsLQStepSizeAssump.summable_sq {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) :
    Summable (fun k ↦ τ k ^ 2) :=
  hτ.2.2.2

/-- Every step-size sequence satisfying `IsLQStepSizeAssump` is a
`ProbabilityTheory.IsRobbinsMonroStepSize`. -/
theorem IsLQStepSizeAssump.isRobbinsMonroStepSize {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ) :
    ProbabilityTheory.IsRobbinsMonroStepSize τ :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr ⟨hτ.nonneg, hτ.not_summable, hτ.summable_sq⟩

/-- `IsLQStepSizeAssump τ` is equivalent to strict positivity together with
`ProbabilityTheory.IsRobbinsMonroStepSize τ`. -/
theorem isLQStepSizeAssump_iff_pos_and_robbinsMonro {τ : ℕ → ℝ} :
    IsLQStepSizeAssump τ ↔
      (∀ k, 0 < τ k) ∧ ProbabilityTheory.IsRobbinsMonroStepSize τ := by
  refine ⟨fun h ↦ ⟨h.1, h.isRobbinsMonroStepSize⟩, fun ⟨hpos, hrm⟩ ↦ ?_⟩
  exact ⟨hpos, hrm.tendsto_zero, hrm.not_summable, hrm.summable_sq⟩

/-- The Section 5 harmonic step-size schedule $\tau^k = \frac{1}{L (k + 1)}$ ($L > 0$) satisfies
`IsLQStepSizeAssump`. -/
theorem isLQStepSizeAssump_one_div_mul_succ {L : ℝ} (hL : 0 < L) :
    IsLQStepSizeAssump (fun k : ℕ ↦ 1 / (L * ((k : ℝ) + 1))) := by
  have heq : (fun k : ℕ ↦ 1 / (L * ((k : ℝ) + 1))) =
      fun k : ℕ ↦ L⁻¹ * (1 / ((k : ℝ) + 1)) := by
    ext k
    field_simp [hL.ne']
  have hrm : ProbabilityTheory.IsRobbinsMonroStepSize (fun k : ℕ ↦ 1 / (L * ((k : ℝ) + 1))) := by
    rw [heq]
    exact ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.const_mul (inv_pos.mpr hL)
  rw [isLQStepSizeAssump_iff_pos_and_robbinsMonro]
  exact ⟨fun k ↦ by positivity, hrm⟩

/-! ### 2. Projected Gradient Dynamics over Time-Varying Networks -/

/-- Projected gradient dynamics $s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau^k F(s^k, A^k)]$ over a
time-varying sequence of network matrices $\{A^k\}_{k \ge 0}$ (`\label{eq:grad_for_dyn_net}`). -/
noncomputable def dynNetGradDyn {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) :
    ℕ → NetworkStrategy N n
  | 0 => s₀
  | k + 1 =>
    let sk := dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k
    GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv)
      (sk - τ k • gameJacobian Q θ α (A k) sk)

/-- Definitional expansion of `dynNetGradDyn`. -/
theorem dynNetGradDyn_def {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k =
      match k with
      | 0 => s₀
      | m + 1 =>
        let sm := dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ m
        GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (sm - τ m • gameJacobian Q θ α (A m) sm) := by
  cases k <;> rfl

/-- Initial value `dynNetGradDyn ... 0 = s₀`. -/
@[simp, grind =]
theorem dynNetGradDyn_zero {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) :
    dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ 0 = s₀ :=
  rfl

/-- One-step recursion for `dynNetGradDyn`. -/
@[simp, grind =]
theorem dynNetGradDyn_succ {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ (k + 1) =
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv)
        (dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k -
          τ k • gameJacobian Q θ α (A k)
            (dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k)) :=
  rfl

/-- Coordinatewise update formula for `dynNetGradDyn`. -/
theorem dynNetGradDyn_apply {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) (i : Fin N) :
    dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ (k + 1) i =
      GameTheory.hilbertProjection (S i) (hne i) (hcomp i) (hconv i)
        (dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k i -
          τ k • ((Q i).toEuclideanLin (dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k i) -
            θ i - (α / (N : ℝ)) • ∑ j : Fin N,
              A k i j • dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k j)) := by
  rw [dynNetGradDyn_succ, hilbertProjection_piLpStrategySet_apply]
  rfl

/-- Every iterate $s^k$ of `dynNetGradDyn` starting in $\mathcal{S}$ remains in $\mathcal{S}$. -/
theorem dynNetGradDyn_mem {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) {s₀ : NetworkStrategy N n}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) (k : ℕ) :
    dynNetGradDyn Q θ α A S hne hcomp hconv τ s₀ k ∈ GameTheory.piLpStrategySet S := by
  cases k with
  | zero => exact hs₀
  | succ m =>
    rw [dynNetGradDyn_succ]
    exact GameTheory.hilbertProjection_mem _ _ _ _ _

/-- When the network matrix and step size are constant, `dynNetGradDyn` reduces to `staticGradDyn`.
-/
theorem dynNetGradDyn_eq_staticGradDyn {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    dynNetGradDyn Q θ α (fun _ ↦ Atilde) S hne hcomp hconv (fun _ ↦ τ) s₀ k =
      staticGradDyn Q θ α Atilde S hne hcomp hconv τ s₀ k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [dynNetGradDyn_succ, staticGradDyn_succ, ih]

/-! ### 3. Shared Analytic and Probabilistic Infrastructure -/

/-- Joint continuity of `(M, s) ↦ gameJacobian Q θ α M s` on `Matrix (Fin N) (Fin N) ℝ ×
NetworkStrategy N n`. -/
theorem continuous_gameJacobian_uncurry {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦
      gameJacobian Q θ α p.1 p.2) := by
  have heq : (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦
      gameJacobian Q θ α p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i : Fin N ↦
        (Q i).toEuclideanLin (p.2 i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, p.1 i j • p.2 j := by
    ext ⟨M, s⟩ i
    rw [gameJacobian_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hs_coord : ∀ j : Fin N,
      Continuous (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦ p.2 j) :=
    fun j ↦ (PiLp.continuous_apply 2
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) j).comp continuous_snd
  have hQ_cont : Continuous (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦
      (Q i).toEuclideanLin (p.2 i)) :=
    (Q i).toEuclideanLin.toContinuousLinearMap.continuous.comp (hs_coord i)
  have hterm : ∀ j : Fin N,
      Continuous (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦ p.1 i j • p.2 j) :=
    fun j ↦ (((continuous_apply j).comp (continuous_apply i)).comp continuous_fst).smul
      (hs_coord j)
  have hsum_set : ∀ s : Finset (Fin N),
      Continuous (fun p : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦
        ∑ j ∈ s, p.1 i j • p.2 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous
        (fun _ : Matrix (Fin N) (Fin N) ℝ × NetworkStrategy N n ↦ (0 : EuclideanSpace ℝ (Fin n))))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact (hQ_cont.sub continuous_const).sub ((hsum_set Finset.univ).const_smul (α / (N : ℝ)))

/-- Orthogonal projection onto `piLpStrategySet S` is Borel measurable. -/
theorem measurable_hilbertProjection_piLp {N n : ℕ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) :
    Measurable (GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv)) :=
  (GameTheory.continuous_hilbertProjection _ _ _ _).measurable

/-- Coordinate evaluation `s ↦ s i` on `NetworkStrategy N n` is Borel measurable. -/
theorem measurable_networkStrategy_apply {N n : ℕ} (i : Fin N) :
    Measurable (fun s : NetworkStrategy N n ↦ s i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i).measurable

/-- `ℱ`-measurability of `ω ↦ gameJacobian Q θ α (M ω) (s ω)` without product `MeasurableSpace`
synthesis. -/
theorem measurable_gameJacobian_comp {N n : ℕ} {Ω : Type*} {ℱ : MeasurableSpace Ω}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {M : Ω → Matrix (Fin N) (Fin N) ℝ} {s : Ω → NetworkStrategy N n}
    (hM : ∀ i j, Measurable[ℱ] (fun ω ↦ M ω i j)) (hs : Measurable[ℱ] s) :
    Measurable[ℱ] (fun ω ↦ gameJacobian Q θ α (M ω) (s ω)) := by
  have heq : (fun ω ↦ gameJacobian Q θ α (M ω) (s ω)) =
      fun ω ↦ WithLp.toLp 2 fun i : Fin N ↦
        (Q i).toEuclideanLin (s ω i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, M ω i j • s ω j := by
    ext ω i
    rw [gameJacobian_apply]
  rw [heq]
  refine (WithLp.measurable_toLp 2 (∀ _ : Fin N, EuclideanSpace ℝ (Fin n))).comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  have hs_coord : ∀ j : Fin N, Measurable[ℱ] (fun ω ↦ s ω j) :=
    fun j ↦ (measurable_networkStrategy_apply j).comp hs
  have hQ_meas : Measurable[ℱ] (fun ω ↦ (Q i).toEuclideanLin (s ω i)) :=
    (Q i).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp (hs_coord i)
  have hterm : ∀ j : Fin N, Measurable[ℱ] (fun ω ↦ M ω i j • s ω j) :=
    fun j ↦ (hM i j).smul (hs_coord j)
  have hsum_set : ∀ t : Finset (Fin N),
      Measurable[ℱ] (fun ω ↦ ∑ j ∈ t, M ω i j • s ω j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp [measurable_const]
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact (hQ_meas.sub measurable_const).sub ((hsum_set Finset.univ).const_smul (α / (N : ℝ)))

/-- Uniform Euclidean norm bound `‖s‖ ≤ √N * s_max` for any profile `s` in `piLpStrategySet S`. -/
theorem norm_le_sqrt_mul_strategyMaxNorm {N n : ℕ} [NeZero N]
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) {s : NetworkStrategy N n}
    (hs : s ∈ GameTheory.piLpStrategySet S) :
    ‖s‖ ≤ Real.sqrt (N : ℝ) * strategyMaxNorm Sbar := by
  have hsmax : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
  have hsq : ‖s‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * strategyMaxNorm Sbar) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N, ‖s i‖ ^ 2
        ≤ ∑ _i : Fin N, strategyMaxNorm Sbar ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hS.norm_le_strategyMaxNorm (hs i)) 2
      _ = (N : ℝ) * strategyMaxNorm Sbar ^ 2 := by
          simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Deterministic one-step squared-distance inequality for a perturbed projected gradient step
$s' = \Pi_{\mathcal{S}}[s - \tau (F(s, \hat{A}) + w)]$ around a Nash equilibrium $\bar{s}$ of
$\mathcal{G}(Q, \theta, \alpha, \hat{A})$. -/
theorem norm_sq_hilbertProjection_sub_fixed_le {N n : ℕ} [NeZero N] [NeZero n]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Ahat : Matrix (Fin N) (Fin N) ℝ} (hQ_pos : ∀ i, (Q i).PosDef)
    (hAhat_diag : ∀ i, Ahat i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar)
    {τ : ℝ} (hτ : 0 < τ) {sbar : NetworkStrategy N n}
    (hsbar : IsLQNashEquilibrium Q θ α Ahat S sbar)
    (s w : NetworkStrategy N n) :
    ‖GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet fun i ↦ (hS.1 i).1)
        (GameTheory.isComplete_piLpStrategySet fun i ↦ (hS.1 i).2.2.isClosed)
        (GameTheory.convex_piLpStrategySet fun i ↦ (hS.1 i).2.1)
        (s - τ • (gameJacobian Q θ α Ahat s + w)) - sbar‖ ^ 2 ≤
      (1 + τ ^ 2 * lipschitzConstF Q α Ahat (fun i ↦ (hQ_pos i).1) ^ 2) * ‖s - sbar‖ ^ 2 -
        2 * strongMonoConstF Q α Ahat (fun i ↦ (hQ_pos i).1) * τ * ‖s - sbar‖ ^ 2 -
        2 * τ * inner ℝ ((s - sbar) -
          τ • (gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar)) w +
        τ ^ 2 * ‖w‖ ^ 2 := by
  let hne := fun i ↦ (hS.1 i).1
  let hcomp := fun i ↦ (hS.1 i).2.2.isComplete
  let hconv := fun i ↦ (hS.1 i).2.1
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  have hsbar_fix :
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet hne)
        (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
        (GameTheory.convex_piLpStrategySet hconv)
        (sbar - τ • gameJacobian Q θ α Ahat sbar) = sbar :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq _ _ _ hτ).mp
      ((isLQNashEquilibrium_iff_vi θ α hQ_pos hAhat_diag hS sbar).mp hsbar)
  let u := (s - sbar) - τ • (gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar)
  have hproj :
      ‖GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (s - τ • (gameJacobian Q θ α Ahat s + w)) - sbar‖ ≤ ‖u - τ • w‖ := by
    conv_lhs => rw [← hsbar_fix]
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection (GameTheory.piLpStrategySet S)
      (GameTheory.nonempty_piLpStrategySet hne)
      (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
      (GameTheory.convex_piLpStrategySet hconv)).dist_le_mul
      (s - τ • (gameJacobian Q θ α Ahat s + w)) (sbar - τ • gameJacobian Q θ α Ahat sbar)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    have hrew : (s - τ • (gameJacobian Q θ α Ahat s + w)) -
        (sbar - τ • gameJacobian Q θ α Ahat sbar) = u - τ • w := by
      dsimp only [u]
      rw [smul_add, smul_sub]
      abel
    rwa [hrew] at h1
  have hproj_sq :
      ‖GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (s - τ • (gameJacobian Q θ α Ahat s + w)) - sbar‖ ^ 2 ≤ ‖u - τ • w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have huw_sq : ‖u - τ • w‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * τ * inner ℝ u w + τ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow,
      real_inner_smul_right]
    ring
  have hu_sq : ‖u‖ ^ 2 =
      ‖s - sbar‖ ^ 2 -
        2 * τ * inner ℝ (gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar) (s - sbar) +
        τ ^ 2 * ‖gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar‖ ^ 2 := by
    dsimp only [u]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow,
      real_inner_smul_right, real_inner_comm (s - sbar)]
    ring
  have hstrong := isStronglyMonotoneOperatorOn_gameJacobian θ α Ahat hQ_herm s trivial sbar trivial
  have hlip := norm_gameJacobian_sub_le θ α Ahat hQ_pos s sbar
  have hlip_sq : ‖gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar‖ ^ 2 ≤
      lipschitzConstF Q α Ahat hQ_herm ^ 2 * ‖s - sbar‖ ^ 2 := by
    calc ‖gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar‖ ^ 2
        ≤ (lipschitzConstF Q α Ahat hQ_herm * ‖s - sbar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = lipschitzConstF Q α Ahat hQ_herm ^ 2 * ‖s - sbar‖ ^ 2 := by ring
  have hmono_mul : 2 * τ * (strongMonoConstF Q α Ahat hQ_herm * ‖s - sbar‖ ^ 2) ≤
      2 * τ * inner ℝ (gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar) (s - sbar) :=
    mul_le_mul_of_nonneg_left hstrong (by positivity)
  have hlip_mul : τ ^ 2 * ‖gameJacobian Q θ α Ahat s - gameJacobian Q θ α Ahat sbar‖ ^ 2 ≤
      τ ^ 2 * (lipschitzConstF Q α Ahat hQ_herm ^ 2 * ‖s - sbar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg τ)
  calc ‖GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (s - τ • (gameJacobian Q θ α Ahat s + w)) - sbar‖ ^ 2
      ≤ ‖u - τ • w‖ ^ 2 := hproj_sq
    _ = ‖u‖ ^ 2 - 2 * τ * inner ℝ u w + τ ^ 2 * ‖w‖ ^ 2 := huw_sq
    _ ≤ (1 + τ ^ 2 * lipschitzConstF Q α Ahat hQ_herm ^ 2) * ‖s - sbar‖ ^ 2 -
          2 * strongMonoConstF Q α Ahat hQ_herm * τ * ‖s - sbar‖ ^ 2 -
          2 * τ * inner ℝ u w + τ ^ 2 * ‖w‖ ^ 2 := by
        linarith [hu_sq, hmono_mul, hlip_mul]

/-- Robbins–Siegmund extinction lemma for step-size-scaled dissipation: if $(V_k)$ forms an
almost-supermartingale with $\beta_k = c_1 (\tau^k)^2$, $D_k = c_2 \tau^k V_k$ ($c_2 > 0$), and
$\xi_k = c_3 (\tau^k)^2$ for a Robbins–Monro schedule $\tau$, then $V_k \to 0$ almost surely. -/
theorem ae_tendsto_zero_of_isAlmostSupermartingale_stepSize
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {V : ℕ → Ω → ℝ} {τ : ℕ → ℝ}
    (hτ : ProbabilityTheory.IsRobbinsMonroStepSize τ)
    {c₁ c₂ c₃ : ℝ} (hc₂ : 0 < c₂)
    (hasm : MeasureTheory.IsAlmostSupermartingale V
      (fun k _ ↦ c₁ * τ k ^ 2) (fun k ω ↦ c₂ * τ k * V k ω) (fun k _ ↦ c₃ * τ k ^ 2) ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ V k ω) atTop (𝓝 0) := by
  have hβ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ c₁ * τ k ^ 2) :=
    Eventually.of_forall fun _ ↦ hτ.summable_sq.mul_left c₁
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ c₃ * τ k ^ 2) :=
    Eventually.of_forall fun _ ↦ hτ.summable_sq.mul_left c₃
  obtain ⟨hD_ae, hV_ae⟩ := hasm.ae_summable_and_exists_tendsto hβ_sum hξ_sum
  filter_upwards [hD_ae, hV_ae] with ω hD_sum ⟨v, hv_nonneg, hv_tendsto⟩
  rcases eq_or_lt_of_le hv_nonneg with rfl | hv_pos
  · exact hv_tendsto
  · exfalso
    have hev : ∀ᶠ k in atTop, v / 2 < V k ω :=
      hv_tendsto.eventually (lt_mem_nhds (half_lt_self hv_pos))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have hD_shift : Summable (fun m : ℕ ↦ c₂ * τ (m + K) * V (m + K) ω) :=
      (summable_nat_add_iff K).mpr hD_sum
    have hτ_shift : Summable (fun m : ℕ ↦ (c₂ * (v / 2)) * τ (m + K)) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (by positivity) (hτ.nonneg (m + K))) (fun m ↦ ?_) hD_shift
      have hmK : v / 2 ≤ V (m + K) ω := (hK (m + K) (Nat.le_add_left K m)).le
      calc (c₂ * (v / 2)) * τ (m + K)
          = c₂ * τ (m + K) * (v / 2) := by ring
        _ ≤ c₂ * τ (m + K) * V (m + K) ω :=
          mul_le_mul_of_nonneg_left hmK (mul_nonneg hc₂.le (hτ.nonneg (m + K)))
    have hτ_shift' : Summable (fun m : ℕ ↦ τ (m + K)) := by
      have hpos : 0 < c₂ * (v / 2) := by positivity
      exact (hτ_shift.mul_left (c₂ * (v / 2))⁻¹).congr
        fun m ↦ inv_mul_cancel_left₀ hpos.ne' (τ (m + K))
    exact hτ.not_summable ((summable_nat_add_iff K).mp hτ_shift')

/-! ### 4. Proposition 1: Almost Sure Convergence over Time-Varying Networks -/

/-- Natural filtration $\mathcal{F}_k = \bigsqcup_{m < k} \sigma(X_m)$ generated by past samples. -/
def natSampleFiltration {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    (X : ℕ → Ω → β) (hX : ∀ k, Measurable (X k)) : MeasureTheory.Filtration ℕ mΩ where
  seq k := ⨆ (m : ℕ) (_ : m < k), MeasurableSpace.comap (X m) inferInstance
  mono' _ _ hk := iSup₂_mono' fun m hm ↦ ⟨m, lt_of_lt_of_le hm hk, le_rfl⟩
  le' _ := iSup₂_le fun m _ ↦ (hX m).comap_le

/-- `X k` is measurable with respect to `natSampleFiltration X hX (k + 1)`. -/
theorem le_natSampleFiltration_succ {Ω β : Type*} {_mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] (X : ℕ → Ω → β) (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    MeasurableSpace.comap (X k) inferInstance ≤ natSampleFiltration X hX (k + 1) :=
  le_iSup₂ (f := fun m (_ : m < k + 1) ↦ MeasurableSpace.comap (X m) inferInstance)
    k (Nat.lt_succ_self k)

/-- For mutually independent samples `X`, `X k` is independent of `natSampleFiltration X hX k`.
-/
theorem indep_comap_natSampleFiltration {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {μ : Measure Ω} (X : ℕ → Ω → β) (hX : ∀ k, Measurable (X k))
    (h_indep : ProbabilityTheory.iIndepFun X μ) (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (X k) inferInstance)
      (natSampleFiltration X hX k) μ := by
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (m := fun m ↦ MeasurableSpace.comap (X m) inferInstance)
    (fun m ↦ (hX m).comap_le) h_indep
    (S := {k}) (T := {m : ℕ | m < k}) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
  have hS : (⨆ m ∈ ({k} : Set ℕ), MeasurableSpace.comap (X m) inferInstance) =
      MeasurableSpace.comap (X k) inferInstance := by
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  rwa [hS] at hind

/-- Squared norm distance `ω ↦ ‖s ω - sbar‖ ^ 2` is `ℱ`-measurable when `s` is `ℱ`-measurable.
-/
theorem measurable_norm_sub_sq_networkStrategy {N n : ℕ} {Ω : Type*}
    {ℱ : MeasurableSpace Ω} {s : Ω → NetworkStrategy N n} (hs : Measurable[ℱ] s)
    (sbar : NetworkStrategy N n) :
    Measurable[ℱ] (fun ω ↦ ‖s ω - sbar‖ ^ 2) :=
  ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp hs

/-- Conditional expectation of a product `inner ℝ (u ω) (v ω) * Z ω` vanishes when `u, v` are
`ℱ`-measurable and bounded, and `Z` is `𝒢`-measurable, integrable, mean-zero, and independent
of `ℱ`. -/
theorem condExp_inner_mul_eq_zero {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) (h𝒢 : 𝒢 ≤ mΩ)
    (hindep : ProbabilityTheory.Indep 𝒢 ℱ μ)
    {u v : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → ℝ}
    (hu : Measurable[ℱ] u) (hv : Measurable[ℱ] v)
    {Bu Bv : ℝ} (hBu_nonneg : 0 ≤ Bu) (hBu : ∀ ω, ‖u ω‖ ≤ Bu) (hBv : ∀ ω, ‖v ω‖ ≤ Bv)
    (hZ_meas : Measurable[𝒢] Z) (hZ_int : Integrable Z μ) (hZ_mean : ∫ ω, Z ω ∂μ = 0) :
    Integrable (fun ω ↦ inner ℝ (u ω) (v ω) * Z ω) μ ∧
      μ[fun ω ↦ inner ℝ (u ω) (v ω) * Z ω | ℱ] =ᵐ[μ] 0 := by
  have hcoord : ∀ l : Fin n, Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp l) :=
    fun l ↦ (continuous_apply l).measurable.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  have hg_meas : Measurable[ℱ] (fun ω ↦ inner ℝ (u ω) (v ω)) := by
    have heq : (fun ω ↦ inner ℝ (u ω) (v ω)) =
        fun ω ↦ ∑ l : Fin n, (v ω).ofLp l * (u ω).ofLp l := by
      ext ω
      rw [PiLp.inner_apply]
      rfl
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((hcoord l).comp hv).mul ((hcoord l).comp hu)
  have hint : Integrable (fun ω ↦ inner ℝ (u ω) (v ω) * Z ω) μ := by
    refine hZ_int.bdd_mul (c := Bu * Bv) ((hg_meas.mono hℱ le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hBu ω) (hBv ω) (norm_nonneg _) hBu_nonneg)
  refine ⟨hint, ?_⟩
  have hfn : (fun ω ↦ inner ℝ (u ω) (v ω) * Z ω) = (fun ω ↦ inner ℝ (u ω) (v ω)) * Z := rfl
  rw [hfn]
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable
    (hfn ▸ hint) hZ_int
  have hind := condExp_indep_eq h𝒢 hℱ hZ_meas.stronglyMeasurable hindep
  filter_upwards [hpull, hind] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, hZ_mean, mul_zero]
  rfl

/-- Finite sums of integrable real random variables with vanishing conditional expectation are
integrable with vanishing conditional expectation. -/
theorem integrable_and_condExp_sum_zero {ι : Type*} [Fintype ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : MeasurableSpace Ω} (f : ι → Ω → ℝ)
    (hf : ∀ i : ι, Integrable (f i) μ ∧ μ[f i | ℱ] =ᵐ[μ] 0) :
    Integrable (fun ω ↦ ∑ i : ι, f i ω) μ ∧
      μ[fun ω ↦ ∑ i : ι, f i ω | ℱ] =ᵐ[μ] 0 := by
  classical
  have hint_set : ∀ t : Finset ι, Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).1.add ih
  refine ⟨hint_set Finset.univ, ?_⟩
  have hfn : (fun ω ↦ ∑ i : ι, f i ω) = ∑ i : ι, f i := by
    ext ω
    simp
  rw [hfn]
  have hsum := condExp_finsetSum (s := (Finset.univ : Finset ι)) (fun i _ ↦ (hf i).1) ℱ
  filter_upwards [hsum, ae_all_iff.mpr fun i ↦ (hf i).2] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ h2 i

/-- Shared Robbins–Siegmund convergence theorem for perturbed projected gradient iterations
$s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau^k (F(s^k, \hat{A}) + w^k)]$ under diminishing step sizes.
-/
theorem ae_tendsto_of_perturbed_hilbertProjection_stepSize {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {Ahat : Matrix (Fin N) (Fin N) ℝ} (hAhat_diag : ∀ i, Ahat i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Ahat (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ)
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {s w : ℕ → Ω → NetworkStrategy N n}
    {sbar : NetworkStrategy N n} (hsbar : IsLQNashEquilibrium Q θ α Ahat S sbar)
    (hs_meas : ∀ k, Measurable[ℱ k] (s k))
    (hs_mem : ∀ k ω, s k ω ∈ GameTheory.piLpStrategySet S)
    (hstep : ∀ k, ∀ᵐ ω ∂μ, s (k + 1) ω =
      GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
        (GameTheory.nonempty_piLpStrategySet fun i ↦ (hAssump.1.1 i).1)
        (GameTheory.isComplete_piLpStrategySet fun i ↦ (hAssump.1.1 i).2.2.isClosed)
        (GameTheory.convex_piLpStrategySet fun i ↦ (hAssump.1.1 i).2.1)
        (s k ω - τ k • (gameJacobian Q θ α Ahat (s k ω) + w k ω)))
    {C : ℝ} (hC : 0 ≤ C) (hw_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖w k ω‖ ^ 2 ≤ C)
    (hw_int : ∀ k, Integrable (fun ω ↦ inner ℝ ((s k ω - sbar) -
      τ k • (gameJacobian Q θ α Ahat (s k ω) - gameJacobian Q θ α Ahat sbar)) (w k ω)) μ)
    (hw_cond : ∀ k, μ[fun ω ↦ inner ℝ ((s k ω - sbar) -
      τ k • (gameJacobian Q θ α Ahat (s k ω) - gameJacobian Q θ α Ahat sbar)) (w k ω) | ℱ k]
      =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ s k ω) atTop (𝓝 sbar) := by
  let hS := hAssump.1
  let sMax := strategyMaxNorm Sbar
  have hsMax_nonneg : 0 ≤ sMax := hS.strategyMaxNorm_nonneg
  have hQ_herm : ∀ i, (Q i).IsHermitian := fun i ↦ (hQ_pos i).1
  let V : ℕ → Ω → ℝ := fun k ω ↦ ‖s k ω - sbar‖ ^ 2
  have hV_meas : ∀ k, Measurable[ℱ k] (V k) := fun k ↦
    measurable_norm_sub_sq_networkStrategy (hs_meas k) sbar
  have hV_nonneg : ∀ k ω, 0 ≤ V k ω := fun _ _ ↦ sq_nonneg _
  have hV_int : ∀ k, Integrable (V k) μ := by
    intro k
    refine Integrable.of_bound ((hV_meas k).mono (ℱ.le k) le_rfl).aestronglyMeasurable
      ((2 * (Real.sqrt (N : ℝ) * sMax)) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hV_nonneg k ω)]
    have hnorm : ‖s k ω - sbar‖ ≤ 2 * (Real.sqrt (N : ℝ) * sMax) := by
      calc ‖s k ω - sbar‖
          ≤ ‖s k ω‖ + ‖sbar‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (N : ℝ) * sMax + Real.sqrt (N : ℝ) * sMax :=
            add_le_add (norm_le_sqrt_mul_strategyMaxNorm hS (hs_mem k ω))
              (norm_le_sqrt_mul_strategyMaxNorm hS hsbar.1)
        _ = 2 * (Real.sqrt (N : ℝ) * sMax) := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  let L := lipschitzConstF Q α Ahat hQ_herm
  let μ_str := strongMonoConstF Q α Ahat hQ_herm
  have hμ_pos : 0 < μ_str := strongMonoConstF_pos_iff.mpr hAssump.2
  let β_proc : ℕ → Ω → ℝ := fun k _ ↦ L ^ 2 * τ k ^ 2
  let D_proc : ℕ → Ω → ℝ := fun k ω ↦ 2 * μ_str * τ k * V k ω
  let ξ_proc : ℕ → Ω → ℝ := fun k _ ↦ C * τ k ^ 2
  have hasm : MeasureTheory.IsAlmostSupermartingale V β_proc D_proc ξ_proc ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨fun k ↦ (hV_meas k).stronglyMeasurable,
      fun _ ↦ stronglyMeasurable_const,
      fun k ↦ ((hV_meas k).const_mul (2 * μ_str * τ k)).stronglyMeasurable,
      fun _ ↦ stronglyMeasurable_const,
      hV_int,
      fun k ↦ Eventually.of_forall (hV_nonneg k),
      fun k ↦ Eventually.of_forall fun _ ↦ by positivity,
      fun k ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hμ_pos.le) (hτ.nonneg k))
          (hV_nonneg k ω),
      fun k ↦ Eventually.of_forall fun _ ↦ mul_nonneg hC (sq_nonneg _),
      fun k ↦ ?_⟩
    let u_inner : Ω → ℝ := fun ω ↦ inner ℝ ((s k ω - sbar) -
      τ k • (gameJacobian Q θ α Ahat (s k ω) - gameJacobian Q θ α Ahat sbar)) (w k ω)
    let g₁ : Ω → ℝ := fun ω ↦ (1 + β_proc k ω) * V k ω - D_proc k ω + ξ_proc k ω
    let g₂ : Ω → ℝ := fun ω ↦ (-2 * τ k) * u_inner ω
    have hg₁_meas : Measurable[ℱ k] g₁ :=
      (((hV_meas k).const_mul (1 + L ^ 2 * τ k ^ 2)).sub
        ((hV_meas k).const_mul (2 * μ_str * τ k))).add measurable_const
    have hg₁_int : Integrable g₁ μ :=
      (((hV_int k).const_mul (1 + L ^ 2 * τ k ^ 2)).sub
        ((hV_int k).const_mul (2 * μ_str * τ k))).add (integrable_const (C * τ k ^ 2))
    have hg₂_int : Integrable g₂ μ := (hw_int k).const_mul _
    have hV_le : V (k + 1) ≤ᵐ[μ] g₁ + g₂ := by
      filter_upwards [hw_bdd k, hstep k] with ω hw_le hstep_ω
      have hstep_ineq := norm_sq_hilbertProjection_sub_fixed_le θ α hQ_pos hAhat_diag hS
        (hτ.pos k) hsbar (s k ω) (w k ω)
      have hξ_le : τ k ^ 2 * ‖w k ω‖ ^ 2 ≤ C * τ k ^ 2 := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hw_le (sq_nonneg (τ k))
      simp only [Pi.add_apply, g₁, g₂, V, β_proc, D_proc, u_inner, L, μ_str]
      rw [hstep_ω]
      linarith
    have hg₁_cond : μ[g₁ | ℱ k] = g₁ :=
      condExp_of_stronglyMeasurable (ℱ.le k) hg₁_meas.stronglyMeasurable hg₁_int
    have hg₂_cond : μ[g₂ | ℱ k] =ᵐ[μ] 0 := by
      have heq : g₂ = fun ω ↦ (-2 * τ k) • u_inner ω := rfl
      rw [heq]
      refine (condExp_smul (-2 * τ k) _ (ℱ k)).trans ?_
      filter_upwards [hw_cond k] with ω hω
      change (-2 * τ k) * μ[u_inner | ℱ k] ω = 0
      rw [hω, Pi.zero_apply, mul_zero]
    refine (condExp_mono (hV_int (k + 1)) (hg₁_int.add hg₂_int) hV_le).trans ?_
    refine ((condExp_add hg₁_int hg₂_int (ℱ k)).trans ?_).le
    filter_upwards [hg₂_cond] with ω hω
    change μ[g₁ | ℱ k] ω + μ[g₂ | ℱ k] ω = g₁ ω
    rw [hg₁_cond, hω, Pi.zero_apply, add_zero]
  have hV_zero := ae_tendsto_zero_of_isAlmostSupermartingale_stepSize hτ.isRobbinsMonroStepSize
    (by positivity : 0 < 2 * μ_str) hasm
  filter_upwards [hV_zero] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun k ↦ √(V k ω)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hω
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma measurable_dynNetGradDyn {N n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} (hA_meas : ∀ k, Measurable (A k))
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsComplete (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (τ : ℕ → ℝ) (s₀ : NetworkStrategy N n) (k : ℕ) :
    Measurable[natSampleFiltration A hA_meas k]
      (fun ω ↦ dynNetGradDyn Q θ α (fun m ↦ A m ω) S hne hcomp hconv τ s₀ k) := by
  let ℱ := natSampleFiltration A hA_meas
  induction k with
  | zero =>
    have h0 : (fun ω ↦ dynNetGradDyn Q θ α (fun m ↦ A m ω) S hne hcomp hconv τ s₀ 0) =
        fun _ ↦ s₀ := funext fun ω ↦ dynNetGradDyn_zero _ _ _ _ _ _ _ _ _ _
    rw [h0]
    exact measurable_const
  | succ m ih =>
    have hAm : Measurable[ℱ (m + 1)] (A m) :=
      (comap_measurable (A m)).mono (le_natSampleFiltration_succ A hA_meas m) le_rfl
    have hAm_entry : ∀ i j, Measurable[ℱ (m + 1)] (fun ω ↦ A m ω i j) :=
      fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hAm)
    have hsm : Measurable[ℱ (m + 1)]
        (fun ω ↦ dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m) :=
      ih.mono (ℱ.mono m.le_succ) le_rfl
    have hF : Measurable[ℱ (m + 1)] (fun ω ↦ gameJacobian Q θ α (A m ω)
        (dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m)) :=
      measurable_gameJacobian_comp Q θ α hAm_entry hsm
    have harg : Measurable[ℱ (m + 1)] (fun ω ↦
        dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m -
          τ m • gameJacobian Q θ α (A m ω)
            (dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m)) :=
      hsm.sub (hF.const_smul (τ m))
    have hsucc : (fun ω ↦ dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ (m + 1)) =
        fun ω ↦ GameTheory.hilbertProjection (GameTheory.piLpStrategySet S)
          (GameTheory.nonempty_piLpStrategySet hne)
          (GameTheory.isComplete_piLpStrategySet fun j ↦ (hcomp j).isClosed)
          (GameTheory.convex_piLpStrategySet hconv)
          (dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m -
            τ m • gameJacobian Q θ α (A m ω)
              (dynNetGradDyn Q θ α (fun r ↦ A r ω) S hne hcomp hconv τ s₀ m)) :=
      funext fun ω ↦ dynNetGradDyn_succ _ _ _ _ _ _ _ _ _ _ _
    rw [hsucc]
    exact (measurable_hilbertProjection_piLp hne hcomp hconv).comp harg

private lemma dynNet_perturbation_sq_le {N n : ℕ} [NeZero N]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Ak Abar : Matrix (Fin N) (Fin N) ℝ} (hAk : IsNonnegNoSelfLoopMatrix Ak)
    (hAbar_mem : ∀ i j, Abar i j ∈ Set.Icc (0 : ℝ) 1)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar) {sk : NetworkStrategy N n}
    (hsk : sk ∈ GameTheory.piLpStrategySet S) :
    ‖gameJacobian Q θ α Ak sk - gameJacobian Q θ α Abar sk‖ ^ 2 ≤
      (N : ℝ) * α ^ 2 * strategyMaxNorm Sbar ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsMax_nonneg : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
  have hcoord : ∀ i : Fin N,
      ‖(gameJacobian Q θ α Ak sk - gameJacobian Q θ α Abar sk) i‖ ≤
        |α| * strategyMaxNorm Sbar := by
    intro i
    have hdiff : (gameJacobian Q θ α Ak sk - gameJacobian Q θ α Abar sk) i =
        -((α / (N : ℝ)) • ∑ j : Fin N, (Ak i j - Abar i j) • sk j) := by
      simp only [PiLp.sub_apply, gameJacobian_apply]
      have hsum_sub :
          (∑ j : Fin N, Ak i j • sk j) - (∑ j : Fin N, Abar i j • sk j) =
            ∑ j : Fin N, (Ak i j - Abar i j) • sk j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      calc (Q i).toEuclideanLin (sk i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, Ak i j • sk j -
            ((Q i).toEuclideanLin (sk i) - θ i - (α / (N : ℝ)) • ∑ j : Fin N, Abar i j • sk j)
          = -((α / (N : ℝ)) • ((∑ j : Fin N, Ak i j • sk j) -
              (∑ j : Fin N, Abar i j • sk j))) := by
            rw [smul_sub]
            abel
        _ = -((α / (N : ℝ)) • ∑ j : Fin N, (Ak i j - Abar i j) • sk j) := by
            rw [hsum_sub]
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have hsum_norm : ‖∑ j : Fin N, (Ak i j - Abar i j) • sk j‖ ≤
        (N : ℝ) * strategyMaxNorm Sbar := by
      calc ‖∑ j : Fin N, (Ak i j - Abar i j) • sk j‖
          ≤ ∑ j : Fin N, ‖(Ak i j - Abar i j) • sk j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, strategyMaxNorm Sbar := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have habs : |Ak i j - Abar i j| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [(hAk.1 i j).1, (hAbar_mem i j).2],
                by linarith [(hAk.1 i j).2, (hAbar_mem i j).1]⟩
            calc |Ak i j - Abar i j| * ‖sk j‖
                ≤ 1 * strategyMaxNorm Sbar :=
                  mul_le_mul habs (hS.norm_le_strategyMaxNorm (hsk j)) (norm_nonneg _) zero_le_one
              _ = strategyMaxNorm Sbar := one_mul _
        _ = (N : ℝ) * strategyMaxNorm Sbar := by simp
    calc |α| / (N : ℝ) * ‖∑ j : Fin N, (Ak i j - Abar i j) • sk j‖
        ≤ |α| / (N : ℝ) * ((N : ℝ) * strategyMaxNorm Sbar) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = |α| * strategyMaxNorm Sbar := by field_simp [hN_pos.ne']
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin N, ‖(gameJacobian Q θ α Ak sk - gameJacobian Q θ α Abar sk) i‖ ^ 2
      ≤ ∑ _i : Fin N, (|α| * strategyMaxNorm Sbar) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = (N : ℝ) * (|α| * strategyMaxNorm Sbar) ^ 2 := by simp
    _ = (N : ℝ) * α ^ 2 * strategyMaxNorm Sbar ^ 2 := by
        rw [mul_pow, sq_abs]
        ring

private lemma dynNet_inner_condExp_zero {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k))
    (hA_indep : ProbabilityTheory.iIndepFun A μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Abar (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ)
    {s₀ : NetworkStrategy N n} (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S)
    (sbar : NetworkStrategy N n) (hsbar : IsLQNashEquilibrium Q θ α Abar S sbar) (k : ℕ) :
    let hS := hAssump.1
    let ℱ := natSampleFiltration A hA_meas
    let s : ℕ → Ω → NetworkStrategy N n := fun m ω ↦
      dynNetGradDyn Q θ α (fun r ↦ A r ω) S (fun i ↦ (hS.1 i).1)
        (fun i ↦ (hS.1 i).2.2.isComplete) (fun i ↦ (hS.1 i).2.1) τ s₀ m
    let u : Ω → NetworkStrategy N n := fun ω ↦
      (s k ω - sbar) - τ k • (gameJacobian Q θ α Abar (s k ω) - gameJacobian Q θ α Abar sbar)
    let w : Ω → NetworkStrategy N n := fun ω ↦
      gameJacobian Q θ α (A k ω) (s k ω) - gameJacobian Q θ α Abar (s k ω)
    Integrable (fun ω ↦ inner ℝ (u ω) (w ω)) μ ∧
      μ[fun ω ↦ inner ℝ (u ω) (w ω) | ℱ k] =ᵐ[μ] 0 := by
  intro hS ℱ s u w
  have hs_meas : Measurable[ℱ k] (s k) :=
    measurable_dynNetGradDyn θ α hA_meas _ _ _ τ s₀ k
  have hs_mem : ∀ ω, s k ω ∈ GameTheory.piLpStrategySet S := fun ω ↦
    dynNetGradDyn_mem Q θ α (fun r ↦ A r ω) S _ _ _ τ hs₀ k
  have hu_meas : Measurable[ℱ k] u := by
    have hF_meas : Measurable[ℱ k] (fun ω ↦ gameJacobian Q θ α Abar (s k ω)) :=
      measurable_gameJacobian_comp Q θ α (fun _ _ ↦ measurable_const) hs_meas
    exact (hs_meas.sub measurable_const).sub ((hF_meas.sub measurable_const).const_smul (τ k))
  let sMax := strategyMaxNorm Sbar
  have hsMax_nonneg : 0 ≤ sMax := hS.strategyMaxNorm_nonneg
  let B0 := 2 * (Real.sqrt (N : ℝ) * sMax)
  let L := lipschitzConstF Q α Abar (fun i ↦ (hQ_pos i).1)
  let Bu := B0 + τ k * (L * B0)
  have hBu_nonneg : 0 ≤ Bu := by
    have hL : 0 < L := lipschitzConstF_pos hAssump.2
    have hτk : 0 ≤ τ k := hτ.nonneg k
    positivity
  have hBu : ∀ ω, ‖u ω‖ ≤ Bu := by
    intro ω
    have hsub_le : ‖s k ω - sbar‖ ≤ B0 := by
      calc ‖s k ω - sbar‖
          ≤ ‖s k ω‖ + ‖sbar‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (N : ℝ) * sMax + Real.sqrt (N : ℝ) * sMax :=
            add_le_add (norm_le_sqrt_mul_strategyMaxNorm hS (hs_mem ω))
              (norm_le_sqrt_mul_strategyMaxNorm hS hsbar.1)
        _ = B0 := by ring
    have hlip_le : ‖gameJacobian Q θ α Abar (s k ω) - gameJacobian Q θ α Abar sbar‖ ≤ L * B0 :=
      (norm_gameJacobian_sub_le θ α Abar hQ_pos (s k ω) sbar).trans
        (mul_le_mul_of_nonneg_left hsub_le (lipschitzConstF_pos hAssump.2).le)
    calc ‖u ω‖
        ≤ ‖s k ω - sbar‖ + ‖τ k • (gameJacobian Q θ α Abar (s k ω) -
            gameJacobian Q θ α Abar sbar)‖ := norm_sub_le _ _
      _ = ‖s k ω - sbar‖ + τ k * ‖gameJacobian Q θ α Abar (s k ω) -
            gameJacobian Q θ α Abar sbar‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hτ.nonneg k)]
      _ ≤ B0 + τ k * (L * B0) := add_le_add hsub_le
          (mul_le_mul_of_nonneg_left hlip_le (hτ.nonneg k))
  have hterm : ∀ i j : Fin N,
      Integrable (fun ω ↦ inner ℝ (u ω i) (s k ω j) * (A k ω i j - Abar i j)) μ ∧
        μ[fun ω ↦ inner ℝ (u ω i) (s k ω j) * (A k ω i j - Abar i j) | ℱ k] =ᵐ[μ] 0 := by
    intro i j
    have hd_int : Integrable (fun ω ↦ A k ω i j - Abar i j) μ :=
      (Integrable.of_mem_Icc 0 1 (hA_meas k).eval_matrix.aemeasurable
        (by filter_upwards [hA_mat k] with ω hω using hω.1 i j)).sub (integrable_const _)
    have hd_meas : Measurable[MeasurableSpace.comap (A k) inferInstance]
        (fun ω ↦ A k ω i j - Abar i j) :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (comap_measurable (A k)))).sub
        measurable_const
    have hd_mean : ∫ ω, (A k ω i j - Abar i j) ∂μ = 0 := by
      have hint_A : Integrable (fun ω ↦ A k ω i j) μ :=
        Integrable.of_mem_Icc 0 1 (hA_meas k).eval_matrix.aemeasurable
          (by filter_upwards [hA_mat k] with ω hω using hω.1 i j)
      rw [integral_sub hint_A (integrable_const _), hA_mean k i j, integral_const,
        probReal_univ, one_smul, sub_self]
    exact condExp_inner_mul_eq_zero (ℱ.le k) (hA_meas k).comap_le
      (indep_comap_natSampleFiltration A hA_meas hA_indep k)
      ((measurable_networkStrategy_apply i).comp hu_meas)
      ((measurable_networkStrategy_apply j).comp hs_meas)
      hBu_nonneg (fun ω ↦ (PiLp.norm_apply_le (u ω) i).trans (hBu ω))
      (fun ω ↦ (PiLp.norm_apply_le (s k ω) j).trans
        (norm_le_sqrt_mul_strategyMaxNorm hS (hs_mem ω)))
      hd_meas hd_int hd_mean
  have hinner_expand : ∀ ω, inner ℝ (u ω) (w ω) =
      -(α / (N : ℝ)) * ∑ p : Fin N × Fin N,
        inner ℝ (u ω p.1) (s k ω p.2) * (A k ω p.1 p.2 - Abar p.1 p.2) := by
    intro ω
    rw [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w ω i = -((α / (N : ℝ)) • ∑ j : Fin N, (A k ω i j - Abar i j) • s k ω j) := by
      simp only [w, PiLp.sub_apply, gameJacobian_apply]
      have hsum_sub :
          (∑ j : Fin N, A k ω i j • s k ω j) - (∑ j : Fin N, Abar i j • s k ω j) =
            ∑ j : Fin N, (A k ω i j - Abar i j) • s k ω j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      calc (Q i).toEuclideanLin (s k ω i) - θ i -
              (α / (N : ℝ)) • ∑ j : Fin N, A k ω i j • s k ω j -
            ((Q i).toEuclideanLin (s k ω i) - θ i -
              (α / (N : ℝ)) • ∑ j : Fin N, Abar i j • s k ω j)
          = -((α / (N : ℝ)) • ((∑ j : Fin N, A k ω i j • s k ω j) -
              (∑ j : Fin N, Abar i j • s k ω j))) := by
            rw [smul_sub]
            abel
        _ = -((α / (N : ℝ)) • ∑ j : Fin N, (A k ω i j - Abar i j) • s k ω j) := by
            rw [hsum_sub]
    rw [hwi, inner_neg_right, real_inner_smul_right, inner_sum, ← neg_mul]
    dsimp only
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]]
  have hprod := integrable_and_condExp_sum_zero (ℱ := ℱ k)
    (fun (p : Fin N × Fin N) ω ↦
      inner ℝ (u ω p.1) (s k ω p.2) * (A k ω p.1 p.2 - Abar p.1 p.2))
    (fun p ↦ hterm p.1 p.2)
  refine ⟨?_, ?_⟩
  · have heq : (fun ω ↦ inner ℝ (u ω) (w ω)) =
        fun ω ↦ -(α / (N : ℝ)) * ∑ p : Fin N × Fin N,
          inner ℝ (u ω p.1) (s k ω p.2) * (A k ω p.1 p.2 - Abar p.1 p.2) := funext hinner_expand
    rw [heq]
    exact hprod.1.const_mul _
  · have heq : (fun ω ↦ inner ℝ (u ω) (w ω)) =
        fun ω ↦ -(α / (N : ℝ)) • ∑ p : Fin N × Fin N,
          inner ℝ (u ω p.1) (s k ω p.2) * (A k ω p.1 p.2 - Abar p.1 p.2) := funext hinner_expand
    rw [heq]
    refine (condExp_smul (-(α / (N : ℝ))) _ (ℱ k)).trans ?_
    filter_upwards [hprod.2] with ω hω
    simp [hω]

/-- Proposition 1 (`\label{prop:dyn_net}`): under Assumptions 1 (for $\tilde{A} = \bar{A}$) and 2,
for any initial strategy profile $s^0 \in \mathcal{S}$, the projected gradient dynamics
$s^{k+1} = \Pi_{\mathcal{S}}[s^k - \tau^k F(s^k, A^k)]$ converge almost surely to the unique
Nash equilibrium of the LQ game $\mathcal{G}(Q, \theta, \alpha, \bar{A})$ played over the
expected network $\bar{A} = \mathbb{E}[A^k]$. -/
theorem tendsto_dynNetGradDyn_ae {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k))
    (hA_indep : ProbabilityTheory.iIndepFun A μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Abar (fun i ↦ (hQ_pos i).1) S Sbar)
    {τ : ℕ → ℝ} (hτ : IsLQStepSizeAssump τ)
    {s₀ : NetworkStrategy N n} (hs₀ : s₀ ∈ GameTheory.piLpStrategySet S) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Abar S sbar ∧
      ∀ᵐ ω ∂μ, Tendsto
        (dynNetGradDyn Q θ α (fun m ↦ A m ω) S
          (fun i ↦ (hAssump.1.1 i).1)
          (fun i ↦ (hAssump.1.1 i).2.2.isComplete)
          (fun i ↦ (hAssump.1.1 i).2.1) τ s₀)
        atTop (𝓝 sbar) := by
  have hAbar_diag : ∀ i, Abar i i = 0 := by
    intro i
    rw [← hA_mean 0 i i]
    have h0 : (fun ω ↦ A 0 ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hA_mat 0] with ω hω using hω.2 i
    rw [integral_congr_ae h0, integral_zero]
  obtain ⟨sbar, hsbar, hsbar_uniq⟩ :=
    existsUnique_isLQNashEquilibrium θ α hQ_pos hAbar_diag hAssump
  refine ⟨sbar, ⟨hsbar, ?_⟩, fun s' ⟨hs', _⟩ ↦ hsbar_uniq s' hs'⟩
  have hAbar_mem : ∀ i j, Abar i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    rw [← hA_mean 0 i j]
    have hint_A : Integrable (fun ω ↦ A 0 ω i j) μ :=
      Integrable.of_mem_Icc 0 1 (hA_meas 0).eval_matrix.aemeasurable
        (by filter_upwards [hA_mat 0] with ω hω using hω.1 i j)
    refine ⟨?_, ?_⟩
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hA_mat 0] with ω hω using (hω.1 i j).1
    · have hle := integral_mono_ae hint_A (integrable_const (1 : ℝ))
        (by filter_upwards [hA_mat 0] with ω hω using (hω.1 i j).2)
      simpa using hle
  let hS := hAssump.1
  let hne := fun i ↦ (hS.1 i).1
  let hcomp := fun i ↦ (hS.1 i).2.2.isComplete
  let hconv := fun i ↦ (hS.1 i).2.1
  let s : ℕ → Ω → NetworkStrategy N n := fun k ω ↦
    dynNetGradDyn Q θ α (fun m ↦ A m ω) S hne hcomp hconv τ s₀ k
  let w : ℕ → Ω → NetworkStrategy N n := fun k ω ↦
    gameJacobian Q θ α (A k ω) (s k ω) - gameJacobian Q θ α Abar (s k ω)
  have hsMax_nonneg : 0 ≤ strategyMaxNorm Sbar := hS.strategyMaxNorm_nonneg
  refine ae_tendsto_of_perturbed_hilbertProjection_stepSize θ α hQ_pos hAbar_diag hAssump hτ
    (ℱ := natSampleFiltration A hA_meas) (s := s) (w := w) hsbar
    (fun k ↦ measurable_dynNetGradDyn θ α hA_meas hne hcomp hconv τ s₀ k)
    (fun k ω ↦ dynNetGradDyn_mem Q θ α (fun m ↦ A m ω) S hne hcomp hconv τ hs₀ k)
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      have hrew : s k ω - τ k • gameJacobian Q θ α (A k ω) (s k ω) =
          s k ω - τ k • (gameJacobian Q θ α Abar (s k ω) + w k ω) := by
        dsimp only [w]
        rw [add_sub_cancel]
      dsimp only [s]
      rw [dynNetGradDyn_succ, hrew])
    (C := (N : ℝ) * α ^ 2 * strategyMaxNorm Sbar ^ 2) (by positivity)
    (fun k ↦ by
      filter_upwards [hA_mat k] with ω hAk
      exact dynNet_perturbation_sq_le θ α hAk hAbar_mem hS
        (dynNetGradDyn_mem Q θ α (fun m ↦ A m ω) S hne hcomp hconv τ hs₀ k))
    (fun k ↦ (dynNet_inner_condExp_zero θ α hQ_pos hA_meas hA_indep hA_mat hA_mean hAssump hτ
      hs₀ sbar hsbar k).1)
    (fun k ↦ (dynNet_inner_condExp_zero θ α hQ_pos hA_meas hA_indep hA_mat hA_mean hAssump hτ
      hs₀ sbar hsbar k).2)

/-! ### 5. Corollary 1: High-Probability $\varepsilon$-Nash Equilibrium Guarantee -/

/-- Suboptimality gap bound
$$\varepsilon_{N,\delta} := 2 |\alpha| s_{\max}^2 \sqrt{\frac{n \ln(2 n N / \delta)}{2 N}}$$
from Corollaries 1 and 2 (`\label{cor:epsilon_Nash}`, `\label{cor:epsilon_Nash_dynamic_pop}`). -/
noncomputable def epsNashBound (N n : ℕ) (α sMax δ : ℝ) : ℝ :=
  2 * |α| * sMax ^ 2 *
    Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ) * (N : ℝ) / δ) / (2 * (N : ℝ)))

/-- `epsNashBound` is always nonnegative. -/
theorem epsNashBound_nonneg (N n : ℕ) (α sMax δ : ℝ) :
    0 ≤ epsNashBound N n α sMax δ := by
  dsimp only [epsNashBound]
  positivity

/-- Deterministic cost-perturbation bound: for two zero-diagonal networks $\hat{A}, \tilde{A}$,
any Nash equilibrium $\bar{s}$ of $\mathcal{G}(Q, \theta, \alpha, \hat{A})$ is an
$\varepsilon$-Nash equilibrium of $\mathcal{G}(Q, \theta, \alpha, \tilde{A})$ whenever
$2 \frac{|\alpha|}{N} s_{\max} \|\sum_{j=1}^N (\hat{A}_{ij} - \tilde{A}_{ij}) \bar{s}_j\|_2 \le
\varepsilon$ for all $i$. -/
theorem isLQEpsNashEquilibrium_of_nash_diag_zero {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {Ahat Atilde : Matrix (Fin N) (Fin N) ℝ}
    (hAhat_diag : ∀ i, Ahat i i = 0) (hAtilde_diag : ∀ i, Atilde i i = 0)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar)
    {sbar : NetworkStrategy N n} (hsbar : IsLQNashEquilibrium Q θ α Ahat S sbar)
    {ε : ℝ}
    (hbound : ∀ i : Fin N,
      2 * (|α| / (N : ℝ)) * strategyMaxNorm Sbar *
        ‖∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j‖ ≤ ε) :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar := by
  refine ⟨hsbar.1, fun i si hsi ↦ ?_⟩
  have hdiff : ∀ y : EuclideanSpace ℝ (Fin n),
      lqCost Q θ α Atilde i y sbar - lqCost Q θ α Ahat i y sbar =
        (α / (N : ℝ)) * inner ℝ y (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j) := by
    intro y
    rw [lqCost_eq_of_diag_zero Q θ α i (hAtilde_diag i),
      lqCost_eq_of_diag_zero Q θ α i (hAhat_diag i)]
    have hsum :
        (∑ j : Fin N, Ahat i j • sbar j) - (∑ j : Fin N, Atilde i j • sbar j) =
          ∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    calc (1 / 2 : ℝ) * inner ℝ y ((Q i).toEuclideanLin y) -
            inner ℝ y (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • sbar j) -
          ((1 / 2 : ℝ) * inner ℝ y ((Q i).toEuclideanLin y) -
            inner ℝ y (θ i + (α / (N : ℝ)) • ∑ j : Fin N, Ahat i j • sbar j))
        = inner ℝ y ((α / (N : ℝ)) • ∑ j : Fin N, Ahat i j • sbar j) -
            inner ℝ y ((α / (N : ℝ)) • ∑ j : Fin N, Atilde i j • sbar j) := by
          rw [inner_add_right, inner_add_right]
          ring
      _ = inner ℝ y ((α / (N : ℝ)) • ((∑ j : Fin N, Ahat i j • sbar j) -
            (∑ j : Fin N, Atilde i j • sbar j))) := by
          rw [← inner_sub_right, smul_sub]
      _ = (α / (N : ℝ)) * inner ℝ y (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j) := by
          rw [hsum, real_inner_smul_right]
  have hne_i : lqCost Q θ α Ahat i (sbar i) sbar ≤ lqCost Q θ α Ahat i si sbar :=
    hsbar.2 i si hsi
  have hdev_norm : ‖sbar i - si‖ ≤ 2 * strategyMaxNorm Sbar := by
    calc ‖sbar i - si‖
        ≤ ‖sbar i‖ + ‖si‖ := norm_sub_le _ _
      _ ≤ strategyMaxNorm Sbar + strategyMaxNorm Sbar :=
          add_le_add (hS.norm_le_strategyMaxNorm (hsbar.1 i)) (hS.norm_le_strategyMaxNorm hsi)
      _ = 2 * strategyMaxNorm Sbar := by ring
  have hpert :
      (α / (N : ℝ)) * inner ℝ (sbar i - si) (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j) ≤
        2 * (|α| / (N : ℝ)) * strategyMaxNorm Sbar *
          ‖∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j‖ := by
    calc (α / (N : ℝ)) * inner ℝ (sbar i - si) (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j)
        ≤ |(α / (N : ℝ)) *
            inner ℝ (sbar i - si) (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j)| :=
          le_abs_self _
      _ = (|α| / (N : ℝ)) *
            |inner ℝ (sbar i - si) (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j)| := by
          rw [abs_mul, abs_div, Nat.abs_cast]
      _ ≤ (|α| / (N : ℝ)) *
            (‖sbar i - si‖ * ‖∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ ≤ (|α| / (N : ℝ)) *
            ((2 * strategyMaxNorm Sbar) * ‖∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j‖) := by
          gcongr
      _ = 2 * (|α| / (N : ℝ)) * strategyMaxNorm Sbar *
            ‖∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j‖ := by ring
  have hgap :
      lqCost Q θ α Atilde i (sbar i) sbar - lqCost Q θ α Atilde i si sbar =
        (lqCost Q θ α Ahat i (sbar i) sbar - lqCost Q θ α Ahat i si sbar) +
          (α / (N : ℝ)) * inner ℝ (sbar i - si)
            (∑ j : Fin N, (Ahat i j - Atilde i j) • sbar j) := by
    have h1 := hdiff (sbar i)
    have h2 := hdiff si
    rw [inner_sub_left]
    linarith
  linarith [hbound i]

/-- Shared Hoeffding-and-union-bound $\varepsilon$-Nash guarantee for any random loopless
$[0, 1]$-valued network matrix $M$ with independent entries in each row and mean $\hat{A}$. -/
theorem measureReal_epsNash_ge_of_entrywise_indep {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {M : Ω → Matrix (Fin N) (Fin N) ℝ} {Ahat : Matrix (Fin N) (Fin N) ℝ}
    (hM_meas : ∀ i j, Measurable (fun ω ↦ M ω i j))
    (hM_row_indep : ∀ i, ProbabilityTheory.iIndepFun (fun j ω ↦ M ω i j) μ)
    (hM_mat : ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (M ω))
    (hM_mean : ∀ i j, ∫ ω, M ω i j ∂μ = Ahat i j)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsLQStrategySetAssump S Sbar)
    {sbar : NetworkStrategy N n} (hsbar : IsLQNashEquilibrium Q θ α Ahat S sbar)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | IsLQEpsNashEquilibrium Q θ α (M ω) S
      (epsNashBound N n α (strategyMaxNorm Sbar) δ) sbar} := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let sMax := strategyMaxNorm Sbar
  have hsMax_nonneg : 0 ≤ sMax := hS.strategyMaxNorm_nonneg
  by_cases hδ_large : 2 * (n : ℝ) * (N : ℝ) ≤ δ
  · have h2nN : (2 : ℝ) ≤ 2 * (n : ℝ) * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos N))
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos n))
      nlinarith
    have h1δ : 1 - δ ≤ 0 := by linarith
    exact h1δ.trans measureReal_nonneg
  push Not at hδ_large
  have hAhat_diag : ∀ i, Ahat i i = 0 := by
    intro i
    rw [← hM_mean i i]
    have h0 : (fun ω ↦ M ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hM_mat] with ω hω using hω.2 i
    rw [integral_congr_ae h0, integral_zero]
  have hAhat_mem : ∀ i j, Ahat i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    rw [← hM_mean i j]
    have hint_M : Integrable (fun ω ↦ M ω i j) μ :=
      Integrable.of_mem_Icc 0 1 (hM_meas i j).aemeasurable
        (by filter_upwards [hM_mat] with ω hω using hω.1 i j)
    refine ⟨?_, ?_⟩
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hM_mat] with ω hω using (hω.1 i j).1
    · have hle := integral_mono_ae hint_M (integrable_const (1 : ℝ))
        (by filter_upwards [hM_mat] with ω hω using (hω.1 i j).2)
      simpa using hle
  rcases eq_or_lt_of_le hsMax_nonneg with hsMax_zero | hsMax_pos
  · have h_all : ∀ᵐ ω ∂μ, IsLQEpsNashEquilibrium Q θ α (M ω) S
        (epsNashBound N n α sMax δ) sbar := by
      filter_upwards [hM_mat] with ω hω
      refine isLQEpsNashEquilibrium_of_nash_diag_zero θ α hAhat_diag hω.2 hS hsbar fun i ↦ ?_
      have h0 : strategyMaxNorm Sbar = 0 := hsMax_zero.symm
      rw [h0]
      calc 2 * (|α| / (N : ℝ)) * 0 * ‖∑ j : Fin N, (Ahat i j - M ω i j) • sbar j‖
          = 0 := by ring
        _ ≤ epsNashBound N n α sMax δ := epsNashBound_nonneg N n α sMax δ
    have hmeas_one : μ.real {ω | IsLQEpsNashEquilibrium Q θ α (M ω) S
        (epsNashBound N n α sMax δ) sbar} = 1 := by
      have heq : {ω | IsLQEpsNashEquilibrium Q θ α (M ω) S
          (epsNashBound N n α sMax δ) sbar} =ᵐ[μ] Set.univ := by
        filter_upwards [h_all] with ω hω
        simp [hω]
      rw [measureReal_congr heq, probReal_univ]
    linarith
  let logTerm : ℝ := Real.log (2 * (n : ℝ) * (N : ℝ) / δ)
  have hratio_gt_one : 1 < 2 * (n : ℝ) * (N : ℝ) / δ :=
    (one_lt_div hδ).mpr hδ_large
  have hlog_pos : 0 < logTerm := Real.log_pos hratio_gt_one
  let t : ℝ := Real.sqrt ((N : ℝ) * sMax ^ 2 / 2 * logTerm)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (N : ℝ) * sMax ^ 2 / 2 * logTerm :=
    Real.sq_sqrt (by positivity)
  let X : Fin N → Fin n → Ω → ℝ := fun i l ω ↦
    ∑ j : Fin N, (Ahat i j - M ω i j) * (sbar j).ofLp l
  have hX_meas : ∀ i l, Measurable (X i l) := fun i l ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.sub (hM_meas i j)).mul measurable_const
  have htail_bound : ∀ i : Fin N, ∀ l : Fin n,
      μ.real {ω | t < |X i l ω|} ≤ δ / ((n : ℝ) * (N : ℝ)) := by
    intro i l
    let Y : Fin N → Ω → ℝ := fun j ω ↦ (Ahat i j - M ω i j) * (sbar j).ofLp l
    let a : Fin N → ℝ := fun j ↦
      Ahat i j * (sbar j).ofLp l - max ((sbar j).ofLp l) 0
    let b : Fin N → ℝ := fun j ↦
      Ahat i j * (sbar j).ofLp l - min ((sbar j).ofLp l) 0
    let c : Fin N → ℝ≥0 := fun j ↦ (‖b j - a j‖₊ / 2) ^ 2
    have hba : ∀ j : Fin N, b j - a j = |(sbar j).ofLp l| := by
      intro j
      dsimp only [a, b]
      rcases le_total 0 ((sbar j).ofLp l) with hv | hv
      · rw [max_eq_left hv, min_eq_right hv, abs_of_nonneg hv]
        ring
      · rw [max_eq_right hv, min_eq_left hv, abs_of_nonpos hv]
        ring
    have hab_le : ∀ j : Fin N, a j ≤ b j := fun j ↦ by
      linarith [hba j, abs_nonneg ((sbar j).ofLp l)]
    have hc_coe : ∀ j : Fin N, (c j : ℝ) = ((sbar j).ofLp l) ^ 2 / 4 := by
      intro j
      have hnn : ‖b j - a j‖ = |(sbar j).ofLp l| := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hab_le j)), hba j]
      dsimp only [c]
      push_cast
      rw [hnn, div_pow, sq_abs]
      ring
    have hv_le_sMax : ∀ j : Fin N, |(sbar j).ofLp l| ≤ sMax := by
      intro j
      have hcoord_le : |(sbar j).ofLp l| ≤ ‖sbar j‖ := by
        have hsq : |(sbar j).ofLp l| ^ 2 ≤ ‖sbar j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun r : Fin n ↦ ‖(sbar j).ofLp r‖ ^ 2)
            (fun r _ ↦ sq_nonneg _) (Finset.mem_univ l)
          simpa [Real.norm_eq_abs] using hsingle
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      exact hcoord_le.trans (hS.norm_le_strategyMaxNorm (hsbar.1 j))
    have hc_sum_le : (∑ j : Fin N, (c j : ℝ)) ≤ (N : ℝ) * sMax ^ 2 / 4 := by
      calc ∑ j : Fin N, (c j : ℝ)
          = ∑ j : Fin N, ((sbar j).ofLp l) ^ 2 / 4 :=
            Finset.sum_congr rfl fun j _ ↦ hc_coe j
        _ ≤ ∑ _j : Fin N, sMax ^ 2 / 4 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsq : ((sbar j).ofLp l) ^ 2 ≤ sMax ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hv_le_sMax j) 2
            linarith
        _ = (N : ℝ) * sMax ^ 2 / 4 := by
            simp [mul_div_assoc]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (c j).coe_nonneg)
      with hc_zero | hc_pos
    · have hv_zero : ∀ j : Fin N, (sbar j).ofLp l = 0 := by
        intro j
        have hcj_zero : (c j : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ (c r).coe_nonneg)).mp
            hc_zero.symm j (Finset.mem_univ j)
        rw [hc_coe j] at hcj_zero
        have hsq0 : ((sbar j).ofLp l) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq0
      have hX_zero : ∀ ω, X i l ω = 0 := fun ω ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hv_zero j]
      have hemp : {ω | t < |X i l ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, hX_zero ω, abs_zero, Set.mem_empty_iff_false, iff_false]
        exact not_lt.mpr ht_nonneg
      rw [hemp, measureReal_empty]
      positivity
    · have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
        (hM_row_indep i).comp (fun j m ↦ (Ahat i j - m) * (sbar j).ofLp l)
          (fun j ↦ by fun_prop)
      have hY_subG : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          ProbabilityTheory.HasSubgaussianMGF (Y j) (c j) μ := by
        intro j _
        refine ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
          ((measurable_const.sub (hM_meas i j)).mul measurable_const).aemeasurable ?_ ?_
        · filter_upwards [hM_mat] with ω hω
          have hMij := hω.1 i j
          dsimp only [Y, a, b]
          rcases le_total 0 ((sbar j).ofLp l) with hv | hv
          · rw [max_eq_left hv, min_eq_right hv]
            have h1 : 0 ≤ M ω i j * (sbar j).ofLp l := mul_nonneg hMij.1 hv
            have h2 : M ω i j * (sbar j).ofLp l ≤ 1 * (sbar j).ofLp l :=
              mul_le_mul_of_nonneg_right hMij.2 hv
            exact ⟨by linarith, by linarith⟩
          · rw [max_eq_right hv, min_eq_left hv]
            have h1 : 1 * (sbar j).ofLp l ≤ M ω i j * (sbar j).ofLp l :=
              mul_le_mul_of_nonpos_right hMij.2 hv
            have h2 : M ω i j * (sbar j).ofLp l ≤ 0 * (sbar j).ofLp l :=
              mul_le_mul_of_nonpos_right hMij.1 hv
            exact ⟨by linarith, by linarith⟩
        · have hint_M : Integrable (fun ω ↦ M ω i j) μ :=
            Integrable.of_mem_Icc 0 1 (hM_meas i j).aemeasurable
              (by filter_upwards [hM_mat] with ω hω using hω.1 i j)
          have hint_sub : Integrable (fun ω ↦ Ahat i j - M ω i j) μ :=
            (integrable_const _).sub hint_M
          dsimp only [Y]
          rw [integral_mul_const, integral_sub (integrable_const _) hint_M, hM_mean i j,
            integral_const, probReal_univ, one_smul, sub_self, zero_mul]
      have hnegY_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ -Y j ω) μ :=
        hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
      have hnegY_subG : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ -Y j ω) (c j) μ :=
        fun j hj ↦ (hY_subG j hj).neg
      have hpos_tail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hY_indep hY_subG ht_nonneg
      have hneg_tail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hnegY_indep hnegY_subG ht_nonneg
      have hsub_union : {ω | t < |X i l ω|} ⊆
          {ω | t ≤ ∑ j : Fin N, Y j ω} ∪ {ω | t ≤ ∑ j : Fin N, -Y j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rcases lt_abs.mp hω with h1 | h2
        · exact Or.inl h1.le
        · refine Or.inr ?_
          have hsum_neg : (∑ j : Fin N, -Y j ω) = -X i l ω := by
            simp [X, Y, Finset.sum_neg_distrib]
          linarith
      have hexp_le : Real.exp (-t ^ 2 / (2 * ∑ j : Fin N, (c j : ℝ))) ≤
          δ / (2 * (n : ℝ) * (N : ℝ)) := by
        have hden1 : 0 < 2 * ∑ j : Fin N, (c j : ℝ) := by positivity
        have hden2 : 2 * ∑ j : Fin N, (c j : ℝ) ≤ (N : ℝ) * sMax ^ 2 / 2 := by linarith
        have hfrac : -t ^ 2 / (2 * ∑ j : Fin N, (c j : ℝ)) ≤
            -t ^ 2 / ((N : ℝ) * sMax ^ 2 / 2) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg t) hden1 hden2
        have hsimp : -t ^ 2 / ((N : ℝ) * sMax ^ 2 / 2) = -logTerm := by
          rw [ht_sq]
          have hNs : (N : ℝ) * sMax ^ 2 / 2 ≠ 0 := by positivity
          field_simp [hNs]
        calc Real.exp (-t ^ 2 / (2 * ∑ j : Fin N, (c j : ℝ)))
            ≤ Real.exp (-t ^ 2 / ((N : ℝ) * sMax ^ 2 / 2)) := Real.exp_le_exp.mpr hfrac
          _ = Real.exp (-logTerm) := by rw [hsimp]
          _ = Real.exp (-Real.log (2 * (n : ℝ) * (N : ℝ) / δ)) := rfl
          _ = (2 * (n : ℝ) * (N : ℝ) / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / (2 * (n : ℝ) * (N : ℝ)) := by field_simp
      calc μ.real {ω | t < |X i l ω|}
          ≤ μ.real ({ω | t ≤ ∑ j : Fin N, Y j ω} ∪ {ω | t ≤ ∑ j : Fin N, -Y j ω}) :=
            measureReal_mono hsub_union
        _ ≤ μ.real {ω | t ≤ ∑ j : Fin N, Y j ω} + μ.real {ω | t ≤ ∑ j : Fin N, -Y j ω} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-t ^ 2 / (2 * ↑(∑ j : Fin N, c j))) +
              Real.exp (-t ^ 2 / (2 * ↑(∑ j : Fin N, c j))) :=
            add_le_add hpos_tail hneg_tail
        _ = Real.exp (-t ^ 2 / (2 * ∑ j : Fin N, (c j : ℝ))) +
              Real.exp (-t ^ 2 / (2 * ∑ j : Fin N, (c j : ℝ))) := by
            simp only [NNReal.coe_sum]
        _ ≤ δ / (2 * (n : ℝ) * (N : ℝ)) + δ / (2 * (n : ℝ) * (N : ℝ)) :=
            add_le_add hexp_le hexp_le
        _ = δ / ((n : ℝ) * (N : ℝ)) := by ring
  let E_good : Set Ω :=
    {ω | IsNonnegNoSelfLoopMatrix (M ω) ∧ ∀ i : Fin N, ∀ l : Fin n, |X i l ω| ≤ t}
  have hE_good_sub : E_good ⊆ {ω | IsLQEpsNashEquilibrium Q θ α (M ω) S
      (epsNashBound N n α sMax δ) sbar} := by
    intro ω ⟨hMω, hXω⟩
    refine isLQEpsNashEquilibrium_of_nash_diag_zero θ α hAhat_diag hMω.2 hS hsbar fun i ↦ ?_
    have hvec_norm : ‖∑ j : Fin N, (Ahat i j - M ω i j) • sbar j‖ ≤ Real.sqrt (n : ℝ) * t := by
      have hsq : ‖∑ j : Fin N, (Ahat i j - M ω i j) • sbar j‖ ^ 2 ≤
          (Real.sqrt (n : ℝ) * t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ l : Fin n, ‖(∑ j : Fin N, (Ahat i j - M ω i j) • sbar j).ofLp l‖ ^ 2
            ≤ ∑ _l : Fin n, t ^ 2 := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hcoord : (∑ j : Fin N, (Ahat i j - M ω i j) • sbar j).ofLp l = X i l ω := by
                simp [X, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
              rw [hcoord, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hXω i l) 2
          _ = (n : ℝ) * t ^ 2 := by simp
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hconst_eq : 2 * (|α| / (N : ℝ)) * sMax * (Real.sqrt (n : ℝ) * t) =
        epsNashBound N n α sMax δ := by
      dsimp only [epsNashBound, t, logTerm]
      have hsqrt_prod :
          Real.sqrt (n : ℝ) * Real.sqrt ((N : ℝ) * sMax ^ 2 / 2 *
            Real.log (2 * (n : ℝ) * (N : ℝ) / δ)) =
            (N : ℝ) * sMax * Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ) * (N : ℝ) / δ) /
              (2 * (N : ℝ))) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
        have hrew : (n : ℝ) * ((N : ℝ) * sMax ^ 2 / 2 *
            Real.log (2 * (n : ℝ) * (N : ℝ) / δ)) =
            ((N : ℝ) * sMax) ^ 2 * ((n : ℝ) * Real.log (2 * (n : ℝ) * (N : ℝ) / δ) /
              (2 * (N : ℝ))) := by
          field_simp [hN_pos.ne']
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc 2 * (|α| / (N : ℝ)) * sMax * (Real.sqrt (n : ℝ) *
              Real.sqrt ((N : ℝ) * sMax ^ 2 / 2 * Real.log (2 * (n : ℝ) * (N : ℝ) / δ)))
          = 2 * (|α| / (N : ℝ)) * sMax *
              ((N : ℝ) * sMax * Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ) * (N : ℝ) / δ) /
                (2 * (N : ℝ)))) := by rw [hsqrt_prod]
        _ = 2 * |α| * sMax ^ 2 *
              Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ) * (N : ℝ) / δ) / (2 * (N : ℝ))) := by
            field_simp [hN_pos.ne']
    calc 2 * (|α| / (N : ℝ)) * sMax * ‖∑ j : Fin N, (Ahat i j - M ω i j) • sbar j‖
        ≤ 2 * (|α| / (N : ℝ)) * sMax * (Real.sqrt (n : ℝ) * t) := by gcongr
      _ = epsNashBound N n α sMax δ := hconst_eq
  let E_event : Set Ω := {ω | ∀ i : Fin N, ∀ l : Fin n, |X i l ω| ≤ t}
  have hE_meas : MeasurableSet E_event := by
    have heq : E_event = ⋂ i : Fin N, ⋂ l : Fin n, {ω | |X i l ω| ≤ t} := by
      ext ω
      simp [E_event]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      measurableSet_le (hX_meas i l).norm measurable_const
  have hE_compl_le : μ.real E_eventᶜ ≤ δ := by
    have hcompl_eq : E_eventᶜ = ⋃ p : Fin N × Fin n, {ω | t < |X p.1 p.2 ω|} := by
      ext ω
      simp [E_event]
    rw [hcompl_eq]
    calc μ.real (⋃ p : Fin N × Fin n, {ω | t < |X p.1 p.2 ω|})
        ≤ ∑ p : Fin N × Fin n, μ.real {ω | t < |X p.1 p.2 ω|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin N × Fin n, δ / ((n : ℝ) * (N : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ htail_bound p.1 p.2
      _ = ((N : ℝ) * (n : ℝ)) * (δ / ((n : ℝ) * (N : ℝ))) := by
          simp [mul_comm]
      _ = δ := by field_simp [hN_pos.ne', hn_pos.ne']
  have hE_ge : 1 - δ ≤ μ.real E_event := by
    have hsum := measureReal_add_measureReal_compl (μ := μ) hE_meas
    rw [probReal_univ] at hsum
    linarith
  have hE_ae_eq : μ.real E_good = μ.real E_event := by
    refine measureReal_congr ?_
    filter_upwards [hM_mat] with ω hMω
    simp [E_good, E_event, hMω]
  exact hE_ge.trans (hE_ae_eq ▸ measureReal_mono hE_good_sub)

/-- Corollary 1 (`\label{cor:epsilon_Nash}`): under Assumption 1 (for $\tilde{A} = \bar{A}$), for
any $k \ge 0$ and any $\delta > 0$, with probability at least $1 - \delta$ the unique Nash
equilibrium $\bar{s}$ of $\mathcal{G}(Q, \theta, \alpha, \bar{A})$ is an
$\varepsilon_{N,\delta}$-Nash equilibrium of the stage game $\mathcal{G}(Q, \theta, \alpha, A^k)$.
-/
theorem epsNash_dynNet_real_le {N n : ℕ} [NeZero N] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hQ_pos : ∀ i, (Q i).PosDef)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ} {Abar : Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k))
    (hA_row_indep : ∀ k i, ProbabilityTheory.iIndepFun (fun j ω ↦ A k ω i j) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = Abar i j)
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hAssump : IsLQUniqueEqAssump Q α Abar (fun i ↦ (hQ_pos i).1) S Sbar)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sbar : NetworkStrategy N n, IsLQNashEquilibrium Q θ α Abar S sbar ∧
      1 - δ ≤ μ.real {ω | IsLQEpsNashEquilibrium Q θ α (A k ω) S
        (epsNashBound N n α (strategyMaxNorm Sbar) δ) sbar} := by
  have hAbar_diag : ∀ i, Abar i i = 0 := by
    intro i
    rw [← hA_mean 0 i i]
    have h0 : (fun ω ↦ A 0 ω i i) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hA_mat 0] with ω hω using hω.2 i
    rw [integral_congr_ae h0, integral_zero]
  obtain ⟨sbar, hsbar, hsbar_uniq⟩ :=
    existsUnique_isLQNashEquilibrium θ α hQ_pos hAbar_diag hAssump
  refine ⟨sbar, ⟨hsbar, ?_⟩, fun s' ⟨hs', _⟩ ↦ hsbar_uniq s' hs'⟩
  exact measureReal_epsNash_ge_of_entrywise_indep θ α
    (fun i j ↦ (hA_meas k).eval_matrix) (hA_row_indep k) (hA_mat k) (hA_mean k)
    hAssump.1 hsbar hδ

end Papers.arxiv_2309_07871
