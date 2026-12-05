module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu, Daniel M. Tartakovsky, "Learning
   Nonautonomous Systems via Dynamic Mode Decomposition", arXiv:2306.15618 (v1),
   https://arxiv.org/abs/2306.15618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Parameterization and Modified Nonautonomous Dynamical Systems

This module formalizes under standard Lean axioms the continuous-time and discrete-time theory of
locally parameterized nonautonomous dynamical systems from Sections 2, 3.1, and 3.2.1 of Hannah Lu
and Daniel M. Tartakovsky, *Learning Nonautonomous Systems via Dynamic Mode Decomposition*
(`arXiv:2306.15618v1`).

Given a nonautonomous ordinary differential equation on a real Banach state space $E$ (with
finite-dimensional Euclidean specialization $\mathbb{R}^{N_S}$) driven by a time-dependent external
input $\Gamma : \mathbb{R} \to U$ on a uniform temporal grid $t_k = k \Delta t$, the external input
is approximated on each local window $[t_k, t_{k+1}]$ in a prescribed analytical basis
$\{b_j\}_{j=1}^{N_{\mathrm{par}}}$ with parameter vector
$\mathbf{p}_k \in \mathbb{R}^{N_{\mathrm{par}}}$ and assembled globally via closed-interval
indicator functions. Because adjacent closed intervals overlap only at finitely many grid points (a
set of Lebesgue measure zero), the resulting modified Carathéodory system decomposes on each step
$[t_k, t_{k+1}]$ into an autonomous parametric flow map
$\tilde{\boldsymbol{\Phi}}_{\Delta t}(\tilde{\mathbf{S}}(t_k), \mathbf{p}_k)$, with quantitative
Grönwall stability bounds in terms of the input approximation error $\|\Gamma - \tilde{\Gamma}\|$
and a canonical single-index re-ordering of multi-trajectory snapshot datasets.

## Main declarations

* `Papers.arxiv_2306_15618.StateSpace`, `Papers.arxiv_2306_15618.timeGrid`,
  `Papers.arxiv_2306_15618.IsNonautonomousODESolution`: Euclidean state-space specialization,
  uniform time grid $t_k = k \Delta t$, and integral (Carathéodory) ODE solutions on $[0, T]$.
* `Papers.arxiv_2306_15618.isNonautonomousODESolution_of_hasDerivWithinAt`,
  `Papers.arxiv_2306_15618.isNonautonomousODESolution_of_hasDerivAt`: bridge from classical
  differential solutions to integral ODE solutions via the fundamental theorem of calculus.
* `Papers.arxiv_2306_15618.IsNonautonomousODESolution.step_eq_add_intervalIntegral`,
  `Papers.arxiv_2306_15618.IsNonautonomousODESolution.step_eq_add_shifted_intervalIntegral`:
  exact discrete-time step integral identities over $[t_k, t_k + \Delta t]$ and $[0, \Delta t]$.
* `Papers.arxiv_2306_15618.localParamInput`, `Papers.arxiv_2306_15618.lagrangeLocalBasis`,
  `Papers.arxiv_2306_15618.localParamInput_lagrangeLocalBasis_node`: local basis input
  parameterization and Lagrange nodal interpolation with exact nodal reproduction.
* `Papers.arxiv_2306_15618.intervalIndicator`, `Papers.arxiv_2306_15618.globalParamInput`,
  `Papers.arxiv_2306_15618.globalParamInput_shift_of_mem_Ioo`,
  `Papers.arxiv_2306_15618.globalParamInput_shift_ae_eq`: closed-interval indicator and global
  piecewise input parameterization with exact interior and almost-everywhere window restriction.
* `Papers.arxiv_2306_15618.exists_isNonautonomousODESolution_of_integrableOn`,
  `Papers.arxiv_2306_15618.exists_isNonautonomousODESolution`,
  `Papers.arxiv_2306_15618.eqOn_of_isNonautonomousODESolution`: nonlinear Carathéodory existence
  and uniqueness on $[0, T]$ via iterated Picard contractions.
* `Papers.arxiv_2306_15618.isNonautonomousODESolution_congr_ae`,
  `Papers.arxiv_2306_15618.norm_sub_of_isNonautonomousODESolution_le`: almost-everywhere input
  equivalence between the modified and original systems and Grönwall input-perturbation stability.
* `Papers.arxiv_2306_15618.localParamFlow`,
  `Papers.arxiv_2306_15618.lipschitzWith_localParamFlow`,
  `Papers.arxiv_2306_15618.modified_solution_step_eq_localParamFlow`,
  `Papers.arxiv_2306_15618.exists_modified_isNonautonomousODESolution`,
  `Papers.arxiv_2306_15618.norm_step_sub_localParamFlow_le`: local parametric flow operator
  $\tilde{\boldsymbol{\Phi}}_{\Delta t}$, Lipschitz continuity, exact step decomposition of any
  modified trajectory, global modified trajectory existence, and one-step training approximation
  error bound.
* `Papers.arxiv_2306_15618.totalMCParams`, `Papers.arxiv_2306_15618.mcIndexEquiv`,
  `Papers.arxiv_2306_15618.iUnion_iUnion_eq_iUnion_mcIndexEquiv`,
  `Papers.arxiv_2306_15618.sum_sum_eq_sum_mcIndexEquiv`: single-index equivalence, set-union
  re-indexing, and snapshot-count conservation for multi-trajectory training datasets.
* `Papers.arxiv_2306_15618.exists_stateSpace_two_lagrange_benchmark`: concrete intended-domain
  benchmark on `StateSpace 2` ($\mathbb{R}^2$) with quadratic time-varying input and two-node
  Lagrange basis.

## Source correspondence

* Section 2, `\label{eq:ODEs}`: `StateSpace`, `IsNonautonomousODESolution`,
  `isNonautonomousODESolution_of_hasDerivWithinAt`, `isNonautonomousODESolution_of_hasDerivAt`.
* Section 3.1, `\label{eq:HFM-dis}`: `timeGrid`, `IsNonautonomousODESolution.shift`,
  `IsNonautonomousODESolution.step_intervalIntegrable`,
  `IsNonautonomousODESolution.step_shifted_intervalIntegrable`,
  `IsNonautonomousODESolution.step_eq_add_intervalIntegral`,
  `IsNonautonomousODESolution.step_eq_add_shifted_intervalIntegral`.
* Section 3.1, `\label{eq:global_par}`:
  `localParamInput`, `lagrangeLocalBasis`, `localParamInput_lagrangeLocalBasis_node`,
  `intervalIndicator`, `globalParamInput`, `globalParamInput_shift_of_mem_Ioo`.
* Section 3.1, `\label{eq:modified-HFM-dis}`:
  `exists_isNonautonomousODESolution`, `eqOn_of_isNonautonomousODESolution`,
  `isNonautonomousODESolution_congr_ae`, `norm_sub_of_isNonautonomousODESolution_le`,
  `exists_localParamInput_isNonautonomousODESolution`, `localParamFlow`,
  `modified_solution_step_eq_localParamFlow`, `exists_modified_isNonautonomousODESolution`,
  `exists_stateSpace_two_lagrange_benchmark`.
* Section 3.2.1, `\label{eq:data_test}`: `norm_step_sub_localParamFlow_le`,
  `totalMCParams`, `mcIndexEquiv`, `iUnion_iUnion_eq_iUnion_mcIndexEquiv`,
  `sum_sum_eq_sum_mcIndexEquiv`, `iteratedLocalParamFlow`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Nat NNReal Topology

namespace Papers.arxiv_2306_15618

/-! ### Uniform Time Grid and Nonautonomous ODE Integral Solutions -/

/-- Finite-dimensional Euclidean state space $\mathbb{R}^{N_S}$ of spatially discretized state
vectors. -/
abbrev StateSpace (nS : ℕ) : Type := EuclideanSpace ℝ (Fin nS)

/-- Uniform discrete time grid $t_k = k \Delta t$ for step size $\Delta t$ and index $k$. -/
def timeGrid (dt : ℝ) (k : ℕ) : ℝ := (k : ℝ) * dt

/-- Definitional unfolding of `timeGrid`. -/
theorem timeGrid_def (dt : ℝ) (k : ℕ) : timeGrid dt k = (k : ℝ) * dt := rfl

/-- The initial grid point $t_0$ is $0$. -/
@[simp, grind =]
theorem timeGrid_zero (dt : ℝ) : timeGrid dt 0 = 0 := by simp [timeGrid]

/-- The first grid point $t_1$ equals the step size $\Delta t$. -/
@[simp, grind =]
theorem timeGrid_one (dt : ℝ) : timeGrid dt 1 = dt := by simp [timeGrid]

/-- Stepping forward by one index advances `timeGrid` by $\Delta t$. -/
theorem timeGrid_succ (dt : ℝ) (k : ℕ) : timeGrid dt (k + 1) = timeGrid dt k + dt := by
  simp only [timeGrid, Nat.cast_add, Nat.cast_one]; ring

/-- Additivity of `timeGrid` in the step index. -/
theorem timeGrid_add (dt : ℝ) (j k : ℕ) :
    timeGrid dt (j + k) = timeGrid dt j + timeGrid dt k := by
  simp only [timeGrid, Nat.cast_add]; ring

/-- Every grid point is nonnegative when $\Delta t \ge 0$. -/
theorem timeGrid_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (k : ℕ) : 0 ≤ timeGrid dt k :=
  mul_nonneg (Nat.cast_nonneg k) hdt

/-- Monotonicity of `timeGrid` for $\Delta t \ge 0$. -/
theorem timeGrid_mono {dt : ℝ} (hdt : 0 ≤ dt) : Monotone (timeGrid dt) :=
  fun _ _ hjk ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hdt

/-- Strict monotonicity of `timeGrid` for $\Delta t > 0$. -/
theorem timeGrid_strictMono {dt : ℝ} (hdt : 0 < dt) : StrictMono (timeGrid dt) :=
  fun _ _ hjk ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) hdt

/-- For $\Delta t \ge 0$ and $k \le N_T$, the grid point $t_k$ lies in $[0, t_{N_T}]$. -/
theorem timeGrid_mem_Icc {dt : ℝ} {k nT : ℕ} (hdt : 0 ≤ dt) (hk : k ≤ nT) :
    timeGrid dt k ∈ Icc 0 (timeGrid dt nT) :=
  ⟨timeGrid_nonneg hdt k, timeGrid_mono hdt hk⟩

/-- Integral (Carathéodory) solution on $[0, T]$ of the nonautonomous initial value problem
$\frac{\mathrm{d}\mathbf{S}}{\mathrm{d}t}(t) = \boldsymbol{\Phi}(\mathbf{S}(t), \Gamma(t))$ with
initial state $\mathbf{S}(0) = \mathbf{S}_0$, guarding Bochner interval integrability on $[0, t]$
at every $t \in [0, T]$. -/
def IsNonautonomousODESolution {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → U → E) (Γ : ℝ → U) (S₀ : E) (T : ℝ) (S : ℝ → E) : Prop :=
  ContinuousOn S (Icc 0 T) ∧ S 0 = S₀ ∧
    ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume 0 t ∧
        S t = S₀ + ∫ τ in (0 : ℝ)..t, Φ (S τ) (Γ τ)

/-- Definitional unfolding of `IsNonautonomousODESolution`. -/
theorem isNonautonomousODESolution_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → U → E) (Γ : ℝ → U) (S₀ : E) (T : ℝ) (S : ℝ → E) :
    IsNonautonomousODESolution Φ Γ S₀ T S =
      (ContinuousOn S (Icc 0 T) ∧ S 0 = S₀ ∧
        ∀ t ∈ Icc 0 T,
          IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume 0 t ∧
            S t = S₀ + ∫ τ in (0 : ℝ)..t, Φ (S τ) (Γ τ)) := rfl

/-- Characterization of `IsNonautonomousODESolution` on $[0, T]$. -/
@[simp, grind =]
theorem isNonautonomousODESolution_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → U → E) (Γ : ℝ → U) (S₀ : E) (T : ℝ) (S : ℝ → E) :
    IsNonautonomousODESolution Φ Γ S₀ T S ↔
      ContinuousOn S (Icc 0 T) ∧ S 0 = S₀ ∧
        ∀ t ∈ Icc 0 T,
          IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume 0 t ∧
            S t = S₀ + ∫ τ in (0 : ℝ)..t, Φ (S τ) (Γ τ) := Iff.rfl

section SolutionAPI

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : E → U → E} {Γ : ℝ → U} {S₀ : E} {T : ℝ} {S : ℝ → E}

/-- Continuity of a nonautonomous ODE solution on $[0, T]$. -/
theorem IsNonautonomousODESolution.continuousOn
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S) : ContinuousOn S (Icc 0 T) := hS.1

/-- Initial value $\mathbf{S}(0) = \mathbf{S}_0$ of a nonautonomous ODE solution. -/
theorem IsNonautonomousODESolution.initial
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S) : S 0 = S₀ := hS.2.1

/-- Interval integrability of $\tau \mapsto \boldsymbol{\Phi}(\mathbf{S}(\tau), \Gamma(\tau))$ on
$[0, t]$ for every $t \in [0, T]$. -/
theorem IsNonautonomousODESolution.intervalIntegrable
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume 0 t := (hS.2.2 t ht).1

/-- Integral representation $\mathbf{S}(t) = \mathbf{S}_0 + \int_0^t \boldsymbol{\Phi}$ on
$[0, T]$. -/
theorem IsNonautonomousODESolution.eq_add_intervalIntegral
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    S t = S₀ + ∫ τ in (0 : ℝ)..t, Φ (S τ) (Γ τ) := (hS.2.2 t ht).2

/-- Restriction of a nonautonomous ODE solution from $[0, T_2]$ to $[0, T_1]$ for $T_1 \le T_2$. -/
theorem IsNonautonomousODESolution.mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hS : IsNonautonomousODESolution Φ Γ S₀ T₂ S) :
    IsNonautonomousODESolution Φ Γ S₀ T₁ S :=
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  ⟨hS.continuousOn.mono hsub, hS.initial, fun t ht ↦ hS.2.2 t (hsub ht)⟩

/-- Time-translation of an ODE solution on $[0, T]$ to a local window $[0, d]$ starting at
$a \ge 0$ with $a + d \le T$. -/
theorem IsNonautonomousODESolution.shift {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d ≤ T)
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S) :
    IsNonautonomousODESolution Φ (fun τ ↦ Γ (a + τ)) (S a) d (fun τ ↦ S (a + τ)) := by
  have hmaps : MapsTo (fun τ ↦ a + τ) (Icc 0 d) (Icc 0 T) :=
    fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨hS.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps,
    by simp, fun t ht ↦ ?_⟩
  dsimp only
  have ha_mem : a ∈ Icc 0 T := ⟨ha, by linarith⟩
  have hat_mem : a + t ∈ Icc 0 T := hmaps ht
  have hint_a_at := (hS.intervalIntegrable ha_mem).symm.trans (hS.intervalIntegrable hat_mem)
  have hint_loc : IntervalIntegrable (fun τ ↦ Φ (S (a + τ)) (Γ (a + τ))) volume 0 t := by
    simpa only [sub_self, add_sub_cancel_left] using hint_a_at.comp_add_left a
  refine ⟨hint_loc, ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hS.intervalIntegrable ha_mem) hint_a_at
  rw [hS.eq_add_intervalIntegral hat_mem, hS.eq_add_intervalIntegral ha_mem, ← hadj, ← add_assoc]
  congr 1
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (fun s ↦ Φ (S s) (Γ s)) a (a := 0) (b := t)).symm

/-- On the degenerate horizon $T = 0$, solving the integral ODE is equivalent to $\mathbf{S}(0) =
\mathbf{S}_0$. -/
@[grind =]
theorem isNonautonomousODESolution_zero_iff :
    IsNonautonomousODESolution Φ Γ S₀ 0 S ↔ S 0 = S₀ := by
  rw [isNonautonomousODESolution_iff, Icc_self]
  refine ⟨fun h ↦ h.2.1, fun h0 ↦ ⟨continuousOn_singleton S 0, h0, fun t ht ↦ ?_⟩⟩
  rw [mem_singleton_iff.mp ht]
  exact ⟨IntervalIntegrable.refl, by simp [h0]⟩

/-- Classical differential solutions on $[0, T]$ (with derivative within $[0, T]$ and continuous
composite vector field) satisfy `IsNonautonomousODESolution`. -/
theorem isNonautonomousODESolution_of_hasDerivWithinAt [CompleteSpace E]
    (hS₀ : S 0 = S₀) (hΦ_cont : ContinuousOn (fun τ ↦ Φ (S τ) (Γ τ)) (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt S (Φ (S t) (Γ t)) (Icc 0 T) t) :
    IsNonautonomousODESolution Φ Γ S₀ T S := by
  have hS_cont : ContinuousOn S (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  refine ⟨hS_cont, hS₀, fun t ht ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume 0 t :=
    (hΦ_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  refine ⟨hint, ?_⟩
  have hderiv_Ioo : ∀ τ ∈ Ioo 0 t, HasDerivAt S (Φ (S τ) (Γ τ)) τ := fun τ hτ ↦
    (hderiv τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hS_cont.mono hsub) hderiv_Ioo hint,
    hS₀, add_sub_cancel]

/-- Classical differential solutions on $[0, T]$ with two-sided `HasDerivAt` and continuous
composite vector field satisfy `IsNonautonomousODESolution`. -/
theorem isNonautonomousODESolution_of_hasDerivAt [CompleteSpace E]
    (hS₀ : S 0 = S₀) (hΦ_cont : ContinuousOn (fun τ ↦ Φ (S τ) (Γ τ)) (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt S (Φ (S t) (Γ t)) t) :
    IsNonautonomousODESolution Φ Γ S₀ T S :=
  isNonautonomousODESolution_of_hasDerivWithinAt hS₀ hΦ_cont
    fun t ht ↦ (hderiv t ht).hasDerivWithinAt

/-- Conversely, when $\tau \mapsto \boldsymbol{\Phi}(\mathbf{S}(\tau), \Gamma(\tau))$ is continuous
on $[0, T]$, any integral ODE solution has classical derivative $\boldsymbol{\Phi}(\mathbf{S}(t),
\Gamma(t))$ at every interior time $t \in (0, T)$. -/
theorem IsNonautonomousODESolution.hasDerivAt_of_mem_Ioo [CompleteSpace E]
    (hS : IsNonautonomousODESolution Φ Γ S₀ T S)
    (hΦ_cont : ContinuousOn (fun τ ↦ Φ (S τ) (Γ τ)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt S (Φ (S t) (Γ t)) t := by
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hmeas_at : StronglyMeasurableAtFilter (fun τ ↦ Φ (S τ) (Γ τ)) (𝓝 t) :=
    (hΦ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_eq_nhds.mpr hnhds ▸ le_rfl)
  refine ((intervalIntegral.integral_hasStrictDerivAt_right
    (hS.intervalIntegrable (Ioo_subset_Icc_self ht)) hmeas_at
    (hΦ_cont.continuousAt hnhds)).hasDerivAt.const_add S₀).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with u hu using hS.eq_add_intervalIntegral hu

/-- Interval integrability of $\tau \mapsto \boldsymbol{\Phi}(\mathbf{S}(\tau), \Gamma(\tau))$ over
each discrete step $[t_k, t_k + \Delta t]$ for $0 \le \Delta t$ and $k < N_T$. -/
theorem IsNonautonomousODESolution.step_intervalIntegrable {dt : ℝ} {k nT : ℕ}
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S) (hdt : 0 ≤ dt) (hk : k < nT) :
    IntervalIntegrable (fun τ ↦ Φ (S τ) (Γ τ)) volume (timeGrid dt k) (timeGrid dt k + dt) := by
  rw [← timeGrid_succ]
  exact (hS.intervalIntegrable (timeGrid_mem_Icc hdt hk.le)).symm.trans
    (hS.intervalIntegrable (timeGrid_mem_Icc hdt (Nat.succ_le_of_lt hk)))

/-- Interval integrability of the shifted vector field over $[0, \Delta t]$. -/
theorem IsNonautonomousODESolution.step_shifted_intervalIntegrable {dt : ℝ} {k nT : ℕ}
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S) (hdt : 0 ≤ dt) (hk : k < nT) :
    IntervalIntegrable (fun τ ↦ Φ (S (timeGrid dt k + τ)) (Γ (timeGrid dt k + τ))) volume 0 dt :=
  (hS.shift (timeGrid_nonneg hdt k) hdt
    (timeGrid_succ dt k ▸ timeGrid_mono hdt (Nat.succ_le_of_lt hk))).intervalIntegrable
    ⟨hdt, le_rfl⟩

/-- Discrete-time step integral identity on $[t_k, t_k + \Delta t]$:
$\mathbf{S}(t_{k+1}) = \mathbf{S}(t_k) + \int_{t_k}^{t_k + \Delta t}
\boldsymbol{\Phi}(\mathbf{S}(\tau), \Gamma(\tau))\,\mathrm{d}\tau$. -/
theorem IsNonautonomousODESolution.step_eq_add_intervalIntegral {dt : ℝ} {k nT : ℕ}
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S) (hdt : 0 ≤ dt) (hk : k < nT) :
    S (timeGrid dt (k + 1)) =
      S (timeGrid dt k) + ∫ τ in timeGrid dt k..(timeGrid dt k + dt), Φ (S τ) (Γ τ) := by
  have hk_mem := timeGrid_mem_Icc hdt hk.le
  have hk1_mem := timeGrid_mem_Icc hdt (Nat.succ_le_of_lt hk)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hS.intervalIntegrable hk_mem)
    (timeGrid_succ dt k ▸ hS.step_intervalIntegrable hdt hk)
  rw [hS.eq_add_intervalIntegral hk1_mem, hS.eq_add_intervalIntegral hk_mem, ← hadj,
    timeGrid_succ, add_assoc]

/-- Shifted discrete-time step integral identity on $[0, \Delta t]$:
$\mathbf{S}(t_{k+1}) = \mathbf{S}(t_k) + \int_0^{\Delta t}
\boldsymbol{\Phi}(\mathbf{S}(t_k + \tau), \Gamma(t_k + \tau))\,\mathrm{d}\tau$. -/
theorem IsNonautonomousODESolution.step_eq_add_shifted_intervalIntegral {dt : ℝ} {k nT : ℕ}
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S) (hdt : 0 ≤ dt) (hk : k < nT) :
    S (timeGrid dt (k + 1)) =
      S (timeGrid dt k) +
        ∫ τ in (0 : ℝ)..dt, Φ (S (timeGrid dt k + τ)) (Γ (timeGrid dt k + τ)) := by
  simpa only [timeGrid_succ] using
    (hS.shift (timeGrid_nonneg hdt k) hdt
      (timeGrid_succ dt k ▸ timeGrid_mono hdt (Nat.succ_le_of_lt hk))).eq_add_intervalIntegral
      ⟨hdt, le_rfl⟩

end SolutionAPI

/-! ### Local and Global Basis Input Parameterization -/

section Parameterization

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Local basis parameterization
$\tilde{\Gamma}_k(\tau; \mathbf{p}_k) = \sum_{j=1}^{N_{\mathrm{par}}} p_k^j b_j(\tau)$ of an
external input on $[0, \Delta t]$ in a normed input space $U$. -/
def localParamInput {nPar : ℕ} (b : Fin nPar → ℝ → U) (p_k : Fin nPar → ℝ) (τ : ℝ) : U :=
  ∑ j, p_k j • b j τ

/-- Definitional unfolding of `localParamInput`. -/
theorem localParamInput_def {nPar : ℕ} (b : Fin nPar → ℝ → U) (p_k : Fin nPar → ℝ) (τ : ℝ) :
    localParamInput b p_k τ = ∑ j, p_k j • b j τ := rfl

/-- Vanishing of `localParamInput` at the zero parameter vector. -/
@[simp, grind =]
theorem localParamInput_zero_params {nPar : ℕ} (b : Fin nPar → ℝ → U) (τ : ℝ) :
    localParamInput b 0 τ = 0 := by simp [localParamInput]

/-- Additivity of `localParamInput` in the parameter vector $\mathbf{p}_k$. -/
theorem localParamInput_add_params {nPar : ℕ} (b : Fin nPar → ℝ → U) (p₁ p₂ : Fin nPar → ℝ)
    (τ : ℝ) :
    localParamInput b (p₁ + p₂) τ = localParamInput b p₁ τ + localParamInput b p₂ τ := by
  simp only [localParamInput, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Homogeneity of `localParamInput` with respect to real scaling of $\mathbf{p}_k$. -/
theorem localParamInput_smul_params {nPar : ℕ} (b : Fin nPar → ℝ → U) (c : ℝ)
    (p_k : Fin nPar → ℝ) (τ : ℝ) :
    localParamInput b (c • p_k) τ = c • localParamInput b p_k τ := by
  simp only [localParamInput, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Evaluation of `localParamInput` at fixed $\tau$ as an $\mathbb{R}$-linear map in
$\mathbf{p}_k$. -/
def localParamInputLinearMap {nPar : ℕ} (b : Fin nPar → ℝ → U) (τ : ℝ) :
    (Fin nPar → ℝ) →ₗ[ℝ] U where
  toFun p_k := localParamInput b p_k τ
  map_add' p₁ p₂ := localParamInput_add_params b p₁ p₂ τ
  map_smul' c p_k := localParamInput_smul_params b c p_k τ

/-- Pointwise evaluation of `localParamInputLinearMap`. -/
@[simp, grind =]
theorem localParamInputLinearMap_apply {nPar : ℕ} (b : Fin nPar → ℝ → U) (τ : ℝ)
    (p_k : Fin nPar → ℝ) : localParamInputLinearMap b τ p_k = localParamInput b p_k τ := rfl

/-- Continuity of `localParamInput` on $s$ when each basis function $b_j$ is continuous on $s$. -/
theorem continuousOn_localParamInput {nPar : ℕ} {b : Fin nPar → ℝ → U} {s : Set ℝ}
    (hb : ∀ j, ContinuousOn (b j) s) (p_k : Fin nPar → ℝ) :
    ContinuousOn (localParamInput b p_k) s :=
  continuousOn_finsetSum Finset.univ fun j _ ↦ (hb j).const_smul (p_k j)

/-- Continuity of `localParamInput` on $[0, \Delta t]$ when each $b_j$ is continuous there. -/
theorem continuousOn_localParamInput_Icc {nPar : ℕ} {b : Fin nPar → ℝ → U} {dt : ℝ}
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (p_k : Fin nPar → ℝ) :
    ContinuousOn (localParamInput b p_k) (Icc 0 dt) :=
  continuousOn_localParamInput hb p_k

/-- Global continuity of `localParamInput` when each basis function $b_j$ is continuous. -/
theorem continuous_localParamInput {nPar : ℕ} {b : Fin nPar → ℝ → U}
    (hb : ∀ j, Continuous (b j)) (p_k : Fin nPar → ℝ) : Continuous (localParamInput b p_k) :=
  continuous_finsetSum Finset.univ fun j _ ↦ (hb j).const_smul (p_k j)

end Parameterization

/-- Scalar-input specialization ($U = \mathbb{R}$) of `localParamInput` via real multiplication. -/
theorem localParamInput_real_apply {nPar : ℕ} (b : Fin nPar → ℝ → ℝ) (p_k : Fin nPar → ℝ)
    (τ : ℝ) : localParamInput b p_k τ = ∑ j, p_k j * b j τ := rfl

/-- Lagrange nodal basis functions $b_j(\tau) = \ell_j(\tau)$ associated with interpolation nodes
$\{\tau_j\}_{j=1}^{N_{\mathrm{par}}} \subset \mathbb{R}$. -/
noncomputable def lagrangeLocalBasis {nPar : ℕ} (nodes : Fin nPar → ℝ) (j : Fin nPar) (τ : ℝ) :
    ℝ :=
  (Lagrange.basis Finset.univ nodes j).eval τ

/-- Definitional unfolding of `lagrangeLocalBasis`. -/
theorem lagrangeLocalBasis_def {nPar : ℕ} (nodes : Fin nPar → ℝ) (j : Fin nPar) (τ : ℝ) :
    lagrangeLocalBasis nodes j τ = (Lagrange.basis Finset.univ nodes j).eval τ := rfl

/-- Every Lagrange basis function is continuous on $\mathbb{R}$. -/
theorem continuous_lagrangeLocalBasis {nPar : ℕ} (nodes : Fin nPar → ℝ) (j : Fin nPar) :
    Continuous (lagrangeLocalBasis nodes j) :=
  (Lagrange.basis Finset.univ nodes j).continuous

/-- Every Lagrange basis function is continuous on $[0, \Delta t]$. -/
theorem continuousOn_lagrangeLocalBasis {nPar : ℕ} (nodes : Fin nPar → ℝ) (dt : ℝ)
    (j : Fin nPar) : ContinuousOn (lagrangeLocalBasis nodes j) (Icc 0 dt) :=
  (continuous_lagrangeLocalBasis nodes j).continuousOn

/-- Cardinal Kronecker property of `lagrangeLocalBasis` at its own node when nodes are distinct. -/
theorem lagrangeLocalBasis_self {nPar : ℕ} {nodes : Fin nPar → ℝ}
    (hnodes : Function.Injective nodes) (i : Fin nPar) :
    lagrangeLocalBasis nodes i (nodes i) = 1 :=
  Lagrange.eval_basis_self hnodes.injOn (Finset.mem_univ i)

/-- Vanishing of `lagrangeLocalBasis` at distinct interpolation nodes. -/
theorem lagrangeLocalBasis_of_ne {nPar : ℕ} (nodes : Fin nPar → ℝ) {i j : Fin nPar} (hij : j ≠ i) :
    lagrangeLocalBasis nodes j (nodes i) = 0 :=
  Lagrange.eval_basis_of_ne hij (Finset.mem_univ i)

/-- Agreement between `localParamInput` in the Lagrange basis and evaluation of
`Lagrange.interpolate`. -/
theorem localParamInput_lagrangeLocalBasis_eq_eval_interpolate {nPar : ℕ} (nodes : Fin nPar → ℝ)
    (p_k : Fin nPar → ℝ) (τ : ℝ) :
    localParamInput (lagrangeLocalBasis nodes) p_k τ =
      (Lagrange.interpolate Finset.univ nodes p_k).eval τ := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, localParamInput_real_apply,
    lagrangeLocalBasis_def]

/-- Nodal exactness of Lagrange local parameterization: sampling $f$ at distinct nodes reproduces
$f(\tau_i)$ at every node $\tau_i$. -/
theorem localParamInput_lagrangeLocalBasis_node {nPar : ℕ} {nodes : Fin nPar → ℝ}
    (hnodes : Function.Injective nodes) (f : ℝ → ℝ) (i : Fin nPar) :
    localParamInput (lagrangeLocalBasis nodes) (fun j ↦ f (nodes j)) (nodes i) = f (nodes i) := by
  rw [localParamInput_lagrangeLocalBasis_eq_eval_interpolate]
  exact Lagrange.eval_interpolate_at_node (fun j ↦ f (nodes j)) hnodes.injOn (Finset.mem_univ i)

/-- Closed-interval indicator function $\mathbb{I}_{[a, b]}(t)$ equal to $1$ on $[a, b]$ and $0$
outside $[a, b]$. -/
noncomputable def intervalIndicator (a b t : ℝ) : ℝ :=
  (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t

/-- Definitional unfolding of `intervalIndicator`. -/
theorem intervalIndicator_def (a b t : ℝ) :
    intervalIndicator a b t = (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t := by rfl

/-- `intervalIndicator a b t = 1` when $t \in [a, b]$. -/
@[simp, grind =]
theorem intervalIndicator_of_mem {a b t : ℝ} (ht : t ∈ Icc a b) :
    intervalIndicator a b t = 1 := indicator_of_mem ht _

/-- `intervalIndicator a b t = 0` when $t \notin [a, b]$. -/
@[simp, grind =]
theorem intervalIndicator_of_notMem {a b t : ℝ} (ht : t ∉ Icc a b) :
    intervalIndicator a b t = 0 := indicator_of_notMem ht _

section GlobalParameterization

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Global piecewise parameterization $\tilde{\Gamma}(t; \mathbf{p}) =
\sum_{k=0}^{N_T - 1} \mathbb{I}_{[t_k, t_{k+1}]}(t) \tilde{\Gamma}_k(t - t_k; \mathbf{p}_k)$ of a
time-dependent external input across $N_T$ time intervals. -/
noncomputable def globalParamInput {nT nPar : ℕ} (dt : ℝ) (b : Fin nPar → ℝ → U)
    (p : Fin nT → Fin nPar → ℝ) (t : ℝ) : U :=
  ∑ k : Fin nT,
    intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t •
      localParamInput b (p k) (t - timeGrid dt k.val)

/-- Definitional unfolding of `globalParamInput`. -/
theorem globalParamInput_def {nT nPar : ℕ} (dt : ℝ) (b : Fin nPar → ℝ → U)
    (p : Fin nT → Fin nPar → ℝ) (t : ℝ) :
    globalParamInput dt b p t =
      ∑ k : Fin nT,
        intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t •
          localParamInput b (p k) (t - timeGrid dt k.val) := by rfl

/-- On every open local window $\tau \in (0, \Delta t)$ with $\Delta t > 0$, the shifted global
parameterized input $\tilde{\Gamma}(t_k + \tau; \mathbf{p})$ coincides identically with the $k$-th
local parameterization $\tilde{\Gamma}_k(\tau; \mathbf{p}_k)$. -/
theorem globalParamInput_shift_of_mem_Ioo {nT nPar : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (b : Fin nPar → ℝ → U) (p : Fin nT → Fin nPar → ℝ) (k : Fin nT) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 dt) :
    globalParamInput dt b p (timeGrid dt k.val + τ) = localParamInput b (p k) τ := by
  rw [globalParamInput, Finset.sum_eq_single k]
  · have hmem : timeGrid dt k.val + τ ∈ Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1)) := by
      rw [timeGrid_succ]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [intervalIndicator_of_mem hmem, one_smul, add_sub_cancel_left]
  · intro m _ hmk
    have hnot : timeGrid dt k.val + τ ∉ Icc (timeGrid dt m.val) (timeGrid dt (m.val + 1)) := by
      intro hmem
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmk) with hlt | hgt
      · linarith [timeGrid_mono hdt.le (Nat.succ_le_of_lt hlt), hmem.2, hτ.1]
      · linarith [timeGrid_mono hdt.le (Nat.succ_le_of_lt hgt), timeGrid_succ dt k.val,
          hmem.1, hτ.2]
    rw [intervalIndicator_of_notMem hnot, zero_smul]
  · exact fun hk_univ ↦ absurd (Finset.mem_univ k) hk_univ

/-- Almost-everywhere agreement on $[0, \Delta t]$ between the shifted global parameterized input
$\tau \mapsto \tilde{\Gamma}(t_k + \tau; \mathbf{p})$ and $\tilde{\Gamma}_k(\cdot; \mathbf{p}_k)$
for all $\Delta t \ge 0$. -/
theorem globalParamInput_shift_ae_eq {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    (b : Fin nPar → ℝ → U) (p : Fin nT → Fin nPar → ℝ) (k : Fin nT) :
    (fun τ ↦ globalParamInput dt b p (timeGrid dt k.val + τ)) =ᵐ[volume.restrict (Icc 0 dt)]
      localParamInput b (p k) := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp [Icc_self, Filter.EventuallyEq]
  · rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact globalParamInput_shift_of_mem_Ioo hdt_pos b p k hτ

/-- Interval integral congruence on $[0, \Delta t]$ when replacing the shifted global input
$\tilde{\Gamma}(t_k + \tau; \mathbf{p})$ by $\tilde{\Gamma}_k(\tau; \mathbf{p}_k)$. -/
theorem intervalIntegral_globalParamInput_shift_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) (Φ : E → U → E) (S_loc : ℝ → E)
    (b : Fin nPar → ℝ → U) (p : Fin nT → Fin nPar → ℝ) (k : Fin nT) :
    (∫ τ in (0 : ℝ)..dt, Φ (S_loc τ) (globalParamInput dt b p (timeGrid dt k.val + τ))) =
      ∫ τ in (0 : ℝ)..dt, Φ (S_loc τ) (localParamInput b (p k) τ) := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp
  · exact intervalIntegral.integral_congr_Ioo_of_le hdt fun τ hτ ↦
      congrArg (Φ (S_loc τ)) (globalParamInput_shift_of_mem_Ioo hdt_pos b p k hτ)

private theorem globalParamInput_summand_eq_indicator {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {b : Fin nPar → ℝ → U} (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (p : Fin nT → Fin nPar → ℝ) (k : Fin nT) :
    ∃ g : C(Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1)), U),
      (fun t ↦ intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t •
        localParamInput b (p k) (t - timeGrid dt k.val)) =
      (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))).indicator
        (IccExtend (timeGrid_mono hdt (Nat.le_succ k.val)) g) := by
  have hle : timeGrid dt k.val ≤ timeGrid dt (k.val + 1) := timeGrid_mono hdt (Nat.le_succ k.val)
  have hmaps : MapsTo (fun t ↦ t - timeGrid dt k.val)
      (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))) (Icc 0 dt) := by
    intro t ht; rw [timeGrid_succ] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (fun t ↦ localParamInput b (p k) (t - timeGrid dt k.val))
      (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))) :=
    (continuousOn_localParamInput_Icc hb (p k)).comp
      (continuous_id.sub continuous_const).continuousOn hmaps
  let g : C(Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1)), U) :=
    ⟨(Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))).domRestrict
      (fun t ↦ localParamInput b (p k) (t - timeGrid dt k.val)), hcont.domRestrict⟩
  refine ⟨g, funext fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))
  · rw [intervalIndicator_of_mem ht, one_smul, indicator_of_mem ht, IccExtend_of_mem hle g ht]; rfl
  · rw [intervalIndicator_of_notMem ht, zero_smul, indicator_of_notMem ht]

/-- Almost-everywhere strong measurability of `globalParamInput` with respect to any measure on
$\mathbb{R}$ when $\Delta t \ge 0$ and each basis function $b_j$ is continuous on
$[0, \Delta t]$. -/
theorem aestronglyMeasurable_globalParamInput {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {b : Fin nPar → ℝ → U} (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (p : Fin nT → Fin nPar → ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (globalParamInput dt b p) μ := by
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  obtain ⟨g, hg⟩ := globalParamInput_summand_eq_indicator hdt hb p k
  rw [hg]
  exact g.continuous.Icc_extend'.aestronglyMeasurable.indicator measurableSet_Icc

/-- Uniform norm bound on `globalParamInput` over $[0, t_{N_T}]$ when $\Delta t \ge 0$ and each
basis function $b_j$ is continuous on $[0, \Delta t]$. -/
theorem exists_norm_globalParamInput_le {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {b : Fin nPar → ℝ → U} (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (p : Fin nT → Fin nPar → ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖globalParamInput dt b p t‖ ≤ M := by
  have hsum_bdd : ∀ k : Fin nT, ∃ M_k : ℝ, ∀ t : ℝ,
      ‖intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t •
        localParamInput b (p k) (t - timeGrid dt k.val)‖ ≤ M_k := by
    intro k
    obtain ⟨g, hg⟩ := globalParamInput_summand_eq_indicator hdt hb p k
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      g.continuous.Icc_extend'.continuousOn
    refine ⟨max C 0, fun t ↦ ?_⟩
    rw [congrFun hg t]
    by_cases ht : t ∈ Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))
    · rw [indicator_of_mem ht]; exact (hC t ht).trans (le_max_left C 0)
    · rw [indicator_of_notMem ht, norm_zero]; exact le_max_right C 0
  choose M_k hM_k using hsum_bdd
  exact ⟨∑ k : Fin nT, M_k k, fun t _ ↦
    (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ hM_k k t)⟩

end GlobalParameterization

/-- Scalar-input specialization ($U = \mathbb{R}$) of `globalParamInput` written with real
multiplication. -/
theorem globalParamInput_real_apply {nT nPar : ℕ} (dt : ℝ) (b : Fin nPar → ℝ → ℝ)
    (p : Fin nT → Fin nPar → ℝ) (t : ℝ) :
    globalParamInput dt b p t =
      ∑ k : Fin nT,
        localParamInput b (p k) (t - timeGrid dt k.val) *
          intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t := by
  simp only [globalParamInput, smul_eq_mul, mul_comm]

/-! ### Nonlinear Carathéodory Existence, Uniqueness, and Grönwall Stability -/

section CaratheodoryPicard

private theorem integrableOn_caratheodory_comp {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] {Φ : E → U → E} {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T)) {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun τ ↦ Φ (x τ) (Γ τ)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  have hmeas : AEStronglyMeasurable (fun τ ↦ Φ (x τ) (Γ τ)) (volume.restrict (Icc 0 T)) :=
    hΦ.comp_aestronglyMeasurable ((hx.aestronglyMeasurable measurableSet_Icc).prodMk hΓ_meas)
  refine ((continuousOn_const (c := (L_S : ℝ) * max C 0)).integrableOn_Icc.add
    hΦ₀_int.norm).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  calc ‖Φ (x τ) (Γ τ)‖ = ‖(Φ (x τ) (Γ τ) - Φ 0 (Γ τ)) + Φ 0 (Γ τ)‖ := by abel_nf
    _ ≤ ‖Φ (x τ) (Γ τ) - Φ 0 (Γ τ)‖ + ‖Φ 0 (Γ τ)‖ := norm_add_le _ _
    _ ≤ (L_S : ℝ) * ‖x τ - 0‖ + ‖Φ 0 (Γ τ)‖ := by
        gcongr; simpa only [dist_eq_norm] using (hL_S (Γ τ)).dist_le_mul (x τ) 0
    _ ≤ (L_S : ℝ) * max C 0 + ‖Φ 0 (Γ τ)‖ := by
        rw [sub_zero]; gcongr; exact (hC τ hτ).trans (le_max_left C 0)

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

private noncomputable def picardMap {Φ : E → U → E} {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0}
    (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T)) (S₀ : E)
    (y : C(Icc 0 T, E)) : C(Icc 0 T, E) where
  toFun t := S₀ + ∫ τ in (0 : ℝ)..(t : ℝ), Φ (IccExtend hT y τ) (Γ τ)
  continuous_toFun := by
    have hI : IntegrableOn (fun τ ↦ Φ (IccExtend hT y τ) (Γ τ)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact integrableOn_caratheodory_comp hΦ hL_S hΓ_meas hΦ₀_int
        y.continuous.Icc_extend'.continuousOn
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hT] at h
    exact continuous_const.add (h.comp_continuous continuous_subtype_val Subtype.prop)

private theorem dist_iterate_picardMap_le {Φ : E → U → E} {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0}
    (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T)) (S₀ : E) (n : ℕ)
    (y z : C(Icc 0 T, E)) (t : Icc 0 T) :
    dist ((picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀)^[n] y t)
        ((picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀)^[n] z t) ≤
      ((L_S : ℝ) * (t : ℝ)) ^ n / n ! * dist y z := by
  induction n generalizing t with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul] using ContinuousMap.dist_apply_le_dist t
  | succ n ih =>
    let P := picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀
    let Y := P^[n] y
    let Z := P^[n] z
    have hint : ∀ W : C(Icc 0 T, E),
        IntervalIntegrable (fun τ ↦ Φ (IccExtend hT W τ) (Γ τ)) volume 0 (t : ℝ) := fun W ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((integrableOn_caratheodory_comp hΦ hL_S hΓ_meas hΦ₀_int
          W.continuous.Icc_extend'.continuousOn).mono_set (Icc_subset_Icc_right t.2.2))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dist_eq_norm]
    change ‖(S₀ + ∫ τ in (0 : ℝ)..(t : ℝ), Φ (IccExtend hT Y τ) (Γ τ)) -
        (S₀ + ∫ τ in (0 : ℝ)..(t : ℝ), Φ (IccExtend hT Z τ) (Γ τ))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc ‖∫ s in (0 : ℝ)..(t : ℝ), (Φ (IccExtend hT Y s) (Γ s) - Φ (IccExtend hT Z s) (Γ s))‖
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (L_S : ℝ) * (((L_S : ℝ) * s) ^ n / n ! * dist y z) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          filter_upwards with s hs
          have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [IccExtend_of_mem hT Y hs', IccExtend_of_mem hT Z hs']
          have hlip : ‖Φ (Y ⟨s, hs'⟩) (Γ s) - Φ (Z ⟨s, hs'⟩) (Γ s)‖ ≤
              (L_S : ℝ) * dist (Y ⟨s, hs'⟩) (Z ⟨s, hs'⟩) := by
            rw [← dist_eq_norm]
            exact (hL_S (Γ s)).dist_le_mul (Y ⟨s, hs'⟩) (Z ⟨s, hs'⟩)
          exact hlip.trans (mul_le_mul_of_nonneg_left (ih ⟨s, hs'⟩) (NNReal.coe_nonneg L_S))
      _ = ((L_S : ℝ) * (t : ℝ)) ^ (n + 1) / (n + 1)! * dist y z := by
          have hpull : (∫ s in (0 : ℝ)..(t : ℝ),
              (L_S : ℝ) * (((L_S : ℝ) * s) ^ n / n ! * dist y z)) =
              (L_S : ℝ) ^ (n + 1) * dist y z / n ! * ∫ s in (0 : ℝ)..(t : ℝ), s ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [mul_pow, pow_succ]; ring
          rw [hpull, integral_pow, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

private theorem exists_contractingWith_iterate_picardMap {Φ : E → U → E} {Γ : ℝ → U} {T : ℝ}
    {L_S : ℝ≥0} (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T)) (S₀ : E) :
    ∃ (n : ℕ) (C : ℝ≥0),
      ContractingWith C (picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀)^[n] := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L_S : ℝ) * T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have h₀ : 0 ≤ ((L_S : ℝ) * T) ^ n / n ! := by positivity
  refine ⟨n, (((L_S : ℝ) * T) ^ n / n !).toNNReal, Real.toNNReal_lt_one.mpr hn,
    LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [Real.coe_toNNReal _ h₀, ContinuousMap.dist_le (mul_nonneg h₀ dist_nonneg)]
  intro t
  refine (dist_iterate_picardMap_le hT hΦ hL_S hΓ_meas hΦ₀_int S₀ n y z t).trans ?_
  have h₁ : 0 ≤ (L_S : ℝ) * (t : ℝ) := mul_nonneg (NNReal.coe_nonneg L_S) t.2.1
  have h₂ : (L_S : ℝ) * (t : ℝ) ≤ (L_S : ℝ) * T :=
    mul_le_mul_of_nonneg_left t.2.2 (NNReal.coe_nonneg L_S)
  gcongr

/-- **Nonlinear Carathéodory existence on $[0, T]$ (general normed input space).**
When $\boldsymbol{\Phi}$ is jointly continuous and uniformly $L_S$-Lipschitz in the state, $\Gamma$
is a.e. strongly measurable on $[0, T]$, and $t \mapsto \boldsymbol{\Phi}(0, \Gamma(t))$ is Bochner
integrable on $[0, T]$, every initial state $\mathbf{S}_0$ in a Banach space $E$ admits a global
solution on $[0, T]$. -/
theorem exists_isNonautonomousODESolution_of_integrableOn [CompleteSpace E] {Φ : E → U → E}
    {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0} (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T)) (S₀ : E) :
    ∃ S : ℝ → E, IsNonautonomousODESolution Φ Γ S₀ T S := by
  let _ : Nonempty C(Icc 0 T, E) := ⟨ContinuousMap.const _ S₀⟩
  obtain ⟨n, C, hC⟩ := exists_contractingWith_iterate_picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀
  let P := picardMap hT hΦ hL_S hΓ_meas hΦ₀_int S₀
  let y : C(Icc 0 T, E) := ContractingWith.fixedPoint (P^[n]) hC
  have hy : IsFixedPt P y := hC.isFixedPt_fixedPoint_iterate
  have hS_cont : ContinuousOn (IccExtend hT y) (Icc 0 T) := y.continuous.Icc_extend'.continuousOn
  have hI_all := integrableOn_caratheodory_comp hΦ hL_S hΓ_meas hΦ₀_int hS_cont
  have hsol : ∀ t ∈ Icc 0 T,
      IccExtend hT y t = S₀ + ∫ τ in (0 : ℝ)..t, Φ (IccExtend hT y τ) (Γ τ) := by
    intro t ht
    rw [IccExtend_of_mem hT y ht]
    conv_lhs => rw [← hy]
    rfl
  refine ⟨IccExtend hT y, hS_cont, ?_, fun t ht ↦ ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using hsol 0 (left_mem_Icc.mpr hT)
  · exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hI_all.mono_set (Icc_subset_Icc_right ht.2)), hsol t ht⟩

/-- **Nonlinear Carathéodory existence on $[0, T]$ for bounded measurable inputs.**
Over any Banach state space $E$ and proper normed input space $U$ (such as $\mathbb{R}$ or
$\mathbb{R}^{N_U}$), a bounded a.e. strongly measurable input $\Gamma$ on $[0, T]$ generates an
integral ODE solution for every initial state $\mathbf{S}_0 \in E$. -/
theorem exists_isNonautonomousODESolution [CompleteSpace E] [ProperSpace U] {Φ : E → U → E}
    {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0} (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 T, ‖Γ t‖ ≤ M) (S₀ : E) :
    ∃ S : ℝ → E, IsNonautonomousODESolution Φ Γ S₀ T S := by
  obtain ⟨M, hM⟩ := hΓ_bdd
  have hΦ₀_cont : Continuous (fun u ↦ Φ 0 u) := hΦ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : U) (max M 0)).exists_bound_of_continuousOn
    hΦ₀_cont.continuousOn
  have hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T) := by
    refine (continuousOn_const (c := max C₀ 0)).integrableOn_Icc.mono'
      (hΦ₀_cont.comp_aestronglyMeasurable hΓ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hmem : Γ τ ∈ Metric.closedBall (0 : U) (max M 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hM τ hτ).trans (le_max_left M 0)
    exact (hC₀ (Γ τ) hmem).trans (le_max_left C₀ 0)
  exact exists_isNonautonomousODESolution_of_integrableOn hT hΦ hL_S hΓ_meas hΦ₀_int S₀

/-- **Nonlinear Carathéodory existence on $[0, T]$ under joint Lipschitz bounds.**
When $\boldsymbol{\Phi}$ is Lipschitz in both state and input on arbitrary normed spaces $E, U$
(without assuming `ProperSpace U`), every bounded a.e. strongly measurable input $\Gamma$ admits a
solution on $[0, T]$. -/
theorem exists_isNonautonomousODESolution_of_lipschitzWith [CompleteSpace E] {Φ : E → U → E}
    {Γ : ℝ → U} {T : ℝ} {L_S L_Γ : ℝ≥0} (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 T, ‖Γ t‖ ≤ M) (S₀ : E) :
    ∃ S : ℝ → E, IsNonautonomousODESolution Φ Γ S₀ T S := by
  obtain ⟨M, hM⟩ := hΓ_bdd
  have hΦ₀_cont : Continuous (fun u ↦ Φ 0 u) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hΦ₀_int : IntegrableOn (fun τ ↦ Φ 0 (Γ τ)) (Icc 0 T) := by
    refine (continuousOn_const (c := (L_Γ : ℝ) * max M 0 + ‖Φ 0 0‖)).integrableOn_Icc.mono'
      (hΦ₀_cont.comp_aestronglyMeasurable hΓ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    calc ‖Φ 0 (Γ τ)‖ = ‖(Φ 0 (Γ τ) - Φ 0 0) + Φ 0 0‖ := by abel_nf
      _ ≤ ‖Φ 0 (Γ τ) - Φ 0 0‖ + ‖Φ 0 0‖ := norm_add_le _ _
      _ ≤ (L_Γ : ℝ) * ‖Γ τ - 0‖ + ‖Φ 0 0‖ := by
          gcongr; simpa only [dist_eq_norm] using (hL_Γ 0).dist_le_mul (Γ τ) 0
      _ ≤ (L_Γ : ℝ) * max M 0 + ‖Φ 0 0‖ := by
          rw [sub_zero]; gcongr; exact (hM τ hτ).trans (le_max_left M 0)
  exact exists_isNonautonomousODESolution_of_integrableOn hT hΦ hL_S hΓ_meas hΦ₀_int S₀

end CaratheodoryPicard

section CongruenceAndStability

private theorem integrableOn_norm_sub_of_bdd {U : Type*} [NormedAddCommGroup U]
    {Γ₁ Γ₂ : ℝ → U} {T : ℝ}
    (hΓ₁_meas : AEStronglyMeasurable Γ₁ (volume.restrict (Icc 0 T)))
    (hΓ₂_meas : AEStronglyMeasurable Γ₂ (volume.restrict (Icc 0 T)))
    (hΓ₁_bdd : ∃ M₁, ∀ t ∈ Icc 0 T, ‖Γ₁ t‖ ≤ M₁)
    (hΓ₂_bdd : ∃ M₂, ∀ t ∈ Icc 0 T, ‖Γ₂ t‖ ≤ M₂) :
    IntegrableOn (fun τ ↦ ‖Γ₁ τ - Γ₂ τ‖) (Icc 0 T) := by
  obtain ⟨M₁, hM₁⟩ := hΓ₁_bdd
  obtain ⟨M₂, hM₂⟩ := hΓ₂_bdd
  refine (continuousOn_const (c := max M₁ 0 + max M₂ 0)).integrableOn_Icc.mono'
    (hΓ₁_meas.sub hΓ₂_meas).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [norm_norm]
  exact (norm_sub_le _ _).trans
    (add_le_add ((hM₁ τ hτ).trans (le_max_left M₁ 0)) ((hM₂ τ hτ).trans (le_max_left M₂ 0)))

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Almost-everywhere input congruence.** If two external inputs $\Gamma_1$ and $\Gamma_2$ agree
almost everywhere on $[0, T]$, then they admit the exact same integral ODE solutions on $[0, T]$.
In particular, when $\tilde{\Gamma} = \Gamma$, the modified system is equivalent to the original
system. -/
theorem isNonautonomousODESolution_congr_ae {Φ : E → U → E} {Γ₁ Γ₂ : ℝ → U} {S₀ : E} {T : ℝ}
    {S : ℝ → E} (hΓ : Γ₁ =ᵐ[volume.restrict (Icc 0 T)] Γ₂) :
    IsNonautonomousODESolution Φ Γ₁ S₀ T S ↔ IsNonautonomousODESolution Φ Γ₂ S₀ T S := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae : (fun τ ↦ Φ (S τ) (Γ₁ τ)) =ᵐ[volume.restrict (uIoc (0 : ℝ) t)]
      (fun τ ↦ Φ (S τ) (Γ₂ τ)) :=
    Filter.Eventually.mono (hΓ.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
      fun τ hτ ↦ congrArg (Φ (S τ)) hτ
  rw [intervalIntegrable_congr_ae hae, intervalIntegral.integral_congr_ae_restrict hae]

/-- Pointwise agreement of $\Gamma_1$ and $\Gamma_2$ on $[0, T]$ preserves
`IsNonautonomousODESolution`. -/
theorem isNonautonomousODESolution_congr_eqOn {Φ : E → U → E} {Γ₁ Γ₂ : ℝ → U} {S₀ : E} {T : ℝ}
    {S : ℝ → E} (hΓ : EqOn Γ₁ Γ₂ (Icc 0 T)) :
    IsNonautonomousODESolution Φ Γ₁ S₀ T S ↔ IsNonautonomousODESolution Φ Γ₂ S₀ T S :=
  isNonautonomousODESolution_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hΓ)

/-- **Grönwall initial-state stability (same external input).** Any two solutions on $[0, T]$ driven
by the same input $\Gamma$ under state-Lipschitz $\boldsymbol{\Phi}$ satisfy
$\|\mathbf{S}_1(t) - \mathbf{S}_2(t)\| \le \mathrm{e}^{L_S t} \|\mathbf{S}_1(0) - \mathbf{S}_2(0)\|$
for every $t \in [0, T]$. -/
theorem norm_sub_of_isNonautonomousODESolution_same_input_le {Φ : E → U → E} {Γ : ℝ → U}
    {S₀₁ S₀₂ : E} {T : ℝ} {S₁ S₂ : ℝ → E} {L_S : ℝ≥0}
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hS₁ : IsNonautonomousODESolution Φ Γ S₀₁ T S₁)
    (hS₂ : IsNonautonomousODESolution Φ Γ S₀₂ T S₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S₁ t - S₂ t‖ ≤ Real.exp (L_S * t) * ‖S₁ 0 - S₂ 0‖ := by
  have hφ_cont : ContinuousOn (fun r ↦ ‖S₁ r - S₂ r‖) (Icc 0 T) :=
    (hS₁.continuousOn.sub hS₂.continuousOn).norm
  have hgr : ∀ r ∈ Icc 0 T,
      ‖S₁ r - S₂ r‖ ≤ ‖S₁ 0 - S₂ 0‖ + (L_S : ℝ) * ∫ τ in (0 : ℝ)..r, ‖S₁ τ - S₂ τ‖ := by
    intro r hr
    rw [hS₁.eq_add_intervalIntegral hr, hS₂.eq_add_intervalIntegral hr, ← hS₁.initial,
      ← hS₂.initial]
    have hrewrite : (S₁ 0 + ∫ τ in (0 : ℝ)..r, Φ (S₁ τ) (Γ τ)) -
        (S₂ 0 + ∫ τ in (0 : ℝ)..r, Φ (S₂ τ) (Γ τ)) =
        (S₁ 0 - S₂ 0) +
          ((∫ τ in (0 : ℝ)..r, Φ (S₁ τ) (Γ τ)) - ∫ τ in (0 : ℝ)..r, Φ (S₂ τ) (Γ τ)) := by abel
    rw [hrewrite, ← intervalIntegral.integral_sub (hS₁.intervalIntegrable hr)
      (hS₂.intervalIntegrable hr)]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    have hint_φ : IntervalIntegrable (fun τ ↦ (L_S : ℝ) * ‖S₁ τ - S₂ τ‖) volume 0 r :=
      ((hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hint_φ).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    filter_upwards with τ _
    simpa only [dist_eq_norm] using (hL_S (Γ τ)).dist_le_mul (S₁ τ) (S₂ τ)
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (NNReal.coe_nonneg L_S) hgr t ht
  simpa only [sub_zero, mul_comm] using hbound

/-- **Uniqueness of Carathéodory ODE solutions on $[0, T]$.** Any two solutions on $[0, T]$ with the
same initial state $\mathbf{S}_0$ and external input $\Gamma$ agree identically on $[0, T]$. -/
theorem eqOn_of_isNonautonomousODESolution {Φ : E → U → E} {Γ : ℝ → U} {S₀ : E} {T : ℝ}
    {S₁ S₂ : ℝ → E} {L_S : ℝ≥0} (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hS₁ : IsNonautonomousODESolution Φ Γ S₀ T S₁)
    (hS₂ : IsNonautonomousODESolution Φ Γ S₀ T S₂) :
    EqOn S₁ S₂ (Icc 0 T) := by
  intro t ht
  have hle := norm_sub_of_isNonautonomousODESolution_same_input_le hL_S hS₁ hS₂ ht
  rw [hS₁.initial, hS₂.initial, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Existence and uniqueness on $[0, T]$ for Euclidean state spaces $\mathbb{R}^{N_S}$.** -/
theorem existsUnique_on_Icc_stateSpace {nS : ℕ} [NormedAddCommGroup U] [ProperSpace U]
    {Φ : StateSpace nS → U → StateSpace nS} {Γ : ℝ → U} {T : ℝ} {L_S : ℝ≥0}
    (hT : 0 ≤ T) (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 T, ‖Γ t‖ ≤ M) (S₀ : StateSpace nS) :
    (∃ S : ℝ → StateSpace nS, IsNonautonomousODESolution Φ Γ S₀ T S) ∧
      ∀ S₁ S₂ : ℝ → StateSpace nS,
        IsNonautonomousODESolution Φ Γ S₀ T S₁ →
        IsNonautonomousODESolution Φ Γ S₀ T S₂ →
        EqOn S₁ S₂ (Icc 0 T) :=
  ⟨exists_isNonautonomousODESolution hT hΦ hL_S hΓ_meas hΓ_bdd S₀,
    fun _ _ h₁ h₂ ↦ eqOn_of_isNonautonomousODESolution hL_S h₁ h₂⟩

/-- **Grönwall input-perturbation stability.** For state- and input-Lipschitz $\boldsymbol{\Phi}$
and bounded a.e. strongly measurable inputs $\Gamma_1, \Gamma_2$ on $[0, T]$, any solutions
$\mathbf{S}_1, \mathbf{S}_2$ satisfy
$\|\mathbf{S}_1(t) - \mathbf{S}_2(t)\| \le \mathrm{e}^{L_S t} \left(\|\mathbf{S}_1(0) -
\mathbf{S}_2(0)\| + L_\Gamma \int_0^t \|\Gamma_1(\tau) - \Gamma_2(\tau)\|\,\mathrm{d}\tau\right)$
at every $t \in [0, T]$. -/
theorem norm_sub_of_isNonautonomousODESolution_le [NormedAddCommGroup U]
    {Φ : E → U → E} {Γ₁ Γ₂ : ℝ → U} {S₀₁ S₀₂ : E} {T : ℝ} {S₁ S₂ : ℝ → E} {L_S L_Γ : ℝ≥0}
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hΓ₁_meas : AEStronglyMeasurable Γ₁ (volume.restrict (Icc 0 T)))
    (hΓ₂_meas : AEStronglyMeasurable Γ₂ (volume.restrict (Icc 0 T)))
    (hΓ₁_bdd : ∃ M₁, ∀ t ∈ Icc 0 T, ‖Γ₁ t‖ ≤ M₁)
    (hΓ₂_bdd : ∃ M₂, ∀ t ∈ Icc 0 T, ‖Γ₂ t‖ ≤ M₂)
    (hS₁ : IsNonautonomousODESolution Φ Γ₁ S₀₁ T S₁)
    (hS₂ : IsNonautonomousODESolution Φ Γ₂ S₀₂ T S₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S₁ t - S₂ t‖ ≤
      Real.exp (L_S * t) *
        (‖S₁ 0 - S₂ 0‖ + L_Γ * ∫ τ in (0 : ℝ)..t, ‖Γ₁ τ - Γ₂ τ‖) := by
  have hdiff_int := integrableOn_norm_sub_of_bdd hΓ₁_meas hΓ₂_meas hΓ₁_bdd hΓ₂_bdd
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hφ_cont : ContinuousOn (fun r ↦ ‖S₁ r - S₂ r‖) (Icc 0 t) :=
    ((hS₁.continuousOn.sub hS₂.continuousOn).norm).mono hsub_t
  let c : ℝ := ‖S₁ 0 - S₂ 0‖ + (L_Γ : ℝ) * ∫ τ in (0 : ℝ)..t, ‖Γ₁ τ - Γ₂ τ‖
  have hgr : ∀ r ∈ Icc 0 t,
      ‖S₁ r - S₂ r‖ ≤ c + (L_S : ℝ) * ∫ τ in (0 : ℝ)..r, ‖S₁ τ - S₂ τ‖ := by
    intro r hr
    have hrT : r ∈ Icc 0 T := hsub_t hr
    rw [hS₁.eq_add_intervalIntegral hrT, hS₂.eq_add_intervalIntegral hrT, ← hS₁.initial,
      ← hS₂.initial]
    have hrewrite : (S₁ 0 + ∫ τ in (0 : ℝ)..r, Φ (S₁ τ) (Γ₁ τ)) -
        (S₂ 0 + ∫ τ in (0 : ℝ)..r, Φ (S₂ τ) (Γ₂ τ)) =
        (S₁ 0 - S₂ 0) +
          ((∫ τ in (0 : ℝ)..r, Φ (S₁ τ) (Γ₁ τ)) - ∫ τ in (0 : ℝ)..r, Φ (S₂ τ) (Γ₂ τ)) := by abel
    rw [hrewrite, ← intervalIntegral.integral_sub (hS₁.intervalIntegrable hrT)
      (hS₂.intervalIntegrable hrT)]
    have hint_φ : IntervalIntegrable (fun τ ↦ (L_S : ℝ) * ‖S₁ τ - S₂ τ‖) volume 0 r :=
      ((hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul _
    have hint_0r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hdiff_int.mono_set (Icc_subset_Icc_right hrT.2))
    have hint_rt := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
      (hdiff_int.mono_set (Icc_subset_Icc hr.1 ht.2))
    have hpt : ∀ᵐ τ, τ ∈ Ioc 0 r → ‖Φ (S₁ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₂ τ)‖ ≤
        (L_S : ℝ) * ‖S₁ τ - S₂ τ‖ + (L_Γ : ℝ) * ‖Γ₁ τ - Γ₂ τ‖ := by
      filter_upwards with τ _
      calc ‖Φ (S₁ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₂ τ)‖
        _ = ‖(Φ (S₁ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₁ τ)) + (Φ (S₂ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₂ τ))‖ := by
            abel_nf
        _ ≤ ‖Φ (S₁ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₁ τ)‖ + ‖Φ (S₂ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₂ τ)‖ :=
            norm_add_le _ _
        _ ≤ (L_S : ℝ) * ‖S₁ τ - S₂ τ‖ + (L_Γ : ℝ) * ‖Γ₁ τ - Γ₂ τ‖ := add_le_add
            (by simpa only [dist_eq_norm] using (hL_S (Γ₁ τ)).dist_le_mul (S₁ τ) (S₂ τ))
            (by simpa only [dist_eq_norm] using (hL_Γ (S₂ τ)).dist_le_mul (Γ₁ τ) (Γ₂ τ))
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt
      (hint_φ.add (hint_0r.const_mul (L_Γ : ℝ)))
    rw [intervalIntegral.integral_add hint_φ (hint_0r.const_mul (L_Γ : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnorm_int
    have hmono_int : (∫ τ in (0 : ℝ)..r, ‖Γ₁ τ - Γ₂ τ‖) ≤ ∫ τ in (0 : ℝ)..t, ‖Γ₁ τ - Γ₂ τ‖ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0r hint_rt]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hr.2 fun τ _ ↦
        norm_nonneg (Γ₁ τ - Γ₂ τ)]
    have hmul_le := mul_le_mul_of_nonneg_left hmono_int (NNReal.coe_nonneg L_Γ)
    have hsum_le := (norm_add_le (S₁ 0 - S₂ 0)
      (∫ τ in (0 : ℝ)..r, (Φ (S₁ τ) (Γ₁ τ) - Φ (S₂ τ) (Γ₂ τ)))).trans
      (add_le_add_right hnorm_int _)
    dsimp only [c]; linarith
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (NNReal.coe_nonneg L_S)
    hgr t ⟨ht.1, le_rfl⟩
  simpa only [sub_zero, mul_comm c] using hbound

/-- **Grönwall input-perturbation stability with identical initial conditions.** When
$\mathbf{S}_1(0) = \mathbf{S}_2(0) = \mathbf{S}_0$, we have
$\|\mathbf{S}_1(t) - \mathbf{S}_2(t)\| \le \mathrm{e}^{L_S t} L_\Gamma \int_0^t
\|\Gamma_1(\tau) - \Gamma_2(\tau)\|\,\mathrm{d}\tau$. -/
theorem norm_sub_of_isNonautonomousODESolution_same_init_le [NormedAddCommGroup U]
    {Φ : E → U → E} {Γ₁ Γ₂ : ℝ → U} {S₀ : E} {T : ℝ} {S₁ S₂ : ℝ → E} {L_S L_Γ : ℝ≥0}
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hΓ₁_meas : AEStronglyMeasurable Γ₁ (volume.restrict (Icc 0 T)))
    (hΓ₂_meas : AEStronglyMeasurable Γ₂ (volume.restrict (Icc 0 T)))
    (hΓ₁_bdd : ∃ M₁, ∀ t ∈ Icc 0 T, ‖Γ₁ t‖ ≤ M₁)
    (hΓ₂_bdd : ∃ M₂, ∀ t ∈ Icc 0 T, ‖Γ₂ t‖ ≤ M₂)
    (hS₁ : IsNonautonomousODESolution Φ Γ₁ S₀ T S₁)
    (hS₂ : IsNonautonomousODESolution Φ Γ₂ S₀ T S₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S₁ t - S₂ t‖ ≤ Real.exp (L_S * t) * (L_Γ * ∫ τ in (0 : ℝ)..t, ‖Γ₁ τ - Γ₂ τ‖) := by
  simpa only [hS₁.initial, hS₂.initial, sub_self, norm_zero, zero_add] using
    norm_sub_of_isNonautonomousODESolution_le hL_S hL_Γ hΓ₁_meas hΓ₂_meas hΓ₁_bdd hΓ₂_bdd
      hS₁ hS₂ ht

/-- **Uniform-input Grönwall stability bound.** If $\|\Gamma_1(\tau) - \Gamma_2(\tau)\| \le
\varepsilon$ on $[0, T]$ and $\mathbf{S}_1(0) = \mathbf{S}_2(0) = \mathbf{S}_0$, then
$\|\mathbf{S}_1(t) - \mathbf{S}_2(t)\| \le \mathrm{e}^{L_S t} L_\Gamma \varepsilon t$
on $[0, T]$. -/
theorem norm_sub_of_isNonautonomousODESolution_uniform_input_le [NormedAddCommGroup U]
    {Φ : E → U → E} {Γ₁ Γ₂ : ℝ → U} {S₀ : E} {T ε : ℝ} {S₁ S₂ : ℝ → E} {L_S L_Γ : ℝ≥0}
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hΓ₁_meas : AEStronglyMeasurable Γ₁ (volume.restrict (Icc 0 T)))
    (hΓ₂_meas : AEStronglyMeasurable Γ₂ (volume.restrict (Icc 0 T)))
    (hΓ₁_bdd : ∃ M₁, ∀ t ∈ Icc 0 T, ‖Γ₁ t‖ ≤ M₁)
    (hΓ₂_bdd : ∃ M₂, ∀ t ∈ Icc 0 T, ‖Γ₂ t‖ ≤ M₂)
    (hε : ∀ τ ∈ Icc 0 T, ‖Γ₁ τ - Γ₂ τ‖ ≤ ε)
    (hS₁ : IsNonautonomousODESolution Φ Γ₁ S₀ T S₁)
    (hS₂ : IsNonautonomousODESolution Φ Γ₂ S₀ T S₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S₁ t - S₂ t‖ ≤ Real.exp (L_S * t) * (L_Γ * ε * t) := by
  have hdiff_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((integrableOn_norm_sub_of_bdd hΓ₁_meas hΓ₂_meas hΓ₁_bdd hΓ₂_bdd).mono_set
      (Icc_subset_Icc_right ht.2))
  have hint_le : (∫ τ in (0 : ℝ)..t, ‖Γ₁ τ - Γ₂ τ‖) ≤ ε * t := by
    have hmono := intervalIntegral.integral_mono_on ht.1 hdiff_int intervalIntegrable_const
      fun τ hτ ↦ hε τ ⟨hτ.1, hτ.2.trans ht.2⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t ε] using hmono
  refine (norm_sub_of_isNonautonomousODESolution_same_init_le hL_S hL_Γ hΓ₁_meas hΓ₂_meas
    hΓ₁_bdd hΓ₂_bdd hS₁ hS₂ ht).trans ?_
  rw [mul_assoc (L_Γ : ℝ) ε t]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le (NNReal.coe_nonneg L_Γ)) (Real.exp_nonneg _)

end CongruenceAndStability

/-! ### Local Parametric Flow and Modified-System Step Decomposition -/

section LocalParamFlow

private theorem integrableOn_zero_globalParamInput {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {nT nPar : ℕ} {Φ : E → U → E} {dt : ℝ}
    {b : Fin nPar → ℝ → U} (hΦ : Continuous (uncurry Φ))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt) (p : Fin nT → Fin nPar → ℝ) :
    IntegrableOn (fun t ↦ Φ 0 (globalParamInput dt b p t)) (Icc 0 (timeGrid dt nT)) := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp [timeGrid, Icc_self, IntegrableOn]
  · have hΦ₀_cont : Continuous (fun u ↦ Φ 0 u) := hΦ.comp (continuous_const.prodMk continuous_id)
    have hstep_int : ∀ k : Fin nT,
        IntegrableOn (fun t ↦ Φ 0 (globalParamInput dt b p t))
          (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))) := by
      intro k
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      have hmaps : MapsTo (fun t ↦ t - timeGrid dt k.val)
          (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))) (Icc 0 dt) := by
        intro t ht; rw [timeGrid_succ] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcont_k : ContinuousOn
          (fun t ↦ Φ 0 (localParamInput b (p k) (t - timeGrid dt k.val)))
          (Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))) :=
        hΦ₀_cont.comp_continuousOn ((continuousOn_localParamInput_Icc hb (p k)).comp
          (continuous_id.sub continuous_const).continuousOn hmaps)
      refine (hcont_k.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro t ht
      have hτ : t - timeGrid dt k.val ∈ Ioo 0 dt := by
        rw [timeGrid_succ] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [add_sub_cancel] using
        congrArg (Φ 0) (globalParamInput_shift_of_mem_Ioo hdt_pos b p k hτ).symm
    suffices hcov : ∀ m ≤ nT,
        IntegrableOn (fun t ↦ Φ 0 (globalParamInput dt b p t)) (Icc 0 (timeGrid dt m)) from
      hcov nT le_rfl
    intro m hm
    induction m with
    | zero => simp [timeGrid, Icc_self, IntegrableOn]
    | succ m ih =>
      have hm_lt : m < nT := Nat.lt_of_succ_le hm
      rw [← Icc_union_Icc_eq_Icc (timeGrid_nonneg hdt m) (timeGrid_mono hdt (Nat.le_succ m))]
      exact (ih hm_lt.le).union (hstep_int ⟨m, hm_lt⟩)

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- Restriction of any modified-system trajectory $\tilde{\mathbf{S}}$ on $[0, t_{N_T}]$ to step
$k$ yields a local ODE solution on $[0, \Delta t]$ driven by $\tilde{\Gamma}_k(\cdot;
\mathbf{p}_k)$. -/
theorem isNonautonomousODESolution_shift_modified {nT nPar : ℕ} {Φ : E → U → E} {dt : ℝ}
    {b : Fin nPar → ℝ → U} {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hdt : 0 ≤ dt) (k : Fin nT)
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde) :
    IsNonautonomousODESolution Φ (localParamInput b (p k)) (S_tilde (timeGrid dt k.val)) dt
      (fun τ ↦ S_tilde (timeGrid dt k.val + τ)) :=
  (isNonautonomousODESolution_congr_ae (globalParamInput_shift_ae_eq hdt b p k)).mp
    (hS.shift (timeGrid_nonneg hdt k.val) hdt
      (timeGrid_succ dt k.val ▸ timeGrid_mono hdt (Nat.succ_le_of_lt k.isLt)))

variable [CompleteSpace E]

/-- Existence of a local ODE solution on $[0, \Delta t]$ starting at $\mathbf{x}_0$ under the
locally parameterized input $\tilde{\Gamma}_k(\cdot; \mathbf{p}_k)$. -/
theorem exists_localParamInput_isNonautonomousODESolution {nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 ≤ dt) (x₀ : E) (p_k : Fin nPar → ℝ) :
    ∃ S : ℝ → E, IsNonautonomousODESolution Φ (localParamInput b p_k) x₀ dt S := by
  have hloc_cont := continuousOn_localParamInput_Icc hb p_k
  have hΦ₀_cont : ContinuousOn (fun τ ↦ Φ 0 (localParamInput b p_k τ)) (Icc 0 dt) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).comp_continuousOn hloc_cont
  exact exists_isNonautonomousODESolution_of_integrableOn hdt hΦ hL_S
    (hloc_cont.aestronglyMeasurable measurableSet_Icc) hΦ₀_cont.integrableOn_Icc x₀

/-- Local parametric discrete-time flow map $\tilde{\boldsymbol{\Phi}}_{\Delta t}(\mathbf{x}_0,
\mathbf{p}_k)$, defined as the state at local time $\Delta t \ge 0$ of the unique Carathéodory
solution on $[0, \Delta t]$ starting at $\mathbf{x}_0$ under the locally parameterized input
$\tilde{\Gamma}_k(\cdot; \mathbf{p}_k)$. -/
noncomputable def localParamFlow {nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt) (x₀ : E) (p_k : Fin nPar → ℝ) : E :=
  (exists_localParamInput_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt x₀ p_k).choose dt

/-- Any solution $\mathbf{S}$ on $[0, \Delta t]$ with initial state $\mathbf{x}_0$ and local input
$\tilde{\Gamma}_k(\cdot; \mathbf{p}_k)$ evaluates at $\Delta t$ to `localParamFlow`. -/
theorem localParamFlow_eq_of_isNonautonomousODESolution {nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 ≤ dt) {x₀ : E} {p_k : Fin nPar → ℝ} {S : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (localParamInput b p_k) x₀ dt S) :
    localParamFlow Φ dt b hΦ hL_S hb hdt x₀ p_k = S dt :=
  eqOn_of_isNonautonomousODESolution hL_S
    (exists_localParamInput_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt x₀ p_k).choose_spec
    hS ⟨hdt, le_rfl⟩

/-- At zero step size $\Delta t = 0$, `localParamFlow` is the identity in $\mathbf{x}_0$. -/
@[simp, grind =]
theorem localParamFlow_zero_dt {nPar : ℕ} (Φ : E → U → E) (b : Fin nPar → ℝ → U) {L_S : ℝ≥0}
    (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 0)) (x₀ : E) (p_k : Fin nPar → ℝ) :
    localParamFlow Φ 0 b hΦ hL_S hb le_rfl x₀ p_k = x₀ :=
  localParamFlow_eq_of_isNonautonomousODESolution Φ 0 b hΦ hL_S hb le_rfl (p_k := p_k)
    (S := fun _ ↦ x₀) (isNonautonomousODESolution_zero_iff.mpr rfl)

/-- Lipschitz continuity of `localParamFlow` with constant $\mathrm{e}^{L_S \Delta t}$ with respect
to the initial state $\mathbf{x}_0$. -/
theorem lipschitzWith_localParamFlow {nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt) (p_k : Fin nPar → ℝ) :
    LipschitzWith (Real.exp (L_S * dt)).toNNReal
      (fun x₀ ↦ localParamFlow Φ dt b hΦ hL_S hb hdt x₀ p_k) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), dist_eq_norm, dist_eq_norm]
  have hS₁ :=
    (exists_localParamInput_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt x₁ p_k).choose_spec
  have hS₂ :=
    (exists_localParamInput_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt x₂ p_k).choose_spec
  simpa only [localParamFlow, hS₁.initial, hS₂.initial] using
    norm_sub_of_isNonautonomousODESolution_same_input_le hL_S hS₁ hS₂ ⟨hdt, le_rfl⟩

/-- **Main modified-system step decomposition theorem.** For $\Delta t > 0$, every step index
$k \in \{0, \dots, N_T - 1\}$, and any trajectory $\tilde{\mathbf{S}}$ of the modified system
driven by `globalParamInput dt b p`, the discrete-time states satisfy
$\tilde{\mathbf{S}}(t_{k+1}) = \tilde{\boldsymbol{\Phi}}_{\Delta t}(\tilde{\mathbf{S}}(t_k),
\mathbf{p}_k)$. -/
theorem modified_solution_step_eq_localParamFlow {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 < dt) {p : Fin nT → Fin nPar → ℝ} {S₀ : E} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (k : Fin nT) :
    S_tilde (timeGrid dt (k.val + 1)) =
      localParamFlow Φ dt b hΦ hL_S hb hdt.le (S_tilde (timeGrid dt k.val)) (p k) := by
  rw [localParamFlow_eq_of_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt.le
    (isNonautonomousODESolution_shift_modified hdt.le k hS), timeGrid_succ]

/-- **Global existence of modified-system trajectories.** For any $\Delta t \ge 0$, initial state
$\mathbf{S}_0 \in E$ in a Banach space, and global parameter array $\mathbf{p} \in
\mathbb{R}^{N_T \times N_{\mathrm{par}}}$, the modified system driven by `globalParamInput dt b p`
admits a continuous integral ODE solution on $[0, t_{N_T}]$. -/
theorem exists_modified_isNonautonomousODESolution {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 ≤ dt) (S₀ : E) (p : Fin nT → Fin nPar → ℝ) :
    ∃ S_tilde : ℝ → E,
      IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde :=
  exists_isNonautonomousODESolution_of_integrableOn (timeGrid_nonneg hdt nT) hΦ hL_S
    (aestronglyMeasurable_globalParamInput hdt hb p _)
    (integrableOn_zero_globalParamInput hΦ hb hdt p) S₀

/-- Multi-step discrete rollout $\tilde{\mathbf{S}}_m$ obtained by iterating `localParamFlow` along
the parameter sequence $\mathbf{p}_0, \dots, \mathbf{p}_{N_T - 1}$ from initial state
$\mathbf{S}_0$. -/
noncomputable def iteratedLocalParamFlow {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 ≤ dt) (S₀ : E) (p : Fin nT → Fin nPar → ℝ) : ∀ m : ℕ, m ≤ nT → E
  | 0, _ => S₀
  | m + 1, hm =>
      localParamFlow Φ dt b hΦ hL_S hb hdt
        (iteratedLocalParamFlow Φ dt b hΦ hL_S hb hdt S₀ p m (Nat.le_of_succ_le hm))
        (p ⟨m, Nat.lt_of_succ_le hm⟩)

/-- Initial state of `iteratedLocalParamFlow` at step $m = 0$. -/
@[simp, grind =]
theorem iteratedLocalParamFlow_zero {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ) (b : Fin nPar → ℝ → U)
    {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ)) (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt) (S₀ : E)
    (p : Fin nT → Fin nPar → ℝ) :
    iteratedLocalParamFlow Φ dt b hΦ hL_S hb hdt S₀ p 0 (Nat.zero_le nT) = S₀ := by rfl

/-- Exact agreement at every grid point $t_m = m \Delta t$ ($0 \le m \le N_T$) between any global
modified-system trajectory $\tilde{\mathbf{S}}$ and `iteratedLocalParamFlow` when $\Delta t > 0$. -/
theorem modified_solution_grid_eq_iteratedLocalParamFlow {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (hdt : 0 < dt) {S₀ : E} {p : Fin nT → Fin nPar → ℝ} {S_tilde : ℝ → E}
    (hS : IsNonautonomousODESolution Φ (globalParamInput dt b p) S₀ (timeGrid dt nT) S_tilde)
    (m : ℕ) (hm : m ≤ nT) :
    S_tilde (timeGrid dt m) = iteratedLocalParamFlow Φ dt b hΦ hL_S hb hdt.le S₀ p m hm := by
  induction m with
  | zero => rw [timeGrid_zero, hS.initial, iteratedLocalParamFlow_zero]
  | succ m ih =>
    have hm_lt : m < nT := Nat.lt_of_succ_le hm
    rw [modified_solution_step_eq_localParamFlow Φ dt b hΦ hL_S hb hdt hS ⟨m, hm_lt⟩, ih hm_lt.le]
    rfl

/-- **Quantitative one-step training-pair approximation bound.** Along any true trajectory
$\mathbf{S}$ on $[0, t_{N_T}]$ driven by a bounded a.e. strongly measurable input $\Gamma$, the
discrepancy between the true next state $\mathbf{S}(t_{k+1})$ and the local parametric flow
$\tilde{\boldsymbol{\Phi}}_{\Delta t}(\mathbf{S}(t_k), \mathbf{p}_k)$ is bounded by
$\mathrm{e}^{L_S \Delta t} L_\Gamma \int_0^{\Delta t} \|\Gamma(t_k + \tau) -
\tilde{\Gamma}_k(\tau; \mathbf{p}_k)\|\,\mathrm{d}\tau$. -/
theorem norm_step_sub_localParamFlow_le {nT nPar : ℕ} (Φ : E → U → E) (dt : ℝ)
    (b : Fin nPar → ℝ → U) {L_S L_Γ : ℝ≥0} (hΦ : Continuous (uncurry Φ))
    (hL_S : ∀ u, LipschitzWith L_S (fun x ↦ Φ x u))
    (hL_Γ : ∀ x, LipschitzWith L_Γ (fun u ↦ Φ x u))
    (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (hdt : 0 ≤ dt) {Γ : ℝ → U} {S₀ : E} {S : ℝ → E}
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid dt nT))))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 (timeGrid dt nT), ‖Γ t‖ ≤ M)
    (hS : IsNonautonomousODESolution Φ Γ S₀ (timeGrid dt nT) S)
    (k : Fin nT) (p_k : Fin nPar → ℝ) :
    ‖S (timeGrid dt (k.val + 1)) -
        localParamFlow Φ dt b hΦ hL_S hb hdt (S (timeGrid dt k.val)) p_k‖ ≤
      Real.exp (L_S * dt) *
        (L_Γ * ∫ τ in (0 : ℝ)..dt, ‖Γ (timeGrid dt k.val + τ) - localParamInput b p_k τ‖) := by
  have hk_end : timeGrid dt k.val + dt ≤ timeGrid dt nT :=
    timeGrid_succ dt k.val ▸ timeGrid_mono hdt (Nat.succ_le_of_lt k.isLt)
  have hmaps : MapsTo (fun τ ↦ timeGrid dt k.val + τ) (Icc 0 dt) (Icc 0 (timeGrid dt nT)) :=
    fun _ hτ ↦ ⟨by linarith [timeGrid_nonneg hdt k.val, hτ.1], by linarith [hτ.2]⟩
  have htrue_shift := hS.shift (timeGrid_nonneg hdt k.val) hdt hk_end
  have hloc_sol := (exists_localParamInput_isNonautonomousODESolution Φ dt b hΦ hL_S hb hdt
    (S (timeGrid dt k.val)) p_k).choose_spec
  obtain ⟨M, hM⟩ := hΓ_bdd
  have hloc_cont := continuousOn_localParamInput_Icc hb p_k
  have hΓ_shift_meas : AEStronglyMeasurable (fun τ ↦ Γ (timeGrid dt k.val + τ))
      (volume.restrict (Icc 0 dt)) := by
    have hmp := (MeasureTheory.measurePreserving_add_left volume
      (timeGrid dt k.val)).restrict_preimage
      (s := Icc (timeGrid dt k.val) (timeGrid dt k.val + dt)) measurableSet_Icc
    have hpre : (fun τ ↦ timeGrid dt k.val + τ) ⁻¹'
        Icc (timeGrid dt k.val) (timeGrid dt k.val + dt) = Icc 0 dt := by
      ext τ; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre] at hmp
    have hsub : Icc (timeGrid dt k.val) (timeGrid dt k.val + dt) ⊆ Icc 0 (timeGrid dt nT) :=
      fun _ hs ↦ ⟨(timeGrid_nonneg hdt k.val).trans hs.1, hs.2.trans hk_end⟩
    exact (hΓ_meas.mono_set hsub).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  simpa only [timeGrid_succ, localParamFlow] using
    norm_sub_of_isNonautonomousODESolution_same_init_le hL_S hL_Γ hΓ_shift_meas
      (hloc_cont.aestronglyMeasurable measurableSet_Icc) ⟨M, fun _ hτ ↦ hM _ (hmaps hτ)⟩
      (isCompact_Icc.exists_bound_of_continuousOn hloc_cont) htrue_shift hloc_sol ⟨hdt, le_rfl⟩

end LocalParamFlow

/-! ### Multi-Trajectory Training Dataset Single-Index Re-ordering -/

/-- Total number of local parameter points $N_{\mathrm{MC}} = \sum_{i=1}^{N_{\mathrm{traj}}}
N_{T^{(i)}}$ across $N_{\mathrm{traj}}$ training trajectories with per-trajectory step counts
`nSteps`. -/
def totalMCParams {nTraj : ℕ} (nSteps : Fin nTraj → ℕ) : ℕ := ∑ i, nSteps i

/-- Definitional unfolding of `totalMCParams`. -/
theorem totalMCParams_def {nTraj : ℕ} (nSteps : Fin nTraj → ℕ) :
    totalMCParams nSteps = ∑ i, nSteps i := by rfl

/-- Zero trajectories yield $N_{\mathrm{MC}} = 0$ total local parameter points. -/
@[simp, grind =]
theorem totalMCParams_zero (nSteps : Fin 0 → ℕ) : totalMCParams nSteps = 0 := by
  simp [totalMCParams]

/-- When every training trajectory uses $N_T$ time steps, $N_{\mathrm{MC}} = N_{\mathrm{traj}}
N_T$. -/
theorem totalMCParams_const (nTraj nT : ℕ) :
    totalMCParams (fun _ : Fin nTraj ↦ nT) = nTraj * nT := by simp [totalMCParams]

/-- Canonical bijection re-ordering pairs $(i, k)$ of trajectory index $i \in \{0, \dots,
N_{\mathrm{traj}} - 1\}$ and time-step index $k \in \{0, \dots, N_{T^{(i)}} - 1\}$ into a single
flat index $m \in \{0, \dots, N_{\mathrm{MC}} - 1\}$. -/
def mcIndexEquiv {nTraj : ℕ} (nSteps : Fin nTraj → ℕ) :
    (Σ i : Fin nTraj, Fin (nSteps i)) ≃ Fin (totalMCParams nSteps) :=
  finSigmaFinEquiv

/-- Definitional unfolding of `mcIndexEquiv`. -/
theorem mcIndexEquiv_def {nTraj : ℕ} (nSteps : Fin nTraj → ℕ) :
    mcIndexEquiv nSteps = finSigmaFinEquiv := by rfl

/-- Left inverse round-trip identity for `mcIndexEquiv`. -/
@[grind =]
theorem mcIndexEquiv_symm_apply_apply {nTraj : ℕ} (nSteps : Fin nTraj → ℕ)
    (ik : Σ i : Fin nTraj, Fin (nSteps i)) :
    (mcIndexEquiv nSteps).symm (mcIndexEquiv nSteps ik) = ik :=
  (mcIndexEquiv nSteps).symm_apply_apply ik

/-- Right inverse round-trip identity for `mcIndexEquiv`. -/
@[grind =]
theorem mcIndexEquiv_apply_symm_apply {nTraj : ℕ} (nSteps : Fin nTraj → ℕ)
    (m : Fin (totalMCParams nSteps)) :
    mcIndexEquiv nSteps ((mcIndexEquiv nSteps).symm m) = m :=
  (mcIndexEquiv nSteps).apply_symm_apply m

/-- Explicit natural-number offset formula for the flattened parameter index `mcIndexEquiv`. -/
theorem mcIndexEquiv_val_apply {nTraj : ℕ} (nSteps : Fin nTraj → ℕ)
    (ik : Σ i : Fin nTraj, Fin (nSteps i)) :
    (mcIndexEquiv nSteps ik : ℕ) =
      ∑ i : Fin ik.1.val, nSteps (Fin.castLE ik.1.isLt.le i) + ik.2.val :=
  finSigmaFinEquiv_apply ik

/-- Single-index re-ordering of a doubly-indexed training dataset
$\bigcup_i \bigcup_k \mathcal{S}_{\mathrm{train}}^{(k, i)} = \bigcup_{m=1}^{N_{\mathrm{MC}}}
\mathcal{S}_{\mathrm{train}}^{(m)}$. -/
theorem iUnion_iUnion_eq_iUnion_mcIndexEquiv {α : Type*} {nTraj : ℕ}
    (nSteps : Fin nTraj → ℕ) (S_train : (i : Fin nTraj) → Fin (nSteps i) → Set α) :
    (⋃ i, ⋃ k, S_train i k) =
      ⋃ m : Fin (totalMCParams nSteps),
        S_train ((mcIndexEquiv nSteps).symm m).1 ((mcIndexEquiv nSteps).symm m).2 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, k, hx⟩
    refine ⟨mcIndexEquiv nSteps ⟨i, k⟩, ?_⟩
    have hik := mcIndexEquiv_symm_apply_apply nSteps ⟨i, k⟩
    rw [hik]
    exact hx
  · rintro ⟨m, hx⟩
    exact ⟨((mcIndexEquiv nSteps).symm m).1, ((mcIndexEquiv nSteps).symm m).2, hx⟩

/-- Conservation of total snapshot counts across single-index re-ordering of local training
datasets. -/
theorem sum_sum_eq_sum_mcIndexEquiv {M : Type*} [AddCommMonoid M] {nTraj : ℕ}
    (nSteps : Fin nTraj → ℕ) (nSnap : (i : Fin nTraj) → Fin (nSteps i) → M) :
    (∑ i, ∑ k, nSnap i k) =
      ∑ m : Fin (totalMCParams nSteps),
        nSnap ((mcIndexEquiv nSteps).symm m).1 ((mcIndexEquiv nSteps).symm m).2 := by
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  exact Fintype.sum_equiv (mcIndexEquiv nSteps)
    (fun ik ↦ nSnap ik.1 ik.2)
    (fun m ↦ nSnap ((mcIndexEquiv nSteps).symm m).1 ((mcIndexEquiv nSteps).symm m).2)
    fun ik ↦ by rw [mcIndexEquiv_symm_apply_apply]

/-! ### Intended-Domain Benchmark Instantiation on $\mathbb{R}^2$ -/

/-- Joint intended-domain benchmark on `StateSpace 2` ($\mathbb{R}^2$) with nonconstant quadratic
input $\Gamma(t) = t^2$, step size $\Delta t = 1/2$, horizon $N_T = 4$, and two-node Lagrange local
basis on $[0, 1/2]$, witnessing simultaneous existence of true and modified trajectories, nodal
interpolation exactness, exact local-flow step decomposition, and quantitative one-step error
control. -/
theorem exists_stateSpace_two_lagrange_benchmark :
    let v₀ : StateSpace 2 := WithLp.toLp 2 ![1, -1]
    let Φ : StateSpace 2 → ℝ → StateSpace 2 := fun x u ↦ -x + u • v₀
    let nodes : Fin 2 → ℝ := ![0, 1 / 2]
    let b : Fin 2 → ℝ → ℝ := lagrangeLocalBasis nodes
    let Γ : ℝ → ℝ := fun t ↦ t ^ 2
    let p : Fin 4 → Fin 2 → ℝ := fun k j ↦ Γ (timeGrid (1 / 2) k.val + nodes j)
    let S₀ : StateSpace 2 := WithLp.toLp 2 ![1, 0]
    ∃ (hΦ : Continuous (uncurry Φ))
      (hL_S : ∀ u, LipschitzWith 1 (fun x ↦ Φ x u))
      (hb : ∀ j, ContinuousOn (b j) (Icc 0 (1 / 2)))
      (S S_tilde : ℝ → StateSpace 2),
      IsNonautonomousODESolution Φ Γ S₀ (timeGrid (1 / 2) 4) S ∧
      IsNonautonomousODESolution Φ (globalParamInput (1 / 2) b p) S₀
        (timeGrid (1 / 2) 4) S_tilde ∧
      (∀ k : Fin 4,
        S_tilde (timeGrid (1 / 2) (k.val + 1)) =
          localParamFlow Φ (1 / 2) b hΦ hL_S hb (by norm_num)
            (S_tilde (timeGrid (1 / 2) k.val)) (p k)) ∧
      (∀ k : Fin 4, ∀ i : Fin 2,
        localParamInput b (p k) (nodes i) = Γ (timeGrid (1 / 2) k.val + nodes i)) ∧
      (∀ k : Fin 4,
        ‖S (timeGrid (1 / 2) (k.val + 1)) -
            localParamFlow Φ (1 / 2) b hΦ hL_S hb (by norm_num)
              (S (timeGrid (1 / 2) k.val)) (p k)‖ ≤
          Real.exp (1 * (1 / 2)) *
            (‖v₀‖₊ * ∫ τ in (0 : ℝ)..(1 / 2),
              ‖Γ (timeGrid (1 / 2) k.val + τ) - localParamInput b (p k) τ‖)) := by
  intro v₀ Φ nodes b Γ p S₀
  have hdt : (0 : ℝ) < 1 / 2 := by norm_num
  have hΦ : Continuous (uncurry Φ) := by
    change Continuous fun q : StateSpace 2 × ℝ ↦ -q.1 + q.2 • v₀
    fun_prop
  have hL_S : ∀ u, LipschitzWith 1 (fun x ↦ Φ x u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simp only [Φ, NNReal.coe_one, one_mul, dist_eq_norm]
      rw [show -x₁ + u • v₀ - (-x₂ + u • v₀) = -(x₁ - x₂) by abel, norm_neg]
  have hL_Γ : ∀ x, LipschitzWith ‖v₀‖₊ (fun u ↦ Φ x u) := fun x ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      simp only [Φ, coe_nnNorm, dist_eq_norm]
      rw [show -x + u₁ • v₀ - (-x + u₂ • v₀) = (u₁ - u₂) • v₀ by rw [sub_smul]; abel,
        norm_smul, mul_comm]
  have hb : ∀ j, ContinuousOn (b j) (Icc 0 (1 / 2)) :=
    continuousOn_lagrangeLocalBasis nodes (1 / 2)
  have hnodes : Function.Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [nodes] at hij ⊢
  have hΓ_cont : Continuous Γ := by unfold Γ; fun_prop
  have hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 (timeGrid (1 / 2) 4))) :=
    hΓ_cont.aestronglyMeasurable
  have hΓ_bdd := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (timeGrid (1 / 2) 4)) hΓ_cont.continuousOn
  obtain ⟨S, hS⟩ := exists_isNonautonomousODESolution (timeGrid_nonneg hdt.le 4) hΦ hL_S
    hΓ_meas hΓ_bdd S₀
  obtain ⟨S_tilde, hS_tilde⟩ := exists_modified_isNonautonomousODESolution Φ (1 / 2) b hΦ hL_S
    hb hdt.le S₀ p
  refine ⟨hΦ, hL_S, hb, S, S_tilde, hS, hS_tilde,
    modified_solution_step_eq_localParamFlow Φ (1 / 2) b hΦ hL_S hb hdt hS_tilde,
    fun k i ↦ localParamInput_lagrangeLocalBasis_node hnodes
      (fun τ ↦ Γ (timeGrid (1 / 2) k.val + τ)) i,
    fun k ↦ norm_step_sub_localParamFlow_le Φ (1 / 2) b hΦ hL_S hL_Γ hb hdt.le hΓ_meas hΓ_bdd
      hS k (p k)⟩

end Papers.arxiv_2306_15618
