module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Emre Tuna, "Synchronization via impulsive deadbeat coupling", arXiv:2308.10237 (v1),
https://arxiv.org/abs/2308.10237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Nascent Dirac Impulses, Impulsive Network Trajectories, and Synchronous Networks

This module formalizes the nascent Dirac pulse jump law, periodic impulsive linear network
trajectories, switched pulse-train approximation, and network synchronization characterization of
S. Emre Tuna, *"Synchronization via impulsive deadbeat coupling"* (`arXiv:2308.10237v1`):

1. **Nascent Dirac pulse ODE and jump law**: the symmetric nascent impulse `symmetricPulse`,
   its piecewise-linear approximate differential equation `IsPulseApproxSolution`, explicit
   trajectory construction `pulseApproxTrajectory` and uniqueness on `ℝ`, the nascent-delta
   impulsive solution predicate `IsImpulsiveDeltaSolution` (defined purely via nascent-pulse
   limits without matrix exponentials), and the exact exponential jump identity
   `y(τ⁺) = exp M *ᵥ y(τ⁻)` (`IsImpulsiveDeltaSolution.exists_tendsto_Iio_Ioi_eq_exp_mulVec`
   and `IsImpulsiveDeltaSolution.eq_exp_mulVec_of_tendsto`).
2. **Stacked network state, periodic impulsive trajectories, and pulse-train limit**: agent-slice
   extraction `agentState` on `Fin q × Fin n → ℝ`, the continuous-time periodic impulsive
   network trajectory predicate `IsImpulsiveNetworkTrajectory` and canonical right-continuous
   trajectory `impulsiveNetworkTrajectory`, uniqueness on `[0, ∞)`
   (`IsImpulsiveNetworkTrajectory.eq_impulsiveNetworkTrajectory_of_nonneg`), the discrete
   one-period propagator recurrence (`IsImpulsiveNetworkTrajectory.mul_period_succ`,
   `IsImpulsiveNetworkTrajectory.mul_period_eq_pow`), and the zero-width limit of the
   switched resistor-coupled pulse-train propagator `pulseTrainPeriodPropagator`
   (`tendsto_pulseTrainPeriodPropagator`).
3. **Synchronous networks and sampled-time equivalence**: Euclidean `L²` pairwise synchronization
   `IsSynchronousNetwork`, equivalence between continuous-time synchronization and discrete
   period-sampled convergence (`isSynchronousNetwork_iff_discrete_tendsto`,
   `isSynchronousNetwork_of_discrete_tendsto`), and forward invariance of the synchronization
   manifold beyond any consensus sample
   (`IsImpulsiveNetworkTrajectory.agentState_eq_of_gt_mul_period` and
   `IsImpulsiveNetworkTrajectory.agentState_eq_of_ge_mul_period`, specialized to weighted
   digraph out-Laplacians `γ.outLaplacian`).

## Main declarations

- `symmetricPulse`, `IsPulseApproxSolution`, `pulseApproxTrajectory`,
  `isPulseApproxSolution_pulseApproxTrajectory`,
  `IsPulseApproxSolution.eq_pulseApproxTrajectory`,
  `IsPulseApproxSolution.eval_add_eq_exp_mulVec_eval_sub`.
- `IsImpulsiveDeltaSolution`,
  `IsImpulsiveDeltaSolution.exists_tendsto_Iio_Ioi_eq_exp_mulVec`,
  `IsImpulsiveDeltaSolution.eq_exp_mulVec_of_tendsto`,
  `exists_isImpulsiveDeltaSolution`.
- `agentState`, `agentState_one_kronecker_mulVec`,
  `IsImpulsiveNetworkTrajectory`, `impulsiveNetworkTrajectory`,
  `isImpulsiveNetworkTrajectory_impulsiveNetworkTrajectory`,
  `IsImpulsiveNetworkTrajectory.eq_impulsiveNetworkTrajectory_of_nonneg`,
  `IsImpulsiveNetworkTrajectory.mul_period_succ`,
  `IsImpulsiveNetworkTrajectory.mul_period_eq_pow`.
- `pulseTrainPeriodPropagator`, `tendsto_pulseTrainPeriodPropagator`.
- `IsSynchronousNetwork`, `isSynchronousNetwork_iff_discrete_tendsto`,
  `isSynchronousNetwork_of_discrete_tendsto`,
  `IsImpulsiveNetworkTrajectory.agentState_eq_of_gt_mul_period`,
  `IsImpulsiveNetworkTrajectory.agentState_eq_of_ge_mul_period`,
  `IsImpulsiveNetworkTrajectory.outLaplacian_agentState_eq_of_gt_mul_period`.

## Source correspondence

Corresponds to `arXiv:2308.10237v1` (`oblique.tex`):
- Switched pulse-train approximation of `\eqref{eqn:cast}` (`oblique.tex`, Section 1, lines 59–72
  and Fig. 1–2): `pulseTrainPeriodPropagator`, `tendsto_pulseTrainPeriodPropagator`.
- `\label{lem:delta}` (`oblique.tex`, lines 247–277): `symmetricPulse`,
  `IsPulseApproxSolution`, `pulseApproxTrajectory`,
  `isPulseApproxSolution_pulseApproxTrajectory`,
  `IsPulseApproxSolution.eq_pulseApproxTrajectory`,
  `IsPulseApproxSolution.eval_add_eq_exp_mulVec_eval_sub`,
  `IsImpulsiveDeltaSolution`,
  `IsImpulsiveDeltaSolution.exists_tendsto_Iio_Ioi_eq_exp_mulVec`,
  `IsImpulsiveDeltaSolution.eq_exp_mulVec_of_tendsto`,
  `exists_isImpulsiveDeltaSolution`.
- Synchronous network definition (`oblique.tex`, Definition 1, lines 302–306):
  `IsSynchronousNetwork`, `isSynchronousNetwork_iff`,
  `isSynchronousNetwork_iff_tendsto_sub`.
- Closed-loop network `\eqref{eqn:closedloop}`, impulsive differential system `\eqref{eqn:onetwo}`,
  and period-to-period map `\eqref{eqn:three}` (`oblique.tex`, lines 154–168, 317–331, 381–383):
  `agentState`, `IsImpulsiveNetworkTrajectory`, `impulsiveNetworkTrajectory`,
  `isImpulsiveNetworkTrajectory_impulsiveNetworkTrajectory`,
  `IsImpulsiveNetworkTrajectory.eq_impulsiveNetworkTrajectory_of_nonneg`,
  `IsImpulsiveNetworkTrajectory.mul_period_succ`,
  `IsImpulsiveNetworkTrajectory.mul_period_eq_pow`.
- `\label{rem:one}` (`oblique.tex`, lines 392–398):
  `isSynchronousNetwork_of_discrete_tendsto`,
  `isSynchronousNetwork_iff_discrete_tendsto`,
  `isSynchronousNetwork_of_discrete_tendsto_sub`,
  `isSynchronousNetwork_iff_discrete_tendsto_sub`,
  `IsImpulsiveNetworkTrajectory.agentState_eq_of_gt_mul_period`,
  `IsImpulsiveNetworkTrajectory.agentState_eq_of_ge_mul_period`,
  `IsImpulsiveNetworkTrajectory.outLaplacian_agentState_eq_of_gt_mul_period`,
  `IsImpulsiveNetworkTrajectory.outLaplacian_agentState_eq_of_ge_mul_period`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Kronecker Topology

namespace Papers.arxiv_2308_10237

/-! ### Private matrix exponential calculus helpers -/

section ExpHelpers

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have ha_cont := hf a (Finset.mem_insert_self a s)
    have hs_cont := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Continuous (fun x ↦ f a x + ∑ j ∈ s, f j x) :=
      (ha_cont.add hs_cont).congr fun _ ↦ rfl
    simpa only [Finset.sum_insert ha] using hadd

private lemma tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (nhds (g j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (nhds (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have ha_lim := hf a (Finset.mem_insert_self a s)
    have hs_lim := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert ha] using ha_lim.add hs_lim

private lemma exp_smul_mul_exp_neg_smul {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
  rw [← Matrix.exp_add_smul M t (-t), add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (v : S → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (f t • M) *ᵥ v) :=
  continuous_pi fun i ↦ continuous_sum_real Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp
      (Matrix.continuous_exp_smul M))).comp hf).mul continuous_const

private lemma continuous_mulVec_const {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    Continuous (fun v : S → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun _ ↦
    continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma hasDerivAt_exp_affine_smul_entry {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a t₀ t : ℝ) (i j : S) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * (s - t₀)) • M) i j)
      (a * (M * NormedSpace.exp ((a * (t - t₀)) • M)) i j) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * (s - t₀)) a t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul a
  have hexp_ij : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) i j)
      ((M * NormedSpace.exp ((a * (t - t₀)) • M)) i j) (a * (t - t₀)) :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_left M (a * (t - t₀))) i) j
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using HasDerivAt.comp t hexp_ij hlin

private lemma hasDerivAt_exp_affine_smul_right_entry {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (a t₀ t : ℝ) (i j : S) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * (s - t₀)) • M) i j)
      (a * (NormedSpace.exp ((a * (t - t₀)) • M) * M) i j) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * (s - t₀)) a t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul a
  have hexp_ij : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) i j)
      ((NormedSpace.exp ((a * (t - t₀)) • M) * M) i j) (a * (t - t₀)) :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul M (a * (t - t₀))) i) j
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using HasDerivAt.comp t hexp_ij hlin

private lemma hasDerivAt_exp_affine_smul_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (v : S → ℝ) (a t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * (s - t₀)) • M) *ᵥ v)
      (a • (M *ᵥ (NormedSpace.exp ((a * (t - t₀)) • M) *ᵥ v))) t := by
  rw [hasDerivAt_pi]
  intro i
  have hentry : ∀ j : S,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * (s - t₀)) • M) i j * v j)
        ((a * (M * NormedSpace.exp ((a * (t - t₀)) • M)) i j) * v j) t :=
    fun j ↦ (hasDerivAt_exp_affine_smul_entry M a t₀ t i j).mul_const (v j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hentry j
  refine hsum.congr_deriv ?_
  have hmul : ((M * NormedSpace.exp ((a * (t - t₀)) • M)) *ᵥ v) i =
      (M *ᵥ (NormedSpace.exp ((a * (t - t₀)) • M) *ᵥ v)) i := by
    rw [Matrix.mulVec_mulVec]
  rw [Pi.smul_apply, smul_eq_mul, ← hmul]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma hasDerivWithinAt_exp_neg_affine_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) {y : ℝ → S → ℝ} {s : Set ℝ} {a t₀ t : ℝ}
    (hy : HasDerivWithinAt y (a • (M *ᵥ y t)) s t) :
    HasDerivWithinAt (fun u : ℝ ↦ NormedSpace.exp ((-a * (u - t₀)) • M) *ᵥ y u) 0 s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hy_j : ∀ j : S, HasDerivWithinAt (fun u : ℝ ↦ y u j) ((a • (M *ᵥ y t)) j) s t :=
    fun j ↦ hasDerivWithinAt_pi.mp hy j
  have hentry : ∀ j : S,
      HasDerivWithinAt (fun u : ℝ ↦ NormedSpace.exp ((-a * (u - t₀)) • M) i j * y u j)
        (((-a) * (NormedSpace.exp ((-a * (t - t₀)) • M) * M) i j) * y t j +
          NormedSpace.exp ((-a * (t - t₀)) • M) i j * (a • (M *ᵥ y t)) j) s t :=
    fun j ↦ (hasDerivAt_exp_affine_smul_right_entry M (-a) t₀ t i j).hasDerivWithinAt.mul (hy_j j)
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hentry j
  refine hsum.congr_deriv ?_
  have hcancel :
      (-a) * ((NormedSpace.exp ((-a * (t - t₀)) • M) * M) *ᵥ y t) i +
        a * (NormedSpace.exp ((-a * (t - t₀)) • M) *ᵥ (M *ᵥ y t)) i = 0 := by
    rw [Matrix.mulVec_mulVec, neg_mul, neg_add_cancel]
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm] using hcancel

private lemma eq_exp_mulVec_on_Icc {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) {y : ℝ → S → ℝ} {t₀ t₁ a : ℝ}
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt y (a • (M *ᵥ y t)) (Set.Icc t₀ t₁) t) :
    ∀ t ∈ Set.Icc t₀ t₁, y t = NormedSpace.exp ((a * (t - t₀)) • M) *ᵥ y t₀ := by
  let g : ℝ → S → ℝ := fun u ↦ NormedSpace.exp ((-a * (u - t₀)) • M) *ᵥ y u
  have hg_deriv : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt g 0 (Set.Icc t₀ t₁) u :=
    fun u hu ↦ hasDerivWithinAt_exp_neg_affine_mulVec M (hderiv u hu)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    fun u hu ↦ (hg_deriv u hu).continuousWithinAt
  have hg_right : ∀ u ∈ Set.Ico t₀ t₁, HasDerivWithinAt g 0 (Set.Ici u) u := fun u hu ↦
    (hg_deriv u (Set.mem_Icc_of_Ico hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hg_const := constant_of_has_deriv_right_zero hg_cont hg_right
  intro t ht
  have ht0_mem : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hg_t0 : g t₀ = y t₀ := by simp [g]
  have hgt : g t = y t₀ := (hg_const t ht).trans hg_t0
  have hinv := exp_smul_mul_exp_neg_smul M (a * (t - t₀))
  have hneg : -(a * (t - t₀)) = -a * (t - t₀) := by ring
  rw [← one_mulVec (y t), ← hinv, hneg, ← mulVec_mulVec]
  exact congrArg (NormedSpace.exp ((a * (t - t₀)) • M) *ᵥ ·) hgt

private lemma eq_exp_mulVec_on_Ioo {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) {y : ℝ → S → ℝ} {t₀ t₁ : ℝ} {v₀ : S → ℝ}
    (hderiv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt y (M *ᵥ y t) t)
    (hright : Tendsto y (nhdsWithin t₀ (Set.Ioi t₀)) (nhds v₀)) :
    ∀ t ∈ Set.Ioo t₀ t₁, y t = NormedSpace.exp ((t - t₀) • M) *ᵥ v₀ := by
  let g : ℝ → S → ℝ := fun u ↦ NormedSpace.exp ((-(u - t₀)) • M) *ᵥ y u
  have hg_deriv : ∀ u ∈ Set.Ioo t₀ t₁, HasDerivAt g 0 u := fun u hu ↦ by
    rw [← hasDerivWithinAt_univ]
    have hy_u : HasDerivWithinAt y ((1 : ℝ) • (M *ᵥ y u)) Set.univ u := by
      rw [one_smul, hasDerivWithinAt_univ]
      exact hderiv u hu
    simpa [g, neg_one_mul] using hasDerivWithinAt_exp_neg_affine_mulVec M (t₀ := t₀) hy_u
  have hg_const : ∀ u ∈ Set.Ioo t₀ t₁, ∀ s ∈ Set.Ioo t₀ t₁, g u = g s := fun u hu s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hg_deriv r hr).deriv) hu hs
  intro t ht
  have hexp_tendsto : Tendsto (fun s : ℝ ↦ NormedSpace.exp ((-(s - t₀)) • M))
      (nhdsWithin t₀ (Set.Ioi t₀)) (nhds (1 : Matrix S S ℝ)) := by
    have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-(s - t₀)) • M)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hij : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • M) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (Matrix.continuous_exp_smul M))
      exact hij.comp ((continuous_id.sub continuous_const).neg)
    have h1 := (hcont.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t₀))
    simpa using h1
  have hg_tendsto : Tendsto g (nhdsWithin t₀ (Set.Ioi t₀)) (nhds v₀) := by
    rw [tendsto_pi_nhds]
    intro i
    have hsum : Tendsto (fun s : ℝ ↦ ∑ j : S, NormedSpace.exp ((-(s - t₀)) • M) i j * y s j)
        (nhdsWithin t₀ (Set.Ioi t₀))
        (nhds (∑ j : S, (1 : Matrix S S ℝ) i j * v₀ j)) :=
      tendsto_sum_real Finset.univ fun j _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hexp_tendsto i) j).mul
          (tendsto_pi_nhds.mp hright j)
    have hv0 : (∑ j : S, (1 : Matrix S S ℝ) i j * v₀ j) = v₀ i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.one_mulVec v₀) i
    simpa [g, Matrix.mulVec, dotProduct, hv0] using hsum
  have hg_ev : ∀ᶠ s in nhdsWithin t₀ (Set.Ioi t₀), g s = g t := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hg_const s ⟨hs.1, hs.2.trans ht.2⟩ t ht
  have hgt_lim : Tendsto (fun _ : ℝ ↦ g t) (nhdsWithin t₀ (Set.Ioi t₀)) (nhds v₀) :=
    hg_tendsto.congr' hg_ev
  have hgt : g t = v₀ := tendsto_nhds_unique tendsto_const_nhds hgt_lim
  have hinv := exp_smul_mul_exp_neg_smul M (t - t₀)
  rw [← one_mulVec (y t), ← hinv, ← mulVec_mulVec]
  exact congrArg (NormedSpace.exp ((t - t₀) • M) *ᵥ ·) hgt

end ExpHelpers

/-! ### 1. Nascent Dirac pulse ODE and exponential jump law -/

section NascentPulse

/-- Symmetric rectangular pulse `p_ε(t - τ)` of width `2 ε` and unit area centered at `τ`:
`(2 * ε)⁻¹` on `[τ - ε, τ + ε]` and `0` elsewhere. -/
noncomputable def symmetricPulse (τ ε t : ℝ) : ℝ :=
  if t ∈ Set.Icc (τ - ε) (τ + ε) then (2 * ε)⁻¹ else 0

/-- Definitional unfolding of `symmetricPulse`. -/
theorem symmetricPulse_def (τ ε t : ℝ) :
    symmetricPulse τ ε t = if t ∈ Set.Icc (τ - ε) (τ + ε) then (2 * ε)⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem symmetricPulse_of_mem_Icc {τ ε t : ℝ} (ht : t ∈ Set.Icc (τ - ε) (τ + ε)) :
    symmetricPulse τ ε t = (2 * ε)⁻¹ := by
  simp [symmetricPulse_def, ht]

@[simp, grind =]
theorem symmetricPulse_of_notMem_Icc {τ ε t : ℝ} (ht : t ∉ Set.Icc (τ - ε) (τ + ε)) :
    symmetricPulse τ ε t = 0 := by
  simp [symmetricPulse_def, ht]

/-- Nonnegativity of `symmetricPulse` for `0 ≤ ε`. -/
theorem symmetricPulse_nonneg (τ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 ≤ symmetricPulse τ ε t := by
  rw [symmetricPulse_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Unit-area width identity of `symmetricPulse` on `[τ - ε, τ + ε]`: for `0 < ε`,
`((τ + ε) - (τ - ε)) * symmetricPulse τ ε τ = 1`. -/
theorem width_mul_symmetricPulse_center (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((τ + ε) - (τ - ε)) * symmetricPulse τ ε τ = 1 := by
  have hmem : τ ∈ Set.Icc (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  rw [symmetricPulse_of_mem_Icc hmem]
  have h2ε : 2 * ε ≠ 0 := by positivity
  field_simp
  ring

/-- Pointwise vanishing away from the impulse instant: for every `t ≠ τ`,
`symmetricPulse τ ε t → 0` as `ε → 0⁺`. -/
theorem tendsto_symmetricPulse_nhdsWithin_zero {τ t : ℝ} (ht : t ≠ τ) :
    Tendsto (fun ε : ℝ ↦ symmetricPulse τ ε t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdist : 0 < |t - τ| := abs_pos.mpr (sub_ne_zero.mpr ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hdist] with ε hε
  symm
  refine symmetricPulse_of_notMem_Icc fun hmem ↦ ?_
  have habs : |t - τ| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  linarith [hε.2]

/-- Continuous piecewise-differentiable solution predicate for the approximate nascent-pulse
differential equation `ẏ_ε(t) = p_ε(t - τ) M y_ε(t)` on `ℝ`: zero derivative on `(-∞, τ - ε)`,
derivative `(2 * ε)⁻¹ • (M *ᵥ y_ε(t))` within `[τ - ε, τ + ε]`, and zero derivative on
`(τ + ε, ∞)`. -/
def IsPulseApproxSolution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (yε : ℝ → Fin m → ℝ) : Prop :=
  Continuous yε ∧
    (∀ t ∈ Set.Iio (τ - ε), HasDerivAt yε 0 t) ∧
    (∀ t ∈ Set.Icc (τ - ε) (τ + ε),
      HasDerivWithinAt yε ((2 * ε)⁻¹ • (M *ᵥ yε t)) (Set.Icc (τ - ε) (τ + ε)) t) ∧
    (∀ t ∈ Set.Ioi (τ + ε), HasDerivAt yε 0 t)

/-- Definitional unfolding of `IsPulseApproxSolution`. -/
theorem isPulseApproxSolution_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (yε : ℝ → Fin m → ℝ) :
    IsPulseApproxSolution M τ ε yε ↔
      Continuous yε ∧
        (∀ t ∈ Set.Iio (τ - ε), HasDerivAt yε 0 t) ∧
        (∀ t ∈ Set.Icc (τ - ε) (τ + ε),
          HasDerivWithinAt yε ((2 * ε)⁻¹ • (M *ᵥ yε t)) (Set.Icc (τ - ε) (τ + ε)) t) ∧
        (∀ t ∈ Set.Ioi (τ + ε), HasDerivAt yε 0 t) :=
  Iff.rfl

/-- Explicit piecewise trajectory solving `ẏ_ε(t) = p_ε(t - τ) M y_ε(t)` from pre-impulse state
`v₀`: constant `v₀` for `t ≤ τ - ε`, `exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀` on
`[τ - ε, τ + ε]`, and constant `exp M *ᵥ v₀` for `τ + ε ≤ t`. -/
noncomputable def pulseApproxTrajectory {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (v₀ : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if t ≤ τ - ε then v₀
  else if t ≤ τ + ε then NormedSpace.exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀
  else NormedSpace.exp M *ᵥ v₀

/-- Definitional unfolding of `pulseApproxTrajectory`. -/
theorem pulseApproxTrajectory_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (v₀ : Fin m → ℝ) (t : ℝ) :
    pulseApproxTrajectory M τ ε v₀ t =
      if t ≤ τ - ε then v₀
      else if t ≤ τ + ε then NormedSpace.exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀
      else NormedSpace.exp M *ᵥ v₀ :=
  rfl

@[simp, grind =]
theorem pulseApproxTrajectory_of_le_sub {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (v₀ : Fin m → ℝ) {t : ℝ} (ht : t ≤ τ - ε) :
    pulseApproxTrajectory M τ ε v₀ t = v₀ := by
  simp [pulseApproxTrajectory_def, ht]

theorem pulseApproxTrajectory_of_mem_Icc {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ ε : ℝ)
    (v₀ : Fin m → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (τ - ε) (τ + ε)) :
    pulseApproxTrajectory M τ ε v₀ t =
      NormedSpace.exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀ := by
  rw [pulseApproxTrajectory_def]
  split_ifs with h1 h2
  · have heq : t = τ - ε := le_antisymm h1 ht.1
    subst heq
    simp
  · rfl
  · exact False.elim (h2 ht.2)

@[simp, grind =]
theorem pulseApproxTrajectory_of_add_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (v₀ : Fin m → ℝ) {t : ℝ} (ht : τ + ε ≤ t) :
    pulseApproxTrajectory M τ ε v₀ t = NormedSpace.exp M *ᵥ v₀ := by
  rw [pulseApproxTrajectory_def]
  have hnot1 : ¬ t ≤ τ - ε := by linarith
  simp only [hnot1, ↓reduceIte]
  split_ifs with h2
  · have heq : t = τ + ε := le_antisymm h2 ht
    subst heq
    have hdiv : (τ + ε - (τ - ε)) / (2 * ε) = 1 := by
      have h2ε : 2 * ε ≠ 0 := by positivity
      field_simp
      ring
    rw [hdiv, one_smul]
  · rfl

/-- For `0 < ε`, `pulseApproxTrajectory M τ ε v₀` is a solution of the approximate pulse
differential equation `IsPulseApproxSolution M τ ε`. -/
theorem isPulseApproxSolution_pulseApproxTrajectory {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (v₀ : Fin m → ℝ) :
    IsPulseApproxSolution M τ ε (pulseApproxTrajectory M τ ε v₀) := by
  have hcont_mid : Continuous (fun t : ℝ ↦
      NormedSpace.exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀) :=
    continuous_exp_smul_mulVec M v₀ ((continuous_id.sub continuous_const).div_const (2 * ε))
  have hcont : Continuous (pulseApproxTrajectory M τ ε v₀) := by
    have hinner : Continuous (fun t : ℝ ↦
        if t ≤ τ + ε then NormedSpace.exp (((t - (τ - ε)) / (2 * ε)) • M) *ᵥ v₀
        else NormedSpace.exp M *ᵥ v₀) := by
      refine Continuous.if_le hcont_mid continuous_const continuous_id continuous_const
        fun t ht ↦ ?_
      subst ht
      have hdiv : (τ + ε - (τ - ε)) / (2 * ε) = 1 := by
        have h2ε : 2 * ε ≠ 0 := by positivity
        field_simp
        ring
      rw [hdiv, one_smul]
    refine Continuous.if_le continuous_const hinner continuous_id continuous_const fun t ht ↦ ?_
    subst ht
    have hle : τ - ε ≤ τ + ε := by linarith
    simp [hle]
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro t ht
    have hev : pulseApproxTrajectory M τ ε v₀ =ᶠ[nhds t] fun _ ↦ v₀ := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact pulseApproxTrajectory_of_le_sub M τ ε v₀ hs.le
    exact (hasDerivAt_const t v₀).congr_of_eventuallyEq hev
  · intro t ht
    have heq : Set.EqOn (pulseApproxTrajectory M τ ε v₀)
        (fun s ↦ NormedSpace.exp (((2 * ε)⁻¹ * (s - (τ - ε))) • M) *ᵥ v₀)
        (Set.Icc (τ - ε) (τ + ε)) := fun s hs ↦ by
      rw [pulseApproxTrajectory_of_mem_Icc M τ ε v₀ hs, div_eq_inv_mul]
    have hd := (hasDerivAt_exp_affine_smul_mulVec M v₀ (2 * ε)⁻¹ (τ - ε) t).hasDerivWithinAt
      (s := Set.Icc (τ - ε) (τ + ε))
    refine (hd.congr heq (heq ht)).congr_deriv ?_
    rw [heq ht]
  · intro t ht
    have hev : pulseApproxTrajectory M τ ε v₀ =ᶠ[nhds t] fun _ ↦ NormedSpace.exp M *ᵥ v₀ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact pulseApproxTrajectory_of_add_le M τ hε v₀ hs.le
    exact (hasDerivAt_const t (NormedSpace.exp M *ᵥ v₀)).congr_of_eventuallyEq hev

/-- Constant-on-left property of any solution to `IsPulseApproxSolution`: `yε` is constant
equal to `yε (τ - ε)` on `(-∞, τ - ε]`. -/
theorem IsPulseApproxSolution.eq_eval_sub_of_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {τ ε : ℝ} {yε : ℝ → Fin m → ℝ} (hy : IsPulseApproxSolution M τ ε yε)
    {t : ℝ} (ht : t ≤ τ - ε) :
    yε t = yε (τ - ε) := by
  have hcont : ContinuousOn yε (Set.Icc t (τ - ε)) := hy.1.continuousOn
  have hright : ∀ s ∈ Set.Ico t (τ - ε), HasDerivWithinAt yε 0 (Set.Ici s) s :=
    fun s hs ↦ (hy.2.1 s hs.2).hasDerivWithinAt
  exact (constant_of_has_deriv_right_zero hcont hright (τ - ε) ⟨ht, le_rfl⟩).symm

/-- Constant-on-right property of any solution to `IsPulseApproxSolution`: `yε` is constant
equal to `yε (τ + ε)` on `[τ + ε, ∞)`. -/
theorem IsPulseApproxSolution.eq_eval_add_of_ge {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {τ ε : ℝ} {yε : ℝ → Fin m → ℝ} (hy : IsPulseApproxSolution M τ ε yε)
    {t : ℝ} (ht : τ + ε ≤ t) :
    yε t = yε (τ + ε) := by
  have hle : ∀ s ∈ Set.Ioo (τ + ε) t, deriv yε s = 0 := fun s hs ↦ (hy.2.2.2 s hs.1).deriv
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · let s₀ : ℝ := (τ + ε + t) / 2
    have hs0_mem : s₀ ∈ Set.Ioo (τ + ε) t := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hopen_const : ∀ u ∈ Set.Ioo (τ + ε) t, yε u = yε s₀ := fun u hu ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr ↦ (hy.2.2.2 r hr.1).differentiableAt.differentiableWithinAt)
        hle hu hs0_mem
    have hlim_left : Tendsto yε (nhdsWithin (τ + ε) (Set.Ioi (τ + ε))) (nhds (yε s₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
      exact (hopen_const u hu).symm
    have hlim_right : Tendsto yε (nhdsWithin t (Set.Iio t)) (nhds (yε s₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
      exact (hopen_const u hu).symm
    have heq1 : yε (τ + ε) = yε s₀ :=
      tendsto_nhds_unique ((hy.1.tendsto (τ + ε)).mono_left nhdsWithin_le_nhds) hlim_left
    have heq2 : yε t = yε s₀ :=
      tendsto_nhds_unique ((hy.1.tendsto t).mono_left nhdsWithin_le_nhds) hlim_right
    exact heq2.trans heq1.symm

/-- Across the active pulse window `[τ - ε, τ + ε]` (`0 < ε`), every solution of
`IsPulseApproxSolution M τ ε` advances by `exp M`:
`yε (τ + ε) = exp M *ᵥ yε (τ - ε)`. -/
theorem IsPulseApproxSolution.eval_add_eq_exp_mulVec_eval_sub {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {τ ε : ℝ} {yε : ℝ → Fin m → ℝ}
    (hy : IsPulseApproxSolution M τ ε yε) (hε : 0 < ε) :
    yε (τ + ε) = NormedSpace.exp M *ᵥ yε (τ - ε) := by
  have hle : τ - ε ≤ τ + ε := by linarith
  have hmid := eq_exp_mulVec_on_Icc M hy.2.2.1 (τ + ε) ⟨hle, le_rfl⟩
  have hcoef : (2 * ε)⁻¹ * (τ + ε - (τ - ε)) = 1 := by
    have h2ε : 2 * ε ≠ 0 := by positivity
    field_simp
    ring
  rwa [hcoef, one_smul] at hmid

/-- Global uniqueness on `ℝ` for `IsPulseApproxSolution`: for `0 < ε`, any solution `yε`
is uniquely determined by its pre-impulse value `yε (τ - ε)` and equals
`pulseApproxTrajectory M τ ε (yε (τ - ε))`. -/
theorem IsPulseApproxSolution.eq_pulseApproxTrajectory {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {τ ε : ℝ} {yε : ℝ → Fin m → ℝ}
    (hy : IsPulseApproxSolution M τ ε yε) (hε : 0 < ε) :
    yε = pulseApproxTrajectory M τ ε (yε (τ - ε)) := by
  funext t
  by_cases h1 : t ≤ τ - ε
  · rw [pulseApproxTrajectory_of_le_sub M τ ε _ h1]
    exact hy.eq_eval_sub_of_le h1
  · push Not at h1
    by_cases h2 : t ≤ τ + ε
    · have hmem : t ∈ Set.Icc (τ - ε) (τ + ε) := ⟨h1.le, h2⟩
      rw [pulseApproxTrajectory_of_mem_Icc M τ ε _ hmem]
      have hmid := eq_exp_mulVec_on_Icc M hy.2.2.1 t hmem
      rwa [div_eq_inv_mul]
    · push Not at h2
      rw [pulseApproxTrajectory_of_add_le M τ hε _ h2.le, hy.eq_eval_add_of_ge h2.le]
      exact hy.eval_add_eq_exp_mulVec_eval_sub hε

/-- Solution predicate for the single-impulse differential equation `ẏ(t) = δ(t - τ) M y(t)`
defined purely as a pointwise nascent-pulse limit away from `t = τ`: there exists a family
`yApprox ε` solving `ẏ_ε = p_ε(t - τ) M y_ε` for every `ε > 0` such that `yApprox ε t → y t`
as `ε → 0⁺` for every `t ≠ τ`. -/
def IsImpulsiveDeltaSolution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (y : ℝ → Fin m → ℝ) : Prop :=
  ∃ yApprox : ℝ → ℝ → Fin m → ℝ,
    (∀ ε : ℝ, 0 < ε → IsPulseApproxSolution M τ ε (yApprox ε)) ∧
    ∀ t : ℝ, t ≠ τ →
      Tendsto (fun ε : ℝ ↦ yApprox ε t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (y t))

/-- Definitional unfolding of `IsImpulsiveDeltaSolution`. -/
theorem isImpulsiveDeltaSolution_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (y : ℝ → Fin m → ℝ) :
    IsImpulsiveDeltaSolution M τ y ↔
      ∃ yApprox : ℝ → ℝ → Fin m → ℝ,
        (∀ ε : ℝ, 0 < ε → IsPulseApproxSolution M τ ε (yApprox ε)) ∧
        ∀ t : ℝ, t ≠ τ →
          Tendsto (fun ε : ℝ ↦ yApprox ε t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (y t)) :=
  Iff.rfl

/-- **Impulsive Dirac jump law**: every solution `y` of `ẏ = δ(t - τ) M y`
(`IsImpulsiveDeltaSolution M τ y`) admits left and right limits `y(τ⁻)` and `y(τ⁺)` at `τ`
satisfying `y(τ⁺) = exp M *ᵥ y(τ⁻)`. -/
theorem IsImpulsiveDeltaSolution.exists_tendsto_Iio_Ioi_eq_exp_mulVec {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {τ : ℝ} {y : ℝ → Fin m → ℝ}
    (hy : IsImpulsiveDeltaSolution M τ y) :
    ∃ y_minus y_plus : Fin m → ℝ,
      Tendsto y (nhdsWithin τ (Set.Iio τ)) (nhds y_minus) ∧
        Tendsto y (nhdsWithin τ (Set.Ioi τ)) (nhds y_plus) ∧
        y_plus = NormedSpace.exp M *ᵥ y_minus := by
  rcases hy with ⟨yApprox, hsol, hlim⟩
  let y_minus : Fin m → ℝ := y (τ - 1)
  have hy_left_const : ∀ t < τ, y t = y_minus := fun t ht ↦ by
    have ht_ne : t ≠ τ := ht.ne
    have hm1_ne : τ - 1 ≠ τ := by linarith
    have hd : 0 < min (τ - t) 1 := lt_min (by linarith) zero_lt_one
    have hev : (fun ε : ℝ ↦ yApprox ε t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ ↦ yApprox ε (τ - 1)) := by
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
      have h1 : t ≤ τ - ε := by linarith [(lt_min_iff.mp hε.2).1]
      have h2 : τ - 1 ≤ τ - ε := by linarith [(lt_min_iff.mp hε.2).2]
      exact ((hsol ε hε.1).eq_eval_sub_of_le h1).trans ((hsol ε hε.1).eq_eval_sub_of_le h2).symm
    exact tendsto_nhds_unique (hlim t ht_ne) ((hlim (τ - 1) hm1_ne).congr' hev.symm)
  have hsub_lim : Tendsto (fun ε : ℝ ↦ yApprox ε (τ - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y_minus) := by
    have hm1_ne : τ - 1 ≠ τ := by linarith
    refine (hlim (τ - 1) hm1_ne).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hsol ε hε.1).eq_eval_sub_of_le (by linarith [hε.2])
  have hexp_cont : Continuous (fun v : Fin m → ℝ ↦ NormedSpace.exp M *ᵥ v) :=
    continuous_mulVec_const (NormedSpace.exp M)
  have hy_right_const : ∀ t > τ, y t = NormedSpace.exp M *ᵥ y_minus := fun t ht ↦ by
    have ht_ne : t ≠ τ := ht.ne'
    have hd : 0 < t - τ := by linarith
    have hev : (fun ε : ℝ ↦ yApprox ε t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ ↦ NormedSpace.exp M *ᵥ yApprox ε (τ - ε)) := by
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
      have hge : τ + ε ≤ t := by linarith [hε.2]
      exact ((hsol ε hε.1).eq_eval_add_of_ge hge).trans
        ((hsol ε hε.1).eval_add_eq_exp_mulVec_eval_sub hε.1)
    exact tendsto_nhds_unique (hlim t ht_ne)
      (((hexp_cont.tendsto y_minus).comp hsub_lim).congr' hev.symm)
  refine ⟨y_minus, NormedSpace.exp M *ᵥ y_minus, ?_, ?_, rfl⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hy_left_const t ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hy_right_const t ht).symm

/-- Limit-identification form of the Dirac jump law: if `y` solves `ẏ = δ(t - τ) M y` and has
left limit `y_minus` and right limit `y_plus` at `τ`, then `y_plus = exp M *ᵥ y_minus`. -/
theorem IsImpulsiveDeltaSolution.eq_exp_mulVec_of_tendsto {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {τ : ℝ} {y : ℝ → Fin m → ℝ}
    (hy : IsImpulsiveDeltaSolution M τ y) {y_minus y_plus : Fin m → ℝ}
    (hleft : Tendsto y (nhdsWithin τ (Set.Iio τ)) (nhds y_minus))
    (hright : Tendsto y (nhdsWithin τ (Set.Ioi τ)) (nhds y_plus)) :
    y_plus = NormedSpace.exp M *ᵥ y_minus := by
  obtain ⟨ym, yp, hlm, hlp, heq⟩ := hy.exists_tendsto_Iio_Ioi_eq_exp_mulVec
  have hm : y_minus = ym := tendsto_nhds_unique hleft hlm
  have hp : y_plus = yp := tendsto_nhds_unique hright hlp
  rw [hp, hm, heq]

/-- Inhabitation of `IsImpulsiveDeltaSolution`: for every matrix `M`, impulse time `τ`, and
pre-impulse state `v₀`, the right-continuous step function jumping from `v₀` to `exp M *ᵥ v₀` at
`τ` is a nascent-delta impulsive solution. -/
theorem exists_isImpulsiveDeltaSolution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (v₀ : Fin m → ℝ) :
    ∃ y : ℝ → Fin m → ℝ,
      IsImpulsiveDeltaSolution M τ y ∧
        (∀ t < τ, y t = v₀) ∧ (∀ t ≥ τ, y t = NormedSpace.exp M *ᵥ v₀) := by
  let y : ℝ → Fin m → ℝ := fun t ↦ if t < τ then v₀ else NormedSpace.exp M *ᵥ v₀
  refine ⟨y, ⟨fun ε ↦ pulseApproxTrajectory M τ ε v₀,
    fun ε hε ↦ isPulseApproxSolution_pulseApproxTrajectory M τ hε v₀, ?_⟩,
    fun t ht ↦ by simp [y, ht], fun t ht ↦ by simp [y, not_lt.mpr ht]⟩
  intro t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [y, hlt, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
    exact (pulseApproxTrajectory_of_le_sub M τ ε v₀ (by linarith [hε.2])).symm
  · simp only [y, not_lt.mpr hgt.le, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgt)] with ε hε
    exact (pulseApproxTrajectory_of_add_le M τ hε.1 v₀ (by linarith [hε.2])).symm

end NascentPulse

/-! ### 2. Stacked network state, impulsive trajectories, and pulse-train approximation -/

section AgentState

/-- Extract the `n`-dimensional state vector `x_i ∈ ℝ^n` of agent `i : Fin q` from a stacked
network state `x : Fin q × Fin n → ℝ`. -/
def agentState {q n : ℕ} (x : Fin q × Fin n → ℝ) (i : Fin q) : Fin n → ℝ :=
  fun r ↦ x (i, r)

/-- Definitional unfolding of `agentState`. -/
theorem agentState_def {q n : ℕ} (x : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState x i = fun r ↦ x (i, r) := rfl

@[simp, grind =] theorem agentState_apply {q n : ℕ} (x : Fin q × Fin n → ℝ) (i : Fin q)
    (r : Fin n) : agentState x i r = x (i, r) := rfl

@[simp] theorem agentState_zero {q n : ℕ} (i : Fin q) :
    agentState (0 : Fin q × Fin n → ℝ) i = 0 := rfl

@[simp] theorem agentState_add {q n : ℕ} (x y : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState (x + y) i = agentState x i + agentState y i := rfl

@[simp] theorem agentState_sub {q n : ℕ} (x y : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState (x - y) i = agentState x i - agentState y i := rfl

@[simp] theorem agentState_neg {q n : ℕ} (x : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState (-x) i = -agentState x i := rfl

@[simp] theorem agentState_smul {q n : ℕ} (c : ℝ) (x : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState (c • x) i = c • agentState x i := rfl

/-- Extensionality of stacked network states via agent slices. -/
theorem eq_of_forall_agentState_eq {q n : ℕ} {x y : Fin q × Fin n → ℝ}
    (h : ∀ i : Fin q, agentState x i = agentState y i) : x = y := by
  ext ⟨i, r⟩
  exact congrFun (h i) r

/-- Block-diagonal Kronecker action `(1 ⊗ₖ M) *ᵥ x` acts independently as `M *ᵥ x_i` on every
agent `i`. -/
@[simp]
theorem agentState_one_kronecker_mulVec {q n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ M) *ᵥ x) i = M *ᵥ agentState x i := by
  ext r
  simp only [agentState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- General Kronecker action `(G ⊗ₖ M) *ᵥ x` on agent `i` expands as `∑ j, G i j • (M *ᵥ x_j)`. -/
theorem agentState_kronecker_mulVec {q n : ℕ} (G : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin q × Fin n → ℝ) (i : Fin q) :
    agentState ((G ⊗ₖ M) *ᵥ x) i = ∑ j : Fin q, G i j • (M *ᵥ agentState x j) := by
  ext r
  simp only [agentState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end AgentState

section ImpulsiveNetwork

/-- Continuous-time trajectory predicate for the periodic impulsive linear network
`ẋ(t) = (I ⊗ A) x(t)` (`t ≠ k T`), `x(k T⁺) = exp (-μ (Γ ⊗ B K)) x(k T⁻)` (`k ≥ 1`), adopting
right-continuity `x(k T⁺) = x(k T)` at every sampling instant `k T` (`k ≥ 0`). -/
def IsImpulsiveNetworkTrajectory {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) (x : ℝ → Fin q × Fin n → ℝ) : Prop :=
  (∀ k : ℕ, ∀ t ∈ Set.Ioo ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T),
    HasDerivAt x (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) *ᵥ x t) t) ∧
  (∀ k : ℕ,
    Tendsto x (nhdsWithin ((k : ℝ) * T) (Set.Ioi ((k : ℝ) * T))) (nhds (x ((k : ℝ) * T)))) ∧
  (∀ k : ℕ, 1 ≤ k →
    ∃ x_minus : Fin q × Fin n → ℝ,
      Tendsto x (nhdsWithin ((k : ℝ) * T) (Set.Iio ((k : ℝ) * T))) (nhds x_minus) ∧
        x ((k : ℝ) * T) = NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *ᵥ x_minus)

/-- Definitional unfolding of `IsImpulsiveNetworkTrajectory`. -/
theorem isImpulsiveNetworkTrajectory_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) (x : ℝ → Fin q × Fin n → ℝ) :
    IsImpulsiveNetworkTrajectory A B K Γ μ T x ↔
      (∀ k : ℕ, ∀ t ∈ Set.Ioo ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T),
        HasDerivAt x (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) *ᵥ x t) t) ∧
      (∀ k : ℕ,
        Tendsto x (nhdsWithin ((k : ℝ) * T) (Set.Ioi ((k : ℝ) * T))) (nhds (x ((k : ℝ) * T)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ x_minus : Fin q × Fin n → ℝ,
          Tendsto x (nhdsWithin ((k : ℝ) * T) (Set.Iio ((k : ℝ) * T))) (nhds x_minus) ∧
            x ((k : ℝ) * T) = NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *ᵥ x_minus) :=
  Iff.rfl

/-- Canonical right-continuous trajectory on `[0, ∞)` of the periodic impulsive network starting
from initial state `x₀` at `t = 0`: on `[(k : ℝ) * T, ((k + 1) : ℝ) * T)` (`k = ⌊t / T⌋₊`), it
applies `k` discrete period steps `(exp (-μ (Γ ⊗ B K)) * exp (T • (1 ⊗ A))) ^ k` followed by free
drift `exp ((t - k T) • (1 ⊗ A))`. -/
noncomputable def impulsiveNetworkTrajectory {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) (x₀ : Fin q × Fin n → ℝ) (t : ℝ) :
    Fin q × Fin n → ℝ :=
  NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
    (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ ⌊t / T⌋₊) *ᵥ x₀)

/-- Definitional unfolding of `impulsiveNetworkTrajectory`. -/
theorem impulsiveNetworkTrajectory_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) (x₀ : Fin q × Fin n → ℝ) (t : ℝ) :
    impulsiveNetworkTrajectory A B K Γ μ T x₀ t =
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
        (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ ⌊t / T⌋₊) *ᵥ x₀) :=
  rfl

@[simp]
theorem impulsiveNetworkTrajectory_zero {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) (x₀ : Fin q × Fin n → ℝ) :
    impulsiveNetworkTrajectory A B K Γ μ T x₀ 0 = x₀ := by
  simp [impulsiveNetworkTrajectory_def]

/-- Evaluation of `impulsiveNetworkTrajectory` on the `k`-th inter-impulse half-open
interval `[k T, (k + 1) T)` for `0 < T`. -/
theorem impulsiveNetworkTrajectory_of_mem_Ico {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : Fin q × Fin n → ℝ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :
    impulsiveNetworkTrajectory A B K Γ μ T x₀ t =
      NormedSpace.exp ((t - (k : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
        (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) := by
  have hfloor : ⌊t / T⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hT.le)]
    exact ⟨(le_div_iff₀ hT).mpr ht.1, (div_lt_iff₀ hT).mpr (by simpa [Nat.cast_add] using ht.2)⟩
  rw [impulsiveNetworkTrajectory_def, hfloor]

/-- At exact period multiples `t = k T` (`0 < T`), `impulsiveNetworkTrajectory` equals the
`k`-th power of the one-period propagator applied to `x₀`. -/
theorem impulsiveNetworkTrajectory_mul_period {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : Fin q × Fin n → ℝ) (k : ℕ) :
    impulsiveNetworkTrajectory A B K Γ μ T x₀ ((k : ℝ) * T) =
      ((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
          NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀ := by
  have hmem : (k : ℝ) * T ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) :=
    ⟨le_rfl, by push_cast; linarith⟩
  rw [impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ hmem, sub_self, zero_smul,
    NormedSpace.exp_zero, one_mulVec]

/-- For `0 < T`, `impulsiveNetworkTrajectory A B K Γ μ T x₀` satisfies
`IsImpulsiveNetworkTrajectory A B K Γ μ T`. -/
theorem isImpulsiveNetworkTrajectory_impulsiveNetworkTrajectory {q n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (μ : ℝ)
    {T : ℝ} (hT : 0 < T) (x₀ : Fin q × Fin n → ℝ) :
    IsImpulsiveNetworkTrajectory A B K Γ μ T (impulsiveNetworkTrajectory A B K Γ μ T x₀) := by
  let P : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
    NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
      NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))
  let M : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
    (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A
  refine ⟨?_, ?_, ?_⟩
  · intro k t ht
    let vk : Fin q × Fin n → ℝ := (P ^ k) *ᵥ x₀
    have hev : impulsiveNetworkTrajectory A B K Γ μ T x₀ =ᶠ[nhds t]
        fun s ↦ NormedSpace.exp ((1 * (s - (k : ℝ) * T)) • M) *ᵥ vk := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [one_mul]
      exact impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ (Set.mem_Ico_of_Ioo hs)
    have hd := hasDerivAt_exp_affine_smul_mulVec M vk 1 ((k : ℝ) * T) t
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [one_smul, one_mul]
    exact congrArg (M *ᵥ ·)
      (impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ (Set.mem_Ico_of_Ioo ht)).symm
  · intro k
    let vk : Fin q × Fin n → ℝ := (P ^ k) *ᵥ x₀
    have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((s - (k : ℝ) * T) • M) *ᵥ vk) :=
      continuous_exp_smul_mulVec M vk (continuous_id.sub continuous_const)
    have hval : NormedSpace.exp (((k : ℝ) * T - (k : ℝ) * T) • M) *ᵥ vk =
        impulsiveNetworkTrajectory A B K Γ μ T x₀ ((k : ℝ) * T) := by
      rw [sub_self, zero_smul, NormedSpace.exp_zero, one_mulVec,
        impulsiveNetworkTrajectory_mul_period A B K Γ μ hT x₀ k]
    have hlim0 : Tendsto (fun s : ℝ ↦ NormedSpace.exp ((s - (k : ℝ) * T) • M) *ᵥ vk)
        (nhdsWithin ((k : ℝ) * T) (Set.Ioi ((k : ℝ) * T)))
        (nhds (impulsiveNetworkTrajectory A B K Γ μ T x₀ ((k : ℝ) * T))) := by
      rw [← hval]
      exact (hcont.tendsto ((k : ℝ) * T)).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by push_cast; linarith :
        (k : ℝ) * T < ((k + 1 : ℕ) : ℝ) * T)] with s hs
    exact (impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ (Set.mem_Ico_of_Ioo hs)).symm
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let vm : Fin q × Fin n → ℝ := (P ^ m) *ᵥ x₀
    let x_minus : Fin q × Fin n → ℝ := NormedSpace.exp (T • M) *ᵥ vm
    refine ⟨x_minus, ?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((s - (m : ℝ) * T) • M) *ᵥ vm) :=
        continuous_exp_smul_mulVec M vm (continuous_id.sub continuous_const)
      have hval : NormedSpace.exp ((((m + 1 : ℕ) : ℝ) * T - (m : ℝ) * T) • M) *ᵥ vm = x_minus := by
        have hsub_eq : ((m + 1 : ℕ) : ℝ) * T - (m : ℝ) * T = T := by push_cast; ring
        rw [hsub_eq]
      have hlim_m : Tendsto (fun s : ℝ ↦ NormedSpace.exp ((s - (m : ℝ) * T) • M) *ᵥ vm)
          (nhdsWithin (((m + 1 : ℕ) : ℝ) * T) (Set.Iio (((m + 1 : ℕ) : ℝ) * T)))
          (nhds x_minus) := by
        rw [← hval]
        exact (hcont.tendsto (((m + 1 : ℕ) : ℝ) * T)).mono_left nhdsWithin_le_nhds
      refine hlim_m.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by push_cast; linarith :
          (m : ℝ) * T < ((m + 1 : ℕ) : ℝ) * T)] with s hs
      exact (impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ (Set.mem_Ico_of_Ioo hs)).symm
    · rw [impulsiveNetworkTrajectory_mul_period A B K Γ μ hT x₀ (m + 1)]
      change (P ^ (m + 1)) *ᵥ x₀ = NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *ᵥ x_minus
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change P *ᵥ vm = NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *ᵥ (NormedSpace.exp (T • M) *ᵥ vm)
      exact (Matrix.mulVec_mulVec vm _ _).symm

/-- Inter-impulse drift formula: any trajectory `x` satisfying
`IsImpulsiveNetworkTrajectory A B K Γ μ T x` (`0 < T`) evolves on `[k T, (k + 1) T)` as
`x(t) = exp ((t - k T) • (1 ⊗ A)) *ᵥ x(k T)`. -/
theorem IsImpulsiveNetworkTrajectory.eq_exp_mulVec_of_mem_Ico {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :
    x t = NormedSpace.exp ((t - (k : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
      x ((k : ℝ) * T) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp
  · exact eq_exp_mulVec_on_Ioo ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)
      (hx.1 k) (hx.2.1 k) t ⟨hgt, ht.2⟩

/-- **One-period discrete recurrence**: for `0 < T`, any trajectory satisfying
`IsImpulsiveNetworkTrajectory A B K Γ μ T x` obeys
`x((k + 1) T) = (exp (-μ (Γ ⊗ B K)) * exp (T • (1 ⊗ A))) *ᵥ x(k T)` for every `k : ℕ`. -/
theorem IsImpulsiveNetworkTrajectory.mul_period_succ {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    (hT : 0 < T) (k : ℕ) :
    x (((k + 1 : ℕ) : ℝ) * T) =
      (NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) *ᵥ x ((k : ℝ) * T) := by
  obtain ⟨x_minus, hleft, hjump⟩ := hx.2.2 (k + 1) (Nat.succ_pos k)
  let M : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ := (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A
  have hcont : Continuous (fun s : ℝ ↦
      NormedSpace.exp ((s - (k : ℝ) * T) • M) *ᵥ x ((k : ℝ) * T)) :=
    continuous_exp_smul_mulVec M (x ((k : ℝ) * T)) (continuous_id.sub continuous_const)
  have hval : NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T) • M) *ᵥ x ((k : ℝ) * T) =
      NormedSpace.exp (T • M) *ᵥ x ((k : ℝ) * T) := by
    have hsub_eq : ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T := by push_cast; ring
    rw [hsub_eq]
  have hlim_drift : Tendsto (fun s : ℝ ↦
      NormedSpace.exp ((s - (k : ℝ) * T) • M) *ᵥ x ((k : ℝ) * T))
      (nhdsWithin (((k + 1 : ℕ) : ℝ) * T) (Set.Iio (((k + 1 : ℕ) : ℝ) * T)))
      (nhds (NormedSpace.exp (T • M) *ᵥ x ((k : ℝ) * T))) := by
    rw [← hval]
    exact (hcont.tendsto (((k + 1 : ℕ) : ℝ) * T)).mono_left nhdsWithin_le_nhds
  have hev : x =ᶠ[nhdsWithin (((k + 1 : ℕ) : ℝ) * T) (Set.Iio (((k + 1 : ℕ) : ℝ) * T))]
      fun s ↦ NormedSpace.exp ((s - (k : ℝ) * T) • M) *ᵥ x ((k : ℝ) * T) := by
    filter_upwards [Ioo_mem_nhdsLT (by push_cast; linarith :
        (k : ℝ) * T < ((k + 1 : ℕ) : ℝ) * T)] with s hs
    exact hx.eq_exp_mulVec_of_mem_Ico (Set.mem_Ico_of_Ioo hs)
  have hxm : x_minus = NormedSpace.exp (T • M) *ᵥ x ((k : ℝ) * T) :=
    tendsto_nhds_unique hleft (hlim_drift.congr' hev.symm)
  rw [hjump, hxm, ← Matrix.mulVec_mulVec]

/-- Iterated period-to-period propagator formula: for `0 < T`,
`x(k T) = ((exp (-μ (Γ ⊗ B K)) * exp (T • (1 ⊗ A))) ^ k) *ᵥ x(0)` for every `k : ℕ`. -/
theorem IsImpulsiveNetworkTrajectory.mul_period_eq_pow {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    (hT : 0 < T) (k : ℕ) :
    x ((k : ℝ) * T) =
      ((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx.mul_period_succ hT k, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Uniqueness of periodic impulsive network trajectories on `[0, ∞)`**: for `0 < T`, every
trajectory `x` satisfying `IsImpulsiveNetworkTrajectory A B K Γ μ T x` agrees with
`impulsiveNetworkTrajectory A B K Γ μ T (x 0)` at all `t ≥ 0`. -/
theorem IsImpulsiveNetworkTrajectory.eq_impulsiveNetworkTrajectory_of_nonneg {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    x t = impulsiveNetworkTrajectory A B K Γ μ T (x 0) t := by
  let k : ℕ := ⌊t / T⌋₊
  have hk_mem : t ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := by
    refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)), ?_⟩
    have hlt : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mp hlt
  rw [hx.eq_exp_mulVec_of_mem_Ico hk_mem, hx.mul_period_eq_pow hT k,
    impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT (x 0) hk_mem]

/-- One-period propagator of the switched resistor-coupled pulse-train system
`ẋ = (I ⊗ A) x - (1 / r) σ(t) (Γ ⊗ B K) x` over a period of length `T` with switch closed of
duration `d` and fixed ratio `d / r = μ` (`1 / r = μ / d`): decoupled drift
`exp ((T - d) • (1 ⊗ A))` followed by coupled evolution
`exp (d • ((1 ⊗ A) - (μ / d) • (Γ ⊗ B K)))`. -/
noncomputable def pulseTrainPeriodPropagator {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T d : ℝ) :
    Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
  NormedSpace.exp (d • (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) - (μ / d) • (Γ ⊗ₖ (B * K)))) *
    NormedSpace.exp ((T - d) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))

/-- Definitional unfolding of `pulseTrainPeriodPropagator`. -/
theorem pulseTrainPeriodPropagator_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T d : ℝ) :
    pulseTrainPeriodPropagator A B K Γ μ T d =
      NormedSpace.exp (d • (((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) - (μ / d) • (Γ ⊗ₖ (B * K)))) *
        NormedSpace.exp ((T - d) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) :=
  rfl

/-- **Zero-width pulse-train limit**: as the pulse duration `d → 0⁺` at fixed impulse strength
`μ = d / r`, the switched one-period propagator `pulseTrainPeriodPropagator A B K Γ μ T d`
converges to the impulsive one-period propagator
`exp ((-μ) • (Γ ⊗ₖ (B * K))) * exp (T • (1 ⊗ₖ A))`. -/
theorem tendsto_pulseTrainPeriodPropagator {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) :
    Tendsto (fun d : ℝ ↦ pulseTrainPeriodPropagator A B K Γ μ T d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)))) := by
  open scoped Matrix.Norms.Operator in
  have hexp_cont : Continuous
      (NormedSpace.exp : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ →
        Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).continuous
  have hcont1 : Continuous (fun d : ℝ ↦
      NormedSpace.exp (d • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) - μ • (Γ ⊗ₖ (B * K)))) :=
    hexp_cont.comp ((continuous_id.smul continuous_const).sub continuous_const)
  have hcont2 : Continuous (fun d : ℝ ↦
      NormedSpace.exp ((T - d) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) :=
    hexp_cont.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hcont_prod := hcont1.mul hcont2
  have hval0 :
      NormedSpace.exp ((0 : ℝ) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) - μ • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp ((T - 0) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
      NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) := by
    rw [zero_smul, zero_sub, sub_zero, neg_smul]
  have hlim : Tendsto (fun d : ℝ ↦
      NormedSpace.exp (d • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A) - μ • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp ((T - d) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)))) := by
    rw [← hval0]
    exact (hcont_prod.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd_ne : d ≠ 0 := ne_of_gt hd
  rw [pulseTrainPeriodPropagator_def, smul_sub, smul_smul, mul_div_cancel₀ μ hd_ne]

end ImpulsiveNetwork

/-! ### 3. Synchronous networks and sampled-time synchronization equivalence -/

section Synchronization

/-- The periodic impulsive network `(A, B, K, Γ, μ, T)` is **synchronous** if for every trajectory
`x` satisfying `IsImpulsiveNetworkTrajectory A B K Γ μ T x` and every pair of agents
`(i, j)`, the Euclidean `L²` norm `‖x_i(t) - x_j(t)‖₂` converges to `0` as `t → ∞`. -/
def IsSynchronousNetwork {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) : Prop :=
  ∀ x : ℝ → Fin q × Fin n → ℝ, IsImpulsiveNetworkTrajectory A B K Γ μ T x →
    ∀ i j : Fin q,
      Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (agentState (x t) i - agentState (x t) j)‖)
        atTop (nhds 0)

/-- Definitional unfolding of `IsSynchronousNetwork`. -/
theorem isSynchronousNetwork_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) :
    IsSynchronousNetwork A B K Γ μ T ↔
      ∀ x : ℝ → Fin q × Fin n → ℝ, IsImpulsiveNetworkTrajectory A B K Γ μ T x →
        ∀ i j : Fin q,
          Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (agentState (x t) i - agentState (x t) j)‖)
            atTop (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem isSynchronousNetwork_iff {q n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin n) ℝ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ} :
    IsSynchronousNetwork A B K Γ μ T ↔
      ∀ x : ℝ → Fin q × Fin n → ℝ, IsImpulsiveNetworkTrajectory A B K Γ μ T x →
        ∀ i j : Fin q,
          Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (agentState (x t) i - agentState (x t) j)‖)
            atTop (nhds 0) :=
  Iff.rfl

private lemma tendsto_norm_toLp_two_zero_iff {α : Type*} {l : Filter α} {n : ℕ}
    {f : α → Fin n → ℝ} :
    Tendsto (fun a ↦ ‖WithLp.toLp 2 (f a)‖) l (nhds 0) ↔ Tendsto f l (nhds 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont := PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
    have hcomp := (hcont.tendsto (0 : EuclideanSpace ℝ (Fin n))).comp h
    exact hcomp.congr fun a ↦ rfl
  · have hcont := PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
    have hcomp := (hcont.tendsto (0 : Fin n → ℝ)).comp h
    exact hcomp.congr fun a ↦ rfl

private lemma tendsto_natFloor_div_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ ⌊t / T⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨(N : ℝ) * T, fun t ht ↦ Nat.le_floor ((le_div_iff₀ hT).mpr ht)⟩

/-- Equivalence of `IsSynchronousNetwork` with pointwise convergence
`agentState (x t) i - agentState (x t) j → 0` as `t → ∞`. -/
theorem isSynchronousNetwork_iff_tendsto_sub {q n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin n) ℝ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ} :
    IsSynchronousNetwork A B K Γ μ T ↔
      ∀ x : ℝ → Fin q × Fin n → ℝ, IsImpulsiveNetworkTrajectory A B K Γ μ T x →
        ∀ i j : Fin q,
          Tendsto (fun t : ℝ ↦ agentState (x t) i - agentState (x t) j) atTop (nhds 0) := by
  simp only [isSynchronousNetwork_iff, tendsto_norm_toLp_two_zero_iff]

/-- **Sampled-to-continuous synchronization criterion**: for `0 < T`, if the discrete period-sampled
agent differences `‖x_i[k] - x_j[k]‖₂` tend to `0` as `k → ∞` for all pairs `(i, j)` and all
initial states `x₀`, then the continuous-time impulsive network is synchronous. -/
theorem isSynchronousNetwork_of_discrete_tendsto {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T)
    (hdisc : ∀ x₀ : Fin q × Fin n → ℝ, ∀ i j : Fin q,
      Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2
        (agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) i -
          agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) j)‖)
        atTop (nhds 0)) :
    IsSynchronousNetwork A B K Γ μ T := by
  rw [isSynchronousNetwork_iff_tendsto_sub]
  intro x hx i j
  let P : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
    NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
      NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))
  let e : ℕ → Fin n → ℝ := fun k ↦
    agentState (((P ^ k) *ᵥ x 0)) i - agentState (((P ^ k) *ᵥ x 0)) j
  have he_lim : Tendsto e atTop (nhds 0) :=
    tendsto_norm_toLp_two_zero_iff.mp (hdisc (x 0) i j)
  have he_comp : Tendsto (fun t : ℝ ↦ e ⌊t / T⌋₊) atTop (nhds 0) :=
    he_lim.comp (tendsto_natFloor_div_atTop hT)
  open scoped Matrix.Norms.Operator in
  let C : ℝ := Real.exp (‖A‖ * T)
  have hnorm_drift : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • A) *ᵥ (e ⌊t / T⌋₊)‖ ≤
        C * ‖e ⌊t / T⌋₊‖ := fun t ht ↦ by
    let s : ℝ := t - (⌊t / T⌋₊ : ℝ) * T
    have hs_nonneg : 0 ≤ s :=
      sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)))
    have hs_le : s ≤ T := by
      have hlt : t / T < (⌊t / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      linarith [(div_lt_iff₀ hT).mp hlt]
    have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Matrix.linfty_opNorm_def]; simp
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        simp
    have hexp_le : ‖NormedSpace.exp (s • A)‖ ≤ C := by
      refine (TauCeti.norm_exp_smul_le hone A s).trans ?_
      rw [Real.exp_le_exp, Real.norm_eq_abs, abs_of_nonneg hs_nonneg]
      exact mul_le_mul_of_nonneg_left hs_le (norm_nonneg A)
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
  have hnorm_zero : Tendsto (fun t : ℝ ↦ C * ‖e ⌊t / T⌋₊‖) atTop (nhds 0) := by
    simpa [mul_zero] using he_comp.norm.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_zero
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  have hk_mem : t ∈ Set.Ico ((⌊t / T⌋₊ : ℝ) * T) (((⌊t / T⌋₊ + 1 : ℕ) : ℝ) * T) := by
    refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)), ?_⟩
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hxt : x t =
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
        (((P ^ ⌊t / T⌋₊) *ᵥ x 0)) := by
    rw [hx.eq_exp_mulVec_of_mem_Ico hk_mem, hx.mul_period_eq_pow hT ⌊t / T⌋₊]
  have hexp_kron :
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
        (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • A) := by
    rw [← kronecker_smul, exp_one_kronecker]
  have hdiff : agentState (x t) i - agentState (x t) j =
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • A) *ᵥ (e ⌊t / T⌋₊) := by
    rw [hxt, hexp_kron, agentState_one_kronecker_mulVec, agentState_one_kronecker_mulVec,
      ← Matrix.mulVec_sub]
  rw [hdiff]
  exact hnorm_drift t ht

/-- **Equivalence between continuous-time and period-sampled synchronization**: for `0 < T`,
`IsSynchronousNetwork A B K Γ μ T` holds if and only if the discrete period-sampled
Euclidean differences `‖x_i[k] - x_j[k]‖₂` converge to `0` as `k → ∞` for all `(i, j)` and all `x₀`.
-/
theorem isSynchronousNetwork_iff_discrete_tendsto {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T) :
    IsSynchronousNetwork A B K Γ μ T ↔
      ∀ x₀ : Fin q × Fin n → ℝ, ∀ i j : Fin q,
        Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2
          (agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
              NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) i -
            agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
              NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) j)‖)
          atTop (nhds 0) := by
  refine ⟨fun hsync x₀ i j ↦ ?_, isSynchronousNetwork_of_discrete_tendsto hT⟩
  have htraj := isImpulsiveNetworkTrajectory_impulsiveNetworkTrajectory A B K Γ μ hT x₀
  have hcont := hsync (impulsiveNetworkTrajectory A B K Γ μ T x₀) htraj i j
  have hmul_top : Tendsto (fun k : ℕ ↦ (k : ℝ) * T) atTop atTop :=
    Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop
  have hcomp := hcont.comp hmul_top
  refine hcomp.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [impulsiveNetworkTrajectory_mul_period A B K Γ μ hT x₀ k]

/-- Pointwise vector-difference version of `isSynchronousNetwork_iff_discrete_tendsto`
(`0 < T`). -/
theorem isSynchronousNetwork_iff_discrete_tendsto_sub {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T) :
    IsSynchronousNetwork A B K Γ μ T ↔
      ∀ x₀ : Fin q × Fin n → ℝ, ∀ i j : Fin q,
        Tendsto (fun k : ℕ ↦
          agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
              NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) i -
            agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
              NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) j)
          atTop (nhds 0) := by
  rw [isSynchronousNetwork_iff_discrete_tendsto hT]
  simp only [tendsto_norm_toLp_two_zero_iff]

/-- Pointwise vector-difference sufficient condition for `IsSynchronousNetwork` (`0 < T`). -/
theorem isSynchronousNetwork_of_discrete_tendsto_sub {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T)
    (hdisc : ∀ x₀ : Fin q × Fin n → ℝ, ∀ i j : Fin q,
      Tendsto (fun k : ℕ ↦
        agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) i -
          agentState (((NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
            NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ k) *ᵥ x₀) j)
        atTop (nhds 0)) :
    IsSynchronousNetwork A B K Γ μ T :=
  (isSynchronousNetwork_iff_discrete_tendsto_sub hT).mpr hdisc

private lemma exp_kronecker_mulVec_eq_self_of_agentState_eq {q n : ℕ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {x : Fin q × Fin n → ℝ}
    (hx : ∀ i j : Fin q, agentState x i = agentState x j) :
    NormedSpace.exp (s • (Γ ⊗ₖ M)) *ᵥ x = x := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · ext ⟨i, _⟩
    exact Fin.elim0 i
  · let i₀ : Fin q := ⟨0, hq⟩
    have hker : (s • (Γ ⊗ₖ M)) *ᵥ x = 0 := by
      refine eq_of_forall_agentState_eq fun i ↦ ?_
      rw [agentState_zero, smul_mulVec, agentState_smul, agentState_kronecker_mulVec]
      have hconst : ∀ j : Fin q, M *ᵥ agentState x j = M *ᵥ agentState x i₀ :=
        fun j ↦ by rw [hx j i₀]
      simp_rw [hconst, ← Finset.sum_smul]
      have hrow : ∑ j : Fin q, Γ i j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hΓ i
      rw [hrow, zero_smul, smul_zero]
    have hpow : ∀ m : ℕ, ((s • (Γ ⊗ₖ M)) ^ (m + 1)) *ᵥ x = 0 := fun m ↦ by
      induction m with
      | zero => simpa using hker
      | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_zero]
    open scoped Matrix.Norms.Operator in
    have hseries : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (s • (Γ ⊗ₖ M)) ^ m)
        (NormedSpace.exp (s • (Γ ⊗ₖ M))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • (Γ ⊗ₖ M))
    ext p
    have hp : HasSum (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹ • (s • (Γ ⊗ₖ M)) ^ m) *ᵥ x) p)
        ((NormedSpace.exp (s • (Γ ⊗ₖ M)) *ᵥ x) p) := by
      have hcont : Continuous (fun Q : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ ↦ (Q *ᵥ x) p) := by
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_sum_real Finset.univ fun p' _ ↦ ?_
        have hentry : Continuous (fun Q : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ ↦ Q p p') :=
          (continuous_apply p').comp (continuous_apply p)
        exact hentry.mul continuous_const
      let φ : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ →+ ℝ :=
        { toFun := fun Q ↦ (Q *ᵥ x) p
          map_zero' := by simp
          map_add' := fun Q₁ Q₂ ↦ by simp [Matrix.add_mulVec] }
      exact hseries.map φ hcont
    have hzero_tail : ∀ m : ℕ,
        ((((m + 1).factorial : ℝ)⁻¹ • (s • (Γ ⊗ₖ M)) ^ (m + 1)) *ᵥ x) p = 0 := fun m ↦ by
      rw [Matrix.smul_mulVec, hpow m, smul_zero, Pi.zero_apply]
    have htail := (hasSum_nat_add_iff' 1).mpr hp
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul, one_mulVec, hzero_tail] at htail
    exact sub_eq_zero.mp (htail.unique hasSum_zero)

/-- **Forward invariance of exact synchronization**: for `0 < T`, a zero-row-sum coupling matrix
`Γ *ᵥ 1 = 0`, and any trajectory `x` satisfying `IsImpulsiveNetworkTrajectory A B K Γ μ T x`,
if `x_i(k T) = x_j(k T)` for all `(i, j)` at some sample `k`, then `x_i(t) = x_j(t)` for all
`t ≥ k T` and all `(i, j)`. -/
theorem IsImpulsiveNetworkTrajectory.agentState_eq_of_ge_mul_period {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    (hT : 0 < T) (hΓ : Γ *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) = 0) {k : ℕ}
    (hsync : ∀ i j : Fin q, agentState (x ((k : ℝ) * T)) i = agentState (x ((k : ℝ) * T)) j)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (i j : Fin q) :
    agentState (x t) i = agentState (x t) j := by
  have hstep : ∀ d : ℕ, ∀ a b : Fin q,
      agentState (x (((k + d : ℕ) : ℝ) * T)) a = agentState (x (((k + d : ℕ) : ℝ) * T)) b := by
    intro d
    induction d with
    | zero => simpa using hsync
    | succ d ih =>
      intro a b
      rw [show (k + (d + 1) : ℕ) = (k + d) + 1 by omega, hx.mul_period_succ hT (k + d),
        ← Matrix.mulVec_mulVec]
      have hdrift_eq : ∀ u v : Fin q,
          agentState (NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
            x (((k + d : ℕ) : ℝ) * T)) u =
          agentState (NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
            x (((k + d : ℕ) : ℝ) * T)) v := fun u v ↦ by
        have hexp_kron : NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
            (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ NormedSpace.exp (T • A) := by
          rw [← kronecker_smul, exp_one_kronecker]
        rw [hexp_kron, agentState_one_kronecker_mulVec, agentState_one_kronecker_mulVec, ih u v]
      rw [exp_kronecker_mulVec_eq_self_of_agentState_eq hΓ (B * K) (-μ) hdrift_eq]
      exact hdrift_eq a b
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht
  have hkm : k ≤ ⌊t / T⌋₊ := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  have hm_mem : t ∈ Set.Ico (((k + d : ℕ) : ℝ) * T) ((((k + d) + 1 : ℕ) : ℝ) * T) := by
    rw [← hd]
    refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht_nonneg hT.le)), ?_⟩
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hexp_kron :
      NormedSpace.exp ((t - ((k + d : ℕ) : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
        (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ NormedSpace.exp ((t - ((k + d : ℕ) : ℝ) * T) • A) := by
    rw [← kronecker_smul, exp_one_kronecker]
  rw [hx.eq_exp_mulVec_of_mem_Ico hm_mem, hexp_kron, agentState_one_kronecker_mulVec,
    agentState_one_kronecker_mulVec, hstep d i j]

/-- Strict-inequality corollary (`t > k T`) of forward synchronization invariance for a general
zero-row-sum coupling matrix `Γ *ᵥ 1 = 0`. -/
theorem IsImpulsiveNetworkTrajectory.agentState_eq_of_gt_mul_period {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K Γ μ T x)
    (hT : 0 < T) (hΓ : Γ *ᵥ (fun _ : Fin q ↦ (1 : ℝ)) = 0) {k : ℕ}
    (hsync : ∀ i j : Fin q, agentState (x ((k : ℝ) * T)) i = agentState (x ((k : ℝ) * T)) j)
    {t : ℝ} (ht : (k : ℝ) * T < t) (i j : Fin q) :
    agentState (x t) i = agentState (x t) j :=
  hx.agentState_eq_of_ge_mul_period hT hΓ hsync ht.le i j

/-- Forward synchronization invariance on `t ≥ k T` specialized to any weighted digraph
out-Laplacian `γ.outLaplacian` (requiring no separate row-sum hypothesis). -/
theorem IsImpulsiveNetworkTrajectory.outLaplacian_agentState_eq_of_ge_mul_period {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K γ.outLaplacian μ T x)
    (hT : 0 < T) {k : ℕ}
    (hsync : ∀ i j : Fin q, agentState (x ((k : ℝ) * T)) i = agentState (x ((k : ℝ) * T)) j)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (i j : Fin q) :
    agentState (x t) i = agentState (x t) j :=
  hx.agentState_eq_of_ge_mul_period hT (γ.outLaplacian_mulVec_const 1) hsync ht i j

/-- Forward synchronization invariance on `t > k T` specialized to any weighted digraph
out-Laplacian `γ.outLaplacian` (requiring no separate row-sum hypothesis). -/
theorem IsImpulsiveNetworkTrajectory.outLaplacian_agentState_eq_of_gt_mul_period {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    {x : ℝ → Fin q × Fin n → ℝ} (hx : IsImpulsiveNetworkTrajectory A B K γ.outLaplacian μ T x)
    (hT : 0 < T) {k : ℕ}
    (hsync : ∀ i j : Fin q, agentState (x ((k : ℝ) * T)) i = agentState (x ((k : ℝ) * T)) j)
    {t : ℝ} (ht : (k : ℝ) * T < t) (i j : Fin q) :
    agentState (x t) i = agentState (x t) j :=
  hx.agentState_eq_of_gt_mul_period hT (γ.outLaplacian_mulVec_const 1) hsync ht i j

end Synchronization

end Papers.arxiv_2308_10237
