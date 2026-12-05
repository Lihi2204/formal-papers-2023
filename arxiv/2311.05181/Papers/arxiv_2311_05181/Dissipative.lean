module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2311_05181.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dissipative Dynamics and Proper Exact Flocking

Formalizes Section 3 of Dykhovychnyi and Panchenko (`arXiv:2311.05181`)
under standard Lean axioms:

- **Total mechanical energy and coercivity bounds**:
  `totalEnergy`, `totalEnergy_nonneg`, `sum_norm_sq_le_totalEnergy`,
  `attractivePotential_le_totalEnergy`, and `continuous_totalEnergy`.
- **Potential gradients without collision-avoidance hypotheses**:
  `pairRepulsivePotential_eq_integral`, `hasDerivAt_pairRepulsivePotential`,
  `hasDerivAt_pairRepulsivePotential_norm`, `hasDerivAt_repulsivePotential`,
  `hasDerivAt_singleAttractivePotential`, `hasDerivAt_singleAttractivePotential_norm`, and
  `hasDerivAt_attractivePotential`.
- **Dissipation rate and energy evolution**:
  `dissipationRate`, `dissipationRate_eq_sum_edges`, `dissipationRate_nonneg`,
  `dissipationRate_eq_zero_iff`, and `hasDerivAt_totalEnergy`.
- **Dissipativity criteria and braking-leader energy growth**:
  `avgVelDev`, `sum_inner_leader_eq_avgVelDev`, `dissipative_of_leader_inner_nonneg`,
  `dissipative_of_dissipation_dominates`, and `energy_deriv_pos_of_braking_leader`.
- **Autonomous dissipative flow, attractor structure, and proper
  exact flocking**:
  `totalEnergy_antitoneOn`, `isCompact_energySublevel`, `energySublevel_posInvariant`,
  `attractor_connected_component_velocity`, `tendsto_dissipationRate_zero`,
  `properExactFlocking_of_zero_leader_acc`, `exhibitsProperExactFlocking_of_zero_leader_acc`,
  `isMovingFrameSolution_const_iff_equilibrium`, and
  `strictly_dissipative_zero_dissipation_iff_equilibrium`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral

public section

/-! ### 1. Total mechanical energy -/

/-- Total mechanical energy `E(X, W) = (1/2) M ∑_i ‖w_i‖^2 + U(X) + Φ(X)` in moving-frame
coordinates. -/
noncomputable def totalEnergy {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) : ℝ :=
  (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 +
    repulsivePotential P X + attractivePotential P X 0

/-- Explicit formula for `totalEnergy`. -/
lemma totalEnergy_def {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    totalEnergy P X W =
      (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 +
        repulsivePotential P X + attractivePotential P X 0 := by
  rfl

/-- Non-negativity of the total mechanical energy. -/
lemma totalEnergy_nonneg {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    0 ≤ totalEnergy P X W := by
  rw [totalEnergy]
  have hkin : 0 ≤ (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) P.hM.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [repulsivePotential_nonneg P X, attractivePotential_nonneg P X 0]

/-- Kinetic energy bound `∑_i ‖w_i‖^2 ≤ (2 / M) E(X, W)`. -/
lemma sum_norm_sq_le_totalEnergy {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    ∑ i : Fin N, ‖W i‖ ^ 2 ≤ (2 / P.M) * totalEnergy P X W := by
  have hkin : (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 ≤ totalEnergy P X W := by
    rw [totalEnergy]
    linarith [repulsivePotential_nonneg P X, attractivePotential_nonneg P X 0]
  have hpos : 0 < 2 / P.M := div_pos zero_lt_two P.hM
  have hmul := mul_le_mul_of_nonneg_left hkin hpos.le
  have hcancel : (2 / P.M) * ((1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2) =
      ∑ i : Fin N, ‖W i‖ ^ 2 := by
    field_simp [P.hM.ne']
  linarith

/-- Single-agent velocity norm-squared bound `‖w_i‖^2 ≤ (2 / M) E(X, W)`. -/
lemma norm_sq_le_totalEnergy {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) (i : Fin N) :
    ‖W i‖ ^ 2 ≤ (2 / P.M) * totalEnergy P X W := by
  refine le_trans ?_ (sum_norm_sq_le_totalEnergy P X W)
  exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖W j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Repulsive potential bound `U(X) ≤ E(X, W)`. -/
lemma repulsivePotential_le_totalEnergy {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    repulsivePotential P X ≤ totalEnergy P X W := by
  rw [totalEnergy]
  have hkin : 0 ≤ (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) P.hM.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [attractivePotential_nonneg P X 0]

/-- Attractive potential bound `Φ(X) ≤ E(X, W)`. -/
lemma attractivePotential_le_totalEnergy {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    attractivePotential P X 0 ≤ totalEnergy P X W := by
  rw [totalEnergy]
  have hkin : 0 ≤ (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) P.hM.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [repulsivePotential_nonneg P X]

/-! ### 2. Potential derivatives and chain rules without collision avoidance -/

/-- Global integral representation `φ_C(s) = A ∫_s^{r_C} w_C(r) r dr` valid for all `s : ℝ` via
the support cut-off `w_C = 0` on `[r_C, ∞)`. -/
lemma pairRepulsivePotential_eq_integral (P : FlockingParams) (s : ℝ) :
    pairRepulsivePotential P s = P.A * ∫ r in s..P.rC, P.wC r * r := by
  rw [pairRepulsivePotential_def]
  by_cases hs : s ≤ P.rC
  · rw [max_eq_right hs]
  · push Not at hs
    rw [max_eq_left hs.le, integral_same, mul_zero]
    have hzero : ∫ r in P.rC..s, P.wC r * r = 0 := by
      have hcongr : ∫ r in P.rC..s, P.wC r * r = ∫ _r in P.rC..s, (0 : ℝ) := by
        refine integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hs.le] at hr
        simp [P.hwC_supp r hr.1]
      rw [hcongr]
      simp
    rw [integral_symm, hzero, neg_zero, mul_zero]

/-- Derivative of the radial repulsive potential `φ_C'(s) = -A w_C(s) s` for all `s : ℝ`. -/
lemma hasDerivAt_pairRepulsivePotential (P : FlockingParams) (s : ℝ) :
    HasDerivAt (pairRepulsivePotential P) (-P.A * P.wC s * s) s := by
  have hcont : Continuous (fun r ↦ P.wC r * r) := P.hwC_c1.continuous.mul continuous_id
  have hint : HasDerivAt (fun u ↦ ∫ r in u..P.rC, P.wC r * r) (-(P.wC s * s)) s :=
    integral_hasDerivAt_left (hcont.intervalIntegrable s P.rC)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  have hmul := hint.const_mul P.A
  have hfn : (fun u ↦ P.A * ∫ r in u..P.rC, P.wC r * r) = pairRepulsivePotential P := by
    ext u
    exact (pairRepulsivePotential_eq_integral P u).symm
  rw [hfn] at hmul
  convert hmul using 1
  ring

private lemma hasDerivAt_norm_of_ne_zero {d : ℕ} {y : ℝ → AgentVec d} {v : AgentVec d} {t : ℝ}
    (hy : HasDerivAt y v t) (hne : y t ≠ 0) :
    HasDerivAt (fun τ ↦ ‖y τ‖) (inner ℝ (y t) v / ‖y t‖) t := by
  have hsq : HasDerivAt (fun τ ↦ ‖y τ‖ ^ 2) (2 * inner ℝ (y t) v) t := hy.norm_sq
  have hpos : 0 < ‖y t‖ := norm_pos_iff.mpr hne
  have hsq_ne : ‖y t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hsqrt := (Real.hasDerivAt_sqrt hsq_ne).comp t hsq
  have hfn : (Real.sqrt ∘ fun τ ↦ ‖y τ‖ ^ 2) = fun τ ↦ ‖y τ‖ := by
    ext τ
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfn, Real.sqrt_sq hpos.le] at hsqrt
  convert hsqrt using 1
  field_simp [hpos.ne']

private lemma hasDerivAt_radial_comp {d : ℕ} {f φ : ℝ → ℝ}
    (hf : ∀ s ≥ 0, HasDerivAt f (φ s * s) s)
    {y : ℝ → AgentVec d} {v : AgentVec d} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun τ ↦ f ‖y τ‖) (φ ‖y t‖ * inner ℝ (y t) v) t := by
  by_cases hne : y t = 0
  · have htarget : φ ‖y t‖ * inner ℝ (y t) v = 0 := by simp [hne]
    rw [htarget, hasDerivAt_iff_isLittleO]
    have hf0 : HasDerivAt f 0 0 := by
      simpa using hf 0 le_rfl
    have ho : (fun s : ℝ ↦ f s - f 0) =o[𝓝 0] (fun s : ℝ ↦ s) := by
      simpa [hasDerivAt_iff_isLittleO] using hf0
    have htend : Tendsto (fun τ ↦ ‖y τ‖) (𝓝 t) (𝓝 0) := by
      simpa [hne] using hy.continuousAt.tendsto.norm
    have hcomp : (fun τ ↦ f ‖y τ‖ - f 0) =o[𝓝 t] (fun τ ↦ ‖y τ‖) :=
      ho.comp_tendsto htend
    have hbigO : (fun τ ↦ ‖y τ‖) =O[𝓝 t] (fun τ ↦ τ - t) := by
      have hsub : (fun τ ↦ y τ - y t) =O[𝓝 t] (fun τ ↦ τ - t) := hy.isBigO_sub
      simpa [hne] using hsub.norm_left
    simpa [hne] using hcomp.trans_isBigO hbigO
  · have hpos : 0 < ‖y t‖ := norm_pos_iff.mpr hne
    have hcomp : HasDerivAt (fun τ ↦ f ‖y τ‖)
        ((φ ‖y t‖ * ‖y t‖) * (inner ℝ (y t) v / ‖y t‖)) t :=
      (hf ‖y t‖ hpos.le).comp t (hasDerivAt_norm_of_ne_zero hy hne)
    have hval : (φ ‖y t‖ * ‖y t‖) * (inner ℝ (y t) v / ‖y t‖) =
        φ ‖y t‖ * inner ℝ (y t) v := by
      rw [mul_assoc, mul_div_cancel₀ _ hpos.ne']
    rwa [hval] at hcomp

/-- Chain rule for `τ ↦ φ_C(‖y(τ)‖)` valid for all trajectories, including collisions `y(t) = 0`. -/
lemma hasDerivAt_pairRepulsivePotential_norm {d : ℕ} (P : FlockingParams)
    {y : ℝ → AgentVec d} {v : AgentVec d} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun τ ↦ pairRepulsivePotential P ‖y τ‖)
      (-inner ℝ (pairConservativeForce P (y t) 0) v) t := by
  have h := hasDerivAt_radial_comp (φ := fun s ↦ -P.A * P.wC s)
    (fun s _ ↦ hasDerivAt_pairRepulsivePotential P s) hy
  have hval : (-P.A * P.wC ‖y t‖) * inner ℝ (y t) v =
      -inner ℝ (pairConservativeForce P (y t) 0) v := by
    rw [pairConservativeForce_def, sub_zero, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rwa [hval] at h

/-- Time derivative of the collective repulsive potential `U(X(t))` along differentiable agent
trajectories. -/
lemma hasDerivAt_repulsivePotential {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d} {t : ℝ}
    (hX : ∀ i : Fin N, HasDerivAt (fun τ ↦ X τ i) (W t i) t) :
    HasDerivAt (fun τ ↦ repulsivePotential P (X τ))
      (-∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i)) t := by
  have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ pairRepulsivePotential P ‖X τ i - X τ j‖)
        (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j)) t := by
    intro i j _
    have hsub : HasDerivAt (fun τ ↦ X τ i - X τ j) (W t i - W t j) t :=
      (hX i).fun_sub (hX j)
    have h := hasDerivAt_pairRepulsivePotential_norm P hsub
    have heq : pairConservativeForce P (X t i - X t j) 0 =
        pairConservativeForce P (X t i) (X t j) := by
      simp [pairConservativeForce_def]
    rwa [heq] at h
  have hsum : HasDerivAt
      (fun τ ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖X τ i - X τ j‖)
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j hj ↦ hpair i j hj
  have hmul := hsum.const_mul (1 / 2 : ℝ)
  have hfn : (fun τ ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      pairRepulsivePotential P ‖X τ i - X τ j‖) = fun τ ↦ repulsivePotential P (X τ) := by
    ext τ
    exact (repulsivePotential_def P (X τ)).symm
  rw [hfn] at hmul
  have hall : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j))) =
      ∑ i : Fin N, ∑ j : Fin N,
        (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ -inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j))
      (Finset.mem_univ i)]
    simp
  have hsplit : (∑ i : Fin N, ∑ j : Fin N,
      (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j))) =
      -(∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i)) -
        (∑ j : Fin N, inner ℝ (conservativeForce P (X t) j) (W t j)) := by
    have h1 : ∀ i j : Fin N,
        -inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j) =
          -inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i) +
            inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t j) := fun i j ↦ by
      rw [inner_sub_right]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hleft : (∑ i : Fin N, ∑ j : Fin N,
        inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i)) =
        ∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [conservativeForce_eq_sum_univ, sum_inner]
    have hright : (∑ i : Fin N, ∑ j : Fin N,
        inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t j)) =
        -(∑ j : Fin N, inner ℝ (conservativeForce P (X t) j) (W t j)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conservativeForce_eq_sum_univ, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pairConservativeForce_skew P (X t j) (X t i), inner_neg_left]
    rw [hleft, hright]
    ring
  have hval : (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (-inner ℝ (pairConservativeForce P (X t i) (X t j)) (W t i - W t j))) =
      -∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i) := by
    rw [hall, hsplit]
    ring
  rwa [hval] at hmul

/-- Derivative of the radial attractive potential `ψ_P'(s) = h(s) s` for continuous `h`. -/
lemma hasDerivAt_singleAttractivePotential (P : FlockingParams)
    (hh_cont : Continuous (hGen P)) (s : ℝ) :
    HasDerivAt (singleAttractivePotential P) (hGen P s * s) s := by
  have hcont : Continuous (fun r ↦ hGen P r * r) := hh_cont.mul continuous_id
  have hint : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, hGen P r * r) (hGen P s * s) s :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  have hfn : (fun u ↦ ∫ r in (0 : ℝ)..u, hGen P r * r) = singleAttractivePotential P := by
    ext u
    exact (singleAttractivePotential_def P u).symm
  rwa [hfn] at hint

/-- Chain rule for `τ ↦ ψ_P(‖y(τ)‖)` valid for all trajectories, including `y(t) = 0`. -/
lemma hasDerivAt_singleAttractivePotential_norm {d : ℕ} (P : FlockingParams)
    (hh_cont : Continuous (hGen P))
    {y : ℝ → AgentVec d} {v : AgentVec d} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun τ ↦ singleAttractivePotential P ‖y τ‖)
      (-inner ℝ (posAlignmentForce P (y t)) v) t := by
  have h := hasDerivAt_radial_comp (φ := hGen P)
    (fun s _ ↦ hasDerivAt_singleAttractivePotential P hh_cont s) hy
  have hval : hGen P ‖y t‖ * inner ℝ (y t) v = -inner ℝ (posAlignmentForce P (y t)) v := by
    rw [posAlignmentForce_def, neg_smul, inner_neg_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rwa [hval] at h

/-- Time derivative of the collective attractive potential `Φ(X(t), 0)` in moving-frame
coordinates. -/
lemma hasDerivAt_attractivePotential {N d : ℕ} (P : FlockingParams)
    (hh_cont : Continuous (hGen P)) {X W : ℝ → AgentConfig N d} {t : ℝ}
    (hX : ∀ i : Fin N, HasDerivAt (fun τ ↦ X τ i) (W t i) t) :
    HasDerivAt (fun τ ↦ attractivePotential P (X τ) 0)
      (-∑ i : Fin N, inner ℝ (posAlignmentForce P (X t i)) (W t i)) t := by
  have hsum : HasDerivAt
      (fun τ ↦ ∑ i : Fin N, singleAttractivePotential P ‖X τ i - (0 : AgentVec d)‖)
      (∑ i : Fin N, (-inner ℝ (posAlignmentForce P (X t i)) (W t i))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    simpa [sub_zero] using hasDerivAt_singleAttractivePotential_norm P hh_cont (hX i)
  have hfn : (fun τ ↦ ∑ i : Fin N, singleAttractivePotential P ‖X τ i - (0 : AgentVec d)‖) =
      fun τ ↦ attractivePotential P (X τ) 0 := by
    ext τ
    exact (attractivePotential_def P (X τ) 0).symm
  rw [hfn, Finset.sum_neg_distrib] at hsum
  exact hsum

private lemma continuous_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-- Continuity of the total mechanical energy `E(X, W)` on the joint configuration-velocity phase
space. -/
lemma continuous_totalEnergy {N d : ℕ} (P : FlockingParams) (hh_cont : Continuous (hGen P)) :
    Continuous (fun XW : AgentConfig N d × AgentConfig N d ↦ totalEnergy P XW.1 XW.2) := by
  have hφC : Continuous (pairRepulsivePotential P) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_pairRepulsivePotential P s).continuousAt
  have hψP : Continuous (singleAttractivePotential P) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_singleAttractivePotential P hh_cont s).continuousAt
  have hkin : Continuous (fun XW : AgentConfig N d × AgentConfig N d ↦
      (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖XW.2 i‖ ^ 2) :=
    continuous_const.mul (continuous_sum_real Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).norm.pow 2)
  have hrep : Continuous (fun XW : AgentConfig N d × AgentConfig N d ↦
      repulsivePotential P XW.1) := by
    have hrep_eq : (fun XW : AgentConfig N d × AgentConfig N d ↦ repulsivePotential P XW.1) =
        fun XW ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          pairRepulsivePotential P ‖XW.1 i - XW.1 j‖ := by
      ext XW
      exact repulsivePotential_def P XW.1
    rw [hrep_eq]
    exact continuous_const.mul (continuous_sum_real Finset.univ fun i _ ↦
      continuous_sum_real (Finset.univ.erase i) fun j _ ↦
        hφC.comp (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply j).comp continuous_fst)).norm)
  have hattr : Continuous (fun XW : AgentConfig N d × AgentConfig N d ↦
      attractivePotential P XW.1 0) := by
    have hattr_eq : (fun XW : AgentConfig N d × AgentConfig N d ↦ attractivePotential P XW.1 0) =
        fun XW ↦ ∑ i : Fin N, singleAttractivePotential P ‖XW.1 i - 0‖ := by
      ext XW
      exact attractivePotential_def P XW.1 0
    rw [hattr_eq]
    exact continuous_sum_real Finset.univ fun i _ ↦
      hψP.comp (((continuous_apply i).comp continuous_fst).sub continuous_const).norm
  exact (hkin.add hrep).add hattr

/-! ### 3. Dissipation rate and energy evolution -/

/-- Total quadratic energy dissipation rate `W^T [L(X) + G(W)] W`. -/
noncomputable def dissipationRate {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 +
    ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2

/-- Explicit formula for `dissipationRate`. -/
lemma dissipationRate_def {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    dissipationRate P X W =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 +
        ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 := by
  rfl

private lemma proximityWeight_nonneg {N d : ℕ} (P : FlockingParams) (X : AgentConfig N d)
    (i j : Fin N) : 0 ≤ proximityWeight P X i j := by
  rw [proximityWeight_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _))

/-- Expansion of `dissipationRate` over the proximity graph edges. Each unordered edge `{i, j}`
in `𝒢(X)` appears twice in the
ordered pair sum, compensated by `1/2`. -/
lemma dissipationRate_eq_sum_edges {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d)
    [DecidableRel (proximityGraph P X).Adj] :
    dissipationRate P X W =
      (1 / 2 : ℝ) * P.B * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter ((proximityGraph P X).Adj i),
        P.wD ‖X i - X j‖ * ‖W i - W j‖ ^ 2) +
      ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 := by
  rw [dissipationRate, mul_assoc]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [proximityWeight_def]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hle : ‖X i - X j‖ ≤ P.rD
    · simp [hij, hle, mul_assoc]
    · push Not at hle
      simp [hij, not_le.mpr hle, P.hwD_supp _ hle.le]

/-- Non-negativity of the quadratic dissipation rate. -/
lemma dissipationRate_nonneg {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    0 ≤ dissipationRate P X W := by
  rw [dissipationRate]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (gGen_nonneg P _) (sq_nonneg _))
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (proximityWeight_nonneg P X i j) (sq_nonneg _)

/-- For `β > 0`, the single-agent velocity damping term `g(‖w‖) ‖w‖^2` vanishes if and only if
`‖w‖ ≤ v_0`. -/
lemma gGen_mul_sq_eq_zero_iff {d : ℕ} (P : FlockingParams) (hβ : 0 < P.β) (w : AgentVec d) :
    gGen P ‖w‖ * ‖w‖ ^ 2 = 0 ↔ ‖w‖ ≤ P.v0 := by
  constructor
  · intro h0
    by_contra hgt
    push Not at hgt
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt P.hv0 hgt
    have hg_pos : 0 < gGen P ‖w‖ := gGen_pos P hβ hgt
    have hmul_pos : 0 < gGen P ‖w‖ * ‖w‖ ^ 2 := mul_pos hg_pos (pow_pos hw_pos 2)
    linarith
  · intro hle
    rw [gGen_of_le P hle, zero_mul]

/-- Characterization of zero dissipation rate: every pair of
distinct agents with positive ambient damping weight has equal velocity, and every individual
velocity damping term vanishes. -/
lemma dissipationRate_eq_zero_iff {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d) :
    dissipationRate P X W = 0 ↔
      (∀ i j : Fin N, i ≠ j → 0 < P.wD ‖X i - X j‖ → W i = W j) ∧
      ∀ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 = 0 := by
  have hL_term : ∀ i j : Fin N, 0 ≤ proximityWeight P X i j * ‖W i - W j‖ ^ 2 :=
    fun i j ↦ mul_nonneg (proximityWeight_nonneg P X i j) (sq_nonneg _)
  have hG_term : ∀ i : Fin N, 0 ≤ gGen P ‖W i‖ * ‖W i‖ ^ 2 :=
    fun i ↦ mul_nonneg (gGen_nonneg P _) (sq_nonneg _)
  have hL_nonneg : 0 ≤ (1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hL_term i j)
  have hG_nonneg : 0 ≤ ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hG_term i
  rw [dissipationRate]
  constructor
  · intro h0
    have hL0 : ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 = 0 := by
      linarith
    have hG0 : ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 = 0 := by linarith
    have hL_all := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hL_term i j).mp hL0
    have hG_all := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hG_term i).mp hG0
    refine ⟨fun i j hij hwD ↦ ?_, fun i ↦ hG_all i (Finset.mem_univ i)⟩
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hL_term i k).mp
      (hL_all i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hp_pos : 0 < proximityWeight P X i j := by
      rw [proximityWeight_def]
      simp [hij, mul_pos P.hB hwD]
    have hsq0 : ‖W i - W j‖ ^ 2 = 0 := (mul_eq_zero.mp hij0).resolve_left hp_pos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro ⟨hpair, hG0⟩
    have hL_sum : ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [proximityWeight_def]
      by_cases hij : i = j
      · simp [hij]
      · by_cases hwD : 0 < P.wD ‖X i - X j‖
        · simp [hij, hpair i j hij hwD]
        · have hwD0 : P.wD ‖X i - X j‖ = 0 :=
            le_antisymm (not_lt.mp hwD) (P.hwD_nonneg _ (norm_nonneg _))
          simp [hij, hwD0]
    have hG_sum : ∑ i : Fin N, gGen P ‖W i‖ * ‖W i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hG0 i
    rw [hL_sum, hG_sum]
    ring

/-- Energy evolution identity `(d/dt) E(X(t), W(t)) = -W^T [L(X) + G(W)] W - M f^L · ∑_i w_i`
along solutions of the moving-frame dynamics. -/
theorem hasDerivAt_totalEnergy {N d : ℕ} (P : FlockingParams)
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hh_cont : Continuous (hGen P))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ totalEnergy P (X τ) (W τ))
      (-dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i)) t := by
  have hsol' := (isMovingFrameSolution_iff P fL X W).mp hsol
  have hX : ∀ i : Fin N, HasDerivAt (fun τ ↦ X τ i) (W t i) t := fun i ↦ (hsol' t ht i).1
  have hW : ∀ i : Fin N, HasDerivAt (fun τ ↦ W τ i)
      (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t) t :=
    fun i ↦ (hsol' t ht i).2
  have hkin_sum : HasDerivAt (fun τ ↦ ∑ i : Fin N, ‖W τ i‖ ^ 2)
      (∑ i : Fin N, 2 * inner ℝ (W t i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
          posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hW i).norm_sq
  have hkin := hkin_sum.const_mul ((1 / 2 : ℝ) * P.M)
  have hU := hasDerivAt_repulsivePotential P hX
  have hΦ := hasDerivAt_attractivePotential P hh_cont hX
  have htot : HasDerivAt (fun τ ↦ totalEnergy P (X τ) (W τ))
      ((1 / 2 : ℝ) * P.M * (∑ i : Fin N, 2 * inner ℝ (W t i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
          posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t)) +
        (-∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i)) +
        (-∑ i : Fin N, inner ℝ (posAlignmentForce P (X t i)) (W t i))) t :=
    (hkin.fun_add hU).fun_add hΦ
  have hM_ne : P.M ≠ 0 := P.hM.ne'
  have hkin_val : (1 / 2 : ℝ) * P.M * (∑ i : Fin N, 2 * inner ℝ (W t i)
      (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t)) =
      (∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i)) +
      (∑ i : Fin N, inner ℝ (W t i) (dissipativeForce P (X t) (W t) i)) +
      (∑ i : Fin N, inner ℝ (posAlignmentForce P (X t i)) (W t i)) +
      (∑ i : Fin N, inner ℝ (W t i) (velAlignmentForce P (W t i))) -
      P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin N,
        (1 / 2 : ℝ) * P.M * (2 * inner ℝ (W t i)
          (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t)) =
        inner ℝ (conservativeForce P (X t) i) (W t i) +
          inner ℝ (W t i) (dissipativeForce P (X t) (W t) i) +
          inner ℝ (posAlignmentForce P (X t i)) (W t i) +
          inner ℝ (W t i) (velAlignmentForce P (W t i)) -
          P.M * inner ℝ (fL t) (W t i) := fun i ↦ by
      rw [inner_sub_right, inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
        real_inner_comm (W t i) (conservativeForce P (X t) i),
        real_inner_comm (W t i) (posAlignmentForce P (X t i)),
        real_inner_comm (W t i) (fL t)]
      field_simp [hM_ne]
    simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  have hdiss := inner_dissipativeForce_eq_quadForm P (X t) (W t)
  have hvel : ∑ i : Fin N, inner ℝ (W t i) (velAlignmentForce P (W t i)) =
      -∑ i : Fin N, gGen P ‖W t i‖ * ‖W t i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_velAlignmentForce_eq]
    ring
  have hfinal : (1 / 2 : ℝ) * P.M * (∑ i : Fin N, 2 * inner ℝ (W t i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
          posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t)) +
      (-∑ i : Fin N, inner ℝ (conservativeForce P (X t) i) (W t i)) +
      (-∑ i : Fin N, inner ℝ (posAlignmentForce P (X t i)) (W t i)) =
      -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) := by
    rw [hkin_val, dissipationRate, hvel]
    linarith
  rwa [hfinal] at htot

/-! ### 4. Dissipativity criteria and braking-leader energy growth -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (hnonpos : ∀ t ≥ a, f' t ≤ 0) :
    AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnonpos t (interior_subset ht))

/-- Average velocity deviation `w̄ = (1 / N) ∑_i w_i` from the virtual leader. -/
noncomputable def avgVelDev {N d : ℕ} (W : AgentConfig N d) : AgentVec d :=
  (1 / (N : ℝ)) • ∑ i : Fin N, W i

/-- Explicit formula for `avgVelDev`. -/
lemma avgVelDev_def {N d : ℕ} (W : AgentConfig N d) :
    avgVelDev W = (1 / (N : ℝ)) • ∑ i : Fin N, W i := by
  rfl

/-- Identity `(f^L ⊗ 1_N) · W = N (f^L · w̄)`. -/
lemma sum_inner_leader_eq_avgVelDev {N d : ℕ} (f : AgentVec d) (W : AgentConfig N d) :
    ∑ i : Fin N, inner ℝ f (W i) = (N : ℝ) * inner ℝ f (avgVelDev W) := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [avgVelDev, inner_smul_right, ← inner_sum]
    field_simp [hN_ne]

/-- Sufficient condition for dissipativity when `(f^L ⊗ 1_N) · W ≥ 0`. -/
theorem dissipative_of_leader_inner_nonneg {N d : ℕ} (P : FlockingParams)
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hh_cont : Continuous (hGen P))
    (hinner : ∀ t ≥ 0, 0 ≤ ∑ i : Fin N, inner ℝ (fL t) (W t i)) :
    (∀ t ≥ 0, -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) ≤ 0) ∧
      AntitoneOn (fun t ↦ totalEnergy P (X t) (W t)) (Set.Ici 0) := by
  have hnonpos : ∀ t ≥ 0,
      -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) ≤ 0 := by
    intro t ht
    have hd := dissipationRate_nonneg P (X t) (W t)
    have hm := mul_nonneg P.hM.le (hinner t ht)
    linarith
  exact ⟨hnonpos, antitoneOn_Ici_of_hasDerivAt_nonpos
    (fun t ht ↦ hasDerivAt_totalEnergy P hsol hh_cont ht) hnonpos⟩

/-- Sufficient condition for dissipativity when ambient and velocity-alignment damping dominate
the virtual-leader energy input. -/
theorem dissipative_of_dissipation_dominates {N d : ℕ} (P : FlockingParams)
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hh_cont : Continuous (hGen P))
    (hdom : ∀ t ≥ 0, P.M * |∑ i : Fin N, inner ℝ (fL t) (W t i)| ≤
      dissipationRate P (X t) (W t)) :
    (∀ t ≥ 0, -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) ≤ 0) ∧
      AntitoneOn (fun t ↦ totalEnergy P (X t) (W t)) (Set.Ici 0) := by
  have hnonpos : ∀ t ≥ 0,
      -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) ≤ 0 := by
    intro t ht
    have hneg_le : -(∑ i : Fin N, inner ℝ (fL t) (W t i)) ≤
        |∑ i : Fin N, inner ℝ (fL t) (W t i)| := neg_le_abs _
    have hmul := mul_le_mul_of_nonneg_left hneg_le P.hM.le
    linarith [hdom t ht]
  exact ⟨hnonpos, antitoneOn_Ici_of_hasDerivAt_nonpos
    (fun t ht ↦ hasDerivAt_totalEnergy P hsol hh_cont ht) hnonpos⟩

/-- Braking-leader energy growth: when all `N ≥ 1` agents share common
nonzero relative velocity `w_i(t) = w ≠ 0` and `f^L(t) = -λ w` with `g(‖w‖) < M λ`, the energy
derivative equals `(-g(‖w‖) + M λ) N ‖w‖^2 > 0`. -/
theorem energy_deriv_pos_of_braking_leader {N d : ℕ} (P : FlockingParams)
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hh_cont : Continuous (hGen P))
    {t : ℝ} (ht : 0 ≤ t) (hN : 0 < N) {w : AgentVec d} (hw : w ≠ 0)
    (hW : ∀ i : Fin N, W t i = w) {lam : ℝ} (hfL : fL t = -lam • w)
    (hlam : gGen P ‖w‖ < P.M * lam) :
    HasDerivAt (fun τ ↦ totalEnergy P (X τ) (W τ))
        ((-gGen P ‖w‖ + P.M * lam) * (N : ℝ) * ‖w‖ ^ 2) t ∧
      0 < (-gGen P ‖w‖ + P.M * lam) * (N : ℝ) * ‖w‖ ^ 2 := by
  have hderiv := hasDerivAt_totalEnergy P hsol hh_cont ht
  have hdiss : dissipationRate P (X t) (W t) = (N : ℝ) * (gGen P ‖w‖ * ‖w‖ ^ 2) := by
    rw [dissipationRate]
    have hpair : ∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P (X t) i j * ‖W t i - W t j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hW i, hW j, sub_self, norm_zero, sq, zero_mul, mul_zero]
    have hself : ∑ i : Fin N, gGen P ‖W t i‖ * ‖W t i‖ ^ 2 =
        (N : ℝ) * (gGen P ‖w‖ * ‖w‖ ^ 2) := by
      simp_rw [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hpair, hself]
    ring
  have hleader : ∑ i : Fin N, inner ℝ (fL t) (W t i) = -((N : ℝ) * (lam * ‖w‖ ^ 2)) := by
    simp_rw [hfL, hW, neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hval : -dissipationRate P (X t) (W t) - P.M * ∑ i : Fin N, inner ℝ (fL t) (W t i) =
      (-gGen P ‖w‖ + P.M * lam) * (N : ℝ) * ‖w‖ ^ 2 := by
    rw [hdiss, hleader]
    ring
  rw [hval] at hderiv
  refine ⟨hderiv, ?_⟩
  have h1 : 0 < -gGen P ‖w‖ + P.M * lam := by linarith
  have h2 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h3 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  exact mul_pos (mul_pos h1 h2) h3

/-! ### 5. Autonomous dissipative flow, sublevel compactness, attractor velocities, and proper
exact flocking -/

/-- Monotonicity of `totalEnergy` along autonomous moving-frame trajectories (`f^L ≡ 0`). -/
theorem totalEnergy_antitoneOn {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W) (hh_cont : Continuous (hGen P)) :
    AntitoneOn (fun t ↦ totalEnergy P (X t) (W t)) (Set.Ici 0) :=
  (dissipative_of_leader_inner_nonneg P hsol hh_cont fun _ _ ↦ by simp).2

/-- Energy sublevel set `𝒰(E₀) = {(X, W) | E(X, W) ≤ E₀}`. -/
def energySublevel {N d : ℕ} (P : FlockingParams) (E₀ : ℝ) :
    Set (AgentConfig N d × AgentConfig N d) :=
  {XW | totalEnergy P XW.1 XW.2 ≤ E₀}

/-- Membership characterization for `energySublevel`. -/
@[simp]
lemma mem_energySublevel_iff {N d : ℕ} (P : FlockingParams) (E₀ : ℝ)
    (XW : AgentConfig N d × AgentConfig N d) :
    XW ∈ energySublevel P E₀ ↔ totalEnergy P XW.1 XW.2 ≤ E₀ := by
  rfl

/-- Compactness of energy sublevel sets `𝒰(E₀)` when `h` is continuous and `α > 0`. -/
theorem isCompact_energySublevel {N d : ℕ} (P : FlockingParams)
    (hh_cont : Continuous (hGen P)) (hα : 0 < P.α) (E₀ : ℝ) :
    IsCompact (energySublevel (N := N) (d := d) P E₀) := by
  have hclosed : IsClosed (energySublevel (N := N) (d := d) P E₀) :=
    isClosed_Iic.preimage (continuous_totalEnergy P hh_cont)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  rcases lt_or_ge E₀ 0 with hneg | hE₀
  · refine ⟨0, fun XW hmem ↦ ?_⟩
    exfalso
    linarith [totalEnergy_nonneg P XW.1 XW.2, (mem_energySublevel_iff P E₀ XW).mp hmem]
  · obtain ⟨R, hR_pos, hR⟩ := exists_norm_bound_of_attractivePotential_le
      (N := N) (d := d) P hh_cont hα E₀
    have hV_nonneg : 0 ≤ Real.sqrt ((2 / P.M) * E₀) := Real.sqrt_nonneg _
    refine ⟨max R (Real.sqrt ((2 / P.M) * E₀)), fun XW hmem ↦ ?_⟩
    rw [mem_energySublevel_iff] at hmem
    have hX_norm : ‖XW.1‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun i ↦ ?_
      simpa using hR XW.1 0 (le_trans (attractivePotential_le_totalEnergy P XW.1 XW.2) hmem) i
    have hW_norm : ‖XW.2‖ ≤ Real.sqrt ((2 / P.M) * E₀) := by
      refine (pi_norm_le_iff_of_nonneg hV_nonneg).mpr fun i ↦ ?_
      have hsq : ‖XW.2 i‖ ^ 2 ≤ (2 / P.M) * E₀ :=
        le_trans (norm_sq_le_totalEnergy P XW.1 XW.2 i)
          (mul_le_mul_of_nonneg_left hmem (div_pos zero_lt_two P.hM).le)
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    exact max_le_max hX_norm hW_norm

/-- Positive invariance of `energySublevel P E₀` along autonomous moving-frame trajectories. -/
theorem energySublevel_posInvariant {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W) (hh_cont : Continuous (hGen P))
    {E₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hinit : (X t₀, W t₀) ∈ energySublevel P E₀) :
    ∀ t ≥ t₀, (X t, W t) ∈ energySublevel P E₀ := by
  intro t ht
  rw [mem_energySublevel_iff] at hinit ⊢
  exact le_trans (totalEnergy_antitoneOn P hsol hh_cont ht₀ (le_trans ht₀ ht) ht) hinit

/-- Strict proximity graph on `Fin N` with edges `i ≠ j` satisfying `‖Q i - Q j‖ < r_D`,
on which strictly positive ambient damping weight `w_D` enforces velocity consensus. -/
def strictProximityGraph {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ‖Q i - Q j‖ < P.rD
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (norm_sub_rev _ _).trans_lt h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `strictProximityGraph`. -/
@[simp]
lemma strictProximityGraph_adj {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) (i j : Fin N) :
    (strictProximityGraph P Q).Adj i j ↔ i ≠ j ∧ ‖Q i - Q j‖ < P.rD := by
  rfl

/-- Inclusion `strictProximityGraph P Q ≤ proximityGraph P Q`. -/
lemma strictProximityGraph_le_proximityGraph {N d : ℕ} (P : FlockingParams) (Q : AgentConfig N d) :
    strictProximityGraph P Q ≤ proximityGraph P Q :=
  fun i j h ↦ (proximityGraph_adj P Q i j).mpr ⟨h.1, h.2.le⟩

private lemma eq_of_hasDerivAt_zero_on_convex {d : ℕ} {f : ℝ → AgentVec d} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    f t₂ = f t₁ := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f' := fun _ : ℝ ↦ (0 : AgentVec d)) (C := (0 : ℝ))
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp) hs ht₁ ht₂
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Attractor velocity structure: along any zero-dissipation orbit
for `t ≥ t₀`, every agent speed is bounded by `v_0` and any two agents in the same connected
component of the strict proximity graph at `t₀` share identical velocity (and constant relative
displacement) for all `t ≥ t₀`. -/
theorem attractor_connected_component_velocity {N d : ℕ} (P : FlockingParams)
    (hβ : 0 < P.β) (hwD_pos : ∀ s, 0 ≤ s → s < P.rD → 0 < P.wD s)
    {X W : ℝ → AgentConfig N d} (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hdiss : ∀ t ≥ t₀, dissipationRate P (X t) (W t) = 0) :
    (∀ t ≥ t₀, ∀ i : Fin N, ‖W t i‖ ≤ P.v0) ∧
      ∀ i j : Fin N, (strictProximityGraph P (X t₀)).Reachable i j →
        ∀ t ≥ t₀, W t i = W t j ∧ X t i - X t j = X t₀ i - X t₀ j := by
  have hsol' := (isMovingFrameSolution_iff P (fun _ ↦ 0) X W).mp hsol
  refine ⟨fun t ht i ↦ ?_, ?_⟩
  · have hzero := ((dissipationRate_eq_zero_iff P (X t) (W t)).mp (hdiss t ht)).2 i
    exact (gGen_mul_sq_eq_zero_iff P hβ (W t i)).mp hzero
  · have hedge : ∀ a b : Fin N, (strictProximityGraph P (X t₀)).Adj a b →
        ∀ t ≥ t₀, W t a = W t b ∧ X t a - X t b = X t₀ a - X t₀ b := by
      intro a b hab
      obtain ⟨hne, hlt₀⟩ := hab
      have hdiff_deriv : ∀ τ ≥ t₀,
          HasDerivAt (fun s ↦ X s a - X s b) (W τ a - W τ b) τ := fun τ hτ ↦
        ((hsol' τ (le_trans ht₀ hτ) a).1).fun_sub ((hsol' τ (le_trans ht₀ hτ) b).1)
      have hdiff_cont : ContinuousOn (fun s ↦ X s a - X s b) (Set.Ici t₀) := fun τ hτ ↦
        (hdiff_deriv τ hτ).continuousAt.continuousWithinAt
      have hnorm_lt : ∀ t ≥ t₀, ‖X t a - X t b‖ < P.rD := by
        by_contra hnot
        push Not at hnot
        obtain ⟨t₁, ht₁_ge, ht₁_le⟩ := hnot
        let g : ℝ → ℝ := fun τ ↦ ‖X (max τ t₀) a - X (max τ t₀) b‖
        have hg_cont : Continuous g :=
          (hdiff_cont.comp_continuous (continuous_id.max continuous_const)
            fun τ ↦ le_max_right τ t₀).norm
        let bad : Set ℝ := Set.Icc t₀ t₁ ∩ (g ⁻¹' Set.Ici P.rD)
        have hbad_closed : IsClosed bad :=
          isClosed_Icc.inter (isClosed_Ici.preimage hg_cont)
        have hbad_ne : bad.Nonempty := by
          refine ⟨t₁, ⟨ht₁_ge, le_rfl⟩, ?_⟩
          simpa [g, max_eq_left ht₁_ge] using ht₁_le
        have hbad_bdd : BddBelow bad := ⟨t₀, fun _ hτ ↦ hτ.1.1⟩
        let tStar := sInf bad
        have htStar_mem : tStar ∈ bad := hbad_closed.csInf_mem hbad_ne hbad_bdd
        have htStar_ge : t₀ ≤ tStar := htStar_mem.1.1
        have htStar_le : tStar ≤ t₁ := htStar_mem.1.2
        have htStar_norm : P.rD ≤ ‖X tStar a - X tStar b‖ := by
          have hg_mem : P.rD ≤ g tStar := htStar_mem.2
          simpa [g, max_eq_left htStar_ge] using hg_mem
        have htStar_gt : t₀ < tStar := by
          rcases eq_or_lt_of_le htStar_ge with heq | hgt
          · exfalso; rw [← heq] at htStar_norm; linarith
          · exact hgt
        have hconst_before : ∀ τ ∈ Set.Ico t₀ tStar, X τ a - X τ b = X t₀ a - X t₀ b := by
          intro τ hτ
          refine eq_of_hasDerivAt_zero_on_convex (f := fun s : ℝ ↦ X s a - X s b)
            (convex_Icc t₀ τ) (fun s hs ↦ ?_) ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
          have hs_lt : s < tStar := lt_of_le_of_lt hs.2 hτ.2
          have hs_not_bad : s ∉ bad :=
            fun hmem ↦ not_le_of_gt hs_lt (csInf_le hbad_bdd hmem)
          have hs_lt_rD : ‖X s a - X s b‖ < P.rD := by
            by_contra hge
            push Not at hge
            exact hs_not_bad ⟨⟨hs.1, le_trans hs_lt.le htStar_le⟩,
              by simpa [g, max_eq_left hs.1] using hge⟩
          have hwD : 0 < P.wD ‖X s a - X s b‖ := hwD_pos _ (norm_nonneg _) hs_lt_rD
          have hWeq : W s a = W s b :=
            ((dissipationRate_eq_zero_iff P (X s) (W s)).mp (hdiss s hs.1)).1 a b hne hwD
          simpa [hWeq] using hdiff_deriv s hs.1
        let seq : ℕ → ℝ := fun n ↦ tStar - (tStar - t₀) / ((n : ℝ) + 2)
        have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ico t₀ tStar := by
          intro n
          have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos_div : 0 < (tStar - t₀) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr htStar_gt) (by linarith)
          have hlt_div : (tStar - t₀) / ((n : ℝ) + 2) < tStar - t₀ :=
            div_lt_self (sub_pos.mpr htStar_gt) hden
          exact ⟨by linarith, by linarith⟩
        have hseq_tend : Tendsto seq atTop (𝓝 tStar) := by
          have hzero : Tendsto (fun n : ℕ ↦ (tStar - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hzero
        have hseq_nhdsWithin : Tendsto seq atTop (𝓝[Set.Ici t₀] tStar) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
            (Filter.Eventually.of_forall fun n ↦ (hseq_mem n).1)
        have hlim1 : Tendsto (fun n ↦ X (seq n) a - X (seq n) b) atTop
            (𝓝 (X tStar a - X tStar b)) :=
          (hdiff_cont tStar htStar_ge).tendsto.comp hseq_nhdsWithin
        have hlim2 : Tendsto (fun n ↦ X (seq n) a - X (seq n) b) atTop
            (𝓝 (X t₀ a - X t₀ b)) := by
          have heq_fn : (fun n ↦ X (seq n) a - X (seq n) b) = fun _ ↦ X t₀ a - X t₀ b :=
            funext fun n ↦ hconst_before (seq n) (hseq_mem n)
          rw [heq_fn]
          exact tendsto_const_nhds
        have heq_star : X tStar a - X tStar b = X t₀ a - X t₀ b :=
          tendsto_nhds_unique hlim1 hlim2
        rw [heq_star] at htStar_norm
        linarith
      have hW_all : ∀ τ ≥ t₀, W τ a = W τ b := by
        intro τ hτ
        have hwD : 0 < P.wD ‖X τ a - X τ b‖ := hwD_pos _ (norm_nonneg _) (hnorm_lt τ hτ)
        exact ((dissipationRate_eq_zero_iff P (X τ) (W τ)).mp (hdiss τ hτ)).1 a b hne hwD
      intro t ht
      refine ⟨hW_all t ht, ?_⟩
      refine eq_of_hasDerivAt_zero_on_convex (f := fun τ : ℝ ↦ X τ a - X τ b)
        (convex_Ici t₀) (fun τ hτ ↦ ?_) le_rfl ht
      simpa [hW_all τ hτ] using hdiff_deriv τ hτ
    intro i j hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil =>
      intro t _
      exact ⟨rfl, by simp⟩
    | @cons a b c hab p ih =>
      intro t ht
      obtain ⟨hW1, hX1⟩ := hedge a b hab t ht
      obtain ⟨hW2, hX2⟩ := ih t ht
      refine ⟨hW1.trans hW2, ?_⟩
      calc X t a - X t c = (X t a - X t b) + (X t b - X t c) := by abel
        _ = (X t₀ a - X t₀ b) + (X t₀ b - X t₀ c) := by rw [hX1, hX2]
        _ = X t₀ a - X t₀ c := by abel

private lemma uniformContinuousOn_const_real (c : ℝ) (s : Set ℝ) :
    UniformContinuousOn (fun _ : ℝ ↦ c) s := by
  rw [Metric.uniformContinuousOn_iff]
  exact fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simpa using hε⟩

private lemma uniformContinuousOn_neg_real {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) :
    UniformContinuousOn (fun t ↦ -f t) s := by
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hf ε hε
  refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hd ↦ ?_⟩
  simpa [Real.dist_eq, abs_sub_comm] using hδ t₂ ht₂ t₁ ht₁ (by rwa [dist_comm])

private lemma uniformContinuousOn_const_mul_real (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) :
    UniformContinuousOn (fun t ↦ c * f t) s := by
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hd ↦ ?_⟩
  have hdf : |f t₁ - f t₂| < ε / (|c| + 1) := by
    simpa [Real.dist_eq] using hδ t₁ ht₁ t₂ ht₂ hd
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  calc |c| * |f t₁ - f t₂|
      ≤ (|c| + 1) * |f t₁ - f t₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hdf hc
    _ = ε := mul_div_cancel₀ ε hc.ne'

private lemma uniformContinuousOn_add_real {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (hg : UniformContinuousOn g s) :
    UniformContinuousOn (fun t ↦ f t + g t) s := by
  rw [Metric.uniformContinuousOn_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t₁ ht₁ t₂ ht₂ hd ↦ ?_⟩
  have hdf : |f t₁ - f t₂| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ t₁ ht₁ t₂ ht₂ (lt_of_lt_of_le hd (min_le_left _ _))
  have hdg : |g t₁ - g t₂| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂ t₁ ht₁ t₂ ht₂ (lt_of_lt_of_le hd (min_le_right _ _))
  rw [Real.dist_eq]
  have hsplit : (f t₁ + g t₁) - (f t₂ + g t₂) = (f t₁ - f t₂) + (g t₁ - g t₂) := by ring
  rw [hsplit]
  linarith [abs_add_le (f t₁ - f t₂) (g t₁ - g t₂)]

private lemma uniformContinuousOn_of_lipschitz_real {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ t₁ ∈ s, ∀ t₂ ∈ s, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hpos : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hpos, fun t₁ ht₁ t₂ ht₂ hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  calc |f t₁ - f t₂|
      ≤ L * |t₁ - t₂| := hlip t₁ ht₁ t₂ ht₂
    _ ≤ (L + 1) * |t₁ - t₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hd hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private lemma uniformContinuousOn_sum_real {ι : Type*} (I : Finset ι) {s : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, UniformContinuousOn (f i) s) :
    UniformContinuousOn (fun t ↦ ∑ i ∈ I, f i t) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using uniformContinuousOn_const_real 0 s
  | @insert a I ha ih =>
    have h1 := hf a (Finset.mem_insert_self a I)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := uniformContinuousOn_add_real h1 h2
    simpa [Finset.sum_insert ha] using hadd

private lemma uniformContinuousOn_mul_bdd_real {f g : ℝ → ℝ} {s : Set ℝ} {Cf Cg : ℝ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf_uc : UniformContinuousOn f s) (hg_uc : UniformContinuousOn g s)
    (hf_bdd : ∀ t ∈ s, |f t| ≤ Cf) (hg_bdd : ∀ t ∈ s, |g t| ≤ Cg) :
    UniformContinuousOn (fun t ↦ f t * g t) s := by
  rw [Metric.uniformContinuousOn_iff] at hf_uc hg_uc ⊢
  intro ε hε
  have h1_pos : 0 < Cg + 1 := by linarith
  have h2_pos : 0 < Cf + 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf_uc (ε / (2 * (Cg + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg_uc (ε / (2 * (Cf + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t₁ ht₁ t₂ ht₂ hd ↦ ?_⟩
  have hdf : |f t₁ - f t₂| < ε / (2 * (Cg + 1)) := by
    simpa [Real.dist_eq] using hδ₁ t₁ ht₁ t₂ ht₂ (lt_of_lt_of_le hd (min_le_left _ _))
  have hdg : |g t₁ - g t₂| < ε / (2 * (Cf + 1)) := by
    simpa [Real.dist_eq] using hδ₂ t₁ ht₁ t₂ ht₂ (lt_of_lt_of_le hd (min_le_right _ _))
  rw [Real.dist_eq]
  have hsplit : f t₁ * g t₁ - f t₂ * g t₂ =
      (f t₁ - f t₂) * g t₁ + f t₂ * (g t₁ - g t₂) := by ring
  rw [hsplit]
  have htri := abs_add_le ((f t₁ - f t₂) * g t₁) (f t₂ * (g t₁ - g t₂))
  rw [abs_mul, abs_mul] at htri
  have hterm1 : |f t₁ - f t₂| * |g t₁| < ε / 2 := by
    calc |f t₁ - f t₂| * |g t₁|
        ≤ |f t₁ - f t₂| * (Cg + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hg_bdd t₁ ht₁]) (abs_nonneg _)
      _ < (ε / (2 * (Cg + 1))) * (Cg + 1) := mul_lt_mul_of_pos_right hdf h1_pos
      _ = ε / 2 := by field_simp [h1_pos.ne']
  have hterm2 : |f t₂| * |g t₁ - g t₂| < ε / 2 := by
    calc |f t₂| * |g t₁ - g t₂|
        ≤ (Cf + 1) * |g t₁ - g t₂| :=
          mul_le_mul_of_nonneg_right (by linarith [hf_bdd t₂ ht₂]) (abs_nonneg _)
      _ < (Cf + 1) * (ε / (2 * (Cf + 1))) := mul_lt_mul_of_pos_left hdg h2_pos
      _ = ε / 2 := by field_simp [h2_pos.ne']
  linarith

/-- Asymptotic vanishing of the total dissipation rate `W(t)^T [L(X(t)) + G(W(t))] W(t) → 0`
along any autonomous moving-frame solution when `h` and `g` are continuous and `α > 0`. -/
theorem tendsto_dissipationRate_zero {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W)
    (hh_cont : Continuous (hGen P)) (hg_cont : Continuous (gGen P)) (hα : 0 < P.α) :
    Tendsto (fun t ↦ dissipationRate P (X t) (W t)) atTop (𝓝 0) := by
  have hsol' := (isMovingFrameSolution_iff P (fun _ ↦ 0) X W).mp hsol
  have hanti : AntitoneOn (fun t ↦ totalEnergy P (X t) (W t)) (Set.Ici 0) :=
    totalEnergy_antitoneOn P hsol hh_cont
  have hE₀_nonneg : 0 ≤ totalEnergy P (X 0) (W 0) := totalEnergy_nonneg P (X 0) (W 0)
  have hE_le : ∀ t ≥ 0, totalEnergy P (X t) (W t) ≤ totalEnergy P (X 0) (W 0) :=
    fun t ht ↦ hanti le_rfl ht ht
  obtain ⟨R, hR_pos, hR_raw⟩ := exists_norm_bound_of_attractivePotential_le
    (N := N) (d := d) P hh_cont hα (totalEnergy P (X 0) (W 0))
  have hX_le : ∀ t ≥ 0, ∀ i : Fin N, ‖X t i‖ ≤ R := fun t ht i ↦ by
    simpa using hR_raw (X t) 0 (le_trans (attractivePotential_le_totalEnergy P (X t) (W t))
      (hE_le t ht)) i
  obtain ⟨Vmax, hV_pos, hW_le⟩ : ∃ Vmax > 0, ∀ t ≥ 0, ∀ i : Fin N, ‖W t i‖ ≤ Vmax := by
    refine ⟨Real.sqrt ((2 / P.M) * totalEnergy P (X 0) (W 0)) + 1, ?_, fun t ht i ↦ ?_⟩
    · linarith [Real.sqrt_nonneg ((2 / P.M) * totalEnergy P (X 0) (W 0))]
    · have hsq : ‖W t i‖ ^ 2 ≤ (2 / P.M) * totalEnergy P (X 0) (W 0) :=
        le_trans (norm_sq_le_totalEnergy P (X t) (W t) i)
          (mul_le_mul_of_nonneg_left (hE_le t ht) (div_pos zero_lt_two P.hM).le)
      have hle_sqrt : ‖W t i‖ ≤ Real.sqrt ((2 / P.M) * totalEnergy P (X 0) (W 0)) := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      linarith
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 R) hh_cont.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Vmax) hg_cont.continuousOn
  have hCh_nonneg : 0 ≤ Ch := le_trans (norm_nonneg _) (hCh 0 ⟨le_rfl, hR_pos.le⟩)
  have hCg_nonneg : 0 ≤ Cg := le_trans (norm_nonneg _) (hCg 0 ⟨le_rfl, hV_pos.le⟩)
  obtain ⟨Lvel, hLvel_nonneg, hW_lip⟩ : ∃ Lvel ≥ 0, ∀ i : Fin N,
      ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ), ‖W t₂ i - W t₁ i‖ ≤ Lvel * ‖t₂ - t₁‖ := by
    let Cforce := ((N - 1 : ℕ) : ℝ) * P.A * P.rC +
      (N : ℝ) * (2 * P.B * Vmax) + Ch * R + Cg * Vmax
    have hCforce_nonneg : 0 ≤ Cforce :=
      add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.hA.le) P.hrC.le)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg zero_le_two P.hB.le) hV_pos.le)))
        (mul_nonneg hCh_nonneg hR_pos.le)) (mul_nonneg hCg_nonneg hV_pos.le)
    refine ⟨P.M⁻¹ * Cforce, mul_nonneg (inv_nonneg.mpr P.hM.le) hCforce_nonneg, ?_⟩
    intro i t₁ ht₁ t₂ ht₂
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) (f := fun τ : ℝ ↦ W τ i)
      (fun t ht ↦ ((hsol' t ht i).2).hasDerivWithinAt) (fun t ht ↦ ?_) (convex_Ici 0) ht₁ ht₂
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hM.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr P.hM.le)
    have hC_bound := norm_conservativeForce_le P (X t) i
    have hD_bound : ‖dissipativeForce P (X t) (W t) i‖ ≤ (N : ℝ) * (2 * P.B * Vmax) := by
      rw [dissipativeForce_eq_sum_univ]
      calc ‖∑ j : Fin N, pairDissipativeForce P (X t i) (X t j) (W t i) (W t j)‖
          ≤ ∑ j : Fin N, ‖pairDissipativeForce P (X t i) (X t j) (W t i) (W t j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, (2 * P.B * Vmax) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [pairDissipativeForce_def, neg_smul, norm_neg, norm_smul,
              Real.norm_of_nonneg (mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _)))]
            have hw1 : P.B * P.wD ‖X t i - X t j‖ ≤ P.B * 1 :=
              mul_le_mul_of_nonneg_left (P.hwD_le_one _ (norm_nonneg _)) P.hB.le
            have hw2 : ‖W t i - W t j‖ ≤ 2 * Vmax := by
              linarith [norm_sub_le (W t i) (W t j), hW_le t ht i, hW_le t ht j]
            calc P.B * P.wD ‖X t i - X t j‖ * ‖W t i - W t j‖
                ≤ (P.B * 1) * (2 * Vmax) :=
                  mul_le_mul hw1 hw2 (norm_nonneg _) (mul_nonneg P.hB.le zero_le_one)
              _ = 2 * P.B * Vmax := by ring
        _ = (N : ℝ) * (2 * P.B * Vmax) := by simp [nsmul_eq_mul]
    have hP_bound : ‖posAlignmentForce P (X t i)‖ ≤ Ch * R := by
      rw [posAlignmentForce_def, neg_smul, norm_neg, norm_smul]
      exact mul_le_mul (hCh ‖X t i‖ ⟨norm_nonneg _, hX_le t ht i⟩) (hX_le t ht i)
        (norm_nonneg _) hCh_nonneg
    have hV_bound : ‖velAlignmentForce P (W t i)‖ ≤ Cg * Vmax := by
      rw [velAlignmentForce_def, neg_smul, norm_neg, norm_smul]
      exact mul_le_mul (hCg ‖W t i‖ ⟨norm_nonneg _, hW_le t ht i⟩) (hW_le t ht i)
        (norm_nonneg _) hCg_nonneg
    calc ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            posAlignmentForce P (X t i) + velAlignmentForce P (W t i)‖
        ≤ ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            posAlignmentForce P (X t i)‖ + ‖velAlignmentForce P (W t i)‖ := norm_add_le _ _
      _ ≤ ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i‖ +
            ‖posAlignmentForce P (X t i)‖ + ‖velAlignmentForce P (W t i)‖ := by
          linarith [norm_add_le (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i)
            (posAlignmentForce P (X t i))]
      _ ≤ ‖conservativeForce P (X t) i‖ + ‖dissipativeForce P (X t) (W t) i‖ +
            ‖posAlignmentForce P (X t i)‖ + ‖velAlignmentForce P (W t i)‖ := by
          linarith [norm_add_le (conservativeForce P (X t) i) (dissipativeForce P (X t) (W t) i)]
      _ ≤ Cforce := by linarith
  have hX_lip : ∀ i : Fin N, ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ),
      ‖X t₂ i - X t₁ i‖ ≤ Vmax * ‖t₂ - t₁‖ := by
    intro i t₁ ht₁ t₂ ht₂
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) (f := fun τ : ℝ ↦ X τ i)
      (fun t ht ↦ ((hsol' t ht i).1).hasDerivWithinAt)
      (fun t ht ↦ hW_le t ht i) (convex_Ici 0) ht₁ ht₂
  have hdiss_uc : UniformContinuousOn (fun t ↦ -dissipationRate P (X t) (W t)) (Set.Ici 0) := by
    refine uniformContinuousOn_neg_real ?_
    have hL_uc : UniformContinuousOn
        (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          proximityWeight P (X t) i j * ‖W t i - W t j‖ ^ 2) (Set.Ici 0) := by
      refine uniformContinuousOn_const_mul_real (1 / 2 : ℝ)
        (uniformContinuousOn_sum_real Finset.univ fun i _ ↦
          uniformContinuousOn_sum_real Finset.univ fun j _ ↦ ?_)
      by_cases hij : i = j
      · subst hij
        have h0 : (fun t ↦ proximityWeight P (X t) i i * ‖W t i - W t i‖ ^ 2) = fun _ ↦ 0 := by
          ext t; simp
        rw [h0]
        exact uniformContinuousOn_const_real 0 (Set.Ici 0)
      · have hfn_eq : (fun t ↦ proximityWeight P (X t) i j * ‖W t i - W t j‖ ^ 2) =
            fun t ↦ (P.B * P.wD ‖X t i - X t j‖) * ‖W t i - W t j‖ ^ 2 := by
          ext t; simp [proximityWeight_def, hij]
        rw [hfn_eq]
        have hx_uc : UniformContinuousOn (fun t ↦ ‖X t i - X t j‖) (Set.Ici 0) := by
          refine uniformContinuousOn_of_lipschitz_real (mul_nonneg zero_le_two hV_pos.le) ?_
          intro t₁ ht₁ t₂ ht₂
          calc |‖X t₁ i - X t₁ j‖ - ‖X t₂ i - X t₂ j‖|
              ≤ ‖(X t₁ i - X t₁ j) - (X t₂ i - X t₂ j)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(X t₁ i - X t₂ i) - (X t₁ j - X t₂ j)‖ := by congr 1; abel
            _ ≤ ‖X t₁ i - X t₂ i‖ + ‖X t₁ j - X t₂ j‖ := norm_sub_le _ _
            _ ≤ Vmax * |t₁ - t₂| + Vmax * |t₁ - t₂| := by
                have h1 := hX_lip i t₂ ht₂ t₁ ht₁
                have h2 := hX_lip j t₂ ht₂ t₁ ht₁
                rw [Real.norm_eq_abs] at h1 h2
                linarith
            _ = (2 * Vmax) * |t₁ - t₂| := by ring
        have hwD_uc : UniformContinuousOn (fun t ↦ P.B * P.wD ‖X t i - X t j‖) (Set.Ici 0) := by
          have hI_uc : UniformContinuousOn (fun s ↦ P.B * P.wD s) (Set.Icc 0 (2 * R)) :=
            isCompact_Icc.uniformContinuousOn_of_continuous
              (continuous_const.mul P.hwD_c1.continuous).continuousOn
          refine hI_uc.comp hx_uc fun t ht ↦ ⟨norm_nonneg _, ?_⟩
          linarith [norm_sub_le (X t i) (X t j), hX_le t ht i, hX_le t ht j]
        have hw_uc : UniformContinuousOn (fun t ↦ ‖W t i - W t j‖) (Set.Ici 0) := by
          refine uniformContinuousOn_of_lipschitz_real (mul_nonneg zero_le_two hLvel_nonneg) ?_
          intro t₁ ht₁ t₂ ht₂
          calc |‖W t₁ i - W t₁ j‖ - ‖W t₂ i - W t₂ j‖|
              ≤ ‖(W t₁ i - W t₁ j) - (W t₂ i - W t₂ j)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(W t₁ i - W t₂ i) - (W t₁ j - W t₂ j)‖ := by congr 1; abel
            _ ≤ ‖W t₁ i - W t₂ i‖ + ‖W t₁ j - W t₂ j‖ := norm_sub_le _ _
            _ ≤ Lvel * |t₁ - t₂| + Lvel * |t₁ - t₂| := by
                have h1 := hW_lip i t₂ ht₂ t₁ ht₁
                have h2 := hW_lip j t₂ ht₂ t₁ ht₁
                rw [Real.norm_eq_abs] at h1 h2
                linarith
            _ = (2 * Lvel) * |t₁ - t₂| := by ring
        have hw2_uc : UniformContinuousOn (fun t ↦ ‖W t i - W t j‖ ^ 2) (Set.Ici 0) := by
          have hsq_uc : UniformContinuousOn (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 (2 * Vmax)) :=
            isCompact_Icc.uniformContinuousOn_of_continuous (continuous_id.pow 2).continuousOn
          refine hsq_uc.comp hw_uc fun t ht ↦ ⟨norm_nonneg _, ?_⟩
          linarith [norm_sub_le (W t i) (W t j), hW_le t ht i, hW_le t ht j]
        refine uniformContinuousOn_mul_bdd_real P.hB.le (sq_nonneg (2 * Vmax))
          hwD_uc hw2_uc (fun t _ ↦ ?_) (fun t ht ↦ ?_)
        · rw [abs_of_nonneg (mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _)))]
          calc P.B * P.wD ‖X t i - X t j‖ ≤ P.B * 1 :=
              mul_le_mul_of_nonneg_left (P.hwD_le_one _ (norm_nonneg _)) P.hB.le
            _ = P.B := mul_one _
        · rw [abs_of_nonneg (sq_nonneg _)]
          have hle2 : ‖W t i - W t j‖ ≤ 2 * Vmax := by
            linarith [norm_sub_le (W t i) (W t j), hW_le t ht i, hW_le t ht j]
          exact pow_le_pow_left₀ (norm_nonneg _) hle2 2
    have hG_uc : UniformContinuousOn
        (fun t ↦ ∑ i : Fin N, gGen P ‖W t i‖ * ‖W t i‖ ^ 2) (Set.Ici 0) := by
      refine uniformContinuousOn_sum_real Finset.univ fun i _ ↦ ?_
      have hpsi_uc : UniformContinuousOn (fun s : ℝ ↦ gGen P s * s ^ 2) (Set.Icc 0 Vmax) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (hg_cont.mul (continuous_id.pow 2)).continuousOn
      have hwi_uc : UniformContinuousOn (fun t ↦ ‖W t i‖) (Set.Ici 0) := by
        refine uniformContinuousOn_of_lipschitz_real hLvel_nonneg ?_
        intro t₁ ht₁ t₂ ht₂
        have h1 := hW_lip i t₂ ht₂ t₁ ht₁
        rw [Real.norm_eq_abs] at h1
        exact le_trans (abs_norm_sub_norm_le _ _) h1
      exact hpsi_uc.comp hwi_uc fun t ht ↦ ⟨norm_nonneg _, hW_le t ht i⟩
    exact uniformContinuousOn_add_real hL_uc hG_uc
  let Eclamp : ℝ → ℝ := fun t ↦ totalEnergy P (X (max t 0)) (W (max t 0))
  have hEclamp_anti : Antitone Eclamp := fun t₁ t₂ h12 ↦
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 h12)
  have hEclamp_bdd : BddBelow (Set.range Eclamp) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact totalEnergy_nonneg P _ _
  have hEclamp_lim : Tendsto Eclamp atTop (𝓝 (⨅ t, Eclamp t)) :=
    tendsto_atTop_ciInf hEclamp_anti hEclamp_bdd
  have hE_lim : Tendsto (fun t ↦ totalEnergy P (X t) (W t)) atTop (𝓝 (⨅ t, Eclamp t)) := by
    refine hEclamp_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Eclamp, max_eq_left ht]
  have hE_deriv : ∀ t ≥ 0, HasDerivAt (fun τ ↦ totalEnergy P (X τ) (W τ))
      (-dissipationRate P (X t) (W t)) t := by
    intro t ht
    simpa using hasDerivAt_totalEnergy P hsol hh_cont ht
  have hneg_zero := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hE_lim hE_deriv hdiss_uc
  simpa using hneg_zero.neg

/-- Proper exact flocking for the strictly dissipative moving-frame system (`f^L ≡ 0`, `v_0 =
0`). -/
theorem properExactFlocking_of_zero_leader_acc {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W)
    (hh_cont : Continuous (hGen P)) (hg_cont : Continuous (gGen P))
    (hα : 0 < P.α) (hβ : 0 < P.β) (hv0 : P.v0 = 0) :
    MovingFrameProperExactFlocking X W := by
  have hanti := totalEnergy_antitoneOn P hsol hh_cont
  obtain ⟨R, hR_pos, hR_raw⟩ := exists_norm_bound_of_attractivePotential_le
    (N := N) (d := d) P hh_cont hα (totalEnergy P (X 0) (W 0))
  have hX_bdd : ∃ R > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin N, ‖X t i‖ ≤ R := by
    refine ⟨R, hR_pos, 0, le_rfl, fun t ht i ↦ ?_⟩
    have hEt : totalEnergy P (X t) (W t) ≤ totalEnergy P (X 0) (W 0) := hanti le_rfl ht ht
    simpa using hR_raw (X t) 0 (le_trans (attractivePotential_le_totalEnergy P (X t) (W t)) hEt) i
  have hdiss_zero := tendsto_dissipationRate_zero P hsol hh_cont hg_cont hα
  refine movingFrameProperExactFlocking_of_tendsto_zero hX_bdd fun i ↦ ?_
  have hterm_zero : Tendsto (fun t ↦ gGen P ‖W t i‖ * ‖W t i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (gGen_nonneg P _) (sq_nonneg _)) (fun t ↦ ?_)
      hdiss_zero
    have hsingle : gGen P ‖W t i‖ * ‖W t i‖ ^ 2 ≤ ∑ j : Fin N, gGen P ‖W t j‖ * ‖W t j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin N ↦ gGen P ‖W t j‖ * ‖W t j‖ ^ 2)
        (fun _ _ ↦ mul_nonneg (gGen_nonneg P _) (sq_nonneg _)) (Finset.mem_univ i)
    have hL_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N,
        proximityWeight P (X t) a b * ‖W t a - W t b‖ ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
      exact mul_nonneg (proximityWeight_nonneg P (X t) a b) (sq_nonneg _)
    rw [dissipationRate]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε'_pos : 0 < ε / 2 := half_pos hε
  have hε'_lt : ε / 2 < ε := half_lt_self hε
  have hε'_gt : P.v0 < ε / 2 := by linarith
  have hδ_pos : 0 < P.β * P.p (ε / 2) * (ε / 2) :=
    mul_pos (mul_pos hβ (P.hp_pos (ε / 2) hε'_gt)) hε'_pos
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hterm_zero) (P.β * P.p (ε / 2) * (ε / 2)) hδ_pos
  refine ⟨T, fun t ht ↦ ?_⟩
  have hlt_δ : gGen P ‖W t i‖ * ‖W t i‖ ^ 2 < P.β * P.p (ε / 2) * (ε / 2) := by
    have hd := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (gGen_nonneg P _) (sq_nonneg _))] at hd
    exact hd
  have hlt_ε' : ‖W t i‖ < ε / 2 := by
    by_contra hge
    push Not at hge
    have hs_gt : P.v0 < ‖W t i‖ := lt_of_lt_of_le hε'_gt hge
    have hs_pos : 0 < ‖W t i‖ := lt_of_lt_of_le hε'_pos hge
    have hval : gGen P ‖W t i‖ * ‖W t i‖ ^ 2 = P.β * P.p ‖W t i‖ * ‖W t i‖ := by
      rw [gGen_of_gt P hs_gt]
      field_simp [hs_pos.ne']
    have hp_le : P.p (ε / 2) ≤ P.p ‖W t i‖ := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact (P.hp_mono hε'_gt hs_gt hlt).le
    have hge_δ : P.β * P.p (ε / 2) * (ε / 2) ≤ gGen P ‖W t i‖ * ‖W t i‖ ^ 2 := by
      rw [hval]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le hβ.le) hge hε'_pos.le
        (mul_pos hβ (lt_of_lt_of_le (P.hp_pos (ε / 2) hε'_gt) hp_le)).le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Laboratory-frame proper exact flocking when the virtual leader moves with zero acceleration. -/
theorem exhibitsProperExactFlocking_of_zero_leader_acc {N d : ℕ} (P : FlockingParams)
    {ql vl : ℝ → AgentVec d} {Q V : ℝ → AgentConfig N d}
    (hL : IsVirtualLeader ql vl (fun _ ↦ 0))
    (hsol : IsModelSolution P ql vl Q V)
    (hh_cont : Continuous (hGen P)) (hg_cont : Continuous (gGen P))
    (hα : 0 < P.α) (hβ : 0 < P.β) (hv0 : P.v0 = 0) :
    ExhibitsProperExactFlocking ql vl Q V := by
  rw [exhibitsProperExactFlocking_iff_movingFrame]
  have hmov := (isModelSolution_iff_isMovingFrameSolution P hL Q V).mp hsol
  exact properExactFlocking_of_zero_leader_acc P hmov hh_cont hg_cont hα hβ hv0

/-- Static equilibrium configuration `X₀` in the moving frame. -/
def IsMovingFrameEquilibrium {N d : ℕ} (P : FlockingParams) (X₀ : AgentConfig N d) : Prop :=
  ∀ i : Fin N, conservativeForce P X₀ i + posAlignmentForce P (X₀ i) = 0

/-- Unfolding characterization of `IsMovingFrameEquilibrium`. -/
@[simp]
lemma isMovingFrameEquilibrium_iff {N d : ℕ} (P : FlockingParams) (X₀ : AgentConfig N d) :
    IsMovingFrameEquilibrium P X₀ ↔
      ∀ i : Fin N, conservativeForce P X₀ i + posAlignmentForce P (X₀ i) = 0 := by
  rfl

/-- A static pair `(X₀, 0)` solves the autonomous moving-frame ODE if and only if `X₀` is a
force-balance equilibrium. -/
theorem isMovingFrameSolution_const_iff_equilibrium {N d : ℕ} (P : FlockingParams)
    (X₀ : AgentConfig N d) :
    IsMovingFrameSolution P (fun _ ↦ 0) (fun _ ↦ X₀) (fun _ ↦ 0) ↔
      IsMovingFrameEquilibrium P X₀ := by
  have hdiss0 : ∀ i : Fin N, dissipativeForce P X₀ 0 i = 0 := fun i ↦ by
    rw [dissipativeForce_eq_sum_univ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [pairDissipativeForce_def]
  have hvel0 : velAlignmentForce P (0 : AgentVec d) = 0 := by
    simp [velAlignmentForce_def]
  rw [isMovingFrameSolution_iff, isMovingFrameEquilibrium_iff]
  constructor
  · intro hsol i
    have hw := (hsol 0 le_rfl i).2
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : AgentVec d)) 0 0 := hasDerivAt_const 0 0
    have heq := hw.unique h0
    simp only [Pi.zero_apply, hdiss0 i, add_zero, hvel0, sub_zero] at heq
    exact (smul_eq_zero.mp heq).resolve_left (inv_ne_zero P.hM.ne')
  · intro heq t _ i
    refine ⟨hasDerivAt_const t (X₀ i), ?_⟩
    simp only [Pi.zero_apply, hdiss0 i, add_zero, hvel0, sub_zero, heq i, smul_zero]
    exact hasDerivAt_const t 0

/-- In the strictly dissipative regime (`v_0 = 0`, `β > 0`), an autonomous trajectory remains in
the zero-dissipation set on `[t₀, ∞)` if and only if it is a static equilibrium on `[t₀, ∞)`. -/
theorem strictly_dissipative_zero_dissipation_iff_equilibrium {N d : ℕ} (P : FlockingParams)
    {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P (fun _ ↦ 0) X W)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hβ : 0 < P.β) (hv0 : P.v0 = 0) :
    (∀ t ≥ t₀, dissipationRate P (X t) (W t) = 0) ↔
      ∀ t ≥ t₀, ∀ i : Fin N,
        X t i = X t₀ i ∧ W t i = 0 ∧
          conservativeForce P (X t) i + posAlignmentForce P (X t i) = 0 := by
  have hsol' := (isMovingFrameSolution_iff P (fun _ ↦ 0) X W).mp hsol
  constructor
  · intro hdiss
    have hW0 : ∀ t ≥ t₀, ∀ i : Fin N, W t i = 0 := by
      intro t ht i
      have hzero := ((dissipationRate_eq_zero_iff P (X t) (W t)).mp (hdiss t ht)).2 i
      have hle := (gGen_mul_sq_eq_zero_iff P hβ (W t i)).mp hzero
      rw [hv0] at hle
      exact norm_le_zero_iff.mp hle
    have hW_fn : ∀ t ≥ t₀, W t = 0 := fun t ht ↦ funext fun i ↦ hW0 t ht i
    intro t ht i
    have hX_const : X t i = X t₀ i := by
      refine eq_of_hasDerivAt_zero_on_convex (f := fun τ : ℝ ↦ X τ i) (convex_Ici t₀)
        (fun τ hτ ↦ ?_) le_rfl ht
      simpa [hW0 τ hτ i] using (hsol' τ (le_trans ht₀ hτ) i).1
    have hderiv_within1 : HasDerivWithinAt (fun τ ↦ W τ i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
          posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - 0)
        (Set.Ici t₀) t :=
      ((hsol' t (le_trans ht₀ ht) i).2).hasDerivWithinAt
    have hderiv_within0 : HasDerivWithinAt (fun τ ↦ W τ i) 0 (Set.Ici t₀) t :=
      (hasDerivWithinAt_const t (Set.Ici t₀) (0 : AgentVec d)).congr
        (fun τ hτ ↦ hW0 τ hτ i) (hW0 t ht i)
    have hrhs0 : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - 0 = 0 :=
      UniqueDiffWithinAt.eq_deriv (Set.Ici t₀) (uniqueDiffOn_Ici t₀ t ht)
        hderiv_within1 hderiv_within0
    have hdiss_force0 : dissipativeForce P (X t) (W t) i = 0 := by
      rw [hW_fn t ht, dissipativeForce_eq_sum_univ]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [pairDissipativeForce_def]
    have hvel_force0 : velAlignmentForce P (W t i) = 0 := by
      simp [hW0 t ht i, velAlignmentForce_def]
    rw [hdiss_force0, add_zero, hvel_force0, add_zero, sub_zero] at hrhs0
    have hbal : conservativeForce P (X t) i + posAlignmentForce P (X t i) = 0 :=
      (smul_eq_zero.mp hrhs0).resolve_left (inv_ne_zero P.hM.ne')
    exact ⟨hX_const, hW0 t ht i, hbal⟩
  · intro heq t ht
    rw [dissipationRate]
    have hpair : ∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P (X t) i j * ‖W t i - W t j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(heq t ht i).2.1, (heq t ht j).2.1, sub_self, norm_zero, sq, zero_mul, mul_zero]
    have hself : ∑ i : Fin N, gGen P ‖W t i‖ * ‖W t i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(heq t ht i).2.1, norm_zero, sq, zero_mul, mul_zero]
    rw [hpair, hself]
    ring

end

end Papers.arxiv_2311_05181
