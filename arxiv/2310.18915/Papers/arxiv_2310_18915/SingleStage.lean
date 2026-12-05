module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18915.ConvexProblem
public import Papers.arxiv_2310_18915.MultiStage
public import Papers.arxiv_2310_18915.PrescribedTime

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Single-Stage Prescribed-Time Zero-Gradient-Sum Optimization (`SS-PTZGS`)

This module formalizes Subsection III-D (`\eqref{al2}`) of Zhou, Wei, Cao, and
Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms. Global trajectory existence from arbitrary
initial states (`exists_ssPTZGSTrajectory`) is proved in
`Papers.arxiv_2310_18915.SingleStageExistence`.

## Main declarations

- **SS-PTZGS algorithm (`\eqref{al2}`) & trajectory predicate**:
  - `SSPTZGSParams` (parameters `t₀ ≥ 0`, `T₁, h₁, c, κ₁, κ₂ > 0`).
  - `ssPTZGSAuxIntegral`, `ssPTZGSSlidingSurface`: integral sliding manifold `s_i(t)` on
    `[0, ∞)` (`\eqref{al2_2}`) and equivalence `ssPTZGSSlidingSurface_eq_Icc_t₀` with integration
    starting at `t₀`.
  - `ssPTZGSStateRHS`, `IsSSPTZGSTrajectory`, `ssPTZGSSingleStageProtocol`,
    `ssPTZGS_singleStageProtocol_trajectory`: full continuous-time SS-PTZGS trajectory predicate
    and `SingleStageProtocol` representation on `[t₀, ∞)` matching `\eqref{al2_1}`–`\eqref{al2_2}`.
- **Theorem 2 (`\label{thm2}`, single-stage prescribed-time convergence of SS-PTZGS)**:
  - `ssPTZGS_slidingSurface_prescribedTimeStable`: closed-form evolution of `s_i(t)`
    (`\eqref{eq24}`).
  - `ssPTZGS_bregmanSlidingLyapunov_prescribedTimeStable`: single-stage prescribed-time decay of
    the joint Bregman-sliding Lyapunov function `V_S(t)` (`\eqref{eq25}`, `\eqref{eq31}`) without
    requiring `N ≥ 2` or external parameter tuning restrictions.
  - `ssPTZGS_prescribedTime_convergence`: full Theorem 2 proving
    `x_i(t) → globalMinimizer f` as `t → (t₀ + T₁)⁻` and `x_i(t) = globalMinimizer f` for all
    `t ≥ t₀ + T₁`.
  - `not_forall_vecLap_ge_algebraicConnectivity_norm_sub_opt`: counterexample on `Fin 2`
    showing why the intermediate Rayleigh step `\eqref{eq28}` fails off the zero-mean hyperplane,
    motivating the consensus-projection proof.

## Source correspondence

- Subsection III-D (`\eqref{al2}`): `SSPTZGSParams`, `ssPTZGSAuxIntegral`,
  `ssPTZGSSlidingSurface`, `ssPTZGSStateRHS`, `IsSSPTZGSTrajectory`, `ssPTZGSSingleStageProtocol`,
  `ssPTZGS_singleStageProtocol_trajectory`, `ssPTZGS_slidingSurface_prescribedTimeStable`,
  `ssPTZGS_bregmanSlidingLyapunov_prescribedTimeStable`, `ssPTZGS_prescribedTime_convergence`.

## Formalization Notes

- In Theorem 2 (`\eqref{eq28}`, lines 552–557), the proof asserts
  `(x - x^*)ᵀ (L ⊗ I_n) (x - x^*) ≥ λ₂(L) ‖x - x^*‖²`. Because `(L ⊗ I_n)(1_N ⊗ (x̄ - x^*)) = 0`,
  this fails whenever `x̄ ≠ x^*` (`not_forall_vecLap_ge_algebraicConnectivity_norm_sub_opt`);
  Theorem 2 itself remains true by using the consensus projection `x - (1_N ⊗ x̄)` together with
  zero-sum perturbation `∑ i, ∇ f_i(x_i) = ∑ i, s_i - c ∑ i, ∫ ... = ∑ i, s_i`.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section SSPTZGSAlgorithm

variable {V : Type*} {n : ℕ}

/-- Parameter record for single-stage prescribed-time ZGS (`SS-PTZGS`): `0 ≤ t₀` and
`0 < T₁, h₁, c, κ₁, κ₂`. -/
@[ext]
structure SSPTZGSParams where
  /-- Initial instant `t₀ ≥ 0`. -/
  t₀ : ℝ
  /-- Prescribed convergence duration `T₁ > 0`. -/
  T₁ : ℝ
  /-- Time-scaling exponent `h₁ > 0`. -/
  h₁ : ℝ
  /-- Consensus gain `c > 0`. -/
  c : ℝ
  /-- Primary convergence gain `κ₁ > 0`. -/
  κ₁ : ℝ
  /-- Sliding-mode gain `κ₂ > 0`. -/
  κ₂ : ℝ
  ht₀ : 0 ≤ t₀
  hT₁ : 0 < T₁
  hh₁ : 0 < h₁
  hc : 0 < c
  hκ₁ : 0 < κ₁
  hκ₂ : 0 < κ₂

/-- Terminal deadline `t₁ = t₀ + T₁`. -/
def SSPTZGSParams.t₁ (p : SSPTZGSParams) : ℝ := p.t₀ + p.T₁

/-- Definitional unfolding of `SSPTZGSParams.t₁`. -/
lemma SSPTZGSParams.t₁_def (p : SSPTZGSParams) : p.t₁ = p.t₀ + p.T₁ := rfl

lemma SSPTZGSParams.t₀_lt_t₁ (p : SSPTZGSParams) : p.t₀ < p.t₁ := by
  rw [SSPTZGSParams.t₁_def]; linarith [p.hT₁]

/-- Distributed integral sliding manifold `s_i(t)` for single-stage PTZGS:
`c ∫_0^t (κ₁ ϱ₁'(τ)/ϱ₁(τ)) ∑_j a_{ij}(x_i(τ) - x_j(τ)) dτ + ∇ f_i(x_i(t))`. -/
noncomputable def ssPTZGSSlidingSurface [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) : EuclideanSpace ℝ (Fin n) :=
  (p.c * p.κ₁) •
      (∫ τ in (0 : ℝ)..t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) +
    gradient (f i) (x t i)

/-- Definitional unfolding of `ssPTZGSSlidingSurface`. -/
lemma ssPTZGSSlidingSurface_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSSlidingSurface A f p x t i =
      (p.c * p.κ₁) •
          (∫ τ in (0 : ℝ)..t,
            prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) +
        gradient (f i) (x t i) := rfl

/-- Evaluation lemma for `ssPTZGSSlidingSurface`. -/
@[simp, grind =]
lemma ssPTZGSSlidingSurface_apply [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSSlidingSurface A f p x t i =
      (p.c * p.κ₁) •
          (∫ τ in (0 : ℝ)..t,
            prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) +
        gradient (f i) (x t i) := rfl

/-- State vector field right-hand side `\dot{x}_i(t)` for single-stage PTZGS. -/
noncomputable def ssPTZGSStateRHS [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) : EuclideanSpace ℝ (Fin n) :=
  hessianInv (f i) (x t i)
    ((p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
      (-(p.κ₂ • ssPTZGSSlidingSurface A f p x t i) - p.c • weightedVecLap A (x t) i))

/-- Definitional unfolding of `ssPTZGSStateRHS`. -/
lemma ssPTZGSStateRHS_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSStateRHS A f p x t i = hessianInv (f i) (x t i)
      ((p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        (-(p.κ₂ • ssPTZGSSlidingSurface A f p x t i) - p.c • weightedVecLap A (x t) i)) := rfl

/-- Since `prescribedTimeLogRate p.t₀ p.T₁ p.h₁` vanishes on `[0, t₀)`, the integral from
`0` to `t` equals the integral from `t₀` to `t` for any `t ≥ t₀`. -/
theorem ssPTZGSSlidingSurface_eq_Icc_t₀ [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} {t : ℝ} (_ht : t ∈ Ici p.t₀)
    (hx_int : ∀ i, IntervalIntegrable
      (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
      volume p.t₀ t)
    (i : V) :
    ssPTZGSSlidingSurface A f p x t i =
      (p.c * p.κ₁) •
          (∫ τ in p.t₀..t,
            prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) +
        gradient (f i) (x t i) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
    prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
  have hg0 : ∫ τ in (0 : ℝ)..p.t₀, g τ = 0 := by
    rw [intervalIntegral.integral_of_le p.ht₀, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
    simp [g, prescribedTimeLogRate_apply_of_notMem hnot]
  have hg0_int : IntervalIntegrable g volume 0 p.t₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le p.ht₀]
    refine (integrableOn_zero (μ := volume) (s := Ioo 0 p.t₀)).congr_fun (fun τ hτ ↦ ?_)
      measurableSet_Ioo
    have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
    simp [g, prescribedTimeLogRate_apply_of_notMem hnot]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg0_int (hx_int i)
  rw [hg0, zero_add] at hsplit
  simp only [ssPTZGSSlidingSurface_apply]
  congr 2
  exact hsplit.symm

/-- Trajectory predicate for single-stage PTZGS: `x` is continuous on `[t₀, ∞)`, starts at
`x t₀ = x₀`, has locally integrable sliding integrand on `[0, t]`, and satisfies the SS-PTZGS
right-hand ODE on `[t₀, ∞)`. -/
def IsSSPTZGSTrajectory [Fintype V] (A : Matrix V V ℝ) (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : SSPTZGSParams) (x₀ : V → EuclideanSpace ℝ (Fin n))
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀)) ∧
  x p.t₀ = x₀ ∧
  (∀ t ∈ Ici p.t₀, ∀ i,
    IntervalIntegrable
      (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
      volume 0 t) ∧
  (∀ t ∈ Ici p.t₀, ∀ i,
    HasDerivWithinAt (fun r ↦ x r i) (ssPTZGSStateRHS A f p x t i) (Ici t) t)

/-- Definitional unfolding of `IsSSPTZGSTrajectory`. -/
lemma isSSPTZGSTrajectory_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) (x : ℝ → V → EuclideanSpace ℝ (Fin n)) :
    IsSSPTZGSTrajectory A f p x₀ x =
      ((∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀)) ∧
      x p.t₀ = x₀ ∧
      (∀ t ∈ Ici p.t₀, ∀ i,
        IntervalIntegrable
          (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
          volume 0 t) ∧
      (∀ t ∈ Ici p.t₀, ∀ i,
        HasDerivWithinAt (fun r ↦ x r i) (ssPTZGSStateRHS A f p x t i) (Ici t) t)) := rfl

/-- Auxiliary distributed integral state
`y_i(t) = ∫_0^t κ₁ (ϱ₁'(τ)/ϱ₁(τ)) ∑_j a_{ij}(x_i(τ) - x_j(τ)) dτ`
for single-stage PTZGS. -/
noncomputable def ssPTZGSAuxIntegral [Fintype V] (A : Matrix V V ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) : EuclideanSpace ℝ (Fin n) :=
  p.κ₁ • ∫ τ in (0 : ℝ)..t,
    prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i

/-- Definitional unfolding of `ssPTZGSAuxIntegral`. -/
lemma ssPTZGSAuxIntegral_def [Fintype V] (A : Matrix V V ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSAuxIntegral A p x t i =
      p.κ₁ • ∫ τ in (0 : ℝ)..t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i := rfl

/-- Evaluation lemma for `ssPTZGSAuxIntegral`. -/
@[simp, grind =]
lemma ssPTZGSAuxIntegral_apply [Fintype V] (A : Matrix V V ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSAuxIntegral A p x t i =
      p.κ₁ • ∫ τ in (0 : ℝ)..t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i := rfl

/-- Decomposition of the SS-PTZGS sliding manifold `s_i(t) = \nabla f_i(x_i(t)) + c y_i(t)`
into gradient and auxiliary integral state. -/
lemma ssPTZGSSlidingSurface_eq_gradient_add_auxIntegral [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : V) :
    ssPTZGSSlidingSurface A f p x t i =
      gradient (f i) (x t i) + p.c • ssPTZGSAuxIntegral A p x t i := by
  simp only [ssPTZGSSlidingSurface_apply, ssPTZGSAuxIntegral_apply, smul_smul]
  rw [add_comm]

/-- The auxiliary integral state vanishes at the start time `t₀`. -/
lemma ssPTZGSAuxIntegral_t₀ [Fintype V] (A : Matrix V V ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (i : V) :
    ssPTZGSAuxIntegral A p x p.t₀ i = 0 := by
  rw [ssPTZGSAuxIntegral_apply, intervalIntegral.integral_of_le p.ht₀,
    integral_Ioc_eq_integral_Ioo]
  have h0 : ∫ τ in Ioo (0 : ℝ) p.t₀,
      prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
    rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
  rw [h0, smul_zero]

/-- Representation of SS-PTZGS as a `SingleStageProtocol` on the joint state `(x, y)` with start
time `t₀`, duration `T₁`, scaling exponent `h₁`, and sliding surface
`s_i = \nabla f_i(x_i) + c y_i`. -/
noncomputable def ssPTZGSSingleStageProtocol [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams) :
    SingleStageProtocol ((V → EuclideanSpace ℝ (Fin n)) × (V → EuclideanSpace ℝ (Fin n))) where
  t₀ := p.t₀
  duration := p.T₁
  scaleExp := p.h₁
  field t state :=
    (fun i ↦ hessianInv (f i) (state.1 i)
      ((p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        (-(p.κ₂ • (gradient (f i) (state.1 i) + p.c • state.2 i)) -
          p.c • weightedVecLap A state.1 i)),
     fun i ↦ (p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • weightedVecLap A state.1 i)

/-- Definitional unfolding of `ssPTZGSSingleStageProtocol`. -/
lemma ssPTZGSSingleStageProtocol_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams) :
    ssPTZGSSingleStageProtocol A f p =
      { t₀ := p.t₀
        duration := p.T₁
        scaleExp := p.h₁
        field := fun t state ↦
          (fun i ↦ hessianInv (f i) (state.1 i)
            ((p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
              (-(p.κ₂ • (gradient (f i) (state.1 i) + p.c • state.2 i)) -
                p.c • weightedVecLap A state.1 i)),
           fun i ↦ (p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
             weightedVecLap A state.1 i) } := rfl

/-- First component of `(ssPTZGSSingleStageProtocol A f p).field` evaluated along
`(x t, ssPTZGSAuxIntegral A p x t)` equals `ssPTZGSStateRHS A f p x t`. -/
theorem ssPTZGSSingleStageProtocol_field_fst [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams)
    (x : ℝ → V → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ((ssPTZGSSingleStageProtocol A f p).field t (x t, ssPTZGSAuxIntegral A p x t)).1 =
      ssPTZGSStateRHS A f p x t := by
  funext i
  rw [ssPTZGSSingleStageProtocol_def]
  dsimp only
  rw [← ssPTZGSSlidingSurface_eq_gradient_add_auxIntegral, ssPTZGSStateRHS_def]

/-- Stage `0` of `(ssPTZGSSingleStageProtocol A f p).toMultiStage` agrees with
`(ssPTZGSSingleStageProtocol A f p).field`. -/
theorem ssPTZGSSingleStageProtocol_toMultiStage_stageField [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : SSPTZGSParams) :
    (ssPTZGSSingleStageProtocol A f p).toMultiStage.stageField 0 =
      (ssPTZGSSingleStageProtocol A f p).field := rfl

section Theorem2Analysis

variable [Fintype V]

private lemma ss_integrand_continuousWithinAt_right {A : Matrix V V ℝ} (p : SSPTZGSParams)
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} (hx : ∀ j, ContinuousOn (fun r ↦ x r j) (Ici p.t₀))
    {t : ℝ} (ht : t ∈ Ici p.t₀) (i : V) :
    ContinuousWithinAt
      (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
      (Ici t) t := by
  have hlap_cont : ContinuousOn (fun τ ↦ weightedVecLap A (x τ) i) (Ici p.t₀) := by
    simp_rw [weightedVecLap_apply]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_const (c := A i j)).smul ((hx i).sub (hx j))
  by_cases ht1 : t < p.t₁
  · have hmem : Ico t p.t₁ ∈ 𝓝[Ici t] t := by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht1)
    have hrate_cont : ContinuousOn (prescribedTimeLogRate p.t₀ p.T₁ p.h₁) (Ico p.t₀ p.t₁) :=
      continuousOn_prescribedTimeLogRate p.t₀ p.T₁ p.h₁
    have hrate_w : ContinuousWithinAt (prescribedTimeLogRate p.t₀ p.T₁ p.h₁) (Ici t) t :=
      (hrate_cont t ⟨ht, ht1⟩).mono_of_mem_nhdsWithin
        (mem_of_superset hmem fun τ hτ ↦ ⟨ht.trans hτ.1, hτ.2⟩)
    exact hrate_w.smul ((hlap_cont t ht).mono (Ici_subset_Ici.mpr ht))
  · push Not at ht1
    have hmem : Ici t ∈ 𝓝[Ici t] t := self_mem_nhdsWithin
    have hzero : ∀ τ ∈ Ici t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i = 0 := fun τ hτ ↦ by
      have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem' ↦
        (not_lt_of_ge (ht1.trans hτ)) hmem'.2
      rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
    exact (continuousWithinAt_const (b := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq
      (Eventually.mono hmem hzero) (hzero t le_rfl)

private lemma hasDerivWithinAt_ssPTZGS_integral {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) {t : ℝ} (ht : t ∈ Ici p.t₀) (i : V) :
    HasDerivWithinAt
      (fun r ↦ ∫ τ in (0 : ℝ)..r,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
      (prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t • weightedVecLap A (x t) i) (Ici t) t := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
    prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
  have hg_cont : ContinuousWithinAt g (Ici t) t :=
    ss_integrand_continuousWithinAt_right p htraj.1 ht i
  have hg_int : IntervalIntegrable g volume 0 t := htraj.2.2.1 t ht i
  have hmeas : StronglyMeasurableAtFilter g (𝓝[>] t) := by
    by_cases ht1 : t < p.t₁
    · have hmem : Ico t p.t₁ ∈ 𝓝[>] t :=
        mem_of_superset (Ioo_mem_nhdsGT ht1) Ioo_subset_Ico_self
      have hco : ContinuousOn g (Ico t p.t₁) := by
        have hlap_cont : ContinuousOn (fun τ ↦ weightedVecLap A (x τ) i) (Ici p.t₀) := by
          simp_rw [weightedVecLap_apply]
          exact continuousOn_finsetSum Finset.univ fun j _ ↦
            (continuousOn_const (c := A i j)).smul ((htraj.1 i).sub (htraj.1 j))
        have hrate_cont : ContinuousOn (prescribedTimeLogRate p.t₀ p.T₁ p.h₁) (Ico p.t₀ p.t₁) :=
          continuousOn_prescribedTimeLogRate p.t₀ p.T₁ p.h₁
        have hsub : Ico t p.t₁ ⊆ Ico p.t₀ p.t₁ := Ico_subset_Ico_left ht
        exact (hrate_cont.mono hsub).smul (hlap_cont.mono (hsub.trans Ico_subset_Ici_self))
      have hsm := hco.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico t (μ := volume)
      exact hsm.filter_mono (nhdsWithin_le_of_mem hmem)
    · push Not at ht1
      have hmem : Ioi t ∈ 𝓝[>] t := self_mem_nhdsWithin
      have h0 : EqOn g 0 (Ioi t) := fun τ hτ ↦ by
        have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem' ↦
          (not_lt_of_ge (ht1.trans hτ.le)) hmem'.2
        simp [g, prescribedTimeLogRate_apply_of_notMem hnot]
      have hsm0 : AEStronglyMeasurable g (volume.restrict (Ioi t)) :=
        ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin n)))).continuousOn.aestronglyMeasurable
          measurableSet_Ioi).congr (Eventually.mono (ae_restrict_mem measurableSet_Ioi)
            fun τ hτ ↦ (h0 hτ).symm)
      exact ⟨Ioi t, hmem, hsm0⟩
  exact integral_hasDerivWithinAt_right hg_int hmeas (hg_cont.mono Ioi_subset_Ici_self)

/-- Along an SS-PTZGS trajectory, `(x t, ssPTZGSAuxIntegral A p x t)` starts at `(x₀, 0)` and
satisfies the single-stage protocol `(ssPTZGSSingleStageProtocol A f p).field` (equivalently
`(ssPTZGSSingleStageProtocol A f p).toMultiStage.stageField 0`) on `[t₀, ∞)`, with first
component `ssPTZGSStateRHS A f p x t`. -/
theorem ssPTZGS_singleStageProtocol_trajectory {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) :
    ssPTZGSAuxIntegral A p x p.t₀ = 0 ∧
    (∀ t ∈ Ici p.t₀,
      ((ssPTZGSSingleStageProtocol A f p).field t
        (x t, ssPTZGSAuxIntegral A p x t)).1 = ssPTZGSStateRHS A f p x t) ∧
    (∀ t ∈ Ici p.t₀,
      (ssPTZGSSingleStageProtocol A f p).toMultiStage.stageField 0 t
        (x t, ssPTZGSAuxIntegral A p x t) =
        (ssPTZGSSingleStageProtocol A f p).field t
          (x t, ssPTZGSAuxIntegral A p x t)) ∧
    (∀ t ∈ Ici p.t₀,
      HasDerivWithinAt (fun r ↦ (x r, ssPTZGSAuxIntegral A p x r))
        ((ssPTZGSSingleStageProtocol A f p).field t
          (x t, ssPTZGSAuxIntegral A p x t)) (Ici t) t) := by
  refine ⟨funext fun i ↦ ssPTZGSAuxIntegral_t₀ A p x i,
    fun t _ ↦ ssPTZGSSingleStageProtocol_field_fst A f p x t, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  have hx : HasDerivWithinAt x (ssPTZGSStateRHS A f p x t) (Ici t) t :=
    hasDerivWithinAt_pi.mpr fun i ↦ htraj.2.2.2 t ht i
  have hy : HasDerivWithinAt (fun r ↦ ssPTZGSAuxIntegral A p x r)
      (fun i ↦ (p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        weightedVecLap A (x t) i) (Ici t) t := by
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    exact ((hasDerivWithinAt_ssPTZGS_integral htraj ht i).const_smul p.κ₁).congr_deriv
      (by rw [smul_smul])
  have hprod := hx.prodMk hy
  rw [← ssPTZGSSingleStageProtocol_field_fst A f p x t] at hprod
  exact hprod

/-- Right-hand derivative of the integral sliding manifold `s_i(t)` along an SS-PTZGS
trajectory: `s'_i(t) = -(κ₁ κ₂ r₁(t)) s_i(t)`. -/
theorem hasDerivWithinAt_ssPTZGSSlidingSurface {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) {t : ℝ} (ht : t ∈ Ici p.t₀) (i : V) :
    HasDerivWithinAt (fun r ↦ ssPTZGSSlidingSurface A f p x r i)
      (-(p.κ₁ * p.κ₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        ssPTZGSSlidingSurface A f p x t i) (Ici t) t := by
  have hint_deriv := hasDerivWithinAt_ssPTZGS_integral htraj ht i
  have hgrad_deriv : HasDerivWithinAt (fun r ↦ gradient (f i) (x r i))
      (TauCeti.hessianOperator (f i) (x t i) (ssPTZGSStateRHS A f p x t i)) (Ici t) t :=
    ((hf.contDiff i).contDiffAt (x := x t i)).hasFDerivAt_gradient.comp_hasDerivWithinAt_of_eq
      t (htraj.2.2.2 t ht i) rfl
  have hcancel : TauCeti.hessianOperator (f i) (x t i) (ssPTZGSStateRHS A f p x t i) =
      (p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        (-(p.κ₂ • ssPTZGSSlidingSurface A f p x t i) - p.c • weightedVecLap A (x t) i) := by
    rw [ssPTZGSStateRHS_def]
    exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x t i)) _
  refine ((hint_deriv.const_smul (p.c * p.κ₁)).add hgrad_deriv).congr_deriv ?_
  rw [hcancel, smul_sub, smul_neg, smul_smul, smul_smul, smul_smul]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Continuity of `ssPTZGSSlidingSurface A f p x · i` on `[t₀, ∞)` for any SS-PTZGS trajectory. -/
theorem continuousOn_ssPTZGSSlidingSurface {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) (i : V) :
    ContinuousOn (fun t ↦ ssPTZGSSlidingSurface A f p x t i) (Ici p.t₀) := by
  have hgrad_c : ContinuousOn (fun t ↦ gradient (f i) (x t i)) (Ici p.t₀) :=
    ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn (htraj.1 i)
  have hint_c : ContinuousOn
      (fun t ↦ ∫ τ in (0 : ℝ)..t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) (Ici p.t₀) := by
    intro t ht
    let b : ℝ := max (t + 1) (p.t₀ + 1)
    have htb : t < b := lt_of_lt_of_le (lt_add_one t) (le_max_left _ _)
    have hb0 : p.t₀ ≤ b := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have h0b : 0 ≤ b := p.ht₀.trans hb0
    have hint_b : IntervalIntegrable
        (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
        volume 0 b := htraj.2.2.1 b hb0 i
    have hcont_uIcc := continuousOn_primitive_interval' (a := (0 : ℝ)) hint_b
      (by rw [uIcc_of_le h0b]; exact ⟨le_rfl, h0b⟩)
    have hIco : Ico p.t₀ b ∈ 𝓝[Ici p.t₀] t :=
      mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds htb)))
        fun s hs ↦ ⟨hs.1, hs.2⟩
    have hsub : Ico p.t₀ b ⊆ uIcc (0 : ℝ) b := by
      rw [uIcc_of_le h0b]
      exact fun s hs ↦ ⟨p.ht₀.trans hs.1, hs.2.le⟩
    exact (hcont_uIcc t (hsub ⟨ht, htb⟩)).mono_of_mem_nhdsWithin (mem_of_superset hIco hsub)
  exact ((continuousOn_const (c := p.c * p.κ₁)).smul hint_c).add hgrad_c

/-- Prescribed-time convergence of the SS-PTZGS sliding manifold: along any trajectory,
`(1/2) ‖s_i(t)‖² = ϱ₁(t)^(-2 κ₁ κ₂) ((1/2) ‖∇ f_i(x₀ i)‖²)` on `[t₀, t₁)` and `s_i(t) = 0`
for all `t ≥ t₁ = t₀ + T₁`. -/
theorem ssPTZGS_slidingSurface_prescribedTimeStable {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) (i : V) :
    (∀ t ∈ Ico p.t₀ p.t₁,
      (1 / 2 : ℝ) * ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2 =
        (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-(2 * (p.κ₁ * p.κ₂))) *
          ((1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2)) ∧
      (∀ t ∈ Ici p.t₁, ssPTZGSSlidingSurface A f p x t i = 0) ∧
      Tendsto (fun t ↦ ssPTZGSSlidingSurface A f p x t i) (𝓝[<] p.t₁) (𝓝 0) := by
  let s : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ssPTZGSSlidingSurface A f p x t i
  let W : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖s t‖ ^ 2
  have hs_cont : ContinuousOn s (Ici p.t₀) := continuousOn_ssPTZGSSlidingSurface hf htraj i
  have hW_cont : ContinuousOn W (Ici p.t₀) := continuousOn_const.mul ((hs_cont.norm).pow 2)
  have hW_nn : ∀ t ∈ Ici p.t₀, 0 ≤ W t := fun t _ ↦ by dsimp [W]; positivity
  have hW_deriv : ∀ t ∈ Ici p.t₀,
      HasDerivWithinAt W
        (-(2 * (p.κ₁ * p.κ₂)) * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t * W t) (Ici t) t := by
    intro t ht
    have hsd := hasDerivWithinAt_ssPTZGSSlidingSurface hf htraj ht i
    have hnormsq : HasDerivWithinAt (fun r ↦ ‖s r‖ ^ 2)
        (2 * ⟪s t, -(p.κ₁ * p.κ₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t⟫_ℝ) (Ici t) t := by
      have hi := hsd.inner ℝ hsd
      refine (by simpa only [real_inner_self_eq_norm_sq] using hi :
        HasDerivWithinAt (fun r ↦ ‖s r‖ ^ 2)
          (⟪s t, -(p.κ₁ * p.κ₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t⟫_ℝ +
           ⟪-(p.κ₁ * p.κ₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t, s t⟫_ℝ)
          (Ici t) t).congr_deriv ?_
      rw [real_inner_comm (s t)]; ring
    refine (hnormsq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [W]
    ring
  have hα : 0 < 2 * (p.κ₁ * p.κ₂) := by
    have h1 := p.hκ₁; have h2 := p.hκ₂; positivity
  let Z : ℝ → ℝ := fun t ↦ (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (2 * (p.κ₁ * p.κ₂)) * W t
  have hZ_cont : ContinuousOn Z (Ico p.t₀ p.t₁) :=
    (ContinuousOn.rpow_const (continuousOn_prescribedTimeScale p.t₀ p.T₁ p.h₁)
      fun t _ ↦ Or.inl (prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ t).ne').mul
      (hW_cont.mono Ico_subset_Ici_self)
  have hZ_deriv : ∀ t ∈ Ico p.t₀ p.t₁, HasDerivWithinAt Z 0 (Ici t) t := fun t ht ↦ by
    have hpow := hasDerivWithinAt_prescribedTimeScale_rpow p.t₀ p.T₁ p.h₁ (2 * (p.κ₁ * p.κ₂)) t
    refine (hpow.mul (hW_deriv t ht.1)).congr_deriv ?_
    ring
  have hW0 : W p.t₀ = (1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2 := by
    have hs0 : s p.t₀ = gradient (f i) (x₀ i) := by
      have hint0 : ∫ τ in (0 : ℝ)..p.t₀,
          prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i = 0 := by
        rw [intervalIntegral.integral_of_le p.ht₀, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
        rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
      change (p.c * p.κ₁) • (∫ τ in (0 : ℝ)..p.t₀,
            prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i) +
          gradient (f i) (x p.t₀ i) = gradient (f i) (x₀ i)
      rw [hint0, smul_zero, zero_add, htraj.2.1]
    simp [W, hs0]
  have hformula : ∀ t ∈ Ico p.t₀ p.t₁,
      W t = (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-(2 * (p.κ₁ * p.κ₂))) *
        ((1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2) := fun t ht ↦ by
    have hsub : Icc p.t₀ t ⊆ Ico p.t₀ p.t₁ := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hZ_const := constant_of_has_deriv_right_zero (hZ_cont.mono hsub)
      (fun r hr ↦ hZ_deriv r (hsub (Ico_subset_Icc_self hr))) t ⟨ht.1, le_rfl⟩
    have hZt₀ : Z p.t₀ = W p.t₀ := by simp [Z, prescribedTimeScale_self p.hT₁]
    rw [hZt₀, hW0] at hZ_const
    have hpos := prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ t
    have hpow_inv : (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-(2 * (p.κ₁ * p.κ₂))) *
        (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (2 * (p.κ₁ * p.κ₂)) = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc W t = (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-(2 * (p.κ₁ * p.κ₂))) * Z t := by
            dsimp [Z]; rw [← mul_assoc, hpow_inv, one_mul]
      _ = (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-(2 * (p.κ₁ * p.κ₂))) *
            ((1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2) := by rw [hZ_const]
  obtain ⟨_, hstab⟩ := prescribedTimeStable_of_deriv_le_scale' p.hT₁ p.hh₁ hα hW_cont hW_nn
    hW_deriv fun t _ ↦ le_rfl
  have hs_zero : ∀ t ∈ Ici p.t₁, s t = 0 := fun t ht ↦ by
    have hWt := hstab.2 t ht
    have hsq : ‖s t‖ ^ 2 = 0 := by dsimp [W] at hWt; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hs_lim : Tendsto s (𝓝[<] p.t₁) (𝓝 0) := by
    have hnorm_sq_lim : Tendsto (fun t ↦ ‖s t‖ ^ 2) (𝓝[<] p.t₁) (𝓝 0) := by
      simpa [W, SSPTZGSParams.t₁] using hstab.1.const_mul 2
    have hnorm_lim : Tendsto (fun t ↦ ‖s t‖) (𝓝[<] p.t₁) (𝓝 0) := by
      have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖s t‖ ^ 2)) (𝓝[<] p.t₁) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  exact ⟨hformula, hs_zero, hs_lim⟩

/-- Zero-sum conservation for the integral sliding manifold in SS-PTZGS:
`∑ i, s_i(t) = ∑ i, ∇ f_i(x_i(t))` for every `t ≥ t₀`. -/
theorem ssPTZGS_sum_slidingSurface_eq_sum_gradient {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : SSPTZGSParams) {x₀ : V → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} (htraj : IsSSPTZGSTrajectory A f p x₀ x)
    {t : ℝ} (ht : t ∈ Ici p.t₀) :
    ∑ i : V, ssPTZGSSlidingSurface A f p x t i = ∑ i : V, gradient (f i) (x t i) := by
  let g : V → ℝ → EuclideanSpace ℝ (Fin n) := fun i τ ↦
    prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
  have hsum_int : ∑ i : V, ∫ τ in (0 : ℝ)..t, g i τ =
      ∫ τ in (0 : ℝ)..t, ∑ i : V, g i τ :=
    (intervalIntegral.integral_finsetSum fun i _ ↦ htraj.2.2.1 t ht i).symm
  have hzero_integrand : ∀ τ : ℝ, ∑ i : V, g i τ = 0 := fun τ ↦ by
    simp_rw [g, ← Finset.smul_sum, sum_weightedVecLap_eq_zero hG.isWeightBalanced, smul_zero]
  simp_rw [ssPTZGSSlidingSurface_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hsum_int]
  simp_rw [hzero_integrand, intervalIntegral.integral_zero, smul_zero, zero_add]

/-- Derivative identity for the joint Bregman-sliding Lyapunov function
`V_S(t) = (q / 2) ∑_i ‖s_i(t)‖² + bregmanSum f x^* (x t)`. -/
theorem hasDerivWithinAt_ssPTZGS_lyapunov {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) (q : ℝ) {t : ℝ} (ht : t ∈ Ici p.t₀) :
    HasDerivWithinAt
      (fun r ↦ (q / 2) * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x r i‖ ^ 2 +
        bregmanSum f (globalMinimizer f) (x r))
      (-(p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) *
        (p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪ssPTZGSSlidingSurface A f p x t i, x t i - globalMinimizer f⟫_ℝ +
          q * p.κ₂ * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2))
      (Ici t) t := by
  let s : ℝ → V → EuclideanSpace ℝ (Fin n) := fun r i ↦ ssPTZGSSlidingSurface A f p x r i
  let r₁ : ℝ := prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t
  have hs_deriv : ∀ i : V, HasDerivWithinAt (fun r ↦ ‖s r i‖ ^ 2)
      (-(2 * (p.κ₁ * p.κ₂ * r₁)) * ‖s t i‖ ^ 2) (Ici t) t := fun i ↦ by
    have hsd := hasDerivWithinAt_ssPTZGSSlidingSurface hf htraj ht i
    have hi := hsd.inner ℝ hsd
    refine (by simpa only [real_inner_self_eq_norm_sq] using hi :
      HasDerivWithinAt (fun r ↦ ‖s r i‖ ^ 2)
        (⟪s t i, -(p.κ₁ * p.κ₂ * r₁) • s t i⟫_ℝ +
         ⟪-(p.κ₁ * p.κ₂ * r₁) • s t i, s t i⟫_ℝ) (Ici t) t).congr_deriv ?_
    rw [real_inner_comm (s t i), real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hS_deriv : HasDerivWithinAt (fun r ↦ (q / 2) * ∑ i : V, ‖s r i‖ ^ 2)
      (-(p.κ₁ * r₁) * (q * p.κ₂ * ∑ i : V, ‖s t i‖ ^ 2)) (Ici t) t := by
    refine ((HasDerivWithinAt.fun_sum fun i _ ↦ hs_deriv i).const_mul (q / 2)).congr_deriv ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hB_deriv : HasDerivWithinAt (fun r ↦ bregmanSum f (globalMinimizer f) (x r))
      (-(p.κ₁ * r₁) * (p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
        p.κ₂ * ∑ i : V, ⟪s t i, x t i - globalMinimizer f⟫_ℝ)) (Ici t) t := by
    have hb := hasDerivWithinAt_bregmanSum hf (globalMinimizer f)
      fun i ↦ htraj.2.2.2 t ht i
    refine hb.congr_deriv ?_
    have hcancel : ∀ i : V,
        TauCeti.hessianOperator (f i) (x t i) (ssPTZGSStateRHS A f p x t i) =
          (p.κ₁ * r₁) • (-(p.κ₂ • s t i) - p.c • weightedVecLap A (x t) i) := fun i ↦ by
      rw [ssPTZGSStateRHS_def]
      exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x t i)) _
    have hlap_eq : ∑ i : V, ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ =
        -∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
      calc ∑ i : V, ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ
            = ∑ i : V, ⟪globalMinimizer f, weightedVecLap A (x t) i⟫_ℝ -
                ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
              simp_rw [inner_sub_right, Finset.sum_sub_distrib,
                real_inner_comm (weightedVecLap A (x t) _) (globalMinimizer f),
                real_inner_comm (weightedVecLap A (x t) _) (x t _)]
        _ = ⟪globalMinimizer f, ∑ i : V, weightedVecLap A (x t) i⟫_ℝ -
                ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by rw [← inner_sum]
        _ = -∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
              rw [sum_weightedVecLap_eq_zero hG.isWeightBalanced, inner_zero_right, zero_sub]
    have hs_eq : ∑ i : V, ⟪s t i, globalMinimizer f - x t i⟫_ℝ =
        -∑ i : V, ⟪s t i, x t i - globalMinimizer f⟫_ℝ := by
      simp_rw [← neg_sub (x t _) (globalMinimizer f), inner_neg_right, Finset.sum_neg_distrib]
    simp_rw [hcancel, real_inner_smul_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
    have hsum1 : ∑ i : V, -((p.κ₁ * r₁) * (-(p.κ₂ * ⟪s t i, globalMinimizer f - x t i⟫_ℝ) -
        p.c * ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ)) =
        -(p.κ₁ * r₁) * (p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪s t i, x t i - globalMinimizer f⟫_ℝ) := by
      calc ∑ i : V, -((p.κ₁ * r₁) * (-(p.κ₂ * ⟪s t i, globalMinimizer f - x t i⟫_ℝ) -
              p.c * ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ))
            = -((p.κ₁ * r₁) * ∑ i : V, (-(p.κ₂ * ⟪s t i, globalMinimizer f - x t i⟫_ℝ) -
                p.c * ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ)) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        _ = -((p.κ₁ * r₁) * (-(p.κ₂ * ∑ i : V, ⟪s t i, globalMinimizer f - x t i⟫_ℝ) -
                p.c * ∑ i : V, ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ)) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        _ = -(p.κ₁ * r₁) * (p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
                p.κ₂ * ∑ i : V, ⟪s t i, x t i - globalMinimizer f⟫_ℝ) := by
              rw [hs_eq, hlap_eq]; ring
    exact hsum1
  refine (hS_deriv.add hB_deriv).congr_deriv ?_
  ring

/-- Counterexample showing why the Rayleigh lower bound fails for `x - x^*` off the zero-mean
hyperplane: for any connected graph on `Fin 2` and any nonzero constant shift `y i = v ≠ 0`,
`∑ i, ⟪v, weightedVecLap A (fun _ ↦ v) i⟫ = 0 < λ₂(L) ∑ i, ‖v‖²`. -/
theorem not_forall_vecLap_ge_algebraicConnectivity_norm_sub_opt
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hG : IsConnectedUndirectedGraph A)
    (v : EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0) :
    ¬ (secondWeightedLapEigenvalue A * ∑ _i : Fin 2, ‖v‖ ^ 2 ≤
        ∑ i : Fin 2, ⟪v, weightedVecLap A (fun _ ↦ v) i⟫_ℝ) := by
  have hlam₂ : 0 < secondWeightedLapEigenvalue A := secondWeightedLapEigenvalue_pos hG
  have hnorm_pos : 0 < ∑ _i : Fin 2, ‖v‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hlap0 : ∑ i : Fin 2, ⟪v, weightedVecLap A (fun _ ↦ v) i⟫_ℝ = 0 := by
    simp [weightedVecLap_apply]
  rw [hlap0]
  exact not_le_of_gt (mul_pos hlam₂ hnorm_pos)

/-- Coercive consensus-plus-sliding lower bound for the SS-PTZGS Bregman-sliding Lyapunov
analysis. -/
private lemma bregmanSum_le_consensus_plus_sliding [Nonempty V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {Γ_max : ℝ} (hΓ : ∀ i, Γ i ≤ Γ_max)
    (x s : V → EuclideanSpace ℝ (Fin n)) (hsum : ∑ i : V, s i = ∑ i : V, gradient (f i) (x i)) :
    let xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x i
    let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
    bregmanSum f (globalMinimizer f) x ≤
      (Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 +
        (1 / (2 * γ_min)) * ∑ i : V, ‖s i‖ ^ 2 := by
  intro xbar γ_min
  let N : ℝ := Fintype.card V
  have hγ_min : ∀ i, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sc : StrongConvexOn univ (N * γ_min) (globalObjective f) := by
    refine (strongConvexOn_globalObjective hf).mono ?_
    calc N * γ_min = ∑ _i : V, γ_min := by
            simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : V, γ i := Finset.sum_le_sum fun i _ ↦ hγ_min i
  have hg_cont : ContDiff ℝ 2 (globalObjective f) := by
    change ContDiff ℝ 2 fun y ↦ ∑ i : V, f i y
    exact ContDiff.sum fun i _ ↦ hf.contDiff i
  have hdiff : bregmanSum f xbar x - bregmanSum f (globalMinimizer f) x =
      globalObjective f xbar - globalObjective f (globalMinimizer f) -
        ⟪∑ i : V, gradient (f i) (x i), xbar - globalMinimizer f⟫_ℝ := by
    simp only [bregmanSum_apply, globalObjective_apply, sum_inner, inner_sub_right]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hobj_ge : (N * γ_min / 2) * ‖xbar - globalMinimizer f‖ ^ 2 ≤
      globalObjective f xbar - globalObjective f (globalMinimizer f) := by
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (g := gradient (globalObjective f)) fun z _ ↦
        ((hg_cont.differentiable (by norm_num)) z).hasGradientAt).mp hsum_sc
      (globalMinimizer f) (mem_univ _) xbar (mem_univ _)
    have hgrad0 : gradient (globalObjective f) (globalMinimizer f) = 0 := by
      rw [gradient_globalObjective hf, (globalMinimizer_spec hf).2]
    rw [hgrad0, inner_zero_left, add_zero] at htan
    linarith
  have hcs : |⟪∑ i : V, s i, xbar - globalMinimizer f⟫_ℝ| ≤
      ‖∑ i : V, s i‖ * ‖xbar - globalMinimizer f‖ := abs_real_inner_le_norm _ _
  have hyoung : ‖∑ i : V, s i‖ * ‖xbar - globalMinimizer f‖ ≤
      (1 / (2 * (N * γ_min))) * ‖∑ i : V, s i‖ ^ 2 +
        (N * γ_min / 2) * ‖xbar - globalMinimizer f‖ ^ 2 := by
    have hpos : 0 < N * γ_min := mul_pos hN_pos hγ_pos
    have hsq := sq_nonneg (‖∑ i : V, s i‖ / Real.sqrt (N * γ_min) -
      Real.sqrt (N * γ_min) * ‖xbar - globalMinimizer f‖)
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hpos.le] at hsq
    have hcross : 2 * (‖∑ i : V, s i‖ / Real.sqrt (N * γ_min)) *
        (Real.sqrt (N * γ_min) * ‖xbar - globalMinimizer f‖) =
        2 * (‖∑ i : V, s i‖ * ‖xbar - globalMinimizer f‖) := by
      have hs : Real.sqrt (N * γ_min) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs]
    nlinarith [show (‖∑ i : V, s i‖ ^ 2 / (N * γ_min)) =
      2 * ((1 / (2 * (N * γ_min))) * ‖∑ i : V, s i‖ ^ 2) by ring]
  have hnorm_sum : ‖∑ i : V, s i‖ ^ 2 ≤ N * ∑ i : V, ‖s i‖ ^ 2 := by
    have htri := norm_sum_le (Finset.univ : Finset V) s
    have hcs_real := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun i ↦ ‖s i‖)
    have h1 : ‖∑ i : V, s i‖ ^ 2 ≤ (∑ i : V, ‖s i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    simpa [N, Finset.card_univ] using h1.trans hcs_real
  have hs_bound : (1 / (2 * (N * γ_min))) * ‖∑ i : V, s i‖ ^ 2 ≤
      (1 / (2 * γ_min)) * ∑ i : V, ‖s i‖ ^ 2 := by
    have hpos : 0 ≤ 1 / (2 * (N * γ_min)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hnorm_sum hpos
    calc (1 / (2 * (N * γ_min))) * ‖∑ i : V, s i‖ ^ 2
          ≤ (1 / (2 * (N * γ_min))) * (N * ∑ i : V, ‖s i‖ ^ 2) := hmul
      _ = (1 / (2 * γ_min)) * ∑ i : V, ‖s i‖ ^ 2 := by
          field_simp [hN_pos.ne', hγ_pos.ne']
  have hneg_inner : ⟪∑ i : V, gradient (f i) (x i), xbar - globalMinimizer f⟫_ℝ ≤
      ‖∑ i : V, s i‖ * ‖xbar - globalMinimizer f‖ := by
    rw [← hsum]
    exact (le_abs_self _).trans hcs
  have hbr_xbar : bregmanSum f xbar x ≤ (Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 :=
    bregmanSum_le_Gamma hf hΓ xbar x
  linarith

/-- Pointwise Lyapunov drift inequality for SS-PTZGS in the single-agent (`Subsingleton V`)
regime. -/
lemma ssPTZGS_drift_bound_subsingleton [Subsingleton V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams) :
    ∃ q σ₁ : ℝ, 0 < q ∧ 0 < σ₁ ∧
      ∀ x s : V → EuclideanSpace ℝ (Fin n),
        (∀ j, s j = gradient (f j) (x j)) →
        σ₁ * ((q / 2) * ∑ j : V, ‖s j‖ ^ 2 + bregmanSum f (globalMinimizer f) x) ≤
          p.c * ∑ j : V, ⟪x j, weightedVecLap A x j⟫_ℝ +
            p.κ₂ * ∑ j : V, ⟪s j, x j - globalMinimizer f⟫_ℝ +
            q * p.κ₂ * ∑ j : V, ‖s j‖ ^ 2 := by
  have : Nonempty V := hG.nonempty
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ i : V, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  let Γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Γ
  have hΓ_max : ∀ i : V, Γ i ≤ Γ_max := fun i ↦ Finset.le_sup' Γ (Finset.mem_univ i)
  have hΓ_pos : 0 < Γ_max := by
    obtain ⟨i₀⟩ := hG.nonempty
    exact (hf.Gamma_pos i₀).trans_le (hΓ_max i₀)
  let q : ℝ := 1
  let σ₁ : ℝ := min ((2 * p.κ₂ * γ_min) / Γ_max) (2 * p.κ₂)
  have hσ₁ : 0 < σ₁ := lt_min (by have := p.hκ₂; positivity) (by have := p.hκ₂; positivity)
  refine ⟨q, σ₁, one_pos, hσ₁, fun x s hs_eq_grad ↦ ?_⟩
  have hlap0 : ∀ j, weightedVecLap A x j = 0 := fun j ↦ by
    simp [weightedVecLap_apply, Subsingleton.elim _ j]
  have hgrad_mono : ∑ j : V, γ_min * ‖x j - globalMinimizer f‖ ^ 2 ≤
      ∑ j : V, ⟪gradient (f j) (x j), x j - globalMinimizer f⟫_ℝ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsc := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (g := gradient (f j)) fun z _ ↦
        (((hf.contDiff j).differentiable (by norm_num)) z).hasGradientAt).mp
      (hf.strongConvexOn j) (globalMinimizer f) (mem_univ _) (x j) (mem_univ _)
    have hsum_grad0 : ∑ k : V, gradient (f k) (globalMinimizer f) = 0 :=
      (globalMinimizer_spec hf).2
    have hgj0 : gradient (f j) (globalMinimizer f) = 0 := by
      have hsub_eq : ∑ k : V, gradient (f k) (globalMinimizer f) =
          ∑ _k : V, gradient (f j) (globalMinimizer f) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Subsingleton.elim k j]
      rw [hsub_eq, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V)] at hsum_grad0
      have hc_ne : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hG.nonempty).ne'
      exact (smul_eq_zero.mp hsum_grad0).resolve_left hc_ne
    rw [hgj0, sub_zero] at hsc
    exact (mul_le_mul_of_nonneg_right (hγ_min j) (sq_nonneg _)).trans hsc
  have hB_up : bregmanSum f (globalMinimizer f) x ≤
      (Γ_max / 2) * ∑ j : V, ‖x j - globalMinimizer f‖ ^ 2 :=
    bregmanSum_le_Gamma hf hΓ_max (globalMinimizer f) x
  have hB_low : (Γ_max / 2) * ∑ j : V, ‖x j - globalMinimizer f‖ ^ 2 ≤
      (Γ_max / (2 * γ_min)) * ∑ j : V, ⟪s j, x j - globalMinimizer f⟫_ℝ := by
    simp_rw [hs_eq_grad]
    calc (Γ_max / 2) * ∑ j : V, ‖x j - globalMinimizer f‖ ^ 2
          = (Γ_max / (2 * γ_min)) * ∑ j : V, γ_min * ‖x j - globalMinimizer f‖ ^ 2 := by
            rw [← Finset.mul_sum]; field_simp [hγ_pos.ne']
      _ ≤ (Γ_max / (2 * γ_min)) * ∑ j : V, ⟪gradient (f j) (x j), x j - globalMinimizer f⟫_ℝ :=
          mul_le_mul_of_nonneg_left hgrad_mono (by positivity)
  have hκ_b : σ₁ * bregmanSum f (globalMinimizer f) x ≤
      p.κ₂ * ∑ j : V, ⟪s j, x j - globalMinimizer f⟫_ℝ := by
    calc σ₁ * bregmanSum f (globalMinimizer f) x
          ≤ ((2 * p.κ₂ * γ_min) / Γ_max) * bregmanSum f (globalMinimizer f) x :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (bregmanSum_nonneg hf _ _)
      _ ≤ ((2 * p.κ₂ * γ_min) / Γ_max) * ((Γ_max / (2 * γ_min)) *
            ∑ j : V, ⟪s j, x j - globalMinimizer f⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (hB_up.trans hB_low) (by have := p.hκ₂; positivity)
      _ = p.κ₂ * ∑ j : V, ⟪s j, x j - globalMinimizer f⟫_ℝ := by
          field_simp [hγ_pos.ne', hΓ_pos.ne']
  have hκ_s : σ₁ * ((q / 2) * ∑ j : V, ‖s j‖ ^ 2) ≤ q * p.κ₂ * ∑ j : V, ‖s j‖ ^ 2 := by
    calc σ₁ * ((q / 2) * ∑ j : V, ‖s j‖ ^ 2)
          ≤ (2 * p.κ₂) * ((q / 2) * ∑ j : V, ‖s j‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _)
              (mul_nonneg (by norm_num [q]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = q * p.κ₂ * ∑ j : V, ‖s j‖ ^ 2 := by ring
  have hinner_lap : ∑ j : V, ⟪x j, weightedVecLap A x j⟫_ℝ = 0 := by
    simp_rw [hlap0, inner_zero_right, Finset.sum_const_zero]
  rw [hinner_lap, mul_zero, zero_add]
  linarith

/-- Pointwise Lyapunov drift inequality for SS-PTZGS in the multi-agent (`Nontrivial V`)
regime via consensus projection and zero-sum perturbation. -/
lemma ssPTZGS_drift_bound_nontrivial [Nontrivial V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams) :
    ∃ q σ_S : ℝ, 0 < q ∧ 0 < σ_S ∧
      ∀ x s : V → EuclideanSpace ℝ (Fin n),
        ∑ i : V, s i = ∑ i : V, gradient (f i) (x i) →
        σ_S * ((q / 2) * ∑ i : V, ‖s i‖ ^ 2 + bregmanSum f (globalMinimizer f) x) ≤
          p.c * ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ +
            p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ +
            q * p.κ₂ * ∑ i : V, ‖s i‖ ^ 2 := by
  have : Nonempty V := hG.nonempty
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ i : V, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  let Γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Γ
  have hΓ_max : ∀ i : V, Γ i ≤ Γ_max := fun i ↦ Finset.le_sup' Γ (Finset.mem_univ i)
  have hΓ_pos : 0 < Γ_max := by
    obtain ⟨i₀⟩ := hG.nonempty
    exact (hf.Gamma_pos i₀).trans_le (hΓ_max i₀)
  let lam₂ : ℝ := secondWeightedLapEigenvalue A
  have hlam₂ : 0 < lam₂ := secondWeightedLapEigenvalue_pos hG
  let N : ℝ := Fintype.card V
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let C₁ : ℝ := 1 + 2 * Γ_max ^ 2 / γ_min ^ 2
  let C₂ : ℝ := 2 / γ_min ^ 2
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let eps : ℝ := (p.c * lam₂) / (p.κ₂ * C₁)
  have heps : 0 < eps := by have := p.hc; have := p.hκ₂; positivity
  let B_s : ℝ := p.κ₂ / (2 * eps) + (p.κ₂ * eps * C₂) / 2
  let q : ℝ := (B_s + 1) / p.κ₂
  have hq_pos : 0 < q := by have := p.hκ₂; positivity
  let D_s : ℝ := q / 2 + 1 / (2 * γ_min)
  have hD_s : 0 < D_s := by positivity
  let σ_S : ℝ := min ((p.c * lam₂) / Γ_max) (1 / D_s)
  have hσ_S : 0 < σ_S := lt_min (by have := p.hc; positivity) (by positivity)
  refine ⟨q, σ_S, hq_pos, hσ_S, fun x s hsum_eq ↦ ?_⟩
  let xbar : EuclideanSpace ℝ (Fin n) := N⁻¹ • ∑ i : V, x i
  have hsum_sc : StrongConvexOn univ (N * γ_min) (globalObjective f) := by
    refine (strongConvexOn_globalObjective hf).mono ?_
    calc N * γ_min = ∑ _i : V, γ_min := by
            simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : V, γ i := Finset.sum_le_sum fun i _ ↦ hγ_min i
  have hgrad_diff_mono : (N * γ_min) * ‖xbar - globalMinimizer f‖ ^ 2 ≤
      ⟪∑ i : V, (gradient (f i) xbar - gradient (f i) (globalMinimizer f)),
        xbar - globalMinimizer f⟫_ℝ := by
    have hcont_g : ContDiff ℝ 2 (globalObjective f) := by
      change ContDiff ℝ 2 fun y ↦ ∑ i : V, f i y
      exact ContDiff.sum fun i _ ↦ hf.contDiff i
    have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (g := gradient (globalObjective f)) fun z _ ↦
        ((hcont_g.differentiable (by norm_num)) z).hasGradientAt).mp hsum_sc
      (globalMinimizer f) (mem_univ _) xbar (mem_univ _)
    have hg0 : gradient (globalObjective f) (globalMinimizer f) = 0 := by
      rw [gradient_globalObjective hf, (globalMinimizer_spec hf).2]
    have hgx : gradient (globalObjective f) xbar = ∑ i : V, gradient (f i) xbar :=
      gradient_globalObjective hf xbar
    simpa [hgx, hg0, Finset.sum_sub_distrib, (globalMinimizer_spec hf).2] using hmono
  have hgrad_split : ∑ i : V, (gradient (f i) xbar - gradient (f i) (globalMinimizer f)) =
      ∑ i : V, s i - ∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar) := by
    have h0 := (globalMinimizer_spec hf).2
    calc ∑ i : V, (gradient (f i) xbar - gradient (f i) (globalMinimizer f))
          = ∑ i : V, gradient (f i) xbar - ∑ i : V, gradient (f i) (globalMinimizer f) :=
            Finset.sum_sub_distrib _ _
      _ = ∑ i : V, gradient (f i) xbar := by rw [h0, sub_zero]
      _ = ∑ i : V, gradient (f i) (x i) -
            ∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by abel
      _ = ∑ i : V, s i - ∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar) := by
          rw [hsum_eq]
  have hgrad_lip : ∀ i : V, ‖gradient (f i) (x i) - gradient (f i) xbar‖ ≤
      Γ_max * ‖x i - xbar‖ := fun i ↦ by
    have hsmooth := hasLipschitzGrad_of_hessian_bounds (hf.contDiff i) (hf.Gamma_pos i).le
      (fun z v ↦ (mul_nonneg (hf.gamma_pos i).le (sq_nonneg _)).trans (hf.hessian_ge i z v))
      fun z v ↦ hf.hessian_le i z v
    exact (hsmooth.2.2 (x i) xbar).trans (mul_le_mul_of_nonneg_right (hΓ_max i) (norm_nonneg _))
  have hxbar_norm_bound : (N * γ_min) * ‖xbar - globalMinimizer f‖ ≤
      ‖∑ i : V, s i‖ + Γ_max * ∑ i : V, ‖x i - xbar‖ := by
    have h1 : (N * γ_min) * ‖xbar - globalMinimizer f‖ ^ 2 ≤
        (‖∑ i : V, s i‖ + Γ_max * ∑ i : V, ‖x i - xbar‖) * ‖xbar - globalMinimizer f‖ := by
      rw [hgrad_split, inner_sub_left] at hgrad_diff_mono
      have hc1 : ⟪∑ i : V, s i, xbar - globalMinimizer f⟫_ℝ ≤
          ‖∑ i : V, s i‖ * ‖xbar - globalMinimizer f‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hc2 : -⟪∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar),
          xbar - globalMinimizer f⟫_ℝ ≤
          (Γ_max * ∑ i : V, ‖x i - xbar‖) * ‖xbar - globalMinimizer f‖ := by
        calc -⟪∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar),
              xbar - globalMinimizer f⟫_ℝ
              ≤ ‖∑ i : V, (gradient (f i) (x i) - gradient (f i) xbar)‖ *
                  ‖xbar - globalMinimizer f‖ :=
                (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
          _ ≤ (∑ i : V, ‖gradient (f i) (x i) - gradient (f i) xbar‖) *
                ‖xbar - globalMinimizer f‖ :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
          _ ≤ (∑ i : V, Γ_max * ‖x i - xbar‖) * ‖xbar - globalMinimizer f‖ :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hgrad_lip i) (norm_nonneg _)
          _ = (Γ_max * ∑ i : V, ‖x i - xbar‖) * ‖xbar - globalMinimizer f‖ := by
              rw [← Finset.mul_sum]
      linarith
    by_cases h0 : ‖xbar - globalMinimizer f‖ = 0
    · rw [h0, mul_zero]; positivity
    · have hpos : 0 < ‖xbar - globalMinimizer f‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hpos
  have hN_xbar_sq : N * ‖xbar - globalMinimizer f‖ ^ 2 ≤
      C₂ * ∑ i : V, ‖s i‖ ^ 2 + (C₁ - 1) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
    have hsq : (N * γ_min) ^ 2 * ‖xbar - globalMinimizer f‖ ^ 2 ≤
        (‖∑ i : V, s i‖ + Γ_max * ∑ i : V, ‖x i - xbar‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hN_pos.le hγ_pos.le) (norm_nonneg _))
        hxbar_norm_bound 2
    have hsplit_sq : (‖∑ i : V, s i‖ + Γ_max * ∑ i : V, ‖x i - xbar‖) ^ 2 ≤
        2 * ‖∑ i : V, s i‖ ^ 2 + 2 * (Γ_max * ∑ i : V, ‖x i - xbar‖) ^ 2 := by
      have := sq_nonneg (‖∑ i : V, s i‖ - Γ_max * ∑ i : V, ‖x i - xbar‖)
      linarith
    have hcs_s : ‖∑ i : V, s i‖ ^ 2 ≤ N * ∑ i : V, ‖s i‖ ^ 2 := by
      have htri := norm_sum_le (Finset.univ : Finset V) s
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun i ↦ ‖s i‖)
      simpa [N, Finset.card_univ] using (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    have hcs_x : (∑ i : V, ‖x i - xbar‖) ^ 2 ≤ N * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
      simpa [N, Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun i ↦ ‖x i - xbar‖)
    have hup : (N * γ_min) ^ 2 * ‖xbar - globalMinimizer f‖ ^ 2 ≤
        2 * N * ∑ i : V, ‖s i‖ ^ 2 + 2 * N * Γ_max ^ 2 * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
      calc (N * γ_min) ^ 2 * ‖xbar - globalMinimizer f‖ ^ 2
            ≤ 2 * ‖∑ i : V, s i‖ ^ 2 + 2 * (Γ_max * ∑ i : V, ‖x i - xbar‖) ^ 2 :=
              hsq.trans hsplit_sq
        _ = 2 * ‖∑ i : V, s i‖ ^ 2 + 2 * Γ_max ^ 2 * (∑ i : V, ‖x i - xbar‖) ^ 2 := by ring
        _ ≤ 2 * (N * ∑ i : V, ‖s i‖ ^ 2) + 2 * Γ_max ^ 2 * (N * ∑ i : V, ‖x i - xbar‖ ^ 2) := by
            gcongr
        _ = 2 * N * ∑ i : V, ‖s i‖ ^ 2 + 2 * N * Γ_max ^ 2 * ∑ i : V, ‖x i - xbar‖ ^ 2 := by ring
    have hmul_div := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ (N * γ_min ^ 2)⁻¹)
    have hl : (N * γ_min ^ 2)⁻¹ * ((N * γ_min) ^ 2 * ‖xbar - globalMinimizer f‖ ^ 2) =
        N * ‖xbar - globalMinimizer f‖ ^ 2 := by field_simp [hN_pos.ne', hγ_pos.ne']
    have hr : (N * γ_min ^ 2)⁻¹ *
        (2 * N * ∑ i : V, ‖s i‖ ^ 2 + 2 * N * Γ_max ^ 2 * ∑ i : V, ‖x i - xbar‖ ^ 2) =
        C₂ * ∑ i : V, ‖s i‖ ^ 2 + (C₁ - 1) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
      dsimp [C₁, C₂]; field_simp [hN_pos.ne', hγ_pos.ne']; ring
    rwa [hl, hr] at hmul_div
  have hsum_norm_pythag : ∑ i : V, ‖x i - globalMinimizer f‖ ^ 2 =
      ∑ i : V, ‖x i - xbar‖ ^ 2 + N * ‖xbar - globalMinimizer f‖ ^ 2 := by
    have hsum_cen : ∑ i : V, (x i - xbar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V)]
      simp only [xbar, N, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, sub_self]
    calc ∑ i : V, ‖x i - globalMinimizer f‖ ^ 2
          = ∑ i : V, ‖(x i - xbar) + (xbar - globalMinimizer f)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sub_add_sub_cancel]
      _ = ∑ i : V, (‖x i - xbar‖ ^ 2 + 2 * ⟪x i - xbar, xbar - globalMinimizer f⟫_ℝ +
            ‖xbar - globalMinimizer f‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_add_sq_real]
      _ = ∑ i : V, ‖x i - xbar‖ ^ 2 +
            2 * ⟪∑ i : V, (x i - xbar), xbar - globalMinimizer f⟫_ℝ +
            N * ‖xbar - globalMinimizer f‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, N]
      _ = ∑ i : V, ‖x i - xbar‖ ^ 2 + N * ‖xbar - globalMinimizer f‖ ^ 2 := by
            rw [hsum_cen, inner_zero_left, mul_zero, add_zero]
  have hx_norm_bound : ∑ i : V, ‖x i - globalMinimizer f‖ ^ 2 ≤
      C₁ * ∑ i : V, ‖x i - xbar‖ ^ 2 + C₂ * ∑ i : V, ‖s i‖ ^ 2 := by
    rw [hsum_norm_pythag]; linarith
  have hyoung_sum : -p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ ≤
      (p.κ₂ / (2 * eps)) * ∑ i : V, ‖s i‖ ^ 2 +
        (p.κ₂ * eps / 2) * ∑ i : V, ‖x i - globalMinimizer f‖ ^ 2 := by
    have hterm : ∀ i : V, -⟪s i, x i - globalMinimizer f⟫_ℝ ≤
        (1 / (2 * eps)) * ‖s i‖ ^ 2 + (eps / 2) * ‖x i - globalMinimizer f‖ ^ 2 := by
      intro i
      have h1 : -⟪s i, x i - globalMinimizer f⟫_ℝ ≤ ‖s i‖ * ‖x i - globalMinimizer f‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsq := sq_nonneg (‖s i‖ / Real.sqrt eps - Real.sqrt eps * ‖x i - globalMinimizer f‖)
      rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt heps.le] at hsq
      have hcross : 2 * (‖s i‖ / Real.sqrt eps) * (Real.sqrt eps * ‖x i - globalMinimizer f‖) =
          2 * (‖s i‖ * ‖x i - globalMinimizer f‖) := by
        have hs : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr heps).ne'
        field_simp [hs]
      nlinarith [show ‖s i‖ ^ 2 / eps = 2 * ((1 / (2 * eps)) * ‖s i‖ ^ 2) by ring]
    calc -p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ
          = p.κ₂ * ∑ i : V, (-⟪s i, x i - globalMinimizer f⟫_ℝ) := by
            rw [Finset.sum_neg_distrib]; ring
      _ ≤ p.κ₂ * ∑ i : V, ((1 / (2 * eps)) * ‖s i‖ ^ 2 +
            (eps / 2) * ‖x i - globalMinimizer f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) p.hκ₂.le
      _ = (p.κ₂ / (2 * eps)) * ∑ i : V, ‖s i‖ ^ 2 +
            (p.κ₂ * eps / 2) * ∑ i : V, ‖x i - globalMinimizer f‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hyoung_comb : -p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ ≤
      B_s * ∑ i : V, ‖s i‖ ^ 2 + (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hx_norm_bound
      (by have := p.hκ₂; positivity : 0 ≤ p.κ₂ * eps / 2)
    have hc1 : (p.κ₂ * eps / 2) * C₁ = p.c * lam₂ / 2 := by
      dsimp [eps]; field_simp [p.hκ₂.ne', hC₁.ne']
    have hc2 : (p.κ₂ / (2 * eps)) + (p.κ₂ * eps / 2) * C₂ = B_s := by dsimp [B_s]; ring
    have hcalc : (p.κ₂ / (2 * eps)) * ∑ i : V, ‖s i‖ ^ 2 +
        (p.κ₂ * eps / 2) * (C₁ * ∑ i : V, ‖x i - xbar‖ ^ 2 + C₂ * ∑ i : V, ‖s i‖ ^ 2) =
        B_s * ∑ i : V, ‖s i‖ ^ 2 + (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
      calc (p.κ₂ / (2 * eps)) * ∑ i : V, ‖s i‖ ^ 2 +
            (p.κ₂ * eps / 2) * (C₁ * ∑ i : V, ‖x i - xbar‖ ^ 2 + C₂ * ∑ i : V, ‖s i‖ ^ 2)
            = ((p.κ₂ / (2 * eps)) + (p.κ₂ * eps / 2) * C₂) * ∑ i : V, ‖s i‖ ^ 2 +
                ((p.κ₂ * eps / 2) * C₁) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by ring
        _ = B_s * ∑ i : V, ‖s i‖ ^ 2 + (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
            rw [hc1, hc2]
    linarith
  have hray : lam₂ * ∑ i : V, ‖x i - xbar‖ ^ 2 ≤ ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ :=
    secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le hG x
  have hdrift_lb : (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + ∑ i : V, ‖s i‖ ^ 2 ≤
      p.c * ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ +
        p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ + q * p.κ₂ * ∑ i : V, ‖s i‖ ^ 2 := by
    have hq_id : q * p.κ₂ = B_s + 1 := by dsimp [q]; field_simp [p.hκ₂.ne']
    have hc_lap : p.c * (lam₂ * ∑ i : V, ‖x i - xbar‖ ^ 2) ≤
        p.c * ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ :=
      mul_le_mul_of_nonneg_left hray p.hc.le
    rw [hq_id]; linarith
  have hV_ub : (q / 2) * ∑ i : V, ‖s i‖ ^ 2 + bregmanSum f (globalMinimizer f) x ≤
      (Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + D_s * ∑ i : V, ‖s i‖ ^ 2 := by
    have hb := bregmanSum_le_consensus_plus_sliding hf hΓ_max x s hsum_eq
    calc (q / 2) * ∑ i : V, ‖s i‖ ^ 2 + bregmanSum f (globalMinimizer f) x
          ≤ (q / 2) * ∑ i : V, ‖s i‖ ^ 2 +
              ((Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 +
                (1 / (2 * γ_min)) * ∑ i : V, ‖s i‖ ^ 2) := add_le_add le_rfl hb
      _ = (Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + D_s * ∑ i : V, ‖s i‖ ^ 2 := by
            dsimp [D_s]; ring
  have h1 : σ_S * (Γ_max / 2) ≤ p.c * lam₂ / 2 := by
    calc σ_S * (Γ_max / 2) ≤ ((p.c * lam₂) / Γ_max) * (Γ_max / 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = p.c * lam₂ / 2 := by field_simp [hΓ_pos.ne']
  have h2 : σ_S * D_s ≤ 1 := by
    calc σ_S * D_s ≤ (1 / D_s) * D_s := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_s.le
      _ = 1 := by field_simp [hD_s.ne']
  calc σ_S * ((q / 2) * ∑ i : V, ‖s i‖ ^ 2 + bregmanSum f (globalMinimizer f) x)
        ≤ σ_S * ((Γ_max / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + D_s * ∑ i : V, ‖s i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV_ub hσ_S.le
    _ = (σ_S * (Γ_max / 2)) * ∑ i : V, ‖x i - xbar‖ ^ 2 +
          (σ_S * D_s) * ∑ i : V, ‖s i‖ ^ 2 := by ring
    _ ≤ (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + 1 * ∑ i : V, ‖s i‖ ^ 2 := by gcongr
    _ = (p.c * lam₂ / 2) * ∑ i : V, ‖x i - xbar‖ ^ 2 + ∑ i : V, ‖s i‖ ^ 2 := by ring
    _ ≤ p.c * ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪s i, x i - globalMinimizer f⟫_ℝ +
          q * p.κ₂ * ∑ i : V, ‖s i‖ ^ 2 := hdrift_lb

/-- Joint Bregman-sliding Lyapunov convergence for SS-PTZGS: for any `SSPTZGSParams` (without
external parameter tuning restrictions and valid for both `N = 1` and `N ≥ 2`), there exist
`q > 0` and `α₂ > 0` such that `V_S(t) = (q / 2) ∑_i ‖s_i(t)‖² + bregmanSum f x^* (x t)`
satisfies `V_S(t) ≤ V_S(t₀) ϱ₁(t)^(-α₂)` on `[t₀, t₁)` and `V_S(t) = 0` on `[t₁, ∞)`. -/
theorem ssPTZGS_bregmanSlidingLyapunov_prescribedTimeStable {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) :
    ∃ q α₂ : ℝ, 0 < q ∧ 0 < α₂ ∧
      let V_S : ℝ → ℝ := fun t ↦
        (q / 2) * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2 +
          bregmanSum f (globalMinimizer f) (x t)
      (∀ t ∈ Ico p.t₀ p.t₁,
        V_S t ≤ V_S p.t₀ * (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-α₂)) ∧
      (∀ t ∈ Ici p.t₁, V_S t = 0) ∧
      IsPrescribedTimeStable p.t₀ p.T₁ V_S := by
  have hbreg_cont : ContinuousOn (fun t ↦ bregmanSum f (globalMinimizer f) (x t)) (Ici p.t₀) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hfi : ContinuousOn (fun t ↦ f i (x t i)) (Ici p.t₀) :=
      ((hf.contDiff i).continuous).comp_continuousOn (htraj.1 i)
    have hgi : ContinuousOn (fun t ↦ gradient (f i) (x t i)) (Ici p.t₀) :=
      ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn (htraj.1 i)
    exact (continuousOn_const.sub hfi).sub (hgi.inner (continuousOn_const.sub (htraj.1 i)))
  have hs_cont_sq : ContinuousOn
      (fun t ↦ ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2) (Ici p.t₀) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_ssPTZGSSlidingSurface hf htraj i).norm).pow 2
  have hdrift : ∃ q σ_S : ℝ, 0 < q ∧ 0 < σ_S ∧ ∀ t ∈ Ici p.t₀,
      σ_S * ((q / 2) * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2 +
          bregmanSum f (globalMinimizer f) (x t)) ≤
        p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪ssPTZGSSlidingSurface A f p x t i, x t i - globalMinimizer f⟫_ℝ +
          q * p.κ₂ * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2 := by
    by_cases hsub : Subsingleton V
    · obtain ⟨q, σ₁, hq, hσ₁, hbd⟩ := ssPTZGS_drift_bound_subsingleton hG hf p
      refine ⟨q, σ₁, hq, hσ₁, fun t _ ↦ hbd (x t) (ssPTZGSSlidingSurface A f p x t) fun j ↦ ?_⟩
      have hint0 : ∫ τ in (0 : ℝ)..t,
          prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) j = 0 := by
        have h0 : ∀ τ, prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ •
            weightedVecLap A (x τ) j = 0 := fun τ ↦ by
          simp [weightedVecLap_apply, Subsingleton.elim _ j]
        simp_rw [h0, intervalIntegral.integral_zero]
      change (p.c * p.κ₁) • (∫ τ in (0 : ℝ)..t,
          prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) j) +
        gradient (f j) (x t j) = gradient (f j) (x t j)
      rw [hint0, smul_zero, zero_add]
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨q, σ_S, hq, hσ_S, hbd⟩ := ssPTZGS_drift_bound_nontrivial hG hf p
      exact ⟨q, σ_S, hq, hσ_S, fun t ht ↦ hbd (x t) (ssPTZGSSlidingSurface A f p x t)
        (ssPTZGS_sum_slidingSurface_eq_sum_gradient hG f p htraj ht)⟩
  obtain ⟨q, σ_S, hq_pos, hσ_S, hcore_all⟩ := hdrift
  let α₂ : ℝ := p.κ₁ * σ_S
  have hα₂ : 0 < α₂ := mul_pos p.hκ₁ hσ_S
  refine ⟨q, α₂, hq_pos, hα₂, ?_⟩
  dsimp only
  let V_S : ℝ → ℝ := fun t ↦
    (q / 2) * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2 +
      bregmanSum f (globalMinimizer f) (x t)
  have hV_cont : ContinuousOn V_S (Ici p.t₀) :=
    (continuousOn_const.mul hs_cont_sq).add hbreg_cont
  have hV_nn : ∀ t ∈ Ici p.t₀, 0 ≤ V_S t := fun t _ ↦ by
    dsimp [V_S]
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (bregmanSum_nonneg hf _ _)
  let V_S' : ℝ → ℝ := fun t ↦
    -(p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) *
      (p.c * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
        p.κ₂ * ∑ i : V, ⟪ssPTZGSSlidingSurface A f p x t i, x t i - globalMinimizer f⟫_ℝ +
        q * p.κ₂ * ∑ i : V, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2)
  have hV_deriv : ∀ t ∈ Ici p.t₀, HasDerivWithinAt V_S (V_S' t) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_ssPTZGS_lyapunov hG hf htraj q ht
  have hV_le : ∀ t ∈ Ici p.t₀,
      V_S' t ≤ -α₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t * V_S t := fun t ht ↦ by
    have hrate_nn : 0 ≤ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t :=
      prescribedTimeLogRate_nonneg p.hh₁.le t
    have hmul := mul_le_mul_of_nonneg_left (hcore_all t ht) (mul_nonneg p.hκ₁.le hrate_nn)
    have hneg := neg_le_neg hmul
    calc V_S' t = -(p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t *
          (p.c * ∑ i, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ +
            p.κ₂ * ∑ i, ⟪ssPTZGSSlidingSurface A f p x t i, x t i - globalMinimizer f⟫_ℝ +
            q * p.κ₂ * ∑ i, ‖ssPTZGSSlidingSurface A f p x t i‖ ^ 2)) := by
          dsimp [V_S']; ring
      _ ≤ -(p.κ₁ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t * (σ_S * V_S t)) := hneg
      _ = -α₂ * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t * V_S t := by dsimp [α₂]; ring
  obtain ⟨hdecay, hstab⟩ := prescribedTimeStable_of_deriv_le_scale' p.hT₁ p.hh₁ hα₂ hV_cont hV_nn
    hV_deriv hV_le
  exact ⟨hdecay, hstab.2, hstab⟩

/-- Single-stage prescribed-time convergence of SS-PTZGS: along any trajectory from any
initial state `x₀`, every agent's state `x_i(t)` converges to `globalMinimizer f` as
`t → (t₀ + T₁)⁻` and satisfies `x_i(t) = globalMinimizer f` for all `t ≥ t₀ + T₁`. -/
theorem ssPTZGS_prescribedTime_convergence {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : SSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsSSPTZGSTrajectory A f p x₀ x) (i : V) :
    Tendsto (fun t ↦ x t i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) ∧
      ∀ t ∈ Ici p.t₁, x t i = globalMinimizer f := by
  have : Nonempty V := hG.nonempty
  obtain ⟨q, _, hq, _, _, hzero, hstab⟩ :=
    ssPTZGS_bregmanSlidingLyapunov_prescribedTimeStable hG hf htraj
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ j : V, γ_min ≤ γ j := fun j ↦ Finset.inf'_le γ (Finset.mem_univ j)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hf.gamma_pos j
  have hnorm_le : ∀ t : ℝ, ‖x t i - globalMinimizer f‖ ^ 2 ≤
      (2 / γ_min) * ((q / 2) * ∑ j : V, ‖ssPTZGSSlidingSurface A f p x t j‖ ^ 2 +
        bregmanSum f (globalMinimizer f) (x t)) := fun t ↦ by
    have hlow := bregmanSum_ge hf hγ_min (globalMinimizer f) (x t)
    have hsingle : ‖x t i - globalMinimizer f‖ ^ 2 ≤
        ∑ j : V, ‖x t j - globalMinimizer f‖ ^ 2 :=
      Finset.single_le_sum (fun (j : V) _ ↦ sq_nonneg ‖x t j - globalMinimizer f‖)
        (Finset.mem_univ i)
    have hlow' : (γ_min / 2) * ‖x t i - globalMinimizer f‖ ^ 2 ≤
        bregmanSum f (globalMinimizer f) (x t) :=
      (mul_le_mul_of_nonneg_left hsingle (div_nonneg hγ_pos.le zero_le_two)).trans hlow
    have hS_nn : 0 ≤ (q / 2) * ∑ j : V, ‖ssPTZGSSlidingSurface A f p x t j‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ‖x t i - globalMinimizer f‖ ^ 2
          = (2 / γ_min) * ((γ_min / 2) * ‖x t i - globalMinimizer f‖ ^ 2) := by
            field_simp [hγ_pos.ne']
      _ ≤ (2 / γ_min) * ((q / 2) * ∑ j : V, ‖ssPTZGSSlidingSurface A f p x t j‖ ^ 2 +
            bregmanSum f (globalMinimizer f) (x t)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlim_sq : Tendsto (fun t ↦ ‖x t i - globalMinimizer f‖ ^ 2) (𝓝[<] p.t₁) (𝓝 0) := by
    have hup : Tendsto (fun t ↦ (2 / γ_min) *
        ((q / 2) * ∑ j : V, ‖ssPTZGSSlidingSurface A f p x t j‖ ^ 2 +
          bregmanSum f (globalMinimizer f) (x t))) (𝓝[<] p.t₁) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦
          (q / 2) * ∑ j : V, ‖ssPTZGSSlidingSurface A f p x t j‖ ^ 2 +
            bregmanSum f (globalMinimizer f) (x t)) (𝓝[<] p.t₁) (𝓝 0) := by
        simpa [SSPTZGSParams.t₁] using hstab.1
      simpa using h1.const_mul (2 / γ_min)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ sq_nonneg _) hnorm_le
  have hlim_norm : Tendsto (fun t ↦ ‖x t i - globalMinimizer f‖) (𝓝[<] p.t₁) (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t i - globalMinimizer f‖ ^ 2))
        (𝓝[<] p.t₁) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hlim : Tendsto (fun t ↦ x t i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm
  have hconst : ∀ t ∈ Ici p.t₁, x t i = globalMinimizer f := fun t ht ↦ by
    have h0 := hnorm_le t
    have hz := hzero t ht
    dsimp only at hz
    rw [hz, mul_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  exact ⟨hlim, hconst⟩

end Theorem2Analysis

end SSPTZGSAlgorithm

end Papers.arxiv_2310_18915
