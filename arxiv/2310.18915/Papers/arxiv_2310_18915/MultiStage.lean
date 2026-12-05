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
public import Papers.arxiv_2310_18915.PrescribedTime

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Stage Prescribed-Time Zero-Gradient-Sum Optimization (`MS-PTZGS`)

This module formalizes Subsections III-A, III-B, and III-C (`\eqref{MSmodel}`–`\eqref{ZGScon}`,
`\eqref{al1}`) of Zhou, Wei, Cao, and Liu,
"Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms. Global trajectory existence from arbitrary
initial states (`exists_msPTZGSTrajectory`) is proved in
`Papers.arxiv_2310_18915.MultiStageExistence`.

## Main declarations

- **Multi/Single-stage and ZGS structural frameworks (Subsections III-A and III-B)**:
  - `MultiStageProtocol`, `SingleStageProtocol`, `ZGSProtocol`, `SatisfiesZGSInitialCondition`,
    `SatisfiesZGSInvarianceCondition`, `ZGSProtocol.sum_gradient_invariant`.
- **MS-PTZGS algorithm (`\eqref{al1}`) & trajectory predicate**:
  - `MSPTZGSParams` (parameters `t₀ ≥ 0`, `T₁, T₂, h₁, h₂, c, κ₁, κ₂ > 0`).
  - `msPTZGSSlidingSurface`, `msPTZGSPhiRHS`, `msPTZGSStateRHS`, `IsMSPTZGSTrajectory`.
  - `msPTZGSMultiStageProtocol`, `hasDerivWithinAt_msPTZGSMultiStageProtocol`,
    `msPTZGSStage2ZGSProtocol`, `satisfiesZGSInvarianceCondition_msPTZGSStage2ZGSProtocol`,
    `msPTZGS_stage2_zgs_trajectory`.
- **Theorem 1 (`\label{thm1}`, prescribed-time convergence of MS-PTZGS)**:
  - `msPTZGS_sliding_surface_prescribedTimeStable`: stage 1 drives `s_i(t) → 0` as `t → t₁⁻` and
    `s_i(t) = 0` for all `t ≥ t₁ = t₀ + T₁`.
  - `msPTZGS_sum_phi_eq_zero`: `∑ i, φ_i(t) = 0` for all `t ≥ t₀`.
  - `msPTZGS_sum_gradient_eq_zero_of_ge`: `∑ i, ∇ f_i(x_i(t)) = 0` for all `t ≥ t₀ + T₁`.
  - `msPTZGS_bregmanSum_prescribedTimeStable` and `msPTZGS_prescribedTime_convergence`
    (Theorem 1): for arbitrary `x₀`, `x_i(t) → globalMinimizer f` as
    `t → (t₀ + T₁ + T₂)⁻` and `x_i(t) = globalMinimizer f` for all `t ≥ t₀ + T₁ + T₂`.

## Source correspondence

- Subsection III-A (`\eqref{MSmodel}`, `\eqref{SSmodel}`): `MultiStageProtocol`,
  `SingleStageProtocol`, `SingleStageProtocol.toMultiStage`, `msPTZGSMultiStageProtocol`,
  `hasDerivWithinAt_msPTZGSMultiStageProtocol`.
- Subsection III-B (`\eqref{MSmodel-ZGS}`, `\eqref{ZGS}`, `\eqref{ZGScon1}`, `\eqref{ZGScon2}`):
  `ZGSProtocol`, `SatisfiesZGSInitialCondition`, `SatisfiesZGSInvarianceCondition`,
  `ZGSProtocol.sum_gradient_invariant`.
- Subsection III-C (`\eqref{al1}`, `\eqref{al2-1}`): `IsMSPTZGSTrajectory`,
  `msPTZGSStage2ZGSProtocol`, `msPTZGS_stage2_zgs_trajectory`,
  `msPTZGS_sliding_surface_prescribedTimeStable`, `msPTZGS_sum_phi_eq_zero`,
  `msPTZGS_sum_gradient_eq_zero_of_ge`, `msPTZGS_bregmanSum_prescribedTimeStable`,
  `msPTZGS_prescribedTime_convergence`.

## Formalization Notes

- In `\eqref{eq8}` (line 368), the source prints `c κ₁ (ϱ₂'(t)/ϱ₂(t))` in the intermediate
  algebraic expansion of `s_iᵀ \dot{s}_i` instead of `c κ₂ (ϱ₂'(t)/ϱ₂(t))` matching `\eqref{al1-2}`
  and line 371.
- In Theorem 1 (lines 435–447), the Rayleigh-quotient bound `\eqref{eq14}` divides by `λ₂(L)`,
  which requires `N ≥ 2` (`[Nontrivial V]`); for `N = 1` (`Subsingleton V`), `x_i - x̄ = 0`
  identically, so Theorem 1 itself holds unconditionally for every `[Fintype V] [Nonempty V]`.
- At line 451, the source writes `V_M(t) ≤ V_M(t₀) ϱ₂^{-α₁}(t)` instead of `V_M(t₁) ϱ₂^{-α₁}(t)`
  over `[t₁, t₁ + T₂)`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section StageFrameworks

variable {V : Type*} {n : ℕ}

/-- Structural representation of a `k`-stage prescribed-time protocol. -/
@[ext]
structure MultiStageProtocol (k : ℕ) (State : Type*) where
  /-- Stage start times. -/
  tStart : Fin k → ℝ
  /-- Stage durations. -/
  duration : Fin k → ℝ
  /-- Stage scaling exponents. -/
  scaleExp : Fin k → ℝ
  /-- Stage vector fields. -/
  stageField : Fin k → ℝ → State → State

/-- Structural representation of a single-stage prescribed-time protocol. -/
@[ext]
structure SingleStageProtocol (State : Type*) where
  /-- Protocol start time. -/
  t₀ : ℝ
  /-- Prescribed convergence duration. -/
  duration : ℝ
  /-- Time-scaling exponent. -/
  scaleExp : ℝ
  /-- Time-varying protocol vector field. -/
  field : ℝ → State → State

/-- Conversion from `SingleStageProtocol` to a `1`-stage `MultiStageProtocol`. -/
def SingleStageProtocol.toMultiStage {State : Type*} (P : SingleStageProtocol State) :
    MultiStageProtocol 1 State where
  tStart _ := P.t₀
  duration _ := P.duration
  scaleExp _ := P.scaleExp
  stageField _ := P.field

/-- Distributed continuous-time zero-gradient-sum dynamic protocol. -/
@[ext]
structure ZGSProtocol (V : Type*) (n : ℕ) where
  /-- Local update vector field for each agent. -/
  localField : V → ℝ → (V → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)

/-- Zero-gradient-sum initial condition: `∑_{i ∈ V} ∇ f_i(x_i(t₀)) = 0`. -/
def SatisfiesZGSInitialCondition [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∑ i : V, gradient (f i) (x₀ i) = 0

/-- Definitional unfolding of `SatisfiesZGSInitialCondition`. -/
lemma satisfiesZGSInitialCondition_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) :
    SatisfiesZGSInitialCondition f x₀ = (∑ i : V, gradient (f i) (x₀ i) = 0) := rfl

/-- Zero-gradient-sum Hessian invariance condition:
`∑_{i ∈ V} ∇² f_i(x_i) φ_i(t, x) = 0` for all `t ≥ t₀` and `x`. -/
def SatisfiesZGSInvarianceCondition [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ZGSProtocol V n) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, ∀ x : V → EuclideanSpace ℝ (Fin n),
    ∑ i : V, TauCeti.hessianOperator (f i) (x i) (P.localField i t x) = 0

/-- Definitional unfolding of `SatisfiesZGSInvarianceCondition`. -/
lemma satisfiesZGSInvarianceCondition_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ZGSProtocol V n) (t₀ : ℝ) :
    SatisfiesZGSInvarianceCondition f P t₀ =
      (∀ t ≥ t₀, ∀ x : V → EuclideanSpace ℝ (Fin n),
        ∑ i : V, TauCeti.hessianOperator (f i) (x i) (P.localField i t x) = 0) := rfl

/-- Fundamental ZGS invariant: any differentiable trajectory solving `x'_i(t) = φ_i(t, x(t))` on
`[t₀, ∞)` under the initial and Hessian invariance conditions preserves
`∑_{i ∈ V} ∇ f_i(x_i(t)) = 0` for all `t ≥ t₀`. -/
theorem ZGSProtocol.sum_gradient_invariant [Fintype V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    {P : ZGSProtocol V n} {t₀ : ℝ} (hinv : SatisfiesZGSInvarianceCondition f P t₀)
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (hinit : SatisfiesZGSInitialCondition f (x t₀))
    (hcont : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici t₀))
    (hode : ∀ t ∈ Ici t₀, ∀ i,
      HasDerivWithinAt (fun s ↦ x s i) (P.localField i t (x t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ∑ i : V, gradient (f i) (x t i) = 0 := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ ∑ i : V, gradient (f i) (x s i)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((hf i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn (hcont i)).mono
      Icc_subset_Ici_self
  have hg_deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt g 0 (Ici s) s := fun s hs ↦ by
    have hsum : HasDerivWithinAt g
        (∑ i : V, TauCeti.hessianOperator (f i) (x s i) (P.localField i s (x s))) (Ici s) s := by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
      exact ((hf i).contDiffAt (x := x s i)).hasFDerivAt_gradient.comp_hasDerivWithinAt_of_eq
        s (hode s hs.1 i) rfl
    rwa [hinv s hs.1 (x s)] at hsum
  exact (constant_of_has_deriv_right_zero hg_cont hg_deriv t ⟨ht, le_rfl⟩).trans hinit

end StageFrameworks

section MSPTZGSAlgorithm

variable {V : Type*} {n : ℕ}

/-- Parameter record for multi-stage prescribed-time ZGS (`MS-PTZGS`): `0 ≤ t₀` and
`0 < T₁, T₂, h₁, h₂, c, κ₁, κ₂`. -/
@[ext]
structure MSPTZGSParams where
  /-- Initial instant `t₀ ≥ 0`. -/
  t₀ : ℝ
  /-- Stage-one duration `T₁ > 0`. -/
  T₁ : ℝ
  /-- Stage-two duration `T₂ > 0`. -/
  T₂ : ℝ
  /-- Stage-one time-scaling exponent `h₁ > 0`. -/
  h₁ : ℝ
  /-- Stage-two time-scaling exponent `h₂ > 0`. -/
  h₂ : ℝ
  /-- Consensus gain `c > 0`. -/
  c : ℝ
  /-- Stage-one convergence gain `κ₁ > 0`. -/
  κ₁ : ℝ
  /-- Stage-two convergence gain `κ₂ > 0`. -/
  κ₂ : ℝ
  ht₀ : 0 ≤ t₀
  hT₁ : 0 < T₁
  hT₂ : 0 < T₂
  hh₁ : 0 < h₁
  hh₂ : 0 < h₂
  hc : 0 < c
  hκ₁ : 0 < κ₁
  hκ₂ : 0 < κ₂

/-- Stage-one terminal instant `t₁ = t₀ + T₁`. -/
def MSPTZGSParams.t₁ (p : MSPTZGSParams) : ℝ := p.t₀ + p.T₁

/-- Definitional unfolding of `MSPTZGSParams.t₁`. -/
lemma MSPTZGSParams.t₁_def (p : MSPTZGSParams) : p.t₁ = p.t₀ + p.T₁ := rfl

/-- Total prescribed convergence deadline `t₂ = t₀ + T₁ + T₂`. -/
def MSPTZGSParams.t₂ (p : MSPTZGSParams) : ℝ := p.t₀ + p.T₁ + p.T₂

/-- Definitional unfolding of `MSPTZGSParams.t₂`. -/
lemma MSPTZGSParams.t₂_def (p : MSPTZGSParams) : p.t₂ = p.t₀ + p.T₁ + p.T₂ := rfl

lemma MSPTZGSParams.t₀_lt_t₁ (p : MSPTZGSParams) : p.t₀ < p.t₁ := by
  rw [MSPTZGSParams.t₁_def]; linarith [p.hT₁]

lemma MSPTZGSParams.t₁_lt_t₂ (p : MSPTZGSParams) : p.t₁ < p.t₂ := by
  rw [MSPTZGSParams.t₁_def, MSPTZGSParams.t₂_def]; linarith [p.hT₂]

lemma MSPTZGSParams.t₀_lt_t₂ (p : MSPTZGSParams) : p.t₀ < p.t₂ :=
  p.t₀_lt_t₁.trans p.t₁_lt_t₂

/-- Distributed integral sliding manifold `s_i(t) = ∇ f_i(x_i(t)) + c φ_i(t)` for
multi-stage PTZGS. -/
noncomputable def msPTZGSSlidingSurface (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) (i : V) : EuclideanSpace ℝ (Fin n) :=
  gradient (f i) (x i) + c • φ i

/-- Definitional unfolding of `msPTZGSSlidingSurface`. -/
lemma msPTZGSSlidingSurface_def (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    msPTZGSSlidingSurface f c x φ i = gradient (f i) (x i) + c • φ i := rfl

/-- Evaluation lemma for `msPTZGSSlidingSurface`. -/
@[simp, grind =]
lemma msPTZGSSlidingSurface_apply (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    msPTZGSSlidingSurface f c x φ i = gradient (f i) (x i) + c • φ i := rfl

/-- Auxiliary state right-hand side
`\dot{φ}_i(t) = κ₂ (ϱ₂'(t)/ϱ₂(t)) ∑_j a_{ij}(x_i(t) - x_j(t))`. -/
noncomputable def msPTZGSPhiRHS [Fintype V] (A : Matrix V V ℝ) (p : MSPTZGSParams)
    (t : ℝ) (x : V → EuclideanSpace ℝ (Fin n)) (i : V) : EuclideanSpace ℝ (Fin n) :=
  (p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i

/-- Definitional unfolding of `msPTZGSPhiRHS`. -/
lemma msPTZGSPhiRHS_def [Fintype V] (A : Matrix V V ℝ) (p : MSPTZGSParams)
    (t : ℝ) (x : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    msPTZGSPhiRHS A p t x i =
      (p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i := rfl

/-- State vector field right-hand side `\dot{x}_i(t)` for multi-stage PTZGS. -/
noncomputable def msPTZGSStateRHS [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) (t : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) (i : V) : EuclideanSpace ℝ (Fin n) :=
  hessianInv (f i) (x i)
    (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • msPTZGSSlidingSurface f p.c x φ i) -
      (p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i)

/-- Definitional unfolding of `msPTZGSStateRHS`. -/
lemma msPTZGSStateRHS_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) (t : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    msPTZGSStateRHS A f p t x φ i = hessianInv (f i) (x i)
      (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • msPTZGSSlidingSurface f p.c x φ i) -
        (p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i) := rfl

/-- Trajectory predicate for multi-stage PTZGS: `(x, φ)` is continuous on `[t₀, ∞)`, starts
at `x t₀ = x₀` and `φ t₀ = 0`, and satisfies the coupled right-hand ODEs on `[t₀, ∞)`. -/
def IsMSPTZGSTrajectory [Fintype V] (A : Matrix V V ℝ) (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : MSPTZGSParams) (x₀ : V → EuclideanSpace ℝ (Fin n))
    (x φ : ℝ → V → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀)) ∧
  (∀ i, ContinuousOn (fun t ↦ φ t i) (Ici p.t₀)) ∧
  x p.t₀ = x₀ ∧
  φ p.t₀ = 0 ∧
  (∀ t ∈ Ici p.t₀, ∀ i,
    HasDerivWithinAt (fun r ↦ x r i) (msPTZGSStateRHS A f p t (x t) (φ t) i) (Ici t) t) ∧
  (∀ t ∈ Ici p.t₀, ∀ i,
    HasDerivWithinAt (fun r ↦ φ r i) (msPTZGSPhiRHS A p t (x t) i) (Ici t) t)

/-- Definitional unfolding of `IsMSPTZGSTrajectory`. -/
lemma isMSPTZGSTrajectory_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) (x φ : ℝ → V → EuclideanSpace ℝ (Fin n)) :
    IsMSPTZGSTrajectory A f p x₀ x φ =
      ((∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀)) ∧
      (∀ i, ContinuousOn (fun t ↦ φ t i) (Ici p.t₀)) ∧
      x p.t₀ = x₀ ∧
      φ p.t₀ = 0 ∧
      (∀ t ∈ Ici p.t₀, ∀ i,
        HasDerivWithinAt (fun r ↦ x r i) (msPTZGSStateRHS A f p t (x t) (φ t) i) (Ici t) t) ∧
      (∀ t ∈ Ici p.t₀, ∀ i,
        HasDerivWithinAt (fun r ↦ φ r i) (msPTZGSPhiRHS A p t (x t) i) (Ici t) t)) := rfl

/-- Representation of MS-PTZGS as a `2`-stage `MultiStageProtocol` on the joint state `(x, φ)`
with stage starts `(t₀, t₁)`, durations `(T₁, T₂)`, and exponents `(h₁, h₂)`. -/
noncomputable def msPTZGSMultiStageProtocol [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) :
    MultiStageProtocol 2 ((V → EuclideanSpace ℝ (Fin n)) × (V → EuclideanSpace ℝ (Fin n))) where
  tStart j := if j = 0 then p.t₀ else p.t₁
  duration j := if j = 0 then p.T₁ else p.T₂
  scaleExp j := if j = 0 then p.h₁ else p.h₂
  stageField j t state :=
    if j = 0 then
      (fun i ↦ hessianInv (f i) (state.1 i)
        (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
          msPTZGSSlidingSurface f p.c state.1 state.2 i)), 0)
    else
      (msPTZGSStateRHS A f p t state.1 state.2, msPTZGSPhiRHS A p t state.1)

/-- Definitional unfolding of `msPTZGSMultiStageProtocol`. -/
lemma msPTZGSMultiStageProtocol_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) :
    msPTZGSMultiStageProtocol A f p =
      { tStart := fun j ↦ if j = 0 then p.t₀ else p.t₁
        duration := fun j ↦ if j = 0 then p.T₁ else p.T₂
        scaleExp := fun j ↦ if j = 0 then p.h₁ else p.h₂
        stageField := fun j t state ↦
          if j = 0 then
            (fun i ↦ hessianInv (f i) (state.1 i)
              (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
                msPTZGSSlidingSurface f p.c state.1 state.2 i)), 0)
          else
            (msPTZGSStateRHS A f p t state.1 state.2, msPTZGSPhiRHS A p t state.1) } := rfl

/-- On the stage-one interval `[t₀, t₁)`, the full MS-PTZGS right-hand side equals stage `0` of
`msPTZGSMultiStageProtocol`. -/
theorem msPTZGSMultiStageProtocol_stage0_eq [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) {t : ℝ} (ht : t ∈ Ico p.t₀ p.t₁)
    (x φ : V → EuclideanSpace ℝ (Fin n)) :
    (msPTZGSStateRHS A f p t x φ, msPTZGSPhiRHS A p t x) =
      (msPTZGSMultiStageProtocol A f p).stageField 0 t (x, φ) := by
  have hnot : t ∉ Ico p.t₁ (p.t₁ + p.T₂) := fun hmem ↦ (not_le_of_gt ht.2) hmem.1
  have hrate : prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t = 0 :=
    prescribedTimeLogRate_apply_of_notMem hnot
  ext i k
  · simp [msPTZGSMultiStageProtocol, msPTZGSStateRHS_def, hrate]
  · simp [msPTZGSMultiStageProtocol, msPTZGSPhiRHS_def, hrate]

/-- For every `t`, the full MS-PTZGS right-hand side equals stage `1` of
`msPTZGSMultiStageProtocol`. -/
@[simp, grind =]
theorem msPTZGSMultiStageProtocol_stage1_eq [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) (t : ℝ)
    (x φ : V → EuclideanSpace ℝ (Fin n)) :
    (msPTZGSStateRHS A f p t x φ, msPTZGSPhiRHS A p t x) =
      (msPTZGSMultiStageProtocol A f p).stageField 1 t (x, φ) := by
  simp [msPTZGSMultiStageProtocol]

/-- Along an MS-PTZGS trajectory, the joint curve `t ↦ (x t, φ t)` satisfies Stage `0` of
`msPTZGSMultiStageProtocol` on `[t₀, t₁)` and Stage `1` on `[t₀, ∞)`. -/
theorem hasDerivWithinAt_msPTZGSMultiStageProtocol [Fintype V] {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) :
    (∀ t ∈ Ico p.t₀ p.t₁,
      HasDerivWithinAt (fun r ↦ (x r, φ r))
        ((msPTZGSMultiStageProtocol A f p).stageField 0 t (x t, φ t)) (Ici t) t) ∧
    (∀ t ∈ Ici p.t₀,
      HasDerivWithinAt (fun r ↦ (x r, φ r))
        ((msPTZGSMultiStageProtocol A f p).stageField 1 t (x t, φ t)) (Ici t) t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← msPTZGSMultiStageProtocol_stage0_eq A f p ht]
    exact (hasDerivWithinAt_pi.mpr fun i ↦ htraj.2.2.2.2.1 t ht.1 i).prodMk
      (hasDerivWithinAt_pi.mpr fun i ↦ htraj.2.2.2.2.2 t ht.1 i)
  · rw [← msPTZGSMultiStageProtocol_stage1_eq A f p t]
    exact (hasDerivWithinAt_pi.mpr fun i ↦ htraj.2.2.2.2.1 t ht i).prodMk
      (hasDerivWithinAt_pi.mpr fun i ↦ htraj.2.2.2.2.2 t ht i)

/-- Stage-two reduced ZGS protocol governing `x(t)` on `[t₁, ∞)` once the sliding manifold
reaches `s_i ≡ 0`. -/
noncomputable def msPTZGSStage2ZGSProtocol [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) : ZGSProtocol V n where
  localField i t x :=
    hessianInv (f i) (x i)
      (-((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i))

/-- Definitional unfolding of `msPTZGSStage2ZGSProtocol`. -/
lemma msPTZGSStage2ZGSProtocol_def [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) :
    msPTZGSStage2ZGSProtocol A f p =
      { localField := fun i t x ↦
          hessianInv (f i) (x i)
            (-((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) •
              weightedVecLap A x i)) } := rfl

/-- Evaluation lemma for `msPTZGSStage2ZGSProtocol`. -/
@[simp, grind =]
lemma msPTZGSStage2ZGSProtocol_localField [Fintype V] (A : Matrix V V ℝ)
    (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (p : MSPTZGSParams) (i : V) (t : ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    (msPTZGSStage2ZGSProtocol A f p).localField i t x =
      hessianInv (f i) (x i)
        (-((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) •
          weightedVecLap A x i)) := rfl

/-- `msPTZGSStage2ZGSProtocol` satisfies `SatisfiesZGSInvarianceCondition` on `[t₁, ∞)` under
`IsConnectedUndirectedGraph` and `LocalObjectiveAssumptions`. -/
theorem satisfiesZGSInvarianceCondition_msPTZGSStage2ZGSProtocol [Fintype V]
    {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : MSPTZGSParams) :
    SatisfiesZGSInvarianceCondition f (msPTZGSStage2ZGSProtocol A f p) p.t₁ := by
  intro t _ x
  have hterm : ∀ i : V,
      TauCeti.hessianOperator (f i) (x i)
          ((msPTZGSStage2ZGSProtocol A f p).localField i t x) =
        -((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A x i) :=
    fun i ↦ hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x i)) _
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum,
    sum_weightedVecLap_eq_zero hG.isWeightBalanced, smul_zero, neg_zero]

section Theorem1Analysis

variable [Fintype V]

/-- Right-hand derivative of the sliding manifold `s_i(t)` along an MS-PTZGS trajectory:
`s'_i(t) = -(κ₁ + r₁(t)) s_i(t)`. -/
theorem hasDerivWithinAt_msPTZGSSlidingSurface {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) {t : ℝ} (ht : t ∈ Ici p.t₀) (i : V) :
    HasDerivWithinAt (fun r ↦ msPTZGSSlidingSurface f p.c (x r) (φ r) i)
      (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        msPTZGSSlidingSurface f p.c (x t) (φ t) i)) (Ici t) t := by
  have hx := htraj.2.2.2.2.1 t ht i
  have hφ := htraj.2.2.2.2.2 t ht i
  have hgrad : HasDerivWithinAt (fun r ↦ gradient (f i) (x r i))
      (TauCeti.hessianOperator (f i) (x t i) (msPTZGSStateRHS A f p t (x t) (φ t) i)) (Ici t) t :=
    ((hf.contDiff i).contDiffAt (x := x t i)).hasFDerivAt_gradient.comp_hasDerivWithinAt_of_eq
      t hx rfl
  have hcancel : TauCeti.hessianOperator (f i) (x t i) (msPTZGSStateRHS A f p t (x t) (φ t) i) =
      -((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
        msPTZGSSlidingSurface f p.c (x t) (φ t) i) -
      (p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A (x t) i := by
    rw [msPTZGSStateRHS_def]
    exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x t i)) _
  refine (hgrad.add (hφ.const_smul p.c)).congr_deriv ?_
  rw [hcancel, msPTZGSPhiRHS_def, smul_smul, sub_eq_add_neg, add_assoc]
  have hzero : -((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A (x t) i) +
      (p.c * (p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t)) • weightedVecLap A (x t) i = 0 := by
    rw [mul_assoc, neg_add_cancel]
  rw [hzero, add_zero]

/-- Stage-one prescribed-time sliding convergence: along any MS-PTZGS trajectory,
`(1/2) ‖s_i(t)‖²` decays on `[t₀, t₁)` and vanishes identically for `t ≥ t₁ = t₀ + T₁`. -/
theorem msPTZGS_sliding_surface_prescribedTimeStable {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) (i : V) :
    (∀ t ∈ Ico p.t₀ p.t₁,
      (1 / 2 : ℝ) * ‖msPTZGSSlidingSurface f p.c (x t) (φ t) i‖ ^ 2 =
        (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-2 : ℝ) *
          Real.exp (-(2 * p.κ₁) * (t - p.t₀)) * ((1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2)) ∧
      (∀ t ∈ Ici p.t₁, msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0) ∧
      Tendsto (fun t ↦ msPTZGSSlidingSurface f p.c (x t) (φ t) i) (𝓝[<] p.t₁) (𝓝 0) := by
  let s : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ msPTZGSSlidingSurface f p.c (x t) (φ t) i
  let W : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖s t‖ ^ 2
  have hs_cont : ContinuousOn s (Ici p.t₀) := by
    have hgrad_c : ContinuousOn (fun t ↦ gradient (f i) (x t i)) (Ici p.t₀) :=
      ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn (htraj.1 i)
    exact hgrad_c.add ((htraj.2.1 i).const_smul p.c)
  have hW_cont : ContinuousOn W (Ici p.t₀) :=
    continuousOn_const.mul ((hs_cont.norm).pow 2)
  have hW_deriv : ∀ t ∈ Ici p.t₀,
      HasDerivWithinAt W
        (-(2 * p.κ₁ + 2 * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) * W t) (Ici t) t := by
    intro t ht
    have hsd := hasDerivWithinAt_msPTZGSSlidingSurface hf htraj ht i
    have hnormsq : HasDerivWithinAt (fun r ↦ ‖s r‖ ^ 2)
        (2 * ⟪s t, -((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t)⟫_ℝ) (Ici t) t := by
      have hi := hsd.inner ℝ hsd
      refine (by simpa only [real_inner_self_eq_norm_sq] using hi :
        HasDerivWithinAt (fun r ↦ ‖s r‖ ^ 2)
          (⟪s t, -((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t)⟫_ℝ +
           ⟪-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • s t), s t⟫_ℝ)
          (Ici t) t).congr_deriv ?_
      rw [real_inner_comm (s t)]; ring
    refine (hnormsq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [W]
    ring
  have hico : ∀ t ∈ Ico p.t₀ p.t₁,
      HasDerivWithinAt W
        (-(2 * p.κ₁ + 2 * prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) * W t) (Ici t) t :=
    fun t ht ↦ hW_deriv t ht.1
  have hici : ∀ t ∈ Ici p.t₁, HasDerivWithinAt W (-(2 * p.κ₁) * W t) (Ici t) t := fun t ht ↦ by
    have ht₀ : t ∈ Ici p.t₀ := (Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁)) ht
    have hrate : prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t = 0 :=
      prescribedTimeLogRate_apply_of_notMem fun hmem ↦ (not_lt_of_ge (mem_Ici.mp ht)) hmem.2
    simpa [hrate] using hW_deriv t ht₀
  obtain ⟨hform, hzero_ici, hstab⟩ :=
    prescribedTimeStable_of_deriv_eq p.hT₁ p.hh₁ hW_cont hico hici
  have hW0 : W p.t₀ = (1 / 2 : ℝ) * ‖gradient (f i) (x₀ i)‖ ^ 2 := by
    simp [W, s, htraj.2.2.1, htraj.2.2.2.1]
  have hs_zero : ∀ t ∈ Ici p.t₁, s t = 0 := fun t ht ↦ by
    have hWt := hzero_ici t ht
    have hsq : ‖s t‖ ^ 2 = 0 := by dsimp [W] at hWt; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hs_lim : Tendsto s (𝓝[<] p.t₁) (𝓝 0) := by
    have hW_lim : Tendsto W (𝓝[<] p.t₁) (𝓝 0) := hstab.1
    have hnorm_sq_lim : Tendsto (fun t ↦ ‖s t‖ ^ 2) (𝓝[<] p.t₁) (𝓝 0) := by
      simpa [W] using hW_lim.const_mul 2
    have hnorm_lim : Tendsto (fun t ↦ ‖s t‖) (𝓝[<] p.t₁) (𝓝 0) := by
      have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖s t‖ ^ 2)) (𝓝[<] p.t₁) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  refine ⟨fun t ht ↦ ?_, hs_zero, hs_lim⟩
  simpa only [W, hW0] using hform t ht

/-- Conservation of zero sum of auxiliary states: `∑ i, φ_i(t) = 0` for all `t ≥ t₀`. -/
theorem msPTZGS_sum_phi_eq_zero {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) {t : ℝ} (ht : t ∈ Ici p.t₀) :
    ∑ i : V, φ t i = 0 := by
  let S : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ ∑ i : V, φ r i
  have hS_cont : ContinuousOn S (Icc p.t₀ t) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ htraj.2.1 i).mono Icc_subset_Ici_self
  have hS_deriv : ∀ r ∈ Ico p.t₀ t, HasDerivWithinAt S 0 (Ici r) r := fun r hr ↦ by
    have hsum_d : HasDerivWithinAt S (∑ i : V, msPTZGSPhiRHS A p r (x r) i) (Ici r) r :=
      HasDerivWithinAt.fun_sum fun i _ ↦ htraj.2.2.2.2.2 r hr.1 i
    have hzero_rhs : ∑ i : V, msPTZGSPhiRHS A p r (x r) i = 0 := by
      simp_rw [msPTZGSPhiRHS_def, ← Finset.smul_sum, sum_weightedVecLap_eq_zero hG.isWeightBalanced,
        smul_zero]
    rwa [hzero_rhs] at hsum_d
  have hS0 : S p.t₀ = 0 := by simp [S, htraj.2.2.2.1]
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hS_cont hS_deriv hS0
    (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩

/-- Auxiliary state `φ_i(t)` remains identically zero throughout Stage 1 `[t₀, t₁]`. -/
theorem msPTZGS_phi_eq_zero_of_le_t₁ {A : Matrix V V ℝ}
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) {t : ℝ} (ht : t ∈ Icc p.t₀ p.t₁) (i : V) :
    φ t i = 0 := by
  have hS_cont : ContinuousOn (fun r ↦ φ r i) (Icc p.t₀ t) :=
    (htraj.2.1 i).mono Icc_subset_Ici_self
  have hS_deriv : ∀ r ∈ Ico p.t₀ t, HasDerivWithinAt (fun r ↦ φ r i) 0 (Ici r) r := fun r hr ↦ by
    have hnot : r ∉ Ico p.t₁ (p.t₁ + p.T₂) := fun hmem ↦
      (not_le_of_gt (hr.2.trans_le ht.2)) hmem.1
    have hd := htraj.2.2.2.2.2 r hr.1 i
    rw [msPTZGSPhiRHS_def, prescribedTimeLogRate_apply_of_notMem hnot, mul_zero, zero_smul] at hd
    exact hd
  have hS0 : φ p.t₀ i = 0 := by simp [htraj.2.2.2.1]
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hS_cont hS_deriv hS0
    (fun _ _ ↦ by simp) t ⟨ht.1, le_rfl⟩

/-- ZGS condition achieved by `t₁ = t₀ + T₁` and preserved for all `t ≥ t₁`:
`∑ i, ∇ f_i(x_i(t)) = 0`. -/
theorem msPTZGS_sum_gradient_eq_zero_of_ge {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) {t : ℝ} (ht : t ∈ Ici p.t₁) :
    ∑ i : V, gradient (f i) (x t i) = 0 := by
  have hs0 : ∀ i : V, msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 := fun i ↦
    (msPTZGS_sliding_surface_prescribedTimeStable hf htraj i).2.1 t ht
  have hsum_s : ∑ i : V, msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hs0 i
  simp_rw [msPTZGSSlidingSurface_apply, Finset.sum_add_distrib, ← Finset.smul_sum] at hsum_s
  have hphi0 := msPTZGS_sum_phi_eq_zero hG htraj ((Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁)) ht)
  rw [hphi0, smul_zero, add_zero] at hsum_s
  exact hsum_s

/-- Stage-two trajectory bridge: on `[t₁, ∞)`, an MS-PTZGS trajectory solves the reduced ZGS
protocol `msPTZGSStage2ZGSProtocol A f p` from a state satisfying `SatisfiesZGSInitialCondition`
at `t₁`, preserving `∑ i, ∇ f_i(x_i(t)) = 0` via `ZGSProtocol.sum_gradient_invariant`. -/
theorem msPTZGS_stage2_zgs_trajectory {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) :
    SatisfiesZGSInitialCondition f (x p.t₁) ∧
    (∀ t ∈ Ici p.t₁, ∀ i : V,
      HasDerivWithinAt (fun r ↦ x r i)
        ((msPTZGSStage2ZGSProtocol A f p).localField i t (x t)) (Ici t) t) ∧
    (∀ t ∈ Ici p.t₁, ∑ i : V, gradient (f i) (x t i) = 0) := by
  have hinit : SatisfiesZGSInitialCondition f (x p.t₁) :=
    msPTZGS_sum_gradient_eq_zero_of_ge hG hf htraj le_rfl
  have hode : ∀ t ∈ Ici p.t₁, ∀ i : V,
      HasDerivWithinAt (fun r ↦ x r i)
        ((msPTZGSStage2ZGSProtocol A f p).localField i t (x t)) (Ici t) t := by
    intro t ht i
    have hs0 : msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 :=
      (msPTZGS_sliding_surface_prescribedTimeStable hf htraj i).2.1 t ht
    have ht₀ : t ∈ Ici p.t₀ := (Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁)) ht
    have hd := htraj.2.2.2.2.1 t ht₀ i
    rw [msPTZGSStateRHS_def, hs0, smul_zero, neg_zero, zero_sub] at hd
    simpa only [msPTZGSStage2ZGSProtocol_localField] using hd
  have hgrad : ∀ t ∈ Ici p.t₁, ∑ i : V, gradient (f i) (x t i) = 0 := fun t ht ↦
    ZGSProtocol.sum_gradient_invariant hf.contDiff
      (satisfiesZGSInvarianceCondition_msPTZGSStage2ZGSProtocol hG hf p)
      hinit (fun i ↦ (htraj.1 i).mono (Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁))) hode ht
  exact ⟨hinit, hode, hgrad⟩

/-- Derivative of the Bregman Lyapunov sum `V_M(t) = bregmanSum f x^* (x t)` on `[t₁, ∞)`.
-/
theorem hasDerivWithinAt_msPTZGS_bregmanSum {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) {t : ℝ} (ht : t ∈ Ici p.t₁) :
    HasDerivWithinAt (fun r ↦ bregmanSum f (globalMinimizer f) (x r))
      (-(p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) *
        ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ) (Ici t) t := by
  have ht₀ : t ∈ Ici p.t₀ := (Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁)) ht
  have hderiv := hasDerivWithinAt_bregmanSum hf (globalMinimizer f)
    (fun i ↦ htraj.2.2.2.2.1 t ht₀ i)
  refine hderiv.congr_deriv ?_
  have hs0 : ∀ i : V, msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 := fun i ↦
    (msPTZGS_sliding_surface_prescribedTimeStable hf htraj i).2.1 t ht
  have hcancel : ∀ i : V,
      TauCeti.hessianOperator (f i) (x t i) (msPTZGSStateRHS A f p t (x t) (φ t) i) =
        -((p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • weightedVecLap A (x t) i) :=
    fun i ↦ by
      rw [msPTZGSStateRHS_def, hs0 i, smul_zero, neg_zero, zero_sub]
      exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x t i)) _
  simp_rw [hcancel, inner_neg_left, neg_neg, real_inner_smul_left, ← Finset.mul_sum]
  have heq : ∑ i : V, ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ =
      -∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
    calc ∑ i : V, ⟪weightedVecLap A (x t) i, globalMinimizer f - x t i⟫_ℝ
          = ∑ i : V, ⟪globalMinimizer f, weightedVecLap A (x t) i⟫_ℝ -
              ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
            simp_rw [inner_sub_right, Finset.sum_sub_distrib,
              real_inner_comm (weightedVecLap A (x t) _) (globalMinimizer f),
              real_inner_comm (weightedVecLap A (x t) _) (x t _)]
      _ = ⟪globalMinimizer f, ∑ i : V, weightedVecLap A (x t) i⟫_ℝ -
              ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
            rw [← inner_sum]
      _ = -∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
            rw [sum_weightedVecLap_eq_zero hG.isWeightBalanced, inner_zero_right, zero_sub]
  rw [heq]
  ring

/-- Stage-two Lyapunov convergence for MS-PTZGS: along any trajectory,
`V_M(t) = bregmanSum f (globalMinimizer f) (x t)` decays as `V_M(t₁) ϱ₂(t)^(-α₁)` on
`[t₁, t₁ + T₂)` and satisfies `V_M(t) = 0` for all `t ≥ t₂ = t₀ + T₁ + T₂`. -/
theorem msPTZGS_bregmanSum_prescribedTimeStable {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) :
    (∃ α₁ : ℝ, 0 < α₁ ∧ ∀ t ∈ Ico p.t₁ p.t₂,
      bregmanSum f (globalMinimizer f) (x t) ≤
        bregmanSum f (globalMinimizer f) (x p.t₁) *
          (prescribedTimeScale p.t₁ p.T₂ p.h₂ t) ^ (-α₁)) ∧
      (∀ t ∈ Ici p.t₂, bregmanSum f (globalMinimizer f) (x t) = 0) ∧
      IsPrescribedTimeStable p.t₁ p.T₂ (fun t ↦ bregmanSum f (globalMinimizer f) (x t)) := by
  have : Nonempty V := hG.nonempty
  let V_M : ℝ → ℝ := fun t ↦ bregmanSum f (globalMinimizer f) (x t)
  let V_M' : ℝ → ℝ := fun t ↦
    -(p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) *
      ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ
  have hVM_cont : ContinuousOn V_M (Ici p.t₁) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hxi := (htraj.1 i).mono (Ici_subset_Ici.mpr (le_of_lt p.t₀_lt_t₁))
    have hfi : ContinuousOn (fun t ↦ f i (x t i)) (Ici p.t₁) :=
      ((hf.contDiff i).continuous).comp_continuousOn hxi
    have hgi : ContinuousOn (fun t ↦ gradient (f i) (x t i)) (Ici p.t₁) :=
      ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn hxi
    exact (continuousOn_const.sub hfi).sub (hgi.inner (continuousOn_const.sub hxi))
  have hVM_nn : ∀ t ∈ Ici p.t₁, 0 ≤ V_M t := fun t _ ↦
    bregmanSum_nonneg hf (globalMinimizer f) (x t)
  have hVM_deriv : ∀ t ∈ Ici p.t₁, HasDerivWithinAt V_M (V_M' t) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_msPTZGS_bregmanSum hG hf htraj ht
  let Γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Γ
  have hΓ_max : ∀ i : V, Γ i ≤ Γ_max := fun i ↦ Finset.le_sup' Γ (Finset.mem_univ i)
  have hΓ_pos : 0 < Γ_max := by
    obtain ⟨i₀⟩ := hG.nonempty
    exact (hf.Gamma_pos i₀).trans_le (hΓ_max i₀)
  by_cases hsub : Subsingleton V
  · have hconst_all : ∀ t ∈ Ici p.t₁, x t = fun _ ↦ globalMinimizer f := fun t ht ↦ by
      have hgrad0 := msPTZGS_sum_gradient_eq_zero_of_ge hG hf htraj ht
      obtain ⟨i₀⟩ := hG.nonempty
      have hx0 : ∑ i : V, gradient (f i) (x t i₀) = 0 :=
        (Finset.sum_congr rfl fun i _ ↦ by rw [Subsingleton.elim i i₀]).symm.trans hgrad0
      have hxi0 := (sum_gradient_eq_zero_iff_eq_globalMinimizer hf (x t i₀)).mp hx0
      ext i k; rw [Subsingleton.elim i i₀, hxi0]
    have hVM0 : ∀ t ∈ Ici p.t₁, V_M t = 0 := fun t ht ↦ by
      simp [V_M, hconst_all t ht]
    refine ⟨⟨1, one_pos, fun t ht ↦ ?_⟩,
      fun t ht ↦ hVM0 t (Ici_subset_Ici.mpr (le_of_lt p.t₁_lt_t₂) ht), ?_⟩
    · change V_M t ≤ V_M p.t₁ * prescribedTimeScale p.t₁ p.T₂ p.h₂ t ^ (-1 : ℝ)
      rw [hVM0 t ht.1, hVM0 p.t₁ le_rfl, zero_mul]
    · have hlim : Tendsto V_M (𝓝[<] p.t₂) (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.mono (Ico_mem_nhdsLT p.t₁_lt_t₂) fun t ht ↦
          (hVM0 t ht.1).symm)
      exact ⟨hlim, fun t ht ↦ hVM0 t (Ici_subset_Ici.mpr (le_of_lt p.t₁_lt_t₂) ht)⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let lam₂ : ℝ := secondWeightedLapEigenvalue A
    have hlam₂ : 0 < lam₂ := secondWeightedLapEigenvalue_pos hG
    let α₁ : ℝ := (2 * p.c * p.κ₂ * lam₂) / Γ_max
    have hα₁ : 0 < α₁ := by
      have hc := p.hc; have hκ := p.hκ₂; positivity
    have hle : ∀ t ∈ Ici p.t₁,
        V_M' t ≤ -α₁ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t * V_M t := fun t ht ↦ by
      have hsum0 := msPTZGS_sum_gradient_eq_zero_of_ge hG hf htraj ht
      have hmean := bregmanSum_le_mean_of_sum_gradient_eq_zero hf hsum0
      set xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x t i
      have hup : V_M t ≤ (Γ_max / 2) * ∑ i : V, ‖x t i - xbar‖ ^ 2 :=
        hmean.trans (bregmanSum_le_Gamma hf hΓ_max xbar (x t))
      have hray := secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le hG (x t)
      have hbound :
          V_M t ≤ (Γ_max / (2 * lam₂)) * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
        have h1 : (Γ_max / 2) * ∑ i : V, ‖x t i - xbar‖ ^ 2 ≤
            (Γ_max / (2 * lam₂)) * (lam₂ * ∑ i : V, ‖x t i - xbar‖ ^ 2) := by
          have hdiv : (Γ_max / (2 * lam₂)) * lam₂ = Γ_max / 2 := by field_simp [hlam₂.ne']
          rw [← mul_assoc, hdiv]
        have h2 : (Γ_max / (2 * lam₂)) * (lam₂ * ∑ i : V, ‖x t i - xbar‖ ^ 2) ≤
            (Γ_max / (2 * lam₂)) * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ :=
          mul_le_mul_of_nonneg_left hray (by positivity)
        exact hup.trans (h1.trans h2)
      have hrate_nn : 0 ≤ prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t :=
        prescribedTimeLogRate_nonneg p.hh₂.le t
      have hmul : α₁ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t * V_M t ≤
          (p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) *
            ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
        calc α₁ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t * V_M t
              ≤ α₁ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t *
                  ((Γ_max / (2 * lam₂)) * ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ) :=
                mul_le_mul_of_nonneg_left hbound (mul_nonneg hα₁.le hrate_nn)
          _ = (p.c * p.κ₂ * prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) *
                ∑ i : V, ⟪x t i, weightedVecLap A (x t) i⟫_ℝ := by
              dsimp [α₁]; field_simp [hlam₂.ne', hΓ_pos.ne']
      have hneg := neg_le_neg hmul
      simpa only [V_M', neg_mul, mul_assoc] using hneg
    obtain ⟨hdecay, hstab⟩ := prescribedTimeStable_of_deriv_le_scale' p.hT₂ p.hh₂ hα₁ hVM_cont
      hVM_nn hVM_deriv hle
    exact ⟨⟨α₁, hα₁, hdecay⟩, hstab.2, hstab⟩

/-- Prescribed-time convergence of MS-PTZGS: along any trajectory from any initial state
`x₀`, every agent's state `x_i(t)` converges to `globalMinimizer f` as `t → (t₀ + T₁ + T₂)⁻`
and satisfies `x_i(t) = globalMinimizer f` for all `t ≥ t₀ + T₁ + T₂`. -/
theorem msPTZGS_prescribedTime_convergence {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {p : MSPTZGSParams}
    {x₀ : V → EuclideanSpace ℝ (Fin n)} {x φ : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (htraj : IsMSPTZGSTrajectory A f p x₀ x φ) (i : V) :
    Tendsto (fun t ↦ x t i) (𝓝[<] p.t₂) (𝓝 (globalMinimizer f)) ∧
      ∀ t ∈ Ici p.t₂, x t i = globalMinimizer f := by
  have : Nonempty V := hG.nonempty
  obtain ⟨_, hzero, hstab⟩ := msPTZGS_bregmanSum_prescribedTimeStable hG hf htraj
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ j : V, γ_min ≤ γ j := fun j ↦ Finset.inf'_le γ (Finset.mem_univ j)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hf.gamma_pos j
  have hnorm_le : ∀ t : ℝ, ‖x t i - globalMinimizer f‖ ^ 2 ≤
      (2 / γ_min) * bregmanSum f (globalMinimizer f) (x t) := fun t ↦ by
    have hlow := bregmanSum_ge hf hγ_min (globalMinimizer f) (x t)
    have hsingle : ‖x t i - globalMinimizer f‖ ^ 2 ≤
        ∑ j : V, ‖x t j - globalMinimizer f‖ ^ 2 :=
      Finset.single_le_sum (fun (j : V) _ ↦ sq_nonneg ‖x t j - globalMinimizer f‖)
        (Finset.mem_univ i)
    have hlow' : (γ_min / 2) * ‖x t i - globalMinimizer f‖ ^ 2 ≤
        bregmanSum f (globalMinimizer f) (x t) :=
      (mul_le_mul_of_nonneg_left hsingle (div_nonneg hγ_pos.le zero_le_two)).trans hlow
    have hmul : (2 / γ_min) * ((γ_min / 2) * ‖x t i - globalMinimizer f‖ ^ 2) ≤
        (2 / γ_min) * bregmanSum f (globalMinimizer f) (x t) :=
      mul_le_mul_of_nonneg_left hlow' (by positivity)
    calc ‖x t i - globalMinimizer f‖ ^ 2
          = (2 / γ_min) * ((γ_min / 2) * ‖x t i - globalMinimizer f‖ ^ 2) := by
            field_simp [hγ_pos.ne']
      _ ≤ (2 / γ_min) * bregmanSum f (globalMinimizer f) (x t) := hmul
  have hlim_sq : Tendsto (fun t ↦ ‖x t i - globalMinimizer f‖ ^ 2) (𝓝[<] p.t₂) (𝓝 0) := by
    have hup : Tendsto (fun t ↦ (2 / γ_min) * bregmanSum f (globalMinimizer f) (x t))
        (𝓝[<] p.t₂) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ bregmanSum f (globalMinimizer f) (x t)) (𝓝[<] p.t₂) (𝓝 0) := by
        simpa [MSPTZGSParams.t₁, MSPTZGSParams.t₂, add_assoc] using hstab.1
      simpa using h1.const_mul (2 / γ_min)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ sq_nonneg _) hnorm_le
  have hlim_norm : Tendsto (fun t ↦ ‖x t i - globalMinimizer f‖) (𝓝[<] p.t₂) (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t i - globalMinimizer f‖ ^ 2))
        (𝓝[<] p.t₂) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hlim : Tendsto (fun t ↦ x t i) (𝓝[<] p.t₂) (𝓝 (globalMinimizer f)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm
  have hconst : ∀ t ∈ Ici p.t₂, x t i = globalMinimizer f := fun t ht ↦ by
    have h0 := hnorm_le t
    rw [hzero t ht, mul_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  exact ⟨hlim, hconst⟩

end Theorem1Analysis

end MSPTZGSAlgorithm

end Papers.arxiv_2310_18915

