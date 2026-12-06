module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_12644.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_12644.BilevelKKT
import Papers.arxiv_2306_12644.RiskChance

/-!
# Variational Inequality Formulation and Jacobian Monotonicity

Formalizes the Euclidean strategy carriers, feasible polyhedra, coupled Stackelberg game
operator, skew-symmetric Jacobian decomposition, operator monotonicity, Hartman–Stampacchia
existence, and Appendix A Jacobian indefiniteness counterexample for the DRJCC microgrid game
(`arXiv:2306.12644`, under standard Lean axioms).

## Main declarations

- **Dispatch & coupled-game carriers**: `DispatchVar`, `dispatchVarEquiv`, `dispatchVec`,
  `dispatchVec_def`, `sum_dispatchVar`, `CoupledGameVar`, `coupledVec`, `coupledVec_def`,
  `coupledToDispatchLM`, `IsDispatchFeasible`, `IsDispatchCVaRFeasible`, `dispatchFeasibleSet`,
  `dispatchCVaRFeasibleSet`, `dispatchBoxFeasibleSet`, `dispatchCVaRBoxFeasibleSet`,
  `coupledGameFeasibleSet`, `coupledGameCVaRFeasibleSet`, `coupledGameBoxFeasibleSet`,
  `coupledGameCVaRBoxFeasibleSet`, `convex_dispatchFeasibleSet`, `isClosed_dispatchFeasibleSet`,
  `convex_dispatchCVaRFeasibleSet`, `isClosed_dispatchCVaRFeasibleSet`,
  `convex_dispatchBoxFeasibleSet`, `isClosed_dispatchBoxFeasibleSet`,
  `isCompact_dispatchBoxFeasibleSet`, `convex_dispatchCVaRBoxFeasibleSet`,
  `isClosed_dispatchCVaRBoxFeasibleSet`, `isCompact_dispatchCVaRBoxFeasibleSet`,
  `convex_coupledGameFeasibleSet`, `isClosed_coupledGameFeasibleSet`,
  `convex_coupledGameCVaRFeasibleSet`, `isClosed_coupledGameCVaRFeasibleSet`,
  `convex_coupledGameBoxFeasibleSet`, `isClosed_coupledGameBoxFeasibleSet`,
  `isCompact_coupledGameBoxFeasibleSet`, `convex_coupledGameCVaRBoxFeasibleSet`,
  `isClosed_coupledGameCVaRBoxFeasibleSet`, `isCompact_coupledGameCVaRBoxFeasibleSet`,
  `isISOFeasible_of_mem_coupledGameCVaRFeasibleSet`.
- **QP gradient & game Jacobian**: `hasGradientAt_qpObj_ofLp`, `dispatchPrimalDiag`,
  `dispatchPrimalHessian`, `dispatchPrimalConst`, `dispatchGameMatrix`, `dispatchGameSymmDiag`,
  `symmPart_dispatchGameMatrix`, `coupledGameConst`, `coupledGameMap`, `continuous_coupledGameMap`,
  `dotProduct_dispatchGameMatrix_mulVec`, `isMonotoneOperatorOn_coupledGameMap`,
  `not_isStrictlyMonotoneOperatorOn_coupledGameMap`, `hasGradientAt_isoObjective_pg`,
  `hasGradientAt_mgLinearDROObj_ps`.
- **Appendix A Jacobian indefiniteness & VI existence**: `appAAsWrittenJacobian`,
  `isSymm_appAAsWrittenJacobian`, `not_isMonotoneOperatorOn_appAAsWrittenJacobian`,
  `exists_isVariationalInequalitySol_coupledGame_of_compact_convex`,
  `exists_isVariationalInequalitySol_coupledGameBox`,
  `exists_isVariationalInequalitySol_coupledGameCVaRBox`.

## Source correspondence & errata

Corresponds to `root.tex` Section III (`M1`–`M3`), Section IV
(`Remark 2`), and Section VIII / Appendix A (`upper`, `discrete_points`, `game_map`, eq. `(50)`).
Documents the Appendix A Jacobian discrepancy: missing `Δt` factors on the quadratic diagonal
terms and symmetric off-diagonal blocks `[0, Δt; Δt, 0]` and `[0, -Δt; -Δt, 0]` make
`appAAsWrittenJacobian` indefinite and non-monotone
(`not_isMonotoneOperatorOn_appAAsWrittenJacobian`), whereas the true game Jacobian
`dispatchGameMatrix` has skew-symmetric price-quantity coupling and positive semidefinite
symmetric part (`symmPart_dispatchGameMatrix`, `isMonotoneOperatorOn_coupledGameMap`).
-/

public section

namespace Papers.arxiv_2306_12644

open Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Euclidean dispatch and coupled-game strategy carriers -/

section CarriersAndFeasibility

/-- Index type for primal dispatch and DRO variables `(P^g, R^g, P^{ex}, R^{up}, P^s, l^l)`. -/
inductive DispatchVar (nT nK nMG : ℕ) : Type
  | pg : Fin nT → Fin nK → DispatchVar nT nK nMG
  | rg : Fin nT → Fin nK → DispatchVar nT nK nMG
  | pex : Fin nMG → Fin nT → DispatchVar nT nK nMG
  | rup : Fin nMG → Fin nT → DispatchVar nT nK nMG
  | ps : Fin nMG → Fin nT → DispatchVar nT nK nMG
  | lL : Fin nMG → DispatchVar nT nK nMG
  deriving DecidableEq

/-- Equivalence from `DispatchVar nT nK nMG` to nested sums of `Fin` products. -/
@[expose] def dispatchVarEquiv (nT nK nMG : ℕ) :
    DispatchVar nT nK nMG ≃ (Fin nT × Fin nK) ⊕ (Fin nT × Fin nK) ⊕ (Fin nMG × Fin nT) ⊕
      (Fin nMG × Fin nT) ⊕ (Fin nMG × Fin nT) ⊕ Fin nMG where
  toFun
    | .pg t k => Sum.inl (t, k) | .rg t k => Sum.inr (Sum.inl (t, k))
    | .pex i t => Sum.inr (Sum.inr (Sum.inl (i, t)))
    | .rup i t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t))))
    | .ps i t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t)))))
    | .lL i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  invFun
    | Sum.inl (t, k) => .pg t k | Sum.inr (Sum.inl (t, k)) => .rg t k
    | Sum.inr (Sum.inr (Sum.inl (i, t))) => .pex i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t)))) => .rup i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t))))) => .ps i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => .lL i
  left_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl

/-- `Fintype` instance for `DispatchVar nT nK nMG` via `dispatchVarEquiv`. -/
instance (nT nK nMG : ℕ) : Fintype (DispatchVar nT nK nMG) :=
  Fintype.ofEquiv _ (dispatchVarEquiv nT nK nMG).symm

/-- Pack `(pg, rg, pex, rup, ps, lL)` into `EuclideanSpace ℝ (DispatchVar nT nK nMG)`. -/
@[expose] def dispatchVec {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) :
    EuclideanSpace ℝ (DispatchVar nT nK nMG) :=
  WithLp.toLp 2 fun x ↦ match x with
    | .pg t k => pg t k | .rg t k => rg t k | .pex i t => pex i t
    | .rup i t => rup i t | .ps i t => ps i t | .lL i => lL i

/-- Definitional unfolding of `dispatchVec`. -/
theorem dispatchVec_def {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) :
    dispatchVec pg rg pex rup ps lL = WithLp.toLp 2 fun x ↦ match x with
      | .pg t k => pg t k | .rg t k => rg t k | .pex i t => pex i t
      | .rup i t => rup i t | .ps i t => ps i t | .lL i => lL i := rfl

@[simp, grind =] theorem dispatchVec_apply_pg {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (t : Fin nT) (k : Fin nK) :
    dispatchVec pg rg pex rup ps lL (.pg t k) = pg t k := rfl

@[simp, grind =] theorem dispatchVec_apply_rg {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (t : Fin nT) (k : Fin nK) :
    dispatchVec pg rg pex rup ps lL (.rg t k) = rg t k := rfl

@[simp, grind =] theorem dispatchVec_apply_pex {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) (t : Fin nT) :
    dispatchVec pg rg pex rup ps lL (.pex i t) = pex i t := rfl

@[simp, grind =] theorem dispatchVec_apply_rup {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) (t : Fin nT) :
    dispatchVec pg rg pex rup ps lL (.rup i t) = rup i t := rfl

@[simp, grind =] theorem dispatchVec_apply_ps {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) (t : Fin nT) :
    dispatchVec pg rg pex rup ps lL (.ps i t) = ps i t := rfl

@[simp, grind =] theorem dispatchVec_apply_lL {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (pex rup ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) :
    dispatchVec pg rg pex rup ps lL (.lL i) = lL i := rfl

/-- Decomposition of finite sums over `DispatchVar nT nK nMG` into the six variable blocks. -/
theorem sum_dispatchVar {nT nK nMG : ℕ} (f : DispatchVar nT nK nMG → ℝ) :
    ∑ x : DispatchVar nT nK nMG, f x =
      (∑ t, ∑ k, f (.pg t k)) + (∑ t, ∑ k, f (.rg t k)) + (∑ i, ∑ t, f (.pex i t)) +
        (∑ i, ∑ t, f (.rup i t)) + (∑ i, ∑ t, f (.ps i t)) + ∑ i, f (.lL i) := by
  rw [Fintype.sum_equiv (dispatchVarEquiv nT nK nMG) f
    (fun y ↦ f ((dispatchVarEquiv nT nK nMG).symm y)) (fun x ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, dispatchVarEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- Index type for the full coupled Stackelberg game vector `(DispatchVar, π^r, π^e)`. -/
abbrev CoupledGameVar (nT nK nMG : ℕ) : Type := DispatchVar nT nK nMG ⊕ Fin nMG ⊕ Fin nMG

/-- Pack `(pg, rg, piR, rup, piE, pex, ps, lL)` into `EuclideanSpace ℝ (CoupledGameVar ...)`. -/
@[expose] def coupledVec {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ) (piR : Fin nMG → ℝ)
    (rup : Fin nMG → Fin nT → ℝ) (piE : Fin nMG → ℝ) (pex ps : Fin nMG → Fin nT → ℝ)
    (lL : Fin nMG → ℝ) : EuclideanSpace ℝ (CoupledGameVar nT nK nMG) :=
  WithLp.toLp 2 <| Sum.elim (dispatchVec pg rg pex rup ps lL).ofLp (Sum.elim piR piE)

/-- Definitional unfolding of `coupledVec`. -/
theorem coupledVec_def {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ) (piR : Fin nMG → ℝ)
    (rup : Fin nMG → Fin nT → ℝ) (piE : Fin nMG → ℝ) (pex ps : Fin nMG → Fin nT → ℝ)
    (lL : Fin nMG → ℝ) :
    coupledVec pg rg piR rup piE pex ps lL =
      WithLp.toLp 2 (Sum.elim (dispatchVec pg rg pex rup ps lL).ofLp (Sum.elim piR piE)) := rfl

@[simp, grind =] theorem coupledVec_apply_dispatch {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (piR : Fin nMG → ℝ) (rup : Fin nMG → Fin nT → ℝ) (piE : Fin nMG → ℝ)
    (pex ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (d : DispatchVar nT nK nMG) :
    coupledVec pg rg piR rup piE pex ps lL (Sum.inl d) = dispatchVec pg rg pex rup ps lL d := rfl

@[simp, grind =] theorem coupledVec_apply_piR {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (piR : Fin nMG → ℝ) (rup : Fin nMG → Fin nT → ℝ) (piE : Fin nMG → ℝ)
    (pex ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) :
    coupledVec pg rg piR rup piE pex ps lL (Sum.inr (Sum.inl i)) = piR i := rfl

@[simp, grind =] theorem coupledVec_apply_piE {nT nK nMG : ℕ} (pg rg : Fin nT → Fin nK → ℝ)
    (piR : Fin nMG → ℝ) (rup : Fin nMG → Fin nT → ℝ) (piE : Fin nMG → ℝ)
    (pex ps : Fin nMG → Fin nT → ℝ) (lL : Fin nMG → ℝ) (i : Fin nMG) :
    coupledVec pg rg piR rup piE pex ps lL (Sum.inr (Sum.inr i)) = piE i := rfl

/-- Linear projection forgetting price coordinates from `CoupledGameVar` to `DispatchVar`. -/
@[expose] def coupledToDispatchLM (nT nK nMG : ℕ) :
    EuclideanSpace ℝ (CoupledGameVar nT nK nMG) →ₗ[ℝ]
      EuclideanSpace ℝ (DispatchVar nT nK nMG) where
  toFun v := WithLp.toLp 2 fun d ↦ v (Sum.inl d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem coupledToDispatchLM_apply {nT nK nMG : ℕ}
    (v : EuclideanSpace ℝ (CoupledGameVar nT nK nMG)) (d : DispatchVar nT nK nMG) :
    coupledToDispatchLM nT nK nMG v d = v (Sum.inl d) := rfl

/-- Joint dispatch, lower-level microgrid, and linear DRO feasibility predicate. -/
@[expose] def IsDispatchFeasible (M : MarketSpec) (pg rg : Fin M.nT → Fin M.nK → ℝ)
    (pex rup ps : Fin M.nMG → Fin M.nT → ℝ) (lL : Fin M.nMG → ℝ) : Prop :=
  IsISODeterministicFeasible M ⟨pg, rg, 0, rup, 0, pex⟩ ∧
    (∀ i : Fin M.nMG, IsMGLowerFeasible M i (ps i) (pex i) (rup i)) ∧
    (∀ i : Fin M.nMG, IsM2LinearDRO M i (rup i) (lL i))

@[grind =] theorem isDispatchFeasible_iff (M : MarketSpec) (pg rg : Fin M.nT → Fin M.nK → ℝ)
    (pex rup ps : Fin M.nMG → Fin M.nT → ℝ) (lL : Fin M.nMG → ℝ) :
    IsDispatchFeasible M pg rg pex rup ps lL ↔
      IsISODeterministicFeasible M ⟨pg, rg, 0, rup, 0, pex⟩ ∧
        (∀ i : Fin M.nMG, IsMGLowerFeasible M i (ps i) (pex i) (rup i)) ∧
        (∀ i : Fin M.nMG, IsM2LinearDRO M i (rup i) (lL i)) := Iff.rfl

/-- Joint dispatch, lower-level microgrid, linear DRO, and upper-level CVaR feasibility predicate
matching all constraints in Appendix A (`power_balance`–`convex_constraint_4` and
`lower_0`–`solar_reserve_bid`) for fixed individual violation budgets `epsInd`. -/
@[expose] def IsDispatchCVaRFeasible (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (pg rg : Fin M.nT → Fin M.nK → ℝ) (pex rup ps : Fin M.nMG → Fin M.nT → ℝ)
    (lL : Fin M.nMG → ℝ) : Prop :=
  IsDispatchFeasible M pg rg pex rup ps lL ∧
    ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c

@[grind =] theorem isDispatchCVaRFeasible_iff (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (pg rg : Fin M.nT → Fin M.nK → ℝ) (pex rup ps : Fin M.nMG → Fin M.nT → ℝ)
    (lL : Fin M.nMG → ℝ) :
    IsDispatchCVaRFeasible M epsInd pg rg pex rup ps lL ↔
      IsDispatchFeasible M pg rg pex rup ps lL ∧
        ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c := Iff.rfl

/-- Feasible primal dispatch-and-DRO set in `EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)`
(deterministic, microgrid, and linear-DRO constraints without upper-level CVaR). -/
@[expose]
def dispatchFeasibleSet (M : MarketSpec) : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
  {v | IsDispatchFeasible M (fun t k ↦ v (.pg t k)) (fun t k ↦ v (.rg t k))
    (fun i t ↦ v (.pex i t)) (fun i t ↦ v (.rup i t)) (fun i t ↦ v (.ps i t)) (fun i ↦ v (.lL i))}

/-- Full Appendix A feasible primal dispatch-and-DRO set including the upper-level CVaR
constraint `IsCVaRRepaired` at fixed individual risk budgets `epsInd`. -/
@[expose] def dispatchCVaRFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) :
    Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
  {v | IsDispatchCVaRFeasible M epsInd (fun t k ↦ v (.pg t k)) (fun t k ↦ v (.rg t k))
    (fun i t ↦ v (.pex i t)) (fun i t ↦ v (.rup i t)) (fun i t ↦ v (.ps i t)) (fun i ↦ v (.lL i))}

/-- Bounded primal dispatch-and-DRO set imposing `lL i ≤ lMax`. -/
@[expose] def dispatchBoxFeasibleSet (M : MarketSpec) (lMax : ℝ) :
    Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
  {v | v ∈ dispatchFeasibleSet M ∧ ∀ i : Fin M.nMG, v (.lL i) ≤ lMax}

/-- Bounded Appendix A primal dispatch-and-DRO-and-CVaR set imposing `lL i ≤ lMax`. -/
@[expose] def dispatchCVaRBoxFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) (lMax : ℝ) :
    Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
  {v | v ∈ dispatchCVaRFeasibleSet M epsInd ∧ ∀ i : Fin M.nMG, v (.lL i) ≤ lMax}

/-- Coupled game strategy set in `EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)`
(without upper-level CVaR). -/
@[expose] def coupledGameFeasibleSet (M : MarketSpec) :
    Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :=
  {v | coupledToDispatchLM M.nT M.nK M.nMG v ∈ dispatchFeasibleSet M}

/-- Full Appendix A coupled game strategy set including the upper-level CVaR constraint
`IsCVaRRepaired` at fixed individual risk budgets `epsInd`. -/
@[expose] def coupledGameCVaRFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) :
    Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :=
  {v | coupledToDispatchLM M.nT M.nK M.nMG v ∈ dispatchCVaRFeasibleSet M epsInd}

/-- Bounded coupled game strategy box combining `dispatchBoxFeasibleSet` with price intervals. -/
@[expose] def coupledGameBoxFeasibleSet (M : MarketSpec) (lMax piRLo piRHi piELo piEHi : ℝ) :
    Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :=
  {v | v ∈ coupledGameFeasibleSet M ∧ (∀ i : Fin M.nMG, v (Sum.inl (.lL i)) ≤ lMax) ∧
    (∀ i : Fin M.nMG, v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi) ∧
    (∀ i : Fin M.nMG, v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi)}

/-- Bounded Appendix A coupled game strategy box combining `dispatchCVaRBoxFeasibleSet` with
price intervals. -/
@[expose] def coupledGameCVaRBoxFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (lMax piRLo piRHi piELo piEHi : ℝ) :
    Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :=
  {v | v ∈ coupledGameCVaRFeasibleSet M epsInd ∧ (∀ i : Fin M.nMG, v (Sum.inl (.lL i)) ≤ lMax) ∧
    (∀ i : Fin M.nMG, v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi) ∧
    (∀ i : Fin M.nMG, v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi)}

@[simp, grind =] theorem mem_dispatchFeasibleSet_iff (M : MarketSpec)
    {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)} : v ∈ dispatchFeasibleSet M ↔
      IsDispatchFeasible M (fun t k ↦ v (.pg t k)) (fun t k ↦ v (.rg t k))
        (fun i t ↦ v (.pex i t)) (fun i t ↦ v (.rup i t))
        (fun i t ↦ v (.ps i t)) (fun i ↦ v (.lL i)) := Iff.rfl

@[simp, grind =] theorem mem_dispatchCVaRFeasibleSet_iff (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)} :
    v ∈ dispatchCVaRFeasibleSet M epsInd ↔
      IsDispatchCVaRFeasible M epsInd (fun t k ↦ v (.pg t k)) (fun t k ↦ v (.rg t k))
        (fun i t ↦ v (.pex i t)) (fun i t ↦ v (.rup i t))
        (fun i t ↦ v (.ps i t)) (fun i ↦ v (.lL i)) := Iff.rfl

@[grind =] theorem mem_dispatchBoxFeasibleSet_iff (M : MarketSpec) (lMax : ℝ)
    {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)} : v ∈ dispatchBoxFeasibleSet M lMax ↔
      v ∈ dispatchFeasibleSet M ∧ ∀ i : Fin M.nMG, v (.lL i) ≤ lMax := Iff.rfl

@[grind =] theorem mem_dispatchCVaRBoxFeasibleSet_iff (M : MarketSpec)
    (epsInd : Fin M.nMG → ℝ) (lMax : ℝ)
    {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)} :
    v ∈ dispatchCVaRBoxFeasibleSet M epsInd lMax ↔
      v ∈ dispatchCVaRFeasibleSet M epsInd ∧ ∀ i : Fin M.nMG, v (.lL i) ≤ lMax := Iff.rfl

@[simp, grind =] theorem mem_coupledGameFeasibleSet_iff (M : MarketSpec)
    {v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)} : v ∈ coupledGameFeasibleSet M ↔
      coupledToDispatchLM M.nT M.nK M.nMG v ∈ dispatchFeasibleSet M := Iff.rfl

@[simp, grind =] theorem mem_coupledGameCVaRFeasibleSet_iff (M : MarketSpec)
    (epsInd : Fin M.nMG → ℝ) {v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)} :
    v ∈ coupledGameCVaRFeasibleSet M epsInd ↔
      coupledToDispatchLM M.nT M.nK M.nMG v ∈ dispatchCVaRFeasibleSet M epsInd := Iff.rfl

@[grind =] theorem mem_coupledGameBoxFeasibleSet_iff (M : MarketSpec)
    (lMax piRLo piRHi piELo piEHi : ℝ)
    {v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)} :
    v ∈ coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi ↔
      v ∈ coupledGameFeasibleSet M ∧ (∀ i : Fin M.nMG, v (Sum.inl (.lL i)) ≤ lMax) ∧
        (∀ i : Fin M.nMG, v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi) ∧
        (∀ i : Fin M.nMG, v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi) := Iff.rfl

@[grind =] theorem mem_coupledGameCVaRBoxFeasibleSet_iff (M : MarketSpec)
    (epsInd : Fin M.nMG → ℝ) (lMax piRLo piRHi piELo piEHi : ℝ)
    {v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)} :
    v ∈ coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi ↔
      v ∈ coupledGameCVaRFeasibleSet M epsInd ∧ (∀ i : Fin M.nMG, v (Sum.inl (.lL i)) ≤ lMax) ∧
        (∀ i : Fin M.nMG, v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi) ∧
        (∀ i : Fin M.nMG, v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi) := Iff.rfl

private def dispISO (M : MarketSpec) (v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    ISODecision M.nK M.nMG M.nT :=
  ⟨fun t k ↦ v (.pg t k), fun t k ↦ v (.rg t k), 0, fun i t ↦ v (.rup i t), 0,
    fun i t ↦ v (.pex i t)⟩

private lemma lineFlow_dispISO_affine (M : MarketSpec)
    (u v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) {a b : ℝ} (hab : a + b = 1)
    (t : Fin M.nT) (l : Fin M.nLN) : lineFlow M (dispISO M (a • u + b • v)) t l =
      a * lineFlow M (dispISO M u) t l + b * lineFlow M (dispISO M v) t l := by
  have hinj : mgInjection M (dispISO M (a • u + b • v)) t =
      a • mgInjection M (dispISO M u) t + b • mgInjection M (dispISO M v) t := by
    ext r; simp only [mgInjection_def, dispISO, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    have h1 : ∀ k, M.Cg r k * ((a • u + b • v) (.pg t k) + (a • u + b • v) (.rg t k)) =
        a * (M.Cg r k * (u (.pg t k) + u (.rg t k))) +
          b * (M.Cg r k * (v (.pg t k) + v (.rg t k))) := fun k ↦ by
      change M.Cg r k * (a * u (.pg t k) + b * v (.pg t k) +
        (a * u (.rg t k) + b * v (.rg t k))) = _; ring
    have h2 : ∀ i, M.Cmg r i * ((a • u + b • v) (.pex i t) - (a • u + b • v) (.rup i t)) =
        a * (M.Cmg r i * (u (.pex i t) - u (.rup i t))) +
          b * (M.Cmg r i * (v (.pex i t) - v (.rup i t))) := fun i ↦ by
      change M.Cmg r i * (a * u (.pex i t) + b * v (.pex i t) -
        (a * u (.rup i t) + b * v (.rup i t))) = _; ring
    have hcl : (∑ j : Fin M.nJ, M.Cl r j * M.netLoad t j) =
        a * (∑ j : Fin M.nJ, M.Cl r j * M.netLoad t j) +
          b * (∑ j : Fin M.nJ, M.Cl r j * M.netLoad t j) := by rw [← add_mul, hab, one_mul]
    simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hdrop : ∀ w₁ w₂ : Fin M.nB → ℝ,
      dropSlack (a • w₁ + b • w₂) = a • dropSlack w₁ + b • dropSlack w₂ := fun _ _ ↦ by
    ext b'; simp [dropSlack_apply]
  simp only [lineFlow_def, hinj, hdrop, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Convexity of `dispatchFeasibleSet M`. -/
theorem convex_dispatchFeasibleSet (M : MarketSpec) : Convex ℝ (dispatchFeasibleSet M) := by
  intro u hu v hv a b ha hb hab
  rw [mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff] at hu hv ⊢
  rcases hu with ⟨hu_iso, hu_mg, hu_dro⟩; rcases hv with ⟨hv_iso, hv_mg, hv_dro⟩
  rw [isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
    isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff] at hu_iso hv_iso ⊢
  refine ⟨⟨fun t ↦ ?_, fun t ↦ ?_, fun t k ↦ ?_, ⟨fun t k ↦ ?_, fun t k ↦ ?_⟩,
      fun t l ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum : (∑ k, (a * u (.pg t k) + b * v (.pg t k))) +
          (∑ i, (a * u (.pex i t) + b * v (.pex i t))) =
        a * (∑ k, u (.pg t k) + ∑ i, u (.pex i t)) +
          b * (∑ k, v (.pg t k) + ∑ i, v (.pex i t)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    change (∑ k, (a * u (.pg t k) + b * v (.pg t k))) +
      (∑ i, (a * u (.pex i t) + b * v (.pex i t))) = ∑ j, M.netLoad t j
    rw [hsum, show ∑ k, u (.pg t k) + ∑ i, u (.pex i t) = ∑ j, M.netLoad t j from hu_iso.1 t,
      show ∑ k, v (.pg t k) + ∑ i, v (.pex i t) = ∑ j, M.netLoad t j from hv_iso.1 t,
      ← add_mul, hab, one_mul]
  · have hsum : (∑ k, (a * u (.rg t k) + b * v (.rg t k))) +
          (∑ i, (a * u (.rup i t) + b * v (.rup i t))) =
        a * (∑ k, u (.rg t k) + ∑ i, u (.rup i t)) +
          b * (∑ k, v (.rg t k) + ∑ i, v (.rup i t)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    change M.resReq t ≤ (∑ k, (a * u (.rg t k) + b * v (.rg t k))) +
      (∑ i, (a * u (.rup i t) + b * v (.rup i t)))
    rw [hsum, show M.resReq t = a * M.resReq t + b * M.resReq t by rw [← add_mul, hab, one_mul]]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu_iso.2.1 t) ha)
      (mul_le_mul_of_nonneg_left (hv_iso.2.1 t) hb)
  · change (a * u (.pg t k) + b * v (.pg t k)) + (a * u (.rg t k) + b * v (.rg t k)) ≤ M.genCap t k
    have hc : M.genCap t k = a * M.genCap t k + b * M.genCap t k := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hu_iso.2.2.1 t k) ha,
      mul_le_mul_of_nonneg_left (hv_iso.2.2.1 t k) hb]
  · exact add_nonneg (mul_nonneg ha (hu_iso.2.2.2.1.1 t k)) (mul_nonneg hb (hv_iso.2.2.2.1.1 t k))
  · exact add_nonneg (mul_nonneg ha (hu_iso.2.2.2.1.2 t k)) (mul_nonneg hb (hv_iso.2.2.2.1.2 t k))
  · change |lineFlow M (dispISO M (a • u + b • v)) t l| ≤ M.lineLimit l
    rw [lineFlow_dispISO_affine M u v hab t l]
    have hlu : |lineFlow M (dispISO M u) t l| ≤ M.lineLimit l := hu_iso.2.2.2.2 t l
    have hlv : |lineFlow M (dispISO M v) t l| ≤ M.lineLimit l := hv_iso.2.2.2.2 t l
    have hlim : M.lineLimit l = a * M.lineLimit l + b * M.lineLimit l := by
      rw [← add_mul, hab, one_mul]
    calc |a * lineFlow M (dispISO M u) t l + b * lineFlow M (dispISO M v) t l|
        ≤ |a * lineFlow M (dispISO M u) t l| + |b * lineFlow M (dispISO M v) t l| := abs_add_le _ _
      _ = a * |lineFlow M (dispISO M u) t l| + b * |lineFlow M (dispISO M v) t l| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ M.lineLimit l := by
          linarith [mul_le_mul_of_nonneg_left hlu ha, mul_le_mul_of_nonneg_left hlv hb]
  · exact @convex_isMGLowerFeasible M i (fun t ↦ u (.ps i t), fun t ↦ u (.pex i t),
      fun t ↦ u (.rup i t)) (hu_mg i) (fun t ↦ v (.ps i t), fun t ↦ v (.pex i t),
      fun t ↦ v (.rup i t)) (hv_mg i) a b ha hb hab
  · exact @convex_isM2LinearDRO M i (fun t ↦ u (.rup i t), u (.lL i)) (hu_dro i)
      (fun t ↦ v (.rup i t), v (.lL i)) (hv_dro i) a b ha hb hab

private lemma continuous_lineFlow_dispISO (M : MarketSpec) (t : Fin M.nT) (l : Fin M.nLN) :
    Continuous (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦
      lineFlow M (dispISO M v) t l) := by
  have hc : ∀ x : DispatchVar M.nT M.nK M.nMG,
      Continuous (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦ v x) :=
    fun x ↦ PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) x
  have h1 : ∀ b : Fin (M.nB - 1), Continuous
      (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦
        dropSlack (mgInjection M (dispISO M v) t) b) := fun b ↦ by
    have hcongr : (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦
        dropSlack (mgInjection M (dispISO M v) t) b) =
        fun v ↦ (∑ k, M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k *
            (v (.pg t k) + v (.rg t k))) -
          (∑ i, M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i *
            (v (.pex i t) - v (.rup i t))) -
          ∑ j, M.Cl ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ j * M.netLoad t j := by
      ext v
      simp only [dropSlack_apply, mgInjection_def, Pi.sub_apply, Matrix.mulVec, dotProduct, dispISO]
    rw [hcongr]
    exact (((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((hc (.pg t k)).add (hc (.rg t k)))).sub
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((hc (.pex i t)).sub (hc (.rup i t))))).sub
      continuous_const)
  have h2 : (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦
      lineFlow M (dispISO M v) t l) =
      fun v ↦ ∑ b : Fin (M.nB - 1),
        (M.Bline * M.Bbus⁻¹) l b * dropSlack (mgInjection M (dispISO M v) t) b := by
    ext v; rw [lineFlow_def, Matrix.mulVec, dotProduct]
  rw [h2]
  exact continuous_finsetSum _ fun b _ ↦ continuous_const.mul (h1 b)

/-- Closedness of `dispatchFeasibleSet M`. -/
theorem isClosed_dispatchFeasibleSet (M : MarketSpec) : IsClosed (dispatchFeasibleSet M) := by
  have hc : ∀ x : DispatchVar M.nT M.nK M.nMG,
      Continuous (fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦ v x) :=
    fun x ↦ PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) x
  let s1 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
    ⋂ t, {v | ∑ k, v (.pg t k) + ∑ i, v (.pex i t) = ∑ j, M.netLoad t j}
  let s2 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
    ⋂ t, {v | M.resReq t ≤ ∑ k, v (.rg t k) + ∑ i, v (.rup i t)}
  let s3 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
    ⋂ t, ⋂ k, {v | v (.pg t k) + v (.rg t k) ≤ M.genCap t k}
  let s4 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) := ⋂ t, ⋂ k, {v | 0 ≤ v (.pg t k)}
  let s5 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) := ⋂ t, ⋂ k, {v | 0 ≤ v (.rg t k)}
  let s6 : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :=
    ⋂ t, ⋂ l, {v | |lineFlow M (dispISO M v) t l| ≤ M.lineLimit l}
  have hi1 : IsClosed s1 :=
    isClosed_iInter fun t ↦ isClosed_eq ((continuous_finsetSum _ fun k _ ↦ hc (.pg t k)).add
      (continuous_finsetSum _ fun i _ ↦ hc (.pex i t))) continuous_const
  have hi2 : IsClosed s2 :=
    isClosed_iInter fun t ↦ isClosed_le continuous_const
      ((continuous_finsetSum _ fun k _ ↦ hc (.rg t k)).add
        (continuous_finsetSum _ fun i _ ↦ hc (.rup i t)))
  have hi3 : IsClosed s3 :=
    isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
      isClosed_le ((hc (.pg t k)).add (hc (.rg t k))) continuous_const
  have hi4 : IsClosed s4 :=
    isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ isClosed_le continuous_const (hc (.pg t k))
  have hi5 : IsClosed s5 :=
    isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ isClosed_le continuous_const (hc (.rg t k))
  have hi6 : IsClosed s6 :=
    isClosed_iInter fun t ↦ isClosed_iInter fun l ↦
      isClosed_le (continuous_lineFlow_dispISO M t l).abs continuous_const
  have h_iso : IsClosed {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
      IsISODeterministicFeasible M (dispISO M v)} := by
    rw [show {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
        IsISODeterministicFeasible M (dispISO M v)} = ((((s1 ∩ s2) ∩ s3) ∩ s4) ∩ s5) ∩ s6 by
      ext v
      simp only [s1, s2, s3, s4, s5, s6, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
        isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
      tauto]
    exact ((((hi1.inter hi2).inter hi3).inter hi4).inter hi5).inter hi6
  have h_mg : IsClosed {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
      ∀ i, IsMGLowerFeasible M i (fun t ↦ v (.ps i t))
        (fun t ↦ v (.pex i t)) (fun t ↦ v (.rup i t))} := by
    rw [show {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) | ∀ i, IsMGLowerFeasible M i
        (fun t ↦ v (.ps i t)) (fun t ↦ v (.pex i t)) (fun t ↦ v (.rup i t))} =
        (⋂ i, ⋂ t, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
          v (.pex i t) + v (.ps i t) = M.mgNetLoad t i}) ∩
        (⋂ i, ⋂ t, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
          -M.psMin ≤ v (.ps i t) ∧ v (.ps i t) ≤ M.psMax}) ∩
        (⋂ i, ⋂ t, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
          0 ≤ v (.rup i t) ∧ v (.rup i t) ≤ M.gamma * v (.ps i t)}) by
      ext v; simp only [Set.mem_ofPred_eq, isMGLowerFeasible_iff, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨fun i t ↦ (h i).1 t, fun i t ↦ (h i).2.1 t⟩, fun i t ↦ (h i).2.2 t⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩]
    exact ((isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        isClosed_eq ((hc (.pex i t)).add (hc (.ps i t))) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        (isClosed_le continuous_const (hc (.ps i t))).inter
          (isClosed_le (hc (.ps i t)) continuous_const))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        (isClosed_le continuous_const (hc (.rup i t))).inter
          (isClosed_le (hc (.rup i t)) (continuous_const.mul (hc (.ps i t)))))
  have h_dro : IsClosed {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
      ∀ i, IsM2LinearDRO M i (fun t ↦ v (.rup i t)) (v (.lL i))} := by
    rw [show {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) | ∀ i, IsM2LinearDRO M i
        (fun t ↦ v (.rup i t)) (v (.lL i))} =
        (⋂ i, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) | 0 ≤ v (.lL i)}) ∩
        (⋂ i, ⋂ t, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) |
          -v (.lL i) ≤ M.dt * v (.rup i t) * M.voll i ∧
          M.dt * v (.rup i t) * M.voll i ≤ v (.lL i)}) by
      ext v
      simp only [Set.mem_ofPred_eq, isM2LinearDRO_iff_bounds, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i t ↦ (h i).2 t⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hc (.lL i))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        (isClosed_le (hc (.lL i)).neg
            ((continuous_const.mul (hc (.rup i t))).mul continuous_const)).inter
          (isClosed_le ((continuous_const.mul (hc (.rup i t))).mul continuous_const) (hc (.lL i))))
  rw [show dispatchFeasibleSet M = {v | IsISODeterministicFeasible M (dispISO M v)} ∩
      {v | ∀ i, IsMGLowerFeasible M i (fun t ↦ v (.ps i t)) (fun t ↦ v (.pex i t))
        (fun t ↦ v (.rup i t))} ∩
      {v | ∀ i, IsM2LinearDRO M i (fun t ↦ v (.rup i t)) (v (.lL i))} by
    ext v; simp only [mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
  exact (h_iso.inter h_mg).inter h_dro

private lemma mem_closedBall_of_abs_le {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ a, |v a| ≤ R) :
    v ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (Real.sqrt (Fintype.card ι) * R) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum : ∑ a : ι, ‖v a‖ ^ 2 ≤ ∑ _a : ι, R ^ 2 := Finset.sum_le_sum fun a _ ↦ by
      rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [h a, abs_nonneg (v a)]) (h a)
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hR)

/-- Convexity of `dispatchBoxFeasibleSet M lMax`. -/
theorem convex_dispatchBoxFeasibleSet (M : MarketSpec) (lMax : ℝ) :
    Convex ℝ (dispatchBoxFeasibleSet M lMax) := by
  rw [show dispatchBoxFeasibleSet M lMax = dispatchFeasibleSet M ∩
      ⋂ i : Fin M.nMG, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) | v (.lL i) ≤ lMax} by
    ext; simp [mem_dispatchBoxFeasibleSet_iff]]
  exact (convex_dispatchFeasibleSet M).inter <| convex_iInter fun i u hu v hv a b ha hb hab ↦ by
    have h1 : u (.lL i) ≤ lMax := hu; have h2 : v (.lL i) ≤ lMax := hv
    change a * u (.lL i) + b * v (.lL i) ≤ lMax
    have hl : lMax = a * lMax + b * lMax := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Closedness of `dispatchBoxFeasibleSet M lMax`. -/
theorem isClosed_dispatchBoxFeasibleSet (M : MarketSpec) (lMax : ℝ) :
    IsClosed (dispatchBoxFeasibleSet M lMax) := by
  rw [show dispatchBoxFeasibleSet M lMax = dispatchFeasibleSet M ∩
      ⋂ i : Fin M.nMG, {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) | v (.lL i) ≤ lMax} by
    ext; simp [mem_dispatchBoxFeasibleSet_iff]]
  exact (isClosed_dispatchFeasibleSet M).inter <| isClosed_iInter fun i ↦
    isClosed_le (PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) (.lL i))
      continuous_const

private noncomputable def dispBoxBound (M : MarketSpec) (lMax : ℝ) : ℝ :=
  (∑ t : Fin M.nT, ∑ k : Fin M.nK, |M.genCap t k|) +
    (∑ t : Fin M.nT, ∑ i : Fin M.nMG, |M.mgNetLoad t i|) +
    |M.psMin| + |M.psMax| + |M.gamma * M.psMax| + |lMax| + 1

private lemma dispBoxBound_nonneg (M : MarketSpec) (lMax : ℝ) : 0 ≤ dispBoxBound M lMax := by
  have : 0 ≤ ∑ t : Fin M.nT, ∑ k : Fin M.nK, |M.genCap t k| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have : 0 ≤ ∑ t : Fin M.nT, ∑ i : Fin M.nMG, |M.mgNetLoad t i| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp [dispBoxBound]; positivity

private lemma dispatchBox_coord_bound (M : MarketSpec) (hgamma : 0 ≤ M.gamma) (lMax : ℝ)
    {v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)}
    (hv : v ∈ dispatchBoxFeasibleSet M lMax) :
    ∀ x : DispatchVar M.nT M.nK M.nMG, |v x| ≤ dispBoxBound M lMax := by
  have hcap_nn : 0 ≤ ∑ t : Fin M.nT, ∑ k : Fin M.nK, |M.genCap t k| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnl_nn : 0 ≤ ∑ t : Fin M.nT, ∑ i : Fin M.nMG, |M.mgNetLoad t i| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [mem_dispatchBoxFeasibleSet_iff, mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff] at hv
  rcases hv with ⟨⟨hiso, hmg, hdro⟩, hlL_le⟩
  rw [isISODeterministicFeasible_iff, isThermalCapFeasible_iff, isThermalNonneg_iff] at hiso
  have hps_bd : ∀ i t, |v (.ps i t)| ≤ |M.psMin| + |M.psMax| := fun i t ↦ by
    have h := (isMGLowerFeasible_iff _ _ _ _ _).mp (hmg i)
    have hlo : -M.psMin ≤ v (.ps i t) := (h.2.1 t).1
    have hhi : v (.ps i t) ≤ M.psMax := (h.2.1 t).2
    exact abs_le.mpr ⟨by linarith [le_abs_self M.psMin, abs_nonneg M.psMax],
      by linarith [le_abs_self M.psMax, abs_nonneg M.psMin]⟩
  have hcap_bd : ∀ t k, |M.genCap t k| ≤ ∑ t', ∑ k', |M.genCap t' k'| := fun t k ↦
    (Finset.single_le_sum (f := fun k' ↦ |M.genCap t k'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun t' ↦ ∑ k', |M.genCap t' k'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t))
  dsimp [dispBoxBound]
  intro x; rcases x with ⟨t, k⟩ | ⟨t, k⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | i
  · rw [abs_of_nonneg (hiso.2.2.2.1.1 t k)]
    linarith [hiso.2.2.2.1.2 t k, hiso.2.2.1 t k, hcap_bd t k, le_abs_self (M.genCap t k),
      abs_nonneg M.psMin, abs_nonneg M.psMax, abs_nonneg (M.gamma * M.psMax), abs_nonneg lMax]
  · rw [abs_of_nonneg (hiso.2.2.2.1.2 t k)]
    linarith [hiso.2.2.2.1.1 t k, hiso.2.2.1 t k, hcap_bd t k, le_abs_self (M.genCap t k),
      abs_nonneg M.psMin, abs_nonneg M.psMax, abs_nonneg (M.gamma * M.psMax), abs_nonneg lMax]
  · have hmg_i := (isMGLowerFeasible_iff _ _ _ _ _).mp (hmg i)
    have hnl : |M.mgNetLoad t i| ≤ ∑ t', ∑ i', |M.mgNetLoad t' i'| :=
      (Finset.single_le_sum (f := fun i' ↦ |M.mgNetLoad t i'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun t' ↦ ∑ i', |M.mgNetLoad t' i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t))
    have hbal : v (.pex i t) + v (.ps i t) = M.mgNetLoad t i := hmg_i.1 t
    rw [show v (.pex i t) = M.mgNetLoad t i - v (.ps i t) by linarith]
    exact (abs_sub _ _).trans
      (by linarith [hps_bd i t, abs_nonneg (M.gamma * M.psMax), abs_nonneg lMax])
  · have hmg_i := (isMGLowerFeasible_iff _ _ _ _ _).mp (hmg i)
    have hup : v (.rup i t) ≤ M.gamma * M.psMax :=
      (hmg_i.2.2 t).2.trans (mul_le_mul_of_nonneg_left (hmg_i.2.1 t).2 hgamma)
    rw [abs_of_nonneg (hmg_i.2.2 t).1]
    linarith [le_abs_self (M.gamma * M.psMax), abs_nonneg M.psMin, abs_nonneg M.psMax,
      abs_nonneg lMax]
  · exact (hps_bd i t).trans (by linarith [abs_nonneg (M.gamma * M.psMax), abs_nonneg lMax])
  · rw [abs_of_nonneg ((isM2LinearDRO_iff_bounds M i _ _).mp (hdro i)).1]
    have hl : v (.lL i) ≤ lMax := hlL_le i
    linarith [le_abs_self lMax, abs_nonneg M.psMin, abs_nonneg M.psMax,
      abs_nonneg (M.gamma * M.psMax)]

/-- Compactness of `dispatchBoxFeasibleSet M lMax` whenever `0 ≤ M.gamma`. -/
theorem isCompact_dispatchBoxFeasibleSet (M : MarketSpec) (hgamma : 0 ≤ M.gamma) (lMax : ℝ) :
    IsCompact (dispatchBoxFeasibleSet M lMax) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG))
    (Real.sqrt (Fintype.card (DispatchVar M.nT M.nK M.nMG)) *
      dispBoxBound M lMax)).of_isClosed_subset
    (isClosed_dispatchBoxFeasibleSet M lMax) fun _ hv ↦
      mem_closedBall_of_abs_le (dispBoxBound_nonneg M lMax)
        (dispatchBox_coord_bound M hgamma lMax hv)

private lemma coupledGameBox_eq_inter (M : MarketSpec) (lMax piRLo piRHi piELo piEHi : ℝ) :
    coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi =
      coupledToDispatchLM M.nT M.nK M.nMG ⁻¹' dispatchBoxFeasibleSet M lMax ∩
        (⋂ i, {v | v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi}) ∩
        (⋂ i, {v | v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi}) := by
  ext v
  simp [coupledToDispatchLM, mem_coupledGameBoxFeasibleSet_iff, mem_dispatchBoxFeasibleSet_iff]
  tauto

/-- Convexity of `coupledGameFeasibleSet M`. -/
theorem convex_coupledGameFeasibleSet (M : MarketSpec) : Convex ℝ (coupledGameFeasibleSet M) :=
  (convex_dispatchFeasibleSet M).linear_preimage (coupledToDispatchLM M.nT M.nK M.nMG)

/-- Closedness of `coupledGameFeasibleSet M`. -/
theorem isClosed_coupledGameFeasibleSet (M : MarketSpec) : IsClosed (coupledGameFeasibleSet M) :=
  (isClosed_dispatchFeasibleSet M).preimage
    (coupledToDispatchLM M.nT M.nK M.nMG).continuous_of_finiteDimensional

/-- Convexity of `coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi`. -/
theorem convex_coupledGameBoxFeasibleSet (M : MarketSpec) (lMax piRLo piRHi piELo piEHi : ℝ) :
    Convex ℝ (coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi) := by
  rw [coupledGameBox_eq_inter]
  exact (((convex_dispatchBoxFeasibleSet M lMax).linear_preimage
      (coupledToDispatchLM M.nT M.nK M.nMG)).inter <| convex_iInter fun i ↦
    (convex_Icc piRLo piRHi).linear_preimage ⟨⟨fun v ↦ v (Sum.inr (Sum.inl i)), fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩).inter <| convex_iInter fun i ↦
    (convex_Icc piELo piEHi).linear_preimage ⟨⟨fun v ↦ v (Sum.inr (Sum.inr i)), fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩

/-- Closedness of `coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi`. -/
theorem isClosed_coupledGameBoxFeasibleSet (M : MarketSpec) (lMax piRLo piRHi piELo piEHi : ℝ) :
    IsClosed (coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi) := by
  have hc : ∀ x : CoupledGameVar M.nT M.nK M.nMG,
      Continuous (fun v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) ↦ v x) :=
    fun x ↦ PiLp.continuous_apply 2 (fun _ : CoupledGameVar M.nT M.nK M.nMG ↦ ℝ) x
  rw [coupledGameBox_eq_inter]
  exact (((isClosed_dispatchBoxFeasibleSet M lMax).preimage
      (coupledToDispatchLM M.nT M.nK M.nMG).continuous_of_finiteDimensional).inter <|
    isClosed_iInter fun i ↦ isClosed_Icc.preimage (hc (Sum.inr (Sum.inl i)))).inter <|
    isClosed_iInter fun i ↦ isClosed_Icc.preimage (hc (Sum.inr (Sum.inr i)))

/-- Compactness of `coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi` when `0 ≤ M.gamma`. -/
theorem isCompact_coupledGameBoxFeasibleSet (M : MarketSpec) (hgamma : 0 ≤ M.gamma)
    (lMax piRLo piRHi piELo piEHi : ℝ) :
    IsCompact (coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi) := by
  let R : ℝ := dispBoxBound M lMax + max |piRLo| |piRHi| + max |piELo| |piEHi|
  have hR : 0 ≤ R := by have := dispBoxBound_nonneg M lMax; positivity
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG))
    (Real.sqrt (Fintype.card (CoupledGameVar M.nT M.nK M.nMG)) * R)).of_isClosed_subset
    (isClosed_coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi) fun v hv ↦
      mem_closedBall_of_abs_le hR fun a ↦ ?_
  rcases a with d | i | i
  · exact (dispatchBox_coord_bound M hgamma lMax ⟨hv.1, hv.2.1⟩ d).trans
      (by linarith [le_max_left |piRLo| |piRHi|, abs_nonneg piRLo, le_max_left |piELo| |piEHi|,
        abs_nonneg piELo])
  · have hi := hv.2.2.1 i
    have habs : |v (Sum.inr (Sum.inl i))| ≤ max |piRLo| |piRHi| := abs_le.mpr
      ⟨by linarith [hi.1, neg_abs_le piRLo, le_max_left |piRLo| |piRHi|],
       by linarith [hi.2, le_abs_self piRHi, le_max_right |piRLo| |piRHi|]⟩
    linarith [dispBoxBound_nonneg M lMax, le_max_left |piELo| |piEHi|, abs_nonneg piELo]
  · have hi := hv.2.2.2 i
    have habs : |v (Sum.inr (Sum.inr i))| ≤ max |piELo| |piEHi| := abs_le.mpr
      ⟨by linarith [hi.1, neg_abs_le piELo, le_max_left |piELo| |piEHi|],
       by linarith [hi.2, le_abs_self piEHi, le_max_right |piELo| |piEHi|]⟩
    linarith [dispBoxBound_nonneg M lMax, le_max_left |piRLo| |piRHi|, abs_nonneg piRLo]

/-- Convexity of `dispatchCVaRFeasibleSet M epsInd`. -/
theorem convex_dispatchCVaRFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) :
    Convex ℝ (dispatchCVaRFeasibleSet M epsInd) := by
  let L : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) →ₗ[ℝ] (Fin M.nMG → Fin M.nT → ℝ) :=
    { toFun := fun v i t ↦ v (.rup i t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : dispatchCVaRFeasibleSet M epsInd =
      dispatchFeasibleSet M ∩
        L ⁻¹' {rup : Fin M.nMG → Fin M.nT → ℝ |
          ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} := by
    ext v; rfl
  rw [heq]
  exact (convex_dispatchFeasibleSet M).inter
    ((convex_setOf_exists_isCVaRRepaired M epsInd).linear_preimage L)

/-- Closedness of `dispatchCVaRFeasibleSet M epsInd` under `0 < M.nS`, `0 ≤ M.nu`, and
`∀ i, epsInd i ∈ Set.Ioc 0 1`. -/
theorem isClosed_dispatchCVaRFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1) :
    IsClosed (dispatchCVaRFeasibleSet M epsInd) := by
  let L : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) → (Fin M.nMG → Fin M.nT → ℝ) :=
    fun v i t ↦ v (.rup i t)
  have heq : dispatchCVaRFeasibleSet M epsInd =
      dispatchFeasibleSet M ∩
        L ⁻¹' {rup : Fin M.nMG → Fin M.nT → ℝ |
          ∃ c : CVaRAux M.nMG M.nS, IsCVaRRepaired M rup epsInd c} := by
    ext v; rfl
  have hL : Continuous L := continuous_pi fun i ↦ continuous_pi fun t ↦
    PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) (.rup i t)
  rw [heq]
  exact (isClosed_dispatchFeasibleSet M).inter
    ((isClosed_setOf_exists_isCVaRRepaired M hnS hnu heps).preimage hL)

/-- Convexity of `dispatchCVaRBoxFeasibleSet M epsInd lMax`. -/
theorem convex_dispatchCVaRBoxFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) (lMax : ℝ) :
    Convex ℝ (dispatchCVaRBoxFeasibleSet M epsInd lMax) := by
  have heq : dispatchCVaRBoxFeasibleSet M epsInd lMax =
      dispatchCVaRFeasibleSet M epsInd ∩ ⋂ i, {v | v (.lL i) ≤ lMax} := by
    ext v; simp [mem_dispatchCVaRBoxFeasibleSet_iff]
  rw [heq]
  exact (convex_dispatchCVaRFeasibleSet M epsInd).inter <| convex_iInter fun i ↦
    (convex_Iic lMax).linear_preimage
      { toFun := fun v : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) ↦ v (.lL i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Closedness of `dispatchCVaRBoxFeasibleSet M epsInd lMax`. -/
theorem isClosed_dispatchCVaRBoxFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (lMax : ℝ) :
    IsClosed (dispatchCVaRBoxFeasibleSet M epsInd lMax) := by
  have heq : dispatchCVaRBoxFeasibleSet M epsInd lMax =
      dispatchCVaRFeasibleSet M epsInd ∩ ⋂ i, {v | v (.lL i) ≤ lMax} := by
    ext v; simp [mem_dispatchCVaRBoxFeasibleSet_iff]
  rw [heq]
  exact (isClosed_dispatchCVaRFeasibleSet M hnS hnu heps).inter <| isClosed_iInter fun i ↦
    isClosed_le (PiLp.continuous_apply 2 (fun _ : DispatchVar M.nT M.nK M.nMG ↦ ℝ) (.lL i))
      continuous_const

/-- Compactness of `dispatchCVaRBoxFeasibleSet M epsInd lMax`. -/
theorem isCompact_dispatchCVaRBoxFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (hgamma : 0 ≤ M.gamma) (lMax : ℝ) :
    IsCompact (dispatchCVaRBoxFeasibleSet M epsInd lMax) :=
  (isCompact_dispatchBoxFeasibleSet M hgamma lMax).of_isClosed_subset
    (isClosed_dispatchCVaRBoxFeasibleSet M hnS hnu heps lMax)
    fun _ hv ↦ ⟨hv.1.1, hv.2⟩

private lemma coupledGameCVaRBox_eq_inter (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (lMax piRLo piRHi piELo piEHi : ℝ) :
    coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi =
      coupledToDispatchLM M.nT M.nK M.nMG ⁻¹' dispatchCVaRBoxFeasibleSet M epsInd lMax ∩
        (⋂ i, {v | v (Sum.inr (Sum.inl i)) ∈ Set.Icc piRLo piRHi}) ∩
        (⋂ i, {v | v (Sum.inr (Sum.inr i)) ∈ Set.Icc piELo piEHi}) := by
  ext v
  simp [coupledToDispatchLM, mem_coupledGameCVaRBoxFeasibleSet_iff,
    mem_dispatchCVaRBoxFeasibleSet_iff]
  tauto

/-- Convexity of `coupledGameCVaRFeasibleSet M epsInd`. -/
theorem convex_coupledGameCVaRFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ) :
    Convex ℝ (coupledGameCVaRFeasibleSet M epsInd) :=
  (convex_dispatchCVaRFeasibleSet M epsInd).linear_preimage (coupledToDispatchLM M.nT M.nK M.nMG)

/-- Closedness of `coupledGameCVaRFeasibleSet M epsInd`. -/
theorem isClosed_coupledGameCVaRFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1) :
    IsClosed (coupledGameCVaRFeasibleSet M epsInd) :=
  (isClosed_dispatchCVaRFeasibleSet M hnS hnu heps).preimage
    (coupledToDispatchLM M.nT M.nK M.nMG).continuous_of_finiteDimensional

/-- Convexity of `coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi`. -/
theorem convex_coupledGameCVaRBoxFeasibleSet (M : MarketSpec) (epsInd : Fin M.nMG → ℝ)
    (lMax piRLo piRHi piELo piEHi : ℝ) :
    Convex ℝ (coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi) := by
  rw [coupledGameCVaRBox_eq_inter]
  exact (((convex_dispatchCVaRBoxFeasibleSet M epsInd lMax).linear_preimage
      (coupledToDispatchLM M.nT M.nK M.nMG)).inter <| convex_iInter fun i ↦
    (convex_Icc piRLo piRHi).linear_preimage ⟨⟨fun v ↦ v (Sum.inr (Sum.inl i)), fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩).inter <| convex_iInter fun i ↦
    (convex_Icc piELo piEHi).linear_preimage ⟨⟨fun v ↦ v (Sum.inr (Sum.inr i)), fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩

/-- Closedness of `coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi`. -/
theorem isClosed_coupledGameCVaRBoxFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (lMax piRLo piRHi piELo piEHi : ℝ) :
    IsClosed (coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi) := by
  have hc : ∀ x : CoupledGameVar M.nT M.nK M.nMG,
      Continuous (fun v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) ↦ v x) :=
    fun x ↦ PiLp.continuous_apply 2 (fun _ : CoupledGameVar M.nT M.nK M.nMG ↦ ℝ) x
  rw [coupledGameCVaRBox_eq_inter]
  exact (((isClosed_dispatchCVaRBoxFeasibleSet M hnS hnu heps lMax).preimage
      (coupledToDispatchLM M.nT M.nK M.nMG).continuous_of_finiteDimensional).inter <|
    isClosed_iInter fun i ↦ isClosed_Icc.preimage (hc (Sum.inr (Sum.inl i)))).inter <|
    isClosed_iInter fun i ↦ isClosed_Icc.preimage (hc (Sum.inr (Sum.inr i)))

/-- Compactness of `coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi`. -/
theorem isCompact_coupledGameCVaRBoxFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS) (hnu : 0 ≤ M.nu)
    {epsInd : Fin M.nMG → ℝ} (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (hgamma : 0 ≤ M.gamma) (lMax piRLo piRHi piELo piEHi : ℝ) :
    IsCompact (coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi) :=
  (isCompact_coupledGameBoxFeasibleSet M hgamma lMax piRLo piRHi piELo piEHi).of_isClosed_subset
    (isClosed_coupledGameCVaRBoxFeasibleSet M hnS hnu heps lMax piRLo piRHi piELo piEHi)
    fun _ hv ↦ ⟨hv.1.1, hv.2⟩

/-- Every vector in `coupledGameCVaRFeasibleSet M epsInd` satisfies full upper-level ISO
feasibility (`IsISOFeasible`, combining deterministic network limits with `IsDRJCCCompliant`) and
individual `IsDRCCCompliant` under Bonferroni summation `∑ i, epsInd i ≤ M.epsJot`. -/
theorem isISOFeasible_of_mem_coupledGameCVaRFeasibleSet (M : MarketSpec) (hnS : 0 < M.nS)
    (hnu : 0 ≤ M.nu) {epsInd : Fin M.nMG → ℝ}
    (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin M.nMG, epsInd i ≤ M.epsJot)
    {v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)}
    (hv : v ∈ coupledGameCVaRFeasibleSet M epsInd) :
    let x : ISODecision M.nK M.nMG M.nT :=
      ⟨fun t k ↦ v (Sum.inl (.pg t k)), fun t k ↦ v (Sum.inl (.rg t k)),
       fun i ↦ v (Sum.inr (Sum.inl i)), fun i t ↦ v (Sum.inl (.rup i t)),
       fun i ↦ v (Sum.inr (Sum.inr i)), fun i t ↦ v (Sum.inl (.pex i t))⟩
    IsISOFeasible M x ∧ ∀ i : Fin M.nMG, IsDRCCCompliant M i (x.Rup i) (epsInd i) := by
  intro x
  obtain ⟨hdet, c, hc⟩ := hv
  have hisoDet : IsISODeterministicFeasible M x := by
    refine ⟨?_, ?_, hdet.1.2.2.1, hdet.1.2.2.2.1, ?_⟩
    · exact hdet.1.1
    · exact hdet.1.2.1
    · intro t l
      simpa only [x, lineFlow_def, mgInjection_def, coupledToDispatchLM_apply] using
        hdet.1.2.2.2.2 t l
  have hdrcc : ∀ i : Fin M.nMG, IsDRCCCompliant M i (x.Rup i) (epsInd i) :=
    fun i ↦ isDRCCCompliant_of_isCVaRRepaired hnS hnu heps hc i
  have hdrjcc : IsDRJCCCompliant M x.Rup :=
    isDRJCCCompliant_of_isCVaRRepaired_bonferroni hnS hnu heps hsum hc
  exact ⟨⟨hisoDet, hdrjcc⟩, hdrcc⟩

end CarriersAndFeasibility

/-! ### 2. True game map, skew-symmetric coupling, and as-written Jacobian -/

section GameMapAndJacobian

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact Fréchet gradient of the quadratic objective `x ↦ Optimization.qpObj H g x.ofLp` at
`WithLp.toLp 2 p` for any symmetric Hessian matrix `H`. -/
theorem hasGradientAt_qpObj_ofLp {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (g p : ι → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ Optimization.qpObj H g x.ofLp)
      (WithLp.toLp 2 (g + H *ᵥ p)) (WithLp.toLp 2 p) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, |H i j|
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (div_pos hε hC1)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem : Optimization.qpObj H g (WithLp.toLp 2 p + h).ofLp - Optimization.qpObj H g p -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (g + H *ᵥ p))) h =
      (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)) := by
    rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct]
    change Optimization.qpObj H g (p + h.ofLp) - Optimization.qpObj H g p -
      (g + H *ᵥ p) ⬝ᵥ h.ofLp = _
    rw [Optimization.qpObj_add hH g p h.ofLp]; ring
  have hbound : |h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)| ≤ (∑ i : ι, ∑ j : ι, |H i j|) * ‖h‖ ^ 2 := by
    have heq : h.ofLp ⬝ᵥ (H *ᵥ h.ofLp) = ∑ i : ι, ∑ j : ι, H i j * (h.ofLp i * h.ofLp j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; simp only [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j)
          (abs_nonneg _) (norm_nonneg h)) (abs_nonneg _)
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    simpa [mul_div_assoc] using (div_le_iff₀ hC1).mpr (by nlinarith : C * ε ≤ ε * (C + 1))
  change ‖Optimization.qpObj H g (WithLp.toLp 2 p + h).ofLp - Optimization.qpObj H g p -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (g + H *ᵥ p))) h‖ ≤ ε * ‖h‖
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)| ≤ C * ‖h‖ ^ 2 := by
        simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ ≤ C * (ε / (C + 1)) * ‖h‖ := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh_lt.le hC_nn) (norm_nonneg h)
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg h)

/-- Diagonal entries of `dispatchPrimalHessian M`. -/
@[expose] def dispatchPrimalDiag (M : MarketSpec) : DispatchVar M.nT M.nK M.nMG → ℝ
  | .pg _ k => 2 * M.genCostQuad k * M.dt ^ 2
  | .ps i _ => 2 * M.mgCostquad i * M.dt ^ 2
  | _ => 0

/-- Definitional unfolding of `dispatchPrimalDiag`. -/
theorem dispatchPrimalDiag_def (M : MarketSpec) (x : DispatchVar M.nT M.nK M.nMG) :
    dispatchPrimalDiag M x = match x with
      | .pg _ k => 2 * M.genCostQuad k * M.dt ^ 2
      | .ps i _ => 2 * M.mgCostquad i * M.dt ^ 2
      | _ => 0 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_pg (M : MarketSpec) (t : Fin M.nT) (k : Fin M.nK) :
    dispatchPrimalDiag M (.pg t k) = 2 * M.genCostQuad k * M.dt ^ 2 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_rg (M : MarketSpec) (t : Fin M.nT) (k : Fin M.nK) :
    dispatchPrimalDiag M (.rg t k) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_pex (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalDiag M (.pex i t) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_rup (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalDiag M (.rup i t) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_ps (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalDiag M (.ps i t) = 2 * M.mgCostquad i * M.dt ^ 2 := rfl

@[simp, grind =] theorem dispatchPrimalDiag_lL (M : MarketSpec) (i : Fin M.nMG) :
    dispatchPrimalDiag M (.lL i) = 0 := rfl

/-- Diagonal Hessian matrix for the primal dispatch-and-DRO integrable map. -/
@[expose] def dispatchPrimalHessian (M : MarketSpec) :
    Matrix (DispatchVar M.nT M.nK M.nMG) (DispatchVar M.nT M.nK M.nMG) ℝ :=
  Matrix.diagonal (dispatchPrimalDiag M)

/-- Definitional unfolding of `dispatchPrimalHessian`. -/
theorem dispatchPrimalHessian_def (M : MarketSpec) :
    dispatchPrimalHessian M = Matrix.diagonal (dispatchPrimalDiag M) := rfl

@[simp, grind =] theorem dispatchPrimalHessian_apply (M : MarketSpec)
    (a b : DispatchVar M.nT M.nK M.nMG) :
    dispatchPrimalHessian M a b = if a = b then dispatchPrimalDiag M a else 0 := by
  rw [dispatchPrimalHessian_def, Matrix.diagonal_apply]

/-- Constant linear cost vector for the primal dispatch-and-DRO integrable map. -/
@[expose] noncomputable def dispatchPrimalConst (M : MarketSpec) : DispatchVar M.nT M.nK M.nMG → ℝ
  | .rg _ k => M.dt * M.genCostRes k
  | .rup i t => M.dt * M.mgCostRes i +
      (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t)
  | .lL _ => M.nu
  | _ => 0

/-- Definitional unfolding of `dispatchPrimalConst`. -/
theorem dispatchPrimalConst_def (M : MarketSpec) (x : DispatchVar M.nT M.nK M.nMG) :
    dispatchPrimalConst M x = match x with
      | .rg _ k => M.dt * M.genCostRes k
      | .rup i t => M.dt * M.mgCostRes i +
          (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t)
      | .lL _ => M.nu
      | _ => 0 := rfl

@[simp, grind =] theorem dispatchPrimalConst_pg (M : MarketSpec) (t : Fin M.nT) (k : Fin M.nK) :
    dispatchPrimalConst M (.pg t k) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalConst_rg (M : MarketSpec) (t : Fin M.nT) (k : Fin M.nK) :
    dispatchPrimalConst M (.rg t k) = M.dt * M.genCostRes k := rfl

@[simp, grind =] theorem dispatchPrimalConst_pex (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalConst M (.pex i t) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalConst_rup (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalConst M (.rup i t) = M.dt * M.mgCostRes i +
      (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) := rfl

@[simp, grind =] theorem dispatchPrimalConst_ps (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchPrimalConst M (.ps i t) = 0 := rfl

@[simp, grind =] theorem dispatchPrimalConst_lL (M : MarketSpec) (i : Fin M.nMG) :
    dispatchPrimalConst M (.lL i) = M.nu := rfl

/-- True Jacobian matrix of the coupled ISO and microgrid game map, combining
`dispatchPrimalHessian M` with skew-symmetric price-quantity blocks `[0, Δt; -Δt, 0]` and
`[0, -Δt; Δt, 0]`. -/
@[expose] def dispatchGameMatrix (M : MarketSpec) :
    Matrix (CoupledGameVar M.nT M.nK M.nMG) (CoupledGameVar M.nT M.nK M.nMG) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl x, Sum.inl y => dispatchPrimalHessian M x y
    | Sum.inr (Sum.inl i), Sum.inl (.rup i' _) => if i = i' then M.dt else 0
    | Sum.inl (.rup i _), Sum.inr (Sum.inl i') => if i = i' then -M.dt else 0
    | Sum.inr (Sum.inr i), Sum.inl (.pex i' _) => if i = i' then -M.dt else 0
    | Sum.inl (.pex i _), Sum.inr (Sum.inr i') => if i = i' then M.dt else 0
    | _, _ => 0

/-- Definitional unfolding of `dispatchGameMatrix`. -/
theorem dispatchGameMatrix_def (M : MarketSpec) :
    dispatchGameMatrix M = Matrix.of fun a b ↦
      match a, b with
      | Sum.inl x, Sum.inl y => dispatchPrimalHessian M x y
      | Sum.inr (Sum.inl i), Sum.inl (.rup i' _) => if i = i' then M.dt else 0
      | Sum.inl (.rup i _), Sum.inr (Sum.inl i') => if i = i' then -M.dt else 0
      | Sum.inr (Sum.inr i), Sum.inl (.pex i' _) => if i = i' then -M.dt else 0
      | Sum.inl (.pex i _), Sum.inr (Sum.inr i') => if i = i' then M.dt else 0
      | _, _ => 0 := rfl

/-- Diagonal entries of the symmetric part of `dispatchGameMatrix M`. -/
@[expose] def dispatchGameSymmDiag (M : MarketSpec) : CoupledGameVar M.nT M.nK M.nMG → ℝ :=
  Sum.elim (dispatchPrimalDiag M) 0

/-- Definitional unfolding of `dispatchGameSymmDiag`. -/
theorem dispatchGameSymmDiag_def (M : MarketSpec) :
    dispatchGameSymmDiag M = Sum.elim (dispatchPrimalDiag M) 0 := rfl

/-- Exact symmetric-part identity: `(1 / 2) • (dispatchGameMatrix M + (dispatchGameMatrix M)ᵀ)`
equals `Matrix.diagonal (dispatchGameSymmDiag M)`. -/
theorem symmPart_dispatchGameMatrix (M : MarketSpec) :
    (1 / 2 : ℝ) • (dispatchGameMatrix M + (dispatchGameMatrix M)ᵀ) =
      Matrix.diagonal (dispatchGameSymmDiag M) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    smul_eq_mul, dispatchGameSymmDiag_def M]
  rcases a with x | i | i <;> rcases b with y | j | j
  · simp only [dispatchGameMatrix, Matrix.of_apply, dispatchPrimalHessian, Matrix.diagonal_apply,
      Sum.inl.injEq, Sum.elim_inl]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  · cases x with
    | rup i _ =>
      by_cases h : i = j
      · subst h; simp [dispatchGameMatrix]
      · simp [dispatchGameMatrix, h, Ne.symm h]
    | _ => simp [dispatchGameMatrix]
  · cases x with
    | pex i _ =>
      by_cases h : i = j
      · subst h; simp [dispatchGameMatrix]
      · simp [dispatchGameMatrix, h, Ne.symm h]
    | _ => simp [dispatchGameMatrix]
  · cases y with
    | rup j _ =>
      by_cases h : i = j
      · subst h; simp [dispatchGameMatrix]
      · simp [dispatchGameMatrix, h, Ne.symm h]
    | _ => simp [dispatchGameMatrix]
  · simp [dispatchGameMatrix]
  · simp [dispatchGameMatrix]
  · cases y with
    | pex j _ =>
      by_cases h : i = j
      · subst h; simp [dispatchGameMatrix]
      · simp [dispatchGameMatrix, h, Ne.symm h]
    | _ => simp [dispatchGameMatrix]
  · simp [dispatchGameMatrix]
  · simp [dispatchGameMatrix]

/-- Constant affine drift vector of `coupledGameMap M`. -/
@[expose]
noncomputable def coupledGameConst (M : MarketSpec) : CoupledGameVar M.nT M.nK M.nMG → ℝ :=
  Sum.elim (dispatchPrimalConst M) 0

/-- Definitional unfolding of `coupledGameConst`. -/
theorem coupledGameConst_def (M : MarketSpec) :
    coupledGameConst M = Sum.elim (dispatchPrimalConst M) 0 := rfl

@[simp, grind =] theorem coupledGameConst_inl (M : MarketSpec)
    (d : DispatchVar M.nT M.nK M.nMG) :
    coupledGameConst M (Sum.inl d) = dispatchPrimalConst M d := rfl

@[simp, grind =] theorem coupledGameConst_inr (M : MarketSpec) (j : Fin M.nMG ⊕ Fin M.nMG) :
    coupledGameConst M (Sum.inr j) = 0 := rfl

/-- True affine coupled game operator `x ↦ dispatchGameMatrix M *ᵥ x + coupledGameConst M`. -/
@[expose] noncomputable def coupledGameMap (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) :=
  WithLp.toLp 2 (dispatchGameMatrix M *ᵥ x.ofLp + coupledGameConst M)

/-- Definitional unfolding of `coupledGameMap`. -/
theorem coupledGameMap_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    coupledGameMap M x =
      WithLp.toLp 2 (dispatchGameMatrix M *ᵥ x.ofLp + coupledGameConst M) := rfl

private lemma sum_ite_pair_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : α) (b : β) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if a = x ∧ b = y then f x y else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro _ _ hy; simp [Ne.symm hy]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro _ _ hx
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

@[simp, grind =] theorem coupledGameMap_apply_pg (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (t : Fin M.nT) (k : Fin M.nK) :
    coupledGameMap M x (Sum.inl (.pg t k)) =
      2 * M.genCostQuad k * M.dt ^ 2 * x (Sum.inl (.pg t k)) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.pg t k)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, dispatchPrimalConst, sum_ite_pair_eq]

@[simp, grind =] theorem coupledGameMap_apply_rg (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (t : Fin M.nT) (k : Fin M.nK) :
    coupledGameMap M x (Sum.inl (.rg t k)) = M.dt * M.genCostRes k := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.rg t k)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, dispatchPrimalConst]

@[simp, grind =] theorem coupledGameMap_apply_piR (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) :
    coupledGameMap M x (Sum.inr (Sum.inl i)) =
      ∑ t : Fin M.nT, M.dt * x (Sum.inl (.rup i t)) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inr (Sum.inl i)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp only [dispatchGameMatrix, coupledGameConst, Sum.elim_inr, Pi.zero_apply, add_zero,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem coupledGameMap_apply_rup (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) (t : Fin M.nT) :
    coupledGameMap M x (Sum.inl (.rup i t)) = M.dt * (M.mgCostRes i - x (Sum.inr (Sum.inl i))) +
      (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.rup i t)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp only [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, Sum.elim_inl, dispatchPrimalConst, Matrix.of_apply, ite_self, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem coupledGameMap_apply_piE (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) :
    coupledGameMap M x (Sum.inr (Sum.inr i)) =
      -(∑ t : Fin M.nT, M.dt * x (Sum.inl (.pex i t))) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inr (Sum.inr i)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp only [dispatchGameMatrix, coupledGameConst, Sum.elim_inr, Pi.zero_apply, add_zero,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [Finset.sum_neg_distrib]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem coupledGameMap_apply_pex (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) (t : Fin M.nT) :
    coupledGameMap M x (Sum.inl (.pex i t)) = M.dt * x (Sum.inr (Sum.inr i)) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.pex i t)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp only [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, Sum.elim_inl, dispatchPrimalConst, Matrix.of_apply, ite_self, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem coupledGameMap_apply_ps (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) (t : Fin M.nT) :
    coupledGameMap M x (Sum.inl (.ps i t)) =
      2 * M.mgCostquad i * M.dt ^ 2 * x (Sum.inl (.ps i t)) := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.ps i t)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, dispatchPrimalConst, sum_ite_pair_eq]

@[simp, grind =] theorem coupledGameMap_apply_lL (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) :
    coupledGameMap M x (Sum.inl (.lL i)) = M.nu := by
  change (dispatchGameMatrix M *ᵥ x.ofLp) (Sum.inl (.lL i)) + coupledGameConst M _ = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp [dispatchGameMatrix, dispatchPrimalHessian, Matrix.diagonal_apply, dispatchPrimalDiag,
    coupledGameConst, dispatchPrimalConst]

/-- Continuity of `coupledGameMap M`. -/
theorem continuous_coupledGameMap (M : MarketSpec) : Continuous (coupledGameMap M) := by
  refine (PiLp.continuous_toLp 2 (fun _ : CoupledGameVar M.nT M.nK M.nMG ↦ ℝ)).comp ?_
  refine continuous_pi fun a ↦ (continuous_finsetSum _ fun b _ ↦ continuous_const.mul
    (PiLp.continuous_apply 2 (fun _ : CoupledGameVar M.nT M.nK M.nMG ↦ ℝ) b)).add continuous_const

/-- Exact quadratic form cancellation of `dispatchGameMatrix M`. -/
theorem dotProduct_dispatchGameMatrix_mulVec (M : MarketSpec)
    (w : CoupledGameVar M.nT M.nK M.nMG → ℝ) : w ⬝ᵥ (dispatchGameMatrix M *ᵥ w) =
      (∑ t : Fin M.nT, ∑ k : Fin M.nK,
          2 * M.genCostQuad k * M.dt ^ 2 * (w (Sum.inl (.pg t k))) ^ 2) +
        ∑ i : Fin M.nMG, ∑ t : Fin M.nT,
          2 * M.mgCostquad i * M.dt ^ 2 * (w (Sum.inl (.ps i t))) ^ 2 := by
  have htr : w ⬝ᵥ ((dispatchGameMatrix M)ᵀ *ᵥ w) = w ⬝ᵥ (dispatchGameMatrix M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsym : w ⬝ᵥ (dispatchGameMatrix M *ᵥ w) =
      w ⬝ᵥ (((1 / 2 : ℝ) • (dispatchGameMatrix M + (dispatchGameMatrix M)ᵀ)) *ᵥ w) := by
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, htr]
    ring
  rw [hsym, symmPart_dispatchGameMatrix M, dotProduct]
  simp_rw [Matrix.mulVec_diagonal, dispatchGameSymmDiag]
  rw [Fintype.sum_sum_type, sum_dispatchVar]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, dispatchPrimalDiag]
  have h1 : ∀ t k, w (Sum.inl (.pg t k)) *
        (2 * M.genCostQuad k * M.dt ^ 2 * w (Sum.inl (.pg t k))) =
      2 * M.genCostQuad k * M.dt ^ 2 * w (Sum.inl (.pg t k)) ^ 2 := fun _ _ ↦ by ring
  have h2 : ∀ i t, w (Sum.inl (.ps i t)) *
        (2 * M.mgCostquad i * M.dt ^ 2 * w (Sum.inl (.ps i t))) =
      2 * M.mgCostquad i * M.dt ^ 2 * w (Sum.inl (.ps i t)) ^ 2 := fun _ _ ↦ by ring
  simp [h1, h2]

/-- Global monotonicity of `coupledGameMap M` when `0 ≤ M.genCostQuad k` and
`0 ≤ M.mgCostquad i`. -/
theorem isMonotoneOperatorOn_coupledGameMap (M : MarketSpec)
    (hgen : ∀ k : Fin M.nK, 0 ≤ M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i)
    (K : Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG))) :
    GameTheory.IsMonotoneOperatorOn K (coupledGameMap M) := by
  intro x _ y _
  have hdiff : (coupledGameMap M x - coupledGameMap M y).ofLp =
      dispatchGameMatrix M *ᵥ (x - y).ofLp := by
    ext a
    change (dispatchGameMatrix M *ᵥ x.ofLp + coupledGameConst M) a -
      (dispatchGameMatrix M *ᵥ y.ofLp + coupledGameConst M) a = _
    rw [Pi.add_apply, Pi.add_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [real_inner_comm, euclidean_inner_eq_dotProduct, hdiff, dotProduct_dispatchGameMatrix_mulVec]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hgen k)) (sq_nonneg _)) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hmg i)) (sq_nonneg _)) (sq_nonneg _))

/-- Failure of strict monotonicity of `coupledGameMap M` on `Set.univ`. -/
theorem not_isStrictlyMonotoneOperatorOn_coupledGameMap (M : MarketSpec)
    (hnT : 0 < M.nT) (hnK : 0 < M.nK) :
    ¬ GameTheory.IsStrictlyMonotoneOperatorOn
        (Set.univ : Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)))
        (coupledGameMap M) := by
  intro hstrict
  let e : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) :=
    EuclideanSpace.single (Sum.inl (.rg ⟨0, hnT⟩ ⟨0, hnK⟩)) 1
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) ↦
      v (Sum.inl (.rg ⟨0, hnT⟩ ⟨0, hnK⟩))) h0
    simp [e] at this
  have hpos := hstrict e (Set.mem_univ _) 0 (Set.mem_univ _) he_ne
  have hmap_eq : coupledGameMap M e = coupledGameMap M 0 := by
    ext a
    rcases a with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _) | _ | _ <;> simp [e]
  rw [hmap_eq, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Gradient verification: the `P^g` block of `coupledGameMap M` equals the gradient of
`isoObjective M` with respect to `P^g`. -/
theorem hasGradientAt_isoObjective_pg (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    HasGradientAt
      (fun pg : EuclideanSpace ℝ (Fin M.nT × Fin M.nK) ↦
        isoObjective M ⟨fun t k ↦ pg (t, k), fun t k ↦ x (Sum.inl (.rg t k)),
          fun i ↦ x (Sum.inr (Sum.inl i)), fun i t ↦ x (Sum.inl (.rup i t)),
          fun i ↦ x (Sum.inr (Sum.inr i)), fun i t ↦ x (Sum.inl (.pex i t))⟩)
      (WithLp.toLp 2 fun (t, k) ↦ coupledGameMap M x (Sum.inl (.pg t k)))
      (WithLp.toLp 2 fun (t, k) ↦ x (Sum.inl (.pg t k))) := by
  let H : Matrix (Fin M.nT × Fin M.nK) (Fin M.nT × Fin M.nK) ℝ :=
    Matrix.diagonal fun p ↦ 2 * M.genCostQuad p.2 * M.dt ^ 2
  have hH : H.IsSymm := by ext a b; simp [H, Matrix.diagonal_apply]; split_ifs <;> simp_all
  let c : ℝ :=
    (∑ t : Fin M.nT, ∑ k : Fin M.nK, M.dt * M.genCostRes k * x (Sum.inl (.rg t k))) +
      ∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt *
        (x (Sum.inr (Sum.inl i)) * x (Sum.inl (.rup i t)) -
          x (Sum.inr (Sum.inr i)) * x (Sum.inl (.pex i t)))
  have hfn : (fun pg : EuclideanSpace ℝ (Fin M.nT × Fin M.nK) ↦
      isoObjective M ⟨fun t k ↦ pg (t, k), fun t k ↦ x (Sum.inl (.rg t k)),
        fun i ↦ x (Sum.inr (Sum.inl i)), fun i t ↦ x (Sum.inl (.rup i t)),
        fun i ↦ x (Sum.inr (Sum.inr i)), fun i t ↦ x (Sum.inl (.pex i t))⟩) =
      fun pg ↦ Optimization.qpObj H 0 pg.ofLp + c := by
    ext pg; rw [isoObjective_def, Optimization.qpObj_zero_grad]
    have hq : (1 / 2 : ℝ) * (pg.ofLp ⬝ᵥ (H *ᵥ pg.ofLp)) =
        ∑ t : Fin M.nT, ∑ k : Fin M.nK, M.genCostQuad k * (M.dt * pg (t, k)) ^ 2 := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [H, Matrix.mulVec_diagonal]; change (1 / 2 : ℝ) * (pg (t, k) * _) = _; ring
    simp only [Finset.sum_add_distrib] at *; linarith [hq]
  have hgrad := hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_add_const_iff c).mpr
      (hasGradientAt_qpObj_ofLp hH 0 (fun (t, k) ↦ x (Sum.inl (.pg t k)))).hasFDerivAt)
  have hg_eq : WithLp.toLp 2 ((0 : Fin M.nT × Fin M.nK → ℝ) +
        H *ᵥ fun p ↦ x (Sum.inl (.pg p.1 p.2))) =
      WithLp.toLp 2 fun (t, k) ↦ coupledGameMap M x (Sum.inl (.pg t k)) := by
    ext ⟨t, k⟩; simp [H, Matrix.mulVec_diagonal, coupledGameMap_apply_pg]
  rw [hfn, ← hg_eq]; exact hgrad

/-- Gradient verification: the `P^s_i` block of `coupledGameMap M` equals the gradient of
`mgLinearDROObj M i` with respect to `P^s_i`. -/
theorem hasGradientAt_mgLinearDROObj_ps (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) (i : Fin M.nMG) :
    HasGradientAt
      (fun ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
        mgLinearDROObj M i (x (Sum.inr (Sum.inl i))) (x (Sum.inr (Sum.inr i))) ps_i.ofLp
          (fun t ↦ x (Sum.inl (.pex i t))) (fun t ↦ x (Sum.inl (.rup i t))) (x (Sum.inl (.lL i))))
      (WithLp.toLp 2 fun t ↦ coupledGameMap M x (Sum.inl (.ps i t)))
      (WithLp.toLp 2 fun t ↦ x (Sum.inl (.ps i t))) := by
  let H : Matrix (Fin M.nT) (Fin M.nT) ℝ := Matrix.diagonal fun _ ↦ 2 * M.mgCostquad i * M.dt ^ 2
  have hH : H.IsSymm := by ext a b; simp [H, Matrix.diagonal_apply]; split_ifs <;> simp_all
  let c : ℝ :=
    (∑ t : Fin M.nT, (M.dt * M.mgCostRes i * x (Sum.inl (.rup i t)) +
      M.dt * x (Sum.inr (Sum.inr i)) * x (Sum.inl (.pex i t)) -
      M.dt * x (Sum.inr (Sum.inl i)) * x (Sum.inl (.rup i t)))) +
      M.nu * x (Sum.inl (.lL i)) + (M.nS : ℝ)⁻¹ *
        ∑ s : Fin M.nS, M.voll i *
          underDeliveredReserve M (fun t ↦ x (Sum.inl (.rup i t))) (M.samples s)
  have hfn : (fun ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
      mgLinearDROObj M i (x (Sum.inr (Sum.inl i))) (x (Sum.inr (Sum.inr i))) ps_i.ofLp
        (fun t ↦ x (Sum.inl (.pex i t))) (fun t ↦ x (Sum.inl (.rup i t))) (x (Sum.inl (.lL i)))) =
      fun ps_i ↦ Optimization.qpObj H 0 ps_i.ofLp + c := by
    ext ps_i; rw [mgLinearDROObj_def, mgPrimalComponents_def, Optimization.qpObj_zero_grad]
    have hq : (1 / 2 : ℝ) * (ps_i.ofLp ⬝ᵥ (H *ᵥ ps_i.ofLp)) =
        ∑ t : Fin M.nT, M.mgCostquad i * (M.dt * ps_i t) ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [H, Matrix.mulVec_diagonal]; change (1 / 2 : ℝ) * (ps_i t * _) = _; ring
    have hlin : (∑ t : Fin M.nT, (M.mgCostquad i * (M.dt * ps_i.ofLp t) ^ 2 +
          M.dt * M.mgCostRes i * x (Sum.inl (.rup i t)) +
          M.dt * x (Sum.inr (Sum.inr i)) * x (Sum.inl (.pex i t)) -
          M.dt * x (Sum.inr (Sum.inl i)) * x (Sum.inl (.rup i t)))) =
        (∑ t : Fin M.nT, M.mgCostquad i * (M.dt * ps_i.ofLp t) ^ 2) +
          ∑ t : Fin M.nT, (M.dt * M.mgCostRes i * x (Sum.inl (.rup i t)) +
            M.dt * x (Sum.inr (Sum.inr i)) * x (Sum.inl (.pex i t)) -
            M.dt * x (Sum.inr (Sum.inl i)) * x (Sum.inl (.rup i t))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, ← hq]; dsimp only [c]; ring
  have hgrad := hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_add_const_iff c).mpr
      (hasGradientAt_qpObj_ofLp hH 0 (fun t ↦ x (Sum.inl (.ps i t)))).hasFDerivAt)
  have hg_eq : WithLp.toLp 2 ((0 : Fin M.nT → ℝ) + H *ᵥ fun t ↦ x (Sum.inl (.ps i t))) =
      WithLp.toLp 2 fun t ↦ coupledGameMap M x (Sum.inl (.ps i t)) := by
    ext t; simp [H, coupledGameMap_apply_ps]
  rw [hfn, ← hg_eq]; exact hgrad

/-- As-written symmetric Jacobian matrix from Appendix A with missing `Δt` factors on quadratic
diagonals and symmetric off-diagonal blocks `[0, Δt; Δt, 0]` and `[0, -Δt; -Δt, 0]`. -/
@[expose] def appAAsWrittenJacobian (M : MarketSpec) :
    Matrix (CoupledGameVar M.nT M.nK M.nMG) (CoupledGameVar M.nT M.nK M.nMG) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl (.pg t k), Sum.inl (.pg t' k') =>
        if t = t' ∧ k = k' then 2 * M.genCostQuad k * M.dt else 0
    | Sum.inl (.ps i t), Sum.inl (.ps i' t') =>
        if i = i' ∧ t = t' then 2 * M.mgCostquad i * M.dt else 0
    | Sum.inr (Sum.inl i), Sum.inl (.rup i' _) => if i = i' then M.dt else 0
    | Sum.inl (.rup i _), Sum.inr (Sum.inl i') => if i = i' then M.dt else 0
    | Sum.inr (Sum.inr i), Sum.inl (.pex i' _) => if i = i' then -M.dt else 0
    | Sum.inl (.pex i _), Sum.inr (Sum.inr i') => if i = i' then -M.dt else 0
    | _, _ => 0

/-- Symmetry of `appAAsWrittenJacobian M`. -/
theorem isSymm_appAAsWrittenJacobian (M : MarketSpec) : (appAAsWrittenJacobian M).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply]
  rcases a with (⟨t, k⟩ | ⟨t, k⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | i) | i | i <;>
    rcases b with (⟨t', k'⟩ | ⟨t', k'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩ | ⟨i', t'⟩ | i') | i' | i' <;>
    simp only [appAAsWrittenJacobian, Matrix.of_apply] <;>
    split_ifs <;> simp_all [eq_comm, and_comm]

/-- Indefiniteness of `appAAsWrittenJacobian M`. -/
theorem not_isMonotoneOperatorOn_appAAsWrittenJacobian (M : MarketSpec) (hMG : 0 < M.nMG)
    (hnT : 0 < M.nT) (hdt : 0 < M.dt)
    (q : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    ¬ GameTheory.IsMonotoneOperatorOn
        (Set.univ : Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)))
        (fun x ↦ WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ x.ofLp) + q) := by
  intro hmono
  let i₀ : Fin M.nMG := ⟨0, hMG⟩; let t₀ : Fin M.nT := ⟨0, hnT⟩
  let a : CoupledGameVar M.nT M.nK M.nMG := Sum.inr (Sum.inl i₀)
  let b : CoupledGameVar M.nT M.nK M.nMG := Sum.inl (.rup i₀ t₀)
  let w : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG) :=
    WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) a 1 - Pi.single (M := fun _ ↦ ℝ) b 1)
  have hm := hmono w (Set.mem_univ _) 0 (Set.mem_univ _)
  have hdiff : (WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ w.ofLp) + q) -
      (WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ (0 : EuclideanSpace ℝ _).ofLp) + q) =
      WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ w.ofLp) := by ext z; simp [Matrix.mulVec_zero]
  change 0 ≤ inner ℝ ((WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ w.ofLp) + q) -
    (WithLp.toLp 2 (appAAsWrittenJacobian M *ᵥ (0 : EuclideanSpace ℝ _).ofLp) + q)) (w - 0) at hm
  rw [sub_zero, hdiff, real_inner_comm, euclidean_inner_eq_dotProduct, WithLp.ofLp_toLp] at hm
  have h1 : ∀ z, (appAAsWrittenJacobian M *ᵥ w.ofLp) z =
      appAAsWrittenJacobian M z a - appAAsWrittenJacobian M z b := fun z ↦ by
    rw [Matrix.mulVec, dotProduct]
    simp only [w, Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hval : w.ofLp ⬝ᵥ (appAAsWrittenJacobian M *ᵥ w.ofLp) =
      appAAsWrittenJacobian M a a - appAAsWrittenJacobian M a b -
        appAAsWrittenJacobian M b a + appAAsWrittenJacobian M b b := by
    simp only [dotProduct, h1, w, Pi.sub_apply, Pi.single_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [hval] at hm
  simp only [appAAsWrittenJacobian, Matrix.of_apply, a, b, ↓reduceIte] at hm
  linarith

end GameMapAndJacobian

/-! ### 3. Hartman–Stampacchia existence for the coupled game VI -/

section HartmanStampacchiaExistence

/-- **Hartman–Stampacchia existence** for the coupled game VI on any nonempty compact convex set. -/
theorem exists_isVariationalInequalitySol_coupledGame_of_compact_convex (M : MarketSpec)
    {K : Set (EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG))} (hne : K.Nonempty)
    (hcomp : IsCompact K) (hconv : Convex ℝ K) :
    ∃ x, GameTheory.IsVariationalInequalitySol K (coupledGameMap M) x :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv
    (continuous_coupledGameMap M).continuousOn

/-- Existence of a coupled-game VI equilibrium on any nonempty bounded box. -/
theorem exists_isVariationalInequalitySol_coupledGameBox (M : MarketSpec) (hgamma : 0 ≤ M.gamma)
    (lMax piRLo piRHi piELo piEHi : ℝ)
    (hne : (coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi).Nonempty) :
    ∃ x, GameTheory.IsVariationalInequalitySol
      (coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi) (coupledGameMap M) x :=
  exists_isVariationalInequalitySol_coupledGame_of_compact_convex M hne
    (isCompact_coupledGameBoxFeasibleSet M hgamma lMax piRLo piRHi piELo piEHi)
    (convex_coupledGameBoxFeasibleSet M lMax piRLo piRHi piELo piEHi)

/-- **Appendix A Hartman–Stampacchia existence with CVaR constraints**: for fixed individual
violation budgets `epsInd` in `(0, 1]`, any nonempty `coupledGameCVaRBoxFeasibleSet` admits a
coupled-game variational inequality equilibrium. -/
theorem exists_isVariationalInequalitySol_coupledGameCVaRBox (M : MarketSpec) (hnS : 0 < M.nS)
    (hnu : 0 ≤ M.nu) {epsInd : Fin M.nMG → ℝ}
    (heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)
    (hgamma : 0 ≤ M.gamma) (lMax piRLo piRHi piELo piEHi : ℝ)
    (hne : (coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi).Nonempty) :
    ∃ x, GameTheory.IsVariationalInequalitySol
      (coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi)
      (coupledGameMap M) x :=
  exists_isVariationalInequalitySol_coupledGame_of_compact_convex M hne
    (isCompact_coupledGameCVaRBoxFeasibleSet M hnS hnu heps hgamma lMax piRLo piRHi piELo piEHi)
    (convex_coupledGameCVaRBoxFeasibleSet M epsInd lMax piRLo piRHi piELo piEHi)

end HartmanStampacchiaExistence

end Papers.arxiv_2306_12644
