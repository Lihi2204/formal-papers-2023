module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2309_08026.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Human Mitigation Replicator Dynamics and Steady-State Equilibria

Formalizes the evolutionary replicator dynamics for human mitigation behavior, the canonical matrix
bridge to `GameTheory.replicatorVecField`, the delayed temperature perception coupling, and the
equilibrium and 1D stability analysis of `x*(T_c)` from Shu and Fu (2023), `arXiv:2309.08026v1`.

## Main declarations

- Payoff and replicator identities: `payoffMitigator_sub_payoffNonmitigator`,
  `payoffMitigator_sub_meanPayoff`, `replicatorRhs_eq_diff`, `replicatorRhs_eq`,
  `replicatorRhs_expanded`.
- Matrix replicator bridge: `mitigatorPayoffMatrix`, `mitigatorPayoffMatrix_mulVec_zero`,
  `mitigatorPayoffMatrix_mulVec_one`, `dotProduct_mitigatorPayoffMatrix`,
  `replicatorVecField_mitigatorPayoffMatrix_zero`, `isReplicatorEquilibrium_mitigator_steady_iff`.
- Delay perception and coupling: `perceivedTempRise_ambientTemp`,
  `replicatorRhs_perceived_eq_coupledMitigationRhs`, `coupledVegetationRhs_eq_forestRhs`,
  `mitigationFactor_zero`, `mitigationFactor_one`, `mitigationFactor_strictMono`,
  `optimalTemp_coupledGrowth_zero`, `optimalTemp_coupledGrowth_one`.
- Steady-state equilibria and 1D stability: `coupledMitigationRhs_self`,
  `coupledMitigationRhs_self_eq_zero_iff`, `steadyMitigatorEq_lt_one`,
  `steadyMitigatorEq_pos_iff`, `steadyMitigatorEq_mem_Ioo_iff`, `strictMono_steadyMitigatorEq`,
  `hasDerivAt_steadyMitigatorEq`, `critTempThreshold_bounds`,
  `steadyMitigatorEq_tCritDefault_bounds`, `steadyMitigatorEq_ge_two`,
  `hasDerivAt_coupledMitigationRhs_self`, `deriv_coupledMitigationRhs_self_zero`,
  `deriv_coupledMitigationRhs_self_zero_neg`, `deriv_coupledMitigationRhs_self_one`,
  `deriv_coupledMitigationRhs_self_one_neg`, `deriv_coupledMitigationRhs_self_steady`,
  `deriv_coupledMitigationRhs_self_steady_pos`, `coupledMitigationRhs_self_neg_of_lt`,
  `coupledMitigationRhs_self_pos_of_gt`.

## Source correspondence

- Section 2.2 (Human actions): replicator equations, Eq. `(warming)`, Eq. `(perception)`, and
  Eq. `(mitigator)`.
- Section 2.3 (Coupled social-climate model): growth modifier `\eta(x) = 0.2 + 0.4 x` and coupled
  DDE system Eq. `(social-couple)`.
- Section 3 (Theoretical analysis) and Figure 5 (`Tc.jpg`): interior mitigation equilibrium
  `x^*(T_c)` in Eq. `(x)`, interior threshold `T_c > (1/3) ln(1.5)`, default value at
  `T_c = 2.5`, asymptotic approach `x^*(T_c) \to 1` for `T_c \ge 2`, and 1D stability.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set

/-! ### 1. Replicator Dynamics and Payoff Identities -/

/-- Excess payoff `E_M - E_N = -\alpha + f(T_f) + \delta (2 x - 1)` when `y = 1 - x`. -/
theorem payoffMitigator_sub_payoffNonmitigator (Tc Tf x : ℝ) :
    payoffMitigator Tc Tf x - payoffNonmitigator Tc Tf (1 - x) =
      -alphaParam + warmingCost Tc Tf + deltaParam * (2 * x - 1) := by
  rw [payoffMitigator_apply, payoffNonmitigator_apply]
  ring

/-- Identity `E_M - \bar{E} = (1 - x) (E_M - E_N)` for population mean payoff `\bar{E}`. -/
theorem payoffMitigator_sub_meanPayoff (Tc Tf x : ℝ) :
    payoffMitigator Tc Tf x - meanPayoff Tc Tf x =
      (1 - x) * (payoffMitigator Tc Tf x - payoffNonmitigator Tc Tf (1 - x)) := by
  rw [meanPayoff_apply]
  ring

/-- Replicator equation factored via pairwise payoff difference `x (1 - x) (E_M - E_N)`. -/
theorem replicatorRhs_eq_diff (Tc Tf x : ℝ) :
    replicatorRhs Tc Tf x =
      x * (1 - x) * (payoffMitigator Tc Tf x - payoffNonmitigator Tc Tf (1 - x)) := by
  rw [replicatorRhs_apply, payoffMitigator_sub_meanPayoff]
  ring

/-- Parametric form `x (1 - x) [-\alpha + f(T_f) + \delta (2 x - 1)]` of the replicator RHS. -/
theorem replicatorRhs_eq (Tc Tf x : ℝ) :
    replicatorRhs Tc Tf x =
      x * (1 - x) * (-alphaParam + warmingCost Tc Tf + deltaParam * (2 * x - 1)) := by
  rw [replicatorRhs_eq_diff, payoffMitigator_sub_payoffNonmitigator]

/-- Expanded numeric form of the replicator RHS after substituting `\alpha = \delta = 1`,
`f_{max} = 5`, and `w = 3`. -/
theorem replicatorRhs_expanded (Tc Tf x : ℝ) :
    replicatorRhs Tc Tf x =
      x * (1 - x) * (2 * x - 2 + 5 / (1 + Real.exp (-3 * (Tf - Tc)))) := by
  rw [replicatorRhs_eq, alphaParam_def, deltaParam_def, warmingCost_apply, fMaxParam_def,
    wParam_def]
  ring

/-! ### 2. Canonical Bridge to `GameTheory.replicatorVecField` -/

/-- Two-strategy payoff matrix on `Fin 2` encoding the mitigator (index `0`) and non-mitigator
(index `1`) payoffs at critical temperature `T_c` and perceived temperature rise `T_f`. -/
noncomputable def mitigatorPayoffMatrix (Tc Tf : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam,
      -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf],
    ![-(1 / 2 : ℝ) * warmingCost Tc Tf,
      -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam]]

/-- Definitional equality for `mitigatorPayoffMatrix`. -/
theorem mitigatorPayoffMatrix_def (Tc Tf : ℝ) :
    mitigatorPayoffMatrix Tc Tf =
      ![![-alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam,
          -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf],
        ![-(1 / 2 : ℝ) * warmingCost Tc Tf,
          -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam]] := by
  rfl

/-- Entrywise evaluation of `mitigatorPayoffMatrix`. -/
@[simp]
theorem mitigatorPayoffMatrix_apply (Tc Tf : ℝ) (i j : Fin 2) :
    mitigatorPayoffMatrix Tc Tf i j =
      ![![-alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam,
          -alphaParam + (1 / 2 : ℝ) * warmingCost Tc Tf],
        ![-(1 / 2 : ℝ) * warmingCost Tc Tf,
          -(1 / 2 : ℝ) * warmingCost Tc Tf + deltaParam]] i j := by
  rfl

/-- Row `0` of `(mitigatorPayoffMatrix Tc Tf) *ᵥ ![x, 1 - x]` equals `payoffMitigator Tc Tf x`.
-/
theorem mitigatorPayoffMatrix_mulVec_zero (Tc Tf x : ℝ) :
    (mitigatorPayoffMatrix Tc Tf).mulVec ![x, 1 - x] 0 = payoffMitigator Tc Tf x := by
  change ∑ j : Fin 2, mitigatorPayoffMatrix Tc Tf 0 j * (![x, 1 - x] : Fin 2 → ℝ) j = _
  rw [Fin.sum_univ_two, mitigatorPayoffMatrix_apply, mitigatorPayoffMatrix_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [payoffMitigator_apply]
  ring

/-- Row `1` of `(mitigatorPayoffMatrix Tc Tf) *ᵥ ![x, 1 - x]` equals
`payoffNonmitigator Tc Tf (1 - x)`. -/
theorem mitigatorPayoffMatrix_mulVec_one (Tc Tf x : ℝ) :
    (mitigatorPayoffMatrix Tc Tf).mulVec ![x, 1 - x] 1 = payoffNonmitigator Tc Tf (1 - x) := by
  change ∑ j : Fin 2, mitigatorPayoffMatrix Tc Tf 1 j * (![x, 1 - x] : Fin 2 → ℝ) j = _
  rw [Fin.sum_univ_two, mitigatorPayoffMatrix_apply, mitigatorPayoffMatrix_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [payoffNonmitigator_apply]
  ring

/-- Population mean payoff `meanPayoff Tc Tf x` coincides with the matrix quadratic form
`![x, 1 - x] ⬝ᵥ (mitigatorPayoffMatrix Tc Tf *ᵥ ![x, 1 - x])`. -/
theorem dotProduct_mitigatorPayoffMatrix (Tc Tf x : ℝ) :
    dotProduct ![x, 1 - x] ((mitigatorPayoffMatrix Tc Tf).mulVec ![x, 1 - x]) =
      meanPayoff Tc Tf x := by
  change ∑ i : Fin 2, (![x, 1 - x] : Fin 2 → ℝ) i *
      (mitigatorPayoffMatrix Tc Tf).mulVec ![x, 1 - x] i = _
  rw [Fin.sum_univ_two, mitigatorPayoffMatrix_mulVec_zero, mitigatorPayoffMatrix_mulVec_one,
    meanPayoff_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Coordinate `0` of `GameTheory.replicatorVecField` for `mitigatorPayoffMatrix` equals
`replicatorRhs`. -/
theorem replicatorVecField_mitigatorPayoffMatrix_zero (Tc Tf x : ℝ) :
    GameTheory.replicatorVecField (mitigatorPayoffMatrix Tc Tf) ![x, 1 - x] 0 =
      replicatorRhs Tc Tf x := by
  rw [GameTheory.replicatorVecField_apply, mitigatorPayoffMatrix_mulVec_zero,
    dotProduct_mitigatorPayoffMatrix, replicatorRhs_apply]
  simp only [Matrix.cons_val_zero]

/-- Replicator equilibria of `mitigatorPayoffMatrix Tc 0` on the affine line `![x, 1 - x]` are
precisely `x = 0`, `x = 1`, and `x = steadyMitigatorEq Tc`. -/
theorem isReplicatorEquilibrium_mitigator_steady_iff (Tc x : ℝ) :
    GameTheory.IsReplicatorEquilibrium (mitigatorPayoffMatrix Tc 0) ![x, 1 - x] ↔
      x = 0 ∨ x = 1 ∨ x = steadyMitigatorEq Tc := by
  rw [GameTheory.isReplicatorEquilibrium_iff, Fin.forall_fin_two]
  have hz0 : (![x, 1 - x] : Fin 2 → ℝ) 0 = x := rfl
  have hz1 : (![x, 1 - x] : Fin 2 → ℝ) 1 = 1 - x := rfl
  have hdiff :
      payoffMitigator Tc 0 x - payoffNonmitigator Tc 0 (1 - x) =
        2 * (x - steadyMitigatorEq Tc) := by
    rw [payoffMitigator_sub_payoffNonmitigator, alphaParam_def, deltaParam_def,
      warmingCost_apply, fMaxParam_def, wParam_def, steadyMitigatorEq_apply]
    have hexp : -3 * (0 - Tc) = 3 * Tc := by ring
    rw [hexp]
    ring
  have h0 :
      (mitigatorPayoffMatrix Tc 0).mulVec ![x, 1 - x] 0 =
          dotProduct ![x, 1 - x] ((mitigatorPayoffMatrix Tc 0).mulVec ![x, 1 - x]) ↔
        x = 1 ∨ x = steadyMitigatorEq Tc := by
    rw [mitigatorPayoffMatrix_mulVec_zero, dotProduct_mitigatorPayoffMatrix, ← sub_eq_zero,
      payoffMitigator_sub_meanPayoff, hdiff]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1x | hxs
      · exact Or.inl (by linarith)
      · exact Or.inr (sub_eq_zero.mp (by linarith))
    · rintro (rfl | rfl) <;> ring
  have h1 :
      (mitigatorPayoffMatrix Tc 0).mulVec ![x, 1 - x] 1 =
          dotProduct ![x, 1 - x] ((mitigatorPayoffMatrix Tc 0).mulVec ![x, 1 - x]) ↔
        x = 0 ∨ x = steadyMitigatorEq Tc := by
    rw [mitigatorPayoffMatrix_mulVec_one, dotProduct_mitigatorPayoffMatrix, ← sub_eq_zero]
    have hsub :
        payoffNonmitigator Tc 0 (1 - x) - meanPayoff Tc 0 x =
          -(x * (2 * (x - steadyMitigatorEq Tc))) := by
      rw [← hdiff, meanPayoff_apply]
      ring
    rw [hsub, neg_eq_zero, mul_eq_zero]
    constructor
    · rintro (hx | hxs)
      · exact Or.inl hx
      · refine Or.inr (sub_eq_zero.mp ?_)
        linarith
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by ring)
  rw [hz0, hz1, h0, h1, sub_eq_zero]
  tauto

/-! ### 3. Delay Perception and Coupled Model Derivations -/

/-- Perceived temperature rise evaluated along the forest ambient temperature `T(s) = ambientTemp
T_v (v s)` simplifies to `-7.5 v(t) + 7.5 v(t - 10)`. -/
theorem perceivedTempRise_ambientTemp (Tv : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    perceivedTempRise (fun s ↦ ambientTemp Tv (v s)) t =
      -(15 / 2 : ℝ) * v t + (15 / 2 : ℝ) * v (t - 10) := by
  rw [perceivedTempRise_apply, ambientTemp_apply, ambientTemp_apply, tForecastParam_def,
    tPastParam_def, bareDiffParam_def]
  ring

/-- Substituting `perceivedTempRise` along `ambientTemp Tv (v ·)` into `replicatorRhs` yields
`coupledMitigationRhs`. -/
theorem replicatorRhs_perceived_eq_coupledMitigationRhs (Tc Tv : ℝ) (v : ℝ → ℝ) (t x : ℝ) :
    replicatorRhs Tc (perceivedTempRise (fun s ↦ ambientTemp Tv (v s)) t) x =
      coupledMitigationRhs Tc x (v t) (v (t - 10)) := by
  rw [replicatorRhs_expanded, perceivedTempRise_ambientTemp, coupledMitigationRhs_apply]

/-- Coupled vegetation RHS equals `forestRhs` with growth rate modulated by `mitigationFactor x`.
-/
theorem coupledVegetationRhs_eq_forestRhs (Tv v x : ℝ) :
    coupledVegetationRhs Tv v x =
      forestRhs (forestGrowth (ambientTemp Tv v) * mitigationFactor x) gammaParam v := by
  rw [coupledVegetationRhs_apply, coupledForestFactor_apply, forestRhs_apply, forestGrowth_apply,
    ambientTemp_apply, g0Param_def, tOptParam_def, betaParam_def, bareDiffParam_def,
    gammaParam_def]
  ring

/-- At `x = 0`, the mitigation modifier equals `0.2`. -/
theorem mitigationFactor_zero : mitigationFactor 0 = 1 / 5 := by
  rw [mitigationFactor_apply]
  norm_num

/-- At `x = 1`, the mitigation modifier equals `0.6`. -/
theorem mitigationFactor_one : mitigationFactor 1 = 3 / 5 := by
  rw [mitigationFactor_apply]
  norm_num

/-- The mitigation growth modifier `\eta(x) = 0.2 + 0.4 x` is strictly increasing. -/
theorem mitigationFactor_strictMono : StrictMono mitigationFactor := by
  intro a b hab
  rw [mitigationFactor_apply, mitigationFactor_apply]
  linarith

/-- At optimal temperature `T_{opt} = 28` and `x = 0`, the effective forest growth rate is `0.4`.
-/
theorem optimalTemp_coupledGrowth_zero : forestGrowth tOptParam * mitigationFactor 0 = 2 / 5 := by
  rw [forestGrowth_apply, tOptParam_def, g0Param_def, betaParam_def, mitigationFactor_zero]
  norm_num

/-- At optimal temperature `T_{opt} = 28` and `x = 1`, the effective forest growth rate is `1.2`.
-/
theorem optimalTemp_coupledGrowth_one : forestGrowth tOptParam * mitigationFactor 1 = 6 / 5 := by
  rw [forestGrowth_apply, tOptParam_def, g0Param_def, betaParam_def, mitigationFactor_one]
  norm_num

/-! ### 4. Steady-State Mitigation Equilibria and 1D Stability -/

/-- Factoring the steady-state (`v_{del} = v`) mitigation vector field around `0`, `1`, and
`steadyMitigatorEq Tc`. -/
theorem coupledMitigationRhs_self (Tc x v : ℝ) :
    coupledMitigationRhs Tc x v v = 2 * x * (1 - x) * (x - steadyMitigatorEq Tc) := by
  rw [coupledMitigationRhs_apply, steadyMitigatorEq_apply]
  have hexp : -3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * v - Tc) = 3 * Tc := by ring
  rw [hexp]
  ring

/-- Zeroes of the steady-state mitigation equation `dx/dt|_{v_{del}=v} = 0` are precisely
`x = 0`, `x = 1`, and `x = x*(T_c)`. -/
theorem coupledMitigationRhs_self_eq_zero_iff (Tc x v : ℝ) :
    coupledMitigationRhs Tc x v v = 0 ↔ x = 0 ∨ x = 1 ∨ x = steadyMitigatorEq Tc := by
  rw [coupledMitigationRhs_self]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  constructor
  · rintro ((hx | hx) | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (by norm_num))
    · exact Or.inr rfl

/-- The interior mitigation equilibrium `x*(T_c)` is strictly less than `1` for every `T_c`. -/
theorem steadyMitigatorEq_lt_one (Tc : ℝ) : steadyMitigatorEq Tc < 1 := by
  rw [steadyMitigatorEq_apply]
  have hden : 0 < 1 + Real.exp (3 * Tc) := by positivity
  have hfrac : 0 < (5 / 2 : ℝ) / (1 + Real.exp (3 * Tc)) := by positivity
  linarith

/-- Positivity characterization `0 < x*(T_c) ↔ (1/3) log (3/2) < T_c`. -/
theorem steadyMitigatorEq_pos_iff (Tc : ℝ) :
    0 < steadyMitigatorEq Tc ↔ (1 / 3 : ℝ) * Real.log (3 / 2) < Tc := by
  rw [steadyMitigatorEq_apply, sub_pos]
  have hden : 0 < 1 + Real.exp (3 * Tc) := by positivity
  rw [div_lt_one hden]
  calc
    (5 / 2 : ℝ) < 1 + Real.exp (3 * Tc) ↔ (3 / 2 : ℝ) < Real.exp (3 * Tc) := by
        constructor <;> intro h <;> linarith
    _ ↔ Real.exp (Real.log (3 / 2)) < Real.exp (3 * Tc) := by
        rw [Real.exp_log (by norm_num)]
    _ ↔ Real.log (3 / 2) < 3 * Tc := Real.exp_lt_exp
    _ ↔ (1 / 3 : ℝ) * Real.log (3 / 2) < Tc := by
        constructor <;> intro h <;> linarith

/-- Membership of `x*(T_c)` in the open unit interval `(0, 1)` holds if and only if
`(1/3) log (3/2) < T_c`. -/
theorem steadyMitigatorEq_mem_Ioo_iff (Tc : ℝ) :
    steadyMitigatorEq Tc ∈ Set.Ioo (0 : ℝ) 1 ↔ (1 / 3 : ℝ) * Real.log (3 / 2) < Tc := by
  simp only [Set.mem_Ioo, steadyMitigatorEq_lt_one, and_true, steadyMitigatorEq_pos_iff]

/-- The steady-state mitigation equilibrium `x*(T_c)` is strictly increasing in `T_c`. -/
theorem strictMono_steadyMitigatorEq : StrictMono steadyMitigatorEq := by
  intro a b hab
  rw [steadyMitigatorEq_apply, steadyMitigatorEq_apply]
  have ha : 0 < 1 + Real.exp (3 * a) := by positivity
  have hexp : Real.exp (3 * a) < Real.exp (3 * b) := Real.exp_lt_exp.mpr (by linarith)
  have hden : 1 + Real.exp (3 * a) < 1 + Real.exp (3 * b) := by linarith
  have hdiv :
      (5 / 2 : ℝ) / (1 + Real.exp (3 * b)) < (5 / 2 : ℝ) / (1 + Real.exp (3 * a)) :=
    div_lt_div_of_pos_left (by norm_num) ha hden
  linarith

/-- Derivative of `x*(T_c)` with respect to `T_c`. -/
theorem hasDerivAt_steadyMitigatorEq (Tc : ℝ) :
    HasDerivAt steadyMitigatorEq
      ((15 / 2 : ℝ) * Real.exp (3 * Tc) / (1 + Real.exp (3 * Tc)) ^ 2) Tc := by
  rw [steadyMitigatorEq_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 Tc := by
    simpa using (hasDerivAt_id Tc).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (3 * t)) (Real.exp (3 * Tc) * 3) Tc :=
    (Real.hasDerivAt_exp (3 * Tc)).comp Tc h1
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (3 * t)) (0 + Real.exp (3 * Tc) * 3) Tc :=
    (hasDerivAt_const Tc (1 : ℝ)).add h2
  have h4 : HasDerivAt (fun t : ℝ ↦ (5 / 2 : ℝ) / (1 + Real.exp (3 * t)))
      ((0 * (1 + Real.exp (3 * Tc)) - (5 / 2 : ℝ) * (0 + Real.exp (3 * Tc) * 3)) /
        (1 + Real.exp (3 * Tc)) ^ 2) Tc :=
    (hasDerivAt_const Tc (5 / 2 : ℝ)).div h3 (by positivity)
  have h5 := (hasDerivAt_const Tc (1 : ℝ)).sub h4
  convert h5 using 1
  ring

/-- Rigorous enclosure `0.135 < (1/3) log(1.5) < 0.136` confirming the threshold approximation
`\approx 0.135`. -/
theorem critTempThreshold_bounds :
    (135 / 1000 : ℝ) < (1 / 3 : ℝ) * Real.log (3 / 2) ∧
      (1 / 3 : ℝ) * Real.log (3 / 2) < (136 / 1000 : ℝ) := by
  have hub := Real.exp_bound' (x := (405 / 1000 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  have hnum1 :
      (∑ m ∈ Finset.range 4, (405 / 1000 : ℝ) ^ m / m.factorial) +
        (405 / 1000 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * (4 : ℕ)) < 3 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp1 : Real.exp (405 / 1000) < 3 / 2 := lt_of_le_of_lt hub hnum1
  have hlog1 : (405 / 1000 : ℝ) < Real.log (3 / 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hexp1
    exact Real.exp_lt_exp.mp hexp1
  have hlb := Real.sum_le_exp_of_nonneg (x := (408 / 1000 : ℝ)) (by norm_num) 4
  have hnum2 : (3 / 2 : ℝ) < ∑ i ∈ Finset.range 4, (408 / 1000 : ℝ) ^ i / i.factorial := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp2 : (3 / 2 : ℝ) < Real.exp (408 / 1000) := lt_of_lt_of_le hnum2 hlb
  have hlog2 : Real.log (3 / 2) < (408 / 1000 : ℝ) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hexp2
    exact Real.exp_lt_exp.mp hexp2
  exact ⟨by linarith, by linarith⟩

/-- Rigorous enclosure `0.9986 < x*(2.5) < 0.9987` at the default critical temperature `2.5`. -/
theorem steadyMitigatorEq_tCritDefault_bounds :
    (9986 / 10000 : ℝ) < steadyMitigatorEq tCritDefault ∧
      steadyMitigatorEq tCritDefault < (9987 / 10000 : ℝ) := by
  rw [steadyMitigatorEq_apply, tCritDefault_def]
  have hnorm : (3 : ℝ) * (5 / 2) = 15 / 2 := by ring
  rw [hnorm]
  have hsq : Real.exp (15 / 2) ^ 2 = Real.exp 1 ^ 15 := by
    calc
      Real.exp (15 / 2) ^ 2 = Real.exp (15 / 2) * Real.exp (15 / 2) := sq _
      _ = Real.exp (15 / 2 + 15 / 2) := (Real.exp_add _ _).symm
      _ = Real.exp ((15 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 15 := by rw [Real.exp_nat_mul]
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow_gt : (12493 / 7 : ℝ) ^ 2 < Real.exp (15 / 2) ^ 2 := by
    rw [hsq]
    have h1 : (12493 / 7 : ℝ) ^ 2 < (2718 / 1000 : ℝ) ^ 15 := by norm_num
    have h2 : (2718 / 1000 : ℝ) ^ 15 < Real.exp 1 ^ 15 := by gcongr
    exact lt_trans h1 h2
  have hpow_lt : Real.exp (15 / 2) ^ 2 < (24987 / 13 : ℝ) ^ 2 := by
    rw [hsq]
    have h1 : Real.exp 1 ^ 15 < (2719 / 1000 : ℝ) ^ 15 := by gcongr
    have h2 : (2719 / 1000 : ℝ) ^ 15 < (24987 / 13 : ℝ) ^ 2 := by norm_num
    exact lt_trans h1 h2
  have hexp_pos : 0 < Real.exp (15 / 2) := Real.exp_pos _
  have hexp_gt : (12493 / 7 : ℝ) < Real.exp (15 / 2) := by nlinarith
  have hexp_lt : Real.exp (15 / 2) < (24987 / 13 : ℝ) := by nlinarith
  have hden_pos : 0 < 1 + Real.exp (15 / 2) := by positivity
  have hdiv_lt : (5 / 2 : ℝ) / (1 + Real.exp (15 / 2)) < (14 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hdiv_gt : (13 / 10000 : ℝ) < (5 / 2 : ℝ) / (1 + Real.exp (15 / 2)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Whenever `T_c \ge 2`, the interior steady-state equilibrium satisfies `0.99 < x*(T_c) < 1`.
-/
theorem steadyMitigatorEq_ge_two {Tc : ℝ} (hTc : 2 ≤ Tc) :
    (99 / 100 : ℝ) < steadyMitigatorEq Tc ∧ steadyMitigatorEq Tc < 1 := by
  have h2 : (99 / 100 : ℝ) < steadyMitigatorEq 2 := by
    rw [steadyMitigatorEq_apply]
    have h32 : (3 : ℝ) * 2 = 6 := by norm_num
    rw [h32]
    have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
      have harg : (6 : ℝ) = (6 : ℕ) * 1 := by norm_num
      rw [harg, Real.exp_nat_mul]
    have he_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (249 : ℝ) < Real.exp 6 := by
      rw [hexp6]
      have h1 : (249 : ℝ) < (27 / 10 : ℝ) ^ 6 := by norm_num
      have h2' : (27 / 10 : ℝ) ^ 6 < Real.exp 1 ^ 6 := by gcongr
      exact lt_trans h1 h2'
    have hden : 0 < 1 + Real.exp 6 := by positivity
    have hdiv : (5 / 2 : ℝ) / (1 + Real.exp 6) < 1 / 100 := by
      rw [div_lt_div_iff₀ hden (by norm_num), one_mul]
      norm_num
      linarith
    linarith
  have hmono : steadyMitigatorEq 2 ≤ steadyMitigatorEq Tc :=
    strictMono_steadyMitigatorEq.monotone hTc
  exact ⟨lt_of_lt_of_le h2 hmono, steadyMitigatorEq_lt_one Tc⟩

/-- Derivative of the steady-state (`v_{del} = v`) mitigation vector field with respect to `x`.
-/
theorem hasDerivAt_coupledMitigationRhs_self (Tc v x : ℝ) :
    HasDerivAt (fun y ↦ coupledMitigationRhs Tc y v v)
      (2 * ((1 - 2 * x) * (x - steadyMitigatorEq Tc) + x * (1 - x))) x := by
  have hfun :
      (fun y ↦ coupledMitigationRhs Tc y v v) =
        fun y ↦ 2 * y * (1 - y) * (y - steadyMitigatorEq Tc) :=
    funext fun y ↦ coupledMitigationRhs_self Tc y v
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := hasDerivAt_const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
  have h3 : HasDerivAt (fun y : ℝ ↦ y - steadyMitigatorEq Tc) (1 - 0) x :=
    (hasDerivAt_id' x).sub (hasDerivAt_const x (steadyMitigatorEq Tc))
  have h12 : HasDerivAt (fun y : ℝ ↦ 2 * y * (1 - y)) (2 * (1 - x) + 2 * x * (0 - 1)) x :=
    h1.mul h2
  have h123 :
      HasDerivAt (fun y : ℝ ↦ 2 * y * (1 - y) * (y - steadyMitigatorEq Tc))
        ((2 * (1 - x) + 2 * x * (0 - 1)) * (x - steadyMitigatorEq Tc) +
          2 * x * (1 - x) * (1 - 0)) x :=
    h12.mul h3
  convert h123 using 1
  ring

/-- Derivative of the steady-state mitigation vector field at `x = 0`. -/
theorem deriv_coupledMitigationRhs_self_zero (Tc v : ℝ) :
    deriv (fun y ↦ coupledMitigationRhs Tc y v v) 0 = -2 * steadyMitigatorEq Tc := by
  rw [(hasDerivAt_coupledMitigationRhs_self Tc v 0).deriv]
  ring

/-- Whenever `(1/3) log (3/2) < T_c`, the equilibrium `x = 0` is linearly stable (`deriv < 0`).
-/
theorem deriv_coupledMitigationRhs_self_zero_neg {Tc : ℝ} (v : ℝ)
    (hTc : (1 / 3 : ℝ) * Real.log (3 / 2) < Tc) :
    deriv (fun y ↦ coupledMitigationRhs Tc y v v) 0 < 0 := by
  rw [deriv_coupledMitigationRhs_self_zero]
  have hpos := (steadyMitigatorEq_pos_iff Tc).mpr hTc
  linarith

/-- Derivative of the steady-state mitigation vector field at `x = 1`. -/
theorem deriv_coupledMitigationRhs_self_one (Tc v : ℝ) :
    deriv (fun y ↦ coupledMitigationRhs Tc y v v) 1 = -2 * (1 - steadyMitigatorEq Tc) := by
  rw [(hasDerivAt_coupledMitigationRhs_self Tc v 1).deriv]
  ring

/-- The equilibrium `x = 1` is linearly stable (`deriv < 0`) for every `T_c`. -/
theorem deriv_coupledMitigationRhs_self_one_neg (Tc v : ℝ) :
    deriv (fun y ↦ coupledMitigationRhs Tc y v v) 1 < 0 := by
  rw [deriv_coupledMitigationRhs_self_one]
  linarith [steadyMitigatorEq_lt_one Tc]

/-- Derivative of the steady-state mitigation vector field at the interior fixed point `x*(T_c)`.
-/
theorem deriv_coupledMitigationRhs_self_steady (Tc v : ℝ) :
    deriv (fun y ↦ coupledMitigationRhs Tc y v v) (steadyMitigatorEq Tc) =
      2 * steadyMitigatorEq Tc * (1 - steadyMitigatorEq Tc) := by
  rw [(hasDerivAt_coupledMitigationRhs_self Tc v (steadyMitigatorEq Tc)).deriv]
  ring

/-- Whenever `x*(T_c) \in (0, 1)`, the interior equilibrium `x*(T_c)` is linearly unstable
(`deriv > 0`). -/
theorem deriv_coupledMitigationRhs_self_steady_pos {Tc : ℝ} (v : ℝ)
    (hTc : steadyMitigatorEq Tc ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (fun y ↦ coupledMitigationRhs Tc y v v) (steadyMitigatorEq Tc) := by
  rw [deriv_coupledMitigationRhs_self_steady]
  nlinarith [hTc.1, hTc.2]

/-- Below the interior fixed point on `(0, 1)`, the steady-state mitigation RHS is negative. -/
theorem coupledMitigationRhs_self_neg_of_lt {Tc v x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hxs : x < steadyMitigatorEq Tc) :
    coupledMitigationRhs Tc x v v < 0 := by
  rw [coupledMitigationRhs_self]
  have h1 : 0 < 2 * x * (1 - x) := by nlinarith
  have h2 : x - steadyMitigatorEq Tc < 0 := by linarith
  nlinarith

/-- Above the interior fixed point on `(0, 1)`, the steady-state mitigation RHS is positive. -/
theorem coupledMitigationRhs_self_pos_of_gt {Tc v x : ℝ} (hx0 : 0 < x)
    (hxs : steadyMitigatorEq Tc < x) (hx1 : x < 1) :
    0 < coupledMitigationRhs Tc x v v := by
  rw [coupledMitigationRhs_self]
  have h1 : 0 < 2 * x * (1 - x) := by nlinarith
  have h2 : 0 < x - steadyMitigatorEq Tc := by linarith
  nlinarith

end Papers.arxiv_2309_08026

end
