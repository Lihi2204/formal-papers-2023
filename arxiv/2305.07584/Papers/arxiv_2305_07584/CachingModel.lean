module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticPenalty
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Probability.Independence.Integration

/-!
# Hierarchical Cooperative Content Caching Model and Penalty Objective

This module formalizes the system model, six-tier retrieval-delay decomposition, expected caching
cost, sigmoid continuous relaxation, and quadratic exterior penalty objective from
`arXiv:2305.07584v1` (Sections 3 and 6.1, Equations (1)–(9) and (21)–(24)).

## Main declarations

- **Coordinate Hilbert spaces**: `CachingRsuSpace`, `CachingMbsSpace`, `CachingJointSpace`.
- **Cluster structure and capacity constraints**: `clusterRsus`, `rsuConstraint`, `mbsConstraint`,
  `IsFeasibleBinaryCache`, `IsFeasibleRelaxedCache`.
- **Six-tier retrieval delay and algebraic identity**: `retrievalDelayPiece0`–
  `retrievalDelayPiece5`, `retrievalDelay`, `retrievalDelayRate`, `retrievalDelayPoly`,
  `retrievalDelay_eq_retrievalDelayPoly`, `retrievalDelayRate_eq_retrievalDelayPoly`,
  `retrievalDelay_nonneg_of_binary`.
- **Expected caching cost**: `expectedCachingCost`, `expectedCachingCost_eq_sum_slots`,
  `expectedTransmissionCost_indep`, `expectedCachingCost_nonneg`.
- **Sigmoid relaxation and penalty objective**: `sigmoidRsuVec`, `sigmoidMbsVec`,
  `relaxedRsuConstraint`, `relaxedMbsConstraint`, `relaxedCachingCost`, `reluPosSq`,
  `hasDerivAt_reluPosSq`, `penaltyObjective`, `exists_sigmoid_of_feasible_Ioo`.
- **Non-vacuity witness**: `exists_jointly_feasible_caching_network`.

## Source correspondence

- `FINAL_VERSION.tex`: Section 3 (`\label{section: system model}`,
  Equations (1)–(9)) and Section 6.1 (Equations (21)–(24)).

## Formalization Notes

- Equation (5) writes link factors $\gamma^{MR}, \gamma^{MM}, \gamma^{CM}$ directly in the
  numerator instead of the unit delays $(\gamma^{MR})^{-1}, (\gamma^{MM})^{-1}, (\gamma^{CM})^{-1}$
  from Equation (4) (where $\gamma^{MR}, \gamma^{MM}, \gamma^{CM}$ are transmission rates).
  `retrievalDelay_eq_retrievalDelayPoly` and `retrievalDelayRate_eq_retrievalDelayPoly` prove the
  exact identity under unit delays $\tau^\bullet = (\gamma^\bullet)^{-1}$.
-/

namespace Papers.arxiv_2305_07584

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section Spaces

/-- Hilbert space of relaxed RSU decision variables `(x̃_r)_{r ∈ Fin R}` with `x̃_r ∈ ℝ^F`. -/
public abbrev CachingRsuSpace (R F : ℕ) : Type :=
  PiLp 2 fun _ : Fin R ↦ EuclideanSpace ℝ (Fin F)

/-- Hilbert space of relaxed MBS decision variables `(ỹ_m)_{m ∈ Fin M}` with `ỹ_m ∈ ℝ^F`. -/
public abbrev CachingMbsSpace (M F : ℕ) : Type :=
  PiLp 2 fun _ : Fin M ↦ EuclideanSpace ℝ (Fin F)

/-- Joint Euclidean Hilbert space `L²((ℝ^F)^R × (ℝ^F)^M)` for `(x̃, ỹ)`. -/
public abbrev CachingJointSpace (M R F : ℕ) : Type :=
  WithLp 2 (CachingRsuSpace R F × CachingMbsSpace M F)

end Spaces

public section

noncomputable section

/-! ### 1. Clusters, Capacity Constraints, and Six-Tier Retrieval Delay -/

section NetworkAndDelay

/-- The set of RSUs `r ∈ Fin R` assigned to MBS cluster `m ∈ Fin M`. -/
def clusterRsus {M R : ℕ} (localMbs : Fin R → Fin M) (m : Fin M) : Finset (Fin R) :=
  Finset.univ.filter fun r ↦ localMbs r = m

/-- Definitional formula for `clusterRsus`. -/
theorem clusterRsus_def {M R : ℕ} (localMbs : Fin R → Fin M) (m : Fin M) :
    clusterRsus localMbs m = Finset.univ.filter fun r ↦ localMbs r = m := by
  unfold clusterRsus; rfl

@[simp]
theorem mem_clusterRsus {M R : ℕ} {localMbs : Fin R → Fin M} {m : Fin M} {r : Fin R} :
    r ∈ clusterRsus localMbs m ↔ localMbs r = m := by
  rw [clusterRsus_def]; simp

/-- Every RSU belongs to the cluster of its assigned local MBS. -/
theorem self_mem_clusterRsus {M R : ℕ} (localMbs : Fin R → Fin M) (r : Fin R) :
    r ∈ clusterRsus localMbs (localMbs r) :=
  mem_clusterRsus.mpr rfl

/-- RSU storage constraint functional `P_r(x_r) = ∑ f, x_{r,f} s_f - S_r^{RSU}` (Eq. (9)). -/
def rsuConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  (∑ f : Fin F, xr f * fileSize f) - capRSU

/-- Definitional formula for `rsuConstraint`. -/
theorem rsuConstraint_def {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ) :
    rsuConstraint fileSize capRSU = fun xr ↦ (∑ f : Fin F, xr f * fileSize f) - capRSU := by
  unfold rsuConstraint; rfl

@[simp]
theorem rsuConstraint_apply {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) :
    rsuConstraint fileSize capRSU xr = (∑ f : Fin F, xr f * fileSize f) - capRSU := by
  unfold rsuConstraint; rfl

/-- MBS storage constraint functional `Q_m(y_m) = ∑ f, y_{m,f} s_f - S_m^{MBS}` (Eq. (9)). -/
def mbsConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) : ℝ :=
  (∑ f : Fin F, ym f * fileSize f) - capMBS

/-- Definitional formula for `mbsConstraint`. -/
theorem mbsConstraint_def {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ) :
    mbsConstraint fileSize capMBS = fun ym ↦ (∑ f : Fin F, ym f * fileSize f) - capMBS := by
  unfold mbsConstraint; rfl

@[simp]
theorem mbsConstraint_apply {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) :
    mbsConstraint fileSize capMBS ym = (∑ f : Fin F, ym f * fileSize f) - capMBS := by
  unfold mbsConstraint; rfl

/-- Binary feasibility predicate for Problem (9): `x_{r,f}, y_{m,f} ∈ {0, 1}` with
`P_r(x_r) ≤ 0` and `Q_m(y_m) ≤ 0`. -/
def IsFeasibleBinaryCache {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (capMBS : Fin M → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) : Prop :=
  (∀ r f, x r f = 0 ∨ x r f = 1) ∧
  (∀ m f, y m f = 0 ∨ y m f = 1) ∧
  (∀ r, rsuConstraint fileSize (capRSU r) (WithLp.toLp 2 (x r)) ≤ 0) ∧
  (∀ m, mbsConstraint fileSize (capMBS m) (WithLp.toLp 2 (y m)) ≤ 0)

@[simp]
theorem isFeasibleBinaryCache_iff {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (capMBS : Fin M → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) :
    IsFeasibleBinaryCache fileSize capRSU capMBS x y ↔
      (∀ r f, x r f = 0 ∨ x r f = 1) ∧
      (∀ m f, y m f = 0 ∨ y m f = 1) ∧
      (∀ r, rsuConstraint fileSize (capRSU r) (WithLp.toLp 2 (x r)) ≤ 0) ∧
      (∀ m, mbsConstraint fileSize (capMBS m) (WithLp.toLp 2 (y m)) ≤ 0) := by
  unfold IsFeasibleBinaryCache; rfl

/-- Continuous box relaxation feasibility predicate: `0 ≤ x_{r,f}, y_{m,f} ≤ 1` with
`P_r(x_r) ≤ 0` and `Q_m(y_m) ≤ 0`. -/
def IsFeasibleRelaxedCache {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (capMBS : Fin M → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) : Prop :=
  (∀ r f, x r f ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ m f, y m f ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ r, rsuConstraint fileSize (capRSU r) (WithLp.toLp 2 (x r)) ≤ 0) ∧
  (∀ m, mbsConstraint fileSize (capMBS m) (WithLp.toLp 2 (y m)) ≤ 0)

@[simp]
theorem isFeasibleRelaxedCache_iff {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (capMBS : Fin M → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) :
    IsFeasibleRelaxedCache fileSize capRSU capMBS x y ↔
      (∀ r f, x r f ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m f, y m f ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ r, rsuConstraint fileSize (capRSU r) (WithLp.toLp 2 (x r)) ≤ 0) ∧
      (∀ m, mbsConstraint fileSize (capMBS m) (WithLp.toLp 2 (y m)) ≤ 0) := by
  unfold IsFeasibleRelaxedCache; rfl

/-- Tier-0 retrieval delay `γ_{r,f}^0 = 0` when served from the local RSU cache (Eq. (4)). -/
def retrievalDelayPiece0 : ℝ := 0

/-- Tier-1 retrieval delay `γ_{r,f}^1` when served from the local MBS (Eq. (4), unit-delay
parametrization `τMR = (γ^{MR})⁻¹`). -/
def retrievalDelayPiece1 {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  τMR * fileSize f * (1 - x r f) * y (localMbs r) f

/-- Tier-2 retrieval delay `γ_{r,f}^2` when served from another RSU in the same cluster. -/
def retrievalDelayPiece2 {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  2 * τMR * fileSize f * (1 - x r f) * (1 - y (localMbs r) f) *
    (1 - ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r, (1 - x r' f))

/-- Tier-3 retrieval delay `γ_{r,f}^3` when served from another MBS outside the local cluster. -/
def retrievalDelayPiece3 {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  (τMM + τMR) * fileSize f * (1 - y (localMbs r) f) *
    (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) *
    (1 - ∏ m' ∈ Finset.univ.erase (localMbs r), (1 - y m' f))

/-- Tier-4 retrieval delay `γ_{r,f}^4` when served from an RSU outside the local cluster. -/
def retrievalDelayPiece4 {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  (τMM + 2 * τMR) * fileSize f *
    (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) *
    (∏ m' : Fin M, (1 - y m' f)) *
    (1 - ∏ r' ∈ Finset.univ \ clusterRsus localMbs (localMbs r), (1 - x r' f))

/-- Tier-5 retrieval delay `γ_{r,f}^5` when fetched from the cloud network. -/
def retrievalDelayPiece5 {M R F : ℕ} (τMR τCM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (f : Fin F) : ℝ :=
  (τCM + τMR) * fileSize f * (∏ r' : Fin R, (1 - x r' f)) * (∏ m' : Fin M, (1 - y m' f))

/-- Total six-tier content retrieval delay `γ_{r,f} = ∑_{i=0}^5 γ_{r,f}^i` (Eq. (3)–(4)) in unit
delays `τMR, τMM, τCM`. -/
def retrievalDelay {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  retrievalDelayPiece0 +
    retrievalDelayPiece1 localMbs τMR fileSize x y r f +
    retrievalDelayPiece2 localMbs τMR fileSize x y r f +
    retrievalDelayPiece3 localMbs τMR τMM fileSize x y r f +
    retrievalDelayPiece4 localMbs τMR τMM fileSize x y r f +
    retrievalDelayPiece5 τMR τCM fileSize x y f

/-- Six-tier content retrieval delay written directly with transmission rates `γMR, γMM, γCM`
(literal Equation (4)). -/
def retrievalDelayRate {M R F : ℕ} (localMbs : Fin R → Fin M) (γMR γMM γCM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  retrievalDelay localMbs γMR⁻¹ γMM⁻¹ γCM⁻¹ fileSize x y r f

/-- Multilinear polynomial form of the total retrieval delay (Equation (5) in unit-delay form
`τ^\bullet = (γ^\bullet)⁻¹`). -/
def retrievalDelayPoly {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) : ℝ :=
  τMR * fileSize f *
    ((1 - x r f) + (1 - x r f) * (1 - y (localMbs r) f) +
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) * (∏ m' : Fin M, (1 - y m' f))) +
    (τMM - τMR) * fileSize f *
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) * (1 - y (localMbs r) f) +
    (τCM - τMM - τMR) * fileSize f *
      (∏ r' : Fin R, (1 - x r' f)) * (∏ m' : Fin M, (1 - y m' f))

/-- Definitional expansion of `retrievalDelayPoly` (Equation (5)). -/
theorem retrievalDelayPoly_def {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ)
    (r : Fin R) (f : Fin F) :
    retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f =
      τMR * fileSize f *
        ((1 - x r f) + (1 - x r f) * (1 - y (localMbs r) f) +
          (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) *
            (∏ m' : Fin M, (1 - y m' f))) +
      (τMM - τMR) * fileSize f *
        (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - x r' f)) * (1 - y (localMbs r) f) +
      (τCM - τMM - τMR) * fileSize f *
        (∏ r' : Fin R, (1 - x r' f)) * (∏ m' : Fin M, (1 - y m' f)) := by
  unfold retrievalDelayPoly; rfl

/-- Exact algebraic equivalence between the six-tier retrieval delay (Eqs. (3)–(4)) and the
multilinear polynomial form (Eq. (5)) in unit delays `τMR, τMM, τCM`. -/
theorem retrievalDelay_eq_retrievalDelayPoly {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ)
    (y : Fin M → Fin F → ℝ) (r : Fin R) (f : Fin F) :
    retrievalDelay localMbs τMR τMM τCM fileSize x y r f =
      retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f := by
  let S := clusterRsus localMbs (localMbs r)
  have hrS : r ∈ S := self_mem_clusterRsus localMbs r
  have hmM : localMbs r ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  let Pm : ℝ := ∏ r' ∈ S, (1 - x r' f)
  let Pout : ℝ := ∏ r' ∈ Finset.univ \ S, (1 - x r' f)
  let P : ℝ := ∏ r' : Fin R, (1 - x r' f)
  let Q : ℝ := ∏ m' : Fin M, (1 - y m' f)
  have hPm : (1 - x r f) * ∏ r' ∈ S.erase r, (1 - x r' f) = Pm :=
    Finset.mul_prod_erase S (fun r' ↦ 1 - x r' f) hrS
  have hQ : (1 - y (localMbs r) f) * ∏ m' ∈ Finset.univ.erase (localMbs r), (1 - y m' f) = Q :=
    Finset.mul_prod_erase Finset.univ (fun m' ↦ 1 - y m' f) hmM
  have hP : Pm * Pout = P := by
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have huniv : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    dsimp [Pm, Pout, P]
    rw [← Finset.prod_union hdisj, huniv]
  unfold retrievalDelay retrievalDelayPiece0 retrievalDelayPiece1 retrievalDelayPiece2
    retrievalDelayPiece3 retrievalDelayPiece4 retrievalDelayPiece5 retrievalDelayPoly
  change 0 + τMR * fileSize f * (1 - x r f) * y (localMbs r) f +
      2 * τMR * fileSize f * (1 - x r f) * (1 - y (localMbs r) f) *
        (1 - ∏ r' ∈ S.erase r, (1 - x r' f)) +
      (τMM + τMR) * fileSize f * (1 - y (localMbs r) f) * Pm *
        (1 - ∏ m' ∈ Finset.univ.erase (localMbs r), (1 - y m' f)) +
      (τMM + 2 * τMR) * fileSize f * Pm * Q * (1 - Pout) +
      (τCM + τMR) * fileSize f * P * Q =
    τMR * fileSize f * ((1 - x r f) + (1 - x r f) * (1 - y (localMbs r) f) + Pm * Q) +
      (τMM - τMR) * fileSize f * Pm * (1 - y (localMbs r) f) +
      (τCM - τMM - τMR) * fileSize f * P * Q
  have hy : y (localMbs r) f = 1 - (1 - y (localMbs r) f) := by ring
  rw [hy]
  linear_combination
    -2 * τMR * fileSize f * (1 - y (localMbs r) f) * hPm -
    (τMM + τMR) * fileSize f * Pm * hQ -
    (τMM + 2 * τMR) * fileSize f * Q * hP

/-- Equivalence between rate-based retrieval delay (Eq. (4)) and polynomial form (Eq. (5))
under inverse-rate unit delays `τMR = γMR⁻¹`, `τMM = γMM⁻¹`, `τCM = γCM⁻¹`. -/
theorem retrievalDelayRate_eq_retrievalDelayPoly {M R F : ℕ} (localMbs : Fin R → Fin M)
    (γMR γMM γCM : ℝ) (fileSize : Fin F → ℝ) (x : Fin R → Fin F → ℝ)
    (y : Fin M → Fin F → ℝ) (r : Fin R) (f : Fin F) :
    retrievalDelayRate localMbs γMR γMM γCM fileSize x y r f =
      retrievalDelayPoly localMbs γMR⁻¹ γMM⁻¹ γCM⁻¹ fileSize x y r f := by
  unfold retrievalDelayRate
  exact retrievalDelay_eq_retrievalDelayPoly localMbs γMR⁻¹ γMM⁻¹ γCM⁻¹ fileSize x y r f

/-- Under relaxed/binary box bounds `x_{r,f}, y_{m,f} ∈ [0, 1]` and nonnegative parameters, the
retrieval delay `γ_{r,f}` is nonnegative. -/
theorem retrievalDelay_nonneg_of_binary {M R F : ℕ} (localMbs : Fin R → Fin M)
    {τMR τMM τCM : ℝ} (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM)
    {fileSize : Fin F → ℝ} (hs : ∀ f, 0 ≤ fileSize f)
    {x : Fin R → Fin F → ℝ} {y : Fin M → Fin F → ℝ}
    (hx : ∀ r' f', 0 ≤ x r' f' ∧ x r' f' ≤ 1)
    (hy : ∀ m' f', 0 ≤ y m' f' ∧ y m' f' ≤ 1)
    (r : Fin R) (f : Fin F) :
    0 ≤ retrievalDelay localMbs τMR τMM τCM fileSize x y r f := by
  have h1mx : ∀ r', 0 ≤ 1 - x r' f ∧ 1 - x r' f ≤ 1 := fun r' ↦
    ⟨sub_nonneg.mpr (hx r' f).2, sub_le_self 1 (hx r' f).1⟩
  have h1my : ∀ m', 0 ≤ 1 - y m' f ∧ 1 - y m' f ≤ 1 := fun m' ↦
    ⟨sub_nonneg.mpr (hy m' f).2, sub_le_self 1 (hy m' f).1⟩
  have hprod_x (T : Finset (Fin R)) :
      0 ≤ ∏ r' ∈ T, (1 - x r' f) ∧ ∏ r' ∈ T, (1 - x r' f) ≤ 1 :=
    ⟨Finset.prod_nonneg fun r' _ ↦ (h1mx r').1,
      Finset.prod_le_one₀ (fun r' _ ↦ (h1mx r').1) fun r' _ ↦ (h1mx r').2⟩
  have hprod_y (T : Finset (Fin M)) :
      0 ≤ ∏ m' ∈ T, (1 - y m' f) ∧ ∏ m' ∈ T, (1 - y m' f) ≤ 1 :=
    ⟨Finset.prod_nonneg fun m' _ ↦ (h1my m').1,
      Finset.prod_le_one₀ (fun m' _ ↦ (h1my m').1) fun m' _ ↦ (h1my m').2⟩
  have h0 : 0 ≤ retrievalDelayPiece0 := by unfold retrievalDelayPiece0; exact le_rfl
  have h1 : 0 ≤ retrievalDelayPiece1 localMbs τMR fileSize x y r f := by
    unfold retrievalDelayPiece1
    have := hMR; have := hs f; have := (h1mx r).1; have := (hy (localMbs r) f).1
    positivity
  have h2 : 0 ≤ retrievalDelayPiece2 localMbs τMR fileSize x y r f := by
    unfold retrievalDelayPiece2
    have := hMR; have := hs f; have := (h1mx r).1; have := (h1my (localMbs r)).1
    have hsub := sub_nonneg.mpr (hprod_x ((clusterRsus localMbs (localMbs r)).erase r)).2
    positivity
  have h3 : 0 ≤ retrievalDelayPiece3 localMbs τMR τMM fileSize x y r f := by
    unfold retrievalDelayPiece3
    have := hMR; have := hMM; have := hs f; have := (h1my (localMbs r)).1
    have hp := (hprod_x (clusterRsus localMbs (localMbs r))).1
    have hsub := sub_nonneg.mpr (hprod_y (Finset.univ.erase (localMbs r))).2
    positivity
  have h4 : 0 ≤ retrievalDelayPiece4 localMbs τMR τMM fileSize x y r f := by
    unfold retrievalDelayPiece4
    have := hMR; have := hMM; have := hs f
    have hp1 := (hprod_x (clusterRsus localMbs (localMbs r))).1
    have hp2 := (hprod_y Finset.univ).1
    have hsub := sub_nonneg.mpr (hprod_x (Finset.univ \ clusterRsus localMbs (localMbs r))).2
    positivity
  have h5 : 0 ≤ retrievalDelayPiece5 τMR τCM fileSize x y f := by
    unfold retrievalDelayPiece5
    have := hMR; have := hCM; have := hs f
    have hp1 := (hprod_x Finset.univ).1
    have hp2 := (hprod_y Finset.univ).1
    positivity
  unfold retrievalDelay
  linarith

end NetworkAndDelay

/-! ### 2. Expected Caching Cost and Expectation Factorization -/

section ExpectedCost

/-- Total expected caching cost `W(x, y)` (Equation (8)):
`∑ r, ∑ f, ∑ v, reqProb v f * γ_{r,f}(x, y) * resTime v r`. -/
def expectedCachingCost {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) : ℝ :=
  ∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V,
    reqProb v f * retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f * resTime v r

/-- Definitional formula for `expectedCachingCost`. -/
theorem expectedCachingCost_def {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) :
    expectedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime x y =
      ∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V,
        reqProb v f * retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f * resTime v r := by
  unfold expectedCachingCost; rfl

/-- Time-slot factorization identity (Eqs. (7)–(8)): summing `θ^1_{v,r,t} * θ^2_{v,f} * γ_{r,f}`
over `(r, f, v, t)` factors out `resTime v r = ∑ t, θ^1_{v,r,t}`. -/
theorem expectedCachingCost_eq_sum_slots {M R V F T : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (slotProb : Fin V → Fin R → Fin T → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) :
    ∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V, ∑ t : Fin T,
      slotProb v r t * reqProb v f *
        retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f =
      expectedCachingCost localMbs τMR τMM τCM fileSize reqProb
        (fun v r ↦ ∑ t : Fin T, slotProb v r t) x y := by
  rw [expectedCachingCost_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- Independence decomposition of expected transmission cost (Eq. (6)): if the residence-slot
indicator `θ₁` and content-request indicator `θ₂` are independent integrable random variables,
then `𝔼[θ₁ * θ₂ * γ_{r,f}] = 𝔼[θ₁] * 𝔼[θ₂] * γ_{r,f}`. -/
theorem expectedTransmissionCost_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {θ₁ θ₂ : Ω → ℝ} (hind : IndepFun θ₁ θ₂ μ) (h₁ : Integrable θ₁ μ) (h₂ : Integrable θ₂ μ)
    (γ : ℝ) :
    ∫ ω, θ₁ ω * θ₂ ω * γ ∂μ = (∫ ω, θ₁ ω ∂μ) * (∫ ω, θ₂ ω ∂μ) * γ := by
  rw [integral_mul_const]
  have hind_mul := hind.integral_mul_eq_mul_integral h₁.aestronglyMeasurable
    h₂.aestronglyMeasurable
  simpa only [Pi.mul_apply] using congrArg (· * γ) hind_mul

/-- Nonnegativity of `expectedCachingCost` when probabilities, residence times, file sizes, and
unit delays are nonnegative and relaxed decisions lie in `[0, 1]`. -/
theorem expectedCachingCost_nonneg {M R V F : ℕ} (localMbs : Fin R → Fin M)
    {τMR τMM τCM : ℝ} (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM)
    {fileSize : Fin F → ℝ} (hs : ∀ f, 0 ≤ fileSize f)
    {reqProb : Fin V → Fin F → ℝ} (hreq : ∀ v f, 0 ≤ reqProb v f)
    {resTime : Fin V → Fin R → ℝ} (hres : ∀ v r, 0 ≤ resTime v r)
    {x : Fin R → Fin F → ℝ} {y : Fin M → Fin F → ℝ}
    (hx : ∀ r f, 0 ≤ x r f ∧ x r f ≤ 1) (hy : ∀ m f, 0 ≤ y m f ∧ y m f ≤ 1) :
    0 ≤ expectedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime x y := by
  rw [expectedCachingCost_def]
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun f _ ↦
    Finset.sum_nonneg fun v _ ↦ ?_
  have hdel : 0 ≤ retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f := by
    rw [← retrievalDelay_eq_retrievalDelayPoly]
    exact retrievalDelay_nonneg_of_binary localMbs hMR hMM hCM hs hx hy r f
  exact mul_nonneg (mul_nonneg (hreq v f) hdel) (hres v r)

end ExpectedCost

/-! ### 3. Sigmoid Continuous Relaxation and Exterior Penalty Functional -/

section SigmoidAndPenalty

/-- Sigmoid-relaxed RSU decision matrix `x_{r,f} = σ(x̃_{r,f})`. -/
def sigmoidRsuVec {R F : ℕ} (xTilde : CachingRsuSpace R F) (r : Fin R) (f : Fin F) : ℝ :=
  Real.sigmoid (xTilde r f)

/-- Sigmoid-relaxed MBS decision matrix `y_{m,f} = σ(ỹ_{m,f})`. -/
def sigmoidMbsVec {M F : ℕ} (yTilde : CachingMbsSpace M F) (m : Fin M) (f : Fin F) : ℝ :=
  Real.sigmoid (yTilde m f)

@[simp]
theorem sigmoidRsuVec_apply {R F : ℕ} (xTilde : CachingRsuSpace R F) (r : Fin R) (f : Fin F) :
    sigmoidRsuVec xTilde r f = Real.sigmoid (xTilde r f) := by
  unfold sigmoidRsuVec; rfl

@[simp]
theorem sigmoidMbsVec_apply {M F : ℕ} (yTilde : CachingMbsSpace M F) (m : Fin M) (f : Fin F) :
    sigmoidMbsVec yTilde m f = Real.sigmoid (yTilde m f) := by
  unfold sigmoidMbsVec; rfl

/-- Sigmoid-relaxed RSU capacity constraint `P_r(σ(x̃_r))` (Eq. (23)). -/
def relaxedRsuConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  rsuConstraint fileSize capRSU (WithLp.toLp 2 fun f ↦ Real.sigmoid (xr f))

/-- Definitional formula for `relaxedRsuConstraint`. -/
theorem relaxedRsuConstraint_def {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ) :
    relaxedRsuConstraint fileSize capRSU =
      fun xr ↦ (∑ f : Fin F, Real.sigmoid (xr f) * fileSize f) - capRSU := by
  unfold relaxedRsuConstraint rsuConstraint; rfl

@[simp]
theorem relaxedRsuConstraint_apply {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) :
    relaxedRsuConstraint fileSize capRSU xr =
      (∑ f : Fin F, Real.sigmoid (xr f) * fileSize f) - capRSU := by
  unfold relaxedRsuConstraint rsuConstraint; rfl

/-- Sigmoid-relaxed MBS capacity constraint `Q_m(σ(ỹ_m))` (Eq. (23)). -/
def relaxedMbsConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) : ℝ :=
  mbsConstraint fileSize capMBS (WithLp.toLp 2 fun f ↦ Real.sigmoid (ym f))

/-- Definitional formula for `relaxedMbsConstraint`. -/
theorem relaxedMbsConstraint_def {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ) :
    relaxedMbsConstraint fileSize capMBS =
      fun ym ↦ (∑ f : Fin F, Real.sigmoid (ym f) * fileSize f) - capMBS := by
  unfold relaxedMbsConstraint mbsConstraint; rfl

@[simp]
theorem relaxedMbsConstraint_apply {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) :
    relaxedMbsConstraint fileSize capMBS ym =
      (∑ f : Fin F, Real.sigmoid (ym f) * fileSize f) - capMBS := by
  unfold relaxedMbsConstraint mbsConstraint; rfl

/-- Sigmoid-relaxed total expected caching cost `W̃(x̃, ỹ) = W(σ(x̃), σ(ỹ))` (Eq. (23)). -/
def relaxedCachingCost {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) : ℝ :=
  expectedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
    (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2)

/-- Definitional formula for `relaxedCachingCost`. -/
theorem relaxedCachingCost_def {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) :
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z =
      expectedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
        (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) := by
  unfold relaxedCachingCost; rfl

/-- Unconstrained interior equivalence for sigmoid relaxation (Eqs. (22)–(23)): any strict
interior point `x_{r,f}, y_{m,f} ∈ (0, 1)` satisfying the capacity constraints is realized by
`(x̃, ỹ) ∈ CachingJointSpace M R F`. -/
theorem exists_sigmoid_of_feasible_Ioo {M R F : ℕ} (fileSize : Fin F → ℝ)
    (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    {x : Fin R → Fin F → ℝ} {y : Fin M → Fin F → ℝ}
    (hx_mem : ∀ r f, x r f ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mem : ∀ m f, y m f ∈ Set.Ioo (0 : ℝ) 1)
    (hx_cap : ∀ r, rsuConstraint fileSize (capRSU r) (WithLp.toLp 2 (x r)) ≤ 0)
    (hy_cap : ∀ m, mbsConstraint fileSize (capMBS m) (WithLp.toLp 2 (y m)) ≤ 0) :
    ∃ z : CachingJointSpace M R F,
      (∀ r f, Real.sigmoid (z.ofLp.1 r f) = x r f) ∧
      (∀ m f, Real.sigmoid (z.ofLp.2 m f) = y m f) ∧
      (∀ r, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0) ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0) := by
  have hx_inv : ∀ r f, ∃ t : ℝ, Real.sigmoid t = x r f := fun r f ↦
    Real.range_sigmoid.symm.subset (hx_mem r f)
  have hy_inv : ∀ m f, ∃ t : ℝ, Real.sigmoid t = y m f := fun m f ↦
    Real.range_sigmoid.symm.subset (hy_mem m f)
  choose tx htx using hx_inv
  choose ty hty using hy_inv
  let z : CachingJointSpace M R F :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun r ↦ WithLp.toLp 2 (tx r)),
      WithLp.toLp 2 (fun m ↦ WithLp.toLp 2 (ty m)))
  refine ⟨z, htx, hty, fun r ↦ ?_, fun m ↦ ?_⟩
  · simpa [z, relaxedRsuConstraint_apply, htx r] using hx_cap r
  · simpa [z, relaxedMbsConstraint_apply, hty m] using hy_cap m

/-- Compatibility definition for the squared negative part `s ↦ (min s 0) ^ 2` (formerly
`Optimization.negPartSq` in `PaperLib.Optimization.PenaltyMethod.QuadraticPenalty`). -/
def Optimization.negPartSq (s : ℝ) : ℝ :=
  (min s 0) ^ 2

/-- Squared ReLU exterior penalty kernel `t ↦ (max t 0) ^ 2`, expressed directly via
`Optimization.negPartSq (-t)`. -/
def reluPosSq (t : ℝ) : ℝ :=
  Optimization.negPartSq (-t)

/-- Definitional formula for `reluPosSq`. -/
theorem reluPosSq_def (t : ℝ) : reluPosSq t = Optimization.negPartSq (-t) := by
  unfold reluPosSq; rfl

@[simp]
theorem reluPosSq_eq_max_sq (t : ℝ) : reluPosSq t = (max t 0) ^ 2 := by
  rw [reluPosSq_def, Optimization.negPartSq]
  have hmin : min (-t) 0 = -max t 0 := by
    rcases le_total t 0 with ht | ht
    · rw [min_eq_right (neg_nonneg.mpr ht), max_eq_right ht, neg_zero]
    · rw [min_eq_left (neg_nonpos.mpr ht), max_eq_left ht]
  rw [hmin, neg_sq]

/-- Exact derivative of `reluPosSq` everywhere on `ℝ` (including the kink `t = 0`). -/
theorem hasDerivAt_reluPosSq (t : ℝ) : HasDerivAt reluPosSq (2 * max t 0) t := by
  have hcongr : (fun s : ℝ ↦ (max s 0) ^ 2) = reluPosSq := by
    ext u; exact (reluPosSq_eq_max_sq u).symm
  rw [← hcongr]
  exact PaperLib.Optimization.hasDerivAt_max_zero_sq t

/-- Extended penalty objective `L(x̃, ỹ)` (Equation (24)):
`W̃(z) + (1/2) β ∑_r ReLU(P̃_r)^2 + (1/2) β ∑_m ReLU(Q̃_m)^2`. -/
def penaltyObjective {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) : ℝ :=
  relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z +
    (1 / 2) * β * ∑ r : Fin R, reluPosSq (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) +
    (1 / 2) * β * ∑ m : Fin M, reluPosSq (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))

/-- Definitional formula for `penaltyObjective` (Equation (24)). -/
theorem penaltyObjective_def {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) :
    penaltyObjective localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z =
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z +
        (1 / 2) * β *
          ∑ r : Fin R, reluPosSq (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) +
        (1 / 2) * β *
          ∑ m : Fin M, reluPosSq (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) := by
  unfold penaltyObjective; rfl

end SigmoidAndPenalty

/-! ### 4. Non-Vacuity Witness on a Multi-Cluster Network -/

section NonVacuity

/-- Concrete non-degenerate multi-cluster network witness (`M = 2`, `R = 3`, `V = 2`, `F = 2`)
demonstrating joint binary feasibility, interior sigmoid feasibility, and strict positivity of
expected caching cost. -/
theorem exists_jointly_feasible_caching_network :
    ∃ (localMbs : Fin 3 → Fin 2) (τMR τMM τCM : ℝ) (fileSize : Fin 2 → ℝ)
      (capRSU : Fin 3 → ℝ) (capMBS : Fin 2 → ℝ)
      (reqProb : Fin 2 → Fin 2 → ℝ) (resTime : Fin 2 → Fin 3 → ℝ)
      (xBin : Fin 3 → Fin 2 → ℝ) (yBin : Fin 2 → Fin 2 → ℝ)
      (z : CachingJointSpace 2 3 2),
      0 < τMR ∧ 0 < τMM ∧ 0 < τCM ∧
      (∀ f, 0 < fileSize f) ∧ (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f) ∧ (∀ v r, 0 < resTime v r) ∧
      IsFeasibleBinaryCache fileSize capRSU capMBS xBin yBin ∧
      (∀ r, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0) ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0) ∧
      0 < relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z := by
  let localMbs : Fin 3 → Fin 2 := ![0, 0, 1]
  let fileSize : Fin 2 → ℝ := ![1, 2]
  let capRSU : Fin 3 → ℝ := ![2, 2, 2]
  let capMBS : Fin 2 → ℝ := ![3, 3]
  let reqProb : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let resTime : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  let xBin : Fin 3 → Fin 2 → ℝ := fun _ f ↦ if f = 0 then 1 else 0
  let yBin : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let z : CachingJointSpace 2 3 2 :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 0)),
      WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 0)))
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, reqProb, resTime,
    xBin, yBin, z, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f <;> norm_num [fileSize]
  · intro r; fin_cases r <;> norm_num [capRSU]
  · intro m; fin_cases m <;> norm_num [capMBS]
  · intro _ _; norm_num [reqProb]
  · intro _ _; norm_num [resTime]
  · refine ⟨fun r f ↦ by by_cases hf : f = 0 <;> simp [xBin, hf], fun m f ↦ by simp [yBin],
      fun r ↦ ?_, fun m ↦ ?_⟩
    · fin_cases r <;> norm_num [rsuConstraint, fileSize, capRSU, xBin]
    · fin_cases m <;> norm_num [mbsConstraint, fileSize, capMBS, yBin]
  · intro r
    fin_cases r <;>
      simp [z, relaxedRsuConstraint_apply, Fin.sum_univ_two, fileSize, capRSU] <;> norm_num
  · intro m
    fin_cases m <;>
      simp [z, relaxedMbsConstraint_apply, Fin.sum_univ_two, fileSize, capMBS] <;> norm_num
  · rw [relaxedCachingCost_def, expectedCachingCost_def]
    refine Finset.sum_pos (fun r _ ↦ Finset.sum_pos (fun f _ ↦ Finset.sum_pos (fun v _ ↦ ?_)
      Finset.univ_nonempty) Finset.univ_nonempty) Finset.univ_nonempty
    have hdel : 0 < retrievalDelayPoly localMbs (1 / 100) (1 / 50) (1 / 10) fileSize
        (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) r f := by
      rw [← retrievalDelay_eq_retrievalDelayPoly]
      have hx : ∀ r' f', 0 ≤ sigmoidRsuVec z.ofLp.1 r' f' ∧
          sigmoidRsuVec z.ofLp.1 r' f' ≤ 1 := fun r' f' ↦
        ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
      have hy : ∀ m' f', 0 ≤ sigmoidMbsVec z.ofLp.2 m' f' ∧
          sigmoidMbsVec z.ofLp.2 m' f' ≤ 1 := fun m' f' ↦
        ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
      have h0 : 0 ≤ retrievalDelayPiece0 := by unfold retrievalDelayPiece0; exact le_rfl
      have h1 : 0 ≤ retrievalDelayPiece1 localMbs (1 / 100) fileSize
          (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) r f := by
        unfold retrievalDelayPiece1
        have hf0 : 0 ≤ fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hs1 := (hx r f).2; have hs2 := (hy (localMbs r) f).1
        positivity
      have h2 : 0 ≤ retrievalDelayPiece2 localMbs (1 / 100) fileSize
          (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) r f := by
        unfold retrievalDelayPiece2
        have hf0 : 0 ≤ fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hs1 := sub_nonneg.mpr (hx r f).2
        have hs2 := sub_nonneg.mpr (hy (localMbs r) f).2
        have hprod := sub_nonneg.mpr (Finset.prod_le_one₀
          (s := (clusterRsus localMbs (localMbs r)).erase r)
          (fun r' _ ↦ sub_nonneg.mpr (hx r' f).2) (fun r' _ ↦ sub_le_self 1 (hx r' f).1))
        positivity
      have h3 : 0 ≤ retrievalDelayPiece3 localMbs (1 / 100) (1 / 50) fileSize
          (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) r f := by
        unfold retrievalDelayPiece3
        have hf0 : 0 ≤ fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hs2 := sub_nonneg.mpr (hy (localMbs r) f).2
        have hprod1 := Finset.prod_nonneg (s := clusterRsus localMbs (localMbs r))
          fun r' _ ↦ sub_nonneg.mpr (hx r' f).2
        have hprod2 := sub_nonneg.mpr (Finset.prod_le_one₀
          (s := Finset.univ.erase (localMbs r))
          (fun m' _ ↦ sub_nonneg.mpr (hy m' f).2) (fun m' _ ↦ sub_le_self 1 (hy m' f).1))
        positivity
      have h4 : 0 ≤ retrievalDelayPiece4 localMbs (1 / 100) (1 / 50) fileSize
          (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) r f := by
        unfold retrievalDelayPiece4
        have hf0 : 0 ≤ fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hprod1 := Finset.prod_nonneg (s := clusterRsus localMbs (localMbs r))
          fun r' _ ↦ sub_nonneg.mpr (hx r' f).2
        have hprod2 := Finset.prod_nonneg (s := (Finset.univ : Finset (Fin 2)))
          fun m' _ ↦ sub_nonneg.mpr (hy m' f).2
        have hprod3 := sub_nonneg.mpr (Finset.prod_le_one₀
          (s := Finset.univ \ clusterRsus localMbs (localMbs r))
          (fun r' _ ↦ sub_nonneg.mpr (hx r' f).2) (fun r' _ ↦ sub_le_self 1 (hx r' f).1))
        positivity
      have h5 : 0 < retrievalDelayPiece5 (1 / 100) (1 / 10) fileSize
          (sigmoidRsuVec z.ofLp.1) (sigmoidMbsVec z.ofLp.2) f := by
        unfold retrievalDelayPiece5
        have hf0 : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hprod1 : 0 < ∏ r' : Fin 3, (1 - sigmoidRsuVec z.ofLp.1 r' f) :=
          Finset.prod_pos fun r' _ ↦ sub_pos.mpr (Real.sigmoid_lt_one _)
        have hprod2 : 0 < ∏ m' : Fin 2, (1 - sigmoidMbsVec z.ofLp.2 m' f) :=
          Finset.prod_pos fun m' _ ↦ sub_pos.mpr (Real.sigmoid_lt_one _)
        positivity
      unfold retrievalDelay
      linarith
    have hreq : 0 < reqProb v f := by norm_num [reqProb]
    have hres : 0 < resTime v r := by norm_num [resTime]
    positivity

end NonVacuity

end

end

end Papers.arxiv_2305_07584
