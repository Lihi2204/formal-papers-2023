module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_12044.Defs
public import Papers.arxiv_2307_12044.Microscopic
public import Papers.arxiv_2307_12044.TopologicalSubsampling
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Empirical Particle Distribution, Mean-Field Equivalence, and `ρ*` Erratum (`arXiv:2307.12044`)

Formalization of the $N$-particle empirical distribution (`eq:empirical_dist`, Remark 3) and the
topological-mass normalization discrepancy (`ρ* = M / N`) between the microscopic ODE
(`eq:dynamics`, `eq:validation_model_ord1`) and the unscaled mean-field equations
(`eq:boltz_strong`, `eq:boltzmann_ali`) from Giacomo Albi and Federica Ferrarese, *Kinetic
description of swarming dynamics with topological interaction and transient leaders*
(`AF_arxiv.tex`, `arXiv:2307.12044`).

## Main declarations

- **Empirical measures**: `empiricalTotalMeasure`, `empiricalJointMeasure`,
  `empiricalLabelMeasure`, `empiricalLabelMeasure_zero_add_one`,
  `integral_empiricalTotalMeasure`, `integral_empiricalLabelMeasure`, `empiricalWeakPairing`.
- **Empirical drift & normalization bridge**: `empiricalMeanFieldDrift`,
  `empiricalMeanFieldDrift_eq_sum`, `empiricalPureAlignmentDrift`,
  `empiricalPureAlignmentDrift_eq_sum`, `empiricalMeanFieldDrift_eq_rhoStar_smul_microVelRHS`,
  `inv_rhoStar_smul_empiricalMeanFieldDrift_eq`,
  `empiricalPureAlignmentDrift_eq_rhoStar_smul_validation`,
  `inv_rhoStar_smul_empiricalPureAlignmentDrift_eq`.
- **Weak mean-field equivalence**: `hasDerivAt_empiricalWeakPairing`,
  `repaired_empirical_isWeakMeanField`.
- **Counterexamples & non-vacuity (`N = 3`, `M = 2`, `ρ* = 2 / 3`)**: `orbitParams2D`,
  `orbitPos2D`, `orbitVel2D`, `orbitLam2D`, `orbit_isMicroSwarmSolution`,
  `orbit_approxTopologicalRadius_zero`, `erratum_empirical_meanField_drift_ne_microVelRHS`,
  `erratum_empirical_weakMeanField_fails_without_rhoStar`,
  `erratum_pureAlignment_empirical_missing_rhoStar`.

## Source correspondence (`AF_arxiv.tex`, `arXiv:2307.12044`)

- Lines 703–710: Remark 3 empirical distribution equivalence.
- Lines 185–191 and lines 690–694:
  microscopic vs mean-field topological scaling.
- Lines 901–913:
  pure-alignment validation ODE vs kinetic equation.

## Formalization Notes

Remark 3 (`eq:empirical_dist`, lines 703–710) asserts direct equivalence between `(3.28)`
(`eq:boltz_strong`) and `(2.1)` (`eq:dynamics`) on the $N$-particle empirical distribution, and
`(4.12)` (`eq:boltzmann_ali`, line 912) omits the `1 / ρ*` factor present in `(4.10)`
(`eq:validation_model_ord1`, line 902). Because `empiricalMeanFieldDrift` over a topological ball
of mass `ρ* = M / N` evaluates to `ρ* • microVelRHS`, the literal unscaled mean-field equation
differs by `ρ*` whenever `ρ* ≠ 1` (`erratum_empirical_meanField_drift_ne_microVelRHS`,
`erratum_empirical_weakMeanField_fails_without_rhoStar`,
`erratum_pureAlignment_empirical_missing_rhoStar`). Dividing the mean-field drift by `ρ*`
(equivalently scaling collision frequency by `1 / ρ*`) restores exact equivalence
(`repaired_empirical_isWeakMeanField`).
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

local notation:max "Vel " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Phase " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "BallS(" x ", " r ")" => SProd.sprod (Metric.closedBall x r) Set.univ

/-! ### Empirical particle measures and integration identities -/

section EmpiricalMeasures

variable {d N : ℕ}

/-- Total $N$-particle empirical phase-space measure
`N⁻¹ ∑ j, δ_{(x j, v j)}` via `TauCeti.Probability.empiricalFiniteMeasure`. -/
noncomputable def empiricalTotalMeasure (x v : Fin N → Vel d) : Measure (Phase d) :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun j ↦ (x j, v j)) : Measure (Phase d))

/-- Unfolding lemma for `empiricalTotalMeasure`. -/
theorem empiricalTotalMeasure_def (x v : Fin N → Vel d) :
    empiricalTotalMeasure x v =
      (TauCeti.Probability.empiricalFiniteMeasure (fun j ↦ (x j, v j)) : Measure (Phase d)) := by
  rfl

/-- Joint phase-space and binary-label $N$-particle empirical finite measure (`eq:empirical_dist`)
`N⁻¹ ∑ j, δ_{((x j, v j), λ j)}` via `TauCeti.Probability.empiricalFiniteMeasure`. -/
noncomputable def empiricalJointMeasure (x v : Fin N → Vel d) (lam : Fin N → Fin 2) :
    FiniteMeasure (Phase d × Fin 2) :=
  TauCeti.Probability.empiricalFiniteMeasure (fun j ↦ ((x j, v j), lam j))

/-- Unfolding lemma for `empiricalJointMeasure`. -/
theorem empiricalJointMeasure_def (x v : Fin N → Vel d) (lam : Fin N → Fin 2) :
    empiricalJointMeasure x v lam =
      TauCeti.Probability.empiricalFiniteMeasure (fun j ↦ ((x j, v j), lam j)) := by rfl

/-- Label-`l` slice of the $N$-particle empirical distribution on phase space:
`N⁻¹ ∑ j with λ j = l, δ_{(x j, v j)}`. -/
noncomputable def empiricalLabelMeasure (x v : Fin N → Vel d) (lam : Fin N → Fin 2)
    (l : Fin 2) : Measure (Phase d) :=
  ∑ j : Fin N, if lam j = l then ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, v j) else 0

/-- Unfolding lemma for `empiricalLabelMeasure`. -/
theorem empiricalLabelMeasure_def (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (l : Fin 2) :
    empiricalLabelMeasure x v lam l =
      ∑ j : Fin N, if lam j = l then ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x j, v j) else 0 := by rfl

/-- Summing `empiricalLabelMeasure` over follower (`0`) and leader (`1`) labels recovers
`empiricalTotalMeasure`. -/
theorem empiricalLabelMeasure_zero_add_one (x v : Fin N → Vel d) (lam : Fin N → Fin 2) :
    empiricalLabelMeasure x v lam 0 + empiricalLabelMeasure x v lam 1 =
      empiricalTotalMeasure x v := by
  rw [empiricalLabelMeasure_def, empiricalLabelMeasure_def, empiricalTotalMeasure_def,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : lam j = 0 ∨ lam j = 1 := by omega
  rcases h2 with h | h <;> simp [h]

/-- Integrating any function `φ : Phase d → E` against `empiricalTotalMeasure` averages `φ` over
the `N` particles. -/
theorem integral_empiricalTotalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x v : Fin N → Vel d) (φ : Phase d → E) :
    ∫ p, φ p ∂empiricalTotalMeasure x v = ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x j, v j) := by
  rw [empiricalTotalMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin]

/-- Integrating any function `φ : Phase d × Fin 2 → E` against `empiricalJointMeasure` averages
`φ` over the `N` labeled particles (`eq:empirical_dist`). -/
theorem integral_empiricalJointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (φ : Phase d × Fin 2 → E) :
    ∫ q, φ q ∂(empiricalJointMeasure x v lam : Measure (Phase d × Fin 2)) =
      ((N : ℝ)⁻¹) • ∑ j : Fin N, φ ((x j, v j), lam j) := by
  rw [empiricalJointMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin]

/-- Integrating any function `φ : Phase d → E` against `empiricalLabelMeasure x v lam l` yields
the `N⁻¹`-weighted sum over particles of label `l`. -/
theorem integral_empiricalLabelMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (l : Fin 2)
    (φ : Phase d → E) :
    ∫ p, φ p ∂empiricalLabelMeasure x v lam l =
      ((N : ℝ)⁻¹) • ∑ j : Fin N, if lam j = l then φ (x j, v j) else 0 := by
  rw [empiricalLabelMeasure_def, integral_finsetSum_measure, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlam : lam j = l
    · simp only [hlam, ↓reduceIte, integral_smul_measure, integral_dirac]
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp [hlam]
  · intro j _
    by_cases hlam : lam j = l
    · simp only [hlam, ↓reduceIte]
      have hne : ((N : ℝ≥0∞)⁻¹) ≠ ∞ := by
        rw [ENNReal.inv_ne_top]
        exact Nat.cast_ne_zero.mpr j.pos.ne'
      exact (integrable_dirac (by simp)).smul_measure hne
    · simp [hlam]

/-- Pairing of `empiricalLabelMeasure x v lam l` against a scalar phase-space test function
`ψ : Phase d → ℝ`. -/
noncomputable def empiricalWeakPairing (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (l : Fin 2)
    (ψ : Phase d → ℝ) : ℝ :=
  ∫ p, ψ p ∂empiricalLabelMeasure x v lam l

/-- Unfolding lemma for `empiricalWeakPairing`. -/
theorem empiricalWeakPairing_def (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (l : Fin 2)
    (ψ : Phase d → ℝ) :
    empiricalWeakPairing x v lam l ψ = ∫ p, ψ p ∂empiricalLabelMeasure x v lam l := by rfl

/-- Closed-form sum evaluation of `empiricalWeakPairing`. -/
theorem empiricalWeakPairing_eq_sum (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (l : Fin 2)
    (ψ : Phase d → ℝ) :
    empiricalWeakPairing x v lam l ψ =
      ((N : ℝ)⁻¹) * ∑ j : Fin N, if lam j = l then ψ (x j, v j) else 0 := by
  simpa [empiricalWeakPairing_def, smul_eq_mul] using integral_empiricalLabelMeasure x v lam l ψ

end EmpiricalMeasures

/-! ### Empirical mean-field drift and `ρ*` scaling bridge -/

section EmpiricalDrift

variable {d nSrc N : ℕ}

/-- Unscaled empirical mean-field drift (`eq:boltz_strong`) evaluated on `empiricalTotalMeasure`
inside `BallS(y, r)`. -/
noncomputable def empiricalMeanFieldDrift (P : SwarmParams d nSrc) (r : ℝ)
    (x v : Fin N → Vel d) (l : Fin 2) (y w : Vel d) : Vel d :=
  ∫ q in BallS(y, r), binaryKernel P l y q.1 w q.2 ∂empiricalTotalMeasure x v

/-- Unfolding lemma for `empiricalMeanFieldDrift`. -/
theorem empiricalMeanFieldDrift_def (P : SwarmParams d nSrc) (r : ℝ)
    (x v : Fin N → Vel d) (l : Fin 2) (y w : Vel d) :
    empiricalMeanFieldDrift P r x v l y w =
      ∫ q in BallS(y, r), binaryKernel P l y q.1 w q.2 ∂empiricalTotalMeasure x v := by rfl

/-- Exact finite-sum evaluation of `empiricalMeanFieldDrift`. -/
theorem empiricalMeanFieldDrift_eq_sum (P : SwarmParams d nSrc) (r : ℝ)
    (x v : Fin N → Vel d) (l : Fin 2) (y w : Vel d) :
    empiricalMeanFieldDrift P r x v l y w =
      ((N : ℝ)⁻¹) • ∑ j ∈ @Finset.filter (Fin N) (fun j ↦ x j ∈ Metric.closedBall y r)
          (Classical.decPred _) Finset.univ,
        binaryKernel P l y (x j) w (v j) := by
  classical
  rw [empiricalMeanFieldDrift_def,
    ← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ),
    integral_empiricalTotalMeasure]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x j ∈ Metric.closedBall y r
  · have hmem : (x j, v j) ∈ BallS(y, r) := ⟨hj, Set.mem_univ _⟩
    rw [Set.indicator_of_mem hmem]; simp [hj]
  · have hnmem : (x j, v j) ∉ BallS(y, r) := by simp [hj]
    rw [Set.indicator_of_notMem hnmem]; simp [hj]

/-- Unscaled empirical pure-alignment drift (`eq:boltzmann_ali`) evaluated on
`empiricalTotalMeasure` inside `BallS(y, r)`. -/
noncomputable def empiricalPureAlignmentDrift (r : ℝ) (x v : Fin N → Vel d) (y w : Vel d) :
    Vel d :=
  ∫ q in BallS(y, r), (q.2 - w) ∂empiricalTotalMeasure x v

/-- Unfolding lemma for `empiricalPureAlignmentDrift`. -/
theorem empiricalPureAlignmentDrift_def (r : ℝ) (x v : Fin N → Vel d) (y w : Vel d) :
    empiricalPureAlignmentDrift r x v y w =
      ∫ q in BallS(y, r), (q.2 - w) ∂empiricalTotalMeasure x v := by rfl

/-- Exact finite-sum evaluation of `empiricalPureAlignmentDrift`. -/
theorem empiricalPureAlignmentDrift_eq_sum (r : ℝ) (x v : Fin N → Vel d) (y w : Vel d) :
    empiricalPureAlignmentDrift r x v y w =
      ((N : ℝ)⁻¹) • ∑ j ∈ @Finset.filter (Fin N) (fun j ↦ x j ∈ Metric.closedBall y r)
          (Classical.decPred _) Finset.univ,
        (v j - w) := by
  classical
  rw [empiricalPureAlignmentDrift_def,
    ← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ),
    integral_empiricalTotalMeasure]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x j ∈ Metric.closedBall y r
  · have hmem : (x j, v j) ∈ BallS(y, r) := ⟨hj, Set.mem_univ _⟩
    rw [Set.indicator_of_mem hmem]; simp [hj]
  · have hnmem : (x j, v j) ∉ BallS(y, r) := by simp [hj]
    rw [Set.indicator_of_notMem hnmem]; simp [hj]

/-- For pure unit alignment (`cRep = 0`, `cAli = 1`, `cAtt = 0`, label `0`),
`empiricalMeanFieldDrift` agrees with `empiricalPureAlignmentDrift`. -/
theorem empiricalPureAlignmentDrift_eq_empiricalMeanFieldDrift (P : SwarmParams d nSrc)
    (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0)
    (r : ℝ) (x v : Fin N → Vel d) (y w : Vel d) :
    empiricalMeanFieldDrift P r x v 0 y w = empiricalPureAlignmentDrift r x v y w := by
  classical
  rw [empiricalMeanFieldDrift_eq_sum, empiricalPureAlignmentDrift_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [binaryKernel_zero, repulsionForce_def, alignmentForce_def, attractionForce_def,
    hcRep, hcAli, hcAtt]

/-- **Exact `ρ*` scaling relation**: whenever radius `r` isolates `topologicalNeighbors x (x i) M`
with `0 < M ≤ N` and `ρStar = M / N`, the unscaled empirical mean-field drift (`eq:boltz_strong`)
equals `ρStar • microVelRHS P M x v lam i` (`eq:dynamics`). -/
theorem empiricalMeanFieldDrift_eq_rhoStar_smul_microVelRHS (P : SwarmParams d nSrc) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) {ρStar r : ℝ} (hρ : ρStar = (M : ℝ) / N)
    (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (i : Fin N)
    (hball : ∀ j : Fin N,
      x j ∈ Metric.closedBall (x i) r ↔ j ∈ topologicalNeighbors x (x i) M) :
    empiricalMeanFieldDrift P r x v (lam i) (x i) (v i) =
      ρStar • microVelRHS P M x v lam i := by
  classical
  have hfilt : @Finset.filter (Fin N) (fun j ↦ x j ∈ Metric.closedBall (x i) r)
      (Classical.decPred _) Finset.univ = topologicalNeighbors x (x i) M := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hball j]
  rw [empiricalMeanFieldDrift_eq_sum, hfilt,
    microVelRHS_eq_sum_binaryKernel P hM hMN x v lam i, smul_smul, hρ, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- **Repaired empirical mean-field drift**: dividing `empiricalMeanFieldDrift` by `ρStar = M / N`
recovers `microVelRHS P M x v lam i` identically. -/
theorem inv_rhoStar_smul_empiricalMeanFieldDrift_eq (P : SwarmParams d nSrc) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) {ρStar r : ℝ} (hρ : ρStar = (M : ℝ) / N)
    (x v : Fin N → Vel d) (lam : Fin N → Fin 2) (i : Fin N)
    (hball : ∀ j : Fin N,
      x j ∈ Metric.closedBall (x i) r ↔ j ∈ topologicalNeighbors x (x i) M) :
    ρStar⁻¹ • empiricalMeanFieldDrift P r x v (lam i) (x i) (v i) =
      microVelRHS P M x v lam i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hM hMN).ne'
  have hρ_ne : ρStar ≠ 0 := by
    rw [hρ]; exact div_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hN
  rw [empiricalMeanFieldDrift_eq_rhoStar_smul_microVelRHS P hM hMN hρ x v lam i hball,
    smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]

/-- **Pure-alignment `ρ*` scaling relation**: `empiricalPureAlignmentDrift` (`eq:boltzmann_ali`)
equals `ρStar • validationAlignmentRHS` (`eq:validation_model_ord1`). -/
theorem empiricalPureAlignmentDrift_eq_rhoStar_smul_validation {M : ℕ}
    (hM : 0 < M) {ρStar r : ℝ} (hρ : ρStar = (M : ℝ) / N)
    (x v : Fin N → Vel d) (i : Fin N)
    (hball : ∀ j : Fin N,
      x j ∈ Metric.closedBall (x i) r ↔ j ∈ topologicalNeighbors x (x i) M) :
    empiricalPureAlignmentDrift r x v (x i) (v i) =
      ρStar • validationAlignmentRHS x M v i := by
  classical
  have hfilt : @Finset.filter (Fin N) (fun j ↦ x j ∈ Metric.closedBall (x i) r)
      (Classical.decPred _) Finset.univ = topologicalNeighbors x (x i) M := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hball j]
  rw [empiricalPureAlignmentDrift_eq_sum, hfilt, validationAlignmentRHS_def, smul_smul, hρ,
    div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- **Repaired pure-alignment drift**: dividing `empiricalPureAlignmentDrift` by `ρStar = M / N`
recovers `validationAlignmentRHS` (`eq:validation_model_ord1`). -/
theorem inv_rhoStar_smul_empiricalPureAlignmentDrift_eq {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) {ρStar r : ℝ} (hρ : ρStar = (M : ℝ) / N)
    (x v : Fin N → Vel d) (i : Fin N)
    (hball : ∀ j : Fin N,
      x j ∈ Metric.closedBall (x i) r ↔ j ∈ topologicalNeighbors x (x i) M) :
    ρStar⁻¹ • empiricalPureAlignmentDrift r x v (x i) (v i) =
      validationAlignmentRHS x M v i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hM hMN).ne'
  have hρ_ne : ρStar ≠ 0 := by
    rw [hρ]; exact div_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hN
  rw [empiricalPureAlignmentDrift_eq_rhoStar_smul_validation hM hρ x v i hball,
    smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]

end EmpiricalDrift

/-! ### Weak empirical time derivative and repaired Remark 3 equivalence -/

section WeakEmpiricalEquivalence

variable {d nSrc N : ℕ}

private lemma hasDerivAt_phaseSpace_comp {ψ : Phase d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {x v : ℝ → Vel d} {u a : Vel d} {t : ℝ}
    (hx : HasDerivAt x u t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ ψ (x s, v s))
      (⟪gradient (fun y ↦ ψ (y, v t)) (x t), u⟫ +
        ⟪gradient (fun w ↦ ψ (x t, w)) (v t), a⟫) t := by
  have hdiff := (hψ.differentiable one_ne_zero (x t, v t)).hasFDerivAt
  have hcomp := (hdiff.comp t (hx.hasFDerivAt.prodMk hv.hasFDerivAt)).hasDerivAt
  have hfst : fderiv ℝ ψ (x t, v t) (u, 0) = ⟪gradient (fun y ↦ ψ (y, v t)) (x t), u⟫ := by
    have h1 : HasFDerivAt (fun y : Vel d ↦ ψ (y, v t))
        ((fderiv ℝ ψ (x t, v t)).comp (ContinuousLinearMap.inl ℝ (Vel d) (Vel d))) (x t) :=
      hdiff.comp (x t) (hasFDerivAt_prodMk_left (x t) (v t))
    rw [inner_gradient_left, h1.fderiv]
    rfl
  have hsnd : fderiv ℝ ψ (x t, v t) (0, a) = ⟪gradient (fun w ↦ ψ (x t, w)) (v t), a⟫ := by
    have h2 : HasFDerivAt (fun w : Vel d ↦ ψ (x t, w))
        ((fderiv ℝ ψ (x t, v t)).comp (ContinuousLinearMap.inr ℝ (Vel d) (Vel d))) (v t) :=
      hdiff.comp (v t) (hasFDerivAt_prodMk_right (x t) (v t))
    rw [inner_gradient_left, h2.fderiv]
    rfl
  refine hcomp.congr_deriv ?_
  have hprod1 : ((ContinuousLinearMap.toSpanSingleton ℝ u).prod
      (ContinuousLinearMap.toSpanSingleton ℝ a)) (1 : ℝ) = (u, a) := by
    ext <;> simp
  have hsum : (u, a) = (u, (0 : Vel d)) + ((0 : Vel d), a) := by ext <;> simp
  rw [hdiff.fderiv, ContinuousLinearMap.comp_apply, hprod1, hsum, map_add, hfst, hsnd]

/-- Exact time derivative of `empiricalWeakPairing` along any differentiable particle trajectory
`(x, v)` with static labels `lam`. -/
theorem hasDerivAt_empiricalWeakPairing {x v a : ℝ → Fin N → Vel d} (lam : Fin N → Fin 2)
    (l : Fin 2) {ψ : Phase d → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ)
    (hx : ∀ j : Fin N, HasDerivAt (fun s ↦ x s j) (v t j) t)
    (hv : ∀ j : Fin N, HasDerivAt (fun s ↦ v s j) (a t j) t) :
    HasDerivAt (fun s ↦ empiricalWeakPairing (x s) (v s) lam l ψ)
      (∫ p, ⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ ∂empiricalLabelMeasure (x t) (v t) lam l +
        ((N : ℝ)⁻¹) * ∑ j : Fin N, if lam j = l then
          ⟪gradient (fun w ↦ ψ (x t j, w)) (v t j), a t j⟫ else 0) t := by
  have hfun : (fun s ↦ empiricalWeakPairing (x s) (v s) lam l ψ) = fun s ↦
      ((N : ℝ)⁻¹) * ∑ j : Fin N, if lam j = l then ψ (x s j, v s j) else 0 := by
    ext s; exact empiricalWeakPairing_eq_sum (x s) (v s) lam l ψ
  have hterm : ∀ j : Fin N, HasDerivAt
      (fun s ↦ if lam j = l then ψ (x s j, v s j) else 0)
      (if lam j = l then ⟪gradient (fun y ↦ ψ (y, v t j)) (x t j), v t j⟫ +
        ⟪gradient (fun w ↦ ψ (x t j, w)) (v t j), a t j⟫ else 0) t := fun j ↦ by
    by_cases hj : lam j = l
    · simpa [hj] using hasDerivAt_phaseSpace_comp hψ (hx j) (hv j)
    · simpa [hj] using hasDerivAt_const t (0 : ℝ)
  rw [hfun]
  refine ((HasDerivAt.fun_sum fun j _ ↦ hterm j).const_mul ((N : ℝ)⁻¹)).congr_deriv ?_
  rw [integral_empiricalLabelMeasure (x t) (v t) lam l
    (fun p ↦ ⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫), smul_eq_mul, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : lam j = l <;> simp [hj]

/-- **Repaired Remark 3 (`eq:empirical_dist`) equivalence**: along any `IsMicroSwarmSolution` with
static labels `lam` and label-`l` topological-radius selector `rStar`, the empirical measure
`empiricalLabelMeasure` satisfies the weak `1 / ρ*`-normalized mean-field equation identically
for every `C^1` test function `ψ`. -/
theorem repaired_empirical_isWeakMeanField (P : SwarmParams d nSrc) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) {ρStar : ℝ} (hρ : ρStar = (M : ℝ) / N)
    {x v : ℝ → Fin N → Vel d} (lam : Fin N → Fin 2)
    (hsol : IsMicroSwarmSolution P M x v (fun _ ↦ lam))
    (rStar : Vel d → ℝ) (t : ℝ) (l : Fin 2)
    (hball : ∀ i : Fin N, lam i = l → ∀ j : Fin N,
      x t j ∈ Metric.closedBall (x t i) (rStar (x t i)) ↔
        j ∈ topologicalNeighbors (x t) (x t i) M)
    {ψ : Phase d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    HasDerivAt (fun s ↦ empiricalWeakPairing (x s) (v s) lam l ψ)
      (∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
          ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
            ρStar⁻¹ • empiricalMeanFieldDrift P (rStar p.1) (x t) (v t) l p.1 p.2⟫)
        ∂empiricalLabelMeasure (x t) (v t) lam l) t := by
  rw [isMicroSwarmSolution_iff] at hsol
  have hd := hasDerivAt_empiricalWeakPairing
    (a := fun s j ↦ microVelRHS P M (x s) (v s) lam j) lam l hψ t
    (fun j ↦ (hsol j t).1) (fun j ↦ (hsol j t).2)
  refine hd.congr_deriv ?_
  rw [integral_empiricalLabelMeasure (x t) (v t) lam l, smul_eq_mul,
    integral_empiricalLabelMeasure (x t) (v t) lam l, smul_eq_mul, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : lam j = l
  · simp only [hj, ↓reduceIte]
    have hdrift : ρStar⁻¹ • empiricalMeanFieldDrift P (rStar (x t j)) (x t) (v t) l
        (x t j) (v t j) = microVelRHS P M (x t) (v t) lam j := by
      rw [← hj]
      exact inv_rhoStar_smul_empiricalMeanFieldDrift_eq P hM hMN hρ (x t) (v t) lam j
        (hball j hj)
    rw [hdrift]
  · simp [hj]

end WeakEmpiricalEquivalence

/-! ### Counterexamples to unscaled `eq:empirical_dist` and `eq:boltzmann_ali` (`N = 3, M = 2`) -/

section Counterexamples

/-- Two-dimensional pure-attraction parameters (`cAtt = 1`, all other strengths `0`). -/
def orbitParams2D : SwarmParams 2 0 where
  cRep := 0; cAli := 0; cAtt := 1; cV := 0; s := 0; cSrc := 0; cCtr := 0
  rBar := 1; rUnder := 1; eps := 1; sources := Fin.elim0; xCenter := 0

/-- Three-agent 2D orbiting-followers + stationary-leader positions (`N = 3`, `M = 2`):
agents `0` and `1` orbit at unit radius `±(cos t, sin t)`, while leader `2` stays at `(100, 0)`.
-/
noncomputable def orbitPos2D (t : ℝ) : Fin 3 → Vel 2 :=
  ![!₂[Real.cos t, Real.sin t], !₂[-Real.cos t, -Real.sin t], !₂[100, 0]]

/-- Three-agent 2D velocities matching `orbitPos2D`. -/
noncomputable def orbitVel2D (t : ℝ) : Fin 3 → Vel 2 :=
  ![!₂[-Real.sin t, Real.cos t], !₂[Real.sin t, -Real.cos t], 0]

/-- Mixed binary labels for the 3-agent orbit: two followers (`0`, `0`) and one leader (`1`). -/
def orbitLam2D : Fin 3 → Fin 2 := ![0, 0, 1]

private lemma orbitPos2D_dist_zero_one (t : ℝ) :
    ‖orbitPos2D t 1 - orbitPos2D t 0‖ = 2 := by
  have h0 : (orbitPos2D t 1 - orbitPos2D t 0) 0 = -2 * Real.cos t := by
    simp [orbitPos2D]; ring
  have h1 : (orbitPos2D t 1 - orbitPos2D t 0) 1 = -2 * Real.sin t := by
    simp [orbitPos2D]; ring
  have hsq : ‖orbitPos2D t 1 - orbitPos2D t 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (orbitPos2D t 1 - orbitPos2D t 0)]

private lemma orbitPos2D_dist_zero_two_gt (t : ℝ) :
    3 < ‖orbitPos2D t 2 - orbitPos2D t 0‖ := by
  have hc0 : (orbitPos2D t 2 - orbitPos2D t 0) 0 = 100 - Real.cos t := by
    simp [orbitPos2D]
  have hsq : (100 - Real.cos t) ^ 2 ≤ ‖orbitPos2D t 2 - orbitPos2D t 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖(orbitPos2D t 2 - orbitPos2D t 0) 1‖]
  nlinarith [norm_nonneg (orbitPos2D t 2 - orbitPos2D t 0), Real.cos_le_one t]

private lemma orbitPos2D_dist_one_two_gt (t : ℝ) :
    3 < ‖orbitPos2D t 2 - orbitPos2D t 1‖ := by
  have hc0 : (orbitPos2D t 2 - orbitPos2D t 1) 0 = 100 + Real.cos t := by
    simp [orbitPos2D, sub_neg_eq_add]
  have hsq : (100 + Real.cos t) ^ 2 ≤ ‖orbitPos2D t 2 - orbitPos2D t 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖(orbitPos2D t 2 - orbitPos2D t 1) 1‖]
  nlinarith [norm_nonneg (orbitPos2D t 2 - orbitPos2D t 1), Real.neg_one_le_cos t]

private lemma orbitPos2D_neighbors_zero (t : ℝ) :
    topologicalNeighbors (orbitPos2D t) (orbitPos2D t 0) 2 = {0, 1} := by
  have h12 : ‖orbitPos2D t 1 - orbitPos2D t 0‖ < ‖orbitPos2D t 2 - orbitPos2D t 0‖ := by
    rw [orbitPos2D_dist_zero_one]; linarith [orbitPos2D_dist_zero_two_gt t]
  have h01 : ‖orbitPos2D t 0 - orbitPos2D t 0‖ < ‖orbitPos2D t 1 - orbitPos2D t 0‖ := by
    rw [sub_self, norm_zero, orbitPos2D_dist_zero_one]; norm_num
  have hnot2 : (2 : Fin 3) ∉ topologicalNeighbors (orbitPos2D t) (orbitPos2D t 0) 2 := by
    intro hmem
    rw [mem_topologicalNeighbors] at hmem
    have hr1 : topoRank (orbitPos2D t) (orbitPos2D t 0) 0 <
        topoRank (orbitPos2D t) (orbitPos2D t 0) 1 :=
      (topoRank_lt_iff _ _).mpr ((topoLt_def _ _ _ _).mpr (Or.inl h01))
    have hr2 : topoRank (orbitPos2D t) (orbitPos2D t 0) 1 <
        topoRank (orbitPos2D t) (orbitPos2D t 0) 2 :=
      (topoRank_lt_iff _ _).mpr ((topoLt_def _ _ _ _).mpr (Or.inl h12))
    omega
  have hsub : topologicalNeighbors (orbitPos2D t) (orbitPos2D t 0) 2 ⊆ {0, 1} := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp
    · simp
    · exact (hnot2 hk).elim
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [card_topologicalNeighbors_of_le _ _ (by decide)]; decide)

private lemma orbitPos2D_neighbors_one (t : ℝ) :
    topologicalNeighbors (orbitPos2D t) (orbitPos2D t 1) 2 = {0, 1} := by
  have h02 : ‖orbitPos2D t 0 - orbitPos2D t 1‖ < ‖orbitPos2D t 2 - orbitPos2D t 1‖ := by
    rw [norm_sub_rev, orbitPos2D_dist_zero_one]; linarith [orbitPos2D_dist_one_two_gt t]
  have h10 : ‖orbitPos2D t 1 - orbitPos2D t 1‖ < ‖orbitPos2D t 0 - orbitPos2D t 1‖ := by
    rw [sub_self, norm_zero, norm_sub_rev, orbitPos2D_dist_zero_one]; norm_num
  have hnot2 : (2 : Fin 3) ∉ topologicalNeighbors (orbitPos2D t) (orbitPos2D t 1) 2 := by
    intro hmem
    rw [mem_topologicalNeighbors] at hmem
    have hr1 : topoRank (orbitPos2D t) (orbitPos2D t 1) 1 <
        topoRank (orbitPos2D t) (orbitPos2D t 1) 0 :=
      (topoRank_lt_iff _ _).mpr ((topoLt_def _ _ _ _).mpr (Or.inl h10))
    have hr2 : topoRank (orbitPos2D t) (orbitPos2D t 1) 0 <
        topoRank (orbitPos2D t) (orbitPos2D t 1) 2 :=
      (topoRank_lt_iff _ _).mpr ((topoLt_def _ _ _ _).mpr (Or.inl h02))
    omega
  have hsub : topologicalNeighbors (orbitPos2D t) (orbitPos2D t 1) 2 ⊆ {0, 1} := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp
    · simp
    · exact (hnot2 hk).elim
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [card_topologicalNeighbors_of_le _ _ (by decide)]; decide)

private lemma orbit_ball3_eq_neighbors_zero (t : ℝ) (j : Fin 3) :
    orbitPos2D t j ∈ Metric.closedBall (orbitPos2D t 0) 3 ↔
      j ∈ topologicalNeighbors (orbitPos2D t) (orbitPos2D t 0) 2 := by
  rw [orbitPos2D_neighbors_zero]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [Metric.mem_closedBall]
  · rw [Metric.mem_closedBall, dist_eq_norm, orbitPos2D_dist_zero_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, iff_true, or_true]
    norm_num
  · rw [Metric.mem_closedBall, dist_eq_norm]
    constructor
    · intro hle; linarith [orbitPos2D_dist_zero_two_gt t]
    · intro hmem; simp at hmem

private lemma orbit_ball3_eq_neighbors_one (t : ℝ) (j : Fin 3) :
    orbitPos2D t j ∈ Metric.closedBall (orbitPos2D t 1) 3 ↔
      j ∈ topologicalNeighbors (orbitPos2D t) (orbitPos2D t 1) 2 := by
  rw [orbitPos2D_neighbors_one]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, orbitPos2D_dist_zero_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, iff_true, true_or]
    norm_num
  · simp [Metric.mem_closedBall]
  · rw [Metric.mem_closedBall, dist_eq_norm]
    constructor
    · intro hle; linarith [orbitPos2D_dist_one_two_gt t]
    · intro hmem; simp at hmem

private lemma hasDerivAt_vel2 {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : Vel 2)) !₂[df, dg] t := by
  have h1 : (fun s ↦ (!₂[f s, g s] : Vel 2)) =
      fun s ↦ f s • (!₂[(1 : ℝ), 0] : Vel 2) + g s • (!₂[(0 : ℝ), 1] : Vel 2) := by
    ext s k; fin_cases k <;> simp
  have h2 : (!₂[df, dg] : Vel 2) =
      df • (!₂[(1 : ℝ), 0] : Vel 2) + dg • (!₂[(0 : ℝ), 1] : Vel 2) := by
    ext k; fin_cases k <;> simp
  rw [h1, h2]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- Global non-degenerate microscopic swarming ODE solution on `orbitParams2D` (`N = 3`, `M = 2`):
agents `0` and `1` orbit at angular speed `1` under topological attraction while leader `2` stays
at rest. -/
theorem orbit_isMicroSwarmSolution :
    IsMicroSwarmSolution orbitParams2D 2 orbitPos2D orbitVel2D (fun _ ↦ orbitLam2D) := by
  rw [isMicroSwarmSolution_iff]
  intro i t
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · simpa [orbitPos2D, orbitVel2D] using hasDerivAt_vel2 hcos hsin
    · have hrhs : microVelRHS orbitParams2D 2 (orbitPos2D t) (orbitVel2D t) orbitLam2D 0 =
          !₂[-Real.cos t, -Real.sin t] := by
        rw [microVelRHS_follower orbitParams2D 2 _ _ (by rfl), orbitPos2D_neighbors_zero,
          Finset.sum_pair (by decide)]
        ext k
        fin_cases k <;> simp [orbitParams2D, orbitPos2D, repulsionForce_def, alignmentForce_def,
          attractionForce_def] <;> ring
      rw [hrhs]
      simpa [orbitVel2D] using hasDerivAt_vel2 hsin.neg hcos
  · refine ⟨?_, ?_⟩
    · simpa [orbitPos2D, orbitVel2D] using hasDerivAt_vel2 hcos.neg hsin.neg
    · have hrhs : microVelRHS orbitParams2D 2 (orbitPos2D t) (orbitVel2D t) orbitLam2D 1 =
          !₂[Real.cos t, Real.sin t] := by
        rw [microVelRHS_follower orbitParams2D 2 _ _ (by rfl), orbitPos2D_neighbors_one,
          Finset.sum_pair (by decide)]
        ext k
        fin_cases k <;> simp [orbitParams2D, orbitPos2D, repulsionForce_def, alignmentForce_def,
          attractionForce_def] <;> ring
      rw [hrhs]
      simpa [orbitVel2D] using hasDerivAt_vel2 hsin hcos.neg
  · refine ⟨?_, ?_⟩
    · simpa [orbitPos2D, orbitVel2D] using hasDerivAt_const t (!₂[(100 : ℝ), 0] : Vel 2)
    · have hrhs : microVelRHS orbitParams2D 2 (orbitPos2D t) (orbitVel2D t) orbitLam2D 2 = 0 := by
        rw [microVelRHS_leader orbitParams2D 2 _ _ (by rfl)]
        simp [orbitParams2D, repulsionForce_def, centreForce_def, selfPropulsion_def]
      rw [hrhs]
      simpa [orbitVel2D] using hasDerivAt_const t (0 : Vel 2)

/-- Exact evaluation of the variational empirical topological radius `approxTopologicalRadius` for
the orbiting 3-agent swarm at target mass `ρ* = 2 / 3` (`M = 2`, `N = 3`). -/
theorem orbit_approxTopologicalRadius_zero (t : ℝ) :
    approxTopologicalRadius (orbitPos2D t) (orbitPos2D t 0) (2 / 3) = 2 := by
  rw [approxTopologicalRadius_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le (approxTopologicalRadius_set_bddBelow (orbitPos2D t) (orbitPos2D t 0) (2 / 3))
      ⟨by norm_num, ?_⟩
    have hfilt : Finset.univ.filter (fun k : Fin 3 ↦
        ‖orbitPos2D t k - orbitPos2D t 0‖ ≤ 2) = {0, 1} := by
      ext k
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp
      · simp [orbitPos2D_dist_zero_one]
      · rw [Finset.mem_filter]
        refine ⟨fun h ↦ by linarith [orbitPos2D_dist_zero_two_gt t, h.2], fun h ↦ by simp at h⟩
    simp only [subsampleMass_apply, hfilt]
    norm_num
  · refine le_csInf (approxTopologicalRadius_set_nonempty (by decide) (orbitPos2D t)
      (orbitPos2D t 0) (by norm_num)) ?_
    rintro r ⟨_, hr⟩
    by_contra hlt
    have hr2 : r < 2 := lt_of_not_ge hlt
    have hsub : Finset.univ.filter (fun k : Fin 3 ↦
        ‖orbitPos2D t k - orbitPos2D t 0‖ ≤ r) ⊆ {0} := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp
      · rw [orbitPos2D_dist_zero_one] at hk'; linarith
      · linarith [orbitPos2D_dist_zero_two_gt t]
    have hcard : ((Finset.univ.filter
        (fun k : Fin 3 ↦ ‖orbitPos2D t k - orbitPos2D t 0‖ ≤ r)).card : ℝ) ≤ 1 :=
      mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    simp only [subsampleMass_apply] at hr
    linarith

/-- **Counterexample to unscaled Remark 3 (`eq:empirical_dist`)**: on the global orbiting 3-agent
solution `orbitPos2D`, `orbitVel2D` (`N = 3, M = 2, ρ* = 2 / 3`), the unscaled empirical mean-field
drift equals `(2 / 3)` times `microVelRHS` and is strictly distinct from `microVelRHS`. -/
theorem erratum_empirical_meanField_drift_ne_microVelRHS (t : ℝ) :
    let mDrift := empiricalMeanFieldDrift orbitParams2D 3 (orbitPos2D t) (orbitVel2D t) 0
      (orbitPos2D t 0) (orbitVel2D t 0)
    let mMicro := microVelRHS orbitParams2D 2 (orbitPos2D t) (orbitVel2D t) orbitLam2D 0
    mDrift = (2 / 3 : ℝ) • mMicro ∧
      (3 / 2 : ℝ) • mDrift = mMicro ∧
      mDrift ≠ mMicro ∧ mMicro ≠ 0 := by
  intro mDrift mMicro
  have hm : mMicro = !₂[-Real.cos t, -Real.sin t] := by
    dsimp [mMicro]
    rw [microVelRHS_follower orbitParams2D 2 _ _ (by rfl), orbitPos2D_neighbors_zero,
      Finset.sum_pair (by decide)]
    ext k
    fin_cases k <;> simp [orbitParams2D, orbitPos2D, repulsionForce_def, alignmentForce_def,
      attractionForce_def] <;> ring
  have hmnz : mMicro ≠ 0 := by
    intro h0
    have hc : (-Real.cos t) ^ 2 + (-Real.sin t) ^ 2 = 0 := by
      have hk0 := congr_arg (fun z : Vel 2 ↦ z 0) h0
      have hk1 := congr_arg (fun z : Vel 2 ↦ z 1) h0
      rw [hm] at hk0 hk1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hk0 hk1
      rw [hk0, hk1]; norm_num
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hd : mDrift = (2 / 3 : ℝ) • mMicro :=
    empiricalMeanFieldDrift_eq_rhoStar_smul_microVelRHS orbitParams2D (by decide) (by decide)
      (by norm_num : (2 / 3 : ℝ) = (2 : ℕ) / (3 : ℕ)) (orbitPos2D t) (orbitVel2D t) orbitLam2D 0
      (orbit_ball3_eq_neighbors_zero t)
  have hrep : (3 / 2 : ℝ) • mDrift = mMicro := by
    rw [hd, smul_smul]; norm_num
  have hne : mDrift ≠ mMicro := fun heq ↦ by
    have hsub : ((1 / 3 : ℝ)) • mMicro = 0 := by
      rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num, sub_smul, one_smul, ← hd, heq, sub_self]
    exact hmnz (smul_eq_zero.mp hsub |>.resolve_left (by norm_num))
  exact ⟨hd, hrep, hne, hmnz⟩

/-- **Counterexample to the unscaled weak mean-field equation on the empirical distribution**
(`eq:empirical_dist`, `eq:boltz_strong`): on `orbit_isMicroSwarmSolution` at `t = 0` with a smooth
compactly supported test function `ψ`, the repaired `1 / ρ*`-normalized (`3 / 2`) weak equation
holds (`-1 / 3 = -1 / 3`), while the literal unscaled weak equation fails (`-1 / 3 ≠ -2 / 9`). -/
theorem erratum_empirical_weakMeanField_fails_without_rhoStar :
    let bx : ContDiffBump (orbitPos2D 0 0) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let bv : ContDiffBump (orbitVel2D 0 0) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let ψ : Phase 2 → ℝ := fun p ↦ bx p.1 * bv p.2 * p.2 0
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      deriv (fun s ↦ empiricalWeakPairing (orbitPos2D s) (orbitVel2D s) orbitLam2D 0 ψ) 0 =
        -(1 / 3 : ℝ) ∧
      (∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
          ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
            (3 / 2 : ℝ) • empiricalMeanFieldDrift orbitParams2D 3
              (orbitPos2D 0) (orbitVel2D 0) 0 p.1 p.2⟫)
        ∂empiricalLabelMeasure (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0) = -(1 / 3 : ℝ) ∧
      (∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
          ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
            empiricalMeanFieldDrift orbitParams2D 3
              (orbitPos2D 0) (orbitVel2D 0) 0 p.1 p.2⟫)
        ∂empiricalLabelMeasure (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0) = -(2 / 9 : ℝ) ∧
      deriv (fun s ↦ empiricalWeakPairing (orbitPos2D s) (orbitVel2D s) orbitLam2D 0 ψ) 0 ≠
        ∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
          ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
            empiricalMeanFieldDrift orbitParams2D 3
              (orbitPos2D 0) (orbitVel2D 0) 0 p.1 p.2⟫)
        ∂empiricalLabelMeasure (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0 := by
  intro bx bv ψ
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (((bx.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
      ((bv.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)).mul
      (((EuclideanSpace.proj 0 : Vel 2 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (orbitPos2D 0 0) 1).prod (isCompact_closedBall (orbitVel2D 0 0) 1))
      fun p hp ↦ ?_
    by_contra hn
    simp only [Set.mem_prod, not_and_or, Metric.mem_closedBall, not_le] at hn
    rcases hn with hx | hv
    · exact Function.mem_support.mp hp
        (by dsimp only [ψ]; rw [bx.zero_of_le_dist hx.le, zero_mul, zero_mul])
    · exact Function.mem_support.mp hp
        (by dsimp only [ψ]; rw [bv.zero_of_le_dist hv.le, mul_zero, zero_mul])
  have hbv_one : bv (orbitVel2D 0 0) = 1 :=
    bv.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hbx_one : bx (orbitPos2D 0 0) = 1 :=
    bx.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hψ_ev0 : (fun y : Vel 2 ↦ ψ (y, orbitVel2D 0 0)) =ᶠ[𝓝 (orbitPos2D 0 0)]
      fun _ ↦ orbitVel2D 0 0 0 := by
    filter_upwards [bx.eventuallyEq_one] with y hy
    dsimp only [ψ]; rw [hy, Pi.one_apply, hbv_one, one_mul, one_mul]
  have hψ_ev1 : (fun w : Vel 2 ↦ ψ (orbitPos2D 0 0, w)) =ᶠ[𝓝 (orbitVel2D 0 0)]
      fun w ↦ w 0 := by
    filter_upwards [bv.eventuallyEq_one] with w hw
    dsimp only [ψ]; rw [hbx_one, hw, Pi.one_apply, one_mul, one_mul]
  have hg_x0 : gradient (fun y ↦ ψ (y, orbitVel2D 0 0)) (orbitPos2D 0 0) = 0 :=
    (hasGradientAt_const (orbitPos2D 0 0) (orbitVel2D 0 0 0) |>.congr_of_eventuallyEq
      hψ_ev0).gradient
  have hg_v0 : gradient (fun w ↦ ψ (orbitPos2D 0 0, w)) (orbitVel2D 0 0) = !₂[1, 0] := by
    let proj0 : Vel 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hgrad : HasGradientAt (fun w : Vel 2 ↦ w 0) !₂[1, 0] (orbitVel2D 0 0) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine proj0.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp [proj0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.proj,
        PiLp.inner_apply, Fin.sum_univ_two]
    exact (hgrad.congr_of_eventuallyEq hψ_ev1).gradient
  have hdist10 : 1 ≤ dist (orbitPos2D 0 1) (orbitPos2D 0 0) := by
    rw [dist_eq_norm, orbitPos2D_dist_zero_one]; norm_num
  have hψ_x1_zero : (fun y : Vel 2 ↦ ψ (y, orbitVel2D 0 1)) =ᶠ[𝓝 (orbitPos2D 0 1)]
      fun _ ↦ 0 := by
    have hlt : 1 < dist (orbitPos2D 0 1) (orbitPos2D 0 0) := by
      rw [dist_eq_norm, orbitPos2D_dist_zero_one]; norm_num
    have hopen : IsOpen {y : Vel 2 | 1 < dist y (orbitPos2D 0 0)} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [hopen.mem_nhds hlt] with y hy
    dsimp only [ψ]
    rw [bx.zero_of_le_dist hy.le, zero_mul, zero_mul]
  have hg_x1 : gradient (fun y ↦ ψ (y, orbitVel2D 0 1)) (orbitPos2D 0 1) = 0 :=
    ((hasGradientAt_const _ (0 : ℝ)).congr_of_eventuallyEq hψ_x1_zero).gradient
  have hg_v1 : gradient (fun w ↦ ψ (orbitPos2D 0 1, w)) (orbitVel2D 0 1) = 0 := by
    have hbx1 : bx (orbitPos2D 0 1) = 0 := bx.zero_of_le_dist hdist10
    have hzero : (fun w : Vel 2 ↦ ψ (orbitPos2D 0 1, w)) = fun _ ↦ 0 := by
      ext w; dsimp only [ψ]; rw [hbx1, zero_mul, zero_mul]
    rw [hzero]; exact (hasGradientAt_const (orbitVel2D 0 1) (0 : ℝ)).gradient
  have hrep_deriv := (repaired_empirical_isWeakMeanField orbitParams2D (by decide) (by decide)
    (by norm_num : (2 / 3 : ℝ) = (2 : ℕ) / (3 : ℕ)) orbitLam2D orbit_isMicroSwarmSolution
    (fun _ ↦ 3) 0 0 (fun i hi j ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact orbit_ball3_eq_neighbors_zero 0 j
      · exact orbit_ball3_eq_neighbors_one 0 j
      · simp [orbitLam2D] at hi) (hψ_smooth.of_le (by simp))).deriv
  have hdrift0 := erratum_empirical_meanField_drift_ne_microVelRHS 0
  have hm0 : microVelRHS orbitParams2D 2 (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0 =
      !₂[-1, 0] := by
    rw [microVelRHS_follower orbitParams2D 2 _ _ (by rfl), orbitPos2D_neighbors_zero,
      Finset.sum_pair (by decide)]
    ext k; fin_cases k <;> simp [orbitParams2D, orbitPos2D, repulsionForce_def, alignmentForce_def,
      attractionForce_def]; norm_num
  have hd0 : empiricalMeanFieldDrift orbitParams2D 3 (orbitPos2D 0) (orbitVel2D 0) 0
      (orbitPos2D 0 0) (orbitVel2D 0 0) = !₂[-(2 / 3 : ℝ), 0] := by
    rw [hdrift0.1, hm0]; ext k; fin_cases k <;> simp
  have hlam0 : orbitLam2D 0 = 0 := rfl
  have hlam1 : orbitLam2D 1 = 0 := rfl
  have hlam2 : orbitLam2D 2 = 1 := rfl
  have hI_rep : (∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
      ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
        (3 / 2 : ℝ) • empiricalMeanFieldDrift orbitParams2D 3
          (orbitPos2D 0) (orbitVel2D 0) 0 p.1 p.2⟫)
      ∂empiricalLabelMeasure (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0) = -(1 / 3 : ℝ) := by
    rw [integral_empiricalLabelMeasure, smul_eq_mul, Fin.sum_univ_three]
    dsimp only
    simp only [hlam0, hlam1, hlam2, ↓reduceIte, one_ne_zero, add_zero]
    rw [hg_x0, hg_v0, hg_x1, hg_v1, hd0]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hI_unscaled : (∫ p, (⟪gradient (fun y ↦ ψ (y, p.2)) p.1, p.2⟫ +
      ⟪gradient (fun w ↦ ψ (p.1, w)) p.2,
        empiricalMeanFieldDrift orbitParams2D 3
          (orbitPos2D 0) (orbitVel2D 0) 0 p.1 p.2⟫)
      ∂empiricalLabelMeasure (orbitPos2D 0) (orbitVel2D 0) orbitLam2D 0) = -(2 / 9 : ℝ) := by
    rw [integral_empiricalLabelMeasure, smul_eq_mul, Fin.sum_univ_three]
    dsimp only
    simp only [hlam0, hlam1, hlam2, ↓reduceIte, one_ne_zero, add_zero]
    rw [hg_x0, hg_v0, hg_x1, hg_v1, hd0]
    simp only [inner_zero_left, zero_add, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, mul_one]
    norm_num
  have hderiv_val : deriv (fun s ↦ empiricalWeakPairing (orbitPos2D s) (orbitVel2D s)
      orbitLam2D 0 ψ) 0 = -(1 / 3 : ℝ) := by
    rw [hrep_deriv, show (2 / 3 : ℝ)⁻¹ = (3 / 2 : ℝ) by norm_num, hI_rep]
  refine ⟨hψ_smooth, hψ_supp, hderiv_val, hI_rep, hI_unscaled, ?_⟩
  rw [hderiv_val, hI_unscaled]; norm_num

/-- **Counterexample to unscaled `eq:boltzmann_ali` vs `eq:validation_model_ord1`**: on the 2D
`N = 3, M = 2` validation witness `(witnessPositions3, witnessVel3 !₂[1, 0])` (`ρ* = 2 / 3`),
`empiricalPureAlignmentDrift` equals `(2 / 3) • validationAlignmentRHS` and does not equal
`validationAlignmentRHS`. -/
theorem erratum_pureAlignment_empirical_missing_rhoStar (t : ℝ) :
    let v := witnessVel3 !₂[1, 0] t
    let eDrift := empiricalPureAlignmentDrift (3 / 2) witnessPositions3 v (witnessPositions3 0)
      (v 0)
    let vRHS := validationAlignmentRHS witnessPositions3 2 v 0
    eDrift = (2 / 3 : ℝ) • vRHS ∧
      (3 / 2 : ℝ) • eDrift = vRHS ∧
      eDrift ≠ vRHS ∧ vRHS ≠ 0 := by
  intro v eDrift vRHS
  have hball : ∀ j : Fin 3, witnessPositions3 j ∈ Metric.closedBall (witnessPositions3 0)
      (3 / 2) ↔ j ∈ topologicalNeighbors witnessPositions3 (witnessPositions3 0) 2 := by
    intro j
    rw [witnessNeighbors_zero]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [Metric.mem_closedBall, dist_self]
      simp only [Finset.mem_insert, Finset.mem_singleton, iff_true, true_or]
      norm_num
    · have h10 : ‖witnessPositions3 1 - witnessPositions3 0‖ = 1 := by
        simp [witnessPositions3_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [Metric.mem_closedBall, dist_eq_norm, h10]
      simp only [Finset.mem_insert, Finset.mem_singleton, iff_true, or_true]
      norm_num
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h3 : ‖witnessPositions3 2 - witnessPositions3 0‖ = 3 := by
        simp [witnessPositions3_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [h3]
      constructor
      · intro hle; norm_num at hle
      · intro hmem; simp at hmem
  have hd : eDrift = (2 / 3 : ℝ) • vRHS :=
    empiricalPureAlignmentDrift_eq_rhoStar_smul_validation (by decide)
      (by norm_num : (2 / 3 : ℝ) = (2 : ℕ) / (3 : ℕ)) witnessPositions3 v 0 hball
  have hv_val : vRHS = (-Real.exp (-t)) • !₂[1, 0] := by
    dsimp [vRHS, v]
    rw [validationAlignmentRHS_def, witnessNeighbors_zero, Finset.sum_pair (by decide),
      witnessVel3_def]
    ext k; fin_cases k <;> simp; ring
  have hvnz : vRHS ≠ 0 := by
    intro h0
    have hk0 := congr_arg (fun z : Vel 2 ↦ z 0) h0
    rw [hv_val] at hk0
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, PiLp.zero_apply,
      mul_one, neg_eq_zero] at hk0
    exact (Real.exp_pos (-t)).ne' hk0
  have hrep : (3 / 2 : ℝ) • eDrift = vRHS := by rw [hd, smul_smul]; norm_num
  have hne : eDrift ≠ vRHS := fun heq ↦ by
    have hsub : ((1 / 3 : ℝ)) • vRHS = 0 := by
      rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num, sub_smul, one_smul, ← hd, heq, sub_self]
    exact hvnz (smul_eq_zero.mp hsub |>.resolve_left (by norm_num))
  exact ⟨hd, hrep, hne, hvnz⟩

end Counterexamples

end Papers.arxiv_2307_12044
