module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2308_15318.EDMDConvergence
public import Papers.arxiv_2308_15318.InvariantDynamics
public import Papers.arxiv_2308_15318.MomentSDP

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Examples and Compiled-Source Discrepancies Verification

This module formalizes Section 6 (`s:examples`) of Bramburger and Fantuzzi (`arXiv:2308.15318v2`),
together with verification of Equation (6.1) and its quadratic repair:

1. **Joint non-vacuity witness (`ss:logistic`, `sec:InvMeas`)**: explicit 1D Archimedean
   semialgebraic datum `logisticDomainData` for `[-1, 1]` with `σ₁(x) = 1 - x₀²` and `R = 1`,
   quadratic logistic map datum `logisticPolyMapData` for `f(x) = 2x² - 1`, forward invariance
   of `[-1, 1]`, and joint feasibility of both the atomic Dirac measure at `-1/2` and the
   atomless invariant arcsine measure `logisticArcsineMeasure` for `MeasureLP`, `MeasureSDP`,
   and `MeasureSDPExtended`.
2. **The logistic map (`ss:logistic`, Eq. (6.1)–(6.4) and Remark 6.1)**:
   - Disproof of the literal printed Equation (6.1) (`x_{n+1} = 2x_n - 1`): fails to preserve
     `[-1, 1]`, does not fix `-1/2`, and does not preserve the arcsine density.
   - Quadratic formulation `logisticMap x = 2 * x ^ 2 - 1`: preserves `[-1, 1]`, fixes `-1/2`
     and `1`, admits the exact minimal period-3 orbit `{cos(2π/9), cos(4π/9), cos(8π/9)}`, and
     preserves the arcsine density `ρ_*(x) = (π √(1 - x²))⁻¹` with CDF `R_*(x) = 1/2 + arcsin(x)/π`
     and vanishing first moment `y₁ = 0`.
   - Remark 6.1 (`rem:ergodic-vs-not`): non-extremality (hence non-ergodicity) of convex
     combinations of distinct ergodic invariant probability measures while preserving linear
     objective values.
3. **Stochastic double-well system (`ss:double-well`, Eq. (6.5)–(6.6))**: drift, potential,
   unnormalized stationary density `ρ(x₁, x₂) = exp(-2 V(x₁, x₂) / σ²)`, exact verification of
   the stationary Fokker–Planck PDE, reflection symmetries across `x₂ = x₁` and `x₂ = -x₁`,
   deterministic equilibria `(±1/4, ±1/4)`, and global density peaks.
4. **Rössler system (`ss:rossler`, Eq. (6.7)–(6.8))**: vector field, normalized moment-matching
   objective, and the one-to-one correspondence between periodic points of a Poincaré return map
   and periodic orbits of the underlying continuous-time flow.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory MvPolynomial Optimization.SumOfSquares Set
open scoped ENNReal Topology

namespace Papers.arxiv_2308_15318

/-! ### 1. Joint Non-Vacuity Witness for `MeasureLP`, `MeasureSDP`, and `MeasureSDPExtended` -/

section NonVacuityWitness

/-- One-dimensional Archimedean basic semialgebraic datum for `[-1, 1] ⊆ ℝ¹` defined by the
single quadratic polynomial `σ₁(x) = 1 - x₀²` with Archimedean radius `R = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def logisticDomainData : SemialgebraicArchimedeanData 1 2 1 where
  sigma _ := (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2
  deg_le _ := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  R := 1
  archimedean_mem := by
    have hEq :
        (((1 : ℕ) : MvPolynomial (Fin 1) ℝ) ^ 2 - ∑ i : Fin 1, X i ^ 2) =
          (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 := by
      simp [Finset.univ_unique]
    rw [hEq]
    exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨0, rfl⟩

/-- Defining polynomial `σ₁(x) = 1 - x₀²` of `logisticDomainData`. -/
@[simp] theorem logisticDomainData_sigma (j : Fin 1) :
    logisticDomainData.sigma j = (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 := by
  unfold logisticDomainData
  rfl

/-- Archimedean radius `R = 1` of `logisticDomainData`. -/
@[simp] theorem logisticDomainData_R : logisticDomainData.R = 1 := by
  unfold logisticDomainData
  rfl

/-- The semialgebraic domain cut out by `logisticDomainData` is the closed interval `[-1, 1]`. -/
theorem logisticDomainData_domain :
    logisticDomainData.domain = {x : Fin 1 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 1} := by
  ext x
  simp only [SemialgebraicArchimedeanData.mem_domain_iff, logisticDomainData_sigma, map_sub,
    map_one, map_pow, eval_X, Set.mem_ofPred_eq, Fin.forall_fin_one]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hlo, hhi⟩ ↦ by nlinarith⟩

/-- Polynomial map datum `PolyMapData 1 2` representing the quadratic logistic map
`f(x₀) = 2 x₀² - 1` on `ℝ¹`. -/
@[nolint defsWithUnderscore]
noncomputable def logisticPolyMapData : PolyMapData 1 2 where
  comps _ := (2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1
  deg_le _ := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_mul _ _).trans ?_
    rw [show (2 : MvPolynomial (Fin 1) ℝ) = C 2 from rfl, totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  d_pos := by decide

/-- Coordinate polynomial of `logisticPolyMapData`. -/
@[simp] theorem logisticPolyMapData_comps (i : Fin 1) :
    logisticPolyMapData.comps i = (2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1 := by
  unfold logisticPolyMapData
  rfl

/-- Pointwise evaluation of `logisticPolyMapData.evalMap`. -/
theorem logisticPolyMapData_evalMap (x : Fin 1 → ℝ) (i : Fin 1) :
    logisticPolyMapData.evalMap x i = 2 * x 0 ^ 2 - 1 := by
  simp [PolyMapData.evalMap_apply]

/-- The quadratic logistic map maps `logisticDomainData.domain` (`[-1, 1]`) into itself. -/
theorem logisticPolyMapData_mapsTo_domain :
    MapsTo logisticPolyMapData.evalMap logisticDomainData.domain logisticDomainData.domain := by
  intro x hx
  rw [logisticDomainData_domain, Set.mem_ofPred_eq] at hx ⊢
  rw [logisticPolyMapData_evalMap]
  rcases hx with ⟨hlo, hhi⟩
  exact ⟨by nlinarith, by nlinarith⟩

/-- Fixed point `x₀ = -1/2` in `ℝ¹` for the quadratic logistic map. -/
@[nolint defsWithUnderscore]
noncomputable def logisticNegHalfPoint : Fin 1 → ℝ := fun _ ↦ (-1 / 2 : ℝ)

/-- Explicit definitional formula for `logisticNegHalfPoint`. -/
theorem logisticNegHalfPoint_def : logisticNegHalfPoint = fun _ ↦ (-1 / 2 : ℝ) := by
  unfold logisticNegHalfPoint
  rfl

/-- Coordinate evaluation of `logisticNegHalfPoint`. -/
@[simp, grind =] theorem logisticNegHalfPoint_apply (i : Fin 1) :
    logisticNegHalfPoint i = -1 / 2 := by
  unfold logisticNegHalfPoint
  rfl

/-- The point `x₀ = -1/2` belongs to `logisticDomainData.domain`. -/
theorem logisticNegHalfPoint_mem_domain :
    logisticNegHalfPoint ∈ logisticDomainData.domain := by
  rw [logisticDomainData_domain, Set.mem_ofPred_eq, logisticNegHalfPoint_apply]
  norm_num

/-- `logisticNegHalfPoint` is a fixed point of `logisticPolyMapData.evalMap`. -/
theorem logisticPolyMapData_evalMap_negHalf :
    logisticPolyMapData.evalMap logisticNegHalfPoint = logisticNegHalfPoint := by
  ext i
  simp only [logisticPolyMapData_evalMap, logisticNegHalfPoint_apply]
  norm_num

/-- Atomic Dirac probability measure `δ_{-1/2}` on `ℝ¹`. -/
@[nolint defsWithUnderscore]
noncomputable def logisticDiracMeasure : Measure (Fin 1 → ℝ) :=
  Measure.dirac logisticNegHalfPoint

/-- Explicit definitional formula for `logisticDiracMeasure`. -/
theorem logisticDiracMeasure_def :
    logisticDiracMeasure = Measure.dirac logisticNegHalfPoint := by
  unfold logisticDiracMeasure
  rfl

/-- Joint non-vacuity witness for `MeasureLP`: the Dirac measure `δ_{-1/2}` is feasible for
`MeasureLP` on `logisticDomainData.domain` under `logisticPolyMapData`. -/
theorem logisticDiracMeasure_measureLPFeasible :
    MeasureLPFeasible logisticDomainData.domain logisticPolyMapData logisticDiracMeasure := by
  rw [measureLPFeasible_iff, logisticDiracMeasure_def]
  refine ⟨inferInstance, ?_, ⟨logisticPolyMapData.measurable_evalMap, ?_⟩⟩
  · rw [Measure.dirac_apply' _ logisticDomainData.measurableSet_domain.compl]
    have hnot : logisticNegHalfPoint ∉ logisticDomainData.domainᶜ :=
      notMem_compl_iff.mpr logisticNegHalfPoint_mem_domain
    simp [Set.indicator_of_notMem hnot]
  · rw [Measure.map_dirac logisticNegHalfPoint, logisticPolyMapData_evalMap_negHalf]

/-- Joint non-vacuity witness for `MeasureSDP`: for every relaxation order `k ≥ 1`, the degree-`2k`
moment sequence of `δ_{-1/2}` is feasible for `MeasureSDP`. -/
theorem logisticDiracMeasure_truncation_feasible_sdp {k : ℕ} (hk : 1 ≤ k) :
    MeasureSDPFeasible logisticDomainData logisticPolyMapData k
      (truncateMoments (2 * k) (measureMoment logisticDiracMeasure)) :=
  logisticDiracMeasure_measureLPFeasible.truncation_feasible_sdp
    logisticPolyMapData_mapsTo_domain hk

/-- Joint non-vacuity witness for `MeasureSDPExtended`: for every `k ≥ 1` and `l ≥ 2k`, the
degree-`l` moment sequence of `δ_{-1/2}` is feasible for `MeasureSDPExtended`. -/
theorem logisticDiracMeasure_truncation_feasible_sdpExtended {k l : ℕ} (hk : 1 ≤ k)
    (hkl : 2 * k ≤ l) :
    MeasureSDPExtendedFeasible logisticDomainData logisticPolyMapData k l
      (truncateMoments l (measureMoment logisticDiracMeasure)) :=
  logisticDiracMeasure_measureLPFeasible.truncation_feasible_sdpExtended
    logisticPolyMapData_mapsTo_domain hk hkl

/-- Every defining polynomial of `logisticDomainData` is nonzero. -/
theorem logisticDomainData_sigma_ne_zero (j : Fin 1) : logisticDomainData.sigma j ≠ 0 := by
  intro h0
  have hval := congrArg (eval (fun _ ↦ (0 : ℝ))) h0
  simp at hval

/-- The defining polynomial of `logisticDomainData` explicitly equals the ball polynomial
`R² - ∑ᵢ Xᵢ²`. -/
theorem logisticDomainData_exists_ball :
    ∃ j₀ : Fin 1,
      logisticDomainData.sigma j₀ =
        (logisticDomainData.R : MvPolynomial (Fin 1) ℝ) ^ 2 - ∑ i : Fin 1, X i ^ 2 :=
  ⟨0, by simp [Finset.univ_unique]⟩

private lemma pullback_single_logistic (m : ℕ) :
    logisticPolyMapData.pullbackPoly (monomial (Finsupp.single 0 m) (1 : ℝ)) =
      ((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ m := by
  rw [PolyMapData.pullbackPoly_def, bind₁_monomial]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, logisticPolyMapData_comps]

private lemma totalDegree_pullback_single_logistic_le (m : ℕ) :
    (logisticPolyMapData.pullbackPoly (monomial (Finsupp.single 0 m) (1 : ℝ))).totalDegree ≤
      2 * m :=
  (logisticPolyMapData.totalDegree_pullbackPoly_le _).trans
    (Nat.mul_le_mul_left 2
      ((totalDegree_monomial (Finsupp.single (0 : Fin 1) m) (by norm_num : (1 : ℝ) ≠ 0)).le.trans
        (by simp)))

private lemma coeff_pullback_single_logistic_top (m : ℕ) :
    (logisticPolyMapData.pullbackPoly (monomial (Finsupp.single 0 m) (1 : ℝ))).coeff
      (Finsupp.single 0 (2 * m)) = (2 : ℝ) ^ m := by
  rw [pullback_single_logistic]
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : ((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ (k + 1) =
        C (2 : ℝ) * (((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k * X 0 ^ 2) -
          ((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k := by
      change ((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ (k + 1) =
        (2 : MvPolynomial (Fin 1) ℝ) *
            (((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k * X 0 ^ 2) -
          ((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k
      ring
    rw [hmul, coeff_sub, coeff_C_mul]
    have hlow : (((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k).coeff
        (Finsupp.single 0 (2 * (k + 1))) = 0 := by
      by_contra hne
      have hle := le_totalDegree (mem_support_iff.mpr hne)
      have hdeg : (((2 : MvPolynomial (Fin 1) ℝ) * X 0 ^ 2 - 1) ^ k).totalDegree ≤ 2 * k := by
        rw [← pullback_single_logistic]; exact totalDegree_pullback_single_logistic_le k
      have : (Finsupp.single (0 : Fin 1) (2 * (k + 1))).degree ≤ 2 * k := hle.trans hdeg
      simp only [Finsupp.degree_single] at this
      omega
    have hx2 : X (0 : Fin 1) ^ 2 = monomial (Finsupp.single 0 2) (1 : ℝ) := X_pow_eq_monomial
    have hsplit : Finsupp.single (0 : Fin 1) (2 * (k + 1)) =
        Finsupp.single 0 (2 * k) + Finsupp.single 0 2 := by
      ext; simp; ring
    rw [hlow, sub_zero]
    nth_rw 2 [hx2]
    rw [hsplit, coeff_mul_monomial, mul_one, ih]
    ring

/-- The quadratic logistic map `logisticPolyMapData` satisfies Assumption 4.1(i)
(`PolyMapIndependentIncrements`). -/
theorem logisticPolyMapData_independentIncrements :
    PolyMapIndependentIncrements logisticPolyMapData := by
  rw [polyMapIndependentIncrements_iff, linearIndependent_iff']
  intro s g hg o₀ ho₀
  by_contra hgo₀
  let deg : Option {α : Fin 1 →₀ ℕ // α ≠ 0} → ℕ :=
    fun o ↦ Option.elim o 0 (fun α ↦ 2 * α.1 0)
  have hdeg_inj : Function.Injective deg := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some β =>
        have hβ0 : β.1 0 ≠ 0 := fun h ↦ β.2 (Finsupp.ext fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i; exact h)
        simp [deg] at hab; omega
    | some α =>
      cases b with
      | none =>
        have hα0 : α.1 0 ≠ 0 := fun h ↦ α.2 (Finsupp.ext fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i; exact h)
        simp [deg] at hab; omega
      | some β =>
        simp [deg] at hab
        exact congrArg some (Subtype.ext (Finsupp.ext fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i; omega))
  let v : Option {α : Fin 1 →₀ ℕ // α ≠ 0} → MvPolynomial (Fin 1) ℝ :=
    fun o ↦ Option.elim o (1 : MvPolynomial (Fin 1) ℝ)
      fun α ↦ logisticPolyMapData.pullbackPoly (monomial α.1 1) - monomial α.1 1
  have hv_deg : ∀ o, (v o).totalDegree ≤ deg o := by
    intro o
    cases o with
    | none => simp [v, deg]
    | some α =>
      let m : ℕ := α.1 0
      have hα : α.1 = Finsupp.single 0 m :=
        Finsupp.ext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp [m]
      have hm0 : 1 ≤ m := by
        by_contra h
        exact α.2 (Finsupp.ext fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          change m = 0
          omega)
      simp only [v, deg, Option.elim_some]
      change
        (logisticPolyMapData.pullbackPoly (monomial α.1 1) - monomial α.1 1).totalDegree ≤ 2 * m
      rw [hα]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact totalDegree_pullback_single_logistic_le m
      · exact (totalDegree_monomial _ (by norm_num : (1 : ℝ) ≠ 0)).le.trans (by simp; omega)
  have hv_top : ∀ o, (v o).coeff (Finsupp.single 0 (deg o)) ≠ 0 := by
    intro o
    cases o with
    | none => simp [v, deg]
    | some α =>
      let m : ℕ := α.1 0
      have hα : α.1 = Finsupp.single 0 m :=
        Finsupp.ext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp [m]
      have hm0 : 1 ≤ m := by
        by_contra h
        exact α.2 (Finsupp.ext fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          change m = 0
          omega)
      have hne_idx : Finsupp.single (0 : Fin 1) m ≠ Finsupp.single 0 (2 * m) := by
        intro h; have := congrArg (fun f ↦ f 0) h; simp at this; omega
      simp only [v, deg, Option.elim_some]
      change (logisticPolyMapData.pullbackPoly (monomial α.1 1) - monomial α.1 1).coeff
        (Finsupp.single 0 (2 * m)) ≠ 0
      rw [hα, coeff_sub, coeff_pullback_single_logistic_top m, coeff_monomial]
      simp [hne_idx]
  let s' := s.filter fun o ↦ g o ≠ 0
  have hs'_ne : s'.Nonempty := ⟨o₀, Finset.mem_filter.mpr ⟨ho₀, hgo₀⟩⟩
  obtain ⟨o₁, ho₁_mem, ho₁_max⟩ := Finset.exists_max_image s' deg hs'_ne
  have ho₁_s : o₁ ∈ s := (Finset.mem_filter.mp ho₁_mem).1
  have hgo₁ : g o₁ ≠ 0 := (Finset.mem_filter.mp ho₁_mem).2
  have hcoeff_sum := congrArg (lcoeff ℝ (Finsupp.single (0 : Fin 1) (deg o₁))) hg
  rw [map_sum, map_zero] at hcoeff_sum
  simp only [map_smul, smul_eq_mul, lcoeff_apply] at hcoeff_sum
  have hsum_single :
      (∑ o ∈ s, g o * (v o).coeff (Finsupp.single 0 (deg o₁))) =
        g o₁ * (v o₁).coeff (Finsupp.single 0 (deg o₁)) := by
    refine Finset.sum_eq_single o₁ ?_ fun hnot ↦ False.elim (hnot ho₁_s)
    intro o ho hne_o
    by_cases hgo : g o = 0
    · rw [hgo, zero_mul]
    · have ho_s' : o ∈ s' := Finset.mem_filter.mpr ⟨ho, hgo⟩
      have hlt : deg o < deg o₁ :=
        lt_of_le_of_ne (ho₁_max o ho_s') fun h ↦ hne_o (hdeg_inj h)
      have hcoeff0 : (v o).coeff (Finsupp.single 0 (deg o₁)) = 0 := by
        by_contra hc
        have hle := le_totalDegree (mem_support_iff.mpr hc)
        simp at hle
        exact absurd (hle.trans (hv_deg o)) (not_le.mpr hlt)
      change g o * (v o).coeff (Finsupp.single 0 (deg o₁)) = 0
      rw [hcoeff0, mul_zero]
  have hzero : g o₁ * (v o₁).coeff (Finsupp.single 0 (deg o₁)) = 0 := by
    rw [← hsum_single]
    exact hcoeff_sum
  rcases mul_eq_zero.mp hzero with hl0 | hc0
  · exact hgo₁ hl0
  · exact hv_top o₁ hc0

/-- Atomless invariant arcsine probability measure on `[-1, 1] ⊆ ℝ¹` obtained as the pushforward
of normalized Lebesgue measure on `(0, π)` under `θ ↦ (cos θ)`. -/
@[nolint defsWithUnderscore]
noncomputable def logisticArcsineMeasure : Measure (Fin 1 → ℝ) :=
  Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
    (ENNReal.ofReal (1 / Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

/-- Explicit definitional formula for `logisticArcsineMeasure`. -/
theorem logisticArcsineMeasure_def :
    logisticArcsineMeasure =
      Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
        (ENNReal.ofReal (1 / Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  unfold logisticArcsineMeasure
  rfl

/-- `logisticArcsineMeasure` is a Borel probability measure on `ℝ¹`. -/
instance isProbabilityMeasure_logisticArcsineMeasure :
    IsProbabilityMeasure logisticArcsineMeasure := by
  refine ⟨?_⟩
  have hmeas : Measurable (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) :=
    (measurable_pi_iff.mpr fun _ ↦ Real.continuous_cos.measurable)
  rw [logisticArcsineMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  rw [one_div, inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

/-- `logisticArcsineMeasure` is supported inside `logisticDomainData.domain = [-1, 1]`. -/
theorem logisticArcsineMeasure_domain_compl :
    logisticArcsineMeasure logisticDomainData.domainᶜ = 0 := by
  have hmeas : Measurable (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) :=
    (measurable_pi_iff.mpr fun _ ↦ Real.continuous_cos.measurable)
  rw [logisticArcsineMeasure, Measure.map_apply hmeas logisticDomainData.measurableSet_domain.compl]
  have hpre :
      (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) ⁻¹' logisticDomainData.domainᶜ = ∅ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_compl_iff, logisticDomainData_domain, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rw [hpre, measure_empty]

private lemma poly_eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma poly_coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- `logisticArcsineMeasure` has non-algebraic support (`HasNonAlgebraicSupport`) on `ℝ¹`. -/
theorem logisticArcsineMeasure_hasNonAlgebraicSupport :
    HasNonAlgebraicSupport logisticArcsineMeasure := by
  rw [hasNonAlgebraicSupport_iff]
  intro p hp hzero
  have hmeas : Measurable (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) :=
    measurable_pi_iff.mpr fun _ ↦ Real.continuous_cos.measurable
  have hset : MeasurableSet {x : Fin 1 → ℝ | eval x p = 0} :=
    (MvPolynomial.continuous_eval p).measurable (measurableSet_singleton 0)
  rw [logisticArcsineMeasure, ae_map_iff hmeas.aemeasurable hset] at hzero
  have hsetθ : MeasurableSet {a : ℝ | ¬eval (fun _ : Fin 1 ↦ Real.cos a) p = 0} :=
    (hset.preimage hmeas).compl
  have hzero_vol :
      volume ({θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0}ᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) =
        0 := by
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply hsetθ, mul_eq_zero] at hzero
    rcases hzero with hpi | hvol
    · exfalso
      have hpos : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
      rw [ENNReal.ofReal_eq_zero] at hpi
      linarith
    · exact hvol
  let q : Polynomial ℝ := ∑ α ∈ p.support, Polynomial.C (p.coeff α) * Polynomial.X ^ (α 0)
  have hq_eval : ∀ θ : ℝ, q.eval (Real.cos θ) = eval (fun _ : Fin 1 ↦ Real.cos θ) p := by
    intro θ
    dsimp [q]
    rw [poly_eval_sum_finset]
    conv_rhs => rw [p.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    simp [Finset.univ_unique, mul_comm]
  have hq_ne : q ≠ 0 := by
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hp
    intro hq0
    have hcoeff0 : q.coeff (α 0) = 0 := by rw [hq0]; simp
    dsimp [q] at hcoeff0
    rw [poly_coeff_sum_finset] at hcoeff0
    simp only [Polynomial.coeff_C_mul_X_pow] at hcoeff0
    rw [Finset.sum_eq_single α] at hcoeff0
    · simp only [↓reduceIte] at hcoeff0
      exact (mem_support_iff.mp hα) hcoeff0
    · intro β _ hβα
      by_cases h0 : α 0 = β 0
      · exfalso
        apply hβα
        exact Finsupp.ext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact h0.symm
      · simp [h0]
    · intro hnot; exact False.elim (hnot hα)
  have hsub :
      {θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0} ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
        q.roots.toFinset.image Real.arccos := by
    intro θ ⟨hθ_eval, hθ_mem⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Real.cos θ, ?_, ?_⟩)
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, hq_eval]
      exact hθ_eval
    · exact Real.arccos_cos hθ_mem.1.le hθ_mem.2.le
  have hfinite :
      ({θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0} ∩ Set.Ioo (0 : ℝ) Real.pi).Finite :=
    (q.roots.toFinset.image Real.arccos).finite_toSet.subset hsub
  have hnull :
      volume ({θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0} ∩ Set.Ioo (0 : ℝ) Real.pi) = 0 :=
    hfinite.measure_zero volume
  have hfull : volume (Set.Ioo (0 : ℝ) Real.pi) = 0 := by
    have hunion :
        Set.Ioo (0 : ℝ) Real.pi ⊆
          ({θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0} ∩ Set.Ioo (0 : ℝ) Real.pi) ∪
          ({θ : ℝ | eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0}ᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) := by
      intro θ hθ
      by_cases h : eval (fun _ : Fin 1 ↦ Real.cos θ) p = 0
      · exact Or.inl ⟨h, hθ⟩
      · exact Or.inr ⟨h, hθ⟩
    exact measure_mono_null hunion (measure_union_null hnull hzero_vol)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hfull
  linarith [Real.pi_pos]

/-- `logisticPolyMapData.evalMap` preserves `logisticArcsineMeasure`. -/
theorem logisticArcsineMeasure_measurePreserving :
    MeasurePreserving logisticPolyMapData.evalMap logisticArcsineMeasure
      logisticArcsineMeasure := by
  refine ⟨logisticPolyMapData.measurable_evalMap, ?_⟩
  have hcos_meas : Measurable (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) :=
    measurable_pi_iff.mpr fun _ ↦ Real.continuous_cos.measurable
  rw [logisticArcsineMeasure, Measure.map_map logisticPolyMapData.measurable_evalMap hcos_meas]
  have hcomp :
      logisticPolyMapData.evalMap ∘ (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) =
        (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) ∘ (fun θ : ℝ ↦ 2 * θ) := by
    ext θ i
    simp [Real.cos_two_mul]
  rw [hcomp, ← Measure.map_map hcos_meas (measurable_const_mul 2)]
  have hmap_mul :
      Measure.map (fun θ : ℝ ↦ 2 * θ) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) =
        ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul 2) hs,
      Measure.restrict_apply ((measurable_const_mul 2) hs),
      smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hpre :
        (fun θ : ℝ ↦ 2 * θ) ⁻¹' s ∩ Set.Ioo (0 : ℝ) Real.pi =
          (fun θ : ℝ ↦ 2 * θ) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hmem, h0, hpi⟩; exact ⟨hmem, by linarith, by linarith⟩
      · rintro ⟨hmem, h0, hpi⟩; exact ⟨hmem, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply (measurable_const_mul 2) (hs.inter measurableSet_Ioo),
      Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), smul_apply, smul_eq_mul]
    norm_num
  have hsub_vol : Measure.map (fun θ : ℝ ↦ 2 * Real.pi - θ) (volume : Measure ℝ) = volume := by
    have hfun :
        (fun θ : ℝ ↦ 2 * Real.pi - θ) =
          (fun x : ℝ ↦ 2 * Real.pi + x) ∘ (fun θ : ℝ ↦ (-1 : ℝ) * θ) := by
      ext θ; dsimp; ring
    rw [hfun, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    have hneg_one : ENNReal.ofReal |(-1 : ℝ)⁻¹| = 1 := by norm_num
    rw [hneg_one, one_smul]
    exact MeasureTheory.map_add_left_eq_self (volume : Measure ℝ) (2 * Real.pi)
  have hmap_refl :
      Measure.map (fun θ : ℝ ↦ 2 * Real.pi - θ) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) =
        volume.restrict (Set.Ioo Real.pi (2 * Real.pi)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_sub _) hs,
      Measure.restrict_apply ((measurable_const_sub _) hs),
      Measure.restrict_apply hs]
    have hpre :
        (fun θ : ℝ ↦ 2 * Real.pi - θ) ⁻¹' s ∩ Set.Ioo (0 : ℝ) Real.pi =
          (fun θ : ℝ ↦ 2 * Real.pi - θ) ⁻¹' (s ∩ Set.Ioo Real.pi (2 * Real.pi)) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · rintro ⟨hmem, h0, hpi⟩; exact ⟨hmem, by linarith, by linarith⟩
      · rintro ⟨hmem, h0, hpi⟩; exact ⟨hmem, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply (measurable_const_sub _) (hs.inter measurableSet_Ioo), hsub_vol]
  have hsplit :
      volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) =
        volume.restrict (Set.Ioo (0 : ℝ) Real.pi) +
          volume.restrict (Set.Ioo Real.pi (2 * Real.pi)) := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
      Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [hx1.2, hx2.1]
    have hae :
        (Set.Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
          (Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      have hdiff :
          {x : ℝ | ¬((x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) ↔
            (x ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)))} ⊆ {Real.pi} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
        by_contra hne
        apply hx
        constructor
        · rintro ⟨h0, h2pi⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hgt, h2pi⟩
        · rintro (⟨h0, hpi⟩ | ⟨hpi, h2pi⟩)
          · exact ⟨h0, lt_trans hpi (by linarith [Real.pi_pos])⟩
          · exact ⟨lt_trans Real.pi_pos hpi, h2pi⟩
      exact measure_mono_null hdiff (by simp)
    rw [Measure.restrict_congr_set hae, Measure.restrict_union hdisj measurableSet_Ioo]
  have hcos_refl :
      Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
          (volume.restrict (Set.Ioo Real.pi (2 * Real.pi))) =
        Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    rw [← hmap_refl, Measure.map_map hcos_meas (measurable_const_sub _)]
    have hfun :
        (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ) ∘ (fun θ : ℝ ↦ 2 * Real.pi - θ) =
          fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ := by
      ext θ i; simp [Real.cos_two_pi_sub]
    rw [hfun]
  have hcos_smul :
      Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
          (ENNReal.ofReal (1 / Real.pi) • volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) =
        ENNReal.ofReal (1 / Real.pi) •
          Measure.map (fun θ : ℝ ↦ fun _ : Fin 1 ↦ Real.cos θ)
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Measure.map_smul _ hcos_meas.aemeasurable
  rw [Measure.map_smul _ (measurable_const_mul 2).aemeasurable, hmap_mul, hsplit,
    Measure.map_smul _ hcos_meas.aemeasurable, Measure.map_smul _ hcos_meas.aemeasurable,
    Measure.map_add _ _ hcos_meas, hcos_refl, hcos_smul]
  ext s hs
  simp only [smul_apply, add_apply, smul_eq_mul]
  have htwo_half : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← two_mul, ← mul_assoc (ENNReal.ofReal (1 / 2)), mul_comm (ENNReal.ofReal (1 / 2)) 2,
    htwo_half, one_mul]

/-- Genuine atomless joint non-vacuity witness for `MeasureLP`: `logisticArcsineMeasure` is
feasible for `MeasureLP` on `logisticDomainData.domain` under `logisticPolyMapData`. -/
theorem logisticArcsineMeasure_measureLPFeasible :
    MeasureLPFeasible logisticDomainData.domain logisticPolyMapData logisticArcsineMeasure :=
  measureLPFeasible_iff.mpr
    ⟨isProbabilityMeasure_logisticArcsineMeasure, logisticArcsineMeasure_domain_compl,
      logisticArcsineMeasure_measurePreserving⟩

/-- Joint non-vacuity witness for `MeasureSDPExtendedStrictlyFeasible` (and all standing hypotheses
of Proposition 4.1 and Theorem 4.3): for every `k ≥ 1` and `l ≥ 2k`, the degree-`l` moment vector
of the atomless `logisticArcsineMeasure` is strictly feasible for `MeasureSDPExtended`. -/
theorem logisticArcsineMeasure_strictlyFeasible_sdpExtended {k l : ℕ} (hk : 1 ≤ k)
    (hkl : 2 * k ≤ l) :
    MeasureSDPExtendedStrictlyFeasible logisticDomainData logisticPolyMapData k l
      (truncateMoments l (measureMoment logisticArcsineMeasure)) :=
  MeasureLPFeasible.truncation_strictlyFeasible_sdpExtended logisticDomainData_sigma_ne_zero
    logisticPolyMapData_mapsTo_domain logisticArcsineMeasure_measureLPFeasible
    logisticArcsineMeasure_hasNonAlgebraicSupport hk hkl

end NonVacuityWitness

/-! ### 2. Section 6.1 — The Logistic Map and Equation (6.1) Discrepancy Verification -/

section LogisticMap

/-- Literal linear formula `x ↦ 2x - 1` printed in Equation (6.1) of `arXiv:2308.15318v2`. -/
@[nolint defsWithUnderscore]
def literalLogisticMap (x : ℝ) : ℝ := 2 * x - 1

/-- Explicit definitional formula for `literalLogisticMap`. -/
theorem literalLogisticMap_def : literalLogisticMap = fun x ↦ 2 * x - 1 := by
  unfold literalLogisticMap
  rfl

/-- Pointwise evaluation of `literalLogisticMap`. -/
@[simp, grind =] theorem literalLogisticMap_apply (x : ℝ) : literalLogisticMap x = 2 * x - 1 := by
  unfold literalLogisticMap
  rfl

/-- Disproof (1): the literal map `x ↦ 2x - 1` sends `-1` to `-3 ∉ [-1, 1]`. -/
theorem literalLogisticMap_neg_one : literalLogisticMap (-1) = -3 := by
  rw [literalLogisticMap_apply]
  norm_num

/-- Disproof (1b): the literal map `x ↦ 2x - 1` does not map `[-1, 1]` into `[-1, 1]`. -/
theorem literalLogisticMap_not_mapsTo_Icc :
    ¬ MapsTo literalLogisticMap (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  intro h
  have hmem := h (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  rw [literalLogisticMap_neg_one] at hmem
  norm_num at hmem

/-- Disproof (2): `-1/2` is not a fixed point of `x ↦ 2x - 1` (`2(-1/2) - 1 = -2`). -/
theorem literalLogisticMap_neg_half : literalLogisticMap (-1 / 2) = -2 := by
  rw [literalLogisticMap_apply]
  norm_num

/-- Disproof (2b): `literalLogisticMap (-1 / 2) ≠ -1 / 2`. -/
theorem literalLogisticMap_neg_half_ne : literalLogisticMap (-1 / 2) ≠ -1 / 2 := by
  rw [literalLogisticMap_neg_half]
  norm_num

/-- Quadratic repair for Equation (6.1): the Chebyshev logistic map `f(x) = 2x² - 1` on
`[-1, 1]`. -/
@[nolint defsWithUnderscore]
def logisticMap (x : ℝ) : ℝ := 2 * x ^ 2 - 1

/-- Explicit definitional formula for `logisticMap`. -/
theorem logisticMap_def : logisticMap = fun x ↦ 2 * x ^ 2 - 1 := by
  unfold logisticMap
  rfl

/-- Pointwise evaluation of `logisticMap`. -/
@[simp, grind =] theorem logisticMap_apply (x : ℝ) : logisticMap x = 2 * x ^ 2 - 1 := by
  unfold logisticMap
  rfl

/-- Continuity of the quadratic logistic map `logisticMap`. -/
theorem logisticMap_continuous : Continuous logisticMap := by
  unfold logisticMap
  fun_prop

/-- The quadratic logistic map `x ↦ 2x² - 1` maps `[-1, 1]` into `[-1, 1]`. -/
theorem logisticMap_mapsTo_Icc :
    MapsTo logisticMap (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  rw [logisticMap_apply]
  rcases hx with ⟨hlo, hhi⟩
  exact ⟨by nlinarith, by nlinarith⟩

/-- `-1/2` is an exact fixed point of `logisticMap`. -/
theorem logisticMap_fixed_neg_half : logisticMap (-1 / 2) = -1 / 2 := by
  rw [logisticMap_apply]
  norm_num

/-- `1` is an exact fixed point of `logisticMap`. -/
theorem logisticMap_fixed_one : logisticMap 1 = 1 := by
  rw [logisticMap_apply]
  norm_num

/-- Trigonometric conjugacy `f(cos θ) = cos(2θ)` for the quadratic logistic map. -/
theorem logisticMap_cos (θ : ℝ) : logisticMap (Real.cos θ) = Real.cos (2 * θ) := by
  rw [logisticMap_apply, Real.cos_two_mul]

/-- First point `cos(2π/9) ≈ 0.76604` of the exact period-3 orbit of `logisticMap`. -/
@[nolint defsWithUnderscore]
noncomputable def p3_0 : ℝ := Real.cos (2 * Real.pi / 9)

/-- Second point `cos(4π/9) ≈ 0.17365` of the exact period-3 orbit of `logisticMap`. -/
@[nolint defsWithUnderscore]
noncomputable def p3_1 : ℝ := Real.cos (4 * Real.pi / 9)

/-- Third point `cos(8π/9) ≈ -0.93969` of the exact period-3 orbit of `logisticMap`. -/
@[nolint defsWithUnderscore]
noncomputable def p3_2 : ℝ := Real.cos (8 * Real.pi / 9)

/-- Explicit definitional formula for `p3_0`. -/
theorem p3_0_def : p3_0 = Real.cos (2 * Real.pi / 9) := by
  unfold p3_0
  rfl

/-- Explicit definitional formula for `p3_1`. -/
theorem p3_1_def : p3_1 = Real.cos (4 * Real.pi / 9) := by
  unfold p3_1
  rfl

/-- Explicit definitional formula for `p3_2`. -/
theorem p3_2_def : p3_2 = Real.cos (8 * Real.pi / 9) := by
  unfold p3_2
  rfl

/-- `logisticMap` maps `p3_0` to `p3_1`. -/
theorem logisticMap_p3_0 : logisticMap p3_0 = p3_1 := by
  rw [p3_0_def, logisticMap_cos, p3_1_def]
  ring_nf

/-- `logisticMap` maps `p3_1` to `p3_2`. -/
theorem logisticMap_p3_1 : logisticMap p3_1 = p3_2 := by
  rw [p3_1_def, logisticMap_cos, p3_2_def]
  ring_nf

/-- `logisticMap` maps `p3_2` back to `p3_0`. -/
theorem logisticMap_p3_2 : logisticMap p3_2 = p3_0 := by
  rw [p3_2_def, logisticMap_cos, p3_0_def]
  have hang : 2 * (8 * Real.pi / 9) = 2 * Real.pi - 2 * Real.pi / 9 := by ring
  rw [hang, Real.cos_two_pi_sub]

/-- `p3_0` is a period-3 point of `logisticMap`: `logisticMap^[3] p3_0 = p3_0`. -/
theorem logisticMap_iterate_three_p3_0 : logisticMap^[3] p3_0 = p3_0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    logisticMap_p3_0, logisticMap_p3_1, logisticMap_p3_2]

/-- `p3_0` and `p3_1` are distinct, so `{p3_0, p3_1, p3_2}` has minimal period 3. -/
theorem p3_0_ne_p3_1 : p3_0 ≠ p3_1 := by
  rw [p3_0_def, p3_1_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * Real.pi / 9 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have h2 : 4 * Real.pi / 9 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hlt : 2 * Real.pi / 9 < 4 * Real.pi / 9 := by linarith
  exact ne_of_gt (Real.strictAntiOn_cos h1 h2 hlt)

/-- Exact invariant arcsine probability density `ρ_*(x) = (π √(1 - x²))⁻¹` on `(-1, 1)`
(Equation (6.2)). -/
@[nolint defsWithUnderscore]
noncomputable def arcsineDensity (x : ℝ) : ℝ :=
  (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹

/-- Explicit definitional formula for `arcsineDensity`. -/
theorem arcsineDensity_def : arcsineDensity = fun x ↦ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ := by
  unfold arcsineDensity
  rfl

/-- Pointwise evaluation of `arcsineDensity`. -/
@[simp, grind =] theorem arcsineDensity_apply (x : ℝ) :
    arcsineDensity x = (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ := by
  unfold arcsineDensity
  rfl

/-- Exact cumulative distribution function `R_*(x) = 1/2 + arcsin(x)/π` of the arcsine measure
(Equation (6.4)). -/
@[nolint defsWithUnderscore]
noncomputable def arcsineCDF (x : ℝ) : ℝ :=
  1 / 2 + Real.arcsin x / Real.pi

/-- Explicit definitional formula for `arcsineCDF`. -/
theorem arcsineCDF_def : arcsineCDF = fun x ↦ 1 / 2 + Real.arcsin x / Real.pi := by
  unfold arcsineCDF
  rfl

/-- Pointwise evaluation of `arcsineCDF`. -/
@[simp, grind =] theorem arcsineCDF_apply (x : ℝ) :
    arcsineCDF x = 1 / 2 + Real.arcsin x / Real.pi := by
  unfold arcsineCDF
  rfl

/-- On `(-1, 1)`, the derivative of `arcsineCDF` equals `arcsineDensity`. -/
theorem hasDerivAt_arcsineCDF {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt arcsineCDF (arcsineDensity x) x := by
  rw [arcsineCDF_def]
  have h1 : x ≠ -1 := ne_of_gt hx.1
  have h2 : x ≠ 1 := ne_of_lt hx.2
  have hraw : HasDerivAt (fun t ↦ 1 / 2 + Real.arcsin t / Real.pi)
      ((1 / Real.sqrt (1 - x ^ 2)) / Real.pi) x :=
    ((Real.hasDerivAt_arcsin h1 h2).div_const Real.pi).const_add (1 / 2)
  have hval : (1 / Real.sqrt (1 - x ^ 2)) / Real.pi = arcsineDensity x := by
    rw [arcsineDensity_apply, one_div, div_eq_mul_inv, ← mul_inv, mul_comm]
  rw [hval] at hraw
  exact hraw

/-- Boundary value `R_*(-1) = 0` of the arcsine CDF. -/
theorem arcsineCDF_neg_one : arcsineCDF (-1) = 0 := by
  rw [arcsineCDF_apply, Real.arcsin_neg_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Boundary value `R_*(1) = 1` of the arcsine CDF. -/
theorem arcsineCDF_one : arcsineCDF 1 = 1 := by
  rw [arcsineCDF_apply, Real.arcsin_one]
  field_simp [Real.pi_ne_zero]
  ring

private lemma intervalIntegrable_arcsineDensity (a b : ℝ) :
    IntervalIntegrable arcsineDensity volume a b := by
  have hint : Integrable (fun x : ℝ ↦ Real.pi⁻¹ * (1 / Real.sqrt (1 - x ^ 2))) :=
    TauCeti.integrable_one_div_sqrt_one_sub_sq.const_mul Real.pi⁻¹
  have heq : arcsineDensity = fun x : ℝ ↦ Real.pi⁻¹ * (1 / Real.sqrt (1 - x ^ 2)) := by
    ext x
    rw [arcsineDensity_apply, one_div, ← mul_inv]
  rw [heq]
  exact hint.intervalIntegrable

private lemma intervalIntegrable_id_mul_arcsineDensity (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ x * arcsineDensity x) volume a b :=
  (intervalIntegrable_arcsineDensity a b).continuousOn_mul continuous_id.continuousOn

/-- Unit-mass normalization `∫_{-1}^1 ρ_*(x) dx = 1` of the arcsine density. -/
theorem integral_arcsineDensity :
    ∫ x in (-1 : ℝ)..1, arcsineDensity x = 1 := by
  have heq : (fun x : ℝ ↦ arcsineDensity x) =
      fun x : ℝ ↦ Real.pi⁻¹ * (1 / Real.sqrt (1 - x ^ 2)) := by
    ext x
    rw [arcsineDensity_apply, one_div, ← mul_inv]
  rw [heq, intervalIntegral.integral_const_mul, TauCeti.integral_one_div_sqrt_one_sub_sq,
    Real.arcsin_one, Real.arcsin_neg_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Vanishing first moment `y₁ = ∫_{-1}^1 x ρ_*(x) dx = 0` of the arcsine density. -/
theorem integral_mul_arcsineDensity :
    ∫ x in (-1 : ℝ)..1, x * arcsineDensity x = 0 := by
  have heven : ∀ x : ℝ, (-x) * arcsineDensity (-x) = -(x * arcsineDensity x) := by
    intro x
    simp only [arcsineDensity_apply, even_two, Even.neg_pow]
    ring
  have hneg := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x * arcsineDensity x)
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, heven, intervalIntegral.integral_neg] at hneg
  linarith

/-- Disproof (3): pushing `x` forward by the literal map `2x - 1` against the arcsine
density yields first moment `-1 ≠ 0`, so `2x - 1` does not preserve the arcsine measure. -/
theorem integral_literalLogisticMap_mul_arcsineDensity :
    ∫ x in (-1 : ℝ)..1, literalLogisticMap x * arcsineDensity x = -1 := by
  have heq : (fun x : ℝ ↦ literalLogisticMap x * arcsineDensity x) =
      fun x : ℝ ↦ 2 * (x * arcsineDensity x) - arcsineDensity x := by
    ext x
    rw [literalLogisticMap_apply]
    ring
  rw [heq, intervalIntegral.integral_sub
      ((intervalIntegrable_id_mul_arcsineDensity (-1) 1).const_mul 2)
      (intervalIntegrable_arcsineDensity (-1) 1),
    intervalIntegral.integral_const_mul, integral_mul_arcsineDensity, integral_arcsineDensity]
  ring

/-- Disproof (3b): the pushforward first moment under `literalLogisticMap` differs from
the arcsine first moment. -/
theorem literalLogisticMap_not_preserve_arcsine_first_moment :
    (∫ x in (-1 : ℝ)..1, literalLogisticMap x * arcsineDensity x) ≠
      (∫ x in (-1 : ℝ)..1, x * arcsineDensity x) := by
  rw [integral_literalLogisticMap_mul_arcsineDensity, integral_mul_arcsineDensity]
  norm_num

/-- Invariance of the arcsine measure under the quadratic logistic map `logisticMap x = 2x² - 1`:
under the trigonometric change of variables `x = cos θ` (`θ ∈ [0, π]`), `∫₀^π g(f(cos θ)) dθ =
∫₀^π g(cos θ) dθ` for every continuous observable `g : ℝ → ℝ`. -/
theorem arcsine_density_invariant_logisticMap (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..Real.pi, g (logisticMap (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
  have hcont : Continuous fun u : ℝ ↦ g (Real.cos u) := hg.comp Real.continuous_cos
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, g (logisticMap (Real.cos θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos (2 * θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [logisticMap_cos]
  rw [h1, intervalIntegral.integral_comp_mul_left (f := fun u ↦ g (Real.cos u))
      (by norm_num : (2 : ℝ) ≠ 0), mul_zero]
  have hsplit : (∫ u in (0 : ℝ)..(2 * Real.pi), g (Real.cos u)) =
      (∫ u in (0 : ℝ)..Real.pi, g (Real.cos u)) +
        ∫ u in Real.pi..(2 * Real.pi), g (Real.cos u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi)
      (hcont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl : (∫ u in Real.pi..(2 * Real.pi), g (Real.cos u)) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ g (Real.cos u)) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    have hpi : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hpi, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_two_pi_sub]
  rw [hsplit, hrefl, smul_eq_mul]
  ring

/-! #### Remark 6.1: Non-Ergodicity of Convex Combinations of Ergodic Invariant Measures -/

/-- General Remark 6.1 (`rem:ergodic-vs-not`): the midpoint `(1/2) μ₁ + (1/2) μ₂` of any two
distinct invariant Borel probability measures `μ₁ ≠ μ₂` belongs to `invariantProbMeasureSet f`
but is not an extreme point of `invariantProbMeasureSet f` (hence is not ergodic). -/
theorem midpoint_not_mem_extremePoints_invariantProbMeasureSet {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ₁ μ₂ : Measure X}
    (hμ₁ : μ₁ ∈ invariantProbMeasureSet f) (hμ₂ : μ₂ ∈ invariantProbMeasureSet f)
    (hne : μ₁ ≠ μ₂) :
    (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ ∈ invariantProbMeasureSet f ∧
      (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ ∉
        Set.extremePoints ℝ≥0∞ (invariantProbMeasureSet f) := by
  have ha : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.half_pos one_ne_zero
  have hab : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  refine ⟨convex_invariantProbMeasureSet f hμ₁ hμ₂ ha.le ha.le hab, fun hext ↦ ?_⟩
  rw [mem_extremePoints] at hext
  have hseg : (1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂ ∈ openSegment ℝ≥0∞ μ₁ μ₂ :=
    ⟨1 / 2, 1 / 2, ha, ha, hab, rfl⟩
  have hpair := hext.2 μ₁ hμ₁ μ₂ hμ₂ hseg
  exact hne (hpair.1.trans hpair.2.symm)

/-- Remark 6.1 objective preservation: if a linear functional `cost` assigns the same value to
two moment sequences `y₁, y₂`, then it assigns that common value to `(1/2) y₁ + (1/2) y₂`. -/
theorem linear_cost_midpoint_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (cost : V →ₗ[ℝ] ℝ) {y₁ y₂ : V} (hcost : cost y₁ = cost y₂) :
    cost ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) = cost y₁ := by
  rw [map_add, map_smul, map_smul, hcost]
  ring

/-- Explicit instantiation of Remark 6.1 on the quadratic logistic map `logisticMap`: the Dirac
measures `δ_{-1/2}` and `δ_1` are distinct invariant probability measures of `logisticMap`, so
their convex combination `(1/2) δ_{-1/2} + (1/2) δ_1` is invariant yet non-extremal (hence
non-ergodic). -/
theorem logisticMap_dirac_midpoint_invariant_not_extreme :
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∈
      invariantProbMeasureSet logisticMap ∧
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∉
      Set.extremePoints ℝ≥0∞ (invariantProbMeasureSet logisticMap) := by
  have hmeas : Measurable logisticMap := logisticMap_continuous.measurable
  have hμ₁ : Measure.dirac (-1 / 2 : ℝ) ∈ invariantProbMeasureSet logisticMap := by
    rw [mem_invariantProbMeasureSet_iff]
    refine ⟨inferInstance, ⟨hmeas, ?_⟩⟩
    rw [Measure.map_dirac (-1 / 2 : ℝ), logisticMap_fixed_neg_half]
  have hμ₂ : Measure.dirac (1 : ℝ) ∈ invariantProbMeasureSet logisticMap := by
    rw [mem_invariantProbMeasureSet_iff]
    refine ⟨inferInstance, ⟨hmeas, ?_⟩⟩
    rw [Measure.map_dirac (1 : ℝ), logisticMap_fixed_one]
  have hne : Measure.dirac (-1 / 2 : ℝ) ≠ Measure.dirac (1 : ℝ) := by
    intro heq
    have hval := congrArg (fun μ : Measure ℝ ↦ μ {(-1 / 2 : ℝ)}) heq
    simp only [Measure.dirac_apply', MeasurableSet.singleton, Set.indicator_singleton,
      Pi.single_eq_same] at hval
    rw [Pi.single_eq_of_ne (by norm_num : (1 : ℝ) ≠ -1 / 2)] at hval
    norm_num at hval
  exact midpoint_not_mem_extremePoints_invariantProbMeasureSet hμ₁ hμ₂ hne

end LogisticMap

/-! ### 3. Section 6.2 — Stochastic Double-Well System -/

section DoubleWell

/-- Drift vector field `a(x₁, x₂)` of the 2D stochastic double-well system (Equation (6.5)). -/
@[nolint defsWithUnderscore]
def doubleWellDrift (x : ℝ × ℝ) : ℝ × ℝ :=
  (-16 * (x.1 + x.2) ^ 3 + 2 * x.1 + 6 * x.2, -16 * (x.1 + x.2) ^ 3 + 6 * x.1 + 2 * x.2)

/-- Explicit definitional formula for `doubleWellDrift`. -/
theorem doubleWellDrift_def :
    doubleWellDrift = fun x : ℝ × ℝ ↦
      (-16 * (x.1 + x.2) ^ 3 + 2 * x.1 + 6 * x.2, -16 * (x.1 + x.2) ^ 3 + 6 * x.1 + 2 * x.2) := by
  unfold doubleWellDrift
  rfl

/-- Pointwise evaluation of `doubleWellDrift`. -/
@[simp, grind =] theorem doubleWellDrift_apply (x : ℝ × ℝ) :
    doubleWellDrift x =
      (-16 * (x.1 + x.2) ^ 3 + 2 * x.1 + 6 * x.2, -16 * (x.1 + x.2) ^ 3 + 6 * x.1 + 2 * x.2) := by
  unfold doubleWellDrift
  rfl

/-- Double-well potential `V(x₁, x₂) = ([4(x₁ + x₂)² - 1]² + 4(x₁ - x₂)²) / 4` such that
`a = -∇V`. -/
@[nolint defsWithUnderscore]
noncomputable def doubleWellPotential (x : ℝ × ℝ) : ℝ :=
  ((4 * (x.1 + x.2) ^ 2 - 1) ^ 2 + 4 * (x.1 - x.2) ^ 2) / 4

/-- Explicit definitional formula for `doubleWellPotential`. -/
theorem doubleWellPotential_def :
    doubleWellPotential = fun x : ℝ × ℝ ↦
      ((4 * (x.1 + x.2) ^ 2 - 1) ^ 2 + 4 * (x.1 - x.2) ^ 2) / 4 := by
  unfold doubleWellPotential
  rfl

/-- Pointwise evaluation of `doubleWellPotential`. -/
@[simp, grind =] theorem doubleWellPotential_apply (x : ℝ × ℝ) :
    doubleWellPotential x = ((4 * (x.1 + x.2) ^ 2 - 1) ^ 2 + 4 * (x.1 - x.2) ^ 2) / 4 := by
  unfold doubleWellPotential
  rfl

/-- Unnormalized stationary density `ρ(x₁, x₂) = exp(-2 V(x₁, x₂) / σ²)` of the stochastic
double-well system (Equation (6.6)). -/
@[nolint defsWithUnderscore]
noncomputable def doubleWellDensityUnnorm (σ : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * doubleWellPotential x / σ ^ 2)

/-- Explicit definitional formula for `doubleWellDensityUnnorm`. -/
theorem doubleWellDensityUnnorm_def (σ : ℝ) :
    doubleWellDensityUnnorm σ = fun x : ℝ × ℝ ↦ Real.exp (-2 * doubleWellPotential x / σ ^ 2) := by
  unfold doubleWellDensityUnnorm
  rfl

/-- Pointwise evaluation of `doubleWellDensityUnnorm`. -/
@[simp, grind =] theorem doubleWellDensityUnnorm_apply (σ : ℝ) (x : ℝ × ℝ) :
    doubleWellDensityUnnorm σ x = Real.exp (-2 * doubleWellPotential x / σ ^ 2) := by
  unfold doubleWellDensityUnnorm
  rfl

private lemma hasDerivAt_doubleWellPotential_fst (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ doubleWellPotential (t, x₂)) (-(doubleWellDrift (x₁, x₂)).1) x₁ := by
  rw [doubleWellPotential_def]
  have hsum : HasDerivAt (fun t ↦ t + x₂) 1 x₁ := (hasDerivAt_id x₁).add_const x₂
  have hdiff : HasDerivAt (fun t ↦ t - x₂) 1 x₁ := (hasDerivAt_id x₁).sub_const x₂
  have h1 : HasDerivAt (fun t ↦ 4 * (t + x₂) ^ 2 - 1)
      (4 * (2 * (x₁ + x₂) ^ 1 * 1)) x₁ :=
    (((hsum.pow 2).const_mul 4).sub_const 1)
  have h2 : HasDerivAt (fun t ↦ (4 * (t + x₂) ^ 2 - 1) ^ 2)
      (2 * (4 * (x₁ + x₂) ^ 2 - 1) ^ 1 * (4 * (2 * (x₁ + x₂) ^ 1 * 1))) x₁ :=
    h1.pow 2
  have h3 : HasDerivAt (fun t ↦ 4 * (t - x₂) ^ 2)
      (4 * (2 * (x₁ - x₂) ^ 1 * 1)) x₁ :=
    (hdiff.pow 2).const_mul 4
  have htot := (h2.add h3).div_const 4
  have hval :
      (2 * (4 * (x₁ + x₂) ^ 2 - 1) ^ 1 * (4 * (2 * (x₁ + x₂) ^ 1 * 1)) +
        4 * (2 * (x₁ - x₂) ^ 1 * 1)) / 4 =
      -(doubleWellDrift (x₁, x₂)).1 := by
    rw [doubleWellDrift_apply]
    ring
  rw [hval] at htot
  exact htot

private lemma hasDerivAt_doubleWellPotential_snd (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ doubleWellPotential (x₁, t)) (-(doubleWellDrift (x₁, x₂)).2) x₂ := by
  rw [doubleWellPotential_def]
  have hsum : HasDerivAt (fun t ↦ x₁ + t) 1 x₂ := (hasDerivAt_id x₂).const_add x₁
  have hdiff : HasDerivAt (fun t ↦ x₁ - t) (-1) x₂ := (hasDerivAt_id x₂).const_sub x₁
  have h1 : HasDerivAt (fun t ↦ 4 * (x₁ + t) ^ 2 - 1)
      (4 * (2 * (x₁ + x₂) ^ 1 * 1)) x₂ :=
    (((hsum.pow 2).const_mul 4).sub_const 1)
  have h2 : HasDerivAt (fun t ↦ (4 * (x₁ + t) ^ 2 - 1) ^ 2)
      (2 * (4 * (x₁ + x₂) ^ 2 - 1) ^ 1 * (4 * (2 * (x₁ + x₂) ^ 1 * 1))) x₂ :=
    h1.pow 2
  have h3 : HasDerivAt (fun t ↦ 4 * (x₁ - t) ^ 2)
      (4 * (2 * (x₁ - x₂) ^ 1 * (-1))) x₂ :=
    (hdiff.pow 2).const_mul 4
  have htot := (h2.add h3).div_const 4
  have hval :
      (2 * (4 * (x₁ + x₂) ^ 2 - 1) ^ 1 * (4 * (2 * (x₁ + x₂) ^ 1 * 1)) +
        4 * (2 * (x₁ - x₂) ^ 1 * (-1))) / 4 =
      -(doubleWellDrift (x₁, x₂)).2 := by
    rw [doubleWellDrift_apply]
    ring
  rw [hval] at htot
  exact htot

private lemma hasDerivAt_doubleWellDensityUnnorm_fst (σ x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ doubleWellDensityUnnorm σ (t, x₂))
      ((2 / σ ^ 2) * (doubleWellDrift (x₁, x₂)).1 * doubleWellDensityUnnorm σ (x₁, x₂)) x₁ := by
  rw [doubleWellDensityUnnorm_def]
  have hexp_arg : HasDerivAt (fun t ↦ -2 * doubleWellPotential (t, x₂) / σ ^ 2)
      (-2 * -(doubleWellDrift (x₁, x₂)).1 / σ ^ 2) x₁ :=
    ((hasDerivAt_doubleWellPotential_fst x₁ x₂).const_mul (-2)).div_const (σ ^ 2)
  have hexp := hexp_arg.exp
  have hval :
      Real.exp (-2 * doubleWellPotential (x₁, x₂) / σ ^ 2) *
        (-2 * -(doubleWellDrift (x₁, x₂)).1 / σ ^ 2) =
      (2 / σ ^ 2) * (doubleWellDrift (x₁, x₂)).1 * doubleWellDensityUnnorm σ (x₁, x₂) := by
    rw [doubleWellDensityUnnorm_apply]
    ring
  rw [hval] at hexp
  exact hexp

private lemma hasDerivAt_doubleWellDensityUnnorm_snd (σ x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ doubleWellDensityUnnorm σ (x₁, t))
      ((2 / σ ^ 2) * (doubleWellDrift (x₁, x₂)).2 * doubleWellDensityUnnorm σ (x₁, x₂)) x₂ := by
  rw [doubleWellDensityUnnorm_def]
  have hexp_arg : HasDerivAt (fun t ↦ -2 * doubleWellPotential (x₁, t) / σ ^ 2)
      (-2 * -(doubleWellDrift (x₁, x₂)).2 / σ ^ 2) x₂ :=
    ((hasDerivAt_doubleWellPotential_snd x₁ x₂).const_mul (-2)).div_const (σ ^ 2)
  have hexp := hexp_arg.exp
  have hval :
      Real.exp (-2 * doubleWellPotential (x₁, x₂) / σ ^ 2) *
        (-2 * -(doubleWellDrift (x₁, x₂)).2 / σ ^ 2) =
      (2 / σ ^ 2) * (doubleWellDrift (x₁, x₂)).2 * doubleWellDensityUnnorm σ (x₁, x₂) := by
    rw [doubleWellDensityUnnorm_apply]
    ring
  rw [hval] at hexp
  exact hexp

/-- **Stationary Fokker–Planck PDE**: for every nonzero noise intensity `σ ≠ 0` and every
`(x₁, x₂) ∈ ℝ²`, the unnormalized stationary density `ρ(x₁, x₂) = exp(-2 V(x₁, x₂) / σ²)` solves
`-∂_{x₁}(a₁ ρ) - ∂_{x₂}(a₂ ρ) + (σ² / 2)(∂_{x₁}² ρ + ∂_{x₂}² ρ) = 0`. -/
theorem doubleWell_stationary_fokker_planck {σ : ℝ} (hσ : σ ≠ 0) (x₁ x₂ : ℝ) :
    -deriv (fun t ↦ (doubleWellDrift (t, x₂)).1 * doubleWellDensityUnnorm σ (t, x₂)) x₁ -
      deriv (fun t ↦ (doubleWellDrift (x₁, t)).2 * doubleWellDensityUnnorm σ (x₁, t)) x₂ +
      (σ ^ 2 / 2) *
        (deriv (deriv (fun t ↦ doubleWellDensityUnnorm σ (t, x₂))) x₁ +
          deriv (deriv (fun t ↦ doubleWellDensityUnnorm σ (x₁, t))) x₂) = 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hd1 : (fun t ↦ (doubleWellDrift (t, x₂)).1 * doubleWellDensityUnnorm σ (t, x₂)) =
      fun t ↦ (σ ^ 2 / 2) * deriv (fun s ↦ doubleWellDensityUnnorm σ (s, x₂)) t := by
    ext t
    rw [(hasDerivAt_doubleWellDensityUnnorm_fst σ t x₂).deriv]
    field_simp [hσ2]
  have hd2 : (fun t ↦ (doubleWellDrift (x₁, t)).2 * doubleWellDensityUnnorm σ (x₁, t)) =
      fun t ↦ (σ ^ 2 / 2) * deriv (fun s ↦ doubleWellDensityUnnorm σ (x₁, s)) t := by
    ext t
    rw [(hasDerivAt_doubleWellDensityUnnorm_snd σ x₁ t).deriv]
    field_simp [hσ2]
  have hdiff1 : DifferentiableAt ℝ (deriv (fun s ↦ doubleWellDensityUnnorm σ (s, x₂))) x₁ := by
    have hfun : deriv (fun s ↦ doubleWellDensityUnnorm σ (s, x₂)) =
        fun t ↦ (2 / σ ^ 2) * (doubleWellDrift (t, x₂)).1 * doubleWellDensityUnnorm σ (t, x₂) := by
      ext t
      exact (hasDerivAt_doubleWellDensityUnnorm_fst σ t x₂).deriv
    rw [hfun]
    have hdrift : DifferentiableAt ℝ (fun t ↦ (doubleWellDrift (t, x₂)).1) x₁ := by
      simp only [doubleWellDrift_apply]
      fun_prop
    exact (hdrift.const_mul (2 / σ ^ 2)).mul
      (hasDerivAt_doubleWellDensityUnnorm_fst σ x₁ x₂).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (deriv (fun s ↦ doubleWellDensityUnnorm σ (x₁, s))) x₂ := by
    have hfun : deriv (fun s ↦ doubleWellDensityUnnorm σ (x₁, s)) =
        fun t ↦ (2 / σ ^ 2) * (doubleWellDrift (x₁, t)).2 * doubleWellDensityUnnorm σ (x₁, t) := by
      ext t
      exact (hasDerivAt_doubleWellDensityUnnorm_snd σ x₁ t).deriv
    rw [hfun]
    have hdrift : DifferentiableAt ℝ (fun t ↦ (doubleWellDrift (x₁, t)).2) x₂ := by
      simp only [doubleWellDrift_apply]
      fun_prop
    exact (hdrift.const_mul (2 / σ ^ 2)).mul
      (hasDerivAt_doubleWellDensityUnnorm_snd σ x₁ x₂).differentiableAt
  rw [hd1, hd2, deriv_const_mul _ hdiff1, deriv_const_mul _ hdiff2]
  ring

/-- Reflection symmetry `ρ(x₂, x₁) = ρ(x₁, x₂)` of the double-well density across `x₂ = x₁`. -/
theorem doubleWellDensityUnnorm_swap (σ : ℝ) (x : ℝ × ℝ) :
    doubleWellDensityUnnorm σ (x.2, x.1) = doubleWellDensityUnnorm σ x := by
  simp only [doubleWellDensityUnnorm_apply, doubleWellPotential_apply]
  congr 2
  ring

/-- Reflection symmetry `ρ(-x₂, -x₁) = ρ(x₁, x₂)` of the double-well density across `x₂ = -x₁`. -/
theorem doubleWellDensityUnnorm_neg_swap (σ : ℝ) (x : ℝ × ℝ) :
    doubleWellDensityUnnorm σ (-x.2, -x.1) = doubleWellDensityUnnorm σ x := by
  simp only [doubleWellDensityUnnorm_apply, doubleWellPotential_apply]
  congr 2
  ring

/-- `(1/4, 1/4)` is an equilibrium of the deterministic (`σ = 0`) double-well vector field. -/
theorem doubleWellDrift_quarter : doubleWellDrift (1 / 4, 1 / 4) = (0, 0) := by
  ext <;> (simp only [doubleWellDrift_apply]; norm_num)

/-- `(-1/4, -1/4)` is an equilibrium of the deterministic (`σ = 0`) double-well vector field. -/
theorem doubleWellDrift_neg_quarter : doubleWellDrift (-1 / 4, -1 / 4) = (0, 0) := by
  ext <;> (simp only [doubleWellDrift_apply]; norm_num)

/-- The double-well potential `V(x₁, x₂)` is everywhere non-negative. -/
theorem doubleWellPotential_nonneg (x : ℝ × ℝ) : 0 ≤ doubleWellPotential x := by
  rw [doubleWellPotential_apply]
  positivity

/-- The double-well potential `V(x₁, x₂)` vanishes if and only if `(x₁, x₂)` is one of the two
deterministic equilibria `(1/4, 1/4)` or `(-1/4, -1/4)`. -/
theorem doubleWellPotential_eq_zero_iff (x : ℝ × ℝ) :
    doubleWellPotential x = 0 ↔ x = (1 / 4, 1 / 4) ∨ x = (-1 / 4, -1 / 4) := by
  constructor
  · intro hV
    rw [doubleWellPotential_apply] at hV
    have hsum_zero : (4 * (x.1 + x.2) ^ 2 - 1) ^ 2 + 4 * (x.1 - x.2) ^ 2 = 0 := by linarith
    have h1 : (4 * (x.1 + x.2) ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - x.2)]
    have h2 : (x.1 - x.2) ^ 2 = 0 := by nlinarith [sq_nonneg (4 * (x.1 + x.2) ^ 2 - 1)]
    have hdiff : x.1 = x.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hquad : 4 * (x.1 + x.2) ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1
    have hprod : (4 * x.1 - 1) * (4 * x.1 + 1) = 0 := by
      rw [hdiff] at hquad
      nlinarith
    rcases mul_eq_zero.mp hprod with hpos | hneg
    · left
      ext <;> linarith
    · right
      ext <;> linarith
  · rintro (rfl | rfl) <;> (simp only [doubleWellPotential_apply]; norm_num)

/-- Peak value `ρ(1/4, 1/4) = 1` of the unnormalized double-well density. -/
theorem doubleWellDensityUnnorm_quarter (σ : ℝ) :
    doubleWellDensityUnnorm σ (1 / 4, 1 / 4) = 1 := by
  simp only [doubleWellDensityUnnorm_apply, doubleWellPotential_apply]
  norm_num

/-- Peak value `ρ(-1/4, -1/4) = 1` of the unnormalized double-well density. -/
theorem doubleWellDensityUnnorm_neg_quarter (σ : ℝ) :
    doubleWellDensityUnnorm σ (-1 / 4, -1 / 4) = 1 := by
  simp only [doubleWellDensityUnnorm_apply, doubleWellPotential_apply]
  norm_num

/-- Global upper bound `ρ(x₁, x₂) ≤ 1` achieved at the two deterministic equilibria
`(±1/4, ±1/4)`. -/
theorem doubleWellDensityUnnorm_le_one (σ : ℝ) (x : ℝ × ℝ) :
    doubleWellDensityUnnorm σ x ≤ 1 := by
  rw [doubleWellDensityUnnorm_apply, Real.exp_le_one_iff]
  have hV : 0 ≤ doubleWellPotential x := doubleWellPotential_nonneg x
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hσ2

/-- For nonzero noise `σ ≠ 0`, `ρ(x₁, x₂) = 1` if and only if `(x₁, x₂) ∈ {(1/4, 1/4),
(-1/4, -1/4)}`. -/
theorem doubleWellDensityUnnorm_eq_one_iff {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ × ℝ) :
    doubleWellDensityUnnorm σ x = 1 ↔ x = (1 / 4, 1 / 4) ∨ x = (-1 / 4, -1 / 4) := by
  rw [doubleWellDensityUnnorm_apply, Real.exp_eq_one_iff, div_eq_zero_iff]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [hσ2, or_false, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  exact doubleWellPotential_eq_zero_iff x

end DoubleWell

/-! ### 4. Section 6.3 — Rössler System and Poincaré Return-Map Correspondence -/

section Rossler

/-- Vector field of the chaotic Rössler system (Equation (6.7)) with standard parameters
`(a, b, c) = (0.1, 0.1, 18)`. -/
@[nolint defsWithUnderscore]
noncomputable def rosslerField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + (1 / 10 : ℝ) * x 1, (1 / 10 : ℝ) + x 2 * (x 0 - 18)]

/-- Explicit definitional formula for `rosslerField`. -/
theorem rosslerField_def :
    rosslerField = fun x : Fin 3 → ℝ ↦
      ![-x 1 - x 2, x 0 + (1 / 10 : ℝ) * x 1, (1 / 10 : ℝ) + x 2 * (x 0 - 18)] := by
  unfold rosslerField
  rfl

/-- First coordinate `dx₁/dt = -x₂ - x₃` of `rosslerField`. -/
@[simp, grind =] theorem rosslerField_zero (x : Fin 3 → ℝ) :
    rosslerField x 0 = -x 1 - x 2 := by
  unfold rosslerField
  rfl

/-- Second coordinate `dx₂/dt = x₁ + 0.1 x₂` of `rosslerField`. -/
@[simp, grind =] theorem rosslerField_one (x : Fin 3 → ℝ) :
    rosslerField x 1 = x 0 + (1 / 10 : ℝ) * x 1 := by
  unfold rosslerField
  rfl

/-- Third coordinate `dx₃/dt = 0.1 + x₃(x₁ - 18)` of `rosslerField`. -/
@[simp, grind =] theorem rosslerField_two (x : Fin 3 → ℝ) :
    rosslerField x 2 = (1 / 10 : ℝ) + x 2 * (x 0 - 18) := by
  unfold rosslerField
  rfl

/-- Normalized quadratic moment-matching objective `F(y) = ∑_{i=1}^3 (yᵢ - ỹᵢ)² / ỹᵢ²` used to
target the physical measure on the Rössler attractor (Equation (6.8)). -/
@[nolint defsWithUnderscore]
noncomputable def rosslerAttractorCost (yTilde y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (y i - yTilde i) ^ 2 / (yTilde i) ^ 2

/-- Explicit definitional formula for `rosslerAttractorCost`. -/
theorem rosslerAttractorCost_def :
    rosslerAttractorCost = fun yTilde y : Fin 3 → ℝ ↦
      ∑ i : Fin 3, (y i - yTilde i) ^ 2 / (yTilde i) ^ 2 := by
  unfold rosslerAttractorCost
  rfl

/-- Pointwise evaluation of `rosslerAttractorCost`. -/
@[simp, grind =] theorem rosslerAttractorCost_apply (yTilde y : Fin 3 → ℝ) :
    rosslerAttractorCost yTilde y = ∑ i : Fin 3, (y i - yTilde i) ^ 2 / (yTilde i) ^ 2 := by
  unfold rosslerAttractorCost
  rfl

/-- Non-negativity of `rosslerAttractorCost`. -/
theorem rosslerAttractorCost_nonneg (yTilde y : Fin 3 → ℝ) :
    0 ≤ rosslerAttractorCost yTilde y :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `rosslerAttractorCost` vanishes when `y = yTilde`. -/
theorem rosslerAttractorCost_self (yTilde : Fin 3 → ℝ) :
    rosslerAttractorCost yTilde yTilde = 0 := by
  simp [rosslerAttractorCost_apply]

/-- When all empirical first moments `ỹᵢ` are nonzero, `rosslerAttractorCost yTilde y = 0` if and
only if `y = yTilde`. -/
theorem rosslerAttractorCost_eq_zero_iff {yTilde y : Fin 3 → ℝ} (hy : ∀ i, yTilde i ≠ 0) :
    rosslerAttractorCost yTilde y = 0 ↔ y = yTilde := by
  rw [rosslerAttractorCost_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at hi
    rcases hi with hsub | hzero
    · exact sub_eq_zero.mp hsub
    · exact absurd hzero (hy i)
  · rintro rfl i _
    simp

private lemma flow_sum_returnTime_eq_iterate {E : Type*} (φ : ℝ → E → E)
    (hφ0 : ∀ x, φ 0 x = x) (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (P : E → E) (τ : E → ℝ) (hP : ∀ y, P y = φ (τ y) y) (y₀ : E) :
    ∀ k : ℕ, φ (∑ j ∈ Finset.range k, τ (P^[j] y₀)) y₀ = P^[k] y₀
  | 0 => by
    simp [hφ0]
  | k + 1 => by
    rw [Finset.sum_range_succ, add_comm, hφadd,
      flow_sum_returnTime_eq_iterate φ hφ0 hφadd P τ hP y₀ k, ← hP,
      Function.iterate_succ_apply']

/-- **Poincaré Return-Map Periodic-Orbit Correspondence (`ss:rossler`)**: if `P : E → E` is the
Poincaré return map of a continuous-time flow `φ : ℝ → E → E` with positive return time
`τ : E → ℝ` (`P(y) = φ(τ(y), y)` with `τ(y) > 0`), then every period-`p` point `y₀` (`p ≥ 1`,
`P^[p] y₀ = y₀`) yields a periodic orbit of `φ` of strictly positive period
`T = ∑_{j=0}^{p-1} τ(P^[j] y₀)`. -/
theorem poincare_periodic_orbit_correspondence {E : Type*} (φ : ℝ → E → E)
    (hφ0 : ∀ x, φ 0 x = x) (hφadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (P : E → E) (τ : E → ℝ) (hP : ∀ y, P y = φ (τ y) y) (hτ : ∀ y, 0 < τ y)
    {p : ℕ} (hp : 1 ≤ p) {y₀ : E} (hy₀ : P^[p] y₀ = y₀) :
    0 < ∑ j ∈ Finset.range p, τ (P^[j] y₀) ∧
      φ (∑ j ∈ Finset.range p, τ (P^[j] y₀)) y₀ = y₀ := by
  refine ⟨?_, ?_⟩
  · exact Finset.sum_pos (fun j _ ↦ hτ (P^[j] y₀))
      ⟨0, Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)⟩
  · rw [flow_sum_returnTime_eq_iterate φ hφ0 hφadd P τ hP y₀ p, hy₀]

end Rossler

end Papers.arxiv_2308_15318
