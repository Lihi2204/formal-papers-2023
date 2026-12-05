module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transient Leader Transition Dynamics in Kinetic Swarming Models (`arXiv:2307.12044`)

Formalization of label-space marginal densities, the binary follower-leader transition operator,
the constant-rate master ODE (closed-form solution, uniqueness, positivity, and exponential
convergence to equilibrium), density-dependent Gaussian concentration rates, spatial-average
rate reduction, and the multiple-label discrete master equation from Giacomo Albi and Federica
Ferrarese, *Kinetic description of swarming dynamics with topological interaction and transient
leaders* (`AF_arxiv.tex`, `arXiv:2307.12044`).

## Main declarations

- **Marginal densities**: `labelMass`, `totalDensity`, `totalDensity_eq_sum`,
  `integral_totalDensity`.
- **Binary transition**: `transitionOp`, `transitionOp_zero`, `transitionOp_one`,
  `transitionOp_zero_add_one`, `sum_transitionOp`, `sum_integral_transitionOp_eq_zero`,
  `hasDerivAt_totalMass_eq_zero`, `totalMass_eq_init_of_master`, `totalMass_eq_one_of_master`.
- **Constant rates**: `stationaryFollowerMass`, `stationaryLeaderMass`,
  `hasDerivAt_constRate_of_master`, `constRateFollowerSol`, `constRateLeaderSol`,
  `hasDerivAt_constRateFollowerSol`, `hasDerivAt_constRateLeaderSol`, `constRateSol_unique`,
  `eq_constRateFollowerSol_of_hasDerivAt`, `eq_constRateLeaderSol_of_hasDerivAt`,
  `constRateFollowerSol_nonneg`, `constRateLeaderSol_nonneg`, `constRateSol_pos_of_pos_time`,
  `constRateSol_mem_Icc`, `tendsto_constRateFollowerSol`, `tendsto_constRateLeaderSol`,
  `tendsto_constRate_of_hasDerivAt`, `stationaryMass_witness_nofood`,
  `stationaryMass_witness_twofood`.
- **Density-dependent & spatial averaging**: `gaussianConcentration`, `densityRateLF`,
  `densityRateFL`, `gaussianConcentration_nonneg`, `gaussianConcentration_le_mul_integral`,
  `gaussianConcentration_mem_Icc`, `densityRateLF_mem_Icc`, `densityRateFL_mem_Icc`,
  `spatialAvgRate`, `integral_transitionOp_of_const_space`.
- **Multiple-label**: `multiLabelMasterRHS`, `multiLabelMasterRHS_eq_sum_univ`,
  `sum_multiLabelMasterRHS`, `hasDerivAt_sum_multiLabelMaster`, `sum_multiLabelMaster_eq_init`,
  `multiLabelMasterRHS_eq_zero_of_detailedBalance`, `multiLabelMaster_fin2_eq_constRate`.

## Source correspondence (`AF_arxiv.tex`, `arXiv:2307.12044`)

- Lines 263–274 (`eq:integration_wc`, `eq:mass`, `eq:total_density`): `labelMass`, `totalDensity`.
- Lines 325–343 (`eq:master_0`, `eq:Ldef2`, `eq:tnc`): `transitionOp`, mass conservation.
- Lines 346–367 (`eq:rates_test_0`, `eq:master_constant`, `eq:stationary`), line 1015, line 1065,
  line 1116, and line 1215: constant-rate ODE solution, uniqueness, positivity, convergence,
  spatial-average rates, and 2D/3D numerical stationary equilibria.
- Lines 369–383 (`eq:rates_test`, `eq:concentration`): `gaussianConcentration`, `densityRateLF`,
  `densityRateFL`.
- Lines 531–545 (`remark_continuos`, `eq:master_multiple`): `multiLabelMasterRHS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-! ### Marginal label mass and total phase-space density -/

section MarginalDensity
variable {d : ℕ}

/-- Marginal phase-space mass of agents with binary label `lam` (`0` follower, `1` leader). -/
noncomputable def labelMass
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin 2) : ℝ :=
  ∫ p, f lam p

@[simp, grind =]
theorem labelMass_zero_fun (lam : Fin 2) :
    labelMass (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (0 : ℝ)) lam = 0 := by simp [labelMass]

/-- Total phase-space density summed over follower (`0`) and leader (`1`) labels. -/
def totalDensity (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ := f 0 p + f 1 p

section MarginalDensityAPI
variable (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)

/-- Unfolding lemma for `labelMass`. -/
theorem labelMass_def (lam : Fin 2) : labelMass f lam = ∫ p, f lam p := by rfl

@[simp]
theorem labelMass_neg (lam : Fin 2) :
    labelMass (fun l p ↦ -f l p) lam = -labelMass f lam := by simp [labelMass_def, integral_neg]

/-- Scaling the density multiplies `labelMass` by the scalar factor. -/
theorem labelMass_const_mul (c : ℝ) (lam : Fin 2) :
    labelMass (fun l p ↦ c * f l p) lam = c * labelMass f lam := by
  simp [labelMass_def, integral_const_mul]

/-- Function-level unfolding lemma for `totalDensity`. -/
theorem totalDensity_def : totalDensity f = fun p ↦ f 0 p + f 1 p := by rfl

@[simp, grind =]
theorem totalDensity_apply (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    totalDensity f p = f 0 p + f 1 p := by rfl

/-- The total density equals the finite sum over `Fin 2`. -/
theorem totalDensity_eq_sum (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    totalDensity f p = ∑ lam : Fin 2, f lam p := by simp [Fin.sum_univ_two]
end MarginalDensityAPI

/-- A nonnegative label density has nonnegative marginal mass. -/
theorem labelMass_nonneg
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin 2}
    (hf : ∀ p, 0 ≤ f lam p) : 0 ≤ labelMass f lam := integral_nonneg hf

/-- Additivity of `labelMass` for integrable label densities. -/
theorem labelMass_add
    {f g : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin 2}
    (hf : Integrable (f lam)) (hg : Integrable (g lam)) :
    labelMass (fun l p ↦ f l p + g l p) lam = labelMass f lam + labelMass g lam := by
  simp [labelMass_def, integral_add hf hg]

/-- Phase-space integral of `totalDensity` equals `labelMass f 0 + labelMass f 1`. -/
theorem integral_totalDensity {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1)) :
    ∫ p, totalDensity f p = labelMass f 0 + labelMass f 1 := by
  simpa [totalDensity_def, labelMass_def] using integral_add hf0 hf1
end MarginalDensity

/-! ### Binary transition operator and dynamic mass conservation -/

section TransitionOperator
variable {d : ℕ}

/-- Binary label transition operator with switching rates `πFL` and `πLF`. -/
def transitionOp (πFL πLF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin 2) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if lam = 0 then πLF p * f 1 p - πFL p * f 0 p else πFL p * f 0 p - πLF p * f 1 p

section TransitionOpAPI
variable (πFL πLF : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
  (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)

/-- Unfolding lemma for `transitionOp`. -/
theorem transitionOp_def (lam : Fin 2) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    transitionOp πFL πLF f lam p =
      if lam = 0 then πLF p * f 1 p - πFL p * f 0 p else πFL p * f 0 p - πLF p * f 1 p := by
  rfl

@[simp, grind =]
theorem transitionOp_zero (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    transitionOp πFL πLF f 0 p = πLF p * f 1 p - πFL p * f 0 p := by rfl

@[simp, grind =]
theorem transitionOp_one (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    transitionOp πFL πLF f 1 p = πFL p * f 0 p - πLF p * f 1 p := by rfl

/-- The leader component of `transitionOp` equals the negation of its follower component. -/
theorem transitionOp_one_eq_neg_zero (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    transitionOp πFL πLF f 1 p = -transitionOp πFL πLF f 0 p := by simp [neg_sub]

/-- Pointwise cancellation of `transitionOp` across labels `0` and `1`. -/
theorem transitionOp_zero_add_one (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    transitionOp πFL πLF f 0 p + transitionOp πFL πLF f 1 p = 0 := by simp

/-- Pointwise sum of `transitionOp` over both labels vanishes. -/
theorem sum_transitionOp (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∑ lam : Fin 2, transitionOp πFL πLF f lam p = 0 := by
  rw [Fin.sum_univ_two, transitionOp_zero_add_one]

/-- Integral cancellation between follower and leader transition components. -/
theorem integral_transitionOp_zero_add_one :
    (∫ p, transitionOp πFL πLF f 0 p) + ∫ p, transitionOp πFL πLF f 1 p = 0 := by
  rw [show (∫ p, transitionOp πFL πLF f 1 p) = -∫ p, transitionOp πFL πLF f 0 p by
    simp_rw [transitionOp_one_eq_neg_zero, integral_neg], add_neg_cancel]

/-- Sum of phase-space integrals of `transitionOp` over both labels vanishes. -/
theorem sum_integral_transitionOp_eq_zero :
    ∑ lam : Fin 2, ∫ p, transitionOp πFL πLF f lam p = 0 := by
  rw [Fin.sum_univ_two, integral_transitionOp_zero_add_one]
end TransitionOpAPI

section MassConservation
variable {πFL πLF : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {f : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {ρ : Fin 2 → ℝ → ℝ}

/-- Dynamic mass conservation: total mass along a master-equation solution has zero derivative. -/
theorem hasDerivAt_totalMass_eq_zero
    (hρ : ∀ lam t, HasDerivAt (ρ lam) (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p) t)
    (t : ℝ) : HasDerivAt (fun s ↦ ρ 0 s + ρ 1 s) 0 t := by
  have hsum := (hρ 0 t).add (hρ 1 t)
  rwa [integral_transitionOp_zero_add_one] at hsum

/-- Total mass along a solution of the integral master equation is constant in time. -/
theorem totalMass_eq_init_of_master
    (hρ : ∀ lam t, HasDerivAt (ρ lam) (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p) t)
    (t : ℝ) : ρ 0 t + ρ 1 t = ρ 0 0 + ρ 1 0 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ ρ 0 u + ρ 1 u) 0 s := hasDerivAt_totalMass_eq_zero hρ
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Normalized initial total mass (`ρ 0 0 + ρ 1 0 = 1`) is preserved for all time. -/
theorem totalMass_eq_one_of_master
    (hρ : ∀ lam t, HasDerivAt (ρ lam) (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p) t)
    (hinit : ρ 0 0 + ρ 1 0 = 1) (t : ℝ) : ρ 0 t + ρ 1 t = 1 :=
  (totalMass_eq_init_of_master hρ t).trans hinit
end MassConservation
end TransitionOperator

/-! ### Constant transition rates: exact ODE solution, uniqueness, positivity, convergence -/

section ConstantRates

/-- Stationary follower mass for constant transition rates `qFL` and `qLF`. -/
noncomputable def stationaryFollowerMass (qFL qLF : ℝ) : ℝ := qLF / (qLF + qFL)

/-- Stationary leader mass for constant transition rates `qFL` and `qLF`. -/
noncomputable def stationaryLeaderMass (qFL qLF : ℝ) : ℝ := qFL / (qLF + qFL)

/-- Unfolding lemma for `stationaryFollowerMass`. -/
theorem stationaryFollowerMass_def (qFL qLF : ℝ) :
    stationaryFollowerMass qFL qLF = qLF / (qLF + qFL) := by rfl

/-- Unfolding lemma for `stationaryLeaderMass`. -/
theorem stationaryLeaderMass_def (qFL qLF : ℝ) :
    stationaryLeaderMass qFL qLF = qFL / (qLF + qFL) := by rfl

/-- Stationary follower and leader masses sum to `1` whenever `qLF + qFL ≠ 0`. -/
theorem stationaryFollowerMass_add_stationaryLeaderMass {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0) :
    stationaryFollowerMass qFL qLF + stationaryLeaderMass qFL qLF = 1 := by
  rw [stationaryFollowerMass_def, stationaryLeaderMass_def, ← add_div, div_self hq]

/-- For strictly positive rates, `stationaryFollowerMass` lies in `(0, 1)`. -/
theorem stationaryFollowerMass_mem_Ioo {qFL qLF : ℝ} (hqFL : 0 < qFL) (hqLF : 0 < qLF) :
    stationaryFollowerMass qFL qLF ∈ Set.Ioo 0 1 := by
  refine ⟨div_pos hqLF (add_pos hqLF hqFL), ?_⟩
  rw [stationaryFollowerMass_def, div_lt_one (add_pos hqLF hqFL)]; linarith

/-- For strictly positive rates, `stationaryLeaderMass` lies in `(0, 1)`. -/
theorem stationaryLeaderMass_mem_Ioo {qFL qLF : ℝ} (hqFL : 0 < qFL) (hqLF : 0 < qLF) :
    stationaryLeaderMass qFL qLF ∈ Set.Ioo 0 1 := by
  refine ⟨div_pos hqFL (add_pos hqLF hqFL), ?_⟩
  rw [stationaryLeaderMass_def, div_lt_one (add_pos hqLF hqFL)]; linarith

/-- The follower ODE right-hand side vanishes at the stationary equilibrium. -/
theorem constRateFollowerRHS_stationary {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0) :
    qLF * stationaryLeaderMass qFL qLF - qFL * stationaryFollowerMass qFL qLF = 0 := by
  rw [stationaryLeaderMass_def, stationaryFollowerMass_def]; field_simp [hq]; ring

/-- The leader ODE right-hand side vanishes at the stationary equilibrium. -/
theorem constRateLeaderRHS_stationary {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0) :
    qFL * stationaryFollowerMass qFL qLF - qLF * stationaryLeaderMass qFL qLF = 0 := by
  rw [← neg_sub, constRateFollowerRHS_stationary hq, neg_zero]

/-- Integral of the follower transition operator with constant rates in terms of `labelMass`. -/
theorem integral_transitionOp_const_zero {d : ℕ} {qFL qLF : ℝ}
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1)) :
    ∫ p, transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) f 0 p =
      qLF * labelMass f 1 - qFL * labelMass f 0 := by
  simp_rw [transitionOp_zero]
  rw [integral_sub (hf1.const_mul qLF) (hf0.const_mul qFL), integral_const_mul, integral_const_mul,
    labelMass_def, labelMass_def]

/-- Integral of the leader transition operator with constant rates in terms of `labelMass`. -/
theorem integral_transitionOp_const_one {d : ℕ} {qFL qLF : ℝ}
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1)) :
    ∫ p, transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) f 1 p =
      qFL * labelMass f 0 - qLF * labelMass f 1 := by
  simp_rw [transitionOp_one]
  rw [integral_sub (hf0.const_mul qFL) (hf1.const_mul qLF), integral_const_mul, integral_const_mul,
    labelMass_def, labelMass_def]

/-- Reduction from the integral master equation with constant rates to the constant-rate ODE. -/
theorem hasDerivAt_constRate_of_master {d : ℕ} {qFL qLF t : ℝ}
    {f : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : Fin 2 → ℝ → ℝ} (hρ0 : ρ 0 t = labelMass (f t) 0) (hρ1 : ρ 1 t = labelMass (f t) 1)
    (hf0 : Integrable (f t 0)) (hf1 : Integrable (f t 1))
    (h0 : HasDerivAt (ρ 0) (∫ p, transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) (f t) 0 p) t)
    (h1 : HasDerivAt (ρ 1) (∫ p, transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) (f t) 1 p) t) :
    HasDerivAt (ρ 0) (qLF * ρ 1 t - qFL * ρ 0 t) t ∧
      HasDerivAt (ρ 1) (qFL * ρ 0 t - qLF * ρ 1 t) t := by
  rw [integral_transitionOp_const_zero hf0 hf1, ← hρ0, ← hρ1] at h0
  rw [integral_transitionOp_const_one hf0 hf1, ← hρ0, ← hρ1] at h1
  exact ⟨h0, h1⟩

/-- Exact closed-form follower mass trajectory for the constant-rate master ODE. -/
noncomputable def constRateFollowerSol (qFL qLF ρ0Init ρ1Init t : ℝ) : ℝ :=
  (ρ0Init + ρ1Init) * stationaryFollowerMass qFL qLF +
    (ρ0Init - (ρ0Init + ρ1Init) * stationaryFollowerMass qFL qLF) * Real.exp (-(qLF + qFL) * t)

/-- Exact closed-form leader mass trajectory for the constant-rate master ODE. -/
noncomputable def constRateLeaderSol (qFL qLF ρ0Init ρ1Init t : ℝ) : ℝ :=
  (ρ0Init + ρ1Init) * stationaryLeaderMass qFL qLF +
    (ρ1Init - (ρ0Init + ρ1Init) * stationaryLeaderMass qFL qLF) * Real.exp (-(qLF + qFL) * t)

section ConstRateSolAPI
variable (qFL qLF ρ0Init ρ1Init : ℝ)

/-- Unfolding lemma for `constRateFollowerSol`. -/
theorem constRateFollowerSol_def (t : ℝ) : constRateFollowerSol qFL qLF ρ0Init ρ1Init t =
    (ρ0Init + ρ1Init) * stationaryFollowerMass qFL qLF + (ρ0Init - (ρ0Init + ρ1Init) *
      stationaryFollowerMass qFL qLF) * Real.exp (-(qLF + qFL) * t) := by rfl

/-- Unfolding lemma for `constRateLeaderSol`. -/
theorem constRateLeaderSol_def (t : ℝ) : constRateLeaderSol qFL qLF ρ0Init ρ1Init t =
    (ρ0Init + ρ1Init) * stationaryLeaderMass qFL qLF + (ρ1Init - (ρ0Init + ρ1Init) *
      stationaryLeaderMass qFL qLF) * Real.exp (-(qLF + qFL) * t) := by rfl

@[simp, grind =] theorem constRateFollowerSol_zero :
    constRateFollowerSol qFL qLF ρ0Init ρ1Init 0 = ρ0Init := by simp [constRateFollowerSol_def]

@[simp, grind =] theorem constRateLeaderSol_zero :
    constRateLeaderSol qFL qLF ρ0Init ρ1Init 0 = ρ1Init := by simp [constRateLeaderSol_def]

@[simp, grind =]
theorem constRateFollowerSol_add_constRateLeaderSol (t : ℝ) :
    constRateFollowerSol qFL qLF ρ0Init ρ1Init t +
      constRateLeaderSol qFL qLF ρ0Init ρ1Init t = ρ0Init + ρ1Init := by
  by_cases hq : qLF + qFL = 0
  · simp [constRateFollowerSol_def, constRateLeaderSol_def,
      stationaryFollowerMass_def, stationaryLeaderMass_def, hq]
  · rw [constRateFollowerSol_def, constRateLeaderSol_def]
    linear_combination (ρ0Init + ρ1Init) * (1 - Real.exp (-(qLF + qFL) * t)) *
      stationaryFollowerMass_add_stationaryLeaderMass hq
end ConstRateSolAPI

private theorem hasDerivAt_constRateExp (c a b t : ℝ) :
    HasDerivAt (fun s ↦ a + b * Real.exp (-c * s)) (-c * b * Real.exp (-c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -c * s) (-c) t := by simpa using (hasDerivAt_id t).const_mul (-c)
  exact ((hasDerivAt_const t a).add (hlin.exp.const_mul b)).congr_deriv (by ring)

/-- The closed-form follower trajectory satisfies the constant-rate follower ODE. -/
theorem hasDerivAt_constRateFollowerSol {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0) (ρ0Init ρ1Init t : ℝ) :
    HasDerivAt (constRateFollowerSol qFL qLF ρ0Init ρ1Init)
      (qLF * constRateLeaderSol qFL qLF ρ0Init ρ1Init t -
        qFL * constRateFollowerSol qFL qLF ρ0Init ρ1Init t) t := by
  refine (hasDerivAt_constRateExp (qLF + qFL) ((ρ0Init + ρ1Init) * stationaryFollowerMass qFL qLF)
    (ρ0Init - (ρ0Init + ρ1Init) * stationaryFollowerMass qFL qLF) t).congr_deriv ?_
  rw [show constRateLeaderSol qFL qLF ρ0Init ρ1Init t =
      (ρ0Init + ρ1Init) - constRateFollowerSol qFL qLF ρ0Init ρ1Init t by
    linarith [constRateFollowerSol_add_constRateLeaderSol qFL qLF ρ0Init ρ1Init t],
    constRateFollowerSol_def, stationaryFollowerMass_def]
  field_simp [hq]; ring

/-- The closed-form leader trajectory satisfies the constant-rate leader ODE. -/
theorem hasDerivAt_constRateLeaderSol {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0) (ρ0Init ρ1Init t : ℝ) :
    HasDerivAt (constRateLeaderSol qFL qLF ρ0Init ρ1Init)
      (qFL * constRateFollowerSol qFL qLF ρ0Init ρ1Init t -
        qLF * constRateLeaderSol qFL qLF ρ0Init ρ1Init t) t := by
  refine (hasDerivAt_constRateExp (qLF + qFL) ((ρ0Init + ρ1Init) * stationaryLeaderMass qFL qLF)
    (ρ1Init - (ρ0Init + ρ1Init) * stationaryLeaderMass qFL qLF) t).congr_deriv ?_
  rw [show constRateFollowerSol qFL qLF ρ0Init ρ1Init t =
      (ρ0Init + ρ1Init) - constRateLeaderSol qFL qLF ρ0Init ρ1Init t by
    linarith [constRateFollowerSol_add_constRateLeaderSol qFL qLF ρ0Init ρ1Init t],
    constRateLeaderSol_def, stationaryLeaderMass_def]
  field_simp [hq]; ring

private theorem eq_zero_of_hasDerivAt_neg_mul {c : ℝ} {δ : ℝ → ℝ}
    (hδ : ∀ t, HasDerivAt δ (-c * δ t) t) (h0 : δ 0 = 0) (t : ℝ) : δ t = 0 := by
  let u : ℝ → ℝ := fun s ↦ Real.exp (c * s) * δ s
  have hu : ∀ s, HasDerivAt u 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
    exact (hlin.exp.mul (hδ s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hu s).differentiableAt) (fun s ↦ (hu s).deriv) t 0
  exact (mul_eq_zero.mp (hconst.trans (by simp [u, h0]))).resolve_left (Real.exp_pos _).ne'

/-- Uniqueness of solutions to the constant-rate master ODE via `Real.exp ((qLF + qFL) * t)`. -/
theorem constRateSol_unique {qFL qLF : ℝ} {ρ0 ρ1 σ0 σ1 : ℝ → ℝ}
    (hρ0 : ∀ t, HasDerivAt ρ0 (qLF * ρ1 t - qFL * ρ0 t) t)
    (hρ1 : ∀ t, HasDerivAt ρ1 (qFL * ρ0 t - qLF * ρ1 t) t)
    (hσ0 : ∀ t, HasDerivAt σ0 (qLF * σ1 t - qFL * σ0 t) t)
    (hσ1 : ∀ t, HasDerivAt σ1 (qFL * σ0 t - qLF * σ1 t) t)
    (hinit0 : ρ0 0 = σ0 0) (hinit1 : ρ1 0 = σ1 0) (t : ℝ) : ρ0 t = σ0 t ∧ ρ1 t = σ1 t := by
  let δ0 : ℝ → ℝ := fun s ↦ ρ0 s - σ0 s
  let δ1 : ℝ → ℝ := fun s ↦ ρ1 s - σ1 s
  have hsum0 : ∀ s, HasDerivAt (fun r ↦ δ0 r + δ1 r) 0 s := fun s ↦
    (((hρ0 s).sub (hσ0 s)).add ((hρ1 s).sub (hσ1 s))).congr_deriv (by ring)
  have hsum : ∀ s, δ0 s + δ1 s = 0 := fun s ↦ (is_const_of_deriv_eq_zero
    (fun r ↦ (hsum0 r).differentiableAt) (fun r ↦ (hsum0 r).deriv) s 0).trans
    (by simp [δ0, δ1, hinit0, hinit1])
  have hδ0 : δ0 t = 0 := eq_zero_of_hasDerivAt_neg_mul
    (fun s ↦ ((hρ0 s).sub (hσ0 s)).congr_deriv (by
      change qLF * ρ1 s - qFL * ρ0 s - (qLF * σ1 s - qFL * σ0 s) = -(qLF + qFL) * δ0 s
      linear_combination qLF * eq_neg_of_add_eq_zero_right (hsum s)))
    (sub_eq_zero.mpr hinit0) t
  exact ⟨sub_eq_zero.mp hδ0, sub_eq_zero.mp (by linarith [hsum t])⟩

private theorem eq_constRateSol_of_hasDerivAt {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0)
    {ρ0 ρ1 : ℝ → ℝ} (hρ0 : ∀ t, HasDerivAt ρ0 (qLF * ρ1 t - qFL * ρ0 t) t)
    (hρ1 : ∀ t, HasDerivAt ρ1 (qFL * ρ0 t - qLF * ρ1 t) t) (t : ℝ) :
    ρ0 t = constRateFollowerSol qFL qLF (ρ0 0) (ρ1 0) t ∧
      ρ1 t = constRateLeaderSol qFL qLF (ρ0 0) (ρ1 0) t :=
  constRateSol_unique hρ0 hρ1 (hasDerivAt_constRateFollowerSol hq (ρ0 0) (ρ1 0))
    (hasDerivAt_constRateLeaderSol hq (ρ0 0) (ρ1 0))
    (constRateFollowerSol_zero qFL qLF (ρ0 0) (ρ1 0)).symm
    (constRateLeaderSol_zero qFL qLF (ρ0 0) (ρ1 0)).symm t

/-- Any solution of the constant-rate master ODE matches `constRateFollowerSol`. -/
theorem eq_constRateFollowerSol_of_hasDerivAt {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0)
    {ρ0 ρ1 : ℝ → ℝ} (hρ0 : ∀ t, HasDerivAt ρ0 (qLF * ρ1 t - qFL * ρ0 t) t)
    (hρ1 : ∀ t, HasDerivAt ρ1 (qFL * ρ0 t - qLF * ρ1 t) t) (t : ℝ) :
    ρ0 t = constRateFollowerSol qFL qLF (ρ0 0) (ρ1 0) t :=
  (eq_constRateSol_of_hasDerivAt hq hρ0 hρ1 t).1

/-- Any solution of the constant-rate master ODE matches `constRateLeaderSol`. -/
theorem eq_constRateLeaderSol_of_hasDerivAt {qFL qLF : ℝ} (hq : qLF + qFL ≠ 0)
    {ρ0 ρ1 : ℝ → ℝ} (hρ0 : ∀ t, HasDerivAt ρ0 (qLF * ρ1 t - qFL * ρ0 t) t)
    (hρ1 : ∀ t, HasDerivAt ρ1 (qFL * ρ0 t - qLF * ρ1 t) t) (t : ℝ) :
    ρ1 t = constRateLeaderSol qFL qLF (ρ0 0) (ρ1 0) t :=
  (eq_constRateSol_of_hasDerivAt hq hρ0 hρ1 t).2

private lemma convex_combo_exp_nonneg {m s ρInit q t : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hρ : 0 ≤ ρInit) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    0 ≤ m * s + (ρInit - m * s) * Real.exp (-q * t) := by
  have hexp : Real.exp (-q * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-q * t), mul_nonneg (mul_nonneg hm hs) (sub_nonneg.mpr hexp)]

/-- Nonnegativity preservation for `constRateFollowerSol` at all times `t ≥ 0`. -/
theorem constRateFollowerSol_nonneg {qFL qLF ρ0Init ρ1Init t : ℝ}
    (hqFL : 0 ≤ qFL) (hqLF : 0 ≤ qLF) (h0 : 0 ≤ ρ0Init) (h1 : 0 ≤ ρ1Init) (ht : 0 ≤ t) :
    0 ≤ constRateFollowerSol qFL qLF ρ0Init ρ1Init t :=
  convex_combo_exp_nonneg (add_nonneg h0 h1)
    (div_nonneg hqLF (add_nonneg hqLF hqFL)) h0 (add_nonneg hqLF hqFL) ht

/-- Nonnegativity preservation for `constRateLeaderSol` at all times `t ≥ 0`. -/
theorem constRateLeaderSol_nonneg {qFL qLF ρ0Init ρ1Init t : ℝ}
    (hqFL : 0 ≤ qFL) (hqLF : 0 ≤ qLF) (h0 : 0 ≤ ρ0Init) (h1 : 0 ≤ ρ1Init) (ht : 0 ≤ t) :
    0 ≤ constRateLeaderSol qFL qLF ρ0Init ρ1Init t :=
  convex_combo_exp_nonneg (add_nonneg h0 h1)
    (div_nonneg hqFL (add_nonneg hqLF hqFL)) h1 (add_nonneg hqLF hqFL) ht

/-- Strict positivity of both `constRateFollowerSol` and `constRateLeaderSol` for `t > 0`. -/
theorem constRateSol_pos_of_pos_time {qFL qLF ρ0Init ρ1Init t : ℝ}
    (hqFL : 0 < qFL) (hqLF : 0 < qLF) (h0 : 0 ≤ ρ0Init) (h1 : 0 ≤ ρ1Init)
    (hsum : 0 < ρ0Init + ρ1Init) (ht : 0 < t) :
    0 < constRateFollowerSol qFL qLF ρ0Init ρ1Init t ∧
      0 < constRateLeaderSol qFL qLF ρ0Init ρ1Init t := by
  have hexp : Real.exp (-(qLF + qFL) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hF := mul_pos (mul_pos hsum (stationaryFollowerMass_mem_Ioo hqFL hqLF).1) (sub_pos.mpr hexp)
  have hL := mul_pos (mul_pos hsum (stationaryLeaderMass_mem_Ioo hqFL hqLF).1) (sub_pos.mpr hexp)
  refine ⟨?_, ?_⟩ <;> [rw [constRateFollowerSol_def]; rw [constRateLeaderSol_def]] <;>
    nlinarith [Real.exp_pos (-(qLF + qFL) * t)]

/-- Normalized non-negative initial masses keep both trajectories in `[0, 1]` for `t ≥ 0`. -/
theorem constRateSol_mem_Icc {qFL qLF ρ0Init ρ1Init t : ℝ}
    (hqFL : 0 ≤ qFL) (hqLF : 0 ≤ qLF) (h0 : 0 ≤ ρ0Init) (h1 : 0 ≤ ρ1Init)
    (hsum : ρ0Init + ρ1Init = 1) (ht : 0 ≤ t) :
    constRateFollowerSol qFL qLF ρ0Init ρ1Init t ∈ Set.Icc 0 1 ∧
      constRateLeaderSol qFL qLF ρ0Init ρ1Init t ∈ Set.Icc 0 1 := by
  have hF := constRateFollowerSol_nonneg hqFL hqLF h0 h1 ht
  have hL := constRateLeaderSol_nonneg hqFL hqLF h0 h1 ht
  have hadd := constRateFollowerSol_add_constRateLeaderSol qFL qLF ρ0Init ρ1Init t
  exact ⟨⟨hF, by linarith⟩, ⟨hL, by linarith⟩⟩

private theorem tendsto_const_add_mul_exp {a b c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ a + b * Real.exp (-c * t)) atTop (𝓝 a) := by
  have hlin : Tendsto (fun t : ℝ ↦ c * t) atTop atTop := tendsto_id.const_mul_atTop hc
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr (fun t ↦ by dsimp; rw [neg_mul])
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

/-- Global exponential convergence of `constRateFollowerSol` to `stationaryFollowerMass`. -/
theorem tendsto_constRateFollowerSol {qFL qLF ρ0Init ρ1Init : ℝ}
    (hq : 0 < qLF + qFL) (hsum : ρ0Init + ρ1Init = 1) :
    Tendsto (constRateFollowerSol qFL qLF ρ0Init ρ1Init) atTop
      (𝓝 (stationaryFollowerMass qFL qLF)) := by
  rw [show constRateFollowerSol qFL qLF ρ0Init ρ1Init = fun t ↦ stationaryFollowerMass qFL qLF +
    (ρ0Init - stationaryFollowerMass qFL qLF) * Real.exp (-(qLF + qFL) * t) by
    ext t; simp [constRateFollowerSol_def, hsum]]
  exact tendsto_const_add_mul_exp hq

/-- Global exponential convergence of `constRateLeaderSol` to `stationaryLeaderMass`. -/
theorem tendsto_constRateLeaderSol {qFL qLF ρ0Init ρ1Init : ℝ}
    (hq : 0 < qLF + qFL) (hsum : ρ0Init + ρ1Init = 1) :
    Tendsto (constRateLeaderSol qFL qLF ρ0Init ρ1Init) atTop
      (𝓝 (stationaryLeaderMass qFL qLF)) := by
  rw [show constRateLeaderSol qFL qLF ρ0Init ρ1Init = fun t ↦ stationaryLeaderMass qFL qLF +
    (ρ1Init - stationaryLeaderMass qFL qLF) * Real.exp (-(qLF + qFL) * t) by
    ext t; simp [constRateLeaderSol_def, hsum]]
  exact tendsto_const_add_mul_exp hq

/-- Global convergence of any normalized solution of the constant-rate master ODE. -/
theorem tendsto_constRate_of_hasDerivAt {qFL qLF : ℝ} (hq : 0 < qLF + qFL)
    {ρ0 ρ1 : ℝ → ℝ} (hρ0 : ∀ t, HasDerivAt ρ0 (qLF * ρ1 t - qFL * ρ0 t) t)
    (hρ1 : ∀ t, HasDerivAt ρ1 (qFL * ρ0 t - qLF * ρ1 t) t) (hsum : ρ0 0 + ρ1 0 = 1) :
    Tendsto ρ0 atTop (𝓝 (stationaryFollowerMass qFL qLF)) ∧
      Tendsto ρ1 atTop (𝓝 (stationaryLeaderMass qFL qLF)) :=
  ⟨funext (eq_constRateFollowerSol_of_hasDerivAt hq.ne' hρ0 hρ1) ▸
      tendsto_constRateFollowerSol hq hsum,
    funext (eq_constRateLeaderSol_of_hasDerivAt hq.ne' hρ0 hρ1) ▸
      tendsto_constRateLeaderSol hq hsum⟩

/-- Numerical stationary equilibrium witness for the 2D no-food test (`qFL = 2e-4`, `qLF = 4e-3`).
-/
theorem stationaryMass_witness_nofood :
    stationaryLeaderMass (2e-4 : ℝ) (4e-3 : ℝ) = 1 / 21 ∧
      stationaryFollowerMass (2e-4 : ℝ) (4e-3 : ℝ) = 20 / 21 := by
  constructor <;> norm_num [stationaryLeaderMass_def, stationaryFollowerMass_def]

/-- Numerical stationary equilibrium witness for the two-source base rates
`qFL = 4e-3`, `qLF = 3e-3` (Sections 5.1.2 and 5.2). -/
theorem stationaryMass_witness_twofood :
    stationaryLeaderMass (4e-3 : ℝ) (3e-3 : ℝ) = 4 / 7 ∧
      stationaryFollowerMass (4e-3 : ℝ) (3e-3 : ℝ) = 3 / 7 := by
  constructor <;> norm_num [stationaryLeaderMass_def, stationaryFollowerMass_def]

end ConstantRates

/-! ### Density-dependent Gaussian concentration rates and spatial-average reduction -/

section DensityDependentRates
variable {d : ℕ}

/-- Spatial Gaussian concentration functional weighted by `S` and kernel width `δ`. -/
noncomputable def gaussianConcentration (S δ : ℝ)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S * ∫ p, Real.exp (-(‖x - p.1‖ ^ 2 / δ ^ 2)) * h p

/-- Density-dependent leader-to-follower transition rate driven by follower concentration. -/
noncomputable def densityRateLF (qF SF δ : ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := qF * (1 - gaussianConcentration SF δ (f 0) x)

/-- Density-dependent follower-to-leader transition rate driven by leader concentration. -/
noncomputable def densityRateFL (qL SL δ : ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := qL * (1 - gaussianConcentration SL δ (f 1) x)

section DensityAPI
variable (S q SF δ : ℝ) (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
  (f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)

/-- Unfolding lemma for `gaussianConcentration`. -/
theorem gaussianConcentration_def (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConcentration S δ h x = S * ∫ p, Real.exp (-(‖x - p.1‖ ^ 2 / δ ^ 2)) * h p := by
  rfl

@[simp, grind =] theorem gaussianConcentration_zero_scale (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConcentration 0 δ h x = 0 := by simp [gaussianConcentration_def]

/-- Function-level unfolding lemma for `densityRateLF`. -/
theorem densityRateLF_def :
    densityRateLF q SF δ f = fun x ↦ q * (1 - gaussianConcentration SF δ (f 0) x) := by rfl

/-- Function-level unfolding lemma for `densityRateFL`. -/
theorem densityRateFL_def :
    densityRateFL q SF δ f = fun x ↦ q * (1 - gaussianConcentration SF δ (f 1) x) := by rfl

@[simp, grind =] theorem densityRateLF_apply (x : EuclideanSpace ℝ (Fin d)) :
    densityRateLF q SF δ f x = q * (1 - gaussianConcentration SF δ (f 0) x) := by rfl

@[simp, grind =] theorem densityRateFL_apply (x : EuclideanSpace ℝ (Fin d)) :
    densityRateFL q SF δ f x = q * (1 - gaussianConcentration SF δ (f 1) x) := by rfl
end DensityAPI

/-- Nonnegativity of `gaussianConcentration` for nonnegative normalization and density. -/
theorem gaussianConcentration_nonneg {S δ : ℝ} (hS : 0 ≤ S)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ p, 0 ≤ h p)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussianConcentration S δ h x :=
  mul_nonneg hS (integral_nonneg fun p ↦ mul_nonneg (Real.exp_nonneg _) (hh p))

/-- Upper bound on `gaussianConcentration` by `S * ∫ p, h p`. -/
theorem gaussianConcentration_le_mul_integral {S δ : ℝ} (hS : 0 ≤ S)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ p, 0 ≤ h p)
    (hint : Integrable h) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConcentration S δ h x ≤ S * ∫ p, h p := by
  rw [gaussianConcentration_def]
  have hker : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-(‖x - p.1‖ ^ 2 / δ ^ 2)) ≤ 1 := fun p ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(‖x - p.1‖ ^ 2 / δ ^ 2))) := by fun_prop
  refine mul_le_mul_of_nonneg_left (integral_mono (hint.mono'
    (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable) (Eventually.of_forall fun p ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (hh p)]
      exact mul_le_of_le_one_left (hh p) (hker p))) hint
    fun p ↦ mul_le_of_le_one_left (hh p) (hker p)) hS

/-- Under `S * ∫ p, h p ≤ 1`, `gaussianConcentration` lies in `[0, 1]`. -/
theorem gaussianConcentration_mem_Icc {S δ : ℝ} (hS : 0 ≤ S)
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ p, 0 ≤ h p)
    (hint : Integrable h) (hnorm : S * ∫ p, h p ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConcentration S δ h x ∈ Set.Icc 0 1 :=
  ⟨gaussianConcentration_nonneg hS hh x,
    (gaussianConcentration_le_mul_integral hS hh hint x).trans hnorm⟩

private lemma mul_one_sub_mem_Icc {q c : ℝ} (hq : 0 ≤ q) (hc : c ∈ Set.Icc 0 1) :
    q * (1 - c) ∈ Set.Icc 0 q :=
  ⟨mul_nonneg hq (sub_nonneg.mpr hc.2), mul_le_of_le_one_right hq (by linarith [hc.1])⟩

/-- Under normalization of the follower density, `densityRateLF` lies in `[0, qF]`. -/
theorem densityRateLF_mem_Icc {qF SF δ : ℝ} (hqF : 0 ≤ qF) (hSF : 0 ≤ SF)
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : ∀ p, 0 ≤ f 0 p)
    (hint : Integrable (f 0)) (hnorm : SF * ∫ p, f 0 p ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    densityRateLF qF SF δ f x ∈ Set.Icc 0 qF :=
  mul_one_sub_mem_Icc hqF (gaussianConcentration_mem_Icc hSF hf0 hint hnorm (δ := δ) x)

/-- Under normalization of the leader density, `densityRateFL` lies in `[0, qL]`. -/
theorem densityRateFL_mem_Icc {qL SL δ : ℝ} (hqL : 0 ≤ qL) (hSL : 0 ≤ SL)
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : ∀ p, 0 ≤ f 1 p)
    (hint : Integrable (f 1)) (hnorm : SL * ∫ p, f 1 p ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    densityRateFL qL SL δ f x ∈ Set.Icc 0 qL :=
  mul_one_sub_mem_Icc hqL (gaussianConcentration_mem_Icc hSL hf1 hint hnorm (δ := δ) x)

/-- Spatial expectation `𝔼_x[π]` of a spatially varying rate `π` with respect to a probability
measure `μ` on position space (Section 5.1.2, eq. (5.1)). -/
noncomputable def spatialAvgRate (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x, π x ∂μ

/-- Unfolding lemma for `spatialAvgRate`. -/
theorem spatialAvgRate_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) : spatialAvgRate μ π = ∫ x, π x ∂μ := by rfl

/-- When a transition rate is spatially constant `c`, its `spatialAvgRate` under any probability
measure equals `c`, reducing the master operator integral to the constant-rate ODE. -/
theorem spatialAvgRate_const {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (c : ℝ) : spatialAvgRate μ (fun _ ↦ c) = c := by
  simp [spatialAvgRate_def]

/-- When `πFL` and `πLF` are approximated by spatial constants `qFL` and `qLF`, the master
operator integral matches the constant-rate master ODE (Section 5.1.2, eq. (5.1)). -/
theorem integral_transitionOp_of_const_space
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (πFL πLF : EuclideanSpace ℝ (Fin d) → ℝ) (qFL qLF : ℝ)
    (hFL : ∀ x, πFL x = qFL) (hLF : ∀ x, πLF x = qLF)
    {f : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1)) :
    spatialAvgRate μ πFL = qFL ∧ spatialAvgRate μ πLF = qLF ∧
      (∫ p, transitionOp (fun p ↦ πFL p.1) (fun p ↦ πLF p.1) f 0 p =
        qLF * labelMass f 1 - qFL * labelMass f 0) ∧
      (∫ p, transitionOp (fun p ↦ πFL p.1) (fun p ↦ πLF p.1) f 1 p =
        qFL * labelMass f 0 - qLF * labelMass f 1) := by
  have heq0 : (fun p ↦ transitionOp (fun q ↦ πFL q.1) (fun q ↦ πLF q.1) f 0 p) =
      fun p ↦ transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) f 0 p :=
    funext fun p ↦ by simp [transitionOp_zero, hFL p.1, hLF p.1]
  have heq1 : (fun p ↦ transitionOp (fun q ↦ πFL q.1) (fun q ↦ πLF q.1) f 1 p) =
      fun p ↦ transitionOp (fun _ ↦ qFL) (fun _ ↦ qLF) f 1 p :=
    funext fun p ↦ by simp [transitionOp_one, hFL p.1, hLF p.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [spatialAvgRate_def, hFL]
  · simp [spatialAvgRate_def, hLF]
  · rw [heq0, integral_transitionOp_const_zero hf0 hf1]
  · rw [heq1, integral_transitionOp_const_one hf0 hf1]

end DensityDependentRates

/-! ### Multiple-label discrete master equation -/

section MultiLabelMaster
variable {n : ℕ}

/-- Right-hand side of the discrete multiple-label master equation at label index `k : Fin n`. -/
def multiLabelMasterRHS (π : Fin n → Fin n → ℝ) (f : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, (π j k * f j - π k j * f k)

section MultiLabelAPI
variable (π : Fin n → Fin n → ℝ) (f : Fin n → ℝ)

/-- Unfolding lemma for `multiLabelMasterRHS`. -/
theorem multiLabelMasterRHS_def (k : Fin n) :
    multiLabelMasterRHS π f k = ∑ j ∈ Finset.univ.erase k, (π j k * f j - π k j * f k) := by
  rfl

/-- Including the diagonal `j = k` term leaves `multiLabelMasterRHS` unchanged. -/
theorem multiLabelMasterRHS_eq_sum_univ (k : Fin n) :
    multiLabelMasterRHS π f k = ∑ j : Fin n, (π j k * f j - π k j * f k) := by
  rw [multiLabelMasterRHS_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    sub_self, zero_add]

@[simp] theorem sum_multiLabelMasterRHS : ∑ k : Fin n, multiLabelMasterRHS π f k = 0 := by
  simp_rw [multiLabelMasterRHS_eq_sum_univ, Finset.sum_sub_distrib]; rw [Finset.sum_comm, sub_self]
end MultiLabelAPI

section MultiLabelConservation
variable {π : ℝ → Fin n → Fin n → ℝ} {f : Fin n → ℝ → ℝ}

/-- Dynamic mass conservation for the discrete multiple-label master equation. -/
theorem hasDerivAt_sum_multiLabelMaster
    (hf : ∀ k t, HasDerivAt (f k) (multiLabelMasterRHS (π t) (fun j ↦ f j t) k) t) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ k : Fin n, f k s) 0 t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hf k t)
  rwa [sum_multiLabelMasterRHS] at hsum

/-- Total mass across all discrete labels is constant in time. -/
theorem sum_multiLabelMaster_eq_init
    (hf : ∀ k t, HasDerivAt (f k) (multiLabelMasterRHS (π t) (fun j ↦ f j t) k) t) (t : ℝ) :
    ∑ k : Fin n, f k t = ∑ k : Fin n, f k 0 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ ∑ k : Fin n, f k u) 0 s :=
    hasDerivAt_sum_multiLabelMaster hf
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
end MultiLabelConservation

/-- Detailed balance (`π j k * f j = π k j * f k`) makes `multiLabelMasterRHS` vanish. -/
theorem multiLabelMasterRHS_eq_zero_of_detailedBalance
    {π : Fin n → Fin n → ℝ} {f : Fin n → ℝ} (hdb : ∀ j k, π j k * f j = π k j * f k)
    (k : Fin n) : multiLabelMasterRHS π f k = 0 := by
  rw [multiLabelMasterRHS_def]; exact Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (hdb j k)

@[simp, grind =] theorem multiLabelMasterRHS_fin2_zero (π : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ) :
    multiLabelMasterRHS π f 0 = π 1 0 * f 1 - π 0 1 * f 0 := by
  rw [multiLabelMasterRHS_eq_sum_univ, Fin.sum_univ_two, sub_self, zero_add]

@[simp, grind =] theorem multiLabelMasterRHS_fin2_one (π : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ) :
    multiLabelMasterRHS π f 1 = π 0 1 * f 0 - π 1 0 * f 1 := by
  rw [multiLabelMasterRHS_eq_sum_univ, Fin.sum_univ_two, sub_self, add_zero]

/-- Specialization of the multiple-label master equation to `n = 2` labels recovers the binary
constant-rate master ODE system. -/
theorem multiLabelMaster_fin2_eq_constRate {qFL qLF : ℝ}
    {π : Fin 2 → Fin 2 → ℝ} (h01 : π 0 1 = qFL) (h10 : π 1 0 = qLF) {ρ : Fin 2 → ℝ → ℝ}
    (hρ : ∀ k t, HasDerivAt (ρ k) (multiLabelMasterRHS π (fun j ↦ ρ j t) k) t) (t : ℝ) :
    HasDerivAt (ρ 0) (qLF * ρ 1 t - qFL * ρ 0 t) t ∧
      HasDerivAt (ρ 1) (qFL * ρ 0 t - qLF * ρ 1 t) t :=
  ⟨by simpa [h01, h10] using hρ 0 t, by simpa [h01, h10] using hρ 1 t⟩
end MultiLabelMaster

end Papers.arxiv_2307_12044
