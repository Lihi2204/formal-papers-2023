module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Heteroclinic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_00197.Preliminaries

import PaperLib.Analysis.ODE.PhasePlaneComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Weak-Friction Threshold, Potential-Well Geometry, and Conservative Period Estimates

Formalizes conservative phase-plane geometry and period estimates in the weak-friction regime
for the diffusive-dispersive elasticity traveling-wave ODE in Lean with standard axioms:

1. **Weak-friction & well**: `weakFrictionCrit`, `potentialMaxEnergy`, `twPotential` monotonicity,
   `exists_convex_well_params`, secant bounds (`exists_secant_bounds_*`), derivative bounds.
2. **Turning points & periodic orbits**: `turningLeft`, `turningRight`, `hamPeriod`, limits,
   `hamPeriod_eq_two_mul_quadratureTime`, `intervalIntegrable_inv_sqrt_two_turning`, and
   `exists_periodicOrbit_of_energy`.
3. **Period estimates**: `integral_inv_sqrt_mul_two_mul_sub_eq`, small/large-energy bounds,
   `hamPeriod_ge_of_mem_Ioo`, and `tendsto_hamPeriod_atTop`.

## Source correspondence

* Source: `mod-disp.tex` (Section 3.1, lines 685-713 and 727-920).
* `\eqref{rangec}`: `weakFrictionCrit`, `weakFrictionCrit_pos`, `sq_weakFrictionCrit`.
* `\eqref{laxcon}`, `\eqref{ensplit}`: `potentialMaxEnergy`, `exists_convex_well_params`.
* `\eqref{estim1}`, `\eqref{estim2}`, `\eqref{hypphi1}`, `\eqref{hypphi2}`:
  `exists_secant_bounds_*`, `exists_twForce_secant_bounds_*`, `exists_convex_well_deriv_bounds`.
* `\eqref{PS0}`, `\eqref{per}`: `turningLeft`, `turningRight`, `hamPeriod`,
  `hamPeriod_eq_two_mul_quadratureTime`, `exists_periodicOrbit_of_energy`.
* Lemma 4, `\eqref{periodsmall1}`, `\eqref{periodsmall2}`:
  `small_energy_*_integral_bounds`, `hamPeriod_small_energy_bounds`, `middle_integral_bounds`,
  `large_energy_*`, `hamPeriod_ge_of_mem_Ioo`, `tendsto_hamPeriod_atTop`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### Private Calculus and Integration Helpers -/

private lemma contDiffOn_continuousOn_deriv {σ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hσ : ContDiffOn ℝ 1 σ U) : ContinuousOn (deriv σ) U :=
  (hσ.continuousOn_derivWithin hU.uniqueDiffOn le_rfl).congr fun _ hx ↦
    (derivWithin_of_isOpen hU hx).symm

private lemma differentiableAt_of_contDiffOn {σ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hσ : ContDiffOn ℝ 1 σ U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ σ x :=
  (hσ.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)

private lemma integral_lt_of_lt_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hlt : ∀ u ∈ Ioo a b, f u < g u) : (∫ u in a..b, f u) < ∫ u in a..b, g u := by
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hab.le hf hg
    ?_ (ne_of_gt (lt_of_lt_of_le (by
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioc_self, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
      (MeasureTheory.measure_mono fun u hu ↦ hlt u hu)))
  have hae : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ≠ b := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with u hu hnb
  exact (hlt u ⟨hu.1, lt_of_le_of_ne hu.2 hnb⟩).le

private lemma integral_le_of_le_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ u ∈ Ioo a b, f u ≤ g u) : (∫ u in a..b, f u) ≤ ∫ u in a..b, g u := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← sub_nonneg, ← intervalIntegral.integral_sub hg hf, intervalIntegral.integral_of_le hlt.le]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    have hae2 : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ≠ b := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae2] with u hu hnb
    exact sub_nonneg.mpr (hle u ⟨hu.1, lt_of_le_of_ne hu.2 hnb⟩)

private def clampedStress (σ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (u : ℝ) : ℝ :=
  σ (projIcc a b hab u)

private lemma continuous_clampedStress {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContinuousOn σ (Icc a b)) : Continuous (clampedStress σ a b hab) :=
  hσ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u ↦ (projIcc a b hab u).2

private lemma clampedStress_eq_of_mem {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {u : ℝ}
    (hu : u ∈ Icc a b) : clampedStress σ a b hab u = σ u := by
  simp [clampedStress, projIcc_of_mem hab hu]

private lemma twPotential_clampedStress_eq {σ : ℝ → ℝ} {uₗ uᵣ u_s s u : ℝ} (hls : uₗ ≤ u_s)
    (huₗ : uₗ ∈ Icc uₗ u_s) (huᵣ : uᵣ ∈ Icc uₗ u_s) (hu : u ∈ Icc uₗ u_s) :
    twPotential (clampedStress σ uₗ u_s hls) uₗ uᵣ s u = twPotential σ uₗ uᵣ s u := by
  rw [twPotential_apply, twPotential_apply]
  exact intervalIntegral.integral_congr fun z hz ↦ by
    rw [clampedStress_eq_of_mem hls (uIcc_subset_Icc hu huᵣ hz), clampedStress_eq_of_mem hls huₗ]

private lemma exists_secant_bounds_of_continuousOn {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hfa : f a = 0)
    (hf_deriv : HasDerivAt f d a) (hd_pos : 0 < d) (hf_pos : ∀ u ∈ Ioc a b, 0 < f u) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ u ∈ Ioc a b, c₁ * (u - a) < f u ∧ f u < c₂ * (u - a) := by
  let q : ℝ → ℝ := fun u ↦ if u = a then d else f u / (u - a)
  have hq_cont : ContinuousOn q (Icc a b) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · refine ContinuousAt.continuousWithinAt ?_
      have ht2 : Tendsto (fun z ↦ f z / (z - a)) (𝓝[≠] a) (𝓝 d) :=
        (hasDerivAt_iff_tendsto_slope.mp hf_deriv).congr'
          (eventually_nhdsWithin_of_forall fun z (_ : z ≠ a) ↦ by
            rw [slope_def_field, hfa, sub_zero])
      have heq : q =ᶠ[𝓝[≠] a] fun z ↦ f z / (z - a) :=
        eventually_nhdsWithin_of_forall fun z (hz : z ≠ a) ↦ by simp [q, hz]
      rw [ContinuousAt, ← nhdsWithin_univ, ← compl_union_self {a}, nhdsWithin_union, tendsto_sup,
        nhdsWithin_singleton]
      exact ⟨by simpa [q] using ht2.congr' heq.symm, tendsto_pure_nhds q a⟩
    · exact ((hf_cont u hu).div (continuousWithinAt_id.sub continuousWithinAt_const)
        (sub_ne_zero.mpr hgt.ne')).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
          (eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : a < z) ↦ by simp [q, hz.ne']))
        (by simp [q, hgt.ne'])
  obtain ⟨u₁, hu₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hq_cont
  obtain ⟨u₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hq_cont
  have hmin_pos : 0 < q u₁ := by
    rcases eq_or_lt_of_le hu₁.1 with h | hgt
    · rw [← h]; simp [q, hd_pos]
    · simp only [q, hgt.ne', ↓reduceIte]; exact div_pos (hf_pos u₁ ⟨hgt, hu₁.2⟩) (sub_pos.mpr hgt)
  have h12 : q u₁ ≤ q u₂ := hmin ‹_›
  refine ⟨q u₁ / 2, q u₂ + 1, by positivity, by linarith, fun u hu ↦ ?_⟩
  have hqu : q u = f u / (u - a) := by simp [q, hu.1.ne']
  have hpos : 0 < u - a := sub_pos.mpr hu.1
  have hmu : q u₁ ≤ q u := hmin ⟨hu.1.le, hu.2⟩
  have hMu : q u ≤ q u₂ := hmax ⟨hu.1.le, hu.2⟩
  exact ⟨(lt_div_iff₀ hpos).mp (by rw [← hqu]; linarith),
    (div_lt_iff₀ hpos).mp (by rw [← hqu]; linarith)⟩

private lemma inv_sqrt_twPotential_sandwich {σ : ℝ → ℝ} {uₗ uᵣ s E a b m M : ℝ} {q : ℝ → ℝ}
    (hab : a < b) (hΦ_cont : ContinuousOn (twPotential σ uₗ uᵣ s) (Icc a b))
    (hΦ_lt : ∀ u ∈ Ioo a b, twPotential σ uₗ uᵣ s u < E) (hq_pos : ∀ u ∈ Ioo a b, 0 < q u)
    (hint_q : IntervalIntegrable (fun u ↦ (Real.sqrt (q u))⁻¹) volume a b) (hm : 0 < m)
    (hM : 0 < M) (hbounds : ∀ u ∈ Ioo a b, m * q u ≤ 2 * (E - twPotential σ uₗ uᵣ s u) ∧
      2 * (E - twPotential σ uₗ uᵣ s u) ≤ M * q u) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹) volume a b ∧
      (Real.sqrt M)⁻¹ * ∫ u in a..b, (Real.sqrt (q u))⁻¹ ≤
        ∫ u in a..b, (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ∧
      ∫ u in a..b, (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤
        (Real.sqrt m)⁻¹ * ∫ u in a..b, (Real.sqrt (q u))⁻¹ := by
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (q u))⁻¹
  have hup : ∀ u ∈ Ioo a b, f u ≤ (Real.sqrt m)⁻¹ * g u := fun u hu ↦ by
    calc f u ≤ (Real.sqrt m * Real.sqrt (q u))⁻¹ := inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hm)
          (Real.sqrt_pos.mpr (hq_pos u hu))) (by
            rw [← Real.sqrt_mul hm.le]; exact Real.sqrt_le_sqrt (hbounds u hu).1)
      _ = (Real.sqrt m)⁻¹ * g u := by rw [mul_inv]
  have hint_f : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hint_q ⊢
    refine (hint_q.const_mul (Real.sqrt m)⁻¹).mono' (by
      rw [show volume.restrict (Ioc a b) = volume.restrict (Ioo a b) by
        rw [← Ioo_union_right hab, MeasureTheory.Measure.restrict_union
          (Set.disjoint_singleton_right.mpr fun (h : b ∈ Ioo a b) ↦ lt_irrefl b h.2)
          (MeasurableSet.singleton b), MeasureTheory.Measure.restrict_singleton,
          MeasureTheory.measure_singleton]; simp]
      exact (ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.sub (hΦ_cont.mono Ioo_subset_Icc_self)))) fun u hu ↦
          (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr (hΦ_lt u hu)))).ne'
        ).aestronglyMeasurable measurableSet_Ioo) ?_
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ≠ b := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with u hu hne
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hup u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
  refine ⟨hint_f, ?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul]; refine integral_le_of_le_on_Ioo hab.le
      (hint_q.const_mul (Real.sqrt M)⁻¹) hint_f fun u hu ↦ ?_
    calc (Real.sqrt M)⁻¹ * g u = (Real.sqrt M * Real.sqrt (q u))⁻¹ := by rw [mul_inv]
      _ ≤ f u := inv_anti₀ (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr (hΦ_lt u hu))))
          (by rw [← Real.sqrt_mul hM.le]; exact Real.sqrt_le_sqrt (hbounds u hu).2)
  · rw [← intervalIntegral.integral_const_mul]
    exact integral_le_of_le_on_Ioo hab.le hint_f (hint_q.const_mul (Real.sqrt m)⁻¹) hup

/-! ### 1. Weak-Friction Threshold, Potential Monotonicity, and Convex Well -/

section WeakFrictionAndWell

/-- Critical weak-friction damping threshold `c* = 2 √(s² - σ'(uᵣ))`. -/
def weakFrictionCrit (σ : ℝ → ℝ) (uᵣ s : ℝ) : ℝ := 2 * Real.sqrt (s ^ 2 - deriv σ uᵣ)
theorem weakFrictionCrit_def (σ : ℝ → ℝ) (uᵣ : ℝ) :
    weakFrictionCrit σ uᵣ = fun s ↦ 2 * Real.sqrt (s ^ 2 - deriv σ uᵣ) := rfl
@[simp, grind =] theorem weakFrictionCrit_apply (σ : ℝ → ℝ) (uᵣ s : ℝ) :
    weakFrictionCrit σ uᵣ s = 2 * Real.sqrt (s ^ 2 - deriv σ uᵣ) := rfl

/-- Under `(H_L)`, `c* > 0`. -/
theorem weakFrictionCrit_pos {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hL : HasLaxTwoShockCond σ uₗ uᵣ s) :
    0 < weakFrictionCrit σ uᵣ s :=
  mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hL.deriv_right_lt_sq))

/-- Squared critical threshold `(c*)² = 4 (s² - σ'(uᵣ))` when `σ'(uᵣ) ≤ s²`. -/
theorem sq_weakFrictionCrit {σ : ℝ → ℝ} {uᵣ s : ℝ} (h : deriv σ uᵣ ≤ s ^ 2) :
    (weakFrictionCrit σ uᵣ s) ^ 2 = 4 * (s ^ 2 - deriv σ uᵣ) := by
  rw [weakFrictionCrit_apply, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h)]; norm_num

/-- Weak-friction equivalence `c < c* ↔ c² < 4 (s² - σ'(uᵣ))` for `c ≥ 0`. -/
theorem lt_weakFrictionCrit_iff_sq_lt {σ : ℝ → ℝ} {uᵣ s c : ℝ} (hc : 0 ≤ c)
    (h : deriv σ uᵣ ≤ s ^ 2) : c < weakFrictionCrit σ uᵣ s ↔ c ^ 2 < 4 * (s ^ 2 - deriv σ uᵣ) := by
  rw [← sq_weakFrictionCrit h, sq_lt_sq₀ hc (by rw [weakFrictionCrit_apply]; positivity)]

/-- Homoclinic potential energy `E_max = Φ(uₗ)` at the saddle equilibrium `(uₗ, 0)`. -/
def potentialMaxEnergy (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) : ℝ := twPotential σ uₗ uᵣ s uₗ
theorem potentialMaxEnergy_def (σ : ℝ → ℝ) (uₗ uᵣ : ℝ) :
    potentialMaxEnergy σ uₗ uᵣ = fun s ↦ twPotential σ uₗ uᵣ s uₗ := rfl
@[simp, grind =] theorem potentialMaxEnergy_apply (σ : ℝ → ℝ) (uₗ uᵣ s : ℝ) :
    potentialMaxEnergy σ uₗ uᵣ s = twPotential σ uₗ uᵣ s uₗ := rfl

/-- Derivative of `twPotential` on `(uₗ, uᵣ)`. -/
theorem hasDerivAt_twPotential_of_mem_Ioo_left {σ : ℝ → ℝ} {uₗ uᵣ s u : ℝ}
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hu : u ∈ Ioo uₗ uᵣ) :
    HasDerivAt (twPotential σ uₗ uᵣ s) (twForce σ uₗ s u) u :=
  hasDerivAt_twPotential_of_continuousOn isOpen_Ioo hu (hσ.mono Ioo_subset_Icc_self)
    (hσ.mono (by rw [uIcc_of_le hu.2.le]; exact Icc_subset_Icc_left hu.1.le))

/-- Derivative of `twPotential` on `(uᵣ, u_s)`. -/
theorem hasDerivAt_twPotential_of_mem_Ioo_right {σ : ℝ → ℝ} {uₗ uᵣ u_s s u : ℝ}
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hu : u ∈ Ioo uᵣ u_s) :
    HasDerivAt (twPotential σ uₗ uᵣ s) (twForce σ uₗ s u) u :=
  hasDerivAt_twPotential_of_continuousOn isOpen_Ioo hu (hσ.mono Ioo_subset_Icc_self)
    (hσ.mono (by rw [uIcc_comm, uIcc_of_le hu.1.le]; exact Icc_subset_Icc_right hu.2.le))

/-- On `[uₗ, uᵣ]`, `Φ` is strictly decreasing under `(H_{sE})`. -/
theorem strictAntiOn_twPotential_left {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    StrictAntiOn (twPotential σ uₗ uᵣ s) (Icc uₗ uᵣ) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc uₗ uᵣ) (continuous_twPotential_of_continuousOn
    (convex_Icc uₗ uᵣ) (right_mem_Icc.mpr hlu.le) hσ) fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_twPotential_of_mem_Ioo_left hσ hu).deriv]
  exact hsE.twForce_neg_of_mem_Ioo hu

/-- Under `uₗ < uᵣ` and `(H_{sE})`, `E_max = Φ(uₗ) > 0`. -/
theorem potentialMaxEnergy_pos {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    0 < potentialMaxEnergy σ uₗ uᵣ s := by
  simpa [potentialMaxEnergy_apply, twPotential_right] using strictAntiOn_twPotential_left hlu hsE hσ
    (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hlu

/-- On `[uᵣ, u_s]`, `Φ` is strictly increasing under `(H_{oE})` and Rankine-Hugoniot. -/
theorem strictMonoOn_twPotential_right {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) : StrictMonoOn (twPotential σ uₗ uᵣ s) (Icc uᵣ u_s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc uᵣ u_s) (continuous_twPotential_of_continuousOn
    (convex_Icc uᵣ u_s) (left_mem_Icc.mpr hO.1.le) hσ) fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_twPotential_of_mem_Ioo_right hσ hu).deriv]
  exact hO.twForce_pos_of_mem_Ioo hrh hu

/-- Strict positivity `Φ(u) > 0` for `u ∈ [uₗ, u_s] \ {uᵣ}`. -/
theorem twPotential_pos_of_mem_Icc_ne {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Icc uₗ u_s))
    (hu : u ∈ Icc uₗ u_s) (hne : u ≠ uᵣ) : 0 < twPotential σ uₗ uᵣ s u := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [twPotential_right] using strictAntiOn_twPotential_left hlu hsE
      (hσ.mono (Icc_subset_Icc_right hO.1.le)) ⟨hu.1, hlt.le⟩ (right_mem_Icc.mpr hlu.le) hlt
  · simpa [twPotential_right] using strictMonoOn_twPotential_right hO hrh
      (hσ.mono (Icc_subset_Icc_left hlu.le)) (left_mem_Icc.mpr hO.1.le) ⟨hgt.le, hu.2⟩ hgt

/-- Nonnegativity `0 ≤ Φ(u)` on `[uₗ, u_s]`. -/
theorem twPotential_nonneg_of_mem_Icc {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Icc uₗ u_s))
    (hu : u ∈ Icc uₗ u_s) : 0 ≤ twPotential σ uₗ uᵣ s u := by
  rcases eq_or_ne u uᵣ with rfl | hne <;>
    [simp; exact (twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ hu hne).le]

/-- Strict sub-homoclinic bound `Φ(u) < E_max` on `(uₗ, u_s)`. -/
theorem twPotential_lt_max_of_mem_Ioo {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s u : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Icc uₗ u_s))
    (hu : u ∈ Ioo uₗ u_s) : twPotential σ uₗ uᵣ s u < potentialMaxEnergy σ uₗ uᵣ s := by
  rcases le_or_gt u uᵣ with hle | hgt
  · exact strictAntiOn_twPotential_left hlu hsE (hσ.mono (Icc_subset_Icc_right hO.1.le))
      (left_mem_Icc.mpr hlu.le) ⟨hu.1.le, hle⟩ hu.1
  · simpa [potentialMaxEnergy_apply, hO.2.1] using strictMonoOn_twPotential_right hO hrh
      (hσ.mono (Icc_subset_Icc_left hlu.le)) ⟨hgt.le, hu.2.le⟩ (right_mem_Icc.mpr hO.1.le) hu.2

/-- Existence of a convex well `(uᵣ - α, uᵣ + β)` at level `E_m < E_max` with `σ' < s²`. -/
theorem exists_convex_well_params {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hlu : uₗ < uᵣ) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) :
    ∃ α β E_m : ℝ, 0 < α ∧ 0 < β ∧ 0 < E_m ∧ uₗ < uᵣ - α ∧ uᵣ + β < u_s ∧
      twPotential σ uₗ uᵣ s (uᵣ - α) = E_m ∧ twPotential σ uₗ uᵣ s (uᵣ + β) = E_m ∧
      E_m < potentialMaxEnergy σ uₗ uᵣ s ∧ ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), deriv σ u < s ^ 2 := by
  have hσ_cont : ContinuousOn σ (Icc uₗ u_s) := hσ.continuousOn.mono hU_sub
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (((contDiffOn_continuousOn_deriv hU_open
    hσ).continuousAt (hU_open.mem_nhds (hU_sub ⟨hlu.le, hO.1.le⟩))).tendsto.eventually
      (Iio_mem_nhds hL.deriv_right_lt_sq))
  let δ := min (δ₁ / 2) (min ((uᵣ - uₗ) / 2) ((u_s - uᵣ) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith [hO.1]))
  have hδ₂ : δ ≤ min ((uᵣ - uₗ) / 2) ((u_s - uᵣ) / 2) := min_le_right _ _
  have hδ_left : uₗ < uᵣ - δ := by linarith [hδ₂.trans (min_le_left _ _)]
  have hδ_right : uᵣ + δ < u_s := by linarith [hδ₂.trans (min_le_right _ _), hO.1]
  let E₁ := twPotential σ uₗ uᵣ s (uᵣ - δ); let E₂ := twPotential σ uₗ uᵣ s (uᵣ + δ)
  have hE₁_pos := twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ_cont
    ⟨hδ_left.le, by linarith [hO.1]⟩ (by linarith)
  have hE₂_pos := twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ_cont
    ⟨by linarith, hδ_right.le⟩ (by linarith)
  let E_m := min E₁ E₂ / 2
  have hEm_pos : 0 < E_m := by dsimp [E_m]; positivity
  have hEm_lt₁ : E_m < E₁ := by dsimp [E_m]; linarith [min_le_left E₁ E₂]
  have hEm_lt₂ : E_m < E₂ := by dsimp [E_m]; linarith [min_le_right E₁ E₂]
  have hΦ_cont := continuous_twPotential_of_continuousOn (uₗ := uₗ) (s := s) (convex_Icc uₗ u_s)
    ⟨hlu.le, hO.1.le⟩ hσ_cont
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Ioo' (by linarith : uᵣ - δ ≤ uᵣ)
    (hΦ_cont.mono (Icc_subset_Icc hδ_left.le hO.1.le))
    (by simpa [E₁, twPotential_right] using ⟨hEm_pos, hEm_lt₁⟩)
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Ioo (by linarith : uᵣ ≤ uᵣ + δ)
    (hΦ_cont.mono (Icc_subset_Icc hlu.le hδ_right.le))
    (by simpa [E₂, twPotential_right] using ⟨hEm_pos, hEm_lt₂⟩)
  refine ⟨uᵣ - a, b - uᵣ, E_m, sub_pos.mpr ha_mem.2, sub_pos.mpr hb_mem.1, hEm_pos,
    by linarith [ha_mem.1], by linarith [hb_mem.2], by simpa [sub_sub_cancel] using ha_eq,
    by simpa [add_sub_cancel] using hb_eq, hEm_lt₁.trans (twPotential_lt_max_of_mem_Ioo hlu hsE hO
      hrh hσ_cont ⟨hδ_left, by linarith [hO.1]⟩), fun u hu ↦ hball ?_⟩
  rw [Real.dist_eq, abs_lt]; have hδ_le : δ ≤ δ₁ / 2 := min_le_left _ _
  exact ⟨by linarith [hu.1, ha_mem.1], by linarith [hu.2, hb_mem.2]⟩

/-- Strict interior bound `Φ(u) < E_m` on `(uᵣ - α, uᵣ + β)`. -/
theorem twPotential_lt_of_mem_Ioo_well {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s α β E_m u : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m) (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m)
    (hu : u ∈ Ioo (uᵣ - α) (uᵣ + β)) : twPotential σ uₗ uᵣ s u < E_m := by
  rcases le_or_gt u uᵣ with hle | hgt
  · rw [← hΦα]; exact strictAntiOn_twPotential_left hlu hsE (hσ.mono (Icc_subset_Icc_right
      hO.1.le)) ⟨hα_lo, by linarith [hu.1, hle]⟩ ⟨hα_lo.trans hu.1.le, hle⟩ hu.1
  · rw [← hΦβ]; exact strictMonoOn_twPotential_right hO hrh (hσ.mono (Icc_subset_Icc_left hlu.le))
      ⟨hgt.le, hu.2.le.trans hβ_hi⟩ ⟨by linarith [hgt, hu.2], hβ_hi⟩ hu.2

/-- Left-wing secant bounds on `(uₗ, uᵣ - α]`. -/
theorem exists_secant_bounds_left {σ : ℝ → ℝ} {uₗ uᵣ s α : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hα_pos : 0 < α) (hα_lo : uₗ < uᵣ - α) :
    ∃ η H : ℝ, 0 < η ∧ η < H ∧ ∀ u ∈ Ioc uₗ (uᵣ - α),
      η * (u - uₗ) < σ u - σ uₗ - s ^ 2 * (u - uₗ) ∧
        σ u - σ uₗ - s ^ 2 * (u - uₗ) < H * (u - uₗ) :=
  exists_secant_bounds_of_continuousOn hα_lo
    (((hσ.mono (Icc_subset_Icc_right (by linarith))).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))) (by simp)
    ((((differentiableAt_of_deriv_ne_zero hL.deriv_left_pos.ne').hasDerivAt.sub_const (σ uₗ)).sub
      (((hasDerivAt_id uₗ).sub_const uₗ).const_mul (s ^ 2))).congr_deriv (by ring))
    (sub_pos.mpr hL.sq_lt_deriv_left) fun u hu ↦ hsE u ⟨hu.1, by linarith [hu.2]⟩

/-- Equivalent `twForce` left-wing secant bounds `η (u - uₗ) < φ(uₗ) - φ(u) < H (u - uₗ)`. -/
theorem exists_twForce_secant_bounds_left {σ : ℝ → ℝ} {uₗ uᵣ s α : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hα_pos : 0 < α) (hα_lo : uₗ < uᵣ - α) :
    ∃ η H : ℝ, 0 < η ∧ η < H ∧ ∀ u ∈ Ioc uₗ (uᵣ - α),
      η * (u - uₗ) < twForce σ uₗ s uₗ - twForce σ uₗ s u ∧
        twForce σ uₗ s uₗ - twForce σ uₗ s u < H * (u - uₗ) := by
  obtain ⟨η, H, hη, hηH, h⟩ := exists_secant_bounds_left hL hsE hσ hα_pos hα_lo
  exact ⟨η, H, hη, hηH, fun u hu ↦ by simpa [twForce_left, twForce_apply] using h u hu⟩

private lemma exists_secant_bounds_right_aux {σ : ℝ → ℝ} {uₗ uᵣ u_s s b : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uᵣ u_s))
    (hrb : uᵣ < b) (hbs : b ≤ u_s) (hneg : ∀ u ∈ Ioc uᵣ b, σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < 0) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ ∀ u ∈ Ioc uᵣ b,
      -M * (u - uᵣ) < σ u - σ uᵣ - s ^ 2 * (u - uᵣ) ∧
        σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < -m * (u - uᵣ) := by
  let f : ℝ → ℝ := fun u ↦ -(σ u - σ uᵣ - s ^ 2 * (u - uᵣ))
  obtain ⟨m, M, hm, hmM, h⟩ := exists_secant_bounds_of_continuousOn hrb
    ((((hσ.mono (Icc_subset_Icc_right hbs)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).neg) (by simp)
    ((((differentiableAt_of_deriv_ne_zero hL.2.1.ne').hasDerivAt.sub_const (σ uᵣ)).sub
      (((hasDerivAt_id uᵣ).sub_const uᵣ).const_mul (s ^ 2))).neg.congr_deriv (by ring))
    (sub_pos.mpr hL.deriv_right_lt_sq) fun u hu ↦ neg_pos.mpr (hneg u hu)
  exact ⟨m, M, hm, hmM, fun u hu ↦ by
    have := h u hu; dsimp [f] at this; exact ⟨by linarith, by linarith⟩⟩

/-- Right-wing secant bounds on any compact `(uᵣ, u₁]` with `u₁ ∈ (uᵣ, u_s)`. -/
theorem exists_secant_bounds_right_of_lt {σ : ℝ → ℝ} {uₗ uᵣ u_s s u₁ : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hu₁ : u₁ ∈ Ioo uᵣ u_s) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ ∀ u ∈ Ioc uᵣ u₁,
      -M * (u - uᵣ) < σ u - σ uᵣ - s ^ 2 * (u - uᵣ) ∧
        σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < -m * (u - uᵣ) :=
  exists_secant_bounds_right_aux hL hσ hu₁.1 hu₁.2.le fun u hu ↦
    hO.2.2 u ⟨hu.1, hu.2.trans_lt hu₁.2⟩

/-- Global right-wing secant bounds on `(uᵣ, u_s]` (`\eqref{estim2}`, `\eqref{hypphi2}`) under
`0 < twForce σ uₗ s u_s` (`erratum_outer_barrier_endpoint_disproof` in `Errata.lean`). -/
theorem exists_secant_bounds_right {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Icc uᵣ u_s))
    (hpos : 0 < twForce σ uₗ s u_s) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ ∀ u ∈ Ioc uᵣ u_s,
      -M * (u - uᵣ) < σ u - σ uᵣ - s ^ 2 * (u - uᵣ) ∧
        σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < -m * (u - uᵣ) :=
  exists_secant_bounds_right_aux hL hσ hO.1 le_rfl fun u hu ↦ by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simpa [twForce_eq_sub_right_of_rh hrh] using hpos
    · exact hO.2.2 u ⟨hu.1, hlt⟩

/-- Equivalent `twForce` right-wing secant bounds on `(uᵣ, u_s]` under `0 < twForce σ uₗ s u_s`. -/
theorem exists_twForce_secant_bounds_right {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Icc uᵣ u_s))
    (hpos : 0 < twForce σ uₗ s u_s) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ ∀ u ∈ Ioc uᵣ u_s,
      m * (u - uᵣ) < twForce σ uₗ s u - twForce σ uₗ s uᵣ ∧
        twForce σ uₗ s u - twForce σ uₗ s uᵣ < M * (u - uᵣ) := by
  obtain ⟨m, M, hm, hmM, h⟩ := exists_secant_bounds_right hL hO hrh hσ hpos
  refine ⟨m, M, hm, hmM, fun u hu ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h u hu
  rw [twForce_right_of_rh hrh, sub_zero, twForce_eq_sub_right_of_rh hrh u]
  exact ⟨by linarith, by linarith⟩

/-- Positive uniform bounds `0 < m < s² - σ'(u) < M` on compact `[a, b]` with `σ'(u) < s²`. -/
theorem exists_convex_well_deriv_bounds {σ : ℝ → ℝ} {U : Set ℝ} {s a b : ℝ}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : Icc a b ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hwell : ∀ u ∈ Icc a b, deriv σ u < s ^ 2) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ ∀ u ∈ Icc a b, m < s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u < M := by
  have hcont : ContinuousOn (fun u ↦ s ^ 2 - deriv σ u) (Icc a b) :=
    continuousOn_const.sub ((contDiffOn_continuousOn_deriv hU_open hσ).mono hU_sub)
  obtain ⟨u₁, hu₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  obtain ⟨u₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
  have hm₀ : 0 < s ^ 2 - deriv σ u₁ := sub_pos.mpr (hwell u₁ hu₁)
  have h12 : s ^ 2 - deriv σ u₁ ≤ s ^ 2 - deriv σ u₂ := hmin ‹_›
  refine ⟨(s ^ 2 - deriv σ u₁) / 2, (s ^ 2 - deriv σ u₂) + 1, by positivity, by linarith,
    fun u hu ↦ ?_⟩
  have h1 : s ^ 2 - deriv σ u₁ ≤ s ^ 2 - deriv σ u := hmin hu
  have h2 : s ^ 2 - deriv σ u ≤ s ^ 2 - deriv σ u₂ := hmax hu
  exact ⟨by linarith, by linarith⟩

end WeakFrictionAndWell

/-! ### 2. Turning Points, Period Integral, and Conservative Periodic Orbits -/

section TurningPointsAndPeriod

/-- Left turning point `u₁(E) ∈ [uₗ, uᵣ]` solving `Φ(u₁(E)) = E`. -/
def turningLeft (σ : ℝ → ℝ) (uₗ uᵣ s E : ℝ) : ℝ :=
  sInf {u ∈ Icc uₗ uᵣ | twPotential σ uₗ uᵣ s u ≤ E}

/-- Defining equation for `turningLeft`. -/
theorem turningLeft_def (σ : ℝ → ℝ) (uₗ uᵣ s E : ℝ) :
    turningLeft σ uₗ uᵣ s E = sInf {u ∈ Icc uₗ uᵣ | twPotential σ uₗ uᵣ s u ≤ E} := rfl

/-- Right turning point `u₂(E) ∈ [uᵣ, u_s]` solving `Φ(u₂(E)) = E`. -/
def turningRight (σ : ℝ → ℝ) (uₗ uᵣ u_s s E : ℝ) : ℝ :=
  sSup {u ∈ Icc uᵣ u_s | twPotential σ uₗ uᵣ s u ≤ E}

/-- Defining equation for `turningRight`. -/
theorem turningRight_def (σ : ℝ → ℝ) (uₗ uᵣ u_s s E : ℝ) :
    turningRight σ uₗ uᵣ u_s s E = sSup {u ∈ Icc uᵣ u_s | twPotential σ uₗ uᵣ s u ≤ E} := rfl

/-- Characterization of `turningLeft` by any witness `u ∈ [uₗ, uᵣ]` with `Φ(u) = E`. -/
theorem turningLeft_eq_of_eq {σ : ℝ → ℝ} {uₗ uᵣ s E u : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ))
    (hu : u ∈ Icc uₗ uᵣ) (hΦ : twPotential σ uₗ uᵣ s u = E) : turningLeft σ uₗ uᵣ s E = u := by
  rw [turningLeft_def]; refine IsLeast.csInf_eq ⟨⟨hu, hΦ.le⟩, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact absurd (strictAntiOn_twPotential_left hlu hsE hσ hx.1 hu hlt) (not_lt.mpr (hΦ ▸ hx.2))

private lemma turningLeft_spec {σ : ℝ → ℝ} {uₗ uᵣ s E : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ))
    (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    turningLeft σ uₗ uᵣ s E ∈ Icc uₗ uᵣ ∧ twPotential σ uₗ uᵣ s (turningLeft σ uₗ uᵣ s E) = E := by
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hlu.le
    (continuous_twPotential_of_continuousOn (convex_Icc uₗ uᵣ) (right_mem_Icc.mpr hlu.le) hσ)
    (by simpa [twPotential_right, potentialMaxEnergy_apply] using hE)
  rw [turningLeft_eq_of_eq hlu hsE hσ hu rfl]; exact ⟨hu, rfl⟩

/-- `turningLeft σ uₗ uᵣ s E ∈ [uₗ, uᵣ]` for `E ∈ [0, E_max]`. -/
theorem turningLeft_mem {σ : ℝ → ℝ} {uₗ uᵣ s E : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ))
    (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    turningLeft σ uₗ uᵣ s E ∈ Icc uₗ uᵣ := (turningLeft_spec hlu hsE hσ hE).1

/-- `Φ(u₁(E)) = E` for `E ∈ [0, E_max]`. -/
theorem twPotential_turningLeft {σ : ℝ → ℝ} {uₗ uᵣ s E : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ))
    (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    twPotential σ uₗ uᵣ s (turningLeft σ uₗ uᵣ s E) = E := (turningLeft_spec hlu hsE hσ hE).2

/-- Strict interior inclusion `u₁(E) ∈ (uₗ, uᵣ)` for `E ∈ (0, E_max)`. -/
theorem turningLeft_mem_Ioo {σ : ℝ → ℝ} {uₗ uᵣ s E : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ))
    (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) : turningLeft σ uₗ uᵣ s E ∈ Ioo uₗ uᵣ := by
  obtain ⟨hmem, hΦ⟩ := turningLeft_spec hlu hsE hσ (Ioo_subset_Icc_self hE)
  exact ⟨lt_of_le_of_ne hmem.1 fun h ↦ by
      rw [← h, ← potentialMaxEnergy_apply] at hΦ; exact hE.2.ne hΦ.symm,
    lt_of_le_of_ne hmem.2 fun h ↦ by rw [h, twPotential_right] at hΦ; exact hE.1.ne hΦ⟩

/-- `u₁(0) = uᵣ`. -/
theorem turningLeft_zero {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    turningLeft σ uₗ uᵣ s 0 = uᵣ :=
  turningLeft_eq_of_eq hlu hsE hσ (right_mem_Icc.mpr hlu.le) (twPotential_right σ uₗ uᵣ s)

/-- `u₁(E_max) = uₗ`. -/
theorem turningLeft_max {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    turningLeft σ uₗ uᵣ s (potentialMaxEnergy σ uₗ uᵣ s) = uₗ :=
  turningLeft_eq_of_eq hlu hsE hσ (left_mem_Icc.mpr hlu.le)
    (potentialMaxEnergy_apply σ uₗ uᵣ s).symm

/-- `u₁` is strictly decreasing on `[0, E_max]`. -/
theorem strictAntiOn_turningLeft {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    StrictAntiOn (turningLeft σ uₗ uᵣ s) (Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) := by
  intro E₁ hE₁ E₂ hE₂ hlt; by_contra hle; push Not at hle
  have hΦ := (strictAntiOn_twPotential_left hlu hsE hσ).antitoneOn
    (turningLeft_mem hlu hsE hσ hE₁) (turningLeft_mem hlu hsE hσ hE₂) hle
  rw [twPotential_turningLeft hlu hsE hσ hE₂, twPotential_turningLeft hlu hsE hσ hE₁] at hΦ
  exact hlt.not_ge hΦ

/-- `u₁` is continuous on `[0, E_max]`. -/
theorem continuousOn_turningLeft {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    ContinuousOn (turningLeft σ uₗ uᵣ s) (Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) := by
  have hcont_neg : ContinuousOn (fun t ↦ turningLeft σ uₗ uᵣ s (-t))
      (Icc (-potentialMaxEnergy σ uₗ uᵣ s) 0) := ODE.strictMono_inv_continuousOn
    (fun a ha b hb h ↦ neg_lt_neg (strictAntiOn_twPotential_left hlu hsE hσ ha hb h))
    (fun t ht ↦ turningLeft_mem hlu hsE hσ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ by rw [twPotential_turningLeft hlu hsE hσ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩, neg_neg]) (convex_Icc uₗ uᵣ)
  simpa [Function.comp_def, neg_neg] using hcont_neg.comp
    (continuous_neg.continuousOn (s := Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)))
    fun E hE ↦ ⟨by linarith [hE.2], by linarith [hE.1]⟩

private lemma tendsto_Icc_left_endpoint {f : ℝ → ℝ} {M v : ℝ} (hM : 0 < M)
    (hc : ContinuousOn f (Icc 0 M)) (hf0 : f 0 = v) : Tendsto f (𝓝[>] 0) (𝓝 v) := by
  have h := hc 0 (left_mem_Icc.mpr hM.le); rw [ContinuousWithinAt, hf0] at h
  exact h.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hM)
    Ioo_subset_Icc_self))

private lemma tendsto_Icc_right_endpoint {f : ℝ → ℝ} {M v : ℝ} (hM : 0 < M)
    (hc : ContinuousOn f (Icc 0 M)) (hfM : f M = v) : Tendsto f (𝓝[<] M) (𝓝 v) := by
  have h := hc M (right_mem_Icc.mpr hM.le); rw [ContinuousWithinAt, hfM] at h
  exact h.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hM)
    Ioo_subset_Icc_self))

/-- `u₁(E) → uₗ` as `E → E_max⁻`. -/
theorem tendsto_turningLeft_max {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    Tendsto (turningLeft σ uₗ uᵣ s) (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) (𝓝 uₗ) :=
  tendsto_Icc_right_endpoint (potentialMaxEnergy_pos hlu hsE hσ)
    (continuousOn_turningLeft hlu hsE hσ) (turningLeft_max hlu hsE hσ)

/-- `u₁(E) → uᵣ` as `E → 0⁺`. -/
theorem tendsto_turningLeft_zero {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσ : ContinuousOn σ (Icc uₗ uᵣ)) :
    Tendsto (turningLeft σ uₗ uᵣ s) (𝓝[>] 0) (𝓝 uᵣ) :=
  tendsto_Icc_left_endpoint (potentialMaxEnergy_pos hlu hsE hσ)
    (continuousOn_turningLeft hlu hsE hσ) (turningLeft_zero hlu hsE hσ)

/-- Characterization of `turningRight` by any witness `u ∈ [uᵣ, u_s]` with `Φ(u) = E`. -/
theorem turningRight_eq_of_eq {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E u : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hu : u ∈ Icc uᵣ u_s)
    (hΦ : twPotential σ uₗ uᵣ s u = E) : turningRight σ uₗ uᵣ u_s s E = u := by
  rw [turningRight_def]; refine IsGreatest.csSup_eq ⟨⟨hu, hΦ.le⟩, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact absurd (strictMonoOn_twPotential_right hO hrh hσ hu hx.1 hlt) (not_lt.mpr (hΦ ▸ hx.2))

private lemma turningRight_spec {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    turningRight σ uₗ uᵣ u_s s E ∈ Icc uᵣ u_s ∧
      twPotential σ uₗ uᵣ s (turningRight σ uₗ uᵣ u_s s E) = E := by
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hO.1.le
    (continuous_twPotential_of_continuousOn (convex_Icc uᵣ u_s) (left_mem_Icc.mpr hO.1.le) hσ)
    ⟨by simpa [twPotential_right] using hE.1, by
      have h2 := hE.2; rw [potentialMaxEnergy_apply, ← hO.2.1] at h2; exact h2⟩
  rw [turningRight_eq_of_eq hO hrh hσ hu rfl]; exact ⟨hu, rfl⟩

/-- `turningRight σ uₗ uᵣ u_s s E ∈ [uᵣ, u_s]` for `E ∈ [0, E_max]`. -/
theorem turningRight_mem {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    turningRight σ uₗ uᵣ u_s s E ∈ Icc uᵣ u_s := (turningRight_spec hO hrh hσ hE).1

/-- `Φ(u₂(E)) = E` for `E ∈ [0, E_max]`. -/
theorem twPotential_turningRight {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    twPotential σ uₗ uᵣ s (turningRight σ uₗ uᵣ u_s s E) = E := (turningRight_spec hO hrh hσ hE).2

/-- Strict interior inclusion `u₂(E) ∈ (uᵣ, u_s)` for `E ∈ (0, E_max)`. -/
theorem turningRight_mem_Ioo {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    turningRight σ uₗ uᵣ u_s s E ∈ Ioo uᵣ u_s := by
  obtain ⟨hmem, hΦ⟩ := turningRight_spec hO hrh hσ (Ioo_subset_Icc_self hE)
  exact ⟨lt_of_le_of_ne hmem.1 fun h ↦ by rw [← h, twPotential_right] at hΦ; exact hE.1.ne hΦ,
    lt_of_le_of_ne hmem.2 fun h ↦ by
      rw [h, hO.2.1, ← potentialMaxEnergy_apply] at hΦ; exact hE.2.ne hΦ.symm⟩

/-- `u₂(0) = uᵣ`. -/
theorem turningRight_zero {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) : turningRight σ uₗ uᵣ u_s s 0 = uᵣ :=
  turningRight_eq_of_eq hO hrh hσ (left_mem_Icc.mpr hO.1.le) (twPotential_right σ uₗ uᵣ s)

/-- `u₂(E_max) = u_s`. -/
theorem turningRight_max {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) :
    turningRight σ uₗ uᵣ u_s s (potentialMaxEnergy σ uₗ uᵣ s) = u_s :=
  turningRight_eq_of_eq hO hrh hσ (right_mem_Icc.mpr hO.1.le) (by simp [hO.2.1])

/-- `u₂` is strictly increasing on `[0, E_max]`. -/
theorem strictMonoOn_turningRight {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) :
    StrictMonoOn (turningRight σ uₗ uᵣ u_s s) (Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) := by
  intro E₁ hE₁ E₂ hE₂ hlt; by_contra hle; push Not at hle
  have hΦ := (strictMonoOn_twPotential_right hO hrh hσ).monotoneOn
    (turningRight_mem hO hrh hσ hE₂) (turningRight_mem hO hrh hσ hE₁) hle
  rw [twPotential_turningRight hO hrh hσ hE₂, twPotential_turningRight hO hrh hσ hE₁] at hΦ
  exact hlt.not_ge hΦ

/-- `u₂` is continuous on `[0, E_max]`. -/
theorem continuousOn_turningRight {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) :
    ContinuousOn (turningRight σ uₗ uᵣ u_s s) (Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) :=
  ODE.strictMono_inv_continuousOn (strictMonoOn_twPotential_right hO hrh hσ)
    (fun _ hE ↦ turningRight_mem hO hrh hσ hE) (fun _ hE ↦ twPotential_turningRight hO hrh hσ hE)
    (convex_Icc uᵣ u_s)

private lemma potentialMaxEnergy_pos_right {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) : 0 < potentialMaxEnergy σ uₗ uᵣ s := by
  simpa [twPotential_right, potentialMaxEnergy_apply, hO.2.1] using strictMonoOn_twPotential_right
    hO hrh hσ (left_mem_Icc.mpr hO.1.le) (right_mem_Icc.mpr hO.1.le) hO.1

/-- `u₂(E) → uᵣ` as `E → 0⁺`. -/
theorem tendsto_turningRight_zero {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) : Tendsto (turningRight σ uₗ uᵣ u_s s) (𝓝[>] 0) (𝓝 uᵣ) :=
  tendsto_Icc_left_endpoint (potentialMaxEnergy_pos_right hO hrh hσ)
    (continuousOn_turningRight hO hrh hσ) (turningRight_zero hO hrh hσ)

/-- `u₂(E) → u_s` as `E → E_max⁻`. -/
theorem tendsto_turningRight_max {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uᵣ u_s)) :
    Tendsto (turningRight σ uₗ uᵣ u_s s) (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) (𝓝 u_s) :=
  tendsto_Icc_right_endpoint (potentialMaxEnergy_pos_right hO hrh hσ)
    (continuousOn_turningRight hO hrh hσ) (turningRight_max hO hrh hσ)

/-- Conservative period `T(E) = 2 ∫_{u₁(E)}^{u₂(E)} (√(2 (E - Φ(u))))⁻¹ du`. -/
def hamPeriod (σ : ℝ → ℝ) (uₗ uᵣ u_s s E : ℝ) : ℝ :=
  2 * ∫ u in (turningLeft σ uₗ uᵣ s E)..(turningRight σ uₗ uᵣ u_s s E),
    (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹

/-- Function-level defining equation for `hamPeriod`. -/
theorem hamPeriod_def (σ : ℝ → ℝ) (uₗ uᵣ u_s s : ℝ) : hamPeriod σ uₗ uᵣ u_s s = fun E ↦
    2 * ∫ u in (turningLeft σ uₗ uᵣ s E)..(turningRight σ uₗ uᵣ u_s s E),
      (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ := rfl

/-- Pointwise defining equation for `hamPeriod`. -/
@[grind =] theorem hamPeriod_apply (σ : ℝ → ℝ) (uₗ uᵣ u_s s E : ℝ) :
    hamPeriod σ uₗ uᵣ u_s s E = 2 * ∫ u in (turningLeft σ uₗ uᵣ s E)..
      (turningRight σ uₗ uᵣ u_s s E), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ := rfl

/-- Identification `T(E) = 2 * ODE.quadratureTime (2 * Φ) (2 * E) u₁(E) u₂(E)`. -/
theorem hamPeriod_eq_two_mul_quadratureTime (σ : ℝ → ℝ) (uₗ uᵣ u_s s E : ℝ) :
    hamPeriod σ uₗ uᵣ u_s s E = 2 * ODE.quadratureTime (fun u ↦ 2 * twPotential σ uₗ uᵣ s u)
      (2 * E) (turningLeft σ uₗ uᵣ s E) (turningRight σ uₗ uᵣ u_s s E) := by
  rw [hamPeriod_apply, ODE.quadratureTime_def]; congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [show 2 * E - 2 * twPotential σ uₗ uᵣ s u = 2 * (E - twPotential σ uₗ uᵣ s u) by ring]

private lemma twPotential_lt_of_mem_Ioo_turning {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E u : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s))
    (hu : u ∈ Ioo (turningLeft σ uₗ uᵣ s E) (turningRight σ uₗ uᵣ u_s s E)) :
    twPotential σ uₗ uᵣ s u < E := by
  have hσL := hσ.mono (Icc_subset_Icc_right hO.1.le)
  have hσR := hσ.mono (Icc_subset_Icc_left hlu.le)
  rcases le_or_gt u uᵣ with hle | hgt
  · rw [← twPotential_turningLeft hlu hsE hσL (Ioo_subset_Icc_self hE)]
    have hy := turningLeft_mem hlu hsE hσL (Ioo_subset_Icc_self hE)
    exact strictAntiOn_twPotential_left hlu hsE hσL hy ⟨hy.1.trans hu.1.le, hle⟩ hu.1
  · rw [← twPotential_turningRight hO hrh hσR (Ioo_subset_Icc_self hE)]
    have hz := turningRight_mem hO hrh hσR (Ioo_subset_Icc_self hE)
    exact strictMonoOn_twPotential_right hO hrh hσR ⟨hgt.le, hu.2.le.trans hz.2⟩ hz hu.2

private lemma clamped_asymm_setup {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    let hls : uₗ ≤ u_s := hlu.le.trans hO.1.le; let σExt := clampedStress σ uₗ u_s hls
    let U : ℝ → ℝ := fun x ↦ 2 * twPotential σExt uₗ uᵣ s x
    let Q : ℝ → ℝ := fun x ↦ -twForce σExt uₗ s x
    let y := turningLeft σ uₗ uᵣ s E; let z := turningRight σ uₗ uᵣ u_s s E
    y < z ∧ Continuous U ∧ Continuous Q ∧ (∀ x, HasDerivAt U (-2 * Q x) x) ∧
      (∀ x ∈ Icc uₗ u_s, U x = 2 * twPotential σ uₗ uᵣ s x) ∧
      (∀ x ∈ Icc uₗ u_s, Q x = -twForce σ uₗ s x) ∧ Icc y z ⊆ Icc uₗ u_s ∧
      U y = 2 * E ∧ U z = 2 * E ∧ (∀ x ∈ Ioo y z, U x < 2 * E) ∧ 0 < Q y ∧ Q z < 0 ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (2 * E - U u))⁻¹) volume y z := by
  have hσL := hσ.mono (Icc_subset_Icc_right hO.1.le)
  have hσR := hσ.mono (Icc_subset_Icc_left hlu.le)
  have hy := turningLeft_mem_Ioo hlu hsE hσL hE; have hz := turningRight_mem_Ioo hO hrh hσR hE
  have hyz := hy.2.trans hz.1; have hls := hlu.le.trans hO.1.le
  let σExt := clampedStress σ uₗ u_s hls; let U : ℝ → ℝ := fun x ↦ 2 * twPotential σExt uₗ uᵣ s x
  let Q : ℝ → ℝ := fun x ↦ -twForce σExt uₗ s x; have hσExt := continuous_clampedStress hls hσ
  have hU_deriv : ∀ x, HasDerivAt U (-2 * Q x) x := fun x ↦ by
    have h := (hasDerivAt_twPotential (uₗ := uₗ) (uᵣ := uᵣ) (s := s) hσExt x).const_mul 2
    rwa [show 2 * twForce σExt uₗ s x = -2 * Q x by dsimp [Q]; ring] at h
  have hU_eq : ∀ x ∈ Icc uₗ u_s, U x = 2 * twPotential σ uₗ uᵣ s x := fun x hx ↦ by
    simp only [U, σExt]; rw [twPotential_clampedStress_eq hls ⟨le_rfl, hls⟩ ⟨hlu.le, hO.1.le⟩ hx]
  have hQ_eq : ∀ x ∈ Icc uₗ u_s, Q x = -twForce σ uₗ s x := fun x hx ↦ by
    simp only [Q, σExt, twForce_apply]
    rw [clampedStress_eq_of_mem hls hx, clampedStress_eq_of_mem hls ⟨le_rfl, hls⟩]
  have hsub := Icc_subset_Icc hy.1.le hz.2.le
  have hy_eq : U (turningLeft σ uₗ uᵣ s E) = 2 * E := by
    rw [hU_eq _ ⟨hy.1.le, hy.2.le.trans hO.1.le⟩, twPotential_turningLeft hlu hsE hσL
      (Ioo_subset_Icc_self hE)]
  have hz_eq : U (turningRight σ uₗ uᵣ u_s s E) = 2 * E := by
    rw [hU_eq _ ⟨hlu.le.trans hz.1.le, hz.2.le⟩, twPotential_turningRight hO hrh hσR
      (Ioo_subset_Icc_self hE)]
  have hlt_ext : ∀ x ∈ Ioo (turningLeft σ uₗ uᵣ s E) (turningRight σ uₗ uᵣ u_s s E), U x < 2 * E :=
    fun x hx ↦ by
      rw [hU_eq x (hsub (Ioo_subset_Icc_self hx))]
      linarith [twPotential_lt_of_mem_Ioo_turning hlu hsE hO hrh hσ hE hx]
  have hQy : 0 < Q (turningLeft σ uₗ uᵣ s E) := by
    rw [hQ_eq _ ⟨hy.1.le, hy.2.le.trans hO.1.le⟩]; linarith [hsE.twForce_neg_of_mem_Ioo hy]
  have hQz : Q (turningRight σ uₗ uᵣ u_s s E) < 0 := by
    rw [hQ_eq _ ⟨hlu.le.trans hz.1.le, hz.2.le⟩]; linarith [hO.twForce_pos_of_mem_Ioo hrh hz]
  exact ⟨hyz, continuous_const.mul (continuous_twPotential hσExt), (continuous_twForce hσExt).neg,
    hU_deriv, hU_eq, hQ_eq, hsub, hy_eq, hz_eq, hlt_ext, hQy, hQz,
    ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU_deriv hlt_ext hy_eq hz_eq hQy hQz⟩

/-- Integrability of `(√(2 (E - Φ(u))))⁻¹` between `[u₁(E), u₂(E)]` for `E ∈ (0, E_max)`. -/
theorem intervalIntegrable_inv_sqrt_two_turning {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹) volume
      (turningLeft σ uₗ uᵣ s E) (turningRight σ uₗ uᵣ u_s s E) := by
  obtain ⟨hyz, -, -, -, hU_eq, -, hsub, -, -, -, -, -, hint⟩ :=
    clamped_asymm_setup hlu hsE hO hrh hσ hE
  refine hint.congr fun u hu ↦ ?_
  rw [uIoc_of_le hyz.le] at hu; rw [hU_eq u (hsub (Ioc_subset_Icc_self hu)),
    show 2 * E - 2 * twPotential σ uₗ uᵣ s u = 2 * (E - twPotential σ uₗ uᵣ s u) by ring]

/-- Positivity `T(E) > 0` for all `E ∈ (0, E_max)`. -/
theorem hamPeriod_pos {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    0 < hamPeriod σ uₗ uᵣ u_s s E := by
  have hy := turningLeft_mem_Ioo hlu hsE (hσ.mono (Icc_subset_Icc_right hO.1.le)) hE
  have hz := turningRight_mem_Ioo hO hrh (hσ.mono (Icc_subset_Icc_left hlu.le)) hE
  have hlt := integral_lt_of_lt_on_Ioo (hy.2.trans hz.1) intervalIntegrable_const
    (intervalIntegrable_inv_sqrt_two_turning hlu hsE hO hrh hσ hE) fun u hu ↦ inv_pos.mpr
      (Real.sqrt_pos.mpr (mul_pos two_pos
        (sub_pos.mpr (twPotential_lt_of_mem_Ioo_turning hlu hsE hO hrh hσ hE hu))))
  rw [intervalIntegral.integral_zero] at hlt; rw [hamPeriod_apply]; linarith

/-- Realization of the conservative periodic orbit at energy `E ∈ (0, E_max)`. -/
theorem exists_periodicOrbit_of_energy {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ : ContinuousOn σ (Icc uₗ u_s)) (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    ∃ u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u ∧
        Function.Periodic u (hamPeriod σ uₗ uᵣ u_s s E) ∧
        (∀ P > 0, Function.Periodic u P → hamPeriod σ uₗ uᵣ u_s s E ≤ P) ∧
        u 0 = turningLeft σ uₗ uᵣ s E ∧
        u (hamPeriod σ uₗ uᵣ u_s s E / 2) = turningRight σ uₗ uᵣ u_s s E ∧
        deriv u 0 = 0 ∧ deriv u (hamPeriod σ uₗ uᵣ u_s s E / 2) = 0 ∧
        (∀ t, u (-t) = u t) ∧ (∀ t, twEnergy σ uₗ uᵣ s (u t) (deriv u t) = E) ∧
        (∀ t, u t ∈ Icc (turningLeft σ uₗ uᵣ s E) (turningRight σ uₗ uᵣ u_s s E)) ∧
        (∀ t ∈ Ioo 0 (hamPeriod σ uₗ uᵣ u_s s E / 2), 0 < deriv u t) ∧
        (∀ t ∈ Ioo (hamPeriod σ uₗ uᵣ u_s s E / 2) (hamPeriod σ uₗ uᵣ u_s s E), deriv u t < 0) := by
  obtain ⟨hyz, hU_cont, hQ_cont, hU_deriv, hU_eq, hQ_eq, hsub, hy_eq, hz_eq, hlt_ext,
    hQy, hQz, hint_ext⟩ := clamped_asymm_setup hlu hsE hO hrh hσ hE
  set hls := hlu.le.trans hO.1.le; set σExt := clampedStress σ uₗ u_s hls
  set U : ℝ → ℝ := fun x ↦ 2 * twPotential σExt uₗ uᵣ s x
  set y := turningLeft σ uₗ uᵣ s E; set z := turningRight σ uₗ uᵣ u_s s E
  have hT_eq : ODE.quadratureTime U (2 * E) y z = hamPeriod σ uₗ uᵣ u_s s E / 2 := by
    rw [hamPeriod_apply, ODE.quadratureTime_def, intervalIntegral.integral_congr (μ := volume)
      (a := y) (b := z) (g := fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹)
      fun u hu ↦ by
        rw [uIcc_of_le hyz.le] at hu; rw [show U u = 2 * twPotential σ uₗ uᵣ s u from
          hU_eq u (hsub hu), show 2 * E - 2 * twPotential σ uₗ uᵣ s u = 2 * (E - twPotential σ uₗ
            uᵣ s u) by ring]]
    ring
  have hT2_eq : 2 * ODE.quadratureTime U (2 * E) y z = hamPeriod σ uₗ uᵣ u_s s E := by linarith
  have hT_pos := ODE.quadratureTime_pos hyz hU_cont hint_ext hlt_ext
  let u := ODE.asymmPeriodicSol U (2 * E) y z; let w := ODE.asymmPeriodicSolDeriv U (2 * E) y z
  have hu_mem := ODE.asymmPeriodicSol_mem_Icc hyz hU_cont hint_ext hlt_ext
  have hu_deriv : ∀ t, HasDerivAt u (w t) t := fun t ↦
    (ODE.asymmPeriodicSol_hasDerivAt hyz hU_deriv hlt_ext hy_eq hz_eq hQy hQz hQ_cont t).1
  have hdu_eq : deriv u = w := funext fun t ↦ (hu_deriv t).deriv
  refine ⟨u, fun t ↦ by
      have hd2 := (ODE.asymmPeriodicSol_hasDerivAt hyz hU_deriv hlt_ext hy_eq hz_eq hQy hQz
        hQ_cont t).2
      rw [show -twForce σExt uₗ s (u t) = -twForce σ uₗ s (u t) from hQ_eq (u t) (hsub (hu_mem t))]
        at hd2; rw [hdu_eq]; exact ⟨hu_deriv t, by simpa using hd2⟩,
    by simpa [hT2_eq] using ODE.asymmPeriodicSol_periodic hT_pos, fun P hP hper ↦ by
      simpa [hT2_eq] using
        (ODE.asymmPeriodicSol_least_period hyz hU_cont hint_ext hlt_ext hP hper).1,
    ODE.asymmPeriodicSol_zero hyz hU_cont hint_ext hlt_ext, by
      rw [← hT_eq]; exact ODE.asymmPeriodicSol_half hyz hU_cont hint_ext hlt_ext, by
      rw [hdu_eq]; exact ODE.asymmPeriodicSolDeriv_zero hyz hU_cont hint_ext hlt_ext hy_eq hz_eq, by
      rw [hdu_eq, ← hT_eq]
      exact ODE.asymmPeriodicSolDeriv_half hyz hU_cont hint_ext hlt_ext hy_eq hz_eq,
    ODE.asymmPeriodicSol_neg hT_pos, fun t ↦ by
      have he := ODE.asymmPeriodicSol_energy hyz hU_cont hint_ext hlt_ext hy_eq hz_eq t
      change (w t) ^ 2 + U (u t) = 2 * E at he
      rw [← hdu_eq, show U (u t) = 2 * twPotential σ uₗ uᵣ s (u t) from
        hU_eq (u t) (hsub (hu_mem t))] at he; rw [twEnergy_apply]; linarith, hu_mem,
    fun t ht ↦ by
      rw [hdu_eq]
      exact ODE.asymmPeriodicSolDeriv_pos_of_mem_Ioo hyz hU_cont hint_ext hlt_ext (by rwa [hT_eq]),
    fun t ht ↦ by
      rw [hdu_eq]; exact ODE.asymmPeriodicSolDeriv_neg_of_mem_Ioo hyz hU_cont
        hint_ext hlt_ext ⟨by linarith [ht.1, hT_eq], by linarith [ht.2, hT2_eq]⟩⟩

end TurningPointsAndPeriod

/-! ### 3. Period Estimates (Small and Large Energies) -/

section PeriodEstimates

private lemma integrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (h : IntervalIntegrable f volume c d) (hcd : c ≤ d) (hab : a ≤ b) (hac : c ≤ a) (hbd : b ≤ d) :
    IntervalIntegrable f volume a b :=
  h.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcd]; exact Icc_subset_Icc hac hbd)

/-- Exact trigonometric quadrature integral `∫₀ᵃ (√(t (2a - t)))⁻¹ dt = π / 2` for `a > 0`. -/
theorem integral_inv_sqrt_mul_two_mul_sub_eq {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun t ↦ (Real.sqrt (t * (2 * a - t)))⁻¹) volume 0 a ∧
      ∫ t in (0 : ℝ)..a, (Real.sqrt (t * (2 * a - t)))⁻¹ = Real.pi / 2 := by
  have hint2 : IntervalIntegrable (fun s ↦ (Real.sqrt ((2 - s) * s))⁻¹) volume 0 2 := by
    have h := ODE.intervalIntegrable_inv_sqrt_quad_elliptic (c := 1) (a := 2) zero_lt_one
      (by norm_num)
    norm_num at h; exact h.congr fun s _ ↦ by rw [show (2 - s) * s = (2 - s) * (2 + s - 2) by ring]
  have hsym : ∫ s in (1 : ℝ)..2, (Real.sqrt ((2 - s) * s))⁻¹ =
      ∫ t in (0 : ℝ)..1, (Real.sqrt ((2 - t) * t))⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_left (fun s ↦ (Real.sqrt ((2 - s) * s))⁻¹) (2 : ℝ)
      (a := 0) (b := 1)
    simp only [sub_zero, show (2 : ℝ) - 1 = 1 by norm_num] at h
    rw [← h]; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [show 2 - (2 - t) = t by ring, mul_comm]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (integrable_mono_Icc hint2 (by norm_num) zero_le_one le_rfl one_le_two)
    (integrable_mono_Icc hint2 (by norm_num) one_le_two zero_le_one le_rfl)
  simp only [← one_div] at hadd; rw [ODE.integral_inv_sqrt_two_sub_mul_self] at hadd
  simp only [one_div] at hadd; rw [hsym] at hadd
  have hint_unit : ∫ t in (0 : ℝ)..1, (Real.sqrt (t * (2 - t)))⁻¹ = Real.pi / 2 := by
    rw [show (∫ t in (0 : ℝ)..1, (Real.sqrt (t * (2 - t)))⁻¹) =
      ∫ t in (0 : ℝ)..1, (Real.sqrt ((2 - t) * t))⁻¹ from
      intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm]]; linarith
  have hscale : (fun t : ℝ ↦ a⁻¹ * (Real.sqrt ((a⁻¹ * t) * (2 - a⁻¹ * t)))⁻¹) =
      fun t : ℝ ↦ (Real.sqrt (t * (2 * a - t)))⁻¹ := by
    ext t; have : a⁻¹ * t * (2 - a⁻¹ * t) = (a⁻¹) ^ 2 * (t * (2 * a - t)) := by field_simp [ha.ne']
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr ha).le, mul_inv, inv_inv,
      ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  refine ⟨by rw [← hscale]; exact (by simpa [zero_div, div_inv_eq_mul, one_mul] using
    ((integrable_mono_Icc hint2 (by norm_num) zero_le_one le_rfl one_le_two).congr fun t _ ↦ by
      rw [mul_comm (2 - t) t]).comp_mul_left (c := a⁻¹) : IntervalIntegrable
        (fun t ↦ (Real.sqrt ((a⁻¹ * t) * (2 - a⁻¹ * t)))⁻¹) volume 0 a).const_mul a⁻¹, ?_⟩
  rw [← hscale, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ (Real.sqrt (x * (2 - x)))⁻¹) (a := 0) (b := a) (inv_ne_zero ha.ne')
  simp only [mul_zero, inv_mul_cancel₀ ha.ne', hint_unit] at hcomp
  rw [hcomp, smul_eq_mul, inv_inv, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma integral_sub_left_linear {a b c : ℝ} :
    ∫ z in a..b, (z - c) = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub (f := fun x ↦ x) (g := fun _ ↦ c)
    (continuous_id.intervalIntegrable a b) intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma left_elliptic_integral_eq {u₁ uᵣ : ℝ} (h : u₁ < uᵣ) :
    IntervalIntegrable (fun u ↦ (Real.sqrt ((u - u₁) * (2 * (uᵣ - u₁) - (u - u₁))))⁻¹)
      volume u₁ uᵣ ∧
      ∫ u in u₁..uᵣ, (Real.sqrt ((u - u₁) * (2 * (uᵣ - u₁) - (u - u₁))))⁻¹ = Real.pi / 2 := by
  obtain ⟨hint_base, hval_base⟩ := integral_inv_sqrt_mul_two_mul_sub_eq (sub_pos.mpr h)
  exact ⟨by simpa [sub_self, sub_add_cancel] using hint_base.comp_sub_right u₁, by
    simpa [sub_self, hval_base] using intervalIntegral.integral_comp_sub_right
      (fun t ↦ (Real.sqrt (t * (2 * (uᵣ - u₁) - t)))⁻¹) u₁ (a := u₁) (b := uᵣ)⟩

private lemma right_elliptic_integral_eq {uᵣ u₂ : ℝ} (h : uᵣ < u₂) :
    IntervalIntegrable (fun u ↦ (Real.sqrt ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))))⁻¹)
      volume uᵣ u₂ ∧
      ∫ u in uᵣ..u₂, (Real.sqrt ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))))⁻¹ = Real.pi / 2 := by
  obtain ⟨hint_base, hval_base⟩ := integral_inv_sqrt_mul_two_mul_sub_eq (sub_pos.mpr h)
  exact ⟨by simpa [sub_self, show u₂ - (u₂ - uᵣ) = uᵣ by ring] using
      (hint_base.comp_sub_left u₂).symm, by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun t ↦ (Real.sqrt (t * (2 * (u₂ - uᵣ) - t)))⁻¹) u₂ (a := uᵣ) (b := u₂)
    simp only [sub_self] at h1; rw [h1, hval_base]⟩

private lemma mvt_twForce_well_left {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ s a : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ_cont : ContinuousOn σ (Icc uₗ uᵣ))
    (hU_open : IsOpen U) (hU_sub : Icc a uᵣ ⊆ U) (hσ_cd : ContDiffOn ℝ 1 σ U) (hal : uₗ ≤ a)
    {m M : ℝ} (hwell : ∀ u ∈ Icc a uᵣ, m ≤ s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u ≤ M) :
    ∀ z ∈ Icc a uᵣ, m * (uᵣ - z) ≤ σ z - σ uₗ - s ^ 2 * (z - uₗ) ∧
      σ z - σ uₗ - s ^ 2 * (z - uₗ) ≤ M * (uᵣ - z) := fun z hz ↦ by
  rcases eq_or_lt_of_le hz.2 with rfl | hzr
  · have h0 := twForce_right_of_rh hrh; rw [twForce_apply] at h0
    simp [show σ z - σ uₗ - s ^ 2 * (z - uₗ) = 0 by linarith]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (twForce σ uₗ s)
      (fun x ↦ s ^ 2 - deriv σ x) hzr (continuousOn_twForce (hσ_cont.mono (Icc_subset_Icc_left
        (hal.trans hz.1)))) fun x hx ↦ hasDerivAt_twForce (differentiableAt_of_contDiffOn hU_open
          hσ_cd (hU_sub (Icc_subset_Icc_left hz.1 (Ioo_subset_Icc_self hx)))).hasDerivAt
    rw [twForce_right_of_rh hrh, zero_sub] at hslope
    have hw := hwell ξ (Icc_subset_Icc_left hz.1 (Ioo_subset_Icc_self hξ))
    rw [show σ z - σ uₗ - s ^ 2 * (z - uₗ) = (s ^ 2 - deriv σ ξ) * (uᵣ - z) by
      have := (div_eq_iff (sub_ne_zero.mpr hzr.ne')).mp hslope.symm; rw [twForce_apply] at this
      linarith]
    exact ⟨mul_le_mul_of_nonneg_right hw.1 (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr hz.2)⟩

private lemma mvt_twForce_well_right {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s b : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ_cont : ContinuousOn σ (Icc uᵣ u_s))
    (hU_open : IsOpen U) (hU_sub : Icc uᵣ b ⊆ U) (hσ_cd : ContDiffOn ℝ 1 σ U) (hbs : b ≤ u_s)
    {m M : ℝ} (hwell : ∀ u ∈ Icc uᵣ b, m ≤ s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u ≤ M) :
    ∀ z ∈ Icc uᵣ b, m * (z - uᵣ) ≤ twForce σ uₗ s z ∧ twForce σ uₗ s z ≤ M * (z - uᵣ) :=
  fun z hz ↦ by
  rcases eq_or_lt_of_le hz.1 with rfl | hrz
  · simp [twForce_right_of_rh hrh]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (twForce σ uₗ s)
      (fun x ↦ s ^ 2 - deriv σ x) hrz (continuousOn_twForce (hσ_cont.mono (Icc_subset_Icc_right
        (hz.2.trans hbs)))) fun x hx ↦ hasDerivAt_twForce (differentiableAt_of_contDiffOn hU_open
          hσ_cd (hU_sub (Icc_subset_Icc_right hz.2 (Ioo_subset_Icc_self hx)))).hasDerivAt
    rw [twForce_right_of_rh hrh, sub_zero] at hslope
    have hw := hwell ξ (Icc_subset_Icc_right hz.2 (Ioo_subset_Icc_self hξ))
    rw [show twForce σ uₗ s z = (s ^ 2 - deriv σ ξ) * (z - uᵣ) by
      linarith [(div_eq_iff (sub_ne_zero.mpr hrz.ne')).mp hslope.symm]]
    exact ⟨mul_le_mul_of_nonneg_right hw.1 (sub_nonneg.mpr hz.1),
      mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr hz.1)⟩

private lemma twPotential_sub_right_integral {σ : ℝ → ℝ} {uₗ uᵣ u_s s u₂ u E : ℝ}
    (hσR : ContinuousOn σ (Icc uᵣ u_s)) (hu₂_mem : u₂ ∈ Icc uᵣ u_s)
    (hΦu₂ : twPotential σ uₗ uᵣ s u₂ = E) (hu : u ∈ Ioo uᵣ u₂) :
    E - twPotential σ uₗ uᵣ s u = ∫ z in u..u₂, twForce σ uₗ s z := by
  linarith [hΦu₂, twPotential_sub_eq_of_continuousOn (uₗ := uₗ) (u₁ := u) (u₂ := u₂) (s := s)
    (hσR.mono (by rw [uIcc_of_le hu.1.le]; exact Icc_subset_Icc_right (hu.2.le.trans hu₂_mem.2)))
    (hσR.mono (by rw [uIcc_of_le hu.2.le]; exact Icc_subset_Icc hu.1.le hu₂_mem.2))]

private lemma twPotential_diff_left_linear_aux {σ : ℝ → ℝ} {uₗ uᵣ s u₁ u m M E : ℝ} {g : ℝ → ℝ}
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hu₁_mem : u₁ ∈ Icc uₗ uᵣ)
    (hΦu₁ : twPotential σ uₗ uᵣ s u₁ = E) (hu : u ∈ Ioo u₁ uᵣ)
    (hint_lin : IntervalIntegrable g volume u₁ u)
    (hsec : ∀ z ∈ Icc u₁ u, m * g z ≤ σ z - σ uₗ - s ^ 2 * (z - uₗ) ∧
      σ z - σ uₗ - s ^ 2 * (z - uₗ) ≤ M * g z) :
    m * (2 * ∫ z in u₁..u, g z) ≤ 2 * (E - twPotential σ uₗ uᵣ s u) ∧
      2 * (E - twPotential σ uₗ uᵣ s u) ≤ M * (2 * ∫ z in u₁..u, g z) := by
  have hsub := twPotential_sub_eq_of_continuousOn (uₗ := uₗ) (u₁ := u₁) (u₂ := u) (s := s)
    (hσ.mono (by rw [uIcc_comm, uIcc_of_le hu₁_mem.2]; exact Icc_subset_Icc_left hu₁_mem.1))
    (hσ.mono (by rw [uIcc_of_le hu.1.le]; exact Icc_subset_Icc hu₁_mem.1 hu.2.le))
  have hneg : ∫ z in u₁..u, (σ z - σ uₗ - s ^ 2 * (z - uₗ)) = -(∫ z in u₁..u, twForce σ uₗ s z) :=
    by rw [← intervalIntegral.integral_neg]; simp [twForce_apply]
  have hint_g : IntervalIntegrable (fun z ↦ σ z - σ uₗ - s ^ 2 * (z - uₗ)) volume u₁ u :=
    (((hσ.mono (by rw [uIcc_of_le hu.1.le]; exact Icc_subset_Icc hu₁_mem.1 hu.2.le)).sub
      continuousOn_const).sub (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).intervalIntegrable
  refine ⟨by
    have h := intervalIntegral.integral_mono_on hu.1.le (hint_lin.const_mul m) hint_g
      fun z hz ↦ (hsec z hz).1
    rw [intervalIntegral.integral_const_mul] at h; linarith, by
    have h := intervalIntegral.integral_mono_on hu.1.le hint_g (hint_lin.const_mul M)
      fun z hz ↦ (hsec z hz).2
    rw [intervalIntegral.integral_const_mul] at h; linarith⟩

private lemma twPotential_diff_left_right_well {σ : ℝ → ℝ} {uₗ uᵣ s u₁ u m M E : ℝ}
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hu₁_mem : u₁ ∈ Icc uₗ uᵣ)
    (hΦu₁ : twPotential σ uₗ uᵣ s u₁ = E) (hu : u ∈ Ioo u₁ uᵣ)
    (hsec : ∀ z ∈ Icc u₁ u, m * (uᵣ - z) ≤ σ z - σ uₗ - s ^ 2 * (z - uₗ) ∧
      σ z - σ uₗ - s ^ 2 * (z - uₗ) ≤ M * (uᵣ - z)) :
    m * ((u - u₁) * (2 * (uᵣ - u₁) - (u - u₁))) ≤ 2 * (E - twPotential σ uₗ uᵣ s u) ∧
      2 * (E - twPotential σ uₗ uᵣ s u) ≤ M * ((u - u₁) * (2 * (uᵣ - u₁) - (u - u₁))) := by
  have h := twPotential_diff_left_linear_aux hσ hu₁_mem hΦu₁ hu
    ((continuous_const.sub continuous_id).intervalIntegrable u₁ u) hsec
  dsimp only [Pi.sub_apply, id_eq] at h
  rw [intervalIntegral.integral_sub (f := fun _ ↦ uᵣ) (g := fun x ↦ x) intervalIntegrable_const
    (continuous_id.intervalIntegrable u₁ u), intervalIntegral.integral_const, integral_id,
    smul_eq_mul] at h
  rwa [show 2 * ((u - u₁) * uᵣ - (u ^ 2 - u₁ ^ 2) / 2) =
    (u - u₁) * (2 * (uᵣ - u₁) - (u - u₁)) by ring] at h

private lemma twPotential_diff_left_of_secant {σ : ℝ → ℝ} {uₗ uᵣ s u₁ u m M E : ℝ}
    (hσ : ContinuousOn σ (Icc uₗ uᵣ)) (hu₁_mem : u₁ ∈ Icc uₗ uᵣ)
    (hΦu₁ : twPotential σ uₗ uᵣ s u₁ = E) (hu : u ∈ Ioo u₁ uᵣ)
    (hsec : ∀ z ∈ Icc u₁ u, m * (z - uₗ) ≤ σ z - σ uₗ - s ^ 2 * (z - uₗ) ∧
      σ z - σ uₗ - s ^ 2 * (z - uₗ) ≤ M * (z - uₗ)) :
    m * ((u - uₗ) ^ 2 - (u₁ - uₗ) ^ 2) ≤ 2 * (E - twPotential σ uₗ uᵣ s u) ∧
      2 * (E - twPotential σ uₗ uᵣ s u) ≤ M * ((u - uₗ) ^ 2 - (u₁ - uₗ) ^ 2) := by
  have h := twPotential_diff_left_linear_aux hσ hu₁_mem hΦu₁ hu
    ((continuous_id.sub continuous_const).intervalIntegrable u₁ u) hsec
  dsimp only [Pi.sub_apply, id_eq] at h; rw [integral_sub_left_linear] at h
  rwa [show 2 * (((u - uₗ) ^ 2 - (u₁ - uₗ) ^ 2) / 2) = (u - uₗ) ^ 2 - (u₁ - uₗ) ^ 2 by ring] at h

private lemma twPotential_diff_right_lo {σ : ℝ → ℝ} {uₗ uᵣ u_s s u₂ u m E : ℝ}
    (hσR : ContinuousOn σ (Icc uᵣ u_s)) (hu₂_mem : u₂ ∈ Icc uᵣ u_s)
    (hΦu₂ : twPotential σ uₗ uᵣ s u₂ = E) (hu : u ∈ Ioo uᵣ u₂)
    (hsec : ∀ z ∈ Icc u u₂, m * (z - uᵣ) ≤ twForce σ uₗ s z) :
    m * ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))) ≤ 2 * (E - twPotential σ uₗ uᵣ s u) := by
  have hlo := intervalIntegral.integral_mono_on hu.2.le
    (((continuous_id.sub continuous_const).intervalIntegrable u u₂).const_mul m)
    ((continuousOn_twForce (hσR.mono (by
      rw [uIcc_of_le hu.2.le]; exact Icc_subset_Icc hu.1.le hu₂_mem.2))).intervalIntegrable
      (μ := volume)) (fun z hz ↦ hsec z hz)
  dsimp only [Pi.sub_apply, id_eq] at hlo
  rw [intervalIntegral.integral_const_mul, integral_sub_left_linear,
    ← twPotential_sub_right_integral hσR hu₂_mem hΦu₂ hu,
    show (u₂ - uᵣ) ^ 2 - (u - uᵣ) ^ 2 = (u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u)) by ring] at hlo
  linarith

private lemma twPotential_diff_right_of_secant {σ : ℝ → ℝ} {uₗ uᵣ u_s s u₂ u m M E : ℝ}
    (hσR : ContinuousOn σ (Icc uᵣ u_s)) (hu₂_mem : u₂ ∈ Icc uᵣ u_s)
    (hΦu₂ : twPotential σ uₗ uᵣ s u₂ = E) (hu : u ∈ Ioo uᵣ u₂)
    (hsec : ∀ z ∈ Icc u u₂, m * (z - uᵣ) ≤ twForce σ uₗ s z ∧ twForce σ uₗ s z ≤ M * (z - uᵣ)) :
    m * ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))) ≤ 2 * (E - twPotential σ uₗ uᵣ s u) ∧
      2 * (E - twPotential σ uₗ uᵣ s u) ≤ M * ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))) := by
  refine ⟨twPotential_diff_right_lo hσR hu₂_mem hΦu₂ hu fun z hz ↦ (hsec z hz).1, ?_⟩
  have hhi := intervalIntegral.integral_mono_on hu.2.le
    ((continuousOn_twForce (hσR.mono (by
      rw [uIcc_of_le hu.2.le]; exact Icc_subset_Icc hu.1.le hu₂_mem.2))).intervalIntegrable
      (μ := volume))
    (((continuous_id.sub continuous_const).intervalIntegrable u u₂).const_mul M)
    (fun z hz ↦ (hsec z hz).2)
  dsimp only [Pi.sub_apply, id_eq] at hhi
  rw [intervalIntegral.integral_const_mul, integral_sub_left_linear,
    ← twPotential_sub_right_integral hσR hu₂_mem hΦu₂ hu,
    show (u₂ - uᵣ) ^ 2 - (u - uᵣ) ^ 2 = (u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u)) by ring] at hhi
  linarith

/-- Small-energy left-half period bounds on `[u₁(E), uᵣ]`. -/
theorem small_energy_left_integral_bounds {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ s α m M E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uₗ uᵣ)) (hU_open : IsOpen U)
    (hU_sub : Icc (uᵣ - α) uᵣ ⊆ U) (hσ_cd : ContDiffOn ℝ 1 σ U)
    (hα_pos : 0 < α) (hα_lo : uₗ ≤ uᵣ - α) (hm : 0 < m)
    (hwell : ∀ u ∈ Icc (uᵣ - α) uᵣ, m ≤ s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u ≤ M)
    (hE : E ∈ Ioc 0 (twPotential σ uₗ uᵣ s (uᵣ - α))) :
    (Real.sqrt M)⁻¹ * (Real.pi / 2) ≤ ∫ u in (turningLeft σ uₗ uᵣ s E)..uᵣ,
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ∧
      ∫ u in (turningLeft σ uₗ uᵣ s E)..uᵣ,
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤ (Real.sqrt m)⁻¹ * (Real.pi / 2) := by
  have hM : 0 < M := hm.trans_le ((hwell uᵣ ⟨by linarith, le_rfl⟩).1.trans
    (hwell uᵣ ⟨by linarith, le_rfl⟩).2)
  set u₁ := turningLeft σ uₗ uᵣ s E
  have hE_le : E ≤ potentialMaxEnergy σ uₗ uᵣ s := hE.2.trans ((strictAntiOn_twPotential_left hlu
    hsE hσ_cont).antitoneOn (left_mem_Icc.mpr hlu.le) ⟨hα_lo, by linarith⟩ hα_lo)
  have hu₁ := turningLeft_mem hlu hsE hσ_cont ⟨hE.1.le, hE_le⟩
  have hΦu₁ := twPotential_turningLeft hlu hsE hσ_cont ⟨hE.1.le, hE_le⟩
  have hu₁_ge : uᵣ - α ≤ u₁ := by
    by_contra hlt; push Not at hlt; linarith [hE.2, hΦu₁,
      strictAntiOn_twPotential_left hlu hsE hσ_cont hu₁ ⟨hα_lo, by linarith⟩ hlt]
  have hu₁_lt : u₁ < uᵣ := lt_of_le_of_ne hu₁.2 fun heq ↦ by
    have hΦ := hΦu₁; change twPotential σ uₗ uᵣ s u₁ = E at hΦ; rw [heq, twPotential_right] at hΦ
    exact hE.1.ne hΦ
  obtain ⟨hint_q, hval_q⟩ := left_elliptic_integral_eq hu₁_lt
  have hsnd := inv_sqrt_twPotential_sandwich hu₁_lt ((continuous_twPotential_of_continuousOn
      (uₗ := uₗ) (s := s) (convex_Icc uₗ uᵣ) (right_mem_Icc.mpr hlu.le) hσ_cont).mono
      (Icc_subset_Icc_left hu₁.1))
    (fun u hu ↦ by
      rw [← hΦu₁]; exact strictAntiOn_twPotential_left hlu hsE hσ_cont hu₁
        ⟨hu₁.1.trans hu.1.le, hu.2.le⟩ hu.1)
    (fun u hu ↦ mul_pos (sub_pos.mpr hu.1) (by linarith [hu.1, hu.2])) hint_q hm hM
    fun u hu ↦ twPotential_diff_left_right_well hσ_cont hu₁ hΦu₁ hu fun z hz ↦
      mvt_twForce_well_left hrh hσ_cont hU_open hU_sub hσ_cd hα_lo hwell z
        ⟨hu₁_ge.trans hz.1, hz.2.trans hu.2.le⟩
  rw [hval_q] at hsnd; exact ⟨hsnd.2.1, hsnd.2.2⟩

/-- Small-energy right-half period bounds on `[uᵣ, u₂(E)]`. -/
theorem small_energy_right_integral_bounds {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s β m M E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uᵣ u_s)) (hU_open : IsOpen U)
    (hU_sub : Icc uᵣ (uᵣ + β) ⊆ U) (hσ_cd : ContDiffOn ℝ 1 σ U)
    (hβ_pos : 0 < β) (hβ_hi : uᵣ + β ≤ u_s) (hm : 0 < m)
    (hwell : ∀ u ∈ Icc uᵣ (uᵣ + β), m ≤ s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u ≤ M)
    (hE : E ∈ Ioc 0 (twPotential σ uₗ uᵣ s (uᵣ + β))) :
    (Real.sqrt M)⁻¹ * (Real.pi / 2) ≤ ∫ u in uᵣ..(turningRight σ uₗ uᵣ u_s s E),
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ∧
      ∫ u in uᵣ..(turningRight σ uₗ uᵣ u_s s E),
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤ (Real.sqrt m)⁻¹ * (Real.pi / 2) := by
  have hM : 0 < M := hm.trans_le ((hwell uᵣ ⟨le_rfl, by linarith⟩).1.trans
    (hwell uᵣ ⟨le_rfl, by linarith⟩).2)
  set u₂ := turningRight σ uₗ uᵣ u_s s E
  have hE_le : E ≤ potentialMaxEnergy σ uₗ uᵣ s := by
    have hle := (strictMonoOn_twPotential_right hO hrh hσ_cont).monotoneOn
      ⟨by linarith, hβ_hi⟩ (right_mem_Icc.mpr hO.1.le) hβ_hi
    simpa [potentialMaxEnergy_apply, hO.2.1] using hE.2.trans hle
  have hu₂ := turningRight_mem hO hrh hσ_cont ⟨hE.1.le, hE_le⟩
  have hΦu₂ := twPotential_turningRight hO hrh hσ_cont ⟨hE.1.le, hE_le⟩
  have hu₂_le : u₂ ≤ uᵣ + β := by
    by_contra hlt; push Not at hlt; linarith [hE.2, hΦu₂,
      strictMonoOn_twPotential_right hO hrh hσ_cont ⟨by linarith, hβ_hi⟩ hu₂ hlt]
  have hu₂_gt : uᵣ < u₂ := lt_of_le_of_ne hu₂.1 fun heq ↦ by
    have hΦ := hΦu₂; change twPotential σ uₗ uᵣ s u₂ = E at hΦ
    rw [← heq, twPotential_right] at hΦ; exact hE.1.ne hΦ
  obtain ⟨hint_q, hval_q⟩ := right_elliptic_integral_eq hu₂_gt
  have hsnd := inv_sqrt_twPotential_sandwich hu₂_gt ((continuous_twPotential_of_continuousOn
      (uₗ := uₗ) (s := s) (convex_Icc uᵣ u_s) (left_mem_Icc.mpr hO.1.le) hσ_cont).mono
      (Icc_subset_Icc_right hu₂.2))
    (fun u hu ↦ by
      rw [← hΦu₂]; exact strictMonoOn_twPotential_right hO hrh hσ_cont
        ⟨hu.1.le, hu.2.le.trans hu₂.2⟩ hu₂ hu.2)
    (fun u hu ↦ mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1, hu.2])) hint_q hm hM
    fun u hu ↦ twPotential_diff_right_of_secant hσ_cont hu₂ hΦu₂ hu fun z hz ↦
      mvt_twForce_well_right hrh hσ_cont hU_open hU_sub hσ_cd hβ_hi hwell z
        ⟨hu.1.le.trans hz.1, hz.2.trans hu₂_le⟩
  rw [hval_q] at hsnd; exact ⟨hsnd.2.1, hsnd.2.2⟩

/-- Combined small-energy period bounds `2 π / √M ≤ T(E) ≤ 2 π / √m` for `E ∈ (0, E_m]`. -/
theorem hamPeriod_small_energy_bounds {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s α β E_m m M E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hσ_cd : ContDiffOn ℝ 1 σ U)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m) (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m)
    (hEm_max : E_m < potentialMaxEnergy σ uₗ uᵣ s) (hm : 0 < m)
    (hwell : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m ≤ s ^ 2 - deriv σ u ∧ s ^ 2 - deriv σ u ≤ M)
    (hE : E ∈ Ioc 0 E_m) :
    2 * Real.pi / Real.sqrt M ≤ hamPeriod σ uₗ uᵣ u_s s E ∧
      hamPeriod σ uₗ uᵣ u_s s E ≤ 2 * Real.pi / Real.sqrt m := by
  have hσ_cont : ContinuousOn σ (Icc uₗ u_s) := hσ_cd.continuousOn.mono hU_sub
  have hσL := hσ_cont.mono (Icc_subset_Icc_right hO.1.le)
  have hσR := hσ_cont.mono (Icc_subset_Icc_left hlu.le)
  have hE_oo : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s) := ⟨hE.1, hE.2.trans_lt hEm_max⟩
  have hint := intervalIntegrable_inv_sqrt_two_turning hlu hsE hO hrh hσ_cont hE_oo
  have hu₁ := turningLeft_mem hlu hsE hσL (Ioo_subset_Icc_self hE_oo)
  have hu₂ := turningRight_mem hO hrh hσR (Ioo_subset_Icc_self hE_oo)
  have hL := small_energy_left_integral_bounds hlu hsE hrh hσL hU_open
    (fun u hu ↦ hU_sub ⟨hα_lo.trans hu.1, hu.2.trans hO.1.le⟩) hσ_cd hα_pos hα_lo hm
    (fun u hu ↦ hwell u ⟨hu.1, hu.2.trans (by linarith)⟩) (by rwa [hΦα])
  have hR := small_energy_right_integral_bounds hO hrh hσR hU_open
    (fun u hu ↦ hU_sub ⟨hlu.le.trans hu.1, hu.2.trans hβ_hi⟩) hσ_cd hβ_pos hβ_hi hm
    (fun u hu ↦ hwell u ⟨by linarith [hu.1], hu.2⟩) (by rwa [hΦβ])
  rw [hamPeriod_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (integrable_mono_Icc hint (hu₁.2.trans hu₂.1) hu₁.2 le_rfl hu₂.1)
    (integrable_mono_Icc hint (hu₁.2.trans hu₂.1) hu₂.1 hu₁.2 le_rfl),
    div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨by linarith [hL.1, hR.1], by linarith [hL.2, hR.2]⟩

private lemma turningLeft_le_sub_of_ge {σ : ℝ → ℝ} {uₗ uᵣ s α E_m E : ℝ} (hlu : uₗ < uᵣ)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hσL : ContinuousOn σ (Icc uₗ uᵣ))
    (hα_lo : uₗ ≤ uᵣ - α) (hα_pos : 0 < α) (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m)
    (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) (hEm : E_m ≤ E) :
    turningLeft σ uₗ uᵣ s E ≤ uᵣ - α := by
  by_contra hlt; push Not at hlt
  have hΦ := strictAntiOn_twPotential_left hlu hsE hσL ⟨hα_lo, by linarith⟩
    (turningLeft_mem hlu hsE hσL hE) hlt
  rw [hΦα, twPotential_turningLeft hlu hsE hσL hE] at hΦ; linarith

private lemma add_le_turningRight_of_ge {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s β E_m E : ℝ}
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσR : ContinuousOn σ (Icc uᵣ u_s)) (hβ_hi : uᵣ + β ≤ u_s) (hβ_pos : 0 < β)
    (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m)
    (hE : E ∈ Icc 0 (potentialMaxEnergy σ uₗ uᵣ s)) (hEm : E_m ≤ E) :
    uᵣ + β ≤ turningRight σ uₗ uᵣ u_s s E := by
  by_contra hlt; push Not at hlt
  have hΦ := strictMonoOn_twPotential_right hO hrh hσR
    (turningRight_mem hO hrh hσR hE) ⟨by linarith, hβ_hi⟩ hlt
  rw [hΦβ, twPotential_turningRight hO hrh hσR hE] at hΦ; linarith

/-- Splitting `T(E)` across `[u₁(E), uᵣ - α]`, `[uᵣ - α, uᵣ + β]`, and `[uᵣ + β, u₂(E)]`. -/
theorem hamPeriod_eq_two_mul_split {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s α β E_m E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uₗ u_s)) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s) (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m)
    (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m) (hEm_pos : 0 < E_m)
    (hE : E ∈ Ico E_m (potentialMaxEnergy σ uₗ uᵣ s)) :
    hamPeriod σ uₗ uᵣ u_s s E = 2 * ((∫ u in (turningLeft σ uₗ uᵣ s E)..(uᵣ - α),
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹) +
      (∫ u in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹) +
      (∫ u in (uᵣ + β)..(turningRight σ uₗ uᵣ u_s s E),
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹)) := by
  have hE_oo : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s) := ⟨hEm_pos.trans_le hE.1, hE.2⟩
  have hint := intervalIntegrable_inv_sqrt_two_turning hlu hsE hO hrh hσ_cont hE_oo
  have hu₁ := turningLeft_le_sub_of_ge hlu hsE (hσ_cont.mono (Icc_subset_Icc_right hO.1.le))
    hα_lo hα_pos hΦα (Ioo_subset_Icc_self hE_oo) hE.1
  have hu₂ := add_le_turningRight_of_ge hO hrh (hσ_cont.mono (Icc_subset_Icc_left hlu.le))
    hβ_hi hβ_pos hΦβ (Ioo_subset_Icc_self hE_oo) hE.1
  have hfull := hu₁.trans ((by linarith : uᵣ - α ≤ uᵣ + β).trans hu₂)
  have h1 := integrable_mono_Icc hint hfull hu₁ le_rfl ((by linarith : uᵣ - α ≤ uᵣ + β).trans hu₂)
  have h2 := integrable_mono_Icc hint hfull (by linarith : uᵣ - α ≤ uᵣ + β) hu₁ hu₂
  rw [hamPeriod_apply, ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2)
    (integrable_mono_Icc hint hfull hu₂ (hu₁.trans (by linarith)) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Repaired middle-integral bounds on `[uᵣ - α, uᵣ + β]` with exact interval length `α + β`. -/
theorem middle_integral_bounds {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s α β E_m E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uₗ u_s)) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s) (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m)
    (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m) (hEm_pos : 0 < E_m)
    (hE : E ∈ Ico E_m (potentialMaxEnergy σ uₗ uᵣ s)) :
    (α + β) / Real.sqrt (2 * E) <
        ∫ u in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ∧
      (E_m < E → ∫ u in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ <
        (α + β) / Real.sqrt (2 * (E - E_m))) := by
  have hE_oo : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s) := ⟨hEm_pos.trans_le hE.1, hE.2⟩
  have hint := intervalIntegrable_inv_sqrt_two_turning hlu hsE hO hrh hσ_cont hE_oo
  have hu₁ := turningLeft_le_sub_of_ge hlu hsE (hσ_cont.mono (Icc_subset_Icc_right hO.1.le))
    hα_lo hα_pos hΦα (Ioo_subset_Icc_self hE_oo) hE.1
  have hu₂ := add_le_turningRight_of_ge hO hrh (hσ_cont.mono (Icc_subset_Icc_left hlu.le))
    hβ_hi hβ_pos hΦβ (Ioo_subset_Icc_self hE_oo) hE.1
  have hint_mid := integrable_mono_Icc hint (hu₁.trans ((by linarith : uᵣ - α ≤ uᵣ + β).trans
    hu₂)) (by linarith : uᵣ - α ≤ uᵣ + β) hu₁ hu₂
  have hint_L := integrable_mono_Icc hint_mid (by linarith) (by linarith : uᵣ - α ≤ uᵣ) le_rfl
    (by linarith)
  have hint_R := integrable_mono_Icc hint_mid (by linarith) (by linarith : uᵣ ≤ uᵣ + β)
    (by linarith) le_rfl
  have hlo_wing : ∀ {a b : ℝ}, a < b → a ∈ Icc (uᵣ - α) uᵣ → b ∈ Icc uᵣ (uᵣ + β) →
      (a = uᵣ - α ∧ b = uᵣ) ∨ (a = uᵣ ∧ b = uᵣ + β) →
      IntervalIntegrable (fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹) volume a b →
      (b - a) / Real.sqrt (2 * E) <
        ∫ u in a..b, (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ := by
    intro a b hab ha hb hcase hint_ab
    rw [← show ∫ _ in a..b, (Real.sqrt (2 * E))⁻¹ = (b - a) / Real.sqrt (2 * E) by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm]]
    refine integral_lt_of_lt_on_Ioo hab intervalIntegrable_const hint_ab fun u hu ↦ ?_
    have hΦ_pos : 0 < twPotential σ uₗ uᵣ s u := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ_cont
          ⟨hα_lo.trans hu.1.le, hu.2.le.trans hO.1.le⟩ hu.2.ne
      · exact twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ_cont
          ⟨hlu.le.trans hu.1.le, hu.2.le.trans hβ_hi⟩ hu.1.ne'
    have hΦ_lt := (twPotential_lt_of_mem_Ioo_well hlu hsE hO hrh hσ_cont hα_lo hβ_hi hΦα hΦβ
      ⟨ha.1.trans_lt hu.1, hu.2.trans_le hb.2⟩).trans_le hE.1
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr hΦ_lt)))
      (Real.sqrt_lt_sqrt (mul_pos two_pos (sub_pos.mpr hΦ_lt)).le (by linarith))
  have hlo_L := hlo_wing (by linarith) ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩
    (.inl ⟨rfl, rfl⟩) hint_L
  have hlo_R := hlo_wing (by linarith) ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩
    (.inr ⟨rfl, rfl⟩) hint_R
  rw [sub_sub_cancel] at hlo_L; rw [add_sub_cancel_left] at hlo_R
  refine ⟨by rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R, add_div]
             linarith, fun hEm_lt ↦ ?_⟩
  rw [← show ∫ _ in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - E_m)))⁻¹ =
    (α + β) / Real.sqrt (2 * (E - E_m)) by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]; ring]
  refine integral_lt_of_lt_on_Ioo (by linarith) hint_mid intervalIntegrable_const fun u hu ↦ ?_
  have hΦ_lt := twPotential_lt_of_mem_Ioo_well hlu hsE hO hrh hσ_cont hα_lo hβ_hi hΦα hΦβ hu
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr hEm_lt)))
    (Real.sqrt_lt_sqrt (mul_pos two_pos (sub_pos.mpr hEm_lt)).le (by linarith))

/-- Large-energy left-wing integral bounds on `[u₁(E), uᵣ - α]` for `E ∈ (E_m, E_max)`. -/
theorem large_energy_left_integral_bounds {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s α E_m η H E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uₗ u_s)) (hα_lo : uₗ < uᵣ - α) (hα_hi : uᵣ - α < uᵣ)
    (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m) (hη : 0 < η) (hηH : η ≤ H)
    (hsec : ∀ u ∈ Ioc uₗ (uᵣ - α), η * (u - uₗ) ≤ σ u - σ uₗ - s ^ 2 * (u - uₗ) ∧
      σ u - σ uₗ - s ^ 2 * (u - uₗ) ≤ H * (u - uₗ))
    (hE : E ∈ Ioo E_m (potentialMaxEnergy σ uₗ uᵣ s)) :
    let u₁ := turningLeft σ uₗ uᵣ s E; let ρ := 2 * (u₁ - uₗ)
    IntervalIntegrable (fun t ↦ (Real.sqrt (t * (t + ρ)))⁻¹) volume 0 (uᵣ - α - u₁) ∧
      (Real.sqrt H)⁻¹ * ∫ t in (0 : ℝ)..(uᵣ - α - u₁), (Real.sqrt (t * (t + ρ)))⁻¹ ≤
          ∫ u in u₁..(uᵣ - α), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ∧
      ∫ u in u₁..(uᵣ - α), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤
          (Real.sqrt η)⁻¹ * ∫ t in (0 : ℝ)..(uᵣ - α - u₁), (Real.sqrt (t * (t + ρ)))⁻¹ ∧
      (Real.sqrt H)⁻¹ * (Real.log (uᵣ - α - uₗ) - Real.log (u₁ - uₗ)) ≤
          ∫ u in u₁..(uᵣ - α), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ := by
  dsimp only; have hσL := hσ_cont.mono (Icc_subset_Icc_right hO.1.le)
  have hEm_pos : 0 < E_m := by
    rw [← hΦα]; exact twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ_cont
      ⟨hα_lo.le, hα_hi.le.trans hO.1.le⟩ hα_hi.ne
  have hE_oo : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s) := ⟨hEm_pos.trans hE.1, hE.2⟩
  set u₁ := turningLeft σ uₗ uᵣ s E; set ρ := 2 * (u₁ - uₗ)
  have hu₁ := turningLeft_mem_Ioo hlu hsE hσL hE_oo
  have hΦu₁ := twPotential_turningLeft hlu hsE hσL (Ioo_subset_Icc_self hE_oo)
  have hu₁_lt : u₁ < uᵣ - α := by
    by_contra hle; push Not at hle
    have hΦ := (strictAntiOn_twPotential_left hlu hsE hσL).antitoneOn ⟨hα_lo.le, hα_hi.le⟩
      (Ioo_subset_Icc_self hu₁) hle
    rw [hΦα, hΦu₁] at hΦ; exact hE.1.not_ge hΦ
  have hH : 0 < H := hη.trans_le hηH
  have hpot : ∀ u ∈ Ioo u₁ (uᵣ - α), η * ((u - u₁) * ((u - u₁) + ρ)) ≤
      2 * (E - twPotential σ uₗ uᵣ s u) ∧ 2 * (E - twPotential σ uₗ uᵣ s u) ≤
      H * ((u - u₁) * ((u - u₁) + ρ)) := fun u hu ↦ by
    have h := twPotential_diff_left_of_secant hσL (Ioo_subset_Icc_self hu₁) hΦu₁
      ⟨hu.1, hu.2.trans hα_hi⟩ fun z hz ↦ hsec z ⟨hu₁.1.trans_le hz.1, hz.2.trans hu.2.le⟩
    rwa [show (u - uₗ) ^ 2 - (u₁ - uₗ) ^ 2 = (u - u₁) * ((u - u₁) + ρ) by dsimp [ρ]; ring] at h
  have hint_F : IntervalIntegrable (fun t ↦ (Real.sqrt (t * (t + ρ)))⁻¹)
      volume 0 (uᵣ - α - u₁) := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := uᵣ - α - u₁)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul (Real.sqrt ρ)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hu₁_lt.le)] at hr ⊢
    refine hr.mono' ((continuous_id.mul (continuous_id.add
      continuous_const)).sqrt.measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (t * (t + ρ)))⁻¹ ≤ (Real.sqrt t * Real.sqrt ρ)⁻¹ := inv_anti₀ (mul_pos
          (Real.sqrt_pos.mpr ht.1) (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr hu₁.1)))) (by
            rw [← Real.sqrt_mul ht.1.le]
            exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [ht.1]) ht.1.le))
      _ = (Real.sqrt ρ)⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
          simp only [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]; ring
  have hΦ_oo : ∀ u ∈ Ioo u₁ (uᵣ - α), twPotential σ uₗ uᵣ s u < E := fun u hu ↦
    twPotential_lt_of_mem_Ioo_turning hlu hsE hO hrh hσ_cont hE_oo ⟨hu.1, hu.2.trans (hα_hi.trans
      (turningRight_mem_Ioo hO hrh (hσ_cont.mono (Icc_subset_Icc_left hlu.le)) hE_oo).1)⟩
  obtain ⟨hint_left, hle_1, hle_2⟩ := inv_sqrt_twPotential_sandwich hu₁_lt
    ((continuous_twPotential_of_continuousOn (uₗ := uₗ) (s := s) (convex_Icc uₗ u_s)
      ⟨hlu.le, hO.1.le⟩ hσ_cont).mono (Icc_subset_Icc hu₁.1.le (hα_hi.le.trans hO.1.le)))
    hΦ_oo (fun u hu ↦ mul_pos (sub_pos.mpr hu.1) (by dsimp [ρ]; linarith [hu.1, hu₁.1]))
    (by simpa [sub_self, sub_add_cancel] using hint_F.comp_sub_right u₁) hη hH hpot
  rw [show ∫ u in u₁..(uᵣ - α), (Real.sqrt ((u - u₁) * ((u - u₁) + ρ)))⁻¹ =
      ∫ t in (0 : ℝ)..(uᵣ - α - u₁), (Real.sqrt (t * (t + ρ)))⁻¹ by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun t ↦ (Real.sqrt (t * (t + ρ)))⁻¹) u₁ (a := u₁) (b := uᵣ - α)] at hle_1 hle_2
  refine ⟨hint_F, hle_1, hle_2, ?_⟩
  rw [← show ∫ u in u₁..(uᵣ - α), (u - uₗ)⁻¹ = Real.log (uᵣ - α - uₗ) - Real.log (u₁ - uₗ) by
      rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x⁻¹) uₗ (a := u₁) (b := uᵣ - α),
        integral_inv_of_pos (sub_pos.mpr hu₁.1) (sub_pos.mpr hα_lo),
        Real.log_div (sub_pos.mpr hα_lo).ne' (sub_pos.mpr hu₁.1).ne'],
    ← intervalIntegral.integral_const_mul]
  refine integral_le_of_le_on_Ioo hu₁_lt.le ((ContinuousOn.inv₀
    (continuousOn_id.sub continuousOn_const) fun u hu ↦ by
      rw [uIcc_of_le hu₁_lt.le] at hu; exact ne_of_gt (by dsimp; linarith [hu.1, hu₁.1])
      ).intervalIntegrable.const_mul (Real.sqrt H)⁻¹) hint_left fun u hu ↦ ?_
  calc (Real.sqrt H)⁻¹ * (u - uₗ)⁻¹ = (Real.sqrt H * (u - uₗ))⁻¹ := by rw [mul_inv]
    _ ≤ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ := inv_anti₀
        (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr (hΦ_oo u hu)))) (by
          rw [← Real.sqrt_sq (by linarith [hu.1, hu₁.1] : 0 ≤ u - uₗ), ← Real.sqrt_mul hH.le]
          exact Real.sqrt_le_sqrt ((hpot u hu).2.trans (mul_le_mul_of_nonneg_left
            (by dsimp [ρ]; nlinarith [sub_pos.mpr hu₁.1]) hH.le)))

/-- Right-wing finite-integral upper bound on `[uᵣ, u₂(E)]` for any `E ∈ (0, E_max)`. -/
theorem large_energy_right_integral_le {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s m E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hσ_cont : ContinuousOn σ (Icc uₗ u_s)) (hm : 0 < m)
    (hsec : ∀ u ∈ Ioc uᵣ (turningRight σ uₗ uᵣ u_s s E),
      σ u - σ uᵣ - s ^ 2 * (u - uᵣ) ≤ -m * (u - uᵣ))
    (hE : E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s)) :
    ∫ u in uᵣ..(turningRight σ uₗ uᵣ u_s s E),
        (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤ (Real.sqrt m)⁻¹ * (Real.pi / 2) := by
  have hσR := hσ_cont.mono (Icc_subset_Icc_left hlu.le); set u₂ := turningRight σ uₗ uᵣ u_s s E
  have hu₂ := turningRight_mem_Ioo hO hrh hσR hE
  have hu₁ := turningLeft_mem_Ioo hlu hsE (hσ_cont.mono (Icc_subset_Icc_right hO.1.le)) hE
  obtain ⟨hint_q, hval_q⟩ := right_elliptic_integral_eq hu₂.1
  rw [← hval_q, ← intervalIntegral.integral_const_mul]
  refine integral_le_of_le_on_Ioo hu₂.1.le (integrable_mono_Icc
    (intervalIntegrable_inv_sqrt_two_turning hlu hsE hO hrh hσ_cont hE)
    (hu₁.2.le.trans hu₂.1.le) hu₂.1.le hu₁.2.le le_rfl) (hint_q.const_mul (Real.sqrt m)⁻¹)
    fun u hu ↦ ?_
  calc (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹ ≤
        (Real.sqrt m * Real.sqrt ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))))⁻¹ := inv_anti₀
          (mul_pos (Real.sqrt_pos.mpr hm) (Real.sqrt_pos.mpr
            (mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1, hu.2])))) (by
              rw [← Real.sqrt_mul hm.le]; refine Real.sqrt_le_sqrt (twPotential_diff_right_lo
                (m := m) hσR (Ioo_subset_Icc_self hu₂) (twPotential_turningRight hO hrh hσR
                  (Ioo_subset_Icc_self hE)) hu fun z hz ↦ ?_)
              rw [twForce_eq_sub_right_of_rh hrh z]; linarith [hsec z ⟨hu.1.trans_le hz.1, hz.2⟩])
    _ = (Real.sqrt m)⁻¹ * (Real.sqrt ((u₂ - u) * (2 * (u₂ - uᵣ) - (u₂ - u))))⁻¹ := by rw [mul_inv]

/-- Uniform positive lower bound `T(E) ≥ T₀ > 0` for all `E ∈ (0, E_max)` (Lemma 4 part 1). -/
theorem hamPeriod_ge_of_mem_Ioo {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hlu : uₗ < uᵣ) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) :
    ∃ T₀ > 0, ∀ E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s), T₀ ≤ hamPeriod σ uₗ uᵣ u_s s E := by
  obtain ⟨α, β, E_m, hα_pos, hβ_pos, hEm_pos, hα_lo, hβ_hi, hΦα, hΦβ, hEm_max, hwell_lt⟩ :=
    exists_convex_well_params hlu hL hsE hO hrh hU_open hU_sub hσ
  obtain ⟨m, M, hm, hmM, hwell⟩ := exists_convex_well_deriv_bounds (by linarith : uᵣ - α ≤ uᵣ + β)
    hU_open ((Icc_subset_Icc hα_lo.le hβ_hi.le).trans hU_sub) hσ hwell_lt
  have hσ_cont : ContinuousOn σ (Icc uₗ u_s) := hσ.continuousOn.mono hU_sub
  let T₁ := 2 * Real.pi / Real.sqrt M
  let T₂ := 2 * ((α + β) / Real.sqrt (2 * potentialMaxEnergy σ uₗ uᵣ s))
  refine ⟨min T₁ T₂, lt_min (div_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr
    (hm.trans hmM))) (mul_pos two_pos (div_pos (add_pos hα_pos hβ_pos)
    (Real.sqrt_pos.mpr (mul_pos two_pos (hEm_pos.trans hEm_max))))), fun E hE ↦ ?_⟩
  rcases le_or_gt E E_m with hsmall | hbig
  · exact (min_le_left _ _).trans (hamPeriod_small_energy_bounds hlu hsE hO hrh hU_open hU_sub hσ
      hα_pos hβ_pos hα_lo.le hβ_hi.le hΦα hΦβ hEm_max hm
      (fun u hu ↦ ⟨(hwell u hu).1.le, (hwell u hu).2.le⟩) ⟨hE.1, hsmall⟩).1
  · refine (min_le_right _ _).trans ?_
    let g := fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹
    have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hsplit := hamPeriod_eq_two_mul_split hlu hsE hO hrh hσ_cont hα_pos hβ_pos
      hα_lo.le hβ_hi.le hΦα hΦβ hEm_pos ⟨hbig.le, hE.2⟩
    have hnn_L := intervalIntegral.integral_nonneg (μ := volume) (f := g)
      (turningLeft_le_sub_of_ge hlu hsE (hσ_cont.mono (Icc_subset_Icc_right hO.1.le))
        hα_lo.le hα_pos hΦα (Ioo_subset_Icc_self hE) hbig.le) fun u _ ↦ hg_nn u
    have hnn_R := intervalIntegral.integral_nonneg (μ := volume) (f := g)
      (add_le_turningRight_of_ge hO hrh (hσ_cont.mono (Icc_subset_Icc_left hlu.le))
        hβ_hi.le hβ_pos hΦβ (Ioo_subset_Icc_self hE) hbig.le) fun u _ ↦ hg_nn u
    have hmid := (middle_integral_bounds hlu hsE hO hrh hσ_cont hα_pos hβ_pos
      hα_lo.le hβ_hi.le hΦα hΦβ hEm_pos ⟨hbig.le, hE.2⟩).1
    calc T₂ ≤ 2 * ((α + β) / Real.sqrt (2 * E)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (add_pos hα_pos hβ_pos).le (Real.sqrt_pos.mpr (mul_pos two_pos
            hE.1)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE.2.le two_pos.le))) two_pos.le
      _ ≤ hamPeriod σ uₗ uᵣ u_s s E := by rw [hsplit]; linarith

/-- Divergence of the conservative period `T(E) → +∞` as `E → E_max⁻` (Lemma 4 part 2). -/
theorem tendsto_hamPeriod_atTop {σ : ℝ → ℝ} {U : Set ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hlu : uₗ < uᵣ) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) :
    Tendsto (hamPeriod σ uₗ uᵣ u_s s) (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) atTop := by
  obtain ⟨α, β, E_m, hα_pos, hβ_pos, hEm_pos, hα_lo, hβ_hi, hΦα, hΦβ, hEm_max, _⟩ :=
    exists_convex_well_params hlu hL hsE hO hrh hU_open hU_sub hσ
  have hσ_cont : ContinuousOn σ (Icc uₗ u_s) := hσ.continuousOn.mono hU_sub
  have hσL := hσ_cont.mono (Icc_subset_Icc_right hO.1.le)
  obtain ⟨η, H, hη, hηH, hsec⟩ := exists_secant_bounds_left hL hsE hσL hα_pos hα_lo
  have ht_u₁ : Tendsto (fun E ↦ turningLeft σ uₗ uᵣ s E - uₗ)
      (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_turningLeft_max hlu hsE hσL).sub (tendsto_const_nhds (x := uₗ)))
      (by filter_upwards [Ioo_mem_nhdsLT (hEm_pos.trans hEm_max)] with E hE
          exact sub_pos.mpr (turningLeft_mem_Ioo hlu hsE hσL hE).1)
  have hlog_sub : Tendsto (fun E ↦ Real.log (uᵣ - α - uₗ) -
      Real.log (turningLeft σ uₗ uᵣ s E - uₗ)) (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (Real.log (uᵣ - α - uₗ))
      (tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp ht_u₁))
  refine tendsto_atTop_mono' _ ?_ ((hlog_sub.const_mul_atTop
    (inv_pos.mpr (Real.sqrt_pos.mpr (hη.trans hηH)))).const_mul_atTop two_pos)
  filter_upwards [Ioo_mem_nhdsLT hEm_max] with E hE
  let g := fun u ↦ (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsplit := hamPeriod_eq_two_mul_split hlu hsE hO hrh hσ_cont hα_pos hβ_pos
    hα_lo.le hβ_hi.le hΦα hΦβ hEm_pos ⟨hE.1.le, hE.2⟩
  have hnn_M := intervalIntegral.integral_nonneg (μ := volume) (f := g)
    (by linarith : uᵣ - α ≤ uᵣ + β) fun u _ ↦ hg_nn u
  have hnn_R := intervalIntegral.integral_nonneg (μ := volume) (f := g)
    (add_le_turningRight_of_ge hO hrh (hσ_cont.mono (Icc_subset_Icc_left hlu.le)) hβ_hi.le hβ_pos
      hΦβ (Ioo_subset_Icc_self ⟨hEm_pos.trans hE.1, hE.2⟩) hE.1.le) fun u _ ↦ hg_nn u
  have hL_bnd := (large_energy_left_integral_bounds hlu hsE hO hrh hσ_cont hα_lo (by linarith) hΦα
    hη hηH.le (fun u hu ↦ ⟨(hsec u hu).1.le, (hsec u hu).2.le⟩) hE).2.2.2
  rw [hsplit]; linarith
end PeriodEstimates

section Witness
/-- Concrete non-vacuity witness on `σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`. -/
theorem sqrtStress_periodEstimates_witness :
    let σ : ℝ → ℝ := Real.sqrt; let uₗ : ℝ := 4; let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    0 < weakFrictionCrit σ uᵣ s ∧ 0 < potentialMaxEnergy σ uₗ uᵣ s ∧
      ∃ u_s, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧ 0 < twForce σ uₗ s u_s ∧
        (∃ T₀ > 0, ∀ E ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s), T₀ ≤ hamPeriod σ uₗ uᵣ u_s s E) ∧
        Tendsto (hamPeriod σ uₗ uᵣ u_s s) (𝓝[<] potentialMaxEnergy σ uₗ uᵣ s) atTop ∧
        (∃ u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) 0 u ∧
          Function.Periodic u (hamPeriod σ uₗ uᵣ u_s s (potentialMaxEnergy σ uₗ uᵣ s / 2))) := by
  intro σ uₗ uᵣ s
  obtain ⟨_, _, _, hlu, _, hrh, hLax, hsE, _, _, u_s, hO, hpos⟩ := sqrtStress_witness
  have hU_sub : Icc uₗ u_s ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le (by norm_num [uₗ]) hu.1
  have hσ_cd : ContDiffOn ℝ 1 σ (Ioi (0 : ℝ)) := fun u hu ↦
    (Real.contDiffAt_sqrt (ne_of_gt hu)).contDiffWithinAt
  have hσ_cont : ContinuousOn σ (Icc uₗ u_s) := hσ_cd.continuousOn.mono hU_sub
  have hEmax := potentialMaxEnergy_pos hlu hsE (hσ_cont.mono (Icc_subset_Icc_right hO.1.le))
  obtain ⟨u, hode, hper, -⟩ := exists_periodicOrbit_of_energy hlu hsE hO hrh hσ_cont
    (⟨by linarith, by linarith⟩ :
      potentialMaxEnergy σ uₗ uᵣ s / 2 ∈ Ioo 0 (potentialMaxEnergy σ uₗ uᵣ s))
  exact ⟨weakFrictionCrit_pos hLax, hEmax, u_s, hO, hpos,
    hamPeriod_ge_of_mem_Ioo hlu hLax hsE hO hrh isOpen_Ioi hU_sub hσ_cd,
    tendsto_hamPeriod_atTop hlu hLax hsE hO hrh isOpen_Ioi hU_sub hσ_cd, u, hode, hper⟩
end Witness

end Papers.arxiv_2301_00197
