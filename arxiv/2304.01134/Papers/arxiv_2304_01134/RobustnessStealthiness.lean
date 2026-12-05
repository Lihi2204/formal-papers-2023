module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.GaslightingGame

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stealthiness and Optimal-Value Robustness Under Gaslighting

This module formalizes expected stage-wise stealthiness, its sufficient
divergence condition (`\eqref{eq:ESS sufficient condition}`), optimal-value robustness relative to
information-state deviation, and the repaired
optimal-value bound under stealthy gaslighting
from Section IV-A of Liu and Zhu (arXiv:2304.01134).

## Main declarations

* `Papers.arxiv_2304_01134.stagewiseExpectedDeviation`, `IsESS`, `IsESSLp`, `IsESSOn`,
  `IsESSOnLp`: one-step operator deviation under `sys.φ`, literal unbounded ESS, and repaired
  `L¹`-bounded ESS (`∫ |σ| ≤ ζ`), with `L¹` and `sSup` characterizations.
* `Papers.arxiv_2304_01134.stealthDivergence`, `essOn_of_integral_obsInvDeviation_le`,
  `essOn_of_support_stealthDivergence_le`, `essOn_of_stealthDivergence_le`: sufficient divergence
  conditions ensuring `ζ`-bounded expected stage-wise stealthiness.
* `Papers.arxiv_2304_01134.gaslightDMCostFrom`, `infoStateCostFrom`,
  `abs_gaslightDMCostFrom_sub_infoStateCostFrom_le`, `gaslightDMCostFrom_sub_infoStateCostFrom_le`:
  risk-sensitive cost objectives from initial states and optimal-value robustness.
* `Papers.arxiv_2304_01134.supportMass`, `infoStateDeviation_refExpectation_step`,
  `infoStateDeviation_refExpectation_bound`, `gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess`,
  `gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess_unit_support`: repaired expectation
  recurrence and optimal-value deviation bound under stealthy gaslighting.

## Source correspondence

* Section IV-A in `gaslighting.tex` (arXiv:2304.01134v1):
  Definition `\label{def:ESS}`, Lemma 3 (`\eqref{eq:ESS sufficient condition}`), Theorem
  `\label{thm:robustness of optimal value}`, and Theorem `\label{thm:robustness of optimal value
  reduced}` (`\eqref{eq:robustness of optimal value when ESS}`).

## Formalization Notes

* `\label{def:ESS}` and `\eqref{eq:ESS sufficient condition}`: `\eqref{eq:stagewise stealthiness}`
  takes the supremum over all `σ_{k-1} ∈ L¹(ℝⁿ)`, which scales linearly in `‖σ_{k-1}‖_{L¹}` and
  is unbounded unless restricted to `‖σ_{k-1}‖_{L¹} ≤ ζ` (`IsESSOn`).
* `\eqref{eq:ESS sufficient condition}` vs compactly supported `φ`: `∫_ℝ |φ(y)/φ^\circ_k(y) - 1| dy`
  diverges when `φ` vanishes on a set of infinite Lebesgue measure, whereas
  `∫_ℝ φ(y) |(φ^\circ_k(y))⁻¹ - (φ(y))⁻¹| dy = ∫_{φ ≠ 0} |φ(y)/φ^\circ_k(y) - 1| dy` stays
  finite when `φ` has finite support mass and `φ ≪ φ^\circ_k`.
* `\label{thm:robustness of optimal value reduced}`: `𝔼_{φ}[c / φ(y)]` equals
  `c · vol({y | φ(y) ≠ 0}) = c · supportMass φ` (equal to `c` only when `supportMass φ = 1`, and
  `+∞` when `φ > 0` everywhere), and unrolling `e_{k+1} ≤ A e_k + s` yields
  `s ∑_{i=0}^{K-1} A^i` rather than `s ∑_{i=1}^{K-1} c^i` (missing the `i = 0` term `s`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Positivity helpers for bounded densities and costs -/

/-- Every Lebesgue probability density is strictly positive at some point. -/
lemma exists_pos_of_isProbDensity {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : IsProbDensity f) : ∃ x, 0 < f x := by
  by_contra h; push Not at h
  have hzero : ∀ x, f x = 0 := fun x ↦ le_antisymm (h x) (hf.nonneg x)
  have hint : ∫ x, f x = 0 := by simp [hzero]
  linarith [hf.integral_eq_one]

/-- Any upper bound `φHat` on `sys.φ` for a valid `ControlSystem` is strictly positive. -/
lemma pos_phiHat_of_le {n m K : ℕ} {sys : ControlSystem n m K} (hsys : IsControlSystem sys)
    {φHat : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) : 0 < φHat := by
  obtain ⟨y, hy⟩ := exists_pos_of_isProbDensity hsys.2.2.2.1; exact lt_of_lt_of_le hy (hφHat y)

/-- Any upper bound `l` on `exp(μ L(x, u))` is strictly positive. -/
lemma pos_l_of_le {n m K : ℕ} (sys : ControlSystem n m K) {l : ℝ}
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) : 0 < l :=
  lt_of_lt_of_le (Real.exp_pos _) (hl 0 0)

/-- Any upper bound `eΦ` on `exp(μ Φ(z))` is strictly positive. -/
lemma pos_ePhi_of_le {n m K : ℕ} (sys : ControlSystem n m K) {eΦ : ℝ}
    (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ) : 0 < eΦ :=
  lt_of_lt_of_le (Real.exp_pos _) (heΦ 0)

/-! ### Expected stage-wise stealthiness -/

/-- Expected one-step `L¹` deviation between `gaslightUpdate` and `infoStateUpdate` under `sys.φ`.
-/
def stagewiseExpectedDeviation {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ y, sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)

lemma stagewiseExpectedDeviation_def {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stagewiseExpectedDeviation sys φo u σ =
      ∫ y, sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) := rfl

lemma stagewiseExpectedDeviation_nonneg {n m K : ℕ} (sys : ControlSystem n m K)
    (hφ : ∀ y, 0 ≤ sys.φ y) (φo : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ stagewiseExpectedDeviation sys φo u σ :=
  integral_nonneg fun y ↦ mul_nonneg (hφ y) (infoStateDist_nonneg _ _)

@[simp]
lemma stagewiseExpectedDeviation_self {n m K : ℕ} (sys : ControlSystem n m K)
    (u : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stagewiseExpectedDeviation sys sys.φ u σ = 0 := by
  have heq : ∀ y, gaslightUpdate sys sys.φ u y σ = infoStateUpdate sys u y σ :=
    fun y ↦ funext (gaslightUpdate_eq_infoStateUpdate sys u y σ)
  simp [stagewiseExpectedDeviation, heq, infoStateDist_self]

lemma stagewiseExpectedDeviation_eq_withDensity {n m K : ℕ} (sys : ControlSystem n m K)
    (hφ : IsProbDensity sys.φ) (φo : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stagewiseExpectedDeviation sys φo u σ =
      ∫ y, infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)
        ∂(volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
  rw [stagewiseExpectedDeviation_def, hφ.integral_withDensity]; simp only [smul_eq_mul]

lemma stagewiseExpectedDeviation_congr_ae {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : σ₁ =ᵐ[volume] σ₂) :
    stagewiseExpectedDeviation sys φo u σ₁ = stagewiseExpectedDeviation sys φo u σ₂ := by
  have hg : ∀ y, gaslightUpdate sys φo u y σ₁ = gaslightUpdate sys φo u y σ₂ := fun y ↦ by
    ext z; exact integral_congr_ae (by filter_upwards [hσ] with ξ hξ; simp [hξ])
  have hu : ∀ y, infoStateUpdate sys u y σ₁ = infoStateUpdate sys u y σ₂ := fun y ↦ by
    ext z; exact integral_congr_ae (by filter_upwards [hσ] with ξ hξ; simp [hξ])
  simp only [stagewiseExpectedDeviation_def, hg, hu]

lemma stagewiseExpectedDeviation_toL1 {n m K : ℕ} (sys : ControlSystem n m K) (φo : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_int : Integrable σ volume) :
    stagewiseExpectedDeviation sys φo u (hσ_int.toL1 σ) =
      stagewiseExpectedDeviation sys φo u σ :=
  stagewiseExpectedDeviation_congr_ae sys φo u (Integrable.coeFn_toL1 hσ_int)

/-- Image of `stagewiseExpectedDeviation` over all admissible stage controls and `L¹` states. -/
def stagewiseExpectedDeviationSet {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K)
    (φo : ℝ → ℝ) : Set ℝ :=
  {r | ∃ u ∈ sys.U k, ∃ σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ,
    r = stagewiseExpectedDeviation sys φo u σ}

/-- Image of `stagewiseExpectedDeviation` over admissible controls and `L¹`-bounded states. -/
def stagewiseExpectedDeviationSetOn {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K)
    (φo : ℝ → ℝ) (ζ : ℝ) : Set ℝ :=
  {r | ∃ u ∈ sys.U k, ∃ σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ,
    ‖σ‖ ≤ ζ ∧ r = stagewiseExpectedDeviation sys φo u σ}

/-- Literal expected stage-wise stealthiness (`s`-ESS) at stage `k`, quantifying over all
measurable `L¹` information states without an `L¹`-norm cap. -/
def IsESS {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) → ℝ),
    Measurable σ → Integrable σ volume → stagewiseExpectedDeviation sys φo u σ ≤ s

lemma isESS_iff {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) :
    IsESS sys k φo s ↔ 0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) → ℝ),
      Measurable σ → Integrable σ volume → stagewiseExpectedDeviation sys φo u σ ≤ s := Iff.rfl

/-- Canonical `L¹`-space formulation of literal expected stage-wise stealthiness at stage `k`. -/
def IsESSLp {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
    stagewiseExpectedDeviation sys φo u σ ≤ s

lemma isESSLp_iff {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) :
    IsESSLp sys k φo s ↔ 0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
      stagewiseExpectedDeviation sys φo u σ ≤ s := Iff.rfl

/-- Equivalence between measurable-function `IsESS` and `L¹`-quotient `IsESSLp`. -/
lemma isESS_iff_lp {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) :
    IsESS sys k φo s ↔ IsESSLp sys k φo s := by
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, fun u hu σ ↦ h u hu σ (L1.measurable_coeFn σ)
    (L1.integrable_coeFn σ)⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun u hu σ _ hσ_int ↦ ?_⟩⟩
  rw [← stagewiseExpectedDeviation_toL1 sys φo u hσ_int]; exact h u hu (hσ_int.toL1 σ)

/-- Equivalence between the supremum inequality and universal bound for
`stagewiseExpectedDeviationSet` when `sys.U k` is nonempty and the set is bounded above. -/
lemma sSup_stagewiseExpectedDeviationSet_le_iff {n m K : ℕ} (sys : ControlSystem n m K)
    (k : Fin K) (φo : ℝ → ℝ) (s : ℝ) (hU : (sys.U k).Nonempty)
    (hbdd : BddAbove (stagewiseExpectedDeviationSet sys k φo)) :
    sSup (stagewiseExpectedDeviationSet sys k φo) ≤ s ↔
      ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
        stagewiseExpectedDeviation sys φo u σ ≤ s := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hne : (stagewiseExpectedDeviationSet sys k φo).Nonempty :=
    ⟨stagewiseExpectedDeviation sys φo u₀ (0 : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
      u₀, hu₀, 0, rfl⟩
  rw [csSup_le_iff hbdd hne]
  exact ⟨fun h u hu σ ↦ h (stagewiseExpectedDeviation sys φo u σ) ⟨u, hu, σ, rfl⟩,
    fun h _ ⟨u, hu, σ, hr⟩ ↦ hr ▸ h u hu σ⟩

/-- Repaired `ζ`-bounded expected stage-wise stealthiness (`s`-ESS on `‖σ‖_{L¹} ≤ ζ`) at `k`. -/
def IsESSOn {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ)
    (ζ s : ℝ) : Prop :=
  0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) → ℝ),
    Measurable σ → Integrable σ volume → (∫ ξ, |σ ξ| ≤ ζ) →
      stagewiseExpectedDeviation sys φo u σ ≤ s

lemma isESSOn_iff {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ)
    (ζ s : ℝ) :
    IsESSOn sys k φo ζ s ↔ 0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) → ℝ),
      Measurable σ → Integrable σ volume → (∫ ξ, |σ ξ| ≤ ζ) →
        stagewiseExpectedDeviation sys φo u σ ≤ s := Iff.rfl

/-- Canonical `L¹`-space formulation of `ζ`-bounded expected stage-wise stealthiness at `k`. -/
def IsESSOnLp {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ)
    (ζ s : ℝ) : Prop :=
  0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
    ‖σ‖ ≤ ζ → stagewiseExpectedDeviation sys φo u σ ≤ s

lemma isESSOnLp_iff {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ)
    (ζ s : ℝ) :
    IsESSOnLp sys k φo ζ s ↔ 0 < s ∧ ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
      ‖σ‖ ≤ ζ → stagewiseExpectedDeviation sys φo u σ ≤ s := Iff.rfl

/-- Equivalence between measurable-function `IsESSOn` and `L¹`-quotient `IsESSOnLp`. -/
lemma isESSOn_iff_lp {n m K : ℕ} (sys : ControlSystem n m K) (k : Fin K) (φo : ℝ → ℝ)
    (ζ s : ℝ) :
    IsESSOn sys k φo ζ s ↔ IsESSOnLp sys k φo ζ s := by
  constructor
  · rintro ⟨hs, h⟩; refine ⟨hs, fun u hu σ hσ ↦ ?_⟩
    exact h u hu σ (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)
      (by simpa [L1.norm_eq_integral_norm, Real.norm_eq_abs] using hσ)
  · rintro ⟨hs, h⟩; refine ⟨hs, fun u hu σ _ hσ_int hζ ↦ ?_⟩
    rw [← stagewiseExpectedDeviation_toL1 sys φo u hσ_int]
    exact h u hu (hσ_int.toL1 σ)
      (by simpa [L1.norm_of_fun_eq_integral_norm hσ_int, Real.norm_eq_abs] using hζ)

/-- Equivalence between the supremum inequality and universal bound for
`stagewiseExpectedDeviationSetOn` when `sys.U k` is nonempty, `0 ≤ ζ`, and bounded above. -/
lemma sSup_stagewiseExpectedDeviationSetOn_le_iff {n m K : ℕ} (sys : ControlSystem n m K)
    (k : Fin K) (φo : ℝ → ℝ) (ζ s : ℝ) (hU : (sys.U k).Nonempty) (hζ : 0 ≤ ζ)
    (hbdd : BddAbove (stagewiseExpectedDeviationSetOn sys k φo ζ)) :
    sSup (stagewiseExpectedDeviationSetOn sys k φo ζ) ≤ s ↔
      ∀ u ∈ sys.U k, ∀ (σ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
        ‖σ‖ ≤ ζ → stagewiseExpectedDeviation sys φo u σ ≤ s := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hne : (stagewiseExpectedDeviationSetOn sys k φo ζ).Nonempty :=
    ⟨stagewiseExpectedDeviation sys φo u₀ (0 : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ),
      u₀, hu₀, 0, by simpa using hζ, rfl⟩
  rw [csSup_le_iff hbdd hne]
  exact ⟨fun h u hu σ hσ ↦ h (stagewiseExpectedDeviation sys φo u σ) ⟨u, hu, σ, hσ, rfl⟩,
    fun h _ ⟨u, hu, σ, hσ, hr⟩ ↦ hr ▸ h u hu σ hσ⟩

/-! ### Sufficient divergence condition for bounded ESS -/

/-- Stealthiness divergence functional `∫_ℝ |φ(y) / φo(y) - 1| dy` comparing `φ` and `φo`. -/
def stealthDivergence (φ φo : ℝ → ℝ) : ℝ := ∫ y, |φ y / φo y - 1|

lemma stealthDivergence_def (φ φo : ℝ → ℝ) :
    stealthDivergence φ φo = ∫ y, |φ y / φo y - 1| := rfl

lemma stealthDivergence_nonneg (φ φo : ℝ → ℝ) : 0 ≤ stealthDivergence φ φo :=
  integral_nonneg fun _ ↦ abs_nonneg _

@[simp]
lemma stealthDivergence_self_of_ne_zero {φ : ℝ → ℝ} (hφ : ∀ y, φ y ≠ 0) :
    stealthDivergence φ φ = 0 := by simp [stealthDivergence, div_self (hφ _)]

private lemma measurable_infoStateKernel_dist_factor {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (u : EuclideanSpace ℝ (Fin m))
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) :
    Measurable (fun y : ℝ ↦ ∫ z, |∫ ξ, infoStateKernel sys u y z ξ * σ ξ|) := by
  have hm_joint : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ infoStateKernel sys u q.1.1 q.1.2 q.2 * σ q.2) := by
    simp only [infoStateKernel_def]
    exact (((hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
      (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))).mul
      ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const))).exp)).mul
      (hsys.2.2.2.1.measurable.comp ((measurable_fst.comp measurable_fst).sub
        (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul (hσ_meas.comp measurable_snd)
  have hm_z : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      |∫ ξ, infoStateKernel sys u p.1 p.2 ξ * σ ξ|) :=
    continuous_abs.measurable.comp
      (hm_joint.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (hm_z.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma infoStateDist_gaslight_eq_obsInvDeviation_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) =
      obsInvDeviation φo sys.φ y * ∫ z, |∫ ξ, infoStateKernel sys u y z ξ * σ ξ| := by
  rw [infoStateDist_def, obsInvDeviation_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  rw [gaslightUpdate_eq_div_kernel, infoStateUpdate_eq_div_kernel, ← sub_mul, abs_mul]

/-- Pointwise bound on `stagewiseExpectedDeviation` in terms of `∫ φ * obsInvDeviation` and `ζ`.
-/
theorem stagewiseExpectedDeviation_le_of_obsInvDeviation {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) (hζ : ∫ ξ, |σ ξ| ≤ ζ)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume) :
    stagewiseExpectedDeviation sys φo u σ ≤
      φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation φo sys.φ y := by
  have hm_lhs : AEStronglyMeasurable (fun y ↦ sys.φ y *
      infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) volume := by
    have heq : (fun y ↦ sys.φ y *
        infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) =
        fun y ↦ (sys.φ y * obsInvDeviation φo sys.φ y) *
          ∫ z, |∫ ξ, infoStateKernel sys u y z ξ * σ ξ| := by
      ext y; rw [infoStateDist_gaslight_eq_obsInvDeviation_mul, mul_assoc]
    rw [heq]
    exact hint.aestronglyMeasurable.mul
      (measurable_infoStateKernel_dist_factor sys hsys u hσ_meas).aestronglyMeasurable
  have hpoint : ∀ y, sys.φ y *
      infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ) ≤
      (φHat * l * ζ) * (sys.φ y * obsInvDeviation φo sys.φ y) := fun y ↦ by
    have hstep := infoStateUpdate_robustness_fix_sigma sys hsys hφo_nn hφHat hl u y
      hσ_meas hσ_int hζ
    rw [← obsInvDeviation_def] at hstep
    calc
      sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)
        ≤ sys.φ y * (φHat * l * ζ * obsInvDeviation φo sys.φ y) :=
          mul_le_mul_of_nonneg_left hstep (hsys.2.2.2.1.nonneg y)
      _ = (φHat * l * ζ) * (sys.φ y * obsInvDeviation φo sys.φ y) := by ring
  have hint_rhs := hint.const_mul (φHat * l * ζ)
  have hint_lhs : Integrable (fun y ↦ sys.φ y *
      infoStateDist (gaslightUpdate sys φo u y σ) (infoStateUpdate sys u y σ)) volume :=
    hint_rhs.mono' hm_lhs (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hsys.2.2.2.1.nonneg y) (infoStateDist_nonneg _ _))]
      exact hpoint y)
  exact (integral_mono hint_lhs hint_rhs hpoint).trans_eq (integral_const_mul _ _)

/-- Under bounded `φ`, `exp(μ L)`, and integrable `φ * obsInvDeviation`, the set of `L¹`-bounded
stagewise expected deviations is bounded above. -/
lemma bddAbove_stagewiseExpectedDeviationSetOn {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (ζ : ℝ)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume) :
    BddAbove (stagewiseExpectedDeviationSetOn sys k φo ζ) := by
  refine ⟨φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation φo sys.φ y, ?_⟩
  rintro r ⟨u, _, σ, hσ, rfl⟩
  exact stagewiseExpectedDeviation_le_of_obsInvDeviation sys hsys hφo_nn hφHat hl u
    (L1.measurable_coeFn σ) (L1.integrable_coeFn σ)
    (by simpa [L1.norm_eq_integral_norm, Real.norm_eq_abs] using hσ) hint

/-- Sufficient condition for `ζ`-bounded expected stage-wise stealthiness using the `φ`-weighted
reciprocal deviation integral `∫ φ(y) |(φo y)⁻¹ - (φ y)⁻¹| dy ≤ s / (φHat * l * ζ)`. -/
theorem essOn_of_integral_obsInvDeviation_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ) (hs : 0 < s)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume)
    (hsteal : ∫ y, sys.φ y * obsInvDeviation φo sys.φ y ≤ s / (φHat * l * ζ)) :
    IsESSOn sys k φo ζ s := by
  have hc_pos : 0 < φHat * l * ζ :=
    mul_pos (mul_pos (pos_phiHat_of_le hsys hφHat) (pos_l_of_le sys hl)) hζ
  refine ⟨hs, fun u _ σ hσ_meas hσ_int hσ_ζ ↦ ?_⟩
  calc
    stagewiseExpectedDeviation sys φo u σ
      ≤ φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation φo sys.φ y :=
        stagewiseExpectedDeviation_le_of_obsInvDeviation sys hsys hφo_nn hφHat hl u
          hσ_meas hσ_int hσ_ζ hint
    _ ≤ φHat * l * ζ * (s / (φHat * l * ζ)) := mul_le_mul_of_nonneg_left hsteal hc_pos.le
    _ = s := mul_div_cancel₀ s hc_pos.ne'

/-- Pointwise identity `φ(y) * |(φo y)⁻¹ - (φ y)⁻¹| = indicator {φ ≠ 0} |φ / φo - 1|` under
absolute continuity `φo y = 0 → φ y = 0`. -/
lemma mul_obsInvDeviation_eq_indicator {φ φo : ℝ → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφo_abs : ∀ y, φo y = 0 → φ y = 0) (y : ℝ) :
    φ y * obsInvDeviation φo φ y =
      {v | φ v ≠ 0}.indicator (fun v ↦ |φ v / φo v - 1|) y := by
  classical
  rw [obsInvDeviation_def]
  by_cases hy : φ y = 0
  · have hn : y ∉ {v | φ v ≠ 0} := by simp [hy]
    rw [hy, zero_mul, Set.indicator_of_notMem hn]
  · have hφ_pos : 0 < φ y := lt_of_le_of_ne (hφ_nn y) (Ne.symm hy)
    have hφo_ne : φo y ≠ 0 := fun h ↦ hy (hφo_abs y h)
    have hmem : y ∈ {v | φ v ≠ 0} := hy
    rw [Set.indicator_of_mem hmem, ← abs_of_pos hφ_pos, ← abs_mul, abs_of_pos hφ_pos]
    congr 1; field_simp [hy, hφo_ne]

/-- Sufficient condition for `ζ`-bounded expected stage-wise stealthiness using the
support-restricted divergence `∫ y in {φ ≠ 0}, |φ(y) / φo(y) - 1| dy ≤ s / (φHat * l * ζ)`. -/
theorem essOn_of_support_stealthDivergence_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hφo_abs : ∀ y, φo y = 0 → sys.φ y = 0) {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ) (hs : 0 < s)
    (hint : IntegrableOn (fun y ↦ |sys.φ y / φo y - 1|) {y | sys.φ y ≠ 0} volume)
    (hsteal : (∫ y in {y | sys.φ y ≠ 0}, |sys.φ y / φo y - 1|) ≤ s / (φHat * l * ζ)) :
    IsESSOn sys k φo ζ s := by
  have hm_supp : MeasurableSet {y | sys.φ y ≠ 0} :=
    (hsys.2.2.2.1.measurable (measurableSet_singleton 0)).compl
  have heq : (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) =
      {y | sys.φ y ≠ 0}.indicator fun y ↦ |sys.φ y / φo y - 1| :=
    funext fun y ↦ mul_obsInvDeviation_eq_indicator hsys.2.2.2.1.nonneg hφo_abs y
  have hint' : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume := by
    rw [heq]; exact (integrable_indicator_iff hm_supp).mpr hint
  have hsteal' : ∫ y, sys.φ y * obsInvDeviation φo sys.φ y ≤ s / (φHat * l * ζ) := by
    rw [heq, integral_indicator hm_supp]; exact hsteal
  exact essOn_of_integral_obsInvDeviation_le sys hsys k hφo_nn hφHat hl hζ hs hint' hsteal'

/-- Sufficient condition for `ζ`-bounded expected stage-wise stealthiness using the full-line
`stealthDivergence sys.φ φo ≤ s / (φHat * l * ζ)` under `φ ≪ φo` and global integrability. -/
theorem essOn_of_stealthDivergence_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hφo_abs : ∀ y, φo y = 0 → sys.φ y = 0) {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ) (hs : 0 < s)
    (hint : Integrable (fun y ↦ |sys.φ y / φo y - 1|) volume)
    (hsteal : stealthDivergence sys.φ φo ≤ s / (φHat * l * ζ)) :
    IsESSOn sys k φo ζ s :=
  essOn_of_support_stealthDivergence_le sys hsys k hφo_nn hφo_abs hφHat hl hζ hs
    hint.integrableOn
    ((setIntegral_le_integral hint (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hsteal)

/-- Canonical `L¹`-space version of the stealthiness sufficient condition. -/
theorem essOnLp_of_integral_obsInvDeviation_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ) (hs : 0 < s)
    (hint : Integrable (fun y ↦ sys.φ y * obsInvDeviation φo sys.φ y) volume)
    (hsteal : ∫ y, sys.φ y * obsInvDeviation φo sys.φ y ≤ s / (φHat * l * ζ)) :
    IsESSOnLp sys k φo ζ s :=
  (isESSOn_iff_lp sys k φo ζ s).mp
    (essOn_of_integral_obsInvDeviation_le sys hsys k hφo_nn hφHat hl hζ hs hint hsteal)

/-- Canonical `L¹`-space version of the global `stealthDivergence` sufficient condition. -/
theorem essOnLp_of_stealthDivergence_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (k : Fin K) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hφo_abs : ∀ y, φo y = 0 → sys.φ y = 0) {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ) (hs : 0 < s)
    (hint : Integrable (fun y ↦ |sys.φ y / φo y - 1|) volume)
    (hsteal : stealthDivergence sys.φ φo ≤ s / (φHat * l * ζ)) :
    IsESSOnLp sys k φo ζ s :=
  (isESSOn_iff_lp sys k φo ζ s).mp
    (essOn_of_stealthDivergence_le sys hsys k hφo_nn hφo_abs hφHat hl hζ hs hint hsteal)

/-! ### Cost deviation from initial information states -/

/-- Gaslighted information-state risk-sensitive cost starting from initial state `σo₀`. -/
def gaslightDMCostFrom {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (σo₀ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ ω, (∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
    ∂(refMeasure sys)

lemma gaslightDMCostFrom_def {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) (σo₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    gaslightDMCostFrom sys φo u σo₀ =
      ∫ ω, (∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) := rfl

/-- Nominal information-state risk-sensitive cost starting from initial state `σ₀`. -/
def infoStateCostFrom {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ ω, (∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
    ∂(refMeasure sys)

lemma infoStateCostFrom_def {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    infoStateCostFrom sys u σ₀ =
      ∫ ω, (∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) := rfl

@[simp]
lemma gaslightDMCostFrom_rho {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (u : CausalControl m K) :
    gaslightDMCostFrom sys φo u sys.ρ = gaslightDMCost sys φo u := rfl

@[simp]
lemma infoStateCostFrom_rho {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) :
    infoStateCostFrom sys u sys.ρ = infoStateCost sys u := by
  rw [infoStateCostFrom_def]
  simp_rw [infoStateSeqFrom_rho_eq_infoStateSeq]
  rfl

@[simp]
lemma gaslightDMCostFrom_eq_infoStateCostFrom {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    gaslightDMCostFrom sys (fun _ ↦ sys.φ) u σ₀ = infoStateCostFrom sys u σ₀ := by
  simp only [gaslightDMCostFrom_def, infoStateCostFrom_def, gaslightSeqFrom_eq_infoStateSeqFrom]

private lemma measurable_gaslightIntegrand_uncurry {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {α : Type*} [MeasurableSpace α]
    {u : α → EuclideanSpace ℝ (Fin m)} (hu : Measurable u) {y : α → ℝ} (hy : Measurable y)
    {φo : ℝ → ℝ} (hφo : Measurable φo) (σ : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hσ : Measurable (fun p : α × EuclideanSpace ℝ (Fin n) ↦ σ p.1 p.2)) :
    Measurable (fun q : (α × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (q.1.2 - sys.b q.2 (u q.1.1)) * Real.exp (sys.μ * sys.L q.2 (u q.1.1)) *
        gaslightLikelihoodRatio sys.φ sys.h φo q.2 (y q.1.1) * σ q.1.1 q.2) := by
  have h11 : Measurable (fun q : (α × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ q.1.1) := measurable_fst.comp measurable_fst
  have h12 : Measurable (fun q : (α × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ q.1.2) := measurable_snd.comp measurable_fst
  have huq := hu.comp h11
  have hyq := hy.comp h11
  have hψq := hsys.2.2.1.measurable.comp
    (h12.sub (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk huq)))
  have hLq := ((hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk huq)).const_mul sys.μ).exp
  have hlrq := (hsys.2.2.2.1.measurable.comp
    (hyq.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div (hφo.comp hyq)
  exact ((hψq.mul hLq).mul hlrq).mul (hσ.comp (h11.prodMk measurable_snd))

private lemma measurable_uncurry_gaslightSeqFrom {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hu : ∀ k, Measurable (u k)) (hφo_meas : ∀ j, Measurable (φo j))
    {σo₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσo₀_meas : Measurable σo₀) :
    ∀ k : ℕ, k ≤ K → Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      gaslightSeqFrom sys φo u σo₀ p.1 k p.2)
  | 0, _ => hσo₀_meas.comp measurable_snd
  | k + 1, hk => by
    have ih := measurable_uncurry_gaslightSeqFrom sys φo u hsys hu hφo_meas hσo₀_meas k
      (Nat.le_of_lt hk)
    have heq : (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        gaslightSeqFrom sys φo u σo₀ p.1 (k + 1) p.2) = fun p ↦
        gaslightUpdate sys (φo ⟨k, hk⟩) (u ⟨k, hk⟩ (obsPrefix p.1 ⟨k, hk⟩)) (p.1 ⟨k, hk⟩)
          (gaslightSeqFrom sys φo u σo₀ p.1 k) p.2 :=
      funext fun p ↦ congrFun (gaslightSeqFrom_succ_of_lt sys φo u σo₀ p.1 hk) p.2
    rw [heq]
    simp only [gaslightUpdate_def]
    have hj := measurable_gaslightIntegrand_uncurry sys hsys
      ((hu ⟨k, hk⟩).comp (measurable_obsPrefix ⟨k, hk⟩)) (measurable_pi_apply ⟨k, hk⟩)
      (hφo_meas ⟨k, hk⟩) (fun y z ↦ gaslightSeqFrom sys φo u σo₀ y k z) ih
    exact hj.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_uncurry_infoStateSeqFrom {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k))
    {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₀_meas : Measurable σ₀) (k : ℕ) (hk : k ≤ K) :
    Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      infoStateSeqFrom sys u σ₀ p.1 k p.2) := by
  simpa only [gaslightSeqFrom_eq_infoStateSeqFrom] using measurable_uncurry_gaslightSeqFrom sys
    (fun _ ↦ sys.φ) u hsys hu (fun _ ↦ hsys.2.2.2.1.measurable) hσ₀_meas k hk

private lemma measurable_infoStateDist_seq {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hu : ∀ k, Measurable (u k)) (hφo_meas : ∀ j, Measurable (φo j))
    {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσ₀_meas : Measurable σ₀) (k : ℕ) (hk : k ≤ K) :
    Measurable (fun y : Fin K → ℝ ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k)) := by
  have hg := measurable_uncurry_gaslightSeqFrom sys φo u hsys hu hφo_meas hσo₀_meas k hk
  have hs := measurable_uncurry_infoStateSeqFrom sys u hsys hu hσ₀_meas k hk
  exact ((continuous_abs.measurable.comp
    (hg.sub hs)).stronglyMeasurable.integral_prod_right').measurable

private lemma infoStateSeqFrom_truncate {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin (K + 1) → ℝ) :
    ∀ k : ℕ, k ≤ K →
      infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ (Fin.init y) k =
        infoStateSeqFrom sys u σ₀ y k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt : k < K := hk; have hk_lt' : k < K + 1 := Nat.lt_succ_of_lt hk_lt
    rw [infoStateSeqFrom_succ_of_lt _ _ _ _ hk_lt, infoStateSeqFrom_succ_of_lt _ _ _ _ hk_lt',
      infoStateSeqFrom_truncate sys u σ₀ y k (Nat.le_of_lt hk_lt)]
    ext z
    simp only [infoStateUpdate_def, obsPrefix_truncate]
    rfl

private lemma lintegral_shift_probDensity_eq_one {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)]
    {f : E → ℝ} (hf : IsProbDensity f) (a : E) :
    ∫⁻ x : E, ENNReal.ofReal (f (x - a)) ∂volume = 1 := by
  have hsh : ∫⁻ x : E, ENNReal.ofReal (f (x - a)) ∂volume =
      ∫⁻ v : E, ENNReal.ofReal (f v) ∂volume := by
    simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (fun v ↦ ENNReal.ofReal (f v)) (-a)
  rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

private lemma lintegral_infoStateUpdate_abs_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (u₀ : EuclideanSpace ℝ (Fin m))
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    ∫⁻ y : ℝ, ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|)
        ∂(volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)) ≤
      ENNReal.ofReal l * ENNReal.ofReal (∫ ξ, |σ ξ|) := by
  have hφ := hsys.2.2.2.1; have hψ := hsys.2.2.1; have hl_nn : 0 ≤ l := (pos_l_of_le sys hl).le
  have hm_out : Measurable (fun y : ℝ ↦ ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|)) := by
    have hu₀ : Measurable (fun _ : ℝ ↦ u₀) := measurable_const
    have hj := measurable_gaslightIntegrand_uncurry sys hsys hu₀ measurable_id
      hφ.measurable (fun _ z ↦ σ z) (hσ_meas.comp measurable_snd)
    have hup := continuous_abs.measurable.comp
      (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact ((hup.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).ennreal_ofReal
  have hpoint_y : ∀ y : ℝ, ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|) ≤
      ENNReal.ofReal ((sys.φ y)⁻¹ * l) *
        ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume := by
    intro y
    have hint_y :=
      (infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u₀ y hσ_meas hσ_int).1.abs
    rw [ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ abs_nonneg _)]
    have hm_ker : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (infoStateKernel sys u₀ y p.1 p.2 * |σ p.2|)) := by
      simp only [infoStateKernel_def]
      exact (((hψ.measurable.comp (measurable_fst.sub (hsys.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const)))).mul ((measurable_const.mul
        (hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const))).exp)).mul
        (hφ.measurable.comp (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul
        ((continuous_abs.measurable.comp hσ_meas).comp measurable_snd) |>.ennreal_ofReal
    have hpt_z : ∀ z, ENNReal.ofReal |infoStateUpdate sys u₀ y σ z| ≤
        ENNReal.ofReal (sys.φ y)⁻¹ *
          ∫⁻ ξ, ENNReal.ofReal (infoStateKernel sys u₀ y z ξ * |σ ξ|) ∂volume := fun z ↦ by
      rw [infoStateUpdate_eq_div_kernel, ← Real.eNorm_eq_ofReal_abs, eNorm_mul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (hφ.nonneg y))]
      refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_) _
      refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (infoStateKernel_nonneg sys hψ.nonneg hφ.nonneg u₀ y z ξ)]
    have hm_x : Measurable (fun ξ ↦
        ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ|) :=
      ((hφ.measurable.comp (measurable_const.sub hsys.2.2.2.2.2.2.1)).ennreal_ofReal).mul
        (continuous_abs.measurable.comp hσ_meas).ennreal_ofReal
    calc
      ∫⁻ z, ENNReal.ofReal |infoStateUpdate sys u₀ y σ z| ∂volume
        ≤ ∫⁻ z, ENNReal.ofReal (sys.φ y)⁻¹ *
            ∫⁻ ξ, ENNReal.ofReal (infoStateKernel sys u₀ y z ξ * |σ ξ|) ∂volume ∂volume :=
          lintegral_mono hpt_z
      _ = ENNReal.ofReal (sys.φ y)⁻¹ *
            ∫⁻ z, ∫⁻ ξ, ENNReal.ofReal (infoStateKernel sys u₀ y z ξ * |σ ξ|) ∂volume ∂volume :=
          lintegral_const_mul _ hm_ker.lintegral_prod_right'
      _ = ENNReal.ofReal (sys.φ y)⁻¹ *
            ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (infoStateKernel sys u₀ y z ξ * |σ ξ|) ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hm_ker.aemeasurable]
      _ = ENNReal.ofReal (sys.φ y)⁻¹ *
            ∫⁻ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u₀) * sys.φ (y - sys.h ξ) *
              |σ ξ|) ∂volume := by
          congr 1; refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
          have hfac : (fun z ↦ ENNReal.ofReal (infoStateKernel sys u₀ y z ξ * |σ ξ|)) =
              fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u₀)) * ENNReal.ofReal
                (Real.exp (sys.μ * sys.L ξ u₀) * sys.φ (y - sys.h ξ) * |σ ξ|) := by
            ext z; simp only [infoStateKernel_def]
            rw [← ENNReal.ofReal_mul (hψ.nonneg _)]; congr 1; ring
          have hmψ : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u₀))) :=
            (hψ.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
          rw [hfac, lintegral_mul_const _ hmψ, lintegral_shift_probDensity_eq_one hψ (sys.b ξ u₀),
            one_mul]
      _ ≤ ENNReal.ofReal (sys.φ y)⁻¹ *
            ∫⁻ ξ, ENNReal.ofReal l *
              (ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ|) ∂volume := by
          refine mul_le_mul_right (lintegral_mono fun ξ ↦ ?_) _
          rw [← ENNReal.ofReal_mul (hφ.nonneg _), ← ENNReal.ofReal_mul hl_nn, mul_assoc]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hl ξ u₀) (mul_nonneg (hφ.nonneg _) (abs_nonneg _)))
      _ = ENNReal.ofReal ((sys.φ y)⁻¹ * l) *
            ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume := by
          rw [lintegral_const_mul (ENNReal.ofReal l) hm_x, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (hφ.nonneg y))]
  rw [lintegral_withDensity_eq_lintegral_mul volume hφ.measurable.ennreal_ofReal hm_out]
  have hle_y : ∀ y : ℝ, ENNReal.ofReal (sys.φ y) *
      ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|) ≤
      ENNReal.ofReal l *
        ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume := fun y ↦ by
    have h1 : sys.φ y * (sys.φ y)⁻¹ ≤ 1 := by
      by_cases hy : sys.φ y = 0 <;> simp [hy, mul_inv_cancel₀]
    calc
      ENNReal.ofReal (sys.φ y) * ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|)
        ≤ ENNReal.ofReal (sys.φ y) * (ENNReal.ofReal ((sys.φ y)⁻¹ * l) *
            ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume) :=
          mul_le_mul_right (hpoint_y y) _
      _ = (ENNReal.ofReal (sys.φ y * (sys.φ y)⁻¹) * ENNReal.ofReal l) *
            ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hφ.nonneg y)), ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (hφ.nonneg y)]
      _ ≤ (1 * ENNReal.ofReal l) *
            ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume :=
          mul_le_mul_left (mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h1) _) _
      _ = ENNReal.ofReal l *
            ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume := by
          rw [one_mul]
  have hm_yxi : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (sys.φ (q.1 - sys.h q.2)) * ENNReal.ofReal |σ q.2|) :=
    ((hφ.measurable.comp (measurable_fst.sub
      (hsys.2.2.2.2.2.2.1.comp measurable_snd))).ennreal_ofReal).mul
      ((continuous_abs.measurable.comp hσ_meas).comp measurable_snd).ennreal_ofReal
  calc
    ∫⁻ y, ENNReal.ofReal (sys.φ y) * ENNReal.ofReal (∫ z, |infoStateUpdate sys u₀ y σ z|) ∂volume
      ≤ ∫⁻ y, ENNReal.ofReal l *
          ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |σ ξ| ∂volume ∂volume :=
        lintegral_mono hle_y
    _ = ENNReal.ofReal l * ∫⁻ y, ∫⁻ ξ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) *
            ENNReal.ofReal |σ ξ| ∂volume ∂volume :=
        lintegral_const_mul _ hm_yxi.lintegral_prod_right'
    _ = ENNReal.ofReal l * ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (sys.φ (y - sys.h ξ)) *
            ENNReal.ofReal |σ ξ| ∂volume ∂volume := by
        rw [lintegral_lintegral_swap hm_yxi.aemeasurable]
    _ = ENNReal.ofReal l * ∫⁻ ξ, ENNReal.ofReal |σ ξ| ∂volume := by
        congr 1; refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
        have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (sys.φ (y - sys.h ξ))) :=
          (hφ.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
        rw [lintegral_mul_const _ hm_y, lintegral_shift_probDensity_eq_one hφ (sys.h ξ), one_mul]
    _ = ENNReal.ofReal l * ENNReal.ofReal (∫ ξ, |σ ξ|) := by
        rw [ofReal_integral_eq_lintegral_ofReal hσ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]

private lemma lintegral_infoStateSeqFrom_abs_le :
    ∀ {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K),
      IsControlSystem sys → (∀ k, Measurable (u k)) →
      ∀ {φHat l : ℝ}, (∀ v, sys.φ v ≤ φHat) →
      (∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) →
      ∀ {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable σ₀ → Integrable σ₀ volume →
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ y K z|)
        ∂(Measure.pi fun _ : Fin K ↦ volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)) ≤
        ENNReal.ofReal (l ^ K * ∫ ξ, |σ₀ ξ|)
  | _, _, 0, sys, u, hsys, _, _, l, _, hl, σ₀, _, _ => by
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    simp only [infoStateSeqFrom_zero, pow_zero, one_mul, lintegral_const, measure_univ, mul_one,
      le_refl]
  | n, m, K + 1, sys, u, hsys, hu, φHat, l, hφHat, hl, σ₀, hσ₀_meas, hσ₀_int => by
    have hφ := hsys.2.2.2.1; have := hφ.isProbabilityMeasure_withDensity
    let φM := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) (Fin.last K)).symm
    have mp : MeasurePreserving e (φM.prod (Measure.pi fun _ ↦ φM))
        (Measure.pi fun _ : Fin (K + 1) ↦ φM) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ φM) (Fin.last K)).symm
    rw [← mp.lintegral_comp_emb e.measurableEmbedding]
    have he_ins : ∀ p : ℝ × (Fin K → ℝ),
        e p = (Fin.last K).insertNth (α := fun _ ↦ ℝ) p.1 p.2 := fun p ↦ by
      ext j; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hcongr : (fun p : ℝ × (Fin K → ℝ) ↦
        ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ (e p) (K + 1) z|)) =
        fun p ↦ ENNReal.ofReal (∫ z, |infoStateUpdate sys (u (Fin.last K) p.2) p.1
          (infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ p.2 K) z|) := by
      ext p
      rw [infoStateSeqFrom_succ_of_lt sys u σ₀ _ (Nat.lt_succ_self K)]
      have hsucc : ∀ i : Fin K, i.castSucc = (Fin.last K).succAbove i := fun i ↦ by
        rw [Fin.succAbove_last]
      have hinit : Fin.init (e p) = p.2 := by
        ext i; rw [Fin.init, he_ins p, hsucc i]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last K) p.1 p.2 i
      have htrunc := infoStateSeqFrom_truncate sys u σ₀ (e p) K le_rfl
      rw [hinit] at htrunc
      have hobs : obsPrefix (e p) ⟨K, Nat.lt_succ_self K⟩ = p.2 := by
        ext i; change (e p) i.castSucc = p.2 i; rw [he_ins p, hsucc i]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last K) p.1 p.2 i
      have hy_last : e p ⟨K, Nat.lt_succ_self K⟩ = p.1 := by
        change e p (Fin.last K) = p.1; rw [he_ins p]
        exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last K) p.1 p.2
      rw [← htrunc, hobs, hy_last]; rfl
    change ∫⁻ p, ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ (e p) (K + 1) z|)
        ∂(φM.prod (Measure.pi fun _ ↦ φM)) ≤ _
    rw [hcongr]
    have hm_seq := measurable_uncurry_infoStateSeqFrom (truncateSystem sys) (truncateControl u)
      (isControlSystem_truncate hsys) (fun k ↦ hu k.castSucc) hσ₀_meas K le_rfl
    have hm_swap : AEMeasurable (fun p : ℝ × (Fin K → ℝ) ↦
        ENNReal.ofReal (∫ z, |infoStateUpdate sys (u (Fin.last K) p.2) p.1
          (infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ p.2 K) z|))
        (φM.prod (Measure.pi fun _ ↦ φM)) := by
      have hj := measurable_gaslightIntegrand_uncurry sys hsys
        ((hu (Fin.last K)).comp measurable_snd) measurable_fst hφ.measurable
        (fun p z ↦ infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ p.2 K z)
        (hm_seq.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd))
      have hup := continuous_abs.measurable.comp
        (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      exact ((hup.stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable).ennreal_ofReal.aemeasurable
    rw [lintegral_prod_symm _ hm_swap]
    have hstep_p2 : ∀ p₂ : Fin K → ℝ,
        ∫⁻ p₁ : ℝ, ENNReal.ofReal (∫ z, |infoStateUpdate sys (u (Fin.last K) p₂) p₁
            (infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ p₂ K) z|) ∂φM ≤
          ENNReal.ofReal l * ENNReal.ofReal (∫ z, |infoStateSeqFrom (truncateSystem sys)
            (truncateControl u) σ₀ p₂ K z|) := fun p₂ ↦
      let hp₂ := infoStateSeqFrom_integrable (truncateSystem sys) (truncateControl u)
        (isControlSystem_truncate hsys) hφHat hl hσ₀_meas hσ₀_int p₂ K
      lintegral_infoStateUpdate_abs_le sys hsys hφHat hl (u (Fin.last K) p₂) hp₂.2 hp₂.1
    have ih := lintegral_infoStateSeqFrom_abs_le (truncateSystem sys) (truncateControl u)
      (isControlSystem_truncate hsys) (fun k ↦ hu k.castSucc) hφHat hl hσ₀_meas hσ₀_int
    have hm_ih : Measurable (fun p₂ : Fin K → ℝ ↦ ENNReal.ofReal (∫ z, |infoStateSeqFrom
        (truncateSystem sys) (truncateControl u) σ₀ p₂ K z|)) :=
      (((continuous_abs.measurable.comp
        hm_seq).stronglyMeasurable.integral_prod_right').measurable).ennreal_ofReal
    calc
      ∫⁻ p₂, ∫⁻ p₁, ENNReal.ofReal (∫ z, |infoStateUpdate sys (u (Fin.last K) p₂) p₁
            (infoStateSeqFrom (truncateSystem sys) (truncateControl u) σ₀ p₂ K) z|)
            ∂φM ∂(Measure.pi fun _ ↦ φM)
        ≤ ∫⁻ p₂, ENNReal.ofReal l * ENNReal.ofReal (∫ z, |infoStateSeqFrom
              (truncateSystem sys) (truncateControl u) σ₀ p₂ K z|) ∂(Measure.pi fun _ ↦ φM) :=
          lintegral_mono hstep_p2
      _ = ENNReal.ofReal l * ∫⁻ p₂, ENNReal.ofReal (∫ z, |infoStateSeqFrom
              (truncateSystem sys) (truncateControl u) σ₀ p₂ K z|) ∂(Measure.pi fun _ ↦ φM) :=
          lintegral_const_mul _ hm_ih
      _ ≤ ENNReal.ofReal l * ENNReal.ofReal (l ^ K * ∫ ξ, |σ₀ ξ|) := mul_le_mul_right ih _
      _ = ENNReal.ofReal (l ^ (K + 1) * ∫ ξ, |σ₀ ξ|) := by
          rw [← ENNReal.ofReal_mul (pos_l_of_le sys hl).le, pow_succ', mul_assoc]

private lemma measurePreserving_refMeasure_snd_snd {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) :
    MeasurePreserving (fun ω : ControlSpace n K ↦ ω.2.2) (refMeasure sys)
      (Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  exact measurePreserving_snd.comp measurePreserving_snd

/-- Under `IsControlSystem sys` and bounded `φ` and `exp(μ L)`, the `L¹`-norm of
`infoStateSeqFrom sys u σ₀ ω.2.2 K` is automatically integrable under `refMeasure sys`. -/
lemma infoStateSeqFrom_abs_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k))
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume) :
    Integrable (fun ω : ControlSpace n K ↦ ∫ z, |infoStateSeqFrom sys u σ₀ ω.2.2 K z|)
      (refMeasure sys) := by
  have hm_y : Measurable (fun y : Fin K → ℝ ↦ ∫ z, |infoStateSeqFrom sys u σ₀ y K z|) :=
    ((continuous_abs.measurable.comp (measurable_uncurry_infoStateSeqFrom sys u hsys hu hσ₀_meas
      K le_rfl)).stronglyMeasurable.integral_prod_right').measurable
  refine ⟨(hm_y.comp measurable_snd.snd).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun ω : ControlSpace n K ↦ ‖∫ z, |infoStateSeqFrom sys u σ₀ ω.2.2 K z|‖ₑ) =
      fun ω ↦ ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ ω.2.2 K z|) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [heq]
  have mp := measurePreserving_refMeasure_snd_snd sys hsys
  have hm_proj : Measurable (fun ω : ControlSpace n K ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hswap : ∫⁻ ω : ControlSpace n K,
      ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ ω.2.2 K z|) ∂(refMeasure sys) =
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, |infoStateSeqFrom sys u σ₀ y K z|)
        ∂(Measure.pi fun _ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
    rw [← mp.map_eq, lintegral_map hm_y.ennreal_ofReal hm_proj]
  rw [hswap]
  exact lt_of_le_of_lt
    (lintegral_infoStateSeqFrom_abs_le sys u hsys hu hφHat hl hσ₀_meas hσ₀_int)
    ENNReal.ofReal_lt_top

private lemma integrable_mul_exp_Phi {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {eΦ : ℝ} (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_int : Integrable σ volume) :
    Integrable (fun z ↦ σ z * Real.exp (sys.μ * sys.Φ z)) volume := by
  have hΦ_meas : AEStronglyMeasurable (fun z ↦ Real.exp (sys.μ * sys.Φ z)) volume :=
    (measurable_const.mul hsys.2.2.2.2.2.2.2.2).exp.aestronglyMeasurable
  simpa [mul_comm] using hσ_int.bdd_mul hΦ_meas
    (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using heΦ z)

private lemma abs_integral_mul_exp_Phi_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {eΦ : ℝ} (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_int : Integrable σ volume) :
    |∫ z, σ z * Real.exp (sys.μ * sys.Φ z)| ≤ eΦ * ∫ z, |σ z| := by
  have hσΦ := integrable_mul_exp_Phi sys hsys heΦ hσ_int
  calc
    |∫ z, σ z * Real.exp (sys.μ * sys.Φ z)|
      ≤ ∫ z, |σ z * Real.exp (sys.μ * sys.Φ z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, eΦ * |σ z| := by
        refine integral_mono hσΦ.abs (hσ_int.abs.const_mul eΦ) fun z ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm eΦ]
        exact mul_le_mul_of_nonneg_left (heΦ z) (abs_nonneg _)
    _ = eΦ * ∫ z, |σ z| := integral_const_mul _ _

/-- Bounds `|gaslightDMCostFrom - infoStateCostFrom|` by `eΦ * 𝔼^\dagger[d_K]` whenever `d_K` is
`refMeasure`-integrable. -/
theorem abs_gaslightDMCostFrom_sub_infoStateCostFrom_le_expectation_dist {n m K : ℕ}
    (sys : ControlSystem n m K) (hsys : IsControlSystem sys) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hu : ∀ k, Measurable (u k)) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
    (hint_dist : Integrable (fun ω : ControlSpace n K ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
        (infoStateSeqFrom sys u σ₀ ω.2.2 K)) (refMeasure sys)) :
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀| ≤
      eΦ * ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
        (infoStateSeqFrom sys u σ₀ ω.2.2 K) ∂(refMeasure sys) := by
  have hint_base := infoStateSeqFrom_abs_integrable sys u hsys hu hφHat hl hσ₀_meas hσ₀_int
  have hpoint_y : ∀ y : Fin K → ℝ,
      |(∫ z, gaslightSeqFrom sys φo u σo₀ y K z * Real.exp (sys.μ * sys.Φ z)) -
        (∫ z, infoStateSeqFrom sys u σ₀ y K z * Real.exp (sys.μ * sys.Φ z))| ≤
        eΦ * infoStateDist (gaslightSeqFrom sys φo u σo₀ y K) (infoStateSeqFrom sys u σ₀ y K) := by
    intro y
    have hg_int :=
      (gaslightSeqFrom_integrable sys φo u hsys hφo_nn hφHat hl hσo₀_meas hσo₀_int y K).1
    have hs_int :=
      (infoStateSeqFrom_integrable sys u hsys hφHat hl hσ₀_meas hσ₀_int y K).1
    have hdiff_eq : (∫ z, gaslightSeqFrom sys φo u σo₀ y K z * Real.exp (sys.μ * sys.Φ z)) -
        (∫ z, infoStateSeqFrom sys u σ₀ y K z * Real.exp (sys.μ * sys.Φ z)) =
        ∫ z, (gaslightSeqFrom sys φo u σo₀ y K z - infoStateSeqFrom sys u σ₀ y K z) *
          Real.exp (sys.μ * sys.Φ z) := by
      rw [← integral_sub (integrable_mul_exp_Phi sys hsys heΦ hg_int)
        (integrable_mul_exp_Phi sys hsys heΦ hs_int)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
    rw [hdiff_eq]
    simpa [infoStateDist_def] using abs_integral_mul_exp_Phi_le sys hsys heΦ (hg_int.sub hs_int)
  have hm_g : Measurable (fun ω : ControlSpace n K ↦
      ∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) := by
    have hm_j :=
      (measurable_uncurry_gaslightSeqFrom sys φo u hsys hu hφo_meas hσo₀_meas K le_rfl).mul
        ((hsys.2.2.2.2.2.2.2.2.comp measurable_snd).const_mul sys.μ).exp
    exact hm_j.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_snd.snd
  have hm_s : Measurable (fun ω : ControlSpace n K ↦
      ∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) := by
    have hm_j := (measurable_uncurry_infoStateSeqFrom sys u hsys hu hσ₀_meas K le_rfl).mul
      ((hsys.2.2.2.2.2.2.2.2.comp measurable_snd).const_mul sys.μ).exp
    exact hm_j.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_snd.snd
  have hint_s : Integrable (fun ω : ControlSpace n K ↦
      ∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
      (refMeasure sys) := by
    refine (hint_base.const_mul eΦ).mono' hm_s.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_mul_exp_Phi_le sys hsys heΦ
      (infoStateSeqFrom_integrable sys u hsys hφHat hl hσ₀_meas hσ₀_int ω.2.2 K).1
  have hint_g : Integrable (fun ω : ControlSpace n K ↦
      ∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
      (refMeasure sys) := by
    refine ((hint_dist.const_mul eΦ).add (hint_base.const_mul eΦ)).mono'
      hm_g.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change _ ≤ eΦ * infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
        (infoStateSeqFrom sys u σ₀ ω.2.2 K) +
      eΦ * ∫ z, |infoStateSeqFrom sys u σ₀ ω.2.2 K z|
    have h1 := hpoint_y ω.2.2
    have h2 := abs_integral_mul_exp_Phi_le sys hsys heΦ
      (infoStateSeqFrom_integrable sys u hsys hφHat hl hσ₀_meas hσ₀_int ω.2.2 K).1
    linarith [abs_sub_abs_le_abs_sub
      (∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
      (∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))]
  calc
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀|
      = |∫ ω, ((∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) -
          (∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)))
          ∂(refMeasure sys)| := by
        rw [gaslightDMCostFrom_def, infoStateCostFrom_def, integral_sub hint_g hint_s]
    _ ≤ ∫ ω, |(∫ z, gaslightSeqFrom sys φo u σo₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) -
          (∫ z, infoStateSeqFrom sys u σ₀ ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))|
          ∂(refMeasure sys) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, eΦ * infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
          (infoStateSeqFrom sys u σ₀ ω.2.2 K) ∂(refMeasure sys) :=
        integral_mono (hint_g.sub hint_s).abs (hint_dist.const_mul eΦ) fun ω ↦ hpoint_y ω.2.2
    _ = eΦ * ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
          (infoStateSeqFrom sys u σ₀ ω.2.2 K) ∂(refMeasure sys) := integral_const_mul _ _

section Theorem2From

variable {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
  (φo : GaslightingEffort K) (u : CausalControl m K) (hu : ∀ k, Measurable (u k))
  (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
  {φHat l eΦ ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
  (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
  {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
  (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
  (hζ : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ)
  (hint_bound : Integrable (fun ω : ControlSpace n K ↦
    infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo ω.2.2 K le_rfl)
    (refMeasure sys))

include hsys hu hφo_nn hφo_meas hφHat hl heΦ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hζ hint_bound

/-- Optimal-value deviation bound relative to `infoStateDeviationBound` starting from arbitrary
initial states `σo₀` and `σ₀` (absolute-value form). -/
theorem abs_gaslightDMCostFrom_sub_infoStateCostFrom_le :
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀| ≤
      eΦ * ∫ ω, infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo
        ω.2.2 K le_rfl ∂(refMeasure sys) := by
  have heΦ_pos : 0 < eΦ := pos_ePhi_of_le sys heΦ
  have hm_dist : Measurable (fun ω : ControlSpace n K ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
        (infoStateSeqFrom sys u σ₀ ω.2.2 K)) :=
    (measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas K le_rfl).comp
      measurable_snd.snd
  have hint_dist : Integrable (fun ω : ControlSpace n K ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
        (infoStateSeqFrom sys u σ₀ ω.2.2 K)) (refMeasure sys) := by
    refine hint_bound.mono' hm_dist.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (infoStateDist_nonneg _ _)]
    exact infoState_deviation_bound sys hsys φo u hφo_nn hφHat hl hσo₀_meas hσo₀_int
      hσ₀_meas hσ₀_int ω.2.2 K le_rfl (hζ ω.2.2)
  calc
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀|
      ≤ eΦ * ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 K)
          (infoStateSeqFrom sys u σ₀ ω.2.2 K) ∂(refMeasure sys) :=
        abs_gaslightDMCostFrom_sub_infoStateCostFrom_le_expectation_dist sys hsys φo u hu
          hφo_nn hφo_meas hφHat hl heΦ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hint_dist
    _ ≤ eΦ * ∫ ω, infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo
          ω.2.2 K le_rfl ∂(refMeasure sys) := by
        refine mul_le_mul_of_nonneg_left ?_ heΦ_pos.le
        exact integral_mono hint_dist hint_bound fun ω ↦ infoState_deviation_bound sys hsys φo u
          hφo_nn hφHat hl hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int ω.2.2 K le_rfl (hζ ω.2.2)

/-- Optimal-value deviation bound relative to `infoStateDeviationBound` starting from `σo₀`, `σ₀`.
-/
theorem gaslightDMCostFrom_sub_infoStateCostFrom_le :
    gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀ ≤
      eΦ * ∫ ω, infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist σo₀ σ₀) φo
        ω.2.2 K le_rfl ∂(refMeasure sys) :=
  (le_abs_self _).trans (abs_gaslightDMCostFrom_sub_infoStateCostFrom_le sys hsys φo u hu
    hφo_nn hφo_meas hφHat hl heΦ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hζ hint_bound)

end Theorem2From

section Theorem2Rho

variable {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
  (φo : GaslightingEffort K) (u : CausalControl m K) (hu : ∀ k, Measurable (u k))
  (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
  {φHat l eΦ ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
  (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
  (hζ : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeq sys φo u y j.1 ξ| ≤ ζ)
  (hint_bound : Integrable (fun ω : ControlSpace n K ↦
    infoStateDeviationBound sys.φ (φHat * l) ζ 0 φo ω.2.2 K le_rfl) (refMeasure sys))

include hsys hu hφo_nn hφo_meas hφHat hl heΦ hζ hint_bound

/-- Specialization of optimal-value robustness to `sys.ρ` (absolute-value form). -/
theorem abs_gaslightDMCost_sub_infoStateCost_le :
    |gaslightDMCost sys φo u - infoStateCost sys u| ≤
      eΦ * ∫ ω, infoStateDeviationBound sys.φ (φHat * l) ζ 0 φo ω.2.2 K le_rfl
        ∂(refMeasure sys) := by
  have hint_bound' : Integrable (fun ω : ControlSpace n K ↦
      infoStateDeviationBound sys.φ (φHat * l) ζ (infoStateDist sys.ρ sys.ρ) φo ω.2.2 K le_rfl)
      (refMeasure sys) := by simpa only [infoStateDist_self] using hint_bound
  simpa only [gaslightDMCostFrom_rho, infoStateCostFrom_rho, infoStateDist_self] using
    abs_gaslightDMCostFrom_sub_infoStateCostFrom_le sys hsys φo u hu hφo_nn hφo_meas hφHat hl heΦ
      hsys.2.1.measurable hsys.2.1.integrable hsys.2.1.measurable hsys.2.1.integrable hζ hint_bound'

/-- Specialization of optimal-value robustness to the common initial density `sys.ρ`. -/
theorem gaslightDMCost_sub_infoStateCost_le :
    gaslightDMCost sys φo u - infoStateCost sys u ≤
      eΦ * ∫ ω, infoStateDeviationBound sys.φ (φHat * l) ζ 0 φo ω.2.2 K le_rfl
        ∂(refMeasure sys) :=
  (le_abs_self _).trans
    (abs_gaslightDMCost_sub_infoStateCost_le sys hsys φo u hu hφo_nn hφo_meas hφHat hl heΦ hζ
      hint_bound)

end Theorem2Rho

/-! ### Repaired optimal-value deviation bound under stealthy gaslighting -/

/-- Lebesgue measure `volume.real {y | φ y ≠ 0}` of the support of a density `φ : ℝ → ℝ`. -/
def supportMass (φ : ℝ → ℝ) : ℝ := volume.real {y | φ y ≠ 0}

lemma supportMass_def (φ : ℝ → ℝ) : supportMass φ = volume.real {y | φ y ≠ 0} := rfl

lemma supportMass_nonneg (φ : ℝ → ℝ) : 0 ≤ supportMass φ := ENNReal.toReal_nonneg

private lemma mul_div_self_eq_indicator (φ : ℝ → ℝ) (c : ℝ) :
    (fun y ↦ φ y * (c / φ y)) = {y | φ y ≠ 0}.indicator (fun _ ↦ c) := by
  classical
  ext y
  by_cases hy : φ y = 0
  · have hn : y ∉ {v | φ v ≠ 0} := by simp [hy]
    rw [hy, zero_mul, Set.indicator_of_notMem hn]
  · have hmem : y ∈ {v | φ v ≠ 0} := hy
    rw [Set.indicator_of_mem hmem, mul_div_cancel₀ c hy]

/-- When `{y | φ y ≠ 0}` has finite Lebesgue measure, `y ↦ φ y * (c / φ y)` is integrable. -/
lemma integrable_mul_div_self {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hsupp : volume {y | φ y ≠ 0} ≠ ⊤) (c : ℝ) :
    Integrable (fun y ↦ φ y * (c / φ y)) volume := by
  have hm : MeasurableSet {y | φ y ≠ 0} := (hφ_meas (measurableSet_singleton 0)).compl
  rw [mul_div_self_eq_indicator]
  exact (integrable_indicator_iff hm).mpr (integrableOn_const hsupp)

/-- Exact identity `∫ y, φ y * (c / φ y) = c * supportMass φ` for measurable `φ`. -/
lemma integral_mul_div_self {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (c : ℝ) :
    ∫ y, φ y * (c / φ y) = c * supportMass φ := by
  have hm : MeasurableSet {y | φ y ≠ 0} := (hφ_meas (measurableSet_singleton 0)).compl
  rw [mul_div_self_eq_indicator, integral_indicator_const c hm, smul_eq_mul, supportMass_def,
    mul_comm]

private lemma gaslightSeqFrom_congr_lt {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (σo₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    {y₁ y₂ : Fin K → ℝ} :
    ∀ k : ℕ, k ≤ K → (∀ i : Fin K, i.1 < k → y₁ i = y₂ i) →
      gaslightSeqFrom sys φo u σo₀ y₁ k = gaslightSeqFrom sys φo u σo₀ y₂ k
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    have hk' : k < K := hk
    rw [gaslightSeqFrom_succ_of_lt sys φo u σo₀ y₁ hk',
      gaslightSeqFrom_succ_of_lt sys φo u σo₀ y₂ hk']
    have ih := gaslightSeqFrom_congr_lt sys φo u σo₀ k (Nat.le_of_lt hk') fun i hi ↦
      h i (Nat.lt_succ_of_lt hi)
    have hy : y₁ ⟨k, hk'⟩ = y₂ ⟨k, hk'⟩ := h ⟨k, hk'⟩ (Nat.lt_succ_self k)
    have hobs : obsPrefix y₁ ⟨k, hk'⟩ = obsPrefix y₂ ⟨k, hk'⟩ := by
      ext j; exact h ⟨j.1, lt_trans j.2 hk'⟩ (Nat.lt_succ_of_lt j.2)
    rw [ih, hy, hobs]

private lemma infoStateSeqFrom_congr_lt {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) {y₁ y₂ : Fin K → ℝ}
    (k : ℕ) (hk : k ≤ K) (h : ∀ i : Fin K, i.1 < k → y₁ i = y₂ i) :
    infoStateSeqFrom sys u σ₀ y₁ k = infoStateSeqFrom sys u σ₀ y₂ k := by
  rw [← gaslightSeqFrom_eq_infoStateSeqFrom, ← gaslightSeqFrom_eq_infoStateSeqFrom]
  exact gaslightSeqFrom_congr_lt sys (fun _ ↦ sys.φ) u σ₀ k hk h

private lemma integral_refMeasure_snd_snd {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω : ControlSpace n K, f ω.2.2 ∂(refMeasure sys) =
      ∫ y : Fin K → ℝ, f y
        ∂(Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
  have mp := measurePreserving_refMeasure_snd_snd sys hsys
  have hm_proj : Measurable (fun ω : ControlSpace n K ↦ ω.2.2) := measurable_snd.comp measurable_snd
  rw [← mp.map_eq, integral_map hm_proj.aemeasurable hf.aestronglyMeasurable]

private lemma integrable_refMeasure_snd_snd_iff {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f) :
    Integrable (fun ω : ControlSpace n K ↦ f ω.2.2) (refMeasure sys) ↔
      Integrable f
        (Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
  have mp := measurePreserving_refMeasure_snd_snd sys hsys
  have hm_proj : Measurable (fun ω : ControlSpace n K ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have heq : (fun ω : ControlSpace n K ↦ f ω.2.2) = f ∘ (fun ω : ControlSpace n K ↦ ω.2.2) := rfl
  rw [heq, ← integrable_map_measure (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
    hm_proj.aemeasurable, mp.map_eq]

section Theorem3Base

variable {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
  (φo : GaslightingEffort K) (u : CausalControl m K) (hu : ∀ k, Measurable (u k))
  (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
  {φHat l ζ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
  (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
  {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
  (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
  (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
  (hζ_seq : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ)
  (hint_steal : ∀ j : Fin K, Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume)

include hsys hu hφo_nn hφo_meas hφHat hl hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq
  hint_steal

private lemma infoStateDist_pi_step {k : ℕ} (hk : k < K)
    (hint_k : Integrable (fun y : Fin K → ℝ ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k))
      (Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y))) :
    Integrable (fun y : Fin K → ℝ ↦ infoStateDist (gaslightSeqFrom sys φo u σo₀ y (k + 1))
        (infoStateSeqFrom sys u σ₀ y (k + 1)))
        (Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) ∧
      ∫ y : Fin K → ℝ, infoStateDist (gaslightSeqFrom sys φo u σo₀ y (k + 1))
          (infoStateSeqFrom sys u σ₀ y (k + 1))
          ∂(Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) ≤
        (φHat * l * supportMass sys.φ) * ∫ y : Fin K → ℝ, infoStateDist
            (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k)
            ∂(Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) +
          φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation (φo ⟨k, hk⟩) sys.φ y := by
  obtain ⟨K', hKK'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  subst hKK'
  have hφ := hsys.2.2.2.1; have := hφ.isProbabilityMeasure_withDensity
  let φM := volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)
  let piM := Measure.pi fun _ : Fin (K' + 1) ↦ φM
  let piM' := Measure.pi fun _ : Fin K' ↦ φM
  let idx : Fin (K' + 1) := ⟨k, hk⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ ℝ) idx).symm
  have mp : MeasurePreserving e (φM.prod piM') piM :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (K' + 1) ↦ φM) idx).symm
  let D : ℕ → (Fin (K' + 1) → ℝ) → ℝ := fun j y ↦
    infoStateDist (gaslightSeqFrom sys φo u σo₀ y j) (infoStateSeqFrom sys u σ₀ y j)
  let D_rest : (Fin K' → ℝ) → ℝ := fun p₂ ↦ D k (idx.insertNth (α := fun _ ↦ ℝ) 0 p₂)
  have he_apply : ∀ p : ℝ × (Fin K' → ℝ),
      e p = idx.insertNth (α := fun _ ↦ ℝ) p.1 p.2 := fun p ↦ by
    ext j; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hDk_eq : ∀ p : ℝ × (Fin K' → ℝ), D k (e p) = D_rest p.2 := fun p ↦ by
    have hcongr_i : ∀ i : Fin (K' + 1), i.1 < k →
        e p i = idx.insertNth (α := fun _ ↦ ℝ) 0 p.2 i := fun i hi ↦ by
      rw [he_apply p]
      have hne : i ≠ idx := fun heq ↦ by rw [congrArg Fin.val heq] at hi; exact lt_irrefl k hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
    simp only [D, D_rest]
    rw [gaslightSeqFrom_congr_lt sys φo u σo₀ k (Nat.le_of_lt hk) hcongr_i,
      infoStateSeqFrom_congr_lt sys u σ₀ k (Nat.le_of_lt hk) hcongr_i]
  have hy_eq : ∀ p : ℝ × (Fin K' → ℝ), e p idx = p.1 := fun p ↦ by
    rw [he_apply p, Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
  have hm_Dk := measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas k
    (Nat.le_of_lt hk)
  have hm_Dk1 := measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas
    (k + 1) hk
  have hm_D_rest : Measurable D_rest := hm_Dk.comp (by
    change Measurable (fun p₂ : Fin K' → ℝ ↦ idx.insertNth (α := fun _ ↦ ℝ) 0 p₂)
    have hfun : (fun p₂ : Fin K' → ℝ ↦ idx.insertNth (α := fun _ ↦ ℝ) 0 p₂) =
        fun p₂ ↦ e (0, p₂) := funext fun p₂ ↦ (he_apply (0, p₂)).symm
    rw [hfun]; exact e.measurable.comp (measurable_const.prodMk measurable_id))
  have hint_k_prod : Integrable (fun p : ℝ × (Fin K' → ℝ) ↦ D_rest p.2) (φM.prod piM') := by
    have hc : Integrable (fun p : ℝ × (Fin K' → ℝ) ↦ D k (e p)) (φM.prod piM') :=
      (mp.integrable_comp_emb e.measurableEmbedding).mpr hint_k
    simpa only [hDk_eq] using hc
  have hint_D_rest : Integrable D_rest piM' :=
    ((integrable_prod_iff (hm_D_rest.comp measurable_snd).aestronglyMeasurable).mp
      hint_k_prod).1.exists.elim fun _ hx ↦ hx
  have hint_inv_φM : Integrable (fun v : ℝ ↦ (φHat * l) / sys.φ v) φM := by
    rw [hφ.integrable_withDensity_iff]
    simpa [smul_eq_mul] using integrable_mul_div_self hφ.measurable hsupp (φHat * l)
  have hint_steal_φM : Integrable (fun v : ℝ ↦
      φHat * l * ζ * obsInvDeviation (φo idx) sys.φ v) φM := by
    rw [hφ.integrable_withDensity_iff]
    have heq : (fun v ↦ sys.φ v • (φHat * l * ζ * obsInvDeviation (φo idx) sys.φ v)) =
        fun v ↦ (φHat * l * ζ) * (sys.φ v * obsInvDeviation (φo idx) sys.φ v) := by
      ext v; rw [smul_eq_mul]; ring
    rw [heq]; exact (hint_steal idx).const_mul _
  have hint_term1 : Integrable (fun y : Fin (K' + 1) → ℝ ↦
      (φHat * l / sys.φ (y idx)) * D k y) piM := by
    refine (mp.integrable_comp_emb e.measurableEmbedding).mp ?_
    have heq : (fun p : ℝ × (Fin K' → ℝ) ↦ (φHat * l / sys.φ (e p idx)) * D k (e p)) =
        fun p ↦ ((φHat * l) / sys.φ p.1) * D_rest p.2 := by ext p; rw [hy_eq p, hDk_eq p]
    change Integrable (fun p ↦ (φHat * l / sys.φ (e p idx)) * D k (e p)) (φM.prod piM')
    rw [heq]; exact hint_inv_φM.mul_prod hint_D_rest
  have hint_term2 : Integrable (fun y : Fin (K' + 1) → ℝ ↦
      φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (y idx)) piM := by
    refine (mp.integrable_comp_emb e.measurableEmbedding).mp ?_
    have heq : (fun p : ℝ × (Fin K' → ℝ) ↦
        φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (e p idx)) =
        fun p ↦ φHat * l * ζ * obsInvDeviation (φo idx) sys.φ p.1 := by ext p; rw [hy_eq p]
    change Integrable (fun p ↦ φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (e p idx))
      (φM.prod piM')
    rw [heq]; exact hint_steal_φM.comp_fst piM'
  have hpoint : ∀ y : Fin (K' + 1) → ℝ,
      D (k + 1) y ≤ (φHat * l / sys.φ (y idx)) * D k y +
        φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (y idx) := fun y ↦
    infoState_deviation_one_step sys hsys φo u hφo_nn hφHat hl hσo₀_meas hσo₀_int
      hσ₀_meas hσ₀_int y hk (hζ_seq y idx hk)
  have hint_k1 : Integrable (D (k + 1)) piM := by
    refine (hint_term1.add hint_term2).mono' hm_Dk1.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (infoStateDist_nonneg _ _)]; exact hpoint y
  refine ⟨hint_k1, ?_⟩
  have hint_prod_step : ∫ y, D (k + 1) y ∂piM ≤
      ∫ y, (φHat * l / sys.φ (y idx)) * D k y ∂piM +
        ∫ y, φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (y idx) ∂piM :=
    (integral_mono hint_k1 (hint_term1.add hint_term2) hpoint).trans_eq
      (integral_add hint_term1 hint_term2)
  have hterm1_eq : ∫ y, (φHat * l / sys.φ (y idx)) * D k y ∂piM =
      (φHat * l * supportMass sys.φ) * ∫ y, D k y ∂piM := by
    rw [← mp.integral_comp e.measurableEmbedding]
    have heq : (fun p : ℝ × (Fin K' → ℝ) ↦ (φHat * l / sys.φ (e p idx)) * D k (e p)) =
        fun p ↦ ((φHat * l) / sys.φ p.1) * D_rest p.2 := by ext p; rw [hy_eq p, hDk_eq p]
    change ∫ p, (φHat * l / sys.φ (e p idx)) * D k (e p) ∂(φM.prod piM') = _
    rw [heq, integral_prod _ (hint_inv_φM.mul_prod hint_D_rest)]
    simp_rw [integral_const_mul]; rw [integral_mul_const]
    have hfirst : ∫ v : ℝ, (φHat * l) / sys.φ v ∂φM = φHat * l * supportMass sys.φ := by
      rw [hφ.integral_withDensity]; simp only [smul_eq_mul]
      exact integral_mul_div_self hφ.measurable (φHat * l)
    have hsecond : ∫ p₂ : Fin K' → ℝ, D_rest p₂ ∂piM' = ∫ y, D k y ∂piM := by
      symm; rw [← mp.integral_comp e.measurableEmbedding]
      have heq' : (fun p : ℝ × (Fin K' → ℝ) ↦ D k (e p)) = fun p ↦ D_rest p.2 := funext hDk_eq
      change ∫ p, D k (e p) ∂(φM.prod piM') = _; rw [heq', integral_prod_symm _ hint_k_prod]
      simp [integral_const]
    rw [hfirst, hsecond]
  have hterm2_eq : ∫ y, φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (y idx) ∂piM =
      φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation (φo idx) sys.φ y := by
    rw [← mp.integral_comp e.measurableEmbedding]
    have heq : (fun p : ℝ × (Fin K' → ℝ) ↦
        φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (e p idx)) =
        fun p ↦ φHat * l * ζ * obsInvDeviation (φo idx) sys.φ p.1 := by ext p; rw [hy_eq p]
    change ∫ p, φHat * l * ζ * obsInvDeviation (φo idx) sys.φ (e p idx) ∂(φM.prod piM') = _
    rw [heq, integral_prod _ (hint_steal_φM.comp_fst piM')]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hφ.integral_withDensity]
    have heq' : (fun x ↦ sys.φ x • (φHat * l * ζ * obsInvDeviation (φo idx) sys.φ x)) =
        fun x ↦ (φHat * l * ζ) * (sys.φ x * obsInvDeviation (φo idx) sys.φ x) := by
      ext x; rw [smul_eq_mul]; ring
    rw [heq', integral_const_mul]
  rw [hterm1_eq, hterm2_eq] at hint_prod_step; exact hint_prod_step

private lemma infoStateDist_pi_integrable_and_step (k : ℕ) (hk : k ≤ K) :
    Integrable (fun y : Fin K → ℝ ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ y k) (infoStateSeqFrom sys u σ₀ y k))
      (Measure.pi fun _ : Fin K ↦ volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)) := by
  induction k with
  | zero =>
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    simp only [gaslightSeqFrom_zero, infoStateSeqFrom_zero, integrable_const]
  | succ k ih =>
    exact (infoStateDist_pi_step sys hsys φo u hu hφo_nn hφo_meas hφHat hl hσo₀_meas hσo₀_int
      hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal hk (ih (Nat.le_of_lt hk))).1

/-- Integrability of `d_k` under `refMeasure sys` for all `k ≤ K` under finite support mass. -/
lemma integrable_infoStateDist_seq_of_ess (k : ℕ) (hk : k ≤ K) :
    Integrable (fun ω : ControlSpace n K ↦
      infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 k)
        (infoStateSeqFrom sys u σ₀ ω.2.2 k)) (refMeasure sys) := by
  rw [integrable_refMeasure_snd_snd_iff sys hsys
    (measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas k hk)]
  exact infoStateDist_pi_integrable_and_step sys hsys φo u hu hφo_nn hφo_meas hφHat hl
    hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal k hk

end Theorem3Base

section Theorem3Steps

variable {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
  (φo : GaslightingEffort K) (u : CausalControl m K) (hu : ∀ k, Measurable (u k))
  (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
  {φHat l ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
  (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (hζ : 0 < ζ)
  {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
  (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
  (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
  (hζ_seq : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ)
  (hint_steal : ∀ j : Fin K, Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume)
  (hsteal : ∀ j : Fin K, ∫ y, sys.φ y * obsInvDeviation (φo j) sys.φ y ≤ s / (φHat * l * ζ))

include hsys hu hφo_nn hφo_meas hφHat hl hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq
  hint_steal hsteal

/-- One-step expectation recurrence `𝔼^\dagger[d_{k+1}] ≤ (φHat * l * supportMass sys.φ) *
𝔼^\dagger[d_k] + s` under finite support mass and stagewise stealthiness. -/
theorem infoStateDeviation_refExpectation_step {k : ℕ} (hk : k < K) :
    ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 (k + 1))
        (infoStateSeqFrom sys u σ₀ ω.2.2 (k + 1)) ∂(refMeasure sys) ≤
      (φHat * l * supportMass sys.φ) *
        ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 k)
          (infoStateSeqFrom sys u σ₀ ω.2.2 k) ∂(refMeasure sys) + s := by
  have hint_pi := infoStateDist_pi_integrable_and_step sys hsys φo u hu hφo_nn hφo_meas hφHat hl
    hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal k (Nat.le_of_lt hk)
  have hstep := (infoStateDist_pi_step sys hsys φo u hu hφo_nn hφo_meas hφHat hl
    hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal hk hint_pi).2
  have hm_k := measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas k
    (Nat.le_of_lt hk)
  have hm_k1 := measurable_infoStateDist_seq sys φo u hsys hu hφo_meas hσo₀_meas hσ₀_meas
    (k + 1) hk
  rw [integral_refMeasure_snd_snd sys hsys hm_k1, integral_refMeasure_snd_snd sys hsys hm_k]
  have hc_pos : 0 < φHat * l * ζ :=
    mul_pos (mul_pos (pos_phiHat_of_le hsys hφHat) (pos_l_of_le sys hl)) hζ
  have hsteal_k : φHat * l * ζ * ∫ y, sys.φ y * obsInvDeviation (φo ⟨k, hk⟩) sys.φ y ≤ s :=
    (mul_le_mul_of_nonneg_left (hsteal ⟨k, hk⟩) hc_pos.le).trans_eq (mul_div_cancel₀ s hc_pos.ne')
  linarith

/-- Closed-form bound on `𝔼^\dagger[d_k]` for `k ≤ K` obtained by unrolling
`infoStateDeviation_refExpectation_step`. -/
theorem infoStateDeviation_refExpectation_bound (k : ℕ) (hk : k ≤ K) :
    ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 k)
        (infoStateSeqFrom sys u σ₀ ω.2.2 k) ∂(refMeasure sys) ≤
      (φHat * l * supportMass sys.φ) ^ k * infoStateDist σo₀ σ₀ +
        s * ∑ i ∈ Finset.range k, (φHat * l * supportMass sys.φ) ^ i := by
  induction k with
  | zero =>
    have := isProbabilityMeasure_refMeasure sys hsys.2.1 hsys.2.2.1 hsys.2.2.2.1
    simp [integral_const]
  | succ k ih =>
    have hstep := infoStateDeviation_refExpectation_step sys hsys φo u hu hφo_nn hφo_meas
      hφHat hl hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal hsteal hk
    let A := φHat * l * supportMass sys.φ
    have hA_nn : 0 ≤ A := mul_nonneg
      (mul_nonneg (pos_phiHat_of_le hsys hφHat).le (pos_l_of_le sys hl).le)
      (supportMass_nonneg sys.φ)
    have hmul : A * ∫ ω, infoStateDist (gaslightSeqFrom sys φo u σo₀ ω.2.2 k)
          (infoStateSeqFrom sys u σ₀ ω.2.2 k) ∂(refMeasure sys) + s ≤
        A * (A ^ k * infoStateDist σo₀ σ₀ + s * ∑ i ∈ Finset.range k, A ^ i) + s := by
      linarith [mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) hA_nn]
    refine hstep.trans (hmul.trans_eq ?_)
    have hsum : A * (∑ i ∈ Finset.range k, A ^ i) + 1 = ∑ i ∈ Finset.range (k + 1), A ^ i := by
      rw [Finset.mul_sum, Finset.sum_range_succ', pow_zero]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ (pow_succ' A i).symm)
    calc
      A * (A ^ k * infoStateDist σo₀ σ₀ + s * ∑ i ∈ Finset.range k, A ^ i) + s
        = (A * A ^ k) * infoStateDist σo₀ σ₀ + s * (A * (∑ i ∈ Finset.range k, A ^ i) + 1) := by
          ring
      _ = A ^ (k + 1) * infoStateDist σo₀ σ₀ + s * ∑ i ∈ Finset.range (k + 1), A ^ i := by
          rw [← pow_succ', hsum]

end Theorem3Steps

section Theorem3Main

variable {n m K : ℕ} (sys : ControlSystem n m K) (hsys : IsControlSystem sys)
  (φo : GaslightingEffort K) (u : CausalControl m K) (hu : ∀ k, Measurable (u k))
  (hφo_nn : ∀ j v, 0 ≤ φo j v) (hφo_meas : ∀ j, Measurable (φo j))
  {φHat l eΦ ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
  (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
  (hζ : 0 < ζ) {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
  (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
  (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
  (hζ_seq : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ)
  (hint_steal : ∀ j : Fin K, Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume)
  (hsteal : ∀ j : Fin K, ∫ y, sys.φ y * obsInvDeviation (φo j) sys.φ y ≤ s / (φHat * l * ζ))

include hsys hu hφo_nn hφo_meas hφHat hl heΦ hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp
  hζ_seq hint_steal hsteal

/-- Repaired optimal-value deviation bound under stealthy gaslighting (absolute-value form),
accounting for `supportMass sys.φ = volume.real {y | sys.φ y ≠ 0}` and the full geometric sum
`∑ i ∈ Finset.range K, (φHat * l * supportMass sys.φ) ^ i`. -/
theorem gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess :
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀| ≤
      eΦ * ((φHat * l * supportMass sys.φ) ^ K * infoStateDist σo₀ σ₀ +
        s * ∑ i ∈ Finset.range K, (φHat * l * supportMass sys.φ) ^ i) := by
  have hint_dist := integrable_infoStateDist_seq_of_ess sys hsys φo u hu hφo_nn hφo_meas
    hφHat hl hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal K le_rfl
  have hcost := abs_gaslightDMCostFrom_sub_infoStateCostFrom_le_expectation_dist sys hsys φo u hu
    hφo_nn hφo_meas hφHat hl heΦ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hint_dist
  have hbound := infoStateDeviation_refExpectation_bound sys hsys φo u hu hφo_nn hφo_meas
    hφHat hl hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint_steal hsteal K le_rfl
  exact hcost.trans (mul_le_mul_of_nonneg_left hbound (pos_ePhi_of_le sys heΦ).le)

/-- One-sided repaired optimal-value deviation bound under stealthy gaslighting. -/
theorem gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess_one_sided :
    gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀ ≤
      eΦ * ((φHat * l * supportMass sys.φ) ^ K * infoStateDist σo₀ σ₀ +
        s * ∑ i ∈ Finset.range K, (φHat * l * supportMass sys.φ) ^ i) :=
  (le_abs_self _).trans (gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess sys hsys φo u hu
    hφo_nn hφo_meas hφHat hl heΦ hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq
    hint_steal hsteal)

/-- Unit-support-mass specialization (`volume.real {y | sys.φ y ≠ 0} = 1`) of the repaired
optimal-value deviation bound under stealthy gaslighting. -/
theorem gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess_unit_support
    (hM : volume.real {y | sys.φ y ≠ 0} = 1) :
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀| ≤
      eΦ * ((φHat * l) ^ K * infoStateDist σo₀ σ₀ +
        s * ∑ i ∈ Finset.range K, (φHat * l) ^ i) := by
  simpa [supportMass_def, hM] using gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess sys hsys φo u
    hu hφo_nn hφo_meas hφHat hl heΦ hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq
    hint_steal hsteal

end Theorem3Main

/-- Repaired optimal-value deviation bound under stealthy gaslighting expressed via the
support-restricted divergence `∫ y in {φ ≠ 0}, |φ(y) / φo_j(y) - 1| dy ≤ s / (φHat * l * ζ)`
and absolute continuity `φ ≪ φo_j`. -/
theorem gaslightDMCostFrom_sub_infoStateCostFrom_le_of_support_stealthDivergence {n m K : ℕ}
    (sys : ControlSystem n m K) (hsys : IsControlSystem sys) (φo : GaslightingEffort K)
    (u : CausalControl m K) (hu : ∀ k, Measurable (u k)) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) (hφo_abs : ∀ j y, φo j y = 0 → sys.φ y = 0)
    {φHat l eΦ ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (hζ : 0 < ζ) {σo₀ σ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσo₀_meas : Measurable σo₀) (hσo₀_int : Integrable σo₀ volume)
    (hσ₀_meas : Measurable σ₀) (hσ₀_int : Integrable σ₀ volume)
    (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
    (hζ_seq : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeqFrom sys φo u σo₀ y j.1 ξ| ≤ ζ)
    (hint : ∀ j : Fin K, IntegrableOn (fun y ↦ |sys.φ y / φo j y - 1|) {y | sys.φ y ≠ 0} volume)
    (hsteal : ∀ j : Fin K,
      (∫ y in {y | sys.φ y ≠ 0}, |sys.φ y / φo j y - 1|) ≤ s / (φHat * l * ζ)) :
    |gaslightDMCostFrom sys φo u σo₀ - infoStateCostFrom sys u σ₀| ≤
      eΦ * ((φHat * l * supportMass sys.φ) ^ K * infoStateDist σo₀ σ₀ +
        s * ∑ i ∈ Finset.range K, (φHat * l * supportMass sys.φ) ^ i) := by
  have hm_supp : MeasurableSet {y | sys.φ y ≠ 0} :=
    (hsys.2.2.2.1.measurable (measurableSet_singleton 0)).compl
  have heq : ∀ j : Fin K, (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) =
      {y | sys.φ y ≠ 0}.indicator fun y ↦ |sys.φ y / φo j y - 1| := fun j ↦
    funext fun y ↦ mul_obsInvDeviation_eq_indicator hsys.2.2.2.1.nonneg (hφo_abs j) y
  have hint' : ∀ j : Fin K,
      Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume := fun j ↦ by
    rw [heq j]; exact (integrable_indicator_iff hm_supp).mpr (hint j)
  have hsteal' : ∀ j : Fin K,
      ∫ y, sys.φ y * obsInvDeviation (φo j) sys.φ y ≤ s / (φHat * l * ζ) := fun j ↦ by
    rw [heq j, integral_indicator hm_supp]; exact hsteal j
  exact gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess sys hsys φo u hu hφo_nn hφo_meas
    hφHat hl heΦ hζ hσo₀_meas hσo₀_int hσ₀_meas hσ₀_int hsupp hζ_seq hint' hsteal'

/-- Specialization of the repaired optimal-value deviation bound under stealthy gaslighting to the
common initial density `sys.ρ` (where `infoStateDist sys.ρ sys.ρ = 0`). -/
theorem gaslightDMCost_sub_infoStateCost_le_of_ess {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : GaslightingEffort K) (u : CausalControl m K)
    (hu : ∀ k, Measurable (u k)) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l eΦ ζ s : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (hζ : 0 < ζ) (hsupp : volume {y | sys.φ y ≠ 0} ≠ ⊤)
    (hζ_seq : ∀ y (j : Fin K), j.1 < K → ∫ ξ, |gaslightSeq sys φo u y j.1 ξ| ≤ ζ)
    (hint_steal : ∀ j : Fin K, Integrable (fun y ↦ sys.φ y * obsInvDeviation (φo j) sys.φ y) volume)
    (hsteal : ∀ j : Fin K, ∫ y, sys.φ y * obsInvDeviation (φo j) sys.φ y ≤ s / (φHat * l * ζ)) :
    |gaslightDMCost sys φo u - infoStateCost sys u| ≤
      eΦ * (s * ∑ i ∈ Finset.range K, (φHat * l * supportMass sys.φ) ^ i) := by
  simpa only [gaslightDMCostFrom_rho, infoStateCostFrom_rho, infoStateDist_self, mul_zero,
    zero_add] using gaslightDMCostFrom_sub_infoStateCostFrom_le_of_ess sys hsys φo u hu hφo_nn
    hφo_meas hφHat hl heΦ hζ hsys.2.1.measurable hsys.2.1.integrable hsys.2.1.measurable
    hsys.2.1.integrable hsupp hζ_seq hint_steal hsteal

end

end Papers.arxiv_2304_01134
