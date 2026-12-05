module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "Isotonic
   Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale
   Parameters of a Bivariate Distribution: A Unified Study", arXiv:2301.00690,
   https://arxiv.org/abs/2301.00690. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.00690/README.md.
-/

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Analysis.Convex.LogConvex
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.Decision.Admissibility.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Preliminaries for Order-Restricted Bivariate Location/Scale Estimation

Foundational definitions and preliminary results from Section 2 of Garg and Misra
(`arXiv:2301.00690`, `Paper5.tex`):

- **Log-concavity and log-convexity on convex sets** (`Definition 2.2`): `IsLogConcaveOn`
  (matching `h : D → [0, ∞)` in `Definition 2.2`, bridged to `Convex.LogConcaveOn` on strictly
  positive domains and `TauCeti.LogConcave` on `univ`) and `Convex.LogConvexOn` (from
  `PaperLib.Analysis.Convex.LogConvex`).
- **Cross-ratio characterization on open intervals** (`Property P1`, `\eqref{eq:2.1}`):
  `isLogConcaveOn_Ioo_iff_cross_mul` and `isLogConvexOn_Ioo_iff_cross_mul`.
- **Expectation inequalities under stochastic dominance** (`Proposition 2.1`):
  `integral_le_of_isStochasticallyDominated_left_mono`,
  `integral_le_of_isStochasticallyDominated_right_mono`,
  `integral_le_of_isStochasticallyDominated_left_anti`, and
  `integral_le_of_isStochasticallyDominated_right_anti`.
- **Frequentist risk and class admissibility bridge**: connecting bivariate point estimators under
  Lebesgue density models to `ProbabilityTheory.RiskDominates`,
  `ProbabilityTheory.StrictlyRiskDominates`, and `ProbabilityTheory.IsAdmissibleEstimator`.

## Main declarations

- `Papers.«arxiv-2301.00690».IsLogConcaveOn` (and `Convex.LogConvexOn` from `PaperLib`)
- `Papers.«arxiv-2301.00690».isLogConcaveOn_Ioo_iff_cross_mul`,
  `Papers.«arxiv-2301.00690».isLogConvexOn_Ioo_iff_cross_mul`
- `Papers.«arxiv-2301.00690».integral_le_of_isStochasticallyDominated_left_mono`,
  `Papers.«arxiv-2301.00690».integral_le_of_isStochasticallyDominated_right_mono`,
  `Papers.«arxiv-2301.00690».integral_le_of_isStochasticallyDominated_left_anti`,
  `Papers.«arxiv-2301.00690».integral_le_of_isStochasticallyDominated_right_anti`
- `Papers.«arxiv-2301.00690».densityMeasure`, `Papers.«arxiv-2301.00690».densityRisk`,
  `Papers.«arxiv-2301.00690».IsAdmissibleInClass`

## Source correspondence

- `Definition 2.2` (`Paper5.tex:101-102`): `IsLogConcaveOn`, `Convex.LogConvexOn`.
- `Property P1` (`Paper5.tex:104-108`, `\eqref{eq:2.1}`): `isLogConcaveOn_Ioo_iff_cross_mul`,
  `isLogConvexOn_Ioo_iff_cross_mul`.
- `Proposition 2.1` (`Paper5.tex:116-119`):
  `integral_le_of_isStochasticallyDominated_left_mono`,
  `integral_le_of_isStochasticallyDominated_right_mono`,
  `integral_le_of_isStochasticallyDominated_left_anti`,
  `integral_le_of_isStochasticallyDominated_right_anti`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_00690

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### Definition 2.2: Log-Concave and Log-Convex Functions on Convex Sets -/

section LogConcaveConvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A nonnegative function `h : E → ℝ` is **log-concave** on a convex set `D : Set E` if
`h x ^ α * h y ^ (1 - α) ≤ h (α • x + (1 - α) • y)` for all `x, y ∈ D` and `α ∈ [0, 1]`.
Unlike `Convex.LogConcaveOn` (which requires `0 < h x` on `D`), this follows `Definition 2.2`
by allowing `0 ≤ h x`. -/
def IsLogConcaveOn (D : Set E) (h : E → ℝ) : Prop :=
  Convex ℝ D ∧ (∀ x ∈ D, 0 ≤ h x) ∧
    ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 →
      h x ^ α * h y ^ (1 - α) ≤ h (α • x + (1 - α) • y)

/-- Unfolding lemma for `IsLogConcaveOn`. -/
theorem isLogConcaveOn_def (D : Set E) (h : E → ℝ) :
    IsLogConcaveOn D h =
      (Convex ℝ D ∧ (∀ x ∈ D, 0 ≤ h x) ∧
        ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ 1 →
          h x ^ α * h y ^ (1 - α) ≤ h (α • x + (1 - α) • y)) := rfl

/-- Characterization of `IsLogConcaveOn` for a strictly positive function on `D` via concavity
of `Real.log ∘ h` on `D`. -/
theorem isLogConcaveOn_iff_concaveOn_log {D : Set E} {h : E → ℝ} (hpos : ∀ x ∈ D, 0 < h x) :
    IsLogConcaveOn D h ↔ Convex ℝ D ∧ ConcaveOn ℝ D (Real.log ∘ h) := by
  refine ⟨fun ⟨hconv, _, hlc⟩ ↦ ⟨hconv, hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun ⟨hconv, hconc⟩ ↦ ⟨hconv, fun x hx ↦ (hpos x hx).le, fun x y hx hy α hα0 hα1 ↦ ?_⟩⟩
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have h1 := hlc hx hy ha (by linarith)
    have hlog := Real.log_le_log (mul_pos (rpow_pos_of_pos (hpos x hx) a)
      (rpow_pos_of_pos (hpos y hy) (1 - a))) h1
    rwa [Real.log_mul (rpow_pos_of_pos (hpos x hx) a).ne'
      (rpow_pos_of_pos (hpos y hy) (1 - a)).ne',
      Real.log_rpow (hpos x hx), Real.log_rpow (hpos y hy)] at hlog
  · have hmem : α • x + (1 - α) • y ∈ D := hconv hx hy hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
    have h1 := hconc.2 hx hy hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
    simp only [Function.comp_apply, smul_eq_mul] at h1
    rw [← Real.log_rpow (hpos x hx), ← Real.log_rpow (hpos y hy),
      ← Real.log_mul (rpow_pos_of_pos (hpos x hx) α).ne'
        (rpow_pos_of_pos (hpos y hy) (1 - α)).ne'] at h1
    exact (Real.log_le_log_iff (mul_pos (rpow_pos_of_pos (hpos x hx) α)
      (rpow_pos_of_pos (hpos y hy) (1 - α))) (hpos _ hmem)).1 h1

/-- On a strictly positive domain, `IsLogConcaveOn` coincides with `Convex.LogConcaveOn` from
`PaperLib.Analysis.Convex.LogConcave`. -/
theorem isLogConcaveOn_iff_convex_logConcaveOn_of_pos {D : Set E} {h : E → ℝ}
    (hpos : ∀ x ∈ D, 0 < h x) :
    IsLogConcaveOn D h ↔ Convex.LogConcaveOn D h := by
  rw [isLogConcaveOn_iff_concaveOn_log hpos]
  refine ⟨fun ⟨_, hconc⟩ ↦ Convex.ConcaveOn.logConcaveOn_of_log hpos hconc,
    fun hlc ↦ ⟨hlc.convex, hlc.concaveOn_log⟩⟩

/-- Bridge between `IsLogConcaveOn univ h` and `TauCeti.LogConcave (ENNReal.ofReal ∘ h)`. -/
theorem isLogConcaveOn_univ_iff_tauCeti {h : E → ℝ} (hnn : ∀ x, 0 ≤ h x) :
    IsLogConcaveOn univ h ↔ TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (h x)) := by
  rw [TauCeti.logConcave_def]
  refine ⟨fun ⟨_, _, hlc⟩ x y a b ha hb hab ↦ ?_,
    fun hlc ↦ ⟨convex_univ, fun x _ ↦ hnn x, fun x y _ _ α hα0 hα1 ↦ ?_⟩⟩
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) ha,
      ENNReal.ofReal_rpow_of_nonneg (hnn y) (by linarith),
      ← ENNReal.ofReal_mul (rpow_nonneg (hnn x) a)]
    exact ENNReal.ofReal_le_ofReal (hlc (mem_univ x) (mem_univ y) ha (by linarith))
  · have h1 := @hlc x y α (1 - α) hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) hα0,
      ENNReal.ofReal_rpow_of_nonneg (hnn y) (sub_nonneg.2 hα1),
      ← ENNReal.ofReal_mul (rpow_nonneg (hnn x) α)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hnn _)).1 h1

end LogConcaveConvex

/-! ### Property P1: Cross-Ratio Characterization on an Open Interval -/

section PropertyP1

private lemma dyadic_convex_of_midpoint {s : Set ℝ} (hs : Convex ℝ s) {φ : ℝ → ℝ}
    (hmid : ∀ x ∈ s, ∀ y ∈ s, φ ((x + y) / 2) ≤ (φ x + φ y) / 2) :
    ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ x ∈ s, ∀ y ∈ s,
      let t : ℝ := (k : ℝ) / (2 ^ n : ℝ)
      φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y := by
  intro n
  induction n with
  | zero =>
    intro k hk x hx y hy
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp
  | succ n ih =>
    intro k hk x hx y hy
    by_cases hkeven : Even k
    · obtain ⟨m, rfl⟩ := hkeven
      have hm : m ≤ 2 ^ n := by
        have h2m : 2 * m ≤ 2 * 2 ^ n := by
          rw [pow_succ'] at hk
          omega
        omega
      have h_eq : ((m + m : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (m : ℝ) / (2 ^ n : ℝ) := by
        push_cast
        rw [pow_succ']
        ring
      simpa only [h_eq] using ih m hm x hx y hy
    · have hkodd : Odd k := Nat.not_even_iff_odd.1 hkeven
      obtain ⟨m, rfl⟩ := hkodd
      have hm1 : m + 1 ≤ 2 ^ n := by
        have h2m : 2 * m + 1 ≤ 2 * 2 ^ n := by
          rw [pow_succ'] at hk
          omega
        omega
      have hm0 : m ≤ 2 ^ n := Nat.le_of_succ_le hm1
      set t₁ : ℝ := (m : ℝ) / (2 ^ n : ℝ)
      set t₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
      set t : ℝ := ((2 * m + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ)
      have ht_avg : t = (t₁ + t₂) / 2 := by
        dsimp [t, t₁, t₂]
        push_cast
        rw [pow_succ']
        ring
      have h1_mem : (1 - t₁) * x + t₁ * y ∈ s := by
        have ht₁0 : 0 ≤ t₁ := by positivity
        have ht₁1 : t₁ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm0)
        simpa [smul_eq_mul] using hs hx hy (sub_nonneg.2 ht₁1) ht₁0 (sub_add_cancel 1 t₁)
      have h2_mem : (1 - t₂) * x + t₂ * y ∈ s := by
        have ht₂0 : 0 ≤ t₂ := by positivity
        have ht₂1 : t₂ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm1)
        simpa [smul_eq_mul] using hs hx hy (sub_nonneg.2 ht₂1) ht₂0 (sub_add_cancel 1 t₂)
      have hmid_pt : ((1 - t₁) * x + t₁ * y + ((1 - t₂) * x + t₂ * y)) / 2 =
          (1 - t) * x + t * y := by
        rw [ht_avg]
        ring
      calc φ ((1 - t) * x + t * y)
          = φ (((1 - t₁) * x + t₁ * y + ((1 - t₂) * x + t₂ * y)) / 2) := by rw [hmid_pt]
        _ ≤ (φ ((1 - t₁) * x + t₁ * y) + φ ((1 - t₂) * x + t₂ * y)) / 2 :=
              hmid _ h1_mem _ h2_mem
        _ ≤ ((1 - t₁) * φ x + t₁ * φ y + ((1 - t₂) * φ x + t₂ * φ y)) / 2 := by
              linarith [ih m hm0 x hx y hy, ih (m + 1) hm1 x hx y hy]
        _ = (1 - t) * φ x + t * φ y := by
              rw [ht_avg]
              ring

private lemma convexOn_of_midpoint_continuousOn {s : Set ℝ} (hs : Convex ℝ s) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, φ ((x + y) / 2) ≤ (φ x + φ y) / 2) :
    ConvexOn ℝ s φ := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  let t : ℕ → ℝ := fun n ↦ (Nat.floor ((1 - a) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ)
  have ht_bounds : ∀ n : ℕ, 0 ≤ t n ∧ t n ≤ 1 ∧ (1 - a) - 1 / (2 ^ n : ℝ) ≤ t n ∧ t n ≤ 1 - a := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hfl_nonneg : (0 : ℝ) ≤ Nat.floor ((1 - a) * (2 ^ n : ℝ)) := by positivity
    have hfl_le : (Nat.floor ((1 - a) * (2 ^ n : ℝ)) : ℝ) ≤ (1 - a) * (2 ^ n : ℝ) :=
      Nat.floor_le (by positivity)
    have hlt_fl : (1 - a) * (2 ^ n : ℝ) - 1 < (Nat.floor ((1 - a) * (2 ^ n : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - a) * (2 ^ n : ℝ))]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hpow]
      nlinarith
    · rw [le_div_iff₀ hpow]
      nlinarith [one_div_mul_cancel hpow.ne']
    · exact (div_le_iff₀ hpow).2 hfl_le
  have ht_tendsto : Tendsto t atTop (nhds (1 - a)) := by
    have hpow_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 ^ n : ℝ)) atTop (nhds 0) := by
      simpa only [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ (1 - a) - 1 / (2 ^ n : ℝ))
      (h := fun _ ↦ 1 - a) ?_ tendsto_const_nhds
      (fun n ↦ (ht_bounds n).2.2.1) (fun n ↦ (ht_bounds n).2.2.2)
    simpa using tendsto_const_nhds.sub hpow_tendsto
  let p : ℕ → ℝ := fun n ↦ (1 - t n) * x + t n * y
  have hp_mem : ∀ n : ℕ, p n ∈ s := fun n ↦ by
    simpa [p, smul_eq_mul] using
      hs hx hy (sub_nonneg.2 (ht_bounds n).2.1) (ht_bounds n).1 (sub_add_cancel 1 (t n))
  have hp_tendsto : Tendsto p atTop (nhds (a * x + (1 - a) * y)) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) * x + t n * y) atTop
        (nhds ((1 - (1 - a)) * x + (1 - a) * y)) :=
      ((tendsto_const_nhds.sub ht_tendsto).mul_const x).add (ht_tendsto.mul_const y)
    simpa [p] using h1
  have ha_mem : a * x + (1 - a) * y ∈ s := by
    simpa [smul_eq_mul] using hs hx hy ha (sub_nonneg.2 ha1) (add_sub_cancel a 1)
  have hp_within : Tendsto p atTop (nhdsWithin (a * x + (1 - a) * y) s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tendsto
      (Eventually.of_forall hp_mem)
  have h_lhs : Tendsto (fun n ↦ φ (p n)) atTop (nhds (φ (a * x + (1 - a) * y))) :=
    (hcont _ ha_mem).tendsto.comp hp_within
  have h_rhs : Tendsto (fun n ↦ (1 - t n) * φ x + t n * φ y) atTop
      (nhds (a * φ x + (1 - a) * φ y)) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) * φ x + t n * φ y) atTop
        (nhds ((1 - (1 - a)) * φ x + (1 - a) * φ y)) :=
      ((tendsto_const_nhds.sub ht_tendsto).mul_const (φ x)).add (ht_tendsto.mul_const (φ y))
    simpa using h1
  have h_le : ∀ n : ℕ, φ (p n) ≤ (1 - t n) * φ x + t n * φ y := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hk_le : Nat.floor ((1 - a) * (2 ^ n : ℝ)) ≤ 2 ^ n := by
      have : (Nat.floor ((1 - a) * (2 ^ n : ℝ)) : ℝ) ≤ (2 ^ n : ℝ) := by
        nlinarith [(ht_bounds n).2.2.2, div_mul_cancel₀ (Nat.floor ((1 - a) * (2 ^ n : ℝ)) : ℝ)
          hpow.ne']
      exact_mod_cast this
    exact dyadic_convex_of_midpoint hs hmid n _ hk_le x hx y hy
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall h_le)

private lemma concaveOn_secant_le {s : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ s φ)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ ∈ s) (hy₂ : y₂ ∈ s)
    (hx₁y₁ : x₁ ≤ y₁) (hx₂y₂ : x₂ ≤ y₂) (hx₁₂ : x₁ < x₂) (hy₁₂ : y₁ < y₂) :
    (φ y₂ - φ y₁) / (y₂ - y₁) ≤ (φ x₂ - φ x₁) / (x₂ - x₁) := by
  have h_left : (φ y₂ - φ x₁) / (y₂ - x₁) ≤ (φ x₂ - φ x₁) / (x₂ - x₁) := by
    rcases hx₂y₂.eq_or_lt with rfl | h2
    · exact le_rfl
    · have hadj := hconc.slope_anti_adjacent hx₁ hy₂ hx₁₂ h2
      set s₁ := (φ x₂ - φ x₁) / (x₂ - x₁)
      set s₂ := (φ y₂ - φ x₂) / (y₂ - x₂)
      have hs1 : φ x₂ - φ x₁ = s₁ * (x₂ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hx₁₂.ne')).symm
      have hs2 : φ y₂ - φ x₂ = s₂ * (y₂ - x₂) := (div_mul_cancel₀ _ (sub_ne_zero.2 h2.ne')).symm
      rw [div_le_iff₀ (sub_pos.2 (hx₁₂.trans h2))]
      nlinarith [sub_pos.2 hx₁₂, sub_pos.2 h2]
  have h_right : (φ y₂ - φ y₁) / (y₂ - y₁) ≤ (φ y₂ - φ x₁) / (y₂ - x₁) := by
    rcases hx₁y₁.eq_or_lt with rfl | h1
    · exact le_rfl
    · have hadj := hconc.slope_anti_adjacent hx₁ hy₂ h1 hy₁₂
      set s₁ := (φ y₁ - φ x₁) / (y₁ - x₁)
      set s₂ := (φ y₂ - φ y₁) / (y₂ - y₁)
      have hs1 : φ y₁ - φ x₁ = s₁ * (y₁ - x₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 h1.ne')).symm
      have hs2 : φ y₂ - φ y₁ = s₂ * (y₂ - y₁) := (div_mul_cancel₀ _ (sub_ne_zero.2 hy₁₂.ne')).symm
      rw [le_div_iff₀ (sub_pos.2 (h1.trans hy₁₂))]
      nlinarith [sub_pos.2 h1, sub_pos.2 hy₁₂]
  exact h_right.trans h_left

/-- **Property P1 (log-concave case, `\eqref{eq:2.1}`)**: A continuous density `g : ℝ → ℝ` strictly
positive on `(a, b)` is log-concave on `(a, b)` if and only if
`g (x₁ - δ) * g x₂ ≤ g x₁ * g (x₂ - δ)` for all `0 < δ < b - a` and `a + δ < x₁ < x₂ < b`. -/
theorem isLogConcaveOn_Ioo_iff_cross_mul {a b : ℝ} {g : ℝ → ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) (hcont : ContinuousOn g (Ioo a b)) :
    IsLogConcaveOn (Ioo a b) g ↔
      ∀ ⦃δ x₁ x₂ : ℝ⦄, 0 < δ → δ < b - a → a + δ < x₁ → x₁ < x₂ → x₂ < b →
        g (x₁ - δ) * g x₂ ≤ g x₁ * g (x₂ - δ) := by
  rw [isLogConcaveOn_iff_concaveOn_log hpos]
  refine ⟨fun ⟨_, hconc⟩ δ x₁ x₂ hδ _ hx₁ hx₁₂ hx₂ ↦ ?_, fun hcross ↦ ⟨convex_Ioo a b, ?_⟩⟩
  · have hx₁δ : x₁ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂_mem : x₂ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hsl := concaveOn_secant_le hconc hx₁δ hx₂_mem
      (by linarith : x₁ - δ ≤ x₂ - δ) (by linarith : x₁ ≤ x₂)
      (by linarith : x₁ - δ < x₁) (by linarith : x₂ - δ < x₂)
    simp only [Function.comp_apply, sub_sub_cancel] at hsl
    have hdiff : Real.log (g x₂) - Real.log (g (x₂ - δ)) ≤
        Real.log (g x₁) - Real.log (g (x₁ - δ)) :=
      (div_le_div_iff_of_pos_right hδ).1 hsl
    have hx₂δ : x₂ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₁_mem : x₁ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hlog_le : Real.log (g (x₁ - δ) * g x₂) ≤ Real.log (g x₁ * g (x₂ - δ)) := by
      rw [Real.log_mul (hpos _ hx₁δ).ne' (hpos _ hx₂_mem).ne',
        Real.log_mul (hpos _ hx₁_mem).ne' (hpos _ hx₂δ).ne']
      linarith
    exact (Real.log_le_log_iff (mul_pos (hpos _ hx₁δ) (hpos _ hx₂_mem))
      (mul_pos (hpos _ hx₁_mem) (hpos _ hx₂δ))).1 hlog_le
  · rw [← neg_convexOn_iff]
    refine convexOn_of_midpoint_continuousOn (convex_Ioo a b) ?_ fun x hx y hy ↦ ?_
    · intro x hx
      exact ((Real.continuousAt_log (hpos x hx).ne').comp_continuousWithinAt (hcont x hx)).neg
    · rcases lt_trichotomy x y with hxy | rfl | hyx
      · set δ := (y - x) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hδba : δ < b - a := by dsimp [δ]; linarith [hx.1, hy.2]
        have hx₁_mem : (x + y) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
        have had : a + δ < (x + y) / 2 := by dsimp [δ]; linarith [hx.1]
        have hlt : (x + y) / 2 < y := by linarith
        have hcr := hcross hδ hδba had hlt hy.2
        have h1 : (x + y) / 2 - δ = x := by ring
        have h2 : y - δ = (x + y) / 2 := by ring
        rw [h1, h2] at hcr
        have hlog := (Real.log_le_log_iff (mul_pos (hpos x hx) (hpos y hy))
          (mul_pos (hpos _ hx₁_mem) (hpos _ hx₁_mem))).2 hcr
        rw [Real.log_mul (hpos x hx).ne' (hpos y hy).ne',
          Real.log_mul (hpos _ hx₁_mem).ne' (hpos _ hx₁_mem).ne'] at hlog
        simp only [Pi.neg_apply, Function.comp_apply]
        linarith
      · simp
      · set δ := (x - y) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hδba : δ < b - a := by dsimp [δ]; linarith [hy.1, hx.2]
        have hx₁_mem : (x + y) / 2 ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hx.2]⟩
        have had : a + δ < (x + y) / 2 := by dsimp [δ]; linarith [hy.1]
        have hlt : (x + y) / 2 < x := by linarith
        have hcr := hcross hδ hδba had hlt hx.2
        have h1 : (x + y) / 2 - δ = y := by ring
        have h2 : x - δ = (x + y) / 2 := by ring
        rw [h1, h2] at hcr
        have hlog := (Real.log_le_log_iff (mul_pos (hpos y hy) (hpos x hx))
          (mul_pos (hpos _ hx₁_mem) (hpos _ hx₁_mem))).2 hcr
        rw [Real.log_mul (hpos y hy).ne' (hpos x hx).ne',
          Real.log_mul (hpos _ hx₁_mem).ne' (hpos _ hx₁_mem).ne'] at hlog
        simp only [Pi.neg_apply, Function.comp_apply]
        linarith

/-- **Property P1 (log-convex case, `\eqref{eq:2.1}`)**: A continuous density `g : ℝ → ℝ` strictly
positive on `(a, b)` is log-convex on `(a, b)` if and only if
`g x₁ * g (x₂ - δ) ≤ g (x₁ - δ) * g x₂` for all `0 < δ < b - a` and `a + δ < x₁ < x₂ < b`. -/
theorem isLogConvexOn_Ioo_iff_cross_mul {a b : ℝ} {g : ℝ → ℝ}
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) (hcont : ContinuousOn g (Ioo a b)) :
    Convex.LogConvexOn (Ioo a b) g ↔
      ∀ ⦃δ x₁ x₂ : ℝ⦄, 0 < δ → δ < b - a → a + δ < x₁ → x₁ < x₂ → x₂ < b →
        g x₁ * g (x₂ - δ) ≤ g (x₁ - δ) * g x₂ := by
  have hinv_pos : ∀ x ∈ Ioo a b, 0 < (g x)⁻¹ := fun x hx ↦ inv_pos.2 (hpos x hx)
  have hinv_cont : ContinuousOn (fun x ↦ (g x)⁻¹) (Ioo a b) :=
    fun x hx ↦ (hcont x hx).inv₀ (hpos x hx).ne'
  have h_equiv : Convex.LogConvexOn (Ioo a b) g ↔
      IsLogConcaveOn (Ioo a b) (fun x ↦ (g x)⁻¹) := by
    rw [Convex.logConvexOn_iff_convexOn_log hpos, isLogConcaveOn_iff_concaveOn_log hinv_pos]
    have hcomp : Real.log ∘ (fun x ↦ (g x)⁻¹) = -(fun x ↦ Real.log (g x)) := by
      ext x
      simp [Real.log_inv]
    rw [hcomp, neg_concaveOn_iff]
    exact ⟨fun h ↦ ⟨convex_Ioo a b, h⟩, fun h ↦ h.2⟩
  rw [h_equiv, isLogConcaveOn_Ioo_iff_cross_mul hinv_pos hinv_cont]
  refine ⟨fun h δ x₁ x₂ hδ hδba hx₁ hx₁₂ hx₂ ↦ ?_, fun h δ x₁ x₂ hδ hδba hx₁ hx₁₂ hx₂ ↦ ?_⟩
  · have hx₁δ : x₁ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂δ : x₂ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₁_mem : x₁ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂_mem : x₂ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hcr := h hδ hδba hx₁ hx₁₂ hx₂
    rw [← mul_inv, ← mul_inv] at hcr
    exact (inv_le_inv₀ (mul_pos (hpos _ hx₁δ) (hpos _ hx₂_mem))
      (mul_pos (hpos _ hx₁_mem) (hpos _ hx₂δ))).1 hcr
  · have hx₁δ : x₁ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂δ : x₂ - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₁_mem : x₁ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hx₂_mem : x₂ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    rw [← mul_inv, ← mul_inv]
    exact (inv_le_inv₀ (mul_pos (hpos _ hx₁δ) (hpos _ hx₂_mem))
      (mul_pos (hpos _ hx₁_mem) (hpos _ hx₂δ))).2 (h hδ hδba hx₁ hx₁₂ hx₂)

end PropertyP1

/-! ### Proposition 2.1: Expectation Ordering under First-Order Stochastic Dominance -/

section Proposition21

private lemma isStochasticallyDominated_dirac_of_le {a b : ℝ} (hab : a ≤ b) :
    IsStochasticallyDominated (Measure.dirac a) (Measure.dirac b) := by
  rw [isStochasticallyDominated_iff_Ici_le]
  intro x
  rw [Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases hxa : x ≤ a
  · rw [indicator_of_mem (mem_Ici.2 hxa), indicator_of_mem (mem_Ici.2 (hxa.trans hab))]
    exact le_rfl
  · rw [indicator_of_notMem (mt mem_Ici.1 hxa)]
    simp

private lemma bind_deterministic_eq_map (μ : Measure ℝ) {k : ℝ → ℝ} (hk : Measurable k) :
    μ.bind (Kernel.deterministic k hk) = μ.map k := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.deterministic k hk).aemeasurable, Measure.map_apply hk hs]
  simp only [Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
  exact lintegral_indicator_one (hk hs)

private lemma integral_le_of_isStochasticallyDominated_monotoneOn {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated μ ν) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {k : ℝ → ℝ} (hk_mono : MonotoneOn k S)
    (hk_meas : Measurable k) (hint_μ : Integrable k μ) (hint_ν : Integrable k ν) :
    ∫ x, k x ∂μ ≤ ∫ x, k x ∂ν := by
  let κ : Kernel ℝ ℝ := Kernel.deterministic k hk_meas
  have hdom : IsStochasticallyDominated (μ.bind κ) (ν.bind κ) :=
    isStochasticallyDominated_bind_of_monotoneOn hst hS hμS hνS fun x hx y hy hxy ↦ by
      simpa only [κ, Kernel.deterministic_apply] using
        isStochasticallyDominated_dirac_of_le (hk_mono hx hy hxy)
  rw [bind_deterministic_eq_map μ hk_meas, bind_deterministic_eq_map ν hk_meas] at hdom
  have hprob1 : IsProbabilityMeasure (μ.map k) := inferInstance
  have hprob2 : IsProbabilityMeasure (ν.map k) := inferInstance
  have h_id1 : Integrable id (μ.map k) :=
    (integrable_map_measure aestronglyMeasurable_id hk_meas.aemeasurable).2 hint_μ
  have h_id2 : Integrable id (ν.map k) :=
    (integrable_map_measure aestronglyMeasurable_id hk_meas.aemeasurable).2 hint_ν
  have hle : ∫ x, id x ∂(μ.map k) ≤ ∫ x, id x ∂(ν.map k) :=
    hdom.integral_le_of_monotone monotone_id measurable_id h_id1 h_id2
  rwa [integral_map hk_meas.aemeasurable aestronglyMeasurable_id,
    integral_map hk_meas.aemeasurable aestronglyMeasurable_id] at hle

/-- **Proposition 2.1 (i), left-monotone branch**: If `μ ≤_st ν`, `k₁ ≤ k₂` on a common support
`S`, and `k₁` is increasing on `S`, then `∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν`. -/
theorem integral_le_of_isStochasticallyDominated_left_mono {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated μ ν) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {k₁ k₂ : ℝ → ℝ}
    (hk_le : ∀ x ∈ S, k₁ x ≤ k₂ x) (hk₁_mono : MonotoneOn k₁ S)
    (hk₁_meas : Measurable k₁)
    (hint₁_μ : Integrable k₁ μ) (hint₁_ν : Integrable k₁ ν) (hint₂_ν : Integrable k₂ ν) :
    ∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν := by
  have h1 : ∫ x, k₁ x ∂μ ≤ ∫ x, k₁ x ∂ν :=
    integral_le_of_isStochasticallyDominated_monotoneOn hst hS hμS hνS hk₁_mono hk₁_meas
      hint₁_μ hint₁_ν
  have h2 : ∫ x, k₁ x ∂ν ≤ ∫ x, k₂ x ∂ν := by
    refine integral_mono_ae hint₁_ν hint₂_ν ?_
    filter_upwards [compl_mem_ae_iff.2 hνS] with x hx using hk_le x (not_not.1 hx)
  exact h1.trans h2

/-- **Proposition 2.1 (i), right-monotone branch**: If `μ ≤_st ν`, `k₁ ≤ k₂` on a common support
`S`, and `k₂` is increasing on `S`, then `∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν`. -/
theorem integral_le_of_isStochasticallyDominated_right_mono {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated μ ν) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {k₁ k₂ : ℝ → ℝ}
    (hk_le : ∀ x ∈ S, k₁ x ≤ k₂ x) (hk₂_mono : MonotoneOn k₂ S)
    (hk₂_meas : Measurable k₂)
    (hint₁_μ : Integrable k₁ μ) (hint₂_μ : Integrable k₂ μ) (hint₂_ν : Integrable k₂ ν) :
    ∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν := by
  have h1 : ∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂μ := by
    refine integral_mono_ae hint₁_μ hint₂_μ ?_
    filter_upwards [compl_mem_ae_iff.2 hμS] with x hx using hk_le x (not_not.1 hx)
  have h2 : ∫ x, k₂ x ∂μ ≤ ∫ x, k₂ x ∂ν :=
    integral_le_of_isStochasticallyDominated_monotoneOn hst hS hμS hνS hk₂_mono hk₂_meas
      hint₂_μ hint₂_ν
  exact h1.trans h2

/-- **Proposition 2.1 (ii), left-antitone branch**: If `ν ≤_st μ`, `k₁ ≤ k₂` on a common support
`S`, and `k₁` is decreasing on `S`, then `∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν`. -/
theorem integral_le_of_isStochasticallyDominated_left_anti {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated ν μ) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {k₁ k₂ : ℝ → ℝ}
    (hk_le : ∀ x ∈ S, k₁ x ≤ k₂ x) (hk₁_anti : AntitoneOn k₁ S)
    (hk₁_meas : Measurable k₁)
    (hint₁_μ : Integrable k₁ μ) (hint₁_ν : Integrable k₁ ν) (hint₂_ν : Integrable k₂ ν) :
    ∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν := by
  have hneg := integral_le_of_isStochasticallyDominated_right_mono hst hS hνS hμS
    (k₁ := fun x ↦ -k₂ x) (k₂ := fun x ↦ -k₁ x)
    (fun x hx ↦ neg_le_neg (hk_le x hx)) hk₁_anti.neg hk₁_meas.neg
    hint₂_ν.neg hint₁_ν.neg hint₁_μ.neg
  simpa [integral_neg] using hneg

/-- **Proposition 2.1 (ii), right-antitone branch**: If `ν ≤_st μ`, `k₁ ≤ k₂` on a common support
`S`, and `k₂` is decreasing on `S`, then `∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν`. -/
theorem integral_le_of_isStochasticallyDominated_right_anti {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated ν μ) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {k₁ k₂ : ℝ → ℝ}
    (hk_le : ∀ x ∈ S, k₁ x ≤ k₂ x) (hk₂_anti : AntitoneOn k₂ S)
    (hk₂_meas : Measurable k₂)
    (hint₁_μ : Integrable k₁ μ) (hint₂_μ : Integrable k₂ μ) (hint₂_ν : Integrable k₂ ν) :
    ∫ x, k₁ x ∂μ ≤ ∫ x, k₂ x ∂ν := by
  have hneg := integral_le_of_isStochasticallyDominated_left_mono hst hS hνS hμS
    (k₁ := fun x ↦ -k₂ x) (k₂ := fun x ↦ -k₁ x)
    (fun x hx ↦ neg_le_neg (hk_le x hx)) hk₂_anti.neg hk₂_meas.neg
    hint₂_ν.neg hint₂_μ.neg hint₁_μ.neg
  simpa [integral_neg] using hneg

end Proposition21

/-! ### Decision-Theoretic Risk and Class Admissibility Bridge -/

section DecisionBridge

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- Lebesgue probability measure induced by a density `f : X → ℝ` with respect to a reference
measure `μ`. -/
noncomputable def densityMeasure (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (f x))

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
@[simp]
theorem densityMeasure_def (μ : Measure X) (f : X → ℝ) :
    densityMeasure μ f = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- Frequentist risk `R(θ, δ) = E_θ[L(θ, δ(X))]` of a point estimator `δ : X → Y` under a family
of probability measures `P : Θ → Measure X` and real-valued loss `L : Θ → Y → ℝ`. -/
noncomputable def densityRisk (P : Θ → Measure X) (L : Θ → Y → ℝ) (δ : X → Y) (θ : Θ) : ℝ :=
  ∫ x, L θ (δ x) ∂(P θ)

omit [MeasurableSpace Θ] [MeasurableSpace Y] in
@[simp]
theorem densityRisk_def (P : Θ → Measure X) (L : Θ → Y → ℝ) (δ : X → Y) (θ : Θ) :
    densityRisk P L δ θ = ∫ x, L θ (δ x) ∂(P θ) := rfl

/-- Weak frequentist risk dominance `R(θ, δ₁) ≤ R(θ, δ₂)` for all `θ ∈ Θ₀`. -/
def WeaklyDominatesOn (Θ₀ : Set Θ) (P : Θ → Measure X) (L : Θ → Y → ℝ)
    (δ₁ δ₂ : X → Y) : Prop :=
  ∀ θ ∈ Θ₀, densityRisk P L δ₁ θ ≤ densityRisk P L δ₂ θ

/-- Strict frequentist risk dominance on `Θ₀`: weak dominance for all `θ ∈ Θ₀` and strict risk
improvement at least at one `θ₀ ∈ Θ₀`. -/
def StrictlyDominatesOn (Θ₀ : Set Θ) (P : Θ → Measure X) (L : Θ → Y → ℝ)
    (δ₁ δ₂ : X → Y) : Prop :=
  WeaklyDominatesOn Θ₀ P L δ₁ δ₂ ∧ ∃ θ₀ ∈ Θ₀, densityRisk P L δ₁ θ₀ < densityRisk P L δ₂ θ₀

/-- An estimator `δ ∈ 𝒟` is **admissible within the class `𝒟`** over parameter space `Θ₀` if
no estimator `δ' ∈ 𝒟` strictly dominates `δ` on `Θ₀`. -/
def IsAdmissibleInClass (Θ₀ : Set Θ) (𝒟 : Set (X → Y)) (P : Θ → Measure X) (L : Θ → Y → ℝ)
    (δ : X → Y) : Prop :=
  δ ∈ 𝒟 ∧ ¬ ∃ δ' ∈ 𝒟, StrictlyDominatesOn Θ₀ P L δ' δ

/-- Connection between `ProbabilityTheory.estimatorRisk` of a deterministic kernel and
`densityRisk`. -/
theorem estimatorRisk_deterministic_eq_ofReal_densityRisk
    {K : Kernel Θ X} {L : Θ → Y → ℝ} (hL_nonneg : ∀ θ y, 0 ≤ L θ y)
    (hL_meas : ∀ θ, Measurable (L θ)) {δ : X → Y} (hδ : Measurable δ)
    (hint : ∀ θ, Integrable (fun x ↦ L θ (δ x)) (K θ)) (θ : Θ) :
    estimatorRisk (fun θ y ↦ ENNReal.ofReal (L θ y)) K (Kernel.deterministic δ hδ) θ =
      ENNReal.ofReal (densityRisk (fun θ ↦ K θ) L δ θ) := by
  rw [estimatorRisk_def, densityRisk,
    ofReal_integral_eq_lintegral_ofReal (hint θ) (ae_of_all _ fun x ↦ hL_nonneg θ (δ x))]
  have hcomp : ((Kernel.deterministic δ hδ) ∘ₖ K) θ = (K θ).map δ := by
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Measure.map_apply hδ hs]
    simp only [Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
    exact lintegral_indicator_one (hδ hs)
  rw [hcomp, lintegral_map (hL_meas θ).ennreal_ofReal hδ]

/-- Connection to `ProbabilityTheory.StrictlyRiskDominates` from
`PaperLib.Probability.Decision.Admissibility.Basic` for deterministic estimators under a
Markov kernel `K : Kernel Θ X` and nonnegative loss `L`. -/
theorem strictlyRiskDominates_deterministic_of_strictlyDominatesOn
    {K : Kernel Θ X} {L : Θ → Y → ℝ} (hL_nonneg : ∀ θ y, 0 ≤ L θ y)
    (hL_meas : ∀ θ, Measurable (L θ)) {δ₁ δ₂ : X → Y}
    (hδ₁ : Measurable δ₁) (hδ₂ : Measurable δ₂)
    (hint₁ : ∀ θ, Integrable (fun x ↦ L θ (δ₁ x)) (K θ))
    (hint₂ : ∀ θ, Integrable (fun x ↦ L θ (δ₂ x)) (K θ))
    (hdom : StrictlyDominatesOn univ (fun θ ↦ K θ) L δ₁ δ₂) :
    StrictlyRiskDominates (fun θ y ↦ ENNReal.ofReal (L θ y)) K
      (Kernel.deterministic δ₁ hδ₁) (Kernel.deterministic δ₂ hδ₂) := by
  rw [strictlyRiskDominates_iff, riskDominates_iff]
  refine ⟨fun θ ↦ ?_, ?_⟩
  · rw [estimatorRisk_deterministic_eq_ofReal_densityRisk hL_nonneg hL_meas hδ₁ hint₁ θ,
      estimatorRisk_deterministic_eq_ofReal_densityRisk hL_nonneg hL_meas hδ₂ hint₂ θ]
    exact ENNReal.ofReal_le_ofReal (hdom.1 θ (mem_univ θ))
  · obtain ⟨θ₀, _, hlt⟩ := hdom.2
    refine ⟨θ₀, ?_⟩
    rw [estimatorRisk_deterministic_eq_ofReal_densityRisk hL_nonneg hL_meas hδ₁ hint₁ θ₀,
      estimatorRisk_deterministic_eq_ofReal_densityRisk hL_nonneg hL_meas hδ₂ hint₂ θ₀]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (integral_nonneg fun x ↦ hL_nonneg θ₀ (δ₁ x))).2 hlt

end DecisionBridge

end Papers.arxiv_2301_00690
