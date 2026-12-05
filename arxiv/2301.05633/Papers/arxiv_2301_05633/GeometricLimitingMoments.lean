module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2301_05633.PureDeathProcess
import PaperLib.Probability.Moments.Central
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Limiting Scaled Moments of the Geometric Pure-Death Markov Process

This module formalizes the central moments, scaled moments, cumulant decompositions, and exact
asymptotic limits of skewness, kurtosis, scaled fifth moment, and scaled sixth moment for the
longevity of the geometric pure-death Markov process with transition probabilities `a(r) = α^r`
(`0 < α < 1`) from Shalosh B. Ekhad and Doron Zeilberger, *Experimenting with the Dym-Luks Ball
and Cell Game (almost) Sixty Years Later* (`arXiv:2301.05633v1`).

All results are proved under standard Lean axioms.

## Main definitions and results

* `geomPureDeathCentralMoment`: the `m`-th central moment `𝔼[(D_r - 𝔼[D_r])^m]` of the geometric
  pure-death longevity `D_r` started at state `r` with step-down probabilities `a(i) = α^i`.
* `geomPureDeathScaledMoment`: the `m`-th scaled central moment `m_m / m_2^{m / 2}` of the
  geometric pure-death longevity `D_r`.
* `cumulant_pureDeathDuration_eq_sum`: additivity of classical cumulants `κ_m(D_r)` (`m ≥ 2`)
  across the independent geometric sojourn times of the pure-death process.
* `tendsto_geomPureDeathSkewness`: limiting skewness
  `lim_{r → ∞} m_3 / m_2^{3/2} = √(4 (1 - α) (α + 1)^3 / (α^2 + α + 1)^2)`.
* `tendsto_geomPureDeathKurtosis`: limiting kurtosis
  `lim_{r → ∞} m_4 / m_2^2 = 3 (3 - α^2) / (α^2 + 1)`.
* `tendsto_geomPureDeathScaledFifthMoment`: limiting scaled fifth moment as `r → ∞`.
* `tendsto_geomPureDeathScaledSixthMoment`: limiting scaled sixth moment as `r → ∞`.

## Source correspondence

* `arXiv:2301.05633v1`, `main.tex` lines 284–306 (limiting skewness, kurtosis, scaled fifth
  moment, and scaled sixth moment for the geometric pure-death process `a(r) = α^r`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05633

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Central and scaled moments of the geometric pure-death longevity -/

/-- The `m`-th central moment `𝔼[(D_r - 𝔼[D_r])^m]` of the longevity `D_r` of the pure-death
Markov process with geometric step-down probabilities `a(i) = α^i` started at `r`. -/
def geomPureDeathCentralMoment (α : ℝ) (r m : ℕ) : ℝ :=
  centralMoment (fun ω ↦ (pureDeathDuration ω : ℝ)) m
    (pureDeathChainLaw (fun i ↦ α ^ i) r)

theorem geomPureDeathCentralMoment_def (α : ℝ) :
    geomPureDeathCentralMoment α = fun r m ↦
      centralMoment (fun ω ↦ (pureDeathDuration ω : ℝ)) m
        (pureDeathChainLaw (fun i ↦ α ^ i) r) := by rfl

@[simp]
theorem geomPureDeathCentralMoment_apply (α : ℝ) (r m : ℕ) :
    geomPureDeathCentralMoment α r m =
      centralMoment (fun ω ↦ (pureDeathDuration ω : ℝ)) m
        (pureDeathChainLaw (fun i ↦ α ^ i) r) := by rfl

theorem geomPureDeathCentralMoment_zero_right (α : ℝ) (r : ℕ) :
    geomPureDeathCentralMoment α r 0 = 1 := by
  rw [geomPureDeathCentralMoment_apply, centralMoment_zero_right, probReal_univ]

theorem geomPureDeathCentralMoment_one_right (α : ℝ) (r : ℕ) :
    geomPureDeathCentralMoment α r 1 = 0 := by
  rw [geomPureDeathCentralMoment_apply, centralMoment_one]

theorem geomPureDeathCentralMoment_two_eq_variance (α : ℝ) (r : ℕ) :
    geomPureDeathCentralMoment α r 2 =
      variance (fun ω ↦ (pureDeathDuration ω : ℝ))
        (pureDeathChainLaw (fun i ↦ α ^ i) r) := by
  rw [geomPureDeathCentralMoment_apply]
  exact centralMoment_two_eq_variance
    ((measurable_of_countable _).comp measurable_pureDeathDuration).aemeasurable

theorem geomPureDeathCentralMoment_two_nonneg (α : ℝ) (r : ℕ) :
    0 ≤ geomPureDeathCentralMoment α r 2 := by
  rw [geomPureDeathCentralMoment_two_eq_variance]
  exact variance_nonneg _ _

theorem geomPureDeathCentralMoment_two_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    geomPureDeathCentralMoment α r 2 =
      ((1 - α ^ r) * (1 - α ^ (r + 1))) / ((1 - α ^ 2) * α ^ (2 * r)) := by
  rw [geomPureDeathCentralMoment_two_eq_variance, geomPureDeathVariance_process_eq hα0 hα1 r]

theorem geomPureDeathCentralMoment_two_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    0 < geomPureDeathCentralMoment α r 2 := by
  rw [geomPureDeathCentralMoment_two_eq hα0 hα1 r]
  have hr1 : α ^ r < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
  have hr2 : α ^ (r + 1) < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by nlinarith) (pow_pos hα0 (2 * r)))

/-- The `m`-th scaled central moment `m_m / m_2^{m / 2}` of the longevity `D_r` of the
geometric pure-death Markov process with `a(i) = α^i` started at `r`. -/
def geomPureDeathScaledMoment (α : ℝ) (r m : ℕ) : ℝ :=
  geomPureDeathCentralMoment α r m /
    (geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2)

theorem geomPureDeathScaledMoment_def (α : ℝ) :
    geomPureDeathScaledMoment α = fun r m ↦
      geomPureDeathCentralMoment α r m /
        (geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2) := by rfl

@[simp]
theorem geomPureDeathScaledMoment_apply (α : ℝ) (r m : ℕ) :
    geomPureDeathScaledMoment α r m =
      geomPureDeathCentralMoment α r m /
        (geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2) := by rfl

theorem geomPureDeathScaledMoment_three_eq (α : ℝ) (r : ℕ) :
    geomPureDeathScaledMoment α r 3 =
      geomPureDeathCentralMoment α r 3 /
        (Real.sqrt (geomPureDeathCentralMoment α r 2)) ^ 3 := by
  rw [geomPureDeathScaledMoment_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (geomPureDeathCentralMoment_two_nonneg α r)]
  norm_num

theorem geomPureDeathScaledMoment_four_eq (α : ℝ) (r : ℕ) :
    geomPureDeathScaledMoment α r 4 =
      geomPureDeathCentralMoment α r 4 / (geomPureDeathCentralMoment α r 2) ^ 2 := by
  rw [geomPureDeathScaledMoment_apply]
  have hexp : ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

theorem geomPureDeathScaledMoment_five_eq (α : ℝ) (r : ℕ) :
    geomPureDeathScaledMoment α r 5 =
      geomPureDeathCentralMoment α r 5 /
        (Real.sqrt (geomPureDeathCentralMoment α r 2)) ^ 5 := by
  rw [geomPureDeathScaledMoment_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (geomPureDeathCentralMoment_two_nonneg α r)]
  norm_num

theorem geomPureDeathScaledMoment_six_eq (α : ℝ) (r : ℕ) :
    geomPureDeathScaledMoment α r 6 =
      geomPureDeathCentralMoment α r 6 / (geomPureDeathCentralMoment α r 2) ^ 3 := by
  rw [geomPureDeathScaledMoment_apply]
  have hexp : ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- Rescaling invariance of `geomPureDeathScaledMoment` under multiplication by `α^{m r}` for
`0 < α`: multiplying numerator by `α^{m r}` and base variance by `α^{2 r}` cancels identically. -/
theorem geomPureDeathScaledMoment_eq_rescaled {α : ℝ} (hα0 : 0 < α) (r m : ℕ) :
    geomPureDeathScaledMoment α r m =
      (α ^ (m * r) * geomPureDeathCentralMoment α r m) /
        (α ^ (2 * r) * geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2) := by
  rw [geomPureDeathScaledMoment_apply]
  have hm2_nonneg : 0 ≤ geomPureDeathCentralMoment α r 2 :=
    geomPureDeathCentralMoment_two_nonneg α r
  have hpow2_pos : 0 < α ^ (2 * r) := pow_pos hα0 (2 * r)
  have hpowm_ne : α ^ (m * r) ≠ 0 := pow_ne_zero (m * r) hα0.ne'
  have hrpow_mul : (α ^ (2 * r) * geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2) =
      α ^ (m * r) * (geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2) := by
    rw [Real.mul_rpow hpow2_pos.le hm2_nonneg, ← Real.rpow_natCast α (2 * r),
      ← Real.rpow_mul hα0.le]
    have hexp : ((2 * r : ℕ) : ℝ) * ((m : ℝ) / 2) = ((m * r : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hrpow_mul, mul_div_mul_left _ _ hpowm_ne]

/-! ### 2. Central-moment-to-cumulant formulas up to sixth order -/

private lemma centralMoment_four_eq_cumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) :
    centralMoment X 4 μ = cumulant X 4 μ + 3 * cumulant X 2 μ ^ 2 := by
  have h4 := cumulant_four_eq_centralMoment hX
  have h2 := cumulant_two_eq_centralMoment hX
  rw [← h2] at h4
  linarith

private lemma centralMoment_five_eq_cumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) :
    centralMoment X 5 μ = cumulant X 5 μ + 10 * cumulant X 3 μ * cumulant X 2 μ := by
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa only [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const hX (-μ[X])
  have hmY : ∀ k, moment Y k μ = centralMoment X k μ := fun k ↦ by
    simp [moment_def, centralMoment, Y, Pi.sub_apply, Pi.pow_apply]
  have hm0Y : moment Y 0 μ = 1 := by simp [moment_def]
  have hm1Y : moment Y 1 μ = 0 := by rw [hmY 1, centralMoment_one]
  have hk1Y : cumulant Y 1 μ = 0 := by rw [cumulant_one_eq_moment hY, hm1Y]
  have hkY : ∀ k, 2 ≤ k → cumulant Y k μ = cumulant X k μ := fun k hk ↦
    cumulant_sub_const_of_two_le hX (μ[X]) hk
  have hm2Y : moment Y 2 μ = cumulant X 2 μ := by
    rw [hmY 2, ← cumulant_two_eq_centralMoment hX]
  have hm3Y : moment Y 3 μ = cumulant X 3 μ := by
    rw [hmY 3, ← cumulant_three_eq_centralMoment hX]
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hY 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hrec
  rw [hmY 5] at hrec
  simp only [show 4 - 0 = 4 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl, hm0Y, hm1Y, hm2Y, hm3Y, hk1Y,
    hkY 2 (by decide), hkY 3 (by decide), hkY 4 (by decide), hkY 5 (by decide)] at hrec
  have hc1 : (Nat.choose 4 1 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 1 = 4)
  have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hc4 : (Nat.choose 4 4 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 4 4 = 1)
  rw [hc1, hc2, hc4] at hrec
  linarith

private lemma centralMoment_six_eq_cumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) :
    centralMoment X 6 μ = cumulant X 6 μ + 15 * cumulant X 4 μ * cumulant X 2 μ +
      10 * cumulant X 3 μ ^ 2 + 15 * cumulant X 2 μ ^ 3 := by
  let Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    simpa only [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const hX (-μ[X])
  have hmY : ∀ k, moment Y k μ = centralMoment X k μ := fun k ↦ by
    simp [moment_def, centralMoment, Y, Pi.sub_apply, Pi.pow_apply]
  have hm0Y : moment Y 0 μ = 1 := by simp [moment_def]
  have hm1Y : moment Y 1 μ = 0 := by rw [hmY 1, centralMoment_one]
  have hk1Y : cumulant Y 1 μ = 0 := by rw [cumulant_one_eq_moment hY, hm1Y]
  have hkY : ∀ k, 2 ≤ k → cumulant Y k μ = cumulant X k μ := fun k hk ↦
    cumulant_sub_const_of_two_le hX (μ[X]) hk
  have hm2Y : moment Y 2 μ = cumulant X 2 μ := by
    rw [hmY 2, ← cumulant_two_eq_centralMoment hX]
  have hm3Y : moment Y 3 μ = cumulant X 3 μ := by
    rw [hmY 3, ← cumulant_three_eq_centralMoment hX]
  have hm4Y : moment Y 4 μ = cumulant X 4 μ + 3 * cumulant X 2 μ ^ 2 := by
    rw [hmY 4, centralMoment_four_eq_cumulants hX]
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hY 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  rw [hmY 6] at hrec
  simp only [show 5 - 0 = 5 from rfl, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
    show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl, show 5 - 5 = 0 from rfl,
    hm0Y, hm1Y, hm2Y, hm3Y, hm4Y, hk1Y, hkY 2 (by decide), hkY 3 (by decide),
    hkY 4 (by decide), hkY 5 (by decide), hkY 6 (by decide)] at hrec
  have hc1 : (Nat.choose 5 1 : ℝ) = 5 := by exact_mod_cast (by decide : Nat.choose 5 1 = 5)
  have hc2 : (Nat.choose 5 2 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 2 = 10)
  have hc3 : (Nat.choose 5 3 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 3 = 10)
  have hc5 : (Nat.choose 5 5 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 5 5 = 1)
  rw [hc1, hc2, hc3, hc5] at hrec
  linarith

/-! ### 3. Cumulants of a geometric variable through sixth order -/

private lemma eqOn_iteratedDeriv_succ {U : Set ℝ} (hU : IsOpen U) {f g g' : ℝ → ℝ} {n : ℕ}
    (hn : Set.EqOn (iteratedDeriv n f) g U) (hg : ∀ t ∈ U, HasDerivAt g (g' t) t) :
    Set.EqOn (iteratedDeriv (n + 1) f) g' U := by
  intro t ht
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv n f =ᶠ[𝓝 t] g :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds ht) hn
  rw [hev.deriv_eq, (hg t ht).deriv]

private lemma eqOn_iteratedDeriv_succ_comp {U : Set ℝ} (hU : IsOpen U) {f w : ℝ → ℝ}
    (hw : ∀ t ∈ U, HasDerivAt w (w t ^ 2 - w t) t) (Q Q' R : ℝ → ℝ) {n : ℕ}
    (hn : Set.EqOn (iteratedDeriv n f) (fun t ↦ Q (w t)) U)
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hR : ∀ x, Q' x * (x ^ 2 - x) = R x) :
    Set.EqOn (iteratedDeriv (n + 1) f) (fun t ↦ R (w t)) U := by
  refine eqOn_iteratedDeriv_succ hU hn fun t ht ↦ ?_
  exact ((hQ (w t)).comp t (hw t ht)).congr_deriv (hR (w t))

private def geomResolvent (p t : ℝ) : ℝ := (1 - (1 - p) * Real.exp t)⁻¹

private lemma geomResolvent_zero {p : ℝ} : geomResolvent p 0 = 1 / p := by
  simp [geomResolvent]

private lemma hasDerivAt_geomResolvent {p t : ℝ} (ht : (1 - p) * Real.exp t < 1) :
    HasDerivAt (geomResolvent p) (geomResolvent p t ^ 2 - geomResolvent p t) t := by
  have hg_pos : 0 < 1 - (1 - p) * Real.exp t := sub_pos.mpr ht
  have hg_ne : 1 - (1 - p) * Real.exp t ≠ 0 := hg_pos.ne'
  have hg : HasDerivAt (fun s ↦ 1 - (1 - p) * Real.exp s) (-(1 - p) * Real.exp t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_exp t).const_mul (1 - p))).congr_deriv (by ring)
  have hinv : HasDerivAt (geomResolvent p)
      (-(-(1 - p) * Real.exp t) / (1 - (1 - p) * Real.exp t) ^ 2) t :=
    hg.inv hg_ne
  refine hinv.congr_deriv ?_
  dsimp [geomResolvent]
  field_simp [hg_ne]
  ring

private lemma zero_mem_interior_integrableExpSet_geomCast {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) :
    (0 : ℝ) ∈ interior (integrableExpSet id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))) := by
  have hp_ne : p ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  rw [integrableExpSet_id_map_cast_geometricMeasure hp_ne]
  have hopen : IsOpen {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1} :=
    isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  rw [hopen.interior_eq]
  simp [hp0]

private lemma eqOn_iteratedDeriv_one_cgf_geomCast {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    Set.EqOn (iteratedDeriv 1 (cgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))))
      (fun t ↦ geomResolvent (p : ℝ) t - 1)
      {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1} := by
  have hp_ne : p ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  let U : Set ℝ := {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have h0_eq : Set.EqOn
      (iteratedDeriv 0 (cgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))))
      (fun t ↦ Real.log (p : ℝ) - Real.log (1 - (1 - (p : ℝ)) * Real.exp t)) U := by
    intro t ht
    have hg_pos : 0 < 1 - (1 - (p : ℝ)) * Real.exp t := sub_pos.mpr ht
    rw [iteratedDeriv_zero, cgf_id_map_cast_geometricMeasure hp_ne ht,
      Real.log_div hp0.ne' hg_pos.ne']
  refine eqOn_iteratedDeriv_succ hU h0_eq fun t ht ↦ ?_
  have hg_pos : 0 < 1 - (1 - (p : ℝ)) * Real.exp t := sub_pos.mpr ht
  have hg_ne : 1 - (1 - (p : ℝ)) * Real.exp t ≠ 0 := hg_pos.ne'
  have hg : HasDerivAt (fun s ↦ 1 - (1 - (p : ℝ)) * Real.exp s)
      (-(1 - (p : ℝ)) * Real.exp t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub
      ((Real.hasDerivAt_exp t).const_mul (1 - (p : ℝ)))).congr_deriv (by ring)
  have hlog : HasDerivAt
      (fun s ↦ Real.log (p : ℝ) - Real.log (1 - (1 - (p : ℝ)) * Real.exp s))
      (0 - (-(1 - (p : ℝ)) * Real.exp t) / (1 - (1 - (p : ℝ)) * Real.exp t)) t :=
    (hasDerivAt_const t (Real.log (p : ℝ))).sub (hg.log hg_ne)
  refine hlog.congr_deriv ?_
  dsimp [geomResolvent]
  field_simp [hg_ne]
  ring

private lemma cumulants_geomCast_two_to_six {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    let ν := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)
    let x := 1 / (p : ℝ)
    cumulant id 2 ν = x ^ 2 - x ∧
    cumulant id 3 ν = 2 * x ^ 3 - 3 * x ^ 2 + x ∧
    cumulant id 4 ν = 6 * x ^ 4 - 12 * x ^ 3 + 7 * x ^ 2 - x ∧
    cumulant id 5 ν = 24 * x ^ 5 - 60 * x ^ 4 + 50 * x ^ 3 - 15 * x ^ 2 + x ∧
    cumulant id 6 ν =
      120 * x ^ 6 - 360 * x ^ 5 + 390 * x ^ 4 - 180 * x ^ 3 + 31 * x ^ 2 - x := by
  dsimp only
  let ν := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)
  let U : Set ℝ := {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have h0U : (0 : ℝ) ∈ U := by simp [U, hp0]
  have hw : ∀ t ∈ U, HasDerivAt (geomResolvent (p : ℝ))
      (geomResolvent (p : ℝ) t ^ 2 - geomResolvent (p : ℝ) t) t :=
    fun _ ht ↦ hasDerivAt_geomResolvent ht
  have h1 : Set.EqOn (iteratedDeriv 1 (cgf id ν))
      (fun t ↦ geomResolvent (p : ℝ) t - 1) U :=
    eqOn_iteratedDeriv_one_cgf_geomCast hp0
  have h2 : Set.EqOn (iteratedDeriv 2 (cgf id ν))
      (fun t ↦ geomResolvent (p : ℝ) t ^ 2 - geomResolvent (p : ℝ) t) U := by
    refine eqOn_iteratedDeriv_succ_comp hU hw
      (fun x ↦ x - 1) (fun _ ↦ 1) (fun x ↦ x ^ 2 - x) h1 ?_ fun x ↦ by ring
    intro x
    exact ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
  have h3 : Set.EqOn (iteratedDeriv 3 (cgf id ν))
      (fun t ↦ 2 * geomResolvent (p : ℝ) t ^ 3 - 3 * geomResolvent (p : ℝ) t ^ 2 +
        geomResolvent (p : ℝ) t) U := by
    refine eqOn_iteratedDeriv_succ_comp hU hw
      (fun x ↦ x ^ 2 - x) (fun x ↦ 2 * x - 1)
      (fun x ↦ 2 * x ^ 3 - 3 * x ^ 2 + x) h2 ?_ fun x ↦ by ring
    intro x
    exact ((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have h4 : Set.EqOn (iteratedDeriv 4 (cgf id ν))
      (fun t ↦ 6 * geomResolvent (p : ℝ) t ^ 4 - 12 * geomResolvent (p : ℝ) t ^ 3 +
        7 * geomResolvent (p : ℝ) t ^ 2 - geomResolvent (p : ℝ) t) U := by
    refine eqOn_iteratedDeriv_succ_comp hU hw
      (fun x ↦ 2 * x ^ 3 - 3 * x ^ 2 + x) (fun x ↦ 6 * x ^ 2 - 6 * x + 1)
      (fun x ↦ 6 * x ^ 4 - 12 * x ^ 3 + 7 * x ^ 2 - x) h3 ?_ fun x ↦ by ring
    intro x
    have hd := (((hasDerivAt_pow 3 x).const_mul 2).sub
      ((hasDerivAt_pow 2 x).const_mul 3)).add (hasDerivAt_id x)
    exact hd.congr_deriv (by ring)
  have h5 : Set.EqOn (iteratedDeriv 5 (cgf id ν))
      (fun t ↦ 24 * geomResolvent (p : ℝ) t ^ 5 - 60 * geomResolvent (p : ℝ) t ^ 4 +
        50 * geomResolvent (p : ℝ) t ^ 3 - 15 * geomResolvent (p : ℝ) t ^ 2 +
        geomResolvent (p : ℝ) t) U := by
    refine eqOn_iteratedDeriv_succ_comp hU hw
      (fun x ↦ 6 * x ^ 4 - 12 * x ^ 3 + 7 * x ^ 2 - x)
      (fun x ↦ 24 * x ^ 3 - 36 * x ^ 2 + 14 * x - 1)
      (fun x ↦ 24 * x ^ 5 - 60 * x ^ 4 + 50 * x ^ 3 - 15 * x ^ 2 + x) h4 ?_ fun x ↦ by ring
    intro x
    have hd := ((((hasDerivAt_pow 4 x).const_mul 6).sub
      ((hasDerivAt_pow 3 x).const_mul 12)).add
      ((hasDerivAt_pow 2 x).const_mul 7)).sub (hasDerivAt_id x)
    exact hd.congr_deriv (by ring)
  have h6 : Set.EqOn (iteratedDeriv 6 (cgf id ν))
      (fun t ↦ 120 * geomResolvent (p : ℝ) t ^ 6 - 360 * geomResolvent (p : ℝ) t ^ 5 +
        390 * geomResolvent (p : ℝ) t ^ 4 - 180 * geomResolvent (p : ℝ) t ^ 3 +
        31 * geomResolvent (p : ℝ) t ^ 2 - geomResolvent (p : ℝ) t) U := by
    refine eqOn_iteratedDeriv_succ_comp hU hw
      (fun x ↦ 24 * x ^ 5 - 60 * x ^ 4 + 50 * x ^ 3 - 15 * x ^ 2 + x)
      (fun x ↦ 120 * x ^ 4 - 240 * x ^ 3 + 150 * x ^ 2 - 30 * x + 1)
      (fun x ↦ 120 * x ^ 6 - 360 * x ^ 5 + 390 * x ^ 4 - 180 * x ^ 3 + 31 * x ^ 2 - x) h5
      ?_ fun x ↦ by ring
    intro x
    have hd := (((((hasDerivAt_pow 5 x).const_mul 24).sub
      ((hasDerivAt_pow 4 x).const_mul 60)).add
      ((hasDerivAt_pow 3 x).const_mul 50)).sub
      ((hasDerivAt_pow 2 x).const_mul 15)).add (hasDerivAt_id x)
    exact hd.congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cumulant_def, h2 h0U]; dsimp only; rw [geomResolvent_zero]
  · rw [cumulant_def, h3 h0U]; dsimp only; rw [geomResolvent_zero]
  · rw [cumulant_def, h4 h0U]; dsimp only; rw [geomResolvent_zero]
  · rw [cumulant_def, h5 h0U]; dsimp only; rw [geomResolvent_zero]
  · rw [cumulant_def, h6 h0U]; dsimp only; rw [geomResolvent_zero]

/-- Explicit rational formulas for cumulants of orders `2` through `6` of a geometric law with
parameter `p ∈ (0, 1]`. -/
theorem cumulant_geomCast_rational {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    let ν := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)
    cumulant id 2 ν = (1 - (p : ℝ)) / (p : ℝ) ^ 2 ∧
    cumulant id 3 ν = (1 - (p : ℝ)) * (2 - (p : ℝ)) / (p : ℝ) ^ 3 ∧
    cumulant id 4 ν = (1 - (p : ℝ)) * (6 - 6 * (p : ℝ) + (p : ℝ) ^ 2) / (p : ℝ) ^ 4 ∧
    cumulant id 5 ν =
      (1 - (p : ℝ)) * (2 - (p : ℝ)) * (12 - 12 * (p : ℝ) + (p : ℝ) ^ 2) / (p : ℝ) ^ 5 ∧
    cumulant id 6 ν =
      (1 - (p : ℝ)) * (120 - 240 * (p : ℝ) + 150 * (p : ℝ) ^ 2 - 30 * (p : ℝ) ^ 3 +
        (p : ℝ) ^ 4) / (p : ℝ) ^ 6 := by
  dsimp only
  rcases cumulants_geomCast_two_to_six hp0 with ⟨h2, h3, h4, h5, h6⟩
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; field_simp [hp_ne]
  · rw [h3]; field_simp [hp_ne]; ring
  · rw [h4]; field_simp [hp_ne]; ring
  · rw [h5]; field_simp [hp_ne]; ring
  · rw [h6]; field_simp [hp_ne]; ring

/-! ### 4. Additivity of cumulants for pure-death duration and rescaled geometric limits -/

private lemma integrableExpSet_congr_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y μ ν) :
    integrableExpSet X μ = integrableExpSet Y ν := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map X) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (ν.map Y) := by
    rwa [← hXY.map_eq]
  change Integrable ((fun x ↦ Real.exp (t * x)) ∘ X) μ ↔
    Integrable ((fun x ↦ Real.exp (t * x)) ∘ Y) ν
  rw [← integrable_map_measure hmeas hXY.aemeasurable_fst, hXY.map_eq,
    integrable_map_measure hmeas' hXY.aemeasurable_snd]

private lemma identDistrib_pureDeathDuration_geomSojournFin_sum {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    IdentDistrib (fun ω ↦ (pureDeathDuration ω : ℝ))
      (∑ i : Fin r, fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ))
      (pureDeathChainLaw a r) (geomSojournExtraLaw a r) := by
  have hD_meas : Measurable (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) :=
    (measurable_of_countable _).comp measurable_pureDeathDuration
  let S : (Fin r → ℕ) → ℝ := ∑ i : Fin r, fun k ↦ (geomSojournFin r i k : ℝ)
  have hS_meas : Measurable S := measurable_of_countable _
  refine ⟨hD_meas.aemeasurable, hS_meas.aemeasurable, ?_⟩
  change (pureDeathChainLaw a r).map (fun ω ↦ (pureDeathDuration ω : ℝ)) =
    (geomSojournExtraLaw a r).map S
  have hf1 : (fun ω : ℕ → ℕ ↦ (pureDeathDuration ω : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ pureDeathDuration := rfl
  have hf2 : S =
      (Nat.cast : ℕ → ℝ) ∘ (fun k : Fin r → ℕ ↦ ∑ i ∈ Finset.Icc 1 r, geomSojourn r i k) := by
    ext k
    simp [S, Finset.sum_apply, sum_geomSojourn_Icc_eq_sum_geomSojournFin]
  rw [hf1, hf2, ← Measure.map_map (measurable_of_countable _) measurable_pureDeathDuration,
    ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    pureDeathDuration_map_eq_geomSojourn_sum ha]

private lemma identDistrib_geomSojourn_eval_cast (a : ℕ → ℝ) (r : ℕ) (i : Fin r) :
    IdentDistrib (fun k : Fin r → ℕ ↦ (k i : ℝ)) id
      (geomSojournExtraLaw a r)
      ((geometricMeasure (geomExtraParam (a (i.1 + 1)))).map (Nat.cast : ℕ → ℝ)) := by
  have hmp : MeasurePreserving (Function.eval i) (geomSojournExtraLaw a r)
      (geometricMeasure (geomExtraParam (a (i.1 + 1)))) := by
    rw [geomSojournExtraLaw_def]
    exact measurePreserving_eval
      (μ := fun j : Fin r ↦ geometricMeasure (geomExtraParam (a (j.1 + 1)))) i
  refine ⟨((measurable_of_countable _).comp (measurable_pi_apply i)).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  change (geomSojournExtraLaw a r).map ((Nat.cast : ℕ → ℝ) ∘ Function.eval i) = _
  rw [← Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ)) (measurable_pi_apply i),
    hmp.map_eq]

private lemma sum_fin_succ_eq_Icc' {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∑ i : Fin r, f (i.1 + 1)) = ∑ j ∈ Finset.Icc 1 r, f j := by
  refine Finset.sum_bij (fun (i : Fin r) _ ↦ i.1 + 1)
    (fun i _ ↦ by rw [Finset.mem_Icc]; omega)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- When all step-down probabilities satisfy `0 < a(i) ≤ 1`, `0` belongs to the interior of the
exponential-integrability domain of `pureDeathDuration`. -/
theorem zero_mem_interior_integrableExpSet_pureDeathDuration {a : ℕ → ℝ} {r : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ (pureDeathDuration ω : ℝ))
      (pureDeathChainLaw a r)) := by
  rw [integrableExpSet_congr_identDistrib (identDistrib_pureDeathDuration_geomSojournFin_sum ha)]
  have hindep : iIndepFun (fun i (k : Fin r → ℕ) ↦ (geomSojournFin r i k : ℝ))
      (geomSojournExtraLaw a r) :=
    (iIndepFun_geomSojournFin a r).comp (fun _ ↦ Nat.cast) (fun _ ↦ measurable_of_countable _)
  refine hindep.zero_mem_interior_integrableExpSet_sum (s := Finset.univ) fun i _ ↦ ?_
  rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
  have hp0 : 0 < (geomExtraParam (a (i.1 + 1)) : ℝ) := by
    rw [coe_geomExtraParam_of_mem hi0.le hi1]; exact hi0
  have hid := identDistrib_geomSojourn_eval_cast a r i
  have h0_coord : (0 : ℝ) ∈ interior
      (integrableExpSet (fun k : Fin r → ℕ ↦ (k i : ℝ)) (geomSojournExtraLaw a r)) := by
    rw [integrableExpSet_congr_identDistrib hid]
    exact zero_mem_interior_integrableExpSet_geomCast hp0
  have hfun : (fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ)) =
      fun k ↦ (k i : ℝ) + 1 := by
    ext k; simp
  rw [hfun]
  exact zero_mem_interior_integrableExpSet_add_const h0_coord 1

/-- **Cumulant decomposition of pure-death longevity**: for every order `m ≥ 2`, the `m`-th
cumulant of `D_r` equals the sum of the `m`-th cumulants of the `r` geometric waiting-time laws. -/
theorem cumulant_pureDeathDuration_eq_sum {a : ℕ → ℝ} {r m : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 r, 0 < a i ∧ a i ≤ 1) (hm : 2 ≤ m) :
    cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) m (pureDeathChainLaw a r) =
      ∑ j ∈ Finset.Icc 1 r,
        cumulant id m ((geometricMeasure (geomExtraParam (a j))).map (Nat.cast : ℕ → ℝ)) := by
  rw [cumulant_congr_identDistrib (identDistrib_pureDeathDuration_geomSojournFin_sum ha) m]
  have hindep : iIndepFun (fun i (k : Fin r → ℕ) ↦ (geomSojournFin r i k : ℝ))
      (geomSojournExtraLaw a r) :=
    (iIndepFun_geomSojournFin a r).comp (fun _ ↦ Nat.cast) (fun _ ↦ measurable_of_countable _)
  have hdom : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (0 : ℝ) ∈ interior (integrableExpSet (fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ))
        (geomSojournExtraLaw a r)) := fun i _ ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
    have hp0 : 0 < (geomExtraParam (a (i.1 + 1)) : ℝ) := by
      rw [coe_geomExtraParam_of_mem hi0.le hi1]; exact hi0
    have h0_coord : (0 : ℝ) ∈ interior
        (integrableExpSet (fun k : Fin r → ℕ ↦ (k i : ℝ)) (geomSojournExtraLaw a r)) := by
      rw [integrableExpSet_congr_identDistrib (identDistrib_geomSojourn_eval_cast a r i)]
      exact zero_mem_interior_integrableExpSet_geomCast hp0
    have hfun : (fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ)) = fun k ↦ (k i : ℝ) + 1 := by
      ext k; simp
    rw [hfun]
    exact zero_mem_interior_integrableExpSet_add_const h0_coord 1
  rw [hindep.cumulant_sum hdom m]
  have hterm : ∀ i : Fin r,
      cumulant (fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ)) m (geomSojournExtraLaw a r) =
        cumulant id m
          ((geometricMeasure (geomExtraParam (a (i.1 + 1)))).map (Nat.cast : ℕ → ℝ)) := fun i ↦ by
    rcases ha (i.1 + 1) (by rw [Finset.mem_Icc]; omega) with ⟨hi0, hi1⟩
    have hp0 : 0 < (geomExtraParam (a (i.1 + 1)) : ℝ) := by
      rw [coe_geomExtraParam_of_mem hi0.le hi1]; exact hi0
    have h0_coord : (0 : ℝ) ∈ interior
        (integrableExpSet (fun k : Fin r → ℕ ↦ (k i : ℝ)) (geomSojournExtraLaw a r)) := by
      rw [integrableExpSet_congr_identDistrib (identDistrib_geomSojourn_eval_cast a r i)]
      exact zero_mem_interior_integrableExpSet_geomCast hp0
    have hfun : (fun k : Fin r → ℕ ↦ (geomSojournFin r i k : ℝ)) = fun k ↦ (k i : ℝ) + 1 := by
      ext k; simp
    rw [hfun, cumulant_add_const_of_two_le h0_coord 1 hm,
      cumulant_congr_identDistrib (identDistrib_geomSojourn_eval_cast a r i) m]
  simp_rw [hterm]
  exact sum_fin_succ_eq_Icc' r fun j ↦
    cumulant id m ((geometricMeasure (geomExtraParam (a j))).map (Nat.cast : ℕ → ℝ))

private lemma tendsto_rescaled_inv_pow_sum_diag {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (m * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ m)
      Filter.atTop (𝓝 (1 / (1 - α ^ m))) := by
  have hm0 : m ≠ 0 := by omega
  have hαm_pos : 0 < α ^ m := pow_pos hα0 m
  have hαm_lt : α ^ m < 1 := pow_lt_one₀ hα0.le hα1 hm0
  have hfun : (fun r : ℕ ↦ α ^ (m * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ m) =
      fun r : ℕ ↦ (1 - (α ^ m) ^ r) / (1 - α ^ m) := by
    ext r
    have hsum : (∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ m) =
        ∑ j ∈ Finset.Icc 1 r, 1 / (α ^ m) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div_pow, ← pow_mul, mul_comm j m, pow_mul, one_div]
    rw [hsum, geomPureDeathMean_eq hαm_pos hαm_lt r, pow_mul]
    have hpow_ne : (α ^ m) ^ r ≠ 0 := pow_ne_zero r hαm_pos.ne'
    have hsub_ne : 1 - α ^ m ≠ 0 := sub_ne_zero.mpr hαm_lt.ne'
    field_simp [hpow_ne, hsub_ne]
  rw [hfun]
  have hpow : Filter.Tendsto (fun r : ℕ ↦ (α ^ m) ^ r) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hαm_pos.le hαm_lt
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub hpow).div_const (1 - α ^ m)

private lemma tendsto_rescaled_inv_pow_sum_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (m * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ k)
      Filter.atTop (𝓝 0) := by
  have hdiff : 1 ≤ m - k := by omega
  have hfun : (fun r : ℕ ↦ α ^ (m * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ k) =
      fun r : ℕ ↦ (α ^ (m - k)) ^ r *
        (α ^ (k * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ k) := by
    ext r
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    have hm_eq : m = m - k + k := (Nat.sub_add_cancel hkm.le).symm
    calc m * r = (m - k + k) * r := by rw [← hm_eq]
      _ = (m - k) * r + k * r := Nat.add_mul (m - k) k r
  rw [hfun]
  have h0 : Filter.Tendsto (fun r : ℕ ↦ (α ^ (m - k)) ^ r) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hα0.le _)
      (pow_lt_one₀ hα0.le hα1 (by omega))
  have hdiag := tendsto_rescaled_inv_pow_sum_diag hα0 hα1 hk
  simpa using h0.mul hdiag

private lemma geomExtraParam_pow_coe {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    (geomExtraParam (α ^ j) : ℝ) = α ^ j :=
  coe_geomExtraParam_of_mem (pow_nonneg hα0.le j) (pow_le_one₀ hα0.le hα1.le)

private lemma ha_geom_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    ∀ i ∈ Finset.Icc 1 r, 0 < α ^ i ∧ α ^ i ≤ 1 :=
  fun i _ ↦ ⟨pow_pos hα0 i, pow_le_one₀ hα0.le hα1.le⟩

private lemma tendsto_geomPureDeath_rescaled_cumulant_two {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (2 * r) *
        cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
          (pureDeathChainLaw (fun i ↦ α ^ i) r))
      Filter.atTop (𝓝 (1 / (1 - α ^ 2))) := by
  have hfun : (fun r : ℕ ↦ α ^ (2 * r) *
      cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
        (pureDeathChainLaw (fun i ↦ α ^ i) r)) =
      fun r : ℕ ↦ (α ^ (2 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 2) -
        (α ^ (2 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 1) := by
    ext r
    rw [cumulant_pureDeathDuration_eq_sum (ha_geom_pow hα0 hα1 r) (by decide)]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        cumulant id 2 ((geometricMeasure (geomExtraParam (α ^ j))).map (Nat.cast : ℕ → ℝ)) =
          (1 / α ^ j) ^ 2 - (1 / α ^ j) ^ 1 := fun j _ ↦ by
      have hp0 : 0 < (geomExtraParam (α ^ j) : ℝ) := by
        rw [geomExtraParam_pow_coe hα0 hα1 j]; exact pow_pos hα0 j
      rw [(cumulants_geomCast_two_to_six hp0).1, geomExtraParam_pow_coe hα0 hα1 j, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, mul_sub]
  rw [hfun]
  simpa only [sub_zero] using (tendsto_rescaled_inv_pow_sum_diag hα0 hα1 (by decide : 1 ≤ 2)).sub
    (tendsto_rescaled_inv_pow_sum_lt hα0 hα1 (by decide : 1 ≤ 1) (by decide : 1 < 2))

private lemma tendsto_geomPureDeath_rescaled_cumulant_three {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (3 * r) *
        cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 3
          (pureDeathChainLaw (fun i ↦ α ^ i) r))
      Filter.atTop (𝓝 (2 / (1 - α ^ 3))) := by
  have hfun : (fun r : ℕ ↦ α ^ (3 * r) *
      cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 3
        (pureDeathChainLaw (fun i ↦ α ^ i) r)) =
      fun r : ℕ ↦ 2 * (α ^ (3 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 3) -
        3 * (α ^ (3 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 2) +
        (α ^ (3 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 1) := by
    ext r
    rw [cumulant_pureDeathDuration_eq_sum (ha_geom_pow hα0 hα1 r) (by decide)]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        cumulant id 3 ((geometricMeasure (geomExtraParam (α ^ j))).map (Nat.cast : ℕ → ℝ)) =
          2 * (1 / α ^ j) ^ 3 - 3 * (1 / α ^ j) ^ 2 + (1 / α ^ j) ^ 1 := fun j _ ↦ by
      have hp0 : 0 < (geomExtraParam (α ^ j) : ℝ) := by
        rw [geomExtraParam_pow_coe hα0 hα1 j]; exact pow_pos hα0 j
      rw [(cumulants_geomCast_two_to_six hp0).2.1, geomExtraParam_pow_coe hα0 hα1 j, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfun]
  have hd := (tendsto_rescaled_inv_pow_sum_diag hα0 hα1 (by decide : 1 ≤ 3)).const_mul 2
  have h2 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 2) (by decide : 2 < 3)).const_mul 3
  have h1 := tendsto_rescaled_inv_pow_sum_lt hα0 hα1 (by decide : 1 ≤ 1) (by decide : 1 < 3)
  simpa only [mul_one_div, mul_zero, add_zero, sub_zero] using (hd.sub h2).add h1

private lemma tendsto_geomPureDeath_rescaled_cumulant_four {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (4 * r) *
        cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 4
          (pureDeathChainLaw (fun i ↦ α ^ i) r))
      Filter.atTop (𝓝 (6 / (1 - α ^ 4))) := by
  have hfun : (fun r : ℕ ↦ α ^ (4 * r) *
      cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 4
        (pureDeathChainLaw (fun i ↦ α ^ i) r)) =
      fun r : ℕ ↦ 6 * (α ^ (4 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 4) -
        12 * (α ^ (4 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 3) +
        7 * (α ^ (4 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 2) -
        (α ^ (4 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 1) := by
    ext r
    rw [cumulant_pureDeathDuration_eq_sum (ha_geom_pow hα0 hα1 r) (by decide)]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        cumulant id 4 ((geometricMeasure (geomExtraParam (α ^ j))).map (Nat.cast : ℕ → ℝ)) =
          6 * (1 / α ^ j) ^ 4 - 12 * (1 / α ^ j) ^ 3 + 7 * (1 / α ^ j) ^ 2 -
            (1 / α ^ j) ^ 1 := fun j _ ↦ by
      have hp0 : 0 < (geomExtraParam (α ^ j) : ℝ) := by
        rw [geomExtraParam_pow_coe hα0 hα1 j]; exact pow_pos hα0 j
      rw [(cumulants_geomCast_two_to_six hp0).2.2.1, geomExtraParam_pow_coe hα0 hα1 j, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfun]
  have hd := (tendsto_rescaled_inv_pow_sum_diag hα0 hα1 (by decide : 1 ≤ 4)).const_mul 6
  have h3 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 3) (by decide : 3 < 4)).const_mul 12
  have h2 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 2) (by decide : 2 < 4)).const_mul 7
  have h1 := tendsto_rescaled_inv_pow_sum_lt hα0 hα1 (by decide : 1 ≤ 1) (by decide : 1 < 4)
  simpa only [mul_one_div, mul_zero, add_zero, sub_zero] using ((hd.sub h3).add h2).sub h1

private lemma tendsto_geomPureDeath_rescaled_cumulant_five {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (5 * r) *
        cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 5
          (pureDeathChainLaw (fun i ↦ α ^ i) r))
      Filter.atTop (𝓝 (24 / (1 - α ^ 5))) := by
  have hfun : (fun r : ℕ ↦ α ^ (5 * r) *
      cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 5
        (pureDeathChainLaw (fun i ↦ α ^ i) r)) =
      fun r : ℕ ↦ 24 * (α ^ (5 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 5) -
        60 * (α ^ (5 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 4) +
        50 * (α ^ (5 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 3) -
        15 * (α ^ (5 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 2) +
        (α ^ (5 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 1) := by
    ext r
    rw [cumulant_pureDeathDuration_eq_sum (ha_geom_pow hα0 hα1 r) (by decide)]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        cumulant id 5 ((geometricMeasure (geomExtraParam (α ^ j))).map (Nat.cast : ℕ → ℝ)) =
          24 * (1 / α ^ j) ^ 5 - 60 * (1 / α ^ j) ^ 4 + 50 * (1 / α ^ j) ^ 3 -
            15 * (1 / α ^ j) ^ 2 + (1 / α ^ j) ^ 1 := fun j _ ↦ by
      have hp0 : 0 < (geomExtraParam (α ^ j) : ℝ) := by
        rw [geomExtraParam_pow_coe hα0 hα1 j]; exact pow_pos hα0 j
      rw [(cumulants_geomCast_two_to_six hp0).2.2.2.1, geomExtraParam_pow_coe hα0 hα1 j, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfun]
  have hd := (tendsto_rescaled_inv_pow_sum_diag hα0 hα1 (by decide : 1 ≤ 5)).const_mul 24
  have h4 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 4) (by decide : 4 < 5)).const_mul 60
  have h3 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 3) (by decide : 3 < 5)).const_mul 50
  have h2 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 2) (by decide : 2 < 5)).const_mul 15
  have h1 := tendsto_rescaled_inv_pow_sum_lt hα0 hα1 (by decide : 1 ≤ 1) (by decide : 1 < 5)
  simpa only [mul_one_div, mul_zero, add_zero, sub_zero] using
    (((hd.sub h4).add h3).sub h2).add h1

private lemma tendsto_geomPureDeath_rescaled_cumulant_six {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (6 * r) *
        cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 6
          (pureDeathChainLaw (fun i ↦ α ^ i) r))
      Filter.atTop (𝓝 (120 / (1 - α ^ 6))) := by
  have hfun : (fun r : ℕ ↦ α ^ (6 * r) *
      cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 6
        (pureDeathChainLaw (fun i ↦ α ^ i) r)) =
      fun r : ℕ ↦ 120 * (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 6) -
        360 * (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 5) +
        390 * (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 4) -
        180 * (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 3) +
        31 * (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 2) -
        (α ^ (6 * r) * ∑ j ∈ Finset.Icc 1 r, (1 / α ^ j) ^ 1) := by
    ext r
    rw [cumulant_pureDeathDuration_eq_sum (ha_geom_pow hα0 hα1 r) (by decide)]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        cumulant id 6 ((geometricMeasure (geomExtraParam (α ^ j))).map (Nat.cast : ℕ → ℝ)) =
          120 * (1 / α ^ j) ^ 6 - 360 * (1 / α ^ j) ^ 5 + 390 * (1 / α ^ j) ^ 4 -
            180 * (1 / α ^ j) ^ 3 + 31 * (1 / α ^ j) ^ 2 - (1 / α ^ j) ^ 1 := fun j _ ↦ by
      have hp0 : 0 < (geomExtraParam (α ^ j) : ℝ) := by
        rw [geomExtraParam_pow_coe hα0 hα1 j]; exact pow_pos hα0 j
      rw [(cumulants_geomCast_two_to_six hp0).2.2.2.2, geomExtraParam_pow_coe hα0 hα1 j, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfun]
  have hd := (tendsto_rescaled_inv_pow_sum_diag hα0 hα1 (by decide : 1 ≤ 6)).const_mul 120
  have h5 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 5) (by decide : 5 < 6)).const_mul 360
  have h4 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 4) (by decide : 4 < 6)).const_mul 390
  have h3 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 3) (by decide : 3 < 6)).const_mul 180
  have h2 := (tendsto_rescaled_inv_pow_sum_lt hα0 hα1
    (by decide : 1 ≤ 2) (by decide : 2 < 6)).const_mul 31
  have h1 := tendsto_rescaled_inv_pow_sum_lt hα0 hα1 (by decide : 1 ≤ 1) (by decide : 1 < 6)
  simpa only [mul_one_div, mul_zero, add_zero, sub_zero] using
    ((((hd.sub h5).add h4).sub h3).add h2).sub h1

/-! ### 5. Rescaled central moment limits and limiting scaled moments -/

private lemma tendsto_geomPureDeath_rescaled_centralMoment_two {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (2 * r) * geomPureDeathCentralMoment α r 2)
      Filter.atTop (𝓝 (1 / (1 - α ^ 2))) := by
  have hfun : (fun r : ℕ ↦ α ^ (2 * r) * geomPureDeathCentralMoment α r 2) =
      fun r : ℕ ↦ α ^ (2 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
        (pureDeathChainLaw (fun i ↦ α ^ i) r) := by
    ext r
    rw [geomPureDeathCentralMoment_apply, ← cumulant_two_eq_centralMoment
      (zero_mem_interior_integrableExpSet_pureDeathDuration (ha_geom_pow hα0 hα1 r))]
  rw [hfun]
  exact tendsto_geomPureDeath_rescaled_cumulant_two hα0 hα1

private lemma tendsto_geomPureDeath_rescaled_centralMoment_three {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (3 * r) * geomPureDeathCentralMoment α r 3)
      Filter.atTop (𝓝 (2 / (1 - α ^ 3))) := by
  have hfun : (fun r : ℕ ↦ α ^ (3 * r) * geomPureDeathCentralMoment α r 3) =
      fun r : ℕ ↦ α ^ (3 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 3
        (pureDeathChainLaw (fun i ↦ α ^ i) r) := by
    ext r
    rw [geomPureDeathCentralMoment_apply, ← cumulant_three_eq_centralMoment
      (zero_mem_interior_integrableExpSet_pureDeathDuration (ha_geom_pow hα0 hα1 r))]
  rw [hfun]
  exact tendsto_geomPureDeath_rescaled_cumulant_three hα0 hα1

private lemma tendsto_geomPureDeath_rescaled_centralMoment_four {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (4 * r) * geomPureDeathCentralMoment α r 4)
      Filter.atTop (𝓝 (6 / (1 - α ^ 4) + 3 * (1 / (1 - α ^ 2)) ^ 2)) := by
  have hfun : (fun r : ℕ ↦ α ^ (4 * r) * geomPureDeathCentralMoment α r 4) =
      fun r : ℕ ↦ α ^ (4 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 4
          (pureDeathChainLaw (fun i ↦ α ^ i) r) +
        3 * (α ^ (2 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) ^ 2 := by
    ext r
    rw [geomPureDeathCentralMoment_apply, centralMoment_four_eq_cumulants
      (zero_mem_interior_integrableExpSet_pureDeathDuration (ha_geom_pow hα0 hα1 r))]
    have h4 : α ^ (4 * r) = (α ^ (2 * r)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [mul_add, h4]; ring
  rw [hfun]
  exact (tendsto_geomPureDeath_rescaled_cumulant_four hα0 hα1).add
    (((tendsto_geomPureDeath_rescaled_cumulant_two hα0 hα1).pow 2).const_mul 3)

private lemma tendsto_geomPureDeath_rescaled_centralMoment_five {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (5 * r) * geomPureDeathCentralMoment α r 5)
      Filter.atTop (𝓝 (24 / (1 - α ^ 5) +
        10 * (2 / (1 - α ^ 3)) * (1 / (1 - α ^ 2)))) := by
  have hfun : (fun r : ℕ ↦ α ^ (5 * r) * geomPureDeathCentralMoment α r 5) =
      fun r : ℕ ↦ α ^ (5 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 5
          (pureDeathChainLaw (fun i ↦ α ^ i) r) +
        10 * (α ^ (3 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 3
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) *
          (α ^ (2 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) := by
    ext r
    rw [geomPureDeathCentralMoment_apply, centralMoment_five_eq_cumulants
      (zero_mem_interior_integrableExpSet_pureDeathDuration (ha_geom_pow hα0 hα1 r))]
    have h5 : α ^ (5 * r) = α ^ (3 * r) * α ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_add, h5]; ring
  rw [hfun]
  exact (tendsto_geomPureDeath_rescaled_cumulant_five hα0 hα1).add
    (((tendsto_geomPureDeath_rescaled_cumulant_three hα0 hα1).const_mul 10).mul
      (tendsto_geomPureDeath_rescaled_cumulant_two hα0 hα1))

private lemma tendsto_geomPureDeath_rescaled_centralMoment_six {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r : ℕ ↦ α ^ (6 * r) * geomPureDeathCentralMoment α r 6)
      Filter.atTop (𝓝 (120 / (1 - α ^ 6) +
        15 * (6 / (1 - α ^ 4)) * (1 / (1 - α ^ 2)) +
        10 * (2 / (1 - α ^ 3)) ^ 2 + 15 * (1 / (1 - α ^ 2)) ^ 3)) := by
  have hfun : (fun r : ℕ ↦ α ^ (6 * r) * geomPureDeathCentralMoment α r 6) =
      fun r : ℕ ↦ α ^ (6 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 6
          (pureDeathChainLaw (fun i ↦ α ^ i) r) +
        15 * (α ^ (4 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 4
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) *
          (α ^ (2 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) +
        10 * (α ^ (3 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 3
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) ^ 2 +
        15 * (α ^ (2 * r) * cumulant (fun ω ↦ (pureDeathDuration ω : ℝ)) 2
          (pureDeathChainLaw (fun i ↦ α ^ i) r)) ^ 3 := by
    ext r
    rw [geomPureDeathCentralMoment_apply, centralMoment_six_eq_cumulants
      (zero_mem_interior_integrableExpSet_pureDeathDuration (ha_geom_pow hα0 hα1 r))]
    have h42 : α ^ (6 * r) = α ^ (4 * r) * α ^ (2 * r) := by rw [← pow_add]; congr 1; omega
    have h33 : α ^ (6 * r) = (α ^ (3 * r)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have h222 : α ^ (6 * r) = (α ^ (2 * r)) ^ 3 := by rw [← pow_mul]; congr 1; omega
    calc α ^ (6 * r) * _
        = α ^ (6 * r) * cumulant _ 6 _ +
          (α ^ (4 * r) * α ^ (2 * r)) * (15 * cumulant _ 4 _ * cumulant _ 2 _) +
          (α ^ (3 * r)) ^ 2 * (10 * cumulant _ 3 _ ^ 2) +
          (α ^ (2 * r)) ^ 3 * (15 * cumulant _ 2 _ ^ 3) := by
            rw [← h42, ← h33, ← h222]; ring
      _ = _ := by ring
  rw [hfun]
  have t6 := tendsto_geomPureDeath_rescaled_cumulant_six hα0 hα1
  have t4 := tendsto_geomPureDeath_rescaled_cumulant_four hα0 hα1
  have t3 := tendsto_geomPureDeath_rescaled_cumulant_three hα0 hα1
  have t2 := tendsto_geomPureDeath_rescaled_cumulant_two hα0 hα1
  exact ((t6.add ((t4.const_mul 15).mul t2)).add ((t3.pow 2).const_mul 10)).add
    ((t2.pow 3).const_mul 15)

private lemma tendsto_geomPureDeathScaledMoment_of_rescaled {α M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ}
    (hM : Filter.Tendsto (fun r : ℕ ↦ α ^ (m * r) * geomPureDeathCentralMoment α r m)
      Filter.atTop (𝓝 M)) :
    Filter.Tendsto (fun r : ℕ ↦ geomPureDeathScaledMoment α r m)
      Filter.atTop (𝓝 (M / (1 / (1 - α ^ 2)) ^ ((m : ℝ) / 2))) := by
  simp_rw [geomPureDeathScaledMoment_eq_rescaled hα0 _ m]
  have hM2_pos : 0 < 1 / (1 - α ^ 2) := div_pos zero_lt_one (by nlinarith)
  have hden : Filter.Tendsto
      (fun r : ℕ ↦ (α ^ (2 * r) * geomPureDeathCentralMoment α r 2) ^ ((m : ℝ) / 2))
      Filter.atTop (𝓝 ((1 / (1 - α ^ 2)) ^ ((m : ℝ) / 2))) :=
    (Real.continuousAt_rpow_const (1 / (1 - α ^ 2)) ((m : ℝ) / 2)
      (Or.inl hM2_pos.ne')).tendsto.comp
      (tendsto_geomPureDeath_rescaled_centralMoment_two hα0 hα1)
  exact hM.div hden (Real.rpow_pos_of_pos hM2_pos ((m : ℝ) / 2)).ne'

/-- **Limiting skewness of the geometric pure-death Markov process** (`0 < α < 1`):
`lim_{r → ∞} m_3 / m_2^{3/2} = √(4 (1 - α) (α + 1)^3 / (α^2 + α + 1)^2)`. -/
theorem tendsto_geomPureDeathSkewness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r ↦ geomPureDeathScaledMoment α r 3) Filter.atTop
      (𝓝 (Real.sqrt (4 * (1 - α) * (α + 1) ^ 3 / (α ^ 2 + α + 1) ^ 2))) := by
  have htend := tendsto_geomPureDeathScaledMoment_of_rescaled hα0 hα1
    (tendsto_geomPureDeath_rescaled_centralMoment_three hα0 hα1)
  set L := (2 / (1 - α ^ 3)) / (1 / (1 - α ^ 2)) ^ (((3 : ℕ) : ℝ) / 2)
  have hα3_pos : 0 < 1 - α ^ 3 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
  have hM2_pos : 0 < 1 / (1 - α ^ 2) := div_pos zero_lt_one (by nlinarith)
  have hL_nonneg : 0 ≤ L := div_nonneg (div_pos zero_lt_two hα3_pos).le
    (Real.rpow_pos_of_pos hM2_pos _).le
  have hL_sq : L ^ 2 = 4 * (1 - α) * (α + 1) ^ 3 / (α ^ 2 + α + 1) ^ 2 := by
    dsimp [L]
    rw [div_pow, ← Real.rpow_mul_natCast hM2_pos.le]
    have hexp : (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have h1 : 1 - α ^ 2 ≠ 0 := by nlinarith
    have h2 : 1 - α ^ 3 ≠ 0 := hα3_pos.ne'
    have h3 : α ^ 2 + α + 1 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rw [← hL_sq, Real.sqrt_sq hL_nonneg]
  exact htend

/-- **Limiting kurtosis of the geometric pure-death Markov process** (`0 < α < 1`):
`lim_{r → ∞} m_4 / m_2^2 = 3 (3 - α^2) / (α^2 + 1)`. -/
theorem tendsto_geomPureDeathKurtosis {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r ↦ geomPureDeathScaledMoment α r 4) Filter.atTop
      (𝓝 (3 * (3 - α ^ 2) / (α ^ 2 + 1))) := by
  have htend := tendsto_geomPureDeathScaledMoment_of_rescaled hα0 hα1
    (tendsto_geomPureDeath_rescaled_centralMoment_four hα0 hα1)
  have heq : (6 / (1 - α ^ 4) + 3 * (1 / (1 - α ^ 2)) ^ 2) /
      (1 / (1 - α ^ 2)) ^ (((4 : ℕ) : ℝ) / 2) =
      3 * (3 - α ^ 2) / (α ^ 2 + 1) := by
    have hexp : (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hα4_pos : 0 < 1 - α ^ 4 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
    have h1 : 1 - α ^ 2 ≠ 0 := by nlinarith
    have h2 : 1 - α ^ 4 ≠ 0 := hα4_pos.ne'
    have h3 : α ^ 2 + 1 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rwa [heq] at htend

/-- **Limiting scaled fifth moment of the geometric pure-death Markov process** (`0 < α < 1`). -/
theorem tendsto_geomPureDeathScaledFifthMoment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r ↦ geomPureDeathScaledMoment α r 5) Filter.atTop
      (𝓝 (Real.sqrt (16 * (1 - α) * (α ^ 4 + α ^ 3 - 5 * α ^ 2 - 11 * α - 11) ^ 2 *
        (α + 1) ^ 3 / ((α ^ 2 + α + 1) ^ 2 * (α ^ 4 + α ^ 3 + α ^ 2 + α + 1) ^ 2)))) := by
  have htend := tendsto_geomPureDeathScaledMoment_of_rescaled hα0 hα1
    (tendsto_geomPureDeath_rescaled_centralMoment_five hα0 hα1)
  set M5 := 24 / (1 - α ^ 5) + 10 * (2 / (1 - α ^ 3)) * (1 / (1 - α ^ 2))
  set L := M5 / (1 / (1 - α ^ 2)) ^ (((5 : ℕ) : ℝ) / 2)
  have hα2_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hα3_pos : 0 < 1 - α ^ 3 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
  have hα5_pos : 0 < 1 - α ^ 5 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
  have hM2_pos : 0 < 1 / (1 - α ^ 2) := div_pos zero_lt_one hα2_pos
  have hM5_pos : 0 < M5 := by
    dsimp [M5]
    positivity
  have hL_nonneg : 0 ≤ L := div_nonneg hM5_pos.le (Real.rpow_pos_of_pos hM2_pos _).le
  have hL_sq : L ^ 2 =
      16 * (1 - α) * (α ^ 4 + α ^ 3 - 5 * α ^ 2 - 11 * α - 11) ^ 2 * (α + 1) ^ 3 /
        ((α ^ 2 + α + 1) ^ 2 * (α ^ 4 + α ^ 3 + α ^ 2 + α + 1) ^ 2) := by
    dsimp [L, M5]
    rw [div_pow, ← Real.rpow_mul_natCast hM2_pos.le]
    have hexp : (5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have h1 : 1 - α ^ 2 ≠ 0 := hα2_pos.ne'
    have h2 : 1 - α ^ 3 ≠ 0 := hα3_pos.ne'
    have h3 : 1 - α ^ 5 ≠ 0 := hα5_pos.ne'
    have h4 : α ^ 2 + α + 1 ≠ 0 := by nlinarith
    have h5 : α ^ 4 + α ^ 3 + α ^ 2 + α + 1 ≠ 0 := by
      have : 0 < α ^ 4 + α ^ 3 + α ^ 2 + α + 1 := by positivity
      exact this.ne'
    field_simp [h1, h2, h3, h4, h5]
    ring
  rw [← hL_sq, Real.sqrt_sq hL_nonneg]
  exact htend

/-- **Limiting scaled sixth moment of the geometric pure-death Markov process** (`0 < α < 1`). -/
theorem tendsto_geomPureDeathScaledSixthMoment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (fun r ↦ geomPureDeathScaledMoment α r 6) Filter.atTop
      (𝓝 ((5 * α ^ 8 + 5 * α ^ 7 - 45 * α ^ 6 - 130 * α ^ 5 - 180 * α ^ 4 - 50 * α ^ 3 +
        135 * α ^ 2 + 265 * α + 265) /
        ((α ^ 2 + 1) * (α ^ 2 - α + 1) * (α ^ 2 + α + 1) ^ 2))) := by
  have htend := tendsto_geomPureDeathScaledMoment_of_rescaled hα0 hα1
    (tendsto_geomPureDeath_rescaled_centralMoment_six hα0 hα1)
  have heq : (120 / (1 - α ^ 6) + 15 * (6 / (1 - α ^ 4)) * (1 / (1 - α ^ 2)) +
      10 * (2 / (1 - α ^ 3)) ^ 2 + 15 * (1 / (1 - α ^ 2)) ^ 3) /
      (1 / (1 - α ^ 2)) ^ (((6 : ℕ) : ℝ) / 2) =
      (5 * α ^ 8 + 5 * α ^ 7 - 45 * α ^ 6 - 130 * α ^ 5 - 180 * α ^ 4 - 50 * α ^ 3 +
        135 * α ^ 2 + 265 * α + 265) /
        ((α ^ 2 + 1) * (α ^ 2 - α + 1) * (α ^ 2 + α + 1) ^ 2) := by
    have hexp : (((6 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hα2_pos : 0 < 1 - α ^ 2 := by nlinarith
    have hα3_pos : 0 < 1 - α ^ 3 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
    have hα4_pos : 0 < 1 - α ^ 4 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
    have hα6_pos : 0 < 1 - α ^ 6 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
    have h1 : 1 - α ^ 2 ≠ 0 := hα2_pos.ne'
    have h2 : 1 - α ^ 3 ≠ 0 := hα3_pos.ne'
    have h3 : 1 - α ^ 4 ≠ 0 := hα4_pos.ne'
    have h4 : 1 - α ^ 6 ≠ 0 := hα6_pos.ne'
    field_simp (disch := first | assumption | nlinarith)
    ring
  rwa [heq] at htend

end Papers.arxiv_2301_05633
