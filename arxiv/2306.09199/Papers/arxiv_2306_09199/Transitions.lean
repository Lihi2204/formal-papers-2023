module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Defs

/-!
# Label Transition Operators, Master ODE, and Ranking Weights (`arXiv:2306.09199v2`)

This module formalizes Section 2.2 of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`), proving
pointwise and integral mass conservation for the follower/leader label transition operators,
closed-form solutions and exponential convergence of the constant-rate master ODE, continuum and
empirical Haskovec ranking weights, and threshold/mixed switching rates.

## Main declarations

- `Papers.arxiv_2306_09199.transitionFollower_add_transitionLeader`,
  `Papers.arxiv_2306_09199.integral_transitionFollower_add_transitionLeader`: pointwise and
  integrated zero-sum conservation of label transitions.
- `Papers.arxiv_2306_09199.stationary_fractions_sum_one`,
  `Papers.arxiv_2306_09199.stationary_balance`,
  `Papers.arxiv_2306_09199.masterODELeaderSolution`,
  `Papers.arxiv_2306_09199.masterODEFollowerSolution`,
  `Papers.arxiv_2306_09199.hasDerivAt_masterODE_leader`,
  `Papers.arxiv_2306_09199.hasDerivAt_masterODE_follower`,
  `Papers.arxiv_2306_09199.tendsto_masterODE_leader`,
  `Papers.arxiv_2306_09199.tendsto_masterODE_follower`: stationary fractions and exact master ODE
  dynamics.
- `Papers.arxiv_2306_09199.continuumRankWeight`,
  `Papers.arxiv_2306_09199.continuumRankWeight_eq_setIntegral`,
  `Papers.arxiv_2306_09199.empiricalRankWeight`,
  `Papers.arxiv_2306_09199.weightedRateLToF`, `Papers.arxiv_2306_09199.weightedRateFToL`,
  `Papers.arxiv_2306_09199.mixedRateLToF`, `Papers.arxiv_2306_09199.mixedRateFToL`: Haskovec
  ranking weights and weighted/mixed switching rates.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Label transition conservation and stationary species fractions -/

/-- Zero-sum conservation of label transitions `T[f₀](x) + T[f₁](x) = 0`. -/
@[simp]
theorem transitionFollower_add_transitionLeader {d : ℕ}
    (π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    transitionFollower π_LF π_FL f₀ f₁ x + transitionLeader π_LF π_FL f₀ f₁ x = 0 := by
  simp only [transitionFollower_def, transitionLeader_def]
  ring

/-- Integrated mass conservation `∫ T[f₀](x) dx + ∫ T[f₁](x) dx = 0` for integrable transition
fluxes. -/
theorem integral_transitionFollower_add_transitionLeader {d : ℕ}
    {π_LF π_FL f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLF : Integrable (fun x ↦ π_LF x * f₁ x) volume)
    (hFL : Integrable (fun x ↦ π_FL x * f₀ x) volume) :
    (∫ x, transitionFollower π_LF π_FL f₀ f₁ x ∂volume) +
      (∫ x, transitionLeader π_LF π_FL f₀ f₁ x ∂volume) = 0 := by
  simp_rw [transitionFollower_def, transitionLeader_def]
  rw [integral_sub hLF hFL, integral_sub hFL hLF]
  ring

/-- Positivity of the stationary follower fraction for positive transition rates. -/
theorem stationaryFollowerFraction_pos {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL) :
    0 < stationaryFollowerFraction π_LF π_FL :=
  div_pos hLF (add_pos hLF hFL)

/-- Positivity of the stationary leader fraction for positive transition rates. -/
theorem stationaryLeaderFraction_pos {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL) :
    0 < stationaryLeaderFraction π_LF π_FL :=
  div_pos hFL (add_pos hLF hFL)

/-- The stationary follower and leader fractions sum to `1` when `π_LF + π_FL ≠ 0`. -/
theorem stationary_fractions_sum_one {π_LF π_FL : ℝ} (hsum : π_LF + π_FL ≠ 0) :
    stationaryFollowerFraction π_LF π_FL + stationaryLeaderFraction π_LF π_FL = 1 := by
  rw [stationaryFollowerFraction_def, stationaryLeaderFraction_def, ← add_div, div_self hsum]

/-- Detailed balance `π_FL ρ₀^∞ - π_LF ρ₁^∞ = 0` at the stationary species fractions. -/
theorem stationary_balance (π_LF π_FL : ℝ) :
    π_FL * stationaryFollowerFraction π_LF π_FL -
      π_LF * stationaryLeaderFraction π_LF π_FL = 0 := by
  rw [stationaryFollowerFraction_def, stationaryLeaderFraction_def]
  ring

/-! ### Constant-rate master ODE solutions and convergence -/

/-- Closed-form solution of the constant-rate leader-fraction master ODE
`ρ₁'(t) = π_FL (1 - ρ₁(t)) - π_LF ρ₁(t)` converges exponentially to `ρ₁^∞` as `t → ∞`. -/
theorem tendsto_masterODE_leader {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL)
    (ρ₁₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        stationaryLeaderFraction π_LF π_FL +
          (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) * Real.exp (-(π_LF + π_FL) * t))
      atTop (𝓝 (stationaryLeaderFraction π_LF π_FL)) := by
  have hsum : 0 < π_LF + π_FL := add_pos hLF hFL
  have hlin : Tendsto (fun t : ℝ ↦ -(π_LF + π_FL) * t) atTop atBot := by
    have h1 := Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hsum)
    exact h1.congr fun t ↦ by dsimp [Function.comp_def]; ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(π_LF + π_FL) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using tendsto_const_nhds.add (hexp.const_mul (ρ₁₀ - stationaryLeaderFraction π_LF π_FL))

/-- Closed-form leader fraction solution `ρ₁(t)` of the constant-rate master ODE
`ρ₁'(t) = π_FL ρ₀(t) - π_LF ρ₁(t)` with initial leader fraction `ρ₁(0) = ρ₁₀`. -/
noncomputable def masterODELeaderSolution (π_LF π_FL ρ₁₀ t : ℝ) : ℝ :=
  stationaryLeaderFraction π_LF π_FL +
    (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) * Real.exp (-(π_LF + π_FL) * t)

/-- Definitional expansion of `masterODELeaderSolution`. -/
lemma masterODELeaderSolution_def (π_LF π_FL ρ₁₀ t : ℝ) :
    masterODELeaderSolution π_LF π_FL ρ₁₀ t =
      stationaryLeaderFraction π_LF π_FL +
        (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) * Real.exp (-(π_LF + π_FL) * t) :=
  rfl

/-- Closed-form follower fraction solution `ρ₀(t) = 1 - ρ₁(t)` of the constant-rate master ODE. -/
noncomputable def masterODEFollowerSolution (π_LF π_FL ρ₁₀ t : ℝ) : ℝ :=
  1 - masterODELeaderSolution π_LF π_FL ρ₁₀ t

/-- Definitional expansion of `masterODEFollowerSolution`. -/
lemma masterODEFollowerSolution_def (π_LF π_FL ρ₁₀ t : ℝ) :
    masterODEFollowerSolution π_LF π_FL ρ₁₀ t =
      1 - masterODELeaderSolution π_LF π_FL ρ₁₀ t :=
  rfl

/-- Total species fraction conservation `ρ₀(t) + ρ₁(t) = 1` along the master ODE solution. -/
theorem masterODE_sum_eq_one (π_LF π_FL ρ₁₀ t : ℝ) :
    masterODEFollowerSolution π_LF π_FL ρ₁₀ t +
      masterODELeaderSolution π_LF π_FL ρ₁₀ t = 1 := by
  simp [masterODEFollowerSolution_def]

/-- Initial condition `ρ₁(0) = ρ₁₀` of `masterODELeaderSolution`. -/
theorem masterODELeaderSolution_zero (π_LF π_FL ρ₁₀ : ℝ) :
    masterODELeaderSolution π_LF π_FL ρ₁₀ 0 = ρ₁₀ := by
  simp [masterODELeaderSolution_def]

/-- Time derivative of `masterODELeaderSolution`:
`ρ₁'(t) = π_FL ρ₀(t) - π_LF ρ₁(t)` whenever `π_LF + π_FL ≠ 0`. -/
theorem hasDerivAt_masterODE_leader {π_LF π_FL : ℝ} (hsum : π_LF + π_FL ≠ 0)
    (ρ₁₀ t : ℝ) :
    HasDerivAt (masterODELeaderSolution π_LF π_FL ρ₁₀)
      (π_FL * masterODEFollowerSolution π_LF π_FL ρ₁₀ t -
        π_LF * masterODELeaderSolution π_LF π_FL ρ₁₀ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(π_LF + π_FL) * s) (-(π_LF + π_FL)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(π_LF + π_FL))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(π_LF + π_FL) * s))
      (Real.exp (-(π_LF + π_FL) * t) * -(π_LF + π_FL)) t :=
    (Real.hasDerivAt_exp _).comp t hlin
  have hfun : masterODELeaderSolution π_LF π_FL ρ₁₀ =
      (fun _ : ℝ ↦ stationaryLeaderFraction π_LF π_FL) +
        fun s : ℝ ↦
          (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) * Real.exp (-(π_LF + π_FL) * s) :=
    rfl
  have hsol : HasDerivAt (masterODELeaderSolution π_LF π_FL ρ₁₀)
      ((ρ₁₀ - stationaryLeaderFraction π_LF π_FL) *
        (Real.exp (-(π_LF + π_FL) * t) * -(π_LF + π_FL))) t := by
    rw [hfun]
    simpa using (hasDerivAt_const t (stationaryLeaderFraction π_LF π_FL)).add
      (hexp.const_mul (ρ₁₀ - stationaryLeaderFraction π_LF π_FL))
  convert hsol using 1
  simp only [masterODEFollowerSolution_def, masterODELeaderSolution_def,
    stationaryLeaderFraction_def]
  field_simp [hsum]
  ring

/-- Time derivative of `masterODEFollowerSolution`:
`ρ₀'(t) = π_LF ρ₁(t) - π_FL ρ₀(t)` whenever `π_LF + π_FL ≠ 0`. -/
theorem hasDerivAt_masterODE_follower {π_LF π_FL : ℝ} (hsum : π_LF + π_FL ≠ 0)
    (ρ₁₀ t : ℝ) :
    HasDerivAt (masterODEFollowerSolution π_LF π_FL ρ₁₀)
      (π_LF * masterODELeaderSolution π_LF π_FL ρ₁₀ t -
        π_FL * masterODEFollowerSolution π_LF π_FL ρ₁₀ t) t := by
  have hsub : HasDerivAt (masterODEFollowerSolution π_LF π_FL ρ₁₀)
      (0 - (π_FL * masterODEFollowerSolution π_LF π_FL ρ₁₀ t -
        π_LF * masterODELeaderSolution π_LF π_FL ρ₁₀ t)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_masterODE_leader hsum ρ₁₀ t)
  convert hsub using 1
  ring

/-- Asymptotic convergence `ρ₀(t) → ρ₀^∞` as `t → ∞` for positive transition rates
`0 < π_LF, π_FL`. -/
theorem tendsto_masterODE_follower {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL)
    (ρ₁₀ : ℝ) :
    Tendsto (masterODEFollowerSolution π_LF π_FL ρ₁₀) atTop
      (𝓝 (stationaryFollowerFraction π_LF π_FL)) := by
  have hlim :
      Tendsto
        (fun t : ℝ ↦
          1 -
            (stationaryLeaderFraction π_LF π_FL +
              (ρ₁₀ - stationaryLeaderFraction π_LF π_FL) * Real.exp (-(π_LF + π_FL) * t)))
        atTop (𝓝 (1 - stationaryLeaderFraction π_LF π_FL)) :=
    tendsto_const_nhds.sub (tendsto_masterODE_leader hLF hFL ρ₁₀)
  have hstat : 1 - stationaryLeaderFraction π_LF π_FL = stationaryFollowerFraction π_LF π_FL := by
    linarith [stationary_fractions_sum_one (add_pos hLF hFL).ne']
  rwa [hstat] at hlim

/-! ### Haskovec ranking weights and switching rates -/

/-- Continuum Haskovec ranking weight `ω(x)` of position `x` under total population density `g`
relative to reference best position `xMin`, guarded to return `0` when `E x = E xMin`. -/
noncomputable def continuumRankWeight {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if E x = E xMin then 0 else
    ∫ y, (if |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ) else 0) *
      g y ∂volume

/-- Definitional expansion of `continuumRankWeight`. -/
lemma continuumRankWeight_def {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    continuumRankWeight E xMin g x =
      if E x = E xMin then 0 else
        ∫ y, (if |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ) else 0) *
          g y ∂volume := by
  unfold continuumRankWeight
  by_cases h : E x = E xMin
  · simp [h]
  · simp only [h, ↓reduceIte]

/-- At the best position `x = xMin`, the continuum Haskovec ranking weight vanishes. -/
theorem continuumRankWeight_min_eq_zero {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumRankWeight E xMin g xMin = 0 := by
  simp [continuumRankWeight_def]

/-- Nonnegativity of the continuum Haskovec ranking weight `0 ≤ ω(x)` for a nonnegative density
`g`. -/
theorem continuumRankWeight_nonneg {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ y, 0 ≤ g y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ continuumRankWeight E xMin g x := by
  rw [continuumRankWeight_def]
  split_ifs
  · exact le_rfl
  · refine integral_nonneg fun y ↦ mul_nonneg ?_ (hg y)
    split_ifs <;> norm_num

/-- Upper bound `ω(x) ≤ 1` on the continuum Haskovec ranking weight for a normalized nonnegative
density `g`. -/
theorem continuumRankWeight_le_one {d : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ y, 0 ≤ g y) (hg_int : Integrable g volume)
    (hg_mass : ∫ y, g y ∂volume = 1) (x : EuclideanSpace ℝ (Fin d)) :
    continuumRankWeight E xMin g x ≤ 1 := by
  rw [continuumRankWeight_def]
  split_ifs
  · norm_num
  · by_cases hint : Integrable (fun y ↦
        (if |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ) else 0) * g y)
        volume
    · calc
        ∫ y, (if |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ) else 0) *
            g y ∂volume
          ≤ ∫ y, g y ∂volume := by
              refine integral_mono hint hg_int fun y ↦ ?_
              split_ifs
              · simp
              · simp [hg y]
        _ = 1 := hg_mass
    · rw [integral_undef hint]
      norm_num

/-- When `E x ≠ E xMin`, `continuumRankWeight E xMin g x` equals the set integral of `g` over the
sublevel energy shell `{y | |E xMin - E y| < |E xMin - E x|}`. -/
theorem continuumRankWeight_eq_setIntegral {d : ℕ}
    {E g : EuclideanSpace ℝ (Fin d) → ℝ} (hE_meas : Measurable E)
    {xMin x : EuclideanSpace ℝ (Fin d)} (hx : E x ≠ E xMin) :
    continuumRankWeight E xMin g x =
      ∫ y in {y | |E xMin - E y| < |E xMin - E x|}, g y ∂volume := by
  have hden : 0 < |E xMin - E x| := abs_pos.mpr (sub_ne_zero.mpr hx.symm)
  have hS : MeasurableSet {y | |E xMin - E y| < |E xMin - E x|} :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub hE_meas))
      measurable_const
  rw [continuumRankWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hiff : |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 ↔
      |E xMin - E y| < |E xMin - E x| := by
    simp only [Set.mem_Ico, div_lt_one hden, and_iff_right_iff_imp]
    intro _
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases hy : |E xMin - E y| < |E xMin - E x|
  · have hy' : |E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1 := hiff.mpr hy
    simp [hy, hy']
  · have hy' : ¬ (|E xMin - E y| / |E xMin - E x| ∈ Set.Ico (0 : ℝ) 1) := mt hiff.mp hy
    simp [hy, hy']

/-- Empirical Haskovec ranking weight `ω(x)` of agent position `x` relative to an `N`-agent
configuration with current best position `xMin`. -/
noncomputable def empiricalRankWeight {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (agents : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun j : Fin N ↦
    |E xMin - E (agents j)| < |E xMin - E x|).card : ℝ) / (N : ℝ)

/-- Nonnegativity of the empirical Haskovec ranking weight `0 ≤ ω(x)`. -/
theorem empiricalRankWeight_nonneg {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (agents : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalRankWeight E xMin agents x := by
  unfold empiricalRankWeight
  positivity

/-- Upper bound `ω(x) ≤ 1` on the empirical Haskovec ranking weight. -/
theorem empiricalRankWeight_le_one {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (agents : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalRankWeight E xMin agents x ≤ 1 := by
  unfold empiricalRankWeight
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- At the best position `x = xMin`, the empirical Haskovec ranking weight vanishes. -/
theorem empiricalRankWeight_min_eq_zero {d N : ℕ} (E : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMin : EuclideanSpace ℝ (Fin d)) (agents : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalRankWeight E xMin agents xMin = 0 := by
  unfold empiricalRankWeight
  simp [not_lt_of_ge (abs_nonneg _)]

/-- Threshold leader-to-follower transition rate `π_{L→F}` for rank weight `ω` and threshold
`ωBar`. -/
noncomputable def weightedRateLToF (ω ωBar : ℝ) : ℝ :=
  if ωBar < ω then 1 else 0

/-- Threshold follower-to-leader transition rate `π_{F→L}` for rank weight `ω` and threshold
`ωBar`. -/
noncomputable def weightedRateFToL (ω ωBar : ℝ) : ℝ :=
  if ω < ωBar then 1 else 0

/-- Mixed leader-to-follower transition rate combining weighted threshold (`pBar`) and random
(`1 - pBar`) switching. -/
noncomputable def mixedRateLToF (pBar ω ωBar π_LF : ℝ) : ℝ :=
  pBar * weightedRateLToF ω ωBar + (1 - pBar) * π_LF

/-- Mixed follower-to-leader transition rate combining weighted threshold (`pBar`) and random
(`1 - pBar`) switching. -/
noncomputable def mixedRateFToL (pBar ω ωBar π_FL : ℝ) : ℝ :=
  pBar * weightedRateFToL ω ωBar + (1 - pBar) * π_FL

end Papers.arxiv_2306_09199
