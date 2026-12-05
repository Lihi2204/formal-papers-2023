module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, Peter Ochs,
   "Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
   arXiv:2311.10053, https://arxiv.org/abs/2311.10053v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, and Peter Ochs,
"Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
arXiv:2311.10053 (v1), https://arxiv.org/abs/2311.10053v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_10053/README.md.
-/

public import Papers.arxiv_2311_10053.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lyapunov Damping for Convex Optimization: Asymptotic Convergence and Near-Optimal Rates

Asymptotic energy vanishing, dyadic bootstrap of polynomial rates, near-optimal `o(1 / t ^ (2 - δ))`
convergence of function values, and damping decay sharpness for the autonomous closed-loop Lyapunov
Damping (`IsLDSolution`) dynamical system of Severin Maier, Camille Castera, and Peter Ochs,
*Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization*
(`arXiv:2311.10053v1`).

## Main declarations

* `Papers.arxiv_2311_10053.tendsto_zero_of_integrableOn_of_tendsto`,
  `Papers.arxiv_2311_10053.not_exists_tendsto_or_tendsto_zero_of_integrableOn`,
  `Papers.arxiv_2311_10053.tendsto_rpow_add_one_mul_zero_of_antitoneOn_of_integrableOn`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero_of_smooth`,
  `Papers.arxiv_2311_10053.integrableOn_of_tendsto_rpow_mul`: improper-integral calculus lemmas
  connecting tail
  integrability on `[t₀, +∞)` and polynomial decay at `+∞`.
* `Papers.arxiv_2311_10053.ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.deriv_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_deriv_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.deriv_deriv_ldAnchor_eq`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_sub_le_of_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_le_of_mem_argminSet`: quadratic anchor functional
  `(1 / 2) * ‖x t - z‖ ^ 2`, its first and second derivatives along `LD` trajectories, and the
  anchor differential inequality.
* `Papers.arxiv_2311_10053.IsLDSolution.integrableOn_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.integrableOn_ldEnergy_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_ldEnergy_zero_of_isBounded`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_norm_deriv_zero_of_isBounded`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_ldEnergy_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_norm_deriv_zero`: integrability of `ldEnergy` and
  asymptotic
  vanishing of energy, optimality gap, and velocity norm for bounded `LD` trajectories.
* `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_one_div`,
  `Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_one_div`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_one_div_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_one_div_of_smooth`: initial `o(1 / t)`
  convergence
  rate.
* `Papers.arxiv_2311_10053.ldAlpha`, `Papers.arxiv_2311_10053.ldAlpha_sub_one`,
  `Papers.arxiv_2311_10053.tendsto_ldAlpha`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_ldAlpha`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_ldAlpha_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_two_sub`,
  `Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_rpow_two_sub`: dyadic exponent
  sequence
  `2 - (1 / 2) ^ (n - 1)`, inductive `o(1 / t ^ (α_n - α_{n-1} ε))` energy rates, and the headline
  near-optimal `o(1 / t ^ (2 - δ))` rate for every `δ > 0`.
* `Papers.arxiv_2311_10053.IsLDSolution.not_integrableOn_sqrt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_integrableOn_sqrt_ldEnergy_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one_of_smooth`:
  non-integrability and `1 / t` decay barrier for the closed-loop damping `√(ldEnergy f t₀ x t)`
  along non-constant bounded trajectories.

## Source correspondence

Read against `arxiv.tex` (`arXiv:2311.10053v1`):

* Section 1 (`lines 197–202`): `\label{thm::fastratedelta}`
  (`Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_rpow_two_sub`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_two_sub`).
* Section 4.2 (`lines 339–381`): `\label{thm::convto0}`
  (`Papers.arxiv_2311_10053.IsLDSolution.tendsto_ldEnergy_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_norm_deriv_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_ldEnergy_zero_of_isBounded`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_norm_deriv_zero_of_isBounded`),
  `\label{lem::convto0}`
  (`Papers.arxiv_2311_10053.tendsto_zero_of_integrableOn_of_tendsto`,
  `Papers.arxiv_2311_10053.not_exists_tendsto_or_tendsto_zero_of_integrableOn`),
  `\label{eq::hztdot}`
  (`Papers.arxiv_2311_10053.ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.deriv_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_deriv_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.deriv_deriv_ldAnchor_eq`), `\label{eq::anchorfunctionode}`
  (`Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_sub_le_of_ldAnchor`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_le_of_mem_argminSet`), `\label{eq::Eintegrable}`
  (`Papers.arxiv_2311_10053.IsLDSolution.integrableOn_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.integrableOn_ldEnergy_of_smooth`).
* Section 4.3 (`lines 385–544`): `\label{lem::integrable_littleo}`
  (`Papers.arxiv_2311_10053.tendsto_rpow_add_one_mul_zero_of_antitoneOn_of_integrableOn`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero_of_smooth`),
  `\label{prop::rate_n=1}` (`Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_one_div`,
  `Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_one_div`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_one_div_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.sub_fStar_isLittleO_one_div_of_smooth`),
  `\label{eq::alphan}`
  (`Papers.arxiv_2311_10053.ldAlpha`, `Papers.arxiv_2311_10053.ldAlpha_sub_one`,
  `Papers.arxiv_2311_10053.tendsto_ldAlpha`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_ldAlpha`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_isLittleO_rpow_ldAlpha_of_smooth`),
  `\label{lem::littleo_integrable}` (`Papers.arxiv_2311_10053.integrableOn_of_tendsto_rpow_mul`).
* Section 4.4 (`lines 562–608`): `\label{prop::notfaster}`
  (`Papers.arxiv_2311_10053.IsLDSolution.not_integrableOn_sqrt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_integrableOn_sqrt_ldEnergy_of_smooth`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one`,
  `Papers.arxiv_2311_10053.IsLDSolution.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one_of_smooth`).
* Appendix B (`\label{app::proofsoflemmata}`, `lines 888–929`): proofs of
  `Papers.arxiv_2311_10053.not_exists_tendsto_or_tendsto_zero_of_integrableOn`,
  `Papers.arxiv_2311_10053.IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero`, and
  `Papers.arxiv_2311_10053.integrableOn_of_tendsto_rpow_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.Optimization.FirstOrder Set Topology
open scoped Asymptotics ContDiff InnerProductSpace

namespace Papers.arxiv_2311_10053

/-! ### Improper-integral calculus lemmas -/

section CalculusLemmas

private lemma integrableOn_Ici_of_intervalIntegral_le {g : ℝ → ℝ} {t₀ : ℝ} (B : ℝ)
    (hg_cont : ContinuousOn g (Set.Ici t₀)) (hg_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ g t)
    (hB : ∀ᶠ T in atTop, ∫ s in t₀..T, g s ≤ B) : IntegrableOn g (Set.Ici t₀) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀ (b := fun T : ℝ ↦ T) (l := atTop)
    (fun T ↦ ?_) tendsto_id ?_
  · rcases le_or_gt t₀ T with hT | hT
    · exact (hg_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop t₀, hB] with T hT hBT
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans_le hBT
    rw [Set.uIcc_of_le hT] at hs
    exact Real.norm_of_nonneg (hg_nn s hs.1)

private lemma antideriv_on_Ici {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContinuousOn g (Set.Ici t₀)) :
    let G := fun s : ℝ ↦ ∫ u in t₀..s, g (max u t₀)
    Continuous G ∧ (∀ s : ℝ, HasDerivAt G (g (max s t₀)) s) ∧ G t₀ = 0 ∧
      ∀ T ≥ t₀, G T = ∫ s in t₀..T, g s := by
  have hgExt : Continuous (fun u : ℝ ↦ g (max u t₀)) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u t₀
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s ↦ ∫ u in t₀..s, g (max u t₀)) (g (max s t₀)) s :=
    fun s ↦ (hgExt.integral_hasStrictDerivAt t₀ s).hasDerivAt
  refine ⟨continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt, hderiv, by simp,
    fun T hT ↦ intervalIntegral.integral_congr fun s hs ↦ ?_⟩
  rw [Set.uIcc_of_le hT] at hs
  simp [max_eq_left hs.1]

/-- Helper for integration-by-parts bounds on `[t₀, +∞)`: if `Φ : ℝ → ℝ` is continuous on
`Set.Ici t₀`, `g` and `r` are continuous on `Set.Ici t₀`, `r` is nonnegative and integrable on
`Set.Ici t₀`, and `Φ'(s) + r(s) ≥ g(s)` for all `s > t₀`, then `∫_{t₀}^T g ≤ Φ(T) - Φ(t₀) + ∫ r`
for all `T ≥ t₀`. -/
private lemma integral_le_of_hasDerivAt_ge {Φ g r Φ' : ℝ → ℝ} {t₀ : ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ici t₀)) (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hr_cont : ContinuousOn r (Set.Ici t₀)) (hr_nn : ∀ s ∈ Set.Ici t₀, 0 ≤ r s)
    (hr_int : IntegrableOn r (Set.Ici t₀))
    (hΦ_deriv : ∀ s > t₀, HasDerivAt Φ (Φ' s) s)
    (hle : ∀ s > t₀, g s ≤ Φ' s + r s) {T : ℝ} (hT : t₀ ≤ T) :
    ∫ s in t₀..T, g s ≤ Φ T - Φ t₀ + ∫ s in Set.Ici t₀, r s := by
  obtain ⟨hIG_cont, hIG_deriv, hIG0, hIGT⟩ := antideriv_on_Ici hg_cont
  obtain ⟨hIR_cont, hIR_deriv, hIR0, hIRT⟩ := antideriv_on_Ici hr_cont
  let IG : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, g (max u t₀)
  let IR : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, r (max u t₀)
  have hmono : MonotoneOn (fun s ↦ Φ s + IR s - IG s) (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
      ((hΦ_cont.add hIR_cont.continuousOn).sub hIG_cont.continuousOn)
      (f' := fun s ↦ Φ' s + r (max s t₀) - g (max s t₀))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs ⊢
      exact (((hΦ_deriv s hs).add (hIR_deriv s)).sub (hIG_deriv s)).hasDerivWithinAt
    · rw [interior_Ici] at hs
      simp only [max_eq_left hs.le]
      linarith [hle s hs]
  have hstep : Φ t₀ + IR t₀ - IG t₀ ≤ Φ T + IR T - IG T := hmono self_mem_Ici hT hT
  have hIRT' : IR T = ∫ s in t₀..T, r s := hIRT T hT
  have hIR_le : IR T ≤ ∫ s in Set.Ici t₀, r s := by
    rw [hIRT', intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hr_int
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ hr_nn s hs)
      (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallySubset
  have hIG0' : IG t₀ = 0 := hIG0
  have hIR0' : IR t₀ = 0 := hIR0
  have hIGT' : IG T = ∫ s in t₀..T, g s := hIGT T hT
  linarith

/-- If a function `g : ℝ → ℝ` is nonnegative and integrable on `Set.Ici t₀` and converges to `c` as
`t → +∞`, then `c = 0`. -/
theorem tendsto_zero_of_integrableOn_of_tendsto {g : ℝ → ℝ} {t₀ c : ℝ}
    (hg_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ g t) (hint : IntegrableOn g (Set.Ici t₀))
    (hlim : Tendsto g atTop (𝓝 c)) : c = 0 := by
  have hc_nn : 0 ≤ c := ge_of_tendsto hlim ((eventually_ge_atTop t₀).mono fun t ht ↦ hg_nn t ht)
  rcases eq_or_lt_of_le hc_nn with h0 | hc_pos
  · exact h0.symm
  · exfalso
    obtain ⟨t₁, ht₁⟩ := mem_atTop_sets.mp (hlim.eventually (Ioi_mem_nhds (half_lt_self hc_pos)))
    let T : ℝ := max t₀ t₁
    have hT₀ : t₀ ≤ T := le_max_left t₀ t₁
    have hT₁ : t₁ ≤ T := le_max_right t₀ t₁
    have hint_T : IntegrableOn g (Set.Ici T) := hint.mono_set (Set.Ici_subset_Ici.mpr hT₀)
    have hI_nn : 0 ≤ ∫ t in Set.Ici T, g t :=
      setIntegral_nonneg measurableSet_Ici fun t ht ↦ hg_nn t (hT₀.trans ht)
    let M : ℝ := T + 2 * (∫ t in Set.Ici T, g t) / c + 2
    have hTM : T ≤ M := by linarith [div_nonneg (mul_nonneg zero_le_two hI_nn) hc_pos.le]
    have hconst : ∫ _ in Set.Ioc T M, (c / 2 : ℝ) = (M - T) * (c / 2) := by
      rw [← intervalIntegral.integral_of_le hTM, intervalIntegral.integral_const, smul_eq_mul]
    have hlow : (M - T) * (c / 2) ≤ ∫ t in Set.Ioc T M, g t := hconst ▸
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_T.mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
        measurableSet_Ioc fun t ht ↦ (ht₁ t (hT₁.trans ht.1.le)).le
    have hhigh : ∫ t in Set.Ioc T M, g t ≤ ∫ t in Set.Ici T, g t :=
      setIntegral_mono_set hint_T
        ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hg_nn t (hT₀.trans ht))
        (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallySubset
    have hprod : (M - T) * (c / 2) = (∫ t in Set.Ici T, g t) + c := by
      have hc0 : c ≠ 0 := hc_pos.ne'; dsimp [M]; field_simp [hc0]; ring
    linarith

/-- For a continuous nonnegative integrable function `g : ℝ → ℝ` on `Set.Ici t₀`, either `g(t)` has
no finite limit as `t → +∞` or `g(t) → 0` as `t → +∞`. -/
theorem not_exists_tendsto_or_tendsto_zero_of_integrableOn {g : ℝ → ℝ} {t₀ : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici t₀)) (hg_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ g t)
    (hint : IntegrableOn g (Set.Ici t₀)) :
    (¬ ∃ c : ℝ, Tendsto g atTop (𝓝 c)) ∨ Tendsto g atTop (𝓝 0) := by
  by_cases hex : ∃ c : ℝ, Tendsto g atTop (𝓝 c)
  · obtain ⟨c, hlim⟩ := hex
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ici t₀)) :=
      hg_cont.aestronglyMeasurable measurableSet_Ici
    exact Or.inr (tendsto_zero_of_integrableOn_of_tendsto hg_nn ⟨hmeas, hint.2⟩ hlim ▸ hlim)
  · exact Or.inl hex

/-- If `E : ℝ → ℝ` is antitone and nonnegative on `Set.Ici t₀` and `t ↦ t ^ α * E t` (`0 ≤ α`) is
integrable on `Set.Ici t₀`, then `t ^ (α + 1) * E t → 0` as `t → +∞`. -/
theorem tendsto_rpow_add_one_mul_zero_of_antitoneOn_of_integrableOn {E : ℝ → ℝ} {t₀ α : ℝ}
    (hanti : AntitoneOn E (Set.Ici t₀)) (hnn : ∀ t ∈ Set.Ici t₀, 0 ≤ E t) (hα : 0 ≤ α)
    (hint : IntegrableOn (fun t ↦ t ^ α * E t) (Set.Ici t₀)) :
    Tendsto (fun t ↦ t ^ (α + 1) * E t) atTop (𝓝 0) := by
  let t₁ : ℝ := max t₀ 1
  have ht₁₀ : t₀ ≤ t₁ := le_max_left t₀ 1
  have ht₁_one : 1 ≤ t₁ := le_max_right t₀ 1
  have hdiv : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have htail : Tendsto (fun t : ℝ ↦ 2 ^ (α + 1) * ∫ s in Set.Ici (t / 2), s ^ α * E s)
      atTop (𝓝 0) := by
    have h0 := tendsto_integral_Ici_zero (f := fun s ↦ s ^ α * E s) (μ := volume) hdiv
    simpa only [mul_zero] using h0.const_mul (2 ^ (α + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * t₁)] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (hnn t (Set.mem_Ici.mpr (by linarith)))
  · filter_upwards [eventually_ge_atTop (2 * t₁)] with t ht
    have ht2_t0 : t₀ ≤ t / 2 := ht₁₀.trans (by linarith)
    have ht2_pos : 0 < t / 2 := by linarith
    have ht_pos : 0 ≤ t := by linarith
    have ht_t0 : t ∈ Set.Ici t₀ := Set.mem_Ici.mpr (by linarith)
    have hle_t : t / 2 ≤ t := by linarith
    have hint_half : IntegrableOn (fun s ↦ s ^ α * E s) (Set.Ici (t / 2)) :=
      hint.mono_set (Set.Ici_subset_Ici.mpr ht2_t0)
    have hconst : ∫ _ in Set.Ioc (t / 2) t, ((t / 2) ^ α * E t) =
        (t / 2) * ((t / 2) ^ α * E t) := by
      rw [← intervalIntegral.integral_of_le hle_t, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hlow : (t / 2) * ((t / 2) ^ α * E t) ≤ ∫ s in Set.Ioc (t / 2) t, s ^ α * E s := by
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_half.mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
        measurableSet_Ioc fun s hs ↦ ?_
      have hs_t0 : s ∈ Set.Ici t₀ := Set.mem_Ici.mpr (ht2_t0.trans hs.1.le)
      exact mul_le_mul (Real.rpow_le_rpow ht2_pos.le hs.1.le hα)
        (hanti hs_t0 ht_t0 hs.2) (hnn t ht_t0) (Real.rpow_nonneg (ht2_pos.le.trans hs.1.le) α)
    have hhigh : ∫ s in Set.Ioc (t / 2) t, s ^ α * E s ≤ ∫ s in Set.Ici (t / 2), s ^ α * E s :=
      setIntegral_mono_set hint_half
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (ht2_pos.le.trans hs) α) (hnn s (ht2_t0.trans hs)))
        (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallySubset
    have hpow : (t / 2) * ((t / 2) ^ α * E t) = (t ^ (α + 1) / 2 ^ (α + 1)) * E t := by
      rw [← mul_assoc, mul_comm (t / 2) ((t / 2) ^ α), ← Real.rpow_add_one ht2_pos.ne' α,
        Real.div_rpow ht_pos zero_le_two]
    have h2pos : 0 < (2 : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos two_pos (α + 1)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (t ^ (α + 1) / 2 ^ (α + 1)) * E t ≤ ∫ s in Set.Ici (t / 2), s ^ α * E s)
      h2pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h2pos.ne'] at hmul

/-- If `g : ℝ → ℝ` is continuous and nonnegative on `Set.Ici t₀` and `t ^ β * g t` converges to a
finite limit as `t → +∞` for some `β > 1`, then `g` is integrable on `Set.Ici t₀`. -/
theorem integrableOn_of_tendsto_rpow_mul {g : ℝ → ℝ} {t₀ β : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici t₀)) (hg_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ g t)
    (hβ : 1 < β) (hlim : ∃ l : ℝ, Tendsto (fun t ↦ t ^ β * g t) atTop (𝓝 l)) :
    IntegrableOn g (Set.Ici t₀) := by
  obtain ⟨l, hl⟩ := hlim
  obtain ⟨T₀, hT₀⟩ := mem_atTop_sets.mp
    (hl.eventually (Iio_mem_nhds (lt_of_le_of_lt (le_abs_self l) (lt_add_one |l|))))
  let t₁ : ℝ := max (max t₀ 1) T₀
  have ht₀₁ : t₀ ≤ t₁ := (le_max_left t₀ 1).trans (le_max_left _ T₀)
  have h1₁ : 1 ≤ t₁ := (le_max_right t₀ 1).trans (le_max_left _ T₀)
  have hT₀₁ : T₀ ≤ t₁ := le_max_right _ T₀
  rw [← Set.Icc_union_Ioi_eq_Ici ht₀₁]
  refine ((hg_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).union ?_
  have hdom : IntegrableOn (fun t : ℝ ↦ (|l| + 1) * t ^ (-β)) (Set.Ioi t₁) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -β < -1) (by linarith : 0 < t₁)).const_mul (|l| + 1)
  refine hdom.mono' ((hg_cont.mono (Set.Ioi_subset_Ici ht₀₁)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (h1₁.trans ht.out.le)
  rw [Real.norm_of_nonneg (hg_nn t (Set.mem_Ici.mpr (ht₀₁.trans ht.out.le)))]
  have hmul := mul_le_mul_of_nonneg_left (hT₀ t (hT₀₁.trans ht.out.le)).le
    (Real.rpow_nonneg ht_pos.le (-β))
  have hcancel : t ^ (-β) * (t ^ β * g t) = g t := by
    rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rwa [hcancel, mul_comm] at hmul

end CalculusLemmas

section LDCalculusLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsLDSolution

/-- Along any `LD` trajectory of a `C¹` lower-bounded objective `f`, if
`t ↦ t ^ α * ldEnergy f t₀ x t` (`0 ≤ α`) is integrable on `Set.Ici t₀`, then
`t ^ (α + 1) * ldEnergy f t₀ x t → 0` as `t → +∞`. -/
theorem tendsto_rpow_add_one_mul_ldEnergy_zero {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    {α : ℝ} (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) (hα : 0 ≤ α)
    (hint : IntegrableOn (fun t ↦ t ^ α * ldEnergy f t₀ x t) (Set.Ici t₀)) :
    Tendsto (fun t ↦ t ^ (α + 1) * ldEnergy f t₀ x t) atTop (𝓝 0) :=
  tendsto_rpow_add_one_mul_zero_of_antitoneOn_of_integrableOn (hx.antitoneOn_ldEnergy hc1)
    (fun t _ ↦ ldEnergy_nonneg hbdd t) hα hint

/-- Specialization of `IsLDSolution.tendsto_rpow_add_one_mul_ldEnergy_zero` under
`IsSmoothConvexLowerBounded f`. -/
theorem tendsto_rpow_add_one_mul_ldEnergy_zero_of_smooth {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H}
    {x : ℝ → H} {α : ℝ} (hf : IsSmoothConvexLowerBounded f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hα : 0 ≤ α) (hint : IntegrableOn (fun t ↦ t ^ α * ldEnergy f t₀ x t) (Set.Ici t₀)) :
    Tendsto (fun t ↦ t ^ (α + 1) * ldEnergy f t₀ x t) atTop (𝓝 0) :=
  hx.tendsto_rpow_add_one_mul_ldEnergy_zero hf.contDiff hf.bddBelow hα hint

end IsLDSolution

end LDCalculusLemma

/-! ### Quadratic anchor functional and energy vanishing -/

section AnchorDef

variable {H : Type*} [NormedAddCommGroup H]

/-- Quadratic anchor functional `(1 / 2) * ‖x t - z‖ ^ 2` measuring squared distance to `z : H`. -/
noncomputable def ldAnchor (z : H) (x : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2) * ‖x t - z‖ ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.ldAnchor`. -/
theorem ldAnchor_def (z : H) (x : ℝ → H) (t : ℝ) :
    ldAnchor z x t = (1 / 2) * ‖x t - z‖ ^ 2 := rfl

@[simp, grind =]
theorem ldAnchor_apply (z : H) (x : ℝ → H) (t : ℝ) :
    ldAnchor z x t = (1 / 2) * ‖x t - z‖ ^ 2 := rfl

/-- Nonnegativity of the anchor functional `ldAnchor z x t`. -/
theorem ldAnchor_nonneg (z : H) (x : ℝ → H) (t : ℝ) : 0 ≤ ldAnchor z x t := by
  rw [ldAnchor_def]; positivity

private lemma exists_norm_sub_le_of_isBounded {t₀ : ℝ} {x : ℝ → H}
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) (z : H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.Ici t₀, ‖x t - z‖ ≤ D ∧ ldAnchor z x t ≤ (1 / 2) * D ^ 2 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hC0 : 0 ≤ C := (norm_nonneg (x t₀)).trans (hC (x t₀) (Set.mem_image_of_mem x self_mem_Ici))
  refine ⟨C + ‖z‖, by positivity, fun t ht ↦ ?_⟩
  have hnorm : ‖x t - z‖ ≤ C + ‖z‖ :=
    (norm_sub_le (x t) z).trans (add_le_add (hC (x t) (Set.mem_image_of_mem x ht)) le_rfl)
  exact ⟨hnorm, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)⟩

end AnchorDef

section AnchorAndEnergyVanishing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsLDSolution

variable {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

private lemma continuousOn_ldAnchor (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) :
    ContinuousOn (ldAnchor z x) (Set.Ici t₀) :=
  continuousOn_const.mul (((hx.continuousOn.sub continuousOn_const).norm).pow 2)

/-- Right-hand derivative of `ldAnchor z x` within `Set.Ici t₀` at `t ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt_ldAnchor (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ}
    (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (ldAnchor z x) ⟪x t - z, derivWithin x (Set.Ici t₀) t⟫_ℝ (Set.Ici t₀) t := by
  have heq : ldAnchor z x = fun s ↦ (1 / 2 : ℝ) * ⟪x s - z, x s - z⟫_ℝ := by
    ext s; rw [ldAnchor_def, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub := (hx.hasDerivWithinAt ht).sub_const z
  have hinn := (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) *
      (⟪x t - z, derivWithin x (Set.Ici t₀) t⟫_ℝ + ⟪derivWithin x (Set.Ici t₀) t, x t - z⟫_ℝ) =
      ⟪x t - z, derivWithin x (Set.Ici t₀) t⟫_ℝ := by
    rw [real_inner_comm (derivWithin x (Set.Ici t₀) t)]; ring
  rwa [hval] at hinn

/-- Two-sided derivative `HasDerivAt (ldAnchor z x) ⟪x t - z, deriv x t⟫_ℝ t` for `t > t₀`. -/
theorem hasDerivAt_ldAnchor (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (ldAnchor z x) ⟪x t - z, deriv x t⟫_ℝ t :=
  hx.derivWithin_eq_deriv ht ▸ (hx.hasDerivWithinAt_ldAnchor z ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Pointwise first derivative `deriv (ldAnchor z x) t = ⟪x t - z, deriv x t⟫_ℝ` for `t > t₀`. -/
theorem deriv_ldAnchor (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ} (ht : t₀ < t) :
    deriv (ldAnchor z x) t = ⟪x t - z, deriv x t⟫_ℝ :=
  (hx.hasDerivAt_ldAnchor z ht).deriv

/-- Second-derivative `HasDerivAt` identity for `ldAnchor z x` along an `LD` trajectory for
`t > t₀`. -/
theorem hasDerivAt_deriv_ldAnchor (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ}
    (ht : t₀ < t) :
    HasDerivAt (deriv (ldAnchor z x))
      (‖deriv x t‖ ^ 2 - Real.sqrt (ldEnergy f t₀ x t) * deriv (ldAnchor z x) t -
        ⟪x t - z, gradient f (x t)⟫_ℝ) t := by
  have hev : deriv (ldAnchor z x) =ᶠ[𝓝 t] fun s ↦ ⟪x s - z, deriv x s⟫_ℝ :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hx.deriv_ldAnchor z hs
  have hd := ((hx.hasDerivAt ht).sub_const z).inner ℝ (hx.hasDerivAt_deriv ht)
  have hval : ⟪x t - z, -Real.sqrt (ldEnergy f t₀ x t) • deriv x t - gradient f (x t)⟫_ℝ +
      ⟪deriv x t, deriv x t⟫_ℝ =
      ‖deriv x t‖ ^ 2 - Real.sqrt (ldEnergy f t₀ x t) * deriv (ldAnchor z x) t -
        ⟪x t - z, gradient f (x t)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, inner_sub_right, neg_smul, inner_neg_right, inner_smul_right,
      hx.deriv_ldAnchor z ht]
    ring
  exact (hval ▸ hd).congr_of_eventuallyEq hev

/-- Explicit second derivative of `ldAnchor z x` for `t > t₀`. -/
theorem deriv_deriv_ldAnchor_eq (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv (ldAnchor z x)) t =
      ‖deriv x t‖ ^ 2 - Real.sqrt (ldEnergy f t₀ x t) * deriv (ldAnchor z x) t -
        ⟪x t - z, gradient f (x t)⟫_ℝ :=
  (hx.hasDerivAt_deriv_ldAnchor z ht).deriv

private lemma hasDerivAt_inner_derivWithin (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {s : ℝ}
    (hs : t₀ < s) :
    HasDerivAt (fun u ↦ ⟪x u - z, derivWithin x (Set.Ici t₀) u⟫_ℝ)
      (deriv (deriv (ldAnchor z x)) s) s := by
  have hev : (fun u ↦ ⟪x u - z, derivWithin x (Set.Ici t₀) u⟫_ℝ) =ᶠ[𝓝 s] deriv (ldAnchor z x) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu ↦ by
      rw [hx.derivWithin_eq_deriv hu, hx.deriv_ldAnchor z hu]
  exact ((hx.hasDerivAt_deriv_ldAnchor z hs).deriv ▸
    hx.hasDerivAt_deriv_ldAnchor z hs).congr_of_eventuallyEq hev

/-- Anchor differential inequality relative to an arbitrary reference point `z : H` for `t > t₀`:
`ldEnergy f t₀ x t - (f z - fStar f) ≤ (3 / 2) * ‖deriv x t‖ ^ 2 - deriv (deriv (ldAnchor z x)) t
- √(ldEnergy f t₀ x t) * deriv (ldAnchor z x) t`. -/
theorem ldEnergy_sub_le_of_ldAnchor (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hx : IsLDSolution f t₀ x₀ v₀ x) (z : H) {t : ℝ} (ht : t₀ < t) :
    ldEnergy f t₀ x t - (f z - fStar f) ≤
      (3 / 2) * ‖deriv x t‖ ^ 2 - deriv (deriv (ldAnchor z x)) t -
        Real.sqrt (ldEnergy f t₀ x t) * deriv (ldAnchor z x) t := by
  have hdf : Differentiable ℝ f := hc1.differentiable one_ne_zero
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun w _ ↦ (hdf w).hasGradientAt)).mp hconv (x t) (Set.mem_univ _) z (Set.mem_univ _)
  rw [show z - x t = -(x t - z) by abel, inner_neg_right, real_inner_comm] at htan
  linarith [hx.deriv_deriv_ldAnchor_eq z ht, ldEnergy_of_gt (f := f) (x := x) ht]

/-- Anchor differential inequality anchored at a global minimizer `z ∈ argminSet f` for `t > t₀`. -/
theorem ldEnergy_le_of_mem_argminSet (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hx : IsLDSolution f t₀ x₀ v₀ x) {z : H} (hz : z ∈ argminSet f) {t : ℝ} (ht : t₀ < t) :
    ldEnergy f t₀ x t ≤
      (3 / 2) * ‖deriv x t‖ ^ 2 - deriv (deriv (ldAnchor z x)) t -
        Real.sqrt (ldEnergy f t₀ x t) * deriv (ldAnchor z x) t := by
  have h := hx.ldEnergy_sub_le_of_ldAnchor hconv hc1 z ht
  rwa [apply_eq_fStar_of_mem_argminSet hz, sub_self, sub_zero] at h

private lemma exists_integral_ldEnergy_sub_le (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) (z : H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ≥ t₀, ∫ s in t₀..T, (ldEnergy f t₀ x s - (f z - fStar f)) ≤ K := by
  let Φ : ℝ → ℝ := fun s ↦
    -3 * Real.sqrt (ldEnergy f t₀ x s) - ⟪x s - z, derivWithin x (Set.Ici t₀) s⟫_ℝ -
      Real.sqrt (ldEnergy f t₀ x s) * ldAnchor z x s
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (ldEnergy f t₀ x s)) (Set.Ici t₀) :=
    Real.continuous_sqrt.comp_continuousOn (hx.continuousOn_ldEnergy hc1.continuous)
  have hΦ_cont : ContinuousOn Φ (Set.Ici t₀) :=
    ((continuousOn_const.mul hsqrt_cont).sub
      ((hx.continuousOn.sub continuousOn_const).inner hx.continuousOn_derivWithin)).sub
      (hsqrt_cont.mul (hx.continuousOn_ldAnchor z))
  obtain ⟨D, _, hD⟩ := exists_norm_sub_le_of_isBounded hx_bdd z
  let B : ℝ := D * Real.sqrt (2 * ldEnergy f t₀ x t₀) - Φ t₀
  refine ⟨max B 0, le_max_right B 0, fun T hT ↦ ?_⟩
  have hInt := integral_le_of_hasDerivAt_ge
    (g := fun s ↦ ldEnergy f t₀ x s - (f z - fStar f)) (r := fun _ ↦ (0 : ℝ)) hΦ_cont
    ((hx.continuousOn_ldEnergy hc1.continuous).sub continuousOn_const)
    continuousOn_const (fun _ _ ↦ le_rfl) integrableOn_zero
    (Φ' := fun s ↦ (3 / 2) * ‖deriv x s‖ ^ 2 - deriv (deriv (ldAnchor z x)) s -
      Real.sqrt (ldEnergy f t₀ x s) * deriv (ldAnchor z x) s +
      (1 / 2) * ‖deriv x s‖ ^ 2 * ldAnchor z x s)
    (fun s hs ↦ by
      have hd_sqrt := hx.hasDerivAt_sqrt_ldEnergy hc1 hbdd hs
      have hd := ((hd_sqrt.const_mul (-3 : ℝ)).sub (hx.hasDerivAt_inner_derivWithin z hs)).sub
        (hd_sqrt.mul (hx.hasDerivAt_ldAnchor z hs))
      convert hd using 1; rw [hx.deriv_ldAnchor z hs]; ring)
    (fun s hs ↦ by
      have hpos : 0 ≤ (1 / 2 : ℝ) * ‖deriv x s‖ ^ 2 * ldAnchor z x s := by
        have := ldAnchor_nonneg z x s; positivity
      linarith [hx.ldEnergy_sub_le_of_ldAnchor hconv hc1 z hs]) hT
  rw [integral_zero] at hInt
  have hvT : ‖derivWithin x (Set.Ici t₀) T‖ ≤ Real.sqrt (2 * ldEnergy f t₀ x t₀) := by
    have hkin := (half_norm_derivWithin_sq_le_ldEnergy (f := f) (t₀ := t₀) (x := x) (t := T)
      hbdd).trans (hx.ldEnergy_le_init hc1 hT)
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
  have hcs : -⟪x T - z, derivWithin x (Set.Ici t₀) T⟫_ℝ ≤
      D * Real.sqrt (2 * ldEnergy f t₀ x t₀) :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul (hD T hT).1 hvT (norm_nonneg _) (by positivity))
  have hΦT : Φ T ≤ D * Real.sqrt (2 * ldEnergy f t₀ x t₀) := by
    have h1 : 0 ≤ 3 * Real.sqrt (ldEnergy f t₀ x T) := by positivity
    have h2 : 0 ≤ Real.sqrt (ldEnergy f t₀ x T) * ldAnchor z x T :=
      mul_nonneg (Real.sqrt_nonneg _) (ldAnchor_nonneg z x T)
    change -3 * Real.sqrt (ldEnergy f t₀ x T) - ⟪x T - z, derivWithin x (Set.Ici t₀) T⟫_ℝ -
      Real.sqrt (ldEnergy f t₀ x T) * ldAnchor z x T ≤ D * Real.sqrt (2 * ldEnergy f t₀ x t₀)
    linarith
  exact (by dsimp [B]; linarith : ∫ s in t₀..T, (ldEnergy f t₀ x s - (f z - fStar f)) ≤ B).trans
    (le_max_left B 0)

/-- Integrability of `ldEnergy f t₀ x` on `Set.Ici t₀` for a bounded `LD` trajectory when
`argminSet f` is nonempty. -/
theorem integrableOn_ldEnergy (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    IntegrableOn (ldEnergy f t₀ x) (Set.Ici t₀) := by
  obtain ⟨z, hz⟩ := hsol.argminSet_nonempty
  obtain ⟨K, _, hK⟩ := hx.exists_integral_ldEnergy_sub_le hconv hc1 hsol.bddBelow hsol.isBounded z
  refine integrableOn_Ici_of_intervalIntegral_le K (hx.continuousOn_ldEnergy hc1.continuous)
    (fun t _ ↦ ldEnergy_nonneg hsol.bddBelow t) ?_
  filter_upwards [eventually_ge_atTop t₀] with T hT
  simpa [apply_eq_fStar_of_mem_argminSet hz] using hK T hT

/-- Specialization of `IsLDSolution.integrableOn_ldEnergy` under `IsSmoothConvexLowerBounded f`. -/
theorem integrableOn_ldEnergy_of_smooth (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    IntegrableOn (ldEnergy f t₀ x) (Set.Ici t₀) :=
  hx.integrableOn_ldEnergy hf.convexOn hf.contDiff hsol

/-- Along any bounded `LD` trajectory of a `C¹` convex lower-bounded objective `f` (without
requiring `(argminSet f).Nonempty`), the Lyapunov energy `ldEnergy f t₀ x t` tends to `0`, `f (x t)`
tends to `fStar f`, and `‖derivWithin x (Set.Ici t₀) t‖` tends to `0` as `t → +∞`. -/
theorem tendsto_ldEnergy_zero_of_isBounded (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) :
    Tendsto (ldEnergy f t₀ x) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ f (x t)) atTop (𝓝 (fStar f)) ∧
      Tendsto (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) := by
  have hE_zero : Tendsto (ldEnergy f t₀ x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : sInf (Set.range f) < fStar f + ε / 2 := by rw [← fStar_def]; linarith
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (csInf_lt_iff hbdd ⟨f x₀, Set.mem_range_self x₀⟩).mp hlt
    obtain ⟨K, hK0, hK⟩ := hx.exists_integral_ldEnergy_sub_le hconv hc1 hbdd hx_bdd z
    refine ⟨t₀ + 2 * K / ε + 1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T - t₀ := by linarith [div_nonneg (mul_nonneg zero_le_two hK0) hε.le]
    have hT_le : t₀ ≤ T := by linarith
    have hE_cont : IntervalIntegrable (fun s ↦ ldEnergy f t₀ x s - (f z - fStar f))
        volume t₀ T := ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hT_le]
      exact ((hx.continuousOn_ldEnergy hc1.continuous).sub continuousOn_const).mono
        Set.Icc_subset_Ici_self
    have hlow : (T - t₀) * (ldEnergy f t₀ x T - (f z - fStar f)) ≤
        ∫ s in t₀..T, (ldEnergy f t₀ x s - (f z - fStar f)) := by
      have hmono := intervalIntegral.integral_mono_on hT_le intervalIntegrable_const hE_cont
        fun s hs ↦ sub_le_sub_right (hx.antitoneOn_ldEnergy hc1 hs.1 hT_le hs.2) _
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hprod_gt : K < (T - t₀) * (ε / 2) := by
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * K / ε + 1 ≤ T - t₀)
        (by positivity : 0 ≤ ε / 2)
      have h3 : (2 * K / ε + 1) * (ε / 2) = K + ε / 2 := by field_simp [hε.ne']
      linarith
    have hgap_lt : ldEnergy f t₀ x T - (f z - fStar f) < ε / 2 :=
      lt_of_mul_lt_mul_left ((hlow.trans (hK T hT_le)).trans_lt hprod_gt) hT_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ldEnergy_nonneg hbdd T)]; linarith
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (fStar f)) := by
    have hsub := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_zero
      (fun t ↦ sub_fStar_nonneg hbdd (x t)) fun _ ↦ sub_fStar_le_ldEnergy
    simpa using hsub.add_const (fStar f)
  have hv_lim : Tendsto (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) := by
    have h2E : Tendsto (fun t ↦ 2 * ldEnergy f t₀ x t) atTop (𝓝 0) := by
      simpa using hE_zero.const_mul 2
    have hsq : Tendsto (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2E (fun _ ↦ sq_nonneg _)
        fun t ↦ by
          linarith [half_norm_derivWithin_sq_le_ldEnergy (f := f) (t₀ := t₀) (x := x) (t := t) hbdd]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hE_zero, hf_lim, hv_lim⟩

/-- Two-sided velocity convergence `‖deriv x t‖ → 0` along a bounded `LD` trajectory under
`ConvexOn`, `ContDiff ℝ 1`, and `BddBelow`. -/
theorem tendsto_norm_deriv_zero_of_isBounded (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) :
    Tendsto (fun t ↦ ‖deriv x t‖) atTop (𝓝 0) :=
  (hx.tendsto_ldEnergy_zero_of_isBounded hconv hc1 hbdd hx_bdd).2.2.congr'
    ((eventually_gt_atTop t₀).mono fun t ht ↦ by rw [hx.derivWithin_eq_deriv ht])

/-- Under `IsSmoothConvexLowerBounded f` and `IsBoundedMinSolution f t₀ x`, the Lyapunov energy
`ldEnergy f t₀ x t` converges to `0`, `f (x t)` converges to `fStar f`, and
`‖derivWithin x (Set.Ici t₀) t‖` converges to `0` as `t → +∞`. -/
theorem tendsto_ldEnergy_zero (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    Tendsto (ldEnergy f t₀ x) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ f (x t)) atTop (𝓝 (fStar f)) ∧
      Tendsto (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) :=
  hx.tendsto_ldEnergy_zero_of_isBounded hf.convexOn hf.contDiff hf.bddBelow hsol.isBounded

/-- Two-sided velocity convergence `‖deriv x t‖ → 0` under `IsSmoothConvexLowerBounded f` and
`IsBoundedMinSolution f t₀ x`. -/
theorem tendsto_norm_deriv_zero (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    Tendsto (fun t ↦ ‖deriv x t‖) atTop (𝓝 0) :=
  hx.tendsto_norm_deriv_zero_of_isBounded hf.convexOn hf.contDiff hf.bddBelow hsol.isBounded

end IsLDSolution

end AnchorAndEnergyVanishing

/-! ### Dyadic exponent sequence and near-optimal convergence rates -/

section ExponentSequence

/-- Dyadic exponent sequence `2 - (1 / 2) ^ ((n : ℤ) - 1)` governing the inductive convergence rates
of the Lyapunov Damping system. -/
noncomputable def ldAlpha (n : ℕ) : ℝ :=
  2 - (1 / 2 : ℝ) ^ ((n : ℤ) - 1)

/-- Defining formula for `Papers.arxiv_2311_10053.ldAlpha`. -/
theorem ldAlpha_def (n : ℕ) : ldAlpha n = 2 - (1 / 2 : ℝ) ^ ((n : ℤ) - 1) := rfl

@[simp]
theorem ldAlpha_zero : ldAlpha 0 = 0 := by norm_num [ldAlpha_def]

@[simp]
theorem ldAlpha_one : ldAlpha 1 = 1 := by norm_num [ldAlpha_def]

/-- Dyadic recurrence `ldAlpha n - 1 = ldAlpha (n - 1) / 2` for every `n ≥ 1`. -/
theorem ldAlpha_sub_one {n : ℕ} (hn : 1 ≤ n) : ldAlpha n - 1 = ldAlpha (n - 1) / 2 := by
  rw [ldAlpha_def, ldAlpha_def, Nat.cast_sub hn, Nat.cast_one]
  have hpow : (1 / 2 : ℝ) ^ ((n : ℤ) - 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((n : ℤ) - 1 - 1) := by
    have := zpow_add₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) 1 ((n : ℤ) - 1 - 1)
    rw [zpow_one] at this
    simpa [show (1 : ℤ) + ((n : ℤ) - 1 - 1) = (n : ℤ) - 1 by ring] using this
  rw [hpow]; ring

/-- Successor recurrence `ldAlpha (n + 1) - 1 = ldAlpha n / 2` for all `n : ℕ`. -/
theorem ldAlpha_succ (n : ℕ) : ldAlpha (n + 1) - 1 = ldAlpha n / 2 :=
  ldAlpha_sub_one (Nat.le_add_left 1 n)

/-- Lower bound `1 ≤ ldAlpha n` for all `n ≥ 1`. -/
theorem one_le_ldAlpha {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ldAlpha n := by
  rw [ldAlpha_def]
  have hle : (1 / 2 : ℝ) ^ ((n : ℤ) - 1) ≤ (1 / 2 : ℝ) ^ (0 : ℤ) :=
    zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) (by omega)
  rw [zpow_zero] at hle; linarith

/-- Strict positivity `0 < ldAlpha n` for all `n ≥ 1`. -/
theorem ldAlpha_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ldAlpha n :=
  lt_of_lt_of_le zero_lt_one (one_le_ldAlpha hn)

/-- Strict upper bound `ldAlpha n < 2` for all `n : ℕ`. -/
theorem ldAlpha_lt_two (n : ℕ) : ldAlpha n < 2 := by
  rw [ldAlpha_def]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 2) ((n : ℤ) - 1)]

/-- Asymptotic convergence `ldAlpha n → 2` as `n → +∞`. -/
theorem tendsto_ldAlpha : Tendsto ldAlpha atTop (𝓝 2) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h2 := tendsto_const_nhds (x := (2 : ℝ)).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [sub_zero] at h2
  exact h2.congr fun n ↦ by simp [ldAlpha_def]

end ExponentSequence

section LittleOTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sub_fStar_isLittleO_of_ldEnergy_isLittleO {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H}
    {g : ℝ → ℝ} (hbdd : BddBelow (Set.range f)) (h : ldEnergy f t₀ x =o[Filter.atTop] g) :
    (fun t ↦ f (x t) - fStar f) =o[Filter.atTop] g := by
  refine (Asymptotics.isBigO_of_le Filter.atTop fun t ↦ ?_).trans_isLittleO h
  rw [Real.norm_of_nonneg (sub_fStar_nonneg hbdd (x t)),
    Real.norm_of_nonneg (ldEnergy_nonneg hbdd t)]
  exact sub_fStar_le_ldEnergy

end LittleOTransfer

section FastConvergenceRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsLDSolution

variable {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

/-- Initial `o(1 / t)` convergence rate of `ldEnergy f t₀ x` along a bounded `LD` trajectory when
`argminSet f` is nonempty. -/
theorem ldEnergy_isLittleO_one_div (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ldEnergy f t₀ x =o[Filter.atTop] fun t ↦ 1 / t := by
  have hint : IntegrableOn (fun t ↦ t ^ (0 : ℝ) * ldEnergy f t₀ x t) (Set.Ici t₀) := by
    simpa using hx.integrableOn_ldEnergy hconv hc1 hsol
  have hlim := hx.tendsto_rpow_add_one_mul_ldEnergy_zero hc1 hsol.bddBelow le_rfl hint
  rw [zero_add] at hlim
  simpa only [Real.rpow_one] using isLittleO_one_div_rpow_iff.mpr hlim

/-- Initial `o(1 / t)` convergence rate of the optimality gap `f (x t) - fStar f` along a bounded
`LD` trajectory when `argminSet f` is nonempty. -/
theorem sub_fStar_isLittleO_one_div (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    (fun t ↦ f (x t) - fStar f) =o[Filter.atTop] fun t ↦ 1 / t :=
  sub_fStar_isLittleO_of_ldEnergy_isLittleO hsol.bddBelow
    (hx.ldEnergy_isLittleO_one_div hconv hc1 hsol)

/-- Specialization of `IsLDSolution.ldEnergy_isLittleO_one_div` under
`IsSmoothConvexLowerBounded f`. -/
theorem ldEnergy_isLittleO_one_div_of_smooth (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ldEnergy f t₀ x =o[Filter.atTop] fun t ↦ 1 / t :=
  hx.ldEnergy_isLittleO_one_div hf.convexOn hf.contDiff hsol

/-- Specialization of `IsLDSolution.sub_fStar_isLittleO_one_div` under
`IsSmoothConvexLowerBounded f`. -/
theorem sub_fStar_isLittleO_one_div_of_smooth (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    (fun t ↦ f (x t) - fStar f) =o[Filter.atTop] fun t ↦ 1 / t :=
  hx.sub_fStar_isLittleO_one_div hf.convexOn hf.contDiff hsol

private lemma integrableOn_rpow_sub_one_mul_sqrt_and_vel_bdd
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (ht₀ : 1 ≤ t₀) {ε : ℝ} (hε₀ : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (ih : Tendsto (fun t ↦ t ^ (ldAlpha n - ldAlpha (n - 1) * ε) * ldEnergy f t₀ x t)
      atTop (𝓝 0)) :
    let p := ldAlpha n / 2 - ldAlpha n * ε
    IntegrableOn (fun t ↦ t ^ (p - 1) * Real.sqrt (ldEnergy f t₀ x t)) (Set.Ici t₀) ∧
      ∀ᶠ T in atTop, T ^ p * ‖derivWithin x (Set.Ici t₀) T‖ ≤ 1 := by
  let p : ℝ := ldAlpha n / 2 - ldAlpha n * ε
  have hp_eps : 2 * (p + ε) = ldAlpha n - ldAlpha (n - 1) * ε := by
    have hsub := ldAlpha_sub_one hn
    calc 2 * (p + ε) = ldAlpha n - 2 * (ldAlpha n - 1) * ε := by dsimp [p]; ring
      _ = ldAlpha n - ldAlpha (n - 1) * ε := by rw [hsub]; ring
  have hsqrt_ih : Tendsto (fun t ↦ t ^ (p + ε) * Real.sqrt (ldEnergy f t₀ x t)) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp ih
    rw [Real.sqrt_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ht₀.trans ht)
    dsimp only [Function.comp_def]
    have hpow : t ^ (ldAlpha n - ldAlpha (n - 1) * ε) = (t ^ (p + ε)) ^ 2 := by
      have hexp : ldAlpha n - ldAlpha (n - 1) * ε = (p + ε) * (2 : ℕ) := by
        rw [Nat.cast_ofNat, ← hp_eps, mul_comm]
      rw [hexp, Real.rpow_mul ht_pos.le, Real.rpow_natCast]
    rw [Real.sqrt_mul (Real.rpow_nonneg ht_pos.le _), hpow,
      Real.sqrt_sq (Real.rpow_nonneg ht_pos.le _)]
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (p - 1)) (Set.Ici t₀) :=
    continuousOn_id.rpow_const fun s hs ↦
      Or.inl (lt_of_lt_of_le zero_lt_one (ht₀.trans hs)).ne'
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (ldEnergy f t₀ x s)) (Set.Ici t₀) :=
    Real.continuous_sqrt.comp_continuousOn (hx.continuousOn_ldEnergy hc1.continuous)
  refine ⟨integrableOn_of_tendsto_rpow_mul (hrpow_cont.mul hsqrt_cont)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (ht₀.trans ht)).le _)
      (Real.sqrt_nonneg _))
    (by linarith : 1 < 1 + ε) ⟨0, hsqrt_ih.congr' ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ht₀.trans ht)
    rw [← mul_assoc, ← Real.rpow_add ht_pos, show (1 + ε) + (p - 1) = p + ε by ring]
  · have h2 : Tendsto (fun T ↦ Real.sqrt 2 * (T ^ (p + ε) * Real.sqrt (ldEnergy f t₀ x T)))
        atTop (𝓝 0) := by simpa using hsqrt_ih.const_mul (Real.sqrt 2)
    have hv_lim : Tendsto (fun T ↦ T ^ (p + ε) * ‖derivWithin x (Set.Ici t₀) T‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
      · filter_upwards [eventually_ge_atTop t₀] with T hT
        exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (ht₀.trans hT)) _) (norm_nonneg _)
      · filter_upwards [eventually_ge_atTop t₀] with T hT
        have hT_pos : 0 ≤ T := zero_le_one.trans (ht₀.trans hT)
        have hkin := half_norm_derivWithin_sq_le_ldEnergy (f := f) (t₀ := t₀) (x := x) (t := T) hbdd
        have hnorm : ‖derivWithin x (Set.Ici t₀) T‖ ≤ Real.sqrt 2 *
            Real.sqrt (ldEnergy f t₀ x T) := by
          rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (by linarith)
        calc T ^ (p + ε) * ‖derivWithin x (Set.Ici t₀) T‖
            ≤ T ^ (p + ε) * (Real.sqrt 2 * Real.sqrt (ldEnergy f t₀ x T)) :=
              mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hT_pos _)
          _ = Real.sqrt 2 * (T ^ (p + ε) * Real.sqrt (ldEnergy f t₀ x T)) := by ring
    filter_upwards [eventually_ge_atTop t₀, hv_lim.eventually (Iio_mem_nhds zero_lt_one)]
      with T hT hlt
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (ht₀.trans hT) (le_add_of_nonneg_right hε₀.le))
      (norm_nonneg _)).trans hlt.le

private lemma ldEnergy_rpow_step_of_one_le (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hsol : IsBoundedMinSolution f t₀ x)
    (hx : IsLDSolution f t₀ x₀ v₀ x) (ht₀ : 1 ≤ t₀) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n)
    (ih : Tendsto (fun t ↦ t ^ (ldAlpha n - ldAlpha (n - 1) * ε) * ldEnergy f t₀ x t)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ t ^ (ldAlpha (n + 1) - ldAlpha n * ε) * ldEnergy f t₀ x t)
      atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hsol.argminSet_nonempty
  have hbdd : BddBelow (Set.range f) := hsol.bddBelow
  let p : ℝ := ldAlpha n / 2 - ldAlpha n * ε
  have hp_pos : 0 < p := by
    rw [show p = ldAlpha n * (1 / 2 - ε) by dsimp [p]; ring]
    exact mul_pos (ldAlpha_pos hn) (by linarith)
  have hp_lt_one : p < 1 := by
    rw [show p = ldAlpha n * (1 / 2 - ε) by dsimp [p]; ring]
    linarith [mul_lt_mul'' (ldAlpha_lt_two n) (by linarith : 1 / 2 - ε < 1 / 2)
      (zero_le_one.trans (one_le_ldAlpha hn)) (by linarith)]
  obtain ⟨hint_sqrt, hv_bdd⟩ :=
    hx.integrableOn_rpow_sub_one_mul_sqrt_and_vel_bdd hc1 hbdd ht₀ hε₀ hn ih
  obtain ⟨D, hD0, hD⟩ := exists_norm_sub_le_of_isBounded hsol.isBounded z
  let M : ℝ := (1 / 2) * D ^ 2
  have hE_cont : ContinuousOn (ldEnergy f t₀ x) (Set.Ici t₀) :=
    hx.continuousOn_ldEnergy hc1.continuous
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (ldEnergy f t₀ x s)) (Set.Ici t₀) :=
    Real.continuous_sqrt.comp_continuousOn hE_cont
  have hrpow_cont : ∀ q : ℝ, ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Ici t₀) := fun q ↦
    continuousOn_id.rpow_const fun s hs ↦
      Or.inl (lt_of_lt_of_le zero_lt_one (ht₀.trans hs)).ne'
  have hanc_cont : ContinuousOn (ldAnchor z x) (Set.Ici t₀) := hx.continuousOn_ldAnchor z
  let R : ℝ → ℝ := fun t ↦
    p * (3 + ldAnchor z x t) * (t ^ (p - 1) * Real.sqrt (ldEnergy f t₀ x t)) +
      p * (1 - p) * t ^ (p - 2) * ldAnchor z x t
  have hR_cont : ContinuousOn R (Set.Ici t₀) :=
    ((continuousOn_const.mul (continuousOn_const.add hanc_cont)).mul
      ((hrpow_cont (p - 1)).mul hsqrt_cont)).add
      ((continuousOn_const.mul (hrpow_cont (p - 2))).mul hanc_cont)
  have hR_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ R t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ht₀.trans ht)
    have ha_nn : 0 ≤ ldAnchor z x t := ldAnchor_nonneg z x t
    have h1p : 0 ≤ 1 - p := by linarith
    dsimp [R]; positivity
  have hint_R : IntegrableOn R (Set.Ici t₀) := by
    have hint1 : IntegrableOn
        (fun t ↦ p * (3 + ldAnchor z x t) * (t ^ (p - 1) * Real.sqrt (ldEnergy f t₀ x t)))
        (Set.Ici t₀) := by
      refine (hint_sqrt.const_mul (p * (3 + M))).mono'
        (((continuousOn_const.mul (continuousOn_const.add hanc_cont)).mul
          ((hrpow_cont (p - 1)).mul hsqrt_cont)).aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hfac_nn : 0 ≤ t ^ (p - 1) * Real.sqrt (ldEnergy f t₀ x t) :=
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (ht₀.trans ht)) _) (Real.sqrt_nonneg _)
      have ha_nn : 0 ≤ ldAnchor z x t := ldAnchor_nonneg z x t
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hfac_nn)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right (hD t ht).2 3) hp_pos.le) hfac_nn
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Set.Ici t₀) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) (by linarith : 0 < t₀)
    refine hint1.add ((hrpow_int.const_mul (p * (1 - p) * M)).mono'
      (((continuousOn_const.mul (hrpow_cont (p - 2))).mul hanc_cont).aestronglyMeasurable
        measurableSet_Ici) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_pos : 0 ≤ t := zero_le_one.trans (ht₀.trans ht)
    have ha_nn : 0 ≤ ldAnchor z x t := ldAnchor_nonneg z x t
    have h1p : 0 ≤ 1 - p := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc p * (1 - p) * t ^ (p - 2) * ldAnchor z x t
        ≤ p * (1 - p) * t ^ (p - 2) * M :=
          mul_le_mul_of_nonneg_left (hD t ht).2 (by positivity)
      _ = p * (1 - p) * M * t ^ (p - 2) := by ring
  let Ψ : ℝ → ℝ := fun s ↦
    -3 * s ^ p * Real.sqrt (ldEnergy f t₀ x s) -
      s ^ p * ⟪x s - z, derivWithin x (Set.Ici t₀) s⟫_ℝ +
      p * s ^ (p - 1) * ldAnchor z x s -
      s ^ p * Real.sqrt (ldEnergy f t₀ x s) * ldAnchor z x s
  have hΨ_cont : ContinuousOn Ψ (Set.Ici t₀) :=
    ((((continuousOn_const.mul (hrpow_cont p)).mul hsqrt_cont).sub
      ((hrpow_cont p).mul ((hx.continuousOn.sub continuousOn_const).inner
        hx.continuousOn_derivWithin))).add
      ((continuousOn_const.mul (hrpow_cont (p - 1))).mul hanc_cont)).sub
      (((hrpow_cont p).mul hsqrt_cont).mul hanc_cont)
  have hint_p : IntegrableOn (fun s ↦ s ^ p * ldEnergy f t₀ x s) (Set.Ici t₀) := by
    let B : ℝ := D + p * M - Ψ t₀ + ∫ s in Set.Ici t₀, R s
    refine integrableOn_Ici_of_intervalIntegral_le B ((hrpow_cont p).mul hE_cont)
      (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (ht₀.trans hs)) p)
        (ldEnergy_nonneg hbdd s)) ?_
    filter_upwards [eventually_ge_atTop t₀, hv_bdd] with T hT hvT
    have hInt := integral_le_of_hasDerivAt_ge (g := fun s ↦ s ^ p * ldEnergy f t₀ x s)
      hΨ_cont ((hrpow_cont p).mul hE_cont) hR_cont hR_nn hint_R
      (Φ' := fun s ↦ s ^ p * ((3 / 2) * ‖deriv x s‖ ^ 2 - deriv (deriv (ldAnchor z x)) s -
        Real.sqrt (ldEnergy f t₀ x s) * deriv (ldAnchor z x) s) +
        (1 / 2) * s ^ p * ‖deriv x s‖ ^ 2 * ldAnchor z x s - R s)
      (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (ht₀.trans hs.le)
        have hd_sp := (Real.hasStrictDerivAt_rpow_const_of_ne hs_pos.ne' p).hasDerivAt
        have hd_sp1 : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * s ^ (p - 2)) s := by
          simpa [show p - 1 - 1 = p - 2 by ring] using
            (Real.hasStrictDerivAt_rpow_const_of_ne hs_pos.ne' (p - 1)).hasDerivAt
        have hd_sqrt := hx.hasDerivAt_sqrt_ldEnergy hc1 hbdd hs
        have hd_anc := hx.hasDerivAt_ldAnchor z hs
        have hd_Ψ := ((((hd_sp.const_mul (-3 : ℝ)).mul hd_sqrt).sub
          (hd_sp.mul (hx.hasDerivAt_inner_derivWithin z hs))).add
          ((hd_sp1.const_mul p).mul hd_anc)).sub ((hd_sp.mul hd_sqrt).mul hd_anc)
        convert hd_Ψ using 1
        rw [hx.derivWithin_eq_deriv hs, hx.deriv_ldAnchor z hs]; dsimp [R]; ring)
      (fun s hs ↦ by
        have hs_pos : 0 ≤ s := zero_le_one.trans (ht₀.trans hs.le)
        have hineq := mul_le_mul_of_nonneg_left
          (hx.ldEnergy_le_of_mem_argminSet hconv hc1 hz hs) (Real.rpow_nonneg hs_pos p)
        have hpos : 0 ≤ (1 / 2 : ℝ) * s ^ p * ‖deriv x s‖ ^ 2 * ldAnchor z x s := by
          have := ldAnchor_nonneg z x s; have := Real.rpow_nonneg hs_pos p; positivity
        linarith) hT
    have hT_one : 1 ≤ T := ht₀.trans hT
    have hT_pos : 0 ≤ T := zero_le_one.trans hT_one
    have h1 : 0 ≤ 3 * T ^ p * Real.sqrt (ldEnergy f t₀ x T) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hT_pos p)) (Real.sqrt_nonneg _)
    have h2 : -(T ^ p * ⟪x T - z, derivWithin x (Set.Ici t₀) T⟫_ℝ) ≤ D := by
      have hm := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm (x T - z) (derivWithin x (Set.Ici t₀) T)))
        (Real.rpow_nonneg hT_pos p)
      have hvT' : T ^ p * ‖derivWithin x (Set.Ici t₀) T‖ ≤ 1 := hvT
      have hrhs : ‖x T - z‖ * (T ^ p * ‖derivWithin x (Set.Ici t₀) T‖) ≤ D * 1 :=
        mul_le_mul (hD T hT).1 hvT' (mul_nonneg (Real.rpow_nonneg hT_pos p) (norm_nonneg _)) hD0
      linarith
    have h3 : p * T ^ (p - 1) * ldAnchor z x T ≤ p * M := by
      have hr1 : T ^ (p - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hT_one (by linarith : p - 1 ≤ 0)
      have hm1 : T ^ (p - 1) * ldAnchor z x T ≤ 1 * M :=
        mul_le_mul hr1 (hD T hT).2 (ldAnchor_nonneg z x T) zero_le_one
      linarith [mul_le_mul_of_nonneg_left hm1 hp_pos.le]
    have h4 : 0 ≤ T ^ p * Real.sqrt (ldEnergy f t₀ x T) * ldAnchor z x T :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos p) (Real.sqrt_nonneg _))
        (ldAnchor_nonneg z x T)
    have hΨT : Ψ T ≤ D + p * M := by
      change -3 * T ^ p * Real.sqrt (ldEnergy f t₀ x T) -
        T ^ p * ⟪x T - z, derivWithin x (Set.Ici t₀) T⟫_ℝ +
        p * T ^ (p - 1) * ldAnchor z x T -
        T ^ p * Real.sqrt (ldEnergy f t₀ x T) * ldAnchor z x T ≤ D + p * M
      linarith
    change ∫ s in t₀..T, s ^ p * ldEnergy f t₀ x s ≤
      D + p * M - Ψ t₀ + ∫ s in Set.Ici t₀, R s
    linarith
  have hlim := hx.tendsto_rpow_add_one_mul_ldEnergy_zero hc1 hbdd hp_pos.le hint_p
  have hexp : p + 1 = ldAlpha (n + 1) - ldAlpha n * ε := by
    have hsucc := ldAlpha_succ n; dsimp [p]; linarith
  rwa [hexp] at hlim

/-- Inductive dyadic convergence rates for `ldEnergy f t₀ x`: for every `0 < ε < 1 / 2` and every
`n ≥ 1`, `ldEnergy f t₀ x =o[atTop] fun t ↦ 1 / t ^ (ldAlpha n - ldAlpha (n - 1) * ε)`. -/
theorem ldEnergy_isLittleO_rpow_ldAlpha (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ldEnergy f t₀ x =o[Filter.atTop] fun t ↦ 1 / t ^ (ldAlpha n - ldAlpha (n - 1) * ε) := by
  let t₁ : ℝ := max t₀ 1
  have ht₀₁ : t₀ ≤ t₁ := le_max_left t₀ 1
  have h1₁ : 1 ≤ t₁ := le_max_right t₀ 1
  have hx₁ : IsLDSolution f t₁ (x t₁) (derivWithin x (Set.Ici t₀) t₁) x := hx.restrict_Ici ht₀₁
  have hsol₁ : IsBoundedMinSolution f t₁ x :=
    ⟨hsol.argminSet_nonempty,
      hsol.isBounded.subset (Set.image_mono (Set.Ici_subset_Ici.mpr ht₀₁))⟩
  suffices h₁ : Tendsto (fun t ↦ t ^ (ldAlpha n - ldAlpha (n - 1) * ε) * ldEnergy f t₁ x t)
      atTop (𝓝 0) by
    refine isLittleO_one_div_rpow_iff.mpr (h₁.congr' ?_)
    filter_upwards [eventually_ge_atTop t₁] with t ht
    rw [ldEnergy_restrict_Ici ht₀₁ (hx.hasDerivWithinAt ht₀₁).differentiableWithinAt ht]
  induction n, hn using Nat.le_induction with
  | base =>
    have ho1 : ldEnergy f t₁ x =o[Filter.atTop] fun t ↦ 1 / t ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using hx₁.ldEnergy_isLittleO_one_div hconv hc1 hsol₁
    simpa [ldAlpha_one, ldAlpha_zero] using isLittleO_one_div_rpow_iff.mp ho1
  | succ m hm ih =>
    exact hx₁.ldEnergy_rpow_step_of_one_le hconv hc1 hsol₁ h1₁ hε₀ hε₁ hm ih

/-- Specialization of `IsLDSolution.ldEnergy_isLittleO_rpow_ldAlpha` under
`IsSmoothConvexLowerBounded f`. -/
theorem ldEnergy_isLittleO_rpow_ldAlpha_of_smooth (hf : IsSmoothConvexLowerBounded f)
    (hsol : IsBoundedMinSolution f t₀ x) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ldEnergy f t₀ x =o[Filter.atTop] fun t ↦ 1 / t ^ (ldAlpha n - ldAlpha (n - 1) * ε) :=
  hx.ldEnergy_isLittleO_rpow_ldAlpha hf.convexOn hf.contDiff hsol hε₀ hε₁ hn

/-- Near-optimal `o(1 / t ^ (2 - δ))` Lyapunov energy decay for every `δ > 0` along any bounded
`LD` trajectory of a `C¹` convex function `f` with nonempty `argminSet f`. -/
theorem ldEnergy_isLittleO_rpow_two_sub {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H} {δ : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hmin : (argminSet f).Nonempty) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hbdd : Bornology.IsBounded (x '' Set.Ici t₀)) (hδ : 0 < δ) :
    ldEnergy f t₀ x =o[Filter.atTop] fun t ↦ 1 / t ^ (2 - δ) := by
  let ε : ℝ := min (δ / 3) (1 / 4)
  have hε₀ : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε₁ : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h2ε : 2 - δ < 2 - 2 * ε := by have : ε ≤ δ / 3 := min_le_left _ _; linarith
  have hlim_seq : Tendsto (fun k : ℕ ↦ ldAlpha (k + 1) - ldAlpha k * ε) atTop (𝓝 (2 - 2 * ε)) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_ldAlpha).sub (tendsto_ldAlpha.mul_const ε)
  obtain ⟨k, hk⟩ := (hlim_seq.eventually (Ioi_mem_nhds h2ε)).exists
  have ho := hx.ldEnergy_isLittleO_rpow_ldAlpha hconv hc1 ⟨hmin, hbdd⟩ hε₀ hε₁
    (Nat.le_add_left 1 k)
  have hlim_N := isLittleO_one_div_rpow_iff.mp ho
  rw [Nat.add_sub_cancel] at hlim_N
  have hfbdd : BddBelow (Set.range f) := bddBelow_range_of_argminSet_nonempty hmin
  refine isLittleO_one_div_rpow_iff.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_N ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _) (ldEnergy_nonneg hfbdd t)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht hk.le)
      (ldEnergy_nonneg hfbdd t)

/-- Near-optimal `o(1 / t ^ (2 - δ))` function-value convergence rate: if `f : H → ℝ` is convex and
`C¹` with nonempty `argminSet f`, then along any bounded solution `x` of the Lyapunov Damping
system and for any `δ > 0`, `(fun t ↦ f (x t) - fStar f) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)`. -/
theorem sub_fStar_isLittleO_rpow_two_sub {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H} {δ : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hmin : (argminSet f).Nonempty) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hbdd : Bornology.IsBounded (x '' Set.Ici t₀)) (hδ : 0 < δ) :
    (fun t ↦ f (x t) - fStar f) =o[Filter.atTop] fun t ↦ 1 / t ^ (2 - δ) :=
  sub_fStar_isLittleO_of_ldEnergy_isLittleO (bddBelow_range_of_argminSet_nonempty hmin)
    (hx.ldEnergy_isLittleO_rpow_two_sub hconv hc1 hmin hbdd hδ)

end IsLDSolution

end FastConvergenceRates

/-! ### Sharpness and lower bound on the damping decay rate -/

section DampingSharpness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsLDSolution

variable {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

/-- Non-integrability of the closed-loop damping `t ↦ √(ldEnergy f t₀ x t)` on `Set.Ici t₀` along
any non-constant bounded `LD` trajectory of a `C¹` convex lower-bounded objective `f`. -/
theorem not_integrableOn_sqrt_ldEnergy (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) (hnc : ∃ t ∈ Set.Ici t₀, x t ≠ x₀) :
    ¬ IntegrableOn (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) (Set.Ici t₀) := by
  intro hint
  have hE0 : 0 < ldEnergy f t₀ x t₀ := (hx.ldEnergy_pos_of_nonconstant hc1 hbdd hnc).1
  have hint_Ioi : IntegrableOn (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) (Set.Ioi t₀) :=
    hint.mono_set Set.Ioi_subset_Ici_self
  let I : ℝ := ∫ s in Set.Ioi t₀, Real.sqrt (ldEnergy f t₀ x s)
  have hlow : ∀ᶠ t in atTop, Real.exp (-2 * I) * ldEnergy f t₀ x t₀ ≤ ldEnergy f t₀ x t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hint_le : ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s) ≤ I := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hint_Ioi (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hE0.le).trans
      (hx.ldEnergy_ge_exp_mul hc1 hbdd ht)
  have hlim := (hx.tendsto_ldEnergy_zero_of_isBounded hconv hc1 hbdd hx_bdd).1
  exact absurd (ge_of_tendsto hlim hlow) (not_le.mpr (mul_pos (Real.exp_pos _) hE0))

/-- Specialization of `IsLDSolution.not_integrableOn_sqrt_ldEnergy` under
`IsSmoothConvexLowerBounded f`. -/
theorem not_integrableOn_sqrt_ldEnergy_of_smooth (hf : IsSmoothConvexLowerBounded f)
    (hx : IsLDSolution f t₀ x₀ v₀ x) (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀))
    (hnc : ∃ t ∈ Set.Ici t₀, x t ≠ x₀) :
    ¬ IntegrableOn (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) (Set.Ici t₀) :=
  hx.not_integrableOn_sqrt_ldEnergy hf.convexOn hf.contDiff hf.bddBelow hx_bdd hnc

/-- Damping decay barrier: for any non-constant bounded `LD` trajectory of a `C¹` convex
lower-bounded objective `f`, there exists no `α > 1` such that
`√(ldEnergy f t₀ x t) =o[atTop] 1 / t ^ α`. -/
theorem not_exists_sqrt_ldEnergy_isLittleO_of_gt_one (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) (hnc : ∃ t ∈ Set.Ici t₀, x t ≠ x₀) :
    ¬ ∃ α > (1 : ℝ),
      (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) =o[Filter.atTop] fun t ↦ 1 / t ^ α := by
  rintro ⟨α, hα, ho⟩
  exact hx.not_integrableOn_sqrt_ldEnergy hconv hc1 hbdd hx_bdd hnc
    (integrableOn_of_tendsto_rpow_mul
      (Real.continuous_sqrt.comp_continuousOn (hx.continuousOn_ldEnergy hc1.continuous))
      (fun _ _ ↦ Real.sqrt_nonneg _) hα ⟨0, isLittleO_one_div_rpow_iff.mp ho⟩)

/-- Specialization of `IsLDSolution.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one` under
`IsSmoothConvexLowerBounded f`. -/
theorem not_exists_sqrt_ldEnergy_isLittleO_of_gt_one_of_smooth
    (hf : IsSmoothConvexLowerBounded f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hx_bdd : Bornology.IsBounded (x '' Set.Ici t₀)) (hnc : ∃ t ∈ Set.Ici t₀, x t ≠ x₀) :
    ¬ ∃ α > (1 : ℝ),
      (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) =o[Filter.atTop] fun t ↦ 1 / t ^ α :=
  hx.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one hf.convexOn hf.contDiff hf.bddBelow hx_bdd hnc

end IsLDSolution

end DampingSharpness

end Papers.arxiv_2311_10053
