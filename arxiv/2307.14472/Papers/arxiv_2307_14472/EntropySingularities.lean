module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_14472.CriticalPhi
public import Papers.arxiv_2307_14472.RenyiDensity

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.PolylogIntegerSingularity
import PaperLib.Analysis.SpecialFunctions.PolylogSingularity
import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singularities of R\'enyi Entropy and Divergence Densities

Formalizes primary and secondary critical singularities of the asymptotic R\'enyi entropy density
`renyiDensity` (`h_λ(β, r)`) and R\'enyi divergence density `renyiDivDensity` (`δ_λ(β₁ | β₂, r)`),
radial derivative formulas, Case-1 repair of `Eq. (hphi11)`, and Case-2 refutation of `Eq. (470)`
from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`):

* `secondaryCritR` and `Fig. 2` (`Eq. (rcl)`): `r_{c,λ}(β) = critR (λ β)` and `u = λ⁻¹` curve.
* Radial derivatives of `h_λ` and `h_1`: `Eqs. (hphi1), (hphi2)`,
  `hasDerivAt_polylogBetaDeriv_alpha`, `thermoBetaRadDeriv`, `C^1` regularity of `h_1` across
  `critR β` for `β ≤ 3` (with jump for `β > 3`), `not_isMaxOn_renyiDensity_one_critR`, and
  `eq_hphi11_paper_counterexample`.
* Regularity `(a)-(d)`, `λ = 0`, and `δ_λ` (`Eq. (27)`): smooth and singular loci of `h_λ`, `δ_λ`.
* `hasDerivAt_deriv_renyiDensity_one_fluid`, `tendsto_deriv_two_renyiDensity_one_div_two_three`,
  `tendsto_deriv_two_renyiDensity_one_five_halves`, `tendsto_deriv_two_renyiDensity_one_atBot`, and
  `eq_470_paper_disproof`: true `(r - critR β)^(critExponent β - 1)` dominant asymptotic of
  `∂_r^2 h_1` for `β ∈ (2, 3)`.

## Source correspondence & errata

* `main.tex` (`arXiv:2307.14472v1`), `L338-L555`, `Figs. 1-2`.
* Case-1 repair: `main.tex:549` (`Eq. (hphi11)`) omits `β` in `∂_r h_1 = ∂_r φ - β ∂_{β r}^2 φ`
  (`eq_hphi11_paper_counterexample`); `main.tex:556` relies on `β ≤ 3` as in `Fig. 1`.
* Case-2 refutation: `main.tex:469-473` (`Eq. (470)`) claims `(r - r_c)^x log(r - r_c)` scaling
  for `∂_r^2 h_1`; in fact `(r - r_c)^(x - 1)` dominates (`eq_470_paper_disproof`).
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology ContDiff ENNReal
open Filter Asymptotics

/-! ### Secondary Critical Point `r_{c,λ}(β)` (`Eq. (rcl)`, `Fig. 2`) -/

/-- Secondary critical inverse-density point `r_{c,λ}(β) = r_c(λ β)` (`Eq. (rcl)`). -/
noncomputable def secondaryCritR (lam β : ℝ) : ℝ := critR (lam * β)

/-- Definitional formula for `secondaryCritR`. -/
@[simp]
theorem secondaryCritR_def (lam β : ℝ) : secondaryCritR lam β = critR (lam * β) := by
  dsimp only [secondaryCritR]

/-- Evaluation of `secondaryCritR lam β` in the secondary critical regime `2 < lam * β`. -/
theorem secondaryCritR_of_gt_two {lam β : ℝ} (h : 2 < lam * β) :
    secondaryCritR lam β =
      (riemannZeta ((lam * β : ℝ) : ℂ)).re / (riemannZeta ((lam * β - 1 : ℝ) : ℂ)).re := by
  rw [secondaryCritR_def, critR_of_gt_two h]

/-- Vanishing of `secondaryCritR lam β` for `lam * β ≤ 2`. -/
theorem secondaryCritR_of_le_two {lam β : ℝ} (h : lam * β ≤ 2) :
    secondaryCritR lam β = 0 := by rw [secondaryCritR_def, critR_of_le_two h]

/-- Nonnegativity of `secondaryCritR`. -/
theorem secondaryCritR_nonneg (lam β : ℝ) : 0 ≤ secondaryCritR lam β :=
  secondaryCritR_def lam β ▸ critR_nonneg _

/-- Upper bound `secondaryCritR lam β < 1`. -/
theorem secondaryCritR_lt_one (lam β : ℝ) : secondaryCritR lam β < 1 :=
  secondaryCritR_def lam β ▸ critR_lt_one _

/-- For `lam ≠ 1` and `2 < β`, the primary and secondary critical points are distinct:
`secondaryCritR lam β ≠ critR β`. -/
theorem secondaryCritR_ne_critR {lam β : ℝ} (hlam1 : lam ≠ 1) (hβ : 2 < β) :
    secondaryCritR lam β ≠ critR β := by
  rw [secondaryCritR_def]
  by_cases h : 2 < lam * β
  · have hne : lam * β ≠ β :=
      fun heq ↦ hlam1 (mul_right_cancel₀ (by linarith : β ≠ 0) (heq.trans (one_mul β).symm))
    exact fun heq ↦ hne (strictMonoOn_critR.injOn h hβ heq)
  · push Not at h; rw [critR_of_le_two h]; exact (critR_pos hβ).ne

/-- Strictly decreasing curve `u ↦ critR (β / u)` on `(0, β / 2)` for `0 < β` (`Fig. 2`,
where `u = λ⁻¹`). -/
theorem strictAntiOn_critR_div {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (fun u : ℝ ↦ critR (β / u)) (Set.Ioo 0 (β / 2)) := fun _ hu₁ _ hu₂ hu ↦
  strictMonoOn_critR ((lt_div_iff₀ hu₂.1).mpr (by linarith [hu₂.2]))
    ((lt_div_iff₀ hu₁.1).mpr (by linarith [hu₁.2])) (div_lt_div_of_pos_left hβ hu₁.1 hu)

/-- Outside the secondary range (`β / 2 ≤ u`, with `0 < β`), `critR (β / u) = 0` (`Fig. 2`). -/
theorem critR_div_eq_zero_of_ge {β u : ℝ} (hβ : 0 < β) (hu : β / 2 ≤ u) :
    critR (β / u) = 0 :=
  critR_of_le_two ((div_le_iff₀ (lt_of_lt_of_le (half_pos hβ) hu)).mpr (by linarith))

/-- Short-range limit `u → 0⁺` (`λ → ∞`): `critR (β / u) → 1` (`Fig. 2`). -/
theorem tendsto_critR_div_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u : ℝ ↦ critR (β / u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_critR_atTop.comp ((Tendsto.const_mul_atTop hβ tendsto_inv_nhdsGT_zero).congr
    fun u ↦ (div_eq_mul_inv β u).symm)

/-- Threshold limit `u → (β / 2)⁻`: `critR (β / u) → 0` (`Fig. 2`). -/
theorem tendsto_critR_div_nhdsLT_half {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun u : ℝ ↦ critR (β / u)) (nhdsWithin (β / 2) (Set.Iio (β / 2))) (nhds 0) := by
  have hc : ContinuousAt (fun u : ℝ ↦ critR (β / u)) (β / 2) :=
    continuous_critR.continuousAt.comp (continuousAt_const.div continuousAt_id (half_pos hβ).ne')
  have hval : critR (β / (β / 2)) = 0 := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hβ.ne', critR_of_le_two le_rfl]
  simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Merging at `u = 1` (`λ = 1`): `critR (β / 1) = critR β` (`Fig. 2`). -/
theorem critR_div_one (β : ℝ) : critR (β / 1) = critR β := by rw [div_one]

/-! ### Radial 1st and 2nd Derivatives of `h_λ` and `h_1` -/

/-- First radial derivative of `renyiDensity (ENNReal.ofReal lam) β` on `(0, 1)` for
`0 < lam ≠ 1` (`Eq. (hphi1)`). -/
theorem hasDerivAt_renyiDensity_r {lam β r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (renyiDensity (ENNReal.ofReal lam) β)
      ((deriv (thermoPotential (lam * β)) r - lam * deriv (thermoPotential β) r) / (1 - lam))
      r := by
  have h1 := hasDerivAt_thermoPotential_r (lam * β) hr; rw [← h1.deriv] at h1
  have h2 := hasDerivAt_thermoPotential_r β hr; rw [← h2.deriv] at h2
  exact ((h1.sub (h2.const_mul lam)).div_const (1 - lam)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ renyiDensity_ofReal hlam0 hlam1 β x)

/-- Exact linear condensed-phase formula for `h_λ(β, r)` for `r ≤ r_c(β)` and `r ≤ r_{c,λ}(β)`
(`Fig. 1` caption). -/
theorem renyiDensity_linear_condensed {lam β r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hr1 : r ≤ critR β) (hr2 : r ≤ critR (lam * β)) :
    renyiDensity (ENNReal.ofReal lam) β r =
      r * ((Real.log (riemannZeta ((lam * β : ℝ) : ℂ)).re -
          lam * Real.log (riemannZeta (β : ℂ)).re) / (1 - lam)) := by
  rw [renyiDensity_ofReal hlam0 hlam1, thermoPotential_of_le hr2, thermoPotential_of_le hr1]; ring

private lemma contDiffAt_thermoPotential_r {β r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hne : r ≠ critR β) : ContDiffAt ℝ ∞ (thermoPotential β) r :=
  (lt_or_gt_of_ne hne).elim (fun hlt ↦ contDiffAt_thermoPotential_r_cond hlt)
    fun hgt ↦ (contDiffAt_thermoPotential hgt hr.2).comp r
      (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma hasDerivAt_deriv_thermoPotential_r {β r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hne : r ≠ critR β) :
    HasDerivAt (deriv (thermoPotential β)) (deriv (deriv (thermoPotential β)) r) r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [deriv_two_thermoPotential_r_cond hlt]
    refine (hasDerivAt_const r (Real.log (riemannZeta (β : ℂ)).re)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact (hasDerivAt_thermoPotential_r_cond hx).deriv
  · have hd := hasDerivAt_deriv_thermoPotential_r_fluid hgt hr.2; exact hd.deriv.symm ▸ hd

/-- Second radial derivative of `renyiDensity (ENNReal.ofReal lam) β` away from the critical
points `critR β` and `critR (lam * β)` (`Eq. (hphi2)`). -/
theorem hasDerivAt_deriv_renyiDensity_r {lam β r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hr : r ∈ Set.Ioo 0 1) (hne1 : r ≠ critR β) (hne2 : r ≠ critR (lam * β)) :
    HasDerivAt (deriv (renyiDensity (ENNReal.ofReal lam) β))
      ((deriv (deriv (thermoPotential (lam * β))) r -
          lam * deriv (deriv (thermoPotential β)) r) / (1 - lam)) r := by
  refine (((hasDerivAt_deriv_thermoPotential_r hr hne2).sub
    ((hasDerivAt_deriv_thermoPotential_r hr hne1).const_mul lam)).div_const
    (1 - lam)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (hasDerivAt_renyiDensity_r hlam0 hlam1 hx).deriv

private lemma log_nat_add_one_le_rpow_div (n : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ eps / eps := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ eps)
  rw [Real.log_rpow (by positivity)] at h; exact (le_div_iff₀ heps).mpr (by linarith)

/-- Radial derivative of `polylogBetaDeriv s` at `α > 0`:
`∂_α (∂_β Li_s(e^{-α})) = -∂_β Li_{s-1}(e^{-α})`. -/
theorem hasDerivAt_polylogBetaDeriv_alpha (s : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (polylogBetaDeriv s) (-polylogBetaDeriv (s - 1) α) α := by
  let a : ℝ := α / 2; have ha : 0 < a := half_pos hα
  have htsum : HasDerivAt (fun x : ℝ ↦
        ∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-x)) ^ (n + 1) / (n + 1 : ℝ) ^ s)
      (∑' n : ℕ, -(Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (s - 1)))
      α := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (x : ℝ) ↦
        Real.log (n + 1 : ℝ) * (Real.exp (-x)) ^ (n + 1) / (n + 1 : ℝ) ^ s)
      (g' := fun (n : ℕ) (x : ℝ) ↦
        -(Real.log (n + 1 : ℝ) * (Real.exp (-x)) ^ (n + 1) / (n + 1 : ℝ) ^ (s - 1)))
      (summable_polylogBetaDeriv_term (s - 1) ha) isOpen_Ioi isPreconnected_Ioi
      (fun n x _ ↦ ?_) (fun n x hx ↦ ?_) (Set.mem_Ioi.mpr (half_lt_self hα))
      (summable_polylogBetaDeriv_term s hα) (Set.mem_Ioi.mpr (half_lt_self hα))
    · have hexp : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x)) ^ (n + 1))
          (-(n + 1 : ℝ) * (Real.exp (-x)) ^ (n + 1)) x := by
        refine ((hasDerivAt_neg x).exp.pow (n + 1)).congr_deriv ?_
        rw [Nat.add_one_sub_one, pow_succ]; push_cast; ring
      refine ((hexp.const_mul _).div_const _).congr_deriv ?_
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hpow : (n + 1 : ℝ) / (n + 1 : ℝ) ^ s = ((n + 1 : ℝ) ^ (s - 1))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_comm, ← Real.rpow_add_one hn.ne',
          ← Real.rpow_neg hn.le]; congr 1; ring
      rw [div_eq_mul_inv _ ((n + 1 : ℝ) ^ (s - 1)), ← hpow]; ring
    · have hx_gt : a < x := hx
      have hexp_le : (Real.exp (-x)) ^ (n + 1) ≤ (Real.exp (-a)) ^ (n + 1) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) _
      have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) :=
        Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hlog_nn
        (pow_nonneg (Real.exp_pos _).le _)) (by positivity))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hlog_nn) (by positivity)
  refine (htsum.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ polylogBetaDeriv_def s x)).congr_deriv ?_
  rw [tsum_neg, polylogBetaDeriv_def (s - 1) α, neg_neg]

/-- Fluid-phase simplification `∂_β φ(β, r) = polylogBetaDeriv β α / Li_{β-1}(e^{-α})` for
`critR β < r < 1`. -/
theorem deriv_thermoPotential_beta_eq_div_polylog_sub_one {β r : ℝ} (hr1 : critR β < r)
    (hr2 : r < 1) :
    deriv (fun b ↦ thermoPotential b r) β =
      polylogBetaDeriv β (saddleAlpha β r) /
        Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) := by
  have hr_mem : r ∈ Set.Ioo 0 1 := ⟨(critR_nonneg β).trans_lt hr1, hr2⟩
  rw [(hasDerivAt_thermoPotential_beta β hr_mem).deriv,
    ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)]
  have hα := saddleAlpha_pos hr1 hr2
  have hz : Real.exp (-saddleAlpha β r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hr_eq : r = Real.polylog β (Real.exp (-saddleAlpha β r)) /
      Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) :=
    (rMap_saddleAlpha hr1 hr2).symm.trans (rMap_def β (saddleAlpha β r))
  nth_rw 1 [hr_eq]
  field_simp [(Real.polylog_pos β hz).ne', (Real.polylog_pos (β - 1) hz).ne']

/-- Explicit mixed partial derivative `∂_r ∂_β φ(β, r)`: `Q(β, saddleAlpha β r)` in the fluid
phase `critR β < r` and `ζ'(β) / ζ(β)` for `r ≤ critR β`. -/
noncomputable def thermoBetaRadDeriv (β r : ℝ) : ℝ :=
  if critR β < r then
    (polylogBetaDeriv β (saddleAlpha β r) *
        Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
      polylogBetaDeriv (β - 1) (saddleAlpha β r) *
        Real.polylog (β - 1) (Real.exp (-saddleAlpha β r))) /
      (Real.polylog β (Real.exp (-saddleAlpha β r)) *
        Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
      Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2)
  else
    deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re

/-- Definitional formula for `thermoBetaRadDeriv`. -/
theorem thermoBetaRadDeriv_def (β r : ℝ) :
    thermoBetaRadDeriv β r =
      if critR β < r then
        (polylogBetaDeriv β (saddleAlpha β r) *
            Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
          polylogBetaDeriv (β - 1) (saddleAlpha β r) *
            Real.polylog (β - 1) (Real.exp (-saddleAlpha β r))) /
          (Real.polylog β (Real.exp (-saddleAlpha β r)) *
            Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
          Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2)
      else
        deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re := by
  dsimp only [thermoBetaRadDeriv]

/-- Fluid-phase evaluation of `thermoBetaRadDeriv`. -/
theorem thermoBetaRadDeriv_of_gt {β r : ℝ} (hr : critR β < r) :
    thermoBetaRadDeriv β r =
      (polylogBetaDeriv β (saddleAlpha β r) *
          Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
        polylogBetaDeriv (β - 1) (saddleAlpha β r) *
          Real.polylog (β - 1) (Real.exp (-saddleAlpha β r))) /
        (Real.polylog β (Real.exp (-saddleAlpha β r)) *
          Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
        Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2) := by
  simp only [thermoBetaRadDeriv_def, hr, ↓reduceIte]

/-- Condensed-phase evaluation of `thermoBetaRadDeriv`. -/
theorem thermoBetaRadDeriv_of_le {β r : ℝ} (hr : r ≤ critR β) :
    thermoBetaRadDeriv β r =
      deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re := by
  simp only [thermoBetaRadDeriv_def, not_lt.mpr hr, ↓reduceIte]

private lemma mem_exp_neg_Ioo {α : ℝ} (hα : 0 < α) : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩

private lemma ζre_pos {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta (s : ℂ)).re :=
  zero_lt_one.trans (re_riemannZeta_gt_one hs)

private lemma rMap_denom_pos (β : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
      Real.polylog (β - 1) (Real.exp (-α)) ^ 2 := by
  have hd := deriv_rMap_alpha_pos β hα; rw [(hasDerivAt_rMap_alpha β hα).deriv] at hd
  exact (div_pos_iff_of_pos_right
    (sq_pos_of_ne_zero (Real.polylog_pos (β - 1) (mem_exp_neg_Ioo hα)).ne')).mp hd

private lemma hasDerivAt_deriv_thermoPotential_beta_r_fluid {β r : ℝ} (hr1 : critR β < r)
    (hr2 : r < 1) :
    HasDerivAt (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) (thermoBetaRadDeriv β r) r := by
  let α : ℝ := saddleAlpha β r; have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hP1_pos := Real.polylog_pos (β - 1) (mem_exp_neg_Ioo hα)
  let d : ℝ := deriv (rMap β) α
  have hd_α : HasDerivAt (saddleAlpha β) d⁻¹ r := hasDerivAt_saddleAlpha_r hr1 hr2
  have hd_P1 : HasDerivAt (fun x ↦ Real.polylog (β - 1) (Real.exp (-saddleAlpha β x)))
      (-Real.polylog (β - 2) (Real.exp (-α)) * d⁻¹) r := by
    simpa [Function.comp_def, show β - 1 - 1 = β - 2 by ring] using
      (hasDerivAt_polylog_exp_neg (β - 1) hα).comp r hd_α
  refine ((((hasDerivAt_polylogBetaDeriv_alpha β hα).comp r hd_α).div hd_P1
    hP1_pos.ne').congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
      exact deriv_thermoPotential_beta_eq_div_polylog_sub_one hx.1 hx.2)).congr_deriv ?_
  rw [thermoBetaRadDeriv_of_gt hr1]
  have hd_eq : d = (Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
      Real.polylog (β - 1) (Real.exp (-α)) ^ 2) / Real.polylog (β - 1) (Real.exp (-α)) ^ 2 :=
    (hasDerivAt_rMap_alpha β hα).deriv
  have hden_ne := (rMap_denom_pos β hα).ne'
  dsimp only [α, Function.comp_apply] at hP1_pos hden_ne hd_eq ⊢
  rw [hd_eq]; field_simp [hP1_pos.ne', hden_ne]; ring

/-- Radial derivative of `x ↦ deriv (fun b ↦ thermoPotential b x) β` away from `critR β`,
for every `β : ℝ`. -/
theorem hasDerivAt_deriv_thermoPotential_beta_r_of_ne (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hne : r ≠ critR β) :
    HasDerivAt (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) (thermoBetaRadDeriv β r) r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [thermoBetaRadDeriv_of_le hlt.le]
    refine ((by simpa using ((hasDerivAt_id r).mul_const _).div_const _ : HasDerivAt
      (fun x : ℝ ↦ x * deriv (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) β /
        (riemannZeta (β : ℂ)).re) _ r)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hlt] with x hx
    have hder := (hasDerivAt_thermoPotential_beta β ⟨hx.1, hx.2.trans (critR_lt_one β)⟩).deriv
    rwa [ite_eq_right_iff.mpr (fun h ↦ absurd hx.2.le (not_le.mpr h))] at hder
  · exact hasDerivAt_deriv_thermoPotential_beta_r_fluid hgt hr.2

private lemma summable_log_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) := by
  let eps : ℝ := (s - 1) / 2; have heps : 0 < eps := by dsimp only [eps]; linarith
  have hp : Summable (fun n : ℕ ↦ eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2))) :=
    (((Real.summable_polylog_term_one_iff ((s + 1) / 2)).mpr (by linarith)).congr
      fun n ↦ by simp).mul_left eps⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_nonneg (by linarith))
    (by positivity)) (fun n ↦ ?_) hp
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpow : (n + 1 : ℝ) ^ eps * ((n + 1 : ℝ) ^ s)⁻¹ = ((n + 1 : ℝ) ^ ((s + 1) / 2))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1; dsimp only [eps]; ring
  calc Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s
      ≤ ((n + 1 : ℝ) ^ eps / eps) / (n + 1 : ℝ) ^ s :=
        div_le_div_of_nonneg_right (log_nat_add_one_le_rpow_div n heps) (by positivity)
    _ = eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2)) := by
        rw [div_eq_mul_inv _ ((n + 1 : ℝ) ^ s), div_eq_mul_inv _ eps,
          mul_right_comm _ eps⁻¹, hpow, ← one_div, mul_comm]

private lemma tendsto_exp_neg_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [Function.comp_def] using
      ((Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

private lemma tendsto_polylog_exp_neg_nhdsGT_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (fun α : ℝ ↦ Real.polylog s (Real.exp (-α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (riemannZeta (s : ℂ)).re) :=
  (Real.tendsto_polylog_nhdsLT_one_of_one_lt hs).comp tendsto_exp_neg_nhdsGT_zero

private lemma tendsto_polylogBetaDeriv_nhdsGT_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (polylogBetaDeriv s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) s)) := by
  have hdom : Tendsto (fun α : ℝ ↦
      ∑' n : ℕ, Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_log_div_rpow hs) (fun n ↦ ?_) ?_
    · have hexp1 := tendsto_exp_neg_nhdsGT_zero.mono_right nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul (hexp1.pow (n + 1))).div_const ((n + 1 : ℝ) ^ s)
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) n
      have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) :=
        Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hlog_nn
        (pow_nonneg (Real.exp_pos _).le _)) (by positivity))]
      exact div_le_div_of_nonneg_right (by
        simpa using mul_le_mul_of_nonneg_left
          (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))) hlog_nn)
        (by positivity)
  rw [(hasDerivAt_re_riemannZeta hs).deriv]
  exact hdom.neg.congr (fun α ↦ (polylogBetaDeriv_def s α).symm)

private lemma tendsto_thermoBetaRadDeriv_nhdsGT_critR {β : ℝ} (hβ2 : 2 < β) (_hβ3 : β ≤ 3) :
    Tendsto (thermoBetaRadDeriv β) (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re)) := by
  have hP0 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)
  have hP1 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)
  have hP2 : Tendsto (fun α : ℝ ↦ Real.polylog (β - 2) (Real.exp (-α)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Real.tendsto_polylog_nhdsLT_one_of_le_one (by linarith)).comp tendsto_exp_neg_nhdsGT_zero
  have hB0 := tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β)
  have hB1 := tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β - 1)
  have hα_lim : Tendsto (fun α : ℝ ↦
      (polylogBetaDeriv β α * Real.polylog (β - 2) (Real.exp (-α)) -
        polylogBetaDeriv (β - 1) α * Real.polylog (β - 1) (Real.exp (-α))) /
      (Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
        Real.polylog (β - 1) (Real.exp (-α)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re)) := by
    simpa only [sub_zero] using ((hB0.sub ((hB1.mul hP1).div_atTop hP2)).div
      (hP0.sub ((hP1.pow 2).div_atTop hP2))
      (by simpa using (ζre_pos (by linarith : 1 < β)).ne')).congr'
      (by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
          dsimp only [Pi.div_apply]
          field_simp [(Real.polylog_pos (β - 2) (mem_exp_neg_Ioo hα)).ne'])
  refine (hα_lim.comp (tendsto_saddleAlpha_nhdsGT_critR β)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : critR β < r)
  exact (thermoBetaRadDeriv_of_gt hr).symm

private lemma continuousWithinAt_deriv_thermoPotential_beta_Ici {β : ℝ} (hβ2 : 2 < β) :
    ContinuousWithinAt (fun x ↦ deriv (fun b ↦ thermoPotential b x) β)
      (Set.Ici (critR β)) (critR β) := by
  have hz0 := (ζre_pos (by linarith : 1 < β)).ne'
  have hz1 := (ζre_pos (by linarith : 1 < β - 1)).ne'
  have hder0 : deriv (fun b ↦ thermoPotential b (critR β)) β =
      deriv (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) β / (riemannZeta ((β - 1 : ℝ) : ℂ)).re := by
    have h := (hasDerivAt_thermoPotential_beta β ⟨critR_pos hβ2, critR_lt_one β⟩).deriv
    rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl _))] at h
    nth_rw 2 [critR_of_gt_two hβ2] at h; rw [h]; field_simp [hz0, hz1]
  rw [← Set.insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, hder0]
  refine (((tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β)).comp
      (tendsto_saddleAlpha_nhdsGT_critR β)).div
    ((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)).comp
      (tendsto_saddleAlpha_nhdsGT_critR β)) hz1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with x hx
  exact (deriv_thermoPotential_beta_eq_div_polylog_sub_one hx.1 hx.2).symm

/-- Global radial differentiability of `x ↦ deriv (fun b ↦ thermoPotential b x) β` across `(0, 1)`
(including `r = critR β`) whenever `β ≤ 3`. -/
theorem hasDerivAt_deriv_thermoPotential_beta_r {β r : ℝ} (hβ3 : β ≤ 3) (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ deriv (fun b ↦ thermoPotential b x) β) (thermoBetaRadDeriv β r) r := by
  by_cases hne : r ≠ critR β
  · exact hasDerivAt_deriv_thermoPotential_beta_r_of_ne β hr hne
  · push Not at hne; subst hne
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hr; exact hr.1.false
    rw [thermoBetaRadDeriv_of_le le_rfl]
    have hleft : HasDerivWithinAt (fun x ↦ deriv (fun b ↦ thermoPotential b x) β)
        (deriv (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) β / (riemannZeta (β : ℂ)).re)
        (Set.Iic (critR β)) (critR β) := by
      refine ((by
        simpa using (((hasDerivAt_id (critR β)).mul_const _).div_const _).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ x * deriv (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) β /
          (riemannZeta (β : ℂ)).re) _ (Set.Iic (critR β)) (critR β))).congr_of_eventuallyEq
        ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (critR_pos hβ2)),
          self_mem_nhdsWithin] with x hx0 hxle
        have hder :=
          (hasDerivAt_thermoPotential_beta β ⟨hx0, hxle.trans_lt (critR_lt_one β)⟩).deriv
        rwa [ite_eq_right_iff.mpr (fun h ↦ absurd hxle (not_le.mpr h))] at hder
      · have hder := (hasDerivAt_thermoPotential_beta β hr).deriv
        rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))] at hder
    have hright := hasDerivWithinAt_Ici_of_tendsto_deriv (critR_lt_one β)
      (continuousWithinAt_deriv_thermoPotential_beta_Ici hβ2)
      (fun x hx ↦ hasDerivAt_deriv_thermoPotential_beta_r_fluid hx.1 hx.2)
      (tendsto_thermoBetaRadDeriv_nhdsGT_critR hβ2 hβ3)
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

/-- Continuity of `thermoBetaRadDeriv β` away from `critR β`, for every `β : ℝ`. -/
theorem continuousOn_thermoBetaRadDeriv_diff (β : ℝ) :
    ContinuousOn (thermoBetaRadDeriv β) (Set.Ioo 0 1 \ {critR β}) := by
  intro r hr
  rcases lt_or_gt_of_ne hr.2 with hlt | hgt
  · refine (continuousWithinAt_const (b :=
        deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β /
          (riemannZeta (β : ℂ)).re)).congr_of_eventuallyEq ?_ (thermoBetaRadDeriv_of_le hlt.le)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
    exact thermoBetaRadDeriv_of_le hx.le
  · have hα := saddleAlpha_pos hgt hr.1.2
    have hc_q : ContinuousAt (fun a : ℝ ↦
        (polylogBetaDeriv β a * Real.polylog (β - 2) (Real.exp (-a)) -
          polylogBetaDeriv (β - 1) a * Real.polylog (β - 1) (Real.exp (-a))) /
        (Real.polylog β (Real.exp (-a)) * Real.polylog (β - 2) (Real.exp (-a)) -
          Real.polylog (β - 1) (Real.exp (-a)) ^ 2)) (saddleAlpha β r) :=
      (((hasDerivAt_polylogBetaDeriv_alpha β hα).continuousAt.mul
          (hasDerivAt_polylog_exp_neg (β - 2) hα).continuousAt).sub
        ((hasDerivAt_polylogBetaDeriv_alpha (β - 1) hα).continuousAt.mul
          (hasDerivAt_polylog_exp_neg (β - 1) hα).continuousAt)).div
        (((hasDerivAt_polylog_exp_neg β hα).continuousAt.mul
          (hasDerivAt_polylog_exp_neg (β - 2) hα).continuousAt).sub
          ((hasDerivAt_polylog_exp_neg (β - 1) hα).continuousAt.pow 2))
        (rMap_denom_pos β hα).ne'
    refine (hc_q.comp ((contDiffAt_saddleAlpha hgt hr.1.2).comp r
      (contDiff_const.prodMk contDiff_id).contDiffAt).continuousAt
      ).continuousWithinAt.congr_of_eventuallyEq ?_ (thermoBetaRadDeriv_of_gt hgt)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
    exact thermoBetaRadDeriv_of_gt hx

/-- Global continuity of `thermoBetaRadDeriv β` on `(0, 1)` whenever `β ≤ 3`. -/
theorem continuousOn_thermoBetaRadDeriv {β : ℝ} (hβ3 : β ≤ 3) :
    ContinuousOn (thermoBetaRadDeriv β) (Set.Ioo 0 1) := by
  intro r hr
  by_cases hne : r ≠ critR β
  · exact ((continuousOn_thermoBetaRadDeriv_diff β).continuousWithinAt ⟨hr, hne⟩).mono_left
      (by rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hr),
        nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨hr, hne⟩)])
  · push Not at hne; subst hne
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hr; exact hr.1.false
    have hc_le : ContinuousWithinAt (thermoBetaRadDeriv β) (Set.Iic (critR β)) (critR β) :=
      (continuousWithinAt_const (b :=
        deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β / (riemannZeta (β : ℂ)).re)).congr
        (fun _ hx ↦ thermoBetaRadDeriv_of_le hx) (thermoBetaRadDeriv_of_le le_rfl)
    have hc_gt : ContinuousWithinAt (thermoBetaRadDeriv β) (Set.Ioi (critR β)) (critR β) := by
      rw [ContinuousWithinAt, thermoBetaRadDeriv_of_le le_rfl]
      exact tendsto_thermoBetaRadDeriv_nhdsGT_critR hβ2 hβ3
    exact ((continuousWithinAt_univ _ _).mp (by
      rw [← Set.Iic_union_Ioi (a := critR β)]; exact hc_le.union hc_gt)).continuousWithinAt

/-- Radial derivative of Shannon entropy density `renyiDensity 1 β` away from `critR β`,
for every `β : ℝ`. -/
theorem hasDerivAt_renyiDensity_one_r_of_ne (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hne : r ≠ critR β) :
    HasDerivAt (renyiDensity 1 β)
      (deriv (thermoPotential β) r - β * thermoBetaRadDeriv β r) r := by
  have h1 := hasDerivAt_thermoPotential_r β hr; rw [← h1.deriv] at h1
  exact (h1.sub ((hasDerivAt_deriv_thermoPotential_beta_r_of_ne β hr hne).const_mul β)
    ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ renyiDensity_one β x)

/-- Global radial differentiability of Shannon entropy density `renyiDensity 1 β` on `(0, 1)`
(including `r = critR β`) whenever `β ≤ 3`. -/
theorem hasDerivAt_renyiDensity_one_r {β r : ℝ} (hβ3 : β ≤ 3) (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (renyiDensity 1 β)
      (deriv (thermoPotential β) r - β * thermoBetaRadDeriv β r) r := by
  have h1 := hasDerivAt_thermoPotential_r β hr; rw [← h1.deriv] at h1
  exact (h1.sub ((hasDerivAt_deriv_thermoPotential_beta_r hβ3 hr).const_mul β)
    ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ renyiDensity_one β x)

/-- For `2 < β ≤ 3`, `deriv (renyiDensity 1 β) (critR β) > 0`, so `renyiDensity 1 β` does not
attain its maximum on `(0, 1)` at `critR β`. -/
theorem not_isMaxOn_renyiDensity_one_critR {β : ℝ} (hβ2 : 2 < β) (hβ3 : β ≤ 3) :
    0 < deriv (renyiDensity 1 β) (critR β) ∧
      ¬ IsMaxOn (renyiDensity 1 β) (Set.Ioo 0 1) (critR β) := by
  have hcr_mem : critR β ∈ Set.Ioo 0 1 := ⟨critR_pos hβ2, critR_lt_one β⟩
  have hd := hasDerivAt_renyiDensity_one_r hβ3 hcr_mem
  have hd_phi : deriv (thermoPotential β) (critR β) = Real.log (riemannZeta (β : ℂ)).re := by
    rw [(hasDerivAt_thermoPotential_r β hcr_mem).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
  have hzeta_gt := re_riemannZeta_gt_one (by linarith : 1 < β)
  have hdz_neg : deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β < 0 := by
    rw [(hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv, neg_lt_zero]
    exact (summable_log_div_rpow (by linarith : 1 < β)).tsum_pos
      (fun n ↦ div_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
        (by positivity)) 1 (div_pos (by norm_num; exact Real.log_pos one_lt_two) (by positivity))
  have hd_pos : 0 < deriv (renyiDensity 1 β) (critR β) := by
    rw [hd.deriv, hd_phi, thermoBetaRadDeriv_of_le le_rfl]
    linarith [Real.log_pos hzeta_gt, mul_neg_of_pos_of_neg (by linarith : 0 < β)
      (div_neg_of_neg_of_pos hdz_neg (zero_lt_one.trans hzeta_gt))]
  refine ⟨hd_pos, fun hmax ↦ ?_⟩
  have hsl : deriv (renyiDensity 1 β) (critR β) ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd.differentiableAt.hasDerivAt
      ).mono_left (nhdsWithin_mono (critR β) (s := Set.Ioi (critR β))
      (fun _ (h : critR β < _) ↦ h.ne'))) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hcr_mem.1 hcr_mem.2)] with r (hr : critR β < r) hrm
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax hrm)) (sub_pos.mpr hr).le
  linarith

/-- Sharpness of the `β ≤ 3` threshold: for `3 < β`, the second-order jump in `∂_r^2 φ` induces
a strict first-order derivative jump in `renyiDensity 1 β` at `critR β`, so `renyiDensity 1 β` is
not differentiable at `critR β`. -/
theorem not_differentiableAt_renyiDensity_one_critR_of_gt_three {β : ℝ} (hβ3 : 3 < β) :
    ¬ DifferentiableAt ℝ (renyiDensity 1 β) (critR β) := by
  intro hdiff; have hβ2 : 2 < β := by linarith
  have hcr_mem : critR β ∈ Set.Ioo 0 1 := ⟨critR_pos hβ2, critR_lt_one β⟩
  let z0 := (riemannZeta (β : ℂ)).re; let z1 := (riemannZeta ((β - 1 : ℝ) : ℂ)).re
  let z2 := (riemannZeta ((β - 2 : ℝ) : ℂ)).re
  have hzeta0 := ζre_pos (by linarith : 1 < β); have hzeta1 := ζre_pos (by linarith : 1 < β - 1)
  let Δ : ℝ := z0 * z2 - z1 ^ 2; have hΔ : 0 < Δ := zeta_det_pos hβ3
  let dz0 := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β
  let dz1 := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) (β - 1)
  let L_cond : ℝ := Real.log z0 - β * (dz0 / z0)
  let L_fluid : ℝ := Real.log z0 - β * ((dz0 * z2 - dz1 * z1) / Δ)
  have hleft : HasDerivWithinAt (renyiDensity 1 β) L_cond (Set.Iic (critR β)) (critR β) := by
    refine ((by simpa using ((hasDerivAt_id (critR β)).mul_const L_cond).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ x * L_cond) L_cond
          (Set.Iic (critR β)) (critR β))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (critR_pos hβ2)),
        self_mem_nhdsWithin] with x hx0 hxle
      have hder := (hasDerivAt_thermoPotential_beta β ⟨hx0, hxle.trans_lt (critR_lt_one β)⟩).deriv
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hxle (not_le.mpr h))] at hder
      rw [renyiDensity_one, thermoPotential_of_le hxle, hder]; dsimp only [L_cond, dz0, z0]; ring
    · have hder := (hasDerivAt_thermoPotential_beta β hcr_mem).deriv
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))] at hder
      rw [renyiDensity_one, thermoPotential_of_le le_rfl, hder]; dsimp only [L_cond, dz0, z0]; ring
  have hcont_r : ContinuousWithinAt (renyiDensity 1 β) (Set.Ici (critR β)) (critR β) := by
    rw [show renyiDensity 1 β = fun x ↦ thermoPotential β x -
      β * deriv (fun b ↦ thermoPotential b x) β from funext (renyiDensity_one β)]
    exact (hasDerivAt_thermoPotential_r β hcr_mem).continuousAt.continuousWithinAt.sub
      (continuousWithinAt_const.mul (continuousWithinAt_deriv_thermoPotential_beta_Ici hβ2))
  have hrad_lim : Tendsto (thermoBetaRadDeriv β) (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds ((dz0 * z2 - dz1 * z1) / Δ)) := by
    have hα := tendsto_saddleAlpha_nhdsGT_critR β
    refine (((((tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β)).comp hα).mul
      ((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 2)).comp hα)).sub
      (((tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β - 1)).comp hα).mul
      ((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)).comp hα))).div
      ((((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)).comp hα).mul
      ((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 2)).comp hα)).sub
      (((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)).comp hα).pow 2))
      hΔ.ne').congr' (eventually_nhdsWithin_of_forall fun r (hr : critR β < r) ↦
      (thermoBetaRadDeriv_of_gt hr).symm)
  have hd_phi_lim : Tendsto (deriv (thermoPotential β))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (Real.log z0)) := by
    have hc := (continuousOn_deriv_thermoPotential_r β).continuousWithinAt hcr_mem
    rw [ContinuousWithinAt, (hasDerivAt_thermoPotential_r β hcr_mem).deriv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hcr_mem)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hright := hasDerivWithinAt_Ici_of_tendsto_deriv (critR_lt_one β) hcont_r (fun x hx ↦
    hasDerivAt_renyiDensity_one_r_of_ne β ⟨(critR_pos hβ2).trans hx.1, hx.2⟩ hx.1.ne')
    (hd_phi_lim.sub (tendsto_const_nhds.mul hrad_lim))
  have heq : L_cond = L_fluid := by
    dsimp only [L_fluid]
    rw [← hleft.derivWithin (uniqueDiffWithinAt_Iic _),
      ← hright.derivWithin (uniqueDiffWithinAt_Ici _),
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)]
  have hcr_pos := deriv_critR_pos hβ2
  rw [(hasDerivAt_critR hβ2).deriv, ← (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv,
    ← (hasDerivAt_re_riemannZeta (by linarith : 1 < β - 1)).deriv] at hcr_pos
  have hnum_pos : 0 < dz0 * z1 - z0 * dz1 :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hzeta1.ne')).mp hcr_pos
  have hid : L_cond - L_fluid = β * z1 * (dz0 * z1 - z0 * dz1) / (Δ * z0) := by
    dsimp only [L_cond, L_fluid, Δ, z0] at hΔ ⊢; field_simp [hΔ.ne', hzeta0.ne']; ring
  linarith [show 0 < L_cond - L_fluid from hid ▸
    div_pos (mul_pos (mul_pos (by linarith) hzeta1) hnum_pos) (mul_pos hΔ hzeta0)]

private lemma log_ge_pade {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hf_d : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt f ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht; have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
    refine ((Real.hasDerivAt_log (by linarith)).sub
      ((((hasDerivAt_id t).sub_const 1).const_mul 2).div ((hasDerivAt_id t).add_const 1)
        (by dsimp; linarith))).congr_deriv ?_
    dsimp only [id_eq]; field_simp [show t ≠ 0 by linarith, show t + 1 ≠ 0 by linarith]; ring
  have hle := (monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht1 : (1 : ℝ) ≤ t := interior_subset ht; rw [(hf_d t ht1).deriv]; positivity)
    Set.self_mem_Ici hx hx
  dsimp only [f] at hle; simp only [Real.log_one, sub_self, mul_zero, zero_div] at hle; linarith

private lemma log_le_pade {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  let g : ℝ → ℝ := fun t ↦ (t - t⁻¹) / 2 - Real.log t
  have hg_d : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    refine ((((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2).sub
      (Real.hasDerivAt_log ht0)).congr_deriv ?_; field_simp [ht0]; ring
  have hle := (monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hg_d t (interior_subset ht)).deriv]; positivity) Set.self_mem_Ici hx hx
  dsimp only [g] at hle; simp [Real.log_one] at hle; linarith

private noncomputable def rLogShift (x : ℝ) : ℕ :=
  if x < 2 then 0 else if x < 4 then 1 else if x < 8 then 2 else if x < 16 then 3 else 4
private noncomputable def rLog1Lo (y : ℝ) : ℝ :=
  if y ≤ 3 / 2 then 2 * (y - 1) / (y + 1)
  else if y ≤ 2 then 6931471803 / 10 ^ 10 - (2 / y - y / 2) / 2 else 2 * (y - 1) / (y + 1)
private noncomputable def rLog1Hi (y : ℝ) : ℝ :=
  if y ≤ 3 / 2 then (y - 1 / y) / 2
  else if y ≤ 2 then 6931471808 / 10 ^ 10 - 2 * (2 / y - 1) / (2 / y + 1) else (y - 1 / y) / 2
private noncomputable def rLogLo (x : ℝ) : ℝ :=
  (rLogShift x : ℝ) * (6931471803 / 10 ^ 10) + rLog1Lo (x / (2 : ℝ) ^ rLogShift x)
private noncomputable def rLogHi (x : ℝ) : ℝ :=
  (rLogShift x : ℝ) * (6931471808 / 10 ^ 10) + rLog1Hi (x / (2 : ℝ) ^ rLogShift x)

private lemma rLogShift_spec {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ x / (2 : ℝ) ^ rLogShift x ∧
      Real.log x = (rLogShift x : ℝ) * Real.log 2 + Real.log (x / (2 : ℝ) ^ rLogShift x) := by
  have h2 : (2 : ℝ) ^ rLogShift x ≤ x := by
    dsimp only [rLogShift]; split_ifs <;> norm_num <;> linarith
  exact ⟨(one_le_div (by positivity)).mpr h2, by
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow]; ring⟩

private lemma rLogLo_le_log {x : ℝ} (hx : 1 ≤ x) : rLogLo x ≤ Real.log x := by
  obtain ⟨hy, hlog⟩ := rLogShift_spec hx
  have hlog2 : (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (rLogShift x))
  have h1 : rLog1Lo (x / (2 : ℝ) ^ rLogShift x) ≤ Real.log (x / (2 : ℝ) ^ rLogShift x) := by
    set y := x / (2 : ℝ) ^ rLogShift x; dsimp only [rLog1Lo]; split_ifs with h1 h2
    · exact log_ge_pade hy
    · have hinv : Real.log y = Real.log 2 - Real.log (2 / y) := by
        rw [Real.log_div two_ne_zero (by linarith)]; ring
      have hle := log_le_pade ((one_le_div (by linarith)).mpr h2); rw [inv_div] at hle; linarith
    · exact log_ge_pade hy
  dsimp only [rLogLo]; linarith

private lemma log_le_rLogHi {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ rLogHi x := by
  obtain ⟨hy, hlog⟩ := rLogShift_spec hx
  have hlog2 : Real.log 2 ≤ (6931471808 / 10 ^ 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hk := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (rLogShift x))
  have h1 : Real.log (x / (2 : ℝ) ^ rLogShift x) ≤ rLog1Hi (x / (2 : ℝ) ^ rLogShift x) := by
    set y := x / (2 : ℝ) ^ rLogShift x; dsimp only [rLog1Hi]; split_ifs with h1 h2
    · simpa only [one_div] using log_le_pade hy
    · have hinv : Real.log y = Real.log 2 - Real.log (2 / y) := by
        rw [Real.log_div two_ne_zero (by linarith)]; ring
      have hge := log_ge_pade ((one_le_div (by linarith)).mpr h2); linarith
    · simpa only [one_div] using log_le_pade hy
  dsimp only [rLogHi]; linarith

private lemma polylog_two_add_one_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.polylog 2 x + Real.polylog 2 (1 - x) =
      Real.pi ^ 2 / 6 - Real.log x * Real.log (1 - x) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hbridge : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      Complex.polylog 2 (y : ℂ) = TauCeti.Polylog.polylog 2 (y : ℂ) := fun y hy ↦
    (Complex.hasSum_polylog 2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2)).unique
      ((TauCeti.Polylog.hasSum_polylog_two (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2.le)).congr_fun
        fun _ ↦ by rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast])
  have hrefl := TauCeti.Polylog.polylog_two_add_polylog_two_one_sub (z := (x : ℂ))
    (Or.inl hx.1) (Or.inl (by simpa using hx.2))
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hx.1.le, ← Complex.ofReal_log hx1.le] at hrefl
  have hre := congrArg Complex.re hrefl
  have hv1 := Real.polylog_eq_re_complexPolylog 2 (by rw [abs_of_pos hx.1]; exact hx.2)
  have hv2 := Real.polylog_eq_re_complexPolylog 2 (by rw [abs_of_pos hx1]; linarith [hx.1])
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hbridge x hx] at hv1
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
    hbridge (1 - x) ⟨hx1, by linarith [hx.1]⟩] at hv2
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  rwa [show ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 by rw [← Complex.ofReal_pow, Complex.ofReal_re],
    ← hv1, ← hv2] at hre

private lemma polylog_two_le_one_add_tail {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.polylog 2 u ≤ u + u ^ 2 / (4 * (1 - u)) := by
  have hsum : Summable fun n : ℕ ↦ u ^ (n + 1) / ((n + 1 : ℝ) ^ 2) :=
    (Real.summable_polylog_term 2 (by rw [abs_of_pos hu.1]; exact hu.2)).congr
      fun _ ↦ by rw [Real.rpow_two]
  rw [Real.polylog_def]; simp_rw [Real.rpow_two]; rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, pow_one, one_pow, div_one]
  have htsum_le := ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun n ↦ by
    have hn : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hden : (4 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
    rw [show u ^ (n + 1 + 1) = u ^ 2 * u ^ n by rw [pow_add]; ring,
      show (u ^ 2 / 4) * u ^ n = (u ^ 2 * u ^ n) / 4 by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg hu.1.le _))
      (by norm_num) hden) ((summable_geometric_of_lt_one hu.1.le hu.2).mul_left (u ^ 2 / 4))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hu.1.le hu.2, show (u ^ 2 / 4) * (1 - u)⁻¹ =
    u ^ 2 / (4 * (1 - u)) by field_simp [show 1 - u ≠ 0 by linarith [hu.2]]] at htsum_le
  linarith

private lemma two_terms_le_polylog_two {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    v + v ^ 2 / 4 ≤ Real.polylog 2 v := by
  have h01 := (Real.summable_polylog_term 2 (by rw [abs_of_pos hv.1]; exact hv.2)).sum_le_tsum
    ({0, 1} : Finset ℕ) fun _ _ ↦ div_nonneg (pow_nonneg hv.1.le _) (by positivity)
  rw [← Real.polylog_def, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at h01
  simpa [show (4 : ℝ) = ((1 : ℕ) + 1 : ℝ) ^ (2 : ℝ) by norm_num] using h01

private lemma log_div_self_antitoneOn : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici 3) := by
  have hd : ∀ t ∈ Set.Ici (3 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.log s / s) ((1 - Real.log t) / t ^ 2) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    refine ((Real.hasDerivAt_log ht0).div (hasDerivAt_id t) ht0).congr_deriv ?_; simp [ht0]
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have ht3 : (3 : ℝ) ≤ t := interior_subset ht
  have hlog1 : 1 ≤ Real.log t := by
    linarith [Real.log_le_log (by norm_num) ht3, Real.log_three_gt_d9]
  rw [(hd t ht3).deriv]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog1) (sq_nonneg _)

private lemma hphi11_lo_cmp :
    (1 / 2 : ℝ) * rLogHi (84 / 5) < (3.141592 : ℝ) ^ 2 / 6 -
      rLogHi (84 / 79) * rLogHi (84 / 5) - (5 / 84 + (5 / 84) ^ 2 / (4 * (1 - 5 / 84))) ∧
    0 ≤ rLogHi (84 / 79) := by dsimp only [rLogHi, rLog1Hi, rLogShift]; norm_num

private lemma hphi11_hi_cmp :
    (3.141593 : ℝ) ^ 2 / 6 - rLogLo (135 / 127) * rLogLo (135 / 8) -
      (8 / 135 + (8 / 135) ^ 2 / 4) < (1 / 2 : ℝ) * rLogLo (135 / 8) ∧
    0 ≤ rLogLo (135 / 8) ∧ 0 < rLogLo (84 / 5) ∧ 0 ≤ rLogLo 26 ∧ 0 ≤ rLogHi 26 / 26 := by
  dsimp only [rLogLo, rLogHi, rLog1Lo, rLog1Hi, rLogShift]; norm_num

private lemma hphi11_tail_pos :
    0 ≤ rLogLo (84 / 5) - ∑ k ∈ Finset.range 25, (79 / 84 : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by
  dsimp only [rLogLo, rLog1Lo, rLogShift]; norm_num [Finset.sum_range_succ]

private lemma hphi11_num_gap :
    0 < (∑ k ∈ Finset.range 25, rLogLo (k + 1) * (79 / 84 : ℝ) ^ (k + 1) / (k + 1 : ℝ) +
          rLogLo 26 * (rLogLo (84 / 5) -
            ∑ k ∈ Finset.range 25, (79 / 84 : ℝ) ^ (k + 1) / (k + 1 : ℝ))) * rLogLo (84 / 5) -
      ((∑ k ∈ Finset.range 25, rLogHi (k + 1) * (127 / 135 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ 2) +
          (rLogHi 26 / 26) * (rLogHi (135 / 8) -
            ∑ k ∈ Finset.range 25, (127 / 135 : ℝ) ^ (k + 1) / (k + 1 : ℝ))) * (127 / 8) := by
  dsimp only [rLogLo, rLogHi, rLog1Lo, rLog1Hi, rLogShift]; norm_num [Finset.sum_range_succ]

private lemma polylog_one_tail_eq {z R : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hP1 : Real.polylog 1 z = Real.log R) :
    Real.log R - ∑ k ∈ Finset.range 25, z ^ (k + 1) / (k + 1 : ℝ) =
      ∑' k : ℕ, z ^ ((k + 25) + 1) / ((k + 25 : ℕ) + 1 : ℝ) := by
  rw [← hP1, Real.polylog_def, ← (Real.summable_polylog_term 1
    (by rw [abs_of_pos hz.1]; exact hz.2)).sum_add_tsum_nat_add 25]
  simp only [Real.rpow_one, Nat.cast_add]; ring

/-- Case-1 counterexample to `main.tex:549` (`Eq. (hphi11)`): at `β = 2`, `r = 1/2`, the paper's
formula `∂_r φ - ∂_{β r}^2 φ` differs from `∂_r h_1 = ∂_r φ - β * ∂_{β r}^2 φ`. -/
theorem eq_hphi11_paper_counterexample :
    deriv (thermoPotential 2) (1 / 2) -
        deriv (fun x ↦ deriv (fun b ↦ thermoPotential b x) 2) (1 / 2) ≠
      deriv (renyiDensity 1 2) (1 / 2) := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcr_lt : critR 2 < 1 / 2 := by rw [critR_of_le_two le_rfl]; norm_num
  rw [(hasDerivAt_deriv_thermoPotential_beta_r (by norm_num : (2 : ℝ) ≤ 3) hr).deriv,
    (hasDerivAt_renyiDensity_one_r (by norm_num : (2 : ℝ) ≤ 3) hr).deriv]
  suffices hpos : 0 < thermoBetaRadDeriv 2 (1 / 2) by intro heq; linarith
  let α := saddleAlpha 2 (1 / 2); have hα := saddleAlpha_pos hcr_lt hr.2
  let z := Real.exp (-α)
  have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  let zLo : ℝ := 79 / 84; let zHi : ℝ := 127 / 135
  have hzLo_mem : zLo ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzHi_mem : zHi ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hP1Lo : Real.polylog 1 zLo = Real.log (84 / 5) := by
    rw [Real.polylog_one_eq (by rw [abs_of_pos hzLo_mem.1]; exact hzLo_mem.2),
      show (1 : ℝ) - zLo = (84 / 5)⁻¹ by dsimp [zLo]; norm_num, Real.log_inv, neg_neg]
  have hP1Hi : Real.polylog 1 zHi = Real.log (135 / 8) := by
    rw [Real.polylog_one_eq (by rw [abs_of_pos hzHi_mem.1]; exact hzHi_mem.2),
      show (1 : ℝ) - zHi = (135 / 8)⁻¹ by dsimp [zHi]; norm_num, Real.log_inv, neg_neg]
  have hzLo_lt : zLo < z := by
    let αLo := -Real.log zLo; have hαLo := neg_pos.mpr (Real.log_neg hzLo_mem.1 hzLo_mem.2)
    have hrm_gt : 1 / 2 < rMap 2 αLo := by
      rw [rMap_def, show (2 : ℝ) - 1 = 1 by ring, show Real.exp (-αLo) = zLo by
        dsimp only [αLo]; rw [neg_neg, Real.exp_log hzLo_mem.1], hP1Lo,
        lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 84 / 5))]
      have hP2 := polylog_two_add_one_sub hzLo_mem
      have htail := polylog_two_le_one_add_tail (u := 5 / 84) ⟨by norm_num, by norm_num⟩
      have hmul := mul_le_mul (log_le_rLogHi (by norm_num : (1 : ℝ) ≤ 84 / 79))
        (log_le_rLogHi (by norm_num : (1 : ℝ) ≤ 84 / 5)) (Real.log_nonneg (by norm_num))
        hphi11_lo_cmp.2
      rw [show zLo = (84 / 79 : ℝ)⁻¹ by dsimp [zLo]; norm_num, Real.log_inv,
        show (1 : ℝ) - (84 / 79)⁻¹ = 5 / 84 by norm_num,
        show (5 / 84 : ℝ) = (84 / 5)⁻¹ by norm_num, Real.log_inv, neg_mul_neg] at hP2
      rw [show zLo = (84 / 79 : ℝ)⁻¹ by dsimp [zLo]; norm_num]
      rw [show (5 / 84 : ℝ) = (84 / 5)⁻¹ by norm_num] at htail
      have hpi_sq : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6, Real.pi_pos]
      linarith [hphi11_lo_cmp.1, log_le_rLogHi (by norm_num : (1 : ℝ) ≤ 84 / 5)]
    have hα_lt : α < αLo := by
      by_contra hle; push Not at hle
      have hm := (strictMonoOn_rMap_alpha 2).monotoneOn hαLo hα hle
      rw [rMap_saddleAlpha hcr_lt hr.2] at hm; linarith
    simpa only [αLo, neg_neg, Real.exp_log hzLo_mem.1] using Real.exp_lt_exp.mpr (neg_lt_neg hα_lt)
  have hz_ltHi : z < zHi := by
    let αHi := -Real.log zHi; have hαHi := neg_pos.mpr (Real.log_neg hzHi_mem.1 hzHi_mem.2)
    have hrm_lt : rMap 2 αHi < 1 / 2 := by
      rw [rMap_def, show (2 : ℝ) - 1 = 1 by ring, show Real.exp (-αHi) = zHi by
        dsimp only [αHi]; rw [neg_neg, Real.exp_log hzHi_mem.1], hP1Hi,
        div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 135 / 8))]
      have hP2 := polylog_two_add_one_sub hzHi_mem
      have hhead := two_terms_le_polylog_two (v := 8 / 135) ⟨by norm_num, by norm_num⟩
      have hmul := mul_le_mul (rLogLo_le_log (by norm_num : (1 : ℝ) ≤ 135 / 127))
        (rLogLo_le_log (by norm_num : (1 : ℝ) ≤ 135 / 8)) hphi11_hi_cmp.2.1
        (Real.log_nonneg (by norm_num))
      rw [show zHi = (135 / 127 : ℝ)⁻¹ by dsimp [zHi]; norm_num, Real.log_inv,
        show (1 : ℝ) - (135 / 127)⁻¹ = 8 / 135 by norm_num,
        show (8 / 135 : ℝ) = (135 / 8)⁻¹ by norm_num, Real.log_inv, neg_mul_neg] at hP2
      rw [show zHi = (135 / 127 : ℝ)⁻¹ by dsimp [zHi]; norm_num]
      rw [show (8 / 135 : ℝ) = (135 / 8)⁻¹ by norm_num] at hhead
      have hpi_sq : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
      linarith [hphi11_hi_cmp.1, rLogLo_le_log (by norm_num : (1 : ℝ) ≤ 135 / 8)]
    have hα_gt : αHi < α := by
      by_contra hle; push Not at hle
      have hm := (strictMonoOn_rMap_alpha 2).monotoneOn hα hαHi hle
      rw [rMap_saddleAlpha hcr_lt hr.2] at hm; linarith
    simpa only [αHi, neg_neg, Real.exp_log hzHi_mem.1] using Real.exp_lt_exp.mpr (neg_lt_neg hα_gt)
  rw [thermoBetaRadDeriv_of_gt hcr_lt]; refine div_pos ?_ (rMap_denom_pos 2 hα)
  change 0 < polylogBetaDeriv 2 α * Real.polylog (2 - 2) z -
    polylogBetaDeriv (2 - 1) α * Real.polylog (2 - 1) z
  rw [show (2 : ℝ) - 2 = 0 by ring, show (2 : ℝ) - 1 = 1 by ring]
  let S1 : ℝ := ∑' n : ℕ, Real.log (n + 1 : ℝ) * z ^ (n + 1) / (n + 1 : ℝ)
  let S2 : ℝ := ∑' n : ℕ, Real.log (n + 1 : ℝ) * z ^ (n + 1) / (n + 1 : ℝ) ^ (2 : ℝ)
  have hS1_eq : polylogBetaDeriv 1 α = -S1 := by
    rw [polylogBetaDeriv_def]; simp only [Real.rpow_one, S1, z]
  rw [hS1_eq, polylogBetaDeriv_def 2 α]; change 0 < -S2 * Real.polylog 0 z - -S1 * Real.polylog 1 z
  rw [neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  have hS1_sum : Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) * zLo ^ (n + 1) / (n + 1 : ℝ)) :=
    (summable_polylogBetaDeriv_term 1 (neg_pos.mpr (Real.log_neg hzLo_mem.1 hzLo_mem.2))).congr
      fun n ↦ by rw [neg_neg, Real.exp_log hzLo_mem.1, Real.rpow_one]
  have hS2_sum :
      Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) * zHi ^ (n + 1) / (n + 1 : ℝ) ^ (2 : ℝ)) :=
    (summable_polylogBetaDeriv_term 2 (neg_pos.mpr (Real.log_neg hzHi_mem.1 hzHi_mem.2))).congr
      fun n ↦ by rw [neg_neg, Real.exp_log hzHi_mem.1]
  have hS1_ge : ∑' n : ℕ, Real.log (n + 1 : ℝ) * zLo ^ (n + 1) / (n + 1 : ℝ) ≤ S1 :=
    hS1_sum.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hzLo_mem.1.le hzLo_lt.le _)
      (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))) (by positivity))
      ((summable_polylogBetaDeriv_term 1 hα).congr fun n ↦ by rw [Real.rpow_one])
  have hS2_le : S2 ≤ ∑' n : ℕ, Real.log (n + 1 : ℝ) * zHi ^ (n + 1) / (n + 1 : ℝ) ^ (2 : ℝ) :=
    (summable_polylogBetaDeriv_term 2 hα).tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_mem.1.le hz_ltHi.le _)
        (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))) (by positivity)) hS2_sum
  have hS1_tail : (∑ k ∈ Finset.range 25, rLogLo (k + 1) * zLo ^ (k + 1) / (k + 1 : ℝ)) +
      rLogLo 26 * (rLogLo (84 / 5) - ∑ k ∈ Finset.range 25, zLo ^ (k + 1) / (k + 1 : ℝ)) ≤ S1 := by
    rw [← hS1_sum.sum_add_tsum_nat_add 25] at hS1_ge
    have hP1s := (Real.summable_polylog_term 1
      (by rw [abs_of_pos hzLo_mem.1]; exact hzLo_mem.2)).congr fun n ↦ by rw [Real.rpow_one]
    have htail_ge : Real.log 26 * (Real.log (84 / 5) -
        ∑ k ∈ Finset.range 25, zLo ^ (k + 1) / (k + 1 : ℝ)) ≤ ∑' k : ℕ,
        Real.log ((k + 25 : ℕ) + 1 : ℝ) * zLo ^ ((k + 25) + 1) / ((k + 25 : ℕ) + 1 : ℝ) := by
      rw [polylog_one_tail_eq hzLo_mem hP1Lo, ← tsum_mul_left]
      exact (((summable_nat_add_iff 25).mpr hP1s).mul_left (Real.log 26)).tsum_le_tsum
        (fun k ↦ by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.log_le_log (by norm_num) (by push_cast; linarith))
            (pow_nonneg hzLo_mem.1.le _)) (by positivity))
        ((summable_nat_add_iff 25).mpr hS1_sum)
    have hhead_ge : ∑ k ∈ Finset.range 25, rLogLo (k + 1) * zLo ^ (k + 1) / (k + 1 : ℝ) ≤
        ∑ k ∈ Finset.range 25, Real.log (k + 1 : ℝ) * zLo ^ (k + 1) / (k + 1 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (rLogLo_le_log (by linarith [k.cast_nonneg (α := ℝ)])) (pow_nonneg hzLo_mem.1.le _))
        (by positivity)
    nlinarith [rLogLo_le_log (by norm_num : (1 : ℝ) ≤ 26),
      rLogLo_le_log (by norm_num : (1 : ℝ) ≤ 84 / 5), hphi11_tail_pos, hphi11_hi_cmp.2.2.2.1]
  have hS2_tail : S2 ≤
      (∑ k ∈ Finset.range 25, rLogHi (k + 1) * zHi ^ (k + 1) / (k + 1 : ℝ) ^ 2) +
      (rLogHi 26 / 26) *
        (rLogHi (135 / 8) - ∑ k ∈ Finset.range 25, zHi ^ (k + 1) / (k + 1 : ℝ)) := by
    rw [← hS2_sum.sum_add_tsum_nat_add 25] at hS2_le
    have hP1s := (Real.summable_polylog_term 1
      (by rw [abs_of_pos hzHi_mem.1]; exact hzHi_mem.2)).congr fun n ↦ by rw [Real.rpow_one]
    have htail1 := polylog_one_tail_eq hzHi_mem hP1Hi
    have htail_le : (∑' k : ℕ, Real.log ((k + 25 : ℕ) + 1 : ℝ) * zHi ^ ((k + 25) + 1) /
          ((k + 25 : ℕ) + 1 : ℝ) ^ (2 : ℝ)) ≤ (Real.log 26 / 26) *
          (Real.log (135 / 8) - ∑ k ∈ Finset.range 25, zHi ^ (k + 1) / (k + 1 : ℝ)) := by
      rw [htail1, ← tsum_mul_left]
      refine ((summable_nat_add_iff 25).mpr hS2_sum).tsum_le_tsum (fun k ↦ ?_)
        (((summable_nat_add_iff 25).mpr hP1s).mul_left (Real.log 26 / 26))
      simp only [Real.rpow_two]
      have hanti := log_div_self_antitoneOn (a := 26) (b := ((k + 25 : ℕ) + 1 : ℝ))
        (by norm_num) (Set.mem_Ici.mpr (by push_cast; linarith [k.cast_nonneg (α := ℝ)]))
        (by push_cast; linarith [k.cast_nonneg (α := ℝ)])
      rw [show Real.log ((k + 25 : ℕ) + 1 : ℝ) * zHi ^ ((k + 25) + 1) /
          ((k + 25 : ℕ) + 1 : ℝ) ^ 2 = (Real.log ((k + 25 : ℕ) + 1 : ℝ) /
          ((k + 25 : ℕ) + 1 : ℝ)) * (zHi ^ ((k + 25) + 1) / ((k + 25 : ℕ) + 1 : ℝ)) by
        field_simp [show ((k + 25 : ℕ) + 1 : ℝ) ≠ 0 by positivity]]
      exact mul_le_mul_of_nonneg_right hanti
        (div_nonneg (pow_nonneg hzHi_mem.1.le _) (by positivity))
    have hhead_le : ∑ k ∈ Finset.range 25, Real.log (k + 1 : ℝ) * zHi ^ (k + 1) /
          (k + 1 : ℝ) ^ (2 : ℝ) ≤
        ∑ k ∈ Finset.range 25, rLogHi (k + 1) * zHi ^ (k + 1) / (k + 1 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [Real.rpow_two]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (log_le_rLogHi (by linarith [k.cast_nonneg (α := ℝ)])) (pow_nonneg hzHi_mem.1.le _))
          (by positivity)
    have htail_pos :
        0 ≤ Real.log (135 / 8) - ∑ k ∈ Finset.range 25, zHi ^ (k + 1) / (k + 1 : ℝ) := by
      rw [htail1]; exact tsum_nonneg fun k ↦ div_nonneg (pow_nonneg hzHi_mem.1.le _) (by positivity)
    nlinarith [log_le_rLogHi (by norm_num : (1 : ℝ) ≤ 26),
      log_le_rLogHi (by norm_num : (1 : ℝ) ≤ 135 / 8), hphi11_hi_cmp.2.2.2.2,
      div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 26)) (by norm_num : (0 : ℝ) ≤ 26)]
  have hP1_ge : rLogLo (84 / 5) ≤ Real.polylog 1 z := (rLogLo_le_log (by norm_num)).trans
    (hP1Lo ▸ (Real.strictMonoOn_polylog 1).monotoneOn ⟨hzLo_mem.1.le, hzLo_mem.2⟩
      ⟨hz_mem.1.le, hz_mem.2⟩ hzLo_lt.le)
  have hP0_le : Real.polylog 0 z ≤ 127 / 8 := by
    have h1 : Real.polylog 0 zHi = 127 / 8 := by
      rw [Real.polylog_zero_weight_eq (by rw [abs_of_pos hzHi_mem.1]; exact hzHi_mem.2)]
      dsimp only [zHi]; norm_num
    exact h1 ▸ (Real.strictMonoOn_polylog 0).monotoneOn ⟨hz_mem.1.le, hz_mem.2⟩
      ⟨hzHi_mem.1.le, hzHi_mem.2⟩ hz_ltHi.le
  have hS1_nn : 0 ≤ S1 := by linarith [hS1_eq, polylogBetaDeriv_neg 1 hα]
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun n ↦ div_nonneg (mul_nonneg (Real.log_nonneg
    (by linarith [n.cast_nonneg (α := ℝ)])) (pow_nonneg hz_mem.1.le _)) (by positivity)
  dsimp only [zLo] at hS1_tail; dsimp only [zHi] at hS2_tail
  have hleft := mul_le_mul hS1_tail hP1_ge hphi11_hi_cmp.2.2.1.le hS1_nn
  have hright := mul_le_mul hS2_tail hP0_le (Real.polylog_nonneg_of_nonneg 0 hz_mem.1.le)
    (hS2_nn.trans hS2_tail)
  linarith [hphi11_num_gap]

/-! ### Regularity Classification `(a)`--`(d)` and R\'enyi Divergence Singularities -/

private lemma contDiffAt_renyiDensity_of_ne {lam β r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hr : r ∈ Set.Ioo 0 1) (hne1 : r ≠ critR β) (hne2 : r ≠ critR (lam * β)) :
    ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) r :=
  (((contDiffAt_thermoPotential_r hr hne2).sub
    (contDiffAt_const.mul (contDiffAt_thermoPotential_r hr hne1))).div_const (1 - lam)
    ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ renyiDensity_ofReal hlam0 hlam1 β x)

private lemma critR_ne_of_gt_two {b₀ b : ℝ} (hb₀ : 2 < b₀) (hne : b ≠ b₀) :
    critR b₀ ≠ critR b := by
  by_cases hb : 2 < b
  · exact fun h ↦ hne (strictMonoOn_critR.injOn hb₀ hb h).symm
  · push Not at hb; rw [critR_of_le_two hb]; exact (critR_pos hb₀).ne'

private lemma not_contDiffAt_of_lin_comb {f : ℝ → ℝ} {b₀ b₁ b₂ c₀ a c₁ c₂ : ℝ}
    (hb₀ : 2 < b₀) (hb₁ : b₁ ≠ b₀) (hb₂ : b₂ ≠ b₀) (hc₀ : c₀ ≠ 0)
    (heq : ∀ x : ℝ, c₀ * thermoPotential b₀ x =
      a * f x + c₁ * thermoPotential b₁ x + c₂ * thermoPotential b₂ x) :
    ¬ ContDiffAt ℝ ∞ f (critR b₀) := by
  intro hcd; have hr : critR b₀ ∈ Set.Ioo 0 1 := ⟨critR_pos hb₀, critR_lt_one b₀⟩
  have hsum : ContDiffAt ℝ ∞ (fun x ↦
      (a * f x + c₁ * thermoPotential b₁ x + c₂ * thermoPotential b₂ x) / c₀) (critR b₀) :=
    ((((contDiffAt_const (c := a)).mul hcd).add
      ((contDiffAt_const (c := c₁)).mul (contDiffAt_thermoPotential_r hr
        (critR_ne_of_gt_two hb₀ hb₁)))).add
      ((contDiffAt_const (c := c₂)).mul (contDiffAt_thermoPotential_r hr
        (critR_ne_of_gt_two hb₀ hb₂)))).div_const c₀
  exact not_contDiffAt_thermoPotential_critR hb₀ (hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by dsimp only; rw [← heq x, mul_div_cancel_left₀ _ hc₀]))

/-- For every `β : ℝ`, `renyiDensity 0 β` is `C^∞` on `(0, 1)`. -/
theorem contDiffAt_renyiDensity_zero (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ ∞ (renyiDensity 0 β) r :=
  (contDiffAt_thermoPotential_r hr (by rw [critR_of_le_two (by norm_num)]; exact hr.1.ne')
    ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ renyiDensity_zero β x)

/-- Case `(a)`: for `0 < lam ≠ 1`, `β ≤ 2`, and `lam * β ≤ 2`, `renyiDensity` is `C^∞` on
`(0, 1)`. -/
theorem contDiffAt_renyiDensity_case_a {lam β r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : β ≤ 2) (hlβ : lam * β ≤ 2) (hr : r ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) r :=
  contDiffAt_renyiDensity_of_ne hlam0 hlam1 hr
    (by rw [critR_of_le_two hβ]; exact hr.1.ne') (by rw [critR_of_le_two hlβ]; exact hr.1.ne')

/-- Case `(b)`: for `0 < lam ≠ 1`, `β ≤ 2`, and `2 < lam * β`, `renyiDensity` is `C^∞` on
`(0, 1) \ {critR (lam * β)}` and fails to be `C^∞` at `critR (lam * β)`. -/
theorem singularity_renyiDensity_case_b {lam β : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : β ≤ 2) (hlβ : 2 < lam * β) :
    (∀ r ∈ Set.Ioo 0 1 \ {critR (lam * β)},
        ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) r) ∧
      ¬ ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) (critR (lam * β)) :=
  ⟨fun r hr ↦ contDiffAt_renyiDensity_of_ne hlam0 hlam1 hr.1
      (by rw [critR_of_le_two hβ]; exact hr.1.1.ne') hr.2,
    not_contDiffAt_of_lin_comb (b₀ := lam * β) (b₁ := β) (b₂ := β) (c₀ := 1) (a := 1 - lam)
      (c₁ := lam) (c₂ := 0) hlβ (by linarith) (by linarith) one_ne_zero fun x ↦ by
      rw [renyiDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1.symm]; ring⟩

/-- Case `(c)`: for `0 < lam ≠ 1`, `2 < β`, and `lam * β ≤ 2`, `renyiDensity` is `C^∞` on
`(0, 1) \ {critR β}` and fails to be `C^∞` at `critR β`. -/
theorem singularity_renyiDensity_case_c {lam β : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : 2 < β) (hlβ : lam * β ≤ 2) :
    (∀ r ∈ Set.Ioo 0 1 \ {critR β},
        ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) r) ∧
      ¬ ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) (critR β) :=
  ⟨fun r hr ↦ contDiffAt_renyiDensity_of_ne hlam0 hlam1 hr.1 hr.2
      (by rw [critR_of_le_two hlβ]; exact hr.1.1.ne'),
    not_contDiffAt_of_lin_comb (b₀ := β) (b₁ := lam * β) (b₂ := lam * β) (c₀ := lam)
      (a := lam - 1) (c₁ := 1) (c₂ := 0) hβ (by linarith) (by linarith) hlam0.ne' fun x ↦ by
      rw [renyiDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1.symm]; ring⟩

/-- Case `(d)`: for `0 < lam ≠ 1`, `2 < β`, and `2 < lam * β`, the two critical points are
distinct, `renyiDensity` is `C^∞` away from `{critR β, critR (lam * β)}`, and it fails to be
`C^∞` at both points. -/
theorem singularity_renyiDensity_case_d {lam β : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : 2 < β) (hlβ : 2 < lam * β) :
    critR (lam * β) ≠ critR β ∧
      (∀ r ∈ Set.Ioo 0 1 \ {critR β, critR (lam * β)},
        ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) r) ∧
      ¬ ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) (critR β) ∧
      ¬ ContDiffAt ℝ ∞ (renyiDensity (ENNReal.ofReal lam) β) (critR (lam * β)) := by
  have hne : lam * β ≠ β := fun h ↦ hlam1 (mul_right_cancel₀ (by linarith) (by simpa using h))
  refine ⟨secondaryCritR_def lam β ▸ secondaryCritR_ne_critR hlam1 hβ,
    fun r hr ↦ contDiffAt_renyiDensity_of_ne hlam0 hlam1 hr.1 (fun h ↦ hr.2 (Or.inl h))
      (fun h ↦ hr.2 (Or.inr h)),
    not_contDiffAt_of_lin_comb (b₀ := β) (b₁ := lam * β) (b₂ := lam * β) (c₀ := lam)
      (a := lam - 1) (c₁ := 1) (c₂ := 0) hβ hne hne hlam0.ne' fun x ↦ by
      rw [renyiDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1.symm]; ring,
    not_contDiffAt_of_lin_comb (b₀ := lam * β) (b₁ := β) (b₂ := β) (c₀ := 1)
      (a := 1 - lam) (c₁ := lam) (c₂ := 0) hlβ hne.symm hne.symm one_ne_zero fun x ↦ by
      rw [renyiDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1.symm]; ring⟩

/-- For `0 < lam ≠ 1`, `renyiDivDensity` (`Eq. (27)`) is `C^∞` on `(0, 1)` away from the three
critical points `critR β₁`, `critR β₂`, and `critR (lam * β₁ - (lam - 1) * β₂)`. -/
theorem contDiffAt_renyiDivDensity {lam β₁ β₂ r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hr : r ∈ Set.Ioo 0 1 \ {critR β₁, critR β₂, critR (lam * β₁ - (lam - 1) * β₂)}) :
    ContDiffAt ℝ ∞ (renyiDivDensity (ENNReal.ofReal lam) β₁ β₂) r :=
  ((((contDiffAt_thermoPotential_r hr.1 (fun h ↦ hr.2 (Or.inr (Or.inr h)))).sub
    (contDiffAt_const.mul (contDiffAt_thermoPotential_r hr.1
      (fun h ↦ hr.2 (Or.inl h))))).add
    (contDiffAt_const.mul (contDiffAt_thermoPotential_r hr.1
      (fun h ↦ hr.2 (Or.inr (Or.inl h)))))).div_const (lam - 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ renyiDivDensity_ofReal hlam0 hlam1 β₁ β₂ x)

private lemma mix_beta_ne_left {lam β₁ β₂ : ℝ} (hlam1 : lam ≠ 1) (hβ : β₁ ≠ β₂) :
    lam * β₁ - (lam - 1) * β₂ ≠ β₁ := fun h ↦ by
  have h0 : (lam - 1) * (β₁ - β₂) = (lam * β₁ - (lam - 1) * β₂) - β₁ := by ring
  rw [h, sub_self] at h0
  exact (mul_eq_zero.mp h0).elim (fun h1 ↦ hlam1 (sub_eq_zero.mp h1)) (sub_ne_zero.mpr hβ)

private lemma mix_beta_ne_right {lam β₁ β₂ : ℝ} (hlam0 : 0 < lam) (hβ : β₁ ≠ β₂) :
    lam * β₁ - (lam - 1) * β₂ ≠ β₂ := fun h ↦ by
  have h0 : lam * (β₁ - β₂) = (lam * β₁ - (lam - 1) * β₂) - β₂ := by ring
  rw [h, sub_self] at h0
  exact (mul_eq_zero.mp h0).elim hlam0.ne' (sub_ne_zero.mpr hβ)

/-- When `0 < lam ≠ 1`, `β₁ ≠ β₂`, and `2 < β₁`, `renyiDivDensity` fails to be `C^∞` at
`critR β₁`. -/
theorem not_contDiffAt_renyiDivDensity_left {lam β₁ β₂ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : β₁ ≠ β₂) (hβ₁ : 2 < β₁) :
    ¬ ContDiffAt ℝ ∞ (renyiDivDensity (ENNReal.ofReal lam) β₁ β₂) (critR β₁) :=
  not_contDiffAt_of_lin_comb (b₀ := β₁) (b₁ := β₂) (b₂ := lam * β₁ - (lam - 1) * β₂)
    (c₀ := lam) (a := 1 - lam) (c₁ := lam - 1) (c₂ := 1) hβ₁ hβ.symm
    (mix_beta_ne_left hlam1 hβ) hlam0.ne' fun x ↦ by
    rw [renyiDivDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1]; ring

/-- When `0 < lam ≠ 1`, `β₁ ≠ β₂`, and `2 < β₂`, `renyiDivDensity` fails to be `C^∞` at
`critR β₂`. -/
theorem not_contDiffAt_renyiDivDensity_right {lam β₁ β₂ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : β₁ ≠ β₂) (hβ₂ : 2 < β₂) :
    ¬ ContDiffAt ℝ ∞ (renyiDivDensity (ENNReal.ofReal lam) β₁ β₂) (critR β₂) :=
  not_contDiffAt_of_lin_comb (b₀ := β₂) (b₁ := β₁) (b₂ := lam * β₁ - (lam - 1) * β₂)
    (c₀ := lam - 1) (a := lam - 1) (c₁ := lam) (c₂ := -1) hβ₂ hβ
    (mix_beta_ne_right hlam0 hβ) (sub_ne_zero.mpr hlam1) fun x ↦ by
    rw [renyiDivDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1]; ring

/-- When `0 < lam ≠ 1`, `β₁ ≠ β₂`, and `2 < lam * β₁ - (lam - 1) * β₂`, `renyiDivDensity` fails
to be `C^∞` at the secondary critical point `critR (lam * β₁ - (lam - 1) * β₂)`. -/
theorem not_contDiffAt_renyiDivDensity_mix {lam β₁ β₂ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (hβ : β₁ ≠ β₂) (hmix : 2 < lam * β₁ - (lam - 1) * β₂) :
    ¬ ContDiffAt ℝ ∞ (renyiDivDensity (ENNReal.ofReal lam) β₁ β₂)
        (critR (lam * β₁ - (lam - 1) * β₂)) :=
  not_contDiffAt_of_lin_comb (b₀ := lam * β₁ - (lam - 1) * β₂) (b₁ := β₁) (b₂ := β₂)
    (c₀ := 1) (a := lam - 1) (c₁ := lam) (c₂ := 1 - lam) hmix
    (mix_beta_ne_left hlam1 hβ).symm (mix_beta_ne_right hlam0 hβ).symm one_ne_zero fun x ↦ by
    rw [renyiDivDensity_ofReal hlam0 hlam1]; field_simp [sub_ne_zero.mpr hlam1]; ring

/-! ### Second Radial Derivative of `h_1` and Case-2 Disproof of `Eq. (470)` -/

/-- Exact fluid-phase second radial derivative `∂_r^2 h_1(β, r)` for `critR β < r < 1`. -/
theorem hasDerivAt_deriv_renyiDensity_one_fluid {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (deriv (renyiDensity 1 β))
      (deriv (deriv (thermoPotential β)) r -
        β * Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 3 *
          (Real.polylog (β - 3) (Real.exp (-saddleAlpha β r)) *
              (polylogBetaDeriv β (saddleAlpha β r) *
                  Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) -
                polylogBetaDeriv (β - 1) (saddleAlpha β r) *
                  Real.polylog β (Real.exp (-saddleAlpha β r))) +
            polylogBetaDeriv (β - 2) (saddleAlpha β r) *
              (Real.polylog β (Real.exp (-saddleAlpha β r)) *
                  Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
                Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2) -
            Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) *
              (polylogBetaDeriv β (saddleAlpha β r) *
                  Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
                polylogBetaDeriv (β - 1) (saddleAlpha β r) *
                  Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)))) /
          (Real.polylog β (Real.exp (-saddleAlpha β r)) *
              Real.polylog (β - 2) (Real.exp (-saddleAlpha β r)) -
            Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)) ^ 2) ^ 3) r := by
  let α : ℝ := saddleAlpha β r
  have hα : 0 < α := saddleAlpha_pos hr1 hr2
  have hP1 : Real.polylog (β - 1) (Real.exp (-α)) ≠ 0 :=
    (Real.polylog_pos (β - 1) (mem_exp_neg_Ioo hα)).ne'
  have hD_pos := rMap_denom_pos β hα; let d : ℝ := deriv (rMap β) α
  have hd_α := hasDerivAt_saddleAlpha_r hr1 hr2
  have hd_P (s : ℝ) : HasDerivAt (fun x ↦ Real.polylog s (Real.exp (-saddleAlpha β x)))
      (-Real.polylog (s - 1) (Real.exp (-α)) * d⁻¹) r :=
    (hasDerivAt_polylog_exp_neg s hα).comp r hd_α
  have hd_B (s : ℝ) : HasDerivAt (fun x ↦ polylogBetaDeriv s (saddleAlpha β x))
      (-polylogBetaDeriv (s - 1) α * d⁻¹) r :=
    (hasDerivAt_polylogBetaDeriv_alpha s hα).comp r hd_α
  have hd_Q : HasDerivAt (thermoBetaRadDeriv β) _ r :=
    ((((hd_B β).mul (hd_P (β - 2))).sub ((hd_B (β - 1)).mul (hd_P (β - 1)))).div
      (((hd_P β).mul (hd_P (β - 2))).sub ((hd_P (β - 1)).pow 2)) hD_pos.ne').congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx; exact thermoBetaRadDeriv_of_gt hx.1)
  have hd_phi := hasDerivAt_deriv_thermoPotential_r_fluid hr1 hr2; rw [← hd_phi.deriv] at hd_phi
  refine ((hd_phi.sub (hd_Q.const_mul β)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
    exact (hasDerivAt_renyiDensity_one_r_of_ne β
      ⟨(critR_nonneg β).trans_lt hx.1, hx.2⟩ hx.1.ne').deriv)).congr_deriv ?_
  have hd_eq : d = (Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
      Real.polylog (β - 1) (Real.exp (-α)) ^ 2) / Real.polylog (β - 1) (Real.exp (-α)) ^ 2 :=
    (hasDerivAt_rMap_alpha β hα).deriv
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [show β - 1 - 1 = β - 2 by ring, show β - 2 - 1 = β - 3 by ring, hd_eq]
  simp only [Nat.add_one_sub_one, pow_one]
  dsimp only [α] at hP1 hD_pos ⊢; field_simp [hP1, hD_pos.ne']; ring

private lemma tendsto_rpow_nhdsGT_zero_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [Real.zero_rpow hp.ne'] using ((continuous_id.rpow_const (p := p)
    fun _ ↦ Or.inr hp.le).continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_nhdsGT_zero (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r - a) (nhdsWithin a (Set.Ioi a)) (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_sub_right a).tendsto a).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hr : a < _) ↦ sub_pos.mpr hr)

private lemma tendsto_polylog_exp_neg_mul_rpow {s : ℝ} (hs : s < 1) :
    Tendsto (fun α : ℝ ↦ Real.polylog s (Real.exp (-α)) * α ^ (1 - s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (1 - s))) := by
  have hg : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne'
  refine (((Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      simp only [Function.comp_apply, Real.log_exp, neg_neg]
      exact mul_ne_zero hg (Real.rpow_pos_of_pos hα _).ne')).mp
    ((Real.isEquivalent_polylog_nhdsLT_one hs).comp_tendsto tendsto_exp_neg_nhdsGT_zero)).const_mul
    (Real.Gamma (1 - s))).congr' ?_ |> fun h ↦ by simpa only [mul_one] using h
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [Pi.div_apply, Function.comp_apply, Real.log_exp, neg_neg]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hg, div_eq_mul_inv, ← Real.rpow_neg hα.le, neg_sub]

private lemma tendsto_polylogBetaDeriv_mul_self_nhdsGT_zero {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun α : ℝ ↦ polylogBetaDeriv (β - 2) α * α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let eps : ℝ := (β - 2) / 2; have heps0 : 0 < eps := by dsimp only [eps]; linarith
  have hpoly_zero : Tendsto (fun α : ℝ ↦ Real.polylog eps (Real.exp (-α)) * α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine (((tendsto_polylog_exp_neg_mul_rpow (by dsimp [eps]; linarith : eps < 1)).mul
      (tendsto_rpow_nhdsGT_zero_of_pos heps0)).congr' ?_).trans (by rw [mul_zero])
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [mul_assoc, ← Real.rpow_add hα, show 1 - eps + eps = 1 by ring, Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hpoly_zero.const_mul (-eps⁻¹)) (tendsto_const_nhds (x := (0 : ℝ))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hbd : -polylogBetaDeriv (β - 2) α ≤ eps⁻¹ * Real.polylog eps (Real.exp (-α)) := by
      rw [polylogBetaDeriv_def, neg_neg, Real.polylog_def, ← tsum_mul_left]
      refine (summable_polylogBetaDeriv_term (β - 2) hα).tsum_le_tsum (fun n ↦ ?_)
        ((Real.summable_polylog_term eps (by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith)).mul_left eps⁻¹)
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hpow : (n + 1 : ℝ) ^ eps / (n + 1 : ℝ) ^ (β - 2) = ((n + 1 : ℝ) ^ eps)⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
        congr 1; dsimp only [eps]; ring
      calc Real.log (n + 1 : ℝ) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (β - 2)
          ≤ ((n + 1 : ℝ) ^ eps / eps) * (Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ (β - 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (log_nat_add_one_le_rpow_div n heps0) (pow_nonneg (Real.exp_pos _).le _))
              (by positivity)
        _ = eps⁻¹ * ((Real.exp (-α)) ^ (n + 1) / (n + 1 : ℝ) ^ eps) := by
            rw [show ((n + 1 : ℝ) ^ eps / eps) * (Real.exp (-α)) ^ (n + 1) /
                (n + 1 : ℝ) ^ (β - 2) = ((n + 1 : ℝ) ^ eps / (n + 1 : ℝ) ^ (β - 2)) *
                (Real.exp (-α)) ^ (n + 1) / eps by ring, hpow]; ring
    linarith [mul_le_mul_of_nonneg_right hbd hα.le]
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact mul_nonpos_of_nonpos_of_nonneg (polylogBetaDeriv_neg (β - 2) hα).le hα.le

/-- True leading asymptotic of `∂_r^2 h_1(β, r)` as `r → critR β⁺` for `β ∈ (2, 3)`:
`∂_r^2 h_1(β, r) / (r - critR β)^(critExponent β - 1) → -β * critE β * critExponent β * critR'(β)`,
strictly dominating `(r - critR β) ^ critExponent β * log(r - critR β)`. -/
theorem tendsto_deriv_two_renyiDensity_one_div_two_three {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv (deriv (renyiDensity 1 β)) r /
        (r - critR β) ^ (critExponent β - 1))
      (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds (-β * critE β * critExponent β * deriv critR β)) := by
  let ζ₀ : ℝ := (riemannZeta (β : ℂ)).re; let ζ₁ : ℝ := (riemannZeta ((β - 1 : ℝ) : ℂ)).re
  let dz0 : ℝ := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) β
  let dz1 : ℝ := deriv (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) (β - 1)
  have hζ₀ : 0 < ζ₀ := ζre_pos (by linarith); have hζ₁ : 0 < ζ₁ := ζre_pos (by linarith)
  have hB := critB_pos hβ2 hβ3; have hC := critC_pos hβ2 hβ3
  have hgam3 : Real.Gamma (3 - β) = -(β - 2) * Real.Gamma (2 - β) := by
    rw [show 3 - β = (2 - β) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have hgam3_pos : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hgam4 : Real.Gamma (4 - β) = (3 - β) * Real.Gamma (3 - β) := by
    rw [show 4 - β = (3 - β) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hP0 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)
  have hP1 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)
  have hP2 := tendsto_polylog_exp_neg_mul_rpow (by linarith : β - 2 < 1)
  rw [show 1 - (β - 2) = 3 - β by ring] at hP2
  have hP3 := tendsto_polylog_exp_neg_mul_rpow (by linarith : β - 3 < 1)
  rw [show 1 - (β - 3) = 4 - β by ring] at hP3
  have hD_lim : Tendsto (fun α : ℝ ↦
      (Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
        Real.polylog (β - 1) (Real.exp (-α)) ^ 2) * α ^ (3 - β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ζ₀ * Real.Gamma (3 - β))) :=
    (((hP0.mul hP2).sub ((hP1.pow 2).mul
      (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < 3 - β)))).congr fun _ ↦ by ring
      ).trans (by rw [mul_zero, sub_zero])
  have hid0 : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto (fun α : ℝ ↦
      (Real.polylog (β - 3) (Real.exp (-α)) *
          (polylogBetaDeriv β α * Real.polylog (β - 1) (Real.exp (-α)) -
            polylogBetaDeriv (β - 1) α * Real.polylog β (Real.exp (-α))) +
        polylogBetaDeriv (β - 2) α *
          (Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
            Real.polylog (β - 1) (Real.exp (-α)) ^ 2) -
        Real.polylog (β - 2) (Real.exp (-α)) *
          (polylogBetaDeriv β α * Real.polylog (β - 2) (Real.exp (-α)) -
            polylogBetaDeriv (β - 1) α * Real.polylog (β - 1) (Real.exp (-α)))) * α ^ (4 - β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (4 - β) * (dz0 * ζ₁ - dz1 * ζ₀))) := by
    have hB0 := tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β)
    have hB1 := tendsto_polylogBetaDeriv_nhdsGT_zero (by linarith : 1 < β - 1)
    have ht := ((hP3.mul ((hB0.mul hP1).sub (hB1.mul hP0))).add
      ((tendsto_polylogBetaDeriv_mul_self_nhdsGT_zero hβ2 hβ3).mul hD_lim)).sub
      (hP2.mul (((hB0.mul hP2).mul
        (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < β - 2))).sub
        ((hB1.mul hP1).mul hid0)))
    rw [zero_mul, add_zero, mul_zero, mul_zero, sub_self, mul_zero, sub_zero] at ht
    refine ht.congr' (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ ?_)
    have e1 : α * α ^ (3 - β) = α ^ (4 - β) := by
      rw [← Real.rpow_one_add' hα.le (by linarith)]; congr 1; ring
    have e2 : α ^ (3 - β) * α = α ^ (4 - β) := by rw [mul_comm, e1]
    have e3 : α ^ (3 - β) * (α ^ (3 - β) * α ^ (β - 2)) = α ^ (4 - β) := by
      rw [← Real.rpow_add hα, ← Real.rpow_add hα]; congr 1; ring
    linear_combination
      (polylogBetaDeriv (β - 2) α * (Real.polylog β (Real.exp (-α)) *
        Real.polylog (β - 2) (Real.exp (-α)) - Real.polylog (β - 1) (Real.exp (-α)) ^ 2)) * e1 +
      (Real.polylog (β - 2) (Real.exp (-α)) * polylogBetaDeriv (β - 1) α *
        Real.polylog (β - 1) (Real.exp (-α))) * e2 -
      (Real.polylog (β - 2) (Real.exp (-α)) ^ 2 * polylogBetaDeriv β α) * e3
  have hα_lim := tendsto_saddleAlpha_nhdsGT_critR β
  have hterm1 : Tendsto (fun r ↦
      deriv (deriv (thermoPotential β)) r / (r - critR β) ^ (critExponent β - 1))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds 0) := by
    refine (((tendsto_deriv_two_thermoPotential_r_div_two_three hβ2 hβ3).mul
      ((tendsto_sub_nhdsGT_zero (critR β)).mono_right nhdsWithin_le_nhds)).congr' ?_).trans
      (by rw [mul_zero])
    filter_upwards [self_mem_nhdsWithin] with r (hr : critR β < r)
    rw [Real.rpow_sub_one (sub_pos.mpr hr).ne' (critExponent β)]
    field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr hr) _).ne', (sub_pos.mpr hr).ne']
  have hterm2 :=
    ((((tendsto_const_nhds (x := -β)).mul ((hP1.comp hα_lim).pow 3)).mul
      (hnum_lim.comp hα_lim)).div ((hD_lim.comp hα_lim).pow 3)
      (pow_ne_zero 3 (mul_pos hζ₀ hgam3_pos).ne')).mul
      ((tendsto_saddleAlpha_div_rpow hβ2 hβ3).rpow_const (p := 5 - 2 * β) (Or.inl hC.ne'))
  have hlim_eq : 0 + (-β * ζ₁ ^ 3 * (Real.Gamma (4 - β) * (dz0 * ζ₁ - dz1 * ζ₀)) /
      (ζ₀ * Real.Gamma (3 - β)) ^ 3) * critC β ^ (5 - 2 * β) =
      -β * critE β * critExponent β * deriv critR β := by
    have hCB : critC β ^ (5 - 2 * β) = critB β ^ 2 * critC β := by
      rw [critC_def, ← Real.rpow_mul hB.le, ← Real.rpow_natCast (critB β) 2, ← Real.rpow_add hB]
      congr 1; field_simp [show β - 2 ≠ 0 by linarith]; ring
    have hgam_B : ζ₀ * Real.Gamma (3 - β) = (β - 2) * ζ₁ ^ 2 * critB β := by
      rw [hgam3, critB_def]; dsimp only [ζ₀, ζ₁] at hζ₁ ⊢; field_simp [hζ₁.ne']
    have hden3 : (ζ₀ * Real.Gamma (3 - β)) ^ 3 =
        ζ₀ * Real.Gamma (3 - β) * ((β - 2) * ζ₁ ^ 2 * critB β) ^ 2 := by rw [← hgam_B]; ring
    have hcr_d : dz0 * ζ₁ - dz1 * ζ₀ = deriv critR β * ζ₁ ^ 2 := by
      have hd := (hasDerivAt_critR hβ2).deriv
      rw [← (hasDerivAt_re_riemannZeta (by linarith : 1 < β)).deriv,
        ← (hasDerivAt_re_riemannZeta (by linarith : 1 < β - 1)).deriv] at hd
      change deriv critR β = (dz0 * ζ₁ - ζ₀ * dz1) / ζ₁ ^ 2 at hd; rw [hd]; field_simp [hζ₁.ne']
    rw [zero_add, hgam4, hcr_d, hCB, hden3, critE_def, critD_def, critA1_def, critExponent_def]
    dsimp only [ζ₀, ζ₁] at hζ₀ hζ₁ ⊢
    field_simp [hζ₀.ne', hζ₁.ne', hgam3_pos.ne', hB.ne', show β - 2 ≠ 0 by linarith]
  refine ((hterm1.add hterm2).congr' ?_).trans (by rw [hlim_eq])
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
  have hα := saddleAlpha_pos hr.1 hr.2; have hsub := sub_pos.mpr hr.1
  have hα_pow : saddleAlpha β r ^ (4 - β) * saddleAlpha β r ^ (5 - 2 * β) =
      (saddleAlpha β r ^ (3 - β)) ^ 3 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hα.le, ← Real.rpow_add hα]; congr 1; ring
  have hsub_pow : (saddleAlpha β r / (r - critR β) ^ (1 / (β - 2))) ^ (5 - 2 * β) =
      saddleAlpha β r ^ (5 - 2 * β) / (r - critR β) ^ (critExponent β - 1) := by
    rw [Real.div_rpow hα.le (Real.rpow_pos_of_pos hsub _).le, ← Real.rpow_mul hsub.le,
      critExponent_def]
    congr 2; field_simp [show β - 2 ≠ 0 by linarith]; ring
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [(hasDerivAt_deriv_renyiDensity_one_fluid hr.1 hr.2).deriv, hsub_pow, sub_div]
  congr 1
  field_simp [(rMap_denom_pos β hα).ne', (Real.rpow_pos_of_pos hα _).ne',
    (Real.rpow_pos_of_pos hsub _).ne']
  rw [← hα_pow]; ring

/-- At `β = 5 / 2`, `critExponent (5 / 2) = 1`, so `∂_r^2 h_1(5 / 2, r)` has a nonzero negative
jump limit `-(5 / 2) * critE (5 / 2) * deriv critR (5 / 2) < 0` as `r → critR (5 / 2)⁺`. -/
theorem tendsto_deriv_two_renyiDensity_one_five_halves :
    Tendsto (fun r ↦ deriv (deriv (renyiDensity 1 (5 / 2))) r)
      (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2))))
      (nhds (-(5 / 2) * critE (5 / 2) * deriv critR (5 / 2))) ∧
      -(5 / 2 : ℝ) * critE (5 / 2) * deriv critR (5 / 2) < 0 := by
  have hx : critExponent (5 / 2) = 1 := by rw [critExponent_def]; norm_num
  have hlim := tendsto_deriv_two_renyiDensity_one_div_two_three (by norm_num : (2 : ℝ) < 5 / 2)
    (by norm_num)
  rw [hx, sub_self, mul_one] at hlim
  refine ⟨hlim.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
    rw [Real.rpow_zero, div_one]), ?_⟩
  nlinarith [critE_pos (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num),
    deriv_critR_pos (by norm_num : (2 : ℝ) < 5 / 2)]

private lemma tendsto_atBot_of_mul_pos_tendsto_neg {α : Type*} {F : Filter α} {f p : α → ℝ}
    {L : ℝ} (hL : L < 0) (hmul : Tendsto (fun x ↦ f x * p x) F (nhds L))
    (hp0 : Tendsto p F (nhds 0)) (hp_pos : ∀ᶠ x in F, 0 < p x) : Tendsto f F atBot := by
  refine tendsto_neg_atTop_iff.mp ((Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hL) hmul.neg
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Set.Ioi 0) _ hp0 hp_pos))).congr' ?_)
  filter_upwards [hp_pos] with x hx
  dsimp only [Function.comp_apply]; rw [neg_mul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]

/-- For `β ∈ (5 / 2, 3)`, `∂_r^2 h_1(β, r) → -∞` (`atBot`) as `r → critR β⁺`. -/
theorem tendsto_deriv_two_renyiDensity_one_atBot {β : ℝ} (hβ52 : 5 / 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv (deriv (renyiDensity 1 β)) r)
      (nhdsWithin (critR β) (Set.Ioi (critR β))) atBot := by
  have hβ2 : 2 < β := by linarith
  have hL_neg : -β * critE β * critExponent β * deriv critR β < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
      (critE_pos hβ2 hβ3)) (critExponent_def β ▸ div_pos (by linarith) (by linarith)))
      (deriv_critR_pos hβ2)
  refine tendsto_atBot_of_mul_pos_tendsto_neg hL_neg
    ((tendsto_deriv_two_renyiDensity_one_div_two_three hβ2 hβ3).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : critR β < r) ↦ by
        dsimp only [Function.comp_apply]
        rw [div_eq_mul_inv, ← Real.rpow_neg (sub_pos.mpr hr).le, neg_sub]))
    ((tendsto_rpow_nhdsGT_zero_of_pos (by
      rw [critExponent_def, one_sub_div (by linarith : β - 2 ≠ 0)]
      exact div_pos (by linarith) (by linarith))).comp (tendsto_sub_nhdsGT_zero (critR β)))
    (eventually_nhdsWithin_of_forall fun _ (hr : critR β < _) ↦
      Real.rpow_pos_of_pos (sub_pos.mpr hr) _)

/-- Case-2 refutation of `Eq. (470)` (`main.tex:469-473`): for every `β ∈ (2, 3)`, `∂_r^2 h_1(β, r)`
does not satisfy `∂_r^2 h_1 ~ c (r - critR β)^x log(r - critR β)` for any `c : ℝ` or even
`O((r - critR β)^x log(r - critR β))` as `r → critR β⁺`. -/
theorem eq_470_paper_disproof {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    (∀ c : ℝ, ¬ Tendsto (fun r ↦ deriv (deriv (renyiDensity 1 β)) r /
        ((r - critR β) ^ critExponent β * Real.log (r - critR β)))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds c)) ∧
    ¬ ((fun r ↦ deriv (deriv (renyiDensity 1 β)) r) =O[nhdsWithin (critR β) (Set.Ioi (critR β))]
        fun r ↦ (r - critR β) ^ critExponent β * Real.log (r - critR β)) := by
  let F := nhdsWithin (critR β) (Set.Ioi (critR β))
  let L : ℝ := -β * critE β * critExponent β * deriv critR β
  have hL_ne : L ≠ 0 := (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (by linarith) (critE_pos hβ2 hβ3)) (critExponent_def β ▸ div_pos (by linarith)
    (by linarith))) (deriv_critR_pos hβ2)).ne
  have hmain := tendsto_deriv_two_renyiDensity_one_div_two_three hβ2 hβ3
  have hlog0 : Tendsto (fun r ↦ ((r - critR β) ^ critExponent β * Real.log (r - critR β)) /
      (r - critR β) ^ (critExponent β - 1)) F (nhds 0) := by
    have hml : Tendsto (fun t : ℝ ↦ t * Real.log t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine (hml.comp (tendsto_sub_nhdsGT_zero (critR β))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : critR β < r)
    have hsub := sub_pos.mpr hr; dsimp only [Function.comp_apply]
    rw [Real.rpow_sub_one hsub.ne' (critExponent β)]; field_simp [(Real.rpow_pos_of_pos hsub _).ne']
  refine ⟨fun c h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hzero : Tendsto (fun r ↦ deriv (deriv (renyiDensity 1 β)) r /
        (r - critR β) ^ (critExponent β - 1)) F (nhds 0) := by
      refine ((h1.mul hlog0).congr' ?_).trans (by rw [mul_zero])
      filter_upwards [Ioo_mem_nhdsGT (by linarith : critR β < critR β + 1)] with r hr
      have hsub := sub_pos.mpr hr.1
      field_simp [(Real.rpow_pos_of_pos hsub _).ne', (Real.log_neg hsub (by linarith [hr.2])).ne]
    exact hL_ne (tendsto_nhds_unique hmain hzero)
  · have ho : (fun r ↦ (r - critR β) ^ critExponent β * Real.log (r - critR β)) =o[F]
        (fun r ↦ (r - critR β) ^ (critExponent β - 1)) :=
      Asymptotics.isLittleO_of_tendsto' (eventually_nhdsWithin_of_forall fun r (hr : critR β < r)
        hp0 ↦ absurd hp0 (Real.rpow_pos_of_pos (sub_pos.mpr hr) _).ne') hlog0
    exact hL_ne (tendsto_nhds_unique hmain (h2.trans_isLittleO ho).tendsto_div_nhds_zero)

end Papers.arxiv_2307_14472
