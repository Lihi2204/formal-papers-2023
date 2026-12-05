module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2303_09102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# First Variation of Delay Action Functionals and Locally Extremal Equations

First variation formula for first-order single-delay action functionals under simultaneous
horizontal and vertical compactly supported perturbations, equivalence of stationarity with the
Elsgolts, horizontally variational, locally extremal, and global extremal delay equations, split
shift-operator decompositions, classical Euler–Lagrange and Du Bois-Reymond reductions with
non-equivalence witnesses for genuine delay Lagrangians, and equivalence of locally extremal
equations for linearly connected generators.

## Main declarations

- `perturbedDelayAction`, `hasDerivAt_perturbedDelayAction`: perturbed delay action and first
  variation formula with shifted integration by parts.
- `stationary_vertical_iff_elsgolts`, `stationary_horizontal_iff_horizVarDeriv`,
  `stationary_orbit_iff_locallyExtremal`, `stationary_all_iff_globalExtremal`.
- `elsgoltsDeriv_eq_operator_form`, `horizVarDeriv_eq_operator_form`: split shift-operator forms.
- `elsgoltsDeriv_nodelay_eq_neg_eulerLagrange1D`,
  `horizVarDeriv_nodelay_eq_neg_vel_mul_elsgoltsDeriv`, `nonEquivDelayLag`,
  `isNonDegenerateDelayLagrangian_nonEquivDelayLag`, `elsgolts_not_implies_horizVar_delay`,
  `horizVar_not_implies_elsgolts_delay`.
- `locallyExtremalExpr_eq_zero_iff_of_areLinearlyConnectedOn`,
  `isDODESolutionOn_locallyExtremal_iff_of_areLinearlyConnectedOn`.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`): ,
, , , ,
, , ,
, , ,
, , .

## Formalization Notes

None for the results formalized in this module.
-/

public section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2303_09102

/-! ### 1. Smoothness helpers for Lagrangian partial derivatives and total derivatives -/

private lemma contDiff_one_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) :=
  (hu.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 2)).deriv'

private lemma contDiff_one_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v : E) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x v) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_of_eq_fderiv_apply {F L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) (v : LagJet)
    (h : ∀ p, DifferentiableAt ℝ L p → F p = fderiv ℝ L p v) : ContDiff ℝ 1 F := by
  rw [show F = fun p ↦ fderiv ℝ L p v from funext fun p ↦ h p (hL.differentiable (by norm_num) p)]
  exact contDiff_one_fderiv_apply hL v

private lemma contDiff_lagPartialT {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialT L) := contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialT_eq_fderiv

private lemma contDiff_lagPartialU {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialU L) := contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialU_eq_fderiv

private lemma contDiff_lagPartialV {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialV L) := contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialV_eq_fderiv

private lemma contDiff_lagPartialTm {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialTm L) :=
  contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialTm_eq_fderiv

private lemma contDiff_lagPartialUm {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialUm L) :=
  contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialUm_eq_fderiv

private lemma contDiff_lagPartialVm {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (lagPartialVm L) :=
  contDiff_of_eq_fderiv_apply hL _ fun _ ↦ lagPartialVm_eq_fderiv

private lemma lagPartialTm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialTm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialTm_def]
private lemma lagPartialUm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialUm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialUm_def]
private lemma lagPartialVm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialVm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialVm_def]

private def diffIntToLagCLM : DiffIntJet →L[ℝ] LagJet :=
  ContinuousLinearMap.snd ℝ PtJet1 (PtJet1 × PtJet1)

private def diffIntToLagPlusCLM : DiffIntJet →L[ℝ] LagJet :=
  (ContinuousLinearMap.fst ℝ PtJet1 (PtJet1 × PtJet1)).prod
    ((ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp diffIntToLagCLM)

private lemma totalDerivBar_comp_lag {M : LagJet → ℝ} {z : DODEJet}
    (hM : DifferentiableAt ℝ M (dodeToLag z)) :
    totalDerivBar (fun r : DiffIntJet ↦ M (r.2.1, r.2.2)) z = totalDerivLag M (z.2.1, z.2.2) := by
  have harg : diffIntToLagCLM (dodeToDiffInt z) = dodeToLag z := by
    simp [diffIntToLagCLM, dodeToDiffInt_def, dodeToLag_def]
  have hM' : HasFDerivAt M (fderiv ℝ M (dodeToLag z)) (diffIntToLagCLM (dodeToDiffInt z)) := by
    simpa [harg] using hM.hasFDerivAt
  rw [totalDerivBar_def, show (fun r : DiffIntJet ↦ M (r.2.1, r.2.2)) = M ∘ diffIntToLagCLM from
      rfl, (hM'.comp (dodeToDiffInt z) diffIntToLagCLM.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, totalDerivLag_def, dodeToLag_def]
  rfl

private lemma totalDerivBar_comp_lagPlus {M : LagJet → ℝ} {z : DODEJet}
    (hM : DifferentiableAt ℝ M (dodeToLagPlus z)) :
    totalDerivBar (fun r : DiffIntJet ↦ M (r.1, r.2.1)) z = totalDerivLag M (z.1, z.2.1) := by
  have harg : diffIntToLagPlusCLM (dodeToDiffInt z) = dodeToLagPlus z := by
    simp [diffIntToLagPlusCLM, diffIntToLagCLM, dodeToDiffInt_def, dodeToLagPlus_def]
  have hM' : HasFDerivAt M (fderiv ℝ M (dodeToLagPlus z))
      (diffIntToLagPlusCLM (dodeToDiffInt z)) := by simpa [harg] using hM.hasFDerivAt
  rw [totalDerivBar_def,
    show (fun r : DiffIntJet ↦ M (r.1, r.2.1)) = M ∘ diffIntToLagPlusCLM from rfl,
    (hM'.comp (dodeToDiffInt z) diffIntToLagPlusCLM.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, totalDerivLag_def, dodeToLagPlus_def]
  rfl

private lemma continuous_totalDerivBar {I : DiffIntJet → ℝ} (hI : ContDiff ℝ 1 I) :
    Continuous (totalDerivBar I) := by
  have hdt : Continuous (dtTangent1 : PtJet2 → PtJet1) := by
    rw [show dtTangent1 = fun q ↦ (1, q.2.2.1, q.2.2.2) from funext dtTangent1_def]
    exact continuous_const.prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hproj : Continuous dodeToDiffInt := by
    have hp21 : Continuous ptJet2To1 := by
      rw [show ptJet2To1 = fun q ↦ (q.1, q.2.1, q.2.2.1) from funext ptJet2To1_def]
      exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    rw [show dodeToDiffInt = fun z ↦ (ptJet2To1 z.1, ptJet2To1 z.2.1, ptJet2To1 z.2.2) from
      funext dodeToDiffInt_def]
    exact (hp21.comp continuous_fst).prodMk
      ((hp21.comp (continuous_fst.comp continuous_snd)).prodMk
        (hp21.comp (continuous_snd.comp continuous_snd)))
  rw [show totalDerivBar I = fun z ↦
      fderiv ℝ I (dodeToDiffInt z) (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2) from
    funext (totalDerivBar_def I)]
  exact ((hI.continuous_fderiv one_ne_zero).comp hproj).clm_apply
    ((hdt.comp continuous_fst).prodMk
      ((hdt.comp (continuous_fst.comp continuous_snd)).prodMk
        (hdt.comp (continuous_snd.comp continuous_snd))))

/-! ### 2. First variation of delay functionals and stationarity characterizations -/

/-- Perturbed delay action functional `𝓛_ε` under simultaneous horizontal perturbation
`t_ε = t + ε φ(t)` and vertical perturbation `u_ε = u + ε ψ(t)`. -/
noncomputable def perturbedDelayAction (L : LagJet → ℝ) (τ : ℝ) (u φ ψ : ℝ → ℝ)
    (a b ε : ℝ) : ℝ :=
  ∫ s in a..b,
    L ((s + ε * φ s, u s + ε * ψ s, (deriv u s + ε * deriv ψ s) / (1 + ε * deriv φ s)),
      ((s - τ) + ε * φ (s - τ), u (s - τ) + ε * ψ (s - τ),
        (deriv u (s - τ) + ε * deriv ψ (s - τ)) / (1 + ε * deriv φ (s - τ)))) *
      (1 + ε * deriv φ s)

lemma perturbedDelayAction_def (L : LagJet → ℝ) (τ : ℝ) (u φ ψ : ℝ → ℝ) (a b ε : ℝ) :
    perturbedDelayAction L τ u φ ψ a b ε =
      ∫ s in a..b,
        L ((s + ε * φ s, u s + ε * ψ s, (deriv u s + ε * deriv ψ s) / (1 + ε * deriv φ s)),
          ((s - τ) + ε * φ (s - τ), u (s - τ) + ε * ψ (s - τ),
            (deriv u (s - τ) + ε * deriv ψ (s - τ)) / (1 + ε * deriv φ (s - τ)))) *
          (1 + ε * deriv φ s) := by rfl

/-- At `ε = 0`, the perturbed delay action coincides with `delayActionFunctional`. -/
theorem perturbedDelayAction_zero (L : LagJet → ℝ) (τ : ℝ) (u φ ψ : ℝ → ℝ) (a b : ℝ) :
    perturbedDelayAction L τ u φ ψ a b 0 = delayActionFunctional L τ u a b := by
  simp [perturbedDelayAction_def, delayActionFunctional_def, curveLagJet_def, curveJet1_def]

private lemma deriv_eq_zero_of_eq_zero_outside_Ioo {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hzero : ∀ s ∉ Set.Ioo t₁ t₂, f s = 0) :
    ∀ s ∉ Set.Ioo t₁ t₂, deriv f s = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hleft : ∀ x ∈ Set.Iio t₁, deriv f x = 0 := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact hzero y fun hmem ↦ not_lt.mpr (le_of_lt hy) hmem.1
    rw [hev.deriv_eq]; simp
  have hright : ∀ x ∈ Set.Ioi t₂, deriv f x = 0 := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact hzero y fun hmem ↦ not_lt.mpr (le_of_lt hy) hmem.2
    rw [hev.deriv_eq]; simp
  intro s hs
  by_cases hle : s ≤ t₁
  · exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hleft
      (by rw [closure_Iio]; exact hle)
  · push Not at hle
    have hge : t₂ ≤ s := by by_contra hlt; exact hs ⟨hle, not_le.mp hlt⟩
    exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hright
      (by rw [closure_Ioi]; exact hge)

private lemma intervalIntegral_eq_of_eq_zero_outside_Ioo {f : ℝ → ℝ} {a t₁ t₂ b : ℝ}
    (hf : Continuous f) (ha : a ≤ t₁) (hb : t₂ ≤ b)
    (hzero : ∀ s ∉ Set.Ioo t₁ t₂, f s = 0) :
    ∫ s in a..b, f s = ∫ s in t₁..t₂, f s := by
  have h1 : ∫ s in a..t₁, f s = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := t₁) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ha] at hs
    exact hzero s fun hmem ↦ not_lt.mpr hs.2 hmem.1
  have h2 : ∫ s in t₂..b, f s = 0 := by
    rw [← intervalIntegral.integral_zero (a := t₂) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hb] at hs
    exact hzero s fun hmem ↦ not_lt.mpr hs.1 hmem.2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a t₁) (hf.intervalIntegrable (μ := volume) t₁ b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) t₁ t₂) (hf.intervalIntegrable (μ := volume) t₂ b)
  linarith

private lemma continuous_curveLagJet_shift {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ c : ℝ) :
    Continuous (fun t ↦ curveLagJet u τ (t - c)) := by
  have hj1 : Continuous (curveJet1 u) := by
    rw [show curveJet1 u = fun t ↦ (t, u t, deriv u t) from funext (curveJet1_def u)]
    exact continuous_id.prodMk (hu.continuous.prodMk (hu.continuous_deriv one_le_two))
  rw [show (fun t ↦ curveLagJet u τ (t - c)) =
      fun t ↦ (curveJet1 u (t - c), curveJet1 u (t - c - τ)) from
    funext fun t ↦ curveLagJet_def u τ (t - c)]
  exact (hj1.comp (continuous_id.sub continuous_const)).prodMk
    (hj1.comp ((continuous_id.sub continuous_const).sub continuous_const))

private lemma continuous_curveDODEJet {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    Continuous (curveDODEJet u τ) := by
  have hdu := contDiff_one_deriv hu
  have hj2 : Continuous (curveJet2 u) := by
    rw [show curveJet2 u = fun t ↦ (t, u t, deriv u t, deriv (deriv u) t) from
      funext (curveJet2_def u)]
    exact continuous_id.prodMk (hu.continuous.prodMk
      (hdu.continuous.prodMk (hdu.continuous_deriv le_rfl)))
  rw [show curveDODEJet u τ = fun t ↦ (curveJet2 u (t + τ), curveJet2 u t, curveJet2 u (t - τ))
      from funext (curveDODEJet_def u τ)]
  exact (hj2.comp (continuous_id.add continuous_const)).prodMk
    (hj2.prodMk (hj2.comp (continuous_id.sub continuous_const)))

private lemma contDiff_pv_and_ph {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1
      (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) ∧
    ContDiff ℝ 1 (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
        L (r.2.1, r.2.2)) := by
  have hproj1 : ContDiff ℝ 1 (fun r : DiffIntJet ↦ (r.2.1, r.2.2)) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)
  have hproj2 : ContDiff ℝ 1 (fun r : DiffIntJet ↦ (r.1, r.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hPv := ((contDiff_lagPartialV hL).comp hproj1).add ((contDiff_lagPartialVm hL).comp hproj2)
  have hvel : ContDiff ℝ 1 (fun r : DiffIntJet ↦ r.2.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  exact ⟨hPv, (hvel.mul hPv).sub ((hL.of_le one_le_two).comp hproj1)⟩

private lemma continuous_elsgoltsDeriv_curve {L : LagJet → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    Continuous (fun t ↦ elsgoltsDeriv L (curveDODEJet u τ t)) := by
  have heq : (fun t ↦ elsgoltsDeriv L (curveDODEJet u τ t)) = fun t ↦
      lagPartialU L (curveLagJet u τ t) + lagPartialUm L (curveLagJet u τ (t + τ)) -
        totalDerivBar (fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1))
          (curveDODEJet u τ t) := funext fun t ↦ by simp [elsgoltsDeriv_def]
  rw [heq]
  have hlag0 : Continuous (curveLagJet u τ) := by simpa using continuous_curveLagJet_shift hu τ 0
  have hlagp : Continuous (fun t ↦ curveLagJet u τ (t + τ)) := by
    simpa [sub_neg_eq_add] using continuous_curveLagJet_shift hu τ (-τ)
  exact (((contDiff_lagPartialU hL).continuous.comp hlag0).add
    ((contDiff_lagPartialUm hL).continuous.comp hlagp)).sub
      ((continuous_totalDerivBar (contDiff_pv_and_ph hL).1).comp (continuous_curveDODEJet hu τ))

private lemma continuous_horizVarDeriv_curve {L : LagJet → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    Continuous (fun t ↦ horizVarDeriv L (curveDODEJet u τ t)) := by
  have heq : (fun t ↦ horizVarDeriv L (curveDODEJet u τ t)) = fun t ↦
      lagPartialT L (curveLagJet u τ t) + lagPartialTm L (curveLagJet u τ (t + τ)) +
        totalDerivBar (fun r ↦
          r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
            L (r.2.1, r.2.2)) (curveDODEJet u τ t) := funext fun t ↦ by simp [horizVarDeriv_def]
  rw [heq]
  have hlag0 : Continuous (curveLagJet u τ) := by simpa using continuous_curveLagJet_shift hu τ 0
  have hlagp : Continuous (fun t ↦ curveLagJet u τ (t + τ)) := by
    simpa [sub_neg_eq_add] using continuous_curveLagJet_shift hu τ (-τ)
  exact (((contDiff_lagPartialT hL).continuous.comp hlag0).add
    ((contDiff_lagPartialTm hL).continuous.comp hlagp)).add
      ((continuous_totalDerivBar (contDiff_pv_and_ph hL).2).comp (continuous_curveDODEJet hu τ))

private lemma hasDerivAt_perturbedJet1 (u φ ψ : ℝ → ℝ) (r : ℝ) :
    HasDerivAt (fun ε ↦ ((r + ε * φ r, u r + ε * ψ r,
      (deriv u r + ε * deriv ψ r) / (1 + ε * deriv φ r)) : PtJet1))
      (φ r, ψ r, deriv ψ r - deriv u r * deriv φ r) 0 := by
  have hlin : ∀ c m : ℝ, HasDerivAt (fun ε ↦ c + ε * m) m 0 := fun c m ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m).const_add c
  have hnum := hlin (deriv u r) (deriv ψ r)
  exact (hlin r (φ r)).prodMk ((hlin (u r) (ψ r)).prodMk
    ((hnum.div (hlin 1 (deriv φ r)) (by norm_num)).congr_deriv (by simp)))

/-- First variation formula for the delay action functional under simultaneous horizontal
perturbation `φ` and vertical perturbation `ψ` vanishing outside `(t₁, t₂) ⊆ [a, b - τ]`. -/
theorem hasDerivAt_perturbedDelayAction {L : LagJet → ℝ} {τ a t₁ t₂ b : ℝ} {u φ ψ : ℝ → ℝ}
    (hτ : 0 < τ) (ha : a ≤ t₁) (hb : t₂ ≤ b - τ)
    (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hsupp : ∀ s ∉ Set.Ioo t₁ t₂, φ s = 0 ∧ ψ s = 0) :
    HasDerivAt (perturbedDelayAction L τ u φ ψ a b)
      (∫ t in t₁..t₂,
        (φ t * horizVarDeriv L (curveDODEJet u τ t) +
          ψ t * elsgoltsDeriv L (curveDODEJet u τ t))) 0 := by
  let G : ℝ × ℝ → ℝ := fun z ↦
    L ((z.2 + z.1 * φ z.2, u z.2 + z.1 * ψ z.2,
        (deriv u z.2 + z.1 * deriv ψ z.2) / (1 + z.1 * deriv φ z.2)),
      ((z.2 - τ) + z.1 * φ (z.2 - τ), u (z.2 - τ) + z.1 * ψ (z.2 - τ),
        (deriv u (z.2 - τ) + z.1 * deriv ψ (z.2 - τ)) / (1 + z.1 * deriv φ (z.2 - τ)))) *
      (1 + z.1 * deriv φ z.2)
  have hdφ_cd := contDiff_one_deriv hφ
  have hdψ_cd := contDiff_one_deriv hψ
  have hdu_cd := contDiff_one_deriv hu
  have hden0_cd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ 1 + z.1 * deriv φ z.2) :=
    contDiff_const.add (contDiff_fst.mul (hdφ_cd.comp contDiff_snd))
  have hdenm_cd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ 1 + z.1 * deriv φ (z.2 - τ)) :=
    contDiff_const.add (contDiff_fst.mul (hdφ_cd.comp (contDiff_snd.sub contDiff_const)))
  let U : Set (ℝ × ℝ) := {z | 1 + z.1 * deriv φ z.2 ≠ 0 ∧ 1 + z.1 * deriv φ (z.2 - τ) ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne_fun hden0_cd.continuous continuous_const).inter
      (isOpen_ne_fun hdenm_cd.continuous continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Set.uIcc a b ⊆ U := by
    rintro ⟨ε, s⟩ ⟨hε, _⟩; obtain rfl : ε = 0 := hε; simp [U]
  have hG_cd : ContDiffOn ℝ 1 G U := by
    have hq : ∀ c : ℝ, (∀ z ∈ U, 1 + z.1 * deriv φ (z.2 - c) ≠ 0) →
        ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ (((z.2 - c) + z.1 * φ (z.2 - c),
          u (z.2 - c) + z.1 * ψ (z.2 - c),
          (deriv u (z.2 - c) + z.1 * deriv ψ (z.2 - c)) /
            (1 + z.1 * deriv φ (z.2 - c))) : PtJet1)) U := by
      intro c hne
      have hsh : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2 - c) := contDiff_snd.sub contDiff_const
      refine (hsh.add (contDiff_fst.mul ((hφ.of_le one_le_two).comp hsh))).contDiffOn.prodMk
        ((((hu.of_le one_le_two).comp hsh).add
          (contDiff_fst.mul ((hψ.of_le one_le_two).comp hsh))).contDiffOn.prodMk ?_)
      exact ((hdu_cd.comp hsh).add (contDiff_fst.mul (hdψ_cd.comp hsh))).contDiffOn.div
        (contDiff_const.add (contDiff_fst.mul (hdφ_cd.comp hsh))).contDiffOn hne
    have hq1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ ((z.2 + z.1 * φ z.2, u z.2 + z.1 * ψ z.2,
        (deriv u z.2 + z.1 * deriv ψ z.2) / (1 + z.1 * deriv φ z.2)) : PtJet1)) U := by
      simpa using hq 0 (fun z hz ↦ by simpa using hz.1)
    exact ((hL.of_le one_le_two).comp_contDiffOn (hq1.prodMk (hq τ fun z hz ↦ hz.2))).mul
      hden0_cd.contDiffOn
  obtain ⟨-, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hG_cd hsub
  let A : ℝ → ℝ := fun s ↦
    φ s * lagPartialT L (curveLagJet u τ s) + ψ s * lagPartialU L (curveLagJet u τ s) +
      (deriv ψ s - deriv u s * deriv φ s) * lagPartialV L (curveLagJet u τ s) +
      L (curveLagJet u τ s) * deriv φ s
  let B : ℝ → ℝ := fun s ↦
    φ (s - τ) * lagPartialTm L (curveLagJet u τ s) +
      ψ (s - τ) * lagPartialUm L (curveLagJet u τ s) +
      (deriv ψ (s - τ) - deriv u (s - τ) * deriv φ (s - τ)) * lagPartialVm L (curveLagJet u τ s)
  have hpt : ∀ s ∈ Set.uIcc a b, fderiv ℝ G (0, s) (1, 0) = A s + B s := by
    intro s hs
    have hmem : ((0, s) : ℝ × ℝ) ∈ U := hsub ⟨rfl, hs⟩
    have hGdiff : DifferentiableAt ℝ G (0, s) :=
      ((hG_cd (0, s) hmem).differentiableWithinAt one_ne_zero).differentiableAt
        (hU_open.mem_nhds hmem)
    have hslice : HasDerivAt (fun ε : ℝ ↦ G (ε, s)) (fderiv ℝ G (0, s) (1, 0)) (0 : ℝ) := by
      simpa [Function.comp_def] using
        hGdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
    have hL_diff : DifferentiableAt ℝ L (curveLagJet u τ s) := hL.differentiable (by norm_num) _
    have hpt0 : (((s + 0 * φ s, u s + 0 * ψ s,
        (deriv u s + 0 * deriv ψ s) / (1 + 0 * deriv φ s)),
        (s - τ + 0 * φ (s - τ), u (s - τ) + 0 * ψ (s - τ),
        (deriv u (s - τ) + 0 * deriv ψ (s - τ)) / (1 + 0 * deriv φ (s - τ)))) : LagJet) =
        curveLagJet u τ s := by simp [curveLagJet_def, curveJet1_def]
    have hL_d := (hpt0.symm ▸ hL_diff.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_perturbedJet1 u φ ψ s).prodMk (hasDerivAt_perturbedJet1 u φ ψ (s - τ)))
    have hfac_d : HasDerivAt (fun ε ↦ 1 + ε * deriv φ s) (deriv φ s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv φ s)).const_add (1 : ℝ)
    have hG_d : HasDerivAt (fun ε ↦ G (ε, s)) (A s + B s) 0 := by
      refine (hL_d.mul hfac_d).congr_deriv ?_
      rw [Function.comp_apply, hpt0, fderiv_lagJet_eq hL_diff]
      simp only [zero_mul, add_zero, mul_one]; dsimp only [A, B]; ring
    exact hslice.unique hG_d
  have hlag0_c : Continuous (curveLagJet u τ) := by
    simpa using continuous_curveLagJet_shift hu τ 0
  have hA_cont : Continuous A :=
    (((hφ.continuous.mul ((contDiff_lagPartialT hL).continuous.comp hlag0_c)).add
      (hψ.continuous.mul ((contDiff_lagPartialU hL).continuous.comp hlag0_c))).add
      ((hdψ_cd.continuous.sub (hdu_cd.continuous.mul hdφ_cd.continuous)).mul
        ((contDiff_lagPartialV hL).continuous.comp hlag0_c))).add
      ((hL.continuous.comp hlag0_c).mul hdφ_cd.continuous)
  have hB_cont : Continuous B := by
    have hsh : Continuous (fun s : ℝ ↦ s - τ) := continuous_id.sub continuous_const
    exact (((hφ.continuous.comp hsh).mul
      ((contDiff_lagPartialTm hL).continuous.comp hlag0_c)).add
      ((hψ.continuous.comp hsh).mul ((contDiff_lagPartialUm hL).continuous.comp hlag0_c))).add
      (((hdψ_cd.continuous.comp hsh).sub
        ((hdu_cd.continuous.comp hsh).mul (hdφ_cd.continuous.comp hsh))).mul
        ((contDiff_lagPartialVm hL).continuous.comp hlag0_c))
  have hdφ_zero := deriv_eq_zero_of_eq_zero_outside_Ioo hφ (fun s hs ↦ (hsupp s hs).1)
  have hdψ_zero := deriv_eq_zero_of_eq_zero_outside_Ioo hψ (fun s hs ↦ (hsupp s hs).2)
  have hA_int : ∫ s in a..b, A s = ∫ t in t₁..t₂, A t :=
    intervalIntegral_eq_of_eq_zero_outside_Ioo hA_cont ha (by linarith) fun s hs ↦ by
      simp [A, (hsupp s hs).1, (hsupp s hs).2, hdφ_zero s hs, hdψ_zero s hs]
  have hB_int : ∫ s in a..b, B s = ∫ t in t₁..t₂, B (t + τ) := by
    rw [intervalIntegral_eq_of_eq_zero_outside_Ioo (t₁ := t₁ + τ) (t₂ := t₂ + τ) hB_cont
        (by linarith) (by linarith) fun s hs ↦ by
        have hsm : s - τ ∉ Set.Ioo t₁ t₂ :=
          fun hmem ↦ hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        simp [B, (hsupp (s - τ) hsm).1, (hsupp (s - τ) hsm).2, hdφ_zero (s - τ) hsm,
          hdψ_zero (s - τ) hsm],
      ← intervalIntegral.integral_comp_add_right B τ]
  let Pv : DiffIntJet → ℝ := fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)
  let Ph : DiffIntJet → ℝ := fun r ↦ r.2.1.2.2 * Pv r - L (r.2.1, r.2.2)
  have hbd_deriv : ∀ t : ℝ, HasDerivAt
      (fun s ↦ ψ s * Pv (curveDiffIntJet u τ s) - φ s * Ph (curveDiffIntJet u τ s))
      (A t + B (t + τ) -
        (φ t * horizVarDeriv L (curveDODEJet u τ t) +
          ψ t * elsgoltsDeriv L (curveDODEJet u τ t))) t := by
    intro t
    have hu0 : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hu1 : Differentiable ℝ (deriv u) := hdu_cd.differentiable one_ne_zero
    have hPv_d := hasDerivAt_curveDiffIntJet_comp (hu0 (t + τ)) (hu1 (t + τ)) (hu0 t) (hu1 t)
      (hu0 (t - τ)) (hu1 (t - τ)) ((contDiff_pv_and_ph hL).1.differentiable one_ne_zero _)
    have hPh_d := hasDerivAt_curveDiffIntJet_comp (hu0 (t + τ)) (hu1 (t + τ)) (hu0 t) (hu1 t)
      (hu0 (t - τ)) (hu1 (t - τ)) ((contDiff_pv_and_ph hL).2.differentiable one_ne_zero _)
    refine (((hψ.differentiable (by norm_num) t).hasDerivAt.mul hPv_d).sub
      ((hφ.differentiable (by norm_num) t).hasDerivAt.mul hPh_d)).congr_deriv ?_
    simp only [A, B, horizVarDeriv_def, elsgoltsDeriv_def, add_sub_cancel_right,
      dodeToLag_curveDODEJet, dodeToLagPlus_curveDODEJet, curveDiffIntJet_def, curveLagJet_def,
      curveJet1_def]
    ring
  have hcont_rhs : Continuous (fun t ↦ φ t * horizVarDeriv L (curveDODEJet u τ t) +
      ψ t * elsgoltsDeriv L (curveDODEJet u τ t)) :=
    (hφ.continuous.mul (continuous_horizVarDeriv_curve hL hu τ)).add
      (hψ.continuous.mul (continuous_elsgoltsDeriv_curve hL hu τ))
  have hBsh_cont : Continuous (fun t ↦ B (t + τ)) :=
    hB_cont.comp (continuous_id.add continuous_const)
  have hcont_AB : Continuous (fun t ↦ A t + B (t + τ)) := hA_cont.add hBsh_cont
  have hsum_int : ∫ s in a..b, fderiv ℝ G (0, s) (1, 0) =
      ∫ t in t₁..t₂, (φ t * horizVarDeriv L (curveDODEJet u τ t) +
        ψ t * elsgoltsDeriv L (curveDODEJet u τ t)) := by
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hA_cont.intervalIntegrable a b)
        (hB_cont.intervalIntegrable a b), hA_int, hB_int,
      ← intervalIntegral.integral_add (hA_cont.intervalIntegrable t₁ t₂)
        (hBsh_cont.intervalIntegrable t₁ t₂), ← sub_eq_zero,
      ← intervalIntegral.integral_sub (hcont_AB.intervalIntegrable t₁ t₂)
        (hcont_rhs.intervalIntegrable t₁ t₂),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hbd_deriv t)
        ((hcont_AB.sub hcont_rhs).intervalIntegrable t₁ t₂)]
    have h1 : t₁ ∉ Set.Ioo t₁ t₂ := fun hmem ↦ lt_irrefl t₁ hmem.1
    have h2 : t₂ ∉ Set.Ioo t₁ t₂ := fun hmem ↦ lt_irrefl t₂ hmem.2
    simp [(hsupp t₁ h1).1, (hsupp t₁ h1).2, (hsupp t₂ h2).1, (hsupp t₂ h2).2]
  rw [show perturbedDelayAction L τ u φ ψ a b = fun ε ↦ ∫ s in a..b, G (ε, s) from
    funext fun ε ↦ perturbedDelayAction_def L τ u φ ψ a b ε, ← hsum_int]
  exact hderiv

private lemma fundamental_lemma_Ioo {g : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (hg : Continuous g) :
    (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioo c d →
      ∫ t in c..d, χ t * g t = 0) ↔ ∀ t ∈ Set.Ioo c d, g t = 0 := by
  constructor
  · intro hint t₀ ht₀
    have htest : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ Set.Ioo c d → ∫ x, χ x • g x = 0 := by
      intro χ hχ hcs hsub
      have h1 : ∫ x in c..d, χ x • g x = 0 := by simpa [smul_eq_mul] using hint χ hχ hcs hsub
      have h2 := intervalIntegral.abs_integral_eq_abs_integral_uIoc (fun x ↦ χ x • g x)
        (a := c) (b := d) (μ := volume)
      rw [h1, abs_zero, eq_comm, abs_eq_zero, Set.uIoc_of_le (le_of_lt hcd)] at h2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc c d) fun x hx ↦ ?_, h2]
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Ioo_subset_Ioc_self (hsub h)), zero_smul]
    have hae := (isOpen_Ioo : IsOpen (Set.Ioo c d)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.continuousOn.locallyIntegrableOn measurableSet_Ioo) htest
    exact Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
      ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo hg.continuousOn continuousOn_const
      ht₀
  · intro hzero χ _ _ hsub
    rw [← intervalIntegral.integral_zero (a := c) (b := d) (μ := volume)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases ht : t ∈ Set.Ioo c d
    · simp [hzero t ht]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsub h)]

/-- Stationarity of the delay action functional under all smooth compactly supported vertical
perturbations on `(a, b - τ)` is equivalent to solving the Elsgolts equation on `(a, b - τ)`. -/
theorem stationary_vertical_iff_elsgolts {L : LagJet → ℝ} {τ a b : ℝ} {u : ℝ → ℝ}
    (hτ : 0 < τ) (hab : a < b - τ) (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L) :
    (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo a (b - τ) →
      HasDerivAt (perturbedDelayAction L τ u 0 ψ a b) 0 0) ↔
      IsDODESolutionOn (elsgoltsDeriv L) τ (Set.Ioo a (b - τ)) u := by
  rw [isDODESolutionOn_iff, ← fundamental_lemma_Ioo hab (continuous_elsgoltsDeriv_curve hL hu τ)]
  refine forall_congr' fun ψ ↦ forall_congr' fun hψ ↦ forall_congr' fun _ ↦
    forall_congr' fun hsub ↦ ?_
  have hvar := hasDerivAt_perturbedDelayAction hτ le_rfl le_rfl hu hL contDiff_const
    (hψ.of_le (by simp)) fun s hs ↦ ⟨rfl, image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsub h)⟩
  simp only [zero_mul, zero_add] at hvar
  exact ⟨fun h0 ↦ hvar.unique h0, fun hint ↦ by rwa [hint] at hvar⟩

/-- Stationarity of the delay action functional under all smooth compactly supported horizontal
perturbations on `(a, b - τ)` is equivalent to solving the horizontally variational equation on
`(a, b - τ)`. -/
theorem stationary_horizontal_iff_horizVarDeriv {L : LagJet → ℝ} {τ a b : ℝ} {u : ℝ → ℝ}
    (hτ : 0 < τ) (hab : a < b - τ) (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a (b - τ) →
      HasDerivAt (perturbedDelayAction L τ u φ 0 a b) 0 0) ↔
      IsDODESolutionOn (horizVarDeriv L) τ (Set.Ioo a (b - τ)) u := by
  rw [isDODESolutionOn_iff, ← fundamental_lemma_Ioo hab (continuous_horizVarDeriv_curve hL hu τ)]
  refine forall_congr' fun φ ↦ forall_congr' fun hφ ↦ forall_congr' fun _ ↦
    forall_congr' fun hsub ↦ ?_
  have hvar := hasDerivAt_perturbedDelayAction hτ le_rfl le_rfl hu hL
    (hφ.of_le (by simp)) contDiff_const fun s hs ↦
      ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsub h), rfl⟩
  simp only [zero_mul, add_zero] at hvar
  exact ⟨fun h0 ↦ hvar.unique h0, fun hint ↦ by rwa [hint] at hvar⟩

/-- Stationarity of the delay action functional under all smooth compactly supported directional
perturbations `(φ(t) ξ(t, u(t)), φ(t) η(t, u(t)))` along the orbits of a `C²` generator `X` on
`(a, b - τ)` is equivalent to solving the locally extremal equation on `(a, b - τ)`. -/
theorem stationary_orbit_iff_locallyExtremal {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {τ a b : ℝ} {u : ℝ → ℝ}
    (hτ : 0 < τ) (hab : a < b - τ) (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L)
    (hξ : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2)) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a (b - τ) →
      HasDerivAt
        (perturbedDelayAction L τ u (fun t ↦ φ t * xiCoeff X t (u t))
          (fun t ↦ φ t * etaCoeff X t (u t)) a b) 0 0) ↔
      IsDODESolutionOn (locallyExtremalExpr X L) τ (Set.Ioo a (b - τ)) u := by
  have hξu : ContDiff ℝ 2 (fun t ↦ xiCoeff X t (u t)) := hξ.comp (contDiff_id.prodMk hu)
  have hηu : ContDiff ℝ 2 (fun t ↦ etaCoeff X t (u t)) := hη.comp (contDiff_id.prodMk hu)
  have hloc_cont : Continuous (fun t ↦ locallyExtremalExpr X L (curveDODEJet u τ t)) := by
    have heq : (fun t ↦ locallyExtremalExpr X L (curveDODEJet u τ t)) = fun t ↦
        xiCoeff X t (u t) * horizVarDeriv L (curveDODEJet u τ t) +
          etaCoeff X t (u t) * elsgoltsDeriv L (curveDODEJet u τ t) :=
      funext fun t ↦ by simp [locallyExtremalExpr_def, curveDODEJet_def, curveJet2_def]
    rw [heq]
    exact (hξu.continuous.mul (continuous_horizVarDeriv_curve hL hu τ)).add
      (hηu.continuous.mul (continuous_elsgoltsDeriv_curve hL hu τ))
  rw [isDODESolutionOn_iff, ← fundamental_lemma_Ioo hab hloc_cont]
  refine forall_congr' fun φ ↦ forall_congr' fun hφ ↦ forall_congr' fun _ ↦
    forall_congr' fun hsub ↦ ?_
  have hvar := hasDerivAt_perturbedDelayAction (a := a) (b := b) hτ le_rfl le_rfl hu hL
    ((hφ.of_le (by simp)).mul hξu) ((hφ.of_le (by simp)).mul hηu) fun s hs ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsub h)]
  have hint_eq : (∫ t in a..(b - τ),
      (φ t * xiCoeff X t (u t) * horizVarDeriv L (curveDODEJet u τ t) +
        φ t * etaCoeff X t (u t) * elsgoltsDeriv L (curveDODEJet u τ t))) =
      ∫ t in a..(b - τ), φ t * locallyExtremalExpr X L (curveDODEJet u τ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [locallyExtremalExpr_def, curveDODEJet_def, curveJet2_def]; ring
  rw [hint_eq] at hvar
  exact ⟨fun h0 ↦ hvar.unique h0, fun hint ↦ by rwa [hint] at hvar⟩

/-- Stationarity of the delay action functional under all smooth compactly supported simultaneous
perturbations `(φ, ψ)` on `(a, b - τ)` is equivalent to solving the global extremal system on
`(a, b - τ)`. -/
theorem stationary_all_iff_globalExtremal {L : LagJet → ℝ} {τ a b : ℝ} {u : ℝ → ℝ}
    (hτ : 0 < τ) (hab : a < b - τ) (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L) :
    (∀ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a (b - τ) →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo a (b - τ) →
      HasDerivAt (perturbedDelayAction L τ u φ ψ a b) 0 0) ↔
      IsGlobalExtremalSolOn L τ (Set.Ioo a (b - τ)) u := by
  rw [isGlobalExtremalSolOn_iff]
  constructor
  · intro hall
    exact ⟨(stationary_horizontal_iff_horizVarDeriv hτ hab hu hL).mp fun φ hφ hcs hsub ↦
        hall φ 0 hφ hcs hsub contDiff_const HasCompactSupport.zero (by simp),
      (stationary_vertical_iff_elsgolts hτ hab hu hL).mp fun ψ hψ hcs hsub ↦
        hall 0 ψ contDiff_const HasCompactSupport.zero (by simp) hψ hcs hsub⟩
  · rintro ⟨hh, hv⟩ φ ψ hφ _ hsubφ hψ _ hsubψ
    rw [isDODESolutionOn_iff] at hh hv
    have hvar := hasDerivAt_perturbedDelayAction hτ le_rfl le_rfl hu hL
      (hφ.of_le (by simp)) (hψ.of_le (by simp)) fun s hs ↦
        ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsubφ h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsubψ h)⟩
    have hint_zero : ∫ t in a..(b - τ),
        (φ t * horizVarDeriv L (curveDODEJet u τ t) +
          ψ t * elsgoltsDeriv L (curveDODEJet u τ t)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b - τ) (μ := volume)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases ht : t ∈ Set.Ioo a (b - τ)
      · simp [hh t ht, hv t ht]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsubφ h),
          image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsubψ h)]
    rwa [hint_zero] at hvar

/-! ### 3. Operator-form decompositions of the variational derivatives -/

/-- Operator-form identity `δL/δu_{(E)} = (∂L/∂u - D̄(∂L/∂u̇)) + S₊(∂L/∂u⁻ - D̄(∂L/∂u̇⁻))` on
`DODEJet`. -/
theorem elsgoltsDeriv_eq_operator_form {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) (z : DODEJet) :
    elsgoltsDeriv L z =
      (lagPartialU L (dodeToLag z) - totalDerivLag (lagPartialV L) (z.2.1, z.2.2)) +
        (lagPartialUm L (dodeToLagPlus z) - totalDerivLag (lagPartialVm L) (z.1, z.2.1)) := by
  have hV := contDiff_lagPartialV hL
  have hVm := contDiff_lagPartialVm hL
  have h1 : DifferentiableAt ℝ (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2))
      (dodeToDiffInt z) :=
    (hV.differentiable one_ne_zero _).comp (dodeToDiffInt z) diffIntToLagCLM.differentiableAt
  have h2 : DifferentiableAt ℝ (fun r : DiffIntJet ↦ lagPartialVm L (r.1, r.2.1))
      (dodeToDiffInt z) :=
    (hVm.differentiable one_ne_zero _).comp (dodeToDiffInt z) diffIntToLagPlusCLM.differentiableAt
  rw [elsgoltsDeriv_def, totalDerivBar_add h1 h2,
    totalDerivBar_comp_lag (hV.differentiable one_ne_zero _),
    totalDerivBar_comp_lagPlus (hVm.differentiable one_ne_zero _)]
  ring

/-- Operator-form identity
`δL/δt = (∂L/∂t + D̄(u̇ ∂L/∂u̇)) + S₊(∂L/∂t⁻ + D̄(u̇⁻ ∂L/∂u̇⁻)) - D̄(L)` on `DODEJet`. -/
theorem horizVarDeriv_eq_operator_form {L : LagJet → ℝ} (hL : ContDiff ℝ 2 L) (z : DODEJet) :
    horizVarDeriv L z =
      (lagPartialT L (dodeToLag z) +
          totalDerivLag (fun p ↦ p.1.2.2 * lagPartialV L p) (z.2.1, z.2.2)) +
        (lagPartialTm L (dodeToLagPlus z) +
          totalDerivLag (fun p ↦ p.2.2.2 * lagPartialVm L p) (z.1, z.2.1)) -
        totalDerivLag L (z.2.1, z.2.2) := by
  have hM1 : ContDiff ℝ 1 (fun p : LagJet ↦ p.1.2.2 * lagPartialV L p) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).mul (contDiff_lagPartialV hL)
  have hM2 : ContDiff ℝ 1 (fun p : LagJet ↦ p.2.2.2 * lagPartialVm L p) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).mul (contDiff_lagPartialVm hL)
  have hd1 : DifferentiableAt ℝ (fun r : DiffIntJet ↦ r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2))
      (dodeToDiffInt z) :=
    (hM1.differentiable one_ne_zero _).comp (dodeToDiffInt z) diffIntToLagCLM.differentiableAt
  have hd2 : DifferentiableAt ℝ (fun r : DiffIntJet ↦ r.2.1.2.2 * lagPartialVm L (r.1, r.2.1))
      (dodeToDiffInt z) :=
    (hM2.differentiable one_ne_zero _).comp (dodeToDiffInt z) diffIntToLagPlusCLM.differentiableAt
  have hdL : DifferentiableAt ℝ (fun r : DiffIntJet ↦ L (r.2.1, r.2.2)) (dodeToDiffInt z) :=
    (hL.differentiable (by norm_num) _).comp (dodeToDiffInt z) diffIntToLagCLM.differentiableAt
  have hrewrite : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
        L (r.2.1, r.2.2)) =
      fun r : DiffIntJet ↦
        (r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) + r.2.1.2.2 * lagPartialVm L (r.1, r.2.1)) -
          L (r.2.1, r.2.2) := funext fun _ ↦ by ring
  rw [horizVarDeriv_def, hrewrite, totalDerivBar_sub (hd1.fun_add hd2) hdL,
    totalDerivBar_add hd1 hd2,
    totalDerivBar_comp_lag (M := fun p ↦ p.1.2.2 * lagPartialV L p)
      (hM1.differentiable one_ne_zero _),
    totalDerivBar_comp_lagPlus (M := fun p ↦ p.2.2.2 * lagPartialVm L p)
      (hM2.differentiable one_ne_zero _),
    totalDerivBar_comp_lag (hL.differentiable (by norm_num) _)]
  ring

/-! ### 4. Classical reduction, Du Bois-Reymond identity, and delay non-equivalence -/

/-- For a delay-free Lagrangian `L(q, q⁻) = L₀(q)`, the Elsgolts variational derivative along any
`C²` curve coincides up to sign with `TauCeti.eulerLagrange1D`. -/
theorem elsgoltsDeriv_nodelay_eq_neg_eulerLagrange1D {L₀ : PtJet1 → ℝ} (hL₀ : ContDiff ℝ 2 L₀)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    elsgoltsDeriv (fun p ↦ L₀ p.1) (curveDODEJet u τ t) =
      -TauCeti.eulerLagrange1D (fun w : ℝ × ℝ × ℝ ↦ L₀ (w.2.2, w.2.1, w.1)) u t := by
  let L : LagJet → ℝ := fun p ↦ L₀ p.1
  have hL : ContDiff ℝ 2 L := hL₀.comp contDiff_fst
  have hV_diff : DifferentiableAt ℝ (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2))
      (curveDiffIntJet u τ t) := ((contDiff_lagPartialV hL).differentiable one_ne_zero _).comp _
        diffIntToLagCLM.differentiableAt
  have hu0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1 : Differentiable ℝ (deriv u) := (contDiff_one_deriv hu).differentiable one_ne_zero
  have hd_bar := hasDerivAt_curveDiffIntJet_comp (hu0 _) (hu1 _) (hu0 _) (hu1 _) (hu0 _) (hu1 _)
    hV_diff
  have hbar_eq : totalDerivBar (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2))
      (curveDODEJet u τ t) =
      deriv (TauCeti.lagrangianMomentum (fun w : ℝ × ℝ × ℝ ↦ L₀ (w.2.2, w.2.1, w.1)) u) t := by
    have hd_eq : (fun s ↦
        lagPartialV L ((curveDiffIntJet u τ s).2.1, (curveDiffIntJet u τ s).2.2)) =
        TauCeti.lagrangianMomentum (fun w : ℝ × ℝ × ℝ ↦ L₀ (w.2.2, w.2.1, w.1)) u :=
      funext fun s ↦ by
        simp [L, lagPartialV_def, curveDiffIntJet_def, curveJet1_def,
          TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    rw [← hd_eq]; exact hd_bar.deriv.symm
  have hpos : lagPartialU L (dodeToLag (curveDODEJet u τ t)) =
      TauCeti.lagrangianPosDeriv (fun w : ℝ × ℝ × ℝ ↦ L₀ (w.2.2, w.2.1, w.1)) (deriv u t) (u t)
        t := by
    simp [L, lagPartialU_def, dodeToLag_curveDODEJet, curveLagJet_def, curveJet1_def,
      TauCeti.lagrangianPosDeriv_def]
  have hVm0 : (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) =
      fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2) :=
    funext fun _ ↦ by simp [L, lagPartialVm_nodelay]
  rw [elsgoltsDeriv_def, hVm0, lagPartialUm_nodelay, add_zero, hpos, hbar_eq,
    TauCeti.eulerLagrange1D_def]
  ring

/-- Classical Du Bois-Reymond proportionality `δL/δt = -u̇ δL/δu` for delay-free first-order
Lagrangians `L(q, q⁻) = L₀(q)`. -/
theorem horizVarDeriv_nodelay_eq_neg_vel_mul_elsgoltsDeriv {L₀ : PtJet1 → ℝ}
    (hL₀ : ContDiff ℝ 2 L₀) (z : DODEJet) :
    horizVarDeriv (fun p ↦ L₀ p.1) z = -z.2.1.2.2.1 * elsgoltsDeriv (fun p ↦ L₀ p.1) z := by
  let L : LagJet → ℝ := fun p ↦ L₀ p.1
  have hL : ContDiff ℝ 2 L := hL₀.comp contDiff_fst
  have hVm0 : (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) =
      fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2) :=
    funext fun _ ↦ by simp [L, lagPartialVm_nodelay]
  have hvel_d : DifferentiableAt ℝ (fun r : DiffIntJet ↦ r.2.1.2.2) (dodeToDiffInt z) :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).differentiable
      one_ne_zero _
  have hV_diff : DifferentiableAt ℝ (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2))
      (dodeToDiffInt z) := ((contDiff_lagPartialV hL).differentiable one_ne_zero _).comp _
        diffIntToLagCLM.differentiableAt
  have hL_diff : DifferentiableAt ℝ (fun r : DiffIntJet ↦ L (r.2.1, r.2.2)) (dodeToDiffInt z) :=
    (hL.differentiable (by norm_num) _).comp _ diffIntToLagCLM.differentiableAt
  have hprod : totalDerivBar (fun r : DiffIntJet ↦ r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2)) z =
      z.2.1.2.2.2 * lagPartialV L (dodeToLag z) +
        z.2.1.2.2.1 * totalDerivBar (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2)) z := by
    let velCLM : DiffIntJet →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp diffIntToLagCLM))
    rw [totalDerivBar_def, fderiv_fun_mul hvel_d hV_diff, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, show (fun r : DiffIntJet ↦ r.2.1.2.2) = fun r ↦ velCLM r from rfl,
      velCLM.fderiv, ← totalDerivBar_def]
    simp only [velCLM, diffIntToLagCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', dodeToDiffInt_def,
      dodeToLag_def, ptJet2To1_def, dtTangent1_def]
    ring
  have hDL : totalDerivBar (fun r : DiffIntJet ↦ L (r.2.1, r.2.2)) z =
      lagPartialT L (dodeToLag z) + z.2.1.2.2.1 * lagPartialU L (dodeToLag z) +
        z.2.1.2.2.2 * lagPartialV L (dodeToLag z) := by
    rw [totalDerivBar_comp_lag (hL.differentiable (by norm_num) _), totalDerivLag_def,
      ← dodeToLag_def, fderiv_lagJet_eq (hL.differentiable (by norm_num) _)]
    simp only [L, lagPartialTm_nodelay, lagPartialUm_nodelay, lagPartialVm_nodelay,
      dtTangent1_def]
    ring
  have hsub_eq : (fun r : DiffIntJet ↦ r.2.1.2.2 *
      (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) - L (r.2.1, r.2.2)) =
      fun r : DiffIntJet ↦ r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) - L (r.2.1, r.2.2) :=
    funext fun r ↦ by simp [L, lagPartialVm_nodelay]
  rw [horizVarDeriv_def, elsgoltsDeriv_def, hsub_eq, hVm0, lagPartialTm_nodelay,
    lagPartialUm_nodelay, add_zero, add_zero, totalDerivBar_sub (hvel_d.fun_mul hV_diff) hL_diff,
    hprod, hDL]
  ring

/-- Concrete non-degenerate delay Lagrangian `L = u̇ u̇⁻ - u u⁻` separating the Elsgolts and
horizontally variational equations. -/
def nonEquivDelayLag (p : LagJet) : ℝ := p.1.2.2 * p.2.2.2 - p.1.2.1 * p.2.2.1

lemma nonEquivDelayLag_def (p : LagJet) :
    nonEquivDelayLag p = p.1.2.2 * p.2.2.2 - p.1.2.1 * p.2.2.1 := by rfl

private lemma nonEquivDelayLag_partials (p : LagJet) :
    lagPartialT nonEquivDelayLag p = 0 ∧ lagPartialU nonEquivDelayLag p = -p.2.2.1 ∧
    lagPartialV nonEquivDelayLag p = p.2.2.2 ∧ lagPartialTm nonEquivDelayLag p = 0 ∧
    lagPartialUm nonEquivDelayLag p = -p.1.2.1 ∧ lagPartialVm nonEquivDelayLag p = p.1.2.2 :=
  ⟨by simp [lagPartialT_def, nonEquivDelayLag_def],
    by simp [lagPartialU_def, nonEquivDelayLag_def],
    by simp [lagPartialV_def, nonEquivDelayLag_def],
    by simp [lagPartialTm_def, nonEquivDelayLag_def],
    by simp [lagPartialUm_def, nonEquivDelayLag_def],
    by simp [lagPartialVm_def, nonEquivDelayLag_def]⟩

/-- `nonEquivDelayLag` satisfies the genuine single-delay nondegeneracy condition. -/
theorem isNonDegenerateDelayLagrangian_nonEquivDelayLag :
    IsNonDegenerateDelayLagrangian nonEquivDelayLag := by
  rw [isNonDegenerateDelayLagrangian_def]
  let p₀ : LagJet := ((0, 1, 0), (0, 1, 0))
  have hp := nonEquivDelayLag_partials p₀
  exact ⟨⟨p₀, by simp [hp.2.1, hp.2.2.1, p₀]⟩, ⟨p₀, by simp [hp.2.2.2.2.1, hp.2.2.2.2.2, p₀]⟩⟩

private lemma elsgoltsDeriv_nonEquivDelayLag (z : DODEJet) :
    elsgoltsDeriv nonEquivDelayLag z = -(z.2.2.2.1 + z.1.2.1 + z.2.2.2.2.2 + z.1.2.2.2) := by
  have hfun : (fun r : DiffIntJet ↦
      lagPartialV nonEquivDelayLag (r.2.1, r.2.2) +
        lagPartialVm nonEquivDelayLag (r.1, r.2.1)) =
      fun r : DiffIntJet ↦ r.2.2.2.2 + r.1.2.2 := funext fun r ↦ by
    rw [(nonEquivDelayLag_partials _).2.2.1, (nonEquivDelayLag_partials _).2.2.2.2.2]
  let pVel : PtJet1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lclm : DiffIntJet →L[ℝ] ℝ :=
    (pVel.comp ((ContinuousLinearMap.snd ℝ PtJet1 PtJet1).comp diffIntToLagCLM)) +
      (pVel.comp (ContinuousLinearMap.fst ℝ PtJet1 (PtJet1 × PtJet1)))
  rw [elsgoltsDeriv_def, hfun, totalDerivBar_def,
    show (fun r : DiffIntJet ↦ r.2.2.2.2 + r.1.2.2) = fun r ↦ Lclm r from rfl, Lclm.fderiv,
    (nonEquivDelayLag_partials _).2.1, (nonEquivDelayLag_partials _).2.2.2.2.1]
  simp only [Lclm, pVel, diffIntToLagCLM, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', dodeToLag_def,
    dodeToLagPlus_def, ptJet2To1_def, dtTangent1_def]
  ring

private lemma horizVarDeriv_nonEquivDelayLag (z : DODEJet) :
    horizVarDeriv nonEquivDelayLag z =
      z.2.1.2.2.2 * z.1.2.2.1 + z.2.1.2.2.1 * z.1.2.2.2 +
        z.2.1.2.2.1 * z.2.2.2.1 + z.2.1.2.1 * z.2.2.2.2.1 := by
  have hfun : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV nonEquivDelayLag (r.2.1, r.2.2) +
        lagPartialVm nonEquivDelayLag (r.1, r.2.1)) - nonEquivDelayLag (r.2.1, r.2.2)) =
      fun r : DiffIntJet ↦ r.2.1.2.2 * r.1.2.2 + r.2.1.2.1 * r.2.2.2.1 := funext fun r ↦ by
    rw [(nonEquivDelayLag_partials _).2.2.1, (nonEquivDelayLag_partials _).2.2.2.2.2,
      nonEquivDelayLag_def]
    ring
  let pPos : PtJet1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pVel : PtJet1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let vCLM := pVel.comp ((ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp diffIntToLagCLM)
  let vpCLM := pVel.comp (ContinuousLinearMap.fst ℝ PtJet1 (PtJet1 × PtJet1))
  let uCLM := pPos.comp ((ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp diffIntToLagCLM)
  let umCLM := pPos.comp ((ContinuousLinearMap.snd ℝ PtJet1 PtJet1).comp diffIntToLagCLM)
  rw [horizVarDeriv_def, hfun, totalDerivBar_def,
    show (fun r : DiffIntJet ↦ r.2.1.2.2 * r.1.2.2 + r.2.1.2.1 * r.2.2.2.1) =
      fun r ↦ vCLM r * vpCLM r + uCLM r * umCLM r from rfl,
    (nonEquivDelayLag_partials _).1, (nonEquivDelayLag_partials _).2.2.2.1, add_zero,
    fderiv_fun_add (vCLM.differentiableAt.fun_mul vpCLM.differentiableAt)
      (uCLM.differentiableAt.fun_mul umCLM.differentiableAt),
    fderiv_fun_mul vCLM.differentiableAt vpCLM.differentiableAt,
    fderiv_fun_mul uCLM.differentiableAt umCLM.differentiableAt,
    vCLM.fderiv, vpCLM.fderiv, uCLM.fderiv, umCLM.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, vCLM, vpCLM, uCLM, umCLM, pPos, pVel,
    diffIntToLagCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def]
  ring

/-- Non-equivalence of the Elsgolts and horizontally variational equations (forward direction):
for the non-degenerate delay Lagrangian `L = u̇ u̇⁻ - u u⁻` and `τ = π / 2`, `u(t) = cos t` solves
the Elsgolts equation globally yet fails the horizontally variational equation at `t = 0`. -/
theorem elsgolts_not_implies_horizVar_delay :
    ContDiff ℝ ∞ Real.cos ∧
      IsDODESolutionOn (elsgoltsDeriv nonEquivDelayLag) (Real.pi / 2) Set.univ Real.cos ∧
      ¬ IsDODESolutionOn (horizVarDeriv nonEquivDelayLag) (Real.pi / 2) Set.univ Real.cos := by
  have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  have hd2 : deriv (deriv Real.cos) = fun t ↦ -Real.cos t := by
    rw [hd1]; exact funext fun t ↦ (Real.hasDerivAt_sin t).neg.deriv
  refine ⟨Real.contDiff_cos, ?_, ?_⟩
  · rw [isDODESolutionOn_iff]; intro t _
    rw [elsgoltsDeriv_nonEquivDelayLag]; simp only [curveDODEJet_def, curveJet2_def, hd2]; ring
  · rw [isDODESolutionOn_iff]; intro h
    have h0 := h 0 (Set.mem_univ 0)
    rw [horizVarDeriv_nonEquivDelayLag] at h0
    simp only [curveDODEJet_def, curveJet2_def, hd1, zero_add, zero_sub, Real.cos_zero,
      Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg] at h0
    norm_num at h0

/-- Non-equivalence of the Elsgolts and horizontally variational equations (reverse direction):
for the non-degenerate delay Lagrangian `L = u̇ u̇⁻ - u u⁻` and any delay `τ`, the constant curve
`u(t) = 1` solves the horizontally variational equation globally yet fails the Elsgolts
equation. -/
theorem horizVar_not_implies_elsgolts_delay (τ : ℝ) :
    ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) ∧
      IsDODESolutionOn (horizVarDeriv nonEquivDelayLag) τ Set.univ (fun _ ↦ 1) ∧
      ¬ IsDODESolutionOn (elsgoltsDeriv nonEquivDelayLag) τ Set.univ (fun _ ↦ 1) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · rw [isDODESolutionOn_iff]; intro t _
    rw [horizVarDeriv_nonEquivDelayLag]; simp [curveDODEJet_def, curveJet2_def]
  · rw [isDODESolutionOn_iff]; intro h
    have h0 := h 0 (Set.mem_univ 0)
    rw [elsgoltsDeriv_nonEquivDelayLag] at h0
    simp [curveDODEJet_def, curveJet2_def] at h0

/-! ### 5. Equivalence of locally extremal equations for linearly connected symmetries -/

/-- Linearly connected symmetry generators `Y = μ(t, u) X` with `μ ≠ 0` on `Ω` determine the same
locally extremal equation at every jet with base point `(t, u) ∈ Ω`. -/
theorem locallyExtremalExpr_eq_zero_iff_of_areLinearlyConnectedOn {Ω : Set (ℝ × ℝ)}
    {X Y : Manifold.PointVectorField 1} (h : AreLinearlyConnectedOn Ω X Y) (L : LagJet → ℝ)
    {z : DODEJet} (hz : (z.2.1.1, z.2.1.2.1) ∈ Ω) :
    locallyExtremalExpr Y L z = 0 ↔ locallyExtremalExpr X L z = 0 := by
  rw [areLinearlyConnectedOn_def] at h
  rcases h with ⟨μ, hμ_ne, hμ_eq⟩
  have hpt := hμ_eq (z.2.1.1, z.2.1.2.1) hz
  have hfactor : locallyExtremalExpr Y L z = μ z.2.1.1 z.2.1.2.1 * locallyExtremalExpr X L z := by
    rw [locallyExtremalExpr_def, locallyExtremalExpr_def, hpt.1, hpt.2]; ring
  rw [hfactor, mul_eq_zero]
  exact or_iff_right (hμ_ne (z.2.1.1, z.2.1.2.1) hz)

/-- Linearly connected symmetry generators on `Ω` have identical locally extremal solutions among
curves whose graph `(t, u(t))` stays in `Ω` for `t ∈ S`. -/
theorem isDODESolutionOn_locallyExtremal_iff_of_areLinearlyConnectedOn {Ω : Set (ℝ × ℝ)}
    {X Y : Manifold.PointVectorField 1} (h : AreLinearlyConnectedOn Ω X Y) (L : LagJet → ℝ)
    (τ : ℝ) {S : Set ℝ} {u : ℝ → ℝ} (hu : ∀ t ∈ S, (t, u t) ∈ Ω) :
    IsDODESolutionOn (locallyExtremalExpr Y L) τ S u ↔
      IsDODESolutionOn (locallyExtremalExpr X L) τ S u := by
  simp only [isDODESolutionOn_iff]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  have hz : ((curveDODEJet u τ t).2.1.1, (curveDODEJet u τ t).2.1.2.1) ∈ Ω := by
    simpa [curveDODEJet_def, curveJet2_def] using hu t ht
  exact locallyExtremalExpr_eq_zero_iff_of_areLinearlyConnectedOn h L hz

end Papers.arxiv_2303_09102
