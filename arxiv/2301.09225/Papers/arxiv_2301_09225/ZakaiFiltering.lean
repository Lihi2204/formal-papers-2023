module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2301_09225.GirsanovEntropy
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Zakai Filtering SPDE, Proposition 4 Intertwining, and Shifted Itô Calculus

Formalizes Section 5 (Zakai SPDE Eq. (41) and Proposition 4, Eq. (44)) of Max-Olivier
Hongler and Daniele Rinaldo, *Skew-Normal Diffusions* (`arXiv:2301.09225` v4, lines 686–824),
together with time-shifted filtered Brownian Itô calculus, under standard Lean axioms.

## Main declarations

- **1D Itô product rule and Zakai SPDE intertwining (Eqs. (44), (41))**:
  `isItoProcess_mul`, `zakaiLinearOp`, `IsScalarZakaiSolution`, `zakai_intertwining_cmz`,
  `zakai_intertwining_cmz_stopped`, `zakai_stratonovich_to_ito_coeff`, `zakai_stratonovich_to_ito`.
- **Time-shifted Itô calculus**: `shiftedFiltration`, `isFilteredPreBrownianReal_shiftedBrownian`,
  `itoIntegral_shift_indist`, `localItoIntegral_shift_indist`, `isItoProcess_shift`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

/-! ### 1. 1D Itô Product Rule and Zakai SPDE Intertwining (Eqs. (44), (41)) -/

section ItoProductAndZakai

/-- **One-dimensional Itô product rule**: for continuous Itô processes `X` and `Y` driven by the
same filtered Brownian motion `(ℱ, W, P)`, `X * Y` is a continuous Itô process with drift
`X * μ₂ + Y * μ₁ + σ₁ * σ₂` and volatility `X * σ₂ + Y * σ₁`, proved via polarization. -/
theorem isItoProcess_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X μ₁ σ₁ Y μ₂ σ₂ : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : IsItoProcess ℱ W P X μ₁ σ₁) (hY : IsItoProcess ℱ W P Y μ₂ σ₂) :
    IsItoProcess ℱ W P (X * Y) (X * μ₂ + Y * μ₁ + σ₁ * σ₂) (X * σ₂ + Y * σ₁) := by
  have hnegY : IsItoProcess ℱ W P (fun t ω ↦ -1 * Y t ω) (fun t ω ↦ -1 * μ₂ t ω)
      (fun t ω ↦ -1 * σ₂ t ω) := isItoProcess_const_mul hY (-1)
  have hsum := hX.add hY
  have hdiff := hX.add hnegY
  have hsq_cd : ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2) := (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun z : ℝ ↦ z ^ 2) = fun z ↦ 2 * z := funext fun z ↦ by
    simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun z : ℝ ↦ z ^ 2)) = fun _ ↦ (2 : ℝ) := by
    rw [hd1]; ext _; simp
  have h1 := isItoProcess_const_mul (hsum.comp_contDiff hsq_cd) (1 / 4)
  have h2 := isItoProcess_const_mul (hdiff.comp_contDiff hsq_cd) (-(1 / 4))
  have hpol := h1.add h2
  have hproc : (fun t ω ↦ (1 / 4 : ℝ) * (X + Y) t ω ^ 2) +
      (fun t ω ↦ -(1 / 4 : ℝ) * (X + fun t ω ↦ -1 * Y t ω) t ω ^ 2) = X * Y := by
    ext t ω; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hdrift : (fun t ω ↦ (1 / 4 : ℝ) * (deriv (fun z ↦ z ^ 2) ((X + Y) t ω) *
        (μ₁ + μ₂) t ω + (1 / 2) * deriv (deriv (fun z ↦ z ^ 2)) ((X + Y) t ω) *
        (σ₁ + σ₂) t ω ^ 2)) +
      (fun t ω ↦ -(1 / 4 : ℝ) * (deriv (fun z ↦ z ^ 2) ((X + fun t ω ↦ -1 * Y t ω) t ω) *
        (μ₁ + fun t ω ↦ -1 * μ₂ t ω) t ω + (1 / 2) * deriv (deriv (fun z ↦ z ^ 2))
        ((X + fun t ω ↦ -1 * Y t ω) t ω) * (σ₁ + fun t ω ↦ -1 * σ₂ t ω) t ω ^ 2)) =
      X * μ₂ + Y * μ₁ + σ₁ * σ₂ := by
    ext t ω; simp only [Pi.add_apply, Pi.mul_apply, hd2]; simp only [hd1]; ring
  have hvol : (fun t ω ↦ (1 / 4 : ℝ) * (deriv (fun z ↦ z ^ 2) ((X + Y) t ω) * (σ₁ + σ₂) t ω)) +
      (fun t ω ↦ -(1 / 4 : ℝ) * (deriv (fun z ↦ z ^ 2) ((X + fun t ω ↦ -1 * Y t ω) t ω) *
        (σ₁ + fun t ω ↦ -1 * σ₂ t ω) t ω)) = X * σ₂ + Y * σ₁ := by
    ext t ω; simp only [Pi.add_apply, Pi.mul_apply, hd1]; ring
  rwa [hproc, hdrift, hvol] at hpol

/-- Scalar Fokker–Planck linear differential operator
`ℒ u x = -∂_x(f(x) u(x)) + (1/2) ∂_{xx} u(x)` appearing in the scalar Zakai SPDE. -/
@[expose] def zakaiLinearOp (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ f y * u y) x + (1 / 2 : ℝ) * deriv (deriv u) x

/-- Definitional formula for `zakaiLinearOp`. -/
theorem zakaiLinearOp_def (f u : ℝ → ℝ) :
    zakaiLinearOp f u = fun x ↦ -deriv (fun y ↦ f y * u y) x + (1 / 2 : ℝ) * deriv (deriv u) x :=
  rfl

/-- Pointwise evaluation of `zakaiLinearOp`. -/
@[grind =]
theorem zakaiLinearOp_apply (f u : ℝ → ℝ) (x : ℝ) :
    zakaiLinearOp f u x = -deriv (fun y ↦ f y * u y) x + (1 / 2 : ℝ) * deriv (deriv u) x := rfl

/-- **Itô Zakai SPDE solution** for a scalar diffusion with time-dependent drift `f t x`, unit
signal diffusivity, observation gain `ω_obs / σ_obs^2`, and observation process with drift `μZ`
and noise amplitude `σ_obs` driven by `(ℱ, W, P)`. -/
@[expose] def IsScalarZakaiSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ → ℝ)
    (ω_obs σ_obs : ℝ) (μZ : ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  ∀ x : ℝ, IsItoProcess ℱ W P (fun t ω ↦ ψ t x ω)
    (fun t ω ↦ zakaiLinearOp (f (t : ℝ)) (fun y ↦ ψ t y ω) x +
      (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω)
    (fun t ω ↦ (ω_obs * x / σ_obs) * ψ t x ω)

/-- Definitional characterization of `IsScalarZakaiSolution`. -/
theorem isScalarZakaiSolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} {ω_obs σ_obs : ℝ}
    {μZ : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → ℝ → Ω → ℝ} :
    IsScalarZakaiSolution ℱ W P f ω_obs σ_obs μZ ψ ↔
      ∀ x : ℝ, IsItoProcess ℱ W P (fun t ω ↦ ψ t x ω)
        (fun t ω ↦ zakaiLinearOp (f (t : ℝ)) (fun y ↦ ψ t y ω) x +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω)
        (fun t ω ↦ (ω_obs * x / σ_obs) * ψ t x ω) := Iff.rfl

private lemma zakaiLinearOp_mul_eq {H ψ : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (hH_pos : ∀ y, 0 < H y) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    zakaiLinearOp (fun y ↦ deriv (fun z ↦ Real.log (H z)) y) (fun y ↦ H y * ψ y) x =
      -(1 / 2 : ℝ) * deriv (deriv H) x * ψ x + H x * zakaiLinearOp (fun _ ↦ 0) ψ x := by
  have hHd1 : Differentiable ℝ H := hH.differentiable (by decide)
  have hψd1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hHd2 : Differentiable ℝ (deriv H) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hH |>.2.2.differentiable (by decide)
  have hψd2 : Differentiable ℝ (deriv ψ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hψ |>.2.2.differentiable (by decide)
  have hlog_eq : (fun y ↦ deriv (fun z ↦ Real.log (H z)) y * (H y * ψ y)) =
      fun y ↦ deriv H y * ψ y := by
    ext y
    rw [((hHd1 y).hasDerivAt.log (hH_pos y).ne').deriv]
    field_simp [(hH_pos y).ne']
  have hd_prod : deriv (fun y ↦ H y * ψ y) = fun y ↦ deriv H y * ψ y + H y * deriv ψ y :=
    funext fun y ↦ deriv_mul (hHd1 y) (hψd1 y)
  have hd_term1 : deriv (fun y ↦ deriv H y * ψ y) x =
      deriv (deriv H) x * ψ x + deriv H x * deriv ψ x := deriv_mul (hHd2 x) (hψd1 x)
  have hd_term2 : deriv (fun y ↦ H y * deriv ψ y) x =
      deriv H x * deriv ψ x + H x * deriv (deriv ψ) x := deriv_mul (hHd1 x) (hψd2 x)
  have hd2_prod : deriv (deriv (fun y ↦ H y * ψ y)) x =
      deriv (deriv H) x * ψ x + 2 * deriv H x * deriv ψ x + H x * deriv (deriv ψ) x := by
    rw [hd_prod]
    have hf1 : DifferentiableAt ℝ (fun y ↦ deriv H y * ψ y) x := (hHd2 x).mul (hψd1 x)
    have hf2 : DifferentiableAt ℝ (fun y ↦ H y * deriv ψ y) x := (hHd1 x).mul (hψd2 x)
    change deriv ((fun y ↦ deriv H y * ψ y) + (fun y ↦ H y * deriv ψ y)) x = _
    rw [deriv_add hf1 hf2, hd_term1, hd_term2]
    ring
  simp only [zakaiLinearOp_apply, zero_mul, deriv_const', neg_zero, zero_add]
  rw [hlog_eq, hd_term1, hd2_prod]
  ring

private lemma exists_contDiff_one_eqOn_Iic {T T₁ : ℝ} (hT₁ : T₁ < T)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Iio T)) :
    ∃ g_ext : ℝ → ℝ, ContDiff ℝ 1 g_ext ∧
      (∀ t ≤ T₁, g_ext t = g t) ∧ (∀ t ≤ T₁, deriv g_ext t = deriv g t) := by
  let g_ext : ℝ → ℝ := fun t ↦ if t ≤ T₁ then g t else g T₁ + deriv g T₁ * (t - T₁)
  have hdiff_on : ∀ t ≤ T₁, DifferentiableAt ℝ g t := fun t ht ↦
    (hg.differentiableOn (by decide)).differentiableAt (Iio_mem_nhds (ht.trans_lt hT₁))
  have hderiv_contOn : ContinuousOn (deriv g) (Iic T₁) := by
    have hcont : ContinuousOn (derivWithin g (Iio T)) (Iio T) :=
      hg.continuousOn_derivWithin (uniqueDiffOn_Iio T) le_rfl
    refine (hcont.mono (Iic_subset_Iio.mpr hT₁)).congr fun t (ht : t ∈ Iic T₁) ↦ ?_
    exact ((hdiff_on t ht).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Iio T t (ht.trans_lt hT₁))).symm
  have haff_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ g T₁ + deriv g T₁ * (u - T₁)) (deriv g T₁) t := by
    intro t
    have h1 := ((hasDerivAt_id t).sub_const T₁).const_mul (deriv g T₁)
    exact (h1.const_add (g T₁)).congr_deriv (by ring)
  have hg_ext_deriv : ∀ t : ℝ,
      HasDerivAt g_ext (if t ≤ T₁ then deriv g t else deriv g T₁) t := by
    intro t
    rcases lt_trichotomy t T₁ with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
      refine (hdiff_on t hlt.le).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact ite_eq_left_iff.mpr fun h ↦ absurd hu.le h
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hleft : HasDerivWithinAt g_ext (deriv g t) (Iic t) t := by
        refine (hdiff_on t le_rfl).hasDerivAt.hasDerivWithinAt.congr ?_ (by simp [g_ext])
        intro u hu; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
      have hright : HasDerivWithinAt g_ext (deriv g t) (Ici t) t := by
        refine (haff_deriv t).hasDerivWithinAt.congr ?_ (by simp [g_ext])
        intro u (hu : t ≤ u)
        rcases eq_or_lt_of_le hu with rfl | htu
        · simp [g_ext]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd htu h.not_gt
      simpa [hasDerivWithinAt_univ] using hleft.union hright
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt h.not_gt]
      refine (haff_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      exact ite_eq_right_iff.mpr fun h ↦ absurd hu h.not_gt
  have hg_ext_cd : ContDiff ℝ 1 g_ext := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hg_ext_deriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv g_ext = fun t ↦ deriv g (min t T₁) := by
      ext t
      rw [(hg_ext_deriv t).deriv]
      by_cases ht : t ≤ T₁ <;> simp [ht, le_of_not_ge]
    rw [hderiv_eq]
    refine hderiv_contOn.comp_continuous (continuous_id.min continuous_const) fun t ↦ ?_
    exact min_le_right t T₁
  exact ⟨g_ext, hg_ext_cd, fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
    fun t ht ↦ by rw [(hg_ext_deriv t).deriv, ite_eq_left_iff.mpr fun h ↦ absurd ht h]⟩

/-- **Proposition 4 (Eq. (44))**: if `ψ` solves the `f = 0` Itô Zakai
SPDE and `H : ℝ → ℝ → ℝ` is `C^{1,2}`, strictly positive, and solves the backward heat equation
`∂_t H + (1/2) ∂_{xx} H = 0`, then `ψ_hat t x ω := H t x * ψ t x ω` solves the modified Itô Zakai
SPDE with Doob-transformed drift `f_hat t x = ∂_x log H(t, x)`. -/
theorem zakai_intertwining_cmz {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {ω_obs σ_obs : ℝ} {μZ : ℝ≥0 → Ω → ℝ}
    {ψ : ℝ≥0 → ℝ → Ω → ℝ} {H : ℝ → ℝ → ℝ}
    (hψ : IsScalarZakaiSolution ℱ W P (fun _ _ ↦ 0) ω_obs σ_obs μZ ψ)
    (hψ_cd : ∀ (t : ℝ≥0) (ω : Ω), ContDiff ℝ 2 (fun y ↦ ψ t y ω))
    (hHt : ∀ x : ℝ, ContDiff ℝ 1 (fun t ↦ H t x))
    (hHx : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ H t x))
    (hH_pos : ∀ t x : ℝ, 0 < H t x)
    (hH_bhe : ∀ t x : ℝ, backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) H t x = 0) :
    IsScalarZakaiSolution ℱ W P (fun t x ↦ deriv (fun z ↦ Real.log (H t z)) x)
      ω_obs σ_obs μZ (fun t x ω ↦ H (t : ℝ) x * ψ t x ω) := by
  intro x
  have hmul := isItoProcess_det_mul (hψ x) (hHt x)
  have hdrift :
      (fun (t : ℝ≥0) ω ↦ deriv (fun s ↦ H s x) (t : ℝ) * ψ t x ω + H (t : ℝ) x *
        (zakaiLinearOp (fun _ ↦ 0) (fun y ↦ ψ t y ω) x +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω)) =
      (fun (t : ℝ≥0) ω ↦ zakaiLinearOp (fun y ↦ deriv (fun z ↦ Real.log (H (t : ℝ) z)) y)
        (fun y ↦ H (t : ℝ) y * ψ t y ω) x +
        (ω_obs * x / σ_obs ^ 2) * μZ t ω * (H (t : ℝ) x * ψ t x ω)) := by
    ext t ω
    have hbhe := hH_bhe (t : ℝ) x
    simp only [backwardDiffusionOp_apply, zero_mul, add_zero] at hbhe
    have hdt : deriv (fun s ↦ H s x) (t : ℝ) = -(1 / 2 : ℝ) * deriv (deriv (H (t : ℝ))) x :=
      eq_neg_of_add_eq_zero_left hbhe |>.trans (by ring)
    rw [hdt, zakaiLinearOp_mul_eq (hHx (t : ℝ)) (hH_pos (t : ℝ)) (hψ_cd t ω) x]
    ring
  have hvol :
      (fun (t : ℝ≥0) ω ↦ H (t : ℝ) x * ((ω_obs * x / σ_obs) * ψ t x ω)) =
      (fun (t : ℝ≥0) ω ↦ (ω_obs * x / σ_obs) * (H (t : ℝ) x * ψ t x ω)) := by
    ext t ω; ring
  rwa [hdrift, hvol] at hmul

/-- **Stopped Proposition 4 intertwining on `[0, T₁]` (`T₁ < T`)**: handles time-dependent Doob
transforms `H` that are `C^1` in time on `(-∞, T)` (such as `timeVarDoobH` blowing up at `T`). -/
theorem zakai_intertwining_cmz_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {ω_obs σ_obs T : ℝ}
    {T₁ : ℝ≥0} {μZ : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → ℝ → Ω → ℝ} {H : ℝ → ℝ → ℝ}
    (hT₁ : (T₁ : ℝ) < T)
    (hψ : IsScalarZakaiSolution ℱ W P (fun _ _ ↦ 0) ω_obs σ_obs μZ ψ)
    (hψ_cd : ∀ (t : ℝ≥0) (ω : Ω), t ≤ T₁ → ContDiff ℝ 2 (fun y ↦ ψ t y ω))
    (hHt : ∀ x : ℝ, ContDiffOn ℝ 1 (fun t ↦ H t x) (Iio T))
    (hHx : ∀ t : ℝ, t < T → ContDiff ℝ 2 (fun x ↦ H t x))
    (hH_pos : ∀ t x : ℝ, t < T → 0 < H t x)
    (hH_bhe : ∀ t x : ℝ, t < T →
      backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) H t x = 0) :
    ∀ x : ℝ, IsItoProcess ℱ W P
      (stoppedProcess (fun (t : ℝ≥0) ω ↦ H (t : ℝ) x * ψ t x ω) (fun _ ↦ (T₁ : WithTop ℝ≥0)))
      (fun (t : ℝ≥0) ω ↦ if t ≤ T₁ then
          zakaiLinearOp (fun y ↦ deriv (fun z ↦ Real.log (H (t : ℝ) z)) y)
            (fun y ↦ H (t : ℝ) y * ψ t y ω) x +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * (H (t : ℝ) x * ψ t x ω)
        else 0)
      (fun (t : ℝ≥0) ω ↦ if t ≤ T₁ then (ω_obs * x / σ_obs) * (H (t : ℝ) x * ψ t x ω) else 0) := by
  intro x
  obtain ⟨g_ext, hg_cd, hg_eq, hg_deriv⟩ := exists_contDiff_one_eqOn_Iic hT₁ (hHt x)
  have hmul := (isItoProcess_det_mul (hψ x) hg_cd).stoppedProcess (isStoppingTime_const ℱ T₁)
  have hproc : stoppedProcess (fun (t : ℝ≥0) ω ↦ g_ext (t : ℝ) * ψ t x ω)
        (fun _ ↦ (T₁ : WithTop ℝ≥0)) =
      stoppedProcess (fun (t : ℝ≥0) ω ↦ H (t : ℝ) x * ψ t x ω)
        (fun _ ↦ (T₁ : WithTop ℝ≥0)) := by
    ext t ω
    simp only [stoppedProcess]
    cases le_total t T₁ with
    | inl ht =>
      have hmin : min (t : WithTop ℝ≥0) (T₁ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) :=
        min_eq_left (WithTop.coe_le_coe.mpr ht)
      rw [hmin]; change g_ext (t : ℝ) * ψ t x ω = H (t : ℝ) x * ψ t x ω
      rw [hg_eq _ (NNReal.coe_le_coe.mpr ht)]
    | inr ht =>
      have hmin : min (t : WithTop ℝ≥0) (T₁ : WithTop ℝ≥0) = (T₁ : WithTop ℝ≥0) :=
        min_eq_right (WithTop.coe_le_coe.mpr ht)
      rw [hmin]; change g_ext (T₁ : ℝ) * ψ T₁ x ω = H (T₁ : ℝ) x * ψ T₁ x ω
      rw [hg_eq _ le_rfl]
  have hdrift :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₁ : WithTop ℝ≥0) then
          deriv g_ext (t : ℝ) * ψ t x ω + g_ext (t : ℝ) *
            (zakaiLinearOp (fun _ ↦ 0) (fun y ↦ ψ t y ω) x +
              (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω)
        else 0) =
      (fun (t : ℝ≥0) ω ↦ if t ≤ T₁ then
          zakaiLinearOp (fun y ↦ deriv (fun z ↦ Real.log (H (t : ℝ) z)) y)
            (fun y ↦ H (t : ℝ) y * ψ t y ω) x +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * (H (t : ℝ) x * ψ t x ω)
        else 0) := by
    ext t ω
    simp only [WithTop.coe_le_coe]
    split_ifs with ht
    · have ht_lt : (t : ℝ) < T := (NNReal.coe_le_coe.mpr ht).trans_lt hT₁
      rw [hg_eq _ (NNReal.coe_le_coe.mpr ht), hg_deriv _ (NNReal.coe_le_coe.mpr ht)]
      have hbhe := hH_bhe (t : ℝ) x ht_lt
      simp only [backwardDiffusionOp_apply, zero_mul, add_zero] at hbhe
      have hdt : deriv (fun s ↦ H s x) (t : ℝ) = -(1 / 2 : ℝ) * deriv (deriv (H (t : ℝ))) x :=
        eq_neg_of_add_eq_zero_left hbhe |>.trans (by ring)
      rw [hdt, zakaiLinearOp_mul_eq (hHx (t : ℝ) ht_lt) (fun y ↦ hH_pos (t : ℝ) y ht_lt)
        (hψ_cd t ω ht) x]
      ring
    · rfl
  have hvol :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₁ : WithTop ℝ≥0) then
          g_ext (t : ℝ) * ((ω_obs * x / σ_obs) * ψ t x ω) else 0) =
      (fun (t : ℝ≥0) ω ↦ if t ≤ T₁ then (ω_obs * x / σ_obs) * (H (t : ℝ) x * ψ t x ω) else 0) := by
    ext t ω
    simp only [WithTop.coe_le_coe]
    split_ifs with ht
    · rw [hg_eq _ (NNReal.coe_le_coe.mpr ht)]; ring
    · rfl
  rwa [hproc, hdrift, hvol] at hmul

/-- **Stratonovich-to-Itô Zakai quadratic-potential cancellation**: under the Stratonovich-to-Itô
quadratic-variation correction `+(1/2) * (ω_obs * x / σ_obs^2)^2 * σ_obs^2 * ψ =
+(ω_obs^2 * x^2 / (2 * σ_obs^2)) * ψ`, the Stratonovich Zakai equation containing
`-(ω_obs^2 * x^2 / (2 * σ_obs^2)) * ψ dt` converts directly to the standard Itô Zakai equation
`IsScalarZakaiSolution` without that quadratic potential term (exposing the swapped Itô/Stratonovich
signs in v4 Eq. (41), lines 741–742). -/
theorem zakai_stratonovich_to_ito_coeff {ω_obs σ_obs x v : ℝ} (hσ : σ_obs ≠ 0) :
    (1 / 2 : ℝ) * (ω_obs * x / σ_obs ^ 2) ^ 2 * σ_obs ^ 2 * v =
      (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * v := by
  field_simp [hσ]

/-- Adding the Stratonovich-to-Itô correction `(1/2) * (ω_obs * x / σ_obs^2)^2 * σ_obs^2 * ψ`
to the Stratonovich Zakai SPDE with quadratic potential `-(ω_obs^2 * x^2 / (2 * σ_obs^2)) * ψ dt`
yields an exact Itô Zakai SPDE solution `IsScalarZakaiSolution`. -/
theorem zakai_stratonovich_to_ito {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} {ω_obs σ_obs : ℝ}
    {μZ : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → ℝ → Ω → ℝ} (hσ : σ_obs ≠ 0)
    (h_strat : ∀ x : ℝ, IsItoProcess ℱ W P (fun (t : ℝ≥0) ω ↦ ψ t x ω)
      (fun (t : ℝ≥0) ω ↦ (zakaiLinearOp (f (t : ℝ)) (fun y ↦ ψ t y ω) x -
          (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * ψ t x ω +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω) +
        (1 / 2 : ℝ) * (ω_obs * x / σ_obs ^ 2) ^ 2 * σ_obs ^ 2 * ψ t x ω)
      (fun (t : ℝ≥0) ω ↦ (ω_obs * x / σ_obs) * ψ t x ω)) :
    IsScalarZakaiSolution ℱ W P f ω_obs σ_obs μZ ψ := by
  intro x
  have hdrift :
      (fun (t : ℝ≥0) ω ↦ (zakaiLinearOp (f (t : ℝ)) (fun y ↦ ψ t y ω) x -
          (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * ψ t x ω +
          (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω) +
        (1 / 2 : ℝ) * (ω_obs * x / σ_obs ^ 2) ^ 2 * σ_obs ^ 2 * ψ t x ω) =
      (fun (t : ℝ≥0) ω ↦ zakaiLinearOp (f (t : ℝ)) (fun y ↦ ψ t y ω) x +
        (ω_obs * x / σ_obs ^ 2) * μZ t ω * ψ t x ω) := by
    ext t ω; rw [zakai_stratonovich_to_ito_coeff hσ]; ring
  simpa only [hdrift] using h_strat x

end ItoProductAndZakai

/-! ### 2. Time-Shifted Filtered Brownian Itô Calculus -/

section ShiftedIto

/-- Time-shifted filtration `(shiftedFiltration ℱ t₀) s = ℱ (s + t₀)`. -/
@[expose] def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (t₀ : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq s := ℱ (s + t₀)
  mono' _ _ h := ℱ.mono (add_le_add h le_rfl)
  le' s := ℱ.le (s + t₀)

/-- Level-`s` σ-algebra of `shiftedFiltration ℱ t₀` equals `ℱ (s + t₀)`. -/
@[simp]
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (t₀ s : ℝ≥0) : (shiftedFiltration ℱ t₀) s = ℱ (s + t₀) := rfl

private lemma shiftedBrownian_ae_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun s ↦ shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω) := by
  filter_upwards [hc] with ω hω
  have hsub : (fun s ↦ shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω) =
      fun s ↦ W (s + t₀) ω - W t₀ ω := funext fun s ↦ shiftedBrownian_const W t₀ s ω
  rw [hsub]
  exact (hω.comp ((continuous_id : Continuous fun s : ℝ≥0 ↦ s).add continuous_const)).sub
    continuous_const

/-- The deterministically shifted Brownian motion `s ↦ W (s + t₀) - W t₀` is a filtered
pre-Brownian motion with respect to `shiftedFiltration ℱ t₀`. -/
theorem isFilteredPreBrownianReal_shiftedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (t₀ : ℝ≥0) :
    IsFilteredPreBrownianReal (shiftedFiltration ℱ t₀)
      (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P := by
  refine Adapted.isFilteredPreBrownianReal ?_ ?_ ?_ ?_
  · intro s
    rw [shiftedFiltration_apply]
    have h1 := hW.adapted (s + t₀)
    have h2 : Measurable[ℱ (s + t₀)] (W t₀) :=
      (hW.adapted t₀).mono (ℱ.mono (le_add_self : t₀ ≤ s + t₀)) le_rfl
    have hsub : shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s = W (s + t₀) - W t₀ :=
      funext fun ω ↦ shiftedBrownian_const W t₀ s ω
    rw [hsub]
    exact h1.sub h2
  · exact ae_of_all P fun ω ↦ shiftedBrownian_zero W _ ω
  · intro s t hst
    have hsub : shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) t -
        shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s = W (t + t₀) - W (s + t₀) := by
      ext ω; rw [Pi.sub_apply, Pi.sub_apply, shiftedBrownian_const, shiftedBrownian_const]; ring
    rw [hsub]
    have hvar : nndist ((t + t₀ : ℝ≥0) : ℝ) ((s + t₀ : ℝ≥0) : ℝ) = t - s := by
      ext
      rw [Real.nndist_eq', NNReal.coe_sub hst]
      push_cast
      have hsub_le : ((s : ℝ) + (t₀ : ℝ)) - ((t : ℝ) + (t₀ : ℝ)) ≤ 0 := by
        linarith [NNReal.coe_le_coe.mpr hst]
      rw [abs_of_nonpos hsub_le]
      ring
    have hlaw := hW.hasLaw_sub (t + t₀) (s + t₀)
    convert hlaw using 2
    exact hvar.symm
  · intro s t hst
    have hsub : shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) t -
        shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s = W (t + t₀) - W (s + t₀) := by
      ext ω; rw [Pi.sub_apply, Pi.sub_apply, shiftedBrownian_const, shiftedBrownian_const]; ring
    rw [hsub, shiftedFiltration_apply]
    exact hW.indep_sub (add_le_add hst le_rfl)

private lemma isProbabilityMeasure_of_isFilteredPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) : IsProbabilityMeasure P :=
  (hW.hasLaw_sub 0 0).isProbabilityMeasure

private lemma measurable_shiftMap_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ≥0) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) (shiftedFiltration ℱ t₀).predictable ℱ.predictable
      (fun p : ℝ≥0 × Ω ↦ (p.1 + t₀, p.2)) := by
  rw [ℱ.predictable_eq_generateFrom_elementarySets]
  refine @measurable_generateFrom (ℝ≥0 × Ω) (ℝ≥0 × Ω) (shiftedFiltration ℱ t₀).predictable _ _
      fun u hu ↦ ?_
  rcases ℱ.mem_elementarySets_iff.mp hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · have hbot : (⊥ : ℝ≥0) = 0 := rfl
    rw [hbot]
    by_cases ht0 : t₀ = 0
    · subst ht0
      have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 + 0, p.2)) ⁻¹' ({(0 : ℝ≥0)} ×ˢ A) =
          {(0 : ℝ≥0)} ×ˢ A := by ext ⟨r, ω⟩; simp
      rw [hpre]
      have hA' : MeasurableSet[(shiftedFiltration ℱ 0) ⊥] A := by
        change MeasurableSet[(shiftedFiltration ℱ 0) 0] A
        rw [shiftedFiltration_apply, zero_add]
        exact hA
      exact (shiftedFiltration ℱ 0).measurableSet_predictable_of_mem_elementarySets
        ((shiftedFiltration ℱ 0).singleton_bot_prod_mem_elementarySets hA')
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 + t₀, p.2)) ⁻¹' ({(0 : ℝ≥0)} ×ˢ A) = ∅ := by
        ext ⟨r, ω⟩; simp [ht0]
      rw [hpre]
      exact @MeasurableSet.empty _ (shiftedFiltration ℱ t₀).predictable
  · by_cases htt0 : t < t₀
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 + t₀, p.2)) ⁻¹' (Ioc s t ×ˢ A) = ∅ := by
        ext ⟨r, ω⟩
        simp only [mem_preimage, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd (le_trans le_add_self h.2) htt0.not_ge
      rw [hpre]; exact @MeasurableSet.empty _ (shiftedFiltration ℱ t₀).predictable
    · have ht0t : t₀ ≤ t := le_of_not_gt htt0
      by_cases hst0 : s < t₀
      · have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 + t₀, p.2)) ⁻¹' (Ioc s t ×ˢ A) =
            ({(0 : ℝ≥0)} ×ˢ A) ∪ (Ioc 0 (t - t₀) ×ˢ A) := by
          ext ⟨r, ω⟩
          simp only [mem_preimage, mem_prod, mem_Ioc, mem_union, mem_singleton_iff]
          have h2 : r + t₀ ≤ t ↔ r ≤ t - t₀ := by
            rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub ht0t]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          constructor
          · rintro ⟨⟨_, hr2⟩, hω⟩
            rcases eq_or_lt_of_le (bot_le : 0 ≤ r) with rfl | hrpos
            · exact Or.inl ⟨rfl, hω⟩
            · exact Or.inr ⟨⟨hrpos, h2.mp hr2⟩, hω⟩
          · rintro (⟨rfl, hω⟩ | ⟨⟨_, hr2⟩, hω⟩)
            · exact ⟨⟨by simpa using hst0, by simpa using ht0t⟩, hω⟩
            · exact ⟨⟨hst0.trans_le le_add_self, h2.mpr hr2⟩, hω⟩
        rw [hpre]
        have hA0 : MeasurableSet[(shiftedFiltration ℱ t₀) 0] A :=
          ℱ.mono (by simpa using hst0.le) A hA
        exact ((shiftedFiltration ℱ t₀).measurableSet_predictable_of_mem_elementarySets
          ((shiftedFiltration ℱ t₀).singleton_bot_prod_mem_elementarySets hA0)).union
          ((shiftedFiltration ℱ t₀).measurableSet_predictable_of_mem_elementarySets
            ((shiftedFiltration ℱ t₀).Ioc_prod_mem_elementarySets 0 (t - t₀) hA0))
      · have ht0s : t₀ ≤ s := le_of_not_gt hst0
        have hpre : (fun p : ℝ≥0 × Ω ↦ (p.1 + t₀, p.2)) ⁻¹' (Ioc s t ×ˢ A) =
            Ioc (s - t₀) (t - t₀) ×ˢ A := by
          ext ⟨r, ω⟩
          simp only [mem_preimage, mem_prod, mem_Ioc]
          have h1 : s < r + t₀ ↔ s - t₀ < r := by
            rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_sub ht0s]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          have h2 : r + t₀ ≤ t ↔ r ≤ t - t₀ := by
            rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub ht0t]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          exact ⟨fun ⟨⟨a1, a2⟩, hω⟩ ↦ ⟨⟨h1.mp a1, h2.mp a2⟩, hω⟩,
            fun ⟨⟨a1, a2⟩, hω⟩ ↦ ⟨⟨h1.mpr a1, h2.mpr a2⟩, hω⟩⟩
        rw [hpre]
        have hAs : MeasurableSet[(shiftedFiltration ℱ t₀) (s - t₀)] A := by
          rw [shiftedFiltration_apply, tsub_add_cancel_of_le ht0s]; exact hA
        exact (shiftedFiltration ℱ t₀).measurableSet_predictable_of_mem_elementarySets
          ((shiftedFiltration ℱ t₀).Ioc_prod_mem_elementarySets (s - t₀) (t - t₀) hAs)

private lemma isStronglyPredictable_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u) (t₀ : ℝ≥0) :
    IsStronglyPredictable (shiftedFiltration ℱ t₀) (fun s ω ↦ u (s + t₀) ω) :=
  hu.comp_measurable (measurable_shiftMap_predictable ℱ t₀)

private lemma comap_volume_restrict_Ioc_eq (T : ℝ≥0) :
    Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ))) =
      nnvolume.restrict (Ioc 0 T) := by
  ext A hA
  have hcoe_meas : MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [Measure.comap_apply _ hcoe_meas.injective hcoe_meas.measurableSet_image' _ hA,
    Measure.restrict_apply (hcoe_meas.measurableSet_image.mpr hA),
    Measure.restrict_apply hA, nnvolume_apply]
  congr 1; ext y
  simp only [mem_image, mem_inter_iff, mem_Ioc]
  constructor
  · rintro ⟨⟨r, hrA, rfl⟩, hr0, hrT⟩
    exact ⟨r, ⟨hrA, NNReal.coe_pos.mp hr0, NNReal.coe_le_coe.mp hrT⟩, rfl⟩
  · rintro ⟨r, ⟨hrA, hr0, hrT⟩, rfl⟩
    exact ⟨⟨r, hrA, rfl⟩, NNReal.coe_pos.mpr hr0, NNReal.coe_le_coe.mpr hrT⟩

private lemma map_add_right_nnvolume_Ioc (T t₀ : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map (fun s : ℝ≥0 ↦ s + t₀) =
      nnvolume.restrict (Ioc t₀ (T + t₀)) := by
  ext A hA
  have hmeas_add : Measurable (fun s : ℝ≥0 ↦ s + t₀) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_apply hmeas_add hA, Measure.restrict_apply (hmeas_add hA),
    Measure.restrict_apply hA, nnvolume_apply, nnvolume_apply]
  have him : ((↑) : ℝ≥0 → ℝ) '' ((fun s : ℝ≥0 ↦ s + t₀) ⁻¹' A ∩ Ioc 0 T) =
      (fun y : ℝ ↦ y + (t₀ : ℝ)) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (A ∩ Ioc t₀ (T + t₀))) := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨s, ⟨hsA, hs0, hsT⟩, rfl⟩
      refine ⟨s + t₀, ⟨hsA, lt_add_of_pos_left t₀ hs0, add_le_add hsT le_rfl⟩, by push_cast; rfl⟩
    · rintro ⟨r, ⟨hrA, hrt0, hrT⟩, hyr⟩
      have hy0 : 0 ≤ y := by
        have : (t₀ : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hrt0
        linarith
      let s : ℝ≥0 := ⟨y, hy0⟩
      have hst0 : (s : ℝ) + (t₀ : ℝ) = (r : ℝ) := hyr.symm
      have hsr : s + t₀ = r := by ext; exact hst0
      refine ⟨s, ⟨hsr ▸ hrA, ?_, ?_⟩, rfl⟩
      · exact NNReal.coe_pos.mp (by have := NNReal.coe_lt_coe.mpr hrt0; linarith)
      · exact NNReal.coe_le_coe.mp (by
          have := NNReal.coe_le_coe.mpr hrT
          have hadd : ((T + t₀ : ℝ≥0) : ℝ) = (T : ℝ) + (t₀ : ℝ) := rfl
          linarith)
  rw [him]
  exact (measurePreserving_add_right volume (t₀ : ℝ)).measure_preimage_emb
    (MeasurableEquiv.addRight (t₀ : ℝ)).measurableEmbedding _

private lemma integrableOn_shift_nnvolume {f : ℝ≥0 → ℝ} {T t₀ : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 (T + t₀)) nnvolume) :
    IntegrableOn (fun s ↦ f (s + t₀)) (Ioc 0 T) nnvolume := by
  have hmeas : AEMeasurable (fun s : ℝ≥0 ↦ s + t₀) (nnvolume.restrict (Ioc 0 T)) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hf_sub : IntegrableOn f (Ioc t₀ (T + t₀)) nnvolume :=
    hf.mono_set (Ioc_subset_Ioc_left (bot_le : 0 ≤ t₀))
  rw [IntegrableOn, ← map_add_right_nnvolume_Ioc T t₀] at hf_sub
  exact hf_sub.comp_aemeasurable hmeas

private lemma integral_Ioc_shift_nnvolume {f : ℝ≥0 → ℝ} {T t₀ : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 (T + t₀)) nnvolume) :
    ∫ s in Ioc 0 T, f (s + t₀) ∂nnvolume =
      ∫ r in Ioc 0 (T + t₀), f r ∂nnvolume - ∫ r in Ioc 0 t₀, f r ∂nnvolume := by
  have hmeas : AEMeasurable (fun s : ℝ≥0 ↦ s + t₀) (nnvolume.restrict (Ioc 0 T)) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hf_sub : IntegrableOn f (Ioc t₀ (T + t₀)) nnvolume :=
    hf.mono_set (Ioc_subset_Ioc_left (bot_le : 0 ≤ t₀))
  have hf_left : IntegrableOn f (Ioc 0 t₀) nnvolume :=
    hf.mono_set (Ioc_subset_Ioc_right le_add_self)
  have heq1 : ∫ s in Ioc 0 T, f (s + t₀) ∂nnvolume = ∫ r in Ioc t₀ (T + t₀), f r ∂nnvolume := by
    rw [← map_add_right_nnvolume_Ioc T t₀]
    exact (integral_map hmeas (by
      rw [map_add_right_nnvolume_Ioc T t₀]; exact hf_sub.aestronglyMeasurable)).symm
  have hunion : Ioc 0 (T + t₀) = Ioc 0 t₀ ∪ Ioc t₀ (T + t₀) :=
    (Ioc_union_Ioc_eq_Ioc (bot_le : 0 ≤ t₀) le_add_self).symm
  have hdisj : Disjoint (Ioc 0 t₀) (Ioc t₀ (T + t₀)) :=
    disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy.1 hx.2
  have hsplit := setIntegral_union hdisj measurableSet_Ioc hf_left hf_sub
  rw [← hunion] at hsplit
  linarith

private lemma memLp_comp_aemeasurable {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {φ : α → β} {f : β → ℝ} {p : ℝ≥0∞}
    (hf_meas : AEStronglyMeasurable f (μ.map φ)) (hf : MemLp f p (μ.map φ))
    (hφ : AEMeasurable φ μ) :
    MemLp (f ∘ φ) p μ := by
  change eLpNorm (f ∘ φ) p μ < ⊤
  rw [← eLpNorm_map_measure hf_meas hφ]
  exact hf

private lemma locallyBrownianIntegrable_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    LocallyBrownianIntegrable (shiftedFiltration ℱ t₀) P (fun s ω ↦ H (s + t₀) ω) := by
  refine ⟨isStronglyPredictable_shift hH.isStronglyPredictable t₀, ?_⟩
  have hsm : StronglyMeasurable (Function.uncurry H) :=
    hH.isStronglyPredictable.mono ℱ.predictable_le_prod
  filter_upwards [hH.ae_memLp] with ω hω T
  have hT := hω (T + t₀)
  rw [comap_volume_restrict_Ioc_eq (T + t₀)] at hT
  rw [comap_volume_restrict_Ioc_eq T]
  have hmeas : AEMeasurable (fun s : ℝ≥0 ↦ s + t₀) (nnvolume.restrict (Ioc 0 T)) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hsub : MemLp (fun r ↦ H r ω) 2 (nnvolume.restrict (Ioc t₀ (T + t₀))) :=
    hT.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (bot_le : 0 ≤ t₀)) le_rfl)
  rw [← map_add_right_nnvolume_Ioc T t₀] at hsub
  have hsm_ω : AEStronglyMeasurable (fun r ↦ H r ω)
      ((nnvolume.restrict (Ioc 0 T)).map fun s ↦ s + t₀) :=
    (hsm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact memLp_comp_aemeasurable hsm_ω hsub hmeas

private lemma map_prod_shift_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (T t₀ : ℝ≥0) :
    ((timeMeasure T).prod P).map (Prod.map (fun s : ℝ≥0 ↦ s + t₀) id) =
      (nnvolume.restrict (Ioc t₀ (T + t₀))).prod P := by
  have : SFinite (timeMeasure T) := inferInstance
  have : SFinite (nnvolume.restrict (Ioc t₀ (T + t₀))) := inferInstance
  have hadd_m : Measurable (fun s : ℝ≥0 ↦ s + t₀) := (continuous_id.add continuous_const).measurable
  rw [← Measure.map_prod_map (timeMeasure T) P hadd_m measurable_id]
  simp only [timeMeasure_def, ← nnvolume_def, map_add_right_nnvolume_Ioc, Measure.map_id]

private lemma brownianIntegrable_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    BrownianIntegrable (shiftedFiltration ℱ t₀) P (fun s ω ↦ H (s + t₀) ω) := by
  refine ⟨isStronglyPredictable_shift hH.isStronglyPredictable t₀, fun T ↦ ?_⟩
  have hsm : StronglyMeasurable (Function.uncurry H) :=
    hH.isStronglyPredictable.mono ℱ.predictable_le_prod
  have hT := hH.memLp (T + t₀)
  rw [comap_volume_restrict_Ioc_eq (T + t₀)] at hT
  rw [comap_volume_restrict_Ioc_eq T]
  have hsub : MemLp (Function.uncurry H) 2 ((nnvolume.restrict (Ioc t₀ (T + t₀))).prod P) :=
    hT.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_left (bot_le : 0 ≤ t₀)) le_rfl) le_rfl)
  have htm : timeMeasure T = nnvolume.restrict (Ioc 0 T) := by rw [timeMeasure_def, ← nnvolume_def]
  rw [← map_prod_shift_timeMeasure T t₀, htm] at hsub
  have hmeas : AEMeasurable (Prod.map (fun s : ℝ≥0 ↦ s + t₀) (id : Ω → Ω))
      ((nnvolume.restrict (Ioc 0 T)).prod P) :=
    ((continuous_id.add continuous_const).measurable.prodMap measurable_id).aemeasurable
  exact memLp_comp_aemeasurable hsm.aestronglyMeasurable hsub hmeas

private lemma ae_mem_timeMeasure_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (T : ℝ≥0) : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T := by
  refine Measure.quasiMeasurePreserving_fst.ae ?_
  rw [timeMeasure_def, ← nnvolume_def]
  exact ae_restrict_mem measurableSet_Ioc

/-- Time-shift property of the Brownian Itô integral: for a deterministic start time `t₀`,
the Itô integral of `s ↦ H (s + t₀)` against `B_s = W (s + t₀) - W t₀` equals
`s ↦ ∫₀^{s+t₀} H dW - ∫₀^{t₀} H dW`. -/
theorem itoIntegral_shift_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    (isFilteredPreBrownianReal_shiftedBrownian hW t₀).itoIntegral (fun s ω ↦ H (s + t₀) ω) ≡ᵐ[P]
      fun s ω ↦ hW.itoIntegral H (s + t₀) ω - hW.itoIntegral H t₀ ω := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isFilteredPreBrownianReal hW
  let ℱ' := shiftedFiltration ℱ t₀
  let B := shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))
  let hB := isFilteredPreBrownianReal_shiftedBrownian hW t₀
  let H' : ℝ≥0 → Ω → ℝ := fun s ω ↦ H (s + t₀) ω
  let I' : ℝ≥0 → Ω → ℝ := fun s ω ↦ hW.itoIntegral H (s + t₀) ω - hW.itoIntegral H t₀ ω
  have hB_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω) := shiftedBrownian_ae_continuous hc t₀
  have hH' : BrownianIntegrable ℱ' P H' := brownianIntegrable_shift hH t₀
  have hI_mart := hW.martingale_itoIntegral hc hH
  have hI'_mart : Martingale I' ℱ' P := by
    refine ⟨fun s ↦ (hI_mart.stronglyAdapted (s + t₀)).sub
        ((hI_mart.stronglyAdapted t₀).mono (ℱ.mono le_add_self)), fun s t hst ↦ ?_⟩
    have hint1 := hI_mart.integrable (t + t₀)
    have hint0 := hI_mart.integrable t₀
    have hcond_sub := condExp_sub (μ := P) hint1 hint0 (ℱ' s)
    have hcond0 : P[hW.itoIntegral H t₀ | ℱ' s] =ᵐ[P] hW.itoIntegral H t₀ :=
      ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ'.le s)
        ((hI_mart.stronglyAdapted t₀).mono (ℱ.mono le_add_self)) hint0))
    exact hcond_sub.trans ((hI_mart.condExp_ae_eq (add_le_add hst le_rfl)).sub hcond0)
  have hI'_pred : IsStronglyPredictable ℱ' I' := by
    have h1 := isStronglyPredictable_shift (hW.isStronglyPredictable_itoIntegral hc hH) t₀
    have h2_adap : StronglyMeasurable[ℱ' 0] (hW.itoIntegral H t₀) := by
      rw [shiftedFiltration_apply, zero_add]; exact hI_mart.stronglyAdapted t₀
    have h2 : IsStronglyPredictable ℱ' (fun _ ω ↦ hW.itoIntegral H t₀ ω) :=
      (locallyBrownianIntegrable_const_iff (P := P).mpr h2_adap).isStronglyPredictable
    change IsStronglyPredictable ℱ' (fun s ω ↦ hW.itoIntegral H (s + t₀) ω +
      (-fun _ ω ↦ hW.itoIntegral H t₀ ω) s ω)
    exact h1.add (h2.neg)
  have hI'_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ I' s ω) :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω ↦
      (hω.comp (continuous_id.add continuous_const)).sub continuous_const
  have hI'_memLp : ∀ s, MemLp (I' s) 2 P := fun s ↦
    (hW.memLp_itoIntegral hc hH (s + t₀)).sub (hW.memLp_itoIntegral hc hH t₀)
  have hI'_isInt : IsBrownianItoIntegral ℱ' B P H' I' := by
    rw [isBrownianItoIntegral_iff]
    refine ⟨hI'_mart, hI'_pred, hI'_cont, hI'_memLp, fun t n τ a hτ ha ha2 htend ↦ ?_⟩
    let τ' : ℕ → ℕ → ℝ≥0 := fun m j ↦ τ m j + t₀
    let H_le : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t₀ then H u ω else 0
    let H_tail : ℝ≥0 → Ω → ℝ := H - H_le
    have hH_le : BrownianIntegrable ℱ P H_le := hH.ite_le_const t₀
    have hH_tail : BrownianIntegrable ℱ P H_tail := hH.sub hH_le
    have hI_tail_ae : hW.itoIntegral H_tail (t + t₀) =ᵐ[P] I' t := by
      filter_upwards [hW.itoIntegral_sub_indist hc hH hH_le,
        hW.itoIntegral_indicator_Iic_indist hc hH t₀] with ω h1 h2
      have h1' := h1 (t + t₀)
      have h2' := h2 (t + t₀)
      simp only [Pi.sub_apply, min_eq_right (le_add_self : t₀ ≤ t + t₀)] at h1' h2'
      simpa [I'] using h1'.trans (by rw [h2'])
    have htend' : Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2) 2
        ((timeMeasure (t + t₀)).prod P)) atTop (𝓝 0) := by
      have hnorm_eq : ∀ m,
          eLpNorm (fun p ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2) 2
            ((timeMeasure (t + t₀)).prod P) =
          eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H' p.1 p.2) 2
            ((timeMeasure t).prod P) := by
        intro m
        let g : ℝ≥0 × Ω → ℝ := fun p ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2
        let g' : ℝ≥0 × Ω → ℝ := fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H' p.1 p.2
        have hzero_left : ∀ p : ℝ≥0 × Ω, p.1 ≤ t₀ → g p = 0 := by
          intro ⟨r, ω⟩ hr
          have hH0 : H_tail r ω = 0 := by simp [H_tail, H_le, hr]
          have hhold0 : simpleHolding (τ' m) (n m) (a m) r ω = 0 := by
            rw [simpleHolding_def]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : r ∉ Ioc (τ' m j) (τ' m (j + 1)) := fun hmem ↦
              absurd (hmem.1.trans_le hr) (not_lt_of_ge (le_add_self : t₀ ≤ τ m j + t₀))
            simp [hnot]
          simp [g, hhold0, hH0]
        have hshift_val : ∀ p : ℝ≥0 × Ω, p.1 ∈ Ioc 0 t → g (p.1 + t₀, p.2) = g' p := by
          intro ⟨r, ω⟩ ⟨hrpos, _⟩
          have hgt : t₀ < r + t₀ := lt_add_of_pos_left t₀ hrpos
          have hHt : H_tail (r + t₀) ω = H' r ω := by simp [H_tail, H_le, H', hgt.not_ge]
          have hhold : simpleHolding (τ' m) (n m) (a m) (r + t₀) ω =
              simpleHolding (τ m) (n m) (a m) r ω := by
            simp only [simpleHolding_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hmem : r + t₀ ∈ Ioc (τ' m j) (τ' m (j + 1)) ↔
                r ∈ Ioc (τ m j) (τ m (j + 1)) := by simp [τ', mem_Ioc]
            by_cases h : r ∈ Ioc (τ m j) (τ m (j + 1))
            · simp [hmem.mpr h, h]
            · simp [mt hmem.mp h, h]
          simp [g, g', hhold, hHt]
        have hrestrict_prod :
            ((timeMeasure (t + t₀)).prod P).restrict (Ioc t₀ (t + t₀) ×ˢ univ) =
              (nnvolume.restrict (Ioc t₀ (t + t₀))).prod P := by
          rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_def, ← nnvolume_def,
            Measure.restrict_restrict measurableSet_Ioc,
            show (0 : ℝ≥0) = ⊥ from rfl,
            inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (bot_le : ⊥ ≤ t₀))]
        have hae_ind : g =ᵐ[(timeMeasure (t + t₀)).prod P]
            (Ioc t₀ (t + t₀) ×ˢ univ).indicator g := by
          filter_upwards [ae_mem_timeMeasure_prod P (t + t₀)] with p hp
          by_cases hmem : p ∈ Ioc t₀ (t + t₀) ×ˢ (univ : Set Ω)
          · simp [hmem]
          · have hle : p.1 ≤ t₀ := by
              simp only [mem_prod, mem_Ioc, mem_univ, and_true, not_and] at hmem
              exact le_of_not_gt fun hgt ↦ hmem hgt hp.2
            simp [hmem, hzero_left p hle]
        have hg_meas : AEStronglyMeasurable g ((nnvolume.restrict (Ioc t₀ (t + t₀))).prod P) := by
          have hhold_meas : StronglyMeasurable
              (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2) := by
            simp only [simpleHolding_def]
            exact Finset.stronglyMeasurable_fun_sum (Finset.range (n m)) fun j hj ↦ by
              have hind : (fun p : ℝ≥0 × Ω ↦
                    (Ioc (τ' m j) (τ' m (j + 1))).indicator (fun _ ↦ a m j p.2) p.1) =
                  (Ioc (τ' m j) (τ' m (j + 1)) ×ˢ (univ : Set Ω)).indicator
                    (fun p : ℝ≥0 × Ω ↦ a m j p.2) := by ext ⟨r, ω⟩; simp [indicator]
              rw [hind]
              have ha_m : StronglyMeasurable[mΩ] (a m j) :=
                StronglyMeasurable.mono (ha m j (Finset.mem_range.mp hj)) (ℱ'.le (τ m j))
              exact (ha_m.comp_measurable measurable_snd).indicator
                (measurableSet_Ioc.prod MeasurableSet.univ)
          have htail_meas : AEStronglyMeasurable (Function.uncurry H_tail)
              ((nnvolume.restrict (Ioc t₀ (t + t₀))).prod P) :=
            (hH_tail.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
          exact hhold_meas.aestronglyMeasurable.sub htail_meas
        rw [eLpNorm_congr_ae hae_ind,
          eLpNorm_indicator_eq_eLpNorm_restrict
            (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet,
          hrestrict_prod, ← map_prod_shift_timeMeasure t t₀]
        have hmap_meas : AEMeasurable (Prod.map (fun s : ℝ≥0 ↦ s + t₀) (id : Ω → Ω))
            ((timeMeasure t).prod P) :=
          ((continuous_id.add continuous_const).measurable.prodMap measurable_id).aemeasurable
        rw [eLpNorm_map_measure (by rwa [map_prod_shift_timeMeasure t t₀]) hmap_meas]
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_mem_timeMeasure_prod P t] with p hp
        exact hshift_val p hp
      simp only [hnorm_eq]; exact htend
    have hgains_eq : ∀ m,
        simpleGains (τ' m) (n m) (a m) W (t + t₀) = simpleGains (τ m) (n m) (a m) B t := by
      intro m; ext ω; simp only [simpleGains_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [min_add_add_right, min_add_add_right]
      simp only [B, shiftedBrownian_const]; ring
    have hconv := (hW.isBrownianItoIntegral_itoIntegral hc hH_tail).tendsto_simpleGains (t + t₀)
      n τ' a (fun m s hs u hu hsu ↦ add_le_add (hτ m hs hu hsu) le_rfl) ha ha2 htend'
    have hcongr : ∀ m,
        eLpNorm (simpleGains (τ m) (n m) (a m) B t - I' t) 2 P =
        eLpNorm (simpleGains (τ' m) (n m) (a m) W (t + t₀) -
          hW.itoIntegral H_tail (t + t₀)) 2 P := by
      intro m; rw [hgains_eq m]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hI_tail_ae] with ω hω; simp [hω]
    simpa only [hcongr] using hconv
  exact (hB.indist_of_isBrownianItoIntegral hB_cont hH' hI'_isInt).symm

/-- Time-shift property of the local Itô integral against Brownian motion. -/
theorem localItoIntegral_shift_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    (isFilteredPreBrownianReal_shiftedBrownian hW t₀).localItoIntegral (fun s ω ↦ H (s +
      t₀) ω) ≡ᵐ[P]
      fun s ω ↦ hW.localItoIntegral H (s + t₀) ω - hW.localItoIntegral H t₀ ω := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isFilteredPreBrownianReal hW
  let ℱ' := shiftedFiltration ℱ t₀
  let hB := isFilteredPreBrownianReal_shiftedBrownian hW t₀
  let H' : ℝ≥0 → Ω → ℝ := fun s ω ↦ H (s + t₀) ω
  have hB_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω) :=
    shiftedBrownian_ae_continuous hc t₀
  have hH' : LocallyBrownianIntegrable ℱ' P H' := locallyBrownianIntegrable_shift hH t₀
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    WithTop.recTopCoe ⊤ (fun r : ℝ≥0 ↦ ((r - t₀ : ℝ≥0) : WithTop ℝ≥0)) (τ n ω)
  have hσ_le : ∀ n (s : ℝ≥0) ω, σ n ω ≤ (s : WithTop ℝ≥0) ↔
      τ n ω ≤ ((s + t₀ : ℝ≥0) : WithTop ℝ≥0) := by
    intro n s ω
    cases h : τ n ω with
    | top =>
      dsimp only [σ]; rw [h, WithTop.recTopCoe_top]
      exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top s))
        (not_le_of_gt (WithTop.coe_lt_top (s + t₀)))
    | coe r =>
      dsimp only [σ]; rw [h, WithTop.recTopCoe_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact tsub_le_iff_right
  have hle_σ : ∀ n (s : ℝ≥0) ω, 0 < s →
      ((s : WithTop ℝ≥0) ≤ σ n ω ↔ ((s + t₀ : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω) := by
    intro n s ω hs
    cases h : τ n ω with
    | top =>
      dsimp only [σ]; rw [h, WithTop.recTopCoe_top]
      exact iff_of_true (WithTop.coe_lt_top s).le (WithTop.coe_lt_top (s + t₀)).le
    | coe r =>
      dsimp only [σ]; rw [h, WithTop.recTopCoe_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
      by_cases hrt0 : t₀ ≤ r
      · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hrt0]
        exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
      · have hr_lt : r < t₀ := lt_of_not_ge hrt0
        rw [tsub_eq_zero_of_le hr_lt.le]
        exact ⟨fun h1 ↦ absurd (hs.trans_le h1) (lt_irrefl 0),
          fun h1 ↦ absurd (lt_of_lt_of_le (lt_add_of_pos_left t₀ hs) h1) (not_lt_of_ge hr_lt.le)⟩
  have hσ_stop : ∀ n, IsStoppingTime ℱ' (σ n) := by
    intro n s
    have hset : {ω | σ n ω ≤ (s : WithTop ℝ≥0)} =
        {ω | τ n ω ≤ ((s + t₀ : ℝ≥0) : WithTop ℝ≥0)} := by ext ω; exact hσ_le n s ω
    rw [hset, shiftedFiltration_apply]
    exact (hτ_loc.isStoppingTime n).measurableSet_le (s + t₀)
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      stoppedProcess (hB.localItoIntegral H') (σ n) s ω =
        stoppedProcess (hW.localItoIntegral H) (τ n) (s + t₀) ω -
          stoppedProcess (hW.localItoIntegral H) (τ n) t₀ ω := by
    intro n
    let H_n : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ n ω then H u ω else 0
    let H'_n : ℝ≥0 → Ω → ℝ := fun s ω ↦ H_n (s + t₀) ω
    let H'_clip : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ σ n ω then H' s ω else 0
    have hH'_n : BrownianIntegrable ℱ' P H'_n := brownianIntegrable_shift (hτ_bi n) t₀
    have hclip_eq : ∀ T : ℝ≥0, ∀ᵐ p ∂((timeMeasure T).prod P), H'_clip p.1 p.2 = H'_n p.1 p.2 := by
      intro T
      filter_upwards [ae_mem_timeMeasure_prod P T] with p hp
      simp only [H'_clip, H'_n, H_n, H']
      have heq_cond : (p.1 : WithTop ℝ≥0) ≤ σ n p.2 ↔
          ((p.1 + t₀ : ℝ≥0) : WithTop ℝ≥0) ≤ τ n p.2 := hle_σ n p.1 p.2 hp.1
      by_cases h : (p.1 : WithTop ℝ≥0) ≤ σ n p.2
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
          ite_eq_left_iff.mpr fun h' ↦ absurd (heq_cond.mp h) h']
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
          ite_eq_right_iff.mpr fun h' ↦ absurd (heq_cond.mpr h') h]
    have hH'_clip : BrownianIntegrable ℱ' P H'_clip := by
      refine ⟨(hH'.ite_le (hσ_stop n)).isStronglyPredictable, fun T ↦ ?_⟩
      have htm : Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ))) = timeMeasure T := by
        rw [comap_volume_restrict_Ioc_eq T, timeMeasure_def, ← nnvolume_def]
      have hcongr : eLpNorm (Function.uncurry H'_clip) 2 ((timeMeasure T).prod P) =
          eLpNorm (Function.uncurry H'_n) 2 ((timeMeasure T).prod P) :=
        eLpNorm_congr_ae (by filter_upwards [hclip_eq T] with p hp; exact hp)
      change eLpNorm (Function.uncurry H'_clip) 2 _ < ⊤
      rw [htm, hcongr]
      have hmem := hH'_n.memLp T
      rwa [htm] at hmem
    have hcongr : hB.itoIntegral H'_clip ≡ᵐ[P] hB.itoIntegral H'_n := by
      refine hB.itoIntegral_congr_indist hB_cont hH'_clip hH'_n.isStronglyPredictable fun T ↦ ?_
      filter_upwards [hclip_eq T] with p hp
      exact hp
    have hstopB := hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hB_cont hH'
      (hσ_stop n) hH'_clip
    have hshift := itoIntegral_shift_indist hW hc (hτ_bi n) t₀
    have hstopW := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)
    filter_upwards [hstopB, hcongr, hshift, hstopW] with ω h1 h2 h3 h4 s
    have heq1 := (h1 s).trans ((h2 s).trans (h3 s))
    rw [← h4 (s + t₀), ← h4 t₀] at heq1
    exact heq1
  filter_upwards [ae_all_iff.mpr hstep, hτ_loc.tendsto_top] with ω hω htop s
  obtain ⟨n, hn⟩ := (htop.eventually (Ici_mem_nhds (WithTop.coe_lt_top (s + t₀)))).exists
  have hst0_le : ((s + t₀ : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω := hn
  have ht0_le : (t₀ : WithTop ℝ≥0) ≤ τ n ω :=
    le_trans (WithTop.coe_le_coe.mpr le_add_self) hst0_le
  have hs_le : (s : WithTop ℝ≥0) ≤ σ n ω := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ s) with rfl | hs
    · simp [WithTop.coe_zero]
    · exact (hle_σ n s ω hs).mpr hst0_le
  have h1 := hω n s
  simp only [stoppedProcess, min_eq_left hs_le, min_eq_left hst0_le, min_eq_left ht0_le] at h1
  exact h1

/-- Time-shift invariance of Itô processes: if `X` solves `dX_t = μ_t dt + σ_t dW_t`, then
`s ↦ X (s + t₀)` solves `dX_{s+t₀} = μ_{s+t₀} ds + σ_{s+t₀} dB_s` with respect to the shifted
filtration `shiftedFiltration ℱ t₀` and shifted Brownian motion `B_s = W (s + t₀) - W t₀`. -/
theorem isItoProcess_shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X μ σ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsItoProcess ℱ W P X μ σ) (t₀ : ℝ≥0) :
    IsItoProcess (shiftedFiltration ℱ t₀) (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P
      (fun s ω ↦ X (s + t₀) ω) (fun s ω ↦ μ (s + t₀) ω) (fun s ω ↦ σ (s + t₀) ω) := by
  let hB := isFilteredPreBrownianReal_shiftedBrownian hX.isFilteredPreBrownian t₀
  refine ⟨hB, shiftedBrownian_ae_continuous hX.ae_continuous_W t₀,
    isStronglyPredictable_shift hX.isStronglyPredictable_X t₀, ?_,
    isStronglyPredictable_shift hX.stronglyPredictable_drift t₀, ?_,
    locallyBrownianIntegrable_shift hX.locallyBrownianIntegrable_diff t₀, ?_⟩
  · filter_upwards [hX.ae_continuous_X] with ω hω
    exact hω.comp ((continuous_id : Continuous fun s : ℝ≥0 ↦ s).add continuous_const)
  · filter_upwards [hX.ae_integrableOn_drift] with ω hω T
    exact integrableOn_shift_nnvolume (hω (T + t₀))
  · have hloc := localItoIntegral_shift_indist hX.isFilteredPreBrownian hX.ae_continuous_W
      hX.locallyBrownianIntegrable_diff t₀
    filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift, hloc] with ω hω hint hI s
    have h1 := hω (s + t₀)
    have h2 := hω t₀
    have hint_s := integral_Ioc_shift_nnvolume (hint (s + t₀))
    have hIs := hI s
    simp only [zero_add]
    linarith

end ShiftedIto

end Papers.arxiv_2301_09225
end
