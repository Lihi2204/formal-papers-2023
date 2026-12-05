module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11573.Existence
public import Papers.arxiv_2311_11573.Model

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Traveling-Wave Profile Bridge, 2D Viscous PDE Classification, and Reflected Families

Connects the 2D distributional viscous forward-backward diffusion PDE (`\label{PDE}` +
`\label{trilin}`), 1D profile ODE (`\label{TWODE1}` + `\label{TWConstr1}`), and 1D derivative ODE
(`\label{TWODE2}` + `\label{TWConstr2}`), establishing the 2D classification of $C^1$ monotone
traveling waves, the $X \to -\infty$ asymptotic dichotomy, and the Klein-four reflected wave
families for Carina Geldhauser, Michael Herrmann, and Dirk Janßen,
*Traveling phase interfaces in viscous forward-backward diffusion equations* (`arXiv:2311.11573v1`,
`paper.tex`, lines 544–651, 901–905, and 1002–1010).

## Main declarations

* Constraints (`\label{TWConstr1}` ↔ `\label{TWConstr2}`) and 1D ODE (`\label{TWODE1}` ↔
  `\label{TWODE2}`): `satisfiesProfileConstraints_waveProfileOfDeriv`,
  `satisfiesProfileConstraints_iff_deriv`, `isTravelingWaveProfileSol_iff_deriv`.
* 2D viscous PDE classification:
  `contDiff_one_travelingWaveProfile`, `deriv_travelingWaveProfile`,
  `satisfiesProfileConstraints_travelingWaveProfile`,
  `isTravelingWaveProfileSol_travelingWaveProfile`, `isViscousDiffusionSol_travelingWaveProfile`,
  `isSingleInterface_travelingWaveProfile`, `strictPhaseSeparation_travelingWaveProfile`,
  `strictMono_travelingWave_space`, `contDiff_one_relevantWaveProfile`, `deriv_relevantWaveProfile`,
  `satisfiesProfileConstraints_relevantWaveProfile`,
  `isTravelingWaveProfileSol_relevantWaveProfile`, `isViscousDiffusionSol_relevantWaveProfile`,
  `isSingleInterface_relevantWaveProfile`, `travelingWaveProfile_injective_sigma`,
  `isViscousDiffusionSol_and_constraints_iff`, `existsUnique_sigma_of_isViscousDiffusionSol`.
* Asymptotic dichotomy at $-\infty$ and small-$\nu$ growth: `coeffAMinus_travelingWave_pos`,
  `tendsto_travelingWaveDeriv_atBot_atTop`, `tendsto_travelingWaveProfile_atBot_atBot`,
  `tendsto_neg_lambdaMinus_nu_atTop`, `tendsto_relevantWaveDeriv_atBot`,
  `tendsto_relevantWaveProfile_atBot`.
* Klein-four reflected families:
  `isViscousDiffusionSol_reflectBoth_travelingWaveProfile`,
  `strictMono_reflectBoth_travelingWaveProfile`,
  `isSingleInterface_reflectBoth_travelingWaveProfile`,
  `isViscousDiffusionSol_negValue_travelingWaveProfile`,
  `strictAnti_negValue_travelingWaveProfile`, `negValue_travelingWaveProfile_phase_bounds`,
  `isViscousDiffusionSol_reflectSpace_travelingWaveProfile`,
  `strictAnti_reflectSpace_travelingWaveProfile`,
  `reflectSpace_travelingWaveProfile_phase_bounds`.

## Source correspondence

* Lines 544–560 & 573–651: Sections 1–3 and 5.
* Lines 550 & 901–918: Section 4 (`X \to -\infty` dichotomy).
* Lines 558–560, 580, & 1002–1010: Section 5 (reflected wave families).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Equivalence of Profile and Derivative Consistency Constraints -/

/-- Any continuous $V$ satisfying `\label{TWConstr2}` generates a primitive `waveProfileOfDeriv`
satisfying `\label{TWConstr1}`. -/
theorem satisfiesProfileConstraints_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hCon : SatisfiesDerivConstraints κ Ξ V) :
    SatisfiesProfileConstraints κ Ξ (waveProfileOfDeriv κ Ξ V) :=
  ⟨contDiff_one_waveProfileOfDeriv hV,
    fun X ↦ (deriv_waveProfileOfDeriv hV X).symm ▸ hCon.2.1 X,
    fun _ hX ↦ waveProfileOfDeriv_le_neg_kappa hV hCon.2.1 hX,
    fun _ hX ↦ waveProfileOfDeriv_mem_Icc hV hCon.2.1 hCon.2.2 hX,
    fun _ hX ↦ waveProfileOfDeriv_ge_kappa hV hCon.2.1 hCon.2.2 hX⟩

/-- Equivalence between `\label{TWConstr1}` on a $C^1$ profile $U$ ($\Xi \ge 0$) and
`\label{TWConstr2}` on `deriv U` with $U = \mathrm{waveProfileOfDeriv}\,\kappa\,\Xi\,U'$. -/
theorem satisfiesProfileConstraints_iff_deriv {κ Ξ : ℝ} (hΞ : 0 ≤ Ξ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) :
    SatisfiesProfileConstraints κ Ξ U ↔
      SatisfiesDerivConstraints κ Ξ (deriv U) ∧ U = waveProfileOfDeriv κ Ξ (deriv U) := by
  have hU_diff : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hV_cont : Continuous (deriv U) := hU.continuous_deriv le_rfl
  refine ⟨fun hP ↦ ?_, fun ⟨hCon, hEq⟩ ↦
    hEq.symm ▸ satisfiesProfileConstraints_waveProfileOfDeriv hV_cont hCon⟩
  have hftc : ∀ X : ℝ, ∫ Y in (-Ξ)..X, deriv U Y = U X - U (-Ξ) := fun X ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun Y _ ↦ (hU_diff Y).hasDerivAt)
      (hV_cont.intervalIntegrable (-Ξ) X)
  have hneg := hP.eval_neg_eq hΞ; have hpos := hP.eval_pos_eq hΞ
  refine ⟨⟨hV_cont.intervalIntegrable (-Ξ) Ξ, hP.2.1, by rw [hftc Ξ, hpos, hneg]; ring⟩,
    funext fun X ↦ ?_⟩
  rw [waveProfileOfDeriv_apply, hftc X, hneg]; ring

/-! ### 2. Equivalence of 1D Profile ODE and 1D Derivative ODE -/

private lemma exists_radius_tsupport {ψ : ℝ → ℝ} (hcs : HasCompactSupport ψ) (M : ℝ) :
    ∃ R : ℝ, M < R ∧ 0 < R ∧ tsupport ψ ⊆ Set.Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  have h1 : (1 : ℝ) ≤ max (max r 1) M := (le_max_right r 1).trans (le_max_left _ M)
  have hrm : r ≤ max (max r 1) M := (le_max_left r 1).trans (le_max_left _ M)
  refine ⟨max (max r 1) M + 1, by linarith [le_max_right (max r 1) M], by linarith, fun x hx ↦ ?_⟩
  have hx' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  exact ⟨by linarith [(abs_le.mp hx').1], by linarith [(abs_le.mp hx').2]⟩

private lemma eq_zero_outside_Ioo {f : ℝ → ℝ} {R x : ℝ}
    (hs : tsupport f ⊆ Set.Ioo (-R) R) (hx : x ∉ Set.Ioo (-R) R) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)

private lemma ii_of_locallyIntegrable {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma integrable_mul_cs {f φ : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hφ : Continuous φ) (hcs : HasCompactSupport φ) : Integrable (fun X ↦ f X * φ X) volume := by
  simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hφ hcs

private lemma locallyIntegrable_one_sub_sgnKappaCoeff_mul (κ Ξ : ℝ) {V : ℝ → ℝ}
    (hV : LocallyIntegrable V volume) :
    LocallyIntegrable (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X) volume := by
  have heq : (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X) =
      fun X ↦ V X - (Set.Icc (-Ξ) Ξ).indicator (fun Y ↦ (1 / κ) * V Y) X := by
    ext X; by_cases hX : X ∈ Set.Icc (-Ξ) Ξ <;> simp [sgnKappaDerivCoeff_def, hX]; ring
  have hsmul : LocallyIntegrable (fun Y ↦ (1 / κ) * V Y) volume :=
    (hV.smul (1 / κ)).congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
  exact heq ▸ hV.sub (hsmul.indicator measurableSet_Icc)

private lemma profile_lhs_eq_deriv_lhs {ν S : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
      ∫ X, deriv U X * (S * ψ X - ν ^ 2 * S * iteratedDeriv 2 ψ X) ∂volume := by
  have hψ1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hψ1).2
  have hψ3 : ContDiff ℝ ∞ (deriv (deriv (deriv ψ))) := (contDiff_infty_iff_deriv.mp hψ2).2
  have hi2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hi3 : iteratedDeriv 3 ψ = deriv (deriv (deriv ψ)) := by rw [iteratedDeriv_succ, hi2]
  rw [hi2, hi3]; set V := deriv U
  have hU_diff : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hV_cont : Continuous V := hU.continuous_deriv le_rfl
  let W : ℝ → ℝ := fun X ↦ -S * ψ X + ν ^ 2 * S * deriv (deriv ψ) X
  let W' : ℝ → ℝ := fun X ↦ -S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X
  have hW_cont : Continuous W :=
    (continuous_const.mul hψ.continuous).add (continuous_const.mul hψ2.continuous)
  have hW'_cont : Continuous W' :=
    (continuous_const.mul hψ1.continuous).add (continuous_const.mul hψ3.continuous)
  have hW_cs : HasCompactSupport W :=
    (hcs.mul_left (f := fun _ ↦ -S)).add (hcs.deriv.deriv.mul_left (f := fun _ ↦ ν ^ 2 * S))
  have hW'_cs : HasCompactSupport W' := (hcs.deriv.mul_left (f := fun _ ↦ -S)).add
    (hcs.deriv.deriv.deriv.mul_left (f := fun _ ↦ ν ^ 2 * S))
  have hint1 : Integrable (fun X ↦ U X * W' X) volume :=
    integrable_mul_cs hU.continuous.locallyIntegrable hW'_cont hW'_cs
  have hint2 : Integrable (fun X ↦ V X * (-W X)) volume :=
    integrable_mul_cs hV_cont.locallyIntegrable hW_cont.neg hW_cs.neg
  obtain ⟨R, _, hR_pos, hsupp⟩ := exists_radius_tsupport hcs 0
  have hsupp1 := (tsupport_deriv_subset (f := ψ)).trans hsupp
  have hsupp2 := (tsupport_deriv_subset (f := deriv ψ)).trans hsupp1
  have hsupp3 := (tsupport_deriv_subset (f := deriv (deriv ψ))).trans hsupp2
  let G : ℝ → ℝ := fun X ↦ U X * W' X - V X * (-W X)
  have hG_compl : ∀ X ∉ Set.Ioc (-R) R, G X = 0 := fun X hX ↦ by
    have hX' : X ∉ Set.Ioo (-R) R := fun h ↦ hX (Ioo_subset_Ioc_self h)
    simp [G, W, W', eq_zero_outside_Ioo hsupp hX', eq_zero_outside_Ioo hsupp1 hX',
      eq_zero_outside_Ioo hsupp2 hX', eq_zero_outside_Ioo hsupp3 hX']
  have hG_hd : ∀ X ∈ Set.uIcc (-R) R, HasDerivAt (fun Y ↦ U Y * W Y) (G X) X := fun X _ ↦ by
    have hdW : HasDerivAt W (W' X) X :=
      ((hψ.differentiable (by simp) X).hasDerivAt.const_mul (-S)).add
        ((hψ2.differentiable (by simp) X).hasDerivAt.const_mul (ν ^ 2 * S))
    exact ((hU_diff X).hasDerivAt.mul hdW).congr_deriv (by dsimp only [G, V]; ring)
  have hG_int : ∫ X, G X ∂volume = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG_compl,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_hd
        ((hU.continuous.mul hW'_cont |>.sub (hV_cont.mul hW_cont.neg)).intervalIntegrable (-R) R)]
    simp [W, eq_zero_outside_Ioo hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
      eq_zero_outside_Ioo hsupp (by simp : R ∉ Set.Ioo (-R) R),
      eq_zero_outside_Ioo hsupp2 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
      eq_zero_outside_Ioo hsupp2 (by simp : R ∉ Set.Ioo (-R) R)]
  have hsub := integral_sub hint1 hint2; dsimp only [G] at hG_int
  exact (show ∫ X, U X * W' X ∂volume = ∫ X, V X * (-W X) ∂volume by linarith).trans
    (integral_congr_ae (ae_of_all _ fun X ↦ by dsimp only [W]; ring))

private lemma interval_ibp_affine_profile {U ψ : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hψ : ContDiff ℝ ∞ ψ) (m b₀ a b : ℝ) :
    ∫ X in a..b, ((m * U X + b₀) * deriv (deriv ψ) X + m * deriv U X * deriv ψ X) =
      (m * U b + b₀) * deriv ψ b - (m * U a + b₀) * deriv ψ a := by
  have hψ1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hψ1).2
  have hhd : ∀ X ∈ Set.uIcc a b, HasDerivAt (fun Y ↦ (m * U Y + b₀) * deriv ψ Y)
      ((m * U X + b₀) * deriv (deriv ψ) X + m * deriv U X * deriv ψ X) X := fun X _ ↦
    (((((hU.differentiable one_ne_zero) X).hasDerivAt.const_mul m).add_const b₀).mul
      (hψ1.differentiable (by simp) X).hasDerivAt).congr_deriv (by ring)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (Continuous.intervalIntegrable ?_ a b)
  exact (((continuous_const.mul hU.continuous).add continuous_const).mul hψ2.continuous).add
    ((continuous_const.mul (hU.continuous_deriv le_rfl)).mul hψ1.continuous)

private lemma profile_rhs_eq_deriv_rhs {κ Ξ : ℝ} (hκ : 0 < κ) (hΞ : 0 < Ξ)
    {U : ℝ → ℝ} (hShape : SatisfiesProfileConstraints κ Ξ U)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    ∫ X, trilinPhiPrime κ (U X) * iteratedDeriv 2 ψ X ∂volume =
      - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * deriv U X * deriv ψ X ∂volume := by
  have hU : ContDiff ℝ 1 U := hShape.1
  have hψ1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hψ1).2
  rw [iteratedDeriv_succ, iteratedDeriv_one]; set V := deriv U
  have hV_cont : Continuous V := hU.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun X ↦ trilinPhiPrime κ (U X) * deriv (deriv ψ) X +
    (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv ψ X
  have hint1 : Integrable (fun X ↦ trilinPhiPrime κ (U X) * deriv (deriv ψ) X) volume :=
    integrable_mul_cs (((continuous_trilinPhiPrime hκ).comp hU.continuous).locallyIntegrable)
      hψ2.continuous hcs.deriv.deriv
  have hint2 : Integrable (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv ψ X) volume :=
    integrable_mul_cs (locallyIntegrable_one_sub_sgnKappaCoeff_mul κ Ξ hV_cont.locallyIntegrable)
      hψ1.continuous hcs.deriv
  suffices hF_zero : ∫ X, F X ∂volume = 0 by
    have hadd := integral_add hint1 hint2; dsimp only [F] at hadd hF_zero; linarith
  obtain ⟨R, hΞR, _, hsupp⟩ := exists_radius_tsupport hcs Ξ
  have hsupp1 := (tsupport_deriv_subset (f := ψ)).trans hsupp
  have hsupp2 := (tsupport_deriv_subset (f := deriv ψ)).trans hsupp1
  have hF_compl : ∀ X ∉ Set.Ioc (-R) R, F X = 0 := fun X hX ↦ by
    have hX' : X ∉ Set.Ioo (-R) R := fun h ↦ hX (Ioo_subset_Ioc_self h)
    simp [F, eq_zero_outside_Ioo hsupp1 hX', eq_zero_outside_Ioo hsupp2 hX']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF_compl,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hF_loc : LocallyIntegrable F volume := hint1.locallyIntegrable.add hint2.locallyIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_of_locallyIntegrable hF_loc (-R) (-Ξ)) (ii_of_locallyIntegrable hF_loc (-Ξ) R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (ii_of_locallyIntegrable hF_loc (-Ξ) Ξ) (ii_of_locallyIntegrable hF_loc Ξ R)]
  have hI_M := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume (-Ξ)] with X hXne hXmem
    have hlt := lt_of_le_of_ne ((Set.uIoc_of_le (by linarith : -R ≤ -Ξ) ▸ hXmem).2) hXne
    simp only [F, V, trilinPhiPrime_of_le_neg hκ (hShape.2.2.1 X hlt.le),
      sgnKappaDerivCoeff_of_lt_neg hlt]; ring)).trans
      (interval_ibp_affine_profile hU hψ 1 1 (-R) (-Ξ))
  have hI_0 := (intervalIntegral.integral_congr (f := F) (fun X hXmem ↦ by
    rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hXmem
    simp only [F, V, trilinPhiPrime_of_mem_Icc hκ (hShape.2.2.2.1 X hXmem),
      sgnKappaDerivCoeff_of_mem_Icc hXmem,
      show 1 - 1 / κ = -((1 - κ) / κ) by have := hκ.ne'; field_simp; ring]; ring)).trans
      (interval_ibp_affine_profile hU hψ (-((1 - κ) / κ)) 0 (-Ξ) Ξ)
  have hI_P := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume Ξ] with X _ hXmem
    have hgt := (Set.uIoc_of_le (by linarith : Ξ ≤ R) ▸ hXmem).1
    simp only [F, V, trilinPhiPrime_of_le hκ (hShape.2.2.2.2 X hgt.le),
      sgnKappaDerivCoeff_of_lt hgt]; ring)).trans
      (interval_ibp_affine_profile hU hψ 1 (-1) Ξ R)
  rw [hI_M, hI_0, hI_P, hShape.eval_neg_eq hΞ.le, hShape.eval_pos_eq hΞ.le,
    eq_zero_outside_Ioo hsupp1 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    eq_zero_outside_Ioo hsupp1 (by simp : R ∉ Set.Ioo (-R) R)]
  have := hκ.ne'; field_simp; ring

/-- Exact equivalence between the 1D distributional profile ODE `\label{TWODE1}` on a profile
$U$ satisfying `SatisfiesProfileConstraints κ Ξ U` (for $\kappa > 0$ and $\Xi > 0$) and the 1D
continuous distributional derivative ODE `\label{TWODE2}` on `deriv U`. -/
theorem isTravelingWaveProfileSol_iff_deriv {ν κ S Ξ : ℝ} (hκ : 0 < κ) (hΞ : 0 < Ξ)
    {U : ℝ → ℝ} (hShape : SatisfiesProfileConstraints κ Ξ U) :
    IsTravelingWaveProfileSol ν κ S U ↔ IsTravelingWaveDerivSol ν κ S Ξ (deriv U) :=
  ⟨fun hSol ↦ ⟨hShape.1.continuous_deriv le_rfl, fun ψ hψ hcs ↦ by
      rw [← profile_lhs_eq_deriv_lhs hShape.1 hψ hcs, hSol.2 ψ hψ hcs,
        profile_rhs_eq_deriv_rhs hκ hΞ hShape hψ hcs]⟩,
    fun hSol ↦ ⟨hShape.1, fun ψ hψ hcs ↦ by
      rw [profile_lhs_eq_deriv_lhs hShape.1 hψ hcs, hSol.2 ψ hψ hcs,
        ← profile_rhs_eq_deriv_rhs hκ hΞ hShape hψ hcs]⟩⟩

/-! ### 3. 2D Viscous PDE Classification of Monotone and Relevant Traveling Waves -/

/-- Continuous differentiability ($C^1$) of `travelingWaveProfile` on $\mathbb{R}$. -/
theorem contDiff_one_travelingWaveProfile {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (hΞ : 0 < Ξ) (σ : ℝ) : ContDiff ℝ 1 (travelingWaveProfile ν κ S Ξ σ) :=
  travelingWaveProfile_def ν κ S Ξ σ ▸
    contDiff_one_waveProfileOfDeriv (isTravelingWaveDerivSol_travelingWaveDeriv hν hκ hS hΞ).1

/-- Derivative identity `deriv (travelingWaveProfile ν κ S Ξ σ) = travelingWaveDeriv ν κ S Ξ σ`. -/
theorem deriv_travelingWaveProfile {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (hΞ : 0 < Ξ) (σ : ℝ) :
    deriv (travelingWaveProfile ν κ S Ξ σ) = travelingWaveDeriv ν κ S Ξ σ :=
  funext fun _ ↦ (travelingWaveProfile_def ν κ S Ξ σ ▸
    deriv_waveProfileOfDeriv (isTravelingWaveDerivSol_travelingWaveDeriv hν hκ hS hΞ).1 _)

/-- `travelingWaveProfile` satisfies `\label{TWConstr1}` on the admissible $\sigma$-interval. -/
theorem satisfiesProfileConstraints_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    SatisfiesProfileConstraints κ Ξ (travelingWaveProfile ν κ S Ξ σ) :=
  travelingWaveProfile_def ν κ S Ξ σ ▸ satisfiesProfileConstraints_waveProfileOfDeriv
    (isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ).1
    (satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ)

/-- Every admissible `travelingWaveProfile` solves the 1D distributional ODE `\label{TWODE1}`. -/
theorem isTravelingWaveProfileSol_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsTravelingWaveProfileSol ν κ S (travelingWaveProfile ν κ S Ξ σ) := by
  rw [isTravelingWaveProfileSol_iff_deriv hκ₀ hΞ
      (satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ),
    deriv_travelingWaveProfile hν hκ₀.ne' hS hΞ σ]
  exact isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ

/-- Admissible `travelingWaveProfile`s solve the 2D PDE `\label{PDE}` + `\label{trilin}`. -/
theorem isViscousDiffusionSol_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ)
      (travelingWave S (travelingWaveProfile ν κ S Ξ σ)) :=
  (isViscousDiffusionSol_travelingWave_iff hκ₀.le
    (contDiff_one_travelingWaveProfile hν hκ₀.ne' hS hΞ σ)).mpr
    (isTravelingWaveProfileSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ)

/-- Single-interface property with $\xi_\pm(t) = -S t \pm \Xi$. -/
theorem isSingleInterface_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsSingleInterface κ (fun t ↦ -S * t - Ξ) (fun t ↦ -S * t + Ξ)
      (travelingWave S (travelingWaveProfile ν κ S Ξ σ)) :=
  SatisfiesProfileConstraints.isSingleInterface_travelingWave
    (satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ) hΞ.le S

/-- Strict phase separation away from $x = -S t \pm \Xi$ for `travelingWaveProfile`. -/
theorem strictPhaseSeparation_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    (∀ t x, x < -S * t - Ξ → travelingWave S (travelingWaveProfile ν κ S Ξ σ) t x < -κ) ∧
      (∀ t x, x ∈ Set.Ioo (-S * t - Ξ) (-S * t + Ξ) →
        travelingWave S (travelingWaveProfile ν κ S Ξ σ) t x ∈ Set.Ioo (-κ) κ) ∧
      (∀ t x, -S * t + Ξ < x → κ < travelingWave S (travelingWaveProfile ν κ S Ξ σ) t x) := by
  have hVc := (isTravelingWaveDerivSol_travelingWaveDeriv (σ := σ) hν hκ₀.ne' hS hΞ).1
  have hVp := travelingWaveDeriv_pos hν hκ₀ hκ₁ hS hΞ hσ
  have hInt := (satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ).2.2
  exact ⟨fun t x hx ↦ waveProfileOfDeriv_lt_neg_kappa hVc hVp (by linarith),
    fun t x hx ↦ waveProfileOfDeriv_mem_Ioo hVc hVp hInt ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun t x hx ↦ waveProfileOfDeriv_gt_kappa hVc hVp hInt (by linarith)⟩

/-- Strict spatial monotonicity of `x ↦ travelingWave S (travelingWaveProfile ν κ S Ξ σ) t x`. -/
theorem strictMono_travelingWave_space {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) (t : ℝ) :
    StrictMono (fun x ↦ travelingWave S (travelingWaveProfile ν κ S Ξ σ) t x) := fun _ _ hxy ↦
  strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ (by linarith)

/-- Continuous differentiability ($C^1$) of `relevantWaveProfile`. -/
theorem contDiff_one_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : ContDiff ℝ 1 (relevantWaveProfile ν κ S η) :=
  relevantWaveProfile_def ν κ S η ▸ contDiff_one_travelingWaveProfile hν hκ₀.ne' hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma ν κ S η)

/-- Derivative identity `deriv (relevantWaveProfile ν κ S η) = relevantWaveDeriv ν κ S η`. -/
theorem deriv_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : deriv (relevantWaveProfile ν κ S η) = relevantWaveDeriv ν κ S η :=
  relevantWaveProfile_def ν κ S η ▸ relevantWaveDeriv_def ν κ S η ▸
    deriv_travelingWaveProfile hν hκ₀.ne' hS (relevantXi_pos hν hκ₀ hκ₁ hS hη) _

/-- `relevantWaveProfile` satisfies `\label{TWConstr1}` with half-width `relevantXi`. -/
theorem satisfiesProfileConstraints_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    SatisfiesProfileConstraints κ (relevantXi ν κ S η) (relevantWaveProfile ν κ S η) :=
  relevantWaveProfile_def ν κ S η ▸ satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- `relevantWaveProfile ν κ S η` solves the 1D distributional profile ODE `\label{TWODE1}`. -/
theorem isTravelingWaveProfileSol_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsTravelingWaveProfileSol ν κ S (relevantWaveProfile ν κ S η) :=
  relevantWaveProfile_def ν κ S η ▸ isTravelingWaveProfileSol_travelingWaveProfile hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- `relevantWaveProfile` solves the 2D PDE `\label{PDE}` + `\label{trilin}`. -/
theorem isViscousDiffusionSol_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S (relevantWaveProfile ν κ S η)) :=
  relevantWaveProfile_def ν κ S η ▸ isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Single-interface property for the 2D relevant traveling wave. -/
theorem isSingleInterface_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsSingleInterface κ (fun t ↦ -S * t - relevantXi ν κ S η)
      (fun t ↦ -S * t + relevantXi ν κ S η) (travelingWave S (relevantWaveProfile ν κ S η)) :=
  relevantWaveProfile_def ν κ S η ▸ isSingleInterface_travelingWaveProfile hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Injectivity of `travelingWaveProfile ν κ S Ξ` with respect to the amplitude ratio $\sigma$. -/
theorem travelingWaveProfile_injective_sigma {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (hΞ : 0 < Ξ) : Function.Injective (travelingWaveProfile ν κ S Ξ) := fun σ₁ σ₂ hEq ↦ by
  have hd := congrArg deriv hEq
  rw [deriv_travelingWaveProfile hν hκ hS hΞ σ₁, deriv_travelingWaveProfile hν hκ hS hΞ σ₂] at hd
  exact travelingWaveDeriv_injective_sigma hν hκ hS hΞ hd

/-- **Complete 2D Viscous PDE Classification of $C^1$ Monotone Traveling Waves**: a profile
$U$ solves `\label{PDE}` + `\label{trilin}` + `\label{TWConstr1}` iff
$U = \mathrm{travelingWaveProfile}\,\nu\,\kappa\,S\,\Xi\,\sigma$ for some
$\sigma \in [\sigma_-, \sigma_+]$. -/
theorem isViscousDiffusionSol_and_constraints_iff {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ) (U : ℝ → ℝ) :
    (IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U) ∧
      SatisfiesProfileConstraints κ Ξ U) ↔
      ∃ σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ),
        U = travelingWaveProfile ν κ S Ξ σ := by
  refine ⟨fun ⟨hPDE, hShape⟩ ↦ ?_, fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸
    ⟨isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ,
      satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ⟩⟩
  have hDerivSol := (isTravelingWaveProfileSol_iff_deriv hκ₀ hΞ hShape).mp
    ((isViscousDiffusionSol_travelingWave_iff hκ₀.le hShape.1).mp hPDE)
  obtain ⟨hDerivCon, hU_rec⟩ := (satisfiesProfileConstraints_iff_deriv hΞ.le hShape.1).mp hShape
  obtain ⟨σ, hσ, hV_eq⟩ := (isTravelingWaveDerivSol_and_constraints_iff hν hκ₀ hκ₁ hS hΞ _).mp
    ⟨hDerivSol, hDerivCon⟩
  exact ⟨σ, hσ, by rw [hU_rec, hV_eq, ← travelingWaveProfile_def]⟩

/-- Unique parameterization by $\sigma \in [\sigma_-, \sigma_+]$ for solutions to
`\label{PDE}` + `\label{trilin}` + `\label{TWConstr1}`. -/
theorem existsUnique_sigma_of_isViscousDiffusionSol {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ) {U : ℝ → ℝ}
    (hPDE : IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U))
    (hShape : SatisfiesProfileConstraints κ Ξ U) :
    ∃! σ : ℝ, σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ) ∧
      U = travelingWaveProfile ν κ S Ξ σ := by
  obtain ⟨σ, hσ, hEq⟩ :=
    (isViscousDiffusionSol_and_constraints_iff hν hκ₀ hκ₁ hS hΞ U).mp ⟨hPDE, hShape⟩
  exact ⟨σ, ⟨hσ, hEq⟩, fun σ' ⟨_, hEq'⟩ ↦
    travelingWaveProfile_injective_sigma hν hκ₀.ne' hS hΞ (hEq'.symm.trans hEq)⟩

/-! ### 4. Asymptotic Dichotomy as $X \to -\infty$ and Rapid Growth for Small $\nu$ -/

/-- For $\sigma \in (\sigma_-, \sigma_+]$, the fast left coefficient $A_-$ is strictly positive. -/
theorem coeffAMinus_travelingWave_pos {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Ioc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    0 < coeffAMinus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) := by
  set B := waveBPlus ν κ S Ξ σ
  have hB : 0 < B := waveBPlus_pos hν hκ₀ hκ₁ hS hΞ ⟨hσ.1.le, hσ.2⟩
  have hlt := lambdaMinus_lt_lambdaPlus hν hS
  have hd1 : lambdaMinus ν S - lambdaPlus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hd2 : lambdaPlus ν S - lambdaMinus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hPM := tauPM_neg hν hS hκ₀ hκ₁; have hPM_ne : tauPM ν κ S ≠ 0 := hPM.ne
  have hfac : coeffAMinus ν κ S Ξ (σ * B) B = (σ - sigmaLowerBound ν κ S Ξ) *
      (B * (-tauPM ν κ S) * Real.exp (-muMinus ν κ S * Ξ) *
        (Real.exp (lambdaMinus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S))) := by
    rw [coeffAMinus_def, sigmaLowerBound_def,
      show -(muPlus ν κ S - muMinus ν κ S) * Ξ = (-muPlus ν κ S * Ξ) - (-muMinus ν κ S * Ξ) by ring,
      Real.exp_sub]; field_simp; ring
  have hPM_pos : 0 < -tauPM ν κ S := neg_pos.mpr hPM
  have hl_pos : 0 < lambdaPlus ν S - lambdaMinus ν S := sub_pos.mpr hlt
  rw [hfac]; exact mul_pos (sub_pos.mpr hσ.1) (by positivity)

/-- For $\sigma \in (\sigma_-, \sigma_+]$, `travelingWaveDeriv` tends to $+\infty$ at $-\infty$. -/
theorem tendsto_travelingWaveDeriv_atBot_atTop {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Ioc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    Tendsto (travelingWaveDeriv ν κ S Ξ σ) atBot atTop := by
  set B := waveBPlus ν κ S Ξ σ
  set AMinus := coeffAMinus ν κ S Ξ (σ * B) B; set APlus := coeffAPlus ν κ S Ξ (σ * B) B
  have hexpM : Tendsto (fun X ↦ AMinus * Real.exp (lambdaMinus ν S * X)) atBot atTop :=
    Tendsto.const_mul_atTop (coeffAMinus_travelingWave_pos hν hκ₀ hκ₁ hS hΞ hσ)
      (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atBot_of_neg (lambdaMinus_lt_zero hν hS) tendsto_id))
  have hexpP : Tendsto (fun X ↦ APlus * Real.exp (lambdaPlus ν S * X)) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (lambdaPlus_pos hν hS) tendsto_id)).const_mul APlus
  refine tendsto_atTop_mono' atBot ?_ (hexpM.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_le_atBot (-Ξ),
    (tendsto_order.mp hexpP).1 (-1) (by norm_num)] with X hX hP
  rw [travelingWaveDeriv_def, waveDerivProfile_of_le_neg hν hS hΞ.le hX]
  dsimp only [AMinus, APlus, B]; linarith

/-- For $\sigma \in (\sigma_-, \sigma_+]$, `travelingWaveProfile` diverges as $X \to -\infty$. -/
theorem tendsto_travelingWaveProfile_atBot_atBot {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Ioc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    Tendsto (travelingWaveProfile ν κ S Ξ σ) atBot atBot := by
  set U := travelingWaveProfile ν κ S Ξ σ; set V := travelingWaveDeriv ν κ S Ξ σ
  obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp
    (tendsto_atTop.mp (tendsto_travelingWaveDeriv_atBot_atTop hν hκ₀ hκ₁ hS hΞ hσ) 1)
  have hVc : Continuous V := (isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ).1
  have hUd : ∀ Y : ℝ, HasDerivAt U (V Y) Y := fun Y ↦ by
    dsimp only [U, V]; rw [travelingWaveProfile_def]; exact hasDerivAt_waveProfileOfDeriv hVc Y
  refine tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_add (tendsto_const_nhds (x := U M₀ - M₀)))
  filter_upwards [eventually_le_atBot M₀] with X hX
  have hftc : ∫ Y in X..M₀, V Y = U M₀ - U X :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun Y _ ↦ hUd Y) (hVc.intervalIntegrable X M₀)
  have hmono : M₀ - X ≤ ∫ Y in X..M₀, V Y := by
    rw [show M₀ - X = ∫ _ in X..M₀, (1 : ℝ) by simp]
    exact intervalIntegral.integral_mono_on hX (continuous_const.intervalIntegrable X M₀)
      (hVc.intervalIntegrable X M₀) fun Y hY ↦ hM₀ Y hY.2
  dsimp only [id] at *; linarith

/-- Rapid growth rate $-\lambda_-(\nu, S) \to +\infty$ as $\nu \to 0^+$ ($S > 0$). -/
theorem tendsto_neg_lambdaMinus_nu_atTop {S : ℝ} (hS : 0 < S) :
    Tendsto (fun ν ↦ -lambdaMinus ν S) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hrew : -lambdaMinus ν S =
      1 / (2 * ν ^ 2 * S) + Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) := by
    rw [lambdaMinus_def]; ring
  have h1 : 0 ≤ 1 / (2 * ν ^ 2 * S) := by positivity
  have hsq : ν⁻¹ ^ 2 ≤ (1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2 := by
    rw [inv_pow, ← one_div]; linarith [sq_nonneg (1 / (2 * ν ^ 2 * S))]
  linarith [Real.sqrt_sq (inv_nonneg.mpr hν.le) ▸ Real.sqrt_le_sqrt hsq]

/-- For $\sigma = \sigma_-$, `relevantWaveDeriv ν κ S η X` decays to $0$ as $X \to -\infty$. -/
theorem tendsto_relevantWaveDeriv_atBot {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : Tendsto (relevantWaveDeriv ν κ S η) atBot (nhds 0) := by
  set Ξ := relevantXi ν κ S η
  have hexp : Tendsto (fun X ↦ η * Real.exp (lambdaPlus ν S * (X + Ξ))) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (lambdaPlus_pos hν hS)
      (tendsto_id.atBot_add tendsto_const_nhds))).const_mul η
  refine hexp.congr' ?_
  filter_upwards [eventually_le_atBot (-Ξ)] with X hX
  exact (relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη hX).symm

private lemma relevantWaveProfile_left_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) {X : ℝ} (hX : X ≤ -relevantXi ν κ S η) :
    relevantWaveProfile ν κ S η X = (-κ - η / lambdaPlus ν S) +
      (η / lambdaPlus ν S) * Real.exp (lambdaPlus ν S * (X + relevantXi ν κ S η)) := by
  set Ξ := relevantXi ν κ S η; set lp := lambdaPlus ν S
  have hlp : lp ≠ 0 := (lambdaPlus_pos hν hS).ne'
  rw [relevantWaveProfile_def, travelingWaveProfile_def, waveProfileOfDeriv_eq_neg_kappa_sub,
    ← relevantWaveDeriv_def]
  have hcongr : ∫ Y in X..(-Ξ), relevantWaveDeriv ν κ S η Y =
      ∫ Y in X..(-Ξ), η * Real.exp (lp * (Y + Ξ)) :=
    intervalIntegral.integral_congr fun Y hY ↦
      relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη ((Set.uIcc_of_le hX ▸ hY).2)
  have hhd : ∀ Y ∈ Set.uIcc X (-Ξ),
      HasDerivAt (fun Z ↦ (η / lp) * Real.exp (lp * (Z + Ξ))) (η * Real.exp (lp * (Y + Ξ))) Y :=
    fun Y _ ↦ (((((hasDerivAt_id' Y).add_const Ξ).const_mul lp).exp).const_mul
      (η / lp)).congr_deriv (by field_simp)
  have hint : Continuous fun Y : ℝ ↦ η * Real.exp (lp * (Y + Ξ)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hint.intervalIntegrable X (-Ξ)),
    show -Ξ + Ξ = (0 : ℝ) by ring, mul_zero, Real.exp_zero, mul_one]; ring

/-- For $\sigma = \sigma_-$, `relevantWaveProfile ν κ S η` tends to $-\kappa - \eta / \lambda_+$
as $X \to -\infty$. -/
theorem tendsto_relevantWaveProfile_atBot {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    Tendsto (relevantWaveProfile ν κ S η) atBot (nhds (-κ - η / lambdaPlus ν S)) := by
  set Ξ := relevantXi ν κ S η
  have hexp : Tendsto (fun X ↦ (-κ - η / lambdaPlus ν S) +
      (η / lambdaPlus ν S) * Real.exp (lambdaPlus ν S * (X + Ξ))) atBot
      (nhds (-κ - η / lambdaPlus ν S)) := by
    simpa using (tendsto_const_nhds (x := -κ - η / lambdaPlus ν S)).add
      ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (lambdaPlus_pos hν hS)
        (tendsto_id.atBot_add tendsto_const_nhds))).const_mul (η / lambdaPlus ν S))
  refine hexp.congr' ?_
  filter_upwards [eventually_le_atBot (-Ξ)] with X hX
  exact (relevantWaveProfile_left_eq hν hκ₀ hκ₁ hS hη hX).symm

/-! ### 5. Klein-Four Reflected Traveling-Wave Families -/

/-- Space-and-value reflection $(t, x) \mapsto -U(-x + S t)$ solves `\label{PDE}` + `\label{trilin}`
with positive speed $+S$. -/
theorem isViscousDiffusionSol_reflectBoth_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ)
      (fun t x ↦ -travelingWaveProfile ν κ S Ξ σ (-x + S * t)) :=
  (isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ).reflectBoth

/-- Strict spatial monotonicity of the right-moving wave $x \mapsto -U(-x + S t)$. -/
theorem strictMono_reflectBoth_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) (t : ℝ) :
    StrictMono (fun x ↦ -travelingWaveProfile ν κ S Ξ σ (-x + S * t)) := fun _ _ hxy ↦
  neg_lt_neg (strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ (by linarith))

/-- Single-interface property with $\xi_\pm(t) = S t \pm \Xi$ for $(t, x) \mapsto -U(-x + S t)$. -/
theorem isSingleInterface_reflectBoth_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsSingleInterface κ (fun t ↦ S * t - Ξ) (fun t ↦ S * t + Ξ)
      (fun t x ↦ -travelingWaveProfile ν κ S Ξ σ (-x + S * t)) := by
  have hShape := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ
  refine ⟨fun _ ↦ by linarith,
    fun t x hx ↦ by linarith [hShape.2.2.2.2 (-x + S * t) (by linarith)],
    fun t x hx ↦ ?_, fun t x hx ↦ by linarith [hShape.2.2.1 (-x + S * t) (by linarith)]⟩
  have hm := hShape.2.2.2.1 (-x + S * t) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- Value negation $(t, x) \mapsto -U(x + S t)$ solves `\label{PDE}` + `\label{trilin}` with speed
$-S$. -/
theorem isViscousDiffusionSol_negValue_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ)
      (fun t x ↦ -travelingWaveProfile ν κ S Ξ σ (x + S * t)) :=
  (isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ).negValue

/-- Strict spatial antitonicity (`StrictAnti`) of $x \mapsto -U(x + S t)$. -/
theorem strictAnti_negValue_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) (t : ℝ) :
    StrictAnti (fun x ↦ -travelingWaveProfile ν κ S Ξ σ (x + S * t)) := fun _ _ hxy ↦
  neg_lt_neg (strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ (by linarith))

/-- Phase-region bounds for $(t, x) \mapsto -U(x + S t)$ across $x = -S t \pm \Xi$. -/
theorem negValue_travelingWaveProfile_phase_bounds {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    (∀ t x, x ≤ -S * t - Ξ → κ ≤ -travelingWaveProfile ν κ S Ξ σ (x + S * t)) ∧
      (∀ t x, x ∈ Set.Icc (-S * t - Ξ) (-S * t + Ξ) →
        -travelingWaveProfile ν κ S Ξ σ (x + S * t) ∈ Set.Icc (-κ) κ) ∧
      (∀ t x, -S * t + Ξ ≤ x → -travelingWaveProfile ν κ S Ξ σ (x + S * t) ≤ -κ) := by
  have hShape := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ
  refine ⟨fun t x hx ↦ by linarith [hShape.2.2.1 (x + S * t) (by linarith)],
    fun t x hx ↦ ?_, fun t x hx ↦ by linarith [hShape.2.2.2.2 (x + S * t) (by linarith)]⟩
  have hm := hShape.2.2.2.1 (x + S * t) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- Spatial reflection $(t, x) \mapsto U(-x + S t)$ solves `\label{PDE}` + `\label{trilin}` with
positive speed $+S$. -/
theorem isViscousDiffusionSol_reflectSpace_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    IsViscousDiffusionSol ν (trilinPhiPrime κ)
      (fun t x ↦ travelingWaveProfile ν κ S Ξ σ (-x + S * t)) :=
  (isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ).reflectSpace

/-- Strict spatial antitonicity (`StrictAnti`) of $x \mapsto U(-x + S t)$. -/
theorem strictAnti_reflectSpace_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) (t : ℝ) :
    StrictAnti (fun x ↦ travelingWaveProfile ν κ S Ξ σ (-x + S * t)) := fun _ _ hxy ↦
  strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ (by linarith)

/-- Phase-region bounds for $(t, x) \mapsto U(-x + S t)$ across $x = S t \pm \Xi$. -/
theorem reflectSpace_travelingWaveProfile_phase_bounds {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    (∀ t x, x ≤ S * t - Ξ → κ ≤ travelingWaveProfile ν κ S Ξ σ (-x + S * t)) ∧
      (∀ t x, x ∈ Set.Icc (S * t - Ξ) (S * t + Ξ) →
        travelingWaveProfile ν κ S Ξ σ (-x + S * t) ∈ Set.Icc (-κ) κ) ∧
      (∀ t x, S * t + Ξ ≤ x → travelingWaveProfile ν κ S Ξ σ (-x + S * t) ≤ -κ) := by
  have hShape := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ
  exact ⟨fun t x hx ↦ hShape.2.2.2.2 (-x + S * t) (by linarith),
    fun t x hx ↦ hShape.2.2.2.1 (-x + S * t) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    fun t x hx ↦ hShape.2.2.1 (-x + S * t) (by linarith)⟩

end Papers.arxiv_2311_11573
