module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.SemigroupSpectral
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.OperatorSemigroup.Regularity
public import Mathlib.Basic.Real.Sign
public import Mathlib.Basic.Sign.Defs

import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Analysis.Semigroups.Duhamel
import PaperLib.Analysis.Semigroups.ResolventPerturbation
import PaperLib.Analysis.Spectral.RieszPerturbation
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Ordered Spectral Radius Continuity, Perturbation Permanence, and Thieme's Resolvent Sign Theorem

This module proves the ordered Banach spectral radius domination inequality, operator-norm
continuity of the Gelfand spectral radius at compact operators, permanence of semigroup positivity
and immediate compactness under bounded perturbations, and Thieme's (2009) resolvent-positive sign
equivalence (SIAP Theorem 3.5) for positive immediately compact `C₀`-semigroups used in Section 3
of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `gelfandRadius_le_of_isNormalCone_of_nonneg_le`,
  `gelfandRadius_le_one_of_isNormalCone_of_mem_interior_of_le`: ordered spectral radius domination
  and order-unit bound `K z ≤ z ⟹ gelfandRadius K ≤ 1`.
* `continuousAt_gelfandRadius_of_isCompactOperator`: `T ↦ gelfandRadius T` is continuous at every
  compact operator `T₀ : E →L[ℝ] E`.
* `isPositive_of_generator_eq_vadd`, `isImmediatelyCompact_of_generator_eq_vadd`: permanence of
  positivity and immediate compactness under bounded perturbations `B +ᵥ S.generator`.
* `zero_mem_resolventSet_generator_of_growthBound_lt_zero`,
  `spectralBound_generator_eq_growthBound_of_generator_eq_vadd`,
  `complexSpectralBound_complexify_eq_spectralBound_of_generator_eq_vadd`: generator resolvent and
  complex/real spectral bound identities for positive bounded perturbations of immediately compact
  positive semigroups.
* `growthBound_lt_zero_iff_gelfandRadius_resolvent_lt_one`,
  `growthBound_eq_zero_iff_gelfandRadius_resolvent_eq_one`,
  `zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent`,
  `spectralBound_lt_zero_iff_gelfandRadius_resolvent_lt_one`,
  `spectralBound_eq_zero_iff_gelfandRadius_resolvent_eq_one`,
  `zero_lt_spectralBound_iff_one_lt_gelfandRadius_resolvent`,
  `sign_growthBound_eq_sign_gelfandRadius_resolvent_sub_one`,
  `sign_spectralBound_eq_sign_gelfandRadius_resolvent_sub_one`,
  `realSign_toReal_growthBound_eq_realSign_gelfandRadius_resolvent_sub_one`,
  `realSign_toReal_spectralBound_eq_realSign_gelfandRadius_resolvent_sub_one`:
  Thieme's (2009) Theorem 3.5 sign equivalences comparing `s(C + B) = ω₀(S_A)` with
  `r(C (-B)⁻¹) - 1`.

## Source correspondence

* `main.tex`, Section 3 (lines 482–488, 527–534): application of
  Thieme (2009, SIAP Theorem 3.5) to positive bounded perturbations `A = C + B` with `s(B) < 0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open TauCeti TauCeti.Semigroups

section OrderedSpectralRadius

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]

/-- Monotonicity of the Gelfand spectral radius for dominated positive operators on a real Banach
space with a closed generating normal cone: if `0 ≤ B x ≤ A x` for all `x ≥ 0`, then
`gelfandRadius B ≤ gelfandRadius A`. -/
theorem gelfandRadius_le_of_isNormalCone_of_nonneg_le {B A : X →L[ℝ] X}
    (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (hBA : ∀ x : X, 0 ≤ x → 0 ≤ B x ∧ B x ≤ A x) :
    gelfandRadius B ≤ gelfandRadius A := by
  obtain ⟨c, hc_pos, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone isClosed_Ici hgen
  obtain ⟨C, hC_pos, hC⟩ := hnorm
  have hA_mono : Monotone A :=
    (show IsPositiveLinearMap A from fun x hx ↦ (hBA x hx).1.trans (hBA x hx).2).monotone
  have hpow : ∀ (n : ℕ) (u : X), 0 ≤ u → 0 ≤ (B ^ n) u ∧ (B ^ n) u ≤ (A ^ n) u := fun n ↦ by
    induction n with
    | zero =>
      intro u hu
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact ⟨hu, le_rfl⟩
    | succ n ih =>
      intro u hu
      obtain ⟨hB0, hBA_n⟩ := ih u hu
      simp only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact ⟨(hBA _ hB0).1, (hBA _ hB0).2.trans (hA_mono hBA_n)⟩
  refine gelfandRadius_le_of_norm_pow_le (C * c) fun n ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound (B ^ n)
    (mul_nonneg (mul_nonneg hC_pos.le hc_pos.le) (norm_nonneg _)) fun x ↦ ?_
  obtain ⟨y, z, hy, hz, rfl, hyz⟩ := hdecomp x
  have hBy : ‖(B ^ n) y‖ ≤ C * (‖A ^ n‖ * ‖y‖) :=
    (hC _ _ (hpow n y hy).1 (hpow n y hy).2).trans
      (mul_le_mul_of_nonneg_left ((A ^ n).le_opNorm y) hC_pos.le)
  have hBz : ‖(B ^ n) z‖ ≤ C * (‖A ^ n‖ * ‖z‖) :=
    (hC _ _ (hpow n z hz).1 (hpow n z hz).2).trans
      (mul_le_mul_of_nonneg_left ((A ^ n).le_opNorm z) hC_pos.le)
  calc ‖(B ^ n) (y - z)‖
      = ‖(B ^ n) y - (B ^ n) z‖ := by rw [map_sub]
    _ ≤ ‖(B ^ n) y‖ + ‖(B ^ n) z‖ := norm_sub_le _ _
    _ ≤ C * (‖A ^ n‖ * ‖y‖) + C * (‖A ^ n‖ * ‖z‖) := add_le_add hBy hBz
    _ = C * ‖A ^ n‖ * (‖y‖ + ‖z‖) := by ring
    _ ≤ C * ‖A ^ n‖ * (c * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left hyz (mul_nonneg hC_pos.le (norm_nonneg _))
    _ = C * c * ‖A ^ n‖ * ‖y - z‖ := by ring

end OrderedSpectralRadius

section OrderedUnitRadius

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- If `K : X →L[ℝ] X` is a positive operator on an ordered real normed space with a normal cone,
and `K z ≤ z` for an interior cone point `z ∈ interior {x : X | 0 ≤ x}`, then
`gelfandRadius K ≤ 1`. -/
theorem gelfandRadius_le_one_of_isNormalCone_of_mem_interior_of_le
    {K : X →L[ℝ] X} (hnorm : IsNormalCone X) (hK_pos : IsPositiveLinearMap K)
    {z : X} (hz_int : z ∈ interior {x : X | 0 ≤ x}) (hK_le_z : K z ≤ z) :
    gelfandRadius K ≤ 1 := by
  have hz_nn : 0 ≤ z := interior_subset hz_int
  have hpow_le : ∀ n : ℕ, 0 ≤ (K ^ n) z ∧ (K ^ n) z ≤ z := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact ⟨hz_nn, le_rfl⟩
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact ⟨hK_pos ih.1, (hK_pos.monotone ih.2).trans hK_le_z⟩
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
  obtain ⟨C_n, hCn_pos, hCn⟩ := hnorm
  set ρ : ℝ := r₁ / 2
  have hρ_pos : 0 < ρ := half_pos hr₁_pos
  have hpow_norm : ∀ n : ℕ, ‖K ^ n‖ ≤ (3 * C_n * ‖z‖ + 1) / ρ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    by_cases hy0 : y = 0
    · subst hy0; rw [map_zero, norm_zero, mul_zero]
    have hnorm_y_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set y' : X := (ρ / ‖y‖) • y
    have hy'_norm : ‖y'‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ_pos hnorm_y_pos),
        div_mul_cancel₀ _ hnorm_y_pos.ne']
    have hzy_nn : 0 ≤ z + y' := interior_subset (hr₁_ball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hy'_norm]; exact half_lt_self hr₁_pos)
    have hzy_le : z + y' ≤ (2 : ℝ) • z := by
      have hzmy : 0 ≤ z - y' := interior_subset (hr₁_ball <| by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hy'_norm]
        exact half_lt_self hr₁_pos)
      rw [two_smul]
      calc z + y' ≤ z + y' + (z - y') := le_add_of_nonneg_right hzmy
        _ = z + z := by abel
    have hK_pow_pos : IsPositiveLinearMap (K ^ n) := by
      clear hpow_le hy0 hnorm_y_pos y' hy'_norm hzy_nn hzy_le
      induction n with
      | zero =>
        intro x hx; rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
        exact hx
      | succ k ih =>
        intro x hx; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact hK_pos (ih hx)
    have hn1 : ‖(K ^ n) (z + y')‖ ≤ C_n * ‖(2 : ℝ) • z‖ := hCn _ _ (hK_pow_pos hzy_nn) <| by
      have h1 := hK_pow_pos.monotone hzy_le
      rw [map_smul] at h1
      exact h1.trans (smul_le_smul_of_nonneg_left (hpow_le n).2 zero_le_two)
    have hn2 : ‖(K ^ n) z‖ ≤ C_n * ‖z‖ := hCn _ _ (hpow_le n).1 (hpow_le n).2
    have hn_y' : ‖(K ^ n) y'‖ ≤ 3 * C_n * ‖z‖ := by
      rw [show (K ^ n) y' = (K ^ n) (z + y') - (K ^ n) z by rw [map_add, add_sub_cancel_left]]
      calc ‖(K ^ n) (z + y') - (K ^ n) z‖
          ≤ ‖(K ^ n) (z + y')‖ + ‖(K ^ n) z‖ := norm_sub_le _ _
        _ ≤ C_n * ‖(2 : ℝ) • z‖ + C_n * ‖z‖ := add_le_add hn1 hn2
        _ = 3 * C_n * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]; ring
    have hscale : (K ^ n) y = (‖y‖ / ρ) • (K ^ n) y' := by
      dsimp only [y']; rw [map_smul, smul_smul, show (‖y‖ / ρ) * (ρ / ‖y‖) = 1 by field_simp,
        one_smul]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hnorm_y_pos hρ_pos)]
    calc (‖y‖ / ρ) * ‖(K ^ n) y'‖ ≤ (‖y‖ / ρ) * (3 * C_n * ‖z‖) :=
          mul_le_mul_of_nonneg_left hn_y' (div_nonneg hnorm_y_pos.le hρ_pos.le)
      _ ≤ (‖y‖ / ρ) * (3 * C_n * ‖z‖ + 1) := by gcongr; linarith
      _ = (3 * C_n * ‖z‖ + 1) / ρ * ‖y‖ := by ring
  set M : ℝ := (3 * C_n * ‖z‖ + 1) / ρ
  have hM : 0 < M := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ M ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow hM.ne').tendsto' 0 1 (Real.rpow_zero M)).comp
      tendsto_inv_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius K) hlim ?_
  filter_upwards [eventually_ne_atTop 0] with n _
  exact Real.rpow_le_rpow (norm_nonneg _) (hpow_norm n) (inv_nonneg.mpr (Nat.cast_nonneg n))

end OrderedUnitRadius

section SpectralRadiusContinuity

private lemma norm_le_gelfandRadius_of_mem_spectrum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} {μ : ℂ} (hμ : μ ∈ spectrum ℂ a) : ‖μ‖ ≤ gelfandRadius a := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius a) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hμ
  rw [← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg a)).mp hle

private lemma continuousAt_gelfandRadius_complex_of_isCompactOperator
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S₀ : Z →L[ℂ] Z} (hS₀ : IsCompactOperator (S₀ : Z → Z)) :
    ContinuousAt (fun S : Z →L[ℂ] Z ↦ gelfandRadius S) S₀ := by
  by_cases hsub : Subsingleton Z
  · have hconst : (fun S : Z →L[ℂ] Z ↦ gelfandRadius S) = fun _ ↦ 0 := funext fun S ↦ by
      rw [show S = 0 from ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _, gelfandRadius_zero]
    rw [hconst]
    exact continuousAt_const
  have hnt_Z : Nontrivial Z := not_subsingleton_iff_nontrivial.mp hsub
  have : Nontrivial (Z →L[ℂ] Z) := by
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    exact ⟨1, 0, fun h0 ↦ hz (by simpa using congrArg (fun L : Z →L[ℂ] Z ↦ L z) h0)⟩
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases eq_or_lt_of_le (gelfandRadius_nonneg S₀) with hr0 | hr_pos
    · exact Eventually.of_forall fun S ↦ (hr0 ▸ ha).trans_le (gelfandRadius_nonneg S)
    obtain ⟨μ₀, hμ₀_spec, hμ₀_nn⟩ := spectrum.exists_nnNorm_eq_spectralRadius S₀
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hμ₀_nn
    have hμ₀_norm : ‖μ₀‖ = gelfandRadius S₀ := by
      simpa [ENNReal.toReal_ofReal hr_pos.le] using congrArg ENNReal.toReal hμ₀_nn
    have hS₀_esr : S₀.essentialSpectralRadiusReal = 0 :=
      ContinuousLinearMap.essentialSpectralRadiusReal_of_isCompactOperator hS₀
    have hiso : (S₀.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ₀ :=
      ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ₀_spec
        (by rw [hS₀_esr, hμ₀_norm]; exact hr_pos)
    rw [LinearPMap.isIsolatedSpectralPoint_iff] at hiso
    obtain ⟨r₀, hr₀_pos, hball₀⟩ := hiso
    set ε : ℝ := gelfandRadius S₀ - a with hε_def
    have hε_pos : 0 < ε := sub_pos.mpr ha
    set ρ : ℝ := min (r₀ / 2) (ε / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hr₀_pos) (half_pos hε_pos)
    have hρ_lt_r₀ : ρ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    have hρ_lt_ε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    let C : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle μ₀ ρ
    have hC : (S₀.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C :=
      LinearPMap.isSpectralCycle_circleCycle hball₀ hρ_pos hρ_lt_r₀
    have hP₀_ne : (S₀.toLinearMap.toPMap ⊤).rieszProjection C ≠ 0 :=
      LinearPMap.rieszProjection_ne_zero_of_nonempty hC (Set.singleton_nonempty μ₀)
    have hC_res : TauCeti.Contour.Cycle.IsIn C (resolventSet ℂ S₀) :=
      TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
        (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff S₀ z).mp
          (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
    have hev_ne : ∀ᶠ S : Z →L[ℂ] Z in 𝓝 S₀, (S.toLinearMap.toPMap ⊤).rieszProjection C ≠ 0 :=
      (ContinuousLinearMap.tendsto_rieszProjection_of_tendsto (A := fun S : Z →L[ℂ] Z ↦ S)
        (l := 𝓝 S₀) tendsto_id hC_res).eventually (isOpen_ne.mem_nhds hP₀_ne)
    have hev_cyc := ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto
      (A := fun S : Z →L[ℂ] Z ↦ S) (l := 𝓝 S₀) tendsto_id hC
    filter_upwards [hev_ne, hev_cyc] with S hP_ne hSC
    have hW_ne : (spectrum ℂ S ∩ {z : ℂ | z ∉ TauCeti.Contour.Cycle.trace C ∧
        TauCeti.Contour.Cycle.windingNumber z C = 1}).Nonempty := by
      by_contra hW_empty
      rw [Set.not_nonempty_iff_eq_empty] at hW_empty
      rw [hW_empty] at hSC
      exact hP_ne ((LinearPMap.rieszProjection_eq_of_isSpectralCycle hSC
        (LinearPMap.isSpectralCycle_empty_zero _)).trans (LinearPMap.rieszProjection_zero _))
    obtain ⟨z, hz_spec, _, hz_wind⟩ := hW_ne
    have hdist_le : dist z μ₀ ≤ ρ := by
      by_contra! hfar
      exact one_ne_zero (hz_wind.symm.trans
        (TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ_pos.le hfar))
    have htri : ‖μ₀‖ ≤ ‖z‖ + dist z μ₀ := by
      calc ‖μ₀‖ = ‖z + (μ₀ - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖μ₀ - z‖ := norm_add_le _ _
        _ = ‖z‖ + dist z μ₀ := by rw [dist_comm, dist_eq_norm]
    have hz_le : ‖z‖ ≤ gelfandRadius S := norm_le_gelfandRadius_of_mem_spectrum hz_spec
    linarith [hε_def, hμ₀_norm, hdist_le, hρ_lt_ε, htri, hz_le]
  · have hspec_sub : spectrum ℂ S₀ ⊆ Metric.ball (0 : ℂ) b := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_le_gelfandRadius_of_mem_spectrum hz).trans_lt hb
    filter_upwards [upperHemicontinuous_spectrum ℂ (Z →L[ℂ] Z) S₀ (Metric.ball 0 b)
      (Metric.isOpen_ball.mem_nhdsSet.mpr hspec_sub)] with S hS
    have hS_sub : spectrum ℂ S ⊆ Metric.ball (0 : ℂ) b := subset_of_mem_nhdsSet hS
    obtain ⟨z, hz_spec, hz_nn⟩ := spectrum.exists_nnNorm_eq_spectralRadius S
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hz_nn
    have hz_norm : ‖z‖ = gelfandRadius S := by
      simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg S)] using congrArg ENNReal.toReal hz_nn
    rw [← hz_norm]
    simpa only [Metric.mem_ball, dist_zero_right] using hS_sub hz_spec

/-- Operator-norm continuity of the Gelfand spectral radius at any compact bounded linear operator
on a real Banach space. -/
theorem continuousAt_gelfandRadius_of_isCompactOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T₀ : E →L[ℝ] E} (hT₀ : IsCompactOperator (T₀ : E → E)) :
    ContinuousAt (fun T : E →L[ℝ] E ↦ gelfandRadius T) T₀ := by
  have hcomp : ContinuousAt
      (fun S : Complexification E →L[ℂ] Complexification E ↦ gelfandRadius S) T₀.complexify :=
    continuousAt_gelfandRadius_complex_of_isCompactOperator
      (IsCompactOperator.complexify (T := T₀) hT₀)
  have hclm : ContinuousAt (fun T : E →L[ℝ] E ↦ T.complexify) T₀ :=
    (ContinuousLinearMap.complexifyₗᵢ E E).continuous.continuousAt.congr
      (Eventually.of_forall ContinuousLinearMap.complexifyₗᵢ_apply)
  exact (hcomp.comp hclm).congr
    (Eventually.of_forall fun T ↦ ContinuousLinearMap.gelfandRadius_complexify T)

end SpectralRadiusContinuity

section BoundedPerturbationPermanence

/-- Positivity permanence under positive bounded perturbations: if `S` is a positive `C₀`-semigroup
on a real Banach space with a closed positive cone, `B : X →L[ℝ] X` is positive, and
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, then `T` is positive. -/
theorem isPositive_of_generator_eq_vadd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hS_pos : S.IsPositive) (hB_pos : IsPositiveLinearMap B)
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) :
    T.IsPositive := by
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
  set ω : ℝ := max ωT (ωS + MS * ‖B‖)
  refine StronglyContinuousSemigroup.isPositive_of_resolvent_nonneg isClosed_Ici
    (hbT.mono_omega (ω' := ω) (le_max_left _ _)) fun μ hμ x hx ↦ ?_
  have hMS_pos : 0 < MS := zero_lt_one.trans_le hbS.one_le
  have hμ_gt_B : ωS + MS * ‖B‖ < μ := (le_max_right _ _).trans_lt hμ
  have hμ_gt_ωS : ωS < μ := by nlinarith [norm_nonneg B]
  have hμ_res : μ ∈ S.generator.resolventSet := S.mem_resolventSet_generator hbS hμ_gt_ωS
  set r : ℝ := MS / (μ - ωS)
  have hr : ‖S.generator.resolvent μ‖ ≤ r := S.norm_generator_resolvent_le hbS hμ_gt_ωS
  have hBr : ‖B‖ * r < 1 := by
    dsimp only [r]
    rw [← mul_div_assoc, div_lt_one (sub_pos.mpr hμ_gt_ωS), mul_comm]
    linarith
  have hT_res : T.generator.resolvent μ =
      S.generator.resolvent μ * Ring.inverse (1 - B * S.generator.resolvent μ) := by
    rw [hgen]
    exact B.resolvent_vadd hμ_res hr hBr
  set K : X →L[ℝ] X := B * S.generator.resolvent μ
  have hK_norm : ‖K‖ < 1 :=
    (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hr (norm_nonneg B)).trans_lt hBr)
  have hR_pos : ∀ y : X, 0 ≤ y → 0 ≤ S.generator.resolvent μ y := fun y hy ↦
    StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hS_pos hbS hμ_gt_ωS hy
  have hK_pos : ∀ y : X, 0 ≤ y → 0 ≤ K y := fun y hy ↦ by
    dsimp only [K]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hB_pos (hR_pos y hy)
  have hK_pow_pos : ∀ (k : ℕ) (y : X), 0 ≤ y → 0 ≤ (K ^ k) y := fun k ↦ by
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      exact hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hK_pos _ (ih y hy)
  have hsum : HasSum (fun k : ℕ ↦ K ^ k) (Ring.inverse (1 - K)) :=
    hasSum_geom_series_inverse K hK_norm
  have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (K ^ k) x) atTop
      (𝓝 (Ring.inverse (1 - K) x)) :=
    (((ContinuousLinearMap.apply ℝ X x).continuous.tendsto _).comp
      hsum.tendsto_sum_nat).congr fun n ↦ by
        change (ContinuousLinearMap.apply ℝ X x) (∑ k ∈ Finset.range n, K ^ k) = _
        rw [map_sum]
        rfl
  have hinv_nn : 0 ≤ Ring.inverse (1 - K) x :=
    isClosed_Ici.mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun k _ ↦ hK_pow_pos k x hx)
  rw [hT_res, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact hR_pos _ hinv_nn

/-- Immediate compactness permanence under bounded perturbations: if `S` is immediately compact
on a real Banach space `X` and `T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator` with `B : X →L[ℝ] X`,
then `T` is immediately compact. -/
theorem isImmediatelyCompact_of_generator_eq_vadd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hS_comp : S.IsImmediatelyCompact)
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) :
    T.IsImmediatelyCompact := by
  rw [StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos]
  intro t ht
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
  set ω : ℝ := max (max ωS ωT) 0
  have hbS' : S.HasGrowthBound ω MS := hbS.mono_omega ((le_max_left _ _).trans (le_max_left _ _))
  have hbT' : T.HasGrowthBound ω MT := hbT.mono_omega ((le_max_right _ _).trans (le_max_left _ _))
  have hω_nn : 0 ≤ ω := le_max_right _ _
  have hMS_nn : 0 ≤ MS := zero_le_one.trans hbS.one_le
  have hMT_nn : 0 ≤ MT := zero_le_one.trans hbT.one_le
  set K_t : ℝ := MS * MT * ‖B‖ * Real.exp (ω * t)
  have hKt_nn : 0 ≤ K_t := by dsimp only [K_t]; positivity
  have hpt_bound : ∀ {r s : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ s) (_hrs : r + s ≤ t) (x : X),
      ‖S.realOperator r (B (T.realOperator s x))‖ ≤ K_t * ‖x‖ := fun {r s} hr hs hrs x ↦ by
    have hexp : Real.exp (ω * r) * Real.exp (ω * s) ≤ Real.exp (ω * t) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs hω_nn)
    calc ‖S.realOperator r (B (T.realOperator s x))‖
        ≤ ‖S.realOperator r‖ * ‖B (T.realOperator s x)‖ := (S.realOperator r).le_opNorm _
      _ ≤ (MS * Real.exp (ω * r)) * (‖B‖ * (‖T.realOperator s‖ * ‖x‖)) :=
          mul_le_mul (hbS'.bound r hr)
            ((B.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((T.realOperator s).le_opNorm x) (norm_nonneg B)))
            (norm_nonneg _) (by positivity)
      _ ≤ (MS * Real.exp (ω * r)) * (‖B‖ * ((MT * Real.exp (ω * s)) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbT'.bound s hs) (norm_nonneg x)) (norm_nonneg B))
            (by positivity)
      _ = MS * MT * ‖B‖ * (Real.exp (ω * r) * Real.exp (ω * s)) * ‖x‖ := by ring
      _ ≤ MS * MT * ‖B‖ * Real.exp (ω * t) * ‖x‖ := by gcongr
  let ε : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lt : ∀ n : ℕ, ε n < t := fun n ↦ by
    dsimp only [ε]
    exact div_lt_self ht (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hint_conv : ∀ (a : ℝ) (x : X), IntegrableOn
      (fun s ↦ S.realOperator (a - s) (B (T.realOperator s x))) (Set.Ioc 0 a) volume :=
    fun a x ↦
      ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        ((B.continuous.comp_continuousOn (T.realOperator_continuousOn_Ici x)).mono
          Icc_subset_Ici_self)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let Q : ℕ → X →L[ℝ] X := fun n ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∫ s in Set.Ioc 0 (t - ε n),
          S.realOperator (t - ε n - s) (B (T.realOperator s x))
        map_add' := fun x y ↦ by
          simp only [map_add]
          exact integral_add (hint_conv (t - ε n) x) (hint_conv (t - ε n) y)
        map_smul' := fun c x ↦ by
          simp only [map_smul, RingHom.id_apply]
          exact integral_smul c fun s ↦ S.realOperator (t - ε n - s) (B (T.realOperator s x)) }
      (K_t * t) fun x ↦ by
        have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
          fun s (hs : s ∈ Set.Ioc 0 (t - ε n)) ↦
            hpt_bound (sub_nonneg.mpr hs.2) hs.1.le (by linarith [hε_pos n]) x
        rw [Real.volume_real_Ioc_of_le (sub_nonneg.mpr (hε_lt n).le), sub_zero] at hbd
        calc ‖∫ s in Set.Ioc 0 (t - ε n), S.realOperator (t - ε n - s) (B (T.realOperator s x))‖
            ≤ K_t * ‖x‖ * (t - ε n) := hbd
          _ ≤ K_t * ‖x‖ * t :=
              mul_le_mul_of_nonneg_left (by linarith [hε_pos n]) (mul_nonneg hKt_nn (norm_nonneg x))
          _ = K_t * t * ‖x‖ := by ring
  let F : ℕ → X →L[ℝ] X := fun n ↦ S.realOperator t + (S.realOperator (ε n)).comp (Q n)
  have hS_t : IsCompactOperator (S.realOperator t : X → X) :=
    StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hS_comp t ht
  have hF_comp : ∀ n : ℕ, IsCompactOperator (F n : X → X) := fun n ↦ by
    have hS_ε : IsCompactOperator (S.realOperator (ε n) : X → X) :=
      StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hS_comp (ε n) (hε_pos n)
    have hprod : IsCompactOperator (((S.realOperator (ε n)).comp (Q n) : X →L[ℝ] X) : X → X) := by
      rw [ContinuousLinearMap.coe_comp]
      exact hS_ε.comp_clm (Q n)
    have hcoe : ((F n : X →L[ℝ] X) : X → X) =
        (S.realOperator t : X → X) +
          (((S.realOperator (ε n)).comp (Q n) : X →L[ℝ] X) : X → X) := by
      ext x; rfl
    rw [hcoe]
    exact hS_t.add hprod
  have hF_bound : ∀ n : ℕ, ‖F n - T.realOperator t‖ ≤ K_t * ε n := fun n ↦ by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKt_nn (hε_pos n).le) fun x ↦ ?_
    have hpush : S.realOperator (ε n) (Q n x) =
        ∫ s in Set.Ioc 0 (t - ε n), S.realOperator (t - s) (B (T.realOperator s x)) := by
      change S.realOperator (ε n) (∫ s in Set.Ioc 0 (t - ε n),
        S.realOperator (t - ε n - s) (B (T.realOperator s x))) = _
      rw [← (S.realOperator (ε n)).integral_comp_comm (hint_conv (t - ε n) x)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [← S.realOperator_add_apply (ε n) (t - ε n - s) (hε_pos n).le (sub_nonneg.mpr hs.2)]
      rw [show ε n + (t - ε n - s) = t - s by ring]
    have hsplit : (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x))) =
        (∫ s in Set.Ioc 0 (t - ε n), S.realOperator (t - s) (B (T.realOperator s x))) +
          ∫ s in Set.Ioc (t - ε n) t, S.realOperator (t - s) (B (T.realOperator s x)) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr (hε_lt n).le) (by linarith [hε_pos n])]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint_conv t x).mono_set (Set.Ioc_subset_Ioc_right (by linarith [hε_pos n])))
        ((hint_conv t x).mono_set (Set.Ioc_subset_Ioc_left (sub_nonneg.mpr (hε_lt n).le)))
    have hdiff : (T.realOperator t - F n) x =
        ∫ s in Set.Ioc (t - ε n) t, S.realOperator (t - s) (B (T.realOperator s x)) := by
      change T.realOperator t x - (S.realOperator t x + S.realOperator (ε n) (Q n x)) = _
      rw [StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht.le,
        S.duhamel_apply, hsplit, hpush]
      abel
    rw [hdiff]
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
      fun s (hs : s ∈ Set.Ioc (t - ε n) t) ↦
        hpt_bound (sub_nonneg.mpr hs.2)
          ((sub_nonneg.mpr (hε_lt n).le).trans hs.1.le) (by linarith) x
    rw [Real.volume_real_Ioc_of_le (by linarith [hε_pos n])] at hbd
    exact hbd.trans_eq (by ring)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        simp only [Function.comp_apply, hcast]
    simpa only [mul_zero] using (hinv.const_mul t).congr fun n ↦ by
      dsimp only [ε]; rw [mul_one_div]
  have hF_lim : Tendsto F atTop (𝓝 (T.realOperator t)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hF_bound
      (by simpa only [mul_zero] using hε_lim.const_mul K_t)
  exact isCompactOperator_of_tendsto hF_lim (Eventually.of_forall hF_comp)

end BoundedPerturbationPermanence

section ThiemeSIAP

private lemma isProperConvexCone_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X] :
    IsProperConvexCone {x : X | 0 ≤ x} :=
  ⟨isClosed_Ici,
    fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),
    le_rfl, fun _ hc _ hx ↦ smul_nonneg hc hx,
    fun _ hx hnx ↦ le_antisymm (neg_nonneg.mp hnx) hx⟩

private lemma isUnit_one_sub_of_gelfandRadius_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : E →L[ℝ] E} (hK : gelfandRadius K < 1) :
    IsUnit (1 - K) := by
  set ρ : ℝ := (gelfandRadius K + 1) / 2
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hK_lt : gelfandRadius K < ρ := by dsimp only [ρ]; linarith
  have hρ_nn : 0 ≤ ρ := (gelfandRadius_nonneg K).trans hK_lt.le
  obtain ⟨M, _, hMpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt K hK_lt
  have hsumm : Summable (fun n : ℕ ↦ K ^ n) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left M) hMpow
  have hK0 : Tendsto (fun n : ℕ ↦ K ^ n) atTop (𝓝 0) :=
    squeeze_zero_norm hMpow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul M
  have h1K : Tendsto (fun n : ℕ ↦ (1 : E →L[ℝ] E) - K ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hK0
  have hmul : (1 - K) * (∑' n : ℕ, K ^ n) = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_left (1 - K)).tendsto_sum_nat <|
      h1K.congr fun n ↦ by rw [← Finset.mul_sum, mul_neg_geom_sum]
  have hmul' : (∑' n : ℕ, K ^ n) * (1 - K) = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_right (1 - K)).tendsto_sum_nat <|
      h1K.congr fun n ↦ by rw [← Finset.sum_mul, geom_sum_mul_neg]
  exact ⟨⟨1 - K, ∑' n : ℕ, K ^ n, hmul, hmul'⟩, rfl⟩

private lemma exists_neg_hasGrowthBound_of_growthBound_lt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : StronglyContinuousSemigroup E} (hneg : S.growthBound < 0) :
    ∃ ω M : ℝ, ω < 0 ∧ S.HasGrowthBound ω M := by
  rw [S.growthBound_def] at hneg
  obtain ⟨_, ⟨ω, ⟨M, hb⟩, rfl⟩, hω⟩ := sInf_lt_iff.mp hneg
  exact ⟨ω, M, EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_zero] using hω), hb⟩

/-- If a `C₀`-semigroup on a real Banach space has negative growth bound, then `0` belongs to
the resolvent set of its infinitesimal generator. -/
theorem zero_mem_resolventSet_generator_of_growthBound_lt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : StronglyContinuousSemigroup E} (hneg : S.growthBound < 0) :
    (0 : ℝ) ∈ S.generator.resolventSet :=
  mem_resolventSet_of_spectralBound_lt
    (S.spectralBound_generator_le_growthBound.trans_lt (by simpa only [EReal.coe_zero] using hneg))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]

/-- For a positive bounded perturbation `S_A.generator = C +ᵥ S_B.generator` of a positive
immediately compact semigroup on an ordered Banach space with a solid closed cone,
`spectralBound S_A.generator = S_A.growthBound`. -/
theorem spectralBound_generator_eq_growthBound_of_generator_eq_vadd
    {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator) :
    spectralBound S_A.generator = S_A.growthBound := by
  have htot : IsTotalCone {x : X | 0 ≤ x} :=
    IsSolidCone.isTotalCone ⟨isProperConvexCone_nonneg, ⟨e, he⟩⟩
  have hSA_pos : S_A.IsPositive := isPositive_of_generator_eq_vadd hSB_pos hC_pos hgen
  have hSA_comp : S_A.IsImmediatelyCompact :=
    isImmediatelyCompact_of_generator_eq_vadd hSB_comp hgen
  exact spectralBound_generator_eq_growthBound_of_isPositive_of_isCompactOperator
    hSA_pos htot zero_lt_one
    (StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hSA_comp 1 zero_lt_one)

/-- For a positive bounded perturbation `S_A.generator = C +ᵥ S_B.generator` of a positive
immediately compact semigroup on an ordered Banach space with a solid closed cone, the complex
spectral bound `complexSpectralBound S_A.generator.complexify` coincides with the real spectral
bound `spectralBound S_A.generator` (and both equal `S_A.growthBound`). -/
theorem complexSpectralBound_complexify_eq_spectralBound_of_generator_eq_vadd
    {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator) :
    complexSpectralBound S_A.generator.complexify = spectralBound S_A.generator := by
  have hSA_comp : S_A.IsImmediatelyCompact :=
    isImmediatelyCompact_of_generator_eq_vadd hSB_comp hgen
  rw [complexSpectralBound_complexify_eq_growthBound_of_isCompactOperator S_A zero_lt_one
      (StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hSA_comp 1 zero_lt_one),
    spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]

omit [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X] in
private lemma continuousAt_gelfandRadius_mul_resolvent
    {S_B : StronglyContinuousSemigroup X} (hSB_comp : S_B.IsImmediatelyCompact)
    (C : X →L[ℝ] X) {lam : ℝ} (hlam : lam ∈ S_B.generator.resolventSet) :
    ContinuousAt (fun μ : ℝ ↦ gelfandRadius (C * S_B.generator.resolvent μ)) lam := by
  have hcomp_R : IsCompactOperator (S_B.generator.resolvent lam : X → X) :=
    hSB_comp.hasCompactResolvent_generator.isCompactOperator_resolvent hlam
  have hcomp_CR : IsCompactOperator ((C * S_B.generator.resolvent lam : X →L[ℝ] X) : X → X) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
    exact hcomp_R.clm_comp C
  have hres_cont : ContinuousAt S_B.generator.resolvent lam :=
    (S_B.generator.analyticOnNhd_resolvent lam hlam).continuousAt
  have hmul_cont : ContinuousAt (fun μ : ℝ ↦ C * S_B.generator.resolvent μ) lam :=
    (continuous_const.mul continuous_id :
      Continuous fun T : X →L[ℝ] X ↦ C * T).continuousAt.comp hres_cont
  exact (continuousAt_gelfandRadius_of_isCompactOperator hcomp_CR).tendsto.comp hmul_cont

private lemma gelfandRadius_mul_resolvent_anti
    (hgen_cone : IsGeneratingCone X) (hnorm : IsNormalCone X)
    {S_B : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    {ω_B M_B : ℝ} (hbB : S_B.HasGrowthBound ω_B M_B)
    {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    {lam₁ lam₂ : ℝ} (hlam₁ : ω_B < lam₁) (hlam₂ : ω_B < lam₂) (hle : lam₁ ≤ lam₂) :
    gelfandRadius (C * S_B.generator.resolvent lam₂) ≤
      gelfandRadius (C * S_B.generator.resolvent lam₁) := by
  have hmem₁ : lam₁ ∈ S_B.generator.resolventSet := S_B.mem_resolventSet_generator hbB hlam₁
  have hmem₂ : lam₂ ∈ S_B.generator.resolventSet := S_B.mem_resolventSet_generator hbB hlam₂
  refine gelfandRadius_le_of_isNormalCone_of_nonneg_le hgen_cone hnorm fun x hx ↦ ?_
  have hR₂ : 0 ≤ S_B.generator.resolvent lam₂ x :=
    StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hSB_pos hbB hlam₂ hx
  have hR_le : S_B.generator.resolvent lam₂ x ≤ S_B.generator.resolvent lam₁ x := by
    rw [← sub_nonneg, LinearPMap.resolvent_sub_resolvent_apply hmem₁ hmem₂ x]
    exact smul_nonneg (sub_nonneg.mpr hle)
      (StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hSB_pos hbB hlam₁ hR₂)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact ⟨hC_pos hR₂, hC_pos.monotone hR_le⟩

private lemma thieme_mem_spectrum_of_gelfandRadius_eq_one
    {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) {ω_B M_B : ℝ} (hbB : S_B.HasGrowthBound ω_B M_B)
    {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator)
    {lam : ℝ} (hlam : ω_B < lam)
    (hr : gelfandRadius (C * S_B.generator.resolvent lam) = 1) :
    lam ∈ LinearPMap.spectrum S_A.generator := by
  have htot : IsTotalCone {x : X | 0 ≤ x} :=
    IsSolidCone.isTotalCone ⟨isProperConvexCone_nonneg, ⟨e, he⟩⟩
  have hmem : lam ∈ S_B.generator.resolventSet := S_B.mem_resolventSet_generator hbB hlam
  have hcomp_CR : IsCompactOperator ((C * S_B.generator.resolvent lam : X →L[ℝ] X) : X → X) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
    exact (hSB_comp.hasCompactResolvent_generator.isCompactOperator_resolvent hmem).clm_comp C
  have hmaps : MapsTo (C * S_B.generator.resolvent lam) {x : X | 0 ≤ x} {x : X | 0 ≤ x} := by
    intro x hx
    change 0 ≤ (C * S_B.generator.resolvent lam) x
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hC_pos
      (StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hSB_pos hbB hlam hx)
  obtain ⟨u, _, hu_ne, hKu⟩ := ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius
    htot hcomp_CR hmaps (by rw [hr]; exact zero_lt_one)
  rw [hr, one_smul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hKu
  set v : X := S_B.generator.resolvent lam u
  have hv_ne : v ≠ 0 := fun hv0 ↦ hu_ne (by rw [← hKu, hv0, map_zero])
  have hv_domB : v ∈ S_B.generator.domain := S_B.generator.resolvent_mem_domain hmem u
  have hv_domA : v ∈ S_A.generator.domain := by
    rw [hgen, LinearPMap.vadd_domain]
    exact hv_domB
  have hv_eig : S_A.generator ⟨v, hv_domA⟩ = lam • v := by
    have hSA_eq : S_A.generator ⟨v, hv_domA⟩ = C v + S_B.generator ⟨v, hv_domB⟩ := by
      have hv_vadd : v ∈ ((C : X →ₗ[ℝ] X) +ᵥ S_B.generator).domain := by
        rwa [LinearPMap.vadd_domain]
      have hgr : S_A.generator.graph = ((C : X →ₗ[ℝ] X) +ᵥ S_B.generator).graph :=
        congrArg LinearPMap.graph hgen
      have hmem_g : (v, (S_A.generator ⟨v, hv_domA⟩ : X)) ∈
          ((C : X →ₗ[ℝ] X) +ᵥ S_B.generator).graph := by
        rw [← hgr]
        exact S_A.generator.mem_graph ⟨v, hv_domA⟩
      obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_g
      have hy_eq : y = ⟨v, hv_vadd⟩ := Subtype.ext hy1
      dsimp only at hy2
      rw [← hy2, hy_eq, LinearPMap.vadd_apply]
      exact congrArg (fun w : S_B.generator.domain ↦ C v + S_B.generator w) (Subtype.ext rfl)
    have hBv : S_B.generator ⟨v, hv_domB⟩ = lam • v - u := S_B.generator.apply_resolvent hmem u
    rw [hSA_eq, hKu, hBv]
    abel
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  exact hv_ne (congrArg Subtype.val
    (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨v, hv_domA⟩ hv_eig))

private lemma thieme_growthBound_lt_zero_of_lt
    (hnorm : IsNormalCone X) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) (hSB_neg : S_B.growthBound < 0)
    {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator)
    (hr : gelfandRadius (C * S_B.generator.resolvent 0) < 1) :
    S_A.growthBound < 0 := by
  have hgen_cone : IsGeneratingCone X := IsGeneratingCone.of_interior_nonneg_nonempty ⟨e, he⟩
  obtain ⟨ω_B, M_B, hωB_neg, hbB⟩ := exists_neg_hasGrowthBound_of_growthBound_lt_zero hSB_neg
  have hcont0 := continuousAt_gelfandRadius_mul_resolvent hSB_comp C
    (S_B.mem_resolventSet_generator hbB hωB_neg)
  have hgt_ωB : ∀ᶠ lam : ℝ in 𝓝 0, ω_B < lam := Ioi_mem_nhds hωB_neg
  have hev : ∀ᶠ lam : ℝ in 𝓝 0,
      ω_B < lam ∧ gelfandRadius (C * S_B.generator.resolvent lam) < 1 :=
    hgt_ωB.and (hcont0.eventually (Iio_mem_nhds hr))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hdist : dist (-δ) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
    exact half_lt_self hr_pos
  obtain ⟨hδ_gt_ωB, hfδ_lt⟩ := hr_ball hdist
  have hres_SA : ∀ lam : ℝ, -δ ≤ lam → lam ∈ S_A.generator.resolventSet := fun lam hle ↦ by
    have hlam_gt : ω_B < lam := hδ_gt_ωB.trans_le hle
    have hflam_lt : gelfandRadius (C * S_B.generator.resolvent lam) < 1 :=
      (gelfandRadius_mul_resolvent_anti hgen_cone hnorm hSB_pos hbB hC_pos
        hδ_gt_ωB hlam_gt hle).trans_lt hfδ_lt
    have hunit : IsUnit (1 - C * S_B.generator.resolvent lam) :=
      isUnit_one_sub_of_gelfandRadius_lt_one hflam_lt
    rw [hgen]
    exact (ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent
      C (S_B.mem_resolventSet_generator hbB hlam_gt) hunit).mem_resolventSet
  have hsb_le : spectralBound S_A.generator ≤ ((-δ : ℝ) : EReal) := by
    rw [spectralBound_def, sSup_le_iff]
    rintro _ ⟨lam, hspec, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    exact (LinearPMap.mem_spectrum_iff S_A.generator lam).mp hspec (hres_SA lam hgt.le)
  rw [← spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]
  refine hsb_le.trans_lt ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact neg_lt_zero.mpr hδ_pos

private lemma thieme_zero_lt_growthBound_of_one_lt
    {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) (hSB_neg : S_B.growthBound < 0)
    {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator)
    (hr : 1 < gelfandRadius (C * S_B.generator.resolvent 0)) :
    0 < S_A.growthBound := by
  obtain ⟨ω_B, M_B, hωB_neg, hbB⟩ := exists_neg_hasGrowthBound_of_growthBound_lt_zero hSB_neg
  have hMB_pos : 0 < M_B := zero_lt_one.trans_le hbB.one_le
  set Λ : ℝ := M_B * ‖C‖ + 1
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; nlinarith [norm_nonneg C]
  have hΛ_gt : ω_B < Λ := by dsimp only [Λ]; nlinarith [norm_nonneg C]
  have hfΛ_lt : gelfandRadius (C * S_B.generator.resolvent Λ) < 1 := by
    calc gelfandRadius (C * S_B.generator.resolvent Λ)
        ≤ ‖C * S_B.generator.resolvent Λ‖ := gelfandRadius_le_norm _
      _ ≤ ‖C‖ * ‖S_B.generator.resolvent Λ‖ := norm_mul_le _ _
      _ ≤ ‖C‖ * (M_B / (Λ - ω_B)) :=
          mul_le_mul_of_nonneg_left (S_B.norm_generator_resolvent_le hbB hΛ_gt) (norm_nonneg C)
      _ < 1 := by
          rw [← mul_div_assoc, div_lt_one (sub_pos.mpr hΛ_gt), mul_comm]
          dsimp only [Λ]
          linarith
  have hf_cont : ContinuousOn (fun μ : ℝ ↦ gelfandRadius (C * S_B.generator.resolvent μ))
      (Set.Icc 0 Λ) := fun μ hμ ↦
    (continuousAt_gelfandRadius_mul_resolvent hSB_comp C
      (S_B.mem_resolventSet_generator hbB (hωB_neg.trans_le hμ.1))).continuousWithinAt
  obtain ⟨lam, hlam_Ioo, hflam⟩ := intermediate_value_Ioo' hΛ_pos.le hf_cont ⟨hfΛ_lt, hr⟩
  have hspec : lam ∈ LinearPMap.spectrum S_A.generator :=
    thieme_mem_spectrum_of_gelfandRadius_eq_one he hSB_pos hSB_comp hbB hC_pos hgen
      (hωB_neg.trans hlam_Ioo.1) hflam
  have hle : (lam : EReal) ≤ S_A.growthBound :=
    (le_spectralBound_of_mem_spectrum hspec).trans S_A.spectralBound_generator_le_growthBound
  exact lt_of_lt_of_le (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hlam_Ioo.1) hle

private lemma thieme_growthBound_eq_zero_of_eq_one
    (hnorm : IsNormalCone X) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
    (hSB_comp : S_B.IsImmediatelyCompact) (hSB_neg : S_B.growthBound < 0)
    {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
    (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator)
    (hr : gelfandRadius (C * S_B.generator.resolvent 0) = 1) :
    S_A.growthBound = 0 := by
  obtain ⟨ω_B, M_B, hωB_neg, hbB⟩ := exists_neg_hasGrowthBound_of_growthBound_lt_zero hSB_neg
  have hge : 0 ≤ S_A.growthBound := by
    have hspec0 : (0 : ℝ) ∈ LinearPMap.spectrum S_A.generator :=
      thieme_mem_spectrum_of_gelfandRadius_eq_one he hSB_pos hSB_comp hbB hC_pos hgen hωB_neg hr
    simpa only [EReal.coe_zero] using
      (le_spectralBound_of_mem_spectrum hspec0).trans S_A.spectralBound_generator_le_growthBound
  refine le_antisymm ?_ hge
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ by
    dsimp only [α]
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hα_lt : ∀ n : ℕ, α n < 1 := fun n ↦ by
    dsimp only [α]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  choose S hS_gen hS_hb using fun n ↦ S_B.exists_generator_eq_vadd hbB (α n • C)
  have hr_n : ∀ n : ℕ, gelfandRadius ((S n).realOperator 1) < 1 := fun n ↦ by
    have hCn_pos : IsPositiveLinearMap (α n • C) := fun x hx ↦
      smul_nonneg (hα_pos n).le (hC_pos hx)
    have hrn : gelfandRadius ((α n • C) * S_B.generator.resolvent 0) < 1 := by
      rw [smul_mul_assoc, gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (hα_pos n), hr, mul_one]
      exact hα_lt n
    have hneg_n : (S n).growthBound < 0 :=
      thieme_growthBound_lt_zero_of_lt hnorm he hSB_pos hSB_comp hSB_neg hCn_pos (hS_gen n) hrn
    exact (growthBound_lt_zero_iff_gelfandRadius_lt_one (S n) zero_lt_one).mp hneg_n
  obtain ⟨ω_A, M_A, hbA⟩ := S_A.existsGrowthBound
  set ω₁ : ℝ := ω_B + M_B * ‖C‖
  set K_diff : ℝ := M_B * M_A * ‖C‖ * Real.exp (max ω₁ ω_A * 1)
  have hSn_diff : ∀ n : ℕ, ‖(S n).realOperator 1 - S_A.realOperator 1‖ ≤
      K_diff * (1 / ((n : ℝ) + 2)) := fun n ↦ by
    have hnorm_le : ‖α n • C‖ ≤ ‖C‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos n)]
      exact mul_le_of_le_one_left (norm_nonneg C) (hα_lt n).le
    have hω_le : ω_B + M_B * ‖α n • C‖ ≤ ω₁ := by
      dsimp only [ω₁]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_le (zero_le_one.trans hbB.one_le))
    have hb_n : (S n).HasGrowthBound ω₁ M_B := (hS_hb n).mono_omega hω_le
    have hgen_diff : S_A.generator =
        (((1 - α n) • C : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (S n).generator := by
      rw [hS_gen n, ← add_vadd, ← ContinuousLinearMap.toLinearMap_add, ← add_smul,
        sub_add_cancel, one_smul, hgen]
    have hbd := StronglyContinuousSemigroup.norm_realOperator_sub_le_of_generator_eq_vadd
      hgen_diff hb_n hbA zero_le_one
    have h1sub : 1 - α n = 1 / ((n : ℝ) + 2) := by dsimp only [α]; ring
    rw [h1sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)] at hbd
    rw [norm_sub_rev]
    exact hbd.trans_eq (by dsimp only [K_diff]; ring)
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      simp only [Function.comp_apply, hcast]
  have hSn_lim : Tendsto (fun n : ℕ ↦ (S n).realOperator 1) atTop (𝓝 (S_A.realOperator 1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hSn_diff
        (by simpa only [mul_zero] using hinv2.const_mul K_diff)
  have hSA_comp : IsCompactOperator (S_A.realOperator 1 : X → X) :=
    StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp
      (isImmediatelyCompact_of_generator_eq_vadd hSB_comp hgen) 1 zero_lt_one
  have hgr_lim : Tendsto (fun n : ℕ ↦ gelfandRadius ((S n).realOperator 1)) atTop
      (𝓝 (gelfandRadius (S_A.realOperator 1))) :=
    (continuousAt_gelfandRadius_of_isCompactOperator hSA_comp).tendsto.comp hSn_lim
  have hgr_le : gelfandRadius (S_A.realOperator 1) ≤ 1 :=
    le_of_tendsto hgr_lim (Eventually.of_forall fun n ↦ (hr_n n).le)
  by_contra! hpos
  exact hgr_le.not_gt ((zero_lt_growthBound_iff_one_lt_gelfandRadius S_A zero_lt_one).mp hpos)

section ThiemeSignEquivalences

variable (hnorm : IsNormalCone X) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
  {S_B S_A : StronglyContinuousSemigroup X} (hSB_pos : S_B.IsPositive)
  (hSB_comp : S_B.IsImmediatelyCompact) (hSB_neg : S_B.growthBound < 0)
  {C : X →L[ℝ] X} (hC_pos : IsPositiveLinearMap C)
  (hgen : S_A.generator = (C : X →ₗ[ℝ] X) +ᵥ S_B.generator)

include hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen

/-- **Thieme (2009) SIAP Theorem 3.5 (`< 0` branch)**: for a positive bounded perturbation
`S_A.generator = C +ᵥ S_B.generator` of a positive immediately compact `C₀`-semigroup with
`S_B.growthBound < 0` on an ordered Banach space with a solid normal closed cone,
`S_A.growthBound < 0` iff `gelfandRadius (C * S_B.generator.resolvent 0) < 1`. -/
theorem growthBound_lt_zero_iff_gelfandRadius_resolvent_lt_one :
    S_A.growthBound < 0 ↔ gelfandRadius (C * S_B.generator.resolvent 0) < 1 := by
  refine ⟨fun hSA ↦ ?_,
    thieme_growthBound_lt_zero_of_lt hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen⟩
  rcases lt_trichotomy (gelfandRadius (C * S_B.generator.resolvent 0)) 1 with hlt | heq | hgt
  · exact hlt
  · exact (hSA.ne (thieme_growthBound_eq_zero_of_eq_one hnorm he hSB_pos hSB_comp hSB_neg
      hC_pos hgen heq)).elim
  · exact (hSA.asymm (thieme_zero_lt_growthBound_of_one_lt he hSB_pos hSB_comp hSB_neg
      hC_pos hgen hgt)).elim

/-- **Thieme (2009) SIAP Theorem 3.5 (`= 0` branch)**: `S_A.growthBound = 0` iff
`gelfandRadius (C * S_B.generator.resolvent 0) = 1`. -/
theorem growthBound_eq_zero_iff_gelfandRadius_resolvent_eq_one :
    S_A.growthBound = 0 ↔ gelfandRadius (C * S_B.generator.resolvent 0) = 1 := by
  refine ⟨fun hSA ↦ ?_,
    thieme_growthBound_eq_zero_of_eq_one hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen⟩
  rcases lt_trichotomy (gelfandRadius (C * S_B.generator.resolvent 0)) 1 with hlt | heq | hgt
  · exact ((thieme_growthBound_lt_zero_of_lt hnorm he hSB_pos hSB_comp hSB_neg
      hC_pos hgen hlt).ne hSA).elim
  · exact heq
  · exact ((thieme_zero_lt_growthBound_of_one_lt he hSB_pos hSB_comp hSB_neg
      hC_pos hgen hgt).ne' hSA).elim

/-- **Thieme (2009) SIAP Theorem 3.5 (`> 0` branch)**: `0 < S_A.growthBound` iff
`1 < gelfandRadius (C * S_B.generator.resolvent 0)`. -/
theorem zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent :
    0 < S_A.growthBound ↔ 1 < gelfandRadius (C * S_B.generator.resolvent 0) := by
  refine ⟨fun hSA ↦ ?_,
    thieme_zero_lt_growthBound_of_one_lt he hSB_pos hSB_comp hSB_neg hC_pos hgen⟩
  rcases lt_trichotomy (gelfandRadius (C * S_B.generator.resolvent 0)) 1 with hlt | heq | hgt
  · exact (hSA.asymm (thieme_growthBound_lt_zero_of_lt hnorm he hSB_pos hSB_comp hSB_neg
      hC_pos hgen hlt)).elim
  · exact (hSA.ne' (thieme_growthBound_eq_zero_of_eq_one hnorm he hSB_pos hSB_comp hSB_neg
      hC_pos hgen heq)).elim
  · exact hgt

/-- **Thieme (2009) SIAP Theorem 3.5 (spectral bound, `< 0` branch)**:
`spectralBound S_A.generator < 0` iff `gelfandRadius (C * S_B.generator.resolvent 0) < 1`. -/
theorem spectralBound_lt_zero_iff_gelfandRadius_resolvent_lt_one :
    spectralBound S_A.generator < 0 ↔ gelfandRadius (C * S_B.generator.resolvent 0) < 1 := by
  rw [spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]
  exact growthBound_lt_zero_iff_gelfandRadius_resolvent_lt_one
    hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen

/-- **Thieme (2009) SIAP Theorem 3.5 (spectral bound, `= 0` branch)**:
`spectralBound S_A.generator = 0` iff `gelfandRadius (C * S_B.generator.resolvent 0) = 1`. -/
theorem spectralBound_eq_zero_iff_gelfandRadius_resolvent_eq_one :
    spectralBound S_A.generator = 0 ↔ gelfandRadius (C * S_B.generator.resolvent 0) = 1 := by
  rw [spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]
  exact growthBound_eq_zero_iff_gelfandRadius_resolvent_eq_one
    hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen

/-- **Thieme (2009) SIAP Theorem 3.5 (spectral bound, `> 0` branch)**:
`0 < spectralBound S_A.generator` iff `1 < gelfandRadius (C * S_B.generator.resolvent 0)`. -/
theorem zero_lt_spectralBound_iff_one_lt_gelfandRadius_resolvent :
    0 < spectralBound S_A.generator ↔ 1 < gelfandRadius (C * S_B.generator.resolvent 0) := by
  rw [spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]
  exact zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent
    hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen

/-- **Thieme (2009) SIAP Theorem 3.5 (`SignType.sign` form on `EReal`, growth bound)**:
`SignType.sign S_A.growthBound = SignType.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1)`
unconditionally (including when `S_A.growthBound = ⊥`). -/
theorem sign_growthBound_eq_sign_gelfandRadius_resolvent_sub_one :
    SignType.sign S_A.growthBound =
      SignType.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1) := by
  rcases lt_trichotomy (gelfandRadius (C * S_B.generator.resolvent 0)) 1 with hlt | heq | hgt
  · have hSA : S_A.growthBound < 0 :=
      (growthBound_lt_zero_iff_gelfandRadius_resolvent_lt_one
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr hlt
    rw [sign_neg hSA, sign_neg (sub_neg.mpr hlt)]
  · have hSA : S_A.growthBound = 0 :=
      (growthBound_eq_zero_iff_gelfandRadius_resolvent_eq_one
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr heq
    rw [hSA, heq, sub_self, sign_zero, sign_zero]
  · have hSA : 0 < S_A.growthBound :=
      (zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr hgt
    rw [sign_pos hSA, sign_pos (sub_pos.mpr hgt)]

/-- **Thieme (2009) SIAP Theorem 3.5 (`SignType.sign` form on `EReal`, spectral bound)**:
`SignType.sign (spectralBound S_A.generator) =
SignType.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1)`. -/
theorem sign_spectralBound_eq_sign_gelfandRadius_resolvent_sub_one :
    SignType.sign (spectralBound S_A.generator) =
      SignType.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1) := by
  rw [spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen]
  exact sign_growthBound_eq_sign_gelfandRadius_resolvent_sub_one
    hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen

/-- **Thieme (2009) SIAP Theorem 3.5 (`Real.sign` form, finite growth bound)**: when
`S_A.growthBound ≠ ⊥`,
`Real.sign S_A.growthBound.toReal = Real.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1)`.
-/
theorem realSign_toReal_growthBound_eq_realSign_gelfandRadius_resolvent_sub_one
    (hbot : S_A.growthBound ≠ ⊥) :
    Real.sign S_A.growthBound.toReal =
      Real.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1) := by
  rcases lt_trichotomy (gelfandRadius (C * S_B.generator.resolvent 0)) 1 with hlt | heq | hgt
  · have hSA : S_A.growthBound < 0 :=
      (growthBound_lt_zero_iff_gelfandRadius_resolvent_lt_one
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr hlt
    rw [Real.sign_of_neg (EReal.toReal_neg hSA hbot), Real.sign_of_neg (sub_neg.mpr hlt)]
  · have hSA : S_A.growthBound = 0 :=
      (growthBound_eq_zero_iff_gelfandRadius_resolvent_eq_one
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr heq
    rw [hSA, EReal.toReal_zero, heq, sub_self, Real.sign_zero]
  · have hSA : 0 < S_A.growthBound :=
      (zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent
        hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen).mpr hgt
    rw [Real.sign_of_pos (EReal.toReal_pos hSA S_A.growthBound_lt_top.ne),
      Real.sign_of_pos (sub_pos.mpr hgt)]

/-- **Thieme (2009) SIAP Theorem 3.5 (`Real.sign` form, finite spectral bound)**: when
`spectralBound S_A.generator ≠ ⊥`, `Real.sign (spectralBound S_A.generator).toReal =
Real.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1)`. -/
theorem realSign_toReal_spectralBound_eq_realSign_gelfandRadius_resolvent_sub_one
    (hbot : spectralBound S_A.generator ≠ ⊥) :
    Real.sign (spectralBound S_A.generator).toReal =
      Real.sign (gelfandRadius (C * S_B.generator.resolvent 0) - 1) := by
  have heq :=
    spectralBound_generator_eq_growthBound_of_generator_eq_vadd he hSB_pos hSB_comp hC_pos hgen
  rw [heq] at hbot ⊢
  exact realSign_toReal_growthBound_eq_realSign_gelfandRadius_resolvent_sub_one
    hnorm he hSB_pos hSB_comp hSB_neg hC_pos hgen hbot

end ThiemeSignEquivalences

end ThiemeSIAP

end Papers.arxiv_2302_12613

end
