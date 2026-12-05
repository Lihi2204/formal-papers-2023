module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.RadialPseudofunctionsND

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Local and Global Sobolev Regularity of Higher-Dimensional Radial Pseudofunctions

This module formalizes Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` (`Section 7`,
`main.tex`, lines 626–640) and the local `L^p` Nemytskii power
regularity (lines 619–623) of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to
semilinear wave equations of very low regularity"* (`arXiv:2302.13772`):

* `rem_HsPropertiesOfPseudofunctions2_a1`: for `1 ≤ n` and `-n < λ < 0`,
  `r^λ ∈ H^s_loc(ℝ^n) ↔ s < λ + n/2`.
* `rem_HsPropertiesOfPseudofunctions2_b`: for `1 ≤ n` and `-n < λ < 0`, both `r^λ` and `𝓕(r^λ)`
  are locally integrable functions and `r^λ ∈ H^s_loc(ℝ^n) ↔ s < λ + n/2`.
* `radPowFun_memLpLoc_and_pow_eq`: for `n ≥ 3`, `p ≥ 2`, `n < (n - 2) p`, and `λ = 2 / (1 - p)`,
  `r^λ ∈ L^p_loc(ℝ^n)`, `(r^λ)^p ∈ L^1_loc(ℝ^n)`, and `(r^λ)^p = r^{λ - 2}` a.e.
* `rem_HsPropertiesOfPseudofunctions2`: combined statement of
  Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` (`(a)(1)`, `(a)(2)`, `(b)`).

## Source correspondence

`main.tex` (Section 7):
* Lines 619–623: `radPowFun_memLpLoc_and_pow_eq`.
* Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` (lines 626–640):
  `rem_HsPropertiesOfPseudofunctions2_a1`, `rem_HsPropertiesOfPseudofunctions2_b`,
  `rem_HsPropertiesOfPseudofunctions2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section HigherDimSobolev

private lemma measurable_radPowFun (n : ℕ) (lam : ℂ) : Measurable (radPowFun n lam) := by
  have heq : radPowFun n lam = fun x : SpaceND n ↦
      if x = 0 then 0 else ((‖x‖ : ℝ) : ℂ) ^ lam := by
    ext x; exact radPowFun_def n lam x
  rw [heq]
  exact Measurable.ite (measurableSet_singleton (0 : SpaceND n)) measurable_const
    ((Complex.measurable_ofReal.comp measurable_norm).pow_const lam)

private lemma hrpow_div_two_sq {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : (a ^ (r / 2)) ^ 2 = a ^ r := by
  rw [← Real.rpow_natCast (a ^ (r / 2)) 2, ← Real.rpow_mul ha, Nat.cast_ofNat,
    div_mul_cancel₀ r two_ne_zero]

private lemma hrpow_sq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Nat.cast_ofNat]

/-- Helper: `‖ξ‖^β` is not integrable on `(Metric.ball (0 : SpaceND n) 2)ᶜ` when `-(n : ℝ) ≤ β`. -/
private lemma not_integrableOn_norm_rpow_compl_ball_two {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : -(n : ℝ) ≤ β) :
    ¬ IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ β) (Metric.ball (0 : SpaceND n) 2)ᶜ := by
  have := nontrivial_spaceND hn
  have hsph : volume (Metric.sphere (0 : SpaceND n) 2) = 0 :=
    Measure.addHaar_sphere volume (0 : SpaceND n) 2
  have hae_set :
      (Metric.ball (0 : SpaceND n) 2)ᶜ =ᵐ[volume] (Metric.closedBall (0 : SpaceND n) 2)ᶜ := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : (Metric.ball (0 : SpaceND n) 2)ᶜ \ (Metric.closedBall (0 : SpaceND n) 2)ᶜ ⊆
          Metric.sphere (0 : SpaceND n) 2 := by
        intro x hx
        simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
          not_lt, not_le] at hx
        simp only [Metric.mem_sphere]; linarith
      exact measure_mono_null hsub hsph
    · have hsub : (Metric.closedBall (0 : SpaceND n) 2)ᶜ \ (Metric.ball (0 : SpaceND n) 2)ᶜ =
          ∅ := by
        ext x; simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball,
          not_le, not_lt, mem_empty_iff_false, iff_false, not_and]
        intro h; exact h.le
      rw [hsub]; simp
  have hset_iff : IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ β) (Metric.ball (0 : SpaceND n) 2)ᶜ ↔
      IntegrableOn (fun x : SpaceND n ↦ ‖x‖ ^ β) (Metric.closedBall (0 : SpaceND n) 2)ᶜ :=
    ⟨fun h ↦ h.congr_set_ae hae_set.symm, fun h ↦ h.congr_set_ae hae_set⟩
  rw [hset_iff, TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := SpaceND n) (s := β) (R := 2) zero_lt_two, finrank_euclideanSpace_fin]
  linarith

private lemma integrableOn_norm_rpow_sub_left_ball {n : ℕ} {α : ℝ} (hα : -(n : ℝ) < α)
    (ξ : SpaceND n) :
    IntegrableOn (fun t : SpaceND n ↦ ‖ξ - t‖ ^ α) (Metric.ball ξ 1) := by
  have h1 : Integrable (fun u : SpaceND n ↦
      (Metric.ball (0 : SpaceND n) 1).indicator (fun y : SpaceND n ↦ ‖y‖ ^ α) u) volume :=
    (integrableOn_norm_rpow_ball hα).integrable_indicator measurableSet_ball
  have h2 := (h1.comp_add_left ξ).comp_neg
  rw [← integrable_indicator_iff measurableSet_ball]
  refine h2.congr (.of_forall fun t ↦ ?_)
  have hmem : (ξ + -t ∈ Metric.ball (0 : SpaceND n) 1) ↔ t ∈ Metric.ball ξ 1 := by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero, ← sub_eq_add_neg, norm_sub_rev]
  dsimp only
  by_cases ht : t ∈ Metric.ball ξ 1
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht), ← sub_eq_add_neg]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mp ht)]

private lemma integral_norm_rpow_sub_left_ball {n : ℕ} {α : ℝ} (ξ : SpaceND n) :
    (∫ t : SpaceND n in Metric.ball ξ 1, ‖ξ - t‖ ^ α) =
      ∫ u : SpaceND n in Metric.ball (0 : SpaceND n) 1, ‖u‖ ^ α := by
  have hsh := MeasureTheory.integral_sub_left_eq_self
    (fun u : SpaceND n ↦ (Metric.ball (0 : SpaceND n) 1).indicator
      (fun y : SpaceND n ↦ ‖y‖ ^ α) u) volume ξ
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, ← hsh]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hmem : (ξ - t ∈ Metric.ball (0 : SpaceND n) 1) ↔ t ∈ Metric.ball ξ 1 := by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero, norm_sub_rev]
  dsimp only
  by_cases ht : t ∈ Metric.ball ξ 1
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mp ht)]

private lemma integrable_schwartz_mul_radPowFun_sub {n : ℕ} {α : ℝ}
    (hα_gt : -(n : ℝ) < α) (hα_lt : α < 0) (φ : 𝓢(SpaceND n, ℂ)) (ξ : SpaceND n) :
    Integrable (fun t : SpaceND n ↦ φ t * radPowFun n (α : ℂ) (ξ - t)) volume := by
  obtain ⟨C0, hC0'⟩ := φ.decay' 0 0
  have hC0 : ∀ t : SpaceND n, ‖φ t‖ ≤ C0 := fun t ↦ by
    have h := hC0' t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hm : AEStronglyMeasurable
      (fun t : SpaceND n ↦ φ t * radPowFun n (α : ℂ) (ξ - t)) volume :=
    (φ.continuous.measurable.mul
      ((measurable_radPowFun n (α : ℂ)).comp
        (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball ξ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_norm_rpow_sub_left_ball hα_gt ξ).const_mul (max C0 0)).mono'
      hm.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine .of_forall fun t _ ↦ ?_
    by_cases hxt : ξ - t = 0
    · simp [hxt, Real.zero_rpow hα_lt.ne]
    · rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
      exact mul_le_mul_of_nonneg_right ((hC0 t).trans (le_max_left _ _))
        (Real.rpow_nonneg (norm_nonneg _) _)
  · refine φ.integrable.norm.integrableOn.mono' hm.restrict ?_
    rw [ae_restrict_iff' measurableSet_ball.compl]
    refine .of_forall fun t ht ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at ht
    have hxt : ξ - t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht hα_lt.le)

/-- Gamma-prefactor in `\mathcal{F}(r^\lambda)` for `-n < \lambda < 0`. -/
private def radPowFourierConst (n : ℕ) (lam : ℝ) : ℂ :=
  ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
    (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) / Complex.Gamma ((-lam / 2 : ℝ)))

private lemma radPowFourierConst_ne_zero {n : ℕ} {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    radPowFourierConst n lam ≠ 0 := by
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hGa : Complex.Gamma ((-lam / 2 : ℝ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGb : Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (div_ne_zero hGb hGa)

/-- Explicit convolution representative of `\mathcal{F}(\psi r^\lambda)` for `-n < \lambda < 0`. -/
private def radPowFourierConvRep (n : ℕ) (lam : ℝ) (ψ : 𝓢(SpaceND n, ℂ)) (ξ : SpaceND n) : ℂ :=
  radPowFourierConst n lam *
    ∫ t : SpaceND n, (𝓕 ψ) t * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) (ξ - t)

private lemma radPowFourierConvRep_pair {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) (ψ η : 𝓢(SpaceND n, ℂ)) :
    (𝓕 (TemperedDistribution.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (radPowTempered n lam))) η =
      ∫ ξ : SpaceND n, η ξ • radPowFourierConvRep n lam ψ ξ := by
  have := nontrivial_spaceND hn
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := by dsimp [α]; linarith
  let χ : 𝓢(SpaceND n, ℂ) :=
    𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η))
  have hχ_val : ∀ ξ : SpaceND n, χ ξ = ∫ t : SpaceND n, (𝓕 ψ) t * η (ξ + t) := fun ξ ↦ by
    have h1 : χ ξ =
        𝓕 (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η) : SpaceND n → ℂ) (-ξ) := by
      simpa [χ, SchwartzMap.fourierInv_coe] using
        Real.fourierInv_eq_fourier_neg
          (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η) : SpaceND n → ℂ) ξ
    rw [h1, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_smulLeftCLM_apply]
    congr 1; ext t
    have hη_inv : (𝓕 (𝓕 η)) (-ξ - t) = η (ξ + t) := by
      have h := Real.fourierInv_eq_fourier_neg ((𝓕 η : 𝓢(SpaceND n, ℂ)) : SpaceND n → ℂ) (ξ + t)
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
        ← SchwartzMap.fourier_coe] at h
      simpa [neg_add, sub_eq_add_neg, add_comm] using h.symm
    rw [hη_inv, smul_eq_mul]
  have h1 : (𝓕 (TemperedDistribution.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (radPowTempered n lam))) η =
      (𝓕 (radPowTempered n lam)) χ := by
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.fourier_apply]
    congr 1; exact (FourierTransform.fourier_fourierInv_eq _).symm
  rw [h1, fourier_radPowTempered hn hlam_gt hlam_lt, radPowTempered_eq_of_neg_dim_lt hn hα_gt,
    smul_apply, temperedOfPolyLocInt_apply, smul_eq_mul]
  simp_rw [hχ_val]
  let Mη : ℝ := (sSup (Set.range fun y : SpaceND n ↦ ‖η y‖)) *
      (∫ x : SpaceND n in Metric.ball (0 : SpaceND n) 1, ‖x‖ ^ α) + ∫ y : SpaceND n, ‖η y‖
  have hη_bdd : BddAbove (Set.range fun y : SpaceND n ↦ ‖η y‖) := by
    obtain ⟨C0, hC0'⟩ := η.decay' 0 0
    refine ⟨C0, by
      rintro _ ⟨y, rfl⟩
      have h := hC0' y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h⟩
  have hslice : ∀ t : SpaceND n,
      Integrable (fun x : SpaceND n ↦ η (x + t) * radPowFun n (α : ℂ) x) volume ∧
        (∫ x : SpaceND n, ‖η (x + t) * radPowFun n (α : ℂ) x‖) ≤ Mη := by
    intro t
    have hm_sl : AEStronglyMeasurable
        (fun x : SpaceND n ↦ η (x + t) * radPowFun n (α : ℂ) x) volume :=
      ((η.continuous.comp (continuous_id.add continuous_const)).measurable.mul
        (measurable_radPowFun n (α : ℂ))).aestronglyMeasurable
    have h1 : IntegrableOn (fun x : SpaceND n ↦ η (x + t) * radPowFun n (α : ℂ) x)
        (Metric.ball (0 : SpaceND n) 1) := by
      refine ((integrableOn_norm_rpow_ball hα_gt).const_mul
        (sSup (Set.range fun y : SpaceND n ↦ ‖η y‖))).mono' hm_sl.restrict ?_
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [ae_ne_zero_spaceND hn] with x hx _
      rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hx]
      exact mul_le_mul_of_nonneg_right (le_csSup hη_bdd ⟨x + t, rfl⟩)
        (Real.rpow_nonneg (norm_nonneg x) _)
    have h2 : IntegrableOn (fun x : SpaceND n ↦ η (x + t) * radPowFun n (α : ℂ) x)
        (Metric.ball (0 : SpaceND n) 1)ᶜ := by
      refine (η.integrable.norm.comp_add_right t).integrableOn.mono' hm_sl.restrict ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      refine .of_forall fun x hx ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx; linarith
      rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hx0]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα_lt.le)
    have hint : Integrable (fun x : SpaceND n ↦ η (x + t) * radPowFun n (α : ℂ) x) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
      exact h1.union h2
    refine ⟨hint, ?_⟩
    rw [← setIntegral_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl h1.norm h2.norm]
    have hb1 : (∫ x : SpaceND n in Metric.ball (0 : SpaceND n) 1,
        ‖η (x + t) * radPowFun n (α : ℂ) x‖) ≤
        (sSup (Set.range fun y : SpaceND n ↦ ‖η y‖)) *
          ∫ x : SpaceND n in Metric.ball (0 : SpaceND n) 1, ‖x‖ ^ α := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on h1.norm ((integrableOn_norm_rpow_ball hα_gt).const_mul _)
        measurableSet_ball fun x _ ↦ ?_
      by_cases hx : x = 0
      · subst hx; simp [Real.zero_rpow hα_lt.ne]
      · rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hx]
        exact mul_le_mul_of_nonneg_right (le_csSup hη_bdd ⟨x + t, rfl⟩)
          (Real.rpow_nonneg (norm_nonneg x) _)
    have hb2 : (∫ x : SpaceND n in (Metric.ball (0 : SpaceND n) 1)ᶜ,
        ‖η (x + t) * radPowFun n (α : ℂ) x‖) ≤ ∫ y : SpaceND n, ‖η y‖ := by
      calc (∫ x : SpaceND n in (Metric.ball (0 : SpaceND n) 1)ᶜ,
            ‖η (x + t) * radPowFun n (α : ℂ) x‖)
          ≤ ∫ x : SpaceND n in (Metric.ball (0 : SpaceND n) 1)ᶜ, ‖η (x + t)‖ := by
            refine setIntegral_mono_on h2.norm (η.integrable.norm.comp_add_right t).integrableOn
              measurableSet_ball.compl fun x hx ↦ ?_
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
            have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx; linarith
            rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hx0]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα_lt.le)
        _ ≤ ∫ x : SpaceND n, ‖η (x + t)‖ :=
            setIntegral_le_integral (η.integrable.norm.comp_add_right t)
              (.of_forall fun _ ↦ norm_nonneg _)
        _ = ∫ y : SpaceND n, ‖η y‖ := integral_add_right_eq_self (fun y ↦ ‖η y‖) t
    dsimp [Mη]; linarith
  have hjoint : Integrable (fun p : SpaceND n × SpaceND n ↦
      (𝓕 ψ) p.1 * η (p.2 + p.1) * radPowFun n (α : ℂ) p.2) (volume.prod volume) := by
    have hm_j : AEStronglyMeasurable (fun p : SpaceND n × SpaceND n ↦
        (𝓕 ψ) p.1 * η (p.2 + p.1) * radPowFun n (α : ℂ) p.2) (volume.prod volume) :=
      (((𝓕 ψ).continuous.comp continuous_fst).measurable.mul
        (η.continuous.comp (continuous_snd.add continuous_fst)).measurable |>.mul
        ((measurable_radPowFun n (α : ℂ)).comp continuous_snd.measurable)).aestronglyMeasurable
    rw [integrable_prod_iff hm_j]
    refine ⟨Filter.Eventually.of_forall fun t ↦ by
      simpa [mul_assoc] using (hslice t).1.const_mul ((𝓕 ψ) t), ?_⟩
    refine ((𝓕 ψ).integrable.norm.const_mul (max Mη 0)).mono'
      (AEStronglyMeasurable.integral_prod_right' hm_j.norm) (.of_forall fun t ↦ ?_)
    dsimp only
    have hnorm_eq : (fun x : SpaceND n ↦ ‖(𝓕 ψ) t * η (x + t) * radPowFun n (α : ℂ) x‖) =
        fun x : SpaceND n ↦ ‖(𝓕 ψ) t‖ * ‖η (x + t) * radPowFun n (α : ℂ) x‖ := by
      ext x; rw [mul_assoc, norm_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((hslice t).2.trans (le_max_left _ _))
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  change (radPowFourierConst n lam * ∫ x : SpaceND n, (∫ t : SpaceND n, (𝓕 ψ) t * η (x + t)) *
      radPowFun n (α : ℂ) x) = _
  calc (radPowFourierConst n lam * ∫ x : SpaceND n, (∫ t : SpaceND n, (𝓕 ψ) t * η (x + t)) *
          radPowFun n (α : ℂ) x)
      = radPowFourierConst n lam * ∫ x : SpaceND n, ∫ t : SpaceND n,
          (𝓕 ψ) t * η (x + t) * radPowFun n (α : ℂ) x := by
          congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; rw [← integral_mul_const]
    _ = radPowFourierConst n lam * ∫ t : SpaceND n, ∫ x : SpaceND n,
          (𝓕 ψ) t * η (x + t) * radPowFun n (α : ℂ) x := by
          rw [← integral_integral_swap hjoint]
    _ = radPowFourierConst n lam * ∫ t : SpaceND n, (𝓕 ψ) t * ∫ ξ : SpaceND n,
          η ξ * radPowFun n (α : ℂ) (ξ - t) := by
          congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          have hsh := integral_add_right_eq_self (μ := volume)
            (fun ξ : SpaceND n ↦ η ξ * radPowFun n (α : ℂ) (ξ - t)) t
          simp only [add_sub_cancel_right] at hsh
          rw [← hsh, ← integral_const_mul]; congr 1; ext x; ring
    _ = radPowFourierConst n lam * ∫ ξ : SpaceND n, ∫ t : SpaceND n,
          (𝓕 ψ) t * (η ξ * radPowFun n (α : ℂ) (ξ - t)) := by
          congr 1
          have hm_j' : AEStronglyMeasurable
              (Function.uncurry fun t ξ : SpaceND n ↦
                (𝓕 ψ) t * (η ξ * radPowFun n (α : ℂ) (ξ - t))) (volume.prod volume) :=
            (((𝓕 ψ).continuous.comp continuous_fst).measurable.mul
              ((η.continuous.comp continuous_snd).measurable.mul
                ((measurable_radPowFun n (α : ℂ)).comp
                  (continuous_snd.sub continuous_fst).measurable))).aestronglyMeasurable
          have hjoint' : Integrable
              (Function.uncurry fun t ξ : SpaceND n ↦
                (𝓕 ψ) t * (η ξ * radPowFun n (α : ℂ) (ξ - t))) (volume.prod volume) := by
            rw [integrable_prod_iff hm_j']
            refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
            · dsimp only [Function.uncurry]
              have := ((hslice t).1.const_mul ((𝓕 ψ) t)).comp_sub_right t
              simpa [mul_assoc, sub_eq_add_neg, add_comm] using this
            · refine ((𝓕 ψ).integrable.norm.const_mul (max Mη 0)).mono'
                (AEStronglyMeasurable.integral_prod_right' hm_j'.norm) (.of_forall fun t ↦ ?_)
              dsimp only [Function.uncurry]
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
              have hsh := integral_add_right_eq_self (μ := volume)
                (fun ξ : SpaceND n ↦ ‖(𝓕 ψ) t‖ * ‖η ξ * radPowFun n (α : ℂ) (ξ - t)‖) t
              simp only [add_sub_cancel_right] at hsh
              have heq : (fun ξ : SpaceND n ↦
                  ‖(𝓕 ψ) t * (η ξ * radPowFun n (α : ℂ) (ξ - t))‖) =
                  fun ξ ↦ ‖(𝓕 ψ) t‖ * ‖η ξ * radPowFun n (α : ℂ) (ξ - t)‖ := by
                ext ξ; simp
              rw [heq, ← hsh, integral_const_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((hslice t).2.trans (le_max_left _ _))
                (norm_nonneg ((𝓕 ψ) t))
          have hpush : (∫ t : SpaceND n, (𝓕 ψ) t * ∫ ξ : SpaceND n,
              η ξ * radPowFun n (α : ℂ) (ξ - t)) =
              ∫ t : SpaceND n, ∫ ξ : SpaceND n,
                (𝓕 ψ) t * (η ξ * radPowFun n (α : ℂ) (ξ - t)) := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            dsimp only; rw [← integral_const_mul]
          rw [hpush, integral_integral_swap hjoint']
    _ = ∫ ξ : SpaceND n, η ξ • radPowFourierConvRep n lam ψ ξ := by
          dsimp [radPowFourierConvRep, α]; rw [← integral_const_mul]; congr 1; ext ξ
          have hpull : (∫ t : SpaceND n,
              (𝓕 ψ) t * (η ξ * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) (ξ - t))) =
              η ξ * ∫ t : SpaceND n,
                (𝓕 ψ) t * radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ) (ξ - t) := by
            rw [← integral_const_mul]; congr 1; ext t; ring
          rw [hpull]; ring

private lemma radPowFourierConvRep_upper_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) (ψ : 𝓢(SpaceND n, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : SpaceND n,
      ‖radPowFourierConvRep n lam ψ ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((-lam - (n : ℝ)) / 2) := by
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := by dsimp [α]; linarith
  obtain ⟨C0, hC0'⟩ := (𝓕 ψ).decay' 0 0
  obtain ⟨CK, hCK'⟩ := (𝓕 ψ).decay' (2 * n + 2) 0
  have hC0 : ∀ t : SpaceND n, ‖(𝓕 ψ) t‖ ≤ C0 := fun t ↦ by
    have h := hC0' t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hCK : ∀ t : SpaceND n, ‖t‖ ^ (2 * n + 2) * ‖(𝓕 ψ) t‖ ≤ CK := fun t ↦ by
    have h := hCK' t
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  let c : ℂ := radPowFourierConst n lam
  let Iball : ℝ := ∫ u : SpaceND n in Metric.ball (0 : SpaceND n) 1, ‖u‖ ^ α
  let I1 : ℝ := ∫ t : SpaceND n, ‖(𝓕 ψ) t‖
  let Iinf : ℝ := ∫ t : SpaceND n in (Metric.ball (0 : SpaceND n) 1)ᶜ, ‖t‖ ^ (-(n : ℝ) - 1)
  have hIinf : IntegrableOn (fun t : SpaceND n ↦ ‖t‖ ^ (-(n : ℝ) - 1))
      (Metric.ball (0 : SpaceND n) 1)ᶜ :=
    integrableOn_norm_rpow_compl_ball hn (by linarith)
  let B0 : ℝ := ‖c‖ * (max C0 0 * max Iball 0 + I1)
  let B1 : ℝ := ‖c‖ * (2 ^ (-α) * I1 + max CK 0 * 2 ^ (n + 1) * (max Iball 0 + Iinf))
  let C : ℝ := max (B0 * 5 ^ (-α / 2)) (B1 * 2 ^ (-α / 2)) + 1
  refine ⟨C, by positivity, fun ξ ↦ ?_⟩
  change ‖radPowFourierConvRep n lam ψ ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (α / 2)
  by_cases hξ2 : ‖ξ‖ ≤ 2
  · have hbd0 : ‖radPowFourierConvRep n lam ψ ξ‖ ≤ B0 := by
      dsimp [radPowFourierConvRep, B0]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
      have hint_t : Integrable (fun t : SpaceND n ↦
          (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)) volume :=
        integrable_schwartz_mul_radPowFun_sub hα_gt hα_lt (𝓕 ψ) ξ
      rw [← setIntegral_univ, ← Set.union_compl_self (Metric.ball ξ 1),
        setIntegral_union disjoint_compl_right measurableSet_ball.compl
          hint_t.integrableOn hint_t.integrableOn]
      have hp1 : ‖∫ t : SpaceND n in Metric.ball ξ 1, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ ≤
          max C0 0 * max Iball 0 := by
        calc ‖∫ t : SpaceND n in Metric.ball ξ 1, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖
            ≤ ∫ t : SpaceND n in Metric.ball ξ 1, ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : SpaceND n in Metric.ball ξ 1, max C0 0 * ‖ξ - t‖ ^ α := by
              refine setIntegral_mono_on hint_t.norm.integrableOn
                ((integrableOn_norm_rpow_sub_left_ball hα_gt ξ).const_mul _)
                measurableSet_ball fun t _ ↦ ?_
              by_cases hxt : ξ - t = 0
              · simp [hxt, Real.zero_rpow hα_lt.ne]
              · rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
                exact mul_le_mul_of_nonneg_right ((hC0 t).trans (le_max_left _ _))
                  (Real.rpow_nonneg (norm_nonneg _) _)
          _ = max C0 0 * Iball := by
              rw [integral_const_mul, integral_norm_rpow_sub_left_ball ξ]
          _ ≤ max C0 0 * max Iball 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_right _ _)
      have hp2 : ‖∫ t : SpaceND n in (Metric.ball ξ 1)ᶜ,
          (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ ≤ I1 := by
        calc ‖∫ t : SpaceND n in (Metric.ball ξ 1)ᶜ, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖
            ≤ ∫ t : SpaceND n in (Metric.ball ξ 1)ᶜ, ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : SpaceND n in (Metric.ball ξ 1)ᶜ, ‖(𝓕 ψ) t‖ := by
              refine setIntegral_mono_on hint_t.norm.integrableOn
                (𝓕 ψ).integrable.norm.integrableOn measurableSet_ball.compl fun t ht ↦ ?_
              rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at ht
              have hxt : ξ - t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (Real.rpow_le_one_of_one_le_of_nonpos ht hα_lt.le)
          _ ≤ I1 := setIntegral_le_integral (𝓕 ψ).integrable.norm
              (.of_forall fun _ ↦ norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
    have hwt : (1 : ℝ) ≤ 5 ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
      have h1 : (1 + ‖ξ‖ ^ 2) ^ (-α / 2) ≤ 5 ^ (-α / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by linarith)
      have h2 : (1 + ‖ξ‖ ^ 2) ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (α / 2)]
    calc ‖radPowFourierConvRep n lam ψ ξ‖ ≤ B0 * 1 := by linarith
      _ ≤ B0 * (5 ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hwt (by positivity)
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
          have : B0 * 5 ^ (-α / 2) ≤ C := (le_max_left _ _).trans (by linarith)
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (α / 2)]
  · push Not at hξ2
    have hξ_pos : 0 < ‖ξ‖ := by linarith
    have hbd1 : ‖radPowFourierConvRep n lam ψ ξ‖ ≤ B1 * ‖ξ‖ ^ α := by
      dsimp [radPowFourierConvRep, B1]; rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
      have hint_t : Integrable (fun t : SpaceND n ↦
          (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)) volume :=
        integrable_schwartz_mul_radPowFun_sub hα_gt hα_lt (𝓕 ψ) ξ
      have hsplit : (∫ t : SpaceND n, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)) =
          (∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
            (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)) +
          ∫ t : SpaceND n in (Metric.ball (0 : SpaceND n) (‖ξ‖ / 2))ᶜ,
            (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t) := by
        rw [← setIntegral_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) (‖ξ‖ / 2)),
          setIntegral_union disjoint_compl_right measurableSet_ball.compl
            hint_t.integrableOn hint_t.integrableOn]
      have hnear : ‖∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
          (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ ≤ 2 ^ (-α) * I1 * ‖ξ‖ ^ α := by
        calc ‖∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
              (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖
            ≤ ∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
                ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
                ‖(𝓕 ψ) t‖ * (2 ^ (-α) * ‖ξ‖ ^ α) := by
              refine setIntegral_mono_on hint_t.norm.integrableOn
                ((𝓕 ψ).integrable.norm.mul_const _).integrableOn measurableSet_ball
                fun t ht ↦ ?_
              rw [Metric.mem_ball, dist_zero_right] at ht
              have hdiff : ‖ξ‖ / 2 ≤ ‖ξ - t‖ := by
                have := norm_sub_norm_le ξ t; linarith
              have hxt : ξ - t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
              have hrp : ‖ξ - t‖ ^ α ≤ 2 ^ (-α) * ‖ξ‖ ^ α := by
                calc ‖ξ - t‖ ^ α ≤ (‖ξ‖ / 2) ^ α :=
                      Real.rpow_le_rpow_of_nonpos (by linarith) hdiff hα_lt.le
                  _ = 2 ^ (-α) * ‖ξ‖ ^ α := by
                      rw [div_eq_mul_inv, Real.mul_rpow hξ_pos.le (by positivity),
                        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
              exact mul_le_mul_of_nonneg_left hrp (norm_nonneg _)
          _ ≤ I1 * (2 ^ (-α) * ‖ξ‖ ^ α) := by
              rw [integral_mul_const]
              exact mul_le_mul_of_nonneg_right (setIntegral_le_integral (𝓕 ψ).integrable.norm
                (.of_forall fun _ ↦ norm_nonneg _)) (by positivity)
          _ = 2 ^ (-α) * I1 * ‖ξ‖ ^ α := by ring
      have hfar : ‖∫ t : SpaceND n in (Metric.ball (0 : SpaceND n) (‖ξ‖ / 2))ᶜ,
          (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ ≤
          max CK 0 * 2 ^ (n + 1) * (max Iball 0 + Iinf) * ‖ξ‖ ^ α := by
        let S : Set (SpaceND n) := (Metric.ball (0 : SpaceND n) (‖ξ‖ / 2))ᶜ
        have hS_meas : MeasurableSet S := measurableSet_ball.compl
        have hdec_t : ∀ t ∈ S, ‖(𝓕 ψ) t‖ ≤
            max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1) := by
          intro t ht
          simp only [S, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at ht
          have ht1 : 1 ≤ ‖t‖ := by linarith
          have hk := hCK t
          have hpow_eq : ‖t‖ ^ (2 * n + 2) = ‖t‖ ^ (n + 1) * ‖t‖ ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq] at hk
          have ht_pow : ‖t‖ ^ (n + 1) * ‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖ ≤ max CK 0 :=
            hk.trans (le_max_left _ _)
          have hξ_half : (‖ξ‖ / 2) ^ (n + 1) ≤ ‖t‖ ^ (n + 1) :=
            pow_le_pow_left₀ (by linarith) ht (n + 1)
          have h1 : (‖ξ‖ / 2) ^ (n + 1) * (‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖) ≤ max CK 0 := by
            calc (‖ξ‖ / 2) ^ (n + 1) * (‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖)
                ≤ ‖t‖ ^ (n + 1) * (‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖) :=
                  mul_le_mul_of_nonneg_right hξ_half (by positivity)
              _ = ‖t‖ ^ (n + 1) * ‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖ := by ring
              _ ≤ max CK 0 := ht_pow
          have hξ_rpow : ‖ξ‖ ^ (-(n : ℝ) - 1) ≤ ‖ξ‖ ^ α :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [div_pow] at h1
          have h2 : ‖(𝓕 ψ) t‖ ≤ max CK 0 * 2 ^ (n + 1) *
              (‖ξ‖ ^ (-(n : ℝ) - 1) * ‖t‖ ^ (-(n : ℝ) - 1)) := by
            have hinv1 : (‖ξ‖ ^ (n + 1))⁻¹ = ‖ξ‖ ^ (-(n : ℝ) - 1) := by
              rw [← Real.rpow_natCast ‖ξ‖ (n + 1), ← Real.rpow_neg hξ_pos.le]
              congr 1; push_cast; ring
            have hinv2 : (‖t‖ ^ (n + 1))⁻¹ = ‖t‖ ^ (-(n : ℝ) - 1) := by
              rw [← Real.rpow_natCast ‖t‖ (n + 1), ← Real.rpow_neg (by linarith)]
              congr 1; push_cast; ring
            rw [← hinv1, ← hinv2, ← mul_inv, ← div_eq_mul_inv,
              le_div_iff₀ (mul_pos (pow_pos hξ_pos _) (pow_pos (by linarith) _))]
            have h1' : ‖ξ‖ ^ (n + 1) * (‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖) ≤ max CK 0 * 2 ^ (n + 1) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos zero_lt_two _)] at h1
              exact h1
            linarith [show ‖(𝓕 ψ) t‖ * (‖ξ‖ ^ (n + 1) * ‖t‖ ^ (n + 1)) =
              ‖ξ‖ ^ (n + 1) * (‖t‖ ^ (n + 1) * ‖(𝓕 ψ) t‖) by ring]
          calc ‖(𝓕 ψ) t‖ ≤ max CK 0 * 2 ^ (n + 1) *
                (‖ξ‖ ^ (-(n : ℝ) - 1) * ‖t‖ ^ (-(n : ℝ) - 1)) := h2
            _ ≤ max CK 0 * 2 ^ (n + 1) * (‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1)) := by gcongr
            _ = max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1) := by ring
        change ‖∫ t : SpaceND n in S, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ ≤ _
        have hS1 : S ∩ Metric.ball ξ 1 ⊆ Metric.ball ξ 1 := Set.inter_subset_right
        have hS2 : S \ Metric.ball ξ 1 ⊆ (Metric.ball (0 : SpaceND n) 1)ᶜ := by
          intro t ht
          have := ht.1
          simp only [S, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at this ⊢
          linarith
        have hint_S : IntegrableOn (fun t : SpaceND n ↦
            ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖) S := hint_t.norm.integrableOn
        have hpart1 : (∫ t : SpaceND n in S ∩ Metric.ball ξ 1,
            ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖) ≤
            max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * max Iball 0 := by
          have hdom1 : IntegrableOn (fun t : SpaceND n ↦
              max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖ξ - t‖ ^ α) (Metric.ball ξ 1) :=
            (integrableOn_norm_rpow_sub_left_ball hα_gt ξ).const_mul _
          calc (∫ t : SpaceND n in S ∩ Metric.ball ξ 1,
                ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖)
              ≤ ∫ t : SpaceND n in S ∩ Metric.ball ξ 1,
                  max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖ξ - t‖ ^ α := by
                refine setIntegral_mono_on (hint_S.mono_set Set.inter_subset_left)
                  (hdom1.mono_set hS1) (hS_meas.inter measurableSet_ball) fun t ht ↦ ?_
                have htS : t ∈ S := ht.1
                simp only [S, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at htS
                have ht1 : 1 ≤ ‖t‖ := by linarith
                by_cases hxt : ξ - t = 0
                · simp [hxt, Real.zero_rpow hα_lt.ne]
                · rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
                  have htn : ‖t‖ ^ (-(n : ℝ) - 1) ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
                  calc ‖(𝓕 ψ) t‖ * ‖ξ - t‖ ^ α
                      ≤ (max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1)) *
                          ‖ξ - t‖ ^ α :=
                        mul_le_mul_of_nonneg_right (hdec_t t ht.1)
                          (Real.rpow_nonneg (norm_nonneg _) _)
                    _ ≤ (max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * 1) * ‖ξ - t‖ ^ α := by gcongr
                    _ = max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖ξ - t‖ ^ α := by ring
            _ ≤ ∫ t : SpaceND n in Metric.ball ξ 1,
                  max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖ξ - t‖ ^ α :=
                setIntegral_mono_set hdom1 (.of_forall fun _ ↦ by positivity)
                  (Filter.Eventually.of_forall fun _ hx ↦ hS1 hx)
            _ = max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * Iball := by
                rw [integral_const_mul, integral_norm_rpow_sub_left_ball ξ]
            _ ≤ max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * max Iball 0 :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        have hpart2 : (∫ t : SpaceND n in S \ Metric.ball ξ 1,
            ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖) ≤
            max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * Iinf := by
          have hdom2 : IntegrableOn (fun t : SpaceND n ↦
              max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1))
              (Metric.ball (0 : SpaceND n) 1)ᶜ := hIinf.const_mul _
          calc (∫ t : SpaceND n in S \ Metric.ball ξ 1,
                ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖)
              ≤ ∫ t : SpaceND n in S \ Metric.ball ξ 1,
                  max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1) := by
                refine setIntegral_mono_on (hint_S.mono_set Set.sdiff_subset)
                  (hdom2.mono_set hS2) (hS_meas.diff measurableSet_ball) fun t ht ↦ ?_
                have hxt_ge : 1 ≤ ‖ξ - t‖ := by
                  have := ht.2
                  simp only [Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at this
                  exact this
                have hxt : ξ - t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
                rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hxt]
                exact (mul_le_of_le_one_right (norm_nonneg _)
                  (Real.rpow_le_one_of_one_le_of_nonpos hxt_ge hα_lt.le)).trans (hdec_t t ht.1)
            _ ≤ ∫ t : SpaceND n in (Metric.ball (0 : SpaceND n) 1)ᶜ,
                  max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * ‖t‖ ^ (-(n : ℝ) - 1) :=
                setIntegral_mono_set hdom2 (.of_forall fun _ ↦ by positivity)
                  (Filter.Eventually.of_forall fun _ hx ↦ hS2 hx)
            _ = max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * Iinf := integral_const_mul _ _
        calc ‖∫ t : SpaceND n in S, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖
            ≤ ∫ t : SpaceND n in S, ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ :=
              norm_integral_le_integral_norm _
          _ = (∫ t : SpaceND n in S ∩ Metric.ball ξ 1,
                ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖) +
              (∫ t : SpaceND n in S \ Metric.ball ξ 1,
                ‖(𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖) := by
              conv_lhs => rw [← Set.inter_union_sdiff S (Metric.ball ξ 1)]
              exact setIntegral_union disjoint_inf_sdiff (hS_meas.diff measurableSet_ball)
                (hint_S.mono_set Set.inter_subset_left) (hint_S.mono_set Set.sdiff_subset)
          _ ≤ max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * max Iball 0 +
                max CK 0 * 2 ^ (n + 1) * ‖ξ‖ ^ α * Iinf := add_le_add hpart1 hpart2
          _ = max CK 0 * 2 ^ (n + 1) * (max Iball 0 + Iinf) * ‖ξ‖ ^ α := by ring
      calc ‖∫ t : SpaceND n, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖
          ≤ ‖∫ t : SpaceND n in Metric.ball (0 : SpaceND n) (‖ξ‖ / 2),
              (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ +
            ‖∫ t : SpaceND n in (Metric.ball (0 : SpaceND n) (‖ξ‖ / 2))ᶜ,
              (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ 2 ^ (-α) * I1 * ‖ξ‖ ^ α +
              max CK 0 * 2 ^ (n + 1) * (max Iball 0 + Iinf) * ‖ξ‖ ^ α :=
            add_le_add hnear hfar
        _ = (2 ^ (-α) * I1 + max CK 0 * 2 ^ (n + 1) * (max Iball 0 + Iinf)) * ‖ξ‖ ^ α := by
            ring
    have hwt : ‖ξ‖ ^ α ≤ 2 ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
      have h1 : (2 * ‖ξ‖ ^ 2) ^ (α / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (α / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
      rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), hrpow_sq_rpow (norm_nonneg ξ) (α / 2),
        mul_div_cancel₀ α two_ne_zero] at h1
      have h2 : 2 ^ (-α / 2) * (2 ^ (α / 2) * ‖ξ‖ ^ α) = ‖ξ‖ ^ α := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_div, neg_add_cancel, Real.rpow_zero,
          one_mul]
      calc ‖ξ‖ ^ α = 2 ^ (-α / 2) * (2 ^ (α / 2) * ‖ξ‖ ^ α) := h2.symm
        _ ≤ 2 ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖radPowFourierConvRep n lam ψ ξ‖ ≤ B1 * ‖ξ‖ ^ α := hbd1
      _ ≤ B1 * (2 ^ (-α / 2) * (1 + ‖ξ‖ ^ 2) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hwt (by positivity)
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
          have : B1 * 2 ^ (-α / 2) ≤ C := (le_max_right _ _).trans (by linarith)
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (α / 2)]

private lemma continuous_radPowFourierConvRep {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) (ψ : 𝓢(SpaceND n, ℂ)) :
    Continuous (radPowFourierConvRep n lam ψ) := by
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := by dsimp [α]; linarith
  refine continuous_const.mul ?_
  have heq : (fun ξ : SpaceND n ↦ ∫ t : SpaceND n, (𝓕 ψ) t * radPowFun n (α : ℂ) (ξ - t)) =
      fun ξ : SpaceND n ↦ ∫ u : SpaceND n, (𝓕 ψ) (ξ - u) * radPowFun n (α : ℂ) u := by
    ext ξ
    have hsh := MeasureTheory.integral_sub_left_eq_self
      (fun u : SpaceND n ↦ (𝓕 ψ) (ξ - u) * radPowFun n (α : ℂ) u) volume ξ
    simpa [sub_sub_cancel] using hsh
  rw [heq, continuous_iff_continuousAt]
  intro ξ₀
  obtain ⟨C0, hC0'⟩ := (𝓕 ψ).decay' 0 0
  obtain ⟨C1, hC1'⟩ := (𝓕 ψ).decay' (n + 1) 0
  have hC0 : ∀ w : SpaceND n, ‖(𝓕 ψ) w‖ ≤ C0 := fun w ↦ by
    have h := hC0' w
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hC1 : ∀ w : SpaceND n, ‖w‖ ^ (n + 1) * ‖(𝓕 ψ) w‖ ≤ C1 := fun w ↦ by
    have h := hC1' w
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  classical
  let R : ℝ := ‖ξ₀‖ + 2
  let bound : SpaceND n → ℝ := fun u ↦
    if u ∈ Metric.ball (0 : SpaceND n) R then max C0 0 * ‖u‖ ^ α
    else max C1 0 * R ^ (n + 1) * ‖u‖ ^ (-(n : ℝ) - 1)
  refine continuousAt_of_dominated
    (bound := bound)
    (eventually_of_mem (Metric.ball_mem_nhds ξ₀ zero_lt_one) fun ξ _ ↦
      (((𝓕 ψ).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        (measurable_radPowFun n (α : ℂ))).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds ξ₀ zero_lt_one) fun ξ hξ ↦ ?_) ?_ ?_
  · rw [Metric.mem_ball, dist_eq_norm] at hξ
    filter_upwards [ae_ne_zero_spaceND hn] with u hu
    dsimp [bound]
    split_ifs with huR
    · rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hu, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right ((hC0 (ξ - u)).trans (le_max_left _ _))
        (Real.rpow_nonneg (norm_nonneg u) _)
    · rw [Metric.mem_ball, dist_zero_right, not_lt] at huR
      have hu1 : 1 ≤ ‖u‖ := by dsimp [R] at huR; linarith [norm_nonneg ξ₀]
      have hξ_le : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
        calc ‖ξ‖ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := by simpa using norm_add_le ξ₀ (ξ - ξ₀)
          _ ≤ ‖ξ₀‖ + 1 := by linarith
      have hξu_ge : 1 ≤ ‖ξ - u‖ := by
        have : ‖u‖ - ‖ξ‖ ≤ ‖ξ - u‖ := by simpa [norm_sub_rev] using norm_sub_norm_le u ξ
        dsimp [R] at huR; linarith
      have hscale : ‖u‖ ≤ R * ‖ξ - u‖ := by
        have h1 : ‖u‖ - ‖ξ‖ ≤ ‖ξ - u‖ := by simpa [norm_sub_rev] using norm_sub_norm_le u ξ
        dsimp [R] at huR ⊢
        nlinarith [norm_nonneg ξ₀]
      have hpow_le : ‖u‖ ^ (n + 1) ≤ R ^ (n + 1) * ‖ξ - u‖ ^ (n + 1) := by
        calc ‖u‖ ^ (n + 1) ≤ (R * ‖ξ - u‖) ^ (n + 1) :=
              pow_le_pow_left₀ (norm_nonneg u) hscale (n + 1)
          _ = R ^ (n + 1) * ‖ξ - u‖ ^ (n + 1) := mul_pow _ _ _
      have hC1_bound : ‖(𝓕 ψ) (ξ - u)‖ ≤ max C1 0 * R ^ (n + 1) * ‖u‖ ^ (-(n : ℝ) - 1) := by
        have hinv : (‖u‖ ^ (n + 1))⁻¹ = ‖u‖ ^ (-(n : ℝ) - 1) := by
          rw [← Real.rpow_natCast ‖u‖ (n + 1), ← Real.rpow_neg (by linarith)]
          congr 1; push_cast; ring
        rw [← hinv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) _)]
        calc ‖(𝓕 ψ) (ξ - u)‖ * ‖u‖ ^ (n + 1)
            ≤ ‖(𝓕 ψ) (ξ - u)‖ * (R ^ (n + 1) * ‖ξ - u‖ ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ = R ^ (n + 1) * (‖ξ - u‖ ^ (n + 1) * ‖(𝓕 ψ) (ξ - u)‖) := by ring
          _ ≤ R ^ (n + 1) * max C1 0 :=
              mul_le_mul_of_nonneg_left ((hC1 (ξ - u)).trans (le_max_left _ _)) (by positivity)
          _ = max C1 0 * R ^ (n + 1) := by ring
      rw [norm_mul, norm_radPowFun_of_ne_zero (α : ℂ) hu, Complex.ofReal_re]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hu1 hα_lt.le)).trans hC1_bound
  · have h1 : IntegrableOn bound (Metric.ball (0 : SpaceND n) R) := by
      have heq1 : Set.EqOn bound (fun u : SpaceND n ↦ max C0 0 * ‖u‖ ^ α)
          (Metric.ball (0 : SpaceND n) R) := fun u hu ↦ by
        dsimp [bound]; exact ite_eq_left hu
      rw [integrableOn_congr_fun heq1 measurableSet_ball]
      rw [← Set.inter_union_sdiff (Metric.ball (0 : SpaceND n) R) (Metric.ball (0 : SpaceND n) 1)]
      have h1a : IntegrableOn (fun u : SpaceND n ↦ max C0 0 * ‖u‖ ^ α)
          (Metric.ball (0 : SpaceND n) 1) :=
        (integrableOn_norm_rpow_ball hα_gt).const_mul _
      have h1b : IntegrableOn (fun u : SpaceND n ↦ max C0 0 * ‖u‖ ^ α)
          (Metric.ball (0 : SpaceND n) R \ Metric.ball (0 : SpaceND n) 1) := by
        have hfin : volume (Metric.ball (0 : SpaceND n) R \ Metric.ball (0 : SpaceND n) 1) ≠ ⊤ :=
          ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
        refine (integrableOn_const (C := max C0 0) (hs := hfin)).mono'
          ((measurable_const.mul (measurable_norm.pow_const α)).aestronglyMeasurable.restrict) ?_
        rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
        refine .of_forall fun u hu ↦ ?_
        have hu1 : 1 ≤ ‖u‖ := by
          have := hu.2; simp only [Metric.mem_ball, dist_zero_right, not_lt] at this; exact this
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (le_max_right _ _)
          (Real.rpow_le_one_of_one_le_of_nonpos hu1 hα_lt.le)
      exact IntegrableOn.union (h1a.mono_set Set.inter_subset_right) h1b
    have h2 : IntegrableOn bound (Metric.ball (0 : SpaceND n) R)ᶜ := by
      have heq2 : Set.EqOn bound
          (fun u : SpaceND n ↦ max C1 0 * R ^ (n + 1) * ‖u‖ ^ (-(n : ℝ) - 1))
          (Metric.ball (0 : SpaceND n) R)ᶜ := fun u hu ↦ by
        dsimp [bound]; exact ite_eq_right hu
      rw [integrableOn_congr_fun heq2 measurableSet_ball.compl]
      have hsub : (Metric.ball (0 : SpaceND n) R)ᶜ ⊆ (Metric.ball (0 : SpaceND n) 1)ᶜ := by
        intro u hu
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu ⊢
        dsimp [R] at hu; linarith [norm_nonneg ξ₀]
      have h2a : IntegrableOn (fun u : SpaceND n ↦ max C1 0 * R ^ (n + 1) * ‖u‖ ^ (-(n : ℝ) - 1))
          (Metric.ball (0 : SpaceND n) 1)ᶜ :=
        (integrableOn_norm_rpow_compl_ball hn (by linarith)).const_mul _
      exact h2a.mono_set hsub
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) R)]
    exact h1.union h2
  · filter_upwards [ae_ne_zero_spaceND hn] with u _
    exact (((𝓕 ψ).continuous.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt

/-- Smooth compactly supported nonnegative bump function `φ₀` on `ℝ^n` with positive integral
and support inside `Metric.ball 0 2`. -/
private lemma exists_smooth_bump_nd {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ₀ : 𝓓((⊤ : Opens (SpaceND n)), ℝ),
      (∀ y : SpaceND n, 0 ≤ φ₀ y) ∧
      (0 < ∫ y : SpaceND n, φ₀ y) ∧
      tsupport (φ₀ : SpaceND n → ℝ) ⊆ Metric.ball (0 : SpaceND n) 2 := by
  have := nontrivial_spaceND hn
  obtain ⟨φ₀_fun, hφ₀_cd, hφ₀_range, hφ₀_eq1, hφ₀_supp, hφ₀_sub⟩ :=
    (isCompact_closedBall (0 : SpaceND n) 1).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : SpaceND n)) (ε := 2))
      (Metric.closedBall_subset_ball one_lt_two)
  let φ₀ : 𝓓((⊤ : Opens (SpaceND n)), ℝ) := ⟨φ₀_fun, hφ₀_cd, hφ₀_supp, fun _ _ ↦ trivial⟩
  refine ⟨φ₀, fun y ↦ (hφ₀_range (Set.mem_range_self y)).1, ?_, hφ₀_sub⟩
  refine (integral_pos_iff_support_of_nonneg
    (fun y ↦ (hφ₀_range (Set.mem_range_self y)).1)
    (φ₀.continuous.integrable_of_hasCompactSupport φ₀.hasCompactSupport)).mpr ?_
  have hsub : Metric.ball (0 : SpaceND n) 1 ⊆ Function.support (φ₀ : SpaceND n → ℝ) := by
    intro y hy
    have h1 : φ₀ y = 1 := Set.mem_singleton_iff.mp
      (Set.mem_preimage.mp (interior_subset (hφ₀_eq1 (Metric.ball_subset_closedBall hy))))
    simp [h1]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : SpaceND n) zero_lt_one)
    (measure_mono hsub)

/-- Smooth compactly supported self-correlation `φ₁(x) = ∫ y, φ₀(y) φ₀(y - x)`. -/
private lemma exists_selfCorr_smooth_fun {n : ℕ} (hn : 1 ≤ n) :
    ∃ (φ₀ φ₁ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)),
      (0 < ∫ y : SpaceND n, φ₀ y) ∧
      (tsupport (φ₀ : SpaceND n → ℝ) ⊆ Metric.ball (0 : SpaceND n) 2) ∧
      ∀ x : SpaceND n, φ₁ x = ∫ y : SpaceND n, φ₀ y * φ₀ (y - x) := by
  obtain ⟨φ₀, _, hφ₀_int_pos, hφ₀_tsupp_sub⟩ := exists_smooth_bump_nd hn
  let K₀ : Set (SpaceND n) := tsupport (φ₀ : SpaceND n → ℝ)
  have hK₀_comp : IsCompact K₀ := φ₀.hasCompactSupport
  let φ₁_fun : SpaceND n → ℝ := fun x ↦ ∫ y : SpaceND n, φ₀ y * φ₀ (y - x)
  have hφ₁_eq_K : φ₁_fun = fun x : SpaceND n ↦ ∫ y in K₀, φ₀ y * φ₀ (y - x) := by
    ext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hφ₁_cd : ContDiff ℝ ∞ φ₁_fun := by
    rw [hφ₁_eq_K]
    have hcd_ker : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry fun x y : SpaceND n ↦ φ₀ y * φ₀ (y - x)) :=
      (φ₀.contDiff.comp contDiff_snd).mul
        (φ₀.contDiff.comp (contDiff_snd.sub contDiff_fst))
    exact hcd_ker.parametric_integral hK₀_comp Subset.rfl hK₀_comp.measure_lt_top.ne
  have hφ₁_supp : HasCompactSupport φ₁_fun := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : SpaceND n) 4) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    dsimp [φ₁_fun]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change φ₀ y * φ₀ (y - x) = 0
    by_cases hy : ‖y‖ < 2
    · have hyx : 2 < ‖y - x‖ := by
        have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
          simpa [sub_sub_cancel] using norm_sub_le y (y - x)
        linarith
      have hnot : y - x ∉ tsupport (φ₀ : SpaceND n → ℝ) := fun hm ↦ by
        have hb := hφ₀_tsupp_sub hm
        rw [Metric.mem_ball, dist_zero_right] at hb
        linarith
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · push Not at hy
      have hnot : y ∉ tsupport (φ₀ : SpaceND n → ℝ) := fun hm ↦ by
        have hb := hφ₀_tsupp_sub hm
        rw [Metric.mem_ball, dist_zero_right] at hb
        linarith
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  exact ⟨φ₀, ⟨φ₁_fun, hφ₁_cd, hφ₁_supp, fun _ _ ↦ trivial⟩,
    hφ₀_int_pos, hφ₀_tsupp_sub, fun _ ↦ rfl⟩

/-- Construction of a smooth compactly supported test function `φ₁` whose Schwartz lift `φ₁s`
satisfies `(𝓕 φ₁s) t = ‖(𝓕 φ₀s) t‖ ^ 2 ≥ 0` with `(𝓕 φ₀s) 0 > 0`. -/
private lemma exists_selfCorr_testFunction {n : ℕ} (hn : 1 ≤ n) :
    ∃ (φ₁ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) (φ₁s : 𝓢(SpaceND n, ℂ)) (φ₀s : 𝓢(SpaceND n, ℂ)),
      (∀ x : SpaceND n, φ₁s x = (φ₁ x : ℂ)) ∧
      (∀ t : SpaceND n, (𝓕 φ₁s) t = ((‖(𝓕 φ₀s) t‖ ^ 2 : ℝ) : ℂ)) ∧
      0 < ‖(𝓕 φ₀s) 0‖ ^ 2 := by
  obtain ⟨φ₀, φ₁, hφ₀_int_pos, hφ₀_tsupp_sub, hφ₁_val⟩ := exists_selfCorr_smooth_fun hn
  let φ₀s : 𝓢(SpaceND n, ℂ) :=
    (φ₀.hasCompactSupport.comp_left rfl).toSchwartzMap
      ((Complex.ofRealCLM.contDiff).comp φ₀.contDiff)
  let φ₁s : 𝓢(SpaceND n, ℂ) :=
    (φ₁.hasCompactSupport.comp_left rfl).toSchwartzMap
      ((Complex.ofRealCLM.contDiff).comp φ₁.contDiff)
  have hφ₀s_coe : ∀ z : SpaceND n, φ₀s z = (φ₀ z : ℂ) := fun _ ↦ rfl
  have hφ₁s_coe : ∀ x : SpaceND n, φ₁s x = (φ₁ x : ℂ) := fun _ ↦ rfl
  have hFour_φ₁ : ∀ t : SpaceND n, (𝓕 φ₁s) t = ((‖(𝓕 φ₀s) t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have h0_shift : ∀ y : SpaceND n,
        (∫ x : SpaceND n, (Real.fourierChar (-⟪x, t⟫) : ℂ) * (φ₀ (y - x) : ℂ)) =
          (Real.fourierChar (-⟪y, t⟫) : ℂ) * starRingEnd ℂ ((𝓕 φ₀s) t) := fun y ↦ by
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun z : SpaceND n ↦ (Real.fourierChar (-⟪y - z, t⟫) : ℂ) * (φ₀ z : ℂ)) volume y
      have hch : (∫ x : SpaceND n, (Real.fourierChar (-⟪x, t⟫) : ℂ) * (φ₀ (y - x) : ℂ)) =
          ∫ z : SpaceND n, (Real.fourierChar (-⟪y - z, t⟫) : ℂ) * (φ₀ z : ℂ) := by
        simpa [sub_sub_cancel] using hsub
      rw [hch]
      have hFour0 : (𝓕 φ₀s) t = ∫ z : SpaceND n, (Real.fourierChar (-⟪z, t⟫) : ℂ) * (φ₀ z : ℂ) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [Circle.smul_def, smul_eq_mul, hφ₀s_coe]
      rw [hFour0, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have harg : (-⟪y - z, t⟫ : ℝ) = -⟪y, t⟫ + ⟪z, t⟫ := by rw [inner_sub_left]; ring
      rw [harg, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul, Complex.conj_ofReal,
        AddChar.map_neg_eq_inv Real.fourierChar ⟪z, t⟫, Circle.coe_inv_eq_conj,
        starRingEnd_self_apply]
      ring
    have hFour1 : (𝓕 φ₁s) t = ∫ x : SpaceND n, (Real.fourierChar (-⟪x, t⟫) : ℂ) * (φ₁ x : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, hφ₁s_coe]
    have hjoint1 : Integrable (fun p : SpaceND n × SpaceND n ↦
        (Real.fourierChar (-⟪p.1, t⟫) : ℂ) * ((φ₀ p.2 : ℂ) * (φ₀ (p.2 - p.1) : ℂ)))
        (volume.prod volume) := by
      have hcont_j : Continuous (fun p : SpaceND n × SpaceND n ↦
          (Real.fourierChar (-⟪p.1, t⟫) : ℂ) * ((φ₀ p.2 : ℂ) * (φ₀ (p.2 - p.1) : ℂ))) :=
        ((continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const).neg)).mul
          ((Complex.continuous_ofReal.comp (φ₀.continuous.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp
              (φ₀.continuous.comp (continuous_snd.sub continuous_fst)))))
      refine hcont_j.integrable_of_hasCompactSupport (μ := volume.prod volume) ?_
      refine HasCompactSupport.intro
        ((isCompact_closedBall (0 : SpaceND n) 4).prod (isCompact_closedBall (0 : SpaceND n) 2))
        fun p hp ↦ ?_
      simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
      rcases hp with hx | hy
      · by_cases hy2 : ‖p.2‖ ≤ 2
        · have hyx : 2 < ‖p.2 - p.1‖ := by
            have htri : ‖p.1‖ ≤ ‖p.2‖ + ‖p.2 - p.1‖ := by
              simpa [sub_sub_cancel] using norm_sub_le p.2 (p.2 - p.1)
            linarith
          have hnot : p.2 - p.1 ∉ tsupport (φ₀ : SpaceND n → ℝ) := fun hm ↦ by
            have hb := hφ₀_tsupp_sub hm; rw [Metric.mem_ball, dist_zero_right] at hb; linarith
          simp [image_eq_zero_of_notMem_tsupport hnot]
        · push Not at hy2
          have hnot : p.2 ∉ tsupport (φ₀ : SpaceND n → ℝ) := fun hm ↦ by
            have hb := hφ₀_tsupp_sub hm; rw [Metric.mem_ball, dist_zero_right] at hb; linarith
          simp [image_eq_zero_of_notMem_tsupport hnot]
      · have hnot : p.2 ∉ tsupport (φ₀ : SpaceND n → ℝ) := fun hm ↦ by
          have hb := hφ₀_tsupp_sub hm; rw [Metric.mem_ball, dist_zero_right] at hb; linarith
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hFour1]
    have hφ₁_cast : ∀ x : SpaceND n,
        (Real.fourierChar (-⟪x, t⟫) : ℂ) * (φ₁ x : ℂ) =
          ∫ y : SpaceND n,
            (Real.fourierChar (-⟪x, t⟫) : ℂ) * ((φ₀ y : ℂ) * (φ₀ (y - x) : ℂ)) := fun x ↦ by
      rw [hφ₁_val x, ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      push_cast; rfl
    simp_rw [hφ₁_cast]
    rw [integral_integral_swap hjoint1]
    have hinner : ∀ y : SpaceND n,
        (∫ x : SpaceND n, (Real.fourierChar (-⟪x, t⟫) : ℂ) * ((φ₀ y : ℂ) * (φ₀ (y - x) : ℂ))) =
          ((Real.fourierChar (-⟪y, t⟫) : ℂ) * (φ₀ y : ℂ)) * starRingEnd ℂ ((𝓕 φ₀s) t) := fun y ↦ by
      have h1 : (fun x : SpaceND n ↦
          (Real.fourierChar (-⟪x, t⟫) : ℂ) * ((φ₀ y : ℂ) * (φ₀ (y - x) : ℂ))) =
          fun x : SpaceND n ↦
            (φ₀ y : ℂ) * ((Real.fourierChar (-⟪x, t⟫) : ℂ) * (φ₀ (y - x) : ℂ)) := by
        ext x; ring
      rw [h1, integral_const_mul, h0_shift y]
      ring
    simp_rw [hinner]
    rw [integral_mul_const]
    have hFour0 : (𝓕 φ₀s) t = ∫ y : SpaceND n, (Real.fourierChar (-⟪y, t⟫) : ℂ) * (φ₀ y : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, hφ₀s_coe]
    rw [← hFour0, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hFour0_zero : 0 < ‖(𝓕 φ₀s) 0‖ ^ 2 := by
    have h0 : (𝓕 φ₀s) 0 = ((∫ y : SpaceND n, φ₀ y : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      have h0' : (fun y : SpaceND n ↦ (Real.fourierChar (-⟪y, (0 : SpaceND n)⟫) : ℂ) * φ₀s y) =
          fun y ↦ (φ₀ y : ℂ) := by
        ext y; simp [hφ₀s_coe]
      simp only [Circle.smul_def, smul_eq_mul, h0', integral_complex_ofReal]
    rw [h0, Complex.norm_real, Real.norm_of_nonneg hφ₀_int_pos.le]
    exact sq_pos_of_pos hφ₀_int_pos
  exact ⟨φ₁, φ₁s, φ₀s, hφ₁s_coe, hFour_φ₁, hFour0_zero⟩

/-- Existence of a compactly supported test function `φ₁` whose Schwartz lift has
`‖radPowFourierConvRep n lam φ₁s ξ‖ ≥ C_low * ‖ξ‖^(-lam - n)` for `2 ≤ ‖ξ‖`. -/
private lemma exists_radPowFourierConvRep_lower_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    ∃ (φ₁ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) (φ₁s : 𝓢(SpaceND n, ℂ)) (C_low : ℝ),
      0 < C_low ∧
      (∀ x : SpaceND n, φ₁s x = (φ₁ x : ℂ)) ∧
      ∀ ξ : SpaceND n, 2 ≤ ‖ξ‖ →
        C_low * ‖ξ‖ ^ (-lam - (n : ℝ)) ≤ ‖radPowFourierConvRep n lam φ₁s ξ‖ := by
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := by dsimp [α]; linarith
  have hc_ne : radPowFourierConst n lam ≠ 0 := radPowFourierConst_ne_zero hlam_gt hlam_lt
  obtain ⟨φ₁, φ₁s, φ₀s, hφ₁_coe, hFour_φ₁, hFour0_zero⟩ := exists_selfCorr_testFunction hn
  have hcont_sq : Continuous (fun t : SpaceND n ↦ ‖(𝓕 φ₀s) t‖ ^ 2) :=
    ((𝓕 φ₀s).continuous.norm).pow 2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont_sq.continuousAt
    (‖(𝓕 φ₀s) 0‖ ^ 2 / 2) (half_pos hFour0_zero)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lb : ∀ t ∈ Metric.ball (0 : SpaceND n) δ, ‖(𝓕 φ₀s) 0‖ ^ 2 / 2 ≤ ‖(𝓕 φ₀s) t‖ ^ 2 := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have ht0 : dist t 0 < δ₀ := by
      rw [dist_zero_right]; exact lt_of_lt_of_le ht (min_le_left _ _)
    have hd := hδ₀_ball ht0
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  let A : ℝ := (‖(𝓕 φ₀s) 0‖ ^ 2 / 2) * 2 ^ α * volume.real (Metric.ball (0 : SpaceND n) δ)
  let C_low : ℝ := ‖radPowFourierConst n lam‖ * A
  have hC_low : 0 < C_low := by
    have hvol : 0 < volume.real (Metric.ball (0 : SpaceND n) δ) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : SpaceND n) hδ_pos).ne'
        measure_ball_lt_top.ne
    have hc_pos : 0 < ‖radPowFourierConst n lam‖ := norm_pos_iff.mpr hc_ne
    dsimp [C_low, A]; positivity
  refine ⟨φ₁, φ₁s, C_low, hC_low, hφ₁_coe, fun ξ hξ ↦ ?_⟩
  have hint_t : Integrable (fun t : SpaceND n ↦
      (𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)) volume :=
    integrable_schwartz_mul_radPowFun_sub hα_gt hα_lt (𝓕 φ₁s) ξ
  have hre_nonneg : ∀ t : SpaceND n,
      0 ≤ ((𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)).re := fun t ↦ by
    rw [hFour_φ₁ t]
    by_cases hxt : ξ - t = 0
    · simp [hxt, radPowFun_zero]
    · rw [radPowFun_of_ne_zero (α : ℂ) hxt, ← Complex.ofReal_cpow (norm_nonneg _),
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_re_lb := by
    calc A * ‖ξ‖ ^ α
        = ∫ _ : SpaceND n in Metric.ball (0 : SpaceND n) δ,
            (‖(𝓕 φ₀s) 0‖ ^ 2 / 2) * (2 ^ α * ‖ξ‖ ^ α) := by
          rw [setIntegral_const, smul_eq_mul]; dsimp [A]; ring
      _ ≤ ∫ t : SpaceND n in Metric.ball (0 : SpaceND n) δ,
            ((𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)).re := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            hint_t.re.integrableOn measurableSet_ball fun t ht ↦ ?_
          have ht_mem : t ∈ Metric.ball (0 : SpaceND n) δ := ht
          rw [Metric.mem_ball, dist_zero_right] at ht
          have hxt_le : ‖ξ - t‖ ≤ 2 * ‖ξ‖ := by
            calc ‖ξ - t‖ ≤ ‖ξ‖ + ‖t‖ := norm_sub_le ξ t
              _ ≤ 2 * ‖ξ‖ := by linarith
          have hxt_ne : ξ - t ≠ 0 := by
            have : ‖ξ‖ - ‖t‖ ≤ ‖ξ - t‖ := norm_sub_norm_le ξ t
            exact norm_ne_zero_iff.mp (by linarith)
          rw [hFour_φ₁ t, radPowFun_of_ne_zero (α : ℂ) hxt_ne,
            ← Complex.ofReal_cpow (norm_nonneg _), ← Complex.ofReal_mul, Complex.ofReal_re]
          have hrp_le : 2 ^ α * ‖ξ‖ ^ α ≤ ‖ξ - t‖ ^ α := by
            calc 2 ^ α * ‖ξ‖ ^ α = (2 * ‖ξ‖) ^ α :=
                  (Real.mul_rpow zero_le_two (by linarith)).symm
              _ ≤ ‖ξ - t‖ ^ α :=
                  Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxt_ne) hxt_le hα_lt.le
          exact mul_le_mul (hδ_lb t ht_mem) hrp_le (by positivity) (sq_nonneg _)
      _ ≤ ∫ t : SpaceND n, ((𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)).re :=
          setIntegral_le_integral hint_t.re (.of_forall hre_nonneg)
      _ = (∫ t : SpaceND n, (𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)).re := by
          simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_t
  have hint_lb : A * ‖ξ‖ ^ α ≤ ‖∫ t : SpaceND n, (𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t)‖ :=
    hint_re_lb.trans (Complex.re_le_norm _)
  have hrw : radPowFourierConvRep n lam φ₁s ξ =
      radPowFourierConst n lam * ∫ t : SpaceND n, (𝓕 φ₁s) t * radPowFun n (α : ℂ) (ξ - t) := rfl
  rw [hrw, norm_mul, show C_low * ‖ξ‖ ^ α = ‖radPowFourierConst n lam‖ * (A * ‖ξ‖ ^ α) by
    dsimp [C_low]; ring]
  exact mul_le_mul_of_nonneg_left hint_lb (norm_nonneg _)

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(a)(1)`** (`Section 7`, line 631):
for `1 ≤ n` and `-n < λ < 0`, `r^λ ∈ H^s_{\mathrm{loc}}(ℝ^n) ↔ s < λ + n/2`. -/
theorem rem_HsPropertiesOfPseudofunctions2_a1 {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) (s : ℝ) :
    MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ↔
      s < lam + (n : ℝ) / 2 := by
  have := nontrivial_spaceND hn
  rw [← memSobolevLoc_iff_memDistributionSobolevLoc]
  let α : ℝ := -lam - (n : ℝ)
  have hα_gt : -(n : ℝ) < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := by dsimp [α]; linarith
  constructor
  · intro hloc
    obtain ⟨φ₁, φ₁s, C_low, hC_low, hφ₁_coe, hlow_bound⟩ :=
      exists_radPowFourierConvRep_lower_bound hn hlam_gt hlam_lt
    have hsob := hloc φ₁
    have hφ₁s_eq : (TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (φ₁ x : ℂ))
        (radPowTempered n lam)) =
        TemperedDistribution.smulLeftCLM ℂ (φ₁s : SpaceND n → ℂ) (radPowTempered n lam) := by
      have hfn : (fun x : SpaceND n ↦ (φ₁ x : ℂ)) = (φ₁s : SpaceND n → ℂ) :=
        funext fun x ↦ (hφ₁_coe x).symm
      rw [hfn]
    rw [hφ₁s_eq, memSobolev_two_iff_exists_fourier_fun] at hsob
    obtain ⟨g, hg_loc, hg_rep, hg_L2⟩ := hsob
    have hae : g =ᵐ[volume] radPowFourierConvRep n lam φ₁s := by
      have hg_loc_int : LocallyIntegrable g volume := fun x ↦ by
        have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
          ⟨by simp [(isCompact_closedBall x 1).measure_lt_top]⟩
        exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
          (hg_loc _ (isCompact_closedBall x 1)).integrable one_le_two⟩
      refine ae_eq_of_integral_contDiff_smul_eq hg_loc_int
        (continuous_radPowFourierConvRep hn hlam_gt hlam_lt φ₁s).locallyIntegrable
        fun φ hφ_cd hφc ↦ ?_
      let φs : 𝓢(SpaceND n, ℂ) :=
        (hφc.comp_left rfl).toSchwartzMap ((Complex.ofRealCLM.contDiff).comp hφ_cd)
      have h1 := (hg_rep φs).symm.trans (radPowFourierConvRep_pair hn hlam_gt hlam_lt φ₁s φs)
      simpa [φs, HasCompactSupport.toSchwartzMap_toFun] using h1
    have hL2' : MemLp (fun ξ : SpaceND n ↦
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam φ₁s ξ) 2 volume :=
      hg_L2.ae_eq (hae.mono fun ξ hξ ↦ by simp [hξ])
    by_contra hnot
    push Not at hnot
    have hle_exp : -(n : ℝ) ≤ 2 * s + 2 * α := by dsimp [α]; linarith
    let m0 : ℝ := min 1 (2 ^ s)
    have hm0 : 0 < m0 := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
    have hint_compl : IntegrableOn (fun ξ : SpaceND n ↦ ‖ξ‖ ^ (2 * s + 2 * α))
        (Metric.ball (0 : SpaceND n) 2)ᶜ := by
      have haesm_rp : AEStronglyMeasurable (fun ξ : SpaceND n ↦ ‖ξ‖ ^ (2 * s + 2 * α))
          (volume.restrict (Metric.ball (0 : SpaceND n) 2)ᶜ) :=
        (measurable_norm.pow_const _).aestronglyMeasurable
      refine (((memLp_two_iff_integrable_sq_norm hL2'.aestronglyMeasurable).mp
        hL2').integrableOn.const_mul (m0 * C_low ^ 2)⁻¹).mono' haesm_rp ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]; refine .of_forall fun ξ hξ ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        le_inv_mul_iff₀ (by positivity)]
      have hwt : m0 * ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
        by_cases hs0 : 0 ≤ s
        · have h1 : (‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs0
          rw [hrpow_sq_rpow (norm_nonneg ξ) s] at h1
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
            (min_le_left _ _)).trans h1
        · push Not at hs0
          have h1 : (2 * ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs0.le
          rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), hrpow_sq_rpow (norm_nonneg ξ) s] at h1
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (norm_nonneg _) _)).trans h1
      have hsq : C_low ^ 2 * ‖ξ‖ ^ (2 * α) ≤ ‖radPowFourierConvRep n lam φ₁s ξ‖ ^ 2 := by
        calc C_low ^ 2 * ‖ξ‖ ^ (2 * α) = C_low ^ 2 * (‖ξ‖ ^ α) ^ 2 := by
              rw [← Real.rpow_natCast (‖ξ‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg ξ),
                Nat.cast_ofNat, mul_comm α 2]
          _ = (C_low * ‖ξ‖ ^ α) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ ‖radPowFourierConvRep n lam φ₁s ξ‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) (hlow_bound ξ hξ) 2
      have hξ_pos : 0 < ‖ξ‖ := by linarith
      have hrhs : ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam φ₁s ξ‖ ^ 2 =
          (1 + ‖ξ‖ ^ 2) ^ s * ‖radPowFourierConvRep n lam φ₁s ξ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
          hrpow_div_two_sq (by positivity) s]
      rw [hrhs, Real.rpow_add hξ_pos]
      calc m0 * C_low ^ 2 * (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ (2 * α))
          = (m0 * ‖ξ‖ ^ (2 * s)) * (C_low ^ 2 * ‖ξ‖ ^ (2 * α)) := by ring
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖radPowFourierConvRep n lam φ₁s ξ‖ ^ 2 :=
            mul_le_mul hwt hsq (by positivity) (Real.rpow_nonneg (by positivity) _)
    exact not_integrableOn_norm_rpow_compl_ball_two hn hle_exp hint_compl
  · intro hs ψ
    let ψs : 𝓢(SpaceND n, ℂ) :=
      (ψ.hasCompactSupport.comp_left rfl).toSchwartzMap
        ((Complex.ofRealCLM.contDiff).comp ψ.contDiff)
    have hψs_eq : (TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (ψ x : ℂ))
        (radPowTempered n lam)) =
        TemperedDistribution.smulLeftCLM ℂ (ψs : SpaceND n → ℂ) (radPowTempered n lam) := by
      ext η
      have hcoe : (ψs : SpaceND n → ℂ) = fun x : SpaceND n ↦ (ψ x : ℂ) := by
        ext x; simp [ψs, HasCompactSupport.toSchwartzMap_toFun]
      rw [TemperedDistribution.smulLeftCLM_apply_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, hcoe]
    rw [hψs_eq, memSobolev_two_iff_exists_fourier_fun]
    obtain ⟨C, hC_pos, hC⟩ := radPowFourierConvRep_upper_bound hn hlam_gt hlam_lt ψs
    refine ⟨radPowFourierConvRep n lam ψs, fun K hK ↦ ?_,
      radPowFourierConvRep_pair hn hlam_gt hlam_lt ψs, ?_⟩
    · obtain ⟨M_K, hM_K⟩ := hK.exists_bound_of_continuousOn
        (continuous_radPowFourierConvRep hn hlam_gt hlam_lt ψs).continuousOn
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
      exact MemLp.of_bound
        (continuous_radPowFourierConvRep hn hlam_gt hlam_lt ψs).aestronglyMeasurable (max M_K 0)
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦
          (hM_K x hx).trans (le_max_left _ _))
    have haesm_wt : AEStronglyMeasurable
        (fun ξ : SpaceND n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam ψs ξ) volume :=
      (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (by dsimp; positivity))).smul
        (continuous_radPowFourierConvRep hn hlam_gt hlam_lt ψs)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm haesm_wt]
    let M : ℝ := max 1 (2 ^ (s + α))
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hbd_all : ∀ ξ : SpaceND n,
        ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam ψs ξ‖ ^ 2 ≤
          C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s + α) := by
      intro ξ
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
        hrpow_div_two_sq (by positivity) s]
      have hsq : ‖radPowFourierConvRep n lam ψs ξ‖ ^ 2 ≤ C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ α := by
        calc ‖radPowFourierConvRep n lam ψs ξ‖ ^ 2 ≤
              (C * (1 + ‖ξ‖ ^ 2) ^ (α / 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2
          _ = C ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) ^ 2 := mul_pow _ _ 2
          _ = C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ α := by
              rw [hrpow_div_two_sq (by positivity) α]
      calc (1 + ‖ξ‖ ^ 2) ^ s * ‖radPowFourierConvRep n lam ψs ξ‖ ^ 2
          ≤ (1 + ‖ξ‖ ^ 2) ^ s * (C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ α) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (by positivity) _)
        _ = C ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ α) := by ring
        _ = C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s + α) := by rw [← Real.rpow_add (by positivity)]
    have hball : IntegrableOn (fun ξ : SpaceND n ↦
        ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam ψs ξ‖ ^ 2)
        (Metric.ball (0 : SpaceND n) 1) := by
      refine ((integrableOn_const (hs := measure_ball_lt_top.ne)
        (C := C ^ 2 * M)).mono' (haesm_wt.norm.pow 2).restrict ?_)
      rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hwt : (1 + ‖ξ‖ ^ 2) ^ (s + α) ≤ M := by
        by_cases hsa : 0 ≤ s + α
        · exact (Real.rpow_le_rpow (by positivity) (by nlinarith) hsa).trans (le_max_right _ _)
        · push Not at hsa
          exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
            hsa.le).trans (le_max_left _ _)
      exact (hbd_all ξ).trans (mul_le_mul_of_nonneg_left hwt (sq_nonneg C))
    have hcompl : IntegrableOn (fun ξ : SpaceND n ↦
        ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam ψs ξ‖ ^ 2)
        (Metric.ball (0 : SpaceND n) 1)ᶜ := by
      refine ((integrableOn_norm_rpow_compl_ball hn (β := 2 * (s + α))
        (by dsimp [α]; linarith)).const_mul (C ^ 2 * M)).mono' (haesm_wt.norm.pow 2).restrict ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hwt : (1 + ‖ξ‖ ^ 2) ^ (s + α) ≤ M * ‖ξ‖ ^ (2 * (s + α)) := by
        by_cases hsa : 0 ≤ s + α
        · have h1 : (1 + ‖ξ‖ ^ 2) ^ (s + α) ≤ (2 * ‖ξ‖ ^ 2) ^ (s + α) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) hsa
          rw [Real.mul_rpow zero_le_two (sq_nonneg ‖ξ‖), hrpow_sq_rpow (norm_nonneg ξ) (s + α)]
            at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (norm_nonneg ξ) _))
        · push Not at hsa
          have h1 : (1 + ‖ξ‖ ^ 2) ^ (s + α) ≤ (‖ξ‖ ^ 2) ^ (s + α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hsa.le
          rw [hrpow_sq_rpow (norm_nonneg ξ) (s + α)] at h1
          exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg ξ) _)
            (le_max_left _ _))
      calc ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • radPowFourierConvRep n lam ψs ξ‖ ^ 2
          ≤ C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s + α) := hbd_all ξ
        _ ≤ C ^ 2 * (M * ‖ξ‖ ^ (2 * (s + α))) :=
            mul_le_mul_of_nonneg_left hwt (sq_nonneg C)
        _ = C ^ 2 * M * ‖ξ‖ ^ (2 * (s + α)) := by ring
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : SpaceND n) 1)]
    exact hball.union hcompl

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(b)`** (`Section 7`, lines 634–640):
for `1 ≤ n` and `-n < λ < 0`, both `r^λ` and `𝓕(r^λ)` are locally integrable functions and
`r^λ ∈ H^s_{\mathrm{loc}}(ℝ^n) ↔ s < λ + n/2`. -/
theorem rem_HsPropertiesOfPseudofunctions2_b {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
      LocallyIntegrable (radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ)) volume ∧
      ∀ s : ℝ, MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ↔
        s < lam + (n : ℝ) / 2 := by
  refine ⟨?_, ?_, rem_HsPropertiesOfPseudofunctions2_a1 hn hlam_gt hlam_lt⟩
  · exact (isPolyLocInt_radPowFun hn (by simpa using hlam_gt)).locallyIntegrable
  · exact (isPolyLocInt_radPowFun hn (by simp; linarith)).locallyIntegrable

/-- Local `L^p` regularity and Nemytskii `p`-th power identity for `r^λ` at `λ = 2 / (1 - p)`
(`Section 7`, lines 619–623 and Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(b)`). -/
theorem radPowFun_memLpLoc_and_pow_eq {n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (hLp : (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ)) :
    let lam : ℝ := 2 / (1 - (p : ℝ));
    -(n : ℝ) < lam - 2 ∧ lam < 0 ∧
      LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
      LocallyIntegrable (fun x : SpaceND n ↦ ‖radPowFun n (lam : ℂ) x‖ ^ p) volume ∧
      ∀ x : SpaceND n, x ≠ 0 →
        ((radPowFun n (lam : ℂ) x) ^ p = radPowFun n ((lam - 2 : ℝ) : ℂ) x) := by
  intro lam
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (1 : ℝ) - (p : ℝ) < 0 := by linarith
  have hlam_lt : lam < 0 := div_neg_of_pos_of_neg zero_lt_two h1p
  have hexp : lam - 2 = (p : ℝ) * lam := by
    dsimp [lam]; field_simp [h1p.ne]; ring
  have hlam2_gt : -(n : ℝ) < lam - 2 := by
    rw [show lam - 2 = (2 * (p : ℝ)) / (1 - (p : ℝ)) by dsimp [lam]; field_simp [h1p.ne]; ring,
      lt_div_iff_of_neg h1p]
    nlinarith
  have hlam_gt : -(n : ℝ) < lam := by linarith
  have hloc2 := (isPolyLocInt_radPowFun (n := n) (by omega)
    (lam := ((lam - 2 : ℝ) : ℂ)) (by simpa using hlam2_gt)).locallyIntegrable
  refine ⟨hlam2_gt, hlam_lt,
    (isPolyLocInt_radPowFun (n := n) (by omega) (by simpa using hlam_gt)).locallyIntegrable, ?_, ?_⟩
  · intro x
    obtain ⟨U, hU_nhds, hU_int⟩ := hloc2 x
    refine ⟨U, hU_nhds, hU_int.norm.congr ?_⟩
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_spaceND (by omega))] with y hy
    rw [norm_radPowFun_of_ne_zero (lam : ℂ) hy, norm_radPowFun_of_ne_zero ((lam - 2 : ℝ) : ℂ) hy,
      Complex.ofReal_re, Complex.ofReal_re, ← Real.rpow_natCast (‖y‖ ^ lam) p,
      ← Real.rpow_mul (norm_nonneg y), hexp, mul_comm]
  · intro x hx
    rw [radPowFun_of_ne_zero (lam : ℂ) hx, radPowFun_of_ne_zero ((lam - 2 : ℝ) : ℂ) hx,
      ← Complex.ofReal_cpow (norm_nonneg x), ← Complex.ofReal_cpow (norm_nonneg x),
      ← Complex.ofReal_pow, ← Real.rpow_natCast (‖x‖ ^ lam) p,
      ← Real.rpow_mul (norm_nonneg x), hexp, mul_comm]

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions2}`** (`Section 7`, lines 626–640):
complete statement of parts `(a)(1)`, `(a)(2)`, and `(b)` for `-n < λ < 0`. -/
theorem rem_HsPropertiesOfPseudofunctions2 {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    (∀ s : ℝ, MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ↔
      s < lam + (n : ℝ) / 2) ∧
    (∀ s : ℝ, (radPowTempered n lam).MemSobolev s 2 ↔
      lam < -(n : ℝ) / 2 ∧ s < lam + (n : ℝ) / 2) ∧
    LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
    LocallyIntegrable (radPowFun n ((-lam - (n : ℝ) : ℝ) : ℂ)) volume :=
  ⟨rem_HsPropertiesOfPseudofunctions2_a1 hn hlam_gt hlam_lt,
    rem_HsPropertiesOfPseudofunctions2_a2 hn hlam_gt hlam_lt,
    (isPolyLocInt_radPowFun hn (by simpa using hlam_gt)).locallyIntegrable,
    (isPolyLocInt_radPowFun hn (by simp; linarith)).locallyIntegrable⟩

end HigherDimSobolev

end Papers.arxiv_2302_13772
