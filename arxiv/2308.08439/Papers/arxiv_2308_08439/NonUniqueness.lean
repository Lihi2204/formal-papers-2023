module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Papers.arxiv_2308_08439.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Non-Uniqueness and Iso-Quadrispectral Families for Dirac Operators with Two Delays

This module formalizes (under standard Lean axioms) the non-uniqueness results of Section 3 of
`arXiv:2308.08439v1` for recovering Dirac-type functional-differential operators with two constant
delays on $[0, \pi]$ from four boundary value problem spectra when $2a_1 + a_2 / 2 < \pi$ (or when
$a_2 < 2\pi / 5$ in the complementary delay region $S_2$).

## Main declarations

* **Symmetry and Hilbert-space self-adjointness of `hankelDelayOp`**:
  `hankelKernel`, `memLp_hankelKernel`, `hankelKernelL2`, `hankelDelayCLM`,
  `coeFn_hankelDelayCLM`, `memLp_hankelDelayOp`, `integral_hankelDelayOp_mul_eq`,
  `integral_conj_hankelDelayOp_eq`, `isSelfAdjoint_hankelDelayCLM`, `inner_hankelDelayCLM_eq`.
* **Explicit closed-form real $L^2$ eigenpair solving $M(e_1) = e_1$**:
  `hankelWitnessH`, `hankelWitnessE1`, `memLp_hankelWitnessH`, `memLp_hankelWitnessE1`,
  `re_hankelWitnessH_pos`, `re_hankelWitnessE1_pos`, `not_ae_eq_zero_hankelWitnessH`,
  `not_ae_eq_zero_hankelWitnessE1`, `hankelDelayOp_hankelWitnessE1`,
  `hankelDelayCLM_hankelWitnessE1`.
* **Iso-quadrispectral two-delay family when $2a_1 + a_2 / 2 < \pi$**:
  `nonUniqueness_delay_bounds_iff`, `isDiracPotential_familyPotP_of_bounds`,
  `isDiracPotential_familyPotQ_of_bounds`, `kernelK_familyPot_eq_zero`,
  `kernelG_familyPot_eq_piecewise`, `familyP2_sub_alpha12PQ_eq_zero`,
  `familyQ2_sub_alpha1_eq_zero`, `kernelG_familyPot_eq_tail_indicator`,
  `kernelG_familyPot_eq_zero_param`, `charIntegral1_familyPot_eq`, `charIntegral2_familyPot_eq`,
  `charIntegral_familyPot_eq_zero_param`, `not_ae_eq_familyPotP`, `not_ae_eq_familyPotQ`,
  `exists_isoQuadrispectral_family_of_bounds`,
  `exists_isoQuadrispectral_family_of_mem_delayRegionR2`.
* **One-delay reduction non-uniqueness (`P = 0`) on $S_2$ and the lower triangle**:
  `oneDelayFamilyQ2`, `oneDelayFamilyPotQ`, `isDiracPotential_oneDelayFamilyPotQ`,
  `kernelK_zero_oneDelayFamilyPotQ`, `kernelG_zero_oneDelayFamilyPotQ_eq_indicator`,
  `kernelG_zero_oneDelayFamilyPotQ_eq_zero_param`,
  `charIntegral_zero_oneDelayFamilyPotQ_eq_zero_param`, `not_ae_eq_oneDelayFamilyPotQ`,
  `exists_isoQuadrispectral_oneDelay_of_mem_delayRegionS2`.

## Source correspondence

* `DiracTwoDelays.tex` (`arXiv:2308.08439v1`), Section 3 (`\label{400}`, and Remark 3.1, lines
  677–822).

## Formalization Notes

* Minor display-formula typos noted in `arXiv:2308.08439v1`:
  - Line 685 inner upper limit $\pi - t - a_2 / 2$ is a misprint for $\pi - t + a_2 / 2$;
    `integral_hankelDelayOp_mul_eq` proves the identity with $\pi - t + a_2 / 2$.
  - Line 820 (Remark 3.1): $S_2 = S \setminus S_1$ includes $a_2 = \pi / 3$;
    `exists_isoQuadrispectral_oneDelay_of_mem_delayRegionS2` covers all of $S_2$.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2308_08439

/-! ### 1. Symmetry and Hilbert-Space Self-Adjointness of `hankelDelayOp` -/

/-- Two-variable Hankel-type kernel representing `hankelDelayOp h a₁ a₂` on
$(a_1 + a_2 / 2, \pi - a_1)^2$. -/
def hankelKernel (h : ℝ → ℂ) (a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h (p.1 + p.2 - a₂ / 2)
theorem hankelKernel_def (h : ℝ → ℂ) (a₁ a₂ : ℝ) : hankelKernel h a₁ a₂ =
    fun p ↦ (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h (p.1 + p.2 - a₂ / 2) := by rfl
@[simp, grind =] theorem hankelKernel_apply (h : ℝ → ℂ) (a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    hankelKernel h a₁ a₂ p =
      (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h (p.1 + p.2 - a₂ / 2) := by rfl
theorem hankelKernel_swap (h : ℝ → ℂ) (a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    hankelKernel h a₁ a₂ p.swap = hankelKernel h a₁ a₂ p := by
  simp only [hankelKernel_apply, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]

/-- Square-integrability of `hankelKernel h a₁ a₂` on $(a_1 + a_2 / 2, \pi - a_1)^2$ whenever
$h \in L^2(2a_1 + a_2 / 2, \pi)$. -/
theorem memLp_hankelKernel {h : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    MemLp (hankelKernel h a₁ a₂) 2
      ((volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))).prod
        (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) := by
  have hI : MemLp ((Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)).indicator (1 : ℝ → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (memLp_const 1)
  have hJ : MemLp ((Set.Ioo (2 * a₁ + a₂ / 2) Real.pi).indicator h) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hh
  have hcomp := (hI.mul_prod hJ).comp_measurePreserving <|
    ((MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (a₂ / 2))).comp
      (measurePreserving_prod_add volume volume)
  rw [Measure.prod_restrict]
  exact (hcomp.mono_measure (Measure.restrict_le_self
    (s := Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁) ×ˢ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))).ae_eq
    ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (.of_forall fun p hp ↦ by simp [Set.indicator_of_mem hp.1]))

private lemma hankelDelayOp_eq_setIntegral {h f : ℝ → ℂ} {a₁ a₂ x : ℝ}
    (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    hankelDelayOp h a₁ a₂ f x = ∫ t, hankelKernel h a₁ a₂ (x, t) * f t
      ∂volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) := by
  rw [hankelDelayOp_apply, intervalIntegral.integral_of_le (by linarith [hx.2]),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  have hne : ∀ᵐ t ∂volume, t ≠ Real.pi - x + a₂ / 2 := by simp [ae_iff]
  refine integral_congr_ae (hne.mono fun t ht ↦ ?_)
  by_cases ht1 : a₁ + a₂ / 2 < t
  · rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [Set.indicator_of_mem (s := Set.Ioo _ (Real.pi - x + a₂ / 2)) ⟨ht1, hlt⟩,
        Set.indicator_of_mem (s := Set.Ioo _ (Real.pi - a₁)) ⟨ht1, by linarith [hx.1, hlt]⟩,
        hankelKernel_apply, Set.indicator_of_mem (s := Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)
          ⟨by linarith [hx.1, ht1], by linarith [hlt]⟩, add_comm x t, mul_comm]
    · rw [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioo _ _ ↦ not_lt_of_gt hgt hm.2)]
      by_cases htI : t ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)
      · rw [Set.indicator_of_mem htI, hankelKernel_apply, Set.indicator_of_notMem
          (fun hm : x + t - a₂ / 2 ∈ Set.Ioo _ _ ↦ by linarith [hgt, hm.2]), zero_mul]
      · rw [Set.indicator_of_notMem htI]
  · rw [Set.indicator_of_notMem (fun hm : t ∈ Set.Ioo _ _ ↦ ht1 hm.1),
      Set.indicator_of_notMem (fun hm : t ∈ Set.Ioo _ _ ↦ ht1 hm.1)]

/-- Square-integrable $L^2$ element on $(a_1 + a_2 / 2, \pi - a_1)^2$ representing
`hankelKernel h a₁ a₂`. -/
def hankelKernelL2 (h : ℝ → ℂ) (a₁ a₂ : ℝ)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    Lp ℂ 2 ((volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))).prod
      (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :=
  (memLp_hankelKernel hh).toLp (hankelKernel h a₁ a₂)
theorem hankelKernelL2_def (h : ℝ → ℂ) (a₁ a₂ : ℝ)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    hankelKernelL2 h a₁ a₂ hh = (memLp_hankelKernel hh).toLp (hankelKernel h a₁ a₂) := by rfl

/-- Continuous linear operator on $L^2((a_1 + a_2 / 2, \pi - a_1); \mathbb{C})$ induced by
`hankelDelayOp h a₁ a₂`. -/
def hankelDelayCLM (h : ℝ → ℂ) (a₁ a₂ : ℝ)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))) :=
  hilbertSchmidtIntegralCLM (hankelKernelL2 h a₁ a₂ hh)
theorem hankelDelayCLM_def (h : ℝ → ℂ) (a₁ a₂ : ℝ)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    hankelDelayCLM h a₁ a₂ hh = hilbertSchmidtIntegralCLM (hankelKernelL2 h a₁ a₂ hh) := by rfl

/-- Almost-everywhere agreement of `hankelDelayCLM` with `hankelDelayOp` on
$(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem coeFn_hankelDelayCLM {h : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (u : Lp ℂ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    hankelDelayCLM h a₁ a₂ hh u =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))]
      hankelDelayOp h a₁ a₂ u := by
  let μ := volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))
  have hK : hankelKernelL2 h a₁ a₂ hh =ᵐ[μ.prod μ] hankelKernel h a₁ a₂ :=
    MemLp.coeFn_toLp (memLp_hankelKernel hh)
  rw [hankelDelayCLM_def]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (hankelKernelL2 h a₁ a₂ hh) u,
    Measure.ae_ae_of_ae_prod hK, ae_restrict_mem measurableSet_Ioo] with x hx hKx hxI
  rw [hx, hankelDelayOp_eq_setIntegral hxI]
  exact integral_congr_ae (hKx.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Whenever $h \in L^2(2a_1 + a_2 / 2, \pi)$ and $f \in L^2(a_1 + a_2 / 2, \pi - a_1)$, the
image `hankelDelayOp h a₁ a₂ f` belongs to $L^2(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem memLp_hankelDelayOp {h f : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    MemLp (hankelDelayOp h a₁ a₂ f) 2
      (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))) := by
  let μ := volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))
  let u : Lp ℂ 2 μ := hf.toLp f
  have hK : hankelKernelL2 h a₁ a₂ hh =ᵐ[μ.prod μ] hankelKernel h a₁ a₂ :=
    MemLp.coeFn_toLp (memLp_hankelKernel hh)
  refine (memLp_integral_kernel_mul (hankelKernelL2 h a₁ a₂ hh) u).ae_eq ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hK, ae_restrict_mem measurableSet_Ioo] with x hKx hxI
  rw [hankelDelayOp_eq_setIntegral hxI]
  refine integral_congr_ae ?_
  filter_upwards [hKx, hf.coeFn_toLp] with t ht htu
  rw [ht, htu]

/-- Fubini symmetry of `hankelDelayOp` on $(a_1 + a_2 / 2, \pi - a_1)$ when
$2a_1 + a_2 / 2 < \pi$. -/
theorem integral_hankelDelayOp_mul_eq {h f g : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    ∫ x in (a₁ + a₂ / 2)..(Real.pi - a₁), hankelDelayOp h a₁ a₂ f x * g x =
      ∫ t in (a₁ + a₂ / 2)..(Real.pi - a₁), f t * hankelDelayOp h a₁ a₂ g t := by
  let μ := volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))
  have hle : a₁ + a₂ / 2 ≤ Real.pi - a₁ := by linarith [hsum]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hK : MemLp (hankelKernel h a₁ a₂) 2 (μ.prod μ) := memLp_hankelKernel hh
  have hint : Integrable (fun p : ℝ × ℝ ↦ hankelKernel h a₁ a₂ p * (g p.1 * f p.2)) (μ.prod μ) :=
    memLp_one_iff_integrable.mp (hK.mul (hg.mul_prod hf))
  have hint_swap : Integrable (fun p : ℝ × ℝ ↦ hankelKernel h a₁ a₂ p * (f p.1 * g p.2))
      (μ.prod μ) := memLp_one_iff_integrable.mp (hK.mul (hf.mul_prod hg))
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁) :=
    ae_restrict_mem measurableSet_Ioo
  have hL : ∫ x, hankelDelayOp h a₁ a₂ f x * g x ∂μ =
      ∫ p, hankelKernel h a₁ a₂ p * (g p.1 * f p.2) ∂(μ.prod μ) := by
    rw [integral_prod _ hint]; refine integral_congr_ae (hmem.mono fun x hx ↦ ?_)
    dsimp only; rw [hankelDelayOp_eq_setIntegral hx, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hR : ∫ t, f t * hankelDelayOp h a₁ a₂ g t ∂μ =
      ∫ p, hankelKernel h a₁ a₂ p * (f p.1 * g p.2) ∂(μ.prod μ) := by
    rw [integral_prod _ hint_swap]; refine integral_congr_ae (hmem.mono fun t ht ↦ ?_)
    dsimp only; rw [hankelDelayOp_eq_setIntegral ht, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hL, hR, ← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun p ↦ by
    dsimp only; rw [hankelKernel_swap (p := p)]; dsimp only [Prod.fst_swap, Prod.snd_swap]; ring)

private lemma conj_eq_self_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    starRingEnd ℂ z = z := Complex.ext (by simp) (by simp [hz])

/-- Conjugate-linear inner-product symmetry of `hankelDelayOp` on $(a_1 + a_2 / 2, \pi - a_1)$
when $2a_1 + a_2 / 2 < \pi$ and $h$ is real-valued on $(2a_1 + a_2 / 2, \pi)$. -/
theorem integral_conj_hankelDelayOp_eq {h f g : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (hh_real : ∀ x ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi, (h x).im = 0)
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    ∫ x in (a₁ + a₂ / 2)..(Real.pi - a₁), starRingEnd ℂ (hankelDelayOp h a₁ a₂ f x) * g x =
      ∫ t in (a₁ + a₂ / 2)..(Real.pi - a₁), starRingEnd ℂ (f t) * hankelDelayOp h a₁ a₂ g t := by
  have hle : a₁ + a₂ / 2 ≤ Real.pi - a₁ := by linarith [hsum]
  have hconj_op : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁),
      starRingEnd ℂ (hankelDelayOp h a₁ a₂ f x) =
        hankelDelayOp h a₁ a₂ (fun s ↦ starRingEnd ℂ (f s)) x := by
    intro x hx
    have hle_x : a₁ + a₂ / 2 ≤ Real.pi - x + a₂ / 2 := by linarith [hx.2]
    rw [hankelDelayOp_apply, hankelDelayOp_apply, intervalIntegral.integral_of_le hle_x,
      intervalIntegral.integral_of_le hle_x, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have htJ : t + x - a₂ / 2 ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi :=
        ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩
      simp only [map_mul, conj_eq_self_of_im_eq_zero (hh_real _ htJ)]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      show starRingEnd ℂ (hankelDelayOp h a₁ a₂ f x) * g x =
        hankelDelayOp h a₁ a₂ (fun s ↦ starRingEnd ℂ (f s)) x * g x by rw [hconj_op x hx],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  exact integral_hankelDelayOp_mul_eq hsum hh hf.star hg

/-- When $h$ has zero imaginary part on $(2a_1 + a_2 / 2, \pi)$, the bounded Hilbert–Schmidt
operator `hankelDelayCLM h a₁ a₂ hh` is self-adjoint on $L^2((a_1 + a_2 / 2, \pi - a_1))$. -/
theorem isSelfAdjoint_hankelDelayCLM {h : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (hh_real : ∀ x ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi, (h x).im = 0) :
    IsSelfAdjoint (hankelDelayCLM h a₁ a₂ hh) := by
  let μ := volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))
  rw [hankelDelayCLM_def]
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_eq_iff.mpr ?_)
  have hK : hankelKernelL2 h a₁ a₂ hh =ᵐ[μ.prod μ] hankelKernel h a₁ a₂ :=
    MemLp.coeFn_toLp (memLp_hankelKernel hh)
  filter_upwards [hK, (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK] with q hq hqs
  have hqs' : hankelKernelL2 h a₁ a₂ hh q.swap = hankelKernel h a₁ a₂ q.swap := hqs
  change starRingEnd ℂ (hankelKernelL2 h a₁ a₂ hh q.swap) = hankelKernelL2 h a₁ a₂ hh q
  rw [hqs', hq, hankelKernel_swap, hankelKernel_apply]
  by_cases hm : q.1 + q.2 - a₂ / 2 ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi
  · simp [Set.indicator_of_mem hm, conj_eq_self_of_im_eq_zero (hh_real _ hm)]
  · simp [Set.indicator_of_notMem hm]

/-- Hilbert-space inner-product symmetry $\langle M u, v \rangle_{L^2} = \langle u, M v \rangle$
for `hankelDelayCLM` when $h$ is real-valued on $(2a_1 + a_2 / 2, \pi)$. -/
theorem inner_hankelDelayCLM_eq {h : ℝ → ℂ} {a₁ a₂ : ℝ}
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (hh_real : ∀ x ∈ Set.Ioo (2 * a₁ + a₂ / 2) Real.pi, (h x).im = 0)
    (u v : Lp ℂ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    ⟪hankelDelayCLM h a₁ a₂ hh u, v⟫_ℂ = ⟪u, hankelDelayCLM h a₁ a₂ hh v⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_hankelDelayCLM hh hh_real)) u v

/-! ### 2. Explicit Closed-Form Real $L^2$ Eigenpair Solving $M(e_1) = e_1$ -/

/-- Constant positive real-valued kernel witness
$h(x) = \frac{\pi}{2(\pi - 2a_1 - a_2 / 2)}$ for which `hankelDelayOp` admits eigenvalue $1$ on
$(a_1 + a_2 / 2, \pi - a_1)$ whenever $2a_1 + a_2 / 2 < \pi$. -/
def hankelWitnessH (a₁ a₂ : ℝ) : ℝ → ℂ :=
  fun _ ↦ ((Real.pi / (2 * (Real.pi - 2 * a₁ - a₂ / 2)) : ℝ) : ℂ)

theorem hankelWitnessH_def (a₁ a₂ : ℝ) :
    hankelWitnessH a₁ a₂ = fun _ ↦ ((Real.pi / (2 * (Real.pi - 2 * a₁ - a₂ / 2)) : ℝ) : ℂ) := by
  rfl
@[simp, grind =] theorem hankelWitnessH_apply (a₁ a₂ x : ℝ) :
    hankelWitnessH a₁ a₂ x = ((Real.pi / (2 * (Real.pi - 2 * a₁ - a₂ / 2)) : ℝ) : ℂ) := by rfl

/-- Closed-form real-valued cosine eigenfunction witness
$e_1(x) = \cos\!\left(\frac{\pi(x - a_1 - a_2 / 2)}{2(\pi - 2a_1 - a_2 / 2)}\right)$ satisfying
`hankelDelayOp (hankelWitnessH a₁ a₂) a₁ a₂ (hankelWitnessE1 a₁ a₂) x = hankelWitnessE1 a₁ a₂ x`
on $(a_1 + a_2 / 2, \pi - a_1)$. -/
def hankelWitnessE1 (a₁ a₂ x : ℝ) : ℂ :=
  (Real.cos (Real.pi * (x - a₁ - a₂ / 2) / (2 * (Real.pi - 2 * a₁ - a₂ / 2))) : ℂ)

theorem hankelWitnessE1_def (a₁ a₂ : ℝ) : hankelWitnessE1 a₁ a₂ = fun x ↦
    (Real.cos (Real.pi * (x - a₁ - a₂ / 2) / (2 * (Real.pi - 2 * a₁ - a₂ / 2))) : ℂ) := by rfl
@[simp, grind =] theorem hankelWitnessE1_apply (a₁ a₂ x : ℝ) : hankelWitnessE1 a₁ a₂ x =
    (Real.cos (Real.pi * (x - a₁ - a₂ / 2) / (2 * (Real.pi - 2 * a₁ - a₂ / 2))) : ℂ) := by rfl
theorem im_hankelWitnessH (a₁ a₂ x : ℝ) : (hankelWitnessH a₁ a₂ x).im = 0 := by
  simp only [hankelWitnessH_apply, Complex.ofReal_im]
theorem im_hankelWitnessE1 (a₁ a₂ x : ℝ) : (hankelWitnessE1 a₁ a₂ x).im = 0 := by
  simp only [hankelWitnessE1_apply, Complex.ofReal_im]
theorem conj_hankelWitnessH (a₁ a₂ x : ℝ) :
    starRingEnd ℂ (hankelWitnessH a₁ a₂ x) = hankelWitnessH a₁ a₂ x := by
  simp only [hankelWitnessH_apply, Complex.conj_ofReal]
theorem conj_hankelWitnessE1 (a₁ a₂ x : ℝ) :
    starRingEnd ℂ (hankelWitnessE1 a₁ a₂ x) = hankelWitnessE1 a₁ a₂ x := by
  simp only [hankelWitnessE1_apply, Complex.conj_ofReal]

/-- Strict positivity of the real part of `hankelWitnessH` when $2a_1 + a_2 / 2 < \pi$. -/
theorem re_hankelWitnessH_pos {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) (x : ℝ) :
    0 < (hankelWitnessH a₁ a₂ x).re := by
  simp only [hankelWitnessH_apply, Complex.ofReal_re]; exact div_pos Real.pi_pos (by linarith)

theorem hankelWitnessH_ne_zero {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) (x : ℝ) :
    hankelWitnessH a₁ a₂ x ≠ 0 := by
  intro h; have hpos := re_hankelWitnessH_pos hsum x
  rw [h, Complex.zero_re] at hpos; exact hpos.false

/-- Strict positivity of the real part of `hankelWitnessE1` on $(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem re_hankelWitnessE1_pos {a₁ a₂ x : ℝ} (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    0 < (hankelWitnessE1 a₁ a₂ x).re := by
  simp only [hankelWitnessE1_apply, Complex.ofReal_re]
  have hnum_pos : 0 < Real.pi * (x - a₁ - a₂ / 2) := mul_pos Real.pi_pos (by linarith [hx.1])
  have hden_pos : 0 < 2 * (Real.pi - 2 * a₁ - a₂ / 2) := by linarith [hx.1, hx.2]
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hnum_pos hden_pos, Real.pi_pos], ?_⟩
  rw [div_lt_iff₀ hden_pos]
  have hlt : x - a₁ - a₂ / 2 < Real.pi - 2 * a₁ - a₂ / 2 := by linarith [hx.2]
  linarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem hankelWitnessE1_ne_zero {a₁ a₂ x : ℝ} (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    hankelWitnessE1 a₁ a₂ x ≠ 0 := by
  intro h; have hpos := re_hankelWitnessE1_pos hx
  rw [h, Complex.zero_re] at hpos; exact hpos.false

/-- Square-integrability of `hankelWitnessH` on $(2a_1 + a_2 / 2, \pi)$. -/
theorem memLp_hankelWitnessH (a₁ a₂ : ℝ) :
    MemLp (hankelWitnessH a₁ a₂) 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)) :=
  memLp_const _

/-- Square-integrability of `hankelWitnessE1` on $(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem memLp_hankelWitnessE1 (a₁ a₂ : ℝ) :
    MemLp (hankelWitnessE1 a₁ a₂) 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))) := by
  have hcont : Continuous (hankelWitnessE1 a₁ a₂) := by rw [hankelWitnessE1_def]; fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  rw [hankelWitnessE1_apply, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _

private lemma not_ae_eq_zero_of_ne_zero_on_Ioo {f : ℝ → ℂ} {c d : ℝ} (hcd : c < d)
    (hne : ∀ x ∈ Set.Ioo c d, f x ≠ 0) :
    ¬ (f =ᵐ[volume.restrict (Set.Ioo c d)] 0) := by
  intro hae
  have hempty : ∀ᵐ x ∂volume, x ∉ Set.Ioo c d :=
    ((ae_restrict_iff' measurableSet_Ioo).mp hae).mono fun x hx hm ↦ hne x hm (hx hm)
  have hvol0 : volume (Set.Ioo c d) = 0 := by rwa [← compl_compl (Set.Ioo c d), ← mem_ae_iff]
  have hpos : 0 < volume (Set.Ioo c d) := by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  exact hpos.ne' hvol0

/-- When $2a_1 + a_2 / 2 < \pi$, `hankelWitnessH a₁ a₂` does not vanish almost everywhere on
$(2a_1 + a_2 / 2, \pi)$. -/
theorem not_ae_eq_zero_hankelWitnessH {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    ¬ (hankelWitnessH a₁ a₂ =ᵐ[volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)] 0) :=
  not_ae_eq_zero_of_ne_zero_on_Ioo hsum fun x _ ↦ hankelWitnessH_ne_zero hsum x

/-- When $2a_1 + a_2 / 2 < \pi$, `hankelWitnessE1 a₁ a₂` does not vanish almost everywhere on
$(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem not_ae_eq_zero_hankelWitnessE1 {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    ¬ (hankelWitnessE1 a₁ a₂ =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))] 0) :=
  not_ae_eq_zero_of_ne_zero_on_Ioo (by linarith) fun _ hx ↦ hankelWitnessE1_ne_zero hx

/-- Exact closed-form eigenfunction identity: when $2a_1 + a_2 / 2 < \pi$, `hankelWitnessE1 a₁ a₂`
is an eigenfunction of `hankelDelayOp (hankelWitnessH a₁ a₂) a₁ a₂` with eigenvalue $1$ at every
point of $(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem hankelDelayOp_hankelWitnessE1 {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁),
      hankelDelayOp (hankelWitnessH a₁ a₂) a₁ a₂ (hankelWitnessE1 a₁ a₂) x =
        hankelWitnessE1 a₁ a₂ x := by
  intro x _
  let δ := Real.pi - 2 * a₁ - a₂ / 2
  have hδ : Real.pi - 2 * a₁ - a₂ / 2 ≠ 0 := by linarith
  let ω := Real.pi / (2 * δ)
  let F : ℝ → ℝ := fun t ↦ Real.sin (ω * (t - a₁ - a₂ / 2))
  let f' : ℝ → ℝ := fun t ↦ Real.cos (ω * (t - a₁ - a₂ / 2)) * ω
  have hderiv : ∀ t ∈ Set.uIcc (a₁ + a₂ / 2) (Real.pi - x + a₂ / 2), HasDerivAt F (f' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s ↦ ω * (s - a₁ - a₂ / 2)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a₁ |>.sub_const (a₂ / 2)).const_mul ω
    exact (Real.hasDerivAt_sin (ω * (t - a₁ - a₂ / 2))).comp t hlin
  have hint : IntervalIntegrable f' volume (a₁ + a₂ / 2) (Real.pi - x + a₂ / 2) :=
    (by fun_prop : Continuous f').intervalIntegrable _ _
  have heq : (fun t ↦ hankelWitnessE1 a₁ a₂ t * hankelWitnessH a₁ a₂ (t + x - a₂ / 2)) =
      fun t ↦ (f' t : ℂ) := by
    ext t; rw [hankelWitnessE1_apply, hankelWitnessH_apply, ← Complex.ofReal_mul]
    congr 3; dsimp only [ω, δ]; ring
  rw [hankelDelayOp_apply, heq, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hankelWitnessE1_apply]
  congr 1
  have hF0 : F (a₁ + a₂ / 2) = 0 := by simp [F]
  have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  have harg : ω * (Real.pi - x + a₂ / 2 - a₁ - a₂ / 2) =
      Real.pi / 2 - Real.pi * (x - a₁ - a₂ / 2) / (2 * δ) := by
    dsimp only [ω]
    rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, ← add_div, div_eq_div_iff h2δ two_ne_zero]
    dsimp only [δ]; ring
  rw [hF0, sub_zero]; dsimp only [F]; rw [harg, Real.sin_pi_div_two_sub]

/-- Hilbert-space eigenfunction identity $M(e_1) = e_1$ in $L^2(a_1 + a_2 / 2, \pi - a_1)$ for
`hankelDelayCLM` with `hankelWitnessH` and `hankelWitnessE1`. -/
theorem hankelDelayCLM_hankelWitnessE1 {a₁ a₂ : ℝ} (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    hankelDelayCLM (hankelWitnessH a₁ a₂) a₁ a₂ (memLp_hankelWitnessH a₁ a₂)
      ((memLp_hankelWitnessE1 a₁ a₂).toLp (hankelWitnessE1 a₁ a₂)) =
      (memLp_hankelWitnessE1 a₁ a₂).toLp (hankelWitnessE1 a₁ a₂) := by
  let u := (memLp_hankelWitnessE1 a₁ a₂).toLp (hankelWitnessE1 a₁ a₂)
  apply Lp.ext
  have hu : (u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))]
      hankelWitnessE1 a₁ a₂ := (memLp_hankelWitnessE1 a₁ a₂).coeFn_toLp
  have hu_restrict : ∀ᵐ t ∂volume, t ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁) →
      u t = hankelWitnessE1 a₁ a₂ t := (ae_restrict_iff' measurableSet_Ioo).mp hu
  filter_upwards [coeFn_hankelDelayCLM (memLp_hankelWitnessH a₁ a₂) u, hu,
    ae_restrict_mem measurableSet_Ioo] with x hx hux hxI
  have hle : a₁ + a₂ / 2 ≤ Real.pi - x + a₂ / 2 := by linarith [hxI.2]
  rw [hx, hux, ← hankelDelayOp_hankelWitnessE1 hsum x hxI, hankelDelayOp_apply,
    hankelDelayOp_apply, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (hu_restrict.mono fun t ht ↦ ?_)
  by_cases htIₓ : t ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - x + a₂ / 2)
  · rw [Set.indicator_of_mem htIₓ, Set.indicator_of_mem htIₓ,
      ht ⟨htIₓ.1, by linarith [hxI.1, htIₓ.2]⟩]
  · rw [Set.indicator_of_notMem htIₓ, Set.indicator_of_notMem htIₓ]

/-! ### 3. Iso-Quadrispectral Family and Non-Uniqueness When $2a_1 + a_2 / 2 < \pi$ -/

private lemma intervalIntegral_eq_of_eq_zero_left {f : ℝ → ℂ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h0 : ∀ x ∈ Set.Ioo a b, f x = 0) :
    (∫ x in a..c, f x) = ∫ x in b..c, f x := by
  rw [intervalIntegral.integral_of_le (hab.trans hbc), intervalIntegral.integral_of_le hbc,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hne : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff]
  refine integral_congr_ae (hne.mono fun x hxb ↦ ?_)
  rcases lt_or_gt_of_ne hxb with hlt | hgt
  · rw [Set.indicator_of_notMem (s := Set.Ioo b c) (fun hm ↦ not_lt_of_gt hlt hm.1)]
    by_cases ha : a < x
    · rw [Set.indicator_of_mem (s := Set.Ioo a c) ⟨ha, lt_of_lt_of_le hlt hbc⟩, h0 x ⟨ha, hlt⟩]
    · rw [Set.indicator_of_notMem (s := Set.Ioo a c) (fun hm ↦ ha hm.1)]
  · by_cases hc : x < c
    · rw [Set.indicator_of_mem (s := Set.Ioo a c) ⟨lt_of_le_of_lt hab hgt, hc⟩,
        Set.indicator_of_mem (s := Set.Ioo b c) ⟨hgt, hc⟩]
    · rw [Set.indicator_of_notMem (s := Set.Ioo a c) (fun hm ↦ hc hm.2),
        Set.indicator_of_notMem (s := Set.Ioo b c) (fun hm ↦ hc hm.2)]

private lemma intervalIntegral_eq_zero_of_Ioo {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Set.Ioo a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ h0 x hx, integral_zero]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hfg x hx

/-- Equivalence between the full six-inequality delay box
$\pi / 3 \le a_1 < 2\pi / 5$, $\pi / 3 \le a_2 < 2\pi / 3$, $a_1 < a_2$, $2a_1 + a_2 / 2 < \pi$
and its three irredundant defining inequalities $\pi / 3 \le a_1$, $a_1 < a_2$, and
$2a_1 + a_2 / 2 < \pi$. -/
theorem nonUniqueness_delay_bounds_iff (a₁ a₂ : ℝ) :
    (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ Real.pi / 3 ≤ a₂ ∧
      a₂ < 2 * Real.pi / 3 ∧ a₁ < a₂ ∧ 2 * a₁ + a₂ / 2 < Real.pi) ↔
      (Real.pi / 3 ≤ a₁ ∧ a₁ < a₂ ∧ 2 * a₁ + a₂ / 2 < Real.pi) :=
  ⟨fun ⟨h1, _, _, _, h5, h6⟩ ↦ ⟨h1, h5, h6⟩,
    fun ⟨h1, h5, h6⟩ ↦ ⟨h1, by linarith, by linarith, by linarith, h5, h6⟩⟩

/-- When $\pi / 3 \le a_1 < a_2$ and $e_1, h$ belong to $L^2$ on their respective support
intervals, `familyPotP h e₁ a₁ a₂ β` is a Dirac potential with delay threshold $a_1$. -/
theorem isDiracPotential_familyPotP_of_bounds {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (he₁ : MemLp e₁ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi))) :
    IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) :=
  isDiracPotential_familyPotP β (by linarith [Real.pi_pos, ha₁])
    (by linarith [Real.pi_pos, ha₁, ha₁₂]) he₁ hh

/-- When $\pi / 3 \le a_1$, $2a_1 + a_2 / 2 < \pi$, and $e_1 \in L^2(a_1 + a_2 / 2, \pi - a_1)$,
`familyPotQ e₁ a₁ a₂ β` is a Dirac potential with delay threshold $a_2$. -/
theorem isDiracPotential_familyPotQ_of_bounds {e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (he₁ : MemLp e₁ 2 (volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)))) :
    IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β) :=
  isDiracPotential_familyPotQ β (by linarith [ha₁, hsum]) he₁

/-- Identical vanishing $K^m(x) = 0$ of the total characteristic kernel `kernelK` for the
off-diagonal potential family `(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)`. -/
@[simp, grind =] theorem kernelK_familyPot_eq_zero (h e₁ : ℝ → ℂ) (a₁ a₂ : ℝ) (β : ℂ) (m : Fin 2)
    (x : ℝ) : kernelK (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x = 0 := by
  rw [kernelK_def, kernelK1_def, kernelK2_def, kernelK12_def, kernelK21_def]; simp

private lemma alpha2_familyQ2_eq_zero {e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (ha : Real.pi ≤ a₁ + 2 * a₂) (hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)) :
    alpha2 (familyQ2 e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₂ x = 0 := by
  rw [alpha2_def]; exact intervalIntegral_eq_zero_of_Ioo (by linarith [hx.2]) fun t ht ↦ by
    rw [familyQ2_of_notMem e₁ (x := t) β (fun hm ↦ by linarith [hx.1, ht.1, hm.2, ha]), zero_mul]

private lemma alpha12QP_familyQ2_familyP2_eq_zero {h e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (ha : Real.pi ≤ 2 * a₁ + a₂) (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    alpha12QP (familyQ2 e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ a₂ x = 0 := by
  rw [alpha12QP_def]; exact intervalIntegral_eq_zero_of_Ioo (by linarith [hx.2]) fun t ht ↦ by
    rw [familyQ2_of_notMem e₁ (x := t) β (fun hm ↦ by linarith [hx.1, ht.1, hm.2, ha]), zero_mul]

private lemma alpha1_familyP2_eq_zero_of_ge {h e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (ha₁ : 0 ≤ a₁) (hx_lo : Real.pi - a₁ - a₂ / 2 ≤ x) (hx_hi : x < Real.pi - a₁) :
    alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ x = 0 := by
  rw [alpha1_def]; exact intervalIntegral_eq_zero_of_Ioo (by linarith) fun t ht ↦ by
    rw [familyP2_of_notMem h e₁ (x := t - x) β (fun hm ↦ by linarith [ht.2, hm.1])
      (fun hm ↦ by linarith [ht.2, hm.1]), mul_zero]

private lemma alpha12PQ_familyP2_familyQ2_eq_zero_of_ge {h e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (hx_lo : Real.pi - 3 * a₁ / 2 ≤ x) (hx_hi : x < Real.pi - (a₁ + a₂) / 2) :
    alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ x = 0 := by
  rw [alpha12PQ_def]; exact intervalIntegral_eq_zero_of_Ioo (by linarith) fun t ht ↦ by
    rw [familyQ2_of_notMem e₁ (x := t - x - (a₁ - a₂) / 2) β
      (fun hm ↦ by linarith [ht.2, hm.1]), mul_zero]

private lemma indicator_Ioo_split_two (s s₁ s₂ : Set ℝ) (f : ℝ → ℂ) (x : ℝ)
    (h₁ : s₁ ⊆ s) (h₂ : s₂ ⊆ s) (hdisj : Disjoint s₁ s₂)
    (h0 : ∀ y ∈ s, y ∉ s₁ → y ∉ s₂ → f y = 0) :
    s.indicator f x = s₁.indicator f x + s₂.indicator f x := by
  by_cases hx1 : x ∈ s₁
  · rw [Set.indicator_of_mem (h₁ hx1), Set.indicator_of_mem hx1,
      Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx1), add_zero]
  · by_cases hx2 : x ∈ s₂
    · rw [Set.indicator_of_mem (h₂ hx2), Set.indicator_of_notMem hx1,
        Set.indicator_of_mem hx2, zero_add]
    · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, h0 x hx hx1 hx2]
      · exact Set.indicator_of_notMem hx _

private lemma indicator_Ioo_trim (s s₁ : Set ℝ) (f : ℝ → ℂ) (x : ℝ)
    (h₁ : s₁ ⊆ s) (h0 : ∀ y ∈ s, y ∉ s₁ → f y = 0) :
    s.indicator f x = s₁.indicator f x := by
  by_cases hx1 : x ∈ s₁
  · rw [Set.indicator_of_mem (h₁ hx1), Set.indicator_of_mem hx1]
  · rw [Set.indicator_of_notMem hx1]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, h0 x hx hx1]
    · exact Set.indicator_of_notMem hx _

/-- Three-interval decomposition of the complementary kernel `kernelG` for
`(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` when $\pi / 3 \le a_1 < a_2$ and
$2a_1 + a_2 / 2 < \pi$. -/
theorem kernelG_familyPot_eq_piecewise (h e₁ : ℝ → ℂ) {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (x : ℝ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x =
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ paritySign m * (familyP2 h e₁ a₁ a₂ β (y + a₁ / 2) -
          alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ y)) x +
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ familyQ2 e₁ a₁ a₂ β (y + a₂ / 2) -
          alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ y) x +
      (Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2)).indicator
        (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2)) x := by
  have hpi := Real.pi_pos
  have hG21 : kernelG21 (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x = 0 := by
    by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
    · rw [kernelG21_of_mem _ _ a₁ a₂ m hx]
      simp [alpha12QP_familyQ2_familyP2_eq_zero β (by linarith) hx]
    · exact kernelG21_of_notMem _ _ a₁ a₂ m hx
  have hG2 : kernelG2 (familyPotQ e₁ a₁ a₂ β) a₂ x =
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ familyQ2 e₁ a₁ a₂ β (y + a₂ / 2)) x := by
    rw [kernelG2_def]
    simp only [potEntry1_familyPotQ, potEntry2_familyPotQ, alpha2_zero_left, zero_add]
    rw [indicator_Ioo_trim (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2))
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)) _ x
      (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) fun y _ hyS2 ↦ by
        rw [familyQ2_of_notMem e₁ (x := y + a₂ / 2) β
          (fun hm ↦ hyS2 ⟨by linarith [hm.1], by linarith [hm.2]⟩), zero_sub, neg_eq_zero]
        by_cases hy_in : y ∈ Set.Ioo a₂ (Real.pi - a₂)
        · rw [Set.indicator_of_mem hy_in]
          exact alpha2_familyQ2_eq_zero (a₁ := a₁) β (by linarith) hy_in
        · exact Set.indicator_of_notMem hy_in _]
    by_cases hxS2 : x ∈ Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)
    · rw [Set.indicator_of_mem hxS2, Set.indicator_of_mem hxS2]
      by_cases hx_in : x ∈ Set.Ioo a₂ (Real.pi - a₂)
      · rw [Set.indicator_of_mem hx_in,
          alpha2_familyQ2_eq_zero (a₁ := a₁) β (by linarith) hx_in, sub_zero]
      · rw [Set.indicator_of_notMem hx_in, sub_zero]
    · rw [Set.indicator_of_notMem hxS2, Set.indicator_of_notMem hxS2]
  have hG12 : kernelG12 (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x =
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ -paritySign m * alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ y)
        x := by
    rw [kernelG12_def]
    simp only [potEntry1_familyPotP, potEntry2_familyPotP, potEntry1_familyPotQ,
      potEntry2_familyPotQ, alpha12PQ_zero_left, mul_zero, zero_sub, neg_mul]
    exact indicator_Ioo_trim (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)) _ x
      (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) fun y hy hyS1 ↦ by
        rw [alpha12PQ_familyP2_familyQ2_eq_zero_of_ge β
          (le_of_not_gt fun hlt ↦ hyS1 ⟨hy.1, hlt⟩) hy.2, mul_zero, neg_zero]
  have hG1 : kernelG1 (familyPotP h e₁ a₁ a₂ β) a₁ m x =
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2)) x +
      (Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2)).indicator
        (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2)) x -
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ y) x := by
    have hsplit : (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
        (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2) -
          (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun z ↦ alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ z) y) x =
        (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
          (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2)) x -
        (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)).indicator
          (fun y ↦ (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun z ↦ alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ z) y) x := by
      by_cases hx1 : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) <;> simp [hx1]
    rw [kernelG1_def]
    simp only [potEntry1_familyPotP, potEntry2_familyPotP, alpha1_zero_left, zero_add]
    rw [hsplit, indicator_Ioo_split_two (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2))
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2))
      (Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2)) _ x
      (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
      (Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1])
      (fun y _ hy1 hy2 ↦ by
        rw [familyP2_of_notMem h e₁ (x := y + a₁ / 2) β
          (fun hm ↦ hy1 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
          (fun hm ↦ hy2 ⟨by linarith [hm.1], by linarith [hm.2]⟩), mul_zero]),
      indicator_Ioo_trim (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2))
        (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)) _ x
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (fun y _ hyS2 ↦ by
          by_cases hya : y ∈ Set.Ioo a₁ (Real.pi - a₁)
          · rw [Set.indicator_of_mem hya]
            exact alpha1_familyP2_eq_zero_of_ge β (by linarith)
              (le_of_not_gt fun hlt ↦ hyS2 ⟨hya.1, hlt⟩) hya.2
          · exact Set.indicator_of_notMem hya _)]
    by_cases hxS2 : x ∈ Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)
    · rw [Set.indicator_of_mem hxS2, Set.indicator_of_mem hxS2,
        Set.indicator_of_mem (s := Set.Ioo a₁ (Real.pi - a₁)) ⟨hxS2.1, by linarith [hxS2.2]⟩]
    · rw [Set.indicator_of_notMem hxS2, Set.indicator_of_notMem hxS2]
  rw [kernelG_def, hG1, hG2, hG12, hG21, add_zero]
  have c1 : (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ paritySign m * familyP2 h e₁ a₁ a₂ β (y + a₁ / 2)) x +
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ -paritySign m * alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ y)
        x =
      (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
        (fun y ↦ paritySign m * (familyP2 h e₁ a₁ a₂ β (y + a₁ / 2) -
          alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ y)) x := by
    by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)
    · simp only [Set.indicator_of_mem hx]; ring
    · simp [Set.indicator_of_notMem hx]
  have c2 : (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ familyQ2 e₁ a₁ a₂ β (y + a₂ / 2)) x -
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ y) x =
      (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
        (fun y ↦ familyQ2 e₁ a₁ a₂ β (y + a₂ / 2) -
          alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ y) x := by
    by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2) <;> simp [hx]
  linear_combination c1 + c2

/-- Vanishing of $U(x) = p_2^\beta(x) - \alpha_{p_2^\beta q_2^\beta}^{12}(x - a_1 / 2)$ on
$(a_1 + a_2 / 2, \pi - a_1)$ whenever $e_1$ solves `hankelDelayOp h a₁ a₂ e₁ x = e₁ x`. -/
theorem familyP2_sub_alpha12PQ_eq_zero {h e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (heig : ∀ y ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ y = e₁ y)
    (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    familyP2 h e₁ a₁ a₂ β x -
      alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ (x - a₁ / 2) = 0 := by
  have hsep : Real.pi - a₁ ≤ 2 * a₁ + a₂ / 2 := by linarith
  let F : ℝ → ℂ := fun s ↦ familyP2 h e₁ a₁ a₂ β (s + x - a₂ / 2) * familyQ2 e₁ a₁ a₂ β s
  have hlow : x - a₁ / 2 + (a₁ + a₂) / 2 = x + a₂ / 2 := by ring
  have hshift_eq : (fun t ↦ familyP2 h e₁ a₁ a₂ β t *
        familyQ2 e₁ a₁ a₂ β (t - (x - a₁ / 2) - (a₁ - a₂) / 2)) =
      fun t ↦ F (t + (-x + a₂ / 2)) := by ext t; dsimp only [F]; congr 2 <;> ring
  rw [familyP2_of_mem_mid h e₁ β hsep hx, alpha12PQ_def, hlow, hshift_eq,
    intervalIntegral.integral_comp_add_right F (-x + a₂ / 2)]
  have hlim1 : x + a₂ / 2 + (-x + a₂ / 2) = a₂ := by ring
  have hlim2 : Real.pi + (-x + a₂ / 2) = Real.pi - x + a₂ / 2 := by ring
  rw [hlim1, hlim2, intervalIntegral_eq_of_eq_zero_left (f := F)
    (a := a₂) (b := a₁ + a₂ / 2) (c := Real.pi - x + a₂ / 2)
    (by linarith [hx.1, hx.2]) (by linarith [hx.2]) fun s hs ↦ by
      dsimp only [F]
      rw [familyQ2_of_notMem e₁ (x := s) β (fun hm ↦ not_lt_of_gt hs.2 hm.1), mul_zero]]
  have hcongr := intervalIntegral_congr_Ioo (f := F)
    (g := fun s ↦ β * (e₁ s * h (s + x - a₂ / 2)))
    (a := a₁ + a₂ / 2) (b := Real.pi - x + a₂ / 2) (by linarith [hx.2]) fun s hs ↦ by
      dsimp only [F]
      rw [familyQ2_of_mem e₁ (x := s) β ⟨hs.1, by linarith [hx.1, hs.2]⟩,
        familyP2_of_mem_tail h e₁ (x := s + x - a₂ / 2) β hsep
          ⟨by linarith [hs.1, hx.1], by linarith [hs.2]⟩]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← hankelDelayOp_apply, heig x hx, sub_self]

/-- Vanishing of $V(x) = q_2^\beta(x) - \alpha_{p_2^\beta p_2^\beta}^1(x - a_2 / 2)$ on
$(a_1 + a_2 / 2, \pi - a_1)$ whenever $e_1$ solves `hankelDelayOp h a₁ a₂ e₁ x = e₁ x`. -/
theorem familyQ2_sub_alpha1_eq_zero {h e₁ : ℝ → ℂ} {a₁ a₂ x : ℝ} (β : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (heig : ∀ y ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ y = e₁ y)
    (hx : x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁)) :
    familyQ2 e₁ a₁ a₂ β x -
      alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ (x - a₂ / 2) = 0 := by
  have hsep : Real.pi - a₁ ≤ 2 * a₁ + a₂ / 2 := by linarith
  let F : ℝ → ℂ := fun s ↦ familyP2 h e₁ a₁ a₂ β (s + x - a₂ / 2) * familyP2 h e₁ a₁ a₂ β s
  have hshift_eq : (fun t ↦ familyP2 h e₁ a₁ a₂ β t * familyP2 h e₁ a₁ a₂ β (t - (x - a₂ / 2))) =
      fun t ↦ F (t + (-x + a₂ / 2)) := by ext t; dsimp only [F]; congr 2 <;> ring
  rw [familyQ2_of_mem e₁ β hx, alpha1_def, hshift_eq,
    intervalIntegral.integral_comp_add_right F (-x + a₂ / 2)]
  have hlim1 : x - a₂ / 2 + a₁ + (-x + a₂ / 2) = a₁ := by ring
  have hlim2 : Real.pi + (-x + a₂ / 2) = Real.pi - x + a₂ / 2 := by ring
  rw [hlim1, hlim2, intervalIntegral_eq_of_eq_zero_left (f := F)
    (a := a₁) (b := a₁ + a₂ / 2) (c := Real.pi - x + a₂ / 2)
    (by linarith) (by linarith [hx.2]) fun s hs ↦ by
      dsimp only [F]
      rw [familyP2_of_notMem h e₁ (x := s) β (fun hm ↦ not_lt_of_gt hs.2 hm.1)
        (fun hm ↦ by linarith [hs.2, hm.1, Real.pi_pos]), mul_zero]]
  have hcongr := intervalIntegral_congr_Ioo (f := F)
    (g := fun s ↦ β * (e₁ s * h (s + x - a₂ / 2)))
    (a := a₁ + a₂ / 2) (b := Real.pi - x + a₂ / 2) (by linarith [hx.2]) fun s hs ↦ by
      dsimp only [F]
      rw [familyP2_of_mem_mid h e₁ (x := s) β hsep ⟨hs.1, by linarith [hx.1, hs.2]⟩,
        familyP2_of_mem_tail h e₁ (x := s + x - a₂ / 2) β hsep
          ⟨by linarith [hs.1, hx.1], by linarith [hs.2]⟩]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← hankelDelayOp_apply, heig x hx, sub_self]

/-- Pointwise $\beta$-independent collapse of `kernelG` to the tail indicator
$\mathbbm{1}_{(3a_1 / 2 + a_2 / 2, \pi - a_1 / 2)}(y \mapsto (-1)^m h(y + a_1 / 2))$ when
$\pi / 3 \le a_1 < a_2$, $2a_1 + a_2 / 2 < \pi$, and $M(e_1) = e_1$. -/
theorem kernelG_familyPot_eq_tail_indicator {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2)
    (x : ℝ) (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ y ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ y = e₁ y) :
    kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x =
      (Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2)).indicator
        (fun y ↦ paritySign m * h (y + a₁ / 2)) x := by
  have ha₂ : 0 ≤ a₂ := by linarith [Real.pi_pos]
  have hsep : Real.pi - a₁ ≤ 2 * a₁ + a₂ / 2 := by linarith
  rw [kernelG_familyPot_eq_piecewise h e₁ β m x ha₁ ha₁₂ hsum]
  have h1 : (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)).indicator
      (fun y ↦ paritySign m * (familyP2 h e₁ a₁ a₂ β (y + a₁ / 2) -
        alpha12PQ (familyP2 h e₁ a₁ a₂ β) (familyQ2 e₁ a₁ a₂ β) a₁ a₂ y)) x = 0 := by
    by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - 3 * a₁ / 2)
    · rw [Set.indicator_of_mem hx]
      have hU := familyP2_sub_alpha12PQ_eq_zero (x := x + a₁ / 2) β ha₁ ha₂ heig
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have harg : x + a₁ / 2 - a₁ / 2 = x := by ring
      rw [harg] at hU; rw [hU, mul_zero]
    · exact Set.indicator_of_notMem hx _
  have h2 : (Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)).indicator
      (fun y ↦ familyQ2 e₁ a₁ a₂ β (y + a₂ / 2) -
        alpha1 (familyP2 h e₁ a₁ a₂ β) (familyP2 h e₁ a₁ a₂ β) a₁ y) x = 0 := by
    by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁ - a₂ / 2)
    · rw [Set.indicator_of_mem hx]
      have hV := familyQ2_sub_alpha1_eq_zero (x := x + a₂ / 2) β ha₁ ha₂ heig
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have harg : x + a₂ / 2 - a₂ / 2 = x := by ring
      rwa [harg] at hV
    · exact Set.indicator_of_notMem hx _
  rw [h1, h2, zero_add, zero_add]
  by_cases hx : x ∈ Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      familyP2_of_mem_tail h e₁ (x := x + a₁ / 2) β hsep
        ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- Pointwise $\beta$-independence of `kernelG` for `(familyPotP, familyPotQ)`. -/
theorem kernelG_familyPot_eq_zero_param {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (x : ℝ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ y ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ y = e₁ y) :
    kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x =
      kernelG (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m x := by
  rw [kernelG_familyPot_eq_tail_indicator β m x ha₁ ha₁₂ hsum heig,
    kernelG_familyPot_eq_tail_indicator 0 m x ha₁ ha₁₂ hsum heig]

private lemma integral_kernelG_familyPot_mul {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2)
    (φ : ℂ → ℂ) (lam : ℂ) (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
        kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m x *
          φ (lam * (Real.pi - 2 * x))) =
      paritySign m *
        ∫ x in (2 * a₁ + a₂ / 2)..Real.pi, h x * φ (lam * (Real.pi - 2 * x + a₁)) := by
  let G := kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m
  let H : ℝ → ℂ := fun u ↦ h u * φ (lam * (Real.pi - 2 * u + a₁))
  rw [intervalIntegral_eq_of_eq_zero_left
    (f := fun x : ℝ ↦ G x * φ (lam * (Real.pi - 2 * x)))
    (a := a₁ / 2) (b := 3 * a₁ / 2 + a₂ / 2) (c := Real.pi - a₁ / 2)
    (by linarith [Real.pi_pos]) (by linarith) fun x hx ↦ by
      dsimp only [G]
      rw [kernelG_familyPot_eq_tail_indicator β m x ha₁ ha₁₂ hsum heig,
        Set.indicator_of_notMem (s := Set.Ioo (3 * a₁ / 2 + a₂ / 2) (Real.pi - a₁ / 2))
          (fun hm ↦ not_lt_of_gt hx.2 hm.1), zero_mul]]
  have hcongr := intervalIntegral_congr_Ioo
    (f := fun x : ℝ ↦ G x * φ (lam * (Real.pi - 2 * x)))
    (g := fun x : ℝ ↦ paritySign m * H (x + a₁ / 2))
    (a := 3 * a₁ / 2 + a₂ / 2) (b := Real.pi - a₁ / 2) (by linarith) fun x hx ↦ by
      dsimp only [G, H]
      rw [kernelG_familyPot_eq_tail_indicator β m x ha₁ ha₁₂ hsum heig, Set.indicator_of_mem hx,
        mul_assoc]; congr 3; push_cast; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right H (a₁ / 2)]
  have hlim1 : 3 * a₁ / 2 + a₂ / 2 + a₁ / 2 = 2 * a₁ + a₂ / 2 := by ring
  have hlim2 : Real.pi - a₁ / 2 + a₁ / 2 = Real.pi := by ring
  rw [hlim1, hlim2]

/-- Exact $\beta$-independent formula for `charIntegral1` of
`(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` when $\pi / 3 \le a_1 < a_2$,
$2a_1 + a_2 / 2 < \pi$, and $M(e_1) = e_1$. -/
theorem charIntegral1_familyPot_eq {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (lam : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    charIntegral1 (kernelK (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m)
        (kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m) (a₁ / 2) lam =
      Complex.sin (lam * Real.pi) - paritySign m *
        ∫ x in (2 * a₁ + a₂ / 2)..Real.pi, h x * Complex.sin (lam * (Real.pi - 2 * x + a₁)) := by
  rw [charIntegral1_def]
  simp only [kernelK_familyPot_eq_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
  rw [integral_kernelG_familyPot_mul β m Complex.sin lam ha₁ ha₁₂ hsum heig]

/-- Exact $\beta$-independent formula for `charIntegral2` of
`(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` when $\pi / 3 \le a_1 < a_2$,
$2a_1 + a_2 / 2 < \pi$, and $M(e_1) = e_1$. -/
theorem charIntegral2_familyPot_eq {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (lam : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    charIntegral2 (kernelK (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m)
        (kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m) (a₁ / 2) lam =
      -Complex.cos (lam * Real.pi) + paritySign m *
        ∫ x in (2 * a₁ + a₂ / 2)..Real.pi, h x * Complex.cos (lam * (Real.pi - 2 * x + a₁)) := by
  rw [charIntegral2_def]
  simp only [kernelK_familyPot_eq_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
  rw [integral_kernelG_familyPot_mul β m Complex.cos lam ha₁ ha₁₂ hsum heig]

/-- Parameter independence of all four characteristic integrals `charIntegral` (`m, j : Fin 2`)
for `(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` when $\pi / 3 \le a_1 < a_2$,
$2a_1 + a_2 / 2 < \pi$, and $M(e_1) = e_1$. -/
theorem charIntegral_familyPot_eq_zero_param {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m j : Fin 2)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    charIntegral (kernelK (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m)
        (kernelG (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m) (a₁ / 2) j =
      charIntegral (kernelK (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m)
        (kernelG (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m) (a₁ / 2) j := by
  ext lam; fin_cases j
  · simp only [Fin.zero_eta, charIntegral_zero,
      charIntegral1_familyPot_eq β m lam ha₁ ha₁₂ hsum heig,
      charIntegral1_familyPot_eq 0 m lam ha₁ ha₁₂ hsum heig]
  · simp only [Fin.mk_one, charIntegral_one,
      charIntegral2_familyPot_eq β m lam ha₁ ha₁₂ hsum heig,
      charIntegral2_familyPot_eq 0 m lam ha₁ ha₁₂ hsum heig]

private lemma not_ae_eq_diracPot_of_mid {P₁ P₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {e₁ : ℝ → ℂ} {a a₁ a₂ : ℝ} {β₁ β₂ : ℂ}
    (hsub : Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁) ⊆ Set.Ioo a Real.pi)
    (he₁_ne : ¬ (e₁ =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))] 0))
    (hβ : β₁ ≠ β₂)
    (hdiff : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), P₁ x = P₂ x → (β₁ - β₂) * e₁ x = 0) :
    ¬ (P₁ =ᵐ[volume.restrict (Set.Ioo a Real.pi)] P₂) := fun hae ↦
  he₁_ne <| (ae_restrict_iff' measurableSet_Ioo).mpr <|
    ((ae_restrict_iff' measurableSet_Ioo).mp (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).mono
      fun _ hx hm ↦ (mul_eq_zero.mp (hdiff _ hm (hx hm))).resolve_left (sub_ne_zero.mpr hβ)

/-- Pairwise almost-everywhere distinctness of `familyPotP h e₁ a₁ a₂ β` on $(a_1, \pi)$ for
$\beta_1 \ne \beta_2$ whenever $e_1$ does not vanish a.e. on $(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem not_ae_eq_familyPotP {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} {β₁ β₂ : ℂ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (he₁_ne : ¬ (e₁ =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))] 0))
    (hβ : β₁ ≠ β₂) :
    ¬ (familyPotP h e₁ a₁ a₂ β₁ =ᵐ[volume.restrict (Set.Ioo a₁ Real.pi)]
      familyPotP h e₁ a₁ a₂ β₂) :=
  not_ae_eq_diracPot_of_mid (fun _ hx ↦ ⟨by linarith [hx.1, ha₂], by linarith [hx.2, ha₁]⟩)
    he₁_ne hβ fun _ hm hM ↦ by
      have hentry := congr_arg (fun M ↦ M 0 1) hM
      simp only [familyPotP_def, diracPotentialMatrix_zero_one, familyP2_def,
        Set.indicator_of_mem hm] at hentry
      linear_combination hentry

/-- Pairwise almost-everywhere distinctness of `familyPotQ e₁ a₁ a₂ β` on $(a_2, \pi)$ for
$\beta_1 \ne \beta_2$ whenever $0 \le a_1$, $a_2 \le 2a_1$, and $e_1$ does not vanish a.e. on
$(a_1 + a_2 / 2, \pi - a_1)$. -/
theorem not_ae_eq_familyPotQ {e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} {β₁ β₂ : ℂ}
    (ha₁ : 0 ≤ a₁) (ha : a₂ ≤ 2 * a₁)
    (he₁_ne : ¬ (e₁ =ᵐ[volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))] 0))
    (hβ : β₁ ≠ β₂) :
    ¬ (familyPotQ e₁ a₁ a₂ β₁ =ᵐ[volume.restrict (Set.Ioo a₂ Real.pi)]
      familyPotQ e₁ a₁ a₂ β₂) :=
  not_ae_eq_diracPot_of_mid (fun _ hx ↦ ⟨by linarith [hx.1, ha], by linarith [hx.2, ha₁]⟩)
    he₁_ne hβ fun _ hm hM ↦ by
      have hentry := congr_arg (fun M ↦ M 0 1) hM
      simp only [familyPotQ_def, diracPotentialMatrix_zero_one, familyQ2_of_mem e₁ _ hm] at hentry
      linear_combination hentry

/-- Unconditional existence of a $\mathbb{C}$-indexed iso-quadrispectral potential family whenever
$\pi / 3 \le a_1 < a_2$ and $2a_1 + a_2 / 2 < \pi$. -/
theorem exists_isoQuadrispectral_family_of_bounds {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    ∃ (Pfam Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ β, IsDiracPotential a₁ (Pfam β) ∧ IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charIntegral (kernelK (Pfam β) (Qfam β) a₁ a₂ m)
          (kernelG (Pfam β) (Qfam β) a₁ a₂ m) (a₁ / 2) j =
        charIntegral (kernelK (Pfam 0) (Qfam 0) a₁ a₂ m)
          (kernelG (Pfam 0) (Qfam 0) a₁ a₂ m) (a₁ / 2) j) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Pfam β₁ =ᵐ[volume.restrict (Set.Ioo a₁ Real.pi)] Pfam β₂) ∧
        ¬ (Qfam β₁ =ᵐ[volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  refine ⟨familyPotP (hankelWitnessH a₁ a₂) (hankelWitnessE1 a₁ a₂) a₁ a₂,
    familyPotQ (hankelWitnessE1 a₁ a₂) a₁ a₂,
    fun β ↦ ⟨isDiracPotential_familyPotP_of_bounds β ha₁ ha₁₂
        (memLp_hankelWitnessE1 a₁ a₂) (memLp_hankelWitnessH a₁ a₂),
      isDiracPotential_familyPotQ_of_bounds β ha₁ hsum (memLp_hankelWitnessE1 a₁ a₂)⟩,
    fun β m j ↦ charIntegral_familyPot_eq_zero_param β m j ha₁ ha₁₂ hsum
      (hankelDelayOp_hankelWitnessE1 hsum), fun _ _ hβ ↦ ?_⟩
  have h0₁ : 0 ≤ a₁ := by linarith [Real.pi_pos, ha₁]
  exact ⟨not_ae_eq_familyPotP h0₁ (by linarith) (not_ae_eq_zero_hankelWitnessE1 hsum) hβ,
    not_ae_eq_familyPotQ h0₁ (by linarith) (not_ae_eq_zero_hankelWitnessE1 hsum) hβ⟩

/-- Unconditional iso-quadrispectral non-uniqueness on `delayRegionR2`. -/
theorem exists_isoQuadrispectral_family_of_mem_delayRegionR2 {a₁ a₂ : ℝ}
    (hp : (a₁, a₂) ∈ delayRegionR2) :
    ∃ (Pfam Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ β, IsDiracPotential a₁ (Pfam β) ∧ IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charIntegral (kernelK (Pfam β) (Qfam β) a₁ a₂ m)
          (kernelG (Pfam β) (Qfam β) a₁ a₂ m) (a₁ / 2) j =
        charIntegral (kernelK (Pfam 0) (Qfam 0) a₁ a₂ m)
          (kernelG (Pfam 0) (Qfam 0) a₁ a₂ m) (a₁ / 2) j) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Pfam β₁ =ᵐ[volume.restrict (Set.Ioo a₁ Real.pi)] Pfam β₂) ∧
        ¬ (Qfam β₁ =ᵐ[volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  rw [mem_delayRegionR2_iff, mem_delayRegionR_iff] at hp
  exact exists_isoQuadrispectral_family_of_bounds hp.1.1.le hp.1.2.2.2.2 hp.2.2

/-! ### 4. One-Delay Reduction Non-Uniqueness (`P = 0`) on $S_2$ and the Lower Triangle -/

/-- Scalar off-diagonal potential $q_2^\beta(x)$ for the one-delay reduction ($P = 0$). -/
def oneDelayFamilyQ2 (a₂ : ℝ) (β : ℂ) : ℝ → ℂ :=
  familyP2 (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β
theorem oneDelayFamilyQ2_def (a₂ : ℝ) (β : ℂ) :
    oneDelayFamilyQ2 a₂ β = familyP2 (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β := by
  rfl

/-- Second matrix potential $Q_\beta(x)$ for the one-delay reduction ($P = 0$). -/
def oneDelayFamilyPotQ (a₂ : ℝ) (β : ℂ) : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  diracPotentialMatrix 0 (oneDelayFamilyQ2 a₂ β)
theorem oneDelayFamilyPotQ_def (a₂ : ℝ) (β : ℂ) :
    oneDelayFamilyPotQ a₂ β = diracPotentialMatrix 0 (oneDelayFamilyQ2 a₂ β) := by rfl
theorem oneDelayFamilyPotQ_eq_familyPotP (a₂ : ℝ) (β : ℂ) : oneDelayFamilyPotQ a₂ β =
    familyPotP (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β := by
  rw [oneDelayFamilyPotQ_def, oneDelayFamilyQ2_def, familyPotP_def]
@[simp, grind =] theorem potEntry1_oneDelayFamilyPotQ (a₂ : ℝ) (β : ℂ) :
    potEntry1 (oneDelayFamilyPotQ a₂ β) = 0 := by
  rw [oneDelayFamilyPotQ_def, potEntry1_diracPotentialMatrix]
@[simp, grind =] theorem potEntry2_oneDelayFamilyPotQ (a₂ : ℝ) (β : ℂ) :
    potEntry2 (oneDelayFamilyPotQ a₂ β) = oneDelayFamilyQ2 a₂ β := by
  rw [oneDelayFamilyPotQ_def, potEntry2_diracPotentialMatrix]

/-- Whenever $0 \le a_2$, `oneDelayFamilyPotQ a₂ β` satisfies `IsDiracPotential a₂`. -/
theorem isDiracPotential_oneDelayFamilyPotQ {a₂ : ℝ} (ha₂ : 0 ≤ a₂) (β : ℂ) :
    IsDiracPotential a₂ (oneDelayFamilyPotQ a₂ β) := by
  rw [oneDelayFamilyPotQ_eq_familyPotP]
  exact isDiracPotential_familyPotP β ha₂ ha₂
    (memLp_hankelWitnessE1 a₂ a₂) (memLp_hankelWitnessH a₂ a₂)

/-- Identical vanishing $K^m(x) = 0$ of `kernelK` for `(0, oneDelayFamilyPotQ a₂ β)`. -/
@[simp, grind =] theorem kernelK_zero_oneDelayFamilyPotQ (a₁ a₂ : ℝ) (β : ℂ) (m : Fin 2) (x : ℝ) :
    kernelK 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m x = 0 := by
  rw [kernelK_def, kernelK1_def, kernelK2_def, kernelK12_def, kernelK21_def]; simp

/-- Explicit $\beta$-independent formula for `kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m` when
$\pi / 3 \le a_2 < 2\pi / 5$ (valid for every first delay $a_1 \in \mathbb{R}$). -/
theorem kernelG_zero_oneDelayFamilyPotQ_eq_indicator {a₂ : ℝ}
    (ha₂_lo : Real.pi / 3 ≤ a₂) (ha₂_hi : a₂ < 2 * Real.pi / 5)
    (a₁ : ℝ) (β : ℂ) (m : Fin 2) (x : ℝ) :
    kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m x =
      (Set.Ioo (2 * a₂) (Real.pi - a₂ / 2)).indicator
        (fun y ↦ hankelWitnessH a₂ a₂ (y + a₂ / 2)) x := by
  have hpi := Real.pi_pos
  have hsum : 2 * a₂ + a₂ / 2 < Real.pi := by linarith
  have hsep : Real.pi - a₂ ≤ 2 * a₂ + a₂ / 2 := by linarith
  have heig := hankelDelayOp_hankelWitnessE1 hsum
  have hG1 : kernelG1 0 a₁ m x = 0 := by rw [kernelG1_def]; simp
  have hG12 : kernelG12 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m x = 0 := by rw [kernelG12_def]; simp
  have hG21 : kernelG21 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m x = 0 := by rw [kernelG21_def]; simp
  rw [kernelG_def, hG1, hG12, hG21, zero_add, add_zero, add_zero, kernelG2_def]
  simp only [potEntry1_oneDelayFamilyPotQ, potEntry2_oneDelayFamilyPotQ, oneDelayFamilyQ2_def,
    alpha2_eq_alpha1, alpha1_zero_left, zero_add]
  rw [indicator_Ioo_split_two (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2))
    (Set.Ioo a₂ (Real.pi - 3 * a₂ / 2)) (Set.Ioo (2 * a₂) (Real.pi - a₂ / 2)) _ x
    (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
    (Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1])
    (fun y _ hy1 hy2 ↦ by
      rw [familyP2_of_notMem _ _ (x := y + a₂ / 2) β
        (fun hm ↦ hy1 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        (fun hm ↦ hy2 ⟨by linarith [hm.1], by linarith [hm.2]⟩), zero_sub, neg_eq_zero]
      by_cases hy_in : y ∈ Set.Ioo a₂ (Real.pi - a₂)
      · rw [Set.indicator_of_mem hy_in]
        have hge : Real.pi - 3 * a₂ / 2 ≤ y := le_of_not_gt fun hlt ↦ hy1 ⟨hy_in.1, hlt⟩
        exact alpha1_familyP2_eq_zero_of_ge β (by linarith) (by linarith) hy_in.2
      · exact Set.indicator_of_notMem hy_in _)]
  have hmid0 : (Set.Ioo a₂ (Real.pi - 3 * a₂ / 2)).indicator
      (fun y ↦ familyP2 (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β (y + a₂ / 2) -
        (Set.Ioo a₂ (Real.pi - a₂)).indicator (fun z ↦ alpha1
          (familyP2 (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β)
          (familyP2 (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) a₂ a₂ β) a₂ z) y) x = 0 := by
    by_cases hx_mid : x ∈ Set.Ioo a₂ (Real.pi - 3 * a₂ / 2)
    · rw [Set.indicator_of_mem hx_mid,
        Set.indicator_of_mem (s := Set.Ioo a₂ (Real.pi - a₂)) ⟨hx_mid.1, by linarith [hx_mid.2]⟩]
      have hu : x + a₂ / 2 ∈ Set.Ioo (a₂ + a₂ / 2) (Real.pi - a₂) :=
        ⟨by linarith [hx_mid.1], by linarith [hx_mid.2]⟩
      have hV := familyQ2_sub_alpha1_eq_zero (x := x + a₂ / 2) β ha₂_lo (by linarith) heig hu
      have harg : x + a₂ / 2 - a₂ / 2 = x := by ring
      rw [harg, familyQ2_of_mem _ β hu, ← familyP2_of_mem_mid
        (hankelWitnessH a₂ a₂) (hankelWitnessE1 a₂ a₂) β hsep hu] at hV
      exact hV
    · exact Set.indicator_of_notMem hx_mid _
  rw [hmid0, zero_add]
  by_cases hx_tail : x ∈ Set.Ioo (2 * a₂) (Real.pi - a₂ / 2)
  · rw [Set.indicator_of_mem hx_tail, Set.indicator_of_mem hx_tail,
      Set.indicator_of_notMem (fun hm : x ∈ Set.Ioo a₂ (Real.pi - a₂) ↦
        by linarith [hx_tail.1, hm.2]), sub_zero,
      familyP2_of_mem_tail _ _ (x := x + a₂ / 2) β hsep
        ⟨by linarith [hx_tail.1], by linarith [hx_tail.2]⟩]
  · rw [Set.indicator_of_notMem hx_tail, Set.indicator_of_notMem hx_tail]

/-- Pointwise $\beta$-independence of `kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m` whenever
$\pi / 3 \le a_2 < 2\pi / 5$. -/
theorem kernelG_zero_oneDelayFamilyPotQ_eq_zero_param {a₂ : ℝ}
    (ha₂_lo : Real.pi / 3 ≤ a₂) (ha₂_hi : a₂ < 2 * Real.pi / 5)
    (a₁ : ℝ) (β : ℂ) (m : Fin 2) (x : ℝ) :
    kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m x =
      kernelG 0 (oneDelayFamilyPotQ a₂ 0) a₁ a₂ m x := by
  rw [kernelG_zero_oneDelayFamilyPotQ_eq_indicator ha₂_lo ha₂_hi,
    kernelG_zero_oneDelayFamilyPotQ_eq_indicator ha₂_lo ha₂_hi]

/-- Parameter independence of `charIntegral` at any endpoint $b \in \mathbb{R}$ for the one-delay
reduction family `(0, oneDelayFamilyPotQ a₂ β)` when $\pi / 3 \le a_2 < 2\pi / 5$. -/
theorem charIntegral_zero_oneDelayFamilyPotQ_eq_zero_param {a₂ : ℝ}
    (ha₂_lo : Real.pi / 3 ≤ a₂) (ha₂_hi : a₂ < 2 * Real.pi / 5)
    (a₁ b : ℝ) (β : ℂ) (m j : Fin 2) :
    charIntegral (kernelK 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m)
        (kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m) b j =
      charIntegral (kernelK 0 (oneDelayFamilyPotQ a₂ 0) a₁ a₂ m)
        (kernelG 0 (oneDelayFamilyPotQ a₂ 0) a₁ a₂ m) b j := by
  have hK : kernelK 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m =
      kernelK 0 (oneDelayFamilyPotQ a₂ 0) a₁ a₂ m := by ext x; simp
  have hG : kernelG 0 (oneDelayFamilyPotQ a₂ β) a₁ a₂ m =
      kernelG 0 (oneDelayFamilyPotQ a₂ 0) a₁ a₂ m := by
    ext x; exact kernelG_zero_oneDelayFamilyPotQ_eq_zero_param ha₂_lo ha₂_hi a₁ β m x
  rw [hK, hG]

/-- Pairwise almost-everywhere distinctness of `oneDelayFamilyPotQ a₂ β` on $(a_2, \pi)$ for
$\beta_1 \ne \beta_2$ when $\pi / 3 \le a_2 < 2\pi / 5$. -/
theorem not_ae_eq_oneDelayFamilyPotQ {a₂ : ℝ} {β₁ β₂ : ℂ}
    (ha₂_lo : Real.pi / 3 ≤ a₂) (ha₂_hi : a₂ < 2 * Real.pi / 5) (hβ : β₁ ≠ β₂) :
    ¬ (oneDelayFamilyPotQ a₂ β₁ =ᵐ[volume.restrict (Set.Ioo a₂ Real.pi)]
      oneDelayFamilyPotQ a₂ β₂) := by
  have h0 : 0 ≤ a₂ := by linarith [Real.pi_pos, ha₂_lo]
  rw [oneDelayFamilyPotQ_eq_familyPotP, oneDelayFamilyPotQ_eq_familyPotP]
  exact not_ae_eq_familyPotP h0 h0 (not_ae_eq_zero_hankelWitnessE1 (by linarith [ha₂_hi])) hβ

/-- Non-uniqueness on `delayRegionS2` via the one-delay reduction $P = 0$. -/
theorem exists_isoQuadrispectral_oneDelay_of_mem_delayRegionS2 {a₁ a₂ : ℝ}
    (hp : (a₁, a₂) ∈ delayRegionS2) :
    ∃ Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsDiracPotential a₁ 0 ∧ (∀ β, IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m x, kernelK 0 (Qfam β) a₁ a₂ m x = 0 ∧
        kernelG 0 (Qfam β) a₁ a₂ m x = kernelG 0 (Qfam 0) a₁ a₂ m x) ∧
      (∀ b β m j,
        charIntegral (kernelK 0 (Qfam β) a₁ a₂ m) (kernelG 0 (Qfam β) a₁ a₂ m) b j =
          charIntegral (kernelK 0 (Qfam 0) a₁ a₂ m) (kernelG 0 (Qfam 0) a₁ a₂ m) b j) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Qfam β₁ =ᵐ[volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  rw [mem_delayRegionS2_iff] at hp; rcases hp with ⟨ha₂_lo, ha₂_hi, _, _⟩
  exact ⟨oneDelayFamilyPotQ a₂, IsDiracPotential.zero a₁,
    isDiracPotential_oneDelayFamilyPotQ (by linarith [Real.pi_pos, ha₂_lo]),
    fun β m x ↦ ⟨kernelK_zero_oneDelayFamilyPotQ a₁ a₂ β m x,
      kernelG_zero_oneDelayFamilyPotQ_eq_zero_param ha₂_lo ha₂_hi a₁ β m x⟩,
    fun b β m j ↦ charIntegral_zero_oneDelayFamilyPotQ_eq_zero_param ha₂_lo ha₂_hi a₁ b β m j,
    fun _ _ hβ ↦ not_ae_eq_oneDelayFamilyPotQ ha₂_lo ha₂_hi hβ⟩

end Papers.arxiv_2308_08439
