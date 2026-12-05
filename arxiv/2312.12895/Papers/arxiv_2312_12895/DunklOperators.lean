module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Dunkl Derivative, Momentum, Commutation, Self-Adjointness, and Second-Order Generators

Formalization of the differential-difference Dunkl calculus from Sections 1 and 5 of Georg Junker,
*"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`),
under standard Lean axioms.

## Main declarations

* Dunkl derivative, momentum, and commutation (`\eqref{Dx}`, `\eqref{P}`, `\eqref{commute}`):
  `dunklDeriv`, `continuousAt_dunklDeriv_zero`, `continuous_dunklDeriv`,
  `hasCompactSupport_dunklDeriv`, `dunklMomentum`, `dunklMomentum_commute_mul_x`.
* Integration by parts and formal self-adjointness (`\eqref{selfadj}`):
  `integral_dunklMeasure_conj_mul_dunklDeriv`, `integral_dunklMeasure_conj_mul_dunklMomentum`,
  `inner_Lp_dunklMomentum_eq`.
* Second Dunkl derivative, free Hamiltonian, and Bessel generator reduction (`\eqref{H}`,
  `\eqref{Hfree}`, `\eqref{DunklGen}`, `\eqref{DunklGen+-0}`, `\eqref{DunklGen+-}`):
  `dunklDeriv_dunklDeriv_eq`, `dunklFreeHamExpr`, `dunklGenExpr`, `besselGenExpr`,
  `dunklGenExpr_evenProj`, `dunklGenExpr_oddProj`, `dunklGenExpr_mul_x_of_isEvenFun`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_12895

/-! ### 1. Dunkl Derivative, Momentum, and Commutation -/

section DunklDeriv

private theorem deriv_reflectionOp_apply (f : ℝ → ℂ) (x : ℝ) :
    deriv (reflectionOp f) x = -deriv f (-x) := by
  rw [reflectionOp_def]
  by_cases hf : DifferentiableAt ℝ f (-x)
  · have hd := hf.hasDerivAt.scomp x (hasDerivAt_neg x)
    rw [neg_one_smul] at hd
    exact hd.deriv
  · have hnf : ¬DifferentiableAt ℝ (fun y ↦ f (-y)) x := fun h ↦ by
      rw [← neg_neg x] at h
      have hc : DifferentiableAt ℝ f (-x) :=
        (h.comp (-x) differentiableAt_id.neg).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp)
      exact hf hc
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, neg_zero]

/-- Dunkl derivative `D_x f(x) = f'(x) + (ν/x)(f(x) - f(-x))` for `x ≠ 0` and
`(1 + 2ν) f'(0)` at `x = 0` (`\eqref{Dx}`). -/
def dunklDeriv (ν : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then ((1 + 2 * ν : ℝ) : ℂ) * deriv f 0
  else deriv f x + (ν : ℂ) / (x : ℂ) * (f x - f (-x))

/-- Definitional unfolding of `dunklDeriv`. -/
theorem dunklDeriv_def (ν : ℝ) (f : ℝ → ℂ) :
    dunklDeriv ν f = fun x ↦
      if x = 0 then ((1 + 2 * ν : ℝ) : ℂ) * deriv f 0
      else deriv f x + (ν : ℂ) / (x : ℂ) * (f x - f (-x)) := by rfl

/-- Evaluation of `dunklDeriv` at `x = 0`. -/
@[simp] theorem dunklDeriv_zero (ν : ℝ) (f : ℝ → ℂ) :
    dunklDeriv ν f 0 = ((1 + 2 * ν : ℝ) : ℂ) * deriv f 0 := by
  rw [dunklDeriv_def]; simp

/-- Evaluation of `dunklDeriv` away from `0`. -/
theorem dunklDeriv_of_ne_zero (ν : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    dunklDeriv ν f x = deriv f x + (ν : ℂ) / (x : ℂ) * (f x - f (-x)) := by
  rw [dunklDeriv_def]; simp [hx]

/-- Continuity of `dunklDeriv ν f` at `0` for `C^1` functions (`\eqref{Dx}`). -/
theorem continuousAt_dunklDeriv_zero (ν : ℝ) {f : ℝ → ℂ}
    (hf : DifferentiableAt ℝ f 0) (hc : ContinuousAt (deriv f) 0) :
    ContinuousAt (dunklDeriv ν f) 0 := by
  have hsl : Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 (deriv f 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds |>
        fun h ↦ by simpa using h,
      eventually_nhdsWithin_of_forall fun _ hx ↦ neg_ne_zero.mpr hx⟩
  have hsum : Tendsto (fun x : ℝ ↦ deriv f x + (ν : ℂ) * (slope f 0 x + slope f 0 (-x)))
      (𝓝[≠] 0) (𝓝 (deriv f 0 + (ν : ℂ) * (deriv f 0 + deriv f 0))) :=
    (hc.mono_left nhdsWithin_le_nhds).add (tendsto_const_nhds.mul (hsl.add (hsl.comp hneg)))
  have hlim : Tendsto (dunklDeriv ν f) (𝓝[≠] 0) (𝓝 (dunklDeriv ν f 0)) := by
    refine (hsum.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)).trans_eq ?_
    · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      rw [dunklDeriv_of_ne_zero ν f hx, slope_def_module, slope_def_module]
      simp only [sub_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg]
      field_simp [hx']; ring
    · rw [dunklDeriv_zero]; push_cast; ring
  rw [ContinuousAt, ← nhdsWithin_univ, show (Set.univ : Set ℝ) = insert 0 ({0}ᶜ) by ext; tauto,
    nhdsWithin_insert]
  exact (tendsto_pure_nhds (dunklDeriv ν f) 0).sup hlim

/-- `dunklDeriv ν f` is continuous on `ℝ` whenever `ContDiff ℝ 1 f`. -/
theorem continuous_dunklDeriv (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (dunklDeriv ν f) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dunklDeriv_zero ν (hf.differentiable one_ne_zero 0)
      (hf.continuous_deriv le_rfl).continuousAt
  · refine ((hf.continuous_deriv le_rfl).continuousAt.add
      ((continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr hx)).mul
        (hf.continuous.continuousAt.sub (hf.continuous.comp continuous_neg).continuousAt))).congr
      (eventually_ne_nhds hx |>.mono fun y hy ↦ (dunklDeriv_of_ne_zero ν f hy).symm)

/-- Compact support is preserved by `dunklDeriv`. -/
theorem hasCompactSupport_dunklDeriv (ν : ℝ) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dunklDeriv ν f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hf.isCompact.union ((Homeomorph.neg ℝ).isClosedEmbedding.isCompact_preimage hf.isCompact))
    fun x hx ↦ by_contra fun hxK ↦ hx ?_
  have hx1 : x ∉ tsupport f := fun h ↦ hxK (Or.inl h)
  have hx2 : -x ∉ tsupport f := fun h ↦ hxK (Or.inr h)
  have hderiv : deriv f x = 0 := by simpa using (notMem_tsupport_iff_eventuallyEq.mp hx1).deriv_eq
  rcases eq_or_ne x 0 with rfl | hne
  · simp [dunklDeriv_zero, hderiv]
  · simp [dunklDeriv_of_ne_zero ν f hne, hderiv, image_eq_zero_of_notMem_tsupport hx1,
      image_eq_zero_of_notMem_tsupport hx2]

/-- `dunklDeriv` commutes with scalar multiplication. -/
theorem dunklDeriv_smul (ν : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    dunklDeriv ν (c • f) = c • dunklDeriv ν f := by
  ext x; by_cases hx : x = 0
  · subst hx; simp [deriv_const_smul_field]; ring
  · simp [dunklDeriv_of_ne_zero ν _ hx, deriv_const_smul_field]; ring

/-- `dunklDeriv` is additive at points of differentiability. -/
theorem dunklDeriv_add (ν : ℝ) {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklDeriv ν (f + g) x = dunklDeriv ν f x + dunklDeriv ν g x := by
  by_cases hx : x = 0
  · subst hx; simp [deriv_add hf hg]; ring
  · simp [dunklDeriv_of_ne_zero ν _ hx, deriv_add hf hg]; ring

/-- Parity-flipping relation `D_x (R f) = - R (D_x f)` (`\eqref{Dx}`). -/
theorem dunklDeriv_reflectionOp (ν : ℝ) (f : ℝ → ℂ) :
    dunklDeriv ν (reflectionOp f) = -reflectionOp (dunklDeriv ν f) := by
  ext x; by_cases hx : x = 0
  · subst hx
    simp only [Pi.neg_apply, reflectionOp_apply, neg_zero, dunklDeriv_zero,
      deriv_reflectionOp_apply]; ring
  · simp only [Pi.neg_apply, reflectionOp_apply, dunklDeriv_of_ne_zero ν _ hx,
      dunklDeriv_of_ne_zero ν _ (neg_ne_zero.mpr hx), deriv_reflectionOp_apply, neg_neg,
      Complex.ofReal_neg]; ring

/-- `D_x` sends even functions to odd functions. -/
theorem isOddFun_dunklDeriv_of_isEven (ν : ℝ) {f : ℝ → ℂ} (hf : IsEvenFun f) :
    IsOddFun (dunklDeriv ν f) := by
  rw [isOddFun_iff_reflectionOp]
  have h := dunklDeriv_reflectionOp ν f
  rw [(isEvenFun_iff_reflectionOp f).mp hf] at h
  exact neg_inj.mp (by rw [neg_neg]; exact h.symm)

/-- `D_x` sends odd functions to even functions. -/
theorem isEvenFun_dunklDeriv_of_isOdd (ν : ℝ) {f : ℝ → ℂ} (hf : IsOddFun f) :
    IsEvenFun (dunklDeriv ν f) := by
  rw [isEvenFun_iff_reflectionOp]
  have h := dunklDeriv_reflectionOp ν f
  rw [(isOddFun_iff_reflectionOp f).mp hf,
    show dunklDeriv ν (-f) = -dunklDeriv ν f by simpa using dunklDeriv_smul ν (-1 : ℂ) f] at h
  exact neg_inj.mp h.symm

/-- Dunkl momentum operator `P f = (ħ / i) D_x f` (`\eqref{P}`). -/
def dunklMomentum (ħ ν : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((ħ : ℂ) / Complex.I) * dunklDeriv ν f x

/-- Definitional unfolding of `dunklMomentum`. -/
theorem dunklMomentum_def (ħ ν : ℝ) (f : ℝ → ℂ) :
    dunklMomentum ħ ν f = fun x ↦ ((ħ : ℂ) / Complex.I) * dunklDeriv ν f x := by rfl

/-- Pointwise evaluation of `dunklMomentum`. -/
@[simp] theorem dunklMomentum_apply (ħ ν : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklMomentum ħ ν f x = ((ħ : ℂ) / Complex.I) * dunklDeriv ν f x := by rfl

/-- Deformed Heisenberg commutation relation `[P, x] f = (ħ / i)(1 + 2ν R) f`
(`\eqref{commute}`). -/
theorem dunklMomentum_commute_mul_x (ħ ν : ℝ) {f : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    dunklMomentum ħ ν (fun y ↦ (y : ℂ) * f y) x - (x : ℂ) * dunklMomentum ħ ν f x =
      ((ħ : ℂ) / Complex.I) * (f x + 2 * (ν : ℂ) * reflectionOp f x) := by
  have hx_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    hx_d.mul hf.hasDerivAt
  simp only [dunklMomentum_apply]
  rw [mul_left_comm (x : ℂ) ((ħ : ℂ) / Complex.I), ← mul_sub]
  congr 1
  by_cases hx : x = 0
  · subst hx
    simp only [dunklDeriv_zero, hmul.deriv, Complex.ofReal_zero, zero_mul, add_zero, one_mul,
      sub_zero, reflectionOp_apply, neg_zero]; push_cast; ring
  · rw [dunklDeriv_of_ne_zero ν _ hx, dunklDeriv_of_ne_zero ν _ hx, hmul.deriv]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp only [reflectionOp_apply, Complex.ofReal_neg]; field_simp [hx_ne]; ring

end DunklDeriv

/-! ### 2. Integration by Parts and Self-Adjointness -/

section SelfAdjointness

/-- Any continuous compactly supported function belongs to `L^2(dunklMeasure ν)` for
`ν > -1/2`. -/
theorem memLp_dunklMeasure_of_continuous_hasCompactSupport {ν : ℝ} (hν : -1 / 2 < ν)
    {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    MemLp f 2 (dunklMeasure ν) :=
  have := isLocallyFiniteMeasure_dunklMeasure hν
  hf.memLp_of_hasCompactSupport hcf

/-- Integration by parts for `dunklDeriv` on `L^2(ℝ, |x|^{2ν} dx)` (`\eqref{selfadj}`):
`∫ φ^* (D_x ψ) |x|^{2ν} dx = - ∫ (D_x φ)^* ψ |x|^{2ν} dx`. -/
theorem integral_dunklMeasure_conj_mul_dunklDeriv {ν : ℝ} (hν : -1 / 2 < ν)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) :
    ∫ x, starRingEnd ℂ (φ x) * dunklDeriv ν ψ x ∂(dunklMeasure ν) =
      -∫ x, starRingEnd ℂ (dunklDeriv ν φ x) * ψ x ∂(dunklMeasure ν) := by
  have := isLocallyFiniteMeasure_dunklMeasure hν
  let u : ℝ → ℂ := fun x ↦ starRingEnd ℂ (φ x)
  let g : ℝ → ℂ := fun x ↦ u x * dunklDeriv ν ψ x + starRingEnd ℂ (dunklDeriv ν φ x) * ψ x
  have hi1 : Integrable (fun x ↦ u x * dunklDeriv ν ψ x) (dunklMeasure ν) :=
    ((continuous_star.comp hφ.continuous).mul
      (continuous_dunklDeriv ν hψ)).integrable_of_hasCompactSupport
      (hasCompactSupport_dunklDeriv ν hcψ).mul_left
  have hi2 : Integrable (fun x ↦ starRingEnd ℂ (dunklDeriv ν φ x) * ψ x) (dunklMeasure ν) :=
    ((continuous_star.comp (continuous_dunklDeriv ν hφ)).mul
      hψ.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_dunklDeriv ν hcφ).comp_left (star_zero ℂ)).mul_right
  have hg_zero : ∫ x, g x ∂(dunklMeasure ν) = 0 := by
    rw [integral_dunklMeasure_eq_integral]
    have hig_vol : Integrable (fun x ↦ (|x| ^ (2 * ν)) • g x) :=
      (integrable_dunklMeasure_iff ν g).mp (hi1.add hi2)
    have hadd := setIntegral_union (Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi
      hig_vol.integrableOn hig_vol.integrableOn
    rw [Iic_union_Ioi, Measure.restrict_univ] at hadd
    have hneg_part : ∫ x in Set.Iic (0 : ℝ), (|x| ^ (2 * ν)) • g x =
        ∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * ν)) • g (-x) := by
      rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
      exact setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [abs_of_nonpos (mem_Iic.mp hx), neg_neg]
    have hpos_part : ∫ x in Set.Ioi (0 : ℝ), (|x| ^ (2 * ν)) • g x =
        ∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * ν)) • g x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]
    have hi_pos : IntegrableOn (fun x : ℝ ↦ (x ^ (2 * ν)) • g x) (Set.Ioi 0) :=
      hig_vol.integrableOn.congr_fun
        (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    have hi_neg : IntegrableOn (fun x : ℝ ↦ (x ^ (2 * ν)) • g (-x)) (Set.Ioi 0) := by
      have hIic : IntegrableOn (fun x ↦ (|x| ^ (2 * ν)) • g x) (Set.Iic 0) := hig_vol.integrableOn
      have hmp : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hmp.integrableOn_map_iff] at hIic
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext x; simp
      rw [hpre] at hIic
      have hIoi : IntegrableOn (fun x ↦ (|(-x)| ^ (2 * ν)) • g (-x)) (Set.Ioi 0) := by
        rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici] at hIic
      exact hIoi.congr_fun
        (fun x hx ↦ by simp [abs_neg, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (x ^ (2 * ν)) • (g x + g (-x))) (Set.Ioi 0) :=
      (hi_pos.add hi_neg).congr_fun (fun x _ ↦ by simp [smul_add]) measurableSet_Ioi
    have hcomb : (∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * ν)) • g (-x)) +
        ∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * ν)) • g x =
        ∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * ν)) • (g x + g (-x)) := by
      rw [add_comm, ← integral_add hi_pos hi_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (smul_add _ _ _).symm
    rw [hadd, hneg_part, hpos_part, hcomb]
    let w : ℝ → ℂ := fun t ↦ u t * ψ t - u (-t) * ψ (-t)
    let F : ℝ → ℂ := fun t ↦ w t * ((t ^ (2 * ν) : ℝ) : ℂ)
    have hu : ∀ t, HasDerivAt u (starRingEnd ℂ (deriv φ t)) t := fun t ↦
      (hφ.differentiable one_ne_zero t).hasDerivAt.star
    have hv : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t ↦
      (hψ.differentiable one_ne_zero t).hasDerivAt
    have hw : ∀ t, HasDerivAt w
        (starRingEnd ℂ (deriv φ t) * ψ t + u t * deriv ψ t +
          (starRingEnd ℂ (deriv φ (-t)) * ψ (-t) + u (-t) * deriv ψ (-t))) t := by
      intro t
      have h1 := (hu t).fun_mul (hv t)
      have h2 := ((hu (-t)).scomp t (hasDerivAt_neg t)).fun_mul
        ((hv (-t)).scomp t (hasDerivAt_neg t))
      exact (h1.fun_sub h2).congr_deriv (by simp [Function.comp_apply]; ring)
    have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((t ^ (2 * ν)) • (g t + g (-t))) t := by
      intro t ht; have ht0 : 0 < t := mem_Ioi.mp ht
      have hrp : HasDerivAt (fun s : ℝ ↦ ((s ^ (2 * ν) : ℝ) : ℂ))
          ((2 * ν * t ^ (2 * ν - 1) : ℝ) : ℂ) t :=
        (Complex.ofRealCLM.hasDerivAt.scomp t
          (Real.hasDerivAt_rpow_const (p := 2 * ν) (Or.inl ht0.ne'))).congr_deriv (by simp)
      have hm := (hw t).mul hrp
      refine hm.congr_deriv ?_
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hnt : (-t : ℝ) ≠ 0 := neg_ne_zero.mpr ht0.ne'
      have hrp_rel : t ^ (2 * ν - 1) = t ^ (2 * ν) / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
      simp only [g, w, dunklDeriv_of_ne_zero ν φ ht0.ne', dunklDeriv_of_ne_zero ν ψ ht0.ne',
        dunklDeriv_of_ne_zero ν φ hnt, dunklDeriv_of_ne_zero ν ψ hnt, neg_neg, map_add, map_sub,
        map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.ofReal_neg, Complex.real_smul,
        hrp_rel]
      push_cast; field_simp [ht_c]; ring
    have hF0 : F 0 = 0 := by simp [F, w]
    have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hw0 : w 0 = 0 := by simp [w]
      have hsl : Tendsto (slope w 0) (𝓝[>] 0)
          (𝓝 (starRingEnd ℂ (deriv φ 0) * ψ 0 + u 0 * deriv ψ 0 +
            (starRingEnd ℂ (deriv φ (-0)) * ψ (-0) + u (-0) * deriv ψ (-0)))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hw 0)).mono_left
          (nhdsWithin_mono (0 : ℝ) fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht)
      have hrp0 : Tendsto (fun t : ℝ ↦ ((t ^ (2 * ν + 1) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ (2 * ν + 1)) (Set.Ioi 0) 0 :=
          (Real.continuousAt_rpow_const 0 (2 * ν + 1) (Or.inr (by linarith))).continuousWithinAt
        rw [ContinuousWithinAt, Real.zero_rpow (by linarith)] at hc
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hc
      have hmul := hsl.mul hrp0; rw [mul_zero] at hmul
      refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [F, slope_def_module, hw0, sub_zero, Complex.real_smul, Complex.ofReal_inv]
      rw [Real.rpow_add ht0, Real.rpow_one]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht0.ne']
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, hF0, show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) by
        ext y; simp [le_iff_eq_or_lt, eq_comm], nhdsWithin_insert]
      have hpure : Tendsto F (pure 0) (𝓝 0) := by simpa [hF0] using tendsto_pure_nhds F 0
      exact hpure.sup h0
    have hinf : Tendsto F atTop (𝓝 0) := by
      have hc_w : HasCompactSupport w :=
        (hcψ.mul_left).sub ((hcψ.comp_homeomorph (Homeomorph.neg ℝ)).mul_left)
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hc_w
      exact tendsto_const_nhds.congr'
        ((hc_w.filter_mono _root_.atTop_le_cocompact).mono fun t ht ↦ by simp [F, ht])
    simpa [hF0] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hF hint_Ioi hinf
  have hsum := integral_add hi1 hi2
  rw [show (fun x ↦ u x * dunklDeriv ν ψ x + starRingEnd ℂ (dunklDeriv ν φ x) * ψ x) = g from
    rfl, hg_zero] at hsum
  exact eq_neg_iff_add_eq_zero.mpr hsum.symm

/-- Formal self-adjointness of Dunkl momentum `P` on `L^2(ℝ, |x|^{2ν} dx)` (`\eqref{selfadj}`). -/
theorem integral_dunklMeasure_conj_mul_dunklMomentum (ħ : ℝ) {ν : ℝ} (hν : -1 / 2 < ν)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) :
    ∫ x, starRingEnd ℂ (φ x) * dunklMomentum ħ ν ψ x ∂(dunklMeasure ν) =
      ∫ x, starRingEnd ℂ (dunklMomentum ħ ν φ x) * ψ x ∂(dunklMeasure ν) := by
  have hibp := integral_dunklMeasure_conj_mul_dunklDeriv hν hφ hψ hcφ hcψ
  have h1 : (fun x ↦ starRingEnd ℂ (φ x) * dunklMomentum ħ ν ψ x) =
      fun x ↦ ((ħ : ℂ) / Complex.I) * (starRingEnd ℂ (φ x) * dunklDeriv ν ψ x) := by
    ext x; simp only [dunklMomentum_apply]; ring
  have h2 : (fun x ↦ starRingEnd ℂ (dunklMomentum ħ ν φ x) * ψ x) =
      fun x ↦ (-((ħ : ℂ) / Complex.I)) * (starRingEnd ℂ (dunklDeriv ν φ x) * ψ x) := by
    ext x; simp only [dunklMomentum_apply, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, h2, integral_const_mul, integral_const_mul, hibp]; ring

/-- Compactly supported `C^1` functions remain in `L^2(dunklMeasure ν)` under `dunklMomentum`. -/
theorem memLp_dunklMomentum (ħ : ℝ) {ν : ℝ} (hν : -1 / 2 < ν) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) :
    MemLp (dunklMomentum ħ ν f) 2 (dunklMeasure ν) := by
  rw [dunklMomentum_def]
  exact memLp_dunklMeasure_of_continuous_hasCompactSupport hν
    (continuous_const.mul (continuous_dunklDeriv ν hf))
    (hasCompactSupport_dunklDeriv ν hcf).mul_left

/-- `L^2(dunklMeasure ν)` inner-product form of self-adjointness of `P` (`\eqref{selfadj}`). -/
theorem inner_Lp_dunklMomentum_eq (ħ : ℝ) {ν : ℝ} (hν : -1 / 2 < ν)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) :
    ⟪(memLp_dunklMeasure_of_continuous_hasCompactSupport hν hφ.continuous hcφ).toLp φ,
      (memLp_dunklMomentum ħ hν hψ hcψ).toLp (dunklMomentum ħ ν ψ)⟫_ℂ =
    ⟪(memLp_dunklMomentum ħ hν hφ hcφ).toLp (dunklMomentum ħ ν φ),
      (memLp_dunklMeasure_of_continuous_hasCompactSupport hν hψ.continuous hcψ).toLp ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hL :
      ∫ x, ⟪(memLp_dunklMeasure_of_continuous_hasCompactSupport hν hφ.continuous hcφ).toLp φ x,
        (memLp_dunklMomentum ħ hν hψ hcψ).toLp (dunklMomentum ħ ν ψ) x⟫_ℂ ∂(dunklMeasure ν) =
      ∫ x, starRingEnd ℂ (φ x) * dunklMomentum ħ ν ψ x ∂(dunklMeasure ν) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_dunklMeasure_of_continuous_hasCompactSupport hν hφ.continuous
      hcφ).coeFn_toLp, (memLp_dunklMomentum ħ hν hψ hcψ).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  have hR : ∫ x, ⟪(memLp_dunklMomentum ħ hν hφ hcφ).toLp (dunklMomentum ħ ν φ) x,
      (memLp_dunklMeasure_of_continuous_hasCompactSupport hν hψ.continuous hcψ).toLp ψ x⟫_ℂ
      ∂(dunklMeasure ν) =
      ∫ x, starRingEnd ℂ (dunklMomentum ħ ν φ x) * ψ x ∂(dunklMeasure ν) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_dunklMomentum ħ hν hφ hcφ).coeFn_toLp,
      (memLp_dunklMeasure_of_continuous_hasCompactSupport hν hψ.continuous hcψ).coeFn_toLp]
      with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  rw [hL, hR]; exact integral_dunklMeasure_conj_mul_dunklMomentum ħ hν hφ hψ hcφ hcψ

end SelfAdjointness

/-! ### 3. Second Dunkl Derivative, Free Hamiltonian, and Bessel Generator Reduction -/

section SecondOrder

/-- Second Dunkl derivative away from the origin (`\eqref{H}`, `\eqref{Hfree}`,
`\eqref{DunklGen}`): `D_x^2 f(x) = f''(x) + (2ν/x) f'(x) - (ν/x^2)(f(x) - f(-x))`. -/
theorem dunklDeriv_dunklDeriv_eq (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0) :
    dunklDeriv ν (dunklDeriv ν f) x =
      deriv (deriv f) x + (2 * (ν : ℂ) / (x : ℂ)) * deriv f x -
        ((ν : ℂ) / (x : ℂ) ^ 2) * (f x - f (-x)) := by
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable one_ne_zero
  have hloc : dunklDeriv ν f =ᶠ[𝓝 x]
      fun y : ℝ ↦ deriv f y + (ν : ℂ) / (y : ℂ) * (f y - f (-y)) :=
    (eventually_ne_nhds hx).mono fun y hy ↦ dunklDeriv_of_ne_zero ν f hy
  have hd_diff : HasDerivAt (fun y : ℝ ↦ f y - f (-y)) (deriv f x + deriv f (-x)) x := by
    have h2 := (hf1 (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)
    rw [neg_one_smul] at h2
    have hsub := (hf1 x).hasDerivAt.sub h2
    change HasDerivAt (fun y : ℝ ↦ f y - f (-y)) (deriv f x - -deriv f (-x)) x at hsub
    rwa [sub_neg_eq_add] at hsub
  have hd_inv : HasDerivAt (fun y : ℝ ↦ (ν : ℂ) / (y : ℂ)) (-(ν : ℂ) / (x : ℂ) ^ 2) x := by
    have hnu := ((hasDerivAt_inv hx_c).comp x Complex.ofRealCLM.hasDerivAt).const_mul (ν : ℂ)
    exact (hnu.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv (by simp; ring)
  have hd_g : HasDerivAt (fun y : ℝ ↦ deriv f y + (ν : ℂ) / (y : ℂ) * (f y - f (-y)))
      (deriv (deriv f) x + (-(ν : ℂ) / (x : ℂ) ^ 2 * (f x - f (-x)) +
        (ν : ℂ) / (x : ℂ) * (deriv f x + deriv f (-x)))) x :=
    (hf2 x).hasDerivAt.add (hd_inv.mul hd_diff)
  have hdg : deriv (dunklDeriv ν f) x =
      deriv (deriv f) x - (ν : ℂ) / (x : ℂ) ^ 2 * (f x - f (-x)) +
        (ν : ℂ) / (x : ℂ) * (deriv f x + deriv f (-x)) := by
    rw [hloc.deriv_eq, hd_g.deriv]; ring
  rw [dunklDeriv_of_ne_zero ν _ hx, hdg, dunklDeriv_of_ne_zero ν f hx,
    dunklDeriv_of_ne_zero ν f hnx, neg_neg, Complex.ofReal_neg]
  field_simp [hx_c]; ring

/-- `D_x^2` commutes with the reflection operator `R` (`\eqref{DunklGen+-0}`). -/
theorem dunklDeriv_dunklDeriv_reflectionOp (ν : ℝ) (f : ℝ → ℂ) :
    dunklDeriv ν (dunklDeriv ν (reflectionOp f)) =
      reflectionOp (dunklDeriv ν (dunklDeriv ν f)) := by
  rw [dunklDeriv_reflectionOp,
    show dunklDeriv ν (-reflectionOp (dunklDeriv ν f)) =
      -dunklDeriv ν (reflectionOp (dunklDeriv ν f)) by
      simpa using dunklDeriv_smul ν (-1 : ℂ) (reflectionOp (dunklDeriv ν f)),
    dunklDeriv_reflectionOp, neg_neg]

/-- Free Wigner-Dunkl Hamiltonian expression `H_ν f = -(ħ^2 / (2m)) D_x^2 f`
(`\eqref{H}`, `\eqref{Hfree}`). -/
def dunklFreeHamExpr (ħ m ν : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * dunklDeriv ν (dunklDeriv ν f) x

/-- Definitional unfolding of `dunklFreeHamExpr`. -/
theorem dunklFreeHamExpr_def (ħ m ν : ℝ) (f : ℝ → ℂ) :
    dunklFreeHamExpr ħ m ν f =
      fun x ↦ -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * dunklDeriv ν (dunklDeriv ν f) x := by rfl

/-- Pointwise evaluation of `dunklFreeHamExpr`. -/
@[simp] theorem dunklFreeHamExpr_apply (ħ m ν : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklFreeHamExpr ħ m ν f x =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * dunklDeriv ν (dunklDeriv ν f) x := by rfl

/-- Explicit differential-difference form of the free Wigner-Dunkl Hamiltonian away from `0`
(`\eqref{H}`, `\eqref{Hfree}`). -/
theorem dunklFreeHamExpr_eq (ħ m ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0) :
    dunklFreeHamExpr ħ m ν f x =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) *
        (deriv (deriv f) x + (2 * (ν : ℂ) / (x : ℂ)) * deriv f x -
          ((ν : ℂ) / (x : ℂ) ^ 2) * (f x - f (-x))) := by
  rw [dunklFreeHamExpr_apply, dunklDeriv_dunklDeriv_eq ν hf hx]

/-- Dunkl process generator `L^{(ν)} f = (1/2) D_x^2 f` (`\eqref{DunklGen}`). -/
def dunklGenExpr (ν : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * dunklDeriv ν (dunklDeriv ν f) x

/-- Definitional unfolding of `dunklGenExpr`. -/
theorem dunklGenExpr_def (ν : ℝ) (f : ℝ → ℂ) :
    dunklGenExpr ν f = fun x ↦ (1 / 2 : ℂ) * dunklDeriv ν (dunklDeriv ν f) x := by rfl

/-- Pointwise evaluation of `dunklGenExpr`. -/
@[simp] theorem dunklGenExpr_apply (ν : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklGenExpr ν f x = (1 / 2 : ℂ) * dunklDeriv ν (dunklDeriv ν f) x := by rfl

/-- Explicit differential-difference form of `L^{(ν)}` away from `0` (`\eqref{DunklGen}`). -/
theorem dunklGenExpr_eq (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0) :
    dunklGenExpr ν f x =
      (1 / 2 : ℂ) *
        (deriv (deriv f) x + (2 * (ν : ℂ) / (x : ℂ)) * deriv f x -
          ((ν : ℂ) / (x : ℂ) ^ 2) * (f x - f (-x))) := by
  rw [dunklGenExpr_apply, dunklDeriv_dunklDeriv_eq ν hf hx]

/-- Bessel generator expression `L_B^{(α)} f = (1/2)[f'' + ((2α + 1)/x) f']`
(`\eqref{BesselGen}`). -/
def besselGenExpr (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (deriv f) x + (((2 * α + 1 : ℝ) : ℂ) / (x : ℂ)) * deriv f x)

/-- Definitional unfolding of `besselGenExpr`. -/
theorem besselGenExpr_def (α : ℝ) (f : ℝ → ℂ) :
    besselGenExpr α f =
      fun x ↦ (1 / 2 : ℂ) *
        (deriv (deriv f) x + (((2 * α + 1 : ℝ) : ℂ) / (x : ℂ)) * deriv f x) := by rfl

/-- Pointwise evaluation of `besselGenExpr`. -/
@[simp] theorem besselGenExpr_apply (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    besselGenExpr α f x =
      (1 / 2 : ℂ) * (deriv (deriv f) x + (((2 * α + 1 : ℝ) : ℂ) / (x : ℂ)) * deriv f x) := by
  rfl

private theorem contDiff_evenProj {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (evenProj f) := by
  rw [evenProj_def]; simp_rw [reflectionOp_def]
  exact (hf.add (hf.comp contDiff_neg)).const_smul (1 / 2 : ℝ)

private theorem contDiff_oddProj {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (oddProj f) := by
  rw [oddProj_def]; simp_rw [reflectionOp_def]
  exact (hf.sub (hf.comp contDiff_neg)).const_smul (1 / 2 : ℝ)

/-- Even part of the Dunkl generator (`\eqref{DunklGen+-0}`, `\eqref{DunklGen+-}`):
`L_+^{(ν)} f_+ = L_B^{(ν - 1/2)} f_+` for `x ≠ 0`. -/
theorem dunklGenExpr_evenProj (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0) :
    dunklGenExpr ν (evenProj f) x = besselGenExpr (ν - 1 / 2) (evenProj f) x := by
  rw [dunklGenExpr_eq ν (contDiff_evenProj hf) hx, besselGenExpr_apply,
    (isEvenFun_def _).mp (isEvenFun_evenProj f) x, sub_self, mul_zero, sub_zero,
    show ((2 * (ν - 1 / 2) + 1 : ℝ) : ℂ) = 2 * (ν : ℂ) by push_cast; ring]

/-- Odd part of the Dunkl generator (`\eqref{DunklGen+-0}`, `\eqref{DunklGen+-}`):
`L_-^{(ν)} f_- = L_B^{(ν - 1/2)} f_- - (ν/x^2) f_-` for `x ≠ 0`. -/
theorem dunklGenExpr_oddProj (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : x ≠ 0) :
    dunklGenExpr ν (oddProj f) x =
      besselGenExpr (ν - 1 / 2) (oddProj f) x - ((ν : ℂ) / (x : ℂ) ^ 2) * oddProj f x := by
  rw [dunklGenExpr_eq ν (contDiff_oddProj hf) hx, besselGenExpr_apply,
    (isOddFun_def _).mp (isOddFun_oddProj f) x, sub_neg_eq_add,
    show ((2 * (ν - 1 / 2) + 1 : ℝ) : ℂ) = 2 * (ν : ℂ) by push_cast; ring]
  field_simp [Complex.ofReal_ne_zero.mpr hx]; ring

/-- Intertwining of the odd Dunkl generator with multiplication by `x` (`\eqref{Hpm}`,
`\eqref{DunklGen+-}`): for even `g`, `L^{(ν)} (x g)(x) = x L_B^{(ν + 1/2)} g(x)`. -/
theorem dunklGenExpr_mul_x_of_isEvenFun (ν : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (heven : IsEvenFun g) {x : ℝ} (hx : x ≠ 0) :
    dunklGenExpr ν (fun y ↦ (y : ℂ) * g y) x = (x : ℂ) * besselGenExpr (ν + 1 / 2) g x := by
  have hmul_c : ContDiff ℝ 2 (fun y : ℝ ↦ (y : ℂ) * g y) :=
    (Complex.ofRealCLM.contDiff).mul hg
  rw [dunklGenExpr_eq ν hmul_c hx, besselGenExpr_apply]
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable one_ne_zero
  have hid (y : ℝ) : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  have hder1 : deriv (fun y : ℝ ↦ (y : ℂ) * g y) = fun y : ℝ ↦ g y + (y : ℂ) * deriv g y := by
    ext y
    have hmul := (hid y).mul (hg1 y).hasDerivAt
    have heq : ((fun z : ℝ ↦ (z : ℂ)) * g) = fun z : ℝ ↦ (z : ℂ) * g z := funext fun _ ↦ rfl
    rw [heq] at hmul; exact hmul.deriv.trans (by ring)
  have hder2 : deriv (deriv (fun y : ℝ ↦ (y : ℂ) * g y)) x =
      2 * deriv g x + (x : ℂ) * deriv (deriv g) x := by
    rw [hder1]
    have hadd := (hg1 x).hasDerivAt.add ((hid x).mul (hg2 x).hasDerivAt)
    have heq : (g + (fun z : ℝ ↦ (z : ℂ)) * deriv g) =
        fun y : ℝ ↦ g y + (y : ℂ) * deriv g y := funext fun _ ↦ rfl
    rw [heq] at hadd; exact hadd.deriv.trans (by ring)
  have hd1x : deriv (fun y : ℝ ↦ (y : ℂ) * g y) x = g x + (x : ℂ) * deriv g x := by rw [hder1]
  rw [hder2, hd1x, Complex.ofReal_neg, (isEvenFun_def _).mp heven x]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx]; ring

end SecondOrder

end Papers.arxiv_2312_12895

end
