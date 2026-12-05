module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.SobolevAutocorr
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable

/-!
# Exponential Change of Variables from Multiplicative Dilations to Additive Autocorrelation

Formalizes the isometric half-line transforms $h_\pm(x) = f(\pm e^x) e^{x/2}$ converting
multiplicative dilation inner products $\sqrt{\lambda} \int_{\mathbb{R}} f(t) f(\lambda t)\,dt$
into sums of additive autocorrelations
$\mathcal{P}h_+(\log \lambda) + \mathcal{P}h_-(\log \lambda)$, together with weak-derivative and
piecewise-$C^1$ criteria for membership of $h_\pm$ in $W^{1,2}(\mathbb{R})$.

## Main declarations

- `expHalfPos`, `expHalfNeg`, `memLp_expHalfPos`, `memLp_expHalfNeg`,
  `integral_expHalfPos_sq_add_integral_expHalfNeg_sq`: isometric $L^2(\mathbb{R})$ half-line
  transforms.
- `sqrt_mul_integral_mul_comp_mul_eq_autocorr_add_autocorr`: multiplicative-dilation to
  additive-autocorrelation identity $\Theta(\lambda) = \mathcal{P}h_+(\log \lambda) +
  \mathcal{P}h_-(\log \lambda)$.
- `memW12Real_expHalfPos_of_hasWeakLineDerivOn`,
  `memW12Real_expHalfNeg_of_hasWeakLineDerivOn`: distributional-derivative criterion for
  $h_\pm \in W^{1,2}(\mathbb{R})$.
- `memW12Real_expHalfPos_of_continuousOn_compl_zero`,
  `memW12Real_expHalfNeg_of_continuousOn_compl_zero`,
  `exists_contDiffOn_compl_finset_expHalfPos`,
  `exists_contDiffOn_compl_finset_expHalfNeg`,
  `not_exists_continuous_ae_eq_expHalfPos_or_expHalfNeg`,
  `not_memW12Real_expHalfPos_or_expHalfNeg_of_not_continuousOn_ae`: piecewise-$C^1$ regularity
  and discontinuity transfer between $f$ on $\mathbb{R} \setminus \{0\}$ and $h_\pm$ on
  $\mathbb{R}$.

## Source correspondence

Corresponds to Section 5.4 (proof of Theorem `\label{gauss2}` parts (1ii), (2), (3) and the
distributional-derivative Remark, lines 1070–1141) of
`Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal InnerProductSpace ContDiff Interval

namespace Papers.arxiv_2312_13920

/-- Positive-half-line exponential transform `h₊(x) = f(e^x) e^{x/2}`. -/
def expHalfPos (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Real.exp x) * Real.exp (x / 2)

/-- Unfolding formula for `expHalfPos`. -/
theorem expHalfPos_def (f : ℝ → ℝ) (x : ℝ) :
    expHalfPos f x = f (Real.exp x) * Real.exp (x / 2) := by
  rfl

/-- Negative-half-line exponential transform `h₋(x) = f(-e^x) e^{x/2}`. -/
def expHalfNeg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (-Real.exp x) * Real.exp (x / 2)

/-- Unfolding formula for `expHalfNeg`. -/
theorem expHalfNeg_def (f : ℝ → ℝ) (x : ℝ) :
    expHalfNeg f x = f (-Real.exp x) * Real.exp (x / 2) := by
  rfl

/-- Reflection symmetry relating `expHalfNeg` to `expHalfPos`. -/
theorem expHalfNeg_eq_expHalfPos_comp_neg (f : ℝ → ℝ) :
    expHalfNeg f = expHalfPos (fun t ↦ f (-t)) := by
  rfl

private theorem quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Real.exp volume volume := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun t ht ht0 ↦ ?_⟩
  rw [Measure.map_apply Real.measurable_exp ht]
  set s := Real.exp ⁻¹' t
  have hs : MeasurableSet s := Real.measurable_exp ht
  have himg : volume (Real.exp '' s) = 0 :=
    measure_mono_null (image_preimage_subset Real.exp t) ht0
  have hlint := lintegral_deriv_eq_volume_image_of_monotoneOn hs
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_monotone.monotoneOn s)
  rw [himg] at hlint
  have hae := (setLIntegral_eq_zero_iff hs Real.measurable_exp.ennreal_ofReal).mp hlint
  rw [eventually_iff, mem_ae_iff] at hae
  refine measure_mono_null (fun x hx ↦ ?_) hae
  intro hs_imp
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos x)).ne' (hs_imp hx)

private theorem expHalfPos_sq_eq (f : ℝ → ℝ) (x : ℝ) :
    expHalfPos f x ^ 2 = Real.exp x • (f (Real.exp x)) ^ 2 := by
  simp only [expHalfPos, smul_eq_mul]
  rw [mul_pow, sq (Real.exp (x / 2)), ← Real.exp_add, add_halves, mul_comm]

/-- If `f ∈ L²(ℝ)`, then `expHalfPos f ∈ L²(ℝ)`. -/
theorem memLp_expHalfPos {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (expHalfPos f) 2 volume := by
  have hm : AEStronglyMeasurable (expHalfPos f) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_exp).mul
      (by fun_prop)
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  simp_rw [expHalfPos_sq_eq]
  exact (integrable_comp_exp (fun t ↦ f t ^ 2)).mpr hf.integrable_sq.integrableOn

/-- If `f ∈ L²(ℝ)`, then `expHalfNeg f ∈ L²(ℝ)`. -/
theorem memLp_expHalfNeg {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (expHalfNeg f) 2 volume := by
  rw [expHalfNeg_eq_expHalfPos_comp_neg]
  exact memLp_expHalfPos (hf.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- Isometric `L²` norm decomposition:
`(∫ x, expHalfPos f x ^ 2) + (∫ x, expHalfNeg f x ^ 2) = ∫ t, f t ^ 2` for `f ∈ L²(ℝ)`. -/
theorem integral_expHalfPos_sq_add_integral_expHalfNeg_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫ x, expHalfPos f x ^ 2) + (∫ x, expHalfNeg f x ^ 2) = ∫ t, f t ^ 2 := by
  have hpos : (∫ x, expHalfPos f x ^ 2) = ∫ t in Ioi 0, f t ^ 2 := by
    simp_rw [expHalfPos_sq_eq]
    exact integral_comp_exp (fun t ↦ f t ^ 2)
  have hneg : (∫ x, expHalfNeg f x ^ 2) = ∫ t in Iic 0, f t ^ 2 := by
    rw [expHalfNeg_eq_expHalfPos_comp_neg]
    simp_rw [expHalfPos_sq_eq]
    rw [integral_comp_exp (fun t ↦ f (-t) ^ 2)]
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) (fun t ↦ f t ^ 2)
  rw [hpos, hneg, add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrable_sq.integrableOn hf.integrable_sq.integrableOn,
    Iic_union_Ioi, Measure.restrict_univ]

/-- Multiplicative-dilation to additive-autocorrelation identity: for `f ∈ L²(ℝ)` and `0 < lam`,
`√lam * ∫ t, f t * f (lam * t) =
  autocorr (expHalfPos f) (Real.log lam) + autocorr (expHalfNeg f) (Real.log lam)`. -/
theorem sqrt_mul_integral_mul_comp_mul_eq_autocorr_add_autocorr {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) {lam : ℝ} (hlam : 0 < lam) :
    √lam * (∫ t, f t * f (lam * t)) =
      autocorr (expHalfPos f) (Real.log lam) + autocorr (expHalfNeg f) (Real.log lam) := by
  have hexp_half_log : Real.exp (Real.log lam / 2) = √lam := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlam]; ring_nf
  have hpt_pos : ∀ g : ℝ → ℝ,
      (fun x ↦ expHalfPos g x * expHalfPos g (x + Real.log lam)) =
        fun x ↦ Real.exp x • (√lam * (g (Real.exp x) * g (lam * Real.exp x))) := by
    intro g; ext x
    simp only [expHalfPos, smul_eq_mul]
    have h1 : Real.exp (x + Real.log lam) = lam * Real.exp x := by
      rw [Real.exp_add, Real.exp_log hlam, mul_comm]
    have h2 : Real.exp (x / 2) * Real.exp ((x + Real.log lam) / 2) = Real.exp x * √lam := by
      rw [← Real.exp_add, show x / 2 + (x + Real.log lam) / 2 = x + Real.log lam / 2 by ring,
        Real.exp_add, hexp_half_log]
    calc g (Real.exp x) * Real.exp (x / 2) *
          (g (Real.exp (x + Real.log lam)) * Real.exp ((x + Real.log lam) / 2))
        = (Real.exp (x / 2) * Real.exp ((x + Real.log lam) / 2)) *
            (g (Real.exp x) * g (Real.exp (x + Real.log lam))) := by ring
      _ = Real.exp x * (√lam * (g (Real.exp x) * g (lam * Real.exp x))) := by rw [h1, h2]; ring
  set G : ℝ → ℝ := fun t ↦ √lam * (f t * f (lam * t))
  have hint_pos : IntegrableOn G (Ioi 0) volume := by
    refine (integrable_comp_exp G).mp ?_
    rw [← hpt_pos f]
    exact (memLp_expHalfPos hf).integrable_mul
      ((memLp_expHalfPos hf).comp_measurePreserving
        (measurePreserving_add_right volume (Real.log lam)))
  have hval_pos : autocorr (expHalfPos f) (Real.log lam) = ∫ t in Ioi 0, G t := by
    rw [autocorr_def, hpt_pos f]
    exact integral_comp_exp G
  set fneg : ℝ → ℝ := fun t ↦ f (-t)
  have hf_neg : MemLp fneg 2 volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  set Gneg : ℝ → ℝ := fun t ↦ √lam * (fneg t * fneg (lam * t))
  have hint_neg_Ioi : IntegrableOn Gneg (Ioi 0) volume := by
    refine (integrable_comp_exp Gneg).mp ?_
    rw [← hpt_pos fneg]
    exact (memLp_expHalfPos hf_neg).integrable_mul
      ((memLp_expHalfPos hf_neg).comp_measurePreserving
        (measurePreserving_add_right volume (Real.log lam)))
  have hGneg_eq : ∀ t : ℝ, Gneg (-t) = G t := fun t ↦ by
    dsimp [Gneg, fneg, G]; rw [mul_neg, neg_neg, neg_neg]
  have hint_neg_Iic : IntegrableOn G (Iic 0) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
    have hind0 : Integrable ((Ioi 0).indicator Gneg) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_neg_Ioi
    have hind : Integrable (((Ioi 0).indicator Gneg) ∘ Neg.neg) volume :=
      ((Measure.measurePreserving_neg volume).integrable_comp hind0.aestronglyMeasurable).mpr hind0
    refine hind.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t < 0
    · rw [Function.comp_apply, indicator_of_mem (neg_pos.mpr ht), indicator_of_mem ht, hGneg_eq]
    · rw [Function.comp_apply, indicator_of_notMem (by simpa using ht), indicator_of_notMem ht]
  have hval_neg : autocorr (expHalfNeg f) (Real.log lam) = ∫ t in Iic 0, G t := by
    rw [expHalfNeg_eq_expHalfPos_comp_neg, autocorr_def, hpt_pos fneg, integral_comp_exp Gneg]
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) G
    rw [neg_zero] at hcomp
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hcomp
    dsimp [Gneg, fneg, G]; rw [mul_neg]
  rw [hval_pos, hval_neg, add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg_Iic hint_pos,
    Iic_union_Ioi, Measure.restrict_univ]
  exact (MeasureTheory.integral_const_mul √lam (fun t ↦ f t * f (lam * t))).symm

/-- Weak-derivative criterion for `expHalfPos f ∈ W^{1,2}(ℝ)`: if `f ∈ L²(ℝ)` has weak derivative
`f'` on `(0, ∞)` and `t ↦ t * f' t` belongs to `L²(ℝ)`, then `expHalfPos f ∈ W^{1,2}(ℝ)`. -/
theorem memW12Real_expHalfPos_of_hasWeakLineDerivOn {f f' : ℝ → ℝ}
    (hf : MemLp f 2 volume)
    (hf' : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f f' 1)
    (htf' : MemLp (fun t ↦ t * f' t) 2 volume) :
    MemW12Real (expHalfPos f) := by
  have hf_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f
      (fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' t)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ f
        (fun t ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (f' t)) v) (v • (1 : ℝ)) :=
      (hf'.smul_direction v).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)
    simpa only [smul_eq_mul, mul_one] using hv
  have hexp_det : ∀ x ∈ ((⊤ : Opens ℝ) : Set ℝ), (fderiv ℝ Real.exp x).det ≠ 0 := by
    intro x _
    rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
    simp [LinearMap.det_ring, (Real.exp_pos x).ne']
  have hcomp := (hf_fderiv.comp_contDiffOn_diffeo Real.contDiff_exp.contDiffOn
    Real.exp_injective.injOn hexp_det (fun x _ ↦ Real.exp_pos x)).hasWeakLineDerivOn 1
  have hψ : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (x / 2)) := by fun_prop
  have hprod := hcomp.contDiff_smul hψ
  set g : ℝ → ℝ := fun x ↦ expHalfPos (fun t ↦ t * f' t) x + (1 / 2) * expHalfPos f x
  have hg_lp : MemLp g 2 volume :=
    (memLp_expHalfPos htf').add ((memLp_expHalfPos hf).const_mul (1 / 2))
  have hdψ : ∀ x : ℝ, fderiv ℝ (fun y : ℝ ↦ Real.exp (y / 2)) x 1 =
      (1 / 2) * Real.exp (x / 2) := by
    intro x
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (y / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
      simpa only [id_eq] using ((hasDerivAt_id x).div_const (2 : ℝ)).exp
    rw [hd.hasFDerivAt.fderiv]
    simp [mul_comm]
  have hgw : TauCeti.HasWeakLineDerivOn volume ⊤ (expHalfPos f) g 1 := by
    refine (hprod.congr_ae (Eventually.of_forall fun x ↦ by
      simp only [expHalfPos, smul_eq_mul, mul_comm])).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by
      simp only [g, expHalfPos, hdψ x, (Real.hasDerivAt_exp x).hasFDerivAt.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_apply_eq_self, smul_eq_mul]
      ring
  exact ⟨memLp_expHalfPos hf, g, hg_lp, hgw⟩

/-- Weak-derivative criterion for `expHalfNeg f ∈ W^{1,2}(ℝ)`: if `f ∈ L²(ℝ)` has weak derivative
`f'` on `(-∞, 0)` and `t ↦ t * f' t` belongs to `L²(ℝ)`, then `expHalfNeg f ∈ W^{1,2}(ℝ)`. -/
theorem memW12Real_expHalfNeg_of_hasWeakLineDerivOn {f f' : ℝ → ℝ}
    (hf : MemLp f 2 volume)
    (hf' : TauCeti.HasWeakLineDerivOn volume ⟨Iio 0, isOpen_Iio⟩ f f' 1)
    (htf' : MemLp (fun t ↦ t * f' t) 2 volume) :
    MemW12Real (expHalfNeg f) := by
  have hf_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Iio 0, isOpen_Iio⟩ f
      (fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' t)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv : TauCeti.HasWeakLineDerivOn volume ⟨Iio 0, isOpen_Iio⟩ f
        (fun t ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (f' t)) v) (v • (1 : ℝ)) :=
      (hf'.smul_direction v).congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp)
    simpa only [smul_eq_mul, mul_one] using hv
  have hmaps : MapsTo (fun t : ℝ ↦ ContinuousLinearEquiv.neg ℝ t + 0)
      (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) (⟨Iio 0, isOpen_Iio⟩ : Opens ℝ) := fun t ht ↦ by
    simpa using ht
  have hcomp := (hf_fderiv.comp_continuousLinearEquiv_add
    (ContinuousLinearEquiv.neg ℝ) 0 hmaps).hasWeakLineDerivOn 1
  have hneg_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ f (-t)) (fun t ↦ -f' (-t)) 1 :=
    (hcomp.congr_ae (Eventually.of_forall fun _ ↦ by simp)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  have hf_neg := hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have htf_neg : MemLp (fun t ↦ t * -f' (-t)) 2 volume :=
    (htf'.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_apply]; ring)
  rw [expHalfNeg_eq_expHalfPos_comp_neg]
  exact memW12Real_expHalfPos_of_hasWeakLineDerivOn hf_neg hneg_weak htf_neg

private theorem locallyIntegrableOn_deriv_of_memLp_mul {g : ℝ → ℝ}
    (htg : MemLp (fun t ↦ t * g t) 2 volume) :
    LocallyIntegrableOn g ({0} : Set ℝ)ᶜ volume := by
  have hloc_tg := htg.locallyIntegrable one_le_two
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  set K := Metric.closedBall x (|x| / 2)
  have hK0 : ∀ t ∈ K, t ≠ 0 := fun t ht ht0 ↦ by
    rw [ht0, Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg] at ht
    linarith [abs_pos.mpr hx0]
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) K := ContinuousOn.inv₀ continuousOn_id hK0
  have hprod : IntegrableOn (fun t ↦ t⁻¹ * (t * g t)) K volume :=
    (hloc_tg.integrableOn_isCompact (isCompact_closedBall _ _)).continuousOn_mul hinv
      (isCompact_closedBall _ _)
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos (abs_pos.mpr hx0))),
    hprod.congr_fun (fun t ht ↦ by have := hK0 t ht; field_simp) measurableSet_closedBall⟩

/-- If `f ∈ L²(ℝ)` is continuous on `ℝ \ {0}` and `C¹` outside a finite set `S` with
`t ↦ t * deriv f t` in `L²(ℝ)`, then `expHalfPos f ∈ W^{1,2}(ℝ)`. -/
theorem memW12Real_expHalfPos_of_continuousOn_compl_zero {f : ℝ → ℝ} {S : Finset ℝ}
    (hf : MemLp f 2 volume) (hcont : ContinuousOn f ({0} : Set ℝ)ᶜ)
    (hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv f t) 2 volume) :
    MemW12Real (expHalfPos f) := by
  let U : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (deriv f t)
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ht0 ↦ (mem_Ioi.mp ht).ne' ht0
  have hUloc : LocallyIntegrableOn U (Ioi 0) volume :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).locallyIntegrableOn_comp
      ((locallyIntegrableOn_deriv_of_memLp_mul htd).mono_set hsub)
  have hderiv : ∀ t ∈ ((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ) \ (S : Set ℝ),
      HasFDerivAt f (U t) t := by
    rintro t ⟨_, htS⟩
    exact (hasDerivAt_of_contDiffOn_compl_finset hC1 htS).hasFDerivAt
  have hweak := (TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable (Ω := ⟨Ioi 0, isOpen_Ioi⟩)
    S.countable_toSet (hcont.mono hsub) hUloc hderiv).hasWeakLineDerivOn 1
  exact memW12Real_expHalfPos_of_hasWeakLineDerivOn hf
    (hweak.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp [U])) htd

private theorem contDiffOn_and_memLp_comp_neg {f : ℝ → ℝ} {S : Finset ℝ}
    (hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ) (htd : MemLp (fun t ↦ t * deriv f t) 2 volume) :
    ∃ S' : Finset ℝ, ContDiffOn ℝ 1 (fun t ↦ f (-t)) (S' : Set ℝ)ᶜ ∧
      MemLp (fun t ↦ t * deriv (fun s ↦ f (-s)) t) 2 volume := by
  classical
  set S' : Finset ℝ := S.image Neg.neg
  have hmaps : MapsTo Neg.neg (S' : Set ℝ)ᶜ (S : Set ℝ)ᶜ := fun t ht hnegS ↦ ht <| by
    simp only [S', Finset.coe_image, mem_image, Finset.mem_coe]
    exact ⟨-t, hnegS, neg_neg t⟩
  refine ⟨S', hC1.comp contDiff_neg.contDiffOn hmaps, ?_⟩
  refine (htd.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq ?_
  filter_upwards [compl_mem_ae_iff.mpr (S'.finite_toSet.measure_zero volume)] with t ht
  have hdf : HasDerivAt (fun s ↦ f (-s)) (deriv f (-t) * -1) t :=
    (hasDerivAt_of_contDiffOn_compl_finset hC1 (hmaps ht)).comp t (hasDerivAt_neg t)
  dsimp only [Function.comp_apply]
  rw [hdf.deriv]; ring

/-- If `f ∈ L²(ℝ)` is continuous on `ℝ \ {0}` and `C¹` outside a finite set `S` with
`t ↦ t * deriv f t` in `L²(ℝ)`, then `expHalfNeg f ∈ W^{1,2}(ℝ)`. -/
theorem memW12Real_expHalfNeg_of_continuousOn_compl_zero {f : ℝ → ℝ} {S : Finset ℝ}
    (hf : MemLp f 2 volume) (hcont : ContinuousOn f ({0} : Set ℝ)ᶜ)
    (hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv f t) 2 volume) :
    MemW12Real (expHalfNeg f) := by
  obtain ⟨S', hC1', htd'⟩ := contDiffOn_and_memLp_comp_neg hC1 htd
  have hcont' : ContinuousOn (fun t ↦ f (-t)) ({0} : Set ℝ)ᶜ :=
    hcont.comp continuous_neg.continuousOn fun _ ht ht0 ↦ ht (neg_eq_zero.mp ht0)
  rw [expHalfNeg_eq_expHalfPos_comp_neg]
  exact memW12Real_expHalfPos_of_continuousOn_compl_zero
    (hf.comp_measurePreserving (Measure.measurePreserving_neg volume)) hcont' hC1' htd'

/-- If `f ∈ L²(ℝ)` is `C¹` outside a finite set `S` with `t ↦ t * deriv f t` in `L²(ℝ)`, then
`expHalfPos f` is `C¹` outside a finite set `S1` with `deriv (expHalfPos f) ∈ L²(ℝ)`. -/
theorem exists_contDiffOn_compl_finset_expHalfPos {f : ℝ → ℝ} {S : Finset ℝ}
    (hf : MemLp f 2 volume) (hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv f t) 2 volume) :
    ∃ S1 : Finset ℝ, ContDiffOn ℝ 1 (expHalfPos f) (S1 : Set ℝ)ᶜ ∧
      MemLp (deriv (expHalfPos f)) 2 volume := by
  classical
  set S1 : Finset ℝ := (S.filter (0 < ·)).image Real.log
  have hmaps : MapsTo Real.exp (S1 : Set ℝ)ᶜ (S : Set ℝ)ᶜ := fun x hx hexpS ↦ hx <| by
    simp only [S1, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter]
    exact ⟨Real.exp x, ⟨hexpS, Real.exp_pos x⟩, Real.log_exp x⟩
  refine ⟨S1, (hC1.comp Real.contDiff_exp.contDiffOn hmaps).mul (by fun_prop), ?_⟩
  refine ((memLp_expHalfPos htd).add ((memLp_expHalfPos hf).const_mul (1 / 2))).ae_eq ?_
  filter_upwards [compl_mem_ae_iff.mpr (S1.finite_toSet.measure_zero volume)] with x hx
  have hd1 : HasDerivAt (fun y ↦ f (Real.exp y)) (deriv f (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_of_contDiffOn_compl_finset hC1 (hmaps hx)).comp x (Real.hasDerivAt_exp x)
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (y / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
    simpa only [id_eq] using ((hasDerivAt_id x).div_const (2 : ℝ)).exp
  have hmul : HasDerivAt (expHalfPos f)
      (deriv f (Real.exp x) * Real.exp x * Real.exp (x / 2) +
        f (Real.exp x) * (Real.exp (x / 2) * (1 / 2))) x := hd1.mul hd2
  rw [hmul.deriv]
  simp only [Pi.add_apply, expHalfPos]; ring

/-- If `f ∈ L²(ℝ)` is `C¹` outside a finite set `S` with `t ↦ t * deriv f t` in `L²(ℝ)`, then
`expHalfNeg f` is `C¹` outside a finite set `S2` with `deriv (expHalfNeg f) ∈ L²(ℝ)`. -/
theorem exists_contDiffOn_compl_finset_expHalfNeg {f : ℝ → ℝ} {S : Finset ℝ}
    (hf : MemLp f 2 volume) (hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv f t) 2 volume) :
    ∃ S2 : Finset ℝ, ContDiffOn ℝ 1 (expHalfNeg f) (S2 : Set ℝ)ᶜ ∧
      MemLp (deriv (expHalfNeg f)) 2 volume := by
  obtain ⟨S', hC1', htd'⟩ := contDiffOn_and_memLp_comp_neg hC1 htd
  rw [expHalfNeg_eq_expHalfPos_comp_neg]
  exact exists_contDiffOn_compl_finset_expHalfPos
    (hf.comp_measurePreserving (Measure.measurePreserving_neg volume)) hC1' htd'

/-- If `f` has no representative continuous on `ℝ \ {0}` agreeing with `f` almost everywhere, then
at least one of `expHalfPos f` or `expHalfNeg f` has no globally continuous representative agreeing
with it almost everywhere (and in particular does not belong to `W^{1,2}(ℝ)`). -/
theorem not_exists_continuous_ae_eq_expHalfPos_or_expHalfNeg {f : ℝ → ℝ}
    (hdisc : ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] f) :
    (¬ ∃ g : ℝ → ℝ, Continuous g ∧ g =ᵐ[volume] expHalfPos f) ∨
      (¬ ∃ g : ℝ → ℝ, Continuous g ∧ g =ᵐ[volume] expHalfNeg f) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨g1, hg1c, hg1ae⟩, ⟨g2, hg2c, hg2ae⟩⟩
  apply hdisc
  set w : ℝ → ℝ := fun t ↦
    if 0 < t then g1 (Real.log t) * Real.exp (-(Real.log t / 2))
    else if t < 0 then g2 (Real.log (-t)) * Real.exp (-(Real.log (-t) / 2))
    else 0
  have hwc : ContinuousOn w ({0} : Set ℝ)ᶜ := by
    intro t ht0
    rcases (mem_compl_singleton_iff.mp ht0).lt_or_gt with hlt | hgt
    · have hev : (fun s : ℝ ↦ g2 (Real.log (-s)) * Real.exp (-(Real.log (-s) / 2))) =ᶠ[𝓝 t] w :=
        Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
          simp [w, not_lt.mpr hs.le, hs]
      have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (-s)) t :=
        (Real.continuousAt_log (neg_ne_zero.mpr (mem_compl_singleton_iff.mp ht0))).comp_of_eq
          continuousAt_neg rfl
      have hca0 : ContinuousAt
          (fun s : ℝ ↦ g2 (Real.log (-s)) * Real.exp (-(Real.log (-s) / 2))) t :=
        (hg2c.continuousAt.comp hlog).mul
          (Real.continuous_exp.continuousAt.comp ((hlog.div_const 2).neg))
      exact (hca0.congr hev).continuousWithinAt
    · have hev : (fun s : ℝ ↦ g1 (Real.log s) * Real.exp (-(Real.log s / 2))) =ᶠ[𝓝 t] w :=
        Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp [w, hs]
      have hlog : ContinuousAt Real.log t := Real.continuousAt_log (mem_compl_singleton_iff.mp ht0)
      have hca0 : ContinuousAt (fun s : ℝ ↦ g1 (Real.log s) * Real.exp (-(Real.log s / 2))) t :=
        (hg1c.continuousAt.comp hlog).mul
          (Real.continuous_exp.continuousAt.comp ((hlog.div_const 2).neg))
      exact (hca0.congr hev).continuousWithinAt
  have hq_log_pos : QuasiMeasurePreserving Real.log
      (volume.restrict (Ioi (0 : ℝ))) volume := by
    refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply (Real.measurable_log hs)]
    have hsub : Real.log ⁻¹' s ∩ Ioi (0 : ℝ) ⊆ Real.exp '' s :=
      fun t ht ↦ ⟨Real.log t, ht.1, Real.exp_log ht.2⟩
    refine measure_mono_null hsub ?_
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hs
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_monotone.monotoneOn s)]
    exact setLIntegral_measure_zero s _ hs0
  have hae_pos : w =ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [hq_log_pos.ae_eq_comp hg1ae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rw [mem_Ioi] at ht0
    simp only [Function.comp_apply, expHalfPos, Real.exp_log ht0] at ht
    simp only [w, ht0, ↓reduceIte, ht, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  have hae_neg_pos : (fun t ↦ w (-t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ f (-t) := by
    filter_upwards [hq_log_pos.ae_eq_comp hg2ae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rw [mem_Ioi] at ht0
    simp only [Function.comp_apply, expHalfNeg, Real.exp_log ht0] at ht
    have hneg_lt : -t < 0 := neg_lt_zero.mpr ht0
    simp only [w, not_lt.mpr hneg_lt.le, hneg_lt, ↓reduceIte, neg_neg, ht, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hae_neg : w =ᵐ[volume.restrict (Iio (0 : ℝ))] f := by
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hpres : MeasurePreserving Neg.neg
        (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← hpre]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
        measurableEmbedding_neg (Ioi (0 : ℝ))
    simpa only [Function.comp_def, neg_neg] using
      hpres.quasiMeasurePreserving.ae_eq_comp hae_neg_pos
  have hae : w =ᵐ[volume] f := by
    rw [EventuallyEq, ae_iff] at hae_pos hae_neg ⊢
    rw [Measure.restrict_apply' measurableSet_Ioi] at hae_pos
    rw [Measure.restrict_apply' measurableSet_Iio] at hae_neg
    refine measure_mono_null (fun t ht ↦ ?_)
      (measure_union_null (measure_union_null hae_pos hae_neg) (measure_singleton (0 : ℝ)))
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨ht, hlt⟩)
    · exact Or.inr (mem_singleton 0)
    · exact Or.inl (Or.inl ⟨ht, hgt⟩)
  exact ⟨w, hwc, hae⟩

/-- Corollary of `not_exists_continuous_ae_eq_expHalfPos_or_expHalfNeg`: if `f` has a
non-removable discontinuity in `ℝ \ {0}`, then at least one of `expHalfPos f` or `expHalfNeg f`
fails to belong to `W^{1,2}(ℝ)`. -/
theorem not_memW12Real_expHalfPos_or_expHalfNeg_of_not_continuousOn_ae {f : ℝ → ℝ}
    (hdisc : ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] f) :
    ¬ MemW12Real (expHalfPos f) ∨ ¬ MemW12Real (expHalfNeg f) := by
  rcases not_exists_continuous_ae_eq_expHalfPos_or_expHalfNeg hdisc with hpos | hneg
  · exact Or.inl fun hw ↦ hpos (hw.exists_continuous_ae_eq.imp fun _ ⟨hc, hae⟩ ↦ ⟨hc, hae.symm⟩)
  · exact Or.inr fun hw ↦ hneg (hw.exists_continuous_ae_eq.imp fun _ ⟨hc, hae⟩ ↦ ⟨hc, hae.symm⟩)

end Papers.arxiv_2312_13920
