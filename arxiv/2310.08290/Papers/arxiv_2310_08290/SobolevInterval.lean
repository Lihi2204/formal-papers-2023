module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wafa Ahmedi, Akram Ben Aissa,
   "Stabilization of a locally transmission problems of two strongly-weakly coupled wave
   systems", arXiv:2310.08290, https://arxiv.org/abs/2310.08290. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexInterval.Basic
public import PaperLib.Analysis.Sobolev.ComplexInterval.SecondOrder
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Sobolev.ComplexInterval.Poincare
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Complex One-Dimensional Sobolev Spaces on Bounded Intervals

One-dimensional complex Hilbert Sobolev calculus on bounded open intervals `(a, b)` for the
coupled wave transmission system in `arXiv:2310.08290v1`, built directly on
`TauCeti.W12Complex` and `Sobolev.W22Complex` under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-- Complex `L²` space on the open interval `(a, b)`. -/
abbrev L2Interval (a b : ℝ) : Type := Lp ℂ 2 (volume.restrict (Ioo a b))
/-- Complex first-order Hilbert Sobolev space `H¹(a, b; ℂ)` on `(a, b)`. -/
abbrev H1Interval (a b : ℝ) : Type := TauCeti.W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩
/-- Complex second-order Hilbert Sobolev space `H²(a, b; ℂ)` on `(a, b)`. -/
abbrev H2Interval (a b : ℝ) : Type := Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩

/-- Continuous `ℂ`-linear value embedding `H¹(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def valueIntervalL (a b : ℝ) : H1Interval a b →L[ℂ] L2Interval a b :=
  TauCeti.W12Complex.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)

theorem valueIntervalL_def (a b : ℝ) : valueIntervalL a b =
    TauCeti.W12Complex.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) := by rfl
theorem valueIntervalL_injective (a b : ℝ) : Function.Injective (valueIntervalL a b) :=
  TauCeti.W12Complex.valueL_injective
theorem valueIntervalL_ae (a b : ℝ) (u : H1Interval a b) : ∀ᵐ x ∂volume.restrict (Ioo a b),
    valueIntervalL a b u x = (TauCeti.W1p.value u.re x : ℂ) + I * (TauCeti.W1p.value u.im x : ℂ) :=
  TauCeti.W12Complex.value_apply_ae u

/-- Continuous `ℂ`-linear weak spatial derivative `u ↦ u_x` from `H¹(a, b; ℂ)` to `L²(a, b; ℂ)`. -/
def derivIntervalL (a b : ℝ) : H1Interval a b →L[ℂ] L2Interval a b :=
  TauCeti.W12Complex.gradL ⟨Ioo a b, isOpen_Ioo⟩

theorem derivIntervalL_ae (a b : ℝ) (u : H1Interval a b) : ∀ᵐ x ∂volume.restrict (Ioo a b),
    derivIntervalL a b u x =
      (TauCeti.W1p.gradient u.re x : ℂ) + I * (TauCeti.W1p.gradient u.im x : ℂ) :=
  TauCeti.W12Complex.grad_apply_ae u
theorem re_derivIntervalL_ae (a b : ℝ) (u : H1Interval a b) : ∀ᵐ x ∂volume.restrict (Ioo a b),
    (derivIntervalL a b u x).re = TauCeti.W1p.gradient u.re x :=
  TauCeti.W12Complex.re_grad_apply_ae u
theorem im_derivIntervalL_ae (a b : ℝ) (u : H1Interval a b) : ∀ᵐ x ∂volume.restrict (Ioo a b),
    (derivIntervalL a b u x).im = TauCeti.W1p.gradient u.im x :=
  TauCeti.W12Complex.im_grad_apply_ae u

theorem norm_h1Interval_sq_eq (a b : ℝ) (u : H1Interval a b) :
    ‖u‖ ^ 2 = ‖valueIntervalL a b u‖ ^ 2 + ‖derivIntervalL a b u‖ ^ 2 :=
  TauCeti.W12Complex.norm_sq_eq_value_add_grad u
theorem norm_valueIntervalL_le (a b : ℝ) (u : H1Interval a b) : ‖valueIntervalL a b u‖ ≤ ‖u‖ :=
  TauCeti.W12Complex.norm_value_le u
theorem norm_derivIntervalL_le (a b : ℝ) (u : H1Interval a b) : ‖derivIntervalL a b u‖ ≤ ‖u‖ :=
  TauCeti.W12Complex.norm_grad_le u

/-- Rellich--Kondrachov compactness of `valueIntervalL a b : H¹(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
theorem isCompactOperator_valueIntervalL {a b : ℝ} (hab : a < b) :
    IsCompactOperator (valueIntervalL a b) :=
  TauCeti.W12Complex.isCompactOperator_valueL_interval hab

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hcd : c ≤ d) (hsub : Ioo c d ⊆ Ioo a b) {f g : ℝ → E}
    (h : ∀ᵐ x ∂volume.restrict (Ioo a b), f x = g x) : ∫ x in c..d, f x = ∫ x in c..d, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne d] with x hx hned hxI
  rw [uIoc_of_le hcd] at hxI; exact hx (hsub ⟨hxI.1, lt_of_le_of_ne hxI.2 hned⟩)

theorem inner_l2Interval_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f g : L2Interval a b) :
    ⟪f, g⟫_ℂ = ∫ x in a..b, g x * starRingEnd ℂ (f x) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]; rfl

theorem norm_l2Interval_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : L2Interval a b) :
    ‖f‖ ^ 2 = ∫ x in a..b, ‖f x‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Canonical continuous representative of `u ∈ H¹(a, b; ℂ)` extended constantly off `[a, b]`. -/
def repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) (x : ℝ) : ℂ :=
  TauCeti.W12Complex.intervalRepresentative hab u (projIcc a b hab.le x)

@[simp] theorem re_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) (x : ℝ) :
    (repFun hab u x).re = TauCeti.W1p.intervalRepresentativeL hab u.re (projIcc a b hab.le x) :=
  TauCeti.W12Complex.re_intervalRepresentative_apply hab u _
@[simp] theorem im_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) (x : ℝ) :
    (repFun hab u x).im = TauCeti.W1p.intervalRepresentativeL hab u.im (projIcc a b hab.le x) :=
  TauCeti.W12Complex.im_intervalRepresentative_apply hab u _
@[simp] theorem repFun_zero {a b : ℝ} (hab : a < b) (x : ℝ) :
    repFun hab (0 : H1Interval a b) x = 0 := by
  simp [repFun, ← TauCeti.W12Complex.intervalRepresentativeL_apply]
@[simp] theorem repFun_add {a b : ℝ} (hab : a < b) (u v : H1Interval a b) (x : ℝ) :
    repFun hab (u + v) x = repFun hab u x + repFun hab v x := by
  simp [repFun, ← TauCeti.W12Complex.intervalRepresentativeL_apply]
@[simp] theorem repFun_neg {a b : ℝ} (hab : a < b) (u : H1Interval a b) (x : ℝ) :
    repFun hab (-u) x = -repFun hab u x := by
  simp [repFun, ← TauCeti.W12Complex.intervalRepresentativeL_apply]
@[simp] theorem repFun_sub {a b : ℝ} (hab : a < b) (u v : H1Interval a b) (x : ℝ) :
    repFun hab (u - v) x = repFun hab u x - repFun hab v x := by
  simp [repFun, ← TauCeti.W12Complex.intervalRepresentativeL_apply]
@[simp] theorem repFun_smul {a b : ℝ} (hab : a < b) (c : ℂ) (u : H1Interval a b) (x : ℝ) :
    repFun hab (c • u) x = c * repFun hab u x := by
  simp [repFun, ← TauCeti.W12Complex.intervalRepresentativeL_apply]

theorem continuous_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    Continuous (repFun hab u) :=
  (TauCeti.W12Complex.intervalRepresentative hab u).continuous.comp continuous_projIcc
theorem continuousOn_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) (s : Set ℝ) :
    ContinuousOn (repFun hab u) s := (continuous_repFun hab u).continuousOn
theorem value_ae_eq_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), valueIntervalL a b u x = repFun hab u x :=
  TauCeti.W12Complex.value_ae_eq_intervalRepresentative hab u

theorem repFun_eq_of_continuousOn_ae_eq {a b : ℝ} (hab : a < b) (u : H1Interval a b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ x ∂volume.restrict (Ioo a b), valueIntervalL a b u x = f x) :
    ∀ x ∈ Icc a b, repFun hab u x = f x :=
  Measure.eqOn_Icc_of_ae_eq volume hab.ne (by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact EventuallyEq.trans (EventuallyEq.symm (value_ae_eq_repFun hab u)) hae)
    (continuousOn_repFun hab u (Icc a b)) hf

theorem norm_repFun_le {a b : ℝ} (hab : a < b) (u : H1Interval a b) (x : ℝ) :
    ‖repFun hab u x‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ := by
  let t : Icc a b := projIcc a b hab.le x
  have hr := mul_self_le_mul_self (abs_nonneg _)
    (TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab u.re t)
  have hi := mul_self_le_mul_self (abs_nonneg _)
    (TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab u.im t)
  rw [← sq, sq_abs, ← sq, mul_pow] at hr hi
  have hsq : ‖repFun hab u x‖ ^ 2 ≤ (TauCeti.sobolevIntervalConst (b - a) * ‖u‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_repFun, im_repFun, mul_pow,
      TauCeti.W12Complex.norm_sq_eq]; linarith
  nlinarith [norm_nonneg (repFun hab u x),
    mul_nonneg (TauCeti.sobolevIntervalConst_nonneg (b - a)) (norm_nonneg u)]

/-- Continuous `ℂ`-linear pointwise evaluation `u ↦ repFun hab u x` on `H¹(a, b; ℂ)`. -/
def evalAtL {a b : ℝ} (hab : a < b) (x : ℝ) : H1Interval a b →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ repFun hab u x, map_add' := fun u v ↦ repFun_add hab u v x
      map_smul' := fun c u ↦ by simp [repFun_smul] }
    (TauCeti.sobolevIntervalConst (b - a)) (fun u ↦ norm_repFun_le hab u x)

@[simp] theorem evalAtL_apply {a b : ℝ} (hab : a < b) (x : ℝ) (u : H1Interval a b) :
    evalAtL hab x u = repFun hab u x := by rfl
theorem norm_evalAtL_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    ‖evalAtL hab x‖ ≤ TauCeti.sobolevIntervalConst (b - a) :=
  LinearMap.mkContinuous_norm_le _ (TauCeti.sobolevIntervalConst_nonneg _) _

/-- Continuous `ℂ`-linear left-endpoint trace `u ↦ u(a)` on `H¹(a, b; ℂ)`. -/
def evalLeftL {a b : ℝ} (hab : a < b) : H1Interval a b →L[ℂ] ℂ := evalAtL hab a
/-- Continuous `ℂ`-linear right-endpoint trace `u ↦ u(b)` on `H¹(a, b; ℂ)`. -/
def evalRightL {a b : ℝ} (hab : a < b) : H1Interval a b →L[ℂ] ℂ := evalAtL hab b
@[simp] theorem evalLeftL_apply {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    evalLeftL hab u = repFun hab u a := by rfl
@[simp] theorem evalRightL_apply {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    evalRightL hab u = repFun hab u b := by rfl

theorem norm_valueIntervalL_sq_eq_intervalIntegral_repFun {a b : ℝ} (hab : a < b)
    (u : H1Interval a b) : ‖valueIntervalL a b u‖ ^ 2 = ∫ x in a..b, ‖repFun hab u x‖ ^ 2 :=
  (norm_l2Interval_sq_eq_intervalIntegral hab.le _).trans <|
    intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
      ((value_ae_eq_repFun hab u).mono fun _ hx ↦ by rw [hx])

theorem inner_valueIntervalL_left_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    (u : H1Interval a b) (g : L2Interval a b) :
    ⟪valueIntervalL a b u, g⟫_ℂ = ∫ x in a..b, g x * starRingEnd ℂ (repFun hab u x) :=
  (inner_l2Interval_eq_intervalIntegral hab.le _ _).trans <|
    intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
      ((value_ae_eq_repFun hab u).mono fun _ hx ↦ by rw [hx])

theorem inner_valueIntervalL_right_eq_intervalIntegral {a b : ℝ} (hab : a < b)
    (f : L2Interval a b) (u : H1Interval a b) :
    ⟪f, valueIntervalL a b u⟫_ℂ = ∫ x in a..b, repFun hab u x * starRingEnd ℂ (f x) :=
  (inner_l2Interval_eq_intervalIntegral hab.le _ _).trans <|
    intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
      ((value_ae_eq_repFun hab u).mono fun _ hx ↦ by rw [hx])

theorem absolutelyContinuousOnInterval_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    AbsolutelyContinuousOnInterval (repFun hab u) a b :=
  (TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab u).absolutelyContinuousOnInterval
    hab.le

theorem ae_hasDerivAt_repFun {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (repFun hab u) (derivIntervalL a b u t) t := by
  filter_upwards
    [(TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab u).ae_hasDerivAt hab.le,
      (ae_restrict_iff' measurableSet_Ioo).mp
        (TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative hab u),
      volume.ae_ne b] with t hder hgrad hneb ht
  rw [derivIntervalL, TauCeti.W12Complex.gradL_apply,
    hgrad ⟨(uIoc_of_le hab.le ▸ ht).1, lt_of_le_of_ne (uIoc_of_le hab.le ▸ ht).2 hneb⟩]
  exact hder ht

/-- Fundamental theorem of calculus on `[a, b]` for `u ∈ H¹(a, b; ℂ)`. -/
theorem integral_derivIntervalL_eq_sub {a b : ℝ} (hab : a < b) (u : H1Interval a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∫ s in x..y, derivIntervalL a b u s = repFun hab u y - repFun hab u x := by
  rw [derivIntervalL, TauCeti.W12Complex.gradL_apply]
  simpa only [repFun, projIcc_of_mem hab.le hx, projIcc_of_mem hab.le hy] using
    TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub hab u ⟨x, hx⟩ ⟨y, hy⟩

private lemma intervalIntegrable_l2_sub {a b x y : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (f : L2Interval a b) : IntervalIntegrable f volume x y :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    ((Lp.memLp f).integrable one_le_two)).mono_set (uIcc_of_le hab.le ▸ uIcc_subset_Icc hx hy)

/-- Weighted sesquilinear integration by parts on `[x, y] ⊆ [a, b]` (`x ≤ y`). -/
theorem integral_mul_derivIntervalL_conj_ibp {a b : ℝ} (hab : a < b) (u v : H1Interval a b)
    {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {θ θ' : ℝ → ℝ} (hθ : ∀ s ∈ Icc x y, HasDerivAt θ (θ' s) s) (hθ' : ContinuousOn θ' (Icc x y)) :
    (∫ s in x..y, (θ s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab v s))) +
      (∫ s in x..y, (θ s : ℂ) * (repFun hab u s * starRingEnd ℂ (derivIntervalL a b v s))) +
      (∫ s in x..y, (θ' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab v s))) =
      (θ y : ℂ) * (repFun hab u y * starRingEnd ℂ (repFun hab v y)) -
        (θ x : ℂ) * (repFun hab u x * starRingEnd ℂ (repFun hab v x)) := by
  have hsub : uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le hxy, uIcc_of_le hab.le]; exact Icc_subset_Icc hx.1 hy.2
  have hsub_oc : uIoc x y ⊆ uIoc a b := fun _ hs ↦ by
    rw [uIoc_of_le hxy] at hs; rw [uIoc_of_le hab.le]
    exact ⟨lt_of_le_of_lt hx.1 hs.1, hs.2.trans hy.2⟩
  have hθ_cont : ContinuousOn θ (uIcc x y) := by
    rw [uIcc_of_le hxy]; exact fun s hs ↦ (hθ s hs).continuousAt.continuousWithinAt
  have hθ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (θ s : ℂ)) x y :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hθ_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable Set.countable_empty
        (fun s hs ↦ hθ s ⟨min_eq_left hxy ▸ hs.1.1.le, max_eq_right hxy ▸ hs.1.2.le⟩)
        (hθ'.intervalIntegrable_of_Icc hxy))
  have hv_ac : AbsolutelyContinuousOnInterval (fun s ↦ starRingEnd ℂ (repFun hab v s)) x y :=
    Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
      ((absolutelyContinuousOnInterval_repFun hab v).mono hsub)
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ (θ s : ℂ) * repFun hab u s) x y :=
    hθ_ac.smul ((absolutelyContinuousOnInterval_repFun hab u).mono hsub)
  have hder_prod : ∀ᵐ s, s ∈ uIoc x y → HasDerivAt (fun t ↦ (θ t : ℂ) * repFun hab u t)
      ((θ' s : ℂ) * repFun hab u s + (θ s : ℂ) * derivIntervalL a b u s) s := by
    filter_upwards [ae_hasDerivAt_repFun hab u] with s hdu hs
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hθ s (Ioc_subset_Icc_self (by rwa [uIoc_of_le hxy] at hs)))).mul (hdu (hsub_oc hs))
  have hder_v : ∀ᵐ s, s ∈ uIoc x y → HasDerivAt (fun t ↦ starRingEnd ℂ (repFun hab v t))
      (starRingEnd ℂ (derivIntervalL a b v s)) s := by
    filter_upwards [ae_hasDerivAt_repFun hab v] with s hdv hs
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hdv (hsub_oc hs))
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hprod_ac hv_ac hder_prod hder_v
  have hint1 : IntervalIntegrable
      (fun s ↦ (θ' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab v s))) volume x y :=
    ((Complex.continuous_ofReal.comp_continuousOn (by rwa [uIcc_of_le hxy])).mul
      ((continuousOn_repFun hab u _).mul hv_ac.continuousOn)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun s ↦ (θ s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab v s))) volume x y :=
    ((intervalIntegrable_l2_sub hab hx hy (derivIntervalL a b u)).mul_continuousOn
      hv_ac.continuousOn).continuousOn_mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont)
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_assoc _ _ _,
    show (∫ s in x..y, ((θ' s : ℂ) * repFun hab u s + (θ s : ℂ) * derivIntervalL a b u s) *
        starRingEnd ℂ (repFun hab v s)) =
      (∫ s in x..y, (θ' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab v s))) +
        ∫ s in x..y, (θ s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab v s)) from
      (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
        (intervalIntegral.integral_add hint1 hint2)] at hibp
  linear_combination hibp

/-- Unweighted sesquilinear integration by parts on `[x, y] ⊆ [a, b]` (`x ≤ y`). -/
theorem integral_derivIntervalL_conj_ibp {a b : ℝ} (hab : a < b) (u v : H1Interval a b)
    {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ s in x..y, derivIntervalL a b u s * starRingEnd ℂ (repFun hab v s)) +
      (∫ s in x..y, repFun hab u s * starRingEnd ℂ (derivIntervalL a b v s)) =
      repFun hab u y * starRingEnd ℂ (repFun hab v y) -
        repFun hab u x * starRingEnd ℂ (repFun hab v x) := by
  simpa using integral_mul_derivIntervalL_conj_ibp hab u v hxy hx hy
    (θ := fun _ ↦ 1) (θ' := fun _ ↦ 0) (fun s _ ↦ hasDerivAt_const s 1) continuousOn_const

/-- Multiplier real-part integration by parts on `[x, y] ⊆ [a, b]` (`x ≤ y`). -/
theorem integral_mul_re_derivIntervalL_conj_ibp {a b : ℝ} (hab : a < b) (u : H1Interval a b)
    {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {h h' : ℝ → ℝ} (hh : ∀ s ∈ Icc x y, HasDerivAt h (h' s) s) (hh' : ContinuousOn h' (Icc x y)) :
    ∫ s in x..y, h s * (2 * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab u s)).re) =
      h y * ‖repFun hab u y‖ ^ 2 - h x * ‖repFun hab u x‖ ^ 2 -
        ∫ s in x..y, h' s * ‖repFun hab u s‖ ^ 2 := by
  have hibp := congrArg Complex.re (integral_mul_derivIntervalL_conj_ibp hab u u hxy hx hy hh hh')
  have hh_c : ContinuousOn (fun s ↦ (h s : ℂ)) (uIcc x y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [uIcc_of_le hxy]; exact fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
  have hv_c : ContinuousOn (fun s ↦ starRingEnd ℂ (repFun hab u s)) (uIcc x y) :=
    (Complex.continuous_conj.comp (continuous_repFun hab u)).continuousOn
  have hint_u := intervalIntegrable_l2_sub hab hx hy (derivIntervalL a b u)
  have hint_v : IntervalIntegrable (fun s ↦ starRingEnd ℂ (derivIntervalL a b u s)) volume x y := by
    rw [intervalIntegrable_iff] at hint_u ⊢
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_u
  have hint1 := (hint_u.mul_continuousOn hv_c).continuousOn_mul hh_c
  have hint2 := (hint_v.continuousOn_mul (continuousOn_repFun hab u _)).continuousOn_mul hh_c
  have hint3 : IntervalIntegrable
      (fun s ↦ (h' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab u s))) volume x y :=
    ((Complex.continuous_ofReal.comp_continuousOn (by rwa [uIcc_of_le hxy])).mul
      ((continuousOn_repFun hab u _).mul hv_c)).intervalIntegrable
  have hre_ii {f : ℝ → ℂ} (hf : IntervalIntegrable f volume x y) :
      IntervalIntegrable (fun s ↦ (f s).re) volume x y := by
    rw [intervalIntegrable_iff] at hf ⊢; exact Complex.reCLM.integrable_comp hf
  have hre_int {f : ℝ → ℂ} (hf : IntervalIntegrable f volume x y) :
      (∫ s in x..y, f s).re = ∫ s in x..y, (f s).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  have hnsq (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hlhs : (∫ s in x..y,
      (((h s : ℂ) * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab u s))).re +
        ((h s : ℂ) * (repFun hab u s * starRingEnd ℂ (derivIntervalL a b u s))).re)) =
      ∫ s in x..y, h s * (2 * (derivIntervalL a b u s * starRingEnd ℂ (repFun hab u s)).re) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hc : repFun hab u s * starRingEnd ℂ (derivIntervalL a b u s) =
        starRingEnd ℂ (derivIntervalL a b u s * starRingEnd ℂ (repFun hab u s)) := by
          simp [mul_comm]
    rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]; ring
  have hrhs3 : (∫ s in x..y, ((h' s : ℂ) * (repFun hab u s * starRingEnd ℂ (repFun hab u s))).re) =
      ∫ s in x..y, h' s * ‖repFun hab u s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [Complex.re_ofReal_mul, hnsq]
  simp only [Complex.add_re, Complex.sub_re] at hibp
  rw [hre_int hint1, hre_int hint2, hre_int hint3,
    ← intervalIntegral.integral_add (hre_ii hint1) (hre_ii hint2), hlhs, hrhs3,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hnsq, hnsq] at hibp; linarith

private def primitiveW1p {a b : ℝ} (hab : a < b) (c : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  have hg_int : IntegrableOn g (Ioo a b) volume := (Lp.memLp g).integrable one_le_two
  let F : ℝ → ℝ := fun t ↦ c + ∫ s in a..t, g s
  have hF_mem : MemLp F 2 (volume.restrict (Ioo a b)) :=
    (continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
        (left_mem_Icc.2 hab.le))).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F g 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := (1 : ℝ))
      c).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))
  TauCeti.W1p.mk (hF_mem.toLp F) g (TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ by
    have hv := hweak.smul_direction v; simp only [smul_eq_mul, mul_one] at hv
    exact (hv.congr_ae hF_mem.coeFn_toLp.symm).congr_ae_deriv
      (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul]))

/-- Construct `u ∈ H¹(a, b; ℂ)` with left trace `c` and weak derivative `g ∈ L²(a, b; ℂ)`. -/
def primitiveH1 {a b : ℝ} (hab : a < b) (c : ℂ) (g : L2Interval a b) : H1Interval a b :=
  TauCeti.W12Complex.mk
    (primitiveW1p hab c.re (Complex.reCLM.compLpL 2 (volume.restrict (Ioo a b)) g))
    (primitiveW1p hab c.im (Complex.imCLM.compLpL 2 (volume.restrict (Ioo a b)) g))

@[simp] theorem derivIntervalL_primitiveH1 {a b : ℝ} (hab : a < b) (c : ℂ) (g : L2Interval a b) :
    derivIntervalL a b (primitiveH1 hab c g) = g := Lp.ext <| by
  filter_upwards [derivIntervalL_ae a b (primitiveH1 hab c g),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g] with _ hd hre him
  rw [hd, primitiveH1, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, primitiveW1p,
    primitiveW1p, TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk, hre, him]
  simp [Complex.re_add_im, mul_comm I]

theorem repFun_primitiveH1 {a b : ℝ} (hab : a < b) (c : ℂ) (g : L2Interval a b)
    {x : ℝ} (hx : x ∈ Icc a b) : repFun hab (primitiveH1 hab c g) x = c + ∫ s in a..x, g s := by
  refine repFun_eq_of_continuousOn_ae_eq hab (primitiveH1 hab c g)
    (continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((Lp.memLp g).integrable one_le_two) (left_mem_Icc.2 hab.le))) ?_ x hx
  have hr_ae : TauCeti.W1p.value (primitiveH1 hab c g).re =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ c.re + ∫ s in a..t,
        (Complex.reCLM.compLpL 2 (volume.restrict (Ioo a b)) g) s := by
    rw [primitiveH1, TauCeti.W12Complex.re_mk, primitiveW1p, TauCeti.W1p.value_mk]
    exact MemLp.coeFn_toLp _
  have hi_ae : TauCeti.W1p.value (primitiveH1 hab c g).im =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ c.im + ∫ s in a..t,
        (Complex.imCLM.compLpL 2 (volume.restrict (Ioo a b)) g) s := by
    rw [primitiveH1, TauCeti.W12Complex.im_mk, primitiveW1p, TauCeti.W1p.value_mk]
    exact MemLp.coeFn_toLp _
  filter_upwards [valueIntervalL_ae a b (primitiveH1 hab c g), hr_ae, hi_ae,
    ae_restrict_mem measurableSet_Ioo] with t hv hr hi ht
  have hint := intervalIntegrable_l2_sub hab (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) g
  rw [hv, hr, hi,
    (intervalIntegral_congr_ae_Ioo ht.1.le (Ioo_subset_Ioo_right ht.2.le)
      (Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g)).trans
      (Complex.reCLM.intervalIntegral_comp_comm hint),
    (intervalIntegral_congr_ae_Ioo ht.1.le (Ioo_subset_Ioo_right ht.2.le)
      (Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) g)).trans
      (Complex.imCLM.intervalIntegral_comp_comm hint)]
  apply Complex.ext <;> simp

theorem evalLeftL_primitiveH1 {a b : ℝ} (hab : a < b) (c : ℂ) (g : L2Interval a b) :
    evalLeftL hab (primitiveH1 hab c g) = c := by
  rw [evalLeftL_apply, repFun_primitiveH1 hab c g (left_mem_Icc.2 hab.le),
    intervalIntegral.integral_same, add_zero]

theorem evalRightL_primitiveH1 {a b : ℝ} (hab : a < b) (c : ℂ) (g : L2Interval a b) :
    evalRightL hab (primitiveH1 hab c g) = c + ∫ s in a..b, g s :=
  repFun_primitiveH1 hab c g (right_mem_Icc.2 hab.le)

/-- Construct `u ∈ H¹(a, b; ℂ)` from a classical `C¹` function `f : ℝ → ℂ` on `[a, b]`. -/
def ofHasDerivAtH1 {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (_hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    H1Interval a b :=
  primitiveH1 hab (f a) ((hf'.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2).toLp f')

theorem repFun_ofHasDerivAtH1 {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : repFun hab (ofHasDerivAtH1 hab hf hf') x = f x := by
  rw [ofHasDerivAtH1, repFun_primitiveH1 hab _ _ hx,
    intervalIntegral_congr_ae_Ioo hx.1 (Ioo_subset_Ioo_right hx.2) (MemLp.coeFn_toLp _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hf s (by rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩))
      ((hf'.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)]; abel

theorem derivIntervalL_ofHasDerivAtH1_ae {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    derivIntervalL a b (ofHasDerivAtH1 hab hf hf') =ᵐ[volume.restrict (Ioo a b)] f' := by
  rw [ofHasDerivAtH1, derivIntervalL_primitiveH1]; exact MemLp.coeFn_toLp _

/-- Left-vanishing complex Sobolev subspace `H¹_L(a, b) = {u ∈ H¹(a, b; ℂ) | u(a) = 0}`. -/
def h1LeftSubmodule {a b : ℝ} (hab : a < b) : Submodule ℂ (H1Interval a b) :=
  LinearMap.ker (evalLeftL hab : H1Interval a b →ₗ[ℂ] ℂ)
/-- Right-vanishing complex Sobolev subspace `H¹_R(a, b) = {u ∈ H¹(a, b; ℂ) | u(b) = 0}`. -/
def h1RightSubmodule {a b : ℝ} (hab : a < b) : Submodule ℂ (H1Interval a b) :=
  LinearMap.ker (evalRightL hab : H1Interval a b →ₗ[ℂ] ℂ)
/-- Homogeneous Dirichlet complex Sobolev subspace `H¹_0(a, b) = H¹_L(a, b) ⊓ H¹_R(a, b)`. -/
def h1ZeroSubmodule {a b : ℝ} (hab : a < b) : Submodule ℂ (H1Interval a b) :=
  h1LeftSubmodule hab ⊓ h1RightSubmodule hab

@[simp] theorem mem_h1LeftSubmodule_iff {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    u ∈ h1LeftSubmodule hab ↔ evalLeftL hab u = 0 := Iff.rfl
@[simp] theorem mem_h1RightSubmodule_iff {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    u ∈ h1RightSubmodule hab ↔ evalRightL hab u = 0 := Iff.rfl
@[simp] theorem mem_h1ZeroSubmodule_iff {a b : ℝ} (hab : a < b) (u : H1Interval a b) :
    u ∈ h1ZeroSubmodule hab ↔ evalLeftL hab u = 0 ∧ evalRightL hab u = 0 := Iff.rfl

theorem isClosed_h1LeftSubmodule {a b : ℝ} (hab : a < b) :
    IsClosed (h1LeftSubmodule hab : Set (H1Interval a b)) := (evalLeftL hab).isClosed_ker
theorem isClosed_h1RightSubmodule {a b : ℝ} (hab : a < b) :
    IsClosed (h1RightSubmodule hab : Set (H1Interval a b)) := (evalRightL hab).isClosed_ker
theorem isClosed_h1ZeroSubmodule {a b : ℝ} (hab : a < b) :
    IsClosed (h1ZeroSubmodule hab : Set (H1Interval a b)) :=
  (isClosed_h1LeftSubmodule hab).inter (isClosed_h1RightSubmodule hab)

instance instCompleteSpaceH1LeftSubmodule {a b : ℝ} (hab : a < b) :
    CompleteSpace ↥(h1LeftSubmodule hab) := (isClosed_h1LeftSubmodule hab).completeSpace_coe
instance instCompleteSpaceH1RightSubmodule {a b : ℝ} (hab : a < b) :
    CompleteSpace ↥(h1RightSubmodule hab) := (isClosed_h1RightSubmodule hab).completeSpace_coe
instance instCompleteSpaceH1ZeroSubmodule {a b : ℝ} (hab : a < b) :
    CompleteSpace ↥(h1ZeroSubmodule hab) := (isClosed_h1ZeroSubmodule hab).completeSpace_coe

theorem mem_h1ZeroSubmodule_iff_mem_w12ZeroSubmodule {a b : ℝ} (hab : a < b)
    (u : H1Interval a b) :
    u ∈ h1ZeroSubmodule hab ↔ u ∈ TauCeti.w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ := by
  rw [TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL hab,
    TauCeti.W12Complex.intervalTraceL_apply, Prod.ext_iff, mem_h1ZeroSubmodule_iff,
    evalLeftL_apply, evalRightL_apply]
  simp [repFun]

/-- Continuous `ℂ`-linear restriction `H¹(a, b; ℂ) →L[ℂ] H¹(c, d; ℂ)` for `(c, d) ⊆ (a, b)`. -/
def restrictH1 {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b) : H1Interval a b →L[ℂ] H1Interval c d :=
  (TauCeti.W1p.restrictL (mu := volume) (U := ⟨Ioo c d, isOpen_Ioo⟩) (p := 2) hsub).complexifyL2

theorem value_restrictH1_ae {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b) (u : H1Interval a b) :
    valueIntervalL c d (restrictH1 hsub u) =ᵐ[volume.restrict (Ioo c d)]
      valueIntervalL a b u := by
  let U : Opens ℝ := ⟨Ioo c d, isOpen_Ioo⟩
  let Omega : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hU : U ≤ Omega := hsub
  have hre : (restrictH1 hsub u).re =
      TauCeti.W1p.restrictL (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.re := by
    rw [TauCeti.W12Complex.re_def, restrictH1, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ← TauCeti.W12Complex.re_def]
  have him : (restrictH1 hsub u).im =
      TauCeti.W1p.restrictL (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.im := by
    rw [TauCeti.W12Complex.im_def, restrictH1, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im, ← TauCeti.W12Complex.im_def]
  filter_upwards [valueIntervalL_ae c d (restrictH1 hsub u),
    TauCeti.W1p.value_restrictL_ae (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.re,
    TauCeti.W1p.value_restrictL_ae (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.im,
    ae_restrict_of_ae_restrict_of_subset hsub (valueIntervalL_ae a b u)] with _ hv1 hr hi hv2
  rw [hv1, hre, him, hr, hi, hv2]

theorem deriv_restrictH1_ae {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b) (u : H1Interval a b) :
    derivIntervalL c d (restrictH1 hsub u) =ᵐ[volume.restrict (Ioo c d)]
      derivIntervalL a b u := by
  let U : Opens ℝ := ⟨Ioo c d, isOpen_Ioo⟩
  let Omega : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hU : U ≤ Omega := hsub
  have hre : (restrictH1 hsub u).re =
      TauCeti.W1p.restrictL (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.re := by
    rw [TauCeti.W12Complex.re_def, restrictH1, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ← TauCeti.W12Complex.re_def]
  have him : (restrictH1 hsub u).im =
      TauCeti.W1p.restrictL (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.im := by
    rw [TauCeti.W12Complex.im_def, restrictH1, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im, ← TauCeti.W12Complex.im_def]
  filter_upwards [derivIntervalL_ae c d (restrictH1 hsub u),
    TauCeti.W1p.gradient_restrictL_ae (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.re,
    TauCeti.W1p.gradient_restrictL_ae (mu := volume) (U := U) (Omega := Omega) (p := 2) hU u.im,
    ae_restrict_of_ae_restrict_of_subset hsub (derivIntervalL_ae a b u)] with _ hd1 hr hi hd2
  rw [hd1, hre, him, hr, hi, hd2]

theorem repFun_restrictH1 {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b)
    (u : H1Interval a b) {x : ℝ} (hx : x ∈ Icc c d) :
    repFun hcd (restrictH1 (Ioo_subset_Ioo hac hdb) u) x = repFun hab u x := by
  have heq : restrictH1 (Ioo_subset_Ioo hac hdb) u =
      TauCeti.W12Complex.restrictIntervalL hac hdb u := by
    apply valueIntervalL_injective c d; apply Lp.ext
    exact (value_restrictH1_ae (Ioo_subset_Ioo hac hdb) u).trans
      (TauCeti.W12Complex.value_restrictIntervalL_ae hac hdb u).symm
  rw [heq, repFun, projIcc_of_mem hcd.le hx,
    TauCeti.W12Complex.intervalRepresentative_restrictIntervalL hab hac hcd hdb u ⟨x, hx⟩,
    repFun, projIcc_of_mem hab.le (Icc_subset_Icc hac hdb hx)]

/-- Left-subinterval restriction `H¹_0(a, b) →L[ℂ] H¹_L(a, c)` for `a < c < b`. -/
def restrictLeftH1 {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ↥(h1ZeroSubmodule (hac.trans hcb)) →L[ℂ] ↥(h1LeftSubmodule hac) :=
  ((restrictH1 (Ioo_subset_Ioo le_rfl hcb.le)).comp
    (h1ZeroSubmodule (hac.trans hcb)).subtypeL).codRestrict (h1LeftSubmodule hac) fun Φ ↦ by
      rw [mem_h1LeftSubmodule_iff, evalLeftL_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply,
        repFun_restrictH1 (hac.trans hcb) hac le_rfl hcb.le Φ.1 (left_mem_Icc.2 hac.le)]
      exact ((mem_h1ZeroSubmodule_iff (hac.trans hcb) Φ.1).mp Φ.2).1

/-- Right-subinterval restriction `H¹_0(a, b) →L[ℂ] H¹_R(c, b)` for `a < c < b`. -/
def restrictRightH1 {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ↥(h1ZeroSubmodule (hac.trans hcb)) →L[ℂ] ↥(h1RightSubmodule hcb) :=
  ((restrictH1 (Ioo_subset_Ioo hac.le le_rfl)).comp
    (h1ZeroSubmodule (hac.trans hcb)).subtypeL).codRestrict (h1RightSubmodule hcb) fun Φ ↦ by
      rw [mem_h1RightSubmodule_iff, evalRightL_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply,
        repFun_restrictH1 (hac.trans hcb) hcb hac.le le_rfl Φ.1 (right_mem_Icc.2 hcb.le)]
      exact ((mem_h1ZeroSubmodule_iff (hac.trans hcb) Φ.1).mp Φ.2).2

theorem evalRightL_restrictLeftH1 {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (Φ : ↥(h1ZeroSubmodule (hac.trans hcb))) :
    evalRightL hac (restrictLeftH1 hac hcb Φ).1 = evalAtL (hac.trans hcb) c Φ.1 :=
  repFun_restrictH1 (hac.trans hcb) hac le_rfl hcb.le Φ.1 (right_mem_Icc.2 hac.le)
theorem evalLeftL_restrictRightH1 {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (Φ : ↥(h1ZeroSubmodule (hac.trans hcb))) :
    evalLeftL hcb (restrictRightH1 hac hcb Φ).1 = evalAtL (hac.trans hcb) c Φ.1 :=
  repFun_restrictH1 (hac.trans hcb) hcb hac.le le_rfl Φ.1 (left_mem_Icc.2 hcb.le)

private lemma glueH1Zero_spec {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    ∃ Φ : ↥(h1ZeroSubmodule (hac.trans hcb)),
      restrictLeftH1 hac hcb Φ = u ∧ restrictRightH1 hac hcb Φ = φ := by
  have hab := hac.trans hcb
  have hmatch : TauCeti.W12Complex.intervalRepresentative hac u.1 ⟨c, right_mem_Icc.2 hac.le⟩ =
      TauCeti.W12Complex.intervalRepresentative hcb φ.1 ⟨c, left_mem_Icc.2 hcb.le⟩ := by
    simpa only [evalRightL_apply, evalLeftL_apply, repFun,
      projIcc_of_mem hac.le (right_mem_Icc.2 hac.le),
      projIcc_of_mem hcb.le (left_mem_Icc.2 hcb.le)] using htr
  obtain ⟨w, hwL, hwR, -, -⟩ := TauCeti.W12Complex.exists_of_piecewise hac hcb u.1 φ.1 hmatch
  have hw_mem : w ∈ h1ZeroSubmodule hab := by
    rw [mem_h1ZeroSubmodule_iff, evalLeftL_apply, evalRightL_apply,
      ← repFun_restrictH1 hab hac le_rfl hcb.le w (left_mem_Icc.2 hac.le),
      ← repFun_restrictH1 hab hcb hac.le le_rfl w (right_mem_Icc.2 hcb.le),
      repFun_eq_of_continuousOn_ae_eq hac _ (continuousOn_repFun hac u.1 _)
        ((value_restrictH1_ae (Ioo_subset_Ioo le_rfl hcb.le) w).trans
          (hwL.trans (value_ae_eq_repFun hac u.1))) a (left_mem_Icc.2 hac.le),
      repFun_eq_of_continuousOn_ae_eq hcb _ (continuousOn_repFun hcb φ.1 _)
        ((value_restrictH1_ae (Ioo_subset_Ioo hac.le le_rfl) w).trans
          (hwR.trans (value_ae_eq_repFun hcb φ.1))) b (right_mem_Icc.2 hcb.le)]
    exact ⟨(mem_h1LeftSubmodule_iff hac u.1).mp u.2, (mem_h1RightSubmodule_iff hcb φ.1).mp φ.2⟩
  refine ⟨⟨w, hw_mem⟩, ?_, ?_⟩
  · ext1; apply valueIntervalL_injective a c; apply Lp.ext
    exact (value_restrictH1_ae (Ioo_subset_Ioo le_rfl hcb.le) w).trans hwL
  · ext1; apply valueIntervalL_injective c b; apply Lp.ext
    exact (value_restrictH1_ae (Ioo_subset_Ioo hac.le le_rfl) w).trans hwR

/-- Transmission gluing of `u ∈ H¹_L(a, c)` and `φ ∈ H¹_R(c, b)` with `u(c) = φ(c)`. -/
def glueH1Zero {a c b : ℝ} (hac : a < c) (hcb : c < b) (u : ↥(h1LeftSubmodule hac))
    (φ : ↥(h1RightSubmodule hcb)) (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    ↥(h1ZeroSubmodule (hac.trans hcb)) :=
  (glueH1Zero_spec hac hcb u φ htr).choose

@[simp] theorem restrictLeftH1_glueH1Zero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    restrictLeftH1 hac hcb (glueH1Zero hac hcb u φ htr) = u :=
  (glueH1Zero_spec hac hcb u φ htr).choose_spec.1

@[simp] theorem restrictRightH1_glueH1Zero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    restrictRightH1 hac hcb (glueH1Zero hac hcb u φ htr) = φ :=
  (glueH1Zero_spec hac hcb u φ htr).choose_spec.2

theorem norm_deriv_glueH1Zero_sq {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    ‖derivIntervalL a b (glueH1Zero hac hcb u φ htr).1‖ ^ 2 =
      ‖derivIntervalL a c u.1‖ ^ 2 + ‖derivIntervalL c b φ.1‖ ^ 2 := by
  let G := glueH1Zero hac hcb u φ htr; have hab := hac.trans hcb
  have hint : IntervalIntegrable (fun x ↦ ‖derivIntervalL a b G.1 x‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (Lp.memLp (derivIntervalL a b G.1)).norm.integrable_sq
  have hGL := congrArg Subtype.val (restrictLeftH1_glueH1Zero hac hcb u φ htr)
  have hGR := congrArg Subtype.val (restrictRightH1_glueH1Zero hac hcb u φ htr)
  rw [norm_l2Interval_sq_eq_intervalIntegral hab.le, norm_l2Interval_sq_eq_intervalIntegral hac.le,
    norm_l2Interval_sq_eq_intervalIntegral hcb.le,
      ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_of_le hac.le ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc le_rfl hcb.le))
      (hint.mono_set (uIcc_of_le hcb.le ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc hac.le le_rfl))]
  have hL_ae : (fun x ↦ ‖derivIntervalL a b G.1 x‖ ^ 2) =ᵐ[volume.restrict (Ioo a c)]
      fun x ↦ ‖derivIntervalL a c (restrictLeftH1 hac hcb G).1 x‖ ^ 2 :=
    (deriv_restrictH1_ae (Ioo_subset_Ioo le_rfl hcb.le) G.1).symm.mono fun _ hx ↦
      congrArg (‖·‖ ^ 2) hx
  have hR_ae : (fun x ↦ ‖derivIntervalL a b G.1 x‖ ^ 2) =ᵐ[volume.restrict (Ioo c b)]
      fun x ↦ ‖derivIntervalL c b (restrictRightH1 hac hcb G).1 x‖ ^ 2 :=
    (deriv_restrictH1_ae (Ioo_subset_Ioo hac.le le_rfl) G.1).symm.mono fun _ hx ↦
      congrArg (‖·‖ ^ 2) hx
  exact congrArg₂ (· + ·)
    ((intervalIntegral_congr_ae_Ioo hac.le Subset.rfl hL_ae).trans (by rw [hGL]))
    ((intervalIntegral_congr_ae_Ioo hcb.le Subset.rfl hR_ae).trans (by rw [hGR]))

theorem norm_value_glueH1Zero_sq {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    ‖valueIntervalL a b (glueH1Zero hac hcb u φ htr).1‖ ^ 2 =
      ‖valueIntervalL a c u.1‖ ^ 2 + ‖valueIntervalL c b φ.1‖ ^ 2 := by
  let G := glueH1Zero hac hcb u φ htr; have hab := hac.trans hcb
  have hint : IntervalIntegrable (fun x ↦ ‖repFun hab G.1 x‖ ^ 2) volume a b :=
    ((continuous_repFun hab G.1).norm.pow 2).intervalIntegrable a b
  have hGL := congrArg Subtype.val (restrictLeftH1_glueH1Zero hac hcb u φ htr)
  have hGR := congrArg Subtype.val (restrictRightH1_glueH1Zero hac hcb u φ htr)
  rw [norm_valueIntervalL_sq_eq_intervalIntegral_repFun hab,
    norm_valueIntervalL_sq_eq_intervalIntegral_repFun hac,
    norm_valueIntervalL_sq_eq_intervalIntegral_repFun hcb,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_of_le hac.le ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc le_rfl hcb.le))
      (hint.mono_set (uIcc_of_le hcb.le ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc hac.le le_rfl))]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [← repFun_restrictH1 hab hac le_rfl hcb.le G.1 (by rwa [uIcc_of_le hac.le] at hx)]
      exact congrArg (fun w ↦ ‖repFun hac w x‖ ^ 2) hGL)
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [← repFun_restrictH1 hab hcb hac.le le_rfl G.1 (by rwa [uIcc_of_le hcb.le] at hx)]
      exact congrArg (fun w ↦ ‖repFun hcb w x‖ ^ 2) hGR)

theorem norm_glueH1Zero_sq {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1LeftSubmodule hac)) (φ : ↥(h1RightSubmodule hcb))
    (htr : evalRightL hac u.1 = evalLeftL hcb φ.1) :
    ‖(glueH1Zero hac hcb u φ htr : H1Interval a b)‖ ^ 2 = ‖u.1‖ ^ 2 + ‖φ.1‖ ^ 2 := by
  rw [norm_h1Interval_sq_eq a b, norm_h1Interval_sq_eq a c, norm_h1Interval_sq_eq c b,
    norm_value_glueH1Zero_sq hac hcb u φ htr, norm_deriv_glueH1Zero_sq hac hcb u φ htr]; ring

theorem glueH1Zero_restrict {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (Φ : ↥(h1ZeroSubmodule (hac.trans hcb))) :
    glueH1Zero hac hcb (restrictLeftH1 hac hcb Φ) (restrictRightH1 hac hcb Φ)
      ((evalRightL_restrictLeftH1 hac hcb Φ).trans (evalLeftL_restrictRightH1 hac hcb Φ).symm) =
      Φ := by
  ext1; apply valueIntervalL_injective a b; apply Lp.ext
  let htr := (evalRightL_restrictLeftH1 hac hcb Φ).trans (evalLeftL_restrictRightH1 hac hcb Φ).symm
  let G := glueH1Zero hac hcb (restrictLeftH1 hac hcb Φ) (restrictRightH1 hac hcb Φ) htr
  have hab := hac.trans hcb
  have hL := congrArg Subtype.val
    (restrictLeftH1_glueH1Zero hac hcb (restrictLeftH1 hac hcb Φ) (restrictRightH1 hac hcb Φ) htr)
  have hR := congrArg Subtype.val
    (restrictRightH1_glueH1Zero hac hcb (restrictLeftH1 hac hcb Φ) (restrictRightH1 hac hcb Φ) htr)
  filter_upwards [value_ae_eq_repFun hab G.1, value_ae_eq_repFun hab Φ.1,
    ae_restrict_mem measurableSet_Ioo, ae_mono Measure.restrict_le_self (volume.ae_ne c)]
    with x h1 h2 hxI hxc_ne
  rw [h1, h2]
  rcases lt_or_gt_of_ne hxc_ne with hxc | hcx
  · rw [← repFun_restrictH1 hab hac le_rfl hcb.le G.1 ⟨hxI.1.le, hxc.le⟩,
      ← repFun_restrictH1 hab hac le_rfl hcb.le Φ.1 ⟨hxI.1.le, hxc.le⟩]
    exact congrArg (fun w ↦ repFun hac w x) hL
  · rw [← repFun_restrictH1 hab hcb hac.le le_rfl G.1 ⟨hcx.le, hxI.2.le⟩,
      ← repFun_restrictH1 hab hcb hac.le le_rfl Φ.1 ⟨hcx.le, hxI.2.le⟩]
    exact congrArg (fun w ↦ repFun hcb w x) hR

private lemma glueH1Zero_unique {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (Φ : ↥(h1ZeroSubmodule (hac.trans hcb))) (u : ↥(h1LeftSubmodule hac))
    (φ : ↥(h1RightSubmodule hcb)) (htr : evalRightL hac u.1 = evalLeftL hcb φ.1)
    (hL : restrictLeftH1 hac hcb Φ = u) (hR : restrictRightH1 hac hcb Φ = φ) :
    Φ = glueH1Zero hac hcb u φ htr := by
  have h := glueH1Zero_restrict hac hcb Φ; subst hL hR; exact h.symm

/-- Isometric zero-extension `H¹_0(a, c) →L[ℂ] H¹_0(a, b)` for `a < c < b`. -/
def extendLeftZero {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ↥(h1ZeroSubmodule hac) →L[ℂ] ↥(h1ZeroSubmodule (hac.trans hcb)) :=
  let toL (u : ↥(h1ZeroSubmodule hac)) : ↥(h1LeftSubmodule hac) :=
    ⟨u.1, (mem_h1LeftSubmodule_iff hac u.1).mpr ((mem_h1ZeroSubmodule_iff hac u.1).mp u.2).1⟩
  have htr0 (u : ↥(h1ZeroSubmodule hac)) : evalRightL hac (toL u).1 = evalLeftL hcb (0 : _) := by
    rw [map_zero]; exact ((mem_h1ZeroSubmodule_iff hac u.1).mp u.2).2
  LinearMap.mkContinuous
    { toFun := fun u ↦ glueH1Zero hac hcb (toL u) 0 (htr0 u)
      map_add' := fun u v ↦ (glueH1Zero_unique hac hcb
        (glueH1Zero hac hcb (toL u) 0 (htr0 u) + glueH1Zero hac hcb (toL v) 0 (htr0 v))
        (toL (u + v)) 0 (htr0 (u + v)) (by simp [toL]) (by simp)).symm
      map_smul' := fun c u ↦ (glueH1Zero_unique hac hcb
        (c • glueH1Zero hac hcb (toL u) 0 (htr0 u))
        (toL (c • u)) 0 (htr0 (c • u)) (by simp [toL]) (by simp)).symm }
    1 fun u ↦ by
      have hsq := norm_glueH1Zero_sq hac hcb (toL u) 0 (htr0 u)
      simp only [Submodule.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at hsq
      change ‖(glueH1Zero hac hcb (toL u) 0 (htr0 u) : H1Interval a b)‖ ≤ 1 * ‖u.1‖
      nlinarith [norm_nonneg (glueH1Zero hac hcb (toL u) 0 (htr0 u) : H1Interval a b),
        norm_nonneg u.1]

/-- Isometric zero-extension `H¹_0(c, b) →L[ℂ] H¹_0(a, b)` for `a < c < b`. -/
def extendRightZero {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ↥(h1ZeroSubmodule hcb) →L[ℂ] ↥(h1ZeroSubmodule (hac.trans hcb)) :=
  let toR (φ : ↥(h1ZeroSubmodule hcb)) : ↥(h1RightSubmodule hcb) :=
    ⟨φ.1, (mem_h1RightSubmodule_iff hcb φ.1).mpr ((mem_h1ZeroSubmodule_iff hcb φ.1).mp φ.2).2⟩
  have htr0 (φ : ↥(h1ZeroSubmodule hcb)) : evalRightL hac (0 : _) = evalLeftL hcb (toR φ).1 := by
    rw [map_zero]; exact ((mem_h1ZeroSubmodule_iff hcb φ.1).mp φ.2).1.symm
  LinearMap.mkContinuous
    { toFun := fun φ ↦ glueH1Zero hac hcb 0 (toR φ) (htr0 φ)
      map_add' := fun φ ψ ↦ (glueH1Zero_unique hac hcb
        (glueH1Zero hac hcb 0 (toR φ) (htr0 φ) + glueH1Zero hac hcb 0 (toR ψ) (htr0 ψ))
        0 (toR (φ + ψ)) (htr0 (φ + ψ)) (by simp) (by simp [toR])).symm
      map_smul' := fun c φ ↦ (glueH1Zero_unique hac hcb
        (c • glueH1Zero hac hcb 0 (toR φ) (htr0 φ))
        0 (toR (c • φ)) (htr0 (c • φ)) (by simp) (by simp [toR])).symm }
    1 fun φ ↦ by
      have hsq := norm_glueH1Zero_sq hac hcb 0 (toR φ) (htr0 φ)
      simp only [Submodule.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at hsq
      change ‖(glueH1Zero hac hcb 0 (toR φ) (htr0 φ) : H1Interval a b)‖ ≤ 1 * ‖φ.1‖
      nlinarith [norm_nonneg (glueH1Zero hac hcb 0 (toR φ) (htr0 φ) : H1Interval a b),
        norm_nonneg φ.1]

@[simp] theorem restrictLeftH1_extendLeftZero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1ZeroSubmodule hac)) : (restrictLeftH1 hac hcb (extendLeftZero hac hcb u)).1 = u.1 := by
  dsimp [extendLeftZero]; exact congrArg Subtype.val (restrictLeftH1_glueH1Zero hac hcb _ _ _)
@[simp] theorem restrictRightH1_extendLeftZero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (u : ↥(h1ZeroSubmodule hac)) : restrictRightH1 hac hcb (extendLeftZero hac hcb u) = 0 := by
  dsimp [extendLeftZero]; exact restrictRightH1_glueH1Zero hac hcb _ _ _
@[simp] theorem restrictLeftH1_extendRightZero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (φ : ↥(h1ZeroSubmodule hcb)) : restrictLeftH1 hac hcb (extendRightZero hac hcb φ) = 0 := by
  dsimp [extendRightZero]; exact restrictLeftH1_glueH1Zero hac hcb _ _ _
@[simp] theorem restrictRightH1_extendRightZero {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (φ : ↥(h1ZeroSubmodule hcb)) :
    (restrictRightH1 hac hcb (extendRightZero hac hcb φ)).1 = φ.1 := by
  dsimp [extendRightZero]; exact congrArg Subtype.val (restrictRightH1_glueH1Zero hac hcb _ _ _)

theorem exists_h1ZeroSubmodule_evalAtL_eq_one {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ∃ Φ : ↥(h1ZeroSubmodule (hac.trans hcb)), evalAtL (hac.trans hcb) c Φ.1 = 1 := by
  let c₁ : ℂ := ((c - a : ℝ) : ℂ)⁻¹; let c₂ : ℂ := -((b - c : ℝ) : ℂ)⁻¹
  let uL : H1Interval a c := primitiveH1 hac 0 (Lp.const 2 (volume.restrict (Ioo a c)) c₁)
  let φR : H1Interval c b := primitiveH1 hcb 1 (Lp.const 2 (volume.restrict (Ioo c b)) c₂)
  have huL_c : evalRightL hac uL = 1 := by
    rw [evalRightL_primitiveH1, zero_add, intervalIntegral_congr_ae_Ioo hac.le Subset.rfl
      (Lp.coeFn_const 2 (volume.restrict (Ioo a c)) c₁)]
    simp only [Function.const_apply, intervalIntegral.integral_const, Complex.real_smul, c₁]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hac.ne'))
  have hφR_mem : φR ∈ h1RightSubmodule hcb := by
    rw [mem_h1RightSubmodule_iff, evalRightL_primitiveH1,
      intervalIntegral_congr_ae_Ioo hcb.le Subset.rfl
        (Lp.coeFn_const 2 (volume.restrict (Ioo c b)) c₂)]
    simp only [Function.const_apply, intervalIntegral.integral_const, Complex.real_smul, c₂,
      mul_neg]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcb.ne')), add_neg_cancel]
  refine ⟨glueH1Zero hac hcb ⟨uL, evalLeftL_primitiveH1 hac _ _⟩ ⟨φR, hφR_mem⟩
    (by rw [huL_c, evalLeftL_primitiveH1]), ?_⟩
  rw [← evalRightL_restrictLeftH1 hac hcb, restrictLeftH1_glueH1Zero]; exact huL_c

/-- Sharp Poincaré constant `C₀ = L₀² / π²` on `H¹_0(0, L₀)`. -/
@[expose] def poincareConstZero (L₀ : ℝ) : ℝ := L₀ ^ 2 / Real.pi ^ 2
/-- Sharp one-sided Poincaré constant `C_L = 4 L₀² / π²` on `H¹_L(0, L₀)`. -/
@[expose] def poincareConstLeft (L₀ : ℝ) : ℝ := 4 * L₀ ^ 2 / Real.pi ^ 2
theorem poincareConstZero_def (L₀ : ℝ) : poincareConstZero L₀ = L₀ ^ 2 / Real.pi ^ 2 := by rfl
theorem poincareConstLeft_def (L₀ : ℝ) : poincareConstLeft L₀ = 4 * L₀ ^ 2 / Real.pi ^ 2 := by rfl

private def reverseH1 {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hlen : d - c = b - a)
    (u : H1Interval a b) : H1Interval c d :=
  have hpre : (fun t : ℝ ↦ a + d - t) ⁻¹' Ioo a b = Ioo c d := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  have hm : MemLp (fun t ↦ derivIntervalL a b u (a + d - t)) 2 (volume.restrict (Ioo c d)) := by
    rw [← hpre]; exact (Lp.memLp (derivIntervalL a b u)).comp_measurePreserving
      ((Measure.measurePreserving_sub_left volume (a + d)).restrict_preimage measurableSet_Ioo)
  primitiveH1 hcd (evalRightL hab u) (hm.neg.toLp (fun t ↦ -derivIntervalL a b u (a + d - t)))

private lemma repFun_reverseH1 {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hlen : d - c = b - a)
    (u : H1Interval a b) {x : ℝ} (hx : x ∈ Icc c d) :
    repFun hcd (reverseH1 hab hcd hlen u) x = repFun hab u (a + d - x) := by
  dsimp [reverseH1]
  rw [repFun_primitiveH1 hcd _ _ hx, evalRightL_apply,
    intervalIntegral_congr_ae_Ioo hx.1 (Ioo_subset_Ioo_right hx.2) (MemLp.coeFn_toLp _),
    intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun r ↦ derivIntervalL a b u r) (a + d),
    intervalIntegral.integral_symm, show a + d - c = b by linarith,
    integral_derivIntervalL_eq_sub hab u (right_mem_Icc.2 hab.le)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩]; ring

private lemma norm_value_reverseH1_sq {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hlen : d - c = b - a) (u : H1Interval a b) :
    ‖valueIntervalL c d (reverseH1 hab hcd hlen u)‖ ^ 2 = ‖valueIntervalL a b u‖ ^ 2 := by
  rw [norm_valueIntervalL_sq_eq_intervalIntegral_repFun hcd,
    norm_valueIntervalL_sq_eq_intervalIntegral_repFun hab,
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [repFun_reverseH1 hab hcd hlen u (by rwa [uIcc_of_le hcd.le] at hx)],
    intervalIntegral.integral_comp_sub_left (fun r ↦ ‖repFun hab u r‖ ^ 2) (a + d),
    show a + d - d = a by ring, show a + d - c = b by linarith]

private lemma norm_deriv_reverseH1_sq {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hlen : d - c = b - a) (u : H1Interval a b) :
    ‖derivIntervalL c d (reverseH1 hab hcd hlen u)‖ ^ 2 = ‖derivIntervalL a b u‖ ^ 2 := by
  dsimp [reverseH1]
  rw [derivIntervalL_primitiveH1, norm_l2Interval_sq_eq_intervalIntegral hcd.le,
    norm_l2Interval_sq_eq_intervalIntegral hab.le,
    intervalIntegral_congr_ae_Ioo hcd.le Subset.rfl
      ((MemLp.coeFn_toLp _).mono fun _ hx ↦ by rw [hx, norm_neg]),
    intervalIntegral.integral_comp_sub_left (fun r ↦ ‖derivIntervalL a b u r‖ ^ 2) (a + d),
    show a + d - d = a by ring, show a + d - c = b by linarith]

/-- Sharp Poincaré inequality on `H¹_0(a, b)` via `TauCeti.W1p.integral_value_sq_le_wirtinger`. -/
theorem poincare_h1Zero {a b : ℝ} (hab : a < b) (u : ↥(h1ZeroSubmodule hab)) :
    ‖valueIntervalL a b u.1‖ ^ 2 ≤ ((b - a) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL a b u.1‖ ^ 2 := by
  have htr : TauCeti.W12Complex.intervalTraceL hab u.1 = 0 :=
    (TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL hab u.1).mp
      ((mem_h1ZeroSubmodule_iff_mem_w12ZeroSubmodule hab u.1).mp u.2)
  have hpart (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (hv : TauCeti.W1p.intervalTraceL hab v = (0, 0)) :
      ‖TauCeti.W1p.value v‖ ^ 2 ≤ ((b - a) ^ 2 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    have hw := TauCeti.W1p.integral_value_sq_le_wirtinger hab v hv
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value v),
      ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient v)]
    change (∫ x in Ioo a b, ‖TauCeti.W1p.value v x‖ ^ 2) ≤
      ((b - a) ^ 2 / Real.pi ^ 2) * ∫ x in Ioo a b, ‖TauCeti.W1p.gradient v x‖ ^ 2
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
    simpa only [Real.norm_eq_abs, sq_abs, div_pow] using hw
  have htr_re : TauCeti.W1p.intervalTraceL hab u.1.re = (0, 0) := by
    simp only [TauCeti.W1p.intervalTraceL_apply,
      ← TauCeti.W12Complex.re_intervalRepresentative_apply]
    have h1 : (TauCeti.W12Complex.intervalTraceL hab u.1).1 = 0 := congrArg Prod.fst htr
    have h2 : (TauCeti.W12Complex.intervalTraceL hab u.1).2 = 0 := congrArg Prod.snd htr
    rw [TauCeti.W12Complex.intervalTraceL_apply] at h1 h2
    exact Prod.ext (congrArg Complex.re h1) (congrArg Complex.re h2)
  have htr_im : TauCeti.W1p.intervalTraceL hab u.1.im = (0, 0) := by
    simp only [TauCeti.W1p.intervalTraceL_apply,
      ← TauCeti.W12Complex.im_intervalRepresentative_apply]
    have h1 : (TauCeti.W12Complex.intervalTraceL hab u.1).1 = 0 := congrArg Prod.fst htr
    have h2 : (TauCeti.W12Complex.intervalTraceL hab u.1).2 = 0 := congrArg Prod.snd htr
    rw [TauCeti.W12Complex.intervalTraceL_apply] at h1 h2
    exact Prod.ext (congrArg Complex.im h1) (congrArg Complex.im h2)
  rw [valueIntervalL, TauCeti.W12Complex.valueL_apply,
    derivIntervalL, TauCeti.W12Complex.gradL_apply,
    TauCeti.W12Complex.norm_value_sq_eq u.1, TauCeti.W12Complex.norm_grad_sq_eq u.1]
  linarith [hpart u.1.re htr_re, hpart u.1.im htr_im]

/-- Sharp Poincaré inequality on `H¹_L(a, b)` via even reflection across `b`. -/
theorem poincare_h1Left {a b : ℝ} (hab : a < b) (u : ↥(h1LeftSubmodule hab)) :
    ‖valueIntervalL a b u.1‖ ^ 2 ≤
      (4 * (b - a) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL a b u.1‖ ^ 2 := by
  let b' : ℝ := 2 * b - a
  have hbb' : b < b' := by dsimp [b']; linarith
  have hlen : b' - b = b - a := by dsimp [b']; ring
  let φ : H1Interval b b' := reverseH1 hab hbb' hlen u.1
  have hφ_mem : φ ∈ h1RightSubmodule hbb' := by
    rw [mem_h1RightSubmodule_iff, evalRightL_apply,
      repFun_reverseH1 hab hbb' hlen u.1 (right_mem_Icc.2 hbb'.le), add_sub_cancel_right]
    exact (mem_h1LeftSubmodule_iff hab u.1).mp u.2
  have htr : evalRightL hab u.1 = evalLeftL hbb' φ := by
    rw [evalRightL_apply, evalLeftL_apply,
      repFun_reverseH1 hab hbb' hlen u.1 (left_mem_Icc.2 hbb'.le),
      show a + b' - b = b by dsimp [b']; ring]
  have hpoinc := poincare_h1Zero (hab.trans hbb') (glueH1Zero hab hbb' u ⟨φ, hφ_mem⟩ htr)
  rw [norm_value_glueH1Zero_sq, norm_deriv_glueH1Zero_sq, norm_value_reverseH1_sq,
    norm_deriv_reverseH1_sq, show (b' - a) ^ 2 = 4 * (b - a) ^ 2 by dsimp [b']; ring] at hpoinc
  linarith

/-- Sharp Poincaré inequality on `H¹_R(a, b)` via reflection onto `H¹_L(a, b)`. -/
theorem poincare_h1Right {a b : ℝ} (hab : a < b) (u : ↥(h1RightSubmodule hab)) :
    ‖valueIntervalL a b u.1‖ ^ 2 ≤
      (4 * (b - a) ^ 2 / Real.pi ^ 2) * ‖derivIntervalL a b u.1‖ ^ 2 := by
  let v : H1Interval a b := reverseH1 hab hab rfl u.1
  have hv_mem : v ∈ h1LeftSubmodule hab := by
    rw [mem_h1LeftSubmodule_iff, evalLeftL_apply,
      repFun_reverseH1 hab hab rfl u.1 (left_mem_Icc.2 hab.le), add_sub_cancel_left]
    exact (mem_h1RightSubmodule_iff hab u.1).mp u.2
  have hp := poincare_h1Left hab ⟨v, hv_mem⟩
  rwa [norm_value_reverseH1_sq hab hab rfl u.1, norm_deriv_reverseH1_sq hab hab rfl u.1] at hp

private lemma hasDerivAt_sinScaled (k : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (k * t) : ℂ)) (((k * Real.cos (k * x) : ℝ) : ℂ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul k
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hlin.sin.congr_deriv (mul_comm _ _))

private def sinModeH1 {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℝ) : H1Interval 0 L₀ :=
  ofHasDerivAtH1 hL₀ (fun x _ ↦ hasDerivAt_sinScaled k x) (by fun_prop : ContinuousOn _ (Icc 0 L₀))

private lemma norm_sinModeH1_sq {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℝ) (hk : k ≠ 0)
    (hsin : Real.sin (2 * k * L₀) = 0) :
    ‖valueIntervalL 0 L₀ (sinModeH1 hL₀ k)‖ ^ 2 = L₀ / 2 ∧
      ‖derivIntervalL 0 L₀ (sinModeH1 hL₀ k)‖ ^ 2 = k ^ 2 * (L₀ / 2) := by
  have hprim : ∀ x : ℝ, HasDerivAt
      (fun t ↦ t / 2 - Real.sin (2 * k * t) / (4 * k)) (Real.sin (k * x) ^ 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * k) * t) (2 * k) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * k)
    have hsin_der : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * k * t))
        (Real.cos (2 * k * x) * (2 * k)) x := hlin.sin
    refine (((hasDerivAt_id' x).div_const 2).sub
      (hsin_der.div_const (4 * k))).congr_deriv ?_
    have hcos : Real.cos (k * x) ^ 2 = 1 - Real.sin (k * x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (k * x)]
    rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul', hcos]
    field_simp; ring
  have hsin_int : ∫ x in (0 : ℝ)..L₀, Real.sin (k * x) ^ 2 = L₀ / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
      ((by fun_prop : Continuous fun x ↦ Real.sin (k * x) ^ 2).intervalIntegrable
        (μ := volume) 0 L₀), hsin]; simp
  have hcos_int : ∫ x in (0 : ℝ)..L₀, Real.cos (k * x) ^ 2 = L₀ / 2 := by
    have hsum : (∫ x in (0 : ℝ)..L₀, Real.sin (k * x) ^ 2) +
        ∫ x in (0 : ℝ)..L₀, Real.cos (k * x) ^ 2 = L₀ := by
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 L₀)
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 L₀),
        intervalIntegral.integral_congr fun _ _ ↦ Real.sin_sq_add_cos_sq _]; simp
    linarith
  have hval_eq : (∫ x in (0 : ℝ)..L₀, ‖repFun hL₀ (sinModeH1 hL₀ k) x‖ ^ 2) =
      ∫ x in (0 : ℝ)..L₀, Real.sin (k * x) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      dsimp [sinModeH1]
      rw [repFun_ofHasDerivAtH1 hL₀ _ _ (by rwa [uIcc_of_le hL₀.le] at hx),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hder_eq : (∫ x in (0 : ℝ)..L₀, ‖derivIntervalL 0 L₀ (sinModeH1 hL₀ k) x‖ ^ 2) =
      ∫ x in (0 : ℝ)..L₀, k ^ 2 * Real.cos (k * x) ^ 2 :=
    intervalIntegral_congr_ae_Ioo hL₀.le Subset.rfl
      ((derivIntervalL_ofHasDerivAtH1_ae hL₀ (fun x _ ↦ hasDerivAt_sinScaled k x)
        (by fun_prop : ContinuousOn _ (Icc 0 L₀))).mono fun x hx ↦ by
        dsimp [sinModeH1] at hx ⊢
        rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow])
  refine ⟨?_, ?_⟩
  · rw [norm_valueIntervalL_sq_eq_intervalIntegral_repFun hL₀, hval_eq, hsin_int]
  · rw [norm_l2Interval_sq_eq_intervalIntegral hL₀.le, hder_eq,
      intervalIntegral.integral_const_mul, hcos_int]

/-- First Dirichlet eigenmode `x ↦ sin(π x / L₀)` in `H¹_0(0, L₀)` (`0 < L₀`). -/
def sinModeZero {L₀ : ℝ} (hL₀ : 0 < L₀) : ↥(h1ZeroSubmodule hL₀) :=
  ⟨sinModeH1 hL₀ (Real.pi / L₀), (mem_h1ZeroSubmodule_iff hL₀ _).mpr ⟨by
    dsimp [sinModeH1]; rw [evalLeftL_apply, repFun_ofHasDerivAtH1 hL₀ _ _ (left_mem_Icc.2 hL₀.le)]
    simp, by
    dsimp [sinModeH1]; rw [evalRightL_apply, repFun_ofHasDerivAtH1 hL₀ _ _ (right_mem_Icc.2 hL₀.le)]
    simp [div_mul_cancel₀ _ hL₀.ne']⟩⟩

theorem norm_value_sinModeZero_sq {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ‖valueIntervalL 0 L₀ (sinModeZero hL₀).1‖ ^ 2 = L₀ / 2 :=
  (norm_sinModeH1_sq hL₀ (Real.pi / L₀) (div_ne_zero Real.pi_ne_zero hL₀.ne')
    (by rw [show 2 * (Real.pi / L₀) * L₀ = 2 * Real.pi by field_simp [hL₀.ne'],
      Real.sin_two_pi])).1

/-- Sharpness of `poincareConstZero L₀` on `H¹_0(0, L₀)`. -/
theorem exists_poincare_h1Zero_eq {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ u : ↥(h1ZeroSubmodule hL₀), (u : H1Interval 0 L₀) ≠ 0 ∧
      ‖valueIntervalL 0 L₀ u.1‖ ^ 2 = poincareConstZero L₀ * ‖derivIntervalL 0 L₀ u.1‖ ^ 2 := by
  obtain ⟨hval, hder⟩ := norm_sinModeH1_sq hL₀ (Real.pi / L₀)
    (div_ne_zero Real.pi_ne_zero hL₀.ne')
    (by rw [show 2 * (Real.pi / L₀) * L₀ = 2 * Real.pi by field_simp [hL₀.ne'], Real.sin_two_pi])
  refine ⟨sinModeZero hL₀, fun h0 ↦ by
    change (sinModeH1 hL₀ (Real.pi / L₀)) = 0 at h0; rw [h0, map_zero, norm_zero] at hval; linarith,
    ?_⟩
  change ‖valueIntervalL 0 L₀ (sinModeH1 hL₀ _)‖ ^ 2 =
    poincareConstZero L₀ * ‖derivIntervalL 0 L₀ (sinModeH1 hL₀ _)‖ ^ 2
  rw [hval, hder, poincareConstZero_def]; field_simp [hL₀.ne', Real.pi_ne_zero]

/-- Sharpness of `poincareConstLeft L₀` on `H¹_L(0, L₀)` via `x ↦ sin(π x / (2 L₀))`. -/
theorem exists_poincare_h1Left_eq {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ u : ↥(h1LeftSubmodule hL₀), (u : H1Interval 0 L₀) ≠ 0 ∧
      ‖valueIntervalL 0 L₀ u.1‖ ^ 2 = poincareConstLeft L₀ * ‖derivIntervalL 0 L₀ u.1‖ ^ 2 := by
  let k : ℝ := Real.pi / (2 * L₀)
  obtain ⟨hval, hder⟩ := norm_sinModeH1_sq hL₀ k
    (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hL₀.ne'))
    (by rw [show 2 * k * L₀ = Real.pi by dsimp [k]; field_simp [hL₀.ne'], Real.sin_pi])
  have hw_mem : sinModeH1 hL₀ k ∈ h1LeftSubmodule hL₀ := by
    dsimp [sinModeH1]
    rw [mem_h1LeftSubmodule_iff, evalLeftL_apply,
      repFun_ofHasDerivAtH1 hL₀ _ _ (left_mem_Icc.2 hL₀.le)]; simp
  refine ⟨⟨sinModeH1 hL₀ k, hw_mem⟩, fun h0 ↦ by
    change sinModeH1 hL₀ k = 0 at h0; rw [h0, map_zero, norm_zero] at hval; linarith, ?_⟩
  rw [hval, hder, poincareConstLeft_def]; dsimp [k]; field_simp [hL₀.ne', Real.pi_ne_zero]; ring

/-- Second-order complex Sobolev membership `u ∈ H²(a, b; ℂ)` on `(a, b)`. -/
def IsInH2 (a b : ℝ) (u : H1Interval a b) : Prop :=
  ∃ U : H2Interval a b, Sobolev.W22Complex.lowerOrder U = u

private lemma isInH2_eq (a b : ℝ) (u : H1Interval a b) :
    IsInH2 a b u = (∃ U : H2Interval a b, Sobolev.W22Complex.lowerOrder U = u) := by rfl

private def chooseH2 {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) : H2Interval a b :=
  Classical.choose ((isInH2_eq a b u) ▸ hu)

private lemma lowerOrder_chooseH2_eq {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) :
    Sobolev.W22Complex.lowerOrder (chooseH2 hu) = u :=
  Classical.choose_spec ((isInH2_eq a b u) ▸ hu)

@[simp] theorem isInH2_iff (a b : ℝ) (u : H1Interval a b) :
    IsInH2 a b u ↔ ∃ u' : H1Interval a b, valueIntervalL a b u' = derivIntervalL a b u := by
  rw [isInH2_eq]
  refine ⟨fun hu ↦ ⟨Sobolev.W22Complex.derivW12L a b hu.choose, ?_⟩, ?_⟩
  · rw [valueIntervalL, TauCeti.W12Complex.valueL_apply, Sobolev.W22Complex.value_derivW12L,
      hu.choose_spec, derivIntervalL, TauCeti.W12Complex.gradL_apply]
  · rintro ⟨u', hu'⟩
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (TauCeti.W12Complex.grad u) (derivIntervalL a b u') 1 := by
      have h1 := TauCeti.W12Complex.hasWeakLineDerivOn u'
      change TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (valueIntervalL a b u') (derivIntervalL a b u') 1 at h1
      rwa [hu'] at h1
    obtain ⟨U, hU, -⟩ :=
      Sobolev.W22Complex.exists_of_grad_hasWeakLineDerivOn u (derivIntervalL a b u') hw
    exact ⟨U, hU⟩

private def deriv1H2Aux {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) : H1Interval a b :=
  Sobolev.W22Complex.derivW12L a b (chooseH2 hu)

/-- Unique `H¹(a, b; ℂ)` representative of `u_x` for `u ∈ H²(a, b; ℂ)`. -/
def deriv1H2 {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) : H1Interval a b :=
  deriv1H2Aux hu

@[simp] theorem valueIntervalL_deriv1H2 {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) :
    valueIntervalL a b (deriv1H2 hu) = derivIntervalL a b u := by
  rw [deriv1H2, deriv1H2Aux, valueIntervalL, TauCeti.W12Complex.valueL_apply,
    Sobolev.W22Complex.value_derivW12L, lowerOrder_chooseH2_eq, derivIntervalL,
    TauCeti.W12Complex.gradL_apply]

theorem deriv1H2_eq_of_valueIntervalL_eq {a b : ℝ} {u u' : H1Interval a b} (hu : IsInH2 a b u)
    (h : valueIntervalL a b u' = derivIntervalL a b u) : deriv1H2 hu = u' :=
  valueIntervalL_injective a b ((valueIntervalL_deriv1H2 hu).trans h.symm)

/-- Weak second spatial derivative `u_{xx} ∈ L²(a, b; ℂ)` of `u ∈ H²(a, b; ℂ)`. -/
def deriv2H2 {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) : L2Interval a b :=
  Sobolev.W22Complex.secondDeriv (chooseH2 hu)

theorem deriv2H2_def {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) :
    deriv2H2 hu = derivIntervalL a b (deriv1H2 hu) := by
  rw [deriv1H2, deriv1H2Aux]
  exact (Sobolev.W22Complex.grad_derivW12L a b (chooseH2 hu)).symm

theorem IsInH2.zero (a b : ℝ) : IsInH2 a b 0 := (isInH2_eq a b 0).mpr ⟨0, map_zero _⟩
theorem IsInH2.add {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u) (hv : IsInH2 a b v) :
    IsInH2 a b (u + v) := (isInH2_iff a b _).mpr ⟨deriv1H2 hu + deriv1H2 hv, by simp [map_add]⟩
theorem IsInH2.neg {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u) :
    IsInH2 a b (-u) := (isInH2_iff a b _).mpr ⟨-deriv1H2 hu, by simp [map_neg]⟩
theorem IsInH2.sub {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u) (hv : IsInH2 a b v) :
    IsInH2 a b (u - v) := (isInH2_iff a b _).mpr ⟨deriv1H2 hu - deriv1H2 hv, by simp [map_sub]⟩
theorem IsInH2.smul {a b : ℝ} (c : ℂ) {u : H1Interval a b} (hu : IsInH2 a b u) :
    IsInH2 a b (c • u) := (isInH2_iff a b _).mpr ⟨c • deriv1H2 hu, by simp [map_smul]⟩

@[simp] theorem deriv1H2_zero {a b : ℝ} (h0 : IsInH2 a b 0) : deriv1H2 h0 = 0 :=
  deriv1H2_eq_of_valueIntervalL_eq h0 (by simp)
theorem deriv1H2_add {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u)
    (hv : IsInH2 a b v) (huv : IsInH2 a b (u + v)) : deriv1H2 huv = deriv1H2 hu + deriv1H2 hv :=
  deriv1H2_eq_of_valueIntervalL_eq huv (by simp [map_add])
theorem deriv1H2_neg {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u)
    (hn : IsInH2 a b (-u)) : deriv1H2 hn = -deriv1H2 hu :=
  deriv1H2_eq_of_valueIntervalL_eq hn (by simp [map_neg])
theorem deriv1H2_sub {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u)
    (hv : IsInH2 a b v) (huv : IsInH2 a b (u - v)) : deriv1H2 huv = deriv1H2 hu - deriv1H2 hv :=
  deriv1H2_eq_of_valueIntervalL_eq huv (by simp [map_sub])
theorem deriv1H2_smul {a b : ℝ} (c : ℂ) {u : H1Interval a b} (hu : IsInH2 a b u)
    (hcu : IsInH2 a b (c • u)) : deriv1H2 hcu = c • deriv1H2 hu :=
  deriv1H2_eq_of_valueIntervalL_eq hcu (by simp [map_smul])

@[simp] theorem deriv2H2_zero {a b : ℝ} (h0 : IsInH2 a b 0) : deriv2H2 h0 = 0 := by
  rw [deriv2H2_def, deriv1H2_zero, map_zero]
theorem deriv2H2_add {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u)
    (hv : IsInH2 a b v) (huv : IsInH2 a b (u + v)) : deriv2H2 huv = deriv2H2 hu + deriv2H2 hv := by
  rw [deriv2H2_def, deriv2H2_def, deriv2H2_def, deriv1H2_add hu hv huv, map_add]
theorem deriv2H2_neg {a b : ℝ} {u : H1Interval a b} (hu : IsInH2 a b u)
    (hn : IsInH2 a b (-u)) : deriv2H2 hn = -deriv2H2 hu := by
  rw [deriv2H2_def, deriv2H2_def, deriv1H2_neg hu hn, map_neg]
theorem deriv2H2_sub {a b : ℝ} {u v : H1Interval a b} (hu : IsInH2 a b u)
    (hv : IsInH2 a b v) (huv : IsInH2 a b (u - v)) : deriv2H2 huv = deriv2H2 hu - deriv2H2 hv := by
  rw [deriv2H2_def, deriv2H2_def, deriv2H2_def, deriv1H2_sub hu hv huv, map_sub]
theorem deriv2H2_smul {a b : ℝ} (c : ℂ) {u : H1Interval a b} (hu : IsInH2 a b u)
    (hcu : IsInH2 a b (c • u)) : deriv2H2 hcu = c • deriv2H2 hu := by
  rw [deriv2H2_def, deriv2H2_def, deriv1H2_smul c hu hcu, map_smul]

/-- Complex `H²(a, b; ℂ)` as a `ℂ`-linear submodule of `H¹(a, b; ℂ)`. -/
def h2Submodule (a b : ℝ) : Submodule ℂ (H1Interval a b) where
  carrier := {u | IsInH2 a b u}
  zero_mem' := IsInH2.zero a b
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

@[simp] theorem mem_h2Submodule_iff (a b : ℝ) (u : H1Interval a b) :
    u ∈ h2Submodule a b ↔ IsInH2 a b u := Iff.rfl

/-- Equivalence between `IsInH2 a b u` and membership in `TauCeti.Wkp volume ⟨Ioo a b, _⟩ 2 2`. -/
theorem isInH2_iff_exists_wkp {a b : ℝ} (_hab : a < b) (u : H1Interval a b) :
    IsInH2 a b u ↔
      (∃ wRe : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        TauCeti.Wkp.lowerOrder 1 wRe = u.re) ∧
      (∃ wIm : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        TauCeti.Wkp.lowerOrder 1 wIm = u.im) := by
  rw [isInH2_eq]
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨⟨U.re, ?_⟩, ⟨U.im, ?_⟩⟩, ?_⟩
  · rw [← Sobolev.W22Complex.re_lowerOrder, hU]
  · rw [← Sobolev.W22Complex.im_lowerOrder, hU]
  · rintro ⟨⟨wRe, hwRe⟩, ⟨wIm, hwIm⟩⟩
    exact ⟨Sobolev.W22Complex.mk wRe wIm,
      TauCeti.W12Complex.ext (by simp [hwRe]) (by simp [hwIm])⟩

/-- 1D weak elliptic regularity (`-u_{xx} = g`): if `⟪Φ', u'⟫_{L²} = ⟪Φ, g⟫_{L²}` for all
`Φ ∈ H¹_0(a, b)`, then `u ∈ H²(a, b; ℂ)` and `u_{xx} = -g`. -/
theorem isInH2_of_weak_poisson {a b : ℝ} (hab : a < b) (u : H1Interval a b) (g : L2Interval a b)
    (hweak : ∀ Φ : ↥(h1ZeroSubmodule hab),
      ⟪derivIntervalL a b Φ.1, derivIntervalL a b u⟫_ℂ = ⟪valueIntervalL a b Φ.1, g⟫_ℂ) :
    ∃ hu : IsInH2 a b u, deriv2H2 hu = -g := by
  obtain ⟨W, -, hWd⟩ :=
    Sobolev.W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq hab (-g)
  let G : H1Interval a b := Sobolev.W22Complex.derivW12L a b W
  have hG_der : derivIntervalL a b G = -g :=
    (Sobolev.W22Complex.grad_derivW12L a b W).trans hWd
  have horth : ∀ Φ : ↥(h1ZeroSubmodule hab),
      ⟪derivIntervalL a b Φ.1, derivIntervalL a b u - valueIntervalL a b G⟫_ℂ = 0 := fun Φ ↦ by
    obtain ⟨hΦa, hΦb⟩ := (mem_h1ZeroSubmodule_iff hab Φ.1).mp Φ.2
    rw [inner_sub_right, hweak Φ, sub_eq_zero,
      inner_valueIntervalL_left_eq_intervalIntegral hab Φ.1 g,
      inner_valueIntervalL_right_eq_intervalIntegral hab (derivIntervalL a b Φ.1) G]
    have hibp := integral_derivIntervalL_conj_ibp hab G Φ.1 hab.le
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    have hneg : ∫ s in a..b, (-g : L2Interval a b) s * starRingEnd ℂ (repFun hab Φ.1 s) =
        -∫ s in a..b, g s * starRingEnd ℂ (repFun hab Φ.1 s) := by
      rw [intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
        ((Lp.coeFn_neg g).mono fun _ hs ↦ by rw [hs, Pi.neg_apply, neg_mul]),
        intervalIntegral.integral_neg]
    rw [hG_der, hneg] at hibp
    have hΦa' : repFun hab Φ.1 a = 0 := hΦa; have hΦb' : repFun hab Φ.1 b = 0 := hΦb
    simp only [hΦa', hΦb', map_zero, mul_zero, sub_zero] at hibp; linear_combination -hibp
  let w : L2Interval a b := derivIntervalL a b u - valueIntervalL a b G
  let c : ℂ := (((b - a : ℝ) : ℂ)⁻¹) * ∫ s in a..b, w s
  let cLp : L2Interval a b := Lp.const 2 (volume.restrict (Ioo a b)) c
  let w₀ : L2Interval a b := w - cLp
  have hw₀_int : ∫ s in a..b, w₀ s = 0 := by
    have hne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
    rw [intervalIntegral_congr_ae_Ioo hab.le Subset.rfl (Lp.coeFn_sub w cLp), Pi.sub_def,
      intervalIntegral.integral_sub
        (intervalIntegrable_l2_sub hab (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) w)
        (intervalIntegrable_l2_sub hab (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) cLp),
      intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
        (Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c)]
    simp only [Function.const_apply, intervalIntegral.integral_const, Complex.real_smul, c]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
  let Φ₀ : ↥(h1ZeroSubmodule hab) := ⟨primitiveH1 hab 0 w₀, (mem_h1ZeroSubmodule_iff hab _).mpr
    ⟨evalLeftL_primitiveH1 hab 0 w₀, by rw [evalRightL_primitiveH1, zero_add, hw₀_int]⟩⟩
  have h2 : ⟪w₀, cLp⟫_ℂ = 0 := by
    have hconj : ∫ x in a..b, starRingEnd ℂ (w₀ x) = starRingEnd ℂ (∫ x in a..b, w₀ x) :=
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (intervalIntegrable_l2_sub hab (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) w₀)
    rw [inner_l2Interval_eq_intervalIntegral hab.le,
      intervalIntegral_congr_ae_Ioo hab.le Subset.rfl
        ((Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c).mono fun _ hx ↦ by
          rw [hx, Function.const_apply]),
      intervalIntegral.integral_const_mul, hconj, hw₀_int, map_zero, mul_zero]
  have hw_eq : derivIntervalL a b u = valueIntervalL a b G + cLp := by
    have hw₀_zero : w₀ = 0 := inner_self_eq_zero.mp (by
      change ⟪w₀, w - cLp⟫_ℂ = 0
      rw [inner_sub_right, (by simpa [Φ₀, w] using horth Φ₀ : ⟪w₀, w⟫_ℂ = 0), h2, sub_zero])
    have hwc : w = cLp := sub_eq_zero.mp hw₀_zero
    dsimp [w] at hwc; rw [sub_eq_iff_eq_add.mp hwc, add_comm]
  let cH1 : H1Interval a b := ofHasDerivAtH1 hab (fun _ _ ↦ hasDerivAt_const _ c) continuousOn_const
  have hc_val : valueIntervalL a b cH1 = cLp := Lp.ext <| by
    filter_upwards [value_ae_eq_repFun hab cH1,
      Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c, ae_restrict_mem measurableSet_Ioo]
      with x hv hc_ae hxI
    rw [hv, repFun_ofHasDerivAtH1 hab _ _ (Ioo_subset_Icc_self hxI), hc_ae]; rfl
  let u' : H1Interval a b := G + cH1
  have hu'_val : valueIntervalL a b u' = derivIntervalL a b u := by rw [map_add, hc_val, hw_eq]
  have hu : IsInH2 a b u := (isInH2_iff a b u).mpr ⟨u', hu'_val⟩
  refine ⟨hu, ?_⟩
  rw [deriv2H2_def, deriv1H2_eq_of_valueIntervalL_eq hu hu'_val]
  have hc_der : derivIntervalL a b cH1 = 0 := Lp.ext <|
    (derivIntervalL_ofHasDerivAtH1_ae hab _ _).trans (Lp.coeFn_zero ℂ 2 _).symm
  simp [u', hG_der, hc_der, map_add]

end Papers.arxiv_2310_08290
end
