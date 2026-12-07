module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v2),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.CompetingRisks
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Analysis.Sobolev.EuclidBoxSobolev
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Core Definitions, Frailty Transforms, and Regularity Conditions

Formalizes the Neural Frailty Machine (NFM) setup under right censoring: covariate and joint
time–covariate boxes, the right-censored dominating measure and censoring kernels, frailty
transforms and Laplace representation, Condition `CondG` with verification for Gamma, Box–Cox,
and `IGG(α)` frailties, PF and FN observed log-likelihoods and conditional probability
measures, Conditions `CondParamPF` and `CondParamFN`, and conditional Hellinger metrics bridged
to `InformationTheory.hellingerSq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Domains, Sobolev Box Bridges, and Right-Censored Dominating Measure -/

section Domains

/-- The unit covariate hypercube `[-1, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCovariateBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.euclidBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
theorem unitCovariateBox_def (d : ℕ) : unitCovariateBox d =
    MeasureTheory.euclidBox (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by rfl
@[simp] theorem mem_unitCovariateBox_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ unitCovariateBox d ↔ ∀ i, z.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [unitCovariateBox_def, MeasureTheory.mem_euclidBox_neg_one_one]
theorem measurableSet_unitCovariateBox (d : ℕ) : MeasurableSet (unitCovariateBox d) :=
  unitCovariateBox_def d ▸ MeasureTheory.measurableSet_euclidBox _ _
theorem isCompact_unitCovariateBox (d : ℕ) : IsCompact (unitCovariateBox d) :=
  unitCovariateBox_def d ▸ MeasureTheory.isCompact_euclidBox _ _

/-- The 1D study-duration box `[0, τ]` in `EuclideanSpace ℝ (Fin 1)`. -/
def timeInterval (τ : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  MeasureTheory.euclidBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ τ)
theorem timeInterval_def (τ : ℝ) :
    timeInterval τ = MeasureTheory.euclidBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ τ) := by rfl
@[simp] theorem mem_timeInterval_iff {τ : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ timeInterval τ ↔ x.ofLp 0 ∈ Set.Icc 0 τ := by
  rw [timeInterval_def, MeasureTheory.mem_euclidBox_finOne]

/-- Lift a univariate time function `h : ℝ → ℝ` to `EuclideanSpace ℝ (Fin 1) → ℝ`. -/
def timeLift (h : ℝ → ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ h (x.ofLp 0)
theorem timeLift_def (h : ℝ → ℝ) : timeLift h = fun x ↦ h (x.ofLp 0) := by rfl
@[simp] theorem timeLift_apply (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    timeLift h x = h (x.ofLp 0) := by rfl

/-- The joint time–covariate box `[0, τ] × [-1, 1]^d`. -/
def jointBox (d : ℕ) (τ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ unitCovariateBox d}
theorem jointBox_def (d : ℕ) (τ : ℝ) :
    jointBox d τ = {p | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ unitCovariateBox d} := by rfl
@[simp] theorem mem_jointBox_iff {d : ℕ} {τ : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    p ∈ jointBox d τ ↔ p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ unitCovariateBox d := by rw [jointBox_def]; rfl

/-- Equivalence `ℝ × EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin (d + 1))`. -/
def jointEquiv (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2.ofLp)
  invFun y := (y.ofLp 0, WithLp.toLp 2 (Fin.tail y.ofLp))
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv y := by apply PiLp.ext; intro i; simp [Fin.cons_self_tail]
@[simp] theorem jointEquiv_apply (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    jointEquiv d p = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2.ofLp) := by rfl
@[simp] theorem jointEquiv_symm_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (jointEquiv d).symm y = (y.ofLp 0, WithLp.toLp 2 (Fin.tail y.ofLp)) := by rfl
theorem continuous_jointEquiv (d : ℕ) : Continuous (jointEquiv d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases continuous_fst fun j ↦
    (EuclideanSpace.proj j).continuous.comp continuous_snd))
theorem continuous_jointEquiv_symm (d : ℕ) : Continuous (jointEquiv d).symm :=
  (EuclideanSpace.proj 0).continuous.prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj i.succ).continuous))

/-- The image of `[0, τ] × [-1, 1]^d` inside `EuclideanSpace ℝ (Fin (d + 1))`. -/
def jointBoxEuclid (d : ℕ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  MeasureTheory.euclidBox (Fin.cons 0 (fun _ : Fin d ↦ (-1 : ℝ)))
    (Fin.cons τ (fun _ : Fin d ↦ (1 : ℝ)))
theorem jointBoxEuclid_def (d : ℕ) (τ : ℝ) : jointBoxEuclid d τ =
    MeasureTheory.euclidBox (Fin.cons 0 (fun _ : Fin d ↦ (-1 : ℝ)))
      (Fin.cons τ (fun _ : Fin d ↦ (1 : ℝ))) := by rfl
theorem jointEquiv_mem_jointBoxEuclid_iff {d : ℕ} {τ : ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    jointEquiv d p ∈ jointBoxEuclid d τ ↔ p ∈ jointBox d τ := by
  rw [jointBoxEuclid_def, MeasureTheory.mem_euclidBox, jointEquiv_apply]
  simp [Fin.forall_fin_succ]
theorem jointEquiv_symm_mem_jointBox_iff {d : ℕ} {τ : ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 1))} :
    (jointEquiv d).symm y ∈ jointBox d τ ↔ y ∈ jointBoxEuclid d τ := by
  rw [← jointEquiv_mem_jointBoxEuclid_iff, Equiv.apply_symm_apply]

/-- Lift `ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` to `EuclideanSpace ℝ (Fin (d + 1)) → ℝ`. -/
def jointLift {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ ν ((jointEquiv d).symm y)
theorem jointLift_def {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jointLift ν = fun y ↦ ν ((jointEquiv d).symm y) := by rfl
@[simp] theorem jointLift_apply {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) : jointLift ν y = ν ((jointEquiv d).symm y) := by rfl

theorem continuousOn_timeLift_iff {τ : ℝ} {h : ℝ → ℝ} :
    ContinuousOn (timeLift h) (timeInterval τ) ↔ ContinuousOn h (Set.Icc 0 τ) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact (hc.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ : Fin 1 ↦ continuous_id)).continuousOn
      (fun t ht ↦ by simp [ht])).congr_mono (fun _ _ ↦ rfl) Subset.rfl
  · rw [timeLift_def]
    exact hc.comp (EuclideanSpace.proj 0).continuous.continuousOn
      (fun _ hx ↦ mem_timeInterval_iff.mp hx)

theorem continuousOn_jointLift_iff {d : ℕ} {τ : ℝ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    ContinuousOn (jointLift ν) (jointBoxEuclid d τ) ↔ ContinuousOn ν (jointBox d τ) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact (hc.comp (continuous_jointEquiv d).continuousOn
      (fun _ hp ↦ jointEquiv_mem_jointBoxEuclid_iff.mpr hp)).congr_mono
      (fun _ _ ↦ by simp) Subset.rfl
  · rw [jointLift_def]
    exact hc.comp (continuous_jointEquiv_symm d).continuousOn
      (fun _ hy ↦ jointEquiv_symm_mem_jointBox_iff.mpr hy)

/-- Any continuous function in `MemSobolevBall m M (euclidBox a b)` on a nonempty-interior box
satisfies `|f x| ≤ M` pointwise everywhere on `euclidBox a b`. -/
theorem abs_le_of_memSobolevBall_of_continuousOn {d m : ℕ} {M : ℝ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsob : MeasureTheory.MemSobolevBall m M (MeasureTheory.euclidBox a b) f)
    (hcont : ContinuousOn f (MeasureTheory.euclidBox a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ MeasureTheory.euclidBox a b) : |f x| ≤ M := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ MeasureTheory.euclidBox a b | |f y| ≤ M}
  have hs_closed : IsClosed s :=
    (continuous_abs.comp_continuousOn hcont).preimage_isClosed_of_isClosed
      (MeasureTheory.euclidBox_isClosed a b) isClosed_Iic
  have hopen_sub : MeasureTheory.openEuclidBox a b ⊆ s := by
    intro y hy; rw [← hs_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    let U := Metric.ball y ε ∩ MeasureTheory.openEuclidBox a b
    have hU_pos : 0 < volume U :=
      (Metric.isOpen_ball.inter (MeasureTheory.openEuclidBox_isOpen a b)).measure_pos volume
        ⟨y, Metric.mem_ball_self hε, hy⟩
    have hnull : volume (MeasureTheory.euclidBox a b \ s) = 0 := by
      have hae : ∀ᵐ z ∂(volume.restrict (MeasureTheory.euclidBox a b)), z ∈ s := by
        filter_upwards [(MeasureTheory.memSobolevBall_iff.mp hsob).2.2.1,
          ae_restrict_mem (MeasureTheory.measurableSet_euclidBox a b)] with z h1 h2 using ⟨h2, h1⟩
      rw [ae_iff, Measure.restrict_apply' (MeasureTheory.measurableSet_euclidBox a b)] at hae
      convert hae using 2; ext z; simp [and_comm]
    by_contra! hdisj; refine hU_pos.ne' (measure_mono_null (fun z hz ↦ ?_) hnull)
    exact ⟨MeasureTheory.openEuclidBox_subset_euclidBox a b hz.2,
      fun hzs ↦ not_lt_of_ge (hdisj z hzs) (Metric.mem_ball'.mp hz.1)⟩
  exact ((MeasureTheory.closure_openEuclidBox hab ▸ closure_minimal hopen_sub hs_closed) hx).2

/-- Dominating measure `μ = λ|_{[0, τ]} ⊗ count` on `ℝ × Bool` from Appendix B.1. -/
def censoredRefMeasure (τ : ℝ) : Measure (ℝ × Bool) :=
  (Measure.restrict volume (Set.Icc 0 τ)).prod Measure.count
theorem censoredRefMeasure_def (τ : ℝ) :
    censoredRefMeasure τ = (Measure.restrict volume (Set.Icc 0 τ)).prod Measure.count := by rfl
instance isFiniteMeasure_censoredRefMeasure (τ : ℝ) :
    IsFiniteMeasure (censoredRefMeasure τ) := by
  have : IsFiniteMeasure (Measure.restrict (volume : Measure ℝ) (Set.Icc 0 τ)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  rw [censoredRefMeasure_def]; infer_instance

private lemma forall_of_ae_count {P : Bool → Prop}
    (h : ∀ᵐ b ∂(Measure.count : Measure Bool), P b) : ∀ b, P b := fun b ↦ by
  by_contra hb
  exact (Set.eq_empty_iff_forall_notMem.mp (Measure.count_eq_zero_iff.mp (ae_iff.mp h))) b hb

theorem lintegral_censoredRefMeasure (τ : ℝ) {f : ℝ × Bool → ℝ≥0∞}
    (hf : AEMeasurable f (censoredRefMeasure τ)) : ∫⁻ r, f r ∂(censoredRefMeasure τ) =
      (∫⁻ t in Set.Icc 0 τ, f (t, true)) + (∫⁻ t in Set.Icc 0 τ, f (t, false)) := by
  rw [censoredRefMeasure_def] at hf ⊢; have hm := hf.measurable_mk
  have hm_bool (b : Bool) : (fun t ↦ f (t, b)) =ᵐ[Measure.restrict volume (Set.Icc 0 τ)]
      fun t ↦ (hf.mk : ℝ × Bool → ℝ≥0∞) (t, b) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with t ht using forall_of_ae_count ht b
  have hmt : Measurable fun t ↦ (hf.mk : ℝ × Bool → ℝ≥0∞) (t, true) :=
    hm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_congr_ae hf.ae_eq_mk, MeasureTheory.lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_count, tsum_fintype, Fintype.sum_bool]
  rw [lintegral_add_left hmt _, lintegral_congr_ae (hm_bool true).symm,
    lintegral_congr_ae (hm_bool false).symm]

theorem integral_censoredRefMeasure (τ : ℝ) {f : ℝ × Bool → ℝ}
    (hf : Integrable f (censoredRefMeasure τ)) : ∫ r, f r ∂(censoredRefMeasure τ) =
      (∫ t in Set.Icc 0 τ, f (t, true)) + (∫ t in Set.Icc 0 τ, f (t, false)) := by
  rw [censoredRefMeasure_def] at hf ⊢
  rw [MeasureTheory.integral_prod_symm f hf, MeasureTheory.integral_count, Fintype.sum_bool]

/-- Conditional censoring kernel on `[0, τ]` given covariates `z`, encoding density `f_C` and
survival function `S_C` satisfying `S_C z 0 = 1`, `S_C z τ = 0`, and `S_C' = -f_C` on `[0, τ]`. -/
structure CensoringKernel (d : ℕ) (τ : ℝ) where
  /-- Conditional censoring density `f_C(· | Z)` given covariates `z`. -/
  f_C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  /-- Conditional censoring survival function `S_C(· | Z)` given covariates `z`. -/
  S_C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  f_C_nonneg : ∀ z t, 0 ≤ f_C z t
  S_C_nonneg : ∀ z t, 0 ≤ S_C z t
  S_C_le_one : ∀ z t, S_C z t ≤ 1
  measurable_f_C : Measurable (Function.uncurry f_C)
  measurable_S_C : Measurable (Function.uncurry S_C)
  S_C_zero : ∀ z, S_C z 0 = 1
  S_C_tau : ∀ z, S_C z τ = 0
  integrableOn_f_C : ∀ z, IntegrableOn (f_C z) (Set.Icc 0 τ)
  hasDerivWithinAt_S_C : ∀ z, ∀ t ∈ Set.Icc 0 τ,
    HasDerivWithinAt (S_C z) (-f_C z t) (Set.Icc 0 τ) t
theorem CensoringKernel.integral_f_C_eq_one_sub {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (C : CensoringKernel d τ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Set.Icc 0 τ, C.f_C z t = 1 - C.S_C z τ := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (u := fun _ ↦ (1 : ℝ)) (u' := fun _ ↦ (0 : ℝ)) (v := C.S_C z) (v' := fun t ↦ -C.f_C z t)
    (a := 0) (b := τ) (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun t ht ↦ by rw [Set.uIcc_of_le hτ] at ht ⊢; exact C.hasDerivWithinAt_S_C z t ht)
    intervalIntegrable_const ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
      ((C.integrableOn_f_C z).neg.mono_set Set.Ioc_subset_Icc_self))
  simp only [zero_mul, zero_add, one_mul, intervalIntegral.integral_neg, C.S_C_zero] at hibp
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]; linarith
theorem CensoringKernel.integral_f_C_eq_one {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (C : CensoringKernel d τ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Set.Icc 0 τ, C.f_C z t = 1 := by
  rw [C.integral_f_C_eq_one_sub hτ z, C.S_C_tau, sub_zero]

/-- Uniform censoring kernel on `[0, τ]` for `0 < τ` (`f_C = 1/τ` on `[0, τ]`,
`S_C = 1 - t/τ`). -/
def uniformCensoringKernel (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : CensoringKernel d τ where
  f_C _ t := if t ∈ Set.Icc 0 τ then τ⁻¹ else 0
  S_C _ t := max 0 (min 1 (1 - t / τ))
  f_C_nonneg _ t := by split_ifs <;> positivity
  S_C_nonneg _ _ := le_max_left _ _
  S_C_le_one _ _ := max_le zero_le_one (min_le_left _ _)
  measurable_f_C :=
    Measurable.ite (measurableSet_Icc.preimage measurable_snd) measurable_const measurable_const
  measurable_S_C := by fun_prop
  S_C_zero _ := by simp
  S_C_tau _ := by simp [hτ.ne']
  integrableOn_f_C _ :=
    (MeasureTheory.integrableOn_const (C := τ⁻¹) (hs := measure_Icc_lt_top.ne)).congr_fun
      (fun t ht ↦ by simp [ht]) measurableSet_Icc
  hasDerivWithinAt_S_C _ t ht := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s / τ) (-τ⁻¹) t :=
      (((hasDerivAt_id' t).div_const τ).const_sub 1).congr_deriv (by ring)
    refine (hd.hasDerivWithinAt.congr_deriv (by simp [ht])).congr_of_eventuallyEq_of_mem ?_ ht
    rw [EventuallyEq, eventually_nhdsWithin_iff]; filter_upwards with s hs
    simp [sub_nonneg.mpr ((div_le_one hτ).mpr hs.2), sub_le_self _ (div_nonneg hs.1 hτ.le)]

end Domains

/-! ### 2. Frailty Families, Laplace Transforms, and Condition `cond: G` -/

section Frailty

/-- A one-parameter frailty transform family `G_θ` with positive derivative `g_θ = ∂_x G_θ`
on `Θ × [0, ∞)` and `G_θ(0) = 0`. -/
structure FrailtyFamily (Θ : Set ℝ) where
  /-- Frailty transform `G_θ(x) = -log E[exp(-ω x)]`. -/
  G : ℝ → ℝ → ℝ
  /-- Spatial derivative `g_θ(x) = ∂_x G_θ(x)`. -/
  g : ℝ → ℝ → ℝ
  G_zero : ∀ θ ∈ Θ, G θ 0 = 0
  g_pos : ∀ θ ∈ Θ, ∀ x, 0 ≤ x → 0 < g θ x
  hasDerivWithinAt_G : ∀ θ ∈ Θ, ∀ x, 0 ≤ x → HasDerivWithinAt (G θ) (g θ x) (Set.Ici 0) x

/-- Restrict a frailty family from `Θ₂` to a subset `Θ₁ ⊆ Θ₂`. -/
def FrailtyFamily.restrict {Θ₁ Θ₂ : Set ℝ} (F : FrailtyFamily Θ₂) (h : Θ₁ ⊆ Θ₂) :
    FrailtyFamily Θ₁ where
  G := F.G; g := F.g; G_zero θ hθ := F.G_zero θ (h hθ)
  g_pos θ hθ x hx := F.g_pos θ (h hθ) x hx
  hasDerivWithinAt_G θ hθ x hx := F.hasDerivWithinAt_G θ (h hθ) x hx
theorem FrailtyFamily.restrict_G {Θ₁ Θ₂ : Set ℝ} (F : FrailtyFamily Θ₂) (h : Θ₁ ⊆ Θ₂) :
    (F.restrict h).G = F.G := by rfl
@[simp] theorem FrailtyFamily.restrict_G_apply {Θ₁ Θ₂ : Set ℝ} (F : FrailtyFamily Θ₂)
    (h : Θ₁ ⊆ Θ₂) (θ x : ℝ) : (F.restrict h).G θ x = F.G θ x := by rfl
theorem FrailtyFamily.restrict_g {Θ₁ Θ₂ : Set ℝ} (F : FrailtyFamily Θ₂) (h : Θ₁ ⊆ Θ₂) :
    (F.restrict h).g = F.g := by rfl
@[simp] theorem FrailtyFamily.restrict_g_apply {Θ₁ Θ₂ : Set ℝ} (F : FrailtyFamily Θ₂)
    (h : Θ₁ ⊆ Θ₂) (θ x : ℝ) : (F.restrict h).g θ x = F.g θ x := by rfl

/-- The negative log-Laplace frailty transform `G(x) = -log E_{ω ∼ ω_law}[exp(-ω x)]`. -/
def laplaceFrailtyTransform (ω_law : Measure ℝ) (x : ℝ) : ℝ :=
  -Real.log (∫ w, Real.exp (-w * x) ∂ω_law)
theorem laplaceFrailtyTransform_def (ω_law : Measure ℝ) (x : ℝ) :
    laplaceFrailtyTransform ω_law x = -Real.log (∫ w, Real.exp (-w * x) ∂ω_law) := by rfl
theorem laplaceFrailtyTransform_dirac_one (x : ℝ) :
    laplaceFrailtyTransform (Measure.dirac 1) x = x := by simp [laplaceFrailtyTransform_def]

private lemma hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ContinuousOn g (Set.Icc 0 τ)) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Icc 0 τ) t := by
  rcases eq_or_lt_of_le hτ with rfl | hτp
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
  · have hi : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hc.integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
    have hsm : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 τ)) :=
      hc.aestronglyMeasurable measurableSet_Icc
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hm := mem_of_superset (Ioo_mem_nhdsGT hτp) Set.Ioo_subset_Icc_self
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0) hi
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsm hm)
        ((hc 0 ht).mono_of_mem_nhdsWithin hm)).mono Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le ht.2 with rfl | htτ
      · have hm := mem_of_superset (Ioc_mem_nhdsLE hτp) Set.Ioc_subset_Icc_self
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic t) (t := Set.Iic t)
          hi (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsm hm)
          ((hc t ht).mono_of_mem_nhdsWithin hm)).mono Set.Icc_subset_Iic_self
      · have hn := Icc_mem_nhds ht0 htτ
        exact (intervalIntegral.integral_hasDerivAt_right hi
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsm hn)
          (hc.continuousAt hn)).hasDerivWithinAt

/-- Cumulative baseline hazard `∫_0^t exp(h(s)) ds` in the PF scheme. -/
def pfCumBaseHazard (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (h s)
theorem pfCumBaseHazard_def (h : ℝ → ℝ) (t : ℝ) :
    pfCumBaseHazard h t = ∫ s in (0 : ℝ)..t, Real.exp (h s) := by rfl
@[simp] theorem pfCumBaseHazard_zero (h : ℝ → ℝ) : pfCumBaseHazard h 0 = 0 := by
  simp [pfCumBaseHazard_def]
theorem pfCumBaseHazard_nonneg (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pfCumBaseHazard h t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le
theorem hasDerivWithinAt_pfCumBaseHazard {h : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ContinuousOn h (Set.Icc 0 τ)) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    HasDerivWithinAt (pfCumBaseHazard h) (Real.exp (h t)) (Set.Icc 0 τ) t :=
  hasDerivWithinAt_integral_Icc hτ
    (Real.continuous_exp.continuousOn.comp hc (Set.mapsTo_univ _ _)) ht

/-- Conditional cumulative hazard `∫_0^t exp(ν(s, z)) ds` before frailty transform. -/
def fnCumHazard {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (ν (s, z))
theorem fnCumHazard_def {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fnCumHazard ν t z = ∫ s in (0 : ℝ)..t, Real.exp (ν (s, z)) := by rfl
@[simp] theorem fnCumHazard_zero {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : fnCumHazard ν 0 z = 0 := by simp [fnCumHazard_def]
theorem fnCumHazard_nonneg {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ fnCumHazard ν t z :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le
theorem fnCumHazard_mono {d : ℕ} (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (z : EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn (fun u ↦ ν (u, z)) (Set.Icc 0 t)) :
    fnCumHazard ν s z ≤ fnCumHazard ν t z := by
  have hii {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ t) :
      IntervalIntegrable (fun u ↦ Real.exp (ν (u, z))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((Real.continuous_exp.continuousOn.comp hc (Set.mapsTo_univ _ _)).integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  rw [fnCumHazard_def, fnCumHazard_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hii hs le_rfl hst) (hii hst hs le_rfl)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hst fun _ _ ↦ (Real.exp_pos _).le)
theorem hasDerivWithinAt_fnCumHazard {d : ℕ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ)) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    HasDerivWithinAt (fun u ↦ fnCumHazard ν u z) (Real.exp (ν (t, z))) (Set.Icc 0 τ) t :=
  hasDerivWithinAt_integral_Icc hτ
    (Real.continuous_exp.continuousOn.comp hc (Set.mapsTo_univ _ _)) ht
theorem pfCumBaseHazard_mul_eq_fnCumHazard {d : ℕ} (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Real.exp (m z) * pfCumBaseHazard h t = fnCumHazard (fun p ↦ h p.1 + m p.2) t z := by
  simp only [pfCumBaseHazard_def, fnCumHazard_def, Real.exp_add, mul_comm (Real.exp (h _))]
  rw [← intervalIntegral.integral_const_mul]

/-- Conditional cumulative hazard `Λ(t | Z) = G_θ(∫_0^t exp(ν(s, Z)) ds)` in the FN scheme. -/
def frailtyCumHazard {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F.G θ (fnCumHazard ν t z)
/-- Conditional survival function `S(t | Z) = exp(-G_θ(∫_0^t exp(ν(s, Z)) ds))`. -/
def frailtySurv {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-frailtyCumHazard F ν θ t z)
/-- Conditional cumulative hazard `Λ_PF(t | Z) = G_θ(exp(m(Z)) ∫_0^t exp(h(s)) ds)`. -/
def pfFrailtyCumHazard {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F.G θ (Real.exp (m z) * pfCumBaseHazard h t)
/-- Conditional survival function `S_PF(t | Z) = exp(-Λ_PF(t | Z))`. -/
def pfFrailtySurv {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-pfFrailtyCumHazard F h m θ t z)
theorem frailtyCumHazard_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    frailtyCumHazard F ν θ t z = F.G θ (fnCumHazard ν t z) := by rfl
theorem frailtySurv_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    frailtySurv F ν θ t z = Real.exp (-frailtyCumHazard F ν θ t z) := by rfl
theorem pfFrailtyCumHazard_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtyCumHazard F h m θ t z = F.G θ (Real.exp (m z) * pfCumBaseHazard h t) := by rfl
theorem pfFrailtySurv_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv F h m θ t z = Real.exp (-pfFrailtyCumHazard F h m θ t z) := by rfl
theorem pfFrailtySurv_eq_frailtySurv {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv F h m θ t z = frailtySurv F (fun p ↦ h p.1 + m p.2) θ t z := by
  simp [pfFrailtySurv_def, frailtySurv_def, pfFrailtyCumHazard_def, frailtyCumHazard_def,
    pfCumBaseHazard_mul_eq_fnCumHazard]
theorem frailtySurv_zero {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {θ : ℝ} (hθ : θ ∈ Θ) (z : EuclideanSpace ℝ (Fin d)) :
    frailtySurv F ν θ 0 z = 1 := by simp [frailtySurv_def, frailtyCumHazard_def, F.G_zero θ hθ]
theorem frailtySurv_pos {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 < frailtySurv F ν θ t z := Real.exp_pos _

/-- Condition 4.5 (`cond: G`): `Θ = [θ_min, θ_max]` is a nonempty compact interval, `0 < B`,
and `G_θ`, `∂_θ G_θ`, `∂_x G_θ = g_θ`, `log g_θ`, `∂_θ log g_θ`, and `∂_x log g_θ` are
uniformly bounded on `Θ × [0, B]`. -/
structure CondG {Θ : Set ℝ} (F : FrailtyFamily Θ) (B : ℝ) : Prop where
  B_pos : 0 < B
  theta_interval : ∃ θ_min θ_max : ℝ, θ_min ≤ θ_max ∧ Θ = Set.Icc θ_min θ_max
  exists_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      |F.G θ x| ≤ C ∧ |F.g θ x| ≤ C ∧ |Real.log (F.g θ x)| ≤ C) ∧
    (∃ G_dθ : ℝ → ℝ → ℝ, ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun t ↦ F.G t x) (G_dθ θ x) Θ θ ∧ |G_dθ θ x| ≤ C) ∧
    (∃ logg_dθ : ℝ → ℝ → ℝ, ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun t ↦ Real.log (F.g t x)) (logg_dθ θ x) Θ θ ∧ |logg_dθ θ x| ≤ C) ∧
    (∃ logg_dx : ℝ → ℝ → ℝ, ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun u ↦ Real.log (F.g θ u)) (logg_dx θ x) (Set.Icc 0 B) x ∧
        |logg_dx θ x| ≤ C)
theorem CondG.isCompact_theta {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ}
    (hG : CondG F B) : IsCompact Θ := by
  obtain ⟨_, _, _, rfl⟩ := hG.theta_interval; exact isCompact_Icc
theorem CondG.convex_theta {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ}
    (hG : CondG F B) : Convex ℝ Θ := by
  obtain ⟨a, b, _, rfl⟩ := hG.theta_interval; exact convex_Icc a b
theorem CondG.nonempty_theta {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ}
    (hG : CondG F B) : Θ.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := hG.theta_interval; exact ⟨a, Set.left_mem_Icc.mpr hab⟩
theorem CondG.continuousOn_g {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ}
    (hG : CondG F B) {θ : ℝ} (hθ : θ ∈ Θ) : ContinuousOn (F.g θ) (Set.Icc 0 B) := by
  obtain ⟨_, _, _, _, _, ⟨logg_dx, hdx⟩⟩ := hG.exists_bound
  exact (Real.continuous_exp.continuousOn.comp
    (fun u hu ↦ (hdx θ hθ u hu).1.continuousWithinAt) (Set.mapsTo_univ _ _)).congr
    fun u hu ↦ (Real.exp_log (F.g_pos θ hθ u hu.1)).symm

private lemma lipschitz_two_of_deriv {Θ : Set ℝ} (hcv : Convex ℝ Θ) {B C : ℝ}
    {φ φ_dθ φ_dx : ℝ → ℝ → ℝ}
    (hdθ : ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun t ↦ φ t x) (φ_dθ θ x) Θ θ ∧ |φ_dθ θ x| ≤ C)
    (hdx : ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun u ↦ φ θ u) (φ_dx θ x) (Set.Icc 0 B) x ∧ |φ_dx θ x| ≤ C)
    {θ₁ θ₂ x₁ x₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx₁ : x₁ ∈ Set.Icc 0 B) (hx₂ : x₂ ∈ Set.Icc 0 B) :
    |φ θ₁ x₁ - φ θ₂ x₂| ≤ C * (|θ₁ - θ₂| + |x₁ - x₂|) := by
  have h1 : |φ θ₁ x₁ - φ θ₂ x₁| ≤ C * |θ₁ - θ₂| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hdθ t ht x₁ hx₁).1) (fun t ht ↦ (hdθ t ht x₁ hx₁).2) hθ₂ hθ₁
  have h2 : |φ θ₂ x₁ - φ θ₂ x₂| ≤ C * |x₁ - x₂| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hdx θ₂ hθ₂ u hu).1) (fun u hu ↦ (hdx θ₂ hθ₂ u hu).2) hx₂ hx₁
  linarith [abs_sub_le (φ θ₁ x₁) (φ θ₂ x₁) (φ θ₂ x₂)]

theorem CondG.lipschitz_G {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ x₁ ∈ Set.Icc 0 B, ∀ x₂ ∈ Set.Icc 0 B,
      |F.G θ₁ x₁ - F.G θ₂ x₂| ≤ C * (|θ₁ - θ₂| + |x₁ - x₂|) := by
  obtain ⟨C, hC0, hval, ⟨_, hdθ⟩, _, _⟩ := hG.exists_bound
  exact ⟨C, hC0, fun θ₁ hθ₁ θ₂ hθ₂ x₁ hx₁ x₂ hx₂ ↦
    lipschitz_two_of_deriv hG.convex_theta hdθ (fun θ hθ u (hu : u ∈ Set.Icc 0 B) ↦
      ⟨(F.hasDerivWithinAt_G θ hθ u hu.1).mono Set.Icc_subset_Ici_self, (hval θ hθ u hu).2.1⟩)
      hθ₁ hθ₂ hx₁ hx₂⟩

theorem CondG.lipschitz_log_g {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ x₁ ∈ Set.Icc 0 B, ∀ x₂ ∈ Set.Icc 0 B,
      |Real.log (F.g θ₁ x₁) - Real.log (F.g θ₂ x₂)| ≤ C * (|θ₁ - θ₂| + |x₁ - x₂|) := by
  obtain ⟨C, hC0, _, _, ⟨_, hdθ⟩, ⟨_, hdx⟩⟩ := hG.exists_bound
  exact ⟨C, hC0, fun θ₁ hθ₁ θ₂ hθ₂ x₁ hx₁ x₂ hx₂ ↦
    lipschitz_two_of_deriv hG.convex_theta hdθ hdx hθ₁ hθ₂ hx₁ hx₂⟩

end Frailty

/-! ### 3. Appendix A Frailty Specifications, Regularity, and Specializations -/

section Examples

private lemma nonneg_on_Icc_of_deriv_nonneg {φ φ' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h0 : φ 0 = 0)
    (hd : ∀ s ∈ Set.Icc 0 u, HasDerivAt φ (φ' s) s) (hnn : ∀ s ∈ Set.Icc 0 u, 0 ≤ φ' s) :
    0 ≤ φ u := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hnn s (interior_subset hs))
  simpa [h0] using hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu

private lemma hasDerivWithinAt_mul_scale {phi phi' : ℝ → ℝ} {x c : ℝ} (hx : 0 ≤ x)
    (hd : ∀ u, 0 ≤ u → HasDerivWithinAt phi (phi' u) (Set.Ici 0) u) (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivWithinAt (fun t ↦ c * phi (t * x)) (c * x * phi' (θ * x)) (Set.Ici 0) θ :=
  ((((hd (θ * x) (mul_nonneg hθ hx)).comp θ
    (by simpa using ((hasDerivAt_id' θ).mul_const x).hasDerivWithinAt)
    (fun _ ht ↦ mul_nonneg ht hx)).const_mul c).congr_deriv (by ring)).congr
    (fun _ _ ↦ rfl) rfl

private def secantPhi (F F' : ℝ → ℝ) (u : ℝ) : ℝ := if u = 0 then F' 0 else F u / u
private def secantPhiDeriv (F F' F'' : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u = 0 then F'' 0 / 2 else (u * F' u - F u) / u ^ 2

private lemma smooth_secant_props {F F' F'' : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF' : ∀ u, 0 ≤ u → HasDerivAt F (F' u) u) (hF'' : ∀ u, 0 ≤ u → HasDerivAt F' (F'' u) u)
    (hF''_cont : ContinuousWithinAt F'' (Set.Ici 0) 0) :
    (∀ u, 0 ≤ u → ∃ s ∈ Set.Icc 0 u, secantPhi F F' u = F' s) ∧
    (∀ u m M, 0 ≤ u → (∀ s ∈ Set.Icc 0 u, m ≤ F'' s ∧ F'' s ≤ M) →
      m / 2 ≤ secantPhiDeriv F F' F'' u ∧ secantPhiDeriv F F' F'' u ≤ M / 2) ∧
    (∀ u, 0 ≤ u →
      HasDerivWithinAt (secantPhi F F') (secantPhiDeriv F F' F'' u) (Set.Ici 0) u) := by
  have h1 (u : ℝ) (hu : 0 ≤ u) : ∃ s ∈ Set.Icc 0 u, secantPhi F F' u = F' s := by
    by_cases h0 : u = 0
    · exact ⟨0, Set.left_mem_Icc.mpr hu, by simp [secantPhi, h0]⟩
    · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope F F' (lt_of_le_of_ne hu (Ne.symm h0))
        (fun s hs ↦ (hF' s hs.1).continuousAt.continuousWithinAt) fun s hs ↦ hF' s hs.1.le
      exact ⟨s, Set.Ioo_subset_Icc_self hs, by simp [secantPhi, h0, hsl, hF0]⟩
  have h3 (u m M : ℝ) (hu : 0 ≤ u) (hb : ∀ s ∈ Set.Icc 0 u, m ≤ F'' s ∧ F'' s ≤ M) :
      m / 2 ≤ secantPhiDeriv F F' F'' u ∧ secantPhiDeriv F F' F'' u ≤ M / 2 := by
    by_cases h0 : u = 0
    · subst h0; have := hb 0 (Set.left_mem_Icc.mpr le_rfl)
      exact ⟨by simp [secantPhiDeriv]; linarith, by simp [secantPhiDeriv]; linarith⟩
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
      have hlo := nonneg_on_Icc_of_deriv_nonneg (φ := fun s ↦ s * F' s - F s - m * s ^ 2 / 2)
        (φ' := fun s ↦ s * (F'' s - m)) hu (by simp [hF0])
        (fun s hs ↦ ((((hasDerivAt_id' s).mul (hF'' s hs.1)).sub (hF' s hs.1)).sub
          (((hasDerivAt_pow 2 s).const_mul m).div_const 2)).congr_deriv (by ring))
        fun s hs ↦ mul_nonneg hs.1 (sub_nonneg.mpr (hb s hs).1)
      have hhi := nonneg_on_Icc_of_deriv_nonneg (φ := fun s ↦ M * s ^ 2 / 2 - (s * F' s - F s))
        (φ' := fun s ↦ s * (M - F'' s)) hu (by simp [hF0])
        (fun s hs ↦ ((((hasDerivAt_pow 2 s).const_mul M).div_const 2).sub
          (((hasDerivAt_id' s).mul (hF'' s hs.1)).sub (hF' s hs.1))).congr_deriv (by ring))
        fun s hs ↦ mul_nonneg hs.1 (sub_nonneg.mpr (hb s hs).2)
      simp only [secantPhiDeriv, h0, ↓reduceIte]
      exact ⟨(le_div_iff₀ (sq_pos_of_pos hup)).mpr (by linarith),
        (div_le_iff₀ (sq_pos_of_pos hup)).mpr (by linarith)⟩
  refine ⟨h1, h3, fun u hu ↦ ?_⟩
  by_cases h0 : u = 0
  · subst h0; rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF''_cont (ε / 2) (half_pos hε)
    refine ⟨δ, hδ0, fun t ht htd ↦ ?_⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
    have hd_pos {r : ℝ} (hr : 0 < r) :
        HasDerivAt (secantPhi F F') (secantPhiDeriv F F' F'' r) r :=
      (((hF' r hr.le).div (hasDerivAt_id' r) hr.ne').congr_deriv
        (by simp [secantPhiDeriv, hr.ne']; ring)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hr) fun _ h ↦ by simp [secantPhi, h.ne'])
    have hcont : ContinuousOn (secantPhi F F') (Set.Icc 0 t) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have heq : Set.Icc 0 t = insert 0 (Set.Ioc 0 t) := Set.ext fun x ↦
          ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, h2⟩),
            by rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, ht0.le⟩, ⟨h1.le, h2⟩]⟩
        rw [heq, continuousWithinAt_insert_self]; dsimp only [ContinuousWithinAt]
        simp only [secantPhi, ite_true]
        refine ((hF' 0 le_rfl).tendsto_slope_zero.mono_left (nhdsWithin_mono 0 (s := Set.Ioc 0 t)
          (t := ({0} : Set ℝ)ᶜ) fun _ hx ↦ hx.1.ne')).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs'
        simp [secantPhi, hF0, hs'.1.ne', div_eq_inv_mul]
      · exact (hd_pos hs0).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope _ _ ht0 hcont fun r hr ↦ hd_pos hr.1
    obtain ⟨hlo, hhi⟩ := h3 s (F'' 0 - ε / 2) (F'' 0 + ε / 2) hs.1.le fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | _
      · exact ⟨by linarith, by linarith⟩
      · have hd := hδ hr.1 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
          exact (hr.2.trans hs.2.le).trans_lt htd)
        rw [Real.dist_eq, abs_lt] at hd; exact ⟨by linarith, by linarith⟩
    rw [slope_def_field, ← hsl, Real.dist_eq, abs_lt]
    simp only [secantPhiDeriv, ite_true] at hlo hhi ⊢; exact ⟨by linarith, by linarith⟩
  · have hd : HasDerivAt (fun s ↦ F s / s) (secantPhiDeriv F F' F'' u) u :=
      ((hF' u hu).div (hasDerivAt_id' u) h0).congr_deriv (by simp [secantPhiDeriv, h0]; ring)
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hu
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_le_of_ne hu (Ne.symm h0)))]
      with s hs; simp [secantPhi, hs.ne']

private def phiGamma (u : ℝ) : ℝ := secantPhi (fun s ↦ Real.log (1 + s)) (fun s ↦ (1 + s)⁻¹) u
private def phiGammaDeriv (u : ℝ) : ℝ :=
  secantPhiDeriv (fun s ↦ Real.log (1 + s)) (fun s ↦ (1 + s)⁻¹) (fun s ↦ -((1 + s) ^ 2)⁻¹) u
private lemma phiGamma_props :
    (∀ u, 0 ≤ u → 0 ≤ phiGamma u ∧ phiGamma u ≤ 1) ∧
    (∀ u, 0 ≤ u → HasDerivWithinAt phiGamma (phiGammaDeriv u) (Set.Ici 0) u ∧
      |phiGammaDeriv u| ≤ 1 / 2) := by
  obtain ⟨h1, h3, hd⟩ := smooth_secant_props (F := fun u ↦ Real.log (1 + u))
    (F' := fun u ↦ (1 + u)⁻¹) (F'' := fun u ↦ -((1 + u) ^ 2)⁻¹) (by simp)
    (fun u hu ↦
      (((hasDerivAt_id' u).const_add 1).log (by linarith)).congr_deriv (by simp [one_div]))
    (fun u hu ↦ (((hasDerivAt_id' u).const_add 1).inv (by linarith)).congr_deriv
      (by rw [neg_div, one_div]))
    (ContinuousWithinAt.neg (ContinuousAt.continuousWithinAt (by fun_prop (disch := norm_num))))
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ⟨hd u hu, ?_⟩⟩
  · obtain ⟨s, hs, hv⟩ := h1 u hu; dsimp only [phiGamma]; rw [hv]
    exact ⟨inv_nonneg.mpr (by linarith [hs.1]), inv_le_one_of_one_le₀ (by linarith [hs.1])⟩
  · obtain ⟨hlo, hhi⟩ := h3 u (-1) 0 hu fun s hs ↦
      ⟨by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hs.1]) : 1 ≤ (1 + s) ^ 2)],
        neg_nonpos.mpr (by positivity)⟩
    dsimp only [phiGammaDeriv]; rw [abs_le]; constructor <;> linarith

private def phiExp (u : ℝ) : ℝ := secantPhi (fun s ↦ Real.exp s - 1) Real.exp u
private def phiExpDeriv (u : ℝ) : ℝ := secantPhiDeriv (fun s ↦ Real.exp s - 1) Real.exp Real.exp u
private lemma phiExp_props :
    (∀ u, 0 ≤ u → 0 ≤ phiExp u ∧ phiExp u ≤ Real.exp u) ∧
    (∀ u, 0 ≤ u → HasDerivWithinAt phiExp (phiExpDeriv u) (Set.Ici 0) u ∧
      0 ≤ phiExpDeriv u ∧ phiExpDeriv u ≤ Real.exp u) := by
  obtain ⟨h1, h3, hd⟩ := smooth_secant_props (F := fun u ↦ Real.exp u - 1) (F' := Real.exp)
    (F'' := Real.exp) (by simp) (fun u _ ↦ (hasDerivAt_exp u).sub_const 1)
    (fun u _ ↦ hasDerivAt_exp u) Real.continuous_exp.continuousWithinAt
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ⟨hd u hu, ?_⟩⟩
  · obtain ⟨s, hs, hv⟩ := h1 u hu; dsimp only [phiExp]; rw [hv]
    exact ⟨(Real.exp_pos s).le, Real.exp_le_exp.mpr hs.2⟩
  · obtain ⟨hlo, hhi⟩ := h3 u 0 (Real.exp u) hu fun s hs ↦
      ⟨(Real.exp_pos s).le, Real.exp_le_exp.mpr hs.2⟩
    dsimp only [phiExpDeriv]; exact ⟨by linarith, by linarith [Real.exp_pos u]⟩

private def phiRpow (α u : ℝ) : ℝ :=
  secantPhi (fun s ↦ ((1 + s) ^ α - 1) / α) (fun s ↦ (1 + s) ^ (α - 1)) u
private def phiRpowDeriv (α u : ℝ) : ℝ :=
  secantPhiDeriv (fun s ↦ ((1 + s) ^ α - 1) / α) (fun s ↦ (1 + s) ^ (α - 1))
    (fun s ↦ (α - 1) * (1 + s) ^ (α - 2)) u
private lemma phiRpow_props {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ u, 0 ≤ u → 0 ≤ phiRpow α u ∧ phiRpow α u ≤ 1) ∧
    (∀ u, 0 ≤ u → HasDerivWithinAt (phiRpow α) (phiRpowDeriv α u) (Set.Ici 0) u ∧
      |phiRpowDeriv α u| ≤ (1 - α) / 2) := by
  obtain ⟨h1, h3, hd⟩ := smooth_secant_props (F := fun u ↦ ((1 + u) ^ α - 1) / α)
    (F' := fun u ↦ (1 + u) ^ (α - 1)) (F'' := fun u ↦ (α - 1) * (1 + u) ^ (α - 2)) (by simp)
    (fun u hu ↦ ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl (by linarith))).comp u
      ((hasDerivAt_id' u).const_add 1)).sub_const 1).div_const α).congr_deriv
      (by field_simp [hα0.ne']))
    (fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (by linarith))).comp u
      ((hasDerivAt_id' u).const_add 1)).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; ring))
    (continuousWithinAt_const.mul ((ContinuousAt.continuousWithinAt (by fun_prop)).rpow_const
      (Or.inl (by norm_num))))
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ⟨hd u hu, ?_⟩⟩
  · obtain ⟨s, hs, hv⟩ := h1 u hu; dsimp only [phiRpow]; rw [hv]
    exact ⟨(Real.rpow_pos_of_pos (by linarith [hs.1]) _).le,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by linarith)⟩
  · obtain ⟨hlo, hhi⟩ := h3 u (-(1 - α)) 0 hu fun s hs ↦ by
      have hle : (1 + s) ^ (α - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by linarith)
      have hnn : 0 ≤ (1 + s) ^ (α - 2) := (Real.rpow_pos_of_pos (by linarith [hs.1]) _).le
      constructor <;> nlinarith
    dsimp only [phiRpowDeriv]; rw [abs_le]; constructor <;> linarith

private lemma hasDerivAt_neg_r_log_linear {c r a b₀ : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb₀ : 0 ≤ b₀) {g : ℝ → ℝ} (hg : ∀ b, g b = (1 + a * b / c) ^ (-r)) :
    HasDerivAt (fun b ↦ Real.log (g b)) (-r * a / (c + a * b₀)) b₀ := by
  have harg : 0 < 1 + a * b₀ / c := by have := div_nonneg (mul_nonneg ha hb₀) hc.le; linarith
  have hlin : HasDerivAt (fun b ↦ 1 + a * b / c) (a / c) b₀ := by
    simpa using (((hasDerivAt_id' b₀).const_mul a).div_const c).const_add 1
  have hc_eq : (fun b ↦ Real.log (g b)) =ᶠ[𝓝 b₀] fun b ↦ -r * Real.log (1 + a * b / c) := by
    rcases eq_or_lt_of_le ha with rfl | hap
    · filter_upwards with b; simp [hg b]
    · filter_upwards [eventually_gt_nhds (by rw [div_lt_iff₀ hap]; nlinarith : -c / a < b₀)]
        with b hb
      have hcb : -c < a * b := by rw [mul_comm]; exact (div_lt_iff₀ hap).mp hb
      rw [hg b, Real.log_rpow (by rw [one_add_div hc.ne']; exact div_pos (by linarith) hc)]
  exact (((hlin.log harg.ne').const_mul (-r)).congr_of_eventuallyEq hc_eq).congr_deriv
    (by field_simp [hc.ne'])

private lemma condG_igg_scale {Θ : Set ℝ} {F : FrailtyFamily Θ} {θ_min θ_max B c r K : ℝ}
    (hθ0 : 0 ≤ θ_min) (hθ : θ_min ≤ θ_max) (hΘ : Θ = Set.Icc θ_min θ_max)
    (hB : 0 < B) (hc : 0 < c) (hr : 0 < r) {phi phi' : ℝ → ℝ}
    (hbnd : ∀ u, 0 ≤ u → 0 ≤ phi u ∧ phi u ≤ 1)
    (hder : ∀ u, 0 ≤ u → HasDerivWithinAt phi (phi' u) (Set.Ici 0) u ∧ |phi' u| ≤ K)
    (hG : ∀ θ x, F.G θ x = x * phi (θ * x / c))
    (hg : ∀ θ x, F.g θ x = (1 + θ * x / c) ^ (-r)) : CondG F B := by
  have hθm0 : 0 ≤ θ_max := hθ0.trans hθ
  let Mlog : ℝ := r * Real.log (1 + θ_max * B / c)
  have hMlog : 0 ≤ Mlog := mul_nonneg hr.le
    (Real.log_nonneg (by have := div_nonneg (mul_nonneg hθm0 hB.le) hc.le; linarith))
  let C : ℝ := max (max B (B ^ 2 / c * K)) (max 1 (Mlog + max (r * B / c) (r * θ_max / c)))
  have hdiv_le {a M : ℝ} (ha : 0 ≤ a) (haM : a ≤ M)
      (hM : r * M / c ≤ max (r * B / c) (r * θ_max / c)) {θ x : ℝ} (hθn : 0 ≤ θ) (hx0 : 0 ≤ x) :
      |(-r * a / (c + θ * x))| ≤ C := by
    have hden : 0 < c + θ * x := by nlinarith
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hr, abs_of_nonneg ha, abs_of_pos hden]
    exact (div_le_div₀ (mul_nonneg hr.le (ha.trans haM)) (mul_le_mul_of_nonneg_left haM hr.le) hc
      (by nlinarith)).trans (le_trans (hM.trans (le_add_of_nonneg_left hMlog))
        ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨hB, ⟨θ_min, θ_max, hθ, hΘ⟩, C, le_trans (by positivity) (le_max_left _ _), ?_,
    ⟨fun θ x ↦ (x ^ 2 / c) * phi' (θ * x / c), ?_⟩,
    ⟨fun θ x ↦ -r * x / (c + θ * x), ?_⟩, ⟨fun θ x ↦ -r * θ / (c + θ * x), ?_⟩⟩
  · intro θ hθm x hx; rw [hΘ] at hθm; have hθn : 0 ≤ θ := hθ0.trans hθm.1
    have harg0 : 0 ≤ θ * x / c := div_nonneg (mul_nonneg hθn hx.1) hc.le
    have hphi := hbnd _ harg0
    have h1le : 1 + θ * x / c ≤ 1 + θ_max * B / c := by
      linarith [div_le_div_of_nonneg_right (mul_le_mul hθm.2 hx.2 hx.1 hθm0) hc.le]
    refine ⟨?_, ?_, ?_⟩
    · rw [hG θ x, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hphi.1]
      exact (mul_le_of_le_one_right hx.1 hphi.2).trans
        (hx.2.trans ((le_max_left B _).trans (le_max_left _ _)))
    · rw [hg θ x, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hg θ x, Real.log_rpow (by linarith), abs_mul, abs_neg, abs_of_pos hr,
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact ((mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h1le) hr.le).trans
        (le_add_of_nonneg_right (le_trans (by positivity) (le_max_left _ _)))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · intro θ hθm x hx; rw [hΘ] at hθm; have hθn : 0 ≤ θ := hθ0.trans hθm.1
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ t * x / c) (x / c) (Set.Ici 0) θ := by
      simpa using (((hasDerivAt_id' θ).mul_const x).div_const c).hasDerivWithinAt
    have ha0 : 0 ≤ θ * x / c := div_nonneg (mul_nonneg hθn hx.1) hc.le
    have hd :=
      ((hder _ ha0).1.comp θ hlin fun _ ht ↦ div_nonneg (mul_nonneg ht hx.1) hc.le).const_mul x
    refine ⟨((hd.mono (by rw [hΘ]; exact fun _ ht ↦ hθ0.trans ht.1)).congr
      (fun t _ ↦ hG t x) (hG θ x)).congr_deriv (by ring), ?_⟩
    rw [abs_mul, abs_div, abs_sq, abs_of_pos hc]
    exact (mul_le_mul (div_le_div_of_nonneg_right (sq_le_sq' (by linarith [hx.1]) hx.2) hc.le)
      (hder _ ha0).2 (abs_nonneg _) (by positivity)).trans
      ((le_max_right B _).trans (le_max_left _ _))
  · intro θ hθm x hx; rw [hΘ] at hθm; have hθn : 0 ≤ θ := hθ0.trans hθm.1
    refine ⟨(hasDerivAt_neg_r_log_linear (r := r) (g := fun t ↦ F.g t x) hc hx.1 hθn
      (fun t ↦ by rw [hg t x, mul_comm])).hasDerivWithinAt.congr_deriv (by ring),
      hdiv_le hx.1 hx.2 (le_max_left _ _) hθn hx.1⟩
  · intro θ hθm x hx; rw [hΘ] at hθm; have hθn : 0 ≤ θ := hθ0.trans hθm.1
    refine ⟨(hasDerivAt_neg_r_log_linear (r := r) (g := fun u ↦ F.g θ u) hc hθn hx.1
      (fun u ↦ hg θ u)).hasDerivWithinAt, hdiv_le hθn hθm.2 (le_max_right _ _) hθn hx.1⟩

/-- Gamma frailty family: `G_θ(x) = θ⁻¹ log(1 + θ x)` for `θ > 0` and `G_0(x) = x`. -/
def gammaFrailty : FrailtyFamily (Set.Ici 0) where
  G θ x := if θ = 0 then x else Real.log (1 + θ * x) / θ
  g θ x := (1 + θ * x)⁻¹
  G_zero θ _ := by split_ifs <;> simp
  g_pos θ hθ x hx := inv_pos.mpr (by nlinarith [hθ.out])
  hasDerivWithinAt_G θ hθ x hx := by
    have hpos : 0 < 1 + θ * x := by nlinarith [hθ.out]
    by_cases h0 : θ = 0
    · subst h0; exact ((hasDerivAt_id' x).hasDerivWithinAt.congr
        (fun u _ ↦ by simp) (by simp)).congr_deriv (by simp)
    · exact ((((((hasDerivAt_id' x).const_mul θ).const_add 1).log hpos.ne').div_const
        θ).hasDerivWithinAt.congr (fun u _ ↦ by simp [h0]) (by simp [h0])).congr_deriv
        (by field_simp [h0])
@[simp] theorem gammaFrailty_G (θ x : ℝ) :
    gammaFrailty.G θ x = if θ = 0 then x else Real.log (1 + θ * x) / θ := by rfl
@[simp] theorem gammaFrailty_g (θ x : ℝ) : gammaFrailty.g θ x = (1 + θ * x)⁻¹ := by rfl

/-- Restricted Gamma frailty family on `Set.Icc θ_min θ_max` (`0 ≤ θ_min`). -/
def gammaFrailtyOn {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max : ℝ) :
    FrailtyFamily (Set.Icc θ_min θ_max) :=
  gammaFrailty.restrict fun _ ht ↦ hθ.trans ht.1
@[simp] theorem gammaFrailtyOn_G {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max θ x : ℝ) :
    (gammaFrailtyOn hθ θ_max).G θ x = gammaFrailty.G θ x := by rfl
@[simp] theorem gammaFrailtyOn_g {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max θ x : ℝ) :
    (gammaFrailtyOn hθ θ_max).g θ x = gammaFrailty.g θ x := by rfl

theorem integral_id_gammaMeasure_frailty {θ : ℝ} (hθ : 0 < θ) :
    ∫ w, w ∂(gammaMeasure θ⁻¹ θ⁻¹) = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (inv_pos.mpr hθ) (inv_pos.mpr hθ),
    div_self (inv_pos.mpr hθ).ne']
theorem variance_id_gammaMeasure_frailty {θ : ℝ} (hθ : 0 < θ) :
    variance id (gammaMeasure θ⁻¹ θ⁻¹) = θ := by
  rw [TauCeti.Probability.variance_id_gammaMeasure (inv_pos.mpr hθ) (inv_pos.mpr hθ)]
  field_simp [hθ.ne']

/-- Laplace-transform derivation of Gamma frailty via
`TauCeti.Probability.cgf_id_gammaMeasure`. -/
theorem laplaceFrailtyTransform_gammaMeasure {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    laplaceFrailtyTransform (gammaMeasure θ⁻¹ θ⁻¹) x = gammaFrailty.G θ x := by
  have hi : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hcgf := TauCeti.Probability.cgf_id_gammaMeasure hi hi (by linarith : -x < θ⁻¹)
  have hlog : laplaceFrailtyTransform (gammaMeasure θ⁻¹ θ⁻¹) x =
      -cgf id (gammaMeasure θ⁻¹ θ⁻¹) (-x) := by
    simp [laplaceFrailtyTransform_def, cgf, mgf, mul_comm]
  rw [hlog, hcgf, gammaFrailty_G]; simp only [hθ.ne', ↓reduceIte]
  rw [show 1 - (-x) / θ⁻¹ = 1 + θ * x by field_simp [hθ.ne']; ring]; ring
theorem pfFrailtySurv_gammaFrailty_zero {d : ℕ} (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv gammaFrailty h m 0 t z =
      Real.exp (-(Real.exp (m z) * pfCumBaseHazard h t)) := by
  simp [pfFrailtySurv_def, pfFrailtyCumHazard_def]
theorem pfFrailtySurv_gammaFrailty_one {d : ℕ} (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv gammaFrailty h m 1 t z = (1 + Real.exp (m z) * pfCumBaseHazard h t)⁻¹ := by
  have hpos : 0 < 1 + Real.exp (m z) * pfCumBaseHazard h t := by
    have := pfCumBaseHazard_nonneg h ht; positivity
  simp [pfFrailtySurv_def, pfFrailtyCumHazard_def, Real.exp_neg, Real.exp_log hpos]

/-- Verification of Condition `cond: G` for `gammaFrailty` on `[θ_min, θ_max] × [0, B]`. -/
theorem condG_gammaFrailty {θ_min θ_max B : ℝ} (hθ0 : 0 ≤ θ_min) (hθ : θ_min ≤ θ_max)
    (hB : 0 < B) : CondG (gammaFrailtyOn hθ0 θ_max) B := by
  obtain ⟨hbnd, hder⟩ := phiGamma_props
  refine condG_igg_scale hθ0 hθ rfl hB one_pos one_pos hbnd hder ?_
    (fun _ _ ↦ by simp [Real.rpow_neg_one])
  intro t x; simp only [gammaFrailtyOn_G, gammaFrailty_G, div_one, phiGamma, secantPhi]
  by_cases ht : t = 0; · simp [ht]
  by_cases hx : x = 0; · simp [hx]
  simp only [ht, ↓reduceIte, mul_ne_zero ht hx]; field_simp [ht, hx]

/-- Box–Cox transformation frailty family: `G_θ(x) = ((1+x)^θ - 1)/θ` (`θ > 0`) and
`G_0(x) = log(1 + x)`. -/
def boxCoxFrailty : FrailtyFamily (Set.Ici 0) where
  G θ x := if θ = 0 then Real.log (1 + x) else ((1 + x) ^ θ - 1) / θ
  g θ x := (1 + x) ^ (θ - 1)
  G_zero θ _ := by split_ifs <;> simp
  g_pos θ _ x hx := Real.rpow_pos_of_pos (by linarith) _
  hasDerivWithinAt_G θ _ x hx := by
    have hpos : 0 < 1 + x := by linarith
    by_cases h0 : θ = 0
    · subst h0; exact ((((hasDerivAt_id' x).const_add 1).log hpos.ne').congr_deriv
        (by rw [zero_sub, Real.rpow_neg_one, one_div])).hasDerivWithinAt.congr
        (fun u _ ↦ by simp) (by simp)
    · exact (((((Real.hasDerivAt_rpow_const (p := θ) (Or.inl hpos.ne')).comp x
        ((hasDerivAt_id' x).const_add 1)).sub_const 1).div_const θ).hasDerivWithinAt.congr
        (fun u _ ↦ by simp [h0]) (by simp [h0])).congr_deriv (by field_simp [h0])
@[simp] theorem boxCoxFrailty_G (θ x : ℝ) :
    boxCoxFrailty.G θ x = if θ = 0 then Real.log (1 + x) else ((1 + x) ^ θ - 1) / θ := by rfl
@[simp] theorem boxCoxFrailty_g (θ x : ℝ) : boxCoxFrailty.g θ x = (1 + x) ^ (θ - 1) := by rfl

/-- Restricted Box–Cox frailty family on `Set.Icc θ_min θ_max` (`0 ≤ θ_min`). -/
def boxCoxFrailtyOn {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max : ℝ) :
    FrailtyFamily (Set.Icc θ_min θ_max) :=
  boxCoxFrailty.restrict fun _ ht ↦ hθ.trans ht.1
@[simp] theorem boxCoxFrailtyOn_G {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max θ x : ℝ) :
    (boxCoxFrailtyOn hθ θ_max).G θ x = boxCoxFrailty.G θ x := by rfl
@[simp] theorem boxCoxFrailtyOn_g {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max θ x : ℝ) :
    (boxCoxFrailtyOn hθ θ_max).g θ x = boxCoxFrailty.g θ x := by rfl
theorem pfFrailtySurv_boxCoxFrailty_zero {d : ℕ} (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv boxCoxFrailty h m 0 t z = (1 + Real.exp (m z) * pfCumBaseHazard h t)⁻¹ := by
  have hpos : 0 < 1 + Real.exp (m z) * pfCumBaseHazard h t := by
    have := pfCumBaseHazard_nonneg h ht; positivity
  simp [pfFrailtySurv_def, pfFrailtyCumHazard_def, Real.exp_neg, Real.exp_log hpos]
theorem pfFrailtySurv_boxCoxFrailty_one {d : ℕ} (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfFrailtySurv boxCoxFrailty h m 1 t z =
      Real.exp (-(Real.exp (m z) * pfCumBaseHazard h t)) := by
  simp [pfFrailtySurv_def, pfFrailtyCumHazard_def]

/-- Verification of Condition `cond: G` for `boxCoxFrailty` on `[θ_min, θ_max] × [0, B]`. -/
theorem condG_boxCoxFrailty {θ_min θ_max B : ℝ} (hθ0 : 0 ≤ θ_min) (hθ : θ_min ≤ θ_max)
    (hB : 0 < B) : CondG (boxCoxFrailtyOn hθ0 θ_max) B := by
  obtain ⟨hbnd, hder⟩ := phiExp_props
  let L : ℝ := Real.log (1 + B)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hθm0 : 0 ≤ θ_max := hθ0.trans hθ
  let E : ℝ := (1 + B) ^ θ_max
  let C : ℝ := max (max (L * E) (L ^ 2 * E)) (max E ((θ_max + 1) * (L + 1)))
  have hG_eq (t x : ℝ) (hx : 0 ≤ x) : (boxCoxFrailtyOn hθ0 θ_max).G t x =
      Real.log (1 + x) * phiExp (t * Real.log (1 + x)) := by
    have h1x : 0 < 1 + x := by linarith
    simp only [boxCoxFrailtyOn_G, boxCoxFrailty_G, phiExp, secantPhi]
    by_cases ht : t = 0; · simp [ht]
    by_cases ha : Real.log (1 + x) = 0
    · have hx0 : x = 0 := by
        linarith [(Real.log_eq_zero.mp ha).resolve_left h1x.ne' |>.resolve_right (by linarith)]
      simp [hx0]
    simp only [ht, ↓reduceIte, mul_ne_zero ht ha, Real.rpow_def_of_pos h1x,
      mul_comm (Real.log _) t]; field_simp [ht, ha]
  have hlog {x : ℝ} (hx : x ∈ Set.Icc 0 B) : 0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ L :=
    ⟨Real.log_nonneg (by linarith [hx.1]),
      Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hex {θ x : ℝ} (hθm : θ ∈ Set.Icc θ_min θ_max) (hx : x ∈ Set.Icc 0 B) :
      Real.exp (θ * Real.log (1 + x)) ≤ E :=
    (Real.exp_le_exp.mpr (mul_le_mul hθm.2 (hlog hx).2 (hlog hx).1 hθm0)).trans_eq
      (by dsimp [E]; rw [Real.rpow_def_of_pos (by linarith), mul_comm])
  refine ⟨hB, ⟨θ_min, θ_max, hθ, rfl⟩, C, le_trans (by positivity) (le_max_left _ _), ?_,
    ⟨fun θ x ↦ Real.log (1 + x) ^ 2 * phiExpDeriv (θ * Real.log (1 + x)), ?_⟩,
    ⟨fun _ x ↦ Real.log (1 + x), ?_⟩, ⟨fun θ x ↦ (θ - 1) / (1 + x), ?_⟩⟩
  · intro θ hθm x hx; have hθn : 0 ≤ θ := hθ0.trans hθm.1
    have h1x : 0 < 1 + x := by linarith [hx.1]
    obtain ⟨ha0, haL⟩ := hlog hx
    have hphi := hbnd (θ * Real.log (1 + x)) (mul_nonneg hθn ha0)
    refine ⟨?_, ?_, ?_⟩
    · rw [hG_eq θ x hx.1, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hphi.1]
      exact (mul_le_mul haL (hphi.2.trans (hex hθm hx)) hphi.1 hL0).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · simp only [boxCoxFrailtyOn_g, boxCoxFrailty_g, abs_of_pos (Real.rpow_pos_of_pos h1x _)]
      exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith)).trans
        ((Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) hθn).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hθm.2))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [boxCoxFrailtyOn_g, boxCoxFrailty_g, Real.log_rpow h1x, abs_mul,
        abs_of_nonneg ha0]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith [hθm.2]⟩)
        (by linarith [haL]) ha0 (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro θ hθm x hx; have hθn : 0 ≤ θ := hθ0.trans hθm.1; obtain ⟨ha0, haL⟩ := hlog hx
    have hd := (hasDerivWithinAt_mul_scale ha0 (fun u hu ↦ (hder u hu).1) θ hθn).congr
      (fun t _ ↦ hG_eq t x hx.1) (hG_eq θ x hx.1)
    refine ⟨(hd.mono (fun (_ : ℝ) (ht : _ ∈ Set.Icc θ_min θ_max) ↦
      hθ0.trans ht.1)).congr_deriv (by ring), ?_⟩
    have hphi' := (hder (θ * Real.log (1 + x)) (mul_nonneg hθn ha0)).2
    rw [abs_mul, abs_sq, abs_of_nonneg hphi'.1]
    exact (mul_le_mul (sq_le_sq' (by linarith) haL) (hphi'.2.trans (hex hθm hx)) hphi'.1
      (by positivity)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro θ _ x hx; have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd : HasDerivAt (fun t ↦ Real.log ((boxCoxFrailtyOn hθ0 θ_max).g t x))
        (Real.log (1 + x)) θ := by
      rw [show (fun t ↦ Real.log ((boxCoxFrailtyOn hθ0 θ_max).g t x)) =
        fun t ↦ (t - 1) * Real.log (1 + x) by ext t; simp [Real.log_rpow h1x]]
      simpa using ((hasDerivAt_id' θ).sub_const 1).mul_const (Real.log (1 + x))
    refine ⟨hd.hasDerivWithinAt, ?_⟩; rw [abs_of_nonneg (hlog hx).1]
    exact (hlog hx).2.trans (le_trans (by nlinarith : L ≤ (θ_max + 1) * (L + 1))
      ((le_max_right _ _).trans (le_max_right _ _)))
  · intro θ hθm x hx; have h1x : 0 < 1 + x := by linarith [hx.1]
    have hc : (fun u ↦ Real.log ((boxCoxFrailtyOn hθ0 θ_max).g θ u)) =ᶠ[𝓝 x]
        fun u ↦ (θ - 1) * Real.log (1 + u) :=
      Eventually.mono (eventually_gt_nhds (by linarith [hx.1] : (-1 : ℝ) < x)) fun u hu ↦ by
        simp [Real.log_rpow (by linarith : 0 < 1 + u)]
    have hd : HasDerivAt (fun u ↦ Real.log ((boxCoxFrailtyOn hθ0 θ_max).g θ u))
        ((θ - 1) / (1 + x)) x :=
      ((((hasDerivAt_id' x).const_add 1).log h1x.ne').const_mul
        (θ - 1)).congr_of_eventuallyEq hc |>.congr_deriv (by ring)
    refine ⟨hd.hasDerivWithinAt, ?_⟩; rw [abs_div, abs_of_pos h1x]
    exact ((div_le_self (abs_nonneg _) (by linarith [hx.1])).trans
      (abs_le.mpr ⟨by linarith [hθ0.trans hθm.1], by linarith [hθm.2]⟩)).trans
      ((le_mul_of_one_le_right (by linarith) (by linarith [hL0])).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

/-- `IGG(α)` frailty family for `α ∈ [0, 1)`. -/
def iggFrailty (α : ℝ) (hα : 0 ≤ α ∧ α < 1) : FrailtyFamily (Set.Ici 0) where
  G θ x := if α = 0 then gammaFrailty.G θ x else if θ = 0 then x
    else ((1 - α) / (α * θ)) * ((1 + θ * x / (1 - α)) ^ α - 1)
  g θ x := (1 + θ * x / (1 - α)) ^ (α - 1)
  G_zero θ _ := by split_ifs <;> simp
  g_pos θ hθ x hx := Real.rpow_pos_of_pos
    (by have := sub_pos.mpr hα.2; have := mul_nonneg hθ.out hx; positivity) _
  hasDerivWithinAt_G θ hθ x hx := by
    have h1a : 0 < 1 - α := sub_pos.mpr hα.2
    have harg : 0 < 1 + θ * x / (1 - α) := by have := mul_nonneg hθ.out hx; positivity
    by_cases hα0 : α = 0
    · subst hα0; exact ((gammaFrailty.hasDerivWithinAt_G θ hθ x hx).congr
        (fun u _ ↦ by simp) (by simp)).congr_deriv (by simp [Real.rpow_neg_one])
    · by_cases h0 : θ = 0
      · subst h0; exact ((hasDerivAt_id' x).hasDerivWithinAt.congr (fun u _ ↦ by simp [hα0])
          (by simp [hα0])).congr_deriv (by simp)
      · have hlin : HasDerivAt (fun u ↦ 1 + θ * u / (1 - α)) (θ / (1 - α)) x := by
          simpa using (((hasDerivAt_id' x).const_mul θ).div_const (1 - α)).const_add 1
        have hd := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl harg.ne')).comp x
          hlin).sub_const 1).const_mul ((1 - α) / (α * θ))
        exact (hd.hasDerivWithinAt.congr (fun u _ ↦ by simp [hα0, h0])
          (by simp [hα0, h0])).congr_deriv (by field_simp [hα0, h0, h1a.ne'])
@[simp] theorem iggFrailty_G (α : ℝ) (hα : 0 ≤ α ∧ α < 1) (θ x : ℝ) : (iggFrailty α hα).G θ x =
    if α = 0 then gammaFrailty.G θ x else if θ = 0 then x
    else ((1 - α) / (α * θ)) * ((1 + θ * x / (1 - α)) ^ α - 1) := by rfl
@[simp] theorem iggFrailty_g (α : ℝ) (hα : 0 ≤ α ∧ α < 1) (θ x : ℝ) :
    (iggFrailty α hα).g θ x = (1 + θ * x / (1 - α)) ^ (α - 1) := by rfl

/-- Restricted `IGG(α)` frailty family on `Set.Icc θ_min θ_max` (`0 ≤ θ_min`). -/
def iggFrailtyOn (α : ℝ) (hα : 0 ≤ α ∧ α < 1) {θ_min : ℝ} (hθ : 0 ≤ θ_min) (θ_max : ℝ) :
    FrailtyFamily (Set.Icc θ_min θ_max) :=
  (iggFrailty α hα).restrict fun _ ht ↦ hθ.trans ht.1
@[simp] theorem iggFrailtyOn_G (α : ℝ) (hα : 0 ≤ α ∧ α < 1) {θ_min : ℝ} (hθ : 0 ≤ θ_min)
    (θ_max θ x : ℝ) : (iggFrailtyOn α hα hθ θ_max).G θ x = (iggFrailty α hα).G θ x := by rfl
@[simp] theorem iggFrailtyOn_g (α : ℝ) (hα : 0 ≤ α ∧ α < 1) {θ_min : ℝ} (hθ : 0 ≤ θ_min)
    (θ_max θ x : ℝ) : (iggFrailtyOn α hα hθ θ_max).g θ x = (iggFrailty α hα).g θ x := by rfl
theorem iggFrailty_zero_G (h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1) (θ x : ℝ) :
    (iggFrailty 0 h0).G θ x = gammaFrailty.G θ x := by simp
theorem iggFrailty_zero_g (h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1) (θ x : ℝ) :
    (iggFrailty 0 h0).g θ x = gammaFrailty.g θ x := by simp [Real.rpow_neg_one]
theorem iggFrailty_half (h : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1) (θ x : ℝ) :
    (iggFrailty (1 / 2) h).G θ x =
      if θ = 0 then x else ((1 + 2 * θ * x) ^ (1 / 2 : ℝ) - 1) / θ := by
  by_cases h0 : θ = 0
  · simp [iggFrailty_G, h0]
  · simp only [one_div, iggFrailty_G, inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, h0]
    rw [show (1 - (2⁻¹ : ℝ)) / (2⁻¹ * θ) = θ⁻¹ by ring,
      show θ * x / (1 - (2⁻¹ : ℝ)) = 2 * θ * x by ring, div_eq_inv_mul]

/-- Verification of Condition `cond: G` for `iggFrailty α` on `[θ_min, θ_max] × [0, B]`. -/
theorem condG_iggFrailty (α : ℝ) (hα : 0 ≤ α ∧ α < 1) {θ_min θ_max B : ℝ}
    (hθ0 : 0 ≤ θ_min) (hθ : θ_min ≤ θ_max) (hB : 0 < B) :
    CondG (iggFrailtyOn α hα hθ0 θ_max) B := by
  by_cases hα0 : α = 0
  · subst hα0; obtain ⟨a, b, C, c, d, ⟨e, f⟩, ⟨g, h⟩, ⟨i, j⟩⟩ := condG_gammaFrailty hθ0 hθ hB
    have hG : (iggFrailtyOn 0 hα hθ0 θ_max).G = (gammaFrailtyOn hθ0 θ_max).G := by ext; simp
    have hg : (iggFrailtyOn 0 hα hθ0 θ_max).g = (gammaFrailtyOn hθ0 θ_max).g := by
      ext; simp [Real.rpow_neg_one]
    exact ⟨a, b, C, c, by simpa only [hG, hg] using d, ⟨e, by simpa only [hG] using f⟩,
      ⟨g, by simpa only [hg] using h⟩, ⟨i, by simpa only [hg] using j⟩⟩
  · have hαp : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
    have h1a : 0 < 1 - α := sub_pos.mpr hα.2
    obtain ⟨hbnd, hder⟩ := phiRpow_props hαp hα.2
    refine condG_igg_scale hθ0 hθ rfl hB h1a h1a hbnd hder ?_ (fun _ _ ↦ by simp [neg_sub])
    intro t x; simp only [iggFrailtyOn_G, iggFrailty_G, hα0, ↓reduceIte, phiRpow, secantPhi]
    by_cases ht : t = 0; · simp [ht]
    by_cases hx : x = 0; · simp [hx]
    simp only [ht, ↓reduceIte, div_ne_zero (mul_ne_zero ht hx) h1a.ne']
    field_simp [ht, hx, hα0, h1a.ne']

/-- As `α → 0⁺`, `iggFrailty α` converges pointwise to `gammaFrailty` on `[0, ∞) × [0, ∞)`. -/
theorem tendsto_iggFrailty_zero {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    Tendsto (fun α : ℝ ↦ if h : 0 ≤ α ∧ α < 1 then (iggFrailty α h).G θ x else 0)
      (𝓝[>] 0) (𝓝 (gammaFrailty.G θ x)) := by
  by_cases hθ0 : θ = 0
  · subst hθ0; exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
      fun α hα ↦ by simp [show 0 ≤ α ∧ α < 1 from ⟨hα.1.le, hα.2⟩, hα.1.ne'])
  · by_cases hx0 : x = 0
    · subst hx0; exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
        fun α hα ↦ by simp [show 0 ≤ α ∧ α < 1 from ⟨hα.1.le, hα.2⟩])
    · have hθp : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
      have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      let L : ℝ → ℝ := fun α ↦ Real.log (1 + θ * x / (1 - α))
      have hL_lim : Tendsto L (𝓝[>] 0) (𝓝 (Real.log (1 + θ * x))) := by
        have h1x : 0 < 1 + θ * x := by positivity
        have hc : ContinuousAt L 0 :=
          (Real.continuousAt_log (by simpa using h1x.ne')).comp (continuousAt_const.add
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)))
        simpa [L] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have harg_lim : Tendsto (fun α : ℝ ↦ α * L α) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hL_lim
      have hexp_ratio : Tendsto (fun y : ℝ ↦ (Real.exp y - 1) / y) (𝓝[≠] 0) (𝓝 1) := by
        simpa [slope_def_field, div_eq_inv_mul] using (hasDerivAt_exp (0 : ℝ)).tendsto_slope_zero
      have hprod_ne : ∀ᶠ α in 𝓝[>] (0 : ℝ), α * L α ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin, hL_lim.eventually
          (eventually_gt_nhds (Real.log_pos (by nlinarith)))] with α hα0 hLα
        exact mul_ne_zero hα0.ne' hLα.ne'
      have hcoeff : Tendsto (fun α : ℝ ↦ (1 - α) / θ) (𝓝[>] 0) (𝓝 (1 / θ)) := by
        simpa using (((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 0).sub
          continuousAt_id).div_const θ).tendsto.mono_left nhdsWithin_le_nhds
      have hlim := hcoeff.mul
        ((hexp_ratio.comp (tendsto_nhdsWithin_iff.mpr ⟨harg_lim, hprod_ne⟩)).mul hL_lim)
      have hev : (fun α : ℝ ↦ ((1 - α) / θ) * (((Real.exp (α * L α) - 1) / (α * L α)) * L α))
          =ᶠ[𝓝[>] 0] fun α : ℝ ↦ if h : 0 ≤ α ∧ α < 1 then (iggFrailty α h).G θ x else 0 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hprod_ne] with α hα hne
        have harg : 0 < 1 + θ * x / (1 - α) := by have := sub_pos.mpr hα.2; positivity
        split_ifs with h; swap; · exact absurd ⟨hα.1.le, hα.2⟩ h
        simp only [iggFrailty_G, hα.1.ne', hθ0, ↓reduceIte, Real.rpow_def_of_pos harg]
        rw [mul_comm (L α) α]; field_simp [hα.1.ne', hθ0, right_ne_zero_of_mul hne]
      simpa [gammaFrailty_G, hθ0, div_eq_inv_mul] using hlim.congr' hev

end Examples

/-! ### 4. Observed Log-Likelihoods, Conditional Measures, Conditions 4.1–4.2, and Hellinger -/

section LikelihoodAndMetrics

/-- Observed log-likelihood in the PF scheme (`eqn: pf_obj` / Appendix B.1). -/
def pfLogLik {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  let x := Real.exp (m obs.2) * pfCumBaseHazard h obs.1.1
  (if obs.1.2 then Real.log (F.g θ x) + h obs.1.1 + m obs.2 else 0) - F.G θ x
/-- Observed log-likelihood in the FN scheme (`eqn: fn_obj` / Appendix B.1). -/
def fnLogLik {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  let x := fnCumHazard ν obs.1.1 obs.2
  (if obs.1.2 then Real.log (F.g θ x) + ν (obs.1.1, obs.2) else 0) - F.G θ x
theorem pfLogLik_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) (obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)) :
    pfLogLik F h m θ obs =
      (if obs.1.2 then Real.log (F.g θ (Real.exp (m obs.2) * pfCumBaseHazard h obs.1.1)) +
        h obs.1.1 + m obs.2 else 0) -
        F.G θ (Real.exp (m obs.2) * pfCumBaseHazard h obs.1.1) := by rfl
theorem fnLogLik_def {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)) : fnLogLik F ν θ obs =
      (if obs.1.2 then Real.log (F.g θ (fnCumHazard ν obs.1.1 obs.2)) + ν (obs.1.1, obs.2)
        else 0) - F.G θ (fnCumHazard ν obs.1.1 obs.2) := by rfl
@[simp] theorem pfLogLik_true {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfLogLik F h m θ ((t, true), z) =
      Real.log (F.g θ (Real.exp (m z) * pfCumBaseHazard h t)) + h t + m z -
        F.G θ (Real.exp (m z) * pfCumBaseHazard h t) := by simp [pfLogLik_def]
@[simp] theorem pfLogLik_false {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pfLogLik F h m θ ((t, false), z) =
      -F.G θ (Real.exp (m z) * pfCumBaseHazard h t) := by simp [pfLogLik_def]
@[simp] theorem fnLogLik_true {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fnLogLik F ν θ ((t, true), z) =
      Real.log (F.g θ (fnCumHazard ν t z)) + ν (t, z) - F.G θ (fnCumHazard ν t z) := by
  simp [fnLogLik_def]
@[simp] theorem fnLogLik_false {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fnLogLik F ν θ ((t, false), z) = -F.G θ (fnCumHazard ν t z) := by simp [fnLogLik_def]
theorem pfLogLik_eq_fnLogLik {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) (obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)) :
    pfLogLik F h m θ obs = fnLogLik F (fun p ↦ h p.1 + m p.2) θ obs := by
  simp only [pfLogLik_def, fnLogLik_def, pfCumBaseHazard_mul_eq_fnCumHazard]
  cases obs.1.2 <;> simp [add_assoc]

/-- Conditional density `p(T, δ | Z; h, m, θ)` with respect to `censoredRefMeasure τ`. -/
def pfCondDensity {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : ℝ :=
  Real.exp (pfLogLik F h m θ (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1
/-- Conditional density `p(T, δ | Z; ν, θ)` with respect to `censoredRefMeasure τ`. -/
def fnCondDensity {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : ℝ :=
  Real.exp (fnLogLik F ν θ (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1
theorem pfCondDensity_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : pfCondDensity F C h m θ z r =
      Real.exp (pfLogLik F h m θ (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1 := by rfl
theorem fnCondDensity_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : fnCondDensity F C ν θ z r =
      Real.exp (fnLogLik F ν θ (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1 := by rfl
theorem pfCondDensity_nonneg {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : 0 ≤ pfCondDensity F C h m θ z r := by
  rw [pfCondDensity_def]; exact mul_nonneg (Real.exp_pos _).le
    (by split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1])
theorem fnCondDensity_nonneg {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) : 0 ≤ fnCondDensity F C ν θ z r := by
  rw [fnCondDensity_def]; exact mul_nonneg (Real.exp_pos _).le
    (by split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1])
theorem pfCondDensity_eq_fnCondDensity {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ × Bool) :
    pfCondDensity F C h m θ z r = fnCondDensity F C (fun p ↦ h p.1 + m p.2) θ z r := by
  simp [pfCondDensity_def, fnCondDensity_def, pfLogLik_eq_fnLogLik]

/-- Conditional probability measure `P_{h, m, θ, Z=z}` on `ℝ × Bool`. -/
def pfCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Measure (ℝ × Bool) :=
  (censoredRefMeasure τ).withDensity fun r ↦ ENNReal.ofReal (pfCondDensity F C h m θ z r)
/-- Conditional probability measure `P_{ν, θ, Z=z}` on `ℝ × Bool`. -/
def fnCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Measure (ℝ × Bool) :=
  (censoredRefMeasure τ).withDensity fun r ↦ ENNReal.ofReal (fnCondDensity F C ν θ z r)
theorem pfCondMeasure_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : pfCondMeasure F C h m θ z =
      (censoredRefMeasure τ).withDensity fun r ↦ ENNReal.ofReal (pfCondDensity F C h m θ z r) :=
  by rfl
theorem fnCondMeasure_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : fnCondMeasure F C ν θ z =
      (censoredRefMeasure τ).withDensity fun r ↦ ENNReal.ofReal (fnCondDensity F C ν θ z r) :=
  by rfl

private lemma aemeasurable_prod_bool {τ : ℝ} {φ : ℝ × Bool → ℝ}
    (ht : AEMeasurable (fun t ↦ φ (t, true)) (Measure.restrict volume (Set.Icc 0 τ)))
    (hf : AEMeasurable (fun t ↦ φ (t, false)) (Measure.restrict volume (Set.Icc 0 τ))) :
    AEMeasurable φ (censoredRefMeasure τ) := by
  refine ⟨fun r ↦ if r.2 then ht.mk _ r.1 else hf.mk _ r.1, Measurable.ite
    (measurableSet_singleton true |>.preimage measurable_snd)
    (ht.measurable_mk.comp measurable_fst) (hf.measurable_mk.comp measurable_fst), ?_⟩
  obtain ⟨N₁, hN₁, _, hV₁⟩ := exists_measurable_superset_of_null (ae_iff.mp ht.ae_eq_mk)
  obtain ⟨N₂, hN₂, _, hV₂⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  change ∀ᵐ r ∂(censoredRefMeasure τ), φ r = if r.2 then ht.mk _ r.1 else hf.mk _ r.1
  rw [ae_iff, censoredRefMeasure_def]
  refine measure_mono_null (fun ⟨t, b⟩ hr ↦ show (t, b) ∈ (N₁ ∪ N₂) ×ˢ Set.univ from ⟨?_, ⟨⟩⟩)
    (by rw [Measure.prod_prod, measure_union_null hV₁ hV₂, zero_mul])
  by_contra htN
  cases b <;> [exact hr (by_contra fun h ↦ htN (Or.inr (hN₂ h)));
    exact hr (by_contra fun h ↦ htN (Or.inl (hN₁ h)))]

theorem aemeasurable_fnCondDensity {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    AEMeasurable (fnCondDensity F C ν θ z) (censoredRefMeasure τ) := by
  have hΛ_cont : ContinuousOn (fun t ↦ fnCumHazard ν t z) (Set.Icc 0 τ) :=
    fun t ht ↦ (hasDerivWithinAt_fnCumHazard hτ z hν ht).continuousWithinAt
  have hΛ_maps : MapsTo (fun t ↦ fnCumHazard ν t z) (Set.Icc 0 τ)
      (Set.Icc 0 (fnCumHazard ν τ z)) :=
    fun t ht ↦ ⟨fnCumHazard_nonneg ν ht.1 z, fnCumHazard_mono ν ht.1 ht.2 z hν⟩
  have hG_cont : ContinuousOn (fun t ↦ F.G θ (fnCumHazard ν t z)) (Set.Icc 0 τ) :=
    (show ContinuousOn (F.G θ) (Set.Icc 0 (fnCumHazard ν τ z)) from fun x hx ↦
      (F.hasDerivWithinAt_G θ hθ x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self).comp
      hΛ_cont hΛ_maps
  have hg_cont := ContinuousOn.log (hg.comp hΛ_cont hΛ_maps) fun t ht ↦
    (F.g_pos θ hθ _ (fnCumHazard_nonneg ν ht.1 z)).ne'
  refine aemeasurable_prod_bool ?_ ?_
  · have hc : ContinuousOn (fun t ↦ Real.exp (fnLogLik F ν θ ((t, true), z))) (Set.Icc 0 τ) :=
      (Real.continuous_exp.continuousOn.comp ((hg_cont.add hν).sub hG_cont)
        (Set.mapsTo_univ _ _)).congr fun t _ ↦ by simp [fnLogLik_true]
    exact (hc.aemeasurable measurableSet_Icc).mul
      (C.measurable_S_C.comp (measurable_const.prodMk measurable_id)).aemeasurable
  · have hc : ContinuousOn (fun t ↦ Real.exp (fnLogLik F ν θ ((t, false), z))) (Set.Icc 0 τ) :=
      (Real.continuous_exp.continuousOn.comp hG_cont.neg (Set.mapsTo_univ _ _)).congr
        fun t _ ↦ by simp [fnLogLik_false]
    exact (hc.aemeasurable measurableSet_Icc).mul
      (C.measurable_f_C.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem integral_fnCondDensity_eq_one {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    Integrable (fnCondDensity F C ν θ z) (censoredRefMeasure τ) ∧
      ∫ r, fnCondDensity F C ν θ z r ∂(censoredRefMeasure τ) = 1 := by
  let Λ : ℝ → ℝ := fun t ↦ fnCumHazard ν t z
  let u : ℝ → ℝ := fun t ↦ frailtySurv F ν θ t z
  let u' : ℝ → ℝ := fun t ↦ -(F.g θ (Λ t) * Real.exp (ν (t, z)) * u t)
  have hu_deriv : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt u (u' t) (Set.Icc 0 τ) t := fun t ht ↦ by
    have hG := (F.hasDerivWithinAt_G θ hθ (Λ t) (fnCumHazard_nonneg ν ht.1 z)).comp t
      (hasDerivWithinAt_fnCumHazard hτ z hν ht) fun s hs ↦ fnCumHazard_nonneg ν hs.1 z
    simpa [u, u', frailtySurv_def, frailtyCumHazard_def, Λ, mul_comm, mul_assoc] using hG.neg.exp
  have hu_cont : ContinuousOn u (Set.Icc 0 τ) := fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc 0 τ) :=
    ((hg.comp (fun t ht ↦ (hasDerivWithinAt_fnCumHazard hτ z hν ht).continuousWithinAt)
      (fun t ht ↦ ⟨fnCumHazard_nonneg ν ht.1 z, fnCumHazard_mono ν ht.1 ht.2 z hν⟩)).mul
      (Real.continuous_exp.continuousOn.comp hν (Set.mapsTo_univ _ _))).mul hu_cont |>.neg
  have hii {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc 0 τ)) : IntervalIntegrable f volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr (hf.mono_set Set.Ioc_subset_Icc_self)
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (u := u) (u' := u') (v := C.S_C z) (v' := fun t ↦ -C.f_C z t) (a := 0) (b := τ)
    (fun t ht ↦ by rw [Set.uIcc_of_le hτ] at ht ⊢; exact hu_deriv t ht)
    (fun t ht ↦ by rw [Set.uIcc_of_le hτ] at ht ⊢; exact C.hasDerivWithinAt_S_C z t ht)
    (hii hu'_cont.integrableOn_Icc) (hii (C.integrableOn_f_C z).neg)
  rw [show u 0 = 1 from frailtySurv_zero F ν hθ z, C.S_C_zero, C.S_C_tau, mul_zero, mul_one,
    zero_sub] at hibp
  have htrue_eq : ∀ t ∈ Set.Icc 0 τ, fnCondDensity F C ν θ z (t, true) = -(u' t * C.S_C z t) :=
    fun t ht ↦ by
      simp only [fnCondDensity_def, fnLogLik_true, ite_true, u', u, frailtySurv_def,
        frailtyCumHazard_def, Λ, neg_mul, neg_neg]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (F.g_pos θ hθ (Λ t)
        (fnCumHazard_nonneg ν ht.1 z)), Real.exp_neg]; ring
  have hfalse_eq : ∀ t ∈ Set.Icc 0 τ,
      fnCondDensity F C ν θ z (t, false) = -(u t * (-C.f_C z t)) := fun t _ ↦ by
    simp [fnCondDensity_def, fnLogLik_false, u, frailtySurv_def, frailtyCumHazard_def]
  have htrue_int : IntegrableOn (fun t ↦ fnCondDensity F C ν θ z (t, true)) (Set.Icc 0 τ) :=
    MeasureTheory.IntegrableOn.congr_fun ((hu'_cont.neg.integrableOn_Icc).bdd_mul
      (show Measurable (C.S_C z) from
        C.measurable_S_C.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (C.S_C_nonneg z t)]; exact C.S_C_le_one z t))
      (fun t ht ↦ by rw [htrue_eq t ht, Pi.neg_apply]; ring) measurableSet_Icc
  have hfalse_int : IntegrableOn (fun t ↦ fnCondDensity F C ν θ z (t, false)) (Set.Icc 0 τ) := by
    obtain ⟨M_u, hM_u⟩ := isCompact_Icc.bddAbove_image hu_cont
    exact MeasureTheory.IntegrableOn.congr_fun
      ((C.integrableOn_f_C z).bdd_mul (hu_cont.aestronglyMeasurable measurableSet_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [Real.norm_of_nonneg (frailtySurv_pos F ν θ t z).le]; exact hM_u ⟨t, ht, rfl⟩))
      (fun t ht ↦ by rw [hfalse_eq t ht]; ring) measurableSet_Icc
  have hint_prod : Integrable (fnCondDensity F C ν θ z) (censoredRefMeasure τ) := by
    have hae := aemeasurable_fnCondDensity F C hθ hτ z hν hg
    refine ⟨hae.aestronglyMeasurable, ?_⟩
    change (∫⁻ a, ((fun y : ℝ ↦ ‖y‖ₑ) ∘ fnCondDensity F C ν θ z) a ∂censoredRefMeasure τ) < ∞
    rw [lintegral_censoredRefMeasure τ (continuous_eNorm.measurable.comp_aemeasurable hae)]
    exact ENNReal.add_lt_top.mpr ⟨htrue_int.2, hfalse_int.2⟩
  refine ⟨hint_prod, ?_⟩
  rw [integral_censoredRefMeasure τ hint_prod, ← MeasureTheory.integral_add htrue_int hfalse_int,
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      (g := fun t ↦ -(u' t * C.S_C z t + u t * -C.f_C z t)) (fun t ht ↦ by
        dsimp only; rw [htrue_eq t ht, hfalse_eq t ht]; ring),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_neg, hibp, neg_neg]

theorem isProbabilityMeasure_fnCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    IsProbabilityMeasure (fnCondMeasure F C ν θ z) := by
  obtain ⟨hint, heq⟩ := integral_fnCondDensity_eq_one F C hθ hτ z hν hg; refine ⟨?_⟩
  rw [fnCondMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun r ↦ fnCondDensity_nonneg F C ν θ z r), heq, ENNReal.ofReal_one]

theorem integral_pfCondDensity_eq_one {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn h (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    Integrable (pfCondDensity F C h m θ z) (censoredRefMeasure τ) ∧
      ∫ r, pfCondDensity F C h m θ z r ∂(censoredRefMeasure τ) = 1 := by
  rw [show pfCondDensity F C h m θ z = fnCondDensity F C (fun p ↦ h p.1 + m p.2) θ z from
    funext fun r ↦ pfCondDensity_eq_fnCondDensity F C h m θ z r]
  refine integral_fnCondDensity_eq_one F C hθ hτ z
    (hc.add continuousOn_const : ContinuousOn (fun s ↦ h s + m z) (Set.Icc 0 τ)) ?_
  simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg

theorem isProbabilityMeasure_pfCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn h (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    IsProbabilityMeasure (pfCondMeasure F C h m θ z) := by
  have heq : pfCondMeasure F C h m θ z = fnCondMeasure F C (fun p ↦ h p.1 + m p.2) θ z := by
    simp only [pfCondMeasure_def, fnCondMeasure_def, pfCondDensity_eq_fnCondDensity]
  rw [heq]; refine isProbabilityMeasure_fnCondMeasure F C hθ hτ z
    (hc.add continuousOn_const : ContinuousOn (fun s ↦ h s + m z) (Set.Icc 0 τ)) ?_
  simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg

/-- Bridge to `PaperLib.Statistics.Survival.CompetingRisks`: under conditional independence of
latent event time `T` and censoring time `C` given covariates `z`, the observed time
`censoredTime T C` has product survival `frailtySurv F ν θ t z * CK.S_C z t`. -/
theorem survivalFun_censoredTime_eq_frailtySurv_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T C : Ω → ℝ} {μT μC : Measure ℝ}
    {d : ℕ} {τ : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ} {CK : CensoringKernel d τ}
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ t : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hIndep : IndepFun T C P) (hT : HasLaw T μT P) (hC : HasLaw C μC P)
    (hST : survivalFun μT t = frailtySurv F ν θ t z) (hSC : survivalFun μC t = CK.S_C z t) :
    survivalFun (P.map (ProbabilityTheory.censoredTime T C)) t =
      frailtySurv F ν θ t z * CK.S_C z t := by
  rw [ProbabilityTheory.survivalFun_map_censoredTime_eq_mul hIndep hT hC t, hST, hSC]

/-- Condition 4.1 (`cond: param_PF`): true parameters `(h₀, m₀, θ₀)` lie in `Θ`,
`W^{β,∞}_M([0, τ])`, and `W^{β,∞}_M([-1, 1]^d)` (`τ > 0`, `β ≥ 1`). -/
structure CondParamPF (d : ℕ) (τ : ℝ) (Θ : Set ℝ) (β : ℕ) (M : ℝ)
    (h₀ : ℝ → ℝ) (m₀ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ) : Prop where
  tau_pos : 0 < τ
  beta_pos : 0 < β
  M_nonneg : 0 ≤ M
  theta_mem : θ₀ ∈ Θ
  h_sobolev : MeasureTheory.MemSobolevBall β M (timeInterval τ) (timeLift h₀)
  h_cont : ContinuousOn h₀ (Set.Icc 0 τ)
  m_sobolev : MeasureTheory.MemSobolevBall β M (unitCovariateBox d) m₀
  m_cont : ContinuousOn m₀ (unitCovariateBox d)
/-- Condition 4.2 (`cond: param_FN`): true parameters `(ν₀, θ₀)` lie in `Θ` and
`W^{β,∞}_M([0, τ] × [-1, 1]^d)` (`τ > 0`, `β ≥ 1`). -/
structure CondParamFN (d : ℕ) (τ : ℝ) (Θ : Set ℝ) (β : ℕ) (M : ℝ)
    (ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : ℝ) : Prop where
  tau_pos : 0 < τ
  beta_pos : 0 < β
  M_nonneg : 0 ≤ M
  theta_mem : θ₀ ∈ Θ
  nu_sobolev : MeasureTheory.MemSobolevBall β M (jointBoxEuclid d τ) (jointLift ν₀)
  nu_cont : ContinuousOn ν₀ (jointBox d τ)
theorem CondParamPF.abs_h_le {d : ℕ} {τ : ℝ} {Θ : Set ℝ} {β : ℕ} {M : ℝ}
    {h₀ : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamPF d τ Θ β M h₀ m₀ θ₀) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : |h₀ t| ≤ M := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  simpa [x] using abs_le_of_memSobolevBall_of_continuousOn
    (fun _ ↦ hp.tau_pos) hp.h_sobolev (continuousOn_timeLift_iff.mpr hp.h_cont)
    (by simp [x, ht] : x ∈ timeInterval τ)
theorem CondParamPF.abs_m_le {d : ℕ} {τ : ℝ} {Θ : Set ℝ} {β : ℕ} {M : ℝ}
    {h₀ : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamPF d τ Θ β M h₀ m₀ θ₀) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ unitCovariateBox d) : |m₀ z| ≤ M :=
  abs_le_of_memSobolevBall_of_continuousOn (fun _ ↦ by norm_num) hp.m_sobolev hp.m_cont hz
theorem CondParamFN.abs_nu_le {d : ℕ} {τ : ℝ} {Θ : Set ℝ} {β : ℕ} {M : ℝ}
    {ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamFN d τ Θ β M ν₀ θ₀) {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hp_mem : p ∈ jointBox d τ) : |ν₀ p| ≤ M := by
  have hab : ∀ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1) i <
      Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1) i := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [simpa using hp.tau_pos; simp]
  simpa [jointLift_apply] using abs_le_of_memSobolevBall_of_continuousOn hab hp.nu_sobolev
    (continuousOn_jointLift_iff.mpr hp.nu_cont) (jointEquiv_mem_jointBoxEuclid_iff.mpr hp_mem)

/-- Conditional Hellinger metric `d_PF` (`main.tex:304`), bridged via
`InformationTheory.hellingerSq`. -/
def pfHellingerDist {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (h₁ : ℝ → ℝ) (m₁ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ)
    (h₂ : ℝ → ℝ) (m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₂ : ℝ) : ℝ :=
  Real.sqrt (∫ z, InformationTheory.hellingerSq
    (pfCondMeasure F C h₁ m₁ θ₁ z) (pfCondMeasure F C h₂ m₂ θ₂ z) ∂P_Z)
/-- Conditional Hellinger metric `d_FN` (`main.tex:308`), bridged via
`InformationTheory.hellingerSq`. -/
def fnHellingerDist {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (ν₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ)
    (ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₂ : ℝ) : ℝ :=
  Real.sqrt (∫ z, InformationTheory.hellingerSq
    (fnCondMeasure F C ν₁ θ₁ z) (fnCondMeasure F C ν₂ θ₂ z) ∂P_Z)
theorem pfHellingerDist_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d))) (h₁ : ℝ → ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ) (h₂ : ℝ → ℝ) (m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₂ : ℝ) : pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ = Real.sqrt (∫ z,
      InformationTheory.hellingerSq (pfCondMeasure F C h₁ m₁ θ₁ z)
        (pfCondMeasure F C h₂ m₂ θ₂ z) ∂P_Z) := by rfl
theorem fnHellingerDist_def {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (ν₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ) (ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₂ : ℝ) : fnHellingerDist F C P_Z ν₁ θ₁ ν₂ θ₂ = Real.sqrt (∫ z, InformationTheory.hellingerSq
      (fnCondMeasure F C ν₁ θ₁ z) (fnCondMeasure F C ν₂ θ₂ z) ∂P_Z) := by rfl
theorem pfHellingerDist_nonneg {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d))) (h₁ : ℝ → ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ) (h₂ : ℝ → ℝ) (m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₂ : ℝ) : 0 ≤ pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ := Real.sqrt_nonneg _
theorem fnHellingerDist_nonneg {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (ν₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ)
    (ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₂ : ℝ) :
    0 ≤ fnHellingerDist F C P_Z ν₁ θ₁ ν₂ θ₂ := Real.sqrt_nonneg _
@[simp] theorem pfHellingerDist_self {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) : pfHellingerDist F C P_Z h m θ h m θ = 0 := by
  simp [pfHellingerDist_def]
@[simp] theorem fnHellingerDist_self {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    fnHellingerDist F C P_Z ν θ ν θ = 0 := by simp [fnHellingerDist_def]
theorem pfHellingerDist_comm {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d))) (h₁ : ℝ → ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ) (h₂ : ℝ → ℝ) (m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₂ : ℝ) : pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ =
      pfHellingerDist F C P_Z h₂ m₂ θ₂ h₁ m₁ θ₁ := by
  simp only [pfHellingerDist_def, InformationTheory.hellingerSq_comm]
theorem fnHellingerDist_comm {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (ν₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : ℝ) (ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₂ : ℝ) : fnHellingerDist F C P_Z ν₁ θ₁ ν₂ θ₂ = fnHellingerDist F C P_Z ν₂ θ₂ ν₁ θ₁ := by
  simp only [fnHellingerDist_def, InformationTheory.hellingerSq_comm]

private lemma rnDeriv_fnCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    (fun r ↦ ((fnCondMeasure F C ν θ z).rnDeriv (censoredRefMeasure τ) r).toReal)
      =ᵐ[censoredRefMeasure τ] fnCondDensity F C ν θ z := by
  filter_upwards [Measure.rnDeriv_withDensity₀ (censoredRefMeasure τ)
    (aemeasurable_fnCondDensity F C hθ hτ z hν hg).ennreal_ofReal] with r hr
  rw [fnCondMeasure_def, hr, ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν θ z r)]

theorem fnHellingerDist_eq_sqrt_integral_sq {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (hτ : 0 ≤ τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    {ν₁ ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hν₁ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₁ (s, z)) (Set.Icc 0 τ))
    (hν₂ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₂ (s, z)) (Set.Icc 0 τ))
    (hg₁ : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ₁) (Set.Icc 0 (fnCumHazard ν₁ τ z)))
    (hg₂ : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ₂) (Set.Icc 0 (fnCumHazard ν₂ τ z))) :
    fnHellingerDist F C P_Z ν₁ θ₁ ν₂ θ₂ = Real.sqrt (∫ z, ∫ r,
      (√(fnCondDensity F C ν₁ θ₁ z r) - √(fnCondDensity F C ν₂ θ₂ z r)) ^ 2
        ∂(censoredRefMeasure τ) ∂P_Z) := by
  rw [fnHellingerDist_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [hz] with z hzm
  have : IsProbabilityMeasure (fnCondMeasure F C ν₁ θ₁ z) :=
    isProbabilityMeasure_fnCondMeasure F C hθ₁ hτ z (hν₁ z hzm) (hg₁ z hzm)
  have : IsProbabilityMeasure (fnCondMeasure F C ν₂ θ₂ z) :=
    isProbabilityMeasure_fnCondMeasure F C hθ₂ hτ z (hν₂ z hzm) (hg₂ z hzm)
  rw [InformationTheory.hellingerSq_eq_integral_of_ac (ξ := censoredRefMeasure τ)
    (by rw [fnCondMeasure_def]; exact withDensity_absolutelyContinuous _ _)
    (by rw [fnCondMeasure_def]; exact withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_fnCondMeasure F C hθ₁ hτ z (hν₁ z hzm) (hg₁ z hzm),
    rnDeriv_fnCondMeasure F C hθ₂ hτ z (hν₂ z hzm) (hg₂ z hzm)] with r hr₁ hr₂
  rw [hr₁, hr₂]

theorem pfHellingerDist_eq_sqrt_integral_sq {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (hτ : 0 ≤ τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    {h₁ h₂ : ℝ → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 τ))
    (hg₁ : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ₁) (Set.Icc 0 (Real.exp (m₁ z) * pfCumBaseHazard h₁ τ)))
    (hg₂ : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ₂) (Set.Icc 0 (Real.exp (m₂ z) * pfCumBaseHazard h₂ τ))) :
    pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ = Real.sqrt (∫ z, ∫ r,
      (√(pfCondDensity F C h₁ m₁ θ₁ z r) - √(pfCondDensity F C h₂ m₂ θ₂ z r)) ^ 2
        ∂(censoredRefMeasure τ) ∂P_Z) := by
  have heq : pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ =
      fnHellingerDist F C P_Z (fun p ↦ h₁ p.1 + m₁ p.2) θ₁ (fun p ↦ h₂ p.1 + m₂ p.2) θ₂ := by
    simp only [pfHellingerDist_def, fnHellingerDist_def, pfCondMeasure_def, fnCondMeasure_def,
      pfCondDensity_eq_fnCondDensity]
  rw [heq, fnHellingerDist_eq_sqrt_integral_sq F C hτ P_Z hθ₁ hθ₂ hz
    (fun z _ ↦ (hc₁.add continuousOn_const : ContinuousOn (fun s ↦ h₁ s + m₁ z) (Set.Icc 0 τ)))
    (fun z _ ↦ (hc₂.add continuousOn_const : ContinuousOn (fun s ↦ h₂ s + m₂ z) (Set.Icc 0 τ)))
    (fun z hzm ↦ by simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg₁ z hzm)
    (fun z hzm ↦ by simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg₂ z hzm)]
  simp only [pfCondDensity_eq_fnCondDensity]

end LikelihoodAndMetrics

end Papers.arxiv_2303_10358
