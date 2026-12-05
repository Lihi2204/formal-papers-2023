module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CarlemanRegression
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Measurability, `L²` Pullbacks, and Uncentered Weak Conditional Expectation

This module formalizes Sections 2.1–2.2 of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`, lines 228–355): measurability and $L^2(P)$-pullback
subspaces of a reproducing kernel Hilbert space `M`, the uncentered regression operator
`uncenteredRegOp` ($R_{XU} = M_{XX}^{-1} M_{XU}$), and the uncentered weak conditional
expectation `uncenteredWeakCondExpAt` / `uncenteredWeakCondExp`.

## Main declarations

* `measurable_kerFun_one_of_continuous_kernel`, `measurable_eval_of_measurable_kerFun`,
  `stronglyMeasurable_comap_comp`, `aestronglyMeasurable_kerFun_comp`,
  `memLp_two_comp_of_integrable_kernel_diag`, `integrable_comp_mul_inner`.
* `rkhsL2Subspace`, `mem_rkhsL2Subspace_iff`, `mem_rkhsL2Subspace_toLp`,
  `rkhsL2SubspaceModConst`, `mem_rkhsL2SubspaceModConst_iff`,
  `rkhsL2Subspace_le_rkhsL2SubspaceModConst`, `rkhsL2SubspaceModConst_eq_sup`.
* `ae_eq_of_forall_inner_ae_eq`, `integral_sub_mean_mul_sub_mean`, `integral_mul_condExp_inner`.
* `uncenteredRegOp`, `uncenteredRegOp_def`, `uncenteredRegOp_apply`,
  `uncenteredCovOp_comp_uncenteredRegOp`, `eq_uncenteredRegOp_of_apply_eq`,
  `isExtendedCarleman_uncenteredRegOp`.
* `uncenteredWeakCondExpAt`, `uncenteredWeakCondExpAt_def`, `uncenteredWeakCondExp`,
  `uncenteredWeakCondExp_def`, `uncenteredWeakCondExp_apply`,
  `uncenteredWeakCondExpAt_eq_adjoint_kerFun`, `inner_uncenteredWeakCondExpAt`,
  `uncenteredWeakCondExpAt_inner`, `uncenteredRegOp_ae_eq_condExp_inner`,
  `exists_mem_range_uncenteredRegOp_ae_eq_condExp_inner`, `uncenteredWeakCondExp_ae_eq_condExp`.

## Source correspondence

In `draft3.tex` (Section 2, lines 228–355):
* `\label{assumption:positive kernel}`, Definition 1 (line 255), `\label{eq:cov cov}`:
  `[RKHS ℝ M Ω_X ℝ]`, `RKHS.IsExtendedCarleman`, `RKHS.IsExtendedCarleman.inducingFun`,
  `[TopologicalSpace.SeparableSpace M]`, `[TopologicalSpace.SeparableSpace H_U]`,
  `RKHS.norm_rankOne_kerFun_self`, `RKHS.norm_rankOne_kerFun_left`,
  `RKHS.inner_uncenteredCovOp`, `RKHS.inner_uncenteredCrossCovOp`.
* `\label{assumption:ker ran}`,
  `\label{proposition:bounded and carleman}`: `uncenteredRegOp`,
  `eq_uncenteredRegOp_of_apply_eq`, `RKHS.isExtendedCarleman_of_continuousLinearMap`,
  `isExtendedCarleman_uncenteredRegOp`.
* `\label{theorem:regression and conditional mean}`:
  `uncenteredRegOp_ae_eq_condExp_inner`,
  `exists_mem_range_uncenteredRegOp_ae_eq_condExp_inner`.
* `\label{definition:regression operator}`, `\label{corollary:weak and strong}`:
  `uncenteredWeakCondExpAt`, `uncenteredWeakCondExp`, `uncenteredWeakCondExp_ae_eq_condExp`.

## Formalization Notes

* Assumption 3 (`\label{assumption:finite moments}`, line 279) omits $E[\|U\|] < \infty$, made
  explicit as `Integrable U P` across Sections 2.2–2.3 (see `README.md#formalization-notes`,
  Item 1, and `exists_assumption3_not_integrable_counterexample` in `ErrataMoments.lean`).
* Minor source notation typos corrected quietly: Eq. (`\label{eq:cov cov}`, line 293) omits `g`
  in $\langle f, M_{XX} g \rangle$, and Theorem 1 (lines 316, 318) writes $Y$ for $U$.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory RKHS

namespace Papers.arxiv_2310_07817

/-! ### 1. Measurability, Moment Bounds, and `L²(P)`-Pullback Subspaces -/

section MeasurabilityAndL2

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω_X]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Jointly continuous reproducing kernels on Borel spaces induce strongly measurable feature
maps on separable RKHSs. -/
theorem measurable_kerFun_one_of_continuous_kernel [TopologicalSpace Ω_X] [BorelSpace Ω_X]
    [SeparableSpace M]
    (hcont : Continuous (fun p : Ω_X × Ω_X ↦ RKHS.kernel M p.1 p.2)) :
    StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1) :=
  (Continuous.clm_apply ((RKHS.continuous_kernel_iff_continuous_kerFun M).mp hcont)
    continuous_const).stronglyMeasurable

/-- Strong measurability of `x ↦ RKHS.kerFun M x 1` implies measurability of every `f : M`. -/
theorem measurable_eval_of_measurable_kerFun
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1)) (f : M) :
    Measurable (fun x : Ω_X ↦ f x) := by
  rw [show (fun x : Ω_X ↦ f x) = fun x : Ω_X ↦ innerSL ℝ f (RKHS.kerFun M x 1) from
    funext fun x ↦ (RKHS.inner_kerFun_one_real M f x).symm]
  exact ((innerSL ℝ f).continuous.comp_stronglyMeasurable hmeas_ker).measurable

/-- Every RKHS pullback `ω ↦ f (X ω)` is strongly measurable with respect to `comap X`. -/
theorem stronglyMeasurable_comap_comp
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1)) (X : Ω → Ω_X) (f : M) :
    StronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] (fun ω ↦ f (X ω)) :=
  ((measurable_eval_of_measurable_kerFun M hmeas_ker f).comp
    (comap_measurable X)).stronglyMeasurable

/-- Measurability of `X` and strong measurability of `x ↦ RKHS.kerFun M x 1` imply
`AEStronglyMeasurable` for `ω ↦ RKHS.kerFun M (X ω) 1`. -/
theorem aestronglyMeasurable_kerFun_comp [MeasurableSpace Ω] {X : Ω → Ω_X} (P : Measure Ω)
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1)) :
    AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P :=
  (hmeas_ker.comp_measurable hX).aestronglyMeasurable

/-- Integrability of `ω ↦ RKHS.kernel M (X ω) (X ω) 1` implies `MemLp (fun ω ↦ f (X ω)) 2 P` for
every `f : M`. -/
theorem memLp_two_comp_of_integrable_kernel_diag [MeasurableSpace Ω] {X : Ω → Ω_X} {P : Measure Ω}
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) (f : M) :
    MemLp (fun ω ↦ f (X ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    ((measurable_eval_of_measurable_kerFun M hmeas_ker f).comp hX).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hdiag.const_mul (‖f‖ ^ 2)).mono' (hmeas.norm.pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← RKHS.inner_kerFun_one_real M f (X ω)]
  have hsq : ‖⟪f, RKHS.kerFun M (X ω) 1⟫_ℝ‖ ^ 2 ≤ (‖f‖ * ‖RKHS.kerFun M (X ω) 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) f (RKHS.kerFun M (X ω) 1)) 2
  rwa [mul_pow, RKHS.norm_sq_kerFun_one M (X ω)] at hsq

/-- Under `Integrable (fun ω ↦ √(kernel M (X ω) (X ω) 1) * ‖U ω‖) P`, `ω ↦ f (X ω) * ⟪α, U ω⟫_ℝ`
is integrable for every `f : M` and `α : H_U`. -/
theorem integrable_comp_mul_inner [MeasurableSpace Ω] [NormedAddCommGroup H_U]
    [InnerProductSpace ℝ H_U] {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hmeasU : AEStronglyMeasurable U P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (f : M) (α : H_U) :
    Integrable (fun ω ↦ f (X ω) * ⟪α, U ω⟫_ℝ) P := by
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    ((measurable_eval_of_measurable_kerFun M hmeas_ker f).comp hX).aestronglyMeasurable
  have hα_meas : AEStronglyMeasurable (fun ω ↦ ⟪α, U ω⟫_ℝ) P :=
    (innerSL ℝ α).continuous.comp_aestronglyMeasurable hmeasU
  refine (hcross.const_mul (‖f‖ * ‖α‖)).mono' (hf_meas.mul hα_meas)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, ← RKHS.inner_kerFun_one_real M f (X ω)]
  have h1 : ‖⟪f, RKHS.kerFun M (X ω) 1⟫_ℝ‖ ≤ ‖f‖ * Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) := by
    rw [← RKHS.norm_kerFun_one M (X ω)]; exact norm_inner_le_norm (𝕜 := ℝ) _ _
  calc ‖⟪f, RKHS.kerFun M (X ω) 1⟫_ℝ‖ * ‖⟪α, U ω⟫_ℝ‖
      ≤ (‖f‖ * Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) * (‖α‖ * ‖U ω‖) :=
        mul_le_mul h1 (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = ‖f‖ * ‖α‖ * (Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) := by ring

end MeasurabilityAndL2

section L2PullbackSubspaces

variable {Ω Ω_X : Type*} [MeasurableSpace Ω]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M Ω_X ℝ]

/-- The $L^2(P)$-pullback subspace of the RKHS `M` along `X : Ω → Ω_X`. -/
def rkhsL2Subspace (X : Ω → Ω_X) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {φ : Lp ℝ 2 P | ∃ f : M, (φ : Ω → ℝ) =ᵐ[P] fun ω ↦ f (X ω)}
  zero_mem' := ⟨0, by filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, ?_⟩
    filter_upwards [Lp.coeFn_add φ ψ, hf, hg] with ω hadd hfω hgω
    rw [hadd, Pi.add_apply, hfω, hgω, RKHS.coe_add, Pi.add_apply]
  smul_mem' := by
    rintro c φ ⟨f, hf⟩
    refine ⟨c • f, ?_⟩
    filter_upwards [Lp.coeFn_smul c φ, hf] with ω hsmul hfω
    rw [hsmul, Pi.smul_apply, hfω, RKHS.coe_smul, Pi.smul_apply]

@[simp, grind =]
theorem mem_rkhsL2Subspace_iff (X : Ω → Ω_X) (P : Measure Ω) (φ : Lp ℝ 2 P) :
    φ ∈ rkhsL2Subspace M X P ↔ ∃ f : M, (φ : Ω → ℝ) =ᵐ[P] fun ω ↦ f (X ω) := Iff.rfl

/-- Every square-integrable RKHS pullback `hf.toLp` belongs to `rkhsL2Subspace M X P`. -/
theorem mem_rkhsL2Subspace_toLp {X : Ω → Ω_X} {P : Measure Ω} (f : M)
    (hf : MemLp (fun ω ↦ f (X ω)) 2 P) :
    hf.toLp (fun ω ↦ f (X ω)) ∈ rkhsL2Subspace M X P := ⟨f, hf.coeFn_toLp⟩

/-- The $L^2(P)$-pullback subspace of the RKHS `M` modulo additive constants. -/
def rkhsL2SubspaceModConst (X : Ω → Ω_X) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {φ : Lp ℝ 2 P | ∃ (f : M) (c : ℝ), (φ : Ω → ℝ) =ᵐ[P] fun ω ↦ f (X ω) + c}
  zero_mem' := ⟨0, 0, by filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω⟩
  add_mem' := by
    rintro φ ψ ⟨f, c, hf⟩ ⟨g, d, hg⟩
    refine ⟨f + g, c + d, ?_⟩
    filter_upwards [Lp.coeFn_add φ ψ, hf, hg] with ω hadd hfω hgω
    rw [hadd, Pi.add_apply, hfω, hgω, RKHS.coe_add, Pi.add_apply]; ring
  smul_mem' := by
    rintro a φ ⟨f, c, hf⟩
    refine ⟨a • f, a * c, ?_⟩
    filter_upwards [Lp.coeFn_smul a φ, hf] with ω hsmul hfω
    rw [hsmul, Pi.smul_apply, hfω, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

@[simp, grind =]
theorem mem_rkhsL2SubspaceModConst_iff (X : Ω → Ω_X) (P : Measure Ω) (φ : Lp ℝ 2 P) :
    φ ∈ rkhsL2SubspaceModConst M X P ↔
      ∃ (f : M) (c : ℝ), (φ : Ω → ℝ) =ᵐ[P] fun ω ↦ f (X ω) + c := Iff.rfl

/-- `rkhsL2Subspace M X P` is contained in `rkhsL2SubspaceModConst M X P`. -/
theorem rkhsL2Subspace_le_rkhsL2SubspaceModConst (X : Ω → Ω_X) (P : Measure Ω) :
    rkhsL2Subspace M X P ≤ rkhsL2SubspaceModConst M X P := by
  rintro φ ⟨f, hf⟩; exact ⟨f, 0, by filter_upwards [hf] with ω hω; simpa using hω⟩

/-- On a finite measure space, `rkhsL2SubspaceModConst M X P` equals the join of
`rkhsL2Subspace M X P` and the span of the constant-one function in `Lp ℝ 2 P`. -/
theorem rkhsL2SubspaceModConst_eq_sup (X : Ω → Ω_X) (P : Measure Ω) [IsFiniteMeasure P] :
    rkhsL2SubspaceModConst M X P =
      rkhsL2Subspace M X P ⊔
        Submodule.span ℝ {(memLp_const (1 : ℝ) (μ := P)).toLp (fun _ ↦ (1 : ℝ))} := by
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ) (μ := P)).toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (oneLp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ) (μ := P)).coeFn_toLp
  refine le_antisymm ?_ (sup_le (rkhsL2Subspace_le_rkhsL2SubspaceModConst M X P) ?_)
  · rintro φ ⟨f, c, hf⟩
    have hsub : φ - c • oneLp ∈ rkhsL2Subspace M X P := by
      refine ⟨f, ?_⟩
      filter_upwards [Lp.coeFn_sub φ (c • oneLp), Lp.coeFn_smul c oneLp, hone_ae, hf]
        with ω hsub hsmul hone hfω
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hone, hfω, mul_one,
        add_sub_cancel_right]
    rw [show φ = (φ - c • oneLp) + c • oneLp by abel]
    exact Submodule.add_mem_sup hsub (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨0, 1, ?_⟩
    filter_upwards [hone_ae] with ω hω
    rw [hω, RKHS.coe_zero, Pi.zero_apply, zero_add]

end L2PullbackSubspaces

/-- Two `P`-a.e. equal scalar inner-product projections against all `α : H_U` imply
`f =ᵐ[P] g` on separable Hilbert spaces. -/
theorem ae_eq_of_forall_inner_ae_eq {Ω H_U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U] [SeparableSpace H_U]
    {f g : Ω → H_U} (h : ∀ α : H_U, (fun ω ↦ ⟪α, f ω⟫_ℝ) =ᵐ[P] fun ω ↦ ⟪α, g ω⟫_ℝ) :
    f =ᵐ[P] g := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H_U
  filter_upwards [(ae_ball_iff hs_count).mpr fun α _ ↦ h α] with ω hω
  exact ext_inner_left ℝ fun α ↦ congrFun
    (Continuous.ext_on hs_dense (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) hω) α

/-- Covariance expansion `E[(a - E[a])(b - E[b])] = E[a b] - E[a] E[b]` on a probability
space. -/
theorem integral_sub_mean_mul_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : Ω → ℝ}
    (ha : Integrable a P) (hb : Integrable b P) (hab : Integrable (fun ω ↦ a ω * b ω) P) :
    ∫ ω, (a ω - ∫ ω', a ω' ∂P) * (b ω - ∫ ω', b ω' ∂P) ∂P =
      (∫ ω, a ω * b ω ∂P) - (∫ ω', a ω' ∂P) * (∫ ω', b ω' ∂P) := by
  set μa : ℝ := ∫ ω', a ω' ∂P
  set μb : ℝ := ∫ ω', b ω' ∂P
  have hzero_b : ∫ ω, (b ω - μb) ∂P = 0 := by
    rw [integral_sub hb (integrable_const μb), integral_const, probReal_univ, one_smul, sub_self]
  have h1 : Integrable (fun ω ↦ a ω * b ω - a ω * μb) P := hab.sub (ha.mul_const μb)
  have h2 : Integrable (fun ω ↦ μa * (b ω - μb)) P := (hb.sub (integrable_const μb)).const_mul μa
  have hsp : (fun ω ↦ (a ω - μa) * (b ω - μb)) =
      fun ω ↦ (a ω * b ω - a ω * μb) - μa * (b ω - μb) := funext fun ω ↦ by ring
  rw [hsp, integral_sub h1 h2, integral_sub hab (ha.mul_const μb), integral_mul_const,
    integral_const_mul, hzero_b, mul_zero, sub_zero]

/-- Pull-out identity `E[f(X) E[⟪α, U⟫ | X]] = E[f(X) ⟪U, α⟫]` for RKHS functions `f : M`. -/
theorem integral_mul_condExp_inner {Ω Ω_X H_U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_X] [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) (f : M) (α : H_U) :
    ∫ ω, f (X ω) * P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P =
      ∫ ω, f (X ω) * ⟪U ω, α⟫_ℝ ∂P := by
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›)
    (stronglyMeasurable_comap_comp M hmeas_ker X f)
    (integrable_comp_mul_inner M hX hmeas_ker hU.aestronglyMeasurable hcross f α)
    ((innerSL ℝ α).integrable_comp hU)
  have h1 : ∫ ω, f (X ω) *
        P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P =
      ∫ ω, P[fun ω' ↦ f (X ω') * ⟪α, U ω'⟫_ℝ |
        MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P :=
    (integral_congr_ae hpull).symm
  rw [h1, integral_condExp hX.comap_le]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [real_inner_comm])

/-! ### 2. Uncentered Regression Operator and Weak Conditional Mean -/

section UncenteredRegression

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- The **uncentered regression operator** `R_XU = M_XX⁻¹ M_XU : H_U →ₗ[ℝ] M`, defined via the
self-adjoint Moore–Penrose range inverse of `RKHS.uncenteredCovOp M X P`. -/
def uncenteredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) : H_U →ₗ[ℝ] M where
  toFun h := ContinuousLinearMap.selfAdjointRangeInv (RKHS.uncenteredCovOp M X P) hself
    ⟨RKHS.uncenteredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩
  map_add' h₁ h₂ := by
    have hsub : (⟨RKHS.uncenteredCrossCovOp M X U P (h₁ + h₂), hran ⟨h₁ + h₂, rfl⟩⟩ :
        LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) =
        ⟨RKHS.uncenteredCrossCovOp M X U P h₁, hran ⟨h₁, rfl⟩⟩ +
        ⟨RKHS.uncenteredCrossCovOp M X U P h₂, hran ⟨h₂, rfl⟩⟩ := Subtype.ext (map_add _ h₁ h₂)
    rw [hsub, ContinuousLinearMap.selfAdjointRangeInv_add]
  map_smul' c h := by
    have hsub : (⟨RKHS.uncenteredCrossCovOp M X U P (c • h), hran ⟨c • h, rfl⟩⟩ :
        LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) =
        c • ⟨RKHS.uncenteredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := Subtype.ext (map_smul _ c h)
    rw [hsub, ContinuousLinearMap.selfAdjointRangeInv_smul, RingHom.id_apply]

theorem uncenteredRegOp_def (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    uncenteredRegOp M X U P hself hran h =
      ContinuousLinearMap.selfAdjointRangeInv (RKHS.uncenteredCovOp M X P) hself
        ⟨RKHS.uncenteredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem uncenteredRegOp_apply (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    uncenteredRegOp M X U P hself hran h =
      ContinuousLinearMap.selfAdjointRangeInv (RKHS.uncenteredCovOp M X P) hself
        ⟨RKHS.uncenteredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ := by rfl

/-- Normal equation for the uncentered regression operator: `M_XX (R_XU h) = M_XU h`. -/
@[grind =]
theorem uncenteredCovOp_comp_uncenteredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) (h : H_U) :
    RKHS.uncenteredCovOp M X P (uncenteredRegOp M X U P hself hran h) =
      RKHS.uncenteredCrossCovOp M X U P h := by
  rw [uncenteredRegOp_def, ContinuousLinearMap.apply_selfAdjointRangeInv]

/-- Uniqueness of the uncentered regression operator when `M_XX` is injective. -/
theorem eq_uncenteredRegOp_of_apply_eq (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hker : LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥)
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M))
    {h : H_U} {g : M}
    (hg : RKHS.uncenteredCovOp M X P g = RKHS.uncenteredCrossCovOp M X U P h) :
    g = uncenteredRegOp M X U P hself hran h := by
  have hsub : (⟨RKHS.uncenteredCrossCovOp M X U P h, hran ⟨h, rfl⟩⟩ :
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M)) =
      ⟨RKHS.uncenteredCovOp M X P g, ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
  rw [uncenteredRegOp_def, hsub,
    ContinuousLinearMap.selfAdjointRangeInv_eq_of_ker_eq_bot _ hself hker g]

/-- **Boundedness implies extended Carleman** for the uncentered regression operator. -/
theorem isExtendedCarleman_uncenteredRegOp (X : Ω → Ω_X) (U : Ω → H_U) (P : Measure Ω)
    (hself : IsSelfAdjoint (RKHS.uncenteredCovOp M X P))
    (hran : LinearMap.range (RKHS.uncenteredCrossCovOp M X U P : H_U →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M))
    (hR : ∃ R : H_U →L[ℝ] M, ∀ h : H_U, R h = uncenteredRegOp M X U P hself hran h) :
    RKHS.IsExtendedCarleman (uncenteredRegOp M X U P hself hran) := by
  obtain ⟨R, hReq⟩ := hR
  rw [show uncenteredRegOp M X U P hself hran = R.toLinearMap from
    LinearMap.ext fun h ↦ (hReq h).symm]
  exact RKHS.isExtendedCarleman_of_continuousLinearMap R

end UncenteredRegression

section UncenteredWeakCondExpDefs

variable {Ω Ω_X H_U M : Type*} [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
  [CompleteSpace H_U] [NormedAddCommGroup M] [InnerProductSpace ℝ M] [RKHS ℝ M Ω_X ℝ]

/-- Pointwise **uncentered weak conditional expectation** at `x : Ω_X` associated to a bounded
regression operator `R_XU : H_U →L[ℝ] M`, defined as its extended Carleman inducing function. -/
def uncenteredWeakCondExpAt (R_XU : H_U →L[ℝ] M) (x : Ω_X) : H_U :=
  (RKHS.isExtendedCarleman_of_continuousLinearMap R_XU).inducingFun x

theorem uncenteredWeakCondExpAt_def (R_XU : H_U →L[ℝ] M) (x : Ω_X) :
    uncenteredWeakCondExpAt R_XU x =
      (RKHS.isExtendedCarleman_of_continuousLinearMap R_XU).inducingFun x := by rfl

/-- The **uncentered weak conditional expectation** random element `ω ↦ λ_{R_XU}(X ω)`. -/
def uncenteredWeakCondExp (R_XU : H_U →L[ℝ] M) (X : Ω → Ω_X) (ω : Ω) : H_U :=
  uncenteredWeakCondExpAt R_XU (X ω)

theorem uncenteredWeakCondExp_def (R_XU : H_U →L[ℝ] M) (X : Ω → Ω_X) (ω : Ω) :
    uncenteredWeakCondExp R_XU X ω = uncenteredWeakCondExpAt R_XU (X ω) := by rfl

@[simp, grind =]
theorem uncenteredWeakCondExp_apply (R_XU : H_U →L[ℝ] M) (X : Ω → Ω_X) (ω : Ω) :
    uncenteredWeakCondExp R_XU X ω = uncenteredWeakCondExpAt R_XU (X ω) := by rfl

/-- Adjoint representation:
`uncenteredWeakCondExpAt R_XU x = R_XU.adjoint (RKHS.kerFun M x 1)`. -/
theorem uncenteredWeakCondExpAt_eq_adjoint_kerFun [CompleteSpace M] (R_XU : H_U →L[ℝ] M)
    (x : Ω_X) :
    uncenteredWeakCondExpAt R_XU x = R_XU.adjoint (RKHS.kerFun M x 1) := by
  rw [uncenteredWeakCondExpAt_def, RKHS.inducingFun_clm_eq_adjoint_kerFun]

@[simp, grind =]
theorem inner_uncenteredWeakCondExpAt (R_XU : H_U →L[ℝ] M) (x : Ω_X) (α : H_U) :
    ⟪α, uncenteredWeakCondExpAt R_XU x⟫_ℝ = R_XU α x := by
  rw [uncenteredWeakCondExpAt_def, RKHS.IsExtendedCarleman.inner_inducingFun_right]; rfl

@[simp, grind =]
theorem uncenteredWeakCondExpAt_inner (R_XU : H_U →L[ℝ] M) (x : Ω_X) (α : H_U) :
    ⟪uncenteredWeakCondExpAt R_XU x, α⟫_ℝ = R_XU α x := by
  rw [uncenteredWeakCondExpAt_def, RKHS.IsExtendedCarleman.inner_inducingFun_left]; rfl

end UncenteredWeakCondExpDefs

section UncenteredTheorems

variable {Ω Ω_X H_U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X]
  [NormedAddCommGroup H_U] [InnerProductSpace ℝ H_U]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- **Uncentered regression operator recovers conditional expectation** (scalar projections):
under the diagonal and cross-moment integrability conditions and `Integrable U P`, if `R_XU`
solves `M_XX (R_XU α) = M_XU α` and `P[fun ω ↦ ⟪α, U ω⟫_ℝ | comap X]` belongs to
`(rkhsL2Subspace M X P).topologicalClosure`, then
`(fun ω ↦ R_XU α (X ω)) =ᵐ[P] P[fun ω ↦ ⟪α, U ω⟫_ℝ | comap X]`. -/
theorem uncenteredRegOp_ae_eq_condExp_inner {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU : H_U →ₗ[ℝ] M} (α : H_U)
    (hsol : RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hmem : hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
      (rkhsL2Subspace M X P).topologicalClosure) :
    (fun ω ↦ R_XU α (X ω)) =ᵐ[P]
      P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  have hmX : MeasurableSpace.comap X ‹MeasurableSpace Ω_X› ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hmeas_X := aestronglyMeasurable_kerFun_comp M P hX hmeas_ker
  have hcov_int := RKHS.integrable_rankOne_kerFun_self M hmeas_X hdiag
  have hcross_int := RKHS.integrable_rankOne_kerFun_cross M hmeas_X hU.aestronglyMeasurable hcross
  have hR_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag (R_XU α)
  set gLp : Lp ℝ 2 P := hR_memLp.toLp (fun ω ↦ R_XU α (X ω))
  set eLp : Lp ℝ 2 P := hL2.toLp
    (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›])
  set K : Submodule ℝ (Lp ℝ 2 P) := (rkhsL2Subspace M X P).topologicalClosure
  have hdiff_K : gLp - eLp ∈ K :=
    K.sub_mem (Submodule.le_topologicalClosure _ (mem_rkhsL2Subspace_toLp M (R_XU α) hR_memLp)) hmem
  have hdiff_orth : gLp - eLp ∈ Kᗮ := by
    rw [show Kᗮ = (rkhsL2Subspace M X P)ᗮ from (rkhsL2Subspace M X P).orthogonal_closure,
      Submodule.mem_orthogonal]
    rintro φ ⟨f, hfφ⟩
    rw [inner_sub_right]
    have hinner_g : ⟪φ, gLp⟫_ℝ = ⟪f, RKHS.uncenteredCovOp M X P (R_XU α)⟫_ℝ := by
      rw [L2.inner_def, RKHS.inner_uncenteredCovOp M hcov_int f (R_XU α)]
      refine integral_congr_ae ?_
      filter_upwards [hfφ, show (gLp : Ω → ℝ) =ᵐ[P] fun ω ↦ R_XU α (X ω) from
        hR_memLp.coeFn_toLp] with ω hφω hgω
      simp only [RCLike.inner_apply, conj_trivial, hφω, hgω, mul_comm]
    have hinner_e : ⟪φ, eLp⟫_ℝ = ⟪f, RKHS.uncenteredCrossCovOp M X U P α⟫_ℝ := by
      rw [L2.inner_def, RKHS.inner_uncenteredCrossCovOp M hcross_int f α]
      have h1 : ∫ ω, ⟪φ ω, eLp ω⟫_ℝ ∂P =
          ∫ ω, f (X ω) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfφ, show (eLp : Ω → ℝ) =ᵐ[P] _ from hL2.coeFn_toLp] with ω hφω heω
        simp only [RCLike.inner_apply, conj_trivial, hφω, heω, mul_comm]
      rw [h1, integral_mul_condExp_inner M hX hmeas_ker hcross hU f α]
    rw [hinner_g, hinner_e, hsol, sub_self]
  have heq : gLp = eLp :=
    sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (K.inf_orthogonal_eq_bot ▸ ⟨hdiff_K, hdiff_orth⟩))
  filter_upwards [show (gLp : Ω → ℝ) =ᵐ[P] fun ω ↦ R_XU α (X ω) from hR_memLp.coeFn_toLp,
    show (eLp : Ω → ℝ) =ᵐ[P] _ from hL2.coeFn_toLp] with ω hgω heω
  rw [← hgω, heq, heω]

/-- Under the hypotheses of `uncenteredRegOp_ae_eq_condExp_inner`, `P[⟪α, U⟫ | comap X]` agrees
almost everywhere with `g ∘ X` for some `g ∈ LinearMap.range R_XU`. -/
theorem exists_mem_range_uncenteredRegOp_ae_eq_condExp_inner {X : Ω → Ω_X} {U : Ω → H_U}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU : H_U →ₗ[ℝ] M} (α : H_U)
    (hsol : RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hmem : hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
      (rkhsL2Subspace M X P).topologicalClosure) :
    ∃ g ∈ LinearMap.range R_XU,
      (fun ω ↦ g (X ω)) =ᵐ[P]
        P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] :=
  ⟨R_XU α, ⟨α, rfl⟩,
    uncenteredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU α hsol hL2 hmem⟩

/-- **Uncentered weak conditional expectation equals the true conditional expectation**:
on a separable Hilbert space `H_U`, if a bounded uncentered regression operator `R_XU : H_U →L[ℝ] M`
solves `M_XX (R_XU α) = M_XU α` for all `α` and every `P[⟪α, U⟫ | comap X]` lies in
`(rkhsL2Subspace M X P).topologicalClosure`, then
`uncenteredWeakCondExp R_XU X =ᵐ[P] P[U | comap X]`. -/
theorem uncenteredWeakCondExp_ae_eq_condExp [CompleteSpace H_U] [SeparableSpace H_U]
    {X : Ω → Ω_X} {U : Ω → H_U} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P)
    (hU : Integrable U P) {R_XU : H_U →L[ℝ] M}
    (hsol : ∀ α : H_U,
      RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α)
    (hclose : ∀ α : H_U,
      ∃ hL2 : MemLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P,
        hL2.toLp (P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) ∈
          (rkhsL2Subspace M X P).topologicalClosure) :
    uncenteredWeakCondExp R_XU X =ᵐ[P]
      P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] := by
  refine ae_eq_of_forall_inner_ae_eq fun α ↦ ?_
  obtain ⟨hL2, hmem⟩ := hclose α
  have h1 := uncenteredRegOp_ae_eq_condExp_inner M hX hmeas_ker hdiag hcross hU
    (R_XU := R_XU.toLinearMap) α (hsol α) hL2 hmem
  have h2 := (innerSL ℝ α).comp_condExp_comm hU
    (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›)
  filter_upwards [h1, h2] with ω h1ω h2ω
  have h2ω' : ⟪α, P[U | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω⟫_ℝ =
      P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›] ω := h2ω
  simp only [uncenteredWeakCondExp_apply, inner_uncenteredWeakCondExpAt, h2ω']
  exact h1ω

end UncenteredTheorems

end Papers.arxiv_2310_07817
