module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalDirichlet
public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Continuous Carriers, Bilinear Forms, and PDE Formulations for `arXiv:2302.07809v2`

Shared continuous Sobolev space `H_0^1(0, 1)`, convection-diffusion bilinear forms, `L^2(0, 1)`
forcing functionals, and 1D / multi-D PDE formulations for the model convection-diffusion problem.

## Main declarations (`namespace Papers.«arxiv-2302.07809»`)

* `H01`, `h01DerivL`, `h01ValueL`, `h01Rep`, `h01InnerForm`, `convectionForm`, `convDiffForm`,
  `l2Forcing`, `l2ForcingOfCont`
* `IsVariational1D`, `IsSimplified1D`, `IsReducedIVP1D`, `IsReducedFinalIVP1D`,
  `IsClassicalSolution1D`, `IsMultiDimRDWeak`

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v2`):
* Section 1 (`\eqref{PDE_RD}`, `\eqref{eq:var1}`, `\eqref{eq:1d-model}`, `\eqref{VF1d}`)
* Section 4.1 (`\eqref{VF1d-simplified-w}`, `\eqref{VF1d-reduced}`, `\eqref{VF1d-reduced2}`)
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Continuous Sobolev Space `H_0^1(0, 1)`, Forms, and PDE Predicates -/

/-- The canonical homogeneous Dirichlet Sobolev space `H_0^1(0, 1)` equipped with the
gradient inner product `a_0(u, v) = ∫_0^1 u'(x) v'(x) dx` and norm `|u| = ‖u'‖_{L^2}`. -/
abbrev H01 : Type := TauCeti.D1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

local instance instIsFiniteMeasureIoo01 :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Canonical weak-derivative inclusion `H_0^1(0, 1) →L[ℝ] L^2(0, 1)` (`u ↦ u'`). -/
def h01DerivL : H01 →L[ℝ] UnitIntervalL2 :=
  (TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2).toSubmodule.subtypeL

/-- Unfolding identity for `h01DerivL`. -/
theorem h01DerivL_def (u : H01) :
    h01DerivL u = (u : UnitIntervalL2) := by rfl

/-- Evaluation formula for `h01DerivL` as the underlying `L^2(0, 1)` representative. -/
@[simp, grind =]
theorem h01DerivL_apply (u : H01) : h01DerivL u = (u : UnitIntervalL2) := by rfl

/-- Norm preservation `‖h01DerivL u‖ = ‖u‖` in `H_0^1(0, 1)`. -/
@[grind =]
theorem norm_h01DerivL (u : H01) : ‖h01DerivL u‖ = ‖u‖ := by rfl

/-- Canonical `L^2(0, 1)` value embedding `H_0^1(0, 1) →L[ℝ] L^2(0, 1)` via
`W^{1,2}_0(0, 1) ≃L D^{1,2}_0(0, 1)`. -/
def h01ValueL : H01 →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p0.valueL.comp
    (TauCeti.W1p0.intervalGradientCLE
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm.toContinuousLinearMap

/-- Unfolding identity for `h01ValueL`. -/
theorem h01ValueL_def :
    h01ValueL = TauCeti.W1p0.valueL.comp
      (TauCeti.W1p0.intervalGradientCLE
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm.toContinuousLinearMap :=
  by rfl

/-- Continuous representative `u : ℝ → ℝ` (clamped on `[0, 1]`) of `u ∈ H_0^1(0, 1)`. -/
def h01Rep (u : H01) (x : ℝ) : ℝ :=
  TauCeti.D1p0.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x)

/-- Unfolding identity for `h01Rep`. -/
theorem h01Rep_def (u : H01) (x : ℝ) :
    h01Rep u x =
      TauCeti.D1p0.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) := by
  rfl

/-- Left Dirichlet boundary value `h01Rep u 0 = 0`. -/
@[simp, grind =]
theorem h01Rep_zero (u : H01) : h01Rep u 0 = 0 := by
  rw [h01Rep_def, projIcc_left]
  exact TauCeti.D1p0.intervalRepresentativeL_left zero_lt_one u

/-- Right Dirichlet boundary value `h01Rep u 1 = 0`. -/
@[simp, grind =]
theorem h01Rep_one (u : H01) : h01Rep u 1 = 0 := by
  rw [h01Rep_def, projIcc_right]
  exact TauCeti.D1p0.intervalRepresentativeL_right zero_lt_one u

/-- Continuity of `h01Rep u` on `ℝ`. -/
theorem continuous_h01Rep (u : H01) : Continuous (h01Rep u) :=
  (TauCeti.D1p0.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc

/-- Additivity `h01Rep (u + v) x = h01Rep u x + h01Rep v x`. -/
@[simp, grind =]
theorem h01Rep_add (u v : H01) (x : ℝ) :
    h01Rep (u + v) x = h01Rep u x + h01Rep v x := by
  simp [h01Rep_def]

/-- Scalar homogeneity `h01Rep (c • u) x = c * h01Rep u x`. -/
@[simp, grind =]
theorem h01Rep_smul (c : ℝ) (u : H01) (x : ℝ) :
    h01Rep (c • u) x = c * h01Rep u x := by
  simp [h01Rep_def]

/-- Negation `h01Rep (-u) x = -h01Rep u x`. -/
@[simp, grind =]
theorem h01Rep_neg (u : H01) (x : ℝ) :
    h01Rep (-u) x = -h01Rep u x := by
  simp [h01Rep_def]

/-- Subtraction `h01Rep (u - v) x = h01Rep u x - h01Rep v x`. -/
@[simp, grind =]
theorem h01Rep_sub (u v : H01) (x : ℝ) :
    h01Rep (u - v) x = h01Rep u x - h01Rep v x := by
  simp [h01Rep_def]

/-- Zero representative `h01Rep 0 x = 0`. -/
@[simp, grind =]
theorem h01Rep_zero_fun (x : ℝ) : h01Rep 0 x = 0 := by
  simp [h01Rep_def]

/-- Finite sum formula for `h01Rep`. -/
@[simp, grind =]
theorem h01Rep_sum {ι : Type*} (s : Finset ι) (u : ι → H01) (x : ℝ) :
    h01Rep (∑ i ∈ s, u i) x = ∑ i ∈ s, h01Rep (u i) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => simp [ih]

/-- Left-endpoint FTC formula `h01Rep u x = ∫ s in 0..x, (u : ℝ → ℝ) s` on `[0, 1]`. -/
theorem h01Rep_eq_intervalIntegral {u : H01} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    h01Rep u x = ∫ s in (0 : ℝ)..x, (u : ℝ → ℝ) s := by
  rw [h01Rep_def, projIcc_of_mem zero_le_one hx, TauCeti.D1p0.intervalRepresentativeL_apply]

/-- Injectivity of `h01Rep` on `H_0^1(0, 1)`. -/
theorem h01Rep_injective : Function.Injective h01Rep := fun u v h ↦
  TauCeti.D1p0.intervalRepresentativeL_injective zero_lt_one <| ContinuousMap.ext fun t ↦ by
    have ht := congrFun h t.1
    rwa [h01Rep_def, h01Rep_def, projIcc_of_mem zero_le_one t.2] at ht

/-- `h01ValueL u` agrees a.e. on `(0, 1)` with `h01Rep u`. -/
theorem h01ValueL_ae_eq_h01Rep (u : H01) :
    (h01ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h01Rep u := by
  rw [h01ValueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    TauCeti.W1p0.valueL_apply]
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
    ((TauCeti.W1p0.intervalGradientCLE
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm u :
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  filter_upwards [hae] with x hx
  rw [hx, h01Rep_def, TauCeti.D1p0.intervalRepresentativeL_def]
  rfl

/-- Interval-integral formula for `⟪g, h01ValueL v⟫_ℝ` against `h01Rep v`. -/
theorem inner_h01ValueL_eq_intervalIntegral (g : UnitIntervalL2) (v : H01) :
    ⟪g, h01ValueL v⟫_ℝ = ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * h01Rep v x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [h01ValueL_ae_eq_h01Rep v] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product form `a_0(u, v) = ∫_0^1 u'(x) v'(x) dx` on `H_0^1(0, 1)`. -/
def h01InnerForm : H01 →L[ℝ] H01 →L[ℝ] ℝ := ContinuousLinearMap.realInnerForm H01

/-- Unfolding identity for `h01InnerForm`. -/
theorem h01InnerForm_def :
    h01InnerForm = ContinuousLinearMap.realInnerForm H01 := by rfl

/-- Evaluation formula `h01InnerForm u v = ⟪u, v⟫_ℝ`. -/
@[simp, grind =]
theorem h01InnerForm_apply (u v : H01) : h01InnerForm u v = ⟪u, v⟫_ℝ := by
  rw [h01InnerForm_def, ContinuousLinearMap.realInnerForm_apply]

/-- Interval-integral formula for `h01InnerForm`. -/
theorem h01InnerForm_eq_intervalIntegral (u v : H01) :
    h01InnerForm u v = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [h01InnerForm_apply]
  exact TauCeti.D1p0.inner_eq_intervalIntegral zero_le_one u v

/-- Convection bilinear form `(v, u) ↦ (u', v)_{L^2(0, 1)} = ∫_0^1 u'(x) v(x) dx`. -/
def convectionForm : H01 →L[ℝ] H01 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H01 UnitIntervalL2 ℝ).flip h01DerivL).comp
    ((ContinuousLinearMap.realInnerForm UnitIntervalL2).comp h01ValueL)

/-- Unfolding identity for `convectionForm`. -/
theorem convectionForm_def :
    convectionForm =
      ((ContinuousLinearMap.compL ℝ H01 UnitIntervalL2 ℝ).flip h01DerivL).comp
        ((ContinuousLinearMap.realInnerForm UnitIntervalL2).comp h01ValueL) := by
  rfl

/-- Evaluation formula `convectionForm v u = ⟪h01DerivL u, h01ValueL v⟫_ℝ`. -/
@[simp, grind =]
theorem convectionForm_apply (v u : H01) :
    convectionForm v u = ⟪h01DerivL u, h01ValueL v⟫_ℝ := by
  rw [convectionForm_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.realInnerForm_apply, real_inner_comm]

/-- Interval-integral formula `convectionForm v u = ∫_0^1 u'(x) v(x) dx`. -/
theorem convectionForm_eq_intervalIntegral (v u : H01) :
    convectionForm v u = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * h01Rep v x := by
  rw [convectionForm_apply, inner_h01ValueL_eq_intervalIntegral, h01DerivL_apply]

/-- Skew-symmetry `(u', u) = 0` for all `u ∈ H_0^1(0, 1)`. -/
theorem convectionForm_self (u : H01) : convectionForm u u = 0 := by
  rw [convectionForm_eq_intervalIntegral]
  let U := (TauCeti.W1p0.intervalGradientCLE
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm u
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one (U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one U.2
  rw [htr] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hcongr : ∫ t in (0 : ℝ)..1, (u : ℝ → ℝ) t * h01Rep u t =
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
        (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hg : (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
        ℝ → ℝ) = (u : ℝ → ℝ) := by
      rw [TauCeti.W1p0.gradient_intervalGradientCLE_symm]
    rw [hg]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    rw [mul_comm, h01Rep_def, TauCeti.D1p0.intervalRepresentativeL_def]
    rfl
  simp_rw [mul_comm (TauCeti.W1p.gradient _ _)] at hibp
  rw [hcongr]
  linarith

/-- Skew-symmetry `convectionForm v u = -convectionForm u v` on `H_0^1(0, 1)`. -/
theorem convectionForm_skew (u v : H01) : convectionForm v u = -convectionForm u v := by
  have h0 := convectionForm_self (u + v)
  simp only [map_add, add_apply, convectionForm_self, zero_add, add_zero] at h0
  linarith

/-- Convection-diffusion bilinear form `b_ε(v, u) = ε a_0(u, v) + (u', v)` on `H_0^1(0, 1)`. -/
def convDiffForm (ε : ℝ) : H01 →L[ℝ] H01 →L[ℝ] ℝ :=
  ε • h01InnerForm.flip + convectionForm

/-- Unfolding identity for `convDiffForm`. -/
theorem convDiffForm_def (ε : ℝ) :
    convDiffForm ε = ε • h01InnerForm.flip + convectionForm := by rfl

/-- Evaluation formula `convDiffForm ε v u = ε * ⟪u, v⟫_ℝ + convectionForm v u`. -/
@[simp, grind =]
theorem convDiffForm_apply (ε : ℝ) (v u : H01) :
    convDiffForm ε v u = ε * ⟪u, v⟫_ℝ + convectionForm v u := by
  simp [convDiffForm_def]

/-- `L^2(0, 1)` forcing linear functional `v ↦ (f, v) = ∫_0^1 f(x) v(x) dx` on `H_0^1(0, 1)`. -/
def l2Forcing (f : UnitIntervalL2) : StrongDual ℝ H01 :=
  (ContinuousLinearMap.realInnerForm UnitIntervalL2 f).comp h01ValueL

/-- Unfolding identity for `l2Forcing`. -/
theorem l2Forcing_def (f : UnitIntervalL2) :
    l2Forcing f = (ContinuousLinearMap.realInnerForm UnitIntervalL2 f).comp h01ValueL := by rfl

/-- Evaluation formula `l2Forcing f v = ⟪f, h01ValueL v⟫_ℝ`. -/
@[simp, grind =]
theorem l2Forcing_apply (f : UnitIntervalL2) (v : H01) :
    l2Forcing f v = ⟪f, h01ValueL v⟫_ℝ := by
  rw [l2Forcing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.realInnerForm_apply]

/-- Interval-integral formula for `l2Forcing f v`. -/
theorem l2Forcing_eq_intervalIntegral (f : UnitIntervalL2) (v : H01) :
    l2Forcing f v = ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * h01Rep v x := by
  rw [l2Forcing_apply]
  exact inner_h01ValueL_eq_intervalIntegral f v

/-- Continuous-function convenience wrapper for `l2Forcing` (`f ∈ C([0, 1])`). -/
def l2ForcingOfCont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : StrongDual ℝ H01 :=
  l2Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f)

/-- Unfolding identity for `l2ForcingOfCont`. -/
theorem l2ForcingOfCont_def {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    l2ForcingOfCont hf = l2Forcing ((memLp_unitInterval_of_continuousOn hf).toLp f) := by rfl

/-- Integral formula for `l2ForcingOfCont`. -/
theorem l2ForcingOfCont_apply {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (v : H01) :
    l2ForcingOfCont hf v = ∫ x in (0 : ℝ)..1, f x * h01Rep v x := by
  rw [l2ForcingOfCont_def, l2Forcing_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_unitInterval_of_continuousOn hf).coeFn_toLp] with x hx
  rw [hx]

/-- Weak variational formulation `\eqref{VF1d}` of the 1D convection-diffusion model problem:
find `u ∈ H_0^1(0, 1)` such that `b_ε(v, u) = (f, v)` for all `v ∈ H_0^1(0, 1)`. -/
def IsVariational1D (ε : ℝ) (f : UnitIntervalL2) (u : H01) : Prop :=
  ∀ v : H01, convDiffForm ε v u = l2Forcing f v

/-- Unfolding identity for `IsVariational1D`. -/
theorem isVariational1D_def (ε : ℝ) (f : UnitIntervalL2) (u : H01) :
    IsVariational1D ε f u = ∀ v : H01, convDiffForm ε v u = l2Forcing f v := by rfl

/-- Simplified `ε = 0` variational problem `\eqref{VF1d-simplified-w}`:
`(w', v) = (f, v)` for all `v ∈ H_0^1(0, 1)`. -/
def IsSimplified1D (f : UnitIntervalL2) (w : H01) : Prop :=
  ∀ v : H01, convectionForm v w = l2Forcing f v

/-- Unfolding identity for `IsSimplified1D`. -/
theorem isSimplified1D_def (f : UnitIntervalL2) (w : H01) :
    IsSimplified1D f w = ∀ v : H01, convectionForm v w = l2Forcing f v := by rfl

/-- Reduced initial-value problem `\eqref{VF1d-reduced}` in `H^1(0, 1)`:
find `w ∈ H^1(0, 1)` with `w' = f` in `L^2(0, 1)` and `w(0) = 0`. -/
def IsReducedIVP1D (f : UnitIntervalL2)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : Prop :=
  TauCeti.W1p.gradient w = f ∧
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0

/-- Unfolding identity for `IsReducedIVP1D`. -/
theorem isReducedIVP1D_def (f : UnitIntervalL2)
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    IsReducedIVP1D f w =
      (TauCeti.W1p.gradient w = f ∧
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w
          ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0) := by rfl

/-- Reduced terminal-value problem `\eqref{VF1d-reduced2}` in `H^1(0, 1)`:
find `θ ∈ H^1(0, 1)` with `θ' = f` in `L^2(0, 1)` and `θ(1) = 0`. -/
def IsReducedFinalIVP1D (f : UnitIntervalL2)
    (θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : Prop :=
  TauCeti.W1p.gradient θ = f ∧
    TauCeti.W1p.intervalRepresentativeL zero_lt_one θ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0

/-- Unfolding identity for `IsReducedFinalIVP1D`. -/
theorem isReducedFinalIVP1D_def (f : UnitIntervalL2)
    (θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    IsReducedFinalIVP1D f θ =
      (TauCeti.W1p.gradient θ = f ∧
        TauCeti.W1p.intervalRepresentativeL zero_lt_one θ
          ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0) := by rfl

/-- Classical two-point boundary-value formulation `\eqref{eq:1d-model}`:
`u ∈ C([0, 1])`, `u` is twice differentiable on `(0, 1)` with `-ε u''(x) + u'(x) = f(x)`,
and `u(0) = u(1) = 0`. -/
def IsClassicalSolution1D (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    DifferentiableOn ℝ u (Ioo 0 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) ((deriv u x - f x) / ε) x

/-- Unfolding identity for `IsClassicalSolution1D`. -/
theorem isClassicalSolution1D_def (ε : ℝ) (f u : ℝ → ℝ) :
    IsClassicalSolution1D ε f u =
      (ContinuousOn u (Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        DifferentiableOn ℝ u (Ioo 0 1) ∧
        ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) ((deriv u x - f x) / ε) x) := by rfl

/-- Multi-dimensional variational convection-reaction-diffusion formulation `\eqref{eq:var1}`
for `\eqref{PDE_RD}` on bounded open `Ω ⊂ ℝ^d`. -/
def IsMultiDimRDWeak {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p0 volume Omega 2) : Prop :=
  TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ)) b c f u

/-- Equivalence lemma unfolding `IsMultiDimRDWeak`. -/
@[simp, grind =]
theorem isMultiDimRDWeak_iff {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p0 volume Omega 2) :
    IsMultiDimRDWeak Omega ε b c f u ↔
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ)) b c f u := by
  rw [IsMultiDimRDWeak]

end Papers.arxiv_2302_07809

end
