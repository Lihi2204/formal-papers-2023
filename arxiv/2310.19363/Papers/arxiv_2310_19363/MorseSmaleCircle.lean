module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyue Zhang, "Notes on any given number
   of non-hyperbolic physical measures of some partially hyperbolic diffeomorphism",
   arXiv:2310.19363v2, https://arxiv.org/abs/2310.19363v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.PhysicalMeasure
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.WarpedSurface
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Explicit Morse–Smale Circle Diffeomorphism with `2 * l` Alternating Fixed Points

This module constructs an explicit `C^∞` (and `C¹`) Morse–Smale circle diffeomorphism
`Papers.«arxiv-2310.19363».msCircle l hl : UnitAddCircle ≃ₜ UnitAddCircle` for any positive
integer `l ≥ 1` (`hl : 0 < l`), lifted from the real diffeomorphism
`msLift l θ = θ + (1 / (4 * π * l)) * sin (2 * π * l * θ)`, and establishes all dynamical,
differential, topological, and measure-theoretic properties needed for the product construction
in `main.tex`.

## Main declarations

- `Papers.«arxiv-2310.19363».msLift`, `Papers.«arxiv-2310.19363».contDiff_msLift`,
  `Papers.«arxiv-2310.19363».hasDerivAt_msLift`, `Papers.«arxiv-2310.19363».deriv_msLift_eq`,
  `Papers.«arxiv-2310.19363».half_le_deriv_msLift`,
  `Papers.«arxiv-2310.19363».deriv_msLift_le_three_halves`,
  `Papers.«arxiv-2310.19363».strictMono_msLift`, `Papers.«arxiv-2310.19363».surjective_msLift`,
  `Papers.«arxiv-2310.19363».msLiftHomeo`,
  `Papers.«arxiv-2310.19363».contDiff_msLiftHomeo_symm`,
  `Papers.«arxiv-2310.19363».msLift_add_int`,
  `Papers.«arxiv-2310.19363».msLiftHomeo_symm_add_int`: smooth lift `ℝ → ℝ`, derivative bounds
  `1 / 2 ≤ deriv (msLift l) θ ≤ 3 / 2`, `C¹` inverse, and `ℤ`-equivariance.
- `Papers.«arxiv-2310.19363».msCircle`, `Papers.«arxiv-2310.19363».msCircle_coe`,
  `Papers.«arxiv-2310.19363».msCircle_symm_coe`, `Papers.«arxiv-2310.19363».contMDiff_msCircle`,
  `Papers.«arxiv-2310.19363».contMDiff_msCircle_symm`,
  `Papers.«arxiv-2310.19363».mfderiv_msCircle_coe`,
  `Papers.«arxiv-2310.19363».norm_mfderiv_msCircle_le`,
  `Papers.«arxiv-2310.19363».norm_mfderiv_msCircle_iterate`: descended circle diffeomorphism,
  differential formula, and `‖Df^n_z(v)‖ ≤ (3 / 2) ^ n * ‖v‖`.
- `Papers.«arxiv-2310.19363».msSource`, `Papers.«arxiv-2310.19363».msSink`,
  `Papers.«arxiv-2310.19363».msFixedPt`, `Papers.«arxiv-2310.19363».injective_msFixedPt`,
  `Papers.«arxiv-2310.19363».injective_msSource`, `Papers.«arxiv-2310.19363».injective_msSink`,
  `Papers.«arxiv-2310.19363».msSource_ne_msSink`,
  `Papers.«arxiv-2310.19363».range_msFixedPt_eq_union`,
  `Papers.«arxiv-2310.19363».msCircle_msSource`,
  `Papers.«arxiv-2310.19363».mfderiv_msCircle_msSource`,
  `Papers.«arxiv-2310.19363».msCircle_msSink`,
  `Papers.«arxiv-2310.19363».mfderiv_msCircle_msSink`,
  `Papers.«arxiv-2310.19363».nonwanderingSet_msCircle`: the `2 * l` alternating sources
  (`df = 3 / 2`) and sinks (`df = 1 / 2`) exhausting `Dynamics.nonwanderingSet (msCircle l hl)`.
- `Papers.«arxiv-2310.19363».msSinkArc`, `Papers.«arxiv-2310.19363».isOpen_msSinkArc`,
  `Papers.«arxiv-2310.19363».msSink_mem_msSinkArc`,
  `Papers.«arxiv-2310.19363».pairwise_disjoint_msSinkArc`,
  `Papers.«arxiv-2310.19363».iUnion_msSinkArc_eq_compl_range_msSource`,
  `Papers.«arxiv-2310.19363».tendsto_msCircle_iterate_of_mem_msSinkArc`,
  `Papers.«arxiv-2310.19363».volume_msSinkArc`,
  `Papers.«arxiv-2310.19363».volume_msSinkArc_pos`,
  `Papers.«arxiv-2310.19363».volume_compl_iUnion_msSinkArc`: pairwise disjoint open basin arcs
  of Riemannian volume `1 / l` converging to the corresponding sinks and covering full
  Riemannian volume on `UnitAddCircle`.

## Source correspondence

Corresponds to the construction of the `C¹` Morse–Smale circle diffeomorphism `h : S¹ → S¹`
with `2 * l` alternating fixed points `{u₁, …, u_{2l}}` and open sink basins `(u_{2i-1}, u_{2i+1})`
in `main.tex` (construction of `g` and proof of Theorem 0.3).
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold PhysicalMeasure TauCeti Topology

namespace Papers.arxiv_2310_19363

/-! ### 1. Smooth real lift on `ℝ` -/

/-- Smooth real lift `θ ↦ θ + (1 / (4 * π * l)) * sin (2 * π * l * θ)` of the circle
Morse–Smale diffeomorphism with `2 * l` alternating sources and sinks. -/
def msLift (l : ℕ) (θ : ℝ) : ℝ :=
  θ + (1 / (4 * Real.pi * l)) * Real.sin (2 * Real.pi * l * θ)

/-- Definitional unfolding of `msLift`. -/
lemma msLift_def (l : ℕ) (θ : ℝ) :
    msLift l θ = θ + (1 / (4 * Real.pi * l)) * Real.sin (2 * Real.pi * l * θ) :=
  rfl

/-- The real lift `msLift l` is `C^∞` smooth for every `l : ℕ`. -/
theorem contDiff_msLift (l : ℕ) : ContDiff ℝ ∞ (msLift l) := by
  change ContDiff ℝ ∞
    (fun θ : ℝ ↦ θ + (1 / (4 * Real.pi * l)) * Real.sin (2 * Real.pi * l * θ))
  exact contDiff_id.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- Pointwise derivative of `msLift l` for `0 < l`:
`deriv (msLift l) θ = 1 + (1 / 2) * cos (2 * π * l * θ)`. -/
theorem hasDerivAt_msLift (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    HasDerivAt (msLift l) (1 + (1 / 2) * Real.cos (2 * Real.pi * l * θ)) θ := by
  have hmul : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * l * x) (2 * Real.pi * l) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi * l)
  have hsin :
      HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * l * x))
        (Real.cos (2 * Real.pi * l * θ) * (2 * Real.pi * l)) θ :=
    (Real.hasDerivAt_sin (2 * Real.pi * l * θ)).comp θ hmul
  have hadd := (hasDerivAt_id θ).add (hsin.const_mul (1 / (4 * Real.pi * l)))
  rw [show (id + fun y ↦ 1 / (4 * Real.pi * l) * Real.sin (2 * Real.pi * l * y)) = msLift l
    from rfl] at hadd
  convert hadd using 1
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Formula for `deriv (msLift l) θ` when `0 < l`. -/
@[simp, grind =]
theorem deriv_msLift_eq (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    deriv (msLift l) θ = 1 + (1 / 2) * Real.cos (2 * Real.pi * l * θ) :=
  (hasDerivAt_msLift l hl θ).deriv

/-- Uniform lower bound `1 / 2 ≤ deriv (msLift l) θ` when `0 < l`. -/
theorem half_le_deriv_msLift (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    (1 / 2 : ℝ) ≤ deriv (msLift l) θ := by
  rw [deriv_msLift_eq l hl θ]
  linarith [Real.neg_one_le_cos (2 * Real.pi * l * θ)]

/-- Uniform upper bound `deriv (msLift l) θ ≤ 3 / 2` when `0 < l`. -/
theorem deriv_msLift_le_three_halves (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    deriv (msLift l) θ ≤ 3 / 2 := by
  rw [deriv_msLift_eq l hl θ]
  linarith [Real.cos_le_one (2 * Real.pi * l * θ)]

/-- The real lift `msLift l` is strictly increasing for `0 < l`. -/
theorem strictMono_msLift (l : ℕ) (hl : 0 < l) : StrictMono (msLift l) :=
  strictMono_of_deriv_pos fun θ ↦ by linarith [half_le_deriv_msLift l hl θ]

/-- The real lift `msLift l` is surjective onto `ℝ` for `0 < l`. -/
theorem surjective_msLift (l : ℕ) (hl : 0 < l) : Function.Surjective (msLift l) := by
  intro y
  have hden : (1 : ℝ) ≤ 4 * Real.pi * l := by
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hbound : ∀ x : ℝ, |msLift l x - x| ≤ 1 := fun x ↦ by
    rw [msLift_def, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity), one_div]
    calc (4 * Real.pi * l)⁻¹ * |Real.sin (2 * Real.pi * l * x)|
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hden) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hlo : msLift l (y - 1) ≤ y := by
    linarith [(abs_le.mp (hbound (y - 1))).2]
  have hhi : y ≤ msLift l (y + 1) := by
    linarith [(abs_le.mp (hbound (y + 1))).1]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
    (contDiff_msLift l).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- The real lift `msLift l` bundled as a homeomorphism `ℝ ≃ₜ ℝ` for `0 < l`. -/
def msLiftHomeo (l : ℕ) (hl : 0 < l) : ℝ ≃ₜ ℝ :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (msLift l) ⟨(strictMono_msLift l hl).injective, surjective_msLift l hl⟩)
    (contDiff_msLift l).continuous
    (isOpenMap_of_hasStrictDerivAt
      (fun x ↦ (contDiff_msLift l).contDiffAt.hasStrictDerivAt (hasDerivAt_msLift l hl x)
        (by simp))
      fun x ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * l * x)])

/-- Definitional unfolding of `msLiftHomeo`. -/
lemma msLiftHomeo_def (l : ℕ) (hl : 0 < l) : ⇑(msLiftHomeo l hl) = msLift l :=
  rfl

/-- Evaluation of `msLiftHomeo` equals `msLift`. -/
@[simp, grind =]
lemma msLiftHomeo_apply (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    msLiftHomeo l hl θ = msLift l θ :=
  rfl

/-- The inverse `(msLiftHomeo l hl).symm : ℝ → ℝ` is `C¹` smooth for `0 < l`. -/
theorem contDiff_msLiftHomeo_symm (l : ℕ) (hl : 0 < l) :
    ContDiff ℝ 1 (msLiftHomeo l hl).symm := by
  let g : ℝ → ℝ := (msLiftHomeo l hl).symm
  have hg_cont : Continuous g := (msLiftHomeo l hl).symm.continuous
  have hderiv : ∀ y : ℝ,
      HasDerivAt g (1 + (1 / 2) * Real.cos (2 * Real.pi * l * g y))⁻¹ y := fun y ↦
    HasDerivAt.of_local_left_inverse hg_cont.continuousAt (hasDerivAt_msLift l hl (g y))
      (by linarith [Real.neg_one_le_cos (2 * Real.pi * l * g y)])
      (Filter.Eventually.of_forall fun z ↦ (msLiftHomeo l hl).apply_symm_apply z)
  have hdiff : Differentiable ℝ g := fun y ↦ (hderiv y).differentiableAt
  have hderiv_eq : deriv g = fun y ↦ (1 + (1 / 2) * Real.cos (2 * Real.pi * l * g y))⁻¹ :=
    funext fun y ↦ (hderiv y).deriv
  have hcont_deriv : Continuous (deriv g) := by
    rw [hderiv_eq]
    refine (continuous_const.add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hg_cont)))).inv₀
      fun y hy ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hy
    linarith [Real.neg_one_le_cos (2 * Real.pi * l * g y)]
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩

/-- Integer translation equivariance of `msLift l`: `msLift l (θ + k) = msLift l θ + k`. -/
@[simp, grind =]
theorem msLift_add_int (l : ℕ) (θ : ℝ) (k : ℤ) :
    msLift l (θ + (k : ℝ)) = msLift l θ + k := by
  rw [msLift_def, msLift_def]
  have hper := (Real.sin_periodic.int_mul ((l : ℤ) * k)) (2 * Real.pi * l * θ)
  have harg : 2 * Real.pi * l * (θ + (k : ℝ)) =
      2 * Real.pi * l * θ + (((l : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, hper]
  ring

/-- Integer translation equivariance of `(msLiftHomeo l hl).symm`. -/
@[simp, grind =]
theorem msLiftHomeo_symm_add_int (l : ℕ) (hl : 0 < l) (θ : ℝ) (k : ℤ) :
    (msLiftHomeo l hl).symm (θ + (k : ℝ)) = (msLiftHomeo l hl).symm θ + k := by
  apply (msLiftHomeo l hl).injective
  rw [(msLiftHomeo l hl).apply_symm_apply, msLiftHomeo_apply, msLift_add_int,
    ← msLiftHomeo_apply l hl, (msLiftHomeo l hl).apply_symm_apply]

/-! ### 2. Descended Morse–Smale diffeomorphism on `UnitAddCircle` -/

/-- Explicit `C^∞` (and `C¹`) Morse–Smale circle diffeomorphism `UnitAddCircle ≃ₜ UnitAddCircle`
with `2 * l` alternating hyperbolic fixed points for `0 < l`. -/
def msCircle (l : ℕ) (hl : 0 < l) : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun := Quotient.lift (fun θ : ℝ ↦ (msLift l θ : UnitAddCircle)) fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.leftRel_apply).mp hxy)
    have hy : y = x + (k : ℝ) := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := by
      rw [← zsmul_one k, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [hy, msLift_add_int, AddCircle.coe_add, hk0, add_zero]
  invFun := Quotient.lift (fun θ : ℝ ↦ ((msLiftHomeo l hl).symm θ : UnitAddCircle))
    fun x y hxy ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
        ((QuotientAddGroup.leftRel_apply).mp hxy)
      have hy : y = x + (k : ℝ) := by
        rw [zsmul_eq_mul, mul_one] at hk
        linarith
      have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := by
        rw [← zsmul_one k, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rw [hy, msLiftHomeo_symm_add_int, AddCircle.coe_add, hk0, add_zero]
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H θ =>
      change ((msLiftHomeo l hl).symm (msLift l θ) : UnitAddCircle) = (θ : UnitAddCircle)
      rw [← msLiftHomeo_apply l hl, (msLiftHomeo l hl).symm_apply_apply]
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H θ =>
      change (msLift l ((msLiftHomeo l hl).symm θ) : UnitAddCircle) = (θ : UnitAddCircle)
      rw [← msLiftHomeo_apply l hl, (msLiftHomeo l hl).apply_symm_apply]
  continuous_toFun := Continuous.quotient_lift
    ((AddCircle.continuous_mk' 1).comp (contDiff_msLift l).continuous) _
  continuous_invFun := Continuous.quotient_lift
    ((AddCircle.continuous_mk' 1).comp (msLiftHomeo l hl).symm.continuous) _

/-- Action of `msCircle l hl` on a real representative `(θ : UnitAddCircle)`. -/
@[simp, grind =]
theorem msCircle_coe (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    msCircle l hl (θ : UnitAddCircle) = (msLift l θ : UnitAddCircle) :=
  rfl

/-- Action of `(msCircle l hl).symm` on a real representative `(θ : UnitAddCircle)`. -/
@[simp, grind =]
theorem msCircle_symm_coe (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    (msCircle l hl).symm (θ : UnitAddCircle) = ((msLiftHomeo l hl).symm θ : UnitAddCircle) :=
  rfl

/-- The circle map `msCircle l hl` is `C¹` (in fact `C^∞`) smooth on `UnitAddCircle`. -/
theorem contMDiff_msCircle (l : ℕ) (hl : 0 < l) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (msCircle l hl) :=
  AddCircle.contMDiff_of_comp_coe_eq rfl ((contDiff_msLift l).of_le (by simp))

/-- The inverse circle map `(msCircle l hl).symm` is `C¹` smooth on `UnitAddCircle`. -/
theorem contMDiff_msCircle_symm (l : ℕ) (hl : 0 < l) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (msCircle l hl).symm :=
  AddCircle.contMDiff_of_comp_coe_eq rfl (contDiff_msLiftHomeo_symm l hl)

/-- Manifold derivative of `msCircle l hl` at `(θ : UnitAddCircle)`. -/
theorem mfderiv_msCircle_coe (l : ℕ) (hl : 0 < l) (θ : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) (θ : UnitAddCircle) =
      deriv (msLift l) θ •
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (θ : UnitAddCircle)) := by
  have hf : HasFDerivAt (msLift l)
      (deriv (msLift l) θ • ContinuousLinearMap.id ℝ ℝ) θ := by
    convert (hasDerivAt_msLift l hl θ).hasFDerivAt using 1
    ext
    simp [deriv_msLift_eq l hl θ, mul_comm]
  exact (AddCircle.hasMFDerivAt_of_comp_coe_eq rfl hf).mfderiv

private lemma norm_tangentSpace_unitAddCircle (θ : UnitAddCircle)
    (v : TangentSpace 𝓘(ℝ) θ) :
    ‖v‖ = |tangentSpaceCastModel 𝓘(ℝ) θ v| := by
  have hsq : ‖v‖ ^ 2 = |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (TauCeti.Manifold.flatAddCircleMetric 1).inner θ v v =
      |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2
    rw [TauCeti.Manifold.flatAddCircleMetric_inner, sq_abs, sq]
  nlinarith [norm_nonneg v, abs_nonneg (tangentSpaceCastModel 𝓘(ℝ) θ v)]

/-- Uniform upper bound `‖D(msCircle l hl)_z v‖ ≤ (3 / 2) * ‖v‖` on tangent vectors. -/
theorem norm_mfderiv_msCircle_le (l : ℕ) (hl : 0 < l) (z : UnitAddCircle)
    (v : TangentSpace 𝓘(ℝ) z) :
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) z v‖ ≤ (3 / 2 : ℝ) * ‖v‖ := by
  induction z using QuotientAddGroup.induction_on with
  | H θ =>
    rw [mfderiv_msCircle_coe l hl θ]
    have h0 : 0 ≤ deriv (msLift l) θ := by linarith [half_le_deriv_msLift l hl θ]
    have hle : deriv (msLift l) θ ≤ 3 / 2 := deriv_msLift_le_three_halves l hl θ
    rw [norm_tangentSpace_unitAddCircle, norm_tangentSpace_unitAddCircle]
    change |deriv (msLift l) θ * tangentSpaceCastModel 𝓘(ℝ) (θ : UnitAddCircle) v| ≤
      (3 / 2 : ℝ) * |tangentSpaceCastModel 𝓘(ℝ) (θ : UnitAddCircle) v|
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Exponential upper bound `‖D((msCircle l hl)^[n])_z v‖ ≤ (3 / 2) ^ n * ‖v‖` along iterates.
-/
theorem norm_mfderiv_msCircle_iterate (l : ℕ) (hl : 0 < l) :
    ∀ (z : UnitAddCircle) (n : ℕ) (v : TangentSpace 𝓘(ℝ) z),
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[n]) z v‖ ≤ (3 / 2 : ℝ) ^ n * ‖v‖ := by
  intro z n v
  induction n generalizing z v with
  | zero =>
    rw [Function.iterate_zero, mfderiv_id, ContinuousLinearMap.id_apply, pow_zero, one_mul]
  | succ k ih =>
    have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) ((msCircle l hl)^[k] z) :=
      (contMDiff_msCircle l hl).mdifferentiable one_ne_zero _
    have hg : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[k]) z :=
      ((contMDiff_msCircle l hl).iterate k).mdifferentiable one_ne_zero _
    rw [Function.iterate_succ', mfderiv_comp z hf hg, ContinuousLinearMap.comp_apply]
    calc ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) ((msCircle l hl)^[k] z)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[k]) z v)‖
        ≤ (3 / 2 : ℝ) * ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[k]) z v‖ :=
          norm_mfderiv_msCircle_le l hl _ _
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ih z v) (by norm_num)
      _ = (3 / 2 : ℝ) ^ (k + 1) * ‖v‖ := by ring

/-! ### 3. Alternating sources/sinks, non-wandering set, and basin arcs -/

/-- The `i`-th expanding fixed point (source) `((i : ℝ) / l : UnitAddCircle)` of `msCircle l hl`.
-/
def msSource (l : ℕ) (i : Fin l) : UnitAddCircle :=
  (((i : ℝ) / l : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `msSource`. -/
lemma msSource_def (l : ℕ) (i : Fin l) :
    msSource l i = (((i : ℝ) / l : ℝ) : UnitAddCircle) :=
  rfl

/-- The `i`-th contracting fixed point (sink)
`(((2 * (i : ℝ) + 1) / (2 * l) : ℝ) : UnitAddCircle)` of `msCircle l hl`. -/
def msSink (l : ℕ) (i : Fin l) : UnitAddCircle :=
  ((((2 * (i : ℝ) + 1) / (2 * l) : ℝ)) : UnitAddCircle)

/-- Definitional unfolding of `msSink`. -/
lemma msSink_def (l : ℕ) (i : Fin l) :
    msSink l i = ((((2 * (i : ℝ) + 1) / (2 * l) : ℝ)) : UnitAddCircle) :=
  rfl

/-- The `m`-th fixed point `((m : ℝ) / (2 * l) : UnitAddCircle)` of `msCircle l hl`, alternating
between sources (even `m`) and sinks (odd `m`). -/
def msFixedPt (l : ℕ) (m : Fin (2 * l)) : UnitAddCircle :=
  (((m : ℝ) / (2 * l) : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `msFixedPt`. -/
lemma msFixedPt_def (l : ℕ) (m : Fin (2 * l)) :
    msFixedPt l m = (((m : ℝ) / (2 * l) : ℝ) : UnitAddCircle) :=
  rfl

private lemma msSource_eq_msFixedPt (l : ℕ) (i : Fin l) :
    msSource l i = msFixedPt l ⟨2 * i, by omega⟩ := by
  rw [msSource_def, msFixedPt_def]
  congr 1
  push_cast
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  field_simp

private lemma msSink_eq_msFixedPt (l : ℕ) (i : Fin l) :
    msSink l i = msFixedPt l ⟨2 * i + 1, by omega⟩ := by
  rw [msSink_def, msFixedPt_def]
  congr 1
  push_cast
  ring

/-- The `2 * l` fixed points `msFixedPt l` are pairwise distinct. -/
theorem injective_msFixedPt (l : ℕ) : Function.Injective (msFixedPt l) := by
  intro m n hmn
  have hl : (0 : ℝ) < 2 * l := by exact_mod_cast m.pos
  have hm : ((m : ℝ) / (2 * l)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hl]; exact_mod_cast m.isLt⟩
  have hn : ((n : ℝ) / (2 * l)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hl]; exact_mod_cast n.isLt⟩
  rw [msFixedPt_def, msFixedPt_def, AddCircle.coe_eq_coe_iff_of_mem_Ico hm hn,
    div_left_inj₀ hl.ne', Nat.cast_inj] at hmn
  exact Fin.ext hmn

/-- The `l` sources `msSource l` are pairwise distinct. -/
theorem injective_msSource (l : ℕ) : Function.Injective (msSource l) := by
  intro i j hij
  rw [msSource_eq_msFixedPt, msSource_eq_msFixedPt] at hij
  have h := injective_msFixedPt l hij
  simp only [Fin.ext_iff] at h
  exact Fin.ext (by omega)

/-- The `l` sinks `msSink l` are pairwise distinct. -/
theorem injective_msSink (l : ℕ) : Function.Injective (msSink l) := by
  intro i j hij
  rw [msSink_eq_msFixedPt, msSink_eq_msFixedPt] at hij
  have h := injective_msFixedPt l hij
  simp only [Fin.ext_iff] at h
  exact Fin.ext (by omega)

/-- Sources and sinks are disjoint: `msSource l i ≠ msSink l j`. -/
theorem msSource_ne_msSink (l : ℕ) (i j : Fin l) : msSource l i ≠ msSink l j := by
  intro hij
  rw [msSource_eq_msFixedPt, msSink_eq_msFixedPt] at hij
  have h := injective_msFixedPt l hij
  simp only [Fin.ext_iff] at h
  omega

/-- The `2 * l` fixed points partition into the `l` sinks and `l` sources. -/
theorem range_msFixedPt_eq_union (l : ℕ) :
    Set.range (msFixedPt l) = Set.range (msSink l) ∪ Set.range (msSource l) := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨m, rfl⟩
    rcases Nat.even_or_odd' m.1 with ⟨k, hk | hk⟩
    · refine Or.inr ⟨⟨k, by omega⟩, ?_⟩
      rw [msSource_eq_msFixedPt]
      congr 1
      exact Fin.ext hk.symm
    · refine Or.inl ⟨⟨k, by omega⟩, ?_⟩
      rw [msSink_eq_msFixedPt]
      congr 1
      exact Fin.ext hk.symm
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨2 * i + 1, by omega⟩, (msSink_eq_msFixedPt l i).symm⟩
    · exact ⟨⟨2 * i, by omega⟩, (msSource_eq_msFixedPt l i).symm⟩

private lemma msLift_msSource (l : ℕ) (hl : 0 < l) (i : Fin l) :
    msLift l ((i : ℝ) / l) = (i : ℝ) / l := by
  rw [msLift_def]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hper := (Real.sin_periodic.nat_mul i) 0
  have harg : 2 * Real.pi * l * ((i : ℝ) / l) = 0 + (i : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, hper, Real.sin_zero, mul_zero, add_zero]

private lemma deriv_msLift_msSource (l : ℕ) (hl : 0 < l) (i : Fin l) :
    deriv (msLift l) ((i : ℝ) / l) = 3 / 2 := by
  rw [deriv_msLift_eq l hl]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hper := (Real.cos_periodic.nat_mul i) 0
  have harg : 2 * Real.pi * l * ((i : ℝ) / l) = 0 + (i : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, hper, Real.cos_zero]
  norm_num

/-- Every `msSource l i` is a fixed point of `msCircle l hl`. -/
@[simp, grind =]
theorem msCircle_msSource (l : ℕ) (hl : 0 < l) (i : Fin l) :
    msCircle l hl (msSource l i) = msSource l i := by
  rw [msSource_def, msCircle_coe, msLift_msSource l hl i]

/-- At each source `msSource l i`, the differential of `msCircle l hl` is `(3 / 2) • id`. -/
theorem mfderiv_msCircle_msSource (l : ℕ) (hl : 0 < l) (i : Fin l) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) (msSource l i) =
      (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (msSource l i)) := by
  rw [msSource_def, mfderiv_msCircle_coe l hl ((i : ℝ) / l), deriv_msLift_msSource l hl i]

private lemma msLift_msSink (l : ℕ) (hl : 0 < l) (i : Fin l) :
    msLift l ((2 * (i : ℝ) + 1) / (2 * l)) = (2 * (i : ℝ) + 1) / (2 * l) := by
  rw [msLift_def]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hper := (Real.sin_periodic.nat_mul i) Real.pi
  have harg :
      2 * Real.pi * l * ((2 * (i : ℝ) + 1) / (2 * l)) =
        Real.pi + (i : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, hper, Real.sin_pi, mul_zero, add_zero]

private lemma deriv_msLift_msSink (l : ℕ) (hl : 0 < l) (i : Fin l) :
    deriv (msLift l) ((2 * (i : ℝ) + 1) / (2 * l)) = 1 / 2 := by
  rw [deriv_msLift_eq l hl]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hper := (Real.cos_periodic.nat_mul i) Real.pi
  have harg :
      2 * Real.pi * l * ((2 * (i : ℝ) + 1) / (2 * l)) =
        Real.pi + (i : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg, hper, Real.cos_pi]
  norm_num

/-- Every `msSink l i` is a fixed point of `msCircle l hl`. -/
@[simp, grind =]
theorem msCircle_msSink (l : ℕ) (hl : 0 < l) (i : Fin l) :
    msCircle l hl (msSink l i) = msSink l i := by
  rw [msSink_def, msCircle_coe, msLift_msSink l hl i]

/-- At each sink `msSink l i`, the differential of `msCircle l hl` is `(1 / 2) • id`. -/
theorem mfderiv_msCircle_msSink (l : ℕ) (hl : 0 < l) (i : Fin l) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (msCircle l hl) (msSink l i) =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (msSink l i)) := by
  rw [msSink_def, mfderiv_msCircle_coe l hl ((2 * (i : ℝ) + 1) / (2 * l)),
    deriv_msLift_msSink l hl i]

private lemma msLift_iterate_coe (l : ℕ) (hl : 0 < l) (n : ℕ) (θ : ℝ) :
    (msCircle l hl)^[n] (θ : UnitAddCircle) = ((msLift l)^[n] θ : UnitAddCircle) := by
  induction n generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, msCircle_coe, ih]

private lemma msLift_gt_self_on_Ioo (l : ℕ) (hl : 0 < l) (i : ℕ) {x : ℝ}
    (hx₁ : (i : ℝ) / l < x) (hx₂ : x < (2 * (i : ℝ) + 1) / (2 * l)) :
    x < msLift l x := by
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let t : ℝ := 2 * Real.pi * l * x - 2 * Real.pi * i
  have htpos : 0 < t := by
    have h1 := (div_lt_iff₀ hlpos).mp hx₁
    dsimp [t]
    nlinarith [Real.pi_pos]
  have htlt : t < Real.pi := by
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * l)).mp hx₂
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (2 * Real.pi * l * x) := by
    have hper := (Real.sin_periodic.nat_mul i) t
    have harg : 2 * Real.pi * l * x = t + (i : ℕ) * (2 * Real.pi) := by
      dsimp [t]
      ring
    rw [harg, hper]
    exact Real.sin_pos_of_pos_of_lt_pi htpos htlt
  rw [msLift_def]
  have hcoeff : 0 < (1 : ℝ) / (4 * Real.pi * l) := by positivity [Real.pi_pos]
  linarith [mul_pos hcoeff hsin]

private lemma msLift_lt_self_on_Ioo (l : ℕ) (hl : 0 < l) (i : ℕ) {x : ℝ}
    (hx₁ : (2 * (i : ℝ) + 1) / (2 * l) < x) (hx₂ : x < ((i : ℝ) + 1) / l) :
    msLift l x < x := by
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let t : ℝ := 2 * Real.pi * l * x - (Real.pi + 2 * Real.pi * i)
  have htpos : 0 < t := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * l)).mp hx₁
    dsimp [t]
    nlinarith [Real.pi_pos]
  have htlt : t < Real.pi := by
    have h2 := (lt_div_iff₀ hlpos).mp hx₂
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (2 * Real.pi * l * x) < 0 := by
    have hper := (Real.sin_periodic.nat_mul i) (t + Real.pi)
    have harg : 2 * Real.pi * l * x = (t + Real.pi) + (i : ℕ) * (2 * Real.pi) := by
      dsimp [t]
      ring
    rw [harg, hper, Real.sin_add_pi]
    linarith [Real.sin_pos_of_pos_of_lt_pi htpos htlt]
  rw [msLift_def]
  have hcoeff : 0 < (1 : ℝ) / (4 * Real.pi * l) := by positivity [Real.pi_pos]
  linarith [mul_neg_of_pos_of_neg hcoeff hsin]

private lemma msLift_Ioo_even_invariant (l : ℕ) (hl : 0 < l) (i : Fin l) {x : ℝ}
    (hx : x ∈ Set.Ioo ((i : ℝ) / l) ((2 * (i : ℝ) + 1) / (2 * l))) :
    msLift l x ∈ Set.Ioo ((i : ℝ) / l) ((2 * (i : ℝ) + 1) / (2 * l)) ∧ x < msLift l x := by
  have hgt : x < msLift l x := msLift_gt_self_on_Ioo l hl i hx.1 hx.2
  have hlt : msLift l x < (2 * (i : ℝ) + 1) / (2 * l) := by
    calc msLift l x < msLift l ((2 * (i : ℝ) + 1) / (2 * l)) := strictMono_msLift l hl hx.2
      _ = (2 * (i : ℝ) + 1) / (2 * l) := msLift_msSink l hl i
  exact ⟨⟨hx.1.trans hgt, hlt⟩, hgt⟩

private lemma msLift_Ioo_odd_invariant (l : ℕ) (hl : 0 < l) (i : Fin l) {x : ℝ}
    (hx : x ∈ Set.Ioo ((2 * (i : ℝ) + 1) / (2 * l)) (((i : ℝ) + 1) / l)) :
    msLift l x ∈ Set.Ioo ((2 * (i : ℝ) + 1) / (2 * l)) (((i : ℝ) + 1) / l) ∧
      msLift l x < x := by
  have hlt : msLift l x < x := msLift_lt_self_on_Ioo l hl i hx.1 hx.2
  have hgt : (2 * (i : ℝ) + 1) / (2 * l) < msLift l x := by
    calc (2 * (i : ℝ) + 1) / (2 * l) = msLift l ((2 * (i : ℝ) + 1) / (2 * l)) :=
          (msLift_msSink l hl i).symm
      _ < msLift l x := strictMono_msLift l hl hx.1
  exact ⟨⟨hgt, hlt.trans hx.2⟩, hlt⟩

private lemma not_isNonwanderingPt_of_mem_Ioo_even (l : ℕ) (hl : 0 < l) (i : Fin l) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo ((i : ℝ) / l) ((2 * (i : ℝ) + 1) / (2 * l))) :
    ¬ Dynamics.IsNonwanderingPt (msCircle l hl) (θ : UnitAddCircle) := by
  set a : ℝ := (i : ℝ) / l
  set b : ℝ := (2 * (i : ℝ) + 1) / (2 * l)
  have hlt_lift : θ < msLift l θ := msLift_gt_self_on_Ioo l hl i hθ.1 hθ.2
  set δ : ℝ := (msLift l θ - θ) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp
    (contDiff_msLift l).continuous.continuousAt δ hδ
  set ε : ℝ := min (min (θ - a) (b - θ)) (min η δ)
  have hε : 0 < ε := lt_min (lt_min (by linarith [hθ.1]) (by linarith [hθ.2])) (lt_min hη hδ)
  rw [Dynamics.isNonwanderingPt_iff_isOpen]
  push Not
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo (θ - ε) (θ + ε),
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo, ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩,
    fun n hn ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨x, hx, rfl⟩, hfz⟩
  rcases hfz with ⟨y, hy, hy_eq⟩
  have hsub_ab : Set.Ioo (θ - ε) (θ + ε) ⊆ Set.Ioo a b := fun u hu ↦
    ⟨by linarith [hu.1, min_le_left (min (θ - a) (b - θ)) (min η δ), min_le_left (θ - a) (b - θ)],
     by linarith [hu.2, min_le_left (min (θ - a) (b - θ)) (min η δ), min_le_right (θ - a) (b - θ)]⟩
  have hsub_Ico : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) (0 + 1) := fun u hu ↦ by
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hb1 : b ≤ 0 + 1 := by
      dsimp [b]
      rw [zero_add, div_le_one (by positivity)]
      have hi1 : (i : ℝ) + 1 ≤ l := by exact_mod_cast i.isLt
      linarith
    exact ⟨ha0.trans hu.1.le, hu.2.trans_le hb1⟩
  have hx_dist : dist x θ < η := by
    rw [Real.dist_eq, abs_lt]
    have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    constructor <;> linarith [hx.1, hx.2]
  have hfx_gt : θ + 2 * δ < msLift l x := by
    have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hcont hx_dist)).1
    dsimp [δ] at h1 ⊢
    linarith
  have hiter : ∀ m : ℕ, 1 ≤ m →
      (msLift l)^[m] x ∈ Set.Ioo a b ∧ θ + 2 * δ < (msLift l)^[m] x := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hm) with rfl | hk
      · simpa using And.intro (msLift_Ioo_even_invariant l hl i (hsub_ab hx)).1 hfx_gt
      · obtain ⟨hk_mem, hk_gt⟩ := ih hk
        obtain ⟨hk1_mem, hk1_gt⟩ := msLift_Ioo_even_invariant l hl i hk_mem
        rw [Function.iterate_succ_apply']
        exact ⟨hk1_mem, hk_gt.trans hk1_gt⟩
  obtain ⟨hxn_mem, hxn_gt⟩ := hiter n hn
  have hy_lt : y < (msLift l)^[n] x := by
    have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hy.2]
  rw [msLift_iterate_coe] at hy_eq
  have heq : (msLift l)^[n] x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub_Ico hxn_mem) (hsub_Ico (hsub_ab hy))).mp hy_eq.symm
  linarith

private lemma not_isNonwanderingPt_of_mem_Ioo_odd (l : ℕ) (hl : 0 < l) (i : Fin l) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo ((2 * (i : ℝ) + 1) / (2 * l)) (((i : ℝ) + 1) / l)) :
    ¬ Dynamics.IsNonwanderingPt (msCircle l hl) (θ : UnitAddCircle) := by
  set a : ℝ := (2 * (i : ℝ) + 1) / (2 * l)
  set b : ℝ := ((i : ℝ) + 1) / l
  have hlt_lift : msLift l θ < θ := msLift_lt_self_on_Ioo l hl i hθ.1 hθ.2
  set δ : ℝ := (θ - msLift l θ) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp
    (contDiff_msLift l).continuous.continuousAt δ hδ
  set ε : ℝ := min (min (θ - a) (b - θ)) (min η δ)
  have hε : 0 < ε := lt_min (lt_min (by linarith [hθ.1]) (by linarith [hθ.2])) (lt_min hη hδ)
  rw [Dynamics.isNonwanderingPt_iff_isOpen]
  push Not
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo (θ - ε) (θ + ε),
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo, ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩,
    fun n hn ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨x, hx, rfl⟩, hfz⟩
  rcases hfz with ⟨y, hy, hy_eq⟩
  have hsub_ab : Set.Ioo (θ - ε) (θ + ε) ⊆ Set.Ioo a b := fun u hu ↦
    ⟨by linarith [hu.1, min_le_left (min (θ - a) (b - θ)) (min η δ), min_le_left (θ - a) (b - θ)],
     by linarith [hu.2, min_le_left (min (θ - a) (b - θ)) (min η δ), min_le_right (θ - a) (b - θ)]⟩
  have hsub_Ico : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) (0 + 1) := fun u hu ↦ by
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hb1 : b ≤ 0 + 1 := by
      dsimp [b]
      rw [zero_add, div_le_one hlpos]
      exact_mod_cast i.isLt
    exact ⟨ha0.trans hu.1.le, hu.2.trans_le hb1⟩
  have hx_dist : dist x θ < η := by
    rw [Real.dist_eq, abs_lt]
    have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    constructor <;> linarith [hx.1, hx.2]
  have hfx_lt : msLift l x < θ - 2 * δ := by
    have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hcont hx_dist)).2
    dsimp [δ] at h2 ⊢
    linarith
  have hiter : ∀ m : ℕ, 1 ≤ m →
      (msLift l)^[m] x ∈ Set.Ioo a b ∧ (msLift l)^[m] x < θ - 2 * δ := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hm) with rfl | hk
      · simpa using And.intro (msLift_Ioo_odd_invariant l hl i (hsub_ab hx)).1 hfx_lt
      · obtain ⟨hk_mem, hk_lt⟩ := ih hk
        obtain ⟨hk1_mem, hk1_lt⟩ := msLift_Ioo_odd_invariant l hl i hk_mem
        rw [Function.iterate_succ_apply']
        exact ⟨hk1_mem, hk1_lt.trans hk_lt⟩
  obtain ⟨hxn_mem, hxn_lt⟩ := hiter n hn
  have hlt_y : (msLift l)^[n] x < y := by
    have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hy.1]
  rw [msLift_iterate_coe] at hy_eq
  have heq : (msLift l)^[n] x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub_Ico hxn_mem) (hsub_Ico (hsub_ab hy))).mp hy_eq.symm
  linarith

/-- The non-wandering set of `msCircle l hl` equals the finite set of `2 * l` fixed points
`Set.range (msFixedPt l)`. -/
theorem nonwanderingSet_msCircle (l : ℕ) (hl : 0 < l) :
    Dynamics.nonwanderingSet (msCircle l hl) = Set.range (msFixedPt l) := by
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · by_contra hz_not
    have hz_ico : z ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact Set.mem_univ z
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz_ico
    rw [zero_add] at hθ1
    have hlpos : (0 : ℝ) < 2 * l := by positivity
    set k : ℕ := Nat.floor (2 * (l : ℝ) * θ)
    have hk_lt : k < 2 * l := by
      rw [Nat.floor_lt (by positivity)]
      exact_mod_cast (by nlinarith : 2 * (l : ℝ) * θ < 2 * l)
    let m : Fin (2 * l) := ⟨k, hk_lt⟩
    have hm_le : (m : ℝ) / (2 * l) ≤ θ := by
      rw [div_le_iff₀ hlpos]
      have hfl := Nat.floor_le (a := 2 * (l : ℝ) * θ) (by positivity)
      change (k : ℝ) ≤ 2 * (l : ℝ) * θ at hfl
      change (k : ℝ) ≤ θ * (2 * (l : ℝ))
      linarith
    have hlt_m1 : θ < ((m : ℝ) + 1) / (2 * l) := by
      rw [lt_div_iff₀ hlpos]
      have hfl := Nat.lt_floor_add_one (2 * (l : ℝ) * θ)
      change 2 * (l : ℝ) * θ < (k : ℝ) + 1 at hfl
      change θ * (2 * (l : ℝ)) < (k : ℝ) + 1
      linarith
    have hm_lt : (m : ℝ) / (2 * l) < θ := by
      refine lt_of_le_of_ne hm_le fun heq ↦ hz_not ?_
      exact ⟨m, by rw [msFixedPt_def, heq]⟩
    rcases Nat.even_or_odd' m.1 with ⟨i, hi | hi⟩
    · have hi_lt : i < l := by omega
      have hmem : θ ∈ Set.Ioo ((i : ℝ) / l) ((2 * (i : ℝ) + 1) / (2 * l)) := by
        have hm_eq : (m : ℝ) = 2 * i := by exact_mod_cast hi
        rw [hm_eq] at hm_lt hlt_m1
        constructor
        · have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
          convert hm_lt using 1
          field_simp
        · convert hlt_m1 using 1
      exact not_isNonwanderingPt_of_mem_Ioo_even l hl ⟨i, hi_lt⟩ hmem hz
    · have hi_lt : i < l := by omega
      have hmem : θ ∈ Set.Ioo ((2 * (i : ℝ) + 1) / (2 * l)) (((i : ℝ) + 1) / l) := by
        have hm_eq : (m : ℝ) = 2 * i + 1 := by exact_mod_cast hi
        rw [hm_eq] at hm_lt hlt_m1
        constructor
        · exact hm_lt
        · have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
          convert hlt_m1 using 1
          field_simp
          ring
      exact not_isNonwanderingPt_of_mem_Ioo_odd l hl ⟨i, hi_lt⟩ hmem hz
  · rw [range_msFixedPt_eq_union]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hfix : Function.IsPeriodicPt (msCircle l hl) 1 (msSink l i) :=
        msCircle_msSink l hl i
      exact Dynamics.IsRecurrentPt.isNonwanderingPt
        (Dynamics.isUniformlyRecurrentPt_of_isPeriodicPt one_pos hfix).isRecurrentPt
    · have hfix : Function.IsPeriodicPt (msCircle l hl) 1 (msSource l i) :=
        msCircle_msSource l hl i
      exact Dynamics.IsRecurrentPt.isNonwanderingPt
        (Dynamics.isUniformlyRecurrentPt_of_isPeriodicPt one_pos hfix).isRecurrentPt

/-- The open basin arc `((↑) : ℝ → UnitAddCircle) '' Set.Ioo (i / l) ((i + 1) / l)`
surrounding the `i`-th sink `msSink l i`. -/
def msSinkArc (l : ℕ) (i : Fin l) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l)

/-- Definitional unfolding of `msSinkArc`. -/
lemma msSinkArc_def (l : ℕ) (i : Fin l) :
    msSinkArc l i = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l) :=
  rfl

/-- Each sink basin arc `msSinkArc l i` is open in `UnitAddCircle`. -/
theorem isOpen_msSinkArc (l : ℕ) (i : Fin l) : IsOpen (msSinkArc l i) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Each sink `msSink l i` lies inside its own open basin arc `msSinkArc l i`. -/
theorem msSink_mem_msSinkArc (l : ℕ) (i : Fin l) : msSink l i ∈ msSinkArc l i := by
  rw [msSink_def, msSinkArc_def]
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr i.pos
  refine ⟨(2 * (i : ℝ) + 1) / (2 * l), ⟨?_, ?_⟩, rfl⟩ <;>
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

private lemma msSinkArc_Ioo_subset_Ico (l : ℕ) (i : Fin l) :
    Set.Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l) ⊆ Set.Ico (0 : ℝ) (0 + 1) := by
  intro x hx
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr i.pos
  have ha : (0 : ℝ) ≤ (i : ℝ) / l := by positivity
  have hb : ((i : ℝ) + 1) / l ≤ 0 + 1 := by
    rw [zero_add, div_le_one hl]
    exact_mod_cast i.isLt
  exact ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩

private lemma msSinkArc_Ioo_subset_Ioc (l : ℕ) (i : Fin l) :
    Set.Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l) ⊆ Set.Ioc (0 : ℝ) (0 + 1) := by
  intro x hx
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr i.pos
  have ha : (0 : ℝ) ≤ (i : ℝ) / l := by positivity
  have hb : ((i : ℝ) + 1) / l ≤ 0 + 1 := by
    rw [zero_add, div_le_one hl]
    exact_mod_cast i.isLt
  exact ⟨ha.trans_lt hx.1, le_of_lt (hx.2.trans_le hb)⟩

/-- The `l` open sink basin arcs `msSinkArc l i` are pairwise disjoint. -/
theorem pairwise_disjoint_msSinkArc (l : ℕ) :
    Pairwise (fun i j : Fin l ↦ Disjoint (msSinkArc l i) (msSinkArc l j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (msSinkArc_Ioo_subset_Ico l i hx)
      (msSinkArc_Ioo_subset_Ico l j hy)).mp hyx.symm
  subst hxy
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr i.pos
  have hij1 : (i : ℝ) < (j : ℝ) + 1 := (div_lt_div_iff_of_pos_right hl).mp (hx.1.trans hy.2)
  have hji1 : (j : ℝ) < (i : ℝ) + 1 := (div_lt_div_iff_of_pos_right hl).mp (hy.1.trans hx.2)
  have hij_nat : i.1 < j.1 + 1 := by exact_mod_cast hij1
  have hji_nat : j.1 < i.1 + 1 := by exact_mod_cast hji1
  exact hij (Fin.ext (by omega))

/-- For `0 < l`, the union of the `l` open sink basin arcs equals the complement of the `l`
sources. -/
theorem iUnion_msSinkArc_eq_compl_range_msSource (l : ℕ) (hl : 0 < l) :
    (⋃ i : Fin l, msSinkArc l i) = (Set.range (msSource l))ᶜ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_range]
  constructor
  · rintro ⟨i, x, hx, rfl⟩ ⟨j, hj⟩
    have hj_mem : ((j : ℝ) / l) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
      exact ⟨by positivity, by rw [zero_add, div_lt_one hlpos]; exact_mod_cast j.isLt⟩
    have hxj : (j : ℝ) / l = x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hj_mem (msSinkArc_Ioo_subset_Ico l i hx)).mp
        (by simpa [msSource_def] using hj)
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have h1 : (i : ℝ) < j := (div_lt_div_iff_of_pos_right hlpos).mp (hx.1.trans_eq hxj.symm)
    have h2 : (j : ℝ) < (i : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hlpos).mp (hxj.trans_lt hx.2)
    have h1n : i.1 < j.1 := by exact_mod_cast h1
    have h2n : j.1 < i.1 + 1 := by exact_mod_cast h2
    omega
  · intro hz
    have hz_ico : z ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact Set.mem_univ z
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz_ico
    rw [zero_add] at hθ1
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    set k : ℕ := Nat.floor ((l : ℝ) * θ)
    have hk_lt : k < l := by
      rw [Nat.floor_lt (by positivity)]
      exact_mod_cast (by nlinarith : (l : ℝ) * θ < l)
    let i : Fin l := ⟨k, hk_lt⟩
    have hi_le : (i : ℝ) / l ≤ θ := by
      rw [div_le_iff₀ hlpos]
      have hfl := Nat.floor_le (a := (l : ℝ) * θ) (by positivity)
      change (k : ℝ) ≤ (l : ℝ) * θ at hfl
      change (k : ℝ) ≤ θ * (l : ℝ)
      linarith
    have hlt_i1 : θ < ((i : ℝ) + 1) / l := by
      rw [lt_div_iff₀ hlpos]
      have hfl := Nat.lt_floor_add_one ((l : ℝ) * θ)
      change (l : ℝ) * θ < (k : ℝ) + 1 at hfl
      change θ * (l : ℝ) < (k : ℝ) + 1
      linarith
    have hi_lt : (i : ℝ) / l < θ := by
      refine lt_of_le_of_ne hi_le fun heq ↦ hz ?_
      exact ⟨i, by rw [msSource_def, heq]⟩
    exact ⟨i, θ, ⟨hi_lt, hlt_i1⟩, rfl⟩

/-- Every point `z ∈ msSinkArc l i` converges under forward iteration of `msCircle l hl` to
`msSink l i`. -/
theorem tendsto_msCircle_iterate_of_mem_msSinkArc (l : ℕ) (hl : 0 < l) (i : Fin l)
    {z : UnitAddCircle} (hz : z ∈ msSinkArc l i) :
    Tendsto (fun n : ℕ ↦ (msCircle l hl)^[n] z) atTop (𝓝 (msSink l i)) := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  set mid : ℝ := (2 * (i : ℝ) + 1) / (2 * l)
  have hlim : Tendsto (fun n : ℕ ↦ (msLift l)^[n] θ) atTop (𝓝 mid) := by
    rcases lt_trichotomy θ mid with hlt | rfl | hgt
    · have hmem : ∀ n : ℕ, (msLift l)^[n] θ ∈ Set.Ioo ((i : ℝ) / l) mid := by
        intro n
        induction n with
        | zero => exact ⟨hθ.1, hlt⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (msLift_Ioo_even_invariant l hl i ih).1
      have hmono : Monotone (fun n : ℕ ↦ (msLift l)^[n] θ) :=
        monotone_nat_of_le_succ fun n ↦ by
          rw [Function.iterate_succ_apply']
          exact (msLift_Ioo_even_invariant l hl i (hmem n)).2.le
      have hbdd : BddAbove (Set.range fun n : ℕ ↦ (msLift l)^[n] θ) :=
        ⟨mid, Set.forall_mem_range.mpr fun n ↦ (hmem n).2.le⟩
      set L : ℝ := ⨆ n : ℕ, (msLift l)^[n] θ
      have hL : Tendsto (fun n : ℕ ↦ (msLift l)^[n] θ) atTop (𝓝 L) :=
        tendsto_atTop_ciSup hmono hbdd
      have hL_ge : (i : ℝ) / l < L :=
        lt_of_lt_of_le hθ.1 (by simpa using le_ciSup hbdd 0)
      have hL_le : L ≤ mid := ciSup_le fun n ↦ (hmem n).2.le
      have hfix : msLift l L = L := by
        have h1 : Tendsto (fun n : ℕ ↦ msLift l ((msLift l)^[n] θ)) atTop (𝓝 (msLift l L)) :=
          ((contDiff_msLift l).continuous.tendsto L).comp hL
        have h2 : Tendsto (fun n : ℕ ↦ msLift l ((msLift l)^[n] θ)) atTop (𝓝 L) := by
          simpa only [← Function.iterate_succ_apply'] using
            (tendsto_add_atTop_iff_nat 1).mpr hL
        exact tendsto_nhds_unique h1 h2
      have hL_eq : L = mid := by
        refine le_antisymm hL_le (le_of_not_gt fun hL_lt ↦ ?_)
        have hgt_L := msLift_gt_self_on_Ioo l hl i hL_ge hL_lt
        linarith
      rwa [hL_eq] at hL
    · have hconst : ∀ n : ℕ, (msLift l)^[n] mid = mid := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, msLift_msSink l hl i]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · have hmem : ∀ n : ℕ, (msLift l)^[n] θ ∈ Set.Ioo mid (((i : ℝ) + 1) / l) := by
        intro n
        induction n with
        | zero => exact ⟨hgt, hθ.2⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (msLift_Ioo_odd_invariant l hl i ih).1
      have hanti : Antitone (fun n : ℕ ↦ (msLift l)^[n] θ) :=
        antitone_nat_of_succ_le fun n ↦ by
          rw [Function.iterate_succ_apply']
          exact (msLift_Ioo_odd_invariant l hl i (hmem n)).2.le
      have hbdd : BddBelow (Set.range fun n : ℕ ↦ (msLift l)^[n] θ) :=
        ⟨mid, Set.forall_mem_range.mpr fun n ↦ (hmem n).1.le⟩
      set L : ℝ := ⨅ n : ℕ, (msLift l)^[n] θ
      have hL : Tendsto (fun n : ℕ ↦ (msLift l)^[n] θ) atTop (𝓝 L) :=
        tendsto_atTop_ciInf hanti hbdd
      have hL_ge : mid ≤ L := le_ciInf fun n ↦ (hmem n).1.le
      have hL_lt : L < ((i : ℝ) + 1) / l :=
        lt_of_le_of_lt (by simpa using ciInf_le hbdd 0) hθ.2
      have hfix : msLift l L = L := by
        have h1 : Tendsto (fun n : ℕ ↦ msLift l ((msLift l)^[n] θ)) atTop (𝓝 (msLift l L)) :=
          ((contDiff_msLift l).continuous.tendsto L).comp hL
        have h2 : Tendsto (fun n : ℕ ↦ msLift l ((msLift l)^[n] θ)) atTop (𝓝 L) := by
          simpa only [← Function.iterate_succ_apply'] using
            (tendsto_add_atTop_iff_nat 1).mpr hL
        exact tendsto_nhds_unique h1 h2
      have hL_eq : L = mid := by
        refine le_antisymm (le_of_not_gt fun hL_gt ↦ ?_) hL_ge
        have hlt_L := msLift_lt_self_on_Ioo l hl i hL_gt hL_lt
        linarith
      rwa [hL_eq] at hL
  simp_rw [msLift_iterate_coe l hl]
  rw [msSink_def]
  exact ((AddCircle.continuous_mk' 1).tendsto mid).comp hlim

private lemma riemannianVolume_unitAddCircle_eq_volume :
    TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle = (volume : Measure UnitAddCircle) := by
  have h1 :
      Measure.map TauCeti.WithMetric.ofWithMetric
          (TauCeti.riemannianVolume 𝓘(ℝ)
            (TauCeti.WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ)))) =
        TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle :=
    (TauCeti.WithMetric.measurePreserving_ofWithMetric
      (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))).map_eq
  exact h1.symm.trans (TauCeti.Manifold.map_ofWithMetric_riemannianVolume_flatAddCircle (1 : ℝ))

/-- Each open sink basin arc `msSinkArc l i` has Riemannian volume `ENNReal.ofReal (1 / l)`. -/
theorem volume_msSinkArc (l : ℕ) (i : Fin l) :
    TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle (msSinkArc l i) =
      ENNReal.ofReal (1 / (l : ℝ)) := by
  rw [riemannianVolume_unitAddCircle_eq_volume,
    AddCircle.add_projection_respects_measure 1 0 (isOpen_msSinkArc l i).measurableSet]
  have hpre :
      ((↑) : ℝ → UnitAddCircle) ⁻¹' msSinkArc l i ∩ Set.Ioc (0 : ℝ) (0 + 1) =
        Set.Ioo ((i : ℝ) / l) (((i : ℝ) + 1) / l) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have hyx' : y = x :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc (msSinkArc_Ioo_subset_Ioc l i hy) hx).mp hyx
      exact hyx' ▸ hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, msSinkArc_Ioo_subset_Ioc l i hx⟩
  rw [hpre, Real.volume_Ioo]
  congr 1
  ring

/-- Each open sink basin arc `msSinkArc l i` has strictly positive Riemannian volume. -/
theorem volume_msSinkArc_pos (l : ℕ) (i : Fin l) :
    0 < TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle (msSinkArc l i) := by
  rw [volume_msSinkArc l i, ENNReal.ofReal_pos]
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr i.pos
  positivity

/-- For `0 < l`, the complement of the union of all `l` open sink basin arcs has Riemannian
volume zero. -/
theorem volume_compl_iUnion_msSinkArc (l : ℕ) (hl : 0 < l) :
    TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle (⋃ i : Fin l, msSinkArc l i)ᶜ = 0 := by
  rw [iUnion_msSinkArc_eq_compl_range_msSource l hl, compl_compl, Set.range_eq_iUnion]
  exact measure_iUnion_null fun i ↦ MeasureTheory.riemannianVolume_singleton 𝓘(ℝ) (msSource l i)

end Papers.arxiv_2310_19363

end
