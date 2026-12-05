module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Planar Interception Curve: Cartesian ODE and Slope Parametrization

Formalization of the planar interception curve Cartesian arc-length equation `(3)`, differential
equation `(4)`, slope parametrization `(5)`, and tangent-intercept coordinates from Section 2 of
Yagub N. Aliyev, *Geometric Properties of Planar and Spherical Interception Curves*
(`arXiv:2305.07873v1`). The polar arc-length equation `(1)`, polar ODE `(2)`, and Maclaurin series
expansion live in `Papers.«arxiv-2305.07873».PlanarPolarODE`.

## Main definitions

* `Papers.«arxiv-2305.07873».planePt`, `origin2`, `anchorA` — canonical point constructor and
  reference points `O(0, 0)` and `A(1, 0)` in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2305.07873».SatisfiesCartesianInterceptionODE` — the planar interception ODE
  `x ^ 2 * √(1 + p ^ 2) = p * x - y`.
* `Papers.«arxiv-2305.07873».planarParamX`, `Papers.«arxiv-2305.07873».planarParamY`,
  `Papers.«arxiv-2305.07873».planarParamPt` — the slope-parametrized representation `(x(p), y(p))`
  for `p ≥ 0`.
* `Papers.«arxiv-2305.07873».planarRayQ`, `planarTangentU`, `planarTangentF`, `planarTangentT` —
  the ray and tangent-intercept points `Q, U, F, T`.

## Main results

* `Papers.«arxiv-2305.07873».cartesian_arcLength_imp_ODE` — differentiating the Cartesian
  arc-length identity `(3)` yields the Cartesian ODE `(4)`.
* `Papers.«arxiv-2305.07873».planarParam_bounds`, `deriv_planarParamX_pos` — positivity,
  unit-interval bounds, and strict monotonicity of `planarParamX`.
* `Papers.«arxiv-2305.07873».planarParam_satisfies_ODE` — `(planarParamX p, planarParamY p)`
  satisfies `SatisfiesCartesianInterceptionODE` for all `p`.
* `Papers.«arxiv-2305.07873».planarParam_arcLength` — Cartesian arc-length identity `(3)` along
  the slope parametrization `(5)`.
* `Papers.«arxiv-2305.07873».planarParam_cartesian_graph` — inversion of `planarParamX` on
  `(0, 1)` showing `y(x) = planarParamY (p_of_x x)` has derivative `p_of_x x` and satisfies both
  the Cartesian ODE `(4)` and the Cartesian arc-length identity `(3)`.

## Source correspondence

* Section 2 (`\label{sec2}`): Equations `(3)`–`(5)` and tangent-intercept coordinates in the proof
  of Theorem 1.

## Formalization notes

* At `untitled-2.tex:121`, the intermediate linear ODE in `x(p)` is printed as
  `dx/dp - x p / (2 √(p^2 + 1)) = 1 / (2 √(p^2 + 1))`; differentiating `y = p x - x^2 √(p^2+1)`
  with `dy = p dx` yields `dx/dp + x p / (2 (p^2 + 1)) = 1 / (2 √(p^2 + 1))`, which is proved
  in `hasDerivAt_planarParamX` and integrates to the printed parametrization `(5)`.
  `Papers.«arxiv-2305.07873».planarParam_printed_ode_false` refutes the printed intermediate ODE
  both concretely at `p = 1` along `(planarParamX, planarParamY)` and for any local solution.
-/

open scoped Real
open Filter MeasureTheory Set

public section

namespace Papers.arxiv_2305_07873

/-- Canonical point in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma planePt_def (x y : ℝ) : planePt x y = WithLp.toLp 2 ![x, y] := rfl

@[simp]
lemma planePt_apply_zero (x y : ℝ) : planePt x y 0 = x := rfl

@[simp]
lemma planePt_apply_one (x y : ℝ) : planePt x y 1 = y := rfl

/-- The origin `O(0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def origin2 : EuclideanSpace ℝ (Fin 2) := planePt 0 0

lemma origin2_def : origin2 = planePt 0 0 := rfl

/-- The initial target position `A(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def anchorA : EuclideanSpace ℝ (Fin 2) := planePt 1 0

lemma anchorA_def : anchorA = planePt 1 0 := rfl

/-- Euclidean distance between two points constructed via `planePt`. -/
lemma dist_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [planePt_apply_zero, planePt_apply_one, Real.dist_eq, sq_abs]

/-- Euclidean norm of a vector constructed via `planePt`. -/
lemma norm_planePt (x y : ℝ) :
    ‖planePt x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = planePt 0 0 := by
    ext i
    fin_cases i <;> rfl
  rw [← dist_zero_right, h0, dist_planePt]
  ring_nf

/-- Euclidean inner product between two vectors constructed via `planePt`. -/
lemma inner_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (planePt x₁ y₁) (planePt x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [planePt_apply_zero, planePt_apply_one, star_trivial]
  ring

/-- Difference of two `planePt` points. -/
lemma planePt_sub_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    planePt x₁ y₁ -ᵥ planePt x₂ y₂ = planePt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-! ### Cartesian ODE `(4)` and Slope Parametrization `(5)` -/

/-- Cartesian differential equation `(4)` for the planar interception curve:
`x^2 √(1 + p^2) = p x - y` where `p = y'(x)`. -/
@[expose] def SatisfiesCartesianInterceptionODE (x y p : ℝ) : Prop :=
  x ^ 2 * Real.sqrt (1 + p ^ 2) = p * x - y

/-- Integrand `1 / (2 (t^2 + 1)^(1/4))` in the parametric representation `(5)`. -/
@[expose] noncomputable def planarParamIntegrand (t : ℝ) : ℝ :=
  1 / (2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4))

/-- Abscissa `x(p) = (p^2 + 1)^(-1/4) ∫_0^p dt / (2 (t^2 + 1)^(1/4))` from `(5)`. -/
@[expose] noncomputable def planarParamX (p : ℝ) : ℝ :=
  (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t

/-- Ordinate `y(p) = p x(p) - x(p)^2 √(p^2 + 1)` from `(5)`. -/
@[expose] noncomputable def planarParamY (p : ℝ) : ℝ :=
  p * planarParamX p - planarParamX p ^ 2 * Real.sqrt (p ^ 2 + 1)

/-- The parametric point `P(p) = (x(p), y(p))` on the planar interception curve. -/
@[expose] noncomputable def planarParamPt (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt (planarParamX p) (planarParamY p)

lemma SatisfiesCartesianInterceptionODE_def (x y p : ℝ) :
    SatisfiesCartesianInterceptionODE x y p ↔ x ^ 2 * Real.sqrt (1 + p ^ 2) = p * x - y :=
  Iff.rfl

lemma planarParamIntegrand_def (t : ℝ) :
    planarParamIntegrand t = 1 / (2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) :=
  rfl

lemma planarParamX_def (p : ℝ) :
    planarParamX p = (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t :=
  rfl

lemma planarParamY_def (p : ℝ) :
    planarParamY p = p * planarParamX p - planarParamX p ^ 2 * Real.sqrt (p ^ 2 + 1) :=
  rfl

lemma planarParamPt_def (p : ℝ) :
    planarParamPt p = planePt (planarParamX p) (planarParamY p) :=
  rfl

/-- Differentiating the Cartesian arc-length equation `(3)` yields the Cartesian interception
ODE `(4)` on `(0, a)`. -/
theorem cartesian_arcLength_imp_ODE {y : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hy : ContDiffOn ℝ 1 y (Ico (0 : ℝ) a))
    (harc : ∀ x ∈ Ioo (0 : ℝ) a,
      ∫ t in (0 : ℝ)..x, Real.sqrt (1 + deriv y t ^ 2) = y x / x) :
    (Ioo (0 : ℝ) a).Nonempty ∧
      ∀ x ∈ Ioo (0 : ℝ) a, SatisfiesCartesianInterceptionODE x (y x) (deriv y x) := by
  refine ⟨nonempty_Ioo.mpr ha, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hIco_mem : Ico (0 : ℝ) a ∈ nhds x :=
    mem_nhds_iff.mpr ⟨Ioo 0 a, Ioo_subset_Ico_self, isOpen_Ioo, hx⟩
  have hy_diff : DifferentiableAt ℝ y x :=
    (hy.differentiableOn one_ne_zero).differentiableAt hIco_mem
  have hy'_contWithin : ContinuousOn (derivWithin y (Ico (0 : ℝ) a)) (Ico (0 : ℝ) a) :=
    hy.continuousOn_derivWithin (uniqueDiffOn_Ico 0 a) le_rfl
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 + derivWithin y (Ico (0 : ℝ) a) t ^ 2)
  have hg_cont : ContinuousOn g (Ico (0 : ℝ) a) :=
    (continuousOn_const.add (hy'_contWithin.pow 2)).sqrt
  have hg_int : IntervalIntegrable g volume 0 x :=
    (hg_cont.mono (Icc_subset_Ico_right hx.2)).intervalIntegrable_of_Icc hx0.le
  have hint_g : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right hg_int
      ((hg_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg_cont.continuousAt hIco_mem)
  have hint_ev : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 + deriv y t ^ 2)) =ᶠ[nhds x]
      fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hs.1.le] at ht
    have ht_nhds : Ico (0 : ℝ) a ∈ nhds t :=
      mem_nhds_iff.mpr ⟨Ioo 0 a, Ioo_subset_Ico_self, isOpen_Ioo, ⟨ht.1, ht.2.trans_lt hs.2⟩⟩
    dsimp only [g]
    rw [derivWithin_of_mem_nhds ht_nhds]
  have hint_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 + deriv y t ^ 2)) (g x) x :=
    hint_g.congr_of_eventuallyEq hint_ev
  have hquot_deriv :
      HasDerivAt (fun s : ℝ ↦ y s / s) ((deriv y x * x - y x * 1) / x ^ 2) x :=
    hy_diff.hasDerivAt.div (hasDerivAt_id x) hx0.ne'
  have hev : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.sqrt (1 + deriv y t ^ 2)) =ᶠ[nhds x]
      (fun s : ℝ ↦ y s / s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact harc s hs
  have hfeq : g x = (deriv y x * x - y x * 1) / x ^ 2 :=
    hint_deriv.unique (hquot_deriv.congr_of_eventuallyEq hev)
  have hgx_eq : g x = Real.sqrt (1 + deriv y x ^ 2) := by
    dsimp only [g]
    rw [derivWithin_of_mem_nhds hIco_mem]
  rw [SatisfiesCartesianInterceptionODE_def, ← hgx_eq, hfeq]
  field_simp [hx0.ne']

@[simp]
lemma planarParamX_zero : planarParamX 0 = 0 := by
  simp [planarParamX]

@[simp]
lemma planarParamY_zero : planarParamY 0 = 0 := by
  simp [planarParamY]

lemma continuous_planarParamIntegrand : Continuous planarParamIntegrand := by
  unfold planarParamIntegrand
  refine continuous_const.div (continuous_const.mul ?_) fun t ↦ ?_
  · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
      Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
  · positivity

lemma planarParamIntegrand_pos (t : ℝ) : 0 < planarParamIntegrand t := by
  unfold planarParamIntegrand
  positivity

private lemma hasDerivAt_sqrt_sq_add_one (p : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) (p / Real.sqrt (p ^ 2 + 1)) p := by
  have hb : 0 < p ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ ((1 : ℝ) / 2))
      (2 * p * (1 / 2) * (p ^ 2 + 1) ^ ((1 : ℝ) / 2 - 1)) p :=
    h1.rpow_const (p := (1 : ℝ) / 2) (Or.inl hb.ne')
  have heq : (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) =
      fun s : ℝ ↦ (s ^ 2 + 1) ^ ((1 : ℝ) / 2) := by
    ext s
    exact Real.sqrt_eq_rpow (s ^ 2 + 1)
  rw [heq]
  convert h2 using 1
  have hsub : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
  rw [hsub, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hb).ne']

/-- Fundamental Theorem of Calculus for `planarParamX`:
`x'(p) = (√(p^2 + 1) - p x(p)) / (2 (p^2 + 1))`. -/
lemma hasDerivAt_planarParamX (p : ℝ) :
    HasDerivAt planarParamX
      ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) / (2 * (p ^ 2 + 1))) p := by
  have hbase : 0 < p ^ 2 + 1 := by positivity
  have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ (-(1 : ℝ) / 4))
      ((-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4 - 1) * (2 * p)) p := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).add_const (1 : ℝ)
    convert h1.rpow_const (p := -(1 : ℝ) / 4) (Or.inl hbase.ne') using 1
    ring
  have hint : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, planarParamIntegrand t)
      (planarParamIntegrand p) p :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_planarParamIntegrand.intervalIntegrable 0 p)
      (continuous_planarParamIntegrand.stronglyMeasurableAtFilter volume (nhds p))
      continuous_planarParamIntegrand.continuousAt
  have hprod := hpow.mul hint
  change HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
      ∫ t in (0 : ℝ)..s, planarParamIntegrand t) _ p
  convert hprod using 1
  unfold planarParamX planarParamIntegrand
  set q : ℝ := (p ^ 2 + 1) ^ ((1 : ℝ) / 4)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hbase ((1 : ℝ) / 4)
  have hq_neg : (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) = q⁻¹ := by
    rw [neg_div, Real.rpow_neg hbase.le]
  have hq2 : Real.sqrt (p ^ 2 + 1) = q ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [q]
    rw [← Real.rpow_natCast ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hbase.le]
    norm_num
  have hq4 : p ^ 2 + 1 = q ^ 4 := by
    dsimp [q]
    rw [← Real.rpow_natCast ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hbase.le]
    norm_num
  have hq_neg5 : (p ^ 2 + 1) ^ (-(1 : ℝ) / 4 - 1) = (q ^ 5)⁻¹ := by
    have hsub : -(1 : ℝ) / 4 - 1 = -((5 : ℝ) / 4) := by norm_num
    rw [hsub, Real.rpow_neg hbase.le]
    congr 1
    dsimp [q]
    rw [← Real.rpow_natCast ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) 5, ← Real.rpow_mul hbase.le]
    norm_num
  rw [hq_neg, hq_neg5, hq2, hq4]
  field_simp [hq_pos.ne']
  ring

/-- Fundamental Theorem of Calculus for `planarParamY`: `y'(p) = p * x'(p)`. -/
lemma hasDerivAt_planarParamY (p : ℝ) :
    HasDerivAt planarParamY
      (p * ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) / (2 * (p ^ 2 + 1)))) p := by
  have hbase : 0 < p ^ 2 + 1 := by positivity
  have hx := hasDerivAt_planarParamX p
  have hsqrt := hasDerivAt_sqrt_sq_add_one p
  have hxsq : HasDerivAt (fun s : ℝ ↦ planarParamX s ^ 2)
      (2 * planarParamX p * ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) /
        (2 * (p ^ 2 + 1)))) p := by
    convert hx.pow 2 using 1
    ring
  have hy : HasDerivAt (fun s : ℝ ↦ s * planarParamX s -
        planarParamX s ^ 2 * Real.sqrt (s ^ 2 + 1))
      ((1 * planarParamX p + p * ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) /
          (2 * (p ^ 2 + 1)))) -
        ((2 * planarParamX p * ((Real.sqrt (p ^ 2 + 1) - p * planarParamX p) /
            (2 * (p ^ 2 + 1)))) * Real.sqrt (p ^ 2 + 1) +
          planarParamX p ^ 2 * (p / Real.sqrt (p ^ 2 + 1)))) p :=
    ((hasDerivAt_id p).mul hx).sub (hxsq.mul hsqrt)
  change HasDerivAt (fun s : ℝ ↦ s * planarParamX s -
      planarParamX s ^ 2 * Real.sqrt (s ^ 2 + 1)) _ p
  convert hy using 1
  have hsq : Real.sqrt (p ^ 2 + 1) ^ 2 = p ^ 2 + 1 := Real.sq_sqrt hbase.le
  field_simp [hbase.ne', (Real.sqrt_pos.mpr hbase).ne']
  rw [hsq]
  ring

/-- Key algebraic identity: `(p^2 + 1)^(1/4) - ∫_0^p dt / (2(t^2+1)^(1/4)) =
1 - ∫_0^p (√(t^2+1) - t) / (2(t^2+1)^(3/4)) dt`. -/
lemma rpow_quarter_sub_integral_eq (p : ℝ) :
    (p ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..p, planarParamIntegrand t =
      1 - ∫ t in (0 : ℝ)..p,
        (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) := by
  have hFTC : ∫ t in (0 : ℝ)..p, t / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) =
      (p ^ 2 + 1) ^ ((1 : ℝ) / 4) - 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) p,
        HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ ((1 : ℝ) / 4))
          (t / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) t := by
      intro t _
      have ht : 0 < t ^ 2 + 1 := by positivity
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
      convert h1.rpow_const (p := (1 : ℝ) / 4) (Or.inl ht.ne') using 1
      have hsub : (1 : ℝ) / 4 - 1 = -((3 : ℝ) / 4) := by norm_num
      rw [hsub, Real.rpow_neg ht.le]
      field_simp [ht.ne']
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ t / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) volume 0 p := by
      refine Continuous.intervalIntegrable ?_ 0 p
      refine continuous_id.div (continuous_const.mul ?_) fun t ↦ ?_
      · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
          Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
      · positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  have hint1 : IntervalIntegrable planarParamIntegrand volume 0 p :=
    continuous_planarParamIntegrand.intervalIntegrable 0 p
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) volume 0 p := by
    refine Continuous.intervalIntegrable ?_ 0 p
    refine (((continuous_pow 2).add continuous_const).sqrt.sub continuous_id).div
      (continuous_const.mul ?_) fun t ↦ ?_
    · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
        Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
    · positivity
  have hint3 : IntervalIntegrable
      (fun t : ℝ ↦ t / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) volume 0 p := by
    refine Continuous.intervalIntegrable ?_ 0 p
    refine continuous_id.div (continuous_const.mul ?_) fun t ↦ ?_
    · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
        Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
    · positivity
  have hsum : (∫ t in (0 : ℝ)..p,
        (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) +
      (∫ t in (0 : ℝ)..p, t / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) =
      ∫ t in (0 : ℝ)..p, planarParamIntegrand t := by
    rw [← intervalIntegral.integral_add hint2 hint3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have ht : 0 < t ^ 2 + 1 := by positivity
    unfold planarParamIntegrand
    have hpow : (t ^ 2 + 1) ^ ((3 : ℝ) / 4) =
        Real.sqrt (t ^ 2 + 1) * (t ^ 2 + 1) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
      norm_num
    rw [hpow]
    field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    ring
  linarith [hFTC, hsum]

/-- For all `p > 0`, `0 < x(p) < 1` and `0 < y(p)`. -/
theorem planarParam_bounds {p : ℝ} (hp : 0 < p) :
    0 < planarParamX p ∧ planarParamX p < 1 ∧ 0 < planarParamY p := by
  have hbase : 0 < p ^ 2 + 1 := by positivity
  have hint_pos : 0 < ∫ t in (0 : ℝ)..p, planarParamIntegrand t :=
    (intervalIntegral.integral_pos hp continuous_planarParamIntegrand.continuousOn
      (fun t _ ↦ (planarParamIntegrand_pos t).le)) ⟨0, left_mem_Icc.mpr hp.le,
        planarParamIntegrand_pos 0⟩
  have hx_pos : 0 < planarParamX p :=
    mul_pos (Real.rpow_pos_of_pos hbase (-(1 : ℝ) / 4)) hint_pos
  have hx_lt_one : planarParamX p < 1 := by
    have hdiff : ∫ t in (0 : ℝ)..p, planarParamIntegrand t < (p ^ 2 + 1) ^ ((1 : ℝ) / 4) := by
      have hq := rpow_quarter_sub_integral_eq p
      have hcont_res : Continuous
          (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) := by
        refine (((continuous_pow 2).add continuous_const).sqrt.sub continuous_id).div
          (continuous_const.mul ?_) fun t ↦ ?_
        · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
            Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
        · positivity
      have hcont_dom : ContinuousOn (fun t : ℝ ↦ 1 / (t + 1) ^ 2) (Icc 0 p) := by
        refine continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn ?_
        intro t ht
        have : 0 ≤ t := ht.1
        positivity
      have hle_dom : ∀ t ∈ Icc (0 : ℝ) p,
          (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) ≤ 1 / (t + 1) ^ 2 := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 < t ^ 2 + 1 := by positivity
        have hsqrt1 : 1 ≤ Real.sqrt (t ^ 2 + 1) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by rw [Real.sqrt_one]; linarith [sq_nonneg t])
        have hsq_diff : (Real.sqrt (t ^ 2 + 1) - t) * (Real.sqrt (t ^ 2 + 1) + t) = 1 := by
          have : Real.sqrt (t ^ 2 + 1) ^ 2 - t ^ 2 = 1 := by
            rw [Real.sq_sqrt ht1.le]
            ring
          linarith
        have hnum_le : (Real.sqrt (t ^ 2 + 1) - t) * (t + 1) ≤ 1 := by
          have hnonneg : 0 ≤ Real.sqrt (t ^ 2 + 1) - t := by
            have : t ≤ Real.sqrt (t ^ 2 + 1) := by
              calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
                _ ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
            linarith
          nlinarith
        have hden_ge : t + 1 ≤ 2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4) := by
          have hpow4 : (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ 4 = 16 * (t ^ 2 + 1) ^ 3 := by
            calc (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ 4
                = 16 * ((t ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by ring
              _ = 16 * (t ^ 2 + 1) ^ (((3 : ℝ) / 4) * (4 : ℕ)) := by
                  rw [← Real.rpow_natCast ((t ^ 2 + 1) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul ht1.le]
              _ = 16 * (t ^ 2 + 1) ^ (3 : ℕ) := by norm_num
          have h4 : (t + 1) ^ 4 ≤ (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) ^ 4 := by
            rw [hpow4]
            have h2 : (t + 1) ^ 2 ≤ 2 * (t ^ 2 + 1) := by nlinarith [sq_nonneg (t - 1)]
            have h1le : 1 ≤ t ^ 2 + 1 := by linarith [sq_nonneg t]
            nlinarith [sq_nonneg (t + 1), sq_nonneg (t ^ 2 + 1)]
          exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h4
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (t + 1)]
      have hint_dom : ∫ t in (0 : ℝ)..p, 1 / (t + 1) ^ 2 = 1 - 1 / (p + 1) := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) p,
            HasDerivAt (fun u : ℝ ↦ -(1 / (u + 1))) (1 / (t + 1) ^ 2) t := by
          intro t ht
          rw [uIcc_of_le hp.le] at ht
          have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
          have h1 : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id t).add_const (1 : ℝ)
          convert (h1.inv ht1).neg using 1
          · ext u
            simp [one_div]
          · field_simp [ht1]
        have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t + 1) ^ 2) volume 0 p :=
          hcont_dom.intervalIntegrable_of_Icc hp.le
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        norm_num
        ring
      have hres_lt_one : ∫ t in (0 : ℝ)..p,
          (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) < 1 := by
        have hle := intervalIntegral.integral_mono_on (μ := volume) hp.le
          (hcont_res.intervalIntegrable 0 p) (hcont_dom.intervalIntegrable_of_Icc hp.le) hle_dom
        have hpos_p1 : 0 < 1 / (p + 1) := by positivity
        linarith
      linarith
    unfold planarParamX
    have hmul : (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hbase]
      norm_num
    calc (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t
        < (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) :=
          mul_lt_mul_of_pos_left hdiff (Real.rpow_pos_of_pos hbase (-(1 : ℝ) / 4))
      _ = 1 := hmul
  have hy_pos : 0 < planarParamY p := by
    set g : ℝ → ℝ := fun s ↦
      s * (s ^ 2 + 1) ^ (-(1 : ℝ) / 4) - ∫ t in (0 : ℝ)..s, planarParamIntegrand t
    have hg_deriv : ∀ s : ℝ,
        HasDerivAt g (1 / (2 * (s ^ 2 + 1) ^ ((5 : ℝ) / 4))) s := by
      intro s
      have hs : 0 < s ^ 2 + 1 := by positivity
      have h1 : HasDerivAt (fun u : ℝ ↦ u * (u ^ 2 + 1) ^ (-(1 : ℝ) / 4))
          (1 * (s ^ 2 + 1) ^ (-(1 : ℝ) / 4) +
            s * ((-(1 : ℝ) / 4) * (s ^ 2 + 1) ^ (-(1 : ℝ) / 4 - 1) * (2 * s))) s := by
        refine (hasDerivAt_id s).mul ?_
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
        convert hsq.rpow_const (p := -(1 : ℝ) / 4) (Or.inl hs.ne') using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, planarParamIntegrand t)
          (planarParamIntegrand s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (continuous_planarParamIntegrand.intervalIntegrable 0 s)
          (continuous_planarParamIntegrand.stronglyMeasurableAtFilter volume (nhds s))
          continuous_planarParamIntegrand.continuousAt
      change HasDerivAt (fun u : ℝ ↦ u * (u ^ 2 + 1) ^ (-(1 : ℝ) / 4) -
          ∫ t in (0 : ℝ)..u, planarParamIntegrand t) _ s
      convert h1.sub h2 using 1
      unfold planarParamIntegrand
      set q : ℝ := (s ^ 2 + 1) ^ ((1 : ℝ) / 4)
      have hq_pos : 0 < q := Real.rpow_pos_of_pos hs ((1 : ℝ) / 4)
      have hq_neg : (s ^ 2 + 1) ^ (-(1 : ℝ) / 4) = q⁻¹ := by
        rw [neg_div, Real.rpow_neg hs.le]
      have hq4 : s ^ 2 + 1 = q ^ 4 := by
        dsimp [q]
        rw [← Real.rpow_natCast ((s ^ 2 + 1) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hs.le]
        norm_num
      have hq5 : (s ^ 2 + 1) ^ ((5 : ℝ) / 4) = q ^ 5 := by
        dsimp [q]
        rw [← Real.rpow_natCast ((s ^ 2 + 1) ^ ((1 : ℝ) / 4)) 5, ← Real.rpow_mul hs.le]
        norm_num
      have hq_neg5 : (s ^ 2 + 1) ^ (-(1 : ℝ) / 4 - 1) = (q ^ 5)⁻¹ := by
        have hsub : -(1 : ℝ) / 4 - 1 = -((5 : ℝ) / 4) := by norm_num
        rw [hsub, Real.rpow_neg hs.le, hq5]
      rw [hq_neg, hq_neg5, hq5]
      field_simp [hq_pos.ne']
      nlinarith [hq4]
    have hg_mono : StrictMono g :=
      strictMono_of_deriv_pos fun s ↦ by
        rw [(hg_deriv s).deriv]
        positivity
    have hg_pos : 0 < g p := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [← hg0]
      exact hg_mono hp
    have hint_lt : ∫ t in (0 : ℝ)..p, planarParamIntegrand t <
        p * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) := by
      dsimp [g] at hg_pos
      linarith
    have hx_lt_p : planarParamX p * Real.sqrt (p ^ 2 + 1) < p := by
      unfold planarParamX
      have hmul : (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
          Real.sqrt (p ^ 2 + 1) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hbase, ← Real.rpow_add hbase]
        norm_num
      calc ((p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t) *
            Real.sqrt (p ^ 2 + 1)
          < ((p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4))) *
              Real.sqrt (p ^ 2 + 1) := by
            apply mul_lt_mul_of_pos_right _ (Real.sqrt_pos.mpr hbase)
            exact mul_lt_mul_of_pos_left hint_lt
              (Real.rpow_pos_of_pos hbase (-(1 : ℝ) / 4))
        _ = p * ((p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
              Real.sqrt (p ^ 2 + 1)) := by ring
        _ = p := by rw [hmul, mul_one]
    unfold planarParamY
    nlinarith
  exact ⟨hx_pos, hx_lt_one, hy_pos⟩

private lemma planarParamX_neg (p : ℝ) : planarParamX (-p) = -planarParamX p := by
  unfold planarParamX
  have heven : ∀ t : ℝ, planarParamIntegrand (-t) = planarParamIntegrand t := fun t ↦ by
    simp [planarParamIntegrand]
  have hint : ∫ t in (0 : ℝ)..(-p), planarParamIntegrand t =
      -∫ t in (0 : ℝ)..p, planarParamIntegrand t := by
    have hcomp := intervalIntegral.integral_comp_neg planarParamIntegrand (a := 0) (b := p)
    simp only [neg_zero, heven] at hcomp
    rw [intervalIntegral.integral_symm (-p) 0]
    linarith
  rw [neg_sq, hint, mul_neg]

/-- `planarParamX` is strictly increasing with positive derivative everywhere. -/
theorem deriv_planarParamX_pos (p : ℝ) : 0 < deriv planarParamX p := by
  rw [(hasDerivAt_planarParamX p).deriv]
  have hbase : 0 < p ^ 2 + 1 := by positivity
  have hden : 0 < 2 * (p ^ 2 + 1) := by positivity
  apply div_pos _ hden
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hq : 0 < -p := neg_pos.mpr hp
    have hx_lt : planarParamX (-p) < 1 := (planarParam_bounds hq).2.1
    have hq_lt : -p < Real.sqrt (p ^ 2 + 1) := by
      calc -p = Real.sqrt ((-p) ^ 2) := (Real.sqrt_sq hq.le).symm
        _ < Real.sqrt (p ^ 2 + 1) := by
          rw [neg_sq]
          exact Real.sqrt_lt_sqrt (sq_nonneg p) (lt_add_one (p ^ 2))
    rw [planarParamX_neg] at hx_lt
    nlinarith [Real.sqrt_pos.mpr hbase]
  · simp
  · have hx_lt : planarParamX p < 1 := (planarParam_bounds hp).2.1
    have hp_lt : p < Real.sqrt (p ^ 2 + 1) := by
      calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
        _ < Real.sqrt (p ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg p) (lt_add_one (p ^ 2))
    nlinarith [Real.sqrt_pos.mpr hbase]

/-- The parametric representation `(5)` satisfies the Cartesian interception ODE `(4)` for
all `p`. -/
theorem planarParam_satisfies_ODE (p : ℝ) :
    SatisfiesCartesianInterceptionODE (planarParamX p) (planarParamY p) p := by
  unfold SatisfiesCartesianInterceptionODE planarParamY
  rw [add_comm (1 : ℝ) (p ^ 2)]
  ring

/-- **Counterexample to printed Section 2 intermediate ODE (`untitled-2.tex:121`)**:
the printed linear ODE `dx/dp - x p / (2 √(p^2 + 1)) = 1 / (2 √(p^2 + 1))` fails both concretely
along `(planarParamX, planarParamY)` at `p = 1` and generally for any local solution of
`y = p x - x^2 √(p^2 + 1)` with `0 < x p` and `dy = p dx` on `p > 0` (since differentiating gives
`dx + x p / (2 (p^2 + 1)) = 1 / (2 √(p^2 + 1))`). -/
theorem planarParam_printed_ode_false :
    (deriv planarParamX 1 - 1 * planarParamX 1 / (2 * Real.sqrt (1 ^ 2 + 1)) ≠
      1 / (2 * Real.sqrt (1 ^ 2 + 1))) ∧
    (∀ {p dx : ℝ} {x y : ℝ → ℝ}, 0 < p → 0 < x p →
      HasDerivAt x dx p →
      HasDerivAt y (p * dx) p →
      (∀ᶠ q in nhds p, y q = q * x q - x q ^ 2 * Real.sqrt (q ^ 2 + 1)) →
      dx - x p * p / (2 * Real.sqrt (p ^ 2 + 1)) ≠ 1 / (2 * Real.sqrt (p ^ 2 + 1))) := by
  refine ⟨?_, ?_⟩
  · have hx1 := hasDerivAt_planarParamX 1
    have hx_pos : 0 < planarParamX 1 := (planarParam_bounds zero_lt_one).1
    rw [hx1.deriv]
    have hmul : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
    rw [hmul]
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    intro heq
    have hdiff : ((Real.sqrt 2 - 1 * planarParamX 1) / (2 * 2) -
        1 * planarParamX 1 / (2 * Real.sqrt 2)) * (4 * Real.sqrt 2) =
        2 - (Real.sqrt 2 + 2) * planarParamX 1 := by
      field_simp [hs2_pos.ne']
      nlinarith [hsq2]
    have hrhs : (1 / (2 * Real.sqrt 2)) * (4 * Real.sqrt 2) = 2 := by
      field_simp [hs2_pos.ne']
      norm_num
    have hcon := congrArg (· * (4 * Real.sqrt 2)) heq
    rw [hdiff, hrhs] at hcon
    have hpos_prod : 0 < (Real.sqrt 2 + 2) * planarParamX 1 := by positivity
    linarith
  · intro p dx x y hp hx_pos hx hy hev hode
    have hp2 : 0 < p ^ 2 + 1 := by positivity
    have hs_pos : 0 < Real.sqrt (p ^ 2 + 1) := Real.sqrt_pos.mpr hp2
    have hsq : Real.sqrt (p ^ 2 + 1) ^ 2 = p ^ 2 + 1 := Real.sq_sqrt hp2.le
    have hxsq : HasDerivAt (fun q : ℝ ↦ x q ^ 2) (2 * x p * dx) p := by
      convert hx.pow 2 using 1
      ring
    have hrhs : HasDerivAt (fun q : ℝ ↦ q * x q - x q ^ 2 * Real.sqrt (q ^ 2 + 1))
        ((1 * x p + p * dx) -
          ((2 * x p * dx) * Real.sqrt (p ^ 2 + 1) +
            x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1)))) p :=
      ((hasDerivAt_id p).mul hx).sub (hxsq.mul (hasDerivAt_sqrt_sq_add_one p))
    have hderiv_eq : p * dx =
        (1 * x p + p * dx) -
          ((2 * x p * dx) * Real.sqrt (p ^ 2 + 1) +
            x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1))) :=
      hy.unique (hrhs.congr_of_eventuallyEq hev)
    have htrue : 2 * (p ^ 2 + 1) * dx = Real.sqrt (p ^ 2 + 1) - p * x p := by
      have h1 : 2 * x p * dx * Real.sqrt (p ^ 2 + 1) +
          x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1)) = x p := by linarith
      have h2 : (2 * x p * dx * Real.sqrt (p ^ 2 + 1) +
          x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1))) * Real.sqrt (p ^ 2 + 1) =
          x p * Real.sqrt (p ^ 2 + 1) := congrArg (· * Real.sqrt (p ^ 2 + 1)) h1
      have h3 : (2 * x p * dx * Real.sqrt (p ^ 2 + 1) +
          x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1))) * Real.sqrt (p ^ 2 + 1) =
          x p * (2 * (p ^ 2 + 1) * dx + p * x p) := by
        calc (2 * x p * dx * Real.sqrt (p ^ 2 + 1) +
              x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1))) * Real.sqrt (p ^ 2 + 1)
            = 2 * x p * dx * Real.sqrt (p ^ 2 + 1) ^ 2 +
                x p ^ 2 * (p / Real.sqrt (p ^ 2 + 1) * Real.sqrt (p ^ 2 + 1)) := by ring
          _ = 2 * x p * dx * (p ^ 2 + 1) + x p ^ 2 * p := by
              rw [hsq, div_mul_cancel₀ p hs_pos.ne']
          _ = x p * (2 * (p ^ 2 + 1) * dx + p * x p) := by ring
      rw [h3] at h2
      have h4 : 2 * (p ^ 2 + 1) * dx + p * x p = Real.sqrt (p ^ 2 + 1) :=
        mul_left_cancel₀ hx_pos.ne' h2
      linarith
    have hprinted : 2 * Real.sqrt (p ^ 2 + 1) * dx = 1 + x p * p := by
      have h1 := congrArg (· * (2 * Real.sqrt (p ^ 2 + 1))) hode
      have h2 : (dx - x p * p / (2 * Real.sqrt (p ^ 2 + 1))) * (2 * Real.sqrt (p ^ 2 + 1)) =
          2 * Real.sqrt (p ^ 2 + 1) * dx - x p * p := by
        field_simp [hs_pos.ne']
      have h3 : (1 / (2 * Real.sqrt (p ^ 2 + 1))) * (2 * Real.sqrt (p ^ 2 + 1)) = 1 := by
        field_simp [hs_pos.ne']
      linarith
    have hcomb : (2 * (p ^ 2 + 1) * dx) * Real.sqrt (p ^ 2 + 1) =
        (2 * Real.sqrt (p ^ 2 + 1) * dx) * (p ^ 2 + 1) := by ring
    rw [htrue, hprinted] at hcomb
    have hcomb2 : (Real.sqrt (p ^ 2 + 1) - p * x p) * Real.sqrt (p ^ 2 + 1) =
        (p ^ 2 + 1) - p * x p * Real.sqrt (p ^ 2 + 1) := by
      nlinarith [hsq]
    have hcomb3 : (1 + x p * p) * (p ^ 2 + 1) =
        (p ^ 2 + 1) + p * x p * (p ^ 2 + 1) := by ring
    rw [hcomb2, hcomb3] at hcomb
    have hneg : p * x p * (Real.sqrt (p ^ 2 + 1) + (p ^ 2 + 1)) = 0 := by linarith
    have hpos : 0 < p * x p * (Real.sqrt (p ^ 2 + 1) + (p ^ 2 + 1)) := by positivity
    linarith

/-- Cartesian arc-length identity `(3)` along `(5)`:
`∫_0^p √(x'(t)^2 + y'(t)^2) dt = y(p) / x(p)` for all `p > 0`. -/
theorem planarParam_arcLength {p : ℝ} (hp : 0 < p) :
    ∫ t in (0 : ℝ)..p, Real.sqrt (deriv planarParamX t ^ 2 + deriv planarParamY t ^ 2) =
      planarParamY p / planarParamX p := by
  have hx_pos : 0 < planarParamX p := (planarParam_bounds hp).1
  have hint_eq : ∫ t in (0 : ℝ)..p,
      Real.sqrt (deriv planarParamX t ^ 2 + deriv planarParamY t ^ 2) =
      ∫ t in (0 : ℝ)..p, Real.sqrt (1 + t ^ 2) * deriv planarParamX t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdx_pos : 0 < deriv planarParamX t := deriv_planarParamX_pos t
    rw [(hasDerivAt_planarParamX t).deriv, (hasDerivAt_planarParamY t).deriv]
    rw [(hasDerivAt_planarParamX t).deriv] at hdx_pos
    set dx := (Real.sqrt (t ^ 2 + 1) - t * planarParamX t) / (2 * (t ^ 2 + 1))
    have hsq : dx ^ 2 + (t * dx) ^ 2 = (1 + t ^ 2) * dx ^ 2 := by ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hdx_pos.le]
  have hFTC : ∫ t in (0 : ℝ)..p, Real.sqrt (1 + t ^ 2) * deriv planarParamX t =
      p - planarParamX p * Real.sqrt (p ^ 2 + 1) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) p,
        HasDerivAt (fun s : ℝ ↦ s - planarParamX s * Real.sqrt (s ^ 2 + 1))
          (Real.sqrt (1 + t ^ 2) * deriv planarParamX t) t := by
      intro t _
      have ht : 0 < t ^ 2 + 1 := by positivity
      have hx := hasDerivAt_planarParamX t
      have hsqrt := hasDerivAt_sqrt_sq_add_one t
      have hsub : HasDerivAt (fun s : ℝ ↦ s - planarParamX s * Real.sqrt (s ^ 2 + 1))
          (1 - (((Real.sqrt (t ^ 2 + 1) - t * planarParamX t) / (2 * (t ^ 2 + 1))) *
            Real.sqrt (t ^ 2 + 1) +
            planarParamX t * (t / Real.sqrt (t ^ 2 + 1)))) t :=
        (hasDerivAt_id t).sub (hx.mul hsqrt)
      convert hsub using 1
      rw [hx.deriv]
      have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt ht.le
      have hcomm : 1 + t ^ 2 = t ^ 2 + 1 := by ring
      rw [hcomm]
      field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
      rw [hsq]
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) * deriv planarParamX t) volume 0 p := by
      refine Continuous.intervalIntegrable ?_ 0 p
      refine ((continuous_const.add (continuous_pow 2)).sqrt).mul ?_
      have hderiv_eq : deriv planarParamX =
          fun s ↦ (Real.sqrt (s ^ 2 + 1) - s * planarParamX s) / (2 * (s ^ 2 + 1)) := by
        ext s
        exact (hasDerivAt_planarParamX s).deriv
      rw [hderiv_eq]
      have hx_cont : Continuous planarParamX :=
        continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_planarParamX s).continuousAt
      refine ((((continuous_pow 2).add continuous_const).sqrt).sub
        (continuous_id.mul hx_cont)).div
        (continuous_const.mul ((continuous_pow 2).add continuous_const)) fun s ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
  rw [hint_eq, hFTC]
  unfold planarParamY
  field_simp [hx_pos.ne']

private lemma integral_residual_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫ t in (0 : ℝ)..p,
      (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) := by
  have hcont : Continuous
      (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) := by
    refine (((continuous_pow 2).add continuous_const).sqrt.sub continuous_id).div
      (continuous_const.mul ?_) fun t ↦ ?_
    · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
        Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
    · positivity
  have hpos : ∀ t : ℝ,
      0 < (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) := by
    intro t
    have ht_lt : t < Real.sqrt (t ^ 2 + 1) := by
      rcases lt_or_ge t 0 with ht | ht
      · exact lt_trans ht (Real.sqrt_pos.mpr (by positivity))
      · calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
          _ < Real.sqrt (t ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_one (t ^ 2))
    have hnum : 0 < Real.sqrt (t ^ 2 + 1) - t := sub_pos.mpr ht_lt
    positivity
  exact intervalIntegral.integral_pos hp hcont.continuousOn
    (fun t _ ↦ (hpos t).le) ⟨0, left_mem_Icc.mpr hp.le, hpos 0⟩

private lemma exists_planarParamX_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ p : ℝ, 0 ≤ p ∧ planarParamX p = x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  let P : ℝ := (1 - x)⁻¹ ^ 2 + 1
  have hP_pos : 0 < P := by positivity
  have hbase : 0 < P ^ 2 + 1 := by positivity
  have hq_pos : 0 < (P ^ 2 + 1) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hbase ((1 : ℝ) / 4)
  have hq4 : ((P ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = P ^ 2 + 1 := by
    rw [← Real.rpow_natCast ((P ^ 2 + 1) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hbase.le]
    norm_num
  have hpow_gt : (1 : ℝ) ^ 4 < ((1 - x) * (P ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [mul_pow, hq4, one_pow]
    have hP_gt : (1 - x)⁻¹ ^ 2 < P := lt_add_one _
    have hP2_gt : (1 - x)⁻¹ ^ 4 < P ^ 2 := by
      calc (1 - x)⁻¹ ^ 4 = ((1 - x)⁻¹ ^ 2) ^ 2 := by ring
        _ < P ^ 2 := sq_lt_sq' (by linarith [sq_nonneg (1 - x)⁻¹]) hP_gt
    have hmul_eq : (1 - x) ^ 4 * (1 - x)⁻¹ ^ 4 = 1 := by
      field_simp [h1x.ne']
    nlinarith [pow_pos h1x 4]
  have hmul_gt : 1 < (1 - x) * (P ^ 2 + 1) ^ ((1 : ℝ) / 4) :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow_gt
  have hneg_lt : (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) < 1 - x := by
    rw [neg_div, Real.rpow_neg hbase.le, inv_lt_iff_one_lt_mul₀ hq_pos]
    exact hmul_gt
  have hdiff : (P ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..P, planarParamIntegrand t < 1 := by
    linarith [rpow_quarter_sub_integral_eq P, integral_residual_pos hP_pos]
  have hxP_gt : x < planarParamX P := by
    have hmul : (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
        ((P ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..P, planarParamIntegrand t) <
        (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) * 1 :=
      mul_lt_mul_of_pos_left hdiff (Real.rpow_pos_of_pos hbase (-(1 : ℝ) / 4))
    have h1 : (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (P ^ 2 + 1) ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hbase]
      norm_num
    have hsub_eq : (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
        ((P ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..P, planarParamIntegrand t) =
        1 - planarParamX P := by
      rw [planarParamX_def]
      calc (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) *
            ((P ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..P, planarParamIntegrand t)
          = (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (P ^ 2 + 1) ^ ((1 : ℝ) / 4) -
              (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..P, planarParamIntegrand t := by
            ring
        _ = 1 - (P ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..P, planarParamIntegrand t := by
            rw [h1]
    linarith
  have hx_cont : Continuous planarParamX :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_planarParamX s).continuousAt
  obtain ⟨p, hpIcc, hp_eq⟩ := intermediate_value_Icc hP_pos.le hx_cont.continuousOn
    ⟨by rw [planarParamX_zero]; exact hx.1, hxP_gt.le⟩
  exact ⟨p, hpIcc.1, hp_eq⟩

private lemma planarParamX_range : Set.range planarParamX = Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · have h := planarParam_bounds (neg_pos.mpr hp)
      have hp_eq : planarParamX p = -planarParamX (-p) := by
        have hneg := planarParamX_neg (-p)
        rw [neg_neg] at hneg
        linarith
      rw [hp_eq]
      exact ⟨by linarith, by linarith⟩
    · rw [planarParamX_zero]
      exact ⟨by norm_num, by norm_num⟩
    · have h := planarParam_bounds hp
      exact ⟨by linarith, h.2.1⟩
  · intro hx
    rcases le_total 0 x with hx0 | hx0
    · obtain ⟨p, _, hp⟩ := exists_planarParamX_eq ⟨hx0, hx.2⟩
      exact ⟨p, hp⟩
    · obtain ⟨p, _, hp⟩ := exists_planarParamX_eq ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩
      exact ⟨-p, by rw [planarParamX_neg, hp, neg_neg]⟩

/-- Graph inversion of the slope parametrization `(5)` on `(0, 1)`: there exists an inverse
slope function `p_of_x` with `p_of_x 0 = 0` and `planarParamX (p_of_x x) = x` on `(0, 1)` such
that `y(x) = planarParamY (p_of_x x)` has derivative `p_of_x x` and satisfies both the
Cartesian ODE `(4)` and the Cartesian arc-length identity `(3)`. -/
theorem planarParam_cartesian_graph :
    ∃ p_of_x : ℝ → ℝ,
      p_of_x 0 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x ∧ planarParamX (p_of_x x) = x) ∧
      let y : ℝ → ℝ := fun x ↦ planarParamY (p_of_x x)
      ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y (p_of_x x) x ∧
        SatisfiesCartesianInterceptionODE x (y x) (deriv y x) ∧
        ∫ t in (0 : ℝ)..x, Real.sqrt (1 + deriv y t ^ 2) = y x / x := by
  have hmono : StrictMono planarParamX := strictMono_of_deriv_pos deriv_planarParamX_pos
  let e : ℝ ≃o Ioo (-1 : ℝ) 1 :=
    (hmono.orderIso).trans (Set.orderIsoOfEq _ _ planarParamX_range)
  let p_of_x : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo (-1 : ℝ) 1 then (e.symm ⟨x, hx⟩ : ℝ) else 0
  have hp0 : p_of_x 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have he0 : e 0 = ⟨0, h0mem⟩ := Subtype.ext planarParamX_zero
    dsimp only [p_of_x]
    rw [dite_eq_left h0mem, ← he0, e.symm_apply_apply]
  have hp_left_inv : ∀ u : ℝ, p_of_x (planarParamX u) = u := by
    intro u
    have humem : planarParamX u ∈ Ioo (-1 : ℝ) 1 := planarParamX_range ▸ Set.mem_range_self u
    have heu : e u = ⟨planarParamX u, humem⟩ := rfl
    dsimp only [p_of_x]
    rw [dite_eq_left humem, ← heu, e.symm_apply_apply]
  have hp_right_inv : ∀ x ∈ Ioo (-1 : ℝ) 1, planarParamX (p_of_x x) = x := by
    intro x hx
    dsimp only [p_of_x]
    rw [dite_eq_left hx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hp_contOn : ContinuousOn p_of_x (Ioo (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : (Ioo (-1 : ℝ) 1).domRestrict p_of_x = e.symm := by
      ext x
      exact dite_eq_left x.2
    rw [hrestr]
    exact e.symm.continuous
  have hp_pos_and_inv : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x ∧ planarParamX (p_of_x x) = x := by
    intro x hx
    have hx11 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hinv := hp_right_inv x hx11
    refine ⟨?_, hinv⟩
    rw [← hmono.lt_iff_lt, planarParamX_zero, hinv]
    exact hx.1
  let y : ℝ → ℝ := fun x ↦ planarParamY (p_of_x x)
  have hy_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y (p_of_x x) x := by
    intro x hx
    have hx11 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hp_contAt : ContinuousAt p_of_x x :=
      (hp_contOn x hx11).continuousAt (isOpen_Ioo.mem_nhds hx11)
    have hp_ev : ∀ᶠ z in nhds x, planarParamX (p_of_x z) = z := by
      filter_upwards [isOpen_Ioo.mem_nhds hx11] with z hz
      exact hp_right_inv z hz
    have hx_deriv : HasDerivAt planarParamX (deriv planarParamX (p_of_x x)) (p_of_x x) := by
      rw [(hasDerivAt_planarParamX (p_of_x x)).deriv]
      exact hasDerivAt_planarParamX (p_of_x x)
    have hp_deriv : HasDerivAt p_of_x (deriv planarParamX (p_of_x x))⁻¹ x :=
      HasDerivAt.of_local_left_inverse hp_contAt hx_deriv
        (deriv_planarParamX_pos (p_of_x x)).ne' hp_ev
    have hy_comp : HasDerivAt (planarParamY ∘ p_of_x)
        ((p_of_x x * deriv planarParamX (p_of_x x)) *
          (deriv planarParamX (p_of_x x))⁻¹) x := by
      have hy_p := hasDerivAt_planarParamY (p_of_x x)
      rw [← (hasDerivAt_planarParamX (p_of_x x)).deriv] at hy_p
      exact hy_p.comp x hp_deriv
    have hmul : (p_of_x x * deriv planarParamX (p_of_x x)) *
        (deriv planarParamX (p_of_x x))⁻¹ = p_of_x x := by
      rw [mul_assoc, mul_inv_cancel₀ (deriv_planarParamX_pos (p_of_x x)).ne', mul_one]
    rw [hmul] at hy_comp
    exact hy_comp
  refine ⟨p_of_x, hp0, hp_pos_and_inv, fun x hx ↦ ?_⟩
  have hp_pos : 0 < p_of_x x := (hp_pos_and_inv x hx).1
  have hp_eq : planarParamX (p_of_x x) = x := (hp_pos_and_inv x hx).2
  have hyd := hy_deriv x hx
  refine ⟨hyd, ?_, ?_⟩
  · have hode := planarParam_satisfies_ODE (p_of_x x)
    rw [hp_eq] at hode
    change SatisfiesCartesianInterceptionODE x (planarParamY (p_of_x x)) (deriv y x)
    rwa [hyd.deriv]
  · have hint1 : ∫ t in (0 : ℝ)..x, Real.sqrt (1 + deriv y t ^ 2) =
        ∫ t in (0 : ℝ)..x, Real.sqrt (1 + p_of_x t ^ 2) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le hx.1.le] at ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hx.2⟩
      rw [(hy_deriv t ht01).deriv]
    have hf_deriv : ∀ u ∈ uIcc (0 : ℝ) (p_of_x x),
        HasDerivAt planarParamX (deriv planarParamX u) u := by
      intro u _
      rw [(hasDerivAt_planarParamX u).deriv]
      exact hasDerivAt_planarParamX u
    have hf'_cont : ContinuousOn (deriv planarParamX) (uIcc (0 : ℝ) (p_of_x x)) := by
      have hdeq : deriv planarParamX =
          fun s ↦ (Real.sqrt (s ^ 2 + 1) - s * planarParamX s) / (2 * (s ^ 2 + 1)) :=
        funext fun s ↦ (hasDerivAt_planarParamX s).deriv
      have hx_cont : Continuous planarParamX :=
        continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_planarParamX s).continuousAt
      refine Continuous.continuousOn ?_
      rw [hdeq]
      refine ((((continuous_pow 2).add continuous_const).sqrt).sub
        (continuous_id.mul hx_cont)).div
        (continuous_const.mul ((continuous_pow 2).add continuous_const)) fun s ↦ by positivity
    have hg_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + p_of_x t ^ 2))
        (planarParamX '' uIcc (0 : ℝ) (p_of_x x)) := by
      have hg11 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + p_of_x t ^ 2)) (Ioo (-1 : ℝ) 1) :=
        (continuousOn_const.add (hp_contOn.pow 2)).sqrt
      refine hg11.mono ?_
      rintro t ⟨u, _, rfl⟩
      exact planarParamX_range ▸ Set.mem_range_self u
    have hcov := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
    rw [planarParamX_zero, hp_eq] at hcov
    have hint2 : ∫ u in (0 : ℝ)..(p_of_x x),
        Real.sqrt (1 + p_of_x (planarParamX u) ^ 2) * deriv planarParamX u =
        ∫ u in (0 : ℝ)..(p_of_x x),
          Real.sqrt (deriv planarParamX u ^ 2 + deriv planarParamY u ^ 2) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hp_left_inv u]
      have hdx_pos : 0 < deriv planarParamX u := deriv_planarParamX_pos u
      have hdy_eq : deriv planarParamY u = u * deriv planarParamX u := by
        rw [(hasDerivAt_planarParamY u).deriv, (hasDerivAt_planarParamX u).deriv]
      have hsq : deriv planarParamX u ^ 2 + deriv planarParamY u ^ 2 =
          (1 + u ^ 2) * deriv planarParamX u ^ 2 := by
        rw [hdy_eq]
        ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hdx_pos.le]
    have harc_p := planarParam_arcLength hp_pos
    change ∫ t in (0 : ℝ)..x, Real.sqrt (1 + deriv y t ^ 2) =
      planarParamY (p_of_x x) / x
    rw [hint1, ← hcov]
    dsimp only [Function.comp_def]
    rw [hint2, harc_p, hp_eq]

private lemma contDiff_planarParamIntegrand : ContDiff ℝ ⊤ planarParamIntegrand := by
  have hbase : ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 2 + 1) :=
    (contDiff_id.pow 2).add contDiff_const
  have hrpow : ContDiff ℝ ⊤ (fun t : ℝ ↦ (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) :=
    hrpow_aux hbase
  have hden : ContDiff ℝ ⊤ (fun t : ℝ ↦ 2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) :=
    contDiff_const.mul hrpow
  have hfun : planarParamIntegrand =
      fun t : ℝ ↦ 1 / (2 * (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) :=
    funext planarParamIntegrand_def
  rw [hfun]
  exact contDiff_const.div hden fun t ↦ by positivity
where
  hrpow_aux (hbase : ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 2 + 1)) :
      ContDiff ℝ ⊤ (fun t : ℝ ↦ (t ^ 2 + 1) ^ ((1 : ℝ) / 4)) :=
    hbase.rpow_const_of_ne fun t ↦ by positivity

private lemma contDiff_integral_planarParamIntegrand :
    ContDiff ℝ ⊤ (fun p : ℝ ↦ ∫ t in (0 : ℝ)..p, planarParamIntegrand t) := by
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  have hp_an : AnalyticAt ℝ planarParamIntegrand p :=
    contDiff_planarParamIntegrand.contDiffAt.analyticAt
  let L : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ s • ContinuousLinearMap.id ℝ ℝ
  have hL : AEStronglyMeasurable L (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL1 : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 → ‖L s‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    have hns : ‖s‖ ≤ 1 := by
      rw [Real.norm_of_nonneg hs.1.le]
      exact hs.2
    calc ‖L s‖ = ‖s‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul s _
      _ ≤ 1 * 1 := mul_le_mul hns ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hint_an : AnalyticAt ℝ
      (fun z : ℝ ↦ ∫ s in (0 : ℝ)..1, planarParamIntegrand (p + L s (z - p))) p :=
    hp_an.intervalIntegral_comp hL hL1
  have hloc_an : AnalyticAt ℝ
      (fun z : ℝ ↦ (∫ t in (0 : ℝ)..p, planarParamIntegrand t) +
        (z - p) * ∫ s in (0 : ℝ)..1, planarParamIntegrand (p + L s (z - p))) p :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hint_an)
  have heq : (fun z : ℝ ↦ (∫ t in (0 : ℝ)..p, planarParamIntegrand t) +
        (z - p) * ∫ s in (0 : ℝ)..1, planarParamIntegrand (p + L s (z - p))) =
      fun z : ℝ ↦ ∫ t in (0 : ℝ)..z, planarParamIntegrand t := by
    ext z
    have hL_eq : (fun s : ℝ ↦ planarParamIntegrand (p + L s (z - p))) =
        fun s : ℝ ↦ planarParamIntegrand (p + (z - p) * s) := by
      ext s
      simp [L, mul_comm]
    rw [hL_eq]
    have hsub := intervalIntegral.smul_integral_comp_add_mul planarParamIntegrand
      (z - p) p (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
    rw [hsub]
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_planarParamIntegrand.intervalIntegrable 0 p)
      (continuous_planarParamIntegrand.intervalIntegrable p z)
  rw [heq] at hloc_an
  exact hloc_an.contDiffAt

/-- `planarParamX` is smooth (`C^ω`, hence `C^∞`) on `ℝ`. -/
theorem contDiff_planarParamX : ContDiff ℝ ⊤ planarParamX := by
  have hbase : ContDiff ℝ ⊤ (fun p : ℝ ↦ p ^ 2 + 1) :=
    (contDiff_id.pow 2).add contDiff_const
  have hfac : ContDiff ℝ ⊤ (fun p : ℝ ↦ (p ^ 2 + 1) ^ (-(1 : ℝ) / 4)) :=
    hbase.rpow_const_of_ne fun p ↦ by positivity
  have hfun : planarParamX =
      fun p : ℝ ↦ (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t :=
    funext planarParamX_def
  rw [hfun]
  exact hfac.mul contDiff_integral_planarParamIntegrand

/-! ### Theorem 1: Planar Tangent-Intercept and Angle Identities -/

/-- Point `Q(1, y/x)` where ray `OP` intersects `x = 1`. -/
@[expose] noncomputable def planarRayQ (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt 1 (y / x)

lemma planarRayQ_def (x y : ℝ) : planarRayQ x y = planePt 1 (y / x) := rfl

/-- Point `U(0, y - x p)` where the tangent line at `P` intersects the `y`-axis. -/
@[expose] noncomputable def planarTangentU (x y p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt 0 (y - x * p)

lemma planarTangentU_def (x y p : ℝ) : planarTangentU x y p = planePt 0 (y - x * p) := rfl

/-- Point `F(x - y / p, 0)` where the tangent line at `P` intersects the `x`-axis. -/
@[expose] noncomputable def planarTangentF (x y p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt (x - y / p) 0

lemma planarTangentF_def (x y p : ℝ) : planarTangentF x y p = planePt (x - y / p) 0 := rfl

/-- Point `T(1, y + (1 - x) p)` where the tangent line at `P` intersects `x = 1`. -/
@[expose] noncomputable def planarTangentT (x y p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt 1 (y + (1 - x) * p)

lemma planarTangentT_def (x y p : ℝ) :
    planarTangentT x y p = planePt 1 (y + (1 - x) * p) := rfl

end Papers.arxiv_2305_07873

