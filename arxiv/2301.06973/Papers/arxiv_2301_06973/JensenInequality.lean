module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Möbius-Transformed Jensen Inequality for Logarithmic Derivatives of Polynomials

This file formalizes the negative part of the logarithm (`negLog` on `ℝ` and `negLogOnePoint` on
the Riemann sphere `OnePoint ℂ`), the logarithmic derivative `logDerivPoly P = P' / P` together
with its `[0, ∞]`-valued norm extension on `OnePoint ℂ` and circle supremum along Möbius images of
the unit circle, and the one-sided Jensen inequality relating the critical points and roots of a
complex polynomial under an invertible Möbius transformation, proved unconditionally in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».negLog`: negative part `log⁻ x = -log x · 1_{(0, 1)}(x)` on `ℝ`.
* `Papers.«arxiv-2301.06973».negLogOnePoint`: continuous extension of `z ↦ log⁻ ‖z‖` to
  `OnePoint ℂ → ℝ≥0∞` sending `0 ↦ ⊤` and `∞ ↦ 0`.
* `Papers.«arxiv-2301.06973».continuous_negLogOnePoint`,
  `Papers.«arxiv-2301.06973».negLogOnePointTruncContinuousMap`,
  `Papers.«arxiv-2301.06973».continuous_negLogOnePoint_smul`,
  `Papers.«arxiv-2301.06973».measurable_negLogOnePoint_smul`: continuity, bounded continuous
  truncations `min(log⁻ |·|, M)`, and joint continuity / Borel measurability of `(u, p) ↦
  log⁻ |u • p|` on `GL (Fin 2) ℂ × OnePoint ℂ`.
* `Papers.«arxiv-2301.06973».logDerivPoly`, `Papers.«arxiv-2301.06973».extNormLogDeriv`,
  `Papers.«arxiv-2301.06973».circleSupLogDeriv`: logarithmic derivative `S = P' / P`, its extended
  norm on `OnePoint ℂ`, and its supremum on `u⁻¹(C)`.
* `Papers.«arxiv-2301.06973».circleSupLogDeriv_lt_top_of_forall_eval_ne_zero`,
  `Papers.«arxiv-2301.06973».circleSupLogDeriv_pos`: finiteness and positivity of `‖S‖_{u⁻¹(C)}`
  when `P` has no root on `u⁻¹(C)` and `deg P ≥ 1`.
* `Papers.«arxiv-2301.06973».IsLogDerivRegularAt`,
  `Papers.«arxiv-2301.06973».not_zero_or_pole_iff`: characterization of points `a = u⁻¹(0)` on
  `OnePoint ℂ` that are neither zeros nor poles of `S = P' / P` (including `∞`, which is always a
  zero of `S`).
* `Papers.«arxiv-2301.06973».jensen_logDeriv_le`: finite pole-free one-sided Jensen inequality for
  `S = P' / P` along a Möbius transformation `u ∈ GL (Fin 2) ℂ`.
* `Papers.«arxiv-2301.06973».jensen_logDeriv_ereal_le`: unconditional `EReal`-valued form of the
  one-sided Jensen inequality without assuming `u⁻¹(C)` avoids poles of `S`.

## Source correspondence

* `main.tex`, Section 1 notation (`\log^+`, `\log^-`, lines
  109–112): `negLog`, `negLogOnePoint`, `negLogOnePointTruncContinuousMap`.
* `main.tex`, Section 2.4 (`\mathcal{M}`, `\label{prop.Jensen}`,
  `\label{eq.upjensen}`, lines 359–397): `logDerivPoly`, `extNormLogDeriv`, `circleSupLogDeriv`,
  `not_zero_or_pole_iff`, `jensen_logDeriv_le`, `jensen_logDeriv_ereal_le`.
-/

public section

open Complex Filter Function MeasureTheory MeromorphicOn Metric OnePoint Polynomial Real Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2301_06973

/-! ### 1. Negative part of the logarithm (`log⁻`) and extension to `OnePoint ℂ` -/

/-- The negative part `log⁻` of the real logarithm on `(0, ∞)`, extended by `0` on `(-∞, 0]`:
`negLog x = -Real.log x` for `0 < x < 1`, and `0` otherwise. -/
noncomputable def negLog (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then -Real.log x else 0

theorem negLog_def (x : ℝ) : negLog x = if 0 < x ∧ x < 1 then -Real.log x else 0 := by
  rfl

@[simp, grind =]
theorem negLog_apply (x : ℝ) : negLog x = if 0 < x ∧ x < 1 then -Real.log x else 0 := by
  rfl

theorem negLog_zero : negLog 0 = 0 := by
  simp [negLog]

theorem negLog_one : negLog 1 = 0 := by
  simp [negLog]

theorem negLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : negLog x = 0 := by
  rw [negLog_def, ite_eq_right_iff]
  rintro ⟨hx_pos, -⟩
  linarith

theorem negLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : negLog x = 0 := by
  rw [negLog_def, ite_eq_right_iff]
  rintro ⟨-, hx_lt⟩
  linarith

theorem negLog_eq_neg_log_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    negLog x = -Real.log x := by
  rw [negLog_def, ite_eq_left_iff]
  intro hnot
  exact absurd hx hnot

theorem negLog_nonneg (x : ℝ) : 0 ≤ negLog x := by
  rw [negLog_def]
  split_ifs with h
  · exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2.le)
  · exact le_rfl

theorem negLog_pos_iff {x : ℝ} : 0 < negLog x ↔ 0 < x ∧ x < 1 := by
  rw [negLog_def]
  split_ifs with h
  · simp [Real.log_neg h.1 h.2, h]
  · simp [h]

theorem negLog_eq_zero_iff {x : ℝ} : negLog x = 0 ↔ x ≤ 0 ∨ 1 ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim negLog_of_nonpos negLog_of_one_le⟩
  by_contra hnot
  push Not at hnot
  have hpos : 0 < negLog x := negLog_pos_iff.mpr hnot
  linarith

theorem negLog_eq_posLog_inv {x : ℝ} (hx : 0 < x) : negLog x = Real.posLog x⁻¹ := by
  rw [negLog_def, Real.posLog_apply, Real.log_inv]
  by_cases hx1 : x < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hx1⟩ h]
    exact (max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.le hx1.le))).symm
  · have h1x : 1 ≤ x := not_lt.mp hx1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx1]
    exact (max_eq_left (neg_nonpos.mpr (Real.log_nonneg h1x))).symm

/-- Extended negative logarithm on the Riemann sphere `OnePoint ℂ`, mapping `∞ ↦ 0`, `0 ↦ ⊤`,
and `z ≠ 0` to `ENNReal.ofReal (-Real.log ‖z‖) = ENNReal.ofReal (negLog ‖z‖)`. -/
noncomputable def negLogOnePoint (p : OnePoint ℂ) : ℝ≥0∞ :=
  p.elim 0 fun z : ℂ ↦ if z = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖)

theorem negLogOnePoint_def (p : OnePoint ℂ) :
    negLogOnePoint p =
      p.elim 0 fun z : ℂ ↦ if z = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖) := by
  rfl

@[simp, grind =]
theorem negLogOnePoint_infty : negLogOnePoint (OnePoint.infty : OnePoint ℂ) = 0 := by
  rfl

@[simp, grind =]
theorem negLogOnePoint_coe (z : ℂ) :
    negLogOnePoint (z : OnePoint ℂ) = if z = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖z‖) := by
  rfl

theorem negLogOnePoint_zero : negLogOnePoint ((0 : ℂ) : OnePoint ℂ) = ⊤ := by
  simp

theorem negLogOnePoint_eq_ofReal_negLog {z : ℂ} (hz : z ≠ 0) :
    negLogOnePoint (z : OnePoint ℂ) = ENNReal.ofReal (negLog ‖z‖) := by
  simp only [negLogOnePoint_coe, hz, ite_false]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hlt : ‖z‖ < 1
  · rw [negLog_eq_neg_log_of_mem_Ioo ⟨hpos, hlt⟩]
  · have hge : 1 ≤ ‖z‖ := not_lt.mp hlt
    rw [negLog_of_one_le hge, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    exact neg_nonpos.mpr (Real.log_nonneg hge)

theorem toReal_negLogOnePoint_coe (z : ℂ) :
    (negLogOnePoint (z : OnePoint ℂ)).toReal = negLog ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [negLogOnePoint_eq_ofReal_negLog hz, ENNReal.toReal_ofReal (negLog_nonneg ‖z‖)]

@[simp]
theorem negLogOnePoint_eq_top_iff {p : OnePoint ℂ} :
    negLogOnePoint p = ⊤ ↔ p = ((0 : ℂ) : OnePoint ℂ) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz]

@[simp]
theorem negLogOnePoint_lt_top_iff {p : OnePoint ℂ} :
    negLogOnePoint p < ⊤ ↔ p ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rw [lt_top_iff_ne_top, ne_eq, negLogOnePoint_eq_top_iff]

theorem negLogOnePoint_eq_zero_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    negLogOnePoint (z : OnePoint ℂ) = 0 := by
  have hzne : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [negLogOnePoint_eq_ofReal_negLog hzne, negLog_of_one_le hz, ENNReal.ofReal_zero]

/-- Continuity of `negLogOnePoint : OnePoint ℂ → ℝ≥0∞` on the entire Riemann sphere, including at
`0` (where `-log ‖z‖ → +∞`) and `∞` (where `negLogOnePoint` vanishes identically outside the open
unit disk). -/
@[fun_prop]
theorem continuous_negLogOnePoint : Continuous negLogOnePoint := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · simp only [negLogOnePoint_infty]
    refine tendsto_nhds_of_eventually_eq ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with z hz
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
    exact negLogOnePoint_eq_zero_of_one_le_norm hz.le
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, negLogOnePoint_zero, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro y
      have hball : ball (0 : ℂ) (Real.exp (-(y : ℝ) - 1)) ∈ 𝓝 (0 : ℂ) :=
        ball_mem_nhds 0 (Real.exp_pos _)
      filter_upwards [hball] with w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp only [negLogOnePoint_coe, hw0, ite_false]
        rw [mem_ball, dist_zero_right] at hw
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hlog : Real.log ‖w‖ < -(y : ℝ) - 1 :=
          (Real.log_lt_iff_lt_exp hwpos).mpr hw
        have hy_lt : ((y : ℝ≥0) : ℝ) < -Real.log ‖w‖ := by linarith
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [y.coe_nonneg])).mpr hy_lt
    · have hcont : ContinuousAt (fun w : ℂ ↦ ENNReal.ofReal (-Real.log ‖w‖)) z := by
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        exact ContinuousAt.neg ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp
          continuous_norm.continuousAt)
      refine hcont.congr ?_
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp [hw]

/-- Truncation `p ↦ (min (negLogOnePoint p) M).toReal` of `negLogOnePoint` at level `M : ℝ≥0`,
packaged as a continuous real-valued map on the compact Riemann sphere `OnePoint ℂ`. -/
noncomputable def negLogOnePointTruncContinuousMap (M : ℝ≥0) : C(OnePoint ℂ, ℝ) where
  toFun p := (min (negLogOnePoint p) (M : ℝ≥0∞)).toReal
  continuous_toFun := by
    have hmin : Continuous fun p : OnePoint ℂ ↦ min (negLogOnePoint p) (M : ℝ≥0∞) :=
      continuous_negLogOnePoint.min continuous_const
    exact ENNReal.continuousOn_toReal.comp_continuous hmin fun _ ↦
      (lt_of_le_of_lt (min_le_right _ _) ENNReal.coe_lt_top).ne

@[simp, grind =]
theorem negLogOnePointTruncContinuousMap_apply (M : ℝ≥0) (p : OnePoint ℂ) :
    negLogOnePointTruncContinuousMap M p = (min (negLogOnePoint p) (M : ℝ≥0∞)).toReal := by
  rfl

theorem negLogOnePointTruncContinuousMap_nonneg (M : ℝ≥0) (p : OnePoint ℂ) :
    0 ≤ negLogOnePointTruncContinuousMap M p :=
  ENNReal.toReal_nonneg

theorem negLogOnePointTruncContinuousMap_le (M : ℝ≥0) (p : OnePoint ℂ) :
    negLogOnePointTruncContinuousMap M p ≤ M := by
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right (negLogOnePoint p) (M : ℝ≥0∞))

theorem negLogOnePointTruncContinuousMap_mem_Icc (M : ℝ≥0) (p : OnePoint ℂ) :
    negLogOnePointTruncContinuousMap M p ∈ Icc (0 : ℝ) M :=
  ⟨negLogOnePointTruncContinuousMap_nonneg M p, negLogOnePointTruncContinuousMap_le M p⟩

/-- Joint continuity of `(u, p) ↦ negLogOnePoint (u • p)` on `GL (Fin 2) ℂ × OnePoint ℂ`. -/
@[fun_prop]
theorem continuous_negLogOnePoint_smul :
    Continuous fun q : GL (Fin 2) ℂ × OnePoint ℂ ↦ negLogOnePoint (q.1 • q.2) :=
  continuous_negLogOnePoint.comp continuous_smul

/-- Borel measurable space on `OnePoint ℂ`, scoped to `Papers.«arxiv-2301.06973»`. -/
noncomputable scoped instance instMeasurableSpaceOnePointComplex :
    MeasurableSpace (OnePoint ℂ) :=
  borel (OnePoint ℂ)

/-- `OnePoint ℂ` is a `BorelSpace` under `instMeasurableSpaceOnePointComplex`. -/
scoped instance instBorelSpaceOnePointComplex : BorelSpace (OnePoint ℂ) :=
  ⟨rfl⟩

/-- Borel measurable space on `GL (Fin 2) ℂ`, scoped to `Papers.«arxiv-2301.06973»`. -/
noncomputable scoped instance instMeasurableSpaceGL2Complex :
    MeasurableSpace (GL (Fin 2) ℂ) :=
  borel (GL (Fin 2) ℂ)

/-- `GL (Fin 2) ℂ` is a `BorelSpace` under `instMeasurableSpaceGL2Complex`. -/
scoped instance instBorelSpaceGL2Complex : BorelSpace (GL (Fin 2) ℂ) :=
  ⟨rfl⟩

private theorem secondCountableTopology_onePoint_complex :
    SecondCountableTopology (OnePoint ℂ) := by
  have hequiv : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact hequiv.secondCountableTopology

/-- Joint Borel measurability of `(u, p) ↦ negLogOnePoint (u • p)` on `GL (Fin 2) ℂ × OnePoint ℂ`
with respect to the Borel measurable spaces on `GL (Fin 2) ℂ` and `OnePoint ℂ`. -/
theorem measurable_negLogOnePoint_smul :
    Measurable fun q : GL (Fin 2) ℂ × OnePoint ℂ ↦ negLogOnePoint (q.1 • q.2) := by
  have _ : SecondCountableTopology (OnePoint ℂ) := secondCountableTopology_onePoint_complex
  exact continuous_negLogOnePoint_smul.measurable

/-! ### 2. Logarithmic derivative `S = P' / P` and supremum on Möbius circles -/

/-- Logarithmic derivative `S(z) = P'(z) / P(z)` of a complex polynomial `P : ℂ[X]`. -/
noncomputable def logDerivPoly (P : ℂ[X]) (z : ℂ) : ℂ :=
  P.derivative.eval z / P.eval z

theorem logDerivPoly_def (P : ℂ[X]) (z : ℂ) :
    logDerivPoly P z = P.derivative.eval z / P.eval z := by
  rfl

@[simp, grind =]
theorem logDerivPoly_apply (P : ℂ[X]) (z : ℂ) :
    logDerivPoly P z = P.derivative.eval z / P.eval z := by
  rfl

/-- Extended `[0, ∞]`-valued norm of the logarithmic derivative `S = P' / P` on `OnePoint ℂ`:
`∞ ↦ 0` (since `P'(z)/P(z) = O(1/z) → 0`), roots of `P` map to `⊤`, and ordinary finite points
`z` with `P(z) ≠ 0` map to `ENNReal.ofReal ‖P'(z) / P(z)‖`. -/
noncomputable def extNormLogDeriv (P : ℂ[X]) (p : OnePoint ℂ) : ℝ≥0∞ :=
  p.elim 0 fun z : ℂ ↦ if P.eval z = 0 then ⊤ else ENNReal.ofReal ‖logDerivPoly P z‖

theorem extNormLogDeriv_def (P : ℂ[X]) (p : OnePoint ℂ) :
    extNormLogDeriv P p =
      p.elim 0 fun z : ℂ ↦ if P.eval z = 0 then ⊤ else ENNReal.ofReal ‖logDerivPoly P z‖ := by
  rfl

@[simp, grind =]
theorem extNormLogDeriv_infty (P : ℂ[X]) : extNormLogDeriv P (OnePoint.infty : OnePoint ℂ) = 0 := by
  rfl

@[simp, grind =]
theorem extNormLogDeriv_coe (P : ℂ[X]) (z : ℂ) :
    extNormLogDeriv P (z : OnePoint ℂ) =
      if P.eval z = 0 then ⊤ else ENNReal.ofReal ‖logDerivPoly P z‖ := by
  rfl

/-- Supremum `‖S‖_{u⁻¹(C)}` of the extended norm of `S = P' / P` along the Möbius image
`C' = u⁻¹(C)` of the unit circle `C = Metric.sphere (0 : ℂ) 1` in `OnePoint ℂ`. -/
noncomputable def circleSupLogDeriv (P : ℂ[X]) (u : GL (Fin 2) ℂ) : ℝ≥0∞ :=
  ⨆ w : Metric.sphere (0 : ℂ) 1, extNormLogDeriv P (u⁻¹ • ((w : ℂ) : OnePoint ℂ))

theorem circleSupLogDeriv_def (P : ℂ[X]) (u : GL (Fin 2) ℂ) :
    circleSupLogDeriv P u =
      ⨆ w : Metric.sphere (0 : ℂ) 1, extNormLogDeriv P (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) := by
  rfl

/-- Continuous `[0, ∞]`-valued extension of `|S|` on `{z : ℂ | P(z) ≠ 0} ∪ {∞}` when `P ≠ 0`. -/
private theorem continuousOn_extNormLogDeriv {P : ℂ[X]} (hP : P ≠ 0) :
    ContinuousOn (extNormLogDeriv P)
      {p : OnePoint ℂ | p = OnePoint.infty ∨ ∃ z : ℂ, p = z ∧ P.eval z ≠ 0} := by
  let U : Set (OnePoint ℂ) :=
    {p : OnePoint ℂ | p = OnePoint.infty ∨ ∃ z : ℂ, p = z ∧ P.eval z ≠ 0}
  have hinf_mem : (OnePoint.infty : OnePoint ℂ) ∈ U := Or.inl rfl
  have hU_open : IsOpen U := by
    rw [OnePoint.isOpen_iff_of_mem hinf_mem]
    have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U = {z : ℂ | P.eval z ≠ 0} := by
      ext z
      simp [U]
    rw [hpre]
    have hroots : {z : ℂ | P.eval z ≠ 0}ᶜ = (P.roots.toFinset : Set ℂ) := by
      ext z
      simp [hP]
    rw [hroots]
    exact ⟨(Finset.finite_toSet _).isClosed, (Finset.finite_toSet _).isCompact⟩
  rw [hU_open.continuousOn_iff]
  intro p hp
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', extNormLogDeriv_infty, coclosedCompact_eq_cocompact]
    have hlim : Tendsto (fun z : ℂ ↦ ENNReal.ofReal ‖logDerivPoly P z‖)
        (cocompact ℂ) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      by_cases hPd : P.derivative = 0
      · refine tendsto_const_nhds.congr ?_
        intro z
        simp [logDerivPoly, hPd]
      · -- Bound `‖P'(z) / P(z)‖` by `(deg P) / (‖z‖ - R)` for `‖z‖ > R`, where `R` bounds all roots
        -- of `P` and `P'`. Better yet: `P'(z) / P(z) = ∑_{ζ ∈ P.roots} (z - ζ)⁻¹`!
        -- Let's prove `P'(z) / P(z) = (P.roots.map fun ζ ↦ (z - ζ)⁻¹).sum` whenever `P.eval z ≠ 0`!
        have hsum_eq : ∀ z : ℂ, P.eval z ≠ 0 →
            logDerivPoly P z = (P.roots.map fun ζ : ℂ ↦ (z - ζ)⁻¹).sum := by
          intro z hz
          have hsplit : P = C P.leadingCoeff * (P.roots.map (X - C ·)).prod :=
            (IsAlgClosed.splits P).eq_prod_roots
          have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
          have hprod_ne : ((P.roots.map (X - C ·)).prod).eval z ≠ 0 := by
            intro hp0
            apply hz
            conv_lhs => rw [hsplit]
            simp [hp0]
          have hlog_multiset : ∀ M : Multiset ℂ, ((M.map (X - C ·)).prod).eval z ≠ 0 →
              (derivative (M.map (X - C ·)).prod).eval z / ((M.map (X - C ·)).prod).eval z =
                (M.map fun ζ : ℂ ↦ (z - ζ)⁻¹).sum := by
            intro M
            induction M using Multiset.induction_on with
            | empty => simp
            | @cons ζ s ih =>
              intro hne
              simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
                Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hne
              rcases mul_ne_zero_iff.mp hne with ⟨hzζ, hs_ne⟩
              simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
                Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
                sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, Multiset.sum_cons]
              rw [← ih hs_ne]
              field_simp
          rw [logDerivPoly_apply]
          have hderiv_split : P.derivative =
              C P.leadingCoeff * derivative (P.roots.map (X - C ·)).prod := by
            conv_lhs => rw [hsplit]
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
          have hevalP : P.eval z = P.leadingCoeff * ((P.roots.map (X - C ·)).prod).eval z := by
            conv_lhs => rw [hsplit]
            simp
          have hevalPd : P.derivative.eval z =
              P.leadingCoeff * (derivative (P.roots.map (X - C ·)).prod).eval z := by
            rw [hderiv_split, Polynomial.eval_mul, Polynomial.eval_C]
          rw [hevalPd, hevalP, mul_div_mul_left _ _ hlc, hlog_multiset P.roots hprod_ne]
        -- Each term `z ↦ (z - ζ)⁻¹` tends to `0` along `cocompact ℂ`.
        have hterm_tendsto : ∀ ζ : ℂ,
            Tendsto (fun z : ℂ ↦ (z - ζ)⁻¹) (cocompact ℂ) (𝓝 0) := by
          intro ζ
          rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
          simp only [norm_inv]
          refine tendsto_inv_atTop_zero.comp ?_
          refine tendsto_atTop_mono (fun z : ℂ ↦ norm_sub_norm_le z ζ) ?_
          exact tendsto_atTop_add_const_right (Bornology.cobounded ℂ) (-‖ζ‖)
            tendsto_norm_cobounded_atTop
        have hsum_tendsto :
            Tendsto (fun z : ℂ ↦ ‖(P.roots.map fun ζ : ℂ ↦ (z - ζ)⁻¹).sum‖)
              (cocompact ℂ) (𝓝 0) := by
          rw [← tendsto_zero_iff_norm_tendsto_zero]
          have hind : ∀ M : Multiset ℂ,
              Tendsto (fun z : ℂ ↦ (M.map fun ζ : ℂ ↦ (z - ζ)⁻¹).sum) (cocompact ℂ) (𝓝 0) := by
            intro M
            induction M using Multiset.induction_on with
            | empty => simp
            | @cons ζ s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons]
              simpa using (hterm_tendsto ζ).add ih
          exact hind P.roots
        refine hsum_tendsto.congr' ?_
        have hfin : {z : ℂ | P.eval z = 0}.Finite :=
          (P.roots.toFinset.finite_toSet).subset fun z hz ↦ by
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
            exact hz
        filter_upwards [hfin.isCompact.compl_mem_cocompact] with z hz
        exact congrArg norm (hsum_eq z hz).symm
    refine hlim.congr' ?_
    have hfin : {z : ℂ | P.eval z = 0}.Finite :=
      (P.roots.toFinset.finite_toSet).subset fun z hz ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
        exact hz
    filter_upwards [hfin.isCompact.compl_mem_cocompact] with z hz
    have hz_ne : P.eval z ≠ 0 := hz
    simp [Function.comp_apply, hz_ne]
  | coe z =>
    rcases hp with hinf | ⟨z', hz', hPz'⟩
    · exact absurd hinf (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_eq_coe] at hz'
      subst hz'
      rw [OnePoint.continuousAt_coe]
      have hcont : ContinuousAt (fun w : ℂ ↦ ENNReal.ofReal ‖logDerivPoly P w‖) z := by
        refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.norm ?_)
        exact (P.derivative.continuous.continuousAt).div P.continuous.continuousAt hPz'
      refine hcont.congr ?_
      have hopen : {w : ℂ | P.eval w ≠ 0} ∈ 𝓝 z :=
        (isOpen_compl_singleton.preimage P.continuous).mem_nhds hPz'
      filter_upwards [hopen] with w hw
      simp only [Function.comp_apply, extNormLogDeriv_coe]
      exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw).symm

/-- Whenever `P` has no root on the Möbius circle `u⁻¹(C)`, the circle supremum
`circleSupLogDeriv P u` is strictly less than `⊤`. -/
theorem circleSupLogDeriv_lt_top_of_forall_eval_ne_zero {P : ℂ[X]} {u : GL (Fin 2) ℂ}
    (hnoPole : ∀ z : ℂ,
      u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 → P.eval z ≠ 0) :
    circleSupLogDeriv P u < ⊤ := by
  have hP : P ≠ 0 := by
    rintro rfl
    have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hm1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    rcases eq_or_ne (u⁻¹ • ((1 : ℂ) : OnePoint ℂ)) OnePoint.infty with h_inf1 | h_fin1
    · rcases eq_or_ne (u⁻¹ • ((-1 : ℂ) : OnePoint ℂ)) OnePoint.infty with h_inf2 | h_fin2
      · have heq : ((1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
          calc ((1 : ℂ) : OnePoint ℂ) = u • (u⁻¹ • ((1 : ℂ) : OnePoint ℂ)) := by simp
            _ = u • (u⁻¹ • ((-1 : ℂ) : OnePoint ℂ)) := by rw [h_inf1, h_inf2]
            _ = ((-1 : ℂ) : OnePoint ℂ) := by simp
        rw [OnePoint.coe_eq_coe] at heq
        norm_num at heq
      · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp h_fin2
        have hmem : u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 :=
          ⟨-1, hm1, by rw [hz, smul_inv_smul]⟩
        exact hnoPole z hmem (by simp)
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp h_fin1
      have hmem : u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 :=
        ⟨1, h1, by rw [hz, smul_inv_smul]⟩
      exact hnoPole z hmem (by simp)
  let g : Metric.sphere (0 : ℂ) 1 → ℝ≥0∞ :=
    fun w ↦ extNormLogDeriv P (u⁻¹ • ((w : ℂ) : OnePoint ℂ))
  have hg_lt_top : ∀ w : Metric.sphere (0 : ℂ) 1, g w < ⊤ := by
    intro w
    dsimp [g]
    rcases eq_or_ne (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) OnePoint.infty with hinf | hfin
    · simp [hinf]
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
      rw [← hz]
      have hPz : P.eval z ≠ 0 :=
        hnoPole z ⟨w.1, w.2, by rw [hz, smul_inv_smul]⟩
      simp [hPz]
  have hg_cont : Continuous g := by
    refine (continuousOn_extNormLogDeriv hP).comp_continuous
      ((continuous_const_smul (u⁻¹ : GL (Fin 2) ℂ)).comp
        (OnePoint.continuous_coe.comp continuous_subtype_val)) fun w ↦ ?_
    rcases eq_or_ne (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) OnePoint.infty with hinf | hfin
    · exact Or.inl hinf
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
      exact Or.inr ⟨z, hz.symm, hnoPole z ⟨w.1, w.2, by rw [hz, smul_inv_smul]⟩⟩
  have _ : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg_cont.continuousOn
  have hsup : circleSupLogDeriv P u ≤ g w₀ := iSup_le fun w ↦ hw₀ (mem_univ w)
  exact lt_of_le_of_lt hsup (hg_lt_top w₀)

/-- If `deg P ≥ 1`, then `circleSupLogDeriv P u > 0` for every Möbius transformation `u`, because
`u⁻¹(C)` is infinite whereas `P'` has only finitely many roots and at most one point maps to `∞`. -/
theorem circleSupLogDeriv_pos {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) (u : GL (Fin 2) ℂ) :
    0 < circleSupLogDeriv P u := by
  classical
  have hPd : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by lia)
  have hinf_sphere : (Metric.sphere (0 : ℂ) 1).Infinite := by
    have hinj : InjOn (circleMap (0 : ℂ) 1) (Ioo 0 (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
        simpa [circleMap] using heq
      rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
      have hk' : (θ₁ : ℂ) = θ₂ + k * (2 * ↑Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc (θ₁ : ℂ) * Complex.I = θ₂ * Complex.I + k * (2 * ↑Real.pi * Complex.I) := hk
          _ = (θ₂ + k * (2 * ↑Real.pi)) * Complex.I := by ring
      have hk_real : θ₁ = θ₂ + k * (2 * Real.pi) := by exact_mod_cast hk'
      have hk0 : k = 0 := by
        have hpos : 0 < 2 * Real.pi := by positivity
        have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ₁.2, hθ₂.1]
        have h2 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
        have hk_lt : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hpos.le
        have hk_gt : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 hpos.le
        exact_mod_cast (by lia : (-1 : ℤ) < k ∧ k < 1 → k = 0) ⟨by exact_mod_cast hk_gt,
          by exact_mod_cast hk_lt⟩
      simpa [hk0] using hk_real
    have hIoo_inf : (Ioo (0 : ℝ) (2 * Real.pi)).Infinite :=
      Ioo_infinite (by positivity)
    refine (hIoo_inf.image hinj).mono fun z hz ↦ ?_
    rcases hz with ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere 0 zero_le_one θ
  let badSet : Set (OnePoint ℂ) :=
    insert (u • (OnePoint.infty : OnePoint ℂ))
      ((fun ρ : ℂ ↦ u • (ρ : OnePoint ℂ)) '' (P.derivative.roots.toFinset : Set ℂ))
  have hbad_fin : {w : ℂ | ((w : ℂ) : OnePoint ℂ) ∈ badSet}.Finite := by
    have hbad1 : badSet.Finite :=
      ((P.derivative.roots.toFinset.finite_toSet).image _).insert _
    exact hbad1.preimage OnePoint.coe_injective.injOn
  obtain ⟨w, hw_sphere, hw_not_bad⟩ := (hinf_sphere.sdiff hbad_fin).nonempty
  have hpos_w : 0 < extNormLogDeriv P (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) := by
    rcases eq_or_ne (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) OnePoint.infty with hinf | hfin
    · exfalso
      apply hw_not_bad
      change ((w : ℂ) : OnePoint ℂ) ∈ badSet
      left
      calc ((w : ℂ) : OnePoint ℂ) = u • (u⁻¹ • ((w : ℂ) : OnePoint ℂ)) := by simp
        _ = u • OnePoint.infty := by rw [hinf]
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
      rw [← hz, extNormLogDeriv_coe]
      split_ifs with hPz
      · exact ENNReal.zero_lt_top
      · rw [ENNReal.ofReal_pos, norm_pos_iff, logDerivPoly_apply, div_ne_zero_iff]
        refine ⟨?_, hPz⟩
        intro hPdz
        apply hw_not_bad
        change ((w : ℂ) : OnePoint ℂ) ∈ badSet
        right
        refine ⟨z, ?_, ?_⟩
        · simpa [hPd] using hPdz
        · dsimp only
          rw [hz, smul_inv_smul]
  exact lt_of_lt_of_le hpos_w (le_iSup (fun x : Metric.sphere (0 : ℂ) 1 ↦
    extNormLogDeriv P (u⁻¹ • ((x : ℂ) : OnePoint ℂ))) ⟨w, hw_sphere⟩)

/-! ### 3. Regularity of `a = u⁻¹(0)` and algebraic Möbius parametrization -/

/-- Predicate on `p : OnePoint ℂ` expressing that `p` is neither a zero nor a pole of the
logarithmic derivative `S = P' / P` on the Riemann sphere `OnePoint ℂ`. Note that `∞` is always a
zero of `S` (or `S ≡ 0` if `P` is constant), so `IsLogDerivRegularAt P p` requires `p` to be a
finite point `a₀ : ℂ` with `P.eval a₀ ≠ 0` and `P.derivative.eval a₀ ≠ 0`. -/
def IsLogDerivRegularAt (P : ℂ[X]) (p : OnePoint ℂ) : Prop :=
  p ≠ OnePoint.infty ∧ ∀ z : ℂ, p = (z : OnePoint ℂ) → P.eval z ≠ 0 ∧ P.derivative.eval z ≠ 0

theorem isLogDerivRegularAt_def (P : ℂ[X]) (p : OnePoint ℂ) :
    IsLogDerivRegularAt P p ↔
      p ≠ OnePoint.infty ∧
        ∀ z : ℂ, p = (z : OnePoint ℂ) → P.eval z ≠ 0 ∧ P.derivative.eval z ≠ 0 := by
  rfl

/-- Equivalence showing that `a = u⁻¹ • (0 : OnePoint ℂ)` is neither a zero nor a pole of
`S = P' / P` on `OnePoint ℂ` if and only if `u⁻¹ • (0 : OnePoint ℂ) = (a₀ : OnePoint ℂ)` for some
finite `a₀ : ℂ` with `P.eval a₀ ≠ 0` and `P.derivative.eval a₀ ≠ 0`. Moreover, any such witness
automatically forces `P ≠ 0`, `P.derivative ≠ 0`, and `1 ≤ P.natDegree`. -/
theorem not_zero_or_pole_iff (P : ℂ[X]) (u : GL (Fin 2) ℂ) :
    IsLogDerivRegularAt P (u⁻¹ • ((0 : ℂ) : OnePoint ℂ)) ↔
      ∃ a₀ : ℂ, u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (a₀ : OnePoint ℂ) ∧
        P.eval a₀ ≠ 0 ∧ P.derivative.eval a₀ ≠ 0 := by
  constructor
  · rintro ⟨hne, hall⟩
    obtain ⟨a₀, ha₀⟩ := OnePoint.ne_infty_iff_exists.mp hne
    exact ⟨a₀, ha₀.symm, hall a₀ ha₀.symm⟩
  · rintro ⟨a₀, ha₀, hPa₀, hPda₀⟩
    refine ⟨ha₀ ▸ OnePoint.coe_ne_infty a₀, fun z hz ↦ ?_⟩
    have hza : a₀ = z := OnePoint.coe_eq_coe.mp (ha₀.symm.trans hz)
    subst hza
    exact ⟨hPa₀, hPda₀⟩

theorem natDegree_pos_of_eval_derivative_ne_zero {P : ℂ[X]} {a₀ : ℂ}
    (hPda : P.derivative.eval a₀ ≠ 0) : 1 ≤ P.natDegree := by
  by_contra hlt
  have hdeg0 : P.natDegree = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C, Polynomial.eval_zero]
    at hPda
  exact hPda rfl

/-! ### 4. Möbius-transformed Jensen inequalities -/

/-- Numerator linear form `A(u, w) = u₁₁ w - u₀₁` associated with `u ∈ GL (Fin 2) ℂ`, so that
`u⁻¹ • w = A(u, w) / B(u, w)`. -/
private noncomputable def mobiusNum (u : GL (Fin 2) ℂ) (w : ℂ) : ℂ :=
  (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * w - (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1

/-- Denominator linear form `B(u, w) = -u₁₀ w + u₀₀` associated with `u ∈ GL (Fin 2) ℂ`, so that
`u⁻¹ • w = A(u, w) / B(u, w)`. -/
private noncomputable def mobiusDen (u : GL (Fin 2) ℂ) (w : ℂ) : ℂ :=
  -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w + (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0

private theorem mobiusNum_sub_mul_mobiusDen (u : GL (Fin 2) ℂ) (w z : ℂ) :
    mobiusNum u w - z * mobiusDen u w =
      ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * w -
        ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  simp only [mobiusNum, mobiusDen]
  ring

private theorem mobius_det_ne_zero (u : GL (Fin 2) ℂ) :
    (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using u.det_ne_zero

private theorem inv_smul_coe_eq_mobius (u : GL (Fin 2) ℂ) (w : ℂ) :
    u⁻¹ • (w : OnePoint ℂ) =
      if mobiusDen u w = 0 then OnePoint.infty
      else ((mobiusNum u w / mobiusDen u w : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hdet_ne : (u : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := u.det_ne_zero
  have hinv : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ •
        !![(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1, -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1;
          -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0] := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two,
      Ring.inverse_eq_inv']
  have hd : ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ ≠ 0 := inv_ne_zero hdet_ne
  rw [hinv]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  have hden_eq :
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w +
        ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * mobiusDen u w := by
    simp only [mobiusDen]; ring
  have hnum_eq :
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * w +
        ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * mobiusNum u w := by
    simp only [mobiusNum]; ring
  rw [hden_eq, hnum_eq]
  by_cases hB : mobiusDen u w = 0
  · simp [hB]
  · have hprod_ne : ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * mobiusDen u w ≠ 0 :=
      mul_ne_zero hd hB
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hprod_ne,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hB,
      mul_div_mul_left _ _ hd]

private theorem mobiusDen_ne_zero_everywhere_or_linear (u : GL (Fin 2) ℂ) :
    (∀ w : ℂ, mobiusDen u w ≠ 0) ∨
      ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 ∧
        ∀ w : ℂ, mobiusDen u w =
          -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
            (w - (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) := by
  by_cases h10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · left
    intro w
    simp only [mobiusDen, h10, neg_zero, zero_mul, zero_add]
    intro h00
    exact mobius_det_ne_zero u (by simp [h10, h00])
  · right
    refine ⟨h10, fun w ↦ ?_⟩
    simp only [mobiusDen]
    field_simp
    ring

private theorem mobiusFactor_ne_zero_everywhere_or_linear (u : GL (Fin 2) ℂ) (z : ℂ) :
    ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 ∧
        ∀ w : ℂ, mobiusNum u w - z * mobiusDen u w ≠ 0) ∨
      ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 ∧
        ∀ w : ℂ, mobiusNum u w - z * mobiusDen u w =
          ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
            (w - ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
              ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1))) := by
  by_cases hc : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
  · left
    refine ⟨hc, fun w ↦ ?_⟩
    rw [mobiusNum_sub_mul_mobiusDen, hc, zero_mul, zero_sub, neg_ne_zero]
    intro hd
    by_cases h10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    · have h11 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by simpa [h10] using hc
      exact mobius_det_ne_zero u (by simp [h10, h11])
    · apply h10
      have hdet := mobius_det_ne_zero u
      have hrel :
          ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
            (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
        linear_combination
          (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * hc - (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * hd
      exact absurd hrel hdet
  · right
    refine ⟨hc, fun w ↦ ?_⟩
    rw [mobiusNum_sub_mul_mobiusDen]
    field_simp

/-- Divisor-weighted Jensen sum of a linear factor `w ↦ mobiusDen u w` on `closedBall 0 1`, equal
to `(negLogOnePoint (u • ∞)).toReal` when `0` is not a root of `mobiusDen u`. -/
private theorem finsum_divisor_mobiusDen (u : GL (Fin 2) ℂ) (hB0 : mobiusDen u 0 ≠ 0) :
    ∑ᶠ x, (divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) x : ℝ) *
        Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) =
      (negLogOnePoint (u • (OnePoint.infty : OnePoint ℂ))).toReal := by
  rcases mobiusDen_ne_zero_everywhere_or_linear u with hconst | ⟨h10, hlin⟩
  · have h10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      by_contra hne
      apply hconst ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      simp only [mobiusDen]
      field_simp
      ring
    have han : AnalyticOnNhd ℂ (mobiusDen u) (closedBall (0 : ℂ) |1|) :=
      fun _ _ ↦ by unfold mobiusDen; fun_prop
    have hdiv : divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) = 0 := by
      ext x
      by_cases hx : x ∈ closedBall (0 : ℂ) |1|
      · rw [han.divisor_apply hx, (han x hx).analyticOrderAt_eq_zero.mpr (hconst x)]
        rfl
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hx
    have hinf_smul : u • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
      OnePoint.smul_infty_eq_self_iff.mpr h10
    simp [hdiv, hinf_smul]
  · set q : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    have hfun : mobiusDen u = (-(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • (· - q) := by
      ext w; simp [hlin w, smul_eq_mul, q]
    have hsmul : -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := neg_ne_zero.mpr h10
    have hq0 : q ≠ 0 := by
      intro hq
      apply hB0
      have h0 := hlin 0
      change mobiusDen u 0 = -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (0 - q) at h0
      rw [h0, hq, sub_zero, mul_zero]
    have hsmul_inf : u • (OnePoint.infty : OnePoint ℂ) = (q : OnePoint ℂ) := by
      simp [OnePoint.smul_infty_eq_ite, h10, q]
    rw [hfun, divisor_const_smul hsmul, hsmul_inf, toReal_negLogOnePoint_coe]
    by_cases hq_in : q ∈ closedBall (0 : ℂ) |1|
    · rw [finsum_eq_single _ q]
      · rw [divisor_sub_const_self hq_in]
        simp only [Int.cast_one, one_mul, zero_sub, norm_neg, Real.log_inv]
        rw [abs_one, mem_closedBall, dist_zero_right] at hq_in
        rcases lt_or_eq_of_le hq_in with hlt | heq
        · rw [negLog_eq_neg_log_of_mem_Ioo ⟨norm_pos_iff.mpr hq0, hlt⟩]
        · rw [heq, Real.log_one, neg_zero, negLog_one]
      · intro x hx
        simp [divisor_sub_const_of_ne hx]
    · rw [finsum_eq_zero_of_forall_eq_zero]
      · rw [abs_one, mem_closedBall, dist_zero_right, not_le] at hq_in
        exact (negLog_of_one_le hq_in.le).symm
      · intro x
        by_cases hxq : x = q
        · subst hxq
          simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hq_in]
        · simp [divisor_sub_const_of_ne hxq]

/-- Divisor-weighted Jensen sum of a linear factor `w ↦ mobiusNum u w - z * mobiusDen u w` on
`closedBall 0 1`, equal to `(negLogOnePoint (u • z)).toReal` whenever `0` is not a root of the
factor. -/
private theorem finsum_divisor_mobiusFactor (u : GL (Fin 2) ℂ) (z : ℂ)
    (hz0 : mobiusNum u 0 - z * mobiusDen u 0 ≠ 0) :
    ∑ᶠ x, (divisor (fun w ↦ mobiusNum u w - z * mobiusDen u w) (closedBall (0 : ℂ) |1|) x : ℝ) *
        Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) =
      (negLogOnePoint (u • (z : OnePoint ℂ))).toReal := by
  rcases mobiusFactor_ne_zero_everywhere_or_linear u z with ⟨hc0, hconst⟩ | ⟨hc, hlin⟩
  · have han : AnalyticOnNhd ℂ (fun w ↦ mobiusNum u w - z * mobiusDen u w)
        (closedBall (0 : ℂ) |1|) := fun _ _ ↦ by unfold mobiusNum mobiusDen; fun_prop
    have hdiv :
        divisor (fun w ↦ mobiusNum u w - z * mobiusDen u w) (closedBall (0 : ℂ) |1|) = 0 := by
      ext x
      by_cases hx : x ∈ closedBall (0 : ℂ) |1|
      · rw [han.divisor_apply hx, (han x hx).analyticOrderAt_eq_zero.mpr (hconst x)]
        rfl
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hx
    have hsmul_inf : u • (z : OnePoint ℂ) = OnePoint.infty :=
      OnePoint.smul_some_eq_infty_iff.mpr hc0
    simp [hdiv, hsmul_inf]
  · set q : ℂ := ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
      ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    have hfun : (fun w ↦ mobiusNum u w - z * mobiusDen u w) =
        ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) •
          (· - q) := by
      ext w; simp [hlin w, smul_eq_mul, q]
    have hq0 : q ≠ 0 := by
      intro hq
      apply hz0
      have h0 := hlin 0
      change mobiusNum u 0 - z * mobiusDen u 0 =
        ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z + (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * (0 - q)
        at h0
      rw [h0, hq, sub_zero, mul_zero]
    have hsmul_coe : u • (z : OnePoint ℂ) = (q : OnePoint ℂ) := by
      simp [OnePoint.smul_some_eq_ite, hc, q]
    rw [hfun, divisor_const_smul hc, hsmul_coe, toReal_negLogOnePoint_coe]
    by_cases hq_in : q ∈ closedBall (0 : ℂ) |1|
    · rw [finsum_eq_single _ q]
      · rw [divisor_sub_const_self hq_in]
        simp only [Int.cast_one, one_mul, zero_sub, norm_neg, Real.log_inv]
        rw [abs_one, mem_closedBall, dist_zero_right] at hq_in
        rcases lt_or_eq_of_le hq_in with hlt | heq
        · rw [negLog_eq_neg_log_of_mem_Ioo ⟨norm_pos_iff.mpr hq0, hlt⟩]
        · rw [heq, Real.log_one, neg_zero, negLog_one]
      · intro x hx
        simp [divisor_sub_const_of_ne hx]
    · rw [finsum_eq_zero_of_forall_eq_zero]
      · rw [abs_one, mem_closedBall, dist_zero_right, not_le] at hq_in
        exact (negLog_of_one_le hq_in.le).symm
      · intro x
        by_cases hxq : x = q
        · subst hxq
          simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hq_in]
        · simp [divisor_sub_const_of_ne hxq]

/-- Analyticity on any set `U` of a multiset product of affine linear factors. -/
private theorem analyticOnNhd_multiset_mobiusFactors (u : GL (Fin 2) ℂ) (M : Multiset ℂ)
    (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ (M.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod) U := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact fun _ _ ↦ analyticAt_const
  | @cons a s ih =>
    have hfa : AnalyticOnNhd ℂ (fun w ↦ mobiusNum u w - a * mobiusDen u w) U :=
      fun _ _ ↦ by unfold mobiusNum mobiusDen; fun_prop
    have heq : (fun w ↦ ((a ::ₘ s).map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod) =
        (fun w ↦ mobiusNum u w - a * mobiusDen u w) *
          (fun w ↦ (s.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod) := by
      ext w; simp
    rw [heq]
    exact fun x hx ↦ (hfa x hx).mul (ih x hx)

/-- Nonvanishing of a multiset product of Möbius factors at `0` when each root avoids `0`. -/
private theorem multiset_mobiusFactors_zero_ne_zero (u : GL (Fin 2) ℂ) (M : Multiset ℂ)
    (h0 : ∀ z ∈ M, mobiusNum u 0 - z * mobiusDen u 0 ≠ 0) :
    (M.map fun z ↦ mobiusNum u 0 - z * mobiusDen u 0).prod ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (h0 a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ h0 z (Multiset.mem_cons_of_mem hz))

/-- Divisor of a multiset product of nonvanishing-order analytic linear factors. -/
private theorem finsum_divisor_multiset_mobiusFactors (u : GL (Fin 2) ℂ) (M : Multiset ℂ)
    (h0 : ∀ z ∈ M, mobiusNum u 0 - z * mobiusDen u 0 ≠ 0) :
    (divisor (fun w ↦ (M.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod)
        (closedBall (0 : ℂ) |1|) 0 = 0) ∧
      (∀ x ∈ closedBall (0 : ℂ) |1|,
        meromorphicOrderAt (fun w ↦ (M.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod) x ≠ ⊤) ∧
      (∑ᶠ x, (divisor (fun w ↦ (M.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod)
          (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) =
        (M.map fun z : ℂ ↦ (negLogOnePoint (u • (z : OnePoint ℂ))).toReal).sum) := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun x _ ↦ by simp [meromorphicOrderAt_const], ?_⟩
    simp
  | @cons a s ih =>
    obtain ⟨hd0_s, hord_s, hsum_s⟩ := ih (fun z hz ↦ h0 z (Multiset.mem_cons_of_mem hz))
    have ha0 : mobiusNum u 0 - a * mobiusDen u 0 ≠ 0 := h0 a (Multiset.mem_cons_self a s)
    let fa : ℂ → ℂ := fun w ↦ mobiusNum u w - a * mobiusDen u w
    let fs : ℂ → ℂ := fun w ↦ (s.map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod
    have hfa_an : AnalyticOnNhd ℂ fa (closedBall (0 : ℂ) |1|) :=
      fun _ _ ↦ by unfold fa mobiusNum mobiusDen; fun_prop
    have hfs_an : AnalyticOnNhd ℂ fs (closedBall (0 : ℂ) |1|) :=
      analyticOnNhd_multiset_mobiusFactors u s (closedBall (0 : ℂ) |1|)
    have hfa_ord : ∀ x ∈ closedBall (0 : ℂ) |1|, meromorphicOrderAt fa x ≠ ⊤ := by
      intro x hx
      refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hfa_an.meromorphicOn
        (convex_closedBall 0 |1|).isPreconnected (mem_closedBall_self (by positivity)) hx ?_
      rw [(hfa_an 0 (mem_closedBall_self (by positivity))).meromorphicOrderAt_eq,
        (hfa_an 0 (mem_closedBall_self (by positivity))).analyticOrderAt_eq_zero.mpr ha0]
      simp
    have hprod_eq : (fun w ↦ ((a ::ₘ s).map fun z ↦ mobiusNum u w - z * mobiusDen u w).prod) =
        fa * fs := by
      ext w
      simp [fa, fs]
    have hdiv_add : divisor (fa * fs) (closedBall (0 : ℂ) |1|) =
        divisor fa (closedBall (0 : ℂ) |1|) + divisor fs (closedBall (0 : ℂ) |1|) :=
      divisor_mul hfa_an.meromorphicOn hfs_an.meromorphicOn hfa_ord hord_s
    have hfa_d0 : divisor fa (closedBall (0 : ℂ) |1|) 0 = 0 := by
      rw [hfa_an.divisor_apply (mem_closedBall_self (by positivity)),
        (hfa_an 0 (mem_closedBall_self (by positivity))).analyticOrderAt_eq_zero.mpr ha0]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hprod_eq, hdiv_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hfa_d0, hd0_s,
        add_zero]
    · intro x hx
      rw [hprod_eq, meromorphicOrderAt_mul (hfa_an.meromorphicOn x hx) (hfs_an.meromorphicOn x hx)]
      exact WithTop.add_ne_top.mpr ⟨hfa_ord x hx, hord_s x hx⟩
    · rw [hprod_eq, hdiv_add]
      have hfin_a := (divisor fa (closedBall (0 : ℂ) |1|)).finiteSupport
        (isCompact_closedBall (0 : ℂ) |1|)
      have hfin_s := (divisor fs (closedBall (0 : ℂ) |1|)).finiteSupport
        (isCompact_closedBall (0 : ℂ) |1|)
      have hsupp_a : (fun x ↦ (divisor fa (closedBall (0 : ℂ) |1|) x : ℝ) *
          Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport :=
        hfin_a.subset fun x _ ↦ by simp_all
      have hsupp_s : (fun x ↦ (divisor fs (closedBall (0 : ℂ) |1|) x : ℝ) *
          Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport :=
        hfin_s.subset fun x _ ↦ by simp_all
      have hcongr : (∑ᶠ x, ((divisor fa (closedBall (0 : ℂ) |1|) +
          divisor fs (closedBall (0 : ℂ) |1|)) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) =
          ∑ᶠ x, ((divisor fa (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) +
            (divisor fs (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) := by
        refine finsum_congr fun x ↦ ?_
        rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, Int.cast_add, add_mul]
      rw [hcongr, finsum_add_distrib hsupp_a hsupp_s, finsum_divisor_mobiusFactor u a ha0, hsum_s,
        Multiset.map_cons, Multiset.sum_cons]

/-- Algebraic identity equating the rational Möbius pullback of `S = P' / P` with `logDerivPoly P`
at `A(u, w) / B(u, w)` whenever `B(u, w) ≠ 0`. -/
private theorem mobiusPullback_eq_logDerivPoly {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    (u : GL (Fin 2) ℂ) {w : ℂ} (hBw : mobiusDen u w ≠ 0) :
    ((P.natDegree : ℂ) * mobiusDen u w *
        (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod) /
      (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod =
      logDerivPoly P (mobiusNum u w / mobiusDen u w) := by
  have hP : P ≠ 0 := by rintro rfl; simp at hdeg
  have hsplitP : P = C P.leadingCoeff * (P.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hsplitPd : P.derivative =
      C P.derivative.leadingCoeff * (P.derivative.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits P.derivative).eq_prod_roots
  have hleadPd : P.derivative.leadingCoeff = P.leadingCoeff * (P.natDegree : ℂ) :=
    Polynomial.leadingCoeff_derivative P
  have hcardP : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hcardPd : P.derivative.roots.card = P.natDegree - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_derivative]
  set z := mobiusNum u w / mobiusDen u w
  have heval_multiset (M : Multiset ℂ) :
      ((M.map (X - C ·)).prod).eval z * (mobiusDen u w) ^ M.card =
        (M.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod := by
    induction M using Multiset.induction_on with
    | empty => simp
    | @cons ζ s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Multiset.card_cons, pow_succ]
      calc (z - ζ) * ((s.map (X - C ·)).prod).eval z * (mobiusDen u w ^ s.card * mobiusDen u w)
          = (z * mobiusDen u w - ζ * mobiusDen u w) *
              (((s.map (X - C ·)).prod).eval z * mobiusDen u w ^ s.card) := by ring
        _ = (mobiusNum u w - ζ * mobiusDen u w) *
              (s.map fun r ↦ mobiusNum u w - r * mobiusDen u w).prod := by
            rw [ih]
            have hzB : z * mobiusDen u w = mobiusNum u w := div_mul_cancel₀ _ hBw
            rw [hzB]
  have hP_eval : P.eval z * (mobiusDen u w) ^ P.natDegree =
      P.leadingCoeff * (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod := by
    rw [← hcardP]
    calc P.eval z * mobiusDen u w ^ P.roots.card
        = (C P.leadingCoeff * (P.roots.map (X - C ·)).prod).eval z *
            mobiusDen u w ^ P.roots.card := by rw [← hsplitP]
      _ = P.leadingCoeff * (((P.roots.map (X - C ·)).prod).eval z *
            mobiusDen u w ^ P.roots.card) := by simp [mul_assoc]
      _ = _ := by rw [heval_multiset]
  have hPd_eval : P.derivative.eval z * (mobiusDen u w) ^ P.natDegree =
      P.leadingCoeff * ((P.natDegree : ℂ) * mobiusDen u w *
        (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod) := by
    have hpow : (mobiusDen u w) ^ P.natDegree =
        (mobiusDen u w) ^ P.derivative.roots.card * mobiusDen u w := by
      rw [hcardPd, ← pow_succ]
      congr 1
      lia
    calc P.derivative.eval z * mobiusDen u w ^ P.natDegree
        = (C P.derivative.leadingCoeff * (P.derivative.roots.map (X - C ·)).prod).eval z *
            (mobiusDen u w ^ P.derivative.roots.card * mobiusDen u w) := by
          rw [← hsplitPd, hpow]
      _ = P.leadingCoeff * ((P.natDegree : ℂ) * mobiusDen u w *
            (((P.derivative.roots.map (X - C ·)).prod).eval z *
              mobiusDen u w ^ P.derivative.roots.card)) := by
          rw [Polynomial.eval_mul, Polynomial.eval_C, hleadPd]
          ring
      _ = _ := by rw [heval_multiset]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hBpow : (mobiusDen u w) ^ P.natDegree ≠ 0 := pow_ne_zero _ hBw
  rw [logDerivPoly_apply]
  have hnum_eq :
      (P.natDegree : ℂ) * mobiusDen u w *
          (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod =
        P.leadingCoeff⁻¹ * (P.derivative.eval z * (mobiusDen u w) ^ P.natDegree) := by
    rw [hPd_eval, inv_mul_cancel_left₀ hlc]
  have hden_eq :
      (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod =
        P.leadingCoeff⁻¹ * (P.eval z * (mobiusDen u w) ^ P.natDegree) := by
    rw [hP_eval, inv_mul_cancel_left₀ hlc]
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (inv_ne_zero hlc), mul_div_mul_right _ _ hBpow]

/-- Circle average Jensen identity for the rational Möbius pullback of `S = P' / P` on the closed
unit disk `closedBall 0 1`. -/
private theorem jensen_circleAverage_mobiusPullback (P : ℂ[X]) (u : GL (Fin 2) ℂ) (a₀ : ℂ)
    (ha : u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (a₀ : OnePoint ℂ))
    (hPa : P.eval a₀ ≠ 0) (hPda : P.derivative.eval a₀ ≠ 0) :
    let f : ℂ → ℂ := fun w ↦
      ((P.natDegree : ℂ) * mobiusDen u w *
        (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod) /
      (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod
    MeromorphicOn f (closedBall (0 : ℂ) |1|) ∧
      (∀ x ∈ closedBall (0 : ℂ) |1|, meromorphicOrderAt f x ≠ ⊤) ∧
      (P.derivative.roots.map fun ρ : ℂ ↦ (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum -
        (P.roots.map fun ζ : ℂ ↦ (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum ≤
        circleAverage (fun w ↦ Real.log ‖f w‖) 0 1 - Real.log ‖logDerivPoly P a₀‖ := by
  intro f
  have hdeg : 1 ≤ P.natDegree := natDegree_pos_of_eval_derivative_ne_zero hPda
  have hP : P ≠ 0 := by rintro rfl; simp at hdeg
  have hPd : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by lia)
  have hinv0 := inv_smul_coe_eq_mobius u 0
  rw [ha] at hinv0
  have hB0 : mobiusDen u 0 ≠ 0 := by
    intro h0
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot] at hinv0
    exact OnePoint.coe_ne_infty a₀ hinv0
  have ha₀_eq : a₀ = mobiusNum u 0 / mobiusDen u 0 := by
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hB0, OnePoint.coe_eq_coe] at hinv0
    exact hinv0
  have hPd_0 : ∀ ρ ∈ P.derivative.roots, mobiusNum u 0 - ρ * mobiusDen u 0 ≠ 0 := by
    intro ρ hρ hzero
    have hρ_eq : ρ = a₀ := by
      rw [ha₀_eq, eq_div_iff hB0]
      linear_combination -hzero
    rw [hρ_eq] at hρ
    exact hPda ((Polynomial.mem_roots hPd).mp hρ)
  have hP_0 : ∀ ζ ∈ P.roots, mobiusNum u 0 - ζ * mobiusDen u 0 ≠ 0 := by
    intro ζ hζ hzero
    have hζ_eq : ζ = a₀ := by
      rw [ha₀_eq, eq_div_iff hB0]
      linear_combination -hzero
    rw [hζ_eq] at hζ
    exact hPa ((Polynomial.mem_roots hP).mp hζ)
  let num₀ : ℂ → ℂ := fun w ↦ (P.natDegree : ℂ) * mobiusDen u w
  let num₁ : ℂ → ℂ := fun w ↦
    (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod
  let den : ℂ → ℂ := fun w ↦
    (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod
  have hf_eq : f = (num₀ * num₁) / den := by
    ext w; simp [f, num₀, num₁, den]
  have hnum₀_an : AnalyticOnNhd ℂ num₀ (closedBall (0 : ℂ) |1|) :=
    fun _ _ ↦ by unfold num₀ mobiusDen; fun_prop
  have hnum₁_an : AnalyticOnNhd ℂ num₁ (closedBall (0 : ℂ) |1|) :=
    analyticOnNhd_multiset_mobiusFactors u P.derivative.roots (closedBall (0 : ℂ) |1|)
  have hden_an : AnalyticOnNhd ℂ den (closedBall (0 : ℂ) |1|) :=
    analyticOnNhd_multiset_mobiusFactors u P.roots (closedBall (0 : ℂ) |1|)
  have hf_mero : MeromorphicOn f (closedBall (0 : ℂ) |1|) := by
    rw [hf_eq]
    exact (hnum₀_an.meromorphicOn.mul hnum₁_an.meromorphicOn).div hden_an.meromorphicOn
  have hdeg_ne : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hnum₀_0 : num₀ 0 ≠ 0 := mul_ne_zero hdeg_ne hB0
  have hnum₁_0 : num₁ 0 ≠ 0 := multiset_mobiusFactors_zero_ne_zero u P.derivative.roots hPd_0
  have hden_0 : den 0 ≠ 0 := multiset_mobiusFactors_zero_ne_zero u P.roots hP_0
  have hf_an0 : AnalyticAt ℂ f 0 := by
    rw [hf_eq]
    exact ((hnum₀_an 0 (by simp)).mul (hnum₁_an 0 (by simp))).div (hden_an 0 (by simp)) hden_0
  have hf0_eq : f 0 = logDerivPoly P a₀ := by
    rw [ha₀_eq]
    exact mobiusPullback_eq_logDerivPoly hdeg u hB0
  have hf0_ne : f 0 ≠ 0 := by
    rw [hf_eq, Pi.div_apply, Pi.mul_apply]
    exact div_ne_zero (mul_ne_zero hnum₀_0 hnum₁_0) hden_0
  obtain ⟨_, hnum₁_ord, hnum₁_sum⟩ :=
    finsum_divisor_multiset_mobiusFactors u P.derivative.roots hPd_0
  obtain ⟨_, hden_ord, hden_sum⟩ :=
    finsum_divisor_multiset_mobiusFactors u P.roots hP_0
  have hnum₀_ord : ∀ x ∈ closedBall (0 : ℂ) |1|, meromorphicOrderAt num₀ x ≠ ⊤ := by
    intro x hx
    refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hnum₀_an.meromorphicOn
      (convex_closedBall 0 |1|).isPreconnected (mem_closedBall_self (by positivity)) hx ?_
    rw [(hnum₀_an 0 (by simp)).meromorphicOrderAt_eq,
      (hnum₀_an 0 (by simp)).analyticOrderAt_eq_zero.mpr hnum₀_0]
    simp
  have hden_inv_ord : ∀ x ∈ closedBall (0 : ℂ) |1|, meromorphicOrderAt den⁻¹ x ≠ ⊤ := by
    intro x hx
    rw [meromorphicOrderAt_inv]
    have hne := hden_ord x hx
    lift meromorphicOrderAt den x to ℤ using hne with k
    exact WithTop.coe_ne_top
  have hf_ord : ∀ x ∈ closedBall (0 : ℂ) |1|, meromorphicOrderAt f x ≠ ⊤ := by
    intro x hx
    rw [hf_eq, div_eq_mul_inv,
      meromorphicOrderAt_mul ((hnum₀_an.meromorphicOn.mul hnum₁_an.meromorphicOn) x hx)
        (hden_an.meromorphicOn.inv x hx),
      meromorphicOrderAt_mul (hnum₀_an.meromorphicOn x hx) (hnum₁_an.meromorphicOn x hx)]
    exact WithTop.add_ne_top.mpr
      ⟨WithTop.add_ne_top.mpr ⟨hnum₀_ord x hx, hnum₁_ord x hx⟩, hden_inv_ord x hx⟩
  refine ⟨hf_mero, hf_ord, ?_⟩
  have hjensen := hf_mero.circleAverage_log_norm (c := 0) (R := 1) one_ne_zero
  have htrail : meromorphicTrailingCoeffAt f 0 = logDerivPoly P a₀ := by
    rw [hf_an0.meromorphicTrailingCoeffAt_of_ne_zero hf0_ne, hf0_eq]
  rw [Real.log_one, mul_zero, add_zero, htrail] at hjensen
  have hnum₀_div : divisor num₀ (closedBall (0 : ℂ) |1|) =
      divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) := by
    have hsmul : num₀ = (P.natDegree : ℂ) • mobiusDen u := by ext w; simp [num₀, smul_eq_mul]
    rw [hsmul, divisor_const_smul hdeg_ne]
  have hf_div : divisor f (closedBall (0 : ℂ) |1|) =
      divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) +
        divisor num₁ (closedBall (0 : ℂ) |1|) -
        divisor den (closedBall (0 : ℂ) |1|) := by
    rw [hf_eq, div_eq_mul_inv,
      divisor_mul (hnum₀_an.meromorphicOn.mul hnum₁_an.meromorphicOn) hden_an.meromorphicOn.inv
        (fun x hx ↦ by
          rw [meromorphicOrderAt_mul (hnum₀_an.meromorphicOn x hx) (hnum₁_an.meromorphicOn x hx)]
          exact WithTop.add_ne_top.mpr ⟨hnum₀_ord x hx, hnum₁_ord x hx⟩)
        hden_inv_ord,
      divisor_mul hnum₀_an.meromorphicOn hnum₁_an.meromorphicOn hnum₀_ord hnum₁_ord,
      divisor_inv, hnum₀_div, sub_eq_add_neg]
  have hsuppB : (fun x ↦ (divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) x : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport :=
    ((divisor (mobiusDen u) (closedBall (0 : ℂ) |1|)).finiteSupport
      (isCompact_closedBall 0 |1|)).subset fun x _ ↦ by simp_all
  have hsupp1 : (fun x ↦ (divisor num₁ (closedBall (0 : ℂ) |1|) x : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport :=
    ((divisor num₁ (closedBall (0 : ℂ) |1|)).finiteSupport
      (isCompact_closedBall 0 |1|)).subset fun x _ ↦ by simp_all
  have hsuppB1 : (fun x ↦
      (divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) +
      (divisor num₁ (closedBall (0 : ℂ) |1|) x : ℝ) *
        Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport := by
    refine (hsuppB.union hsupp1).subset fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_union, Function.mem_support, Function.mem_support]
    by_contra hnot
    push Not at hnot
    exact hx (by rw [hnot.1, hnot.2, add_zero])
  have hsuppD : (fun x ↦ (divisor den (closedBall (0 : ℂ) |1|) x : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)).HasFiniteSupport :=
    ((divisor den (closedBall (0 : ℂ) |1|)).finiteSupport
      (isCompact_closedBall 0 |1|)).subset fun x _ ↦ by simp_all
  have hf_finsum :
      (∑ᶠ x, (divisor f (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) =
        (negLogOnePoint (u • (OnePoint.infty : OnePoint ℂ))).toReal +
          (P.derivative.roots.map fun ρ : ℂ ↦ (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum -
          (P.roots.map fun ζ : ℂ ↦ (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum := by
    rw [hf_div]
    have hcongr :
        (∑ᶠ x, ((divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) +
            divisor num₁ (closedBall (0 : ℂ) |1|) -
            divisor den (closedBall (0 : ℂ) |1|)) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) =
          ∑ᶠ x, (((divisor (mobiusDen u) (closedBall (0 : ℂ) |1|) x : ℝ) *
              Real.log (1 * ‖(0 : ℂ) - x‖⁻¹) +
            (divisor num₁ (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) -
            (divisor den (closedBall (0 : ℂ) |1|) x : ℝ) * Real.log (1 * ‖(0 : ℂ) - x‖⁻¹)) := by
      refine finsum_congr fun x ↦ ?_
      rw [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
        Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
    rw [hcongr, finsum_sub_distrib hsuppB1 hsuppD,
      finsum_add_distrib hsuppB hsupp1,
      finsum_divisor_mobiusDen u hB0, hnum₁_sum, hden_sum]
  have hnonneg_inf : 0 ≤ (negLogOnePoint (u • (OnePoint.infty : OnePoint ℂ))).toReal :=
    ENNReal.toReal_nonneg
  linarith [hjensen, hf_finsum, hnonneg_inf]

/-- **One-sided Möbius-transformed Jensen inequality for polynomial logarithmic derivatives**
(finite pole-free form): Let `P : ℂ[X]` be a complex polynomial, `u ∈ GL (Fin 2) ℂ` an invertible
Möbius transformation, and suppose `a = u⁻¹(0)` is a finite point `a₀ : ℂ` that is neither a root
nor a critical point of `P`, and `P` has no root on the Möbius circle `C' = u⁻¹(C)`. Then the
multiplicities-counted sums over critical points `ρ` and roots `ζ` of `P` satisfy
`∑_ρ log⁻ |u(ρ)| - ∑_ζ log⁻ |u(ζ)| ≤ log ‖S‖_{u⁻¹(C)} - log |S(a₀)|`. -/
theorem jensen_logDeriv_le (P : ℂ[X]) (u : GL (Fin 2) ℂ) (a₀ : ℂ)
    (ha : u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (a₀ : OnePoint ℂ))
    (hPa : P.eval a₀ ≠ 0) (hPda : P.derivative.eval a₀ ≠ 0)
    (hnoPole : ∀ z : ℂ,
      u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 → P.eval z ≠ 0) :
    (P.derivative.roots.map fun ρ : ℂ ↦ (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum -
      (P.roots.map fun ζ : ℂ ↦ (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum ≤
      Real.log (circleSupLogDeriv P u).toReal - Real.log ‖logDerivPoly P a₀‖ := by
  have hdeg : 1 ≤ P.natDegree := natDegree_pos_of_eval_derivative_ne_zero hPda
  obtain ⟨hf_mero, hf_ord_ne_top, havg_le⟩ := jensen_circleAverage_mobiusPullback P u a₀ ha hPa hPda
  let f : ℂ → ℂ := fun w ↦
    ((P.natDegree : ℂ) * mobiusDen u w *
      (P.derivative.roots.map fun ρ ↦ mobiusNum u w - ρ * mobiusDen u w).prod) /
    (P.roots.map fun ζ ↦ mobiusNum u w - ζ * mobiusDen u w).prod
  have hsup_lt : circleSupLogDeriv P u < ⊤ :=
    circleSupLogDeriv_lt_top_of_forall_eval_ne_zero hnoPole
  have hsup_pos : 0 < circleSupLogDeriv P u := circleSupLogDeriv_pos hdeg u
  set M : ℝ := (circleSupLogDeriv P u).toReal
  let g : ℂ → ℝ :=
    fun w ↦ if mobiusDen u w = 0 ∨ f w = 0 then Real.log M else Real.log ‖f w‖
  have hfg_codisc :
      (fun w ↦ Real.log ‖f w‖) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |1|)] g := by
    have hcod_f : ∀ᶠ w in codiscreteWithin (Metric.sphere (0 : ℂ) |1|), f w ≠ 0 :=
      Filter.codiscreteWithin_mono sphere_subset_closedBall
        (MeromorphicOn.eventually_codiscreteWithin_apply_ne_zero hf_mero hf_ord_ne_top)
    have hfinB : {w : ℂ | mobiusDen u w = 0}.Finite := by
      rcases mobiusDen_ne_zero_everywhere_or_linear u with hconst | ⟨h10, hlin⟩
      · have hemp : {w : ℂ | mobiusDen u w = 0} = ∅ := by
          ext w; simp [hconst w]
        rw [hemp]
        exact Set.finite_empty
      · refine (Set.finite_singleton
          ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).subset ?_
        intro w hw
        simp only [mem_ofPred_eq, hlin w, mul_eq_zero, neg_eq_zero, h10, false_or, sub_eq_zero]
          at hw
        exact mem_singleton_iff.mpr hw
    have hcod_B : {w : ℂ | mobiusDen u w ≠ 0} ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |1|) := by
      rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
      intro z _
      refine ⟨univ, univ_mem, hfinB.subset fun w hw ↦ ?_⟩
      exact not_not.mp hw.2.2
    filter_upwards [hcod_B, hcod_f] with w hwB hwf
    have hwB' : mobiusDen u w ≠ 0 := hwB
    simp [g, hwB', hwf]
  have hf_cint : CircleIntegrable (fun w ↦ Real.log ‖f w‖) 0 1 :=
    (MeromorphicOn.mono_set hf_mero sphere_subset_closedBall).circleIntegrable_log_norm
  have hg_cint : CircleIntegrable g 0 1 :=
    hf_cint.congr_codiscreteWithin hfg_codisc
  have hg_le : ∀ w ∈ Metric.sphere (0 : ℂ) |1|, g w ≤ Real.log M := by
    intro w hw
    dsimp [g]
    split_ifs with hbad
    · exact le_rfl
    · push Not at hbad
      rcases hbad with ⟨hBw, hfw⟩
      rw [abs_one] at hw
      have hf_val : f w = logDerivPoly P (mobiusNum u w / mobiusDen u w) :=
        mobiusPullback_eq_logDerivPoly hdeg u hBw
      set z := mobiusNum u w / mobiusDen u w
      have hinv_w : u⁻¹ • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
        simpa [hBw, z] using inv_smul_coe_eq_mobius u w
      have hPz : P.eval z ≠ 0 :=
        hnoPole z ⟨w, hw, by rw [← hinv_w, smul_inv_smul]⟩
      have hle_sup : ENNReal.ofReal ‖logDerivPoly P z‖ ≤ circleSupLogDeriv P u := by
        have hext : extNormLogDeriv P (u⁻¹ • (w : OnePoint ℂ)) =
            ENNReal.ofReal ‖logDerivPoly P z‖ := by
          rw [hinv_w, extNormLogDeriv_coe, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hPz]
        rw [← hext]
        exact le_iSup (fun x : Metric.sphere (0 : ℂ) 1 ↦
          extNormLogDeriv P (u⁻¹ • ((x : ℂ) : OnePoint ℂ))) ⟨w, hw⟩
      have hnorm_le : ‖f w‖ ≤ M := by
        rw [hf_val]
        have htr := ENNReal.toReal_mono hsup_lt.ne hle_sup
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htr
      exact Real.log_le_log (norm_pos_iff.mpr hfw) hnorm_le
  have havg_eq : circleAverage (fun w ↦ Real.log ‖f w‖) 0 1 = circleAverage g 0 1 :=
    circleAverage_congr_codiscreteWithin hfg_codisc one_ne_zero
  have havg_bound : circleAverage (fun w ↦ Real.log ‖f w‖) 0 1 ≤ Real.log M := by
    rw [havg_eq]
    exact circleAverage_mono_on_of_le_circle hg_cint hg_le
  linarith [havg_le, havg_bound]

/-- **Unconditional `EReal`-valued Möbius-transformed Jensen inequality for polynomial logarithmic
derivatives**: Dropping the assumption that `u⁻¹(C)` avoids roots of `P`, the inequality holds
unconditionally in `EReal` using `ENNReal.log (circleSupLogDeriv P u)` — if `P` has a root on
`u⁻¹(C)`, then `circleSupLogDeriv P u = ⊤` and the right-hand side evaluates to `⊤`. -/
theorem jensen_logDeriv_ereal_le (P : ℂ[X]) (u : GL (Fin 2) ℂ) (a₀ : ℂ)
    (ha : u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (a₀ : OnePoint ℂ))
    (hPa : P.eval a₀ ≠ 0) (hPda : P.derivative.eval a₀ ≠ 0) :
    (((P.derivative.roots.map fun ρ : ℂ ↦ (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum -
        (P.roots.map fun ζ : ℂ ↦ (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum : ℝ) : EReal) ≤
      ENNReal.log (circleSupLogDeriv P u) - (Real.log ‖logDerivPoly P a₀‖ : EReal) := by
  by_cases hnoPole : ∀ z : ℂ,
      u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 → P.eval z ≠ 0
  · have hdeg : 1 ≤ P.natDegree := natDegree_pos_of_eval_derivative_ne_zero hPda
    have hsup_lt : circleSupLogDeriv P u < ⊤ :=
      circleSupLogDeriv_lt_top_of_forall_eval_ne_zero hnoPole
    have hsup_pos : 0 < circleSupLogDeriv P u := circleSupLogDeriv_pos hdeg u
    have hlog : ENNReal.log (circleSupLogDeriv P u) =
        (Real.log (circleSupLogDeriv P u).toReal : EReal) :=
      ENNReal.log_pos_real hsup_pos.ne' hsup_lt.ne
    rw [hlog, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (jensen_logDeriv_le P u a₀ ha hPa hPda hnoPole)
  · push Not at hnoPole
    rcases hnoPole with ⟨z, ⟨w, hw, hwz⟩, hPz⟩
    have hinv_w : u⁻¹ • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
      calc u⁻¹ • (w : OnePoint ℂ) = u⁻¹ • (u • (z : OnePoint ℂ)) := by rw [hwz]
        _ = (z : OnePoint ℂ) := inv_smul_smul u (z : OnePoint ℂ)
    have htop_at_w : extNormLogDeriv P (u⁻¹ • (w : OnePoint ℂ)) = ⊤ := by
      rw [hinv_w, extNormLogDeriv_coe]
      simp [hPz]
    have hsup_top : circleSupLogDeriv P u = ⊤ := by
      apply top_unique
      rw [← htop_at_w]
      exact le_iSup (fun x : Metric.sphere (0 : ℂ) 1 ↦
        extNormLogDeriv P (u⁻¹ • ((x : ℂ) : OnePoint ℂ))) ⟨w, hw⟩
    rw [hsup_top, ENNReal.log_top]
    exact le_top

end Papers.arxiv_2301_06973
