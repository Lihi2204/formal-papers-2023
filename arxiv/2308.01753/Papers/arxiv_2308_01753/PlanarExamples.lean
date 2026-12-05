module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.PlanarLP
public import Papers.arxiv_2308_01753.Quadrature

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Numerical Examples and the Naive Half-Space Construction

Formalization of Section 5 (Examples 5.1, 5.2, and the naive construction Equation (5.1) from
Example 5.3) of Sande and Wind, *"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`),
under standard Lean axioms:

- **The naive method**: `naiveContour` as the intersection $\bigcap_{u \in S^{N-1}} \Pi^-(u, C(u))$,
  its convexity and closedness (`naiveContour_convex`, `naiveContour_isClosed`), and recovery of a
  convex body from its support function (`naiveContour_eq_self_of_innerSupportFun`).
- **Inner vs. outer polyhedral approximations on nine uniform directions**: for $C \equiv 1$ on
  $S^1$ sampled at 9 uniform directions (`constOneConstraint`, `p9`, `B9`, `w9`), optimality of the
  unit-radius LP solution (`isLPOptimal_nineUniform`), strict containment
  `BStar_nineUniform_lt_BPrimeBody` (with `BPrimeBody` containing and `BStar` strictly inside the
  unit disk), continuous feasibility of `BPrimeBody` (`BPrimeBody_nineUniform_mem_contFeasible`),
  and continuous infeasibility of `BStar` (`BStar_nineUniform_not_mem_contFeasible`).
- **Multiple optimal shapes and diagonal extremes (Example 5.2)**: the $\sqrt{2}$-Lipschitz
  constraint `squareDiagConstraint`, the 1-parameter family of $45^\circ$-tilted rectangles
  `rectTilt`, exact optimal mean radius $2\sqrt{2}/\pi$ (`meanRadius_rectTilt`,
  `meanRadius_ge_of_mem_contFeasible_squareDiag`, `contOptVal_squareDiag`), complete
  characterization `contNearOpt_squareDiag_zero_eq_range_rectTilt` (`rectTilt_mem_contNearOpt_zero`,
  `rectTilt_injective`, `infinite_contNearOpt_squareDiag_zero`), zero Lebesgue measure and
  uniqueness of the two diagonal extremes vs. positive area in the interior
  (`volume_diagSegPos_eq_zero`, `volume_diagSegNeg_eq_zero`, `volume_rectTilt_pos_of_mem_Ioo`,
  `eq_diagSegPos_or_diagSegNeg_of_mem_contNearOpt_squareDiag_volume_zero`), and collapse of the
  naive method to $\{0\}$ (`naiveContour_squareDiag`).

## Main declarations

- `naiveContour`, `naiveContour_convex`, `naiveContour_isClosed`,
  `naiveContour_eq_self_of_innerSupportFun`.
- `constOneConstraint`, `p9`, `B9`, `w9`, `isLPOptimal_nineUniform`,
  `BStar_nineUniform_lt_BPrimeBody`, `BPrimeBody_nineUniform_mem_contFeasible`,
  `BStar_nineUniform_not_mem_contFeasible`.
- `squareDiagConstraint`, `squareDiagConstraint_lipschitz`, `squareDiagConstraint_cardinal`,
  `diagSegPos`, `diagSegNeg`, `rectTilt`, `rectTilt_mem_contFeasible`, `meanRadius_rectTilt`,
  `meanRadius_ge_of_mem_contFeasible_squareDiag`, `contOptVal_squareDiag`,
  `rectTilt_mem_contNearOpt_zero`, `rectTilt_injective`,
  `contNearOpt_squareDiag_zero_eq_range_rectTilt`, `volume_diagSegPos_eq_zero`,
  `volume_diagSegNeg_eq_zero`, `volume_rectTilt_pos_of_mem_Ioo`,
  `eq_diagSegPos_or_diagSegNeg_of_mem_contNearOpt_squareDiag_volume_zero`,
  `naiveContour_squareDiag`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 5):

- Equation (5.1) (in Example 5.3): `naiveContour`, `naiveContour_convex`,
  `naiveContour_isClosed`, `naiveContour_eq_self_of_innerSupportFun`.
- Example 5.1: `constOneConstraint`, `p9`, `B9`, `w9`, `isLPOptimal_nineUniform`,
  `BStar_nineUniform_lt_BPrimeBody`, `BPrimeBody_nineUniform_mem_contFeasible`,
  `BStar_nineUniform_not_mem_contFeasible`.
- Example 5.2 and square remark in Example 5.3: `squareDiagConstraint`,
  `squareDiagConstraint_lipschitz`, `squareDiagConstraint_cardinal`, `diagSegPos`, `diagSegNeg`,
  `rectTilt`, `rectTilt_mem_contFeasible`, `meanRadius_rectTilt`,
  `meanRadius_ge_of_mem_contFeasible_squareDiag`, `contOptVal_squareDiag`,
  `rectTilt_mem_contNearOpt_zero`, `rectTilt_injective`,
  `contNearOpt_squareDiag_zero_eq_range_rectTilt`, `volume_diagSegPos_eq_zero`,
  `volume_diagSegNeg_eq_zero`, `volume_rectTilt_pos_of_mem_Ioo`,
  `eq_diagSegPos_or_diagSegNeg_of_mem_contNearOpt_squareDiag_volume_zero`,
  `naiveContour_squareDiag`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace NNReal

namespace Papers.arxiv_2308_01753

/-! ### 1. The Naive Half-Space Construction -/

section NaiveContour

variable {N : ℕ}

/-- The naive half-space intersection contour $\bigcap_{u \in S^{N-1}} \Pi^-(u, C(u))$. -/
def naiveContour (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  ⋂ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, halfspaceLe u.1 (C u)

/-- Definitional unfolding of `naiveContour`. -/
theorem naiveContour_def (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    naiveContour C =
      ⋂ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, halfspaceLe u.1 (C u) := (rfl)

/-- Membership criterion for `naiveContour`. -/
@[simp, grind =]
theorem mem_naiveContour {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ naiveContour C ↔ ∀ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪u.1, x⟫_ℝ ≤ C u := by
  simp [naiveContour_def]

/-- Every `naiveContour C` is convex. -/
theorem naiveContour_convex (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    Convex ℝ (naiveContour C) :=
  convex_iInter fun u ↦ convex_halfspaceLe u.1 (C u)

/-- Every `naiveContour C` is closed. -/
theorem naiveContour_isClosed (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    IsClosed (naiveContour C) :=
  isClosed_iInter fun u ↦ isClosed_halfspaceLe u.1 (C u)

/-- For any convex body `K`, the naive contour built from `K.innerSupportFun` recovers `K`. -/
theorem naiveContour_eq_self_of_innerSupportFun (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    naiveContour (fun u ↦ K.innerSupportFun u.1) = (K : Set (EuclideanSpace ℝ (Fin N))) :=
  (coe_eq_iInter_halfspaceLe K).symm

end NaiveContour

/-! ### 2. Nine Uniform Directions on the Unit Circle (Example 5.1) -/

section NineUniformExample

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]
  ring

/-- Constant unit outreach constraint $C \equiv 1$ on $S^1$. -/
def constOneConstraint : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `constOneConstraint`. -/
theorem constOneConstraint_def :
    constOneConstraint = fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ) := (rfl)

/-- Evaluation of `constOneConstraint`. -/
@[simp, grind =]
theorem constOneConstraint_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    constOneConstraint u = 1 := (rfl)

/-- The 9 unit-circle LP support points `p9 i = (circleUniformPt 9 i).1`. -/
def p9 : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (circleUniformPt 9 i).1

/-- Definitional unfolding of `p9`. -/
theorem p9_def : p9 = fun i : Fin 9 ↦ (circleUniformPt 9 i).1 := (rfl)

/-- Evaluation of `p9`. -/
@[simp, grind =]
theorem p9_apply (i : Fin 9) : p9 i = (circleUniformPt 9 i).1 := (rfl)

/-- The 9 unit LP bounds `B9 i = 1`. -/
def B9 : Fin 9 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `B9`. -/
theorem B9_def : B9 = fun _ : Fin 9 ↦ (1 : ℝ) := (rfl)

/-- Evaluation of `B9`. -/
@[simp, grind =]
theorem B9_apply (i : Fin 9) : B9 i = 1 := (rfl)

/-- Uniform weights `w9 i = 1 / 9` on 9 directions. -/
def w9 : Fin 9 → ℝ := fun _ ↦ 1 / 9

/-- Definitional unfolding of `w9`. -/
theorem w9_def : w9 = fun _ : Fin 9 ↦ (1 / 9 : ℝ) := (rfl)

/-- Evaluation of `w9`. -/
@[simp, grind =]
theorem w9_apply (i : Fin 9) : w9 i = 1 / 9 := (rfl)

/-- `circleUniformPt m i` agrees with `planarUnitDir (uniformPlanarAngles m i)`. -/
theorem circleUniformPt_eq_planarUnitDir (m : ℕ) (i : Fin m) :
    circleUniformPt m i = planarUnitDir (uniformPlanarAngles m i) := by
  ext k
  fin_cases k
  · simp [circleUniformPt_coe, planarUnitDir_def, uniformPlanarAngles_def]
  · simp [circleUniformPt_coe, planarUnitDir_def, uniformPlanarAngles_def]

/-- The 9 uniform circle directions positively span $\mathbb{R}^2$. -/
theorem positiveSpan_nineUniform :
    ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin 9, 0 < ⟪v.1, (circleUniformPt 9 i).1⟫_ℝ := by
  intro v
  obtain ⟨i, hi⟩ := positiveSpan_of_isOrderedPlanarMesh
    (isOrderedPlanarMesh_uniformPlanarAngles (m := 9) (by decide)) v
  exact ⟨i, by simpa [circleUniformPt_eq_planarUnitDir 9 i] using hi⟩

/-- The LP solution `(p9, B9)` is optimal for `constOneConstraint` on `circleUniformPt 9`
with uniform weights `w9`. -/
theorem isLPOptimal_nineUniform :
    IsLPOptimal constOneConstraint (circleUniformPt 9) w9 p9 B9 := by
  rw [isLPOptimal_iff, isLPFeasible_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun p' B' hpB' ↦ ?_⟩
  · rw [constOneConstraint_apply, p9_apply, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (circleUniformPt 9 i), one_pow]
  · rw [p9_apply, B9_apply]
    have h := real_inner_le_norm (circleUniformPt 9 i).1 (circleUniformPt 9 j).1
    rwa [norm_eq_of_mem_sphere (circleUniformPt 9 i),
      norm_eq_of_mem_sphere (circleUniformPt 9 j), mul_one] at h
  · rw [lpObj_def, lpObj_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : 1 ≤ B' j := by
      have h1 := (isLPFeasible_iff.mp hpB').1 j
      have h2 := (isLPFeasible_iff.mp hpB').2 j j
      rw [constOneConstraint_apply] at h1
      exact h1.trans h2
    rw [w9_apply, B9_apply]
    exact mul_le_mul_of_nonneg_left hj (by norm_num)

/-- Nonemptiness of `BPrime (circleUniformPt 9) B9`. -/
theorem BPrime_nineUniform_nonempty : (BPrime (circleUniformPt 9) B9).Nonempty :=
  BPrime_nonempty_of_isLPFeasible isLPOptimal_nineUniform.1

/-- The closed unit disk is contained in the outer 9-gon `BPrimeBody (circleUniformPt 9) B9`. -/
theorem closedBall_le_BPrimeBody_nineUniform :
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one ≤
      BPrimeBody (circleUniformPt 9) B9 BPrime_nineUniform_nonempty positiveSpan_nineUniform := by
  intro x hx
  rw [ConvexBody.mem_closedBall, dist_zero_right] at hx
  rw [mem_BPrimeBody]
  intro i
  rw [B9_apply]
  have h := real_inner_le_norm (circleUniformPt 9 i).1 x
  rw [norm_eq_of_mem_sphere (circleUniformPt 9 i), one_mul] at h
  exact h.trans hx

/-- The inner 9-gon `BStar p9` is contained in the closed unit disk. -/
theorem BStar_nineUniform_le_closedBall :
    BStar p9 ≤ ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one := by
  change (BStar p9 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
      Set (EuclideanSpace ℝ (Fin 2)))
  rw [coe_BStar, ConvexBody.coe_closedBall]
  refine convexHull_min ?_ (convex_closedBall 0 1)
  rintro _ ⟨i, rfl⟩
  rw [mem_closedBall_zero_iff, p9_apply, norm_eq_of_mem_sphere (circleUniformPt 9 i)]

/-- The outer 9-gon `BPrimeBody` is continuously feasible for `constOneConstraint`. -/
theorem BPrimeBody_nineUniform_mem_contFeasible :
    BPrimeBody (circleUniformPt 9) B9 BPrime_nineUniform_nonempty positiveSpan_nineUniform ∈
      contFeasible constOneConstraint := by
  rw [mem_contFeasible]
  intro u
  rw [constOneConstraint_apply]
  have hball : (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).innerSupportFun
      u.1 = 1 := by
    rw [ConvexBody.innerSupportFun_closedBall zero_le_one, norm_eq_of_mem_sphere u, mul_one]
  exact hball.symm.le.trans
    (ConvexBody.innerSupportFun_mono closedBall_le_BPrimeBody_nineUniform u.1)

private lemma inner_p9_planarUnitDir_pi_div_nine_lt_one (i : Fin 9) :
    ⟪p9 i, (planarUnitDir (Real.pi / 9)).1⟫_ℝ < 1 := by
  rw [p9_apply, circleUniformPt_eq_planarUnitDir, uniformPlanarAngles_def, inner_planarUnitDir_self]
  have hle : Real.cos (2 * Real.pi * (i : ℝ) / 9 - Real.pi / 9) ≤ 1 := Real.cos_le_one _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp heq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcancel : (k : ℝ) * 18 = 2 * (i : ℝ) - 1 := by
    have hmul : (k : ℝ) * (2 * Real.pi) * 9 = (2 * Real.pi * (i : ℝ) / 9 - Real.pi / 9) * 9 :=
      congrArg (· * 9) hk
    have hmul' : (k : ℝ) * 18 * Real.pi = (2 * (i : ℝ) - 1) * Real.pi := by
      linarith
    exact mul_right_cancel₀ hpi_ne hmul'
  have hint : k * 18 = 2 * (i : ℤ) - 1 := by exact_mod_cast hcancel
  omega

/-- The inner 9-gon `BStar p9` is NOT continuously feasible for `constOneConstraint`, failing at
angle $\pi / 9$. -/
theorem BStar_nineUniform_not_mem_contFeasible :
    BStar p9 ∉ contFeasible constOneConstraint := by
  intro hmem
  have h1 := hmem (planarUnitDir (Real.pi / 9))
  rw [constOneConstraint_apply] at h1
  have hlt : (BStar p9).innerSupportFun (planarUnitDir (Real.pi / 9)).1 < 1 := by
    rw [innerSupportFun_BStar_eq_iSup]
    exact (Finset.sup'_lt_iff (by simp : (Finset.univ : Finset (Fin 9)).Nonempty)
      (f := fun i : Fin 9 ↦ ⟪p9 i, (planarUnitDir (Real.pi / 9)).1⟫_ℝ)).mpr
      (fun i _ ↦ inner_p9_planarUnitDir_pi_div_nine_lt_one i) |>.trans_eq' (by
        rw [← Finset.sup'_univ_eq_ciSup])
  linarith

/-- Strict containment `BStar p9 < ConvexBody.closedBall 0 1 zero_le_one`. -/
theorem BStar_nineUniform_lt_closedBall :
    BStar p9 < ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one := by
  refine lt_of_le_not_ge BStar_nineUniform_le_closedBall fun hge ↦ ?_
  exact BStar_nineUniform_not_mem_contFeasible fun u ↦ by
    rw [constOneConstraint_apply]
    have hball :
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).innerSupportFun
          u.1 = 1 := by
      rw [ConvexBody.innerSupportFun_closedBall zero_le_one, norm_eq_of_mem_sphere u, mul_one]
    exact hball.symm.le.trans (ConvexBody.innerSupportFun_mono hge u.1)

/-- Strict containment `BStar p9 < BPrimeBody (circleUniformPt 9) B9 ...`. -/
theorem BStar_nineUniform_lt_BPrimeBody :
    BStar p9 <
      BPrimeBody (circleUniformPt 9) B9 BPrime_nineUniform_nonempty positiveSpan_nineUniform :=
  lt_of_lt_of_le BStar_nineUniform_lt_closedBall closedBall_le_BPrimeBody_nineUniform

end NineUniformExample

/-! ### 3. Multiple Optimal Shapes and Diagonal Extremes (Example 5.2) -/

section SquareExample

private lemma uniformSphereMeasure_finTwo_eq_integral
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        f (planarUnitDir θ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoe : ∀ θ : ℝ,
      TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = planarUnitDir θ := fun θ ↦ by
    ext k
    rw [TauCeti.circleSphereHomeomorph_coe, planarUnitDir_def]
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hf.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ congrArg f (hcoe θ)

/-- The $\sqrt{2}$-Lipschitz outreach constraint `min |u 0 + u 1| |u 0 - u 1|` from
Example 5.2. -/
def squareDiagConstraint (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  min |u.1 0 + u.1 1| |u.1 0 - u.1 1|

/-- Definitional unfolding of `squareDiagConstraint`. -/
theorem squareDiagConstraint_def (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    squareDiagConstraint u = min |u.1 0 + u.1 1| |u.1 0 - u.1 1| := (rfl)

/-- Evaluation of `squareDiagConstraint`. -/
@[simp, grind =]
theorem squareDiagConstraint_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    squareDiagConstraint u = min |u.1 0 + u.1 1| |u.1 0 - u.1 1| := (rfl)

/-- `squareDiagConstraint` is $\sqrt{2}$-Lipschitz on $S^1$. -/
theorem squareDiagConstraint_lipschitz
    (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |squareDiagConstraint u - squareDiagConstraint v| ≤ Real.sqrt 2 * ‖u.1 - v.1‖ := by
  rw [squareDiagConstraint_apply, squareDiagConstraint_apply]
  have hsub : ∀ x y : EuclideanSpace ℝ (Fin 2),
      |(x 0 + x 1) - (y 0 + y 1)| ≤ Real.sqrt 2 * ‖x - y‖ ∧
        |(x 0 - x 1) - (y 0 - y 1)| ≤ Real.sqrt 2 * ‖x - y‖ := fun x y ↦ by
    have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [norm_sq_euclideanFinTwo]; rfl
    have h1 : ((x 0 + x 1) - (y 0 + y 1)) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm]
      nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]
    have h2 : ((x 0 - x 1) - (y 0 - y 1)) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm]
      nlinarith [sq_nonneg ((x 0 - y 0) + (x 1 - y 1))]
    refine ⟨?_, ?_⟩
    · exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by positivity))
    · exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by positivity))
  have hp : |(|u.1 0 + u.1 1|) - (|v.1 0 + v.1 1|)| ≤ Real.sqrt 2 * ‖u.1 - v.1‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hsub u.1 v.1).1
  have hm : |(|u.1 0 - u.1 1|) - (|v.1 0 - v.1 1|)| ≤ Real.sqrt 2 * ‖u.1 - v.1‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hsub u.1 v.1).2
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hp hm)

/-- `squareDiagConstraint` equals `1` at the four cardinal unit directions $\pm e_0, \pm e_1$
and `0` at the four diagonal unit directions $(\pm 1/\sqrt{2}, \pm 1/\sqrt{2})$. -/
theorem squareDiagConstraint_cardinal :
    (∀ (i : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1),
      squareDiagConstraint ⟨s • EuclideanSpace.single i 1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
        have hsing : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
        rw [hsing, mul_one]
        rcases hs with rfl | rfl <;> norm_num⟩ = 1) ∧
    (∀ (a b : ℝ) (ha : a = 1 / Real.sqrt 2 ∨ a = -(1 / Real.sqrt 2))
      (hb : b = 1 / Real.sqrt 2 ∨ b = -(1 / Real.sqrt 2)),
      squareDiagConstraint ⟨WithLp.toLp 2 ![a, b], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
          rw [norm_sq_euclideanFinTwo]
          have ha2 : a ^ 2 = 1 / 2 := by
            rcases ha with rfl | rfl <;> simp
          have hb2 : b ^ 2 = 1 / 2 := by
            rcases hb with rfl | rfl <;> simp
          change a ^ 2 + b ^ 2 = 1
          linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 (![a, b] : Fin 2 → ℝ))]⟩ = 0) := by
  refine ⟨fun i s hs ↦ ?_, fun a b ha hb ↦ ?_⟩
  · rw [squareDiagConstraint_apply]
    fin_cases i <;> rcases hs with rfl | rfl <;> simp
  · rw [squareDiagConstraint_apply]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The diagonal direction vector $(1, 1) \in \mathbb{R}^2$. -/
def diagPosVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `diagPosVec`. -/
theorem diagPosVec_def : diagPosVec = WithLp.toLp 2 ![1, 1] := (rfl)

/-- Coordinates of `diagPosVec`. -/
@[simp, grind =]
theorem diagPosVec_zero : diagPosVec 0 = 1 := (rfl)

/-- Coordinates of `diagPosVec`. -/
@[simp, grind =]
theorem diagPosVec_one : diagPosVec 1 = 1 := (rfl)

/-- The anti-diagonal direction vector $(1, -1) \in \mathbb{R}^2$. -/
def diagNegVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

/-- Definitional unfolding of `diagNegVec`. -/
theorem diagNegVec_def : diagNegVec = WithLp.toLp 2 ![1, -1] := (rfl)

/-- Coordinates of `diagNegVec`. -/
@[simp, grind =]
theorem diagNegVec_zero : diagNegVec 0 = 1 := (rfl)

/-- Coordinates of `diagNegVec`. -/
@[simp, grind =]
theorem diagNegVec_one : diagNegVec 1 = -1 := (rfl)

/-- The closed segment $\mathrm{conv}\{(1,1), (-1,-1)\}$ as a `ConvexBody`. -/
def diagSegPos : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ {diagPosVec, -diagPosVec}
  convex' := convex_convexHull ℝ {diagPosVec, -diagPosVec}
  isCompact' := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact.convexHull
  nonempty' := (Set.insert_nonempty _ _).convexHull

/-- Definitional unfolding of `diagSegPos`. -/
theorem diagSegPos_def :
    (diagSegPos : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {diagPosVec, -diagPosVec} := (rfl)

/-- Underlying set of `diagSegPos`. -/
@[simp, grind =]
theorem coe_diagSegPos :
    (diagSegPos : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {diagPosVec, -diagPosVec} := (rfl)

/-- The closed segment $\mathrm{conv}\{(1,-1), (-1,1)\}$ as a `ConvexBody`. -/
def diagSegNeg : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ {diagNegVec, -diagNegVec}
  convex' := convex_convexHull ℝ {diagNegVec, -diagNegVec}
  isCompact' := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact.convexHull
  nonempty' := (Set.insert_nonempty _ _).convexHull

/-- Definitional unfolding of `diagSegNeg`. -/
theorem diagSegNeg_def :
    (diagSegNeg : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {diagNegVec, -diagNegVec} := (rfl)

/-- Underlying set of `diagSegNeg`. -/
@[simp, grind =]
theorem coe_diagSegNeg :
    (diagSegNeg : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {diagNegVec, -diagNegVec} := (rfl)

/-- Support function of `diagSegPos`: $H_{\mathrm{diagSegPos}}(u) = |u_0 + u_1|$. -/
@[simp, grind =]
theorem innerSupportFun_diagSegPos (u : EuclideanSpace ℝ (Fin 2)) :
    diagSegPos.innerSupportFun u = |u 0 + u 1| := by
  have hpos : ⟪diagPosVec, u⟫_ℝ = u 0 + u 1 := by
    rw [inner_euclideanFinTwo, diagPosVec_zero, diagPosVec_one]; ring
  have hneg : ⟪-diagPosVec, u⟫_ℝ = -(u 0 + u 1) := by
    rw [inner_neg_left, hpos]
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    have hsub : convexHull ℝ {diagPosVec, -diagPosVec} ⊆ halfspaceLe u |u 0 + u 1| := by
      refine convexHull_min ?_ (convex_halfspaceLe u |u 0 + u 1|)
      intro x hx
      rw [mem_halfspaceLe, real_inner_comm]
      rcases hx with rfl | rfl
      · rw [hpos]; exact le_abs_self _
      · rw [hneg]; exact neg_le_abs _
    intro x hx
    rw [real_inner_comm]
    exact hsub hx
  · rcases le_total 0 (u 0 + u 1) with h0 | h0
    · rw [abs_of_nonneg h0, ← hpos]
      exact diagSegPos.inner_le_innerSupportFun u
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
    · rw [abs_of_nonpos h0, ← hneg]
      exact diagSegPos.inner_le_innerSupportFun u
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Support function of `diagSegNeg`: $H_{\mathrm{diagSegNeg}}(u) = |u_0 - u_1|$. -/
@[simp, grind =]
theorem innerSupportFun_diagSegNeg (u : EuclideanSpace ℝ (Fin 2)) :
    diagSegNeg.innerSupportFun u = |u 0 - u 1| := by
  have hpos : ⟪diagNegVec, u⟫_ℝ = u 0 - u 1 := by
    rw [inner_euclideanFinTwo, diagNegVec_zero, diagNegVec_one]; ring
  have hneg : ⟪-diagNegVec, u⟫_ℝ = -(u 0 - u 1) := by
    rw [inner_neg_left, hpos]
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    have hsub : convexHull ℝ {diagNegVec, -diagNegVec} ⊆ halfspaceLe u |u 0 - u 1| := by
      refine convexHull_min ?_ (convex_halfspaceLe u |u 0 - u 1|)
      intro x hx
      rw [mem_halfspaceLe, real_inner_comm]
      rcases hx with rfl | rfl
      · rw [hpos]; exact le_abs_self _
      · rw [hneg]; exact neg_le_abs _
    intro x hx
    rw [real_inner_comm]
    exact hsub hx
  · rcases le_total 0 (u 0 - u 1) with h0 | h0
    · rw [abs_of_nonneg h0, ← hpos]
      exact diagSegNeg.inner_le_innerSupportFun u
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
    · rw [abs_of_nonpos h0, ← hneg]
      exact diagSegNeg.inner_le_innerSupportFun u
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- The 1-parameter family of $45^\circ$-tilted optimal rectangles
$(1 - t) \mathrm{diagSegPos} + t \mathrm{diagSegNeg}$ for $t \in [0, 1]$. -/
def rectTilt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  (⟨1 - t, sub_nonneg.mpr ht.2⟩ : ℝ≥0) • diagSegPos + (⟨t, ht.1⟩ : ℝ≥0) • diagSegNeg

/-- Definitional unfolding of `rectTilt` as a convex combination in `ConvexBody`. -/
theorem rectTilt_def (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    rectTilt t ht = (1 - t) • diagSegPos + t • diagSegNeg := by
  ext x
  simp [rectTilt, ConvexBody.coe_add, ConvexBody.coe_smul]

/-- Support function of `rectTilt t ht`: $(1 - t)|u_0 + u_1| + t|u_0 - u_1|$. -/
@[simp, grind =]
theorem innerSupportFun_rectTilt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (rectTilt t ht).innerSupportFun u = (1 - t) * |u 0 + u 1| + t * |u 0 - u 1| := by
  rw [rectTilt_def, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg (sub_nonneg.mpr ht.2),
    ConvexBody.supportFun_smul_eq_mul_of_nonneg ht.1,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_diagSegPos, innerSupportFun_diagSegNeg]

/-- Every tilted rectangle `rectTilt t ht` ($t \in [0, 1]$) is continuously feasible for
`squareDiagConstraint`. -/
theorem rectTilt_mem_contFeasible (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    rectTilt t ht ∈ contFeasible squareDiagConstraint := by
  rw [mem_contFeasible]
  intro u
  rw [squareDiagConstraint_apply, innerSupportFun_rectTilt]
  have h1 : min |u.1 0 + u.1 1| |u.1 0 - u.1 1| ≤ |u.1 0 + u.1 1| := min_le_left _ _
  have h2 : min |u.1 0 + u.1 1| |u.1 0 - u.1 1| ≤ |u.1 0 - u.1 1| := min_le_right _ _
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  nlinarith [ht.1]

private lemma sqrt_two_mul_half : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
  rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma integral_abs_sin_zero_two_pi :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hsplit : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| =
      (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) +
        ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable _ _)
      (Real.continuous_sin.abs.intervalIntegrable _ _)).symm
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| = 2 := by
    have hcongr : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| =
        ∫ θ in Real.pi..2 * Real.pi, (-Real.sin θ) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hsin : Real.sin θ ≤ 0 := by
          rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          exact neg_nonpos.mpr
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
        exact abs_of_nonpos hsin
    rw [hcongr, intervalIntegral.integral_neg, integral_sin, Real.cos_pi, Real.cos_two_pi]
    ring
  rw [hsplit, h1, h2]
  norm_num

private lemma integral_abs_cos_add_sin :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.cos θ + Real.sin θ| = 4 * Real.sqrt 2 := by
  have heq : (fun θ : ℝ ↦ |Real.cos θ + Real.sin θ|) =
      fun θ : ℝ ↦ Real.sqrt 2 * |Real.sin (θ + Real.pi / 4)| := by
    ext θ
    have htrig : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (θ + Real.pi / 4) := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination -(Real.sin θ + Real.cos θ) * sqrt_two_mul_half
    rw [htrig, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hper : Function.Periodic (fun φ : ℝ ↦ |Real.sin φ|) (2 * Real.pi) := fun φ ↦ by
    simp [Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (Real.pi / 4)
  rw [zero_add, add_comm (Real.pi / 4) (2 * Real.pi)] at hshift
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun φ : ℝ ↦ |Real.sin φ|) (Real.pi / 4),
    zero_add, ← hshift, integral_abs_sin_zero_two_pi]
  ring

private lemma integral_abs_cos_sub_sin :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.cos θ - Real.sin θ| = 4 * Real.sqrt 2 := by
  have heq : (fun θ : ℝ ↦ |Real.cos θ - Real.sin θ|) =
      fun θ : ℝ ↦ |Real.cos (θ + Real.pi / 2) + Real.sin (θ + Real.pi / 2)| := by
    ext θ
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    rw [show -Real.sin θ + Real.cos θ = Real.cos θ - Real.sin θ by ring]
  have hper : Function.Periodic (fun φ : ℝ ↦ |Real.cos φ + Real.sin φ|) (2 * Real.pi) :=
    fun φ ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 (Real.pi / 2)
  rw [zero_add, add_comm (Real.pi / 2) (2 * Real.pi)] at hshift
  rw [heq, intervalIntegral.integral_comp_add_right (fun φ ↦ |Real.cos φ + Real.sin φ|)
    (Real.pi / 2), zero_add, ← hshift, integral_abs_cos_add_sin]

/-- Mean radius of `diagSegPos` is $2\sqrt{2}/\pi$. -/
@[simp, grind =]
theorem meanRadius_diagSegPos : diagSegPos.meanRadius = 2 * Real.sqrt 2 / Real.pi := by
  rw [ConvexBody.meanRadius_def]
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      diagSegPos.innerSupportFun u.1 :=
    diagSegPos.continuous_innerSupportFun_on_sphere
  rw [uniformSphereMeasure_finTwo_eq_integral _ hcont]
  have heq : (fun θ : ℝ ↦ diagSegPos.innerSupportFun (planarUnitDir θ).1) =
      fun θ ↦ |Real.cos θ + Real.sin θ| := by
    ext θ; simp
  rw [heq, integral_abs_cos_add_sin]
  field_simp [Real.pi_ne_zero]
  ring

/-- Mean radius of `diagSegNeg` is $2\sqrt{2}/\pi$. -/
@[simp, grind =]
theorem meanRadius_diagSegNeg : diagSegNeg.meanRadius = 2 * Real.sqrt 2 / Real.pi := by
  rw [ConvexBody.meanRadius_def]
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      diagSegNeg.innerSupportFun u.1 :=
    diagSegNeg.continuous_innerSupportFun_on_sphere
  rw [uniformSphereMeasure_finTwo_eq_integral _ hcont]
  have heq : (fun θ : ℝ ↦ diagSegNeg.innerSupportFun (planarUnitDir θ).1) =
      fun θ ↦ |Real.cos θ - Real.sin θ| := by
    ext θ; simp
  rw [heq, integral_abs_cos_sub_sin]
  field_simp [Real.pi_ne_zero]
  ring

/-- Every tilted rectangle `rectTilt t ht` ($t \in [0, 1]$) has constant mean radius
$2\sqrt{2}/\pi$. -/
@[simp, grind =]
theorem meanRadius_rectTilt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (rectTilt t ht).meanRadius = 2 * Real.sqrt 2 / Real.pi := by
  rw [rectTilt_def, ConvexBody.meanRadius_add,
    ConvexBody.meanRadius_smul_of_nonneg (sub_nonneg.mpr ht.2),
    ConvexBody.meanRadius_smul_of_nonneg ht.1, meanRadius_diagSegPos, meanRadius_diagSegNeg]
  ring

private lemma integral_max_cos_sin_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) = Real.sqrt 2 := by
  have hcont : Continuous fun θ : ℝ ↦ max (Real.cos θ) (Real.sin θ) :=
    Real.continuous_cos.max Real.continuous_sin
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) =
      (∫ θ in (0 : ℝ)..Real.pi / 4, max (Real.cos θ) (Real.sin θ)) +
        ∫ θ in (Real.pi / 4)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h1 : ∫ θ in (0 : ℝ)..Real.pi / 4, Real.cos θ ≤
      ∫ θ in (0 : ℝ)..Real.pi / 4, max (Real.cos θ) (Real.sin θ) :=
    intervalIntegral.integral_mono_on (by positivity)
      (Real.continuous_cos.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      fun _ _ ↦ le_max_left _ _
  have h2 : ∫ θ in (Real.pi / 4)..Real.pi / 2, Real.sin θ ≤
      ∫ θ in (Real.pi / 4)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Real.continuous_sin.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      fun _ _ ↦ le_max_right _ _
  have h1_le : ∫ θ in (0 : ℝ)..Real.pi / 4, max (Real.cos θ) (Real.sin θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi / 4, Real.cos θ := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _) (Real.continuous_cos.intervalIntegrable _ _) fun θ hθ ↦ ?_
    refine max_le le_rfl ?_
    have hsub : Real.cos θ - Real.sin θ = Real.sqrt 2 * Real.sin (Real.pi / 4 - θ) := by
      rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination -(Real.cos θ - Real.sin θ) * sqrt_two_mul_half
    have hsin : 0 ≤ Real.sin (Real.pi / 4 - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])
    linarith [mul_nonneg (Real.sqrt_nonneg 2) hsin]
  have h2_le : ∫ θ in (Real.pi / 4)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) ≤
      ∫ θ in (Real.pi / 4)..Real.pi / 2, Real.sin θ := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable _ _) (Real.continuous_sin.intervalIntegrable _ _) fun θ hθ ↦ ?_
    refine max_le ?_ le_rfl
    have hsub : Real.sin θ - Real.cos θ = Real.sqrt 2 * Real.sin (θ - Real.pi / 4) := by
      rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination -(Real.sin θ - Real.cos θ) * sqrt_two_mul_half
    have hsin : 0 ≤ Real.sin (θ - Real.pi / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    linarith [mul_nonneg (Real.sqrt_nonneg 2) hsin]
  have h1_eq : ∫ θ in (0 : ℝ)..Real.pi / 4, max (Real.cos θ) (Real.sin θ) = Real.sqrt 2 / 2 := by
    rw [le_antisymm h1_le h1, integral_cos, Real.sin_zero, Real.sin_pi_div_four, sub_zero]
  have h2_eq : ∫ θ in (Real.pi / 4)..Real.pi / 2, max (Real.cos θ) (Real.sin θ) =
      Real.sqrt 2 / 2 := by
    rw [le_antisymm h2_le h2, integral_sin, Real.cos_pi_div_two, Real.cos_pi_div_four]
    ring
  rw [hsplit, h1_eq, h2_eq]
  ring

private lemma continuous_planarUnitDir_coe : Continuous fun θ : ℝ ↦ (planarUnitDir θ).1 := by
  have heq : (fun θ : ℝ ↦ (planarUnitDir θ).1) =
      fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    ext θ i
    rw [planarUnitDir_def]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

private lemma convexBody_eq_of_forall_innerSupportFun_eq
    {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ u : EuclideanSpace ℝ (Fin 2), K₁.innerSupportFun u = K₂.innerSupportFun u) :
    K₁ = K₂ := by
  ext x
  simp only [coe_eq_iInter_halfspaceLe, Set.mem_iInter, h]

private lemma exists_cardinal_witnesses_squareDiag
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ contFeasible squareDiagConstraint) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∃ p_pos p_neg q_pos q_neg : EuclideanSpace ℝ (Fin 2),
      p_pos ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p_neg ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      q_pos ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      q_neg ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p_pos 0 = K.innerSupportFun e0 ∧ -p_neg 0 = K.innerSupportFun (-e0) ∧
      q_pos 1 = K.innerSupportFun e1 ∧ -q_neg 1 = K.innerSupportFun (-e1) ∧
      1 ≤ p_pos 0 ∧ 1 ≤ -p_neg 0 ∧ 1 ≤ q_pos 1 ∧ 1 ≤ -q_neg 1 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let e₀' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨-e₀.1, by simp⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let e₁' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨-e₁.1, by simp⟩
  have he₀ : squareDiagConstraint e₀ = 1 := by simp [e₀]
  have he₀' : squareDiagConstraint e₀' = 1 := by simp [e₀', e₀]
  have he₁ : squareDiagConstraint e₁ = 1 := by simp [e₁]
  have he₁' : squareDiagConstraint e₁' = 1 := by simp [e₁', e₁]
  obtain ⟨p_pos, hp_pos_mem, hp_pos_eq⟩ := K.exists_mem_inner_eq_innerSupportFun e₀.1
  obtain ⟨p_neg, hp_neg_mem, hp_neg_eq⟩ := K.exists_mem_inner_eq_innerSupportFun e₀'.1
  obtain ⟨q_pos, hq_pos_mem, hq_pos_eq⟩ := K.exists_mem_inner_eq_innerSupportFun e₁.1
  obtain ⟨q_neg, hq_neg_mem, hq_neg_eq⟩ := K.exists_mem_inner_eq_innerSupportFun e₁'.1
  have hp_pos_eq' : p_pos 0 = K.innerSupportFun e₀.1 := by
    simpa [e₀, EuclideanSpace.inner_single_right] using hp_pos_eq
  have hp_neg_eq' : -p_neg 0 = K.innerSupportFun (-e₀.1) := by
    simpa [e₀', e₀, inner_neg_right, EuclideanSpace.inner_single_right] using hp_neg_eq
  have hq_pos_eq' : q_pos 1 = K.innerSupportFun e₁.1 := by
    simpa [e₁, EuclideanSpace.inner_single_right] using hq_pos_eq
  have hq_neg_eq' : -q_neg 1 = K.innerSupportFun (-e₁.1) := by
    simpa [e₁', e₁, inner_neg_right, EuclideanSpace.inner_single_right] using hq_neg_eq
  exact ⟨p_pos, p_neg, q_pos, q_neg, hp_pos_mem, hp_neg_mem, hq_pos_mem, hq_neg_mem,
    hp_pos_eq', hp_neg_eq', hq_pos_eq', hq_neg_eq',
    hp_pos_eq' ▸ (le_of_eq he₀.symm).trans (hK e₀),
    hp_neg_eq' ▸ (le_of_eq he₀'.symm).trans (hK e₀'),
    hq_pos_eq' ▸ (le_of_eq he₁.symm).trans (hK e₁),
    hq_neg_eq' ▸ (le_of_eq he₁'.symm).trans (hK e₁')⟩

private noncomputable def diagWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) : ℝ :=
  K.innerSupportFun (planarUnitDir θ).1 + K.innerSupportFun (-(planarUnitDir θ).1)

private lemma continuous_diagWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Continuous (diagWidth K) :=
  (K.continuous_innerSupportFun.add (K.continuous_innerSupportFun.comp continuous_neg)).comp
    continuous_planarUnitDir_coe

private lemma diagWidth_periodic_pi (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Function.Periodic (diagWidth K) Real.pi := fun θ ↦ by
  dsimp [diagWidth]
  have hpi : (planarUnitDir (θ + Real.pi)).1 = -(planarUnitDir θ).1 := by
    ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  rw [hpi, neg_neg, add_comm]

private lemma two_mul_meanRadius_eq_diagWidth_integral
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    2 * K.meanRadius =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) := by
  have hW_cont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      K.innerSupportFun u.1 + K.innerSupportFun (-u.1) :=
    K.continuous_innerSupportFun_on_sphere.add
      (K.continuous_innerSupportFun.comp continuous_subtype_val.neg)
  have hmw : 2 * K.meanRadius =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, diagWidth K θ := by
    rw [← meanWidth_def, meanWidth_eq_integral_width]
    exact uniformSphereMeasure_finTwo_eq_integral _ hW_cont
  have hw_cont := continuous_diagWidth K
  have hw_pi := diagWidth_periodic_pi K
  have hw_2pi : Function.Periodic (diagWidth K) (2 * Real.pi) := fun θ ↦ by
    rw [two_mul, ← add_assoc, hw_pi, hw_pi]
  have hshift_start : ∫ θ in (0 : ℝ)..2 * Real.pi, diagWidth K θ =
      ∫ θ in (-(Real.pi / 2))..3 * Real.pi / 2, diagWidth K θ := by
    have h := hw_2pi.intervalIntegral_add_eq 0 (-(Real.pi / 2))
    simpa [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] using h
  have hsplit_pi : ∫ θ in (-(Real.pi / 2))..3 * Real.pi / 2, diagWidth K θ =
      2 * ∫ θ in (-(Real.pi / 2))..Real.pi / 2, diagWidth K θ := by
    have hadd : ∫ θ in (-(Real.pi / 2))..3 * Real.pi / 2, diagWidth K θ =
        (∫ θ in (-(Real.pi / 2))..Real.pi / 2, diagWidth K θ) +
          ∫ θ in (Real.pi / 2)..3 * Real.pi / 2, diagWidth K θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)).symm
    have hsecond : ∫ θ in (Real.pi / 2)..3 * Real.pi / 2, diagWidth K θ =
        ∫ θ in (-(Real.pi / 2))..Real.pi / 2, diagWidth K θ := by
      have hsh := intervalIntegral.integral_comp_add_right (diagWidth K) Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have hpi_rw : (fun x ↦ diagWidth K (x + Real.pi)) = diagWidth K := funext hw_pi
      rw [hpi_rw, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
        show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hsh
      exact hsh.symm
    rw [hadd, hsecond, two_mul]
  have hfold_half : ∫ θ in (-(Real.pi / 2))..Real.pi / 2, diagWidth K θ =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) := by
    have hadd : ∫ θ in (-(Real.pi / 2))..Real.pi / 2, diagWidth K θ =
        (∫ θ in (-(Real.pi / 2))..0, diagWidth K θ) +
          ∫ θ in (0 : ℝ)..Real.pi / 2, diagWidth K θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)).symm
    have hneg : ∫ θ in (-(Real.pi / 2))..0, diagWidth K θ =
        ∫ θ in (0 : ℝ)..Real.pi / 2, diagWidth K (-θ) := by
      have h := intervalIntegral.integral_comp_neg (diagWidth K) (a := 0) (b := Real.pi / 2)
      rw [neg_zero] at h
      exact h.symm
    rw [hadd, hneg, add_comm]
    exact (intervalIntegral.integral_add (hw_cont.intervalIntegrable _ _)
      ((hw_cont.comp continuous_neg : Continuous fun θ ↦ diagWidth K (-θ)).intervalIntegrable
        _ _)).symm
  rw [hmw, hshift_start, hsplit_pi, hfold_half]
  field_simp [Real.pi_ne_zero]

private lemma diagWidth_add_neg_ge_of_witnesses
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {p_pos p_neg q_pos q_neg : EuclideanSpace ℝ (Fin 2)}
    (hp_pos_mem : p_pos ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_neg_mem : p_neg ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hq_pos_mem : q_pos ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hq_neg_mem : q_neg ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_pos_0 : 1 ≤ p_pos 0) (hp_neg_0 : 1 ≤ -p_neg 0)
    (hq_pos_1 : 1 ≤ q_pos 1) (hq_neg_1 : 1 ≤ -q_neg 1)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    4 * max (Real.cos θ) (Real.sin θ) ≤ diagWidth K θ + diagWidth K (-θ) := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith [hθ.2, Real.pi_pos])
  have hu1 : (planarUnitDir θ).1 0 = Real.cos θ ∧ (planarUnitDir θ).1 1 = Real.sin θ := ⟨rfl, rfl⟩
  have hu2 : (planarUnitDir (-θ)).1 0 = Real.cos θ ∧ (planarUnitDir (-θ)).1 1 = -Real.sin θ :=
    ⟨by simp, by simp⟩
  have hbound_cos : 4 * Real.cos θ ≤ diagWidth K θ + diagWidth K (-θ) := by
    have h1 := K.inner_le_innerSupportFun (planarUnitDir θ).1 hp_pos_mem
    have h2 := K.inner_le_innerSupportFun (planarUnitDir (-θ)).1 hp_pos_mem
    have h3 := K.inner_le_innerSupportFun (-(planarUnitDir θ).1) hp_neg_mem
    have h4 := K.inner_le_innerSupportFun (-(planarUnitDir (-θ)).1) hp_neg_mem
    rw [inner_euclideanFinTwo, hu1.1, hu1.2] at h1
    rw [inner_euclideanFinTwo, hu2.1, hu2.2] at h2
    rw [inner_neg_right, inner_euclideanFinTwo, hu1.1, hu1.2] at h3
    rw [inner_neg_right, inner_euclideanFinTwo, hu2.1, hu2.2] at h4
    have hsum : 2 * Real.cos θ * (p_pos 0 - p_neg 0) ≤ diagWidth K θ + diagWidth K (-θ) := by
      dsimp [diagWidth]; linarith
    nlinarith
  have hbound_sin : 4 * Real.sin θ ≤ diagWidth K θ + diagWidth K (-θ) := by
    have h1 := K.inner_le_innerSupportFun (planarUnitDir θ).1 hq_pos_mem
    have h2 := K.inner_le_innerSupportFun (-(planarUnitDir (-θ)).1) hq_pos_mem
    have h3 := K.inner_le_innerSupportFun (-(planarUnitDir θ).1) hq_neg_mem
    have h4 := K.inner_le_innerSupportFun (planarUnitDir (-θ)).1 hq_neg_mem
    rw [inner_euclideanFinTwo, hu1.1, hu1.2] at h1
    rw [inner_neg_right, inner_euclideanFinTwo, hu2.1, hu2.2] at h2
    rw [inner_neg_right, inner_euclideanFinTwo, hu1.1, hu1.2] at h3
    rw [inner_euclideanFinTwo, hu2.1, hu2.2] at h4
    have hsum : 2 * Real.sin θ * (q_pos 1 - q_neg 1) ≤ diagWidth K θ + diagWidth K (-θ) := by
      dsimp [diagWidth]; linarith
    nlinarith
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  exact max_le hbound_cos hbound_sin

/-- Universal mean-radius lower bound for `squareDiagConstraint`: every continuously feasible
convex body satisfies $2\sqrt{2}/\pi \le L(K)$. -/
theorem meanRadius_ge_of_mem_contFeasible_squareDiag
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ contFeasible squareDiagConstraint) :
    2 * Real.sqrt 2 / Real.pi ≤ K.meanRadius := by
  obtain ⟨p_pos, p_neg, q_pos, q_neg, hp_pos_mem, hp_neg_mem, hq_pos_mem, hq_neg_mem,
    _, _, _, _, hp_pos_0, hp_neg_0, hq_pos_1, hq_neg_1⟩ :=
    exists_cardinal_witnesses_squareDiag hK
  have hw_cont := continuous_diagWidth K
  have hint_lb : 4 * Real.sqrt 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) := by
    calc 4 * Real.sqrt 2
        = ∫ θ in (0 : ℝ)..Real.pi / 2, 4 * max (Real.cos θ) (Real.sin θ) := by
          rw [intervalIntegral.integral_const_mul, integral_max_cos_sin_zero_pi_div_two]
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((continuous_const_mul 4).comp (Real.continuous_cos.max Real.continuous_sin)
              |>.intervalIntegrable _ _)
            ((hw_cont.add (hw_cont.comp continuous_neg)).intervalIntegrable _ _)
            fun θ hθ ↦ diagWidth_add_neg_ge_of_witnesses hp_pos_mem hp_neg_mem hq_pos_mem hq_neg_mem
              hp_pos_0 hp_neg_0 hq_pos_1 hq_neg_1 hθ
  have hpi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hcomb : 4 * Real.sqrt 2 / Real.pi ≤ 2 * K.meanRadius := by
    calc 4 * Real.sqrt 2 / Real.pi
        = Real.pi⁻¹ * (4 * Real.sqrt 2) := by ring
      _ ≤ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) :=
          mul_le_mul_of_nonneg_left hint_lb hpi_inv.le
      _ = 2 * K.meanRadius := (two_mul_meanRadius_eq_diagWidth_integral K).symm
  have hdiv : 4 * Real.sqrt 2 / Real.pi = 2 * (2 * Real.sqrt 2 / Real.pi) := by ring
  linarith

/-- Optimal continuous mean radius for `squareDiagConstraint` is $2\sqrt{2}/\pi$. -/
theorem contOptVal_squareDiag :
    contOptVal squareDiagConstraint = 2 * Real.sqrt 2 / Real.pi := by
  refine le_antisymm ?_ ?_
  · have hle := contOptVal_le_meanRadius (rectTilt_mem_contFeasible 0 ⟨le_rfl, zero_le_one⟩)
    rwa [meanRadius_rectTilt 0 ⟨le_rfl, zero_le_one⟩] at hle
  · have hne : (ConvexBody.meanRadius '' contFeasible squareDiagConstraint).Nonempty :=
      ⟨_, rectTilt 0 ⟨le_rfl, zero_le_one⟩,
        rectTilt_mem_contFeasible 0 ⟨le_rfl, zero_le_one⟩, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨K, hK, rfl⟩
    exact meanRadius_ge_of_mem_contFeasible_squareDiag hK

/-- Every tilted rectangle `rectTilt t ht` ($t \in [0, 1]$) is continuously optimal
($\in \mathcal{C}^0$) for `squareDiagConstraint`. -/
theorem rectTilt_mem_contNearOpt_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    rectTilt t ht ∈ contNearOpt squareDiagConstraint 0 :=
  mem_contNearOpt.mpr ⟨rectTilt_mem_contFeasible t ht,
    by rw [meanRadius_rectTilt t ht, contOptVal_squareDiag, sub_self]⟩

/-- Distinct parameters $t_1 \neq t_2 \in [0, 1]$ yield distinct convex bodies `rectTilt`. -/
theorem rectTilt_injective {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (heq : rectTilt t₁ ht₁ = rectTilt t₂ ht₂) :
    t₁ = t₂ := by
  have hsup := congrArg (fun K : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
    K.innerSupportFun (planarUnitDir (Real.pi / 4)).1) heq
  rw [innerSupportFun_rectTilt, innerSupportFun_rectTilt, planarUnitDir_zero_coord,
    planarUnitDir_one_coord, Real.cos_pi_div_four, Real.sin_pi_div_four] at hsup
  have h1 : |Real.sqrt 2 / 2 + Real.sqrt 2 / 2| = Real.sqrt 2 := by
    rw [show Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 by ring,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : |Real.sqrt 2 / 2 - Real.sqrt 2 / 2| = 0 := by simp
  rw [h1, h2, mul_zero, add_zero, mul_zero, add_zero] at hsup
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcancel := mul_right_cancel₀ hsqrt hsup
  linarith

/-- There are infinitely many optimal solutions in $\mathcal{C}^0$ for `squareDiagConstraint`. -/
theorem infinite_contNearOpt_squareDiag_zero :
    (contNearOpt squareDiagConstraint 0).Infinite := by
  have hIcc : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have : Infinite (Icc (0 : ℝ) 1) := Set.infinite_coe_iff.mpr hIcc
  exact (Set.infinite_range_of_injective fun (x y : Icc (0 : ℝ) 1) hxy ↦
    Subtype.ext (rectTilt_injective x.2 y.2 hxy)).mono
    (by rintro _ ⟨x, rfl⟩; exact rectTilt_mem_contNearOpt_zero x.1 x.2)

/-- The two diagonal segment extremes `diagSegPos` and `diagSegNeg` are distinct. -/
theorem diagSegPos_ne_diagSegNeg : diagSegPos ≠ diagSegNeg := by
  intro heq
  have h := congrArg (fun K : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
    K.innerSupportFun diagPosVec) heq
  simp only [innerSupportFun_diagSegPos, innerSupportFun_diagSegNeg,
    diagPosVec_zero, diagPosVec_one] at h
  norm_num at h

private lemma volume_convexHull_pair_neg_eq_zero {v w : EuclideanSpace ℝ (Fin 2)}
    (hlin : ∀ c : ℝ, c • v ≠ w) :
    volume (convexHull ℝ {v, -v}) = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v}
  have hsub : convexHull ℝ {v, -v} ⊆ (S : Set _) := by
    refine convexHull_min ?_ S.convex
    intro x hx
    rcases hx with h | h <;> rw [h]
    · exact Submodule.subset_span (Set.mem_singleton v)
    · exact S.neg_mem (Submodule.subset_span (Set.mem_singleton v))
  have hne : S ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : w ∈ S)
    exact hlin c hc
  exact measure_mono_null hsub (MeasureTheory.Measure.addHaar_submodule volume S hne)

/-- The first diagonal segment extreme `diagSegPos` has zero Lebesgue measure. -/
theorem volume_diagSegPos_eq_zero :
    volume (diagSegPos : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [coe_diagSegPos]
  refine volume_convexHull_pair_neg_eq_zero (w := diagNegVec) fun c hc ↦ ?_
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hc
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, diagPosVec_zero, diagPosVec_one,
    diagNegVec_zero, diagNegVec_one, mul_one] at h0 h1
  linarith

/-- The second diagonal segment extreme `diagSegNeg` has zero Lebesgue measure. -/
theorem volume_diagSegNeg_eq_zero :
    volume (diagSegNeg : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [coe_diagSegNeg]
  refine volume_convexHull_pair_neg_eq_zero (w := diagPosVec) fun c hc ↦ ?_
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hc
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, diagPosVec_zero, diagPosVec_one,
    diagNegVec_zero, diagNegVec_one, mul_one, mul_neg] at h0 h1
  linarith

private lemma mem_convexHull_pair_neg_iff {v x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexHull ℝ ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ a : ℝ, |a| ≤ 1 ∧ x = a • v := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let S : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∃ a : ℝ, |a| ≤ 1 ∧ u = a • v}
    have hconv : Convex ℝ S := by
      rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
      refine ⟨c₁ * a₁ + c₂ * a₂, ?_, ?_⟩
      · calc |c₁ * a₁ + c₂ * a₂|
            ≤ |c₁ * a₁| + |c₂ * a₂| := abs_add_le _ _
          _ = c₁ * |a₁| + c₂ * |a₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
          _ ≤ c₁ * 1 + c₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left ha₁ hc₁)
              (mul_le_mul_of_nonneg_left ha₂ hc₂)
          _ = 1 := by linarith
      · rw [smul_smul, smul_smul, ← add_smul]
    refine convexHull_min ?_ hconv hx
    intro u hu
    rcases hu with rfl | rfl
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨-1, by norm_num, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    have ha_mem := abs_le.mp ha
    have hcomb : ((1 + a) / 2) • v + ((1 - a) / 2) • (-v) = a • v := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1; ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (by linarith) (by linarith) (by ring)

/-- For every interior parameter $t \in (0, 1)$, the tilted rectangle `rectTilt t ht` contains a
positive-radius closed ball and hence has strictly positive Lebesgue measure. -/
theorem volume_rectTilt_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < volume (rectTilt t ⟨ht.1.le, ht.2.le⟩ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let r : ℝ := min (1 - t) t
  have hr : 0 < r := lt_min (sub_pos.mpr ht.2) ht.1
  let htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      (rectTilt t htIcc : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    let a : ℝ := (x 0 + x 1) / 2
    let b : ℝ := (x 0 - x 1) / 2
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_euclideanFinTwo x
    have ha_abs : |a| ≤ r := by
      have hsq : a ^ 2 ≤ r ^ 2 := by
        have h1 : (x 0 + x 1) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
          nlinarith [sq_nonneg (x 0 - x 1)]
        have h2 : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
        dsimp only [a]
        nlinarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hr.le)
    have hb_abs : |b| ≤ r := by
      have hsq : b ^ 2 ≤ r ^ 2 := by
        have h1 : (x 0 - x 1) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
          nlinarith [sq_nonneg (x 0 + x 1)]
        have h2 : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
        dsimp only [b]
        nlinarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hr.le)
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ha_div : |a / (1 - t)| ≤ 1 := by
      rw [abs_div, abs_of_pos h1t, div_le_one h1t]
      exact ha_abs.trans (min_le_left _ _)
    have hb_div : |b / t| ≤ 1 := by
      rw [abs_div, abs_of_pos ht.1, div_le_one ht.1]
      exact hb_abs.trans (min_le_right _ _)
    have hx_eq : x = (1 - t) • ((a / (1 - t)) • diagPosVec) + t • ((b / t) • diagNegVec) := by
      rw [smul_smul, mul_div_cancel₀ _ h1t.ne', smul_smul, mul_div_cancel₀ _ ht.1.ne']
      ext i; fin_cases i
      · simp [a, b, diagPosVec_zero, diagNegVec_zero]; ring
      · simp [a, b, diagPosVec_one, diagNegVec_one]; ring
    rw [rectTilt_def t htIcc, ConvexBody.coe_add, ConvexBody.coe_smul,
      ConvexBody.coe_smul, hx_eq]
    refine Set.add_mem_add (Set.smul_mem_smul_set ?_) (Set.smul_mem_smul_set ?_)
    · rw [coe_diagSegPos]; exact mem_convexHull_pair_neg_iff.mpr ⟨_, ha_div, rfl⟩
    · rw [coe_diagSegNeg]; exact mem_convexHull_pair_neg_iff.mpr ⟨_, hb_div, rfl⟩
  have hvol_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  exact hvol_pos.trans_le (measure_mono hball_sub)

/-- At `t = 0`, `rectTilt` equals `diagSegPos`. -/
@[simp, grind =]
theorem rectTilt_zero_eq_diagSegPos : rectTilt 0 ⟨le_rfl, zero_le_one⟩ = diagSegPos :=
  convexBody_eq_of_forall_innerSupportFun_eq fun _ ↦ by
    rw [innerSupportFun_rectTilt 0 ⟨le_rfl, zero_le_one⟩, innerSupportFun_diagSegPos]
    simp

/-- At `t = 1`, `rectTilt` equals `diagSegNeg`. -/
@[simp, grind =]
theorem rectTilt_one_eq_diagSegNeg : rectTilt 1 ⟨zero_le_one, le_rfl⟩ = diagSegNeg :=
  convexBody_eq_of_forall_innerSupportFun_eq fun _ ↦ by
    rw [innerSupportFun_rectTilt 1 ⟨zero_le_one, le_rfl⟩, innerSupportFun_diagSegNeg]
    simp

private lemma eq_zero_of_continuous_nonneg_integral_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ f θ)
    (hint : ∫ θ in (0 : ℝ)..Real.pi / 2, f θ = 0)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) (Real.pi / 2)) : f θ₀ = 0 := by
  by_contra hne
  have hpos : 0 < f θ₀ := lt_of_le_of_ne (hnn θ₀ hθ₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hf θ₀ (f θ₀ / 2) (half_pos hpos)
  let c : ℝ := max 0 (θ₀ - δ / 2)
  let d : ℝ := min (Real.pi / 2) (θ₀ + δ / 2)
  have hc_nonneg : 0 ≤ c := le_max_left _ _
  have hd_le : d ≤ Real.pi / 2 := min_le_left _ _
  have hcd : c < d := by
    refine lt_min (max_lt (by positivity : 0 < Real.pi / 2) (by linarith [hθ₀.2]))
      (max_lt (by linarith [hθ₀.1]) (by linarith))
  have hsub_int : (d - c) * (f θ₀ / 2) ≤ ∫ θ in c..d, f θ := by
    have hlb : ∀ θ ∈ Icc c d, f θ₀ / 2 ≤ f θ := fun θ hθ ↦ by
      have hdist : dist θ θ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hc1 : θ₀ - δ / 2 ≤ c := le_max_right _ _
        have hd1 : d ≤ θ₀ + δ / 2 := min_le_right _ _
        constructor <;> linarith [hθ.1, hθ.2]
      have hdiff := hδ θ hdist
      rw [Real.dist_eq] at hdiff
      linarith [(abs_lt.mp hdiff).1]
    calc (d - c) * (f θ₀ / 2) = (d - c) • (f θ₀ / 2) := (smul_eq_mul _ _).symm
      _ = ∫ _ in c..d, f θ₀ / 2 := (intervalIntegral.integral_const (f θ₀ / 2)).symm
      _ ≤ ∫ θ in c..d, f θ := intervalIntegral.integral_mono_on hcd.le
            (intervalIntegrable_const : IntervalIntegrable _ volume c d)
            (hf.intervalIntegrable _ _) hlb
  have hc_int : 0 ≤ ∫ θ in (0 : ℝ)..c, f θ :=
    intervalIntegral.integral_nonneg hc_nonneg fun θ hθ ↦
      hnn θ ⟨hθ.1, hθ.2.trans (hcd.le.trans hd_le)⟩
  have hd_int : 0 ≤ ∫ θ in d..Real.pi / 2, f θ :=
    intervalIntegral.integral_nonneg hd_le fun θ hθ ↦
      hnn θ ⟨(hc_nonneg.trans hcd.le).trans hθ.1, hθ.2⟩
  have hsplit1 : ∫ θ in (0 : ℝ)..Real.pi / 2, f θ =
      (∫ θ in (0 : ℝ)..c, f θ) + ∫ θ in c..Real.pi / 2, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ θ in c..Real.pi / 2, f θ =
      (∫ θ in c..d, f θ) + ∫ θ in d..Real.pi / 2, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hpos_rhs : 0 < (d - c) * (f θ₀ / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hpos)
  linarith

/-- Every continuously optimal contour $K \in \mathcal{C}^0$ for `squareDiagConstraint` belongs to
the 1-parameter family `rectTilt t ht` ($t \in [0, 1]$). -/
theorem exists_rectTilt_eq_of_mem_contNearOpt_squareDiag_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK_opt : K ∈ contNearOpt squareDiagConstraint 0) :
    ∃ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), K = rectTilt t ht := by
  obtain ⟨hK, hK_val⟩ := mem_contNearOpt.mp hK_opt
  have hmean : K.meanRadius = 2 * Real.sqrt 2 / Real.pi := by
    have hle := meanRadius_ge_of_mem_contFeasible_squareDiag hK
    rw [contOptVal_squareDiag] at hK_val
    linarith
  obtain ⟨p_pos, p_neg, q_pos, q_neg, hp_pos_mem, hp_neg_mem, hq_pos_mem, hq_neg_mem,
    hp_pos_eq, hp_neg_eq, hq_pos_eq, hq_neg_eq,
    hp_pos_0_ge, hp_neg_0_ge, hq_pos_1_ge, hq_neg_1_ge⟩ :=
    exists_cardinal_witnesses_squareDiag hK
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hw_cont := continuous_diagWidth K
  have hw_pi := diagWidth_periodic_pi K
  have hhalf_int :
      ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) = 4 * Real.sqrt 2 := by
    have hmw := two_mul_meanRadius_eq_diagWidth_integral K
    rw [hmean] at hmw
    have hmul := congrArg (Real.pi * ·) hmw
    have hcancel : Real.pi * (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi / 2,
        (diagWidth K θ + diagWidth K (-θ))) =
        ∫ θ in (0 : ℝ)..Real.pi / 2, (diagWidth K θ + diagWidth K (-θ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have hsimp : Real.pi * (2 * (2 * Real.sqrt 2 / Real.pi)) = 4 * Real.sqrt 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith only [hmul, hcancel, hsimp]
  let gap : ℝ → ℝ :=
    fun θ ↦ (diagWidth K θ + diagWidth K (-θ)) - 4 * max (Real.cos θ) (Real.sin θ)
  have hgap_cont : Continuous gap :=
    (hw_cont.add (hw_cont.comp continuous_neg)).sub
      ((continuous_const_mul 4).comp (Real.continuous_cos.max Real.continuous_sin))
  have hgap_zero_int : ∫ θ in (0 : ℝ)..Real.pi / 2, gap θ = 0 := by
    have h1 : IntervalIntegrable (fun θ ↦ diagWidth K θ + diagWidth K (-θ)) volume
        0 (Real.pi / 2) :=
      (hw_cont.add (hw_cont.comp continuous_neg)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ ↦ 4 * max (Real.cos θ) (Real.sin θ)) volume
        0 (Real.pi / 2) :=
      (continuous_const.mul (Real.continuous_cos.max Real.continuous_sin)).intervalIntegrable _ _
    dsimp only [gap]
    rw [intervalIntegral.integral_sub h1 h2, hhalf_int, intervalIntegral.integral_const_mul,
      integral_max_cos_sin_zero_pi_div_two, sub_self]
  have hgap_eq : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      diagWidth K θ + diagWidth K (-θ) = 4 * max (Real.cos θ) (Real.sin θ) := fun θ hθ ↦ by
    have hz := eq_zero_of_continuous_nonneg_integral_zero hgap_cont
      (fun φ hφ ↦ sub_nonneg.mpr (diagWidth_add_neg_ge_of_witnesses hp_pos_mem hp_neg_mem
        hq_pos_mem hq_neg_mem hp_pos_0_ge hp_neg_0_ge hq_pos_1_ge hq_neg_1_ge hφ))
      hgap_zero_int hθ
    dsimp only [gap] at hz
    linarith
  have hw0 : diagWidth K 0 = 2 := by
    have h0 := hgap_eq 0 ⟨le_rfl, (by positivity : (0 : ℝ) ≤ Real.pi / 2)⟩
    rw [neg_zero, Real.cos_zero, Real.sin_zero, max_eq_left zero_le_one] at h0
    linarith
  have hwp2 : diagWidth K (Real.pi / 2) = 2 := by
    have hp2 := hgap_eq (Real.pi / 2) ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 2), le_rfl⟩
    have hper_half : diagWidth K (-(Real.pi / 2)) = diagWidth K (Real.pi / 2) := by
      have h := hw_pi (-(Real.pi / 2))
      rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h
      exact h.symm
    rw [hper_half, Real.cos_pi_div_two, Real.sin_pi_div_two, max_eq_right zero_le_one] at hp2
    linarith
  have hdir0 : (planarUnitDir 0).1 = e0 := by
    ext k; fin_cases k <;> simp [e0, EuclideanSpace.single]
  have hdirp2 : (planarUnitDir (Real.pi / 2)).1 = e1 := by
    ext k
    fin_cases k <;> simp [e1, EuclideanSpace.single, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hadd0 : K.innerSupportFun e0 + K.innerSupportFun (-e0) = 2 := by
    simpa [diagWidth, hdir0] using hw0
  have hadd1 : K.innerSupportFun e1 + K.innerSupportFun (-e1) = 2 := by
    simpa [diagWidth, hdirp2] using hwp2
  have hp_pos_0 : p_pos 0 = 1 := by
    linarith only [hadd0, hp_pos_eq, hp_neg_eq, hp_pos_0_ge, hp_neg_0_ge]
  have hp_neg_0 : p_neg 0 = -1 := by
    linarith only [hadd0, hp_pos_eq, hp_neg_eq, hp_pos_0_ge, hp_neg_0_ge]
  have hq_pos_1 : q_pos 1 = 1 := by
    linarith only [hadd1, hq_pos_eq, hq_neg_eq, hq_pos_1_ge, hq_neg_1_ge]
  have hq_neg_1 : q_neg 1 = -1 := by
    linarith only [hadd1, hq_pos_eq, hq_neg_eq, hq_pos_1_ge, hq_neg_1_ge]
  have hp_pos_1_abs : |p_pos 1| ≤ 1 := by
    have he1_eq : K.innerSupportFun e1 = 1 := by
      linarith only [hadd1, hq_pos_eq, hq_pos_1_ge, hq_neg_eq, hq_neg_1_ge]
    have hne1_eq : K.innerSupportFun (-e1) = 1 := by linarith only [hadd1, he1_eq]
    have h1 : p_pos 1 ≤ 1 := by
      simpa [e1, EuclideanSpace.inner_single_right] using
        (K.inner_le_innerSupportFun e1 hp_pos_mem).trans_eq he1_eq
    have h2 : -p_pos 1 ≤ 1 := by
      simpa [e1, inner_neg_right, EuclideanSpace.inner_single_right] using
        (K.inner_le_innerSupportFun (-e1) hp_pos_mem).trans_eq hne1_eq
    exact abs_le.mpr ⟨by linarith only [h2], h1⟩
  have hpi4 : diagWidth K (Real.pi / 4) + diagWidth K (-(Real.pi / 4)) = 2 * Real.sqrt 2 := by
    have h := hgap_eq (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, max_self] at h
    linarith
  let uPlus := (planarUnitDir (Real.pi / 4)).1
  let uMinus := (planarUnitDir (-(Real.pi / 4))).1
  have huPlus_coord : uPlus 0 = Real.sqrt 2 / 2 ∧ uPlus 1 = Real.sqrt 2 / 2 :=
    ⟨Real.cos_pi_div_four, Real.sin_pi_div_four⟩
  have huMinus_coord : uMinus 0 = Real.sqrt 2 / 2 ∧ uMinus 1 = -(Real.sqrt 2 / 2) :=
    ⟨by simp [uMinus, Real.cos_pi_div_four], by simp [uMinus, Real.sin_pi_div_four]⟩
  have hp1 : (Real.sqrt 2 / 2) * (1 + p_pos 1) ≤ K.innerSupportFun uPlus := by
    have h := K.inner_le_innerSupportFun uPlus hp_pos_mem
    rw [inner_euclideanFinTwo, hp_pos_0, huPlus_coord.1, huPlus_coord.2] at h; linarith only [h]
  have hp2 : (Real.sqrt 2 / 2) * (1 - p_neg 1) ≤ K.innerSupportFun (-uPlus) := by
    have h := K.inner_le_innerSupportFun (-uPlus) hp_neg_mem
    rw [inner_neg_right, inner_euclideanFinTwo, hp_neg_0, huPlus_coord.1, huPlus_coord.2] at h
    linarith only [h]
  have hp3 : (Real.sqrt 2 / 2) * (1 - p_pos 1) ≤ K.innerSupportFun uMinus := by
    have h := K.inner_le_innerSupportFun uMinus hp_pos_mem
    rw [inner_euclideanFinTwo, hp_pos_0, huMinus_coord.1, huMinus_coord.2] at h; linarith only [h]
  have hp4 : (Real.sqrt 2 / 2) * (1 + p_neg 1) ≤ K.innerSupportFun (-uMinus) := by
    have h := K.inner_le_innerSupportFun (-uMinus) hp_neg_mem
    rw [inner_neg_right, inner_euclideanFinTwo, hp_neg_0, huMinus_coord.1, huMinus_coord.2] at h
    linarith only [h]
  have hq1 : (Real.sqrt 2 / 2) * (q_pos 0 + 1) ≤ K.innerSupportFun uPlus := by
    have h := K.inner_le_innerSupportFun uPlus hq_pos_mem
    rw [inner_euclideanFinTwo, hq_pos_1, huPlus_coord.1, huPlus_coord.2] at h; linarith only [h]
  have hq2 : (Real.sqrt 2 / 2) * (1 - q_neg 0) ≤ K.innerSupportFun (-uPlus) := by
    have h := K.inner_le_innerSupportFun (-uPlus) hq_neg_mem
    rw [inner_neg_right, inner_euclideanFinTwo, hq_neg_1, huPlus_coord.1, huPlus_coord.2] at h
    linarith only [h]
  have hq3 : (Real.sqrt 2 / 2) * (q_neg 0 + 1) ≤ K.innerSupportFun uMinus := by
    have h := K.inner_le_innerSupportFun uMinus hq_neg_mem
    rw [inner_euclideanFinTwo, hq_neg_1, huMinus_coord.1, huMinus_coord.2] at h; linarith only [h]
  have hq4 : (Real.sqrt 2 / 2) * (1 - q_pos 0) ≤ K.innerSupportFun (-uMinus) := by
    have h := K.inner_le_innerSupportFun (-uMinus) hq_pos_mem
    rw [inner_neg_right, inner_euclideanFinTwo, hq_pos_1, huMinus_coord.1, huMinus_coord.2] at h
    linarith only [h]
  have hw_sum : K.innerSupportFun uPlus + K.innerSupportFun (-uPlus) +
      K.innerSupportFun uMinus + K.innerSupportFun (-uMinus) = 2 * Real.sqrt 2 := by
    dsimp only [diagWidth, uPlus, uMinus] at hpi4 ⊢; linarith only [hpi4]
  have hp_sum : (Real.sqrt 2 / 2) * (1 + p_pos 1) + (Real.sqrt 2 / 2) * (1 - p_neg 1) +
      (Real.sqrt 2 / 2) * (1 - p_pos 1) + (Real.sqrt 2 / 2) * (1 + p_neg 1) =
      2 * Real.sqrt 2 := by ring
  have hq_sum : (Real.sqrt 2 / 2) * (q_pos 0 + 1) + (Real.sqrt 2 / 2) * (1 - q_neg 0) +
      (Real.sqrt 2 / 2) * (q_neg 0 + 1) + (Real.sqrt 2 / 2) * (1 - q_pos 0) =
      2 * Real.sqrt 2 := by ring
  have hsqrt2_half_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hp1_eq : K.innerSupportFun uPlus = (Real.sqrt 2 / 2) * (1 + p_pos 1) := by
    linarith only [hp1, hp2, hp3, hp4, hw_sum, hp_sum]
  have hp2_eq : K.innerSupportFun (-uPlus) = (Real.sqrt 2 / 2) * (1 - p_neg 1) := by
    linarith only [hp1, hp2, hp3, hp4, hw_sum, hp_sum]
  have hp3_eq : K.innerSupportFun uMinus = (Real.sqrt 2 / 2) * (1 - p_pos 1) := by
    linarith only [hp1, hp2, hp3, hp4, hw_sum, hp_sum]
  have hp4_eq : K.innerSupportFun (-uMinus) = (Real.sqrt 2 / 2) * (1 + p_neg 1) := by
    linarith only [hp1, hp2, hp3, hp4, hw_sum, hp_sum]
  have hq1_eq : K.innerSupportFun uPlus = (Real.sqrt 2 / 2) * (q_pos 0 + 1) := by
    linarith only [hq1, hq2, hq3, hq4, hw_sum, hq_sum]
  have hq2_eq : K.innerSupportFun (-uPlus) = (Real.sqrt 2 / 2) * (1 - q_neg 0) := by
    linarith only [hq1, hq2, hq3, hq4, hw_sum, hq_sum]
  have hq3_eq : K.innerSupportFun uMinus = (Real.sqrt 2 / 2) * (q_neg 0 + 1) := by
    linarith only [hq1, hq2, hq3, hq4, hw_sum, hq_sum]
  let s : ℝ := p_pos 1
  have hs_abs : |s| ≤ 1 := hp_pos_1_abs
  have hs_qpos : q_pos 0 = s := by
    have h := mul_left_cancel₀ hsqrt2_half_pos.ne' (hp1_eq.symm.trans hq1_eq); linarith only [h]
  have hs_qneg : q_neg 0 = -s := by
    have h := mul_left_cancel₀ hsqrt2_half_pos.ne' (hp3_eq.symm.trans hq3_eq); linarith only [h]
  have hs_pneg : p_neg 1 = -s := by
    have h := mul_left_cancel₀ hsqrt2_half_pos.ne' (hp2_eq.symm.trans hq2_eq)
    linarith only [h, hs_qneg]
  let t : ℝ := (1 - s) / 2
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have hsm := abs_le.mp hs_abs; dsimp only [t]
    exact ⟨by linarith only [hsm.2], by linarith only [hsm.1]⟩
  refine ⟨t, ht, ?_⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxuP : x 0 + x 1 ≤ 1 + s := (mul_le_mul_iff_right₀ hsqrt2_half_pos).mp (by
      have h := (K.inner_le_innerSupportFun uPlus hx).trans_eq hp1_eq
      rw [inner_euclideanFinTwo, huPlus_coord.1, huPlus_coord.2] at h; dsimp only [s]; linarith)
    have hxuPn : -(x 0 + x 1) ≤ 1 + s := (mul_le_mul_iff_right₀ hsqrt2_half_pos).mp (by
      have h := (K.inner_le_innerSupportFun (-uPlus) hx).trans_eq hp2_eq
      rw [inner_neg_right, inner_euclideanFinTwo, huPlus_coord.1, huPlus_coord.2, hs_pneg] at h
      linarith only [h])
    have hxuM : x 0 - x 1 ≤ 1 - s := (mul_le_mul_iff_right₀ hsqrt2_half_pos).mp (by
      have h := (K.inner_le_innerSupportFun uMinus hx).trans_eq hp3_eq
      rw [inner_euclideanFinTwo, huMinus_coord.1, huMinus_coord.2] at h; dsimp only [s]; linarith)
    have hxuMn : -(x 0 - x 1) ≤ 1 - s := (mul_le_mul_iff_right₀ hsqrt2_half_pos).mp (by
      have h := (K.inner_le_innerSupportFun (-uMinus) hx).trans_eq hp4_eq
      rw [inner_neg_right, inner_euclideanFinTwo, huMinus_coord.1, huMinus_coord.2, hs_pneg] at h
      linarith only [h])
    have hx_sum_abs : |x 0 + x 1| ≤ 2 * (1 - t) := by
      rw [abs_le]; dsimp only [t]; exact ⟨by linarith only [hxuPn], by linarith only [hxuP]⟩
    have hx_sub_abs : |x 0 - x 1| ≤ 2 * t := by
      rw [abs_le]; dsimp only [t]; exact ⟨by linarith only [hxuMn], by linarith only [hxuM]⟩
    change x ∈ (rectTilt t ht : Set (EuclideanSpace ℝ (Fin 2)))
    rw [coe_eq_iInter_halfspaceLe (rectTilt t ht), Set.mem_iInter]
    intro u
    rw [mem_halfspaceLe, real_inner_comm, innerSupportFun_rectTilt, inner_euclideanFinTwo]
    calc x 0 * u.1 0 + x 1 * u.1 1
        = ((x 0 + x 1) * (u.1 0 + u.1 1) + (x 0 - x 1) * (u.1 0 - u.1 1)) / 2 := by ring
      _ ≤ (|x 0 + x 1| * |u.1 0 + u.1 1| + |x 0 - x 1| * |u.1 0 - u.1 1|) / 2 := by
          have h1 := le_abs_self ((x 0 + x 1) * (u.1 0 + u.1 1))
          have h2 := le_abs_self ((x 0 - x 1) * (u.1 0 - u.1 1))
          rw [abs_mul] at h1 h2; linarith only [h1, h2]
      _ ≤ ((2 * (1 - t)) * |u.1 0 + u.1 1| + (2 * t) * |u.1 0 - u.1 1|) / 2 := by gcongr
      _ = (1 - t) * |u.1 0 + u.1 1| + t * |u.1 0 - u.1 1| := by ring
  · rw [rectTilt_def t ht, ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul] at hx
    rcases hx with ⟨_, ⟨va, hva, rfl⟩, _, ⟨vb, hvb, rfl⟩, rfl⟩
    rw [coe_diagSegPos] at hva; rw [coe_diagSegNeg] at hvb
    obtain ⟨a, ha, rfl⟩ := mem_convexHull_pair_neg_iff.mp hva
    obtain ⟨b, hb, rfl⟩ := mem_convexHull_pair_neg_iff.mp hvb
    have ha_mem := abs_le.mp ha; have hb_mem := abs_le.mp hb
    let z₁ := ((1 + b) / 2) • p_pos + ((1 - b) / 2) • q_pos
    let z₂ := ((1 + b) / 2) • q_neg + ((1 - b) / 2) • p_neg
    have hz₁ : z₁ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      K.convex hp_pos_mem hq_pos_mem (by linarith) (by linarith) (by ring)
    have hz₂ : z₂ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      K.convex hq_neg_mem hp_neg_mem (by linarith) (by linarith) (by ring)
    have hz : ((1 + a) / 2) • z₁ + ((1 - a) / 2) • z₂ ∈
        (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      K.convex hz₁ hz₂ (by linarith) (by linarith) (by ring)
    have hcomb_eq : ((1 + a) / 2) • z₁ + ((1 - a) / 2) • z₂ =
        (1 - t) • (a • diagPosVec) + t • (b • diagNegVec) := by
      ext k; fin_cases k
      · change ((1 + a) / 2) * (((1 + b) / 2) * p_pos 0 + ((1 - b) / 2) * q_pos 0) +
            ((1 - a) / 2) * (((1 + b) / 2) * q_neg 0 + ((1 - b) / 2) * p_neg 0) =
          (1 - t) * (a * diagPosVec 0) + t * (b * diagNegVec 0)
        rw [hp_pos_0, hs_qpos, hs_qneg, hp_neg_0, diagPosVec_zero, diagNegVec_zero]
        dsimp only [t]; ring
      · change ((1 + a) / 2) * (((1 + b) / 2) * p_pos 1 + ((1 - b) / 2) * q_pos 1) +
            ((1 - a) / 2) * (((1 + b) / 2) * q_neg 1 + ((1 - b) / 2) * p_neg 1) =
          (1 - t) * (a * diagPosVec 1) + t * (b * diagNegVec 1)
        rw [hq_pos_1, hs_pneg, hq_neg_1, diagPosVec_one, diagNegVec_one]
        dsimp only [s, t]; ring
    change (1 - t) • (a • diagPosVec) + t • (b • diagNegVec) ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))
    rw [← hcomb_eq]; exact hz

/-- Exact characterization of the continuous optimal set $\mathcal{C}^0$ for `squareDiagConstraint`:
it consists precisely of the 1-parameter family of tilted rectangles `rectTilt t ht`
($t \in [0, 1]$). -/
theorem contNearOpt_squareDiag_zero_eq_range_rectTilt :
    contNearOpt squareDiagConstraint 0 = Set.range (fun t : Icc (0 : ℝ) 1 ↦ rectTilt t.1 t.2) := by
  ext K
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := exists_rectTilt_eq_of_mem_contNearOpt_squareDiag_zero hK
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact rectTilt_mem_contNearOpt_zero t.1 t.2

/-- **Uniqueness of the two zero-area optimal contours (Example 5.2)**: among all continuously
optimal contours `K ∈ contNearOpt squareDiagConstraint 0`, the only contours with zero planar
area (`volume (K : Set _) = 0`) are the two diagonal line segments `diagSegPos` and `diagSegNeg`.
-/
theorem eq_diagSegPos_or_diagSegNeg_of_mem_contNearOpt_squareDiag_volume_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ contNearOpt squareDiagConstraint 0)
    (hvol : volume (K : Set (EuclideanSpace ℝ (Fin 2))) = 0) :
    K = diagSegPos ∨ K = diagSegNeg := by
  obtain ⟨t, ht, rfl⟩ := exists_rectTilt_eq_of_mem_contNearOpt_squareDiag_zero hK
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl rectTilt_zero_eq_diagSegPos
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inr rectTilt_one_eq_diagSegNeg
    · exact absurd hvol (volume_rectTilt_pos_of_mem_Ioo ⟨ht0, ht1⟩).ne'

/-- For `squareDiagConstraint`, the naive method collapses to the singleton `{(0, 0)}`, which
is NOT continuously feasible. -/
theorem naiveContour_squareDiag :
    naiveContour squareDiagConstraint = {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      (0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) ∉ contFeasible squareDiagConstraint := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [mem_naiveContour, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx u ↦ by simp [hx, squareDiagConstraint_apply]⟩
    let s : ℝ := 1 / Real.sqrt 2
    have hdiag : ∀ a b : ℝ, (a = s ∨ a = -s) → (b = s ∨ b = -s) → a * x 0 + b * x 1 ≤ 0 := by
      intro a b ha hb
      have hmem : WithLp.toLp 2 ![a, b] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
          rw [norm_sq_euclideanFinTwo]
          have ha2 : a ^ 2 = 1 / 2 := by rcases ha with rfl | rfl <;> simp [s]
          have hb2 : b ^ 2 = 1 / 2 := by rcases hb with rfl | rfl <;> simp [s]
          change a ^ 2 + b ^ 2 = 1; linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 (![a, b] : Fin 2 → ℝ))]
      have hxb := hx ⟨WithLp.toLp 2 ![a, b], hmem⟩
      rw [squareDiagConstraint_cardinal.2 a b ha hb, inner_euclideanFinTwo] at hxb
      simpa using hxb
    have hpp := hdiag s s (Or.inl rfl) (Or.inl rfl)
    have hmm := hdiag (-s) (-s) (Or.inr rfl) (Or.inr rfl)
    have hpm := hdiag s (-s) (Or.inl rfl) (Or.inr rfl)
    have hmp := hdiag (-s) s (Or.inr rfl) (Or.inl rfl)
    have hs0 : 0 < s := by positivity
    have hx_sum : x 0 + x 1 = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) (by linarith) : s * (x 0 + x 1) = 0)).resolve_left
        hs0.ne'
    have hx_sub : x 0 - x 1 = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) (by linarith) : s * (x 0 - x 1) = 0)).resolve_left
        hs0.ne'
    ext i; fin_cases i <;> [change x 0 = 0; change x 1 = 0] <;> linarith
  · intro h0
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
    have h1 := h0 e₀
    have he₀ : squareDiagConstraint e₀ = 1 := by simp [e₀]
    rw [he₀, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero] at h1
    norm_num at h1

end SquareExample

end Papers.arxiv_2308_01753

end
