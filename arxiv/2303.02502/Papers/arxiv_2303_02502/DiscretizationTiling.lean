module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.AsymptoticExpansion
public import Papers.arxiv_2303_02502.ParabolicScheme

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quadrature Decompositions, Cube Tiling, and Ball-Shell Estimates

Near-origin and exterior quadrature decompositions and error bounds for the two uniform-grid
discretizations `discreteFracPLapInt` and `discreteFracPLapMid` of the fractional `p`-Laplacian
on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `tilingBall`, `symmBallIntegral`, `tilingBallIntegral`, `discreteBallSum`,
  `tailIntegral`, `tilingTailIntegral`, `discreteTailSumInt`, `discreteTailSumMid`:
  near-origin and exterior quadrature functionals and discrete sums.
* `asympExpFracPLap_eq_symmBallIntegral_add_tailIntegral`,
  `negDiscreteFracPLapInt_eq_discreteBallSum_add_discreteTailSumInt`,
  `negDiscreteFracPLapMid_eq_discreteBallSum_add_discreteTailSumMid`,
  `abs_discreteFracPLapInt_sub_fracPLaplacianPV_le`,
  `abs_discreteFracPLapMid_sub_fracPLaplacianPV_le`: operator bridge and splitting identities.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Subsection 2.2 (lines 481–490), Lemma 4.1 (lines 1172–1183), and Lemma 4.3 (lines 1259–1266).

## Formalization notes

* Standing regularity `φ ∈ C_b^4(B_R(x₀)) ∩ L^∞(ℝ^d)` alone does not yield the global `O(h)` /
  `O(h^{p-1})` tail quadrature rate in Lemma 4.2 without global Lipschitz regularity outside
  `B_R(x₀)`, and in the subquadratic range `1 < p < 2` the `O(r^{p+d-1} h)` shell rate in
  Lemma 4.1 requires non-vanishing gradient (`0 < gradInfNorm`). Both counterexamples,
  repaired sharp estimates, and a continuous-only `o_h(1)` exterior bound are proved here.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Quadrature Definitions and Exact Operator Bridges -/

section QuadratureDefs

variable {d : ℕ}

/-- Union `\tilde{B}_r = ⋃ α ∈ gridBallFinset h r, gridCube h α` of half-open grid cubes whose
centers lie inside `Metric.ball 0 r`. -/
def tilingBall (h r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ α ∈ gridBallFinset (d := d) h r, gridCube h α

theorem tilingBall_def (h r : ℝ) :
    tilingBall (d := d) h r = ⋃ α ∈ gridBallFinset (d := d) h r, gridCube h α := by rfl

@[simp, grind =]
theorem mem_tilingBall_iff {h r : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ tilingBall (d := d) h r ↔ ∃ α ∈ gridBallFinset (d := d) h r, y ∈ gridCube h α := by
  simp [tilingBall_def]

/-- `tilingBall h r` is Borel measurable for all `h, r : ℝ`. -/
theorem measurableSet_tilingBall (h r : ℝ) : MeasurableSet (tilingBall (d := d) h r) := by
  rw [tilingBall_def]
  exact Finset.measurableSet_biUnion _ fun α _ ↦ measurableSet_gridCube h α

/-- Symmetrized local ball integral `A_r(x)` on `Metric.ball 0 r`. -/
def symmBallIntegral (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∫ y in Metric.ball 0 r,
    (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x))

theorem symmBallIntegral_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    symmBallIntegral p φ r x =
      (1 / 2) * ∫ y in Metric.ball 0 r,
        (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) := by rfl

/-- Symmetrized cube-tiling integral `\tilde{A}_r(x)` on `tilingBall h r`. -/
def tilingBallIntegral (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∫ y in tilingBall h r,
    (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x))

theorem tilingBallIntegral_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tilingBallIntegral p φ h r x =
      (1 / 2) * ∫ y in tilingBall h r,
        (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) := by rfl

/-- Discrete local quadrature sum `\tilde{A}_r^h(x)` over `gridBallFinset h r`. -/
def discreteBallSum (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h ^ d * ∑ α ∈ gridBallFinset h r, pLaplaceVec p (φ (x + gridPoint h α) - φ x)

theorem discreteBallSum_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteBallSum p φ h r x =
      h ^ d * ∑ α ∈ gridBallFinset h r, pLaplaceVec p (φ (x + gridPoint h α) - φ x) := by rfl

/-- Continuous exterior tail integral `T_r^s(x)` on `(Metric.ball 0 r)ᶜ`. -/
def tailIntegral (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in (Metric.ball 0 r)ᶜ,
    pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)

theorem tailIntegral_def (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tailIntegral s p φ r x =
      ∫ y in (Metric.ball 0 r)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p) := by rfl

/-- Symmetrized cube-tiling exterior integral `\tilde{T}_r^s(x)` on `(tilingBall h r)ᶜ`. -/
def tilingTailIntegral (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∫ y in (tilingBall h r)ᶜ,
    (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
      ‖y‖ ^ ((d : ℝ) + s * p)

theorem tilingTailIntegral_def (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tilingTailIntegral s p φ h r x =
      (1 / 2) * ∫ y in (tilingBall h r)ᶜ,
        (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
          ‖y‖ ^ ((d : ℝ) + s * p) := by rfl

/-- Cell-integrated discrete exterior tail sum `\tilde{T}_{r,1}^{s,h}(x)` using `tailWeightInt`. -/
def discreteTailSumInt (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
    pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1

theorem discreteTailSumInt_def (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteTailSumInt s p φ h r x =
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1 := by rfl

/-- Midpoint discrete exterior tail sum `\tilde{T}_{r,2}^{s,h}(x)` using `tailWeightMid`. -/
def discreteTailSumMid (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
    pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1

theorem discreteTailSumMid_def (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteTailSumMid s p φ h r x =
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1 := by rfl

/-- Decomposition of `asympExpFracPLap` into `symmBallIntegral` and `tailIntegral` whenever the
local `pLaplaceVec` difference is integrable on `Metric.ball 0 r`. -/
theorem asympExpFracPLap_eq_symmBallIntegral_add_tailIntegral
    {s p r : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball 0 r) volume) :
    asympExpFracPLap s p φ r x =
      ((p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p))) * symmBallIntegral p φ r x +
        tailIntegral s p φ r x := by
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
    ext y; simp
  have hint_neg : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x - y) - φ x))
      (Metric.ball 0 r) volume := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg _).measurableEmbedding).mpr
      hint
    rw [hpre] at h1
    exact h1.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet
  have heq_neg : ∫ y in Metric.ball 0 r, pLaplaceVec p (φ (x + y) - φ x) =
      ∫ y in Metric.ball 0 r, pLaplaceVec p (φ (x - y) - φ x) := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
      (fun y ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball 0 r)
    rw [hpre] at h1
    simpa [sub_eq_add_neg] using h1.symm
  have hball : ∫ y in Metric.ball 0 r, pLaplaceVec p (φ (x + y) - φ x) =
      symmBallIntegral p φ r x := by
    rw [symmBallIntegral_def, integral_add hint hint_neg, ← heq_neg]; ring
  rw [asympExpFracPLap_def, finrank_euclideanSpace_fin, hball, tailIntegral_def]

private lemma tsum_subtype_gridPoint_mem_ball_eq {h r : ℝ} (hh : 0 < h)
    (g : (Fin d → ℤ) → ℝ) :
    (∑' α : {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 r}, g α.1) =
      ∑ α ∈ gridBallFinset h r, g α := by
  classical
  have hfin : Finite {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 r} :=
    (finite_gridPoint_mem_ball hh r).to_subtype
  let _ : Fintype {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 r} := Fintype.ofFinite _
  rw [tsum_fintype]
  refine Finset.sum_bij (fun α _ ↦ α.1) (fun α _ ↦ (mem_gridBallFinset_iff hh).mpr α.2)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun α hα ↦ ⟨⟨α, (mem_gridBallFinset_iff hh).mp hα⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact decomposition of `negDiscreteFracPLapInt` into `discreteBallSum` and
`discreteTailSumInt` for `0 < h`. -/
theorem negDiscreteFracPLapInt_eq_discreteBallSum_add_discreteTailSumInt
    (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    negDiscreteFracPLapInt s p h r φ x =
      ((p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p))) * discreteBallSum p φ h r x +
        discreteTailSumInt s p φ h r x := by
  rw [negDiscreteFracPLapInt_def,
    tsum_subtype_gridPoint_mem_ball_eq hh (fun α ↦ pLaplaceVec p (φ (x + gridPoint h α) - φ x)),
    discreteBallSum_def, discreteTailSumInt_def]
  congr 1; rw [div_mul_div_comm]; ring

/-- Exact decomposition of `negDiscreteFracPLapMid` into `discreteBallSum` and
`discreteTailSumMid` for `0 < h`. -/
theorem negDiscreteFracPLapMid_eq_discreteBallSum_add_discreteTailSumMid
    (s p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    negDiscreteFracPLapMid s p h r φ x =
      ((p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p))) * discreteBallSum p φ h r x +
        discreteTailSumMid s p φ h r x := by
  rw [negDiscreteFracPLapMid_def,
    tsum_subtype_gridPoint_mem_ball_eq hh (fun α ↦ pLaplaceVec p (φ (x + gridPoint h α) - φ x)),
    discreteBallSum_def, discreteTailSumMid_def]
  congr 1; rw [div_mul_div_comm]; ring

private theorem abs_negOp_sub_negPV_le_of_eq {c A At Ah T Tt Th PV E_a : ℝ} (hc : 0 ≤ c)
    (hE : E_a = c * A + T) :
    |-(c * Ah + Th) - -PV| ≤ c * (|A - At| + |At - Ah|) + |T - Tt| + |Tt - Th| + |PV - E_a| := by
  rw [show -(c * Ah + Th) - -PV = (PV - E_a) - ((c * Ah + Th) - E_a) by ring]
  refine (abs_sub _ _).trans ?_
  have hq : |(c * Ah + Th) - E_a| ≤ c * (|A - At| + |At - Ah|) + |T - Tt| + |Tt - Th| := by
    rw [hE, show c * Ah + Th - (c * A + T) = -((c * ((A - At) + (At - Ah)) + (T - Tt)) + (Tt - Th))
      by ring, abs_neg]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_of_nonneg hc]; gcongr; exact abs_add_le _ _
  linarith

/-- Five-term triangle-inequality splitting of
`|discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x|` into four quadrature errors and
the asymptotic expansion error. -/
theorem abs_discreteFracPLapInt_sub_fracPLaplacianPV_le
    {s p h r : ℝ} (hs₁ : s < 1) (hp : 0 < p) (hh : 0 < h) (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball 0 r) volume) :
    |discreteFracPLapInt s p h r φ x - fracPLaplacianPV s p φ x| ≤
      ((p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p))) *
          (|symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| +
            |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x|) +
        |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| +
        |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| +
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| := by
  rw [discreteFracPLapInt_def, fracPLaplacianPV_def,
    negDiscreteFracPLapInt_eq_discreteBallSum_add_discreteTailSumInt s p φ hh r x]
  exact abs_negOp_sub_negPV_le_of_eq (div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hp.le (sub_pos.mpr hs₁).le) (Real.rpow_nonneg hr.le _)))
    (asympExpFracPLap_eq_symmBallIntegral_add_tailIntegral hint)

/-- Five-term triangle-inequality splitting of
`|discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x|` into four quadrature errors and
the asymptotic expansion error. -/
theorem abs_discreteFracPLapMid_sub_fracPLaplacianPV_le
    {s p h r : ℝ} (hs₁ : s < 1) (hp : 0 < p) (hh : 0 < h) (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball 0 r) volume) :
    |discreteFracPLapMid s p h r φ x - fracPLaplacianPV s p φ x| ≤
      ((p + (d : ℝ)) / (p * (1 - s) * r ^ ((d : ℝ) + s * p))) *
          (|symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| +
            |tilingBallIntegral p φ h r x - discreteBallSum p φ h r x|) +
        |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| +
        |tilingTailIntegral s p φ h r x - discreteTailSumMid s p φ h r x| +
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| := by
  rw [discreteFracPLapMid_def, fracPLaplacianPV_def,
    negDiscreteFracPLapMid_eq_discreteBallSum_add_discreteTailSumMid s p φ hh r x]
  exact abs_negOp_sub_negPV_le_of_eq (div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hp.le (sub_pos.mpr hs₁).le) (Real.rpow_nonneg hr.le _)))
    (asympExpFracPLap_eq_symmBallIntegral_add_tailIntegral hint)

end QuadratureDefs

/-! ### Section 2: Tiling Geometry, Negation Symmetry, and Local Taylor Helpers -/

section TilingGeometryAndHelpers

variable {d : ℕ}

/-- Every point of `tilingBall h r` (`0 < h`) has norm `< r + (√d / 2) * h`. -/
theorem tilingBall_subset_ball {h : ℝ} (hh : 0 < h) (r : ℝ) :
    tilingBall (d := d) h r ⊆ Metric.ball 0 (r + (Real.sqrt d / 2) * h) := by
  intro y hy
  rcases mem_tilingBall_iff.mp hy with ⟨α, hαS, hyα⟩
  have hα : ‖gridPoint h α‖ < r := by simpa using (mem_gridBallFinset_iff hh).mp hαS
  rw [mem_ball_zero_iff, show y = gridPoint h α + (y - gridPoint h α) by abel_nf]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add_of_lt_of_le hα (norm_sub_gridPoint_le_of_mem_gridCube hyα))

/-- `Metric.ball 0 (r - (√d / 2) * h)` is contained in `tilingBall h r` whenever `0 < h`. -/
theorem ball_subset_tilingBall {h : ℝ} (hh : 0 < h) (r : ℝ) :
    Metric.ball 0 (r - (Real.sqrt d / 2) * h) ⊆ tilingBall (d := d) h r := by
  intro y hy
  have hy_lt : ‖y‖ < r - (Real.sqrt d / 2) * h := mem_ball_zero_iff.mp hy
  obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := d) hh).symm ▸ mem_univ y)
  refine mem_tilingBall_iff.mpr ⟨α, (mem_gridBallFinset_iff hh).mpr ?_, hyα⟩
  rw [mem_ball_zero_iff, show gridPoint h α = y - (y - gridPoint h α) by abel_nf]
  exact (norm_sub_le _ _).trans_lt
    (by linarith [norm_sub_gridPoint_le_of_mem_gridCube hyα])

/-- Every point outside `tilingBall h r` (`0 < h`, `0 < r`) has norm at least `r / 2`. -/
theorem half_radius_le_norm_of_notMem_tilingBall {h r : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ tilingBall (d := d) h r) :
    r / 2 ≤ ‖y‖ := by
  obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := d) hh).symm ▸ mem_univ y)
  have hα_not : ¬ ‖gridPoint h α‖ < r := fun hlt ↦
    hy (mem_tilingBall_iff.mpr ⟨α, (mem_gridBallFinset_iff hh).mpr (mem_ball_zero_iff.mpr hlt),
      hyα⟩)
  exact (div_le_div_of_nonneg_right (not_lt.mp hα_not) zero_le_two).trans
    (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hyα)

private theorem symmDiff_ball_tilingBall_subset_annulus {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall h r) ⊆
      Metric.ball 0 (r + (Real.sqrt d / 2) * h) \
        Metric.ball 0 (max (r / 2) (r - (Real.sqrt d / 2) * h)) := by
  intro y hy
  rcases hy with ⟨hyB, hyT⟩ | ⟨hyT, hyB⟩
  · refine ⟨Metric.ball_subset_ball (le_add_of_nonneg_right (by positivity)) hyB, ?_⟩
    rw [mem_ball_zero_iff, not_lt, max_le_iff]
    refine ⟨half_radius_le_norm_of_notMem_tilingBall hh hyT, ?_⟩
    by_contra hlt; push Not at hlt
    exact hyT (ball_subset_tilingBall hh r (mem_ball_zero_iff.mpr hlt))
  · refine ⟨tilingBall_subset_ball hh r hyT, ?_⟩
    have hr_le : r ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hyB)
    rw [mem_ball_zero_iff, not_lt, max_le_iff]
    exact ⟨by linarith, by linarith [ (by positivity : 0 ≤ (Real.sqrt d / 2) * h) ]⟩

private theorem volume_coord_eq_const_zero' (i : Fin d) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | y i = c} = 0 := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ if j = i then ({c} : Set ℝ) else Set.univ
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' S = {y | y i = c} := by
    ext y; simp only [S, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h i, fun h j ↦ by split_ifs with hj <;> simp [hj, h]⟩
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem neg_preimage_gridCube_ae_eq' (h : ℝ) (α : Fin d → ℤ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' gridCube h (-α)) =ᵐ[volume] gridCube h α := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) + h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero' i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) - h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero' i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) hiB.1⟩

private theorem finset_biUnion_ae_eq {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f g : ι → Set α} (hfg : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (⋃ i ∈ s, f i) =ᵐ[μ] (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (hfg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

private theorem neg_preimage_tilingBall_ae_eq (h r : ℝ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' tilingBall h r) =ᵐ[volume] tilingBall h r := by
  by_cases hh : 0 < h
  · have hmem_neg (α : Fin d → ℤ) : -α ∈ gridBallFinset h r ↔ α ∈ gridBallFinset h r := by
      simp [mem_gridBallFinset_iff hh]
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' tilingBall h r =
        ⋃ α ∈ gridBallFinset (d := d) h r, (fun y ↦ -y) ⁻¹' gridCube h (-α) := by
      ext y; simp only [tilingBall_def, mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun ⟨β, hβ, hy⟩ ↦ ⟨-β, (hmem_neg _).mp (by simpa using hβ), by simpa using hy⟩,
        fun ⟨α, hα, hy⟩ ↦ ⟨-α, (hmem_neg α).mpr hα, hy⟩⟩
    rw [hpre, tilingBall_def]
    exact finset_biUnion_ae_eq _ fun α _ ↦ neg_preimage_gridCube_ae_eq' h α
  · have hemp : gridBallFinset (d := d) h r = ∅ := by simp [gridBallFinset_def, hh]
    simp [tilingBall_def, hemp]

private theorem setIntegral_gridCube_zero_eq_symm (h : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : IntegrableOn g (gridCube h 0) volume) :
    ∫ z in gridCube h 0, g z = (1 / 2) * ∫ z in gridCube h 0, (g z + g (-z)) := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hae : ((fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' gridCube h 0) =ᵐ[volume]
      gridCube h 0 := by simpa using neg_preimage_gridCube_ae_eq' (d := d) h 0
  have hg_neg : IntegrableOn (fun z ↦ g (-z)) (gridCube h 0) volume := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg _).measurableEmbedding).mpr hg
    exact h1.congr_set_ae hae.symm
  have heq : ∫ z in gridCube h 0, g (-z) = ∫ z in gridCube h 0, g z := by
    rw [← setIntegral_congr_set hae,
      hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding]
  rw [integral_add hg hg_neg, heq]; ring

/-- Symmetrized cube-center difference identity (Eq. (4.1)) for
`tilingBallIntegral p φ h r x - discreteBallSum p φ h r x`. -/
theorem tilingBallIntegral_sub_discreteBallSum_eq {p h r : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x + y) - φ x)) (tilingBall h r) volume) :
    tilingBallIntegral p φ h r x - discreteBallSum p φ h r x =
      (1 / 2) * ∑ α ∈ gridBallFinset h r, ∫ z in gridCube h 0,
        (pLaplaceVec p (φ (x + gridPoint h α + z) - φ x) +
          pLaplaceVec p (φ (x + gridPoint h α - z) - φ x) -
          2 * pLaplaceVec p (φ (x + gridPoint h α) - φ x)) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ pLaplaceVec p (φ (x + y) - φ x)
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hae := neg_preimage_tilingBall_ae_eq (d := d) h r
  have hint_neg : IntegrableOn (fun y ↦ f (-y)) (tilingBall h r) volume :=
    ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg _).measurableEmbedding).mpr
      hint).congr_set_ae hae.symm
  have heq_neg : ∫ y in tilingBall h r, f (-y) = ∫ y in tilingBall h r, f y := by
    rw [← setIntegral_congr_set hae,
      hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding]
  have htiling : tilingBallIntegral p φ h r x = ∫ y in tilingBall h r, f y := by
    rw [tilingBallIntegral_def]
    have hcongr : ∀ y, pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) =
        f y + f (-y) := fun y ↦ by simp only [f, sub_eq_add_neg]
    simp_rw [hcongr]
    rw [integral_add hint hint_neg, heq_neg]; ring
  have hdisj : Set.Pairwise (gridBallFinset (d := d) h r : Set (Fin d → ℤ))
      (Disjoint on gridCube h) :=
    (pairwise_disjoint_gridCube hh).set_pairwise _
  have hsub_cube : ∀ α ∈ gridBallFinset (d := d) h r, gridCube h α ⊆ tilingBall h r :=
    fun α hα y hy ↦ mem_tilingBall_iff.mpr ⟨α, hα, hy⟩
  have hbiUnion : ∫ y in tilingBall h r, f y =
      ∑ α ∈ gridBallFinset h r, ∫ y in gridCube h α, f y := by
    rw [tilingBall_def, integral_biUnion_finset (gridBallFinset (d := d) h r)
      (fun α _ ↦ measurableSet_gridCube h α) hdisj
      (fun α hα ↦ hint.mono_set (hsub_cube α hα))]
  rw [htiling, hbiUnion, discreteBallSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hint_α : IntegrableOn f (gridCube h α) volume := hint.mono_set (hsub_cube α hα)
  have hint_0 : IntegrableOn (fun z ↦ f (gridPoint h α + z)) (gridCube h 0) volume := by
    have hpre : (fun z ↦ gridPoint h α + z) ⁻¹' gridCube h α = gridCube h 0 := by
      ext z; simp only [mem_preimage, mem_gridCube_iff, PiLp.add_apply, gridPoint_apply,
        Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add]
      exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have h1 := ((measurePreserving_add_left volume (gridPoint h α)).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft (gridPoint h α)).measurableEmbedding).mpr hint_α
    rwa [hpre] at h1
  have hfin_0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) ≠ ⊤ := by
    rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
  have hae0 : ((fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' gridCube h 0) =ᵐ[volume]
      gridCube h 0 := by simpa using neg_preimage_gridCube_ae_eq' (d := d) h 0
  have hint_0_neg : IntegrableOn (fun z ↦ f (gridPoint h α + -z)) (gridCube h 0) volume :=
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding |>.mpr hint_0).congr_set_ae hae0.symm
  rw [setIntegral_gridCube_eq_zero h α f, setIntegral_gridCube_zero_eq_symm h _ hint_0]
  have hconst : h ^ d * pLaplaceVec p (φ (x + gridPoint h α) - φ x) =
      (1 / 2) * ∫ _ in gridCube (d := d) h 0, (2 * f (gridPoint h α)) := by
    rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.le 0]; dsimp [f]; ring
  have hint_0_sum : IntegrableOn
      (fun z ↦ f (gridPoint h α + z) + f (gridPoint h α + -z)) (gridCube h 0) volume :=
    hint_0.add hint_0_neg
  rw [hconst, ← mul_sub, ← integral_sub hint_0_sum (integrableOn_const hfin_0)]
  congr 1; refine setIntegral_congr_fun (measurableSet_gridCube h 0) fun z _ ↦ ?_
  dsimp [f]
  rw [show x + (gridPoint h α + z) = x + gridPoint h α + z by abel,
    show x + (gridPoint h α + -z) = x + gridPoint h α - z by abel]

theorem abs_setIntegral_sub_le_symmDiff {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {A B U : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) {g : E → ℝ} (hg : IntegrableOn g U μ) :
    |∫ y in A, g y ∂μ - ∫ y in B, g y ∂μ| ≤ ∫ y in symmDiff A B, |g y| ∂μ := by
  have hA_split : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
  have hB_split : B = (A ∩ B) ∪ (B \ A) := by
    rw [Set.inter_comm]; exact (Set.inter_union_sdiff B A).symm
  have hInt : ∀ S ⊆ U, IntegrableOn g S μ := fun _ hS ↦ hg.mono_set hS
  have h1 : ∫ y in A, g y ∂μ = ∫ y in A ∩ B, g y ∂μ + ∫ y in A \ B, g y ∂μ := by
    conv_lhs => rw [hA_split]
    exact setIntegral_union disjoint_inf_sdiff (hA.diff hB)
      (hInt _ (inter_subset_left.trans hAU)) (hInt _ (sdiff_subset.trans hAU))
  have h2 : ∫ y in B, g y ∂μ = ∫ y in A ∩ B, g y ∂μ + ∫ y in B \ A, g y ∂μ := by
    conv_lhs => rw [hB_split]
    exact setIntegral_union (by rw [inter_comm]; exact disjoint_inf_sdiff) (hB.diff hA)
      (hInt _ (inter_subset_left.trans hAU)) (hInt _ (sdiff_subset.trans hBU))
  rw [h1, h2, show (∫ y in A ∩ B, g y ∂μ + ∫ y in A \ B, g y ∂μ) -
      (∫ y in A ∩ B, g y ∂μ + ∫ y in B \ A, g y ∂μ) =
      ∫ y in A \ B, g y ∂μ - ∫ y in B \ A, g y ∂μ by ring]
  have hle1 : |∫ y in A \ B, g y ∂μ| ≤ ∫ y in A \ B, |g y| ∂μ := by
    have hnorm := norm_integral_le_integral_norm (μ := μ.restrict (A \ B)) g
    simpa only [Real.norm_eq_abs] using hnorm
  have hle2 : |∫ y in B \ A, g y ∂μ| ≤ ∫ y in B \ A, |g y| ∂μ := by
    have hnorm := norm_integral_le_integral_norm (μ := μ.restrict (B \ A)) g
    simpa only [Real.norm_eq_abs] using hnorm
  have hsymm : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [hsymm, setIntegral_union disjoint_sdiff_sdiff (hB.diff hA)
    (hInt _ (sdiff_subset.trans hAU)).abs (hInt _ (sdiff_subset.trans hBU)).abs]
  exact (abs_sub _ _).trans (add_le_add hle1 hle2)

theorem abs_sub_le_iteratedFDerivSupNorm_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {u v : E}
    (hu : u ∈ Metric.ball x₀ R) (hv : v ∈ Metric.ball x₀ R) :
    |φ u - φ v| ≤ iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ * ‖u - v‖ := by
  have hd_on : DifferentiableOn ℝ φ (Metric.ball x₀ R) :=
    hφ.contDiffOn.differentiableOn one_ne_zero
  have hbd : ∀ z ∈ Metric.ball x₀ R,
      ‖fderivWithin ℝ φ (Metric.ball x₀ R) z‖ ≤ iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ :=
    fun z hz ↦ by
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
        (hd_on.differentiableAt (isOpen_ball.mem_nhds hz)),
        ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ le_rfl hz
  simpa [Real.norm_eq_abs] using (convex_ball x₀ R).norm_image_sub_le_of_norm_fderivWithin_le
    hd_on hbd hv hu

private theorem integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := fun t _ ↦
    ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

private theorem abs_sub_firstOrderTaylor_le_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) {w z : E}
    (hw : w ∈ Metric.ball x₀ R) (hwz : w + z ∈ Metric.ball x₀ R) :
    |φ (w + z) - φ w - ⟪∇ φ w, z⟫_ℝ| ≤
      (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖z‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, w + t • z ∈ Metric.ball x₀ R := fun t ht ↦ by
    have hconv := (convex_ball x₀ R) hw hwz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : (1 - t) • w + t • (w + z) = w + t • z := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    rwa [heq] at hconv
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (fun t ht ↦
    hφ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hseg t ht)))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at htaylor
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, smul_eq_mul,
    one_mul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at htaylor
  have hgrad_eq : (fderiv ℝ φ w) z = ⟪∇ φ w, z⟫_ℝ := by simp [gradient]
  rw [hgrad_eq] at htaylor
  rw [show φ (w + z) - φ w - ⟪∇ φ w, z⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 * iteratedFDeriv ℝ 2 φ (w + t • z) (fun _ ↦ z) by
    linarith [htaylor]]
  set M₂ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  have hint_le : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ 1 * iteratedFDeriv ℝ 2 φ (w + t • z) (fun _ ↦ z)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (M₂ * ‖z‖ ^ 2) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ by
        rw [pow_one, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
        have hop : ‖iteratedFDeriv ℝ 2 φ (w + t • z) (fun _ ↦ z)‖ ≤
            ‖iteratedFDeriv ℝ 2 φ (w + t • z)‖ * ‖z‖ ^ 2 := by
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (iteratedFDeriv ℝ 2 φ (w + t • z)).le_opNorm (fun _ : Fin 2 ↦ z)
        exact hop.trans (mul_le_mul_of_nonneg_right
          (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ le_rfl (hseg t ⟨ht.1.le, ht.2⟩))
          (sq_nonneg ‖z‖)))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_eval : ∫ t in (0 : ℝ)..1, (1 - t) * (M₂ * ‖z‖ ^ 2) = (1 / 2) * M₂ * ‖z‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]; ring
  simpa [Real.norm_eq_abs, hint_eval] using hint_le

theorem abs_symm_second_diff_le_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) {w z : E}
    (hw : w ∈ Metric.ball x₀ R) (hw_pos : w + z ∈ Metric.ball x₀ R)
    (hw_neg : w - z ∈ Metric.ball x₀ R) :
    |φ (w + z) + φ (w - z) - 2 * φ w| ≤
      iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖z‖ ^ 2 := by
  have hp := abs_sub_firstOrderTaylor_le_of_mem_ball hφ hw hw_pos
  have hm := abs_sub_firstOrderTaylor_le_of_mem_ball hφ hw (z := -z)
    (by simpa [sub_eq_add_neg] using hw_neg)
  simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at hm
  rw [show φ (w + z) + φ (w - z) - 2 * φ w =
      (φ (w + z) - φ w - ⟪∇ φ w, z⟫_ℝ) + (φ (w - z) - φ w - -⟪∇ φ w, z⟫_ℝ) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

/-- Global first-order Taylor remainder bound for `pLaplaceVec p` on `ℝ` valid for all `3 < p`:
`|J_p(a + b) - J_p(a) - (p - 1) |a|^{p - 2} b| ≤ ((p - 1)(p - 2) / 2) * (|a| + |b|)^{p - 3} * b^2`.
-/
theorem abs_pLaplaceVec_firstTaylor_le_of_three_lt {p : ℝ} (hp : 3 < p) (a b : ℝ) :
    |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
      ((p - 1) * (p - 2) / 2) * (|a| + |b|) ^ (p - 3) * b ^ 2 := by
  have hp2_gt : 1 < p - 2 := by linarith
  have hderiv_J : ∀ t : ℝ, HasDerivAt (pLaplaceVec p) ((p - 1) * |t| ^ (p - 2)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [abs_of_neg ht]
      exact ((((hasDerivAt_id t).neg.rpow_const (p := p - 1)
        (Or.inl (neg_pos.mpr ht).ne')).neg).congr_deriv (by simp; ring_nf)).congr_of_eventuallyEq
        (by filter_upwards [eventually_lt_nhds ht] with s hs
            exact pLaplaceVec_real_of_nonpos (by linarith) hs.le)
    · simp only [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (p - 2)) 0 :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
      refine (by simpa [show p - 2 ≠ 0 by linarith] using
        hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ ↦ |h| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [pLaplaceVec_zero, sub_zero, zero_add, pLaplaceVec_real_eq, smul_eq_mul]
      field_simp [hh]
    · rw [abs_of_pos ht]
      exact (((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')).congr_deriv
        (by simp only [id_eq]; ring_nf)).congr_of_eventuallyEq
        (by filter_upwards [eventually_gt_nhds ht] with s hs
            exact pLaplaceVec_real_of_nonneg (by linarith) hs.le)
  have hderiv_g : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (p - 1) * |s| ^ (p - 2))
      ((p - 1) * (p - 2) * pLaplaceVec (p - 2) t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ (p - 1) * |s| ^ (p - 2)) =ᶠ[𝓝 t]
          fun s ↦ (p - 1) * (-s) ^ (p - 2) := by
        filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]
      refine ((((hasDerivAt_id t).neg.rpow_const (p := p - 2)
        (Or.inl (neg_pos.mpr ht).ne')).const_mul (p - 1)).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq, pLaplaceVec_real_of_nonpos hp2_gt ht.le,
        show p - 2 - 1 = p - 3 by ring]; ring
    · simp only [pLaplaceVec_zero, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun h : ℝ ↦ (p - 1) * pLaplaceVec (p - 2) h) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ (p - 1) * pLaplaceVec (p - 2) h) :=
          continuous_const.mul (continuous_pLaplaceVec hp2_gt)
        have h1 : Tendsto (fun h : ℝ ↦ (p - 1) * pLaplaceVec (p - 2) h) (𝓝[≠] 0)
            (𝓝 ((p - 1) * pLaplaceVec (p - 2) 0)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [pLaplaceVec_zero, mul_zero] using h1
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero, sub_zero,
        zero_add, smul_eq_mul, pLaplaceVec_real_eq, show p - 2 - 2 = p - 4 by ring]
      have hpow : |h| ^ (p - 2) = |h| ^ (p - 4) * h ^ 2 := by
        rw [← sq_abs h, ← Real.rpow_natCast |h| 2, ← Real.rpow_add (abs_pos.mpr hh)]
        push_cast; ring_nf
      rw [hpow]; field_simp [hh]
    · have hev : (fun s : ℝ ↦ (p - 1) * |s| ^ (p - 2)) =ᶠ[𝓝 t]
          fun s ↦ (p - 1) * s ^ (p - 2) := by
        filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]
      refine ((((hasDerivAt_id t).rpow_const (p := p - 2)
        (Or.inl ht.ne')).const_mul (p - 1)).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [id_eq, pLaplaceVec_real_of_nonneg hp2_gt ht.le,
        show p - 2 - 1 = p - 3 by ring]; ring
  let H : ℝ → ℝ := fun s ↦ pLaplaceVec p (a + s * b) +
    (1 - s) * b * ((p - 1) * |a + s * b| ^ (p - 2))
  let R_rem : ℝ → ℝ := fun s ↦ (1 - s) * b ^ 2 *
    ((p - 1) * (p - 2) * pLaplaceVec (p - 2) (a + s * b))
  have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (R_rem s) s := fun s _ ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ a + t * b) b s :=
      ((hasDerivAt_id s).mul_const b).const_add a |>.congr_deriv (by simp)
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * b) (-b) s :=
      (((hasDerivAt_id s).const_sub 1).mul_const b).congr_deriv (by simp)
    exact (((hderiv_J _).comp s haff).add (hlin.mul ((hderiv_g _).comp s haff))).congr_deriv
      (by dsimp [R_rem]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH
    (((by fun_prop : Continuous fun s ↦ (1 - s) * b ^ 2).mul
      (continuous_const.mul ((continuous_pLaplaceVec hp2_gt).comp
        (by fun_prop)))).intervalIntegrable 0 1)
  have hH_diff : H 1 - H 0 = pLaplaceVec p (a + b) - pLaplaceVec p a -
      (p - 1) * |a| ^ (p - 2) * b := by
    dsimp [H]; simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul]; ring
  rw [← hH_diff, ← hftc]
  set M := (p - 1) * (p - 2) * (|a| + |b|) ^ (p - 3) * b ^ 2
  have hint_le : ‖∫ s in (0 : ℝ)..1, R_rem s‖ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * M :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs ↦ by
        have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have hp1 : 0 ≤ p - 1 := by linarith
        have hp2 : 0 ≤ p - 2 := by linarith
        have hle : |a + s * b| ≤ |a| + |b| := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg hs.1.le]
          exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg b) hs.2))
        dsimp only [R_rem, M]
        rw [Real.norm_eq_abs,
          show (1 - s) * b ^ 2 * ((p - 1) * (p - 2) * pLaplaceVec (p - 2) (a + s * b)) =
            ((1 - s) * b ^ 2 * ((p - 1) * (p - 2))) * pLaplaceVec (p - 2) (a + s * b) by ring,
          abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs (pLaplaceVec _ _),
          norm_pLaplaceVec hp2_gt, Real.norm_eq_abs, show p - 2 - 1 = p - 3 by ring]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle (by linarith))
          (by positivity)).trans_eq (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_eval : ∫ s in (0 : ℝ)..1, (1 - s) * M =
      ((p - 1) * (p - 2) / 2) * (|a| + |b|) ^ (p - 3) * b ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]; dsimp [M]; ring
  simpa [Real.norm_eq_abs, hint_eval] using hint_le

end TilingGeometryAndHelpers

/-! ### Section 3: Near-Origin Quadrature Error Bounds -/

section NearOriginQuadrature

variable {d : ℕ}

private theorem rpow_sub_rpow_le_mul_sub {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 1 ≤ q) :
    b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := by
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) (Set.Icc a b) t := fun t ht ↦
    (((hasDerivAt_id t).rpow_const (p := q) (Or.inl (ha.trans_le ht.1).ne')).congr_deriv
      (by simp only [id_eq]; ring)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico a b, ‖q * t ^ (q - 1)‖ ≤ q * b ^ (q - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans_le ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2.le (by linarith))
      (by linarith)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd b
    (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs] at hmvt
  exact (le_abs_self _).trans (hmvt.trans_eq (by ring))

private theorem measureReal_ball_sdiff_ball_le (hd : 1 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 R₂ \ Metric.ball 0 R₁) ≤
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        R₂ ^ ((d : ℝ) - 1) * (R₂ - R₁) := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  rw [measureReal_sdiff (Metric.ball_subset_ball hR₁₂) isOpen_ball.measurableSet
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d)))).ne]
  have hb₂ := (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_real_ball_of_pos 0 hR₂
  have hb₁ := (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_real_ball_of_pos 0 hR₁
  rw [finrank_euclideanSpace_fin] at hb₂ hb₁
  rw [hb₂, hb₁, ← Real.rpow_natCast R₂ d, ← Real.rpow_natCast R₁ d, ← sub_mul]
  have hdiff := rpow_sub_rpow_le_mul_sub hR₁ hR₁₂ (q := (d : ℝ)) (by exact_mod_cast hd)
  exact (mul_le_mul_of_nonneg_right hdiff measureReal_nonneg).trans_eq (by ring)

private theorem integral_annulus_abs_inner_direction_rpow_mul_norm_le (hd : 1 ≤ d)
    {R₁ R₂ α q : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (hα : -1 < α) (hq : 0 ≤ q)
    {v : EuclideanSpace ℝ (Fin d)} (hv : α ≤ 0 → v ≠ 0) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.ball 0 R₁,
        |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α * ‖y‖ ^ q ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
        unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) α * ‖v‖ ^ α *
        R₂ ^ ((d : ℝ) + q - 1) * (R₂ - R₁) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_fin : 1 ≤ Module.finrank ℝ E := by simp [E, hd]
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  let s' : ℝ := 1 - ((d : ℝ) + q)
  have hs' : s' < 1 := by
    have : 0 < (d : ℝ) + q := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hd) hq
    dsimp [s']; linarith
  have hexp : (Module.finrank ℝ E : ℝ) - (1 - s') * 1 = -q := by
    rw [finrank_euclideanSpace_fin]; dsimp [s']; ring
  have hexp2 : (1 - s') * 1 = (d : ℝ) + q := by dsimp [s']; ring
  let g : E → ℝ := fun y ↦ |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α /
    ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s') * 1)
  have hg_eq : ∀ y : E, |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ α * ‖y‖ ^ q = g y := fun y ↦ by
    dsimp [g]; rw [hexp, div_eq_mul_inv, Real.rpow_neg (norm_nonneg y), inv_inv]
  simp_rw [hg_eq]
  have hint₂ := PDE.integrableOn_ball_abs_inner_direction_rpow_div_norm hd_fin hs' one_pos hα hv hR₂
  have hint₁ := hint₂.mono_set (Metric.ball_subset_ball hR₁₂)
  have hdiff : ∫ y in Metric.ball (0 : E) R₂ \ Metric.ball 0 R₁, g y =
      (∫ y in Metric.ball (0 : E) R₂, g y) - ∫ y in Metric.ball (0 : E) R₁, g y := by
    have hu := setIntegral_union (s := Metric.ball (0 : E) R₁)
      (t := Metric.ball (0 : E) R₂ \ Metric.ball 0 R₁) disjoint_sdiff_self_right
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) hint₁
      (hint₂.mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel (Metric.ball_subset_ball hR₁₂)] at hu
    linarith
  rw [hdiff, PDE.integral_ball_abs_inner_direction_rpow_div_norm hd_fin hs' one_pos hα hv hR₂,
    PDE.integral_ball_abs_inner_direction_rpow_div_norm hd_fin hs' one_pos hα hv hR₁, hexp2,
    ← mul_sub]
  have hrpow := rpow_sub_rpow_le_mul_sub hR₁ hR₁₂ (q := (d : ℝ) + q)
    (le_add_of_le_of_nonneg (Nat.one_le_cast.mpr hd) hq)
  have hpos_c : 0 ≤ (((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
      ((d : ℝ) + q)) * ‖v‖ ^ α := by
    refine mul_nonneg (div_nonneg (mul_nonneg (PDE.toSphere_real_univ_pos hd_fin).le
      (PDE.unitSphereProjMoment_pos hd_fin hα).le) (by positivity))
      (Real.rpow_nonneg (norm_nonneg v) _)
  calc ((((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
          ((d : ℝ) + q)) * ‖v‖ ^ α) * (R₂ ^ ((d : ℝ) + q) - R₁ ^ ((d : ℝ) + q))
      ≤ ((((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
          ((d : ℝ) + q)) * ‖v‖ ^ α) *
          (((d : ℝ) + q) * R₂ ^ ((d : ℝ) + q - 1) * (R₂ - R₁)) :=
        mul_le_mul_of_nonneg_left hrpow hpos_c
    _ = (volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α * ‖v‖ ^ α *
          R₂ ^ ((d : ℝ) + q - 1) * (R₂ - R₁) := by
        have hdq_ne : (d : ℝ) + q ≠ 0 :=
          (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hd) hq).ne'
        field_simp [hdq_ne]

theorem annulus_params_of_le_quarter {r h R : ℝ} (hh0 : 0 < h)
    (hh_le : h ≤ r / 4) (hrR : r < R / (2 * (1 + Real.sqrt d / 8))) :
    0 < max (r / 2) (r - (Real.sqrt d / 2) * h) ∧
      max (r / 2) (r - (Real.sqrt d / 2) * h) ≤ r + (Real.sqrt d / 2) * h ∧
      r + (Real.sqrt d / 2) * h ≤ (1 + Real.sqrt d / 8) * r ∧
      r + (Real.sqrt d / 2) * h < R / 2 ∧
      r + (Real.sqrt d / 2) * h - max (r / 2) (r - (Real.sqrt d / 2) * h) ≤ Real.sqrt d * h := by
  have hr0 : 0 < r := by linarith
  have hκ_pos : 0 < (1 : ℝ) + Real.sqrt d / 8 := by positivity
  have hst : 0 ≤ (Real.sqrt d / 2) * h := by positivity
  have hR₂_le : r + (Real.sqrt d / 2) * h ≤ (1 + Real.sqrt d / 8) * r := by
    linarith [mul_le_mul_of_nonneg_left hh_le (by positivity : 0 ≤ Real.sqrt d / 2)]
  refine ⟨lt_max_of_lt_left (by linarith), max_le (by linarith) (by linarith), hR₂_le,
    (hR₂_le.trans_lt (mul_lt_mul_of_pos_left hrR hκ_pos)).trans_eq (by field_simp [hκ_pos.ne']),
    by linarith [le_max_right (r / 2) (r - (Real.sqrt d / 2) * h)]⟩

private theorem measureReal_symmDiff_ball_tilingBall_le (hd : 1 ≤ d) {r h : ℝ}
    (hr0 : 0 < r) (hh0 : 0 < h) (hh_le : h ≤ r / 4) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (symmDiff (Metric.ball 0 r) (tilingBall h r)) ≤
      ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (1 + Real.sqrt d / 8) ^ ((d : ℝ) - 1) * Real.sqrt d) * r ^ ((d : ℝ) - 1) * h := by
  let R₁ := max (r / 2) (r - (Real.sqrt d / 2) * h)
  let R₂ := r + (Real.sqrt d / 2) * h
  have hR₁_pos : 0 < R₁ := lt_max_of_lt_left (by linarith)
  have hst : 0 ≤ (Real.sqrt d / 2) * h := by positivity
  have hR₁₂ : R₁ ≤ R₂ := max_le (by dsimp [R₂]; linarith) (by dsimp [R₂]; linarith)
  have hR₂_le : R₂ ≤ (1 + Real.sqrt d / 8) * r := by
    dsimp [R₂]; linarith [mul_le_mul_of_nonneg_left hh_le (by positivity : 0 ≤ Real.sqrt d / 2)]
  have h1 := (measureReal_mono (symmDiff_ball_tilingBall_subset_annulus hh0 hr0)
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).trans
    (measureReal_ball_sdiff_ball_le hd hR₁_pos hR₁₂)
  have hR₂_pow : R₂ ^ ((d : ℝ) - 1) ≤ (1 + Real.sqrt d / 8) ^ ((d : ℝ) - 1) * r ^ ((d : ℝ) - 1) :=
    (Real.rpow_le_rpow (hR₁_pos.trans_le hR₁₂).le hR₂_le
      (sub_nonneg.mpr (by exact_mod_cast hd))).trans_eq (Real.mul_rpow (by positivity) hr0.le)
  have hdiff_le : R₂ - R₁ ≤ Real.sqrt d * h := by
    dsimp [R₂]; linarith [le_max_right (r / 2) (r - (Real.sqrt d / 2) * h)]
  exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR₂_pow (by positivity)) hdiff_le
    (sub_nonneg.mpr hR₁₂) (by positivity))).trans_eq (by ring)

theorem mem_ball_add_sub_of_lt_half {E : Type*} [NormedAddCommGroup E] {x₀ x y : E}
    {R R₂ : ℝ} (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : ‖y‖ < R₂) (hR₂ : R₂ < R / 2) :
    x ∈ Metric.ball x₀ R ∧ x + y ∈ Metric.ball x₀ R ∧ x - y ∈ Metric.ball x₀ R := by
  have hx_lt := mem_ball_iff_norm.mp hx
  have hR_pos : 0 < R / 2 := (norm_nonneg (x - x₀)).trans_lt hx_lt
  refine ⟨Metric.ball_subset_ball (by linarith) hx, ?_, ?_⟩
  · rw [mem_ball_iff_norm, show x + y - x₀ = (x - x₀) + y by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [mem_ball_iff_norm, show x - y - x₀ = (x - x₀) - y by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Uniform `O(r^{p+d-2} h)` shell integral bound on `symmDiff (ball 0 r) (tilingBall h r)`
valid for all `1 < p` without non-criticality assumptions. -/
theorem integral_symmDiff_ball_tilingBall_unif_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        ∫ y in symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall h r),
            |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| ≤
          C * r ^ (p + (d : ℝ) - 2) * h := by
  let E := EuclideanSpace ℝ (Fin d)
  let κ : ℝ := 1 + Real.sqrt d / 8
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let C_vol : ℝ := (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1) *
    κ ^ ((d : ℝ) - 1) * Real.sqrt d
  let C : ℝ := 2 * (M₁ * κ) ^ (p - 1) * C_vol
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp [C, C_vol, κ]; positivity
  refine ⟨C, hC_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  obtain ⟨_, _, hR₂_le, hR₂_lt, _⟩ := annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
  let S_diff := symmDiff (Metric.ball (0 : E) r) (tilingBall h r)
  have hS_sub : S_diff ⊆ Metric.ball 0 (r + (Real.sqrt d / 2) * h) :=
    (symmDiff_ball_tilingBall_subset_annulus hh0 hr0).trans sdiff_subset
  let B_pt : ℝ := 2 * (M₁ * κ) ^ (p - 1) * r ^ (p - 1)
  have hpt : ∀ y ∈ S_diff,
      |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| ≤ B_pt := fun y hy ↦ by
    have hyR₂ : ‖y‖ < r + (Real.sqrt d / 2) * h := mem_ball_zero_iff.mp (hS_sub hy)
    obtain ⟨hx_mem, hxy_pos, hxy_neg⟩ := mem_ball_add_sub_of_lt_half hx hyR₂ hR₂_lt
    have hbd : ∀ z ∈ Metric.ball x₀ R, ‖z - x‖ < r + (Real.sqrt d / 2) * h →
        |pLaplaceVec p (φ z - φ x)| ≤ (M₁ * κ) ^ (p - 1) * r ^ (p - 1) := fun z hz hzx ↦ by
      have h1 := (abs_sub_le_iteratedFDerivSupNorm_one (hφ.of_le (by norm_num)) hz hx_mem).trans
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hzx.le.trans hR₂_le) (norm_nonneg _)
          hM₁_pos.le)
      rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans_eq
        (by rw [← mul_assoc, Real.mul_rpow
          (mul_nonneg hM₁_pos.le (add_nonneg zero_le_one (by positivity))) hr0.le])
    exact (abs_add_le _ _).trans ((add_le_add
      (hbd _ hxy_pos (by simpa [add_sub_cancel_left] using hyR₂))
      (hbd _ hxy_neg (by simpa [sub_sub_cancel_left] using hyR₂))).trans_eq (by dsimp [B_pt]; ring))
  have hnorm : ‖∫ y in S_diff,
      |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|‖ ≤
      B_pt * (volume : Measure E).real S_diff :=
    norm_setIntegral_le_of_norm_le_const ((measure_mono hS_sub).trans_lt measure_ball_lt_top)
      fun y hy ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hnorm
  have hB_nn : 0 ≤ B_pt := by dsimp [B_pt, κ]; positivity
  calc ∫ y in S_diff, |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|
      ≤ B_pt * (C_vol * r ^ ((d : ℝ) - 1) * h) :=
        hnorm.trans (mul_le_mul_of_nonneg_left
          (measureReal_symmDiff_ball_tilingBall_le hd hr0 hh0 hh_le) hB_nn)
    _ = C * (r ^ (p - 1) * r ^ ((d : ℝ) - 1)) * h := by dsimp [C, B_pt]; ring
    _ = C * r ^ (p + (d : ℝ) - 2) * h := by
        rw [← Real.rpow_add hr0, show p - 1 + ((d : ℝ) - 1) = p + (d : ℝ) - 2 by ring]

/-- Sharp `O(r^{p+d-1} h)` shell integral bound on `symmDiff (ball 0 r) (tilingBall h r)` when
`2 ≤ p` or `0 < gradInfNorm (ball x₀ R) φ`. -/
theorem integral_symmDiff_ball_tilingBall_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        ∫ y in symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall h r),
            |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| ≤
          C * r ^ (p + (d : ℝ) - 1) * h := by
  have _ := hR
  let E := EuclideanSpace ℝ (Fin d)
  have hd_fin : 1 ≤ Module.finrank ℝ E := by simp [E, hd]
  let κ : ℝ := 1 + Real.sqrt d / 8
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  let M₂ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  rcases le_or_gt 2 p with hp2 | hp2
  · let C_vol : ℝ := (d : ℝ) * (volume : Measure E).real (Metric.ball 0 1) *
      κ ^ ((d : ℝ) - 1) * Real.sqrt d
    let C : ℝ := (p - 1) * (2 * M₁) ^ (p - 2) * M₂ * κ ^ p * C_vol
    have hC_pos : 0 < C := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have : 0 < p - 1 := by linarith
      dsimp [C, C_vol]; positivity
    refine ⟨C, hC_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
    obtain ⟨_, _, hR₂_le, hR₂_lt, _⟩ := annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
    let S_diff := symmDiff (Metric.ball (0 : E) r) (tilingBall h r)
    have hS_sub : S_diff ⊆ Metric.ball 0 (r + (Real.sqrt d / 2) * h) :=
      (symmDiff_ball_tilingBall_subset_annulus hh0 hr0).trans sdiff_subset
    let B_pt : ℝ := (p - 1) * (2 * M₁) ^ (p - 2) * M₂ * κ ^ p * r ^ p
    have hpt : ∀ y ∈ S_diff,
        |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| ≤ B_pt := fun y hy ↦ by
      have hyR₂ : ‖y‖ < r + (Real.sqrt d / 2) * h := mem_ball_zero_iff.mp (hS_sub hy)
      have hy_kr : ‖y‖ ≤ κ * r := hyR₂.le.trans hR₂_le
      obtain ⟨hx_mem, hxy_pos, hxy_neg⟩ := mem_ball_add_sub_of_lt_half hx hyR₂ hR₂_lt
      have hφ1 := hφ.of_le (by norm_num : 1 ≤ 2)
      have hu : |φ (x + y) - φ x| ≤ 2 * M₁ * (κ * r) := by
        have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hxy_pos hx_mem
        rw [add_sub_cancel_left] at h1
        have h2 := h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy_kr
          (norm_nonneg _) hM₁_pos.le)
        nlinarith [mul_nonneg hκ_pos.le hr0.le]
      have hv : |φ x - φ (x - y)| ≤ 2 * M₁ * (κ * r) := by
        rw [abs_sub_comm]
        have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hxy_neg hx_mem
        rw [sub_sub_cancel_left, norm_neg] at h1
        have h2 := h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy_kr
          (norm_nonneg _) hM₁_pos.le)
        nlinarith [mul_nonneg hκ_pos.le hr0.le]
      have hsymm : |(φ (x + y) - φ x) - (φ x - φ (x - y))| ≤ M₂ * (κ * r) ^ 2 := by
        rw [show (φ (x + y) - φ x) - (φ x - φ (x - y)) = φ (x + y) + φ (x - y) - 2 * φ x by ring]
        exact (abs_symm_second_diff_le_of_mem_ball hφ hx_mem hxy_pos hxy_neg).trans
          (mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (pow_le_pow_left₀ (norm_nonneg y) hy_kr 2) (sq_nonneg _) hM₂_pos.le)
      rw [show pLaplaceVec p (φ (x - y) - φ x) = -pLaplaceVec p (φ x - φ (x - y)) by
            rw [← pLaplaceVec_neg]; congr 1; ring, ← sub_eq_add_neg]
      refine ((abs_pLaplaceVec_sub_le_of_two_le hp2 _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) (max_le hu hv) (by linarith))
          (by linarith)) hsymm (abs_nonneg _) (by positivity))).trans_eq ?_
      dsimp [B_pt]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hκ_pos.le hr0.le, mul_pow,
        ← Real.rpow_natCast κ 2, ← Real.rpow_natCast r 2]
      have hκp : κ ^ (p - 2) * κ ^ (2 : ℝ) = κ ^ p := by rw [← Real.rpow_add hκ_pos]; ring_nf
      have hrp : r ^ (p - 2) * r ^ (2 : ℝ) = r ^ p := by rw [← Real.rpow_add hr0]; ring_nf
      linear_combination (p - 1) * (2 * M₁) ^ (p - 2) * M₂ *
        (r ^ (p - 2) * r ^ (2 : ℝ) * hκp + κ ^ p * hrp)
    have hnorm : ‖∫ y in S_diff,
        |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|‖ ≤
        B_pt * (volume : Measure E).real S_diff :=
      norm_setIntegral_le_of_norm_le_const ((measure_mono hS_sub).trans_lt measure_ball_lt_top)
        fun y hy ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hnorm
    have hp1_nn : 0 ≤ p - 1 := by linarith
    calc ∫ y in S_diff, |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|
        ≤ B_pt * (C_vol * r ^ ((d : ℝ) - 1) * h) :=
          hnorm.trans (mul_le_mul_of_nonneg_left
            (measureReal_symmDiff_ball_tilingBall_le hd hr0 hh0 hh_le)
            (by dsimp [B_pt]; positivity))
      _ = C * (r ^ p * r ^ ((d : ℝ) - 1)) * h := by dsimp [C, B_pt]; ring
      _ = C * r ^ (p + (d : ℝ) - 1) * h := by
          rw [← Real.rpow_add hr0, show p + ((d : ℝ) - 1) = p + (d : ℝ) - 1 by ring]
  · have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ := hreg.resolve_left (not_le.mpr hp2)
    have hα_gt : -1 < p - 2 := by linarith
    let K_pt : ℝ := 4 * 2 ^ (2 - p) * M₂ + 2 * (3 / 2 : ℝ) ^ (p - 1) * M₂
    let C_sph : ℝ := (volume : Measure E).toSphere.real Set.univ *
      unitSphereProjMoment E (p - 2) * (gradInfNorm (Metric.ball x₀ R) φ) ^ (p - 2)
    let C : ℝ := K_pt * C_sph * κ ^ ((d : ℝ) + p - 1) * Real.sqrt d
    have hCsph_pos : 0 < C_sph := by
      have := PDE.toSphere_real_univ_pos hd_fin
      have := PDE.unitSphereProjMoment_pos hd_fin hα_gt
      dsimp [C_sph]; positivity
    have hC_pos : 0 < C := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      dsimp [C, K_pt]; positivity
    refine ⟨C, hC_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
    obtain ⟨hR₁_pos, hR₁₂, hR₂_le, hR₂_lt, hdiff_le⟩ :=
      annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
    let R₁ : ℝ := max (r / 2) (r - (Real.sqrt d / 2) * h)
    let R₂ : ℝ := r + (Real.sqrt d / 2) * h
    have hx_mem : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hx
    let v : E := ∇ φ x
    have hv_norm : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖v‖ := gradInfNorm_le hx_mem
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; linarith
    let Ann := Metric.ball (0 : E) R₂ \ Metric.ball 0 R₁
    let S_diff := symmDiff (Metric.ball (0 : E) r) (tilingBall h r)
    let g_maj : E → ℝ := fun y ↦ K_pt * (|⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ‖y‖ ^ p)
    have hnull : (volume : Measure E) {y : E | ⟪v, y⟫_ℝ = 0} = 0 := by
      rw [show {y : E | ⟪v, y⟫_ℝ = 0} = ↑((Submodule.span ℝ {v})ᗮ) by
        ext y; simp [Submodule.mem_orthogonal_singleton_iff_inner_right]]
      exact Measure.addHaar_submodule volume _ fun htop ↦ hv_ne <|
        inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (htop ▸ Submodule.mem_top))
    have hpt_ae : ∀ᵐ y ∂(volume.restrict Ann),
        |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| ≤ g_maj y := by
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using hnull))] with y hy hy_in
      have hy_pos : 0 < ‖y‖ := hR₁_pos.trans_le (not_lt.mp (mem_ball_zero_iff.not.mp hy.2))
      obtain ⟨_, hxy_pos, hxy_neg⟩ :=
        mem_ball_add_sub_of_lt_half hx (mem_ball_zero_iff.mp hy.1) hR₂_lt
      set a := ⟪v, y⟫_ℝ
      have ha_pos : 0 < |a| := abs_pos.mpr hy_in
      have ha_dir : |a| = |⟪v, ‖y‖⁻¹ • y⟫_ℝ| * ‖y‖ := by
        rw [real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hy_pos]
        dsimp [a]; field_simp [hy_pos.ne']
      have hdir_pos : 0 < |⟪v, ‖y‖⁻¹ • y⟫_ℝ| := by
        by_contra h0; push Not at h0
        rw [le_antisymm h0 (abs_nonneg _), zero_mul] at ha_dir; linarith
      have hb_pos : |φ (x + y) - φ x - a| ≤ (1 / 2) * M₂ * ‖y‖ ^ 2 :=
        (abs_sub_firstOrderTaylor_le_of_mem_ball hφ hx_mem hxy_pos).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
            (sq_nonneg _))
      have hb_neg : |φ x - φ (x - y) - a| ≤ (1 / 2) * M₂ * ‖y‖ ^ 2 := by
        have hm := abs_sub_firstOrderTaylor_le_of_mem_ball hφ hx_mem (z := -y)
          (by simpa [sub_eq_add_neg] using hxy_neg)
        simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at hm
        rw [show φ x - φ (x - y) - a = -(φ (x - y) - φ x - -a) by ring, abs_neg]
        exact hm.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
          (sq_nonneg _))
      have hsymm : |(φ (x + y) - φ x) - (φ x - φ (x - y))| ≤ M₂ * ‖y‖ ^ 2 := by
        rw [show (φ (x + y) - φ x) - (φ x - φ (x - y)) = φ (x + y) + φ (x - y) - 2 * φ x by ring]
        exact (abs_symm_second_diff_le_of_mem_ball hφ hx_mem hxy_pos hxy_neg).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
      by_cases hcone : M₂ * ‖y‖ ^ 2 < |a|
      · rw [show pLaplaceVec p (φ (x - y) - φ x) = -pLaplaceVec p (φ x - φ (x - y)) by
              rw [← pLaplaceVec_neg]; congr 1; ring, ← sub_eq_add_neg]
        have hsum_ge : |a| / 2 ≤ |φ (x + y) - φ x| + |φ x - φ (x - y)| := by
          have := abs_sub_abs_le_abs_sub a (φ (x + y) - φ x); rw [abs_sub_comm a] at this
          linarith [abs_nonneg (φ x - φ (x - y))]
        have ha_pow : (|a| / 2) ^ (p - 2) * ‖y‖ ^ 2 =
            2 ^ (2 - p) * |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ‖y‖ ^ p := by
          rw [ha_dir, div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
            Real.mul_rpow (abs_nonneg _) hy_pos.le, show -(p - 2) = 2 - p by ring,
            ← Real.rpow_natCast ‖y‖ 2]
          have hyp : ‖y‖ ^ (p - 2) * ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ p := by
            rw [← Real.rpow_add hy_pos]; ring_nf
          linear_combination 2 ^ (2 - p) * |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * hyp
        refine ((abs_pLaplaceVec_sub_le_add_rpow_mul hp hp2.le _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos ha_pos) hsum_ge (by linarith)) (by norm_num))
            hsymm (abs_nonneg _) (by positivity))).trans ?_
        rw [show 4 * (|a| / 2) ^ (p - 2) * (M₂ * ‖y‖ ^ 2) =
            4 * 2 ^ (2 - p) * M₂ * (|⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ‖y‖ ^ p) by
          linear_combination 4 * M₂ * ha_pow]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      · push Not at hcone
        have hJu : |pLaplaceVec p (φ (x + y) - φ x)| ≤ ((3 / 2) * M₂ * ‖y‖ ^ 2) ^ (p - 1) := by
          rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
          have := abs_add_le a (φ (x + y) - φ x - a); rw [add_sub_cancel] at this
          exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
        have hJv : |pLaplaceVec p (φ (x - y) - φ x)| ≤ ((3 / 2) * M₂ * ‖y‖ ^ 2) ^ (p - 1) := by
          rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs, abs_sub_comm]
          have := abs_add_le a (φ x - φ (x - y) - a); rw [add_sub_cancel] at this
          exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
        have hrpow_dir : (M₂ * ‖y‖) ^ (p - 2) ≤ |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos hdir_pos (by nlinarith [ha_dir]) (by linarith)
        have hlhs : 2 * ((3 / 2) * M₂ * ‖y‖ ^ 2) ^ (p - 1) =
            2 * (3 / 2 : ℝ) ^ (p - 1) * M₂ * ((M₂ * ‖y‖) ^ (p - 2) * ‖y‖ ^ p) := by
          rw [show (3 / 2 : ℝ) * M₂ * ‖y‖ ^ 2 = (3 / 2) * (M₂ * ‖y‖ ^ 2) by ring,
            Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hM₂_pos.le (sq_nonneg _),
            Real.mul_rpow hM₂_pos.le hy_pos.le, ← Real.rpow_natCast ‖y‖ 2,
            ← Real.rpow_mul hy_pos.le]
          have hM_pow : M₂ * M₂ ^ (p - 2) = M₂ ^ (p - 1) := by
            have := (Real.rpow_add hM₂_pos 1 (p - 2)).symm; rw [Real.rpow_one] at this
            exact (by simpa [show (1 : ℝ) + (p - 2) = p - 1 by ring] using this)
          have hy_pow : ‖y‖ ^ (p - 2) * ‖y‖ ^ p = ‖y‖ ^ ((2 : ℝ) * (p - 1)) := by
            rw [← Real.rpow_add hy_pos]; ring_nf
          calc 2 * ((3 / 2 : ℝ) ^ (p - 1) * (M₂ ^ (p - 1) * ‖y‖ ^ ((2 : ℝ) * (p - 1))))
              = 2 * (3 / 2 : ℝ) ^ (p - 1) * (M₂ * M₂ ^ (p - 2)) * (‖y‖ ^ (p - 2) * ‖y‖ ^ p) := by
                rw [hM_pow, hy_pow]; ring
            _ = _ := by ring
        calc |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|
            ≤ 2 * ((3 / 2) * M₂ * ‖y‖ ^ 2) ^ (p - 1) :=
              (abs_add_le _ _).trans ((add_le_add hJu hJv).trans_eq (by ring))
          _ ≤ 2 * (3 / 2 : ℝ) ^ (p - 1) * M₂ * (|⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ‖y‖ ^ p) := by
              rw [hlhs]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrpow_dir (Real.rpow_nonneg hy_pos.le _))
                (by positivity)
          _ ≤ g_maj y :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hint_g : IntegrableOn g_maj Ann volume := by
      let s' : ℝ := 1 - ((d : ℝ) + p)
      have hs' : s' < 1 := by
        have : 0 < (d : ℝ) + p := by positivity
        dsimp [s']; linarith
      have hexp : (Module.finrank ℝ E : ℝ) - (1 - s') * 1 = -p := by
        rw [finrank_euclideanSpace_fin]; dsimp [s']; ring
      exact ((PDE.integrableOn_ball_abs_inner_direction_rpow_div_norm hd_fin hs' one_pos hα_gt
        (fun _ ↦ hv_ne) (hR₁_pos.trans_le hR₁₂)).mono_set sdiff_subset |>.congr_fun
        (fun y _ ↦ by rw [hexp, div_eq_mul_inv, Real.rpow_neg (norm_nonneg y), inv_inv])
        (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)).const_mul K_pt
    have hInt_lhs : IntegrableOn
        (fun y ↦ |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|)
        Ann volume := by
      have hball := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp
        (hφ.of_le (by norm_num)) hx hR₂_lt
      have hball_neg : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x - y) - φ x))
          (Metric.ball 0 R₂) volume := by
        have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (MeasurableEquiv.neg _).measurableEmbedding).mpr hball
        rw [show (fun y : E ↦ -y) ⁻¹' Metric.ball 0 R₂ = Metric.ball 0 R₂ by ext; simp] at h1
        exact h1.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet
      exact IntegrableOn.mono_set (hball.add hball_neg).abs sdiff_subset
    have hint_S_le := (setIntegral_mono_set hInt_lhs (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ (symmDiff_ball_tilingBall_subset_annulus hh0 hr0))).trans
      (integral_mono_ae hInt_lhs hint_g hpt_ae)
    have hdp_nn : 0 ≤ (d : ℝ) + p - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hR₂_pow : R₂ ^ ((d : ℝ) + p - 1) ≤ κ ^ ((d : ℝ) + p - 1) * r ^ ((d : ℝ) + p - 1) :=
      (Real.rpow_le_rpow (hR₁_pos.trans_le hR₁₂).le hR₂_le hdp_nn).trans_eq
        (Real.mul_rpow hκ_pos.le hr0.le)
    calc ∫ y in S_diff, |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|
        ≤ K_pt * ∫ y in Ann, (|⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ‖y‖ ^ p) := by
          dsimp [g_maj] at hint_S_le; rwa [integral_const_mul] at hint_S_le
      _ ≤ K_pt * (C_sph * (κ ^ ((d : ℝ) + p - 1) * r ^ ((d : ℝ) + p - 1)) * (Real.sqrt d * h)) := by
          refine mul_le_mul_of_nonneg_left ((integral_annulus_abs_inner_direction_rpow_mul_norm_le
            hd hR₁_pos hR₁₂ hα_gt (by positivity) (fun _ ↦ hv_ne)).trans ?_)
            (by dsimp [K_pt]; positivity)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hgrad hv_norm (by linarith))
            (mul_nonneg (PDE.toSphere_real_univ_pos hd_fin).le
              (PDE.unitSphereProjMoment_pos hd_fin hα_gt).le)) hR₂_pow
            (Real.rpow_nonneg (hR₁_pos.trans_le hR₁₂).le _) hCsph_pos.le)
            hdiff_le (sub_nonneg.mpr hR₁₂) (by positivity)
      _ = C * r ^ (p + (d : ℝ) - 1) * h := by
          dsimp [C]; rw [show (d : ℝ) + p - 1 = p + (d : ℝ) - 1 by ring]; ring

private theorem abs_symmBallIntegral_sub_tilingBallIntegral_le_half_symmDiff {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R r h : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    (hrR : r < R / (2 * (1 + Real.sqrt d / 8))) (hh0 : 0 < h) (hh_le : h ≤ r / 4)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ (R / 2)) :
    |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| ≤
      (1 / 2) * ∫ y in symmDiff (Metric.ball 0 r) (tilingBall h r),
        |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| := by
  obtain ⟨_, _, _, hR₂_lt, _⟩ := annulus_params_of_le_quarter (d := d) hh0 hh_le hrR
  let R₂ : ℝ := r + (Real.sqrt d / 2) * h
  have hint_pos := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ hx hR₂_lt
  have hint_neg : IntegrableOn (fun y ↦ pLaplaceVec p (φ (x - y) - φ x))
      (Metric.ball 0 R₂) volume := by
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hint_pos
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' Metric.ball 0 R₂ = Metric.ball 0 R₂ by
      ext; simp] at h1
    exact h1.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet
  rw [symmBallIntegral_def, tilingBallIntegral_def, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
  exact mul_le_mul_of_nonneg_left (abs_setIntegral_sub_le_symmDiff isOpen_ball.measurableSet
    (measurableSet_tilingBall h r)
    (Metric.ball_subset_ball (le_add_of_nonneg_right (by positivity)))
    (tilingBall_subset_ball hh0 r) (hint_pos.add hint_neg)) (by norm_num)

/-- First part of the near-origin ball quadrature lemma (`|symmBallIntegral - tilingBallIntegral|`):
sharp `O(r^{p+d-1} h)` bound when `2 ≤ p` or `0 < gradInfNorm (ball x₀ R) φ`. -/
theorem abs_symmBallIntegral_sub_tilingBallIntegral_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| ≤
          C * r ^ (p + (d : ℝ) - 1) * h := by
  obtain ⟨C, hC_pos, hshell⟩ := integral_symmDiff_ball_tilingBall_le hd hp hR hφ hreg
  refine ⟨C / 2, half_pos hC_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  exact ((abs_symmBallIntegral_sub_tilingBallIntegral_le_half_symmDiff hp (hφ.of_le (by norm_num))
    hrR hh0 hh_le hx).trans
    (mul_le_mul_of_nonneg_left (hshell hr0 hrR hh0 hh_le hx) (by norm_num))).trans_eq (by ring)

/-- Unconditional `O(r^{p+d-2} h)` bound on `|symmBallIntegral - tilingBallIntegral|` valid for all
`1 < p` without non-criticality assumptions. -/
theorem abs_symmBallIntegral_sub_tilingBallIntegral_unif_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |symmBallIntegral p φ r x - tilingBallIntegral p φ h r x| ≤
          C * r ^ (p + (d : ℝ) - 2) * h := by
  obtain ⟨C, hC_pos, hshell⟩ := integral_symmDiff_ball_tilingBall_unif_le hd hp hφ
  refine ⟨C / 2, half_pos hC_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  exact ((abs_symmBallIntegral_sub_tilingBallIntegral_le_half_symmDiff hp (hφ.of_le (by norm_num))
    hrR hh0 hh_le hx).trans
    (mul_le_mul_of_nonneg_left (hshell hr0 hrR hh0 hh_le hx) (by norm_num))).trans_eq (by ring)


end NearOriginQuadrature

end Papers.arxiv_2303_02502

end
