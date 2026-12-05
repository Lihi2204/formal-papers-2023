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

public import PaperLib.Geometry.Integral.HadwigerValuation
public import PaperLib.Geometry.Polygon.Basic
public import Papers.arxiv_2308_01753.PlanarLP

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Crofton Perimeter, Mean-Width Identity, and Polygonal Circumference

Formalization of the two-dimensional perimeter–mean-width identity (Section 3.2, line 305) and
the geometric circumference identification for the 2D linear program (Section 7, line 1381) of
Sande and Wind, *"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`), under standard
Lean axioms:

- **Cauchy's 2D perimeter–mean-width formula**: connects `croftonPerimeter` from
  `PaperLib.Geometry.Integral.HadwigerValuation` to `meanWidth` (`2 * K.meanRadius`) via
  `croftonPerimeter_coe_eq_pi_mul_meanWidth` (`croftonPerimeter K = π * meanWidth K`) and shows
  that continuous minimal mean width in 2D minimizes `croftonPerimeter`
  (`sInf_croftonPerimeter_contFeasible`).
- **Crossing-point polygon and outer intersection hull**: packages vertices `crossingPoint θ B`
  as `crossingPointPolygon θ B : Polygon (EuclideanSpace ℝ (Fin 2)) m`, equates its metric
  perimeter `Polygon.perimeter` to `∑ i, sideLength θ B i`
  (`perimeter_crossingPointPolygon_eq_sum_sideLength`), and identifies its convex hull
  `Polygon.hull ℝ` with `BPrime (fun j ↦ planarUnitDir (θ j)) B` under
  `IsOrderedPlanarMesh θ` and `∀ i, 0 ≤ sideLength θ B i`
  (`hull_crossingPointPolygon_eq_BPrime`).
- **2D LP circumference equivalence**: proves
  `croftonPerimeter (BPrime ...) = ∑ i, sideLength θ B i`
  (`croftonPerimeter_BPrime_eq_sum_sideLength`) and links uniform-grid 2D LP optimality directly to
  minimization of `croftonPerimeter (BPrime ...)`
  (`isLP2DOptimal_uniform_iff_min_croftonPerimeter`).

## Main declarations

- `croftonPerimeter_coe_eq_pi_mul_meanWidth`, `croftonPerimeter_coe_eq_two_pi_mul_meanRadius`,
  `sInf_croftonPerimeter_contFeasible`.
- `crossingPointPolygon`, `perimeter_crossingPointPolygon_eq_sum_sideLength`,
  `hull_crossingPointPolygon_eq_BPrime`.
- `croftonPerimeter_BPrime_eq_sum_sideLength`,
  `croftonPerimeter_BPrime_eq_perimeter_crossingPointPolygon`,
  `isLP2DOptimal_uniform_iff_min_croftonPerimeter`
  (all in `Papers.«arxiv-2308.01753»`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Section 3.2 (line 305): `croftonPerimeter_coe_eq_pi_mul_meanWidth`,
  `croftonPerimeter_coe_eq_two_pi_mul_meanRadius`, `sInf_croftonPerimeter_contFeasible`.
- Section 7 (`\label{eq:L_i}`, lines 1248–1259 & 1381–1393): `crossingPointPolygon`,
  `perimeter_crossingPointPolygon_eq_sum_sideLength`, `hull_crossingPointPolygon_eq_BPrime`,
  `croftonPerimeter_BPrime_eq_sum_sideLength`,
  `croftonPerimeter_BPrime_eq_perimeter_crossingPointPolygon`,
  `isLP2DOptimal_uniform_iff_min_croftonPerimeter`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2308_01753

/-! ### 1. Cauchy's 2D Perimeter–Mean-Width Identity -/

section CroftonMeanWidth

private lemma uniformSphereMeasure_finTwo_eq_integral'
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (planarUnitDir θ) := by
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

private lemma polarUnitVec_eq_planarUnitDir (θ : ℝ) :
    polarUnitVec θ = (planarUnitDir θ).1 := by
  ext i
  fin_cases i <;> rfl

private lemma lineProjCoord_complexEuclideanEquiv_symm_eq_inner (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineProjCoord θ (complexEuclideanEquiv.symm x) = ⟪x, (planarUnitDir θ).1⟫_ℝ := by
  rw [lineProjCoord_eq_inner_polarUnitVec, complexEuclideanEquiv.apply_symm_apply,
    polarUnitVec_eq_planarUnitDir, real_inner_comm]

private lemma image_inner_convexBody_eq_Icc (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫_ℝ) '' (K : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Icc (-K.innerSupportFun (-u)) (K.innerSupportFun u) := by
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪x, u⟫_ℝ
      map_add' := fun x y ↦ inner_add_left x y u
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, smul_eq_mul, real_inner_smul_left] }
  have hconv : Convex ℝ ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫_ℝ) ''
      (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K.convex.linear_image φ
  obtain ⟨p_max, hp_max_mem, hp_max_eq⟩ := K.exists_mem_inner_eq_innerSupportFun u
  obtain ⟨p_min, hp_min_mem, hp_min_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  have hhi : K.innerSupportFun u ∈ (fun x ↦ ⟪x, u⟫_ℝ) '' (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨p_max, hp_max_mem, hp_max_eq⟩
  have hlo : -K.innerSupportFun (-u) ∈
      (fun x ↦ ⟪x, u⟫_ℝ) '' (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨p_min, hp_min_mem, ?_⟩
    rw [← hp_min_eq, inner_neg_right, neg_neg]
  refine Set.Subset.antisymm ?_ (hconv.ordConnected.out hlo hhi)
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ⟪x, u⟫_ℝ ≤ K.innerSupportFun u := K.inner_le_innerSupportFun u hx
  have h2 : ⟪x, -u⟫_ℝ ≤ K.innerSupportFun (-u) := K.inner_le_innerSupportFun (-u) hx
  rw [inner_neg_right] at h2
  exact ⟨by linarith, h1⟩

private lemma neg_innerSupportFun_neg_le (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    -K.innerSupportFun (-u) ≤ K.innerSupportFun u := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have h1 : ⟪x₀, u⟫_ℝ ≤ K.innerSupportFun u := K.inner_le_innerSupportFun u hx₀
  have h2 : ⟪x₀, -u⟫_ℝ ≤ K.innerSupportFun (-u) := K.inner_le_innerSupportFun (-u) hx₀
  rw [inner_neg_right] at h2
  linarith

private lemma continuous_planarUnitDir_coe : Continuous fun θ : ℝ ↦ (planarUnitDir θ).1 := by
  have heq : (fun θ : ℝ ↦ (planarUnitDir θ).1) =
      fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

private lemma continuous_planarUnitDir :
    Continuous (planarUnitDir : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  continuous_planarUnitDir_coe.subtype_mk _

/-- Crofton perimeter of a planar convex body `K` equals the integral of its directional width
`H_K(u(θ)) + H_K(-u(θ))` over `θ ∈ [0, π]`. -/
theorem croftonPerimeter_coe_eq_integral_width (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ θ in Set.Icc 0 Real.pi,
        (K.innerSupportFun (planarUnitDir θ).1 + K.innerSupportFun (-(planarUnitDir θ).1)) := by
  rw [croftonPerimeter_of_isCompact_convex K.isCompact K.convex,
    favardLength_eq_integral_of_isCompact
      (K.isCompact.image complexEuclideanEquiv.symm.continuous),
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  have himg :
      lineProjCoord θ '' (complexEuclideanEquiv.symm '' (K : Set (EuclideanSpace ℝ (Fin 2)))) =
        Set.Icc (-K.innerSupportFun (-(planarUnitDir θ).1))
          (K.innerSupportFun (planarUnitDir θ).1) := by
    rw [← Set.image_comp]
    calc (lineProjCoord θ ∘ complexEuclideanEquiv.symm) '' (K : Set (EuclideanSpace ℝ (Fin 2)))
        = (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, (planarUnitDir θ).1⟫_ℝ) ''
            (K : Set (EuclideanSpace ℝ (Fin 2))) :=
          Set.image_congr fun x _ ↦ lineProjCoord_complexEuclideanEquiv_symm_eq_inner θ x
      _ = Set.Icc (-K.innerSupportFun (-(planarUnitDir θ).1))
            (K.innerSupportFun (planarUnitDir θ).1) :=
          image_inner_convexBody_eq_Icc K (planarUnitDir θ).1
  rw [himg, Real.volume_real_Icc_of_le (neg_innerSupportFun_neg_le K (planarUnitDir θ).1)]
  ring

/-- **Cauchy's 2D perimeter–mean-width identity** (Section 3.2): for every planar convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 2))`, its Crofton perimeter equals `π * meanWidth K`. -/
theorem croftonPerimeter_coe_eq_pi_mul_meanWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi * meanWidth K := by
  let w : ℝ → ℝ := fun θ ↦
    K.innerSupportFun (planarUnitDir θ).1 + K.innerSupportFun (-(planarUnitDir θ).1)
  have hw_cont : Continuous w :=
    (K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe).add
      (K.continuous_innerSupportFun.comp continuous_planarUnitDir_coe.neg)
  have hw_per : Function.Periodic w Real.pi := fun θ ↦ by
    have hpi : (planarUnitDir (θ + Real.pi)).1 = -(planarUnitDir θ).1 := by
      ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
    dsimp only [w]
    rw [hpi, neg_neg, add_comm]
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), w θ = ∫ θ in (0 : ℝ)..Real.pi, w θ := by
    have h := hw_per.intervalIntegral_add_eq 0 Real.pi
    rw [zero_add, ← two_mul] at h
    exact h.symm
  have htwo_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ =
      2 * ∫ θ in Set.Icc 0 Real.pi, w θ := by
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ =
        (∫ θ in (0 : ℝ)..Real.pi, w θ) + ∫ θ in Real.pi..(2 * Real.pi), w θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)).symm
    have hset : ∫ θ in (0 : ℝ)..Real.pi, w θ = ∫ θ in Set.Icc 0 Real.pi, w θ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    rw [hsplit, hshift, hset, two_mul]
  have hW_cont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      K.innerSupportFun u.1 + K.innerSupportFun (-u.1) :=
    K.continuous_innerSupportFun_on_sphere.add
      (K.continuous_innerSupportFun.comp continuous_subtype_val.neg)
  have hmw : meanWidth K = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ := by
    rw [meanWidth_eq_integral_width]
    exact uniformSphereMeasure_finTwo_eq_integral' _ hW_cont
  rw [hmw, htwo_pi, ← croftonPerimeter_coe_eq_integral_width K]
  field_simp [Real.pi_ne_zero]

/-- In two dimensions, the Crofton perimeter of `K` equals `2 * π * K.meanRadius`. -/
theorem croftonPerimeter_coe_eq_two_pi_mul_meanRadius
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) = 2 * Real.pi * K.meanRadius := by
  rw [croftonPerimeter_coe_eq_pi_mul_meanWidth, meanWidth_def]
  ring

/-- The infimum of `croftonPerimeter` over `contFeasible C` in 2D equals `2 * π * contOptVal C`. -/
theorem sInf_croftonPerimeter_contFeasible
    {C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hC : Continuous C) :
    sInf {r : ℝ | ∃ K ∈ contFeasible C,
        croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) = r} =
      2 * Real.pi * contOptVal C := by
  let S : Set ℝ := {r : ℝ | ∃ K ∈ contFeasible C,
    croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) = r}
  have hne_cont : (ConvexBody.meanRadius '' contFeasible C).Nonempty := by
    obtain ⟨K, hK⟩ := contFeasible_nonempty_of_continuous hC
    exact ⟨K.meanRadius, K, hK, rfl⟩
  have hne_S : S.Nonempty := by
    obtain ⟨K, hK⟩ := contFeasible_nonempty_of_continuous hC
    exact ⟨croftonPerimeter (K : Set _), K, hK, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' Real.two_pi_pos]
    refine le_csInf hne_cont ?_
    rintro _ ⟨K, hK, rfl⟩
    rw [div_le_iff₀' Real.two_pi_pos, ← croftonPerimeter_coe_eq_two_pi_mul_meanRadius K]
    exact csInf_le ⟨0, fun _ ⟨K', _, hr⟩ ↦
      hr ▸ croftonPerimeter_coe_eq_two_pi_mul_meanRadius K' ▸
        mul_nonneg Real.two_pi_pos.le (meanRadius_nonneg K')⟩ ⟨K, hK, rfl⟩
  · refine le_csInf hne_S ?_
    rintro _ ⟨K, hK, rfl⟩
    rw [croftonPerimeter_coe_eq_two_pi_mul_meanRadius K]
    exact mul_le_mul_of_nonneg_left (contOptVal_le_meanRadius hK) Real.two_pi_pos.le

end CroftonMeanWidth

/-! ### 2. Crossing-Point Polygons, Convex Hulls, and 2D LP Circumference -/

section PlanarPolygonPerimeter

private lemma finRotate_eq_cyclicSucc {m : ℕ} (_hm : 0 < m) (i : Fin m) :
    finRotate m i = cyclicSucc i := by
  ext
  change (finRotate m i : ℕ) = (i.1 + 1) % m
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (lt_of_le_of_ne i.isLt h)).symm

/-- The planar `m`-gon whose vertices are the consecutive hyperplane crossing points
`crossingPoint θ B`. -/
@[expose] def crossingPointPolygon {m : ℕ} (θ : Fin m → ℝ) (B : Fin m → ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) m :=
  ⟨crossingPoint θ B⟩

/-- Definitional unfolding of `crossingPointPolygon`. -/
theorem crossingPointPolygon_def {m : ℕ} (θ : Fin m → ℝ) (B : Fin m → ℝ) :
    crossingPointPolygon θ B = ⟨crossingPoint θ B⟩ := rfl

/-- Vertex evaluation of `crossingPointPolygon`. -/
@[simp, grind =]
theorem crossingPointPolygon_apply {m : ℕ} (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    crossingPointPolygon θ B i = crossingPoint θ B i := rfl

/-- When `IsOrderedPlanarMesh θ` and `∀ i, 0 ≤ sideLength θ B i`, the metric perimeter of
`crossingPointPolygon θ B` equals `∑ i, sideLength θ B i`. -/
theorem perimeter_crossingPointPolygon_eq_sum_sideLength {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ i, 0 ≤ sideLength θ B i) :
    (crossingPointPolygon θ B).perimeter = ∑ i : Fin m, sideLength θ B i := by
  rw [Polygon.perimeter_def]
  have hedge : ∀ i : Fin m, (crossingPointPolygon θ B).edgeLength (cyclicPred i) =
      sideLength θ B i := fun i ↦ by
    rw [Polygon.edgeLength_def, crossingPointPolygon_apply, crossingPointPolygon_apply,
      finRotate_eq_cyclicSucc hθ.pos, cyclicSucc_cyclicPred, dist_comm, dist_eq_norm,
      norm_crossingPoint_sub_eq hθ (hL i)]
  calc ∑ i : Fin m, (crossingPointPolygon θ B).edgeLength i
      = ∑ i : Fin m, (crossingPointPolygon θ B).edgeLength (cyclicPred i) :=
        (Equiv.sum_comp (cyclicSuccEquiv m).symm _).symm
    _ = ∑ i : Fin m, sideLength θ B i := Finset.sum_congr rfl fun i _ ↦ hedge i

private lemma planarUnitDir_eq_conic_of_mem_Icc {α θ₀ θ₁ : ℝ} (h₀ : θ₀ ≤ α) (h₁ : α ≤ θ₁)
    (hgap_pos : 0 < θ₁ - θ₀) (hgap_lt : θ₁ - θ₀ < Real.pi) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (planarUnitDir α).1 = a • (planarUnitDir θ₀).1 + b • (planarUnitDir θ₁).1 := by
  have hsin_pos : 0 < Real.sin (θ₁ - θ₀) := Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt
  let a : ℝ := Real.sin (θ₁ - α) / Real.sin (θ₁ - θ₀)
  let b : ℝ := Real.sin (α - θ₀) / Real.sin (θ₁ - θ₀)
  have ha : 0 ≤ a := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    hsin_pos.le
  have hb : 0 ≤ b := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    hsin_pos.le
  refine ⟨a, b, ha, hb, ?_⟩
  ext k
  fin_cases k
  · change (planarUnitDir α).1 0 = a * (planarUnitDir θ₀).1 0 + b * (planarUnitDir θ₁).1 0
    simp only [planarUnitDir_zero_coord, a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsin_pos.ne',
      Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · change (planarUnitDir α).1 1 = a * (planarUnitDir θ₀).1 1 + b * (planarUnitDir θ₁).1 1
    simp only [planarUnitDir_one_coord, a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsin_pos.ne',
      Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring

private lemma cyclicNext_eq {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    cyclicNext θ i =
      if i.1 + 1 = m then θ (cyclicSucc i) + 2 * Real.pi else θ (cyclicSucc i) := rfl

private lemma planarUnitDir_cyclicNext_eq {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    planarUnitDir (cyclicNext θ i) = planarUnitDir (θ (cyclicSucc i)) := by
  rw [cyclicNext_eq]
  split_ifs
  · exact planarUnitDir_add_two_pi _
  · rfl

private lemma planarTangentDir_cyclicNext_eq {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    planarTangentDir (cyclicNext θ i) = planarTangentDir (θ (cyclicSucc i)) := by
  rw [cyclicNext_eq]
  split_ifs
  · exact planarTangentDir_add_two_pi _
  · rfl

private lemma inner_le_crossingPoint_of_mem_Icc {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} {i : Fin m} {α : ℝ}
    (hα_lo : θ i ≤ α) (hα_hi : α ≤ cyclicNext θ i)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ BPrime (fun j ↦ planarUnitDir (θ j)) B) :
    ⟪x, (planarUnitDir α).1⟫_ℝ ≤ ⟪crossingPoint θ B i, (planarUnitDir α).1⟫_ℝ := by
  obtain ⟨a, b, ha, hb, hcomb⟩ := planarUnitDir_eq_conic_of_mem_Icc hα_lo hα_hi
    (hθ.cyclicGap_pos i) (hθ.cyclicGap_lt_pi i)
  rw [planarUnitDir_cyclicNext_eq] at hcomb
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hx1 : ⟪x, (planarUnitDir (θ i)).1⟫_ℝ ≤ B i := by
    rw [real_inner_comm]; exact mem_BPrime.mp hx i
  have hx2 : ⟪x, (planarUnitDir (θ (cyclicSucc i))).1⟫_ℝ ≤ B (cyclicSucc i) := by
    rw [real_inner_comm]; exact mem_BPrime.mp hx (cyclicSucc i)
  have hc1 : ⟪crossingPoint θ B i, (planarUnitDir (θ i)).1⟫_ℝ = B i := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B i
  have hc2 : ⟪crossingPoint θ B i, (planarUnitDir (θ (cyclicSucc i))).1⟫_ℝ =
      B (cyclicSucc i) := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_next hθ B i
  rw [hc1, hc2]
  exact add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hx2 hb)

private lemma exists_arc_planarUnitDir_eq {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ (i : Fin m) (α : ℝ), θ i ≤ α ∧ α ≤ cyclicNext θ i ∧ planarUnitDir α = v := by
  classical
  have hv_norm : ‖v.1‖ = 1 := norm_eq_of_mem_sphere v
  have hv_sq : v.1 0 ^ 2 + v.1 1 ^ 2 = 1 := by
    have h2 : ‖v.1‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2
    exact h2
  have hv0_le : |v.1 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (v.1 1)]
  have hv0_mem := abs_le.mp hv0_le
  have hcos : Real.cos (Real.arccos (v.1 0)) = v.1 0 := Real.cos_arccos hv0_mem.1 hv0_mem.2
  have hsin_sq : Real.sin (Real.arccos (v.1 0)) ^ 2 = v.1 1 ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.arccos (v.1 0)); rw [hcos] at h; linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos (v.1 0)) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, planarUnitDir α₀ = v := by
    by_cases hv1 : 0 ≤ v.1 1
    · refine ⟨Real.arccos (v.1 0), Subtype.ext ?_⟩
      ext k; fin_cases k
      · simpa using hcos
      · change Real.sin (Real.arccos (v.1 0)) = v.1 1; nlinarith
    · push Not at hv1
      refine ⟨-Real.arccos (v.1 0), Subtype.ext ?_⟩
      ext k; fin_cases k
      · change Real.cos (-Real.arccos (v.1 0)) = v.1 0; rw [Real.cos_neg, hcos]
      · change Real.sin (-Real.arccos (v.1 0)) = v.1 1; rw [Real.sin_neg]; nlinarith
  let i0 : Fin m := ⟨0, hθ.pos⟩
  let k : ℤ := ⌊(α₀ - θ i0) / (2 * Real.pi)⌋
  let η : ℝ := α₀ - (k : ℝ) * (2 * Real.pi)
  have hη_dir : planarUnitDir η = v := by
    rw [← hα₀]
    have hper := planarUnitDir_add_int_mul_two_pi (-k) α₀
    have hsub : α₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = η := by
      dsimp only [η]; push_cast; ring
    rwa [hsub] at hper
  have hη_ge : θ i0 ≤ η := by
    have hle := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((α₀ - θ i0) / (2 * Real.pi)))
    dsimp only [η, k]; linarith
  have hη_lt : η < θ i0 + 2 * Real.pi := by
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((α₀ - θ i0) / (2 * Real.pi)))
    dsimp only [η, k]; linarith
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ θ j ≤ η
  have hS_ne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hη_ge⟩⟩
  let i : Fin m := S.max' hS_ne
  have hi_le : θ i ≤ η := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hlt_next : η < cyclicNext θ i := by
    rw [cyclicNext_eq]; split_ifs with hwrap
    · have hsucc0 : cyclicSucc i = i0 := by
        ext
        rw [cyclicSucc_def]
        change (i.1 + 1) % m = 0
        rw [hwrap, Nat.mod_self]
      rwa [hsucc0]
    · by_contra hle; push Not at hle
      have hle_max :=
        Finset.le_max' S (cyclicSucc i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hlt_succ : i < cyclicSucc i := by
        change i.1 < (i.1 + 1) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact absurd (lt_of_lt_of_le hlt_succ hle_max) (lt_irrefl i)
  exact ⟨i, η, hi_le, hlt_next.le, hη_dir⟩

/-- On each arc `[θ i, cyclicNext θ i]`, the support function of `BPrimeBody` equals the inner
product against the crossing point `crossingPoint θ B i` when all side lengths are nonnegative. -/
theorem innerSupportFun_BPrimeBody_eq_crossingPoint_of_mem_Icc {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k)
    (hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty)
    (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ j : Fin m, 0 < ⟪v.1, (planarUnitDir (θ j)).1⟫_ℝ)
    {i : Fin m} {α : ℝ} (hα_lo : θ i ≤ α) (hα_hi : α ≤ cyclicNext θ i) :
    (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan).innerSupportFun
        (planarUnitDir α).1 =
      ⟪crossingPoint θ B i, (planarUnitDir α).1⟫_ℝ := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx
    exact inner_le_crossingPoint_of_mem_Icc hθ hα_lo hα_hi hx
  · exact (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan).inner_le_innerSupportFun
      (planarUnitDir α).1 (mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL i)

/-- When `IsOrderedPlanarMesh θ` and `∀ i, 0 ≤ sideLength θ B i`, the convex hull
`(crossingPointPolygon θ B).hull ℝ` coincides with `BPrime (fun j ↦ planarUnitDir (θ j)) B`. -/
theorem hull_crossingPointPolygon_eq_BPrime {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    {B : Fin m → ℝ} (hL : ∀ i, 0 ≤ sideLength θ B i) :
    (crossingPointPolygon θ B).hull ℝ = BPrime (fun j ↦ planarUnitDir (θ j)) B := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def, Polygon.vertexSet_def]
    refine convexHull_min ?_ (convex_BPrime _ _)
    rintro _ ⟨i, rfl⟩
    exact mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL i
  · let _ : NeZero m := hθ.neZero
    let H : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := (crossingPointPolygon θ B).hull ℝ
        convex' := (crossingPointPolygon θ B).convex_hull ℝ
        isCompact' := (crossingPointPolygon θ B).isCompact_hull
        nonempty' := ⟨crossingPoint θ B 0, (crossingPointPolygon θ B).apply_mem_hull ℝ 0⟩ }
    intro x hx
    have hxH : x ∈ (H : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_eq_iInter_halfspaceLe H, Set.mem_iInter]
      intro v
      rw [mem_halfspaceLe, real_inner_comm]
      obtain ⟨i, α, hα_lo, hα_hi, rfl⟩ := exists_arc_planarUnitDir_eq hθ v
      exact (inner_le_crossingPoint_of_mem_Icc hθ hα_lo hα_hi hx).trans
        (H.inner_le_innerSupportFun (planarUnitDir α).1
          ((crossingPointPolygon θ B).apply_mem_hull ℝ i))
    exact hxH

private lemma intervalIntegral_split_mesh {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ α in (θ ⟨0, hθ.pos⟩)..(θ ⟨0, hθ.pos⟩ + 2 * Real.pi), g α =
      ∑ i : Fin m, ∫ α in (θ i)..(cyclicNext θ i), g α := by
  let pt : ℕ → ℝ := fun k ↦
    if hk : k < m then θ ⟨k, hk⟩ else θ ⟨0, hθ.pos⟩ + 2 * Real.pi
  have hprefix : ∀ k : ℕ, k ≤ m →
      ∫ α in (pt 0)..(pt k), g α = ∑ j ∈ Finset.range k, ∫ α in (pt j)..(pt (j + 1)), g α := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have h0 : pt 0 = θ ⟨0, hθ.pos⟩ := by simp [pt, hθ.pos]
  have hm : pt m = θ ⟨0, hθ.pos⟩ + 2 * Real.pi := by simp [pt]
  have hsum := hprefix m le_rfl
  rw [h0, hm, ← Fin.sum_univ_eq_sum_range] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt_i : pt i.1 = θ i := by simp [pt, i.isLt]
  have hpt_succ : pt (i.1 + 1) = cyclicNext θ i := by
    rw [cyclicNext_eq]
    dsimp only [pt]
    have hsucc_val : (cyclicSucc i).1 = (i.1 + 1) % m := by rw [cyclicSucc_def]
    split_ifs with hlt hwrap
    · omega
    · congr 1; ext; rw [hsucc_val, Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = m := by omega
      have hsucc0 : cyclicSucc i = ⟨0, hθ.pos⟩ := by
        ext; rw [hsucc_val, heq, Nat.mod_self]
      rw [hsucc0]
    · omega
  rw [hpt_i, hpt_succ]

private lemma integral_inner_planarUnitDir_eq_sub (X : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ∫ α in a..b, ⟪X, (planarUnitDir α).1⟫_ℝ =
      ⟪X, planarTangentDir a⟫_ℝ - ⟪X, planarTangentDir b⟫_ℝ := by
  let F : ℝ → ℝ := fun α ↦ -⟪X, planarTangentDir α⟫_ℝ
  have hF_deriv : ∀ α ∈ Set.uIcc a b,
      HasDerivAt F ⟪X, (planarUnitDir α).1⟫_ℝ α := fun α _ ↦ by
    have hF_eq : F = fun t ↦ X 0 * Real.sin t - X 1 * Real.cos t := by
      ext t
      dsimp only [F]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, planarTangentDir_zero_coord,
        planarTangentDir_one_coord]
      ring
    have hin_eq : ⟪X, (planarUnitDir α).1⟫_ℝ = X 0 * Real.cos α + X 1 * Real.sin α := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, planarUnitDir_zero_coord,
        planarUnitDir_one_coord]
      ring
    rw [hF_eq, hin_eq]
    have h1 := ((Real.hasDerivAt_sin α).const_mul (X 0)).sub
      ((Real.hasDerivAt_cos α).const_mul (X 1))
    convert h1 using 1
    ring
  have hcont : Continuous fun α ↦ ⟪X, (planarUnitDir α).1⟫_ℝ :=
    continuous_const.inner continuous_planarUnitDir_coe
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable a b)
  dsimp only [F] at hftc
  linarith

/-- **2D LP Circumference Identification (Section 7, line 1381)**: whenever `IsOrderedPlanarMesh θ`
and `∀ i, 0 ≤ sideLength θ B i`, the Crofton perimeter of `BPrime (fun j ↦ planarUnitDir (θ j)) B`
equals `∑ i, sideLength θ B i`. -/
theorem croftonPerimeter_BPrime_eq_sum_sideLength {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ i, 0 ≤ sideLength θ B i) :
    croftonPerimeter (BPrime (fun j ↦ planarUnitDir (θ j)) B) =
      ∑ i : Fin m, sideLength θ B i := by
  let hne := BPrime_nonempty_of_sideLength_nonneg hθ hL
  let hspan := positiveSpan_of_isOrderedPlanarMesh hθ
  let P := BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan
  let g : ℝ → ℝ := fun α ↦ P.innerSupportFun (planarUnitDir α).1
  have hg_cont : Continuous g := P.continuous_innerSupportFun.comp continuous_planarUnitDir_coe
  have hg_per : Function.Periodic g (2 * Real.pi) := fun α ↦ by
    dsimp only [g]
    rw [planarUnitDir_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (θ ⟨0, hθ.pos⟩)
  rw [zero_add] at hshift
  have hcrofton : croftonPerimeter (BPrime (fun j ↦ planarUnitDir (θ j)) B) =
      ∫ α in (θ ⟨0, hθ.pos⟩)..(θ ⟨0, hθ.pos⟩ + 2 * Real.pi), g α := by
    rw [← coe_BPrimeBody (hne := hne) (hspan := hspan), croftonPerimeter_coe_eq_pi_mul_meanWidth,
      meanWidth_def, ConvexBody.meanRadius_def,
      uniformSphereMeasure_finTwo_eq_integral' _ P.continuous_innerSupportFun_on_sphere, hshift]
    field_simp [Real.pi_ne_zero]
  rw [hcrofton, intervalIntegral_split_mesh hθ hg_cont]
  have harc : ∀ i : Fin m,
      ∫ α in (θ i)..(cyclicNext θ i), g α =
        ⟪crossingPoint θ B i, planarTangentDir (θ i)⟫_ℝ -
          ⟪crossingPoint θ B i, planarTangentDir (θ (cyclicSucc i))⟫_ℝ := fun i ↦ by
    have hcongr : ∫ α in (θ i)..(cyclicNext θ i), g α =
        ∫ α in (θ i)..(cyclicNext θ i), ⟪crossingPoint θ B i, (planarUnitDir α).1⟫_ℝ := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      have hle : θ i ≤ cyclicNext θ i := by
        have hpos : 0 < cyclicNext θ i - θ i := hθ.cyclicGap_pos i
        linarith
      rw [uIcc_of_le hle] at hα
      exact innerSupportFun_BPrimeBody_eq_crossingPoint_of_mem_Icc hθ hL hne hspan hα.1 hα.2
    rw [hcongr, integral_inner_planarUnitDir_eq_sub, planarTangentDir_cyclicNext_eq]
  simp_rw [harc, Finset.sum_sub_distrib]
  have hreindex : ∑ i : Fin m, ⟪crossingPoint θ B i, planarTangentDir (θ (cyclicSucc i))⟫_ℝ =
      ∑ i : Fin m, ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ := by
    refine Equiv.sum_comp (cyclicSuccEquiv m).symm
      (fun i ↦ ⟪crossingPoint θ B i, planarTangentDir (θ (cyclicSucc i))⟫_ℝ) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ (cyclicSucc (cyclicPred i)))⟫_ℝ =
      ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ
    rw [cyclicSucc_cyclicPred]
  rw [hreindex, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_sub_left, inner_crossingPoint_sub_tangentDir hθ B i]

/-- Under `IsOrderedPlanarMesh θ` and `∀ i, 0 ≤ sideLength θ B i`, the Crofton perimeter of
`BPrime` equals the metric perimeter `(crossingPointPolygon θ B).perimeter`. -/
theorem croftonPerimeter_BPrime_eq_perimeter_crossingPointPolygon {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ i, 0 ≤ sideLength θ B i) :
    croftonPerimeter (BPrime (fun j ↦ planarUnitDir (θ j)) B) =
      (crossingPointPolygon θ B).perimeter := by
  rw [croftonPerimeter_BPrime_eq_sum_sideLength hθ hL,
    perimeter_crossingPointPolygon_eq_sum_sideLength hθ hL]

/-- On a uniform planar mesh (`3 ≤ m`), minimizing the geometric `croftonPerimeter` of `BPrime`
over 2D LP feasible vectors is equivalent to `IsLP2DOptimal` with uniform weights `1 / m`. -/
theorem isLP2DOptimal_uniform_iff_min_croftonPerimeter {m : ℕ} (hm : 3 ≤ m)
    (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (B : Fin m → ℝ) :
    (IsLP2DFeasible C (uniformPlanarAngles m) B ∧
      ∀ B', IsLP2DFeasible C (uniformPlanarAngles m) B' →
        croftonPerimeter (BPrime (fun j ↦ planarUnitDir (uniformPlanarAngles m j)) B) ≤
          croftonPerimeter (BPrime (fun j ↦ planarUnitDir (uniformPlanarAngles m j)) B')) ↔
      IsLP2DOptimal C (uniformPlanarAngles m) (fun _ ↦ 1 / (m : ℝ)) B := by
  have hθ := isOrderedPlanarMesh_uniformPlanarAngles hm
  rw [← isLP2DOptimal_uniform_iff_min_perimeter hm C B]
  constructor
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, fun B' hB' ↦ ?_⟩
    rw [← croftonPerimeter_BPrime_eq_sum_sideLength hθ hB.1,
      ← croftonPerimeter_BPrime_eq_sum_sideLength hθ hB'.1]
    exact hmin B' hB'
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, fun B' hB' ↦ ?_⟩
    rw [croftonPerimeter_BPrime_eq_sum_sideLength hθ hB.1,
      croftonPerimeter_BPrime_eq_sum_sideLength hθ hB'.1]
    exact hmin B' hB'

end PlanarPolygonPerimeter

end Papers.arxiv_2308_01753

end
