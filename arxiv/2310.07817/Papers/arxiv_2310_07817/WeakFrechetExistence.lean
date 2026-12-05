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

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Geometry.Metric.HadamardBarycenter
public import Papers.arxiv_2310_07817.WeakFrechetMean

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Existence and Uniqueness of the Weak Conditional Fréchet Mean

This module formalizes Section 3.3 (`\label{sec:exist}`, `draft3.tex` lines 564–608) of
Bhattacharjee, Li, and Xue, *Nonlinear global Fréchet regression for random objects via weak
conditional expectation*: compactness existence, negative-type metric spaces and Gromov's
distance-induced RKHS embedding, Hilbert-isometric existence and uniqueness (Theorem 6), and
Hadamard / global NPC existence and uniqueness (Proposition 3).

## Main declarations

* Compactness existence: `continuous_integral_dist_sq_of_aemeasurable`,
  `continuous_weakFrechetObj_of_continuous_centeredRegOp`,
  `exists_isWeakCondFrechetMeanAt_of_continuous`, `exists_isWeakCondFrechetMeanAt_of_compact`.
* Negative-type metric spaces & Gromov kernel: `IsNegativeType`, `isNegativeType_def`,
  `isNegativeType_iff`, `isNegativeType_iff_isConditionallyNegDef`, `isNegativeType_norm_sub_sq`,
  `gromovDistanceKernel`, `gromovDistanceKernel_def`, `gromovDistanceKernel_apply`,
  `posSemidef_gromovDistanceKernel_of_isNegativeType`,
  `exists_rkhs_sqrt_dist_isometry_of_isNegativeType`,
  `exists_rkhs_isometry_of_isNegativeType_distSq`.
* Hilbert-isometric existence & uniqueness (Theorem 6):
  `weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry`,
  `isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry`,
  `existsUnique_isWeakCondFrechetMeanAt_of_isometry`,
  `weakFrechetObj_isometry_variance_ineq`.
* Hadamard (global NPC) existence & uniqueness (Proposition 3):
  `ae_existsUnique_isWeakCondFrechetMeanAt_of_hadamard`,
  `weakFrechetObj_hadamard_variance_ineq_ae`.

## Source correspondence (`draft3.tex`, Section 3.3, lines 564–608)

* Lines 567–570: `continuous_weakFrechetObj_of_continuous_centeredRegOp`,
  `exists_isWeakCondFrechetMeanAt_of_compact`.
* Lines 572–591: `IsNegativeType`, `isNegativeType_iff_isConditionallyNegDef`,
  `gromovDistanceKernel`, `posSemidef_gromovDistanceKernel_of_isNegativeType`,
  `exists_rkhs_sqrt_dist_isometry_of_isNegativeType`,
  `exists_rkhs_isometry_of_isNegativeType_distSq`.
* `\label{proposition:unique negative type}` (lines 577–584):
  `weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry`,
  `isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry`,
  `existsUnique_isWeakCondFrechetMeanAt_of_isometry`, `weakFrechetObj_isometry_variance_ineq`.
* `\label{proposition:unique npc}` (lines 598–605):
  `ae_existsUnique_isWeakCondFrechetMeanAt_of_hadamard`,
  `weakFrechetObj_hadamard_variance_ineq_ae`.

## Formalization Notes

* `draft3.tex` line 588 defines the distance kernel using `d_Y` rather than `d_Y^2`, producing an
  isometric embedding for `√d_Y` (`exists_rkhs_sqrt_dist_isometry_of_isNegativeType`) rather than
  `d_Y` (`exists_rkhs_isometry_of_isNegativeType_distSq`); see `README.md#formalization-notes`
  (Item 3) and `exists_gromovDistanceKernel_dist_not_isometry` in `ErrataRates.lean`.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 1. Compactness Existence (`draft3.tex` lines 567–570) -/

section CompactnessExistence

variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y]

/-- Under finite `P`, `[OpensMeasurableSpace Ω_Y]`, `AEMeasurable Y P`, and a finite second moment
about one reference point `y₀`, the map `y ↦ ∫ ω, dist (Y ω) y ^ 2 ∂P` is continuous. -/
theorem continuous_integral_dist_sq_of_aemeasurable [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    {Y : Ω → Ω_Y} {P : Measure Ω} [IsFiniteMeasure P] (hY : AEMeasurable Y P) {y₀ : Ω_Y}
    (hint : Integrable (fun ω ↦ dist (Y ω) y₀ ^ 2) P) :
    Continuous (fun y : Ω_Y ↦ ∫ ω, dist (Y ω) y ^ 2 ∂P) := by
  rw [continuous_iff_continuousAt]; intro y₁
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ 2 * dist (Y ω) y₀ ^ 2 + 2 * (dist y₀ y₁ + 1) ^ 2)
    (Filter.Eventually.of_forall fun _ ↦
      (((continuous_id.dist continuous_const).pow 2).measurable.comp_aemeasurable
        hY).aestronglyMeasurable)
    (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy ↦ Filter.Eventually.of_forall fun ω ↦
      by
        have hd : dist (Y ω) y ≤ dist (Y ω) y₀ + (dist y₀ y₁ + 1) := by
          linarith [dist_triangle (Y ω) y₀ y, dist_triangle_right y₀ y y₁, hy.le]
        have hnn : 0 ≤ dist (Y ω) y := dist_nonneg
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (dist (Y ω) y₀ - (dist y₀ y₁ + 1))]⟩)
    ((hint.const_mul 2).add (integrable_const _))
    (Filter.Eventually.of_forall fun _ ↦ ((continuous_const.dist continuous_id).pow 2).continuousAt)

/-- Continuity of `weakFrechetObj M X Y P hself hran x` when `y ↦ ∫ ω, dist (Y ω) y ^ 2 ∂P` and
`y ↦ centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1` are continuous. -/
theorem continuous_weakFrechetObj_of_continuous_centeredRegOp
    [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y] (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    {y₀ : Ω_Y} (hint : Integrable (fun ω ↦ dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hcont_r : Continuous
      (fun y : Ω_Y ↦ centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1))
    (x : Ω_X) :
    Continuous (weakFrechetObj M X Y P hself hran x) := by
  have h1 := continuous_integral_dist_sq_of_aemeasurable hY hint
  have h2 : Continuous (fun y : Ω_Y ↦ ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
      centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1⟫_ℝ) :=
    (innerSL ℝ (RKHS.kerFun M x 1 - RKHS.featureMean M X P)).continuous.comp hcont_r
  rw [show weakFrechetObj M X Y P hself hran x = fun y ↦ (∫ ω, dist (Y ω) y ^ 2 ∂P) +
    ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P,
      centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1⟫_ℝ from
    funext (weakFrechetObj_def M X Y P hself hran x)]
  exact h1.add h2

/-- Extreme-value existence of a weak conditional Fréchet mean on a nonempty compact space when
`weakFrechetObj M X Y P hself hran x` is continuous (`draft3.tex`, line 569). -/
theorem exists_isWeakCondFrechetMeanAt_of_continuous [CompactSpace Ω_Y] [Nonempty Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {x : Ω_X} (hcont : Continuous (weakFrechetObj M X Y P hself hran x)) :
    ∃ y₀ : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran x y₀ := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨y₀, (isWeakCondFrechetMeanAt_def M X Y P hself hran x y₀).symm ▸ hy₀⟩

/-- Compactness existence of a weak conditional Fréchet mean from finite second moment and
continuity of `y ↦ centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1`. -/
theorem exists_isWeakCondFrechetMeanAt_of_compact [CompactSpace Ω_Y] [Nonempty Ω_Y]
    [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y] (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    {y₀ : Ω_Y} (hint : Integrable (fun ω ↦ dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hcont_r : Continuous
      (fun y : Ω_Y ↦ centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1))
    (x : Ω_X) :
    ∃ y_min : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran x y_min :=
  exists_isWeakCondFrechetMeanAt_of_continuous M hself hran
    (continuous_weakFrechetObj_of_continuous_centeredRegOp M hY hint hself hran hcont_r x)

end CompactnessExistence

/-! ### 2. Negative-Type Metric Spaces & Gromov Distance Kernel (`draft3.tex` lines 572–591) -/

section NegativeType

/-- **Definition (Negative type semi-metric)** (`draft3.tex`, line 573): `(Ω_Y, ρ)` is of
negative type if `ρ` is symmetric and for all `n ≥ 2`, `z : Fin n → Ω_Y`, and `α : Fin n → ℝ`
with `∑ i, α i = 0`, `∑ i, ∑ j, α i * α j * ρ (z i) (z j) ≤ 0`. -/
def IsNegativeType (Ω_Y : Type*) (ρ : Ω_Y → Ω_Y → ℝ) : Prop :=
  (∀ x y, ρ x y = ρ y x) ∧ ∀ n : ℕ, 2 ≤ n → ∀ (z : Fin n → Ω_Y) (α : Fin n → ℝ),
    ∑ i : Fin n, α i = 0 → ∑ i : Fin n, ∑ j : Fin n, α i * α j * ρ (z i) (z j) ≤ 0

theorem isNegativeType_def (Ω_Y : Type*) (ρ : Ω_Y → Ω_Y → ℝ) :
    IsNegativeType Ω_Y ρ = ((∀ x y, ρ x y = ρ y x) ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (z : Fin n → Ω_Y) (α : Fin n → ℝ),
        ∑ i : Fin n, α i = 0 → ∑ i : Fin n, ∑ j : Fin n, α i * α j * ρ (z i) (z j) ≤ 0) := by
  rfl

@[simp, grind =]
theorem isNegativeType_iff {Ω_Y : Type*} {ρ : Ω_Y → Ω_Y → ℝ} :
    IsNegativeType Ω_Y ρ ↔ (∀ x y, ρ x y = ρ y x) ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (z : Fin n → Ω_Y) (α : Fin n → ℝ),
        ∑ i : Fin n, α i = 0 → ∑ i : Fin n, ∑ j : Fin n, α i * α j * ρ (z i) (z j) ≤ 0 := by
  rfl

/-- Exact bridge between the paper's `n ≥ 2` definition `IsNegativeType` and the canonical
`TauCeti.IsConditionallyNegDef` predicate. -/
theorem isNegativeType_iff_isConditionallyNegDef {Ω_Y : Type*} {ρ : Ω_Y → Ω_Y → ℝ} :
    IsNegativeType Ω_Y ρ ↔ TauCeti.IsConditionallyNegDef ρ := by
  rw [isNegativeType_iff, TauCeti.isConditionallyNegDef_iff]
  refine and_congr_right fun _ ↦ ⟨fun h n z α hα ↦ ?_, fun h n _ z α hα ↦ h n z α hα⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · have ha : α 0 = 0 := by simpa using hα
      simp [ha]
  · exact h n hn z α hα

/-- Any real inner-product space equipped with `‖x - y‖²` is of negative type. -/
theorem isNegativeType_norm_sub_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsNegativeType E (fun x y ↦ ‖x - y‖ ^ 2) :=
  isNegativeType_iff_isConditionallyNegDef.mpr (TauCeti.isConditionallyNegDef_norm_sub_sq (V := E))

/-- The **Gromov distance-induced kernel** (`draft3.tex`, line 588):
`κ(y, y') = (ρ y y₀ + ρ y' y₀ - ρ y y') / 2`. -/
def gromovDistanceKernel {Ω_Y : Type*} (ρ : Ω_Y → Ω_Y → ℝ) (y₀ : Ω_Y) (y y' : Ω_Y) : ℝ :=
  (ρ y y₀ + ρ y' y₀ - ρ y y') / 2

theorem gromovDistanceKernel_def {Ω_Y : Type*} (ρ : Ω_Y → Ω_Y → ℝ) (y₀ y y' : Ω_Y) :
    gromovDistanceKernel ρ y₀ y y' = (ρ y y₀ + ρ y' y₀ - ρ y y') / 2 := by rfl

@[simp, grind =]
theorem gromovDistanceKernel_apply {Ω_Y : Type*} (ρ : Ω_Y → Ω_Y → ℝ) (y₀ y y' : Ω_Y) :
    gromovDistanceKernel ρ y₀ y y' = (ρ y y₀ + ρ y' y₀ - ρ y y') / 2 := by rfl

/-- If `(Ω_Y, ρ)` is of negative type and `ρ y₀ y₀ = 0`, then `gromovDistanceKernel ρ y₀` is
positive semidefinite. -/
theorem posSemidef_gromovDistanceKernel_of_isNegativeType {Ω_Y : Type*} {ρ : Ω_Y → Ω_Y → ℝ}
    (hρ : IsNegativeType Ω_Y ρ) {y₀ : Ω_Y} (hy₀ : ρ y₀ y₀ = 0) :
    Matrix.PosSemidef (gromovDistanceKernel ρ y₀) := by
  have hcnd := isNegativeType_iff_isConditionallyNegDef.mp hρ
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun a b ↦ ?_, fun {ι : Type} _ z c ↦ ?_⟩
  · simp only [star_trivial, gromovDistanceKernel_apply, hcnd.symm a b, add_comm]
  · let S : ℝ := ∑ i : ι, c i
    let c' : Option ι → ℝ := fun o ↦ match o with | none => -S | some i => c i
    let z' : Option ι → Ω_Y := fun o ↦ match o with | none => y₀ | some i => z i
    have hsum_c' : ∑ o : Option ι, c' o = 0 := by
      simp only [Fintype.sum_option, c', S, neg_add_cancel]
    have hquad := hcnd.sum_nonpos z' hsum_c'
    have hlhs : ∑ o : Option ι, ∑ p : Option ι, c' o * c' p * ρ (z' o) (z' p) =
        -S * (∑ j : ι, c j * ρ y₀ (z j)) - S * (∑ i : ι, c i * ρ (z i) y₀) +
          ∑ i : ι, ∑ j : ι, c i * c j * ρ (z i) (z j) := by
      simp only [Fintype.sum_option, z', c', hy₀, mul_zero, zero_add, Finset.sum_add_distrib]
      have h1 : (∑ i : ι, c i * -S * ρ (z i) y₀) = -S * ∑ i : ι, c i * ρ (z i) y₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : (∑ j : ι, -S * c j * ρ y₀ (z j)) = -S * ∑ j : ι, c j * ρ y₀ (z j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring
    have hrhs : (-2 * ∑ i : ι, ∑ j : ι, c i * c j * gromovDistanceKernel ρ y₀ (z i) (z j)) =
        (∑ i : ι, ∑ j : ι, c i * c j * ρ (z i) (z j)) - S * (∑ i : ι, c i * ρ (z i) y₀) -
          S * (∑ j : ι, c j * ρ y₀ (z j)) := by
      have hterm (i j : ι) : -2 * (c i * c j * gromovDistanceKernel ρ y₀ (z i) (z j)) =
          c i * c j * ρ (z i) (z j) - (c i * ρ (z i) y₀) * c j -
            c i * (c j * ρ y₀ (z j)) := by
        rw [gromovDistanceKernel_apply, hcnd.symm y₀ (z j)]; ring
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S]; ring
    have hreal : 0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * gromovDistanceKernel ρ y₀ (z i) (z j) := by
      linarith
    refine hreal.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_trivial]; ring

/-- **Distance-kernel RKHS realization (`draft3.tex`, line 588)**: if `d` vanishes on the diagonal
and is of negative type, then `gromovDistanceKernel d y₀` generates a real scalar RKHS `H` whose
feature map `y ↦ RKHS.kerFun H y 1` satisfies
`‖RKHS.kerFun H y 1 - RKHS.kerFun H y' 1‖ = √(d y y')`. -/
theorem exists_rkhs_sqrt_dist_isometry_of_isNegativeType.{u} {Ω_Y : Type u}
    {d : Ω_Y → Ω_Y → ℝ} (hd : IsNegativeType Ω_Y d) (hd0 : ∀ y, d y y = 0) (y₀ : Ω_Y) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H Ω_Y ℝ),
      (∀ y y', RKHS.kernel H y y' 1 = gromovDistanceKernel d y₀ y y') ∧
      (∀ y y', ‖RKHS.kerFun H y 1 - RKHS.kerFun H y' 1‖ = √(d y y')) := by
  have hpsd := posSemidef_gromovDistanceKernel_of_isNegativeType hd (hd0 y₀)
  obtain ⟨H, _, _, _, _, hker⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (gromovDistanceKernel d y₀)).out 1 4).mp hpsd
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker, fun y y' ↦ ?_⟩
  have hsq : ‖RKHS.kerFun H y 1 - RKHS.kerFun H y' 1‖ ^ 2 = d y y' := by
    rw [norm_sub_sq_real, RKHS.norm_sq_kerFun_one, RKHS.norm_sq_kerFun_one,
      RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hker, hker, hker]
    simp only [gromovDistanceKernel_apply, hd0 y, hd0 y', hd.1 y' y]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Isometric RKHS realization when `d_Y^2` is of negative type** (`draft3.tex`, line 580):
if `Ω_Y` is a pseudometric space such that `(y, y') ↦ dist y y' ^ 2` is of negative type, then
`gromovDistanceKernel (fun a b ↦ dist a b ^ 2) y₀` generates a real scalar RKHS `H` whose feature
map `y ↦ RKHS.kerFun H y 1` is an `Isometry` (continuous and, on a metric space, injective). -/
theorem exists_rkhs_isometry_of_isNegativeType_distSq.{u} {Ω_Y : Type u}
    [PseudoMetricSpace Ω_Y] (hneg : IsNegativeType Ω_Y (fun y y' ↦ dist y y' ^ 2)) (y₀ : Ω_Y) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H Ω_Y ℝ),
      (∀ y y', RKHS.kernel H y y' 1 = gromovDistanceKernel (fun a b ↦ dist a b ^ 2) y₀ y y') ∧
      Isometry (fun y : Ω_Y ↦ RKHS.kerFun H y 1) := by
  obtain ⟨H, _, _, _, _, hker, hnorm⟩ := exists_rkhs_sqrt_dist_isometry_of_isNegativeType hneg
    (fun y ↦ by simp) y₀
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker,
    Isometry.of_dist_eq fun y y' ↦ ?_⟩
  rw [dist_eq_norm, hnorm, Real.sqrt_sq dist_nonneg]

end NegativeType

/-! ### 3. Theorem 6: Hilbert-Isometric Existence & Uniqueness (`draft3.tex` lines 577–584) -/

section HilbertIsometricExistence

private lemma integrable_dist_sq_of_memLp_isometry {Ω Ω_Y H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω_Y] [NormedAddCommGroup H] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → Ω_Y} {ρ : Ω_Y → H} (hρ : Isometry ρ)
    (hY2 : MemLp (fun ω ↦ ρ (Y ω)) 2 P) (y : Ω_Y) :
    Integrable (fun ω ↦ dist (Y ω) y ^ 2) P ∧ Integrable (fun ω ↦ ρ (Y ω)) P := by
  have hsub : MemLp (fun ω ↦ ρ (Y ω) - ρ y) 2 P := hY2.sub (memLp_const (ρ y))
  have hsq : Integrable (fun ω ↦ ‖ρ (Y ω) - ρ y‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  refine ⟨hsq.congr (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [← dist_eq_norm, hρ.dist_eq]), hY2.integrable one_le_two⟩

private lemma integrable_sqrt_kernel_mul_of_distSq {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω_Y] [NormedAddCommGroup H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P) {ρ : Ω_Y → H} (hρ : Isometry ρ)
    (hY2 : MemLp (fun ω ↦ ρ (Y ω)) 2 P) {y₀ : Ω_Y}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) *
      dist (Y ω) y₀ ^ 2) P) :
    (∀ y : Ω_Y, Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) *
      dist (Y ω) y ^ 2) P) ∧
    Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖ρ (Y ω)‖) P := by
  have hkm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) P := by
    simpa only [← RKHS.norm_kerFun_one] using hmeas.norm
  have hk_lp : MemLp (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hkm]
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M _)] using hdiag
  have hk1 : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1)) P :=
    hk_lp.integrable one_le_two
  have hY0_lp : MemLp (fun ω ↦ dist (Y ω) y₀) 2 P := by
    have hsub := (hY2.sub (memLp_const (ρ y₀))).norm
    exact hsub.ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.sub_apply]; rw [← dist_eq_norm, hρ.dist_eq])
  refine ⟨fun y ↦ ?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) *
        dist (Y ω) y ^ 2) P := by
      refine hkm.mul (((hY2.sub (memLp_const (ρ y))).aestronglyMeasurable.norm.pow 2).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [← dist_eq_norm, hρ.dist_eq]))
    refine ((hcross₀.const_mul 2).add (hk1.const_mul (2 * dist y₀ y ^ 2))).mono' hm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hd : dist (Y ω) y ≤ dist (Y ω) y₀ + dist y₀ y := dist_triangle _ _ _
    have hsq : dist (Y ω) y ^ 2 ≤ 2 * dist (Y ω) y₀ ^ 2 + 2 * dist y₀ y ^ 2 := by
      have h0 : 0 ≤ dist (Y ω) y := dist_nonneg
      nlinarith [sq_nonneg (dist (Y ω) y₀ - dist y₀ y)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
    have hm' := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (RKHS.kernel M (X ω) (X ω) 1))
    dsimp only [Pi.add_apply]; linarith
  · have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) *
        ‖ρ (Y ω)‖) P := hkm.mul hY2.norm.aestronglyMeasurable
    refine ((hk_lp.integrable_mul hY0_lp).add (hk1.const_mul ‖ρ y₀‖)).mono' hm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hn : ‖ρ (Y ω)‖ ≤ dist (Y ω) y₀ + ‖ρ y₀‖ := by
      simpa only [← dist_eq_norm, hρ.dist_eq] using norm_le_norm_sub_add (ρ (Y ω)) (ρ y₀)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    have hm' := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (RKHS.kernel M (X ω) (X ω) 1))
    dsimp only [Pi.add_apply, Pi.mul_apply]; linarith

private lemma integrable_rankOne_kerFun_sub_mean {Ω Ω_X V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {W : Ω → V} {P : Measure Ω}
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hmeasW : AEStronglyMeasurable W P)
    (hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖W ω‖) P)
    (hW : Integrable W P) : Integrable (fun ω ↦
      InnerProductSpace.rankOne ℝ (RKHS.kerFun M (X ω) 1 - RKHS.featureMean M X P) (W ω)) P := by
  set mX := RKHS.featureMean M X P
  refine (hcross.add (hW.norm.const_mul ‖mX‖)).mono' ((InnerProductSpace.rankOne ℝ (E := M)
    (F := V)).aestronglyMeasurable_comp₂ (hmeas.sub aestronglyMeasurable_const) hmeasW)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖RKHS.kerFun M (X ω) 1 - mX‖ ≤ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) + ‖mX‖ := by
    simpa [RKHS.norm_kerFun_one] using norm_sub_le (RKHS.kerFun M (X ω) 1) mX
  rw [InnerProductSpace.norm_rankOne]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (W ω))).trans_eq (add_mul _ _ _)

private lemma centeredCrossCovOp_dist_sq_sub_eq_of_isometry {Ω Ω_X Ω_Y H : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY2 : MemLp (fun ω ↦ ρ (Y ω)) 2 P) {y₀ : Ω_Y}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) *
      dist (Y ω) y₀ ^ 2) P) (y : Ω_Y) :
    RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P 1 =
      RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y₀ ^ 2) P 1 -
        (2 : ℝ) • RKHS.centeredCrossCovOp M X (fun ω ↦ ρ (Y ω)) P (ρ y - ρ y₀) := by
  obtain ⟨hcross_all, hcross_ρ⟩ :=
    integrable_sqrt_kernel_mul_of_distSq M hmeas hdiag hρ hY2 hcross₀
  have hdist_int := fun z ↦ (integrable_dist_sq_of_memLp_isometry hρ hY2 z).1
  have hY_int := (integrable_dist_sq_of_memLp_isometry hρ hY2 y₀).2
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  have hcc_y := integrable_rankOne_kerFun_sub_mean M hmeas (hdist_int y).aestronglyMeasurable
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hcross_all y) (hdist_int y)
  have hcc_y₀ := integrable_rankOne_kerFun_sub_mean M hmeas (hdist_int y₀).aestronglyMeasurable
    (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hcross₀) (hdist_int y₀)
  have hcc_ρ := integrable_rankOne_kerFun_sub_mean M hmeas hY2.aestronglyMeasurable hcross_ρ hY_int
  set mX := RKHS.featureMean M X P
  set v : H := ρ y - ρ y₀
  have h0 : Integrable (fun ω ↦ dist (Y ω) y₀ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    ((apply ℝ M (1 : ℝ)).integrable_comp hcc_y₀).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [apply_apply, rankOne_apply, RCLike.inner_apply, conj_trivial, one_mul])
  have h1 : Integrable (fun ω ↦ (2 * ⟪ρ (Y ω), v⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    (((apply ℝ M v).integrable_comp hcc_ρ).smul (2 : ℝ)).congr (Filter.Eventually.of_forall
      fun ω ↦ by dsimp only [Pi.smul_apply]; rw [apply_apply, rankOne_apply, smul_smul])
  let c : ℝ := 2 * ⟪ρ y₀, v⟫_ℝ + ‖v‖ ^ 2
  have h2 : Integrable (fun ω ↦ c • (RKHS.kerFun M (X ω) 1 - mX)) P :=
    (hker.sub (integrable_const mX)).smul c
  have hz : ∫ ω, c • (RKHS.kerFun M (X ω) 1 - mX) ∂P = 0 := by
    rw [integral_smul, integral_sub hker (integrable_const mX), integral_const, probReal_univ,
      one_smul]; dsimp only [mX]; rw [← RKHS.featureMean_def, sub_self, smul_zero]
  have hid (ω : Ω) : dist (Y ω) y ^ 2 =
      (dist (Y ω) y₀ ^ 2 - 2 * ⟪ρ (Y ω), v⟫_ℝ) + c := by
    rw [← hρ.dist_eq (Y ω) y, ← hρ.dist_eq (Y ω) y₀, dist_eq_norm, dist_eq_norm,
      show ρ (Y ω) - ρ y = (ρ (Y ω) - ρ y₀) - v by dsimp [v]; abel, norm_sub_sq_real,
      inner_sub_left]
    dsimp only [c]; ring
  rw [RKHS.centeredCrossCovOp_real_apply_one M hker hcc_y,
    RKHS.centeredCrossCovOp_real_apply_one M hker hcc_y₀,
    RKHS.centeredCrossCovOp_eq_uncentered_right M hker hcc_ρ,
    ContinuousLinearMap.integral_apply hcc_ρ v]
  simp_rw [hid, add_smul, sub_smul]
  have hsub01 : ∫ ω, (dist (Y ω) y₀ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) -
      (2 * ⟪ρ (Y ω), v⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) ∂P =
      (∫ ω, dist (Y ω) y₀ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) ∂P) -
        ∫ ω, (2 * ⟪ρ (Y ω), v⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX) ∂P :=
    integral_sub h0 h1
  have hadd012 : ∫ ω, ((dist (Y ω) y₀ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) -
      (2 * ⟪ρ (Y ω), v⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) +
        c • (RKHS.kerFun M (X ω) 1 - mX)) ∂P =
      (∫ ω, (dist (Y ω) y₀ ^ 2 • (RKHS.kerFun M (X ω) 1 - mX) -
        (2 * ⟪ρ (Y ω), v⟫_ℝ) • (RKHS.kerFun M (X ω) 1 - mX)) ∂P) +
        ∫ ω, c • (RKHS.kerFun M (X ω) 1 - mX) ∂P :=
    integral_add (h0.sub h1) h2
  rw [show RKHS.featureMean M X P = mX from rfl, hadd012, hsub01, hz, add_zero,
    ← integral_smul (2 : ℝ)]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [rankOne_apply, smul_smul]))

private lemma add_le_of_forall_Ioo_add_one_sub_mul_le' {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c; set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans_eq
    (by field_simp [hbpos.ne'])
  linarith [h t ⟨ht0, ht1⟩]

section IsometricPseudo
variable {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
  {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
  (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
  (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
  {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY2 : MemLp (fun ω ↦ ρ (Y ω)) 2 P) {y₀ : Ω_Y}
  (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y₀ ^ 2) P)
  (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
    LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
  {R_XY : H →L[ℝ] M}
  (hsol : ∀ α : H, RKHS.centeredCovOp M X P (R_XY α) =
    RKHS.centeredCrossCovOp M X (fun ω ↦ ρ (Y ω)) P α)
  (hmem : ∀ α : H, R_XY α ∈
    (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
include hmeas hdiag hρ hY2 hcross₀ hself hran hsol hmem

/-- **Hilbert-isometric variance identity for `weakFrechetObj`**: along any isometry `ρ : Ω_Y → H`
(without assuming `0 ∈ Set.range ρ`),
`weakFrechetObj M X Y P hself hran x y - weakFrechetObj M X Y P hself hran x y₀ =
  ‖ρ y - m_H(x)‖² - ‖m_H(x) - ρ y₀‖²`, where `m_H(x) = weakCondExpAt R_XY X (ρ ∘ Y) P x`. -/
theorem weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry (x : Ω_X) (y : Ω_Y) :
    weakFrechetObj M X Y P hself hran x y - weakFrechetObj M X Y P hself hran x y₀ =
      ‖ρ y - weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x‖ ^ 2 -
        ‖weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x - ρ y₀‖ ^ 2 := by
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  have hdist0 := (integrable_dist_sq_of_memLp_isometry hρ hY2 y₀).1
  have hY_int := (integrable_dist_sq_of_memLp_isometry hρ hY2 y₀).2
  set m : H := weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x
  set v : H := ρ y - ρ y₀
  have hreg : centeredRegOp M X (fun ω ↦ dist (Y ω) y ^ 2) P hself (hran y) 1 =
      centeredRegOp M X (fun ω ↦ dist (Y ω) y₀ ^ 2) P hself (hran y₀) 1 - (2 : ℝ) • R_XY v := by
    symm; refine eq_centeredRegOp_of_mem_closure_of_apply_eq M X (fun ω ↦ dist (Y ω) y ^ 2) P
      hself (hran y) (Submodule.sub_mem _ (centeredRegOp_mem_closure M X _ P hself (hran y₀) 1)
        (Submodule.smul_mem _ 2 (hmem v))) ?_
    rw [map_sub, map_smul, centeredCovOp_apply_centeredRegOp, hsol v]
    exact (centeredCrossCovOp_dist_sq_sub_eq_of_isometry M hmeas hdiag hρ hY2 hcross₀ y).symm
  have hint_diff : (∫ ω, dist (Y ω) y ^ 2 ∂P) - ∫ ω, dist (Y ω) y₀ ^ 2 ∂P =
      ‖v‖ ^ 2 - 2 * ⟪∫ ω, ρ (Y ω) ∂P - ρ y₀, v⟫_ℝ := by
    have hY_inner : Integrable (fun ω ↦ 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ) P :=
      ((hY_int.sub (integrable_const (ρ y₀))).inner_const v).const_mul 2
    have hcongr : ∀ ω, dist (Y ω) y ^ 2 =
        (dist (Y ω) y₀ ^ 2 - 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ) + ‖v‖ ^ 2 := fun ω ↦ by
      rw [← hρ.dist_eq (Y ω) y, ← hρ.dist_eq (Y ω) y₀, dist_eq_norm, dist_eq_norm,
        show ρ (Y ω) - ρ y = (ρ (Y ω) - ρ y₀) - v by dsimp [v]; abel, norm_sub_sq_real]
    have hlin : ∫ ω, ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ ∂P = ⟪∫ ω, ρ (Y ω) ∂P - ρ y₀, v⟫_ℝ := by
      have hsub_y : Integrable (fun ω ↦ ρ (Y ω) - ρ y₀) P := hY_int.sub (integrable_const (ρ y₀))
      have hi := (innerSL ℝ v).integral_comp_comm hsub_y
      dsimp only [innerSL_apply_apply] at hi
      rw [integral_sub hY_int (integrable_const (ρ y₀)), integral_const, probReal_univ, one_smul]
        at hi
      simpa only [real_inner_comm] using hi
    have hsub_int : ∫ ω, (dist (Y ω) y₀ ^ 2 - 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ) ∂P =
        (∫ ω, dist (Y ω) y₀ ^ 2 ∂P) - ∫ ω, 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ ∂P :=
      integral_sub hdist0 hY_inner
    have hadd_int : ∫ ω, ((dist (Y ω) y₀ ^ 2 - 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ) + ‖v‖ ^ 2) ∂P =
        (∫ ω, (dist (Y ω) y₀ ^ 2 - 2 * ⟪ρ (Y ω) - ρ y₀, v⟫_ℝ) ∂P) + ∫ _ : Ω, ‖v‖ ^ 2 ∂P :=
      integral_add (hdist0.sub hY_inner) (integrable_const _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr), hadd_int, hsub_int,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hlin]; ring
  have hm_inner : ⟪m - ρ y₀, v⟫_ℝ = ⟪∫ ω, ρ (Y ω) ∂P - ρ y₀, v⟫_ℝ +
      ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X P, R_XY v⟫_ℝ := by
    dsimp only [m]; rw [weakCondExpAt_eq_add_adjoint_sub_featureMean R_XY _ hker x,
      add_sub_right_comm, inner_add_left, adjoint_inner_left]
  rw [weakFrechetObj_def, weakFrechetObj_def, hreg, inner_sub_right, real_inner_smul_right]
  have h1 := norm_sub_sq_real (ρ y - ρ y₀) (m - ρ y₀)
  rw [show (ρ y - ρ y₀) - (m - ρ y₀) = ρ y - m by abel] at h1
  have hcomm : ⟪ρ y - ρ y₀, m - ρ y₀⟫_ℝ = ⟪m - ρ y₀, ρ y - ρ y₀⟫_ℝ := real_inner_comm _ _
  dsimp only [v] at hint_diff hm_inner ⊢; linarith

/-- Pointwise equivalence between weak conditional Fréchet means and nearest points to `m_H(x)` in
`Set.range ρ`. -/
theorem isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry (x : Ω_X) (y_min : Ω_Y) :
    IsWeakCondFrechetMeanAt M X Y P hself hran x y_min ↔
      IsMinOn (fun y ↦ ‖ρ y - weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x‖ ^ 2) Set.univ y_min := by
  simp only [isWeakCondFrechetMeanAt_iff, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  have h1 := weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry M hmeas hdiag hρ hY2 hcross₀ hself
    hran hsol hmem x y_min
  have h2 := weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry M hmeas hdiag hρ hY2 hcross₀ hself
    hran hsol hmem x y
  constructor <;> intro h <;> linarith

/-- **Hilbert-isometric quadratic variance inequality (`β = 2` curvature)**: if `Set.range ρ` is
convex and `y_min` is a weak conditional Fréchet mean at `x`, then for every `y : Ω_Y`,
`dist y y_min ^ 2 ≤ weakFrechetObj M X Y P hself hran x y -
  weakFrechetObj M X Y P hself hran x y_min`. -/
theorem weakFrechetObj_isometry_variance_ineq (hconv : Convex ℝ (Set.range ρ)) (x : Ω_X)
    {y_min : Ω_Y} (hy_min : IsWeakCondFrechetMeanAt M X Y P hself hran x y_min) (y : Ω_Y) :
    dist y y_min ^ 2 ≤
      weakFrechetObj M X Y P hself hran x y - weakFrechetObj M X Y P hself hran x y_min := by
  set m : H := weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x
  have hproj := (isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hmeas hdiag hρ hY2
    hcross₀ hself hran hsol hmem x y_min).1 hy_min
  have h1 := weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry M hmeas hdiag hρ hY2 hcross₀ hself
    hran hsol hmem x y_min
  have h2 := weakFrechetObj_sub_eq_norm_sub_sq_sub_of_isometry M hmeas hdiag hρ hY2 hcross₀ hself
    hran hsol hmem x y
  rw [show weakFrechetObj M X Y P hself hran x y - weakFrechetObj M X Y P hself hran x y_min =
      ‖ρ y - m‖ ^ 2 - ‖ρ y_min - m‖ ^ 2 by linarith,
    le_sub_iff_add_le', ← hρ.dist_eq y y_min, dist_eq_norm, norm_sub_rev (ρ y) (ρ y_min)]
  refine add_le_of_forall_Ioo_add_one_sub_mul_le' (sq_nonneg _) fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  obtain ⟨η, hη⟩ := hconv ⟨y_min, rfl⟩ ⟨y, rfl⟩ h1t ht.1.le (sub_add_cancel 1 t)
  have hmin : ‖ρ y_min - m‖ ^ 2 ≤ ‖((1 - t) • ρ y_min + t • ρ y) - m‖ ^ 2 := by
    simpa only [hη] using (isMinOn_univ_iff.1 hproj) η
  have hcomb : ((1 - t) • ρ y_min + t • ρ y) - m = (ρ y_min - m) + t • (ρ y - ρ y_min) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hexp : ‖((1 - t) • ρ y_min + t • ρ y) - m‖ ^ 2 =
      (1 - t) * ‖ρ y_min - m‖ ^ 2 + t * ‖ρ y - m‖ ^ 2 - t * (1 - t) * ‖ρ y_min - ρ y‖ ^ 2 := by
    have hdiff : ρ y - m = (ρ y_min - m) + (ρ y - ρ y_min) := by abel
    have ha := norm_add_sq_real (ρ y_min - m) (t • (ρ y - ρ y_min))
    have hb := norm_add_sq_real (ρ y_min - m) (ρ y - ρ y_min)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow] at ha
    rw [hcomb, ha, hdiff, hb, norm_sub_rev (ρ y) (ρ y_min)]; ring
  have ht_ineq : t * (‖ρ y_min - m‖ ^ 2 + (1 - t) * ‖ρ y_min - ρ y‖ ^ 2) ≤ t * ‖ρ y - m‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left ht_ineq ht.1

end IsometricPseudo

/-- **Theorem 6 (`\label{proposition:unique negative type}`, `draft3.tex`, lines 577–584)**:
if `ρ : Ω_Y → H` is an isometry from a metric space `Ω_Y` into a real Hilbert space with closed
convex range, then the weak conditional Fréchet mean exists and is unique at every `x : Ω_X`,
coinciding with the unique orthogonal projection of `weakCondExpAt R_XY X (ρ ∘ Y) P x` onto
`Set.range ρ`. -/
theorem existsUnique_isWeakCondFrechetMeanAt_of_isometry {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω]
    [MetricSpace Ω_Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY2 : MemLp (fun ω ↦ ρ (Y ω)) 2 P) {y₀ : Ω_Y}
    (hcross₀ : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y₀ ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    {R_XY : H →L[ℝ] M}
    (hsol : ∀ α : H, RKHS.centeredCovOp M X P (R_XY α) =
      RKHS.centeredCrossCovOp M X (fun ω ↦ ρ (Y ω)) P α)
    (hmem : ∀ α : H, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M)).topologicalClosure)
    (hclosed : IsClosed (Set.range ρ)) (hconv : Convex ℝ (Set.range ρ)) (x : Ω_X) :
    ∃! y_min : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran x y_min := by
  set m : H := weakCondExpAt R_XY X (fun ω ↦ ρ (Y ω)) P x
  set K : Set H := Set.range ρ
  have hne : K.Nonempty := ⟨ρ y₀, y₀, rfl⟩
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv m
  obtain ⟨y_min, rfl⟩ := hvK
  have hy_proj : IsMinOn (fun y ↦ ‖ρ y - m‖ ^ 2) Set.univ y_min := by
    rw [isMinOn_univ_iff]; intro y
    have hle : ‖m - ρ y_min‖ ≤ ‖m - ρ y‖ := by
      rw [hv_min]; exact ciInf_le (f := fun z : K ↦ ‖m - (z : H)‖)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨ρ y, y, rfl⟩
    rw [norm_sub_rev (ρ y_min) m, norm_sub_rev (ρ y) m]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨y_min, (isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hmeas hdiag hρ hY2
    hcross₀ hself hran hsol hmem x y_min).2 hy_proj, fun y₁ hy₁ ↦ ?_⟩
  have hy₁_proj := (isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hmeas hdiag hρ hY2
    hcross₀ hself hran hsol hmem x y₁).1 hy₁
  have heq_sq : ‖ρ y₁ - m‖ ^ 2 = ‖ρ y_min - m‖ ^ 2 :=
    le_antisymm ((isMinOn_univ_iff.1 hy₁_proj) y_min) ((isMinOn_univ_iff.1 hy_proj) y₁)
  obtain ⟨η, hη⟩ := hconv (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) ⟨y_min, rfl⟩ ⟨y₁, rfl⟩
    (by norm_num) (by norm_num) (by norm_num)
  have hmid_le : ‖ρ y_min - m‖ ^ 2 ≤ ‖((2⁻¹ : ℝ) • ρ y_min + (2⁻¹ : ℝ) • ρ y₁) - m‖ ^ 2 := by
    simpa only [hη] using (isMinOn_univ_iff.1 hy_proj) η
  have hpar := parallelogram_law_with_norm ℝ (ρ y_min - m) (ρ y₁ - m)
  have hsum : (ρ y_min - m) + (ρ y₁ - m) =
      (2 : ℝ) • (((2⁻¹ : ℝ) • ρ y_min + (2⁻¹ : ℝ) • ρ y₁) - m) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]; norm_num; rw [two_smul]; abel
  have hdiff : (ρ y_min - m) - (ρ y₁ - m) = ρ y_min - ρ y₁ :=
    sub_sub_sub_cancel_right (ρ y_min) (ρ y₁) m
  rw [hsum, hdiff, norm_smul, Real.norm_ofNat, mul_pow] at hpar
  have hzero : ‖ρ y_min - ρ y₁‖ = 0 := by nlinarith [norm_nonneg (ρ y_min - ρ y₁)]
  exact hρ.injective (sub_eq_zero.1 (norm_eq_zero.1 hzero)).symm

end HilbertIsometricExistence

/-! ### 4. Proposition 3: Global NPC (Hadamard) Existence & Uniqueness (`draft3.tex` L598–605) -/

section HadamardExistence

private lemma integral_map_dist_sq_eq {Ω Ω_Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y]
    [MeasurableSpace Ω_Y] [BorelSpace Ω_Y] {Y : Ω → Ω_Y} (hY : Measurable Y) (κ : Measure Ω)
    (z : Ω_Y) :
    ∫ w, dist z w ^ 2 ∂(κ.map Y) = ∫ ω', dist (Y ω') z ^ 2 ∂κ := by
  have hm : AEStronglyMeasurable (fun w : Ω_Y ↦ dist z w ^ 2) (κ.map Y) :=
    ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
  rw [integral_map hY.aemeasurable hm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [dist_comm])

/-- **Proposition 3 (`\label{proposition:unique npc}`, `draft3.tex`, lines 598–605)**:
on a complete separable `CAT(0)` (Hadamard) metric space `Ω_Y`, under the conditional Fréchet
recovery conditions, `IsWeakCondFrechetMeanAt M X Y P hself hran (X ω)` admits a unique
minimizer for `P`-almost every `ω`. -/
theorem ae_existsUnique_isWeakCondFrechetMeanAt_of_hadamard {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω_X] [MetricSpace Ω_Y] [CompleteSpace Ω_Y]
    [TauCeti.IsCATZeroSpace Ω_Y] [SeparableSpace Ω_Y] [MeasurableSpace Ω_Y] [BorelSpace Ω_Y]
    [Nonempty Ω_Y] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y)
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : ∀ y : Ω_Y,
      Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P)
    (hU : ∀ y : Ω_Y, Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hL2 : ∀ y : Ω_Y,
      MemLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hdense : lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∀ᵐ ω ∂P, ∃! y₀ : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ := by
  let y₀ := Classical.arbitrary Ω_Y
  have heq := isWeakCondFrechetMeanAt_iff_ae_condExpKernel M hX hY hmeas_ker hdiag hcross hU hself
    hran hL2 hdense
  have hY_cond := (hU y₀).condExpKernel_ae (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›)
  filter_upwards [heq, hY_cond] with ω hω hω_int
  set κ := ProbabilityTheory.condExpKernel P (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω
  have : IsProbabilityMeasure (κ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hm : AEStronglyMeasurable (fun z : Ω_Y ↦ dist y₀ z ^ 2) (κ.map Y) :=
    ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
  have hmap_int : Integrable (fun z : Ω_Y ↦ dist y₀ z ^ 2) (κ.map Y) :=
    (integrable_map_measure hm hY.aemeasurable).mpr
      (hω_int.congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [dist_comm]))
  obtain ⟨b, hb, huniq⟩ := MeasureTheory.existsUnique_isMinOn_integral_dist_sq_of_complete
    (μ := κ.map Y) ⟨y₀, hmap_int⟩
  have htr := integral_map_dist_sq_eq hY κ
  refine ⟨b, (hω b).2 (by simpa only [isMinOn_univ_iff, htr] using hb), fun b' hb' ↦ huniq b' ?_⟩
  simpa only [isMinOn_univ_iff, htr] using (hω b').1 hb'

/-- **Sturm variance inequality for Hadamard weak conditional Fréchet means**: almost surely, any
weak conditional Fréchet mean `y₀` satisfies `dist y₀ y ^ 2 ≤ weakFrechetObj ... y - ... y₀`
for all `y : Ω_Y`. -/
theorem weakFrechetObj_hadamard_variance_ineq_ae {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω_X] [MetricSpace Ω_Y] [TauCeti.IsCATZeroSpace Ω_Y]
    [SeparableSpace Ω_Y] [MeasurableSpace Ω_Y] [BorelSpace Ω_Y] [Nonempty Ω_Y] (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X : Ω → Ω_X} {Y : Ω → Ω_Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y)
    (hmeas_ker : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P)
    (hcross : ∀ y : Ω_Y,
      Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * dist (Y ω) y ^ 2) P)
    (hU : ∀ y : Ω_Y, Integrable (fun ω ↦ dist (Y ω) y ^ 2) P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X P)) (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X (fun ω ↦ dist (Y ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X P : M →ₗ[ℝ] M))
    (hL2 : ∀ y : Ω_Y,
      MemLp (P[fun ω ↦ dist (Y ω) y ^ 2 | MeasurableSpace.comap X ‹MeasurableSpace Ω_X›]) 2 P)
    (hdense : lpMeas ℝ ℝ (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) 2 P ≤
      (rkhsL2SubspaceModConst M X P).topologicalClosure) :
    ∀ᵐ ω ∂P, ∀ y₀ y : Ω_Y, IsWeakCondFrechetMeanAt M X Y P hself hran (X ω) y₀ →
      dist y₀ y ^ 2 ≤ weakFrechetObj M X Y P hself hran (X ω) y -
        weakFrechetObj M X Y P hself hran (X ω) y₀ := by
  have hcont := ae_continuous_weakFrechetObj M hX hmeas_ker hdiag hcross hU hself hran hL2 hdense
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense Ω_Y
  have hD_ae : ∀ᵐ ω ∂P, ∀ d ∈ D, weakFrechetObj M X Y P hself hran (X ω) d = ∫ ω',
      dist (Y ω') d ^ 2 ∂ProbabilityTheory.condExpKernel P
        (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω := by
    refine (ae_ball_iff hD_count).mpr fun d _ ↦ ?_
    have hmem := hdense (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr (hL2 d).coeFn_toLp.symm))
    filter_upwards [weakFrechetObj_ae_eq_condExp_dist_sq M hX hmeas_ker hdiag d (hcross d) (hU d)
      hself hran (hL2 d) hmem, condExp_ae_eq_integral_condExpKernel
      (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) (μ := P) hX.comap_le (hU d)]
      with ω h1 h2; exact h1.trans h2
  have heq := isWeakCondFrechetMeanAt_iff_ae_condExpKernel M hX hY hmeas_ker hdiag hcross hU hself
    hran hL2 hdense
  let y_ref := Classical.arbitrary Ω_Y
  have hY_cond := (hU y_ref).condExpKernel_ae (m := MeasurableSpace.comap X ‹MeasurableSpace Ω_X›)
  filter_upwards [hcont, hD_ae, heq, hY_cond] with ω hco hD hω hω_int y₀ y hy₀
  set κ := ProbabilityTheory.condExpKernel P (MeasurableSpace.comap X ‹MeasurableSpace Ω_X›) ω
  have : IsProbabilityMeasure (κ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hm : AEStronglyMeasurable (fun z : Ω_Y ↦ dist y_ref z ^ 2) (κ.map Y) :=
    ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
  have hκ_int : Integrable (fun z : Ω_Y ↦ dist y_ref z ^ 2) (κ.map Y) :=
    (integrable_map_measure hm hY.aemeasurable).mpr
      (hω_int.congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [dist_comm]))
  have hcont_int : Continuous (fun z : Ω_Y ↦ ∫ ω', dist (Y ω') z ^ 2 ∂κ) :=
    continuous_integral_dist_sq_of_aemeasurable hY.aemeasurable hω_int
  have hobj_eq : weakFrechetObj M X Y P hself hran (X ω) =
      fun z ↦ ∫ ω', dist (Y ω') z ^ 2 ∂κ := Continuous.ext_on hD_dense hco hcont_int hD
  have htr := integral_map_dist_sq_eq hY κ
  have hbary : TauCeti.IsFrechetBarycenter 2 (κ.map Y) y₀ := by
    refine (MeasureTheory.isMinOn_integral_dist_sq_iff_isFrechetBarycenter_two
      ⟨y_ref, hκ_int⟩ y₀).1 ?_
    rw [isMinOn_univ_iff]; intro z
    rw [htr y₀, htr z]
    exact isMinOn_univ_iff.1 ((hω y₀).1 hy₀) z
  have hvar := hbary.integral_dist_sq_add_dist_sq_le y
  rw [htr y₀, htr y] at hvar
  have hy_eq := congrFun hobj_eq y; have hy0_eq := congrFun hobj_eq y₀
  linarith

end HadamardExistence

end Papers.arxiv_2310_07817
