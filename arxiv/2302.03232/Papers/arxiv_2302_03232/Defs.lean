module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Monge

/-!
# Definitions for Linear Optimal Partial Transport Embedding

Core definitions and basic API lemmas for static and dynamic Optimal Transport (OT), Linear
Optimal Transport (LOT), Optimal Partial Transport (OPT), and Linear Optimal Partial Transport
(LOPT) in continuous and discrete Euclidean settings, proved under standard Lean axioms:

1. **Squared Euclidean cost, static OT, and continuous LOT**: `sqDistCost`, `otPlanCost`,
   `otCost`, `IsPlanInducedByMap`, `tangentNormSq`, `interpMap`, `lotEmbeddingMap`, `lotSqDist`.
2. **Discrete OT barycentric projection, discrete LOT, and LOT geodesics**: `discretePointMap`,
   `otBarycentricPoint`, `otBarycentricMeasure`, `discreteLOTEmbedding`, `discreteTangentNormSq`,
   `discreteLOTDiscrepancy`, `discreteOTCost`, `discreteDiagPlan`, `lotGeodesicVec`,
   `lotGeodesic`.
3. **Static OPT, truncated tangent norm, LOPT embedding, and LOPT discrepancy**: `optPlanCost`,
   `optCost`, `truncTangentNormSq`, `LOPTEmbedding`, `loptEmbeddingOfPlan`, `loptRefEmbedding`,
   `loptDiscrepancy`.
4. **Discrete OPT, OPT barycentric projection, discrete LOPT, and interpolating curves**:
   `IsDiscreteSubCoupling`, `discreteOPTPlanCost`, `optBarycentricWeight`, `optBarycentricPoint`,
   `optBarycentricMeasure`, `discreteLOPTVelocity`, `discreteBarycentricLOPTEmbedding`,
   `discreteTruncNormSq`, `discreteBarycentricLOPT`, `optInterpolatingCurve`,
   `loptTransportSet`, `loptDestroySet`, `loptCreateSet`, `loptInterpolatingCurve`.

## Source correspondence

Formalizes the definitions of Y. Bai, I. Medri, R. Diaz Martin, R. M. S. Khan, and S. Kolouri,
*Linear Optimal Partial Transport Embedding*, `arXiv:2302.03232v5` (`arxiv.tex`):
- Section 2 (`\label{sec: background}`): `\eqref{eq: OT}`, `\eqref{eq: OT cost}`,
  `\eqref{eq: norm tangent space}`, `\eqref{eq: ot X}`,
  `\eqref{eq: linear OT embedding continuous}`, `\eqref{eq: LOT continuous}`,
  `\eqref{eq: discrete barycenter}`, `\eqref{eq: LOT embedding}`, `\eqref{eq: discrete LOT}`,
  `\eqref{eq: lot geodesic}`.
- Section 3 (`\label{sec: LOPT}`): `\eqref{eq: OPT}`, `\eqref{eq: OPT cost}`, Definition 3.2
  (`\eqref{eq: lopt embedding general}`, `arxiv.tex:L428-434`), Definition 3.3
  (`\label{def: discrete opt embedding}`, `\eqref{eq: LOPT general}`, `arxiv.tex:L446-451`),
  `\eqref{eq: OPT empirical}`, Definition 3.4 (`\label{def: opt barycentric}`,
  `\eqref{eq: opt barycenter}`, `\eqref{eq: p_n hat}`, `\eqref{eq: opt barycentric x}`),
  `\eqref{eq: lopt embedding discrete}`, `\eqref{eq: LOPT discrete no Cij}`, and Section 3.5
  (`\label{sec: interpolation}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Squared Euclidean cost, static OT, and continuous LOT -/

/-- Squared Euclidean cost `ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)` on `EuclideanSpace ℝ (Fin d)`. -/
def sqDistCost {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)
/-- Unapplied function-level formula for `sqDistCost`. -/
theorem sqDistCost_def {d : ℕ} :
    (sqDistCost (d := d)) = fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by rfl
/-- Pointwise evaluation formula for `sqDistCost`. -/
@[grind =]
theorem sqDistCost_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    sqDistCost z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by rfl
/-- Pair evaluation formula for `sqDistCost (x, y)`. -/
theorem sqDistCost_mk {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sqDistCost (x, y) = ENNReal.ofReal (‖x - y‖ ^ 2) := by rfl
/-- On the diagonal, `sqDistCost (x, x)` vanishes. -/
@[simp, grind =]
theorem sqDistCost_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : sqDistCost (x, x) = 0 := by
  simp [sqDistCost]
/-- Symmetry of the squared Euclidean transport cost. -/
theorem sqDistCost_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sqDistCost (x, y) = sqDistCost (y, x) := by simp only [sqDistCost, norm_sub_rev]
/-- Continuity of `sqDistCost` on the product Euclidean space. -/
theorem continuous_sqDistCost {d : ℕ} : Continuous (sqDistCost (d := d)) := by
  exact ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)
/-- Joint Borel measurability of `sqDistCost`. -/
theorem measurable_sqDistCost {d : ℕ} : Measurable (sqDistCost (d := d)) :=
  continuous_sqDistCost.measurable
/-- Equivalence between `sqDistCost z` and `edist z.1 z.2 ^ (2 : ℝ)`. -/
theorem sqDistCost_eq_edist_rpow_two {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    sqDistCost z = edist z.1 z.2 ^ (2 : ℝ) := by
  rw [sqDistCost_apply, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-- Bochner integral cost `∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ` of a transport plan `γ`. -/
def otPlanCost {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ
/-- Unapplied formula for `otPlanCost`. -/
theorem otPlanCost_def {d : ℕ} : (otPlanCost (d := d)) = fun γ ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by rfl
/-- Evaluation formula for `otPlanCost`. -/
@[grind =]
theorem otPlanCost_apply {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    otPlanCost γ = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by rfl
/-- The plan cost of the zero measure vanishes. -/
@[simp, grind =]
theorem otPlanCost_zero {d : ℕ} :
    otPlanCost (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [otPlanCost]
/-- Nonnegativity of `otPlanCost γ`. -/
theorem otPlanCost_nonneg {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : 0 ≤ otPlanCost γ := by
  exact integral_nonneg fun _ ↦ sq_nonneg _
/-- Conversion from `ENNReal.ofReal (otPlanCost γ)` to the Lebesgue integral of `sqDistCost`. -/
theorem ofReal_otPlanCost {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ) :
    ENNReal.ofReal (otPlanCost γ) = ∫⁻ z, sqDistCost z ∂γ := by
  exact ofReal_integral_eq_lintegral_ofReal hγ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Static Kantorovich optimal transport cost with squared Euclidean ground cost in `ℝ`. -/
def otCost {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.transportCost sqDistCost μ₀ μⱼ).toReal
/-- Unapplied formula for `otCost`. -/
theorem otCost_def {d : ℕ} :
    (otCost (d := d)) = fun μ₀ μⱼ ↦ (TauCeti.transportCost sqDistCost μ₀ μⱼ).toReal := by rfl
/-- Evaluation formula for `otCost`. -/
@[grind =]
theorem otCost_apply {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    otCost μ₀ μⱼ = (TauCeti.transportCost sqDistCost μ₀ μⱼ).toReal := by rfl
/-- Nonnegativity of `otCost μ₀ μⱼ`. -/
theorem otCost_nonneg {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ otCost μ₀ μⱼ := by exact ENNReal.toReal_nonneg
/-- The optimal transport cost from any measure to itself is zero. -/
@[simp, grind =]
theorem otCost_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : otCost μ μ = 0 := by
  have h0 : TauCeti.transportCost sqDistCost μ μ = 0 :=
    le_antisymm ((TauCeti.transportCost_le_mongeCost sqDistCost μ μ).trans_eq
      (TauCeti.mongeCost_self_eq_zero sqDistCost_self μ)) bot_le
  simp [otCost, h0]
/-- Symmetry of `otCost`. -/
theorem otCost_comm {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    otCost μ₀ μⱼ = otCost μⱼ μ₀ := by
  rw [otCost_apply, otCost_apply, TauCeti.transportCost_comm sqDistCost_comm]
/-- Equivalence between `otCost μ₀ μⱼ` and the squared 2-Wasserstein distance. -/
theorem otCost_eq_wassersteinEDist_sq {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    otCost μ₀ μⱼ = (TauCeti.wassersteinEDist 2 μ₀ μⱼ).toReal ^ 2 := by
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hcost : (sqDistCost (d := d)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
    ext z; simpa using sqDistCost_eq_edist_rpow_two z
  rw [otCost_apply, hcost,
    ← TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.toReal_rpow]
  norm_num [Real.rpow_two]

/-- Predicate expressing that `γ` is concentrated on the graph of a measurable map `T`. -/
def IsPlanInducedByMap {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable T ∧ γ = TauCeti.graphPlan T γ.fst
/-- Proposition-level equality for `IsPlanInducedByMap`. -/
theorem isPlanInducedByMap_def {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPlanInducedByMap γ T = (Measurable T ∧ γ = TauCeti.graphPlan T γ.fst) := by rfl
/-- Equivalence characterization of `IsPlanInducedByMap`. -/
@[grind =]
theorem isPlanInducedByMap_iff {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsPlanInducedByMap γ T ↔ Measurable T ∧ γ = TauCeti.graphPlan T γ.fst := by rfl
/-- Extracts measurability of `T` from `IsPlanInducedByMap γ T`. -/
theorem IsPlanInducedByMap.measurable {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsPlanInducedByMap γ T) : Measurable T := h.1
/-- Extracts `γ = TauCeti.graphPlan T γ.fst` from `IsPlanInducedByMap γ T`. -/
theorem IsPlanInducedByMap.eq_graphPlan {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsPlanInducedByMap γ T) : γ = TauCeti.graphPlan T γ.fst := h.2
/-- Every graph plan `TauCeti.graphPlan T μ` of a measurable map `T` satisfies
`IsPlanInducedByMap`. -/
theorem isPlanInducedByMap_graphPlan {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) :
    IsPlanInducedByMap (TauCeti.graphPlan T μ) T :=
  ⟨hT, by rw [TauCeti.fst_graphPlan hT.aemeasurable]⟩

/-- Squared `L²(μ)` norm `∫ x, ‖u x‖ ^ 2 ∂μ` of a vector field `u`. -/
def tangentNormSq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ‖u x‖ ^ 2 ∂μ
/-- Unapplied formula for `tangentNormSq`. -/
theorem tangentNormSq_def {d : ℕ} :
    (tangentNormSq (d := d)) = fun μ u ↦ ∫ x, ‖u x‖ ^ 2 ∂μ := by rfl
/-- Evaluation formula for `tangentNormSq`. -/
@[grind =]
theorem tangentNormSq_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tangentNormSq μ u = ∫ x, ‖u x‖ ^ 2 ∂μ := by rfl
/-- Nonnegativity of `tangentNormSq μ u`. -/
theorem tangentNormSq_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ tangentNormSq μ u := by
  exact integral_nonneg fun _ ↦ sq_nonneg _
/-- The squared tangent norm of the zero vector field vanishes. -/
@[simp, grind =]
theorem tangentNormSq_zero {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    tangentNormSq μ 0 = 0 := by simp [tangentNormSq]
/-- Against the zero measure, `tangentNormSq` vanishes. -/
@[simp, grind =]
theorem tangentNormSq_zero_measure {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : tangentNormSq 0 u = 0 := by
  simp [tangentNormSq]

/-- McCann linear displacement interpolation map `T_t(x) = (1 - t) • x + t • T x`. -/
def interpMap {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - t) • x + t • T x
/-- Unapplied function-level formula for `interpMap T t`. -/
theorem interpMap_def {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : interpMap T t = fun x ↦ (1 - t) • x + t • T x := by rfl
/-- Pointwise evaluation formula for `interpMap`. -/
@[grind =]
theorem interpMap_apply {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : interpMap T t x = (1 - t) • x + t • T x := by rfl
/-- At `t = 0`, `interpMap T 0` is the identity map. -/
@[simp, grind =]
theorem interpMap_zero {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    interpMap T 0 = id := by ext x; simp [interpMap_apply]
/-- At `t = 1`, `interpMap T 1` equals `T`. -/
@[simp, grind =]
theorem interpMap_one {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    interpMap T 1 = T := by ext x; simp [interpMap_apply]
/-- Measurability of `interpMap T t` when `T` is measurable. -/
theorem measurable_interpMap {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) (t : ℝ) :
    Measurable (interpMap T t) := by
  exact (measurable_id.const_smul (1 - t)).add (hT.const_smul t)

/-- Continuous Linear Optimal Transport (LOT) velocity map `u(x) = Tⱼ(x) - x`. -/
def lotEmbeddingMap {d : ℕ} (Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Tⱼ x - x
/-- Unapplied function-level formula for `lotEmbeddingMap`. -/
theorem lotEmbeddingMap_def {d : ℕ} (Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotEmbeddingMap Tⱼ = fun x ↦ Tⱼ x - x := by rfl
/-- Pointwise evaluation formula for `lotEmbeddingMap`. -/
@[grind =]
theorem lotEmbeddingMap_apply {d : ℕ} (Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : lotEmbeddingMap Tⱼ x = Tⱼ x - x := by rfl
/-- The LOT velocity map associated with the identity transport map vanishes. -/
@[simp, grind =]
theorem lotEmbeddingMap_id {d : ℕ} :
    lotEmbeddingMap (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext x; simp [lotEmbeddingMap_apply]
/-- Measurability of `lotEmbeddingMap Tⱼ` when `Tⱼ` is measurable. -/
theorem measurable_lotEmbeddingMap {d : ℕ}
    {Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable Tⱼ) :
    Measurable (lotEmbeddingMap Tⱼ) := by exact hT.sub measurable_id

/-- Continuous LOT squared distance `‖uᵢ - uⱼ‖_{μ₀}²` on the tangent space at `μ₀`. -/
def lotSqDist {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (uᵢ uⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  tangentNormSq μ₀ (uᵢ - uⱼ)
/-- Unapplied formula for `lotSqDist`. -/
theorem lotSqDist_def {d : ℕ} :
    (lotSqDist (d := d)) = fun μ₀ uᵢ uⱼ ↦ tangentNormSq μ₀ (uᵢ - uⱼ) := by rfl
/-- Evaluation formula for `lotSqDist`. -/
@[grind =]
theorem lotSqDist_apply {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (uᵢ uⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ uᵢ uⱼ = tangentNormSq μ₀ (uᵢ - uⱼ) := by rfl
/-- Integral expansion of `lotSqDist μ₀ uᵢ uⱼ`. -/
theorem lotSqDist_eq_integral {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (uᵢ uⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ uᵢ uⱼ = ∫ x, ‖uᵢ x - uⱼ x‖ ^ 2 ∂μ₀ := by rfl
/-- Symmetry of `lotSqDist`. -/
theorem lotSqDist_comm {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (uᵢ uⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ uᵢ uⱼ = lotSqDist μ₀ uⱼ uᵢ := by simp only [lotSqDist_eq_integral, norm_sub_rev]
/-- On the diagonal, `lotSqDist μ₀ u u` vanishes. -/
@[simp, grind =]
theorem lotSqDist_self {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : lotSqDist μ₀ u u = 0 := by
  simp [lotSqDist]
/-- Nonnegativity of `lotSqDist`. -/
theorem lotSqDist_nonneg {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (uᵢ uⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : 0 ≤ lotSqDist μ₀ uᵢ uⱼ :=
  tangentNormSq_nonneg μ₀ (uᵢ - uⱼ)

/-! ### 2. Discrete OT barycentric projection, discrete LOT, and LOT geodesics -/

/-- Borel-measurable extension of a finite point assignment `x₀ n ↦ y n` on
`EuclideanSpace ℝ (Fin d)`, acting as the identity outside `Set.range x₀`. -/
def discretePointMap {d N₀ : ℕ} (x₀ y : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  have := Classical.propDecidable (∃ n : Fin N₀, x = x₀ n)
  if h : ∃ n : Fin N₀, x = x₀ n then y (Classical.choose h) else x
/-- Unapplied formula for `discretePointMap`. -/
theorem discretePointMap_def {d N₀ : ℕ} (x₀ y : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discretePointMap x₀ y = fun x ↦
      have := Classical.propDecidable (∃ n : Fin N₀, x = x₀ n)
      if h : ∃ n : Fin N₀, x = x₀ n then y (Classical.choose h) else x := by rfl
/-- When `x₀` is injective, `discretePointMap x₀ y` maps each `x₀ n` to `y n`. -/
theorem discretePointMap_apply_of_injective {d N₀ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (y : Fin N₀ → EuclideanSpace ℝ (Fin d)) (n : Fin N₀) :
    discretePointMap x₀ y (x₀ n) = y n := by
  rw [discretePointMap_def]; dsimp only; split
  · next h' => exact congrArg y (hx₀ (Classical.choose_spec h')).symm
  · next h' => exact absurd ⟨n, rfl⟩ h'
/-- Outside the range of `x₀`, `discretePointMap x₀ y` acts as the identity. -/
theorem discretePointMap_of_forall_ne {d N₀ : ℕ}
    (x₀ y : Fin N₀ → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n : Fin N₀, x ≠ x₀ n) : discretePointMap x₀ y x = x := by
  have h : ¬ ∃ n : Fin N₀, x = x₀ n := fun ⟨n, hn⟩ ↦ hx n hn
  simp [discretePointMap, h]
/-- `discretePointMap x₀ y` is always Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_discretePointMap {d N₀ : ℕ}
    (x₀ y : Fin N₀ → EuclideanSpace ℝ (Fin d)) : Measurable (discretePointMap x₀ y) := by
  intro s hs
  let R : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : Fin N₀, {x₀ n}
  have hR : MeasurableSet R := MeasurableSet.iUnion fun n ↦ measurableSet_singleton (x₀ n)
  have hsplit : discretePointMap x₀ y ⁻¹' s =
      ((discretePointMap x₀ y ⁻¹' s) ∩ R) ∪ ((discretePointMap x₀ y ⁻¹' s) ∩ Rᶜ) := by
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hunion : (discretePointMap x₀ y ⁻¹' s) ∩ R =
        ⋃ n : Fin N₀, (discretePointMap x₀ y ⁻¹' s) ∩ {x₀ n} := by simp only [R, inter_iUnion]
    rw [hunion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hmem : x₀ n ∈ discretePointMap x₀ y ⁻¹' s
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hmem)]
      exact measurableSet_singleton (x₀ n)
    · have hemp : (discretePointMap x₀ y ⁻¹' s) ∩ {x₀ n} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ ↦
          hmem (by simpa [mem_singleton_iff.mp hz2] using hz1)
      rw [hemp]; exact MeasurableSet.empty
  · have hcompl : (discretePointMap x₀ y ⁻¹' s) ∩ Rᶜ = s ∩ Rᶜ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, R, mem_iUnion,
        mem_singleton_iff, not_exists]
      exact ⟨fun ⟨hzs, hzr⟩ ↦ ⟨by rwa [discretePointMap_of_forall_ne x₀ y hzr] at hzs, hzr⟩,
        fun ⟨hzs, hzr⟩ ↦ ⟨by rwa [discretePointMap_of_forall_ne x₀ y hzr], hzr⟩⟩
    rw [hcompl]; exact hs.inter hR.compl

/-- Barycentric target point `(p₀ n)⁻¹ • ∑ m, γⱼ n m • xⱼ m` for discrete OT. -/
def otBarycentricPoint {d N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ)
    (n : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  (p₀ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m
/-- Unapplied formula for `otBarycentricPoint`. -/
theorem otBarycentricPoint_def {d N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    otBarycentricPoint p₀ xⱼ γⱼ = fun n ↦ (p₀ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m := by rfl
/-- Evaluation formula for `otBarycentricPoint`. -/
@[grind =]
theorem otBarycentricPoint_apply {d N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    otBarycentricPoint p₀ xⱼ γⱼ n = (p₀ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m := by rfl

/-- Discrete OT barycentric projection measure `∑ n, p₀ n • δ_{x̂ₙʲ}`. -/
def otBarycentricMeasure {d N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.finiteProbMeasure (otBarycentricPoint p₀ xⱼ γⱼ) p₀
/-- Explicit `finiteProbMeasure` representation of `otBarycentricMeasure`. -/
theorem otBarycentricMeasure_def {d N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    otBarycentricMeasure p₀ xⱼ γⱼ =
      MeasureTheory.finiteProbMeasure (otBarycentricPoint p₀ xⱼ γⱼ) p₀ := by rfl
/-- When `p₀` is a probability weight vector, `otBarycentricMeasure p₀ xⱼ γⱼ` is a probability
measure. -/
theorem isProbabilityMeasure_otBarycentricMeasure {d N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : MeasureTheory.IsWeightVec p₀)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    IsProbabilityMeasure (otBarycentricMeasure p₀ xⱼ γⱼ) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hp₀

/-- Discrete LOT embedding vector `uⱼ n = otBarycentricPoint p₀ xⱼ γⱼ n - x₀ n`. -/
def discreteLOTEmbedding {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ)
    (n : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  otBarycentricPoint p₀ xⱼ γⱼ n - x₀ n
/-- Unapplied formula for `discreteLOTEmbedding`. -/
theorem discreteLOTEmbedding_def {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    discreteLOTEmbedding x₀ p₀ xⱼ γⱼ = fun n ↦ otBarycentricPoint p₀ xⱼ γⱼ n - x₀ n := by rfl
/-- Evaluation formula for `discreteLOTEmbedding`. -/
@[grind =]
theorem discreteLOTEmbedding_apply {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    discreteLOTEmbedding x₀ p₀ xⱼ γⱼ n = otBarycentricPoint p₀ xⱼ γⱼ n - x₀ n := by rfl

/-- Weighted squared Euclidean norm `∑ n, ‖u n‖ ^ 2 * p₀ n` on discrete tangent vectors. -/
def discreteTangentNormSq {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N₀, ‖u n‖ ^ 2 * p₀ n
/-- Unapplied formula for `discreteTangentNormSq`. -/
theorem discreteTangentNormSq_def {d N₀ : ℕ} :
    (discreteTangentNormSq (d := d) (N₀ := N₀)) =
      fun p₀ u ↦ ∑ n : Fin N₀, ‖u n‖ ^ 2 * p₀ n := by rfl
/-- Evaluation formula for `discreteTangentNormSq`. -/
@[grind =]
theorem discreteTangentNormSq_apply {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteTangentNormSq p₀ u = ∑ n : Fin N₀, ‖u n‖ ^ 2 * p₀ n := by rfl
/-- Nonnegativity of `discreteTangentNormSq p₀ u` for nonnegative weights `p₀`. -/
theorem discreteTangentNormSq_nonneg {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : ∀ n, 0 ≤ p₀ n) (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ discreteTangentNormSq p₀ u := by
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hp₀ n)
/-- At `u = 0`, `discreteTangentNormSq p₀ 0` vanishes. -/
@[simp, grind =]
theorem discreteTangentNormSq_zero {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ) :
    discreteTangentNormSq (d := d) p₀ 0 = 0 := by simp [discreteTangentNormSq]
/-- Bridge between `tangentNormSq` against `finiteProbMeasure x₀ p₀` and `discreteTangentNormSq`.
-/
theorem tangentNormSq_finiteProbMeasure {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 ≤ p₀ n)
    (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tangentNormSq (MeasureTheory.finiteProbMeasure x₀ p₀) U =
      discreteTangentNormSq p₀ (fun n ↦ U (x₀ n)) := by
  rw [tangentNormSq_apply, MeasureTheory.integral_finiteProbMeasure x₀ hp₀,
    discreteTangentNormSq_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]
/-- When `x₀` is injective and `p₀ ≥ 0`, `discreteTangentNormSq p₀ u` equals the continuous
`tangentNormSq` of `discretePointMap x₀ u` against `finiteProbMeasure x₀ p₀`. -/
theorem discreteTangentNormSq_eq_tangentNormSq {d N₀ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 ≤ p₀ n) (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteTangentNormSq p₀ u =
      tangentNormSq (MeasureTheory.finiteProbMeasure x₀ p₀) (discretePointMap x₀ u) := by
  rw [tangentNormSq_finiteProbMeasure x₀ hp₀]; congr 1; funext n
  exact (discretePointMap_apply_of_injective hx₀ u n).symm

/-- Discrete LOT discrepancy `‖uᵢ - uⱼ‖_{p₀}²` between two discrete LOT embeddings. -/
def discreteLOTDiscrepancy {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  discreteTangentNormSq p₀ (uᵢ - uⱼ)
/-- Unapplied formula for `discreteLOTDiscrepancy`. -/
theorem discreteLOTDiscrepancy_def {d N₀ : ℕ} :
    (discreteLOTDiscrepancy (d := d) (N₀ := N₀)) =
      fun p₀ uᵢ uⱼ ↦ discreteTangentNormSq p₀ (uᵢ - uⱼ) := by rfl
/-- Evaluation formula for `discreteLOTDiscrepancy`. -/
@[grind =]
theorem discreteLOTDiscrepancy_apply {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteLOTDiscrepancy p₀ uᵢ uⱼ = discreteTangentNormSq p₀ (uᵢ - uⱼ) := by rfl
/-- Explicit finite-sum expansion of `discreteLOTDiscrepancy`. -/
theorem discreteLOTDiscrepancy_eq_sum {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteLOTDiscrepancy p₀ uᵢ uⱼ = ∑ n : Fin N₀, ‖uᵢ n - uⱼ n‖ ^ 2 * p₀ n := by rfl
/-- Symmetry of `discreteLOTDiscrepancy`. -/
theorem discreteLOTDiscrepancy_comm {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteLOTDiscrepancy p₀ uᵢ uⱼ = discreteLOTDiscrepancy p₀ uⱼ uᵢ := by
  simp only [discreteLOTDiscrepancy_eq_sum, norm_sub_rev]
/-- On the diagonal, `discreteLOTDiscrepancy p₀ u u` vanishes. -/
@[simp, grind =]
theorem discreteLOTDiscrepancy_self {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) : discreteLOTDiscrepancy p₀ u u = 0 := by
  simp [discreteLOTDiscrepancy]
/-- Nonnegativity of `discreteLOTDiscrepancy` for nonnegative weights `p₀`. -/
theorem discreteLOTDiscrepancy_nonneg {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : ∀ n, 0 ≤ p₀ n) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ discreteLOTDiscrepancy p₀ uᵢ uⱼ :=
  discreteTangentNormSq_nonneg hp₀ (uᵢ - uⱼ)

/-- Discrete transport cost `∑ n, ∑ m, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m` of a matrix plan `γ`. -/
def discreteOTCost {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N₀ → Fin Nⱼ → ℝ) : ℝ :=
  ∑ n : Fin N₀, ∑ m : Fin Nⱼ, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m
/-- Unapplied formula for `discreteOTCost`. -/
theorem discreteOTCost_def {d N₀ Nⱼ : ℕ} :
    (discreteOTCost (d := d) (N₀ := N₀) (Nⱼ := Nⱼ)) =
      fun x₀ xⱼ γ ↦ ∑ n : Fin N₀, ∑ m : Fin Nⱼ, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m := by rfl
/-- Evaluation formula for `discreteOTCost`. -/
@[grind =]
theorem discreteOTCost_apply {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N₀ → Fin Nⱼ → ℝ) :
    discreteOTCost x₀ xⱼ γ = ∑ n : Fin N₀, ∑ m : Fin Nⱼ, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m := by rfl
/-- Bridge between `discreteOTCost x₀ xⱼ γ` and `otPlanCost` of `discreteCouplingMeasure x₀ xⱼ γ`
for nonnegative plan entries. -/
theorem discreteOTCost_eq_otPlanCost {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : ∀ n m, 0 ≤ γ n m) :
    discreteOTCost x₀ xⱼ γ = otPlanCost (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ) := by
  rw [otPlanCost_apply, MeasureTheory.integral_discreteCouplingMeasure x₀ xⱼ hγ,
    discreteOTCost_apply]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [smul_eq_mul, mul_comm]
/-- Lebesgue integral of `sqDistCost` against `discreteCouplingMeasure x₀ xⱼ γ` for `γ ≥ 0`. -/
theorem lintegral_sqDistCost_discreteCouplingMeasure {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : ∀ n m, 0 ≤ γ n m) :
    ∫⁻ z, sqDistCost z ∂MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ =
      ENNReal.ofReal (discreteOTCost x₀ xⱼ γ) := by
  rw [discreteOTCost_eq_otPlanCost x₀ xⱼ hγ,
    ofReal_otPlanCost (MeasureTheory.integrable_discreteCouplingMeasure x₀ xⱼ γ _)]

/-- Diagonal coupling matrix `diag(w)` on `Fin N₀ × Fin N₀`. -/
def discreteDiagPlan {N₀ : ℕ} (w : Fin N₀ → ℝ) (n m : Fin N₀) : ℝ :=
  have := Classical.propDecidable (n = m)
  if n = m then w n else 0
/-- Explicit conditional formula for `discreteDiagPlan`. -/
theorem discreteDiagPlan_def {N₀ : ℕ} (w : Fin N₀ → ℝ) (n m : Fin N₀) :
    discreteDiagPlan w n m =
      (have := Classical.propDecidable (n = m); if n = m then w n else 0) := by rfl
/-- Diagonal entry of `discreteDiagPlan w`. -/
@[simp, grind =]
theorem discreteDiagPlan_self {N₀ : ℕ} (w : Fin N₀ → ℝ) (n : Fin N₀) :
    discreteDiagPlan w n n = w n := by simp [discreteDiagPlan]
/-- Off-diagonal entries of `discreteDiagPlan w` vanish. -/
theorem discreteDiagPlan_of_ne {N₀ : ℕ} (w : Fin N₀ → ℝ) {n m : Fin N₀} (h : n ≠ m) :
    discreteDiagPlan w n m = 0 := by simp [discreteDiagPlan, h]
/-- Nonnegativity of `discreteDiagPlan w` when `w ≥ 0`. -/
theorem discreteDiagPlan_nonneg {N₀ : ℕ} {w : Fin N₀ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (n m : Fin N₀) : 0 ≤ discreteDiagPlan w n m := by
  by_cases h : n = m
  · subst h; simpa using hw n
  · simp [discreteDiagPlan_of_ne w h]
/-- Row sum of `discreteDiagPlan w`. -/
@[simp]
theorem sum_discreteDiagPlan_right {N₀ : ℕ} (w : Fin N₀ → ℝ) (n : Fin N₀) :
    ∑ m : Fin N₀, discreteDiagPlan w n m = w n := by
  rw [Finset.sum_eq_single n (fun m _ hm ↦ discreteDiagPlan_of_ne w hm.symm)
    (fun hn ↦ absurd (Finset.mem_univ n) hn), discreteDiagPlan_self]
/-- Column sum of `discreteDiagPlan w`. -/
@[simp]
theorem sum_discreteDiagPlan_left {N₀ : ℕ} (w : Fin N₀ → ℝ) (m : Fin N₀) :
    ∑ n : Fin N₀, discreteDiagPlan w n m = w m := by
  rw [Finset.sum_eq_single m (fun n _ hn ↦ discreteDiagPlan_of_ne w hn)
    (fun hm ↦ absurd (Finset.mem_univ m) hm), discreteDiagPlan_self]
/-- For `w ≥ 0`, `discreteDiagPlan w` is a discrete coupling of `w` with itself. -/
theorem isDiscreteCoupling_discreteDiagPlan {N₀ : ℕ} {w : Fin N₀ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    MeasureTheory.IsDiscreteCoupling w w (discreteDiagPlan w) :=
  MeasureTheory.isDiscreteCoupling_iff w w (discreteDiagPlan w) |>.mpr
    ⟨discreteDiagPlan_nonneg hw, sum_discreteDiagPlan_right w, sum_discreteDiagPlan_left w⟩
/-- Whenever a measurable map `T` sends `x₀ n ↦ y n` for all `n`, the discrete coupling measure of
`discreteDiagPlan w` coincides with `TauCeti.graphPlan T (finiteProbMeasure x₀ w)`. -/
theorem discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan {d N₀ : ℕ}
    (x₀ y : Fin N₀ → EuclideanSpace ℝ (Fin d)) (w : Fin N₀ → ℝ)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : Measurable T) (hTy : ∀ n, T (x₀ n) = y n) :
    MeasureTheory.discreteCouplingMeasure x₀ y (discreteDiagPlan w) =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ w) := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (x, T x) := measurable_id.prodMk hT
  rw [MeasureTheory.discreteCouplingMeasure_def, TauCeti.graphPlan_def,
    MeasureTheory.map_finiteProbMeasure x₀ w hmeas, MeasureTheory.finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [discreteDiagPlan_of_ne w hm.symm])
    (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  simp [hTy n]

/-- Linear interpolation `u_t n = (1 - t) • uᵢ n + t • uⱼ n` in the discrete LOT tangent space. -/
def lotGeodesicVec {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (n : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  (1 - t) • uᵢ n + t • uⱼ n
/-- Unapplied formula for `lotGeodesicVec uᵢ uⱼ t`. -/
theorem lotGeodesicVec_def {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lotGeodesicVec uᵢ uⱼ t = fun n ↦ (1 - t) • uᵢ n + t • uⱼ n := by rfl
/-- Pointwise evaluation formula for `lotGeodesicVec`. -/
@[grind =]
theorem lotGeodesicVec_apply {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (n : Fin N₀) : lotGeodesicVec uᵢ uⱼ t n = (1 - t) • uᵢ n + t • uⱼ n := by rfl
/-- At `t = 0`, `lotGeodesicVec uᵢ uⱼ 0` equals `uᵢ`. -/
@[simp, grind =]
theorem lotGeodesicVec_zero {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    lotGeodesicVec uᵢ uⱼ 0 = uᵢ := by ext n; simp [lotGeodesicVec_apply]
/-- At `t = 1`, `lotGeodesicVec uᵢ uⱼ 1` equals `uⱼ`. -/
@[simp, grind =]
theorem lotGeodesicVec_one {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    lotGeodesicVec uᵢ uⱼ 1 = uⱼ := by ext n; simp [lotGeodesicVec_apply]
/-- Increment identity `(t - s) • (uᵢ n - uⱼ n)` for `lotGeodesicVec`. -/
theorem lotGeodesicVec_sub {d N₀ : ℕ} (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) (n : Fin N₀) :
    lotGeodesicVec uᵢ uⱼ s n - lotGeodesicVec uᵢ uⱼ t n = (t - s) • (uᵢ n - uⱼ n) := by
  simp only [lotGeodesicVec_apply]; module

/-- Discrete LOT geodesic curve `ρ̂_t = ∑ n, p₀ n • δ_{x₀ n + u_t n}`. -/
def lotGeodesic {d N₀ : ℕ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.finiteProbMeasure (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ t n) p₀
/-- Explicit `finiteProbMeasure` formula for `lotGeodesic`. -/
theorem lotGeodesic_def {d N₀ : ℕ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lotGeodesic x₀ p₀ uᵢ uⱼ t =
      MeasureTheory.finiteProbMeasure (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ t n) p₀ := by rfl
/-- Left endpoint `t = 0` of `lotGeodesic`. -/
@[simp, grind =]
theorem lotGeodesic_zero {d N₀ : ℕ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    lotGeodesic x₀ p₀ uᵢ uⱼ 0 = MeasureTheory.finiteProbMeasure (fun n ↦ x₀ n + uᵢ n) p₀ := by
  simp [lotGeodesic]
/-- Right endpoint `t = 1` of `lotGeodesic`. -/
@[simp, grind =]
theorem lotGeodesic_one {d N₀ : ℕ} (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    lotGeodesic x₀ p₀ uᵢ uⱼ 1 = MeasureTheory.finiteProbMeasure (fun n ↦ x₀ n + uⱼ n) p₀ := by
  simp [lotGeodesic]

/-! ### 3. Static OPT, truncated tangent norm, LOPT embedding, and LOPT discrepancy -/

/-- Static Optimal Partial Transport (OPT) objective of a sub-coupling `γ` between `μ₀` and `μⱼ`
with mass-deviation penalty `lam`. -/
def optPlanCost {d : ℕ} (lam : ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) +
    lam * ((μ₀ - γ.fst).real Set.univ + (μⱼ - γ.snd).real Set.univ)
/-- Unapplied formula for `optPlanCost`. -/
theorem optPlanCost_def {d : ℕ} :
    (optPlanCost (d := d)) = fun lam γ μ₀ μⱼ ↦
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) +
        lam * ((μ₀ - γ.fst).real Set.univ + (μⱼ - γ.snd).real Set.univ) := by rfl
/-- Evaluation formula for `optPlanCost`. -/
@[grind =]
theorem optPlanCost_apply {d : ℕ} (lam : ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    optPlanCost lam γ μ₀ μⱼ =
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) +
        lam * ((μ₀ - γ.fst).real Set.univ + (μⱼ - γ.snd).real Set.univ) := by rfl
/-- Nonnegativity of `optPlanCost` for `0 ≤ lam`. -/
theorem optPlanCost_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ optPlanCost lam γ μ₀ μⱼ := by
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hlam (add_nonneg MeasureTheory.measureReal_nonneg
      MeasureTheory.measureReal_nonneg))
/-- For a sub-coupling `γ` between finite measures `μ₀` and `μⱼ` with integrable squared cost and
`0 ≤ lam`, `ENNReal.ofReal (optPlanCost lam γ μ₀ μⱼ)` matches the Piccoli–Rossi objective. -/
theorem ofReal_optPlanCost {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μⱼ)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ) :
    ENNReal.ofReal (optPlanCost lam γ μ₀ μⱼ) =
      ∫⁻ z, sqDistCost z ∂γ +
        ENNReal.ofReal lam * ((μ₀ Set.univ - γ Set.univ) + (μⱼ Set.univ - γ Set.univ)) := by
  have : IsFiniteMeasure γ.fst := isFiniteMeasure_of_le μ₀ hsub.fst_le
  have : IsFiniteMeasure γ.snd := isFiniteMeasure_of_le μⱼ hsub.snd_le
  have h1 : 0 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ (μ₀ - γ.fst).real Set.univ + (μⱼ - γ.snd).real Set.univ :=
    add_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
  have hfst : ENNReal.ofReal ((μ₀ - γ.fst).real Set.univ) = μ₀ Set.univ - γ Set.univ := by
    rw [MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top μ₀ Set.univ)
        (Measure.sub_le (μ := μ₀) (ν := γ.fst) Set.univ)),
      Measure.sub_apply MeasurableSet.univ hsub.fst_le, Measure.fst_univ]
  have hsnd : ENNReal.ofReal ((μⱼ - γ.snd).real Set.univ) = μⱼ Set.univ - γ Set.univ := by
    rw [MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top μⱼ Set.univ)
        (Measure.sub_le (μ := μⱼ) (ν := γ.snd) Set.univ)),
      Measure.sub_apply MeasurableSet.univ hsub.snd_le, Measure.snd_univ]
  rw [optPlanCost_apply, ENNReal.ofReal_add h1 (mul_nonneg hlam h2),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_mul hlam,
    ENNReal.ofReal_add MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg,
    hfst, hsnd]
  rfl

/-- Optimal Partial Transport (OPT) cost `OPT_λ(μ₀, μⱼ)` valued in `ℝ`. -/
def optCost {d : ℕ} (lam : ℝ) (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam) μ₀ μⱼ).toReal
/-- Unapplied formula for `optCost`. -/
theorem optCost_def {d : ℕ} :
    (optCost (d := d)) = fun lam μ₀ μⱼ ↦
      (MeasureTheory.unbalancedTransportCost sqDistCost
        (ENNReal.ofReal lam) μ₀ μⱼ).toReal := by rfl
/-- Evaluation formula for `optCost`. -/
@[grind =]
theorem optCost_apply {d : ℕ} (lam : ℝ) (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    optCost lam μ₀ μⱼ =
      (MeasureTheory.unbalancedTransportCost sqDistCost
        (ENNReal.ofReal lam) μ₀ μⱼ).toReal := by rfl
/-- Nonnegativity of `optCost lam μ₀ μⱼ`. -/
theorem optCost_nonneg {d : ℕ} (lam : ℝ) (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ optCost lam μ₀ μⱼ := by exact ENNReal.toReal_nonneg
/-- On the diagonal, `optCost lam μ μ` vanishes. -/
@[simp, grind =]
theorem optCost_self {d : ℕ} (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    optCost lam μ μ = 0 := by
  have hcoup := TauCeti.isCoupling_graphPlan_id μ
  have hle := MeasureTheory.unbalancedTransportCost_le (c := sqDistCost)
    (lam := ENNReal.ofReal lam) hcoup.isSubCoupling
  have hlin : ∫⁻ z, sqDistCost z ∂TauCeti.graphPlan id μ = 0 := by
    rw [TauCeti.lintegral_graphPlan measurable_id.aemeasurable measurable_sqDistCost.aemeasurable]
    simp
  rw [hlin, hcoup.measure_univ_left, tsub_self, add_zero, mul_zero, add_zero] at hle
  have h0 : MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam) μ μ = 0 :=
    le_antisymm hle bot_le
  simp [optCost, h0]
/-- When `lam ≤ 0`, the mass-deviation penalty vanishes and `optCost lam μ₀ μⱼ = 0`. -/
theorem optCost_zero_penalty {d : ℕ} {lam : ℝ} (hlam : lam ≤ 0)
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) : optCost lam μ₀ μⱼ = 0 := by
  simp [optCost, ENNReal.ofReal_of_nonpos hlam]
/-- At zero penalty `lam = 0`, `optCost 0 μ₀ μⱼ` vanishes. -/
@[simp, grind =]
theorem optCost_zero_left {d : ℕ} (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    optCost 0 μ₀ μⱼ = 0 := optCost_zero_penalty le_rfl μ₀ μⱼ
/-- For finite measures `μ₀` and `μⱼ`, `ENNReal.ofReal (optCost lam μ₀ μⱼ)` recovers the extended
`unbalancedTransportCost`. -/
theorem ofReal_optCost {d : ℕ} (lam : ℝ)
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ] :
    ENNReal.ofReal (optCost lam μ₀ μⱼ) =
      MeasureTheory.unbalancedTransportCost sqDistCost (ENNReal.ofReal lam) μ₀ μⱼ := by
  refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top ?_
    (MeasureTheory.unbalancedTransportCost_le_mul_add_univ sqDistCost
      (ENNReal.ofReal lam) μ₀ μⱼ))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₀ Set.univ, measure_ne_top μⱼ Set.univ⟩)

/-- Truncated squared norm `‖v‖_{μ, 2λ}² = ∫ x, min (‖v x‖ ^ 2) (2 * lam) ∂μ`. -/
def truncTangentNormSq {d : ℕ} (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, min (‖v x‖ ^ 2) (2 * lam) ∂μ
/-- Unapplied formula for `truncTangentNormSq`. -/
theorem truncTangentNormSq_def {d : ℕ} :
    (truncTangentNormSq (d := d)) = fun lam μ v ↦ ∫ x, min (‖v x‖ ^ 2) (2 * lam) ∂μ := by rfl
/-- Evaluation formula for `truncTangentNormSq`. -/
@[grind =]
theorem truncTangentNormSq_apply {d : ℕ} (lam : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    truncTangentNormSq lam μ v = ∫ x, min (‖v x‖ ^ 2) (2 * lam) ∂μ := by rfl
/-- Against the zero measure, `truncTangentNormSq` vanishes. -/
@[simp, grind =]
theorem truncTangentNormSq_zero_measure {d : ℕ} (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    truncTangentNormSq lam 0 v = 0 := by simp [truncTangentNormSq]
/-- For `0 ≤ lam`, `truncTangentNormSq lam μ 0` vanishes. -/
@[simp, grind =]
theorem truncTangentNormSq_zero {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : truncTangentNormSq lam μ 0 = 0 := by
  rw [truncTangentNormSq_apply]; simp [min_eq_left (mul_nonneg zero_le_two hlam)]
/-- For `0 ≤ lam`, `truncTangentNormSq lam μ v` is nonnegative. -/
theorem truncTangentNormSq_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncTangentNormSq lam μ v := by
  exact integral_nonneg fun x ↦ le_min (sq_nonneg ‖v x‖) (mul_nonneg zero_le_two hlam)

/-- Linear Optimal Partial Transport (LOPT) embedding triple `(uⱼ, μ̄ⱼ, νⱼ)`
(`\eqref{eq: lopt embedding general}`, `arxiv.tex:L428-434`) consisting of an initial velocity
field, the transported reference measure, and the created target mass measure. -/
@[ext]
structure LOPTEmbedding (d : ℕ) where
  /-- Initial transport velocity vector field `uⱼ(x) = T(x) - x`. -/
  velocity : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Transported portion `μ̄ⱼ = γ₀` of the reference measure. -/
  transportedRef : Measure (EuclideanSpace ℝ (Fin d))
  /-- Created target mass measure `νⱼ = μⱼ - γ₁`. -/
  createdMass : Measure (EuclideanSpace ℝ (Fin d))

/-- LOPT embedding `(fun x ↦ T x - x, γ.fst, μⱼ - γ.snd)` (`\eqref{eq: lopt embedding general}`,
`arxiv.tex:L428-434`) induced by a partial transport plan `γ` and transport map `T` toward target
measure `μⱼ`. -/
def loptEmbeddingOfPlan {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : LOPTEmbedding d :=
  ⟨fun x ↦ T x - x, γ.fst, μⱼ - γ.snd⟩
/-- Explicit constructor formula for `loptEmbeddingOfPlan`. -/
theorem loptEmbeddingOfPlan_def {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    loptEmbeddingOfPlan μⱼ γ T = ⟨fun x ↦ T x - x, γ.fst, μⱼ - γ.snd⟩ := by rfl
/-- Unapplied velocity field of `loptEmbeddingOfPlan μⱼ γ T`. -/
theorem loptEmbeddingOfPlan_velocity {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (loptEmbeddingOfPlan μⱼ γ T).velocity = fun x ↦ T x - x := by rfl
/-- Pointwise velocity evaluation of `loptEmbeddingOfPlan μⱼ γ T`. -/
@[simp, grind =]
theorem loptEmbeddingOfPlan_velocity_apply {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (loptEmbeddingOfPlan μⱼ γ T).velocity x = T x - x := by rfl
/-- Transported reference measure of `loptEmbeddingOfPlan μⱼ γ T`. -/
@[simp, grind =]
theorem loptEmbeddingOfPlan_transportedRef {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (loptEmbeddingOfPlan μⱼ γ T).transportedRef = γ.fst := by rfl
/-- Created mass measure of `loptEmbeddingOfPlan μⱼ γ T`. -/
@[simp, grind =]
theorem loptEmbeddingOfPlan_createdMass {d : ℕ} (μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (loptEmbeddingOfPlan μⱼ γ T).createdMass = μⱼ - γ.snd := by rfl

/-- Canonical LOPT embedding `(0, μ₀, 0)` of the reference measure `μ₀` with respect to itself
(`\eqref{eq: lopt embedding general}`, `arxiv.tex:L439`). -/
def loptRefEmbedding {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : LOPTEmbedding d :=
  ⟨0, μ₀, 0⟩
/-- Explicit constructor formula for `loptRefEmbedding`. -/
theorem loptRefEmbedding_def {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    loptRefEmbedding μ₀ = ⟨0, μ₀, 0⟩ := by rfl
/-- Velocity field of `loptRefEmbedding μ₀`. -/
@[simp, grind =]
theorem loptRefEmbedding_velocity {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (loptRefEmbedding μ₀).velocity = 0 := by rfl
/-- Transported reference measure of `loptRefEmbedding μ₀`. -/
@[simp, grind =]
theorem loptRefEmbedding_transportedRef {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (loptRefEmbedding μ₀).transportedRef = μ₀ := by rfl
/-- Created mass measure of `loptRefEmbedding μ₀`. -/
@[simp, grind =]
theorem loptRefEmbedding_createdMass {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    (loptRefEmbedding μ₀).createdMass = 0 := by rfl

/-- General LOPT discrepancy between two LOPT embeddings `eᵢ` and `eⱼ` with penalty `lam`
(`\label{def: discrete opt embedding}`, `\eqref{eq: LOPT general}`, `arxiv.tex:L446-451`):
`‖uᵢ - uⱼ‖²_{μ̄ᵢ ⊓ μ̄ⱼ, 2λ} + λ (|μ̄ᵢ - μ̄ⱼ| + |νᵢ| + |νⱼ|)`. -/
def loptDiscrepancy {d : ℕ} (lam : ℝ) (eᵢ eⱼ : LOPTEmbedding d) : ℝ :=
  truncTangentNormSq lam (eᵢ.transportedRef ⊓ eⱼ.transportedRef) (eᵢ.velocity - eⱼ.velocity) +
    lam * (MeasureTheory.tvDist eᵢ.transportedRef eⱼ.transportedRef +
      (eᵢ.createdMass.real Set.univ + eⱼ.createdMass.real Set.univ))
/-- Unapplied formula for `loptDiscrepancy`. -/
theorem loptDiscrepancy_def {d : ℕ} :
    (loptDiscrepancy (d := d)) = fun lam eᵢ eⱼ ↦
      truncTangentNormSq lam (eᵢ.transportedRef ⊓ eⱼ.transportedRef)
        (eᵢ.velocity - eⱼ.velocity) +
        lam * (MeasureTheory.tvDist eᵢ.transportedRef eⱼ.transportedRef +
          (eᵢ.createdMass.real Set.univ + eⱼ.createdMass.real Set.univ)) := by rfl
/-- Evaluation formula for `loptDiscrepancy`. -/
@[grind =]
theorem loptDiscrepancy_apply {d : ℕ} (lam : ℝ) (eᵢ eⱼ : LOPTEmbedding d) :
    loptDiscrepancy lam eᵢ eⱼ =
      truncTangentNormSq lam (eᵢ.transportedRef ⊓ eⱼ.transportedRef)
        (eᵢ.velocity - eⱼ.velocity) +
        lam * (MeasureTheory.tvDist eᵢ.transportedRef eⱼ.transportedRef +
          (eᵢ.createdMass.real Set.univ + eⱼ.createdMass.real Set.univ)) := by rfl
/-- Symmetry of `loptDiscrepancy`. -/
theorem loptDiscrepancy_comm {d : ℕ} (lam : ℝ) (eᵢ eⱼ : LOPTEmbedding d) :
    loptDiscrepancy lam eᵢ eⱼ = loptDiscrepancy lam eⱼ eᵢ := by
  have htrunc : truncTangentNormSq lam (eᵢ.transportedRef ⊓ eⱼ.transportedRef)
      (eᵢ.velocity - eⱼ.velocity) =
      truncTangentNormSq lam (eⱼ.transportedRef ⊓ eᵢ.transportedRef)
      (eⱼ.velocity - eᵢ.velocity) := by
    rw [inf_comm]; simp only [truncTangentNormSq_apply, Pi.sub_apply, norm_sub_rev]
  rw [loptDiscrepancy_apply, loptDiscrepancy_apply, htrunc,
    MeasureTheory.tvDist_comm eᵢ.transportedRef, add_comm (eᵢ.createdMass.real Set.univ)]
/-- On the diagonal, `loptDiscrepancy lam e e` equals `2 * lam * e.createdMass.real Set.univ`
when `0 ≤ lam` (matching the remark at `arxiv.tex:L445` that `LOPT_λ` is not a rigorous metric). -/
theorem loptDiscrepancy_self {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (e : LOPTEmbedding d) :
    loptDiscrepancy lam e e = 2 * lam * e.createdMass.real Set.univ := by
  rw [loptDiscrepancy_apply, inf_idem, sub_self, truncTangentNormSq_zero hlam, zero_add,
    MeasureTheory.tvDist_self, zero_add]
  ring
/-- On the diagonal, `loptDiscrepancy lam e e` vanishes when `0 ≤ lam` and `e.createdMass = 0`. -/
theorem loptDiscrepancy_self_of_createdMass_eq_zero {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {e : LOPTEmbedding d} (hcre : e.createdMass = 0) :
    loptDiscrepancy lam e e = 0 := by
  rw [loptDiscrepancy_self hlam e, hcre, MeasureTheory.measureReal_zero_apply, mul_zero]
/-- Nonnegativity of `loptDiscrepancy` when `0 ≤ lam`. -/
theorem loptDiscrepancy_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (eᵢ eⱼ : LOPTEmbedding d) :
    0 ≤ loptDiscrepancy lam eᵢ eⱼ :=
  add_nonneg (truncTangentNormSq_nonneg hlam _ _)
    (mul_nonneg hlam (add_nonneg MeasureTheory.tvDist_nonneg
      (add_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)))

/-! ### 4. Discrete OPT, OPT barycentric projection, discrete LOPT, and interpolating curves -/

/-- Matrix sub-coupling predicate `γ ≥ 0`, `γ 1 ≤ p₀`, and `γᵀ 1 ≤ pⱼ` on `Fin N₀ × Fin Nⱼ`. -/
def IsDiscreteSubCoupling {N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ) (pⱼ : Fin Nⱼ → ℝ)
    (γ : Fin N₀ → Fin Nⱼ → ℝ) : Prop :=
  (∀ n m, 0 ≤ γ n m) ∧ (∀ n, ∑ m, γ n m ≤ p₀ n) ∧ (∀ m, ∑ n, γ n m ≤ pⱼ m)
/-- Proposition-level equality for `IsDiscreteSubCoupling`. -/
theorem isDiscreteSubCoupling_def {N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ) (pⱼ : Fin Nⱼ → ℝ)
    (γ : Fin N₀ → Fin Nⱼ → ℝ) :
    IsDiscreteSubCoupling p₀ pⱼ γ =
      ((∀ n m, 0 ≤ γ n m) ∧ (∀ n, ∑ m, γ n m ≤ p₀ n) ∧ (∀ m, ∑ n, γ n m ≤ pⱼ m)) := by rfl
/-- Equivalence characterization of `IsDiscreteSubCoupling`. -/
@[grind =]
theorem isDiscreteSubCoupling_iff {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} :
    IsDiscreteSubCoupling p₀ pⱼ γ ↔
      (∀ n m, 0 ≤ γ n m) ∧ (∀ n, ∑ m, γ n m ≤ p₀ n) ∧ (∀ m, ∑ n, γ n m ≤ pⱼ m) := by rfl
/-- Nonnegativity of entries of a discrete sub-coupling. -/
theorem IsDiscreteSubCoupling.nonneg {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (h : IsDiscreteSubCoupling p₀ pⱼ γ) (n : Fin N₀) (m : Fin Nⱼ) :
    0 ≤ γ n m := h.1 n m
/-- Row-sum marginal bound `∑ m, γ n m ≤ p₀ n` of a discrete sub-coupling. -/
theorem IsDiscreteSubCoupling.row_sum_le {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (h : IsDiscreteSubCoupling p₀ pⱼ γ) (n : Fin N₀) :
    ∑ m, γ n m ≤ p₀ n := h.2.1 n
/-- Column-sum marginal bound `∑ n, γ n m ≤ pⱼ m` of a discrete sub-coupling. -/
theorem IsDiscreteSubCoupling.col_sum_le {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (h : IsDiscreteSubCoupling p₀ pⱼ γ) (m : Fin Nⱼ) :
    ∑ n, γ n m ≤ pⱼ m := h.2.2 m
/-- Source weights of a discrete sub-coupling are automatically nonnegative. -/
theorem IsDiscreteSubCoupling.left_nonneg {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (h : IsDiscreteSubCoupling p₀ pⱼ γ) (n : Fin N₀) : 0 ≤ p₀ n :=
  (Finset.sum_nonneg fun m _ ↦ h.nonneg n m).trans (h.row_sum_le n)
/-- Target weights of a discrete sub-coupling are automatically nonnegative. -/
theorem IsDiscreteSubCoupling.right_nonneg {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (h : IsDiscreteSubCoupling p₀ pⱼ γ) (m : Fin Nⱼ) : 0 ≤ pⱼ m :=
  (Finset.sum_nonneg fun n _ ↦ h.nonneg n m).trans (h.col_sum_le m)
/-- The zero matrix is a discrete sub-coupling whenever `p₀ ≥ 0` and `pⱼ ≥ 0`. -/
theorem isDiscreteSubCoupling_zero {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    (hp₀ : ∀ n, 0 ≤ p₀ n) (hpⱼ : ∀ m, 0 ≤ pⱼ m) : IsDiscreteSubCoupling p₀ pⱼ 0 :=
  ⟨fun _ _ ↦ le_rfl, fun n ↦ by simpa using hp₀ n, fun m ↦ by simpa using hpⱼ m⟩
/-- Every full discrete coupling (`MeasureTheory.IsDiscreteCoupling`) is a discrete sub-coupling.
-/
theorem isDiscreteSubCoupling_of_isDiscreteCoupling {N₀ Nⱼ : ℕ}
    {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ} {γ : Fin N₀ → Fin Nⱼ → ℝ}
    (h : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ) : IsDiscreteSubCoupling p₀ pⱼ γ :=
  ⟨h.nonneg, fun n ↦ (h.sum_snd n).le, fun m ↦ (h.sum_fst m).le⟩
/-- When `0 ≤ w n ≤ p₀ n` for all `n`, `discreteDiagPlan w` is a discrete sub-coupling of `p₀`
and `w`. -/
theorem isDiscreteSubCoupling_discreteDiagPlan {N₀ : ℕ} {p₀ w : Fin N₀ → ℝ}
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ p₀ n) : IsDiscreteSubCoupling p₀ w (discreteDiagPlan w) :=
  ⟨discreteDiagPlan_nonneg (fun n ↦ (hw n).1),
    fun n ↦ (sum_discreteDiagPlan_right w n).le.trans (hw n).2,
    fun m ↦ (sum_discreteDiagPlan_left w m).le⟩

/-- A discrete sub-coupling matrix induces a measure-theoretic `MeasureTheory.IsSubCoupling`. -/
theorem isSubCoupling_discreteCouplingMeasure {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ} {γ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    MeasureTheory.IsSubCoupling (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
  refine ⟨Measure.le_iff.mpr fun s hs ↦ ?_, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  · rw [Measure.fst_apply hs,
      ← MeasureTheory.lintegral_indicator_one (hs.preimage measurable_fst),
      MeasureTheory.lintegral_discreteCouplingMeasure x₀ xⱼ γ,
      MeasureTheory.finiteProbMeasure_apply x₀ p₀ hs]
    calc
      ∑ n, ∑ m, ENNReal.ofReal (γ n m) *
          (Prod.fst ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            ℝ≥0∞) (x₀ n, xⱼ m)
        = ∑ n, (∑ m, ENNReal.ofReal (γ n m)) * s.indicator 1 (x₀ n) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hmem : x₀ n ∈ s <;> simp [hmem]
      _ ≤ ∑ n, ENNReal.ofReal (p₀ n) * s.indicator 1 (x₀ n) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hγ.nonneg n m]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hγ.row_sum_le n)) zero_le
  · rw [Measure.snd_apply hs,
      ← MeasureTheory.lintegral_indicator_one (hs.preimage measurable_snd),
      MeasureTheory.lintegral_discreteCouplingMeasure x₀ xⱼ γ, Finset.sum_comm,
      MeasureTheory.finiteProbMeasure_apply xⱼ pⱼ hs]
    calc
      ∑ m, ∑ n, ENNReal.ofReal (γ n m) *
          (Prod.snd ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            ℝ≥0∞) (x₀ n, xⱼ m)
        = ∑ m, (∑ n, ENNReal.ofReal (γ n m)) * s.indicator 1 (xⱼ m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases hmem : xⱼ m ∈ s <;> simp [hmem]
      _ ≤ ∑ m, ENNReal.ofReal (pⱼ m) * s.indicator 1 (xⱼ m) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hγ.nonneg n m]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hγ.col_sum_le m)) zero_le

/-- Discrete OPT matrix objective `∑_{n,m} ‖x₀ n - xⱼ m‖² γ_{n,m} + λ (|p₀| + |pⱼ| - 2 |γ|)`. -/
def discreteOPTPlanCost {d N₀ Nⱼ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (pⱼ : Fin Nⱼ → ℝ) (γ : Fin N₀ → Fin Nⱼ → ℝ) : ℝ :=
  (∑ n, ∑ m, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m) +
    lam * ((∑ n, |p₀ n|) + (∑ m, |pⱼ m|) - 2 * ∑ n, ∑ m, |γ n m|)
/-- Unapplied formula for `discreteOPTPlanCost`. -/
theorem discreteOPTPlanCost_def {d N₀ Nⱼ : ℕ} :
    (discreteOPTPlanCost (d := d) (N₀ := N₀) (Nⱼ := Nⱼ)) = fun lam x₀ p₀ xⱼ pⱼ γ ↦
      (∑ n, ∑ m, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m) +
        lam * ((∑ n, |p₀ n|) + (∑ m, |pⱼ m|) - 2 * ∑ n, ∑ m, |γ n m|) := by rfl
/-- Evaluation formula for `discreteOPTPlanCost`. -/
@[grind =]
theorem discreteOPTPlanCost_apply {d N₀ Nⱼ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (pⱼ : Fin Nⱼ → ℝ) (γ : Fin N₀ → Fin Nⱼ → ℝ) :
    discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ =
      (∑ n, ∑ m, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m) +
        lam * ((∑ n, |p₀ n|) + (∑ m, |pⱼ m|) - 2 * ∑ n, ∑ m, |γ n m|) := by rfl

/-- Simplified expression for `discreteOPTPlanCost` without absolute values when `p₀, pⱼ, γ ≥ 0`.
-/
theorem discreteOPTPlanCost_of_nonneg {d N₀ Nⱼ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 ≤ p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ} (hpⱼ : ∀ m, 0 ≤ pⱼ m)
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : ∀ n m, 0 ≤ γ n m) :
    discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ =
      (∑ n, ∑ m, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m) +
        lam * ((∑ n, p₀ n) + (∑ m, pⱼ m) - 2 * ∑ n, ∑ m, γ n m) := by
  rw [discreteOPTPlanCost_apply, Finset.sum_congr rfl fun n _ ↦ abs_of_nonneg (hp₀ n),
    Finset.sum_congr rfl fun m _ ↦ abs_of_nonneg (hpⱼ m),
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ abs_of_nonneg (hγ n m)]

/-- Bridge between `discreteOPTPlanCost` and `optPlanCost` for any `IsDiscreteSubCoupling`. -/
theorem discreteOPTPlanCost_eq_optPlanCost {d N₀ Nⱼ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (pⱼ : Fin Nⱼ → ℝ)
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γ) :
    discreteOPTPlanCost lam x₀ p₀ xⱼ pⱼ γ =
      optPlanCost lam (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
  have hsub := isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγ
  rw [discreteOPTPlanCost_of_nonneg lam x₀ hγ.left_nonneg xⱼ hγ.right_nonneg hγ.nonneg,
    optPlanCost_apply, ← otPlanCost_apply, ← discreteOTCost_eq_otPlanCost x₀ xⱼ hγ.nonneg,
    discreteOTCost_apply]
  congr 2
  have hμ0 : (MeasureTheory.finiteProbMeasure x₀ p₀) Set.univ = ENNReal.ofReal (∑ n, p₀ n) := by
    rw [MeasureTheory.finiteProbMeasure_apply x₀ p₀ MeasurableSet.univ]
    simp [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hγ.left_nonneg n]
  have hμj : (MeasureTheory.finiteProbMeasure xⱼ pⱼ) Set.univ = ENNReal.ofReal (∑ m, pⱼ m) := by
    rw [MeasureTheory.finiteProbMeasure_apply xⱼ pⱼ MeasurableSet.univ]
    simp [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hγ.right_nonneg m]
  have hπ : (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ) Set.univ =
      ENNReal.ofReal (∑ n, ∑ m, γ n m) := by
    rw [← MeasureTheory.lintegral_one, MeasureTheory.lintegral_discreteCouplingMeasure x₀ xⱼ γ]
    simp only [mul_one]
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hγ.nonneg n m]
    exact Finset.sum_congr rfl fun n _ ↦
      (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hγ.nonneg n m).symm
  have hle0 : ∑ n, ∑ m, γ n m ≤ ∑ n, p₀ n := Finset.sum_le_sum fun n _ ↦ hγ.row_sum_le n
  have hlej : ∑ n, ∑ m, γ n m ≤ ∑ m, pⱼ m := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum fun m _ ↦ hγ.col_sum_le m
  have hsumγ : 0 ≤ ∑ n, ∑ m, γ n m :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hγ.nonneg n m
  have hfst : (MeasureTheory.finiteProbMeasure x₀ p₀ -
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ).fst).real Set.univ =
      (∑ n, p₀ n) - ∑ n, ∑ m, γ n m := by
    rw [MeasureTheory.measureReal_def, Measure.sub_apply MeasurableSet.univ hsub.fst_le,
      Measure.fst_univ, hμ0, hπ, ← ENNReal.ofReal_sub _ hsumγ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle0)]
  have hsnd : (MeasureTheory.finiteProbMeasure xⱼ pⱼ -
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ).snd).real Set.univ =
      (∑ m, pⱼ m) - ∑ n, ∑ m, γ n m := by
    rw [MeasureTheory.measureReal_def, Measure.sub_apply MeasurableSet.univ hsub.snd_le,
      Measure.snd_univ, hμj, hπ, ← ENNReal.ofReal_sub _ hsumγ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlej)]
  rw [hfst, hsnd]; ring

/-- Row-sum weight vector `p̂ₙʲ = ∑ m, γⱼ n m` of an OPT barycentric projection. -/
def optBarycentricWeight {N₀ Nⱼ : ℕ} (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) : ℝ :=
  ∑ m : Fin Nⱼ, γⱼ n m
/-- Unapplied formula for `optBarycentricWeight`. -/
theorem optBarycentricWeight_def {N₀ Nⱼ : ℕ} (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    optBarycentricWeight γⱼ = fun n ↦ ∑ m : Fin Nⱼ, γⱼ n m := by rfl
/-- Evaluation formula for `optBarycentricWeight`. -/
@[grind =]
theorem optBarycentricWeight_apply {N₀ Nⱼ : ℕ} (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    optBarycentricWeight γⱼ n = ∑ m : Fin Nⱼ, γⱼ n m := by rfl
/-- Nonnegativity of `optBarycentricWeight γⱼ n` when `γⱼ ≥ 0`. -/
theorem optBarycentricWeight_nonneg {N₀ Nⱼ : ℕ} {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγ : ∀ n m, 0 ≤ γⱼ n m) (n : Fin N₀) : 0 ≤ optBarycentricWeight γⱼ n := by
  exact Finset.sum_nonneg fun m _ ↦ hγ n m
/-- For a discrete sub-coupling, `optBarycentricWeight γⱼ n ≤ p₀ n`. -/
theorem optBarycentricWeight_le {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling p₀ pⱼ γⱼ) (n : Fin N₀) :
    optBarycentricWeight γⱼ n ≤ p₀ n := by exact hγ.row_sum_le n

/-- OPT barycentric support point `x̂ₙʲ`, equal to `(p̂ₙʲ)⁻¹ • ∑ m, γⱼ n m • xⱼ m` when `p̂ₙʲ > 0`
and `x₀ n` otherwise. -/
def optBarycentricPoint {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  have := Classical.propDecidable (0 < optBarycentricWeight γⱼ n)
  if 0 < optBarycentricWeight γⱼ n then
    (optBarycentricWeight γⱼ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m
  else x₀ n
/-- Explicit conditional formula for `optBarycentricPoint`. -/
theorem optBarycentricPoint_def {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    optBarycentricPoint x₀ xⱼ γⱼ n =
      (have := Classical.propDecidable (0 < optBarycentricWeight γⱼ n)
      if 0 < optBarycentricWeight γⱼ n then
        (optBarycentricWeight γⱼ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m
      else x₀ n) := by rfl
/-- Evaluation of `optBarycentricPoint` when `0 < optBarycentricWeight γⱼ n`. -/
theorem optBarycentricPoint_of_pos {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) {n : Fin N₀} (hpos : 0 < optBarycentricWeight γⱼ n) :
    optBarycentricPoint x₀ xⱼ γⱼ n =
      (optBarycentricWeight γⱼ n)⁻¹ • ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m := by
  simp [optBarycentricPoint, hpos]
/-- Evaluation of `optBarycentricPoint` when `optBarycentricWeight γⱼ n ≤ 0`. -/
theorem optBarycentricPoint_of_le_zero {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) {n : Fin N₀} (hle : optBarycentricWeight γⱼ n ≤ 0) :
    optBarycentricPoint x₀ xⱼ γⱼ n = x₀ n := by simp [optBarycentricPoint, not_lt.mpr hle]

/-- Discrete OPT barycentric projection measure `μ̂ⱼ = ∑ n, p̂ₙʲ • δ_{x̂ₙʲ}`. -/
def optBarycentricMeasure {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.finiteProbMeasure (optBarycentricPoint x₀ xⱼ γⱼ) (optBarycentricWeight γⱼ)
/-- Explicit `finiteProbMeasure` formula for `optBarycentricMeasure`. -/
theorem optBarycentricMeasure_def {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    optBarycentricMeasure x₀ xⱼ γⱼ =
      MeasureTheory.finiteProbMeasure (optBarycentricPoint x₀ xⱼ γⱼ)
        (optBarycentricWeight γⱼ) := by rfl
/-- Total real mass `(optBarycentricMeasure x₀ xⱼ γⱼ).real Set.univ` when `γⱼ ≥ 0`. -/
theorem optBarycentricMeasure_real_univ {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : ∀ n m, 0 ≤ γⱼ n m) :
    (optBarycentricMeasure x₀ xⱼ γⱼ).real Set.univ = ∑ n, optBarycentricWeight γⱼ n := by
  rw [MeasureTheory.measureReal_def, optBarycentricMeasure_def,
    MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ optBarycentricWeight_nonneg hγ n,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ optBarycentricWeight_nonneg hγ n)]

/-- Discrete LOPT velocity vector `uⱼ n = optBarycentricPoint x₀ xⱼ γⱼ n - x₀ n`. -/
def discreteLOPTVelocity {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) : EuclideanSpace ℝ (Fin d) :=
  optBarycentricPoint x₀ xⱼ γⱼ n - x₀ n
/-- Unapplied formula for `discreteLOPTVelocity`. -/
theorem discreteLOPTVelocity_def {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    discreteLOPTVelocity x₀ xⱼ γⱼ = fun n ↦ optBarycentricPoint x₀ xⱼ γⱼ n - x₀ n := by rfl
/-- Evaluation formula for `discreteLOPTVelocity`. -/
@[grind =]
theorem discreteLOPTVelocity_apply {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    discreteLOPTVelocity x₀ xⱼ γⱼ n = optBarycentricPoint x₀ xⱼ γⱼ n - x₀ n := by rfl

/-- LOPT embedding of the discrete OPT barycentric projection `μ̂ⱼ` with respect to `μ₀`, with
zero created mass in its third component. -/
def discreteBarycentricLOPTEmbedding {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) : LOPTEmbedding d :=
  ⟨fun x ↦ discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ) x - x,
    MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ), 0⟩
/-- Explicit constructor formula for `discreteBarycentricLOPTEmbedding`. -/
theorem discreteBarycentricLOPTEmbedding_def {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ =
      ⟨fun x ↦ discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ) x - x,
        MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ), 0⟩ := by rfl
/-- Velocity of `discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ` at `x₀ n` when `x₀` is injective. -/
theorem discreteBarycentricLOPTEmbedding_velocity_apply_of_injective {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) (n : Fin N₀) :
    (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ).velocity (x₀ n) =
      discreteLOPTVelocity x₀ xⱼ γⱼ n := by
  simp [discreteBarycentricLOPTEmbedding, discretePointMap_apply_of_injective hx₀,
    discreteLOPTVelocity_apply]
/-- Transported reference measure of `discreteBarycentricLOPTEmbedding`. -/
@[simp, grind =]
theorem discreteBarycentricLOPTEmbedding_transportedRef {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ).transportedRef =
      MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ) := by rfl
/-- Created mass measure of `discreteBarycentricLOPTEmbedding` (identically `0`). -/
@[simp, grind =]
theorem discreteBarycentricLOPTEmbedding_createdMass {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ).createdMass = 0 := by rfl

/-- Discrete truncated squared norm `∑ n, min (‖u n‖ ^ 2) (2 * lam) * w n`. -/
def discreteTruncNormSq {d N₀ : ℕ} (lam : ℝ) (w : Fin N₀ → ℝ)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n : Fin N₀, min (‖u n‖ ^ 2) (2 * lam) * w n
/-- Unapplied formula for `discreteTruncNormSq`. -/
theorem discreteTruncNormSq_def {d N₀ : ℕ} :
    (discreteTruncNormSq (d := d) (N₀ := N₀)) =
      fun lam w u ↦ ∑ n : Fin N₀, min (‖u n‖ ^ 2) (2 * lam) * w n := by rfl
/-- Evaluation formula for `discreteTruncNormSq`. -/
@[grind =]
theorem discreteTruncNormSq_apply {d N₀ : ℕ} (lam : ℝ) (w : Fin N₀ → ℝ)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteTruncNormSq lam w u = ∑ n : Fin N₀, min (‖u n‖ ^ 2) (2 * lam) * w n := by rfl
/-- Bridge between `truncTangentNormSq` against `finiteProbMeasure x₀ w` and `discreteTruncNormSq`
for nonnegative weights `w`. -/
theorem truncTangentNormSq_finiteProbMeasure {d N₀ : ℕ} (lam : ℝ)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {w : Fin N₀ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    truncTangentNormSq lam (MeasureTheory.finiteProbMeasure x₀ w) V =
      discreteTruncNormSq lam w (fun n ↦ V (x₀ n)) := by
  rw [truncTangentNormSq_apply, MeasureTheory.integral_finiteProbMeasure x₀ hw,
    discreteTruncNormSq_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Discrete barycentric LOPT discrepancy `‖uᵢ - uⱼ‖_{qᵢ ∧ qⱼ, 2λ}² + λ ∑ n, |qᵢ n - qⱼ n|`. -/
def discreteBarycentricLOPT {d N₀ : ℕ} (lam : ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (qᵢ qⱼ : Fin N₀ → ℝ) : ℝ :=
  discreteTruncNormSq lam (fun n ↦ min (qᵢ n) (qⱼ n)) (uᵢ - uⱼ) +
    lam * ∑ n : Fin N₀, |qᵢ n - qⱼ n|
/-- Unapplied formula for `discreteBarycentricLOPT`. -/
theorem discreteBarycentricLOPT_def {d N₀ : ℕ} :
    (discreteBarycentricLOPT (d := d) (N₀ := N₀)) = fun lam uᵢ uⱼ qᵢ qⱼ ↦
      discreteTruncNormSq lam (fun n ↦ min (qᵢ n) (qⱼ n)) (uᵢ - uⱼ) +
        lam * ∑ n : Fin N₀, |qᵢ n - qⱼ n| := by rfl
/-- Evaluation formula for `discreteBarycentricLOPT`. -/
@[grind =]
theorem discreteBarycentricLOPT_apply {d N₀ : ℕ} (lam : ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (qᵢ qⱼ : Fin N₀ → ℝ) :
    discreteBarycentricLOPT lam uᵢ uⱼ qᵢ qⱼ =
      discreteTruncNormSq lam (fun n ↦ min (qᵢ n) (qⱼ n)) (uᵢ - uⱼ) +
        lam * ∑ n : Fin N₀, |qᵢ n - qⱼ n| := by rfl
/-- Symmetry of `discreteBarycentricLOPT`. -/
theorem discreteBarycentricLOPT_comm {d N₀ : ℕ} (lam : ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (qᵢ qⱼ : Fin N₀ → ℝ) :
    discreteBarycentricLOPT lam uᵢ uⱼ qᵢ qⱼ = discreteBarycentricLOPT lam uⱼ uᵢ qⱼ qᵢ := by
  simp only [discreteBarycentricLOPT_apply, discreteTruncNormSq_apply, Pi.sub_apply]
  congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_sub_rev, min_comm (qᵢ n) (qⱼ n)]
  · congr 1; exact Finset.sum_congr rfl fun n _ ↦ abs_sub_comm (qᵢ n) (qⱼ n)

/-- Discrete OPT interpolating curve between `μᵢ` and the OPT barycentric projection `μ̂ⱼ` with
respect to `μᵢ`. -/
def optInterpolatingCurve {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (pᵢ : Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.finiteProbMeasure
    (fun n ↦ (1 - t) • xᵢ n + t • optBarycentricPoint xᵢ xⱼ γⱼ n) (optBarycentricWeight γⱼ) +
    ENNReal.ofReal (1 - t) •
      MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - optBarycentricWeight γⱼ n)
/-- Explicit formula for `optInterpolatingCurve`. -/
theorem optInterpolatingCurve_def {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (pᵢ : Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ) (t : ℝ) :
    optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t =
      MeasureTheory.finiteProbMeasure
        (fun n ↦ (1 - t) • xᵢ n + t • optBarycentricPoint xᵢ xⱼ γⱼ n) (optBarycentricWeight γⱼ) +
        ENNReal.ofReal (1 - t) •
          MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - optBarycentricWeight γⱼ n) := by rfl
/-- At `t = 0`, `optInterpolatingCurve` recovers `finiteProbMeasure xᵢ pᵢ` when `γⱼ` is a discrete
sub-coupling. -/
theorem optInterpolatingCurve_zero {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ) :
    optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ 0 = MeasureTheory.finiteProbMeasure xᵢ pᵢ := by
  simp only [optInterpolatingCurve_def, sub_zero, one_smul, zero_smul, add_zero,
    ENNReal.ofReal_one, MeasureTheory.finiteProbMeasure_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← add_smul, ← ENNReal.ofReal_add (optBarycentricWeight_nonneg hγ.nonneg n)
    (sub_nonneg.mpr (optBarycentricWeight_le hγ n)), add_sub_cancel]
/-- At `t = 1`, `optInterpolatingCurve` equals `optBarycentricMeasure xᵢ xⱼ γⱼ`. -/
@[simp, grind =]
theorem optInterpolatingCurve_one {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (pᵢ : Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ) :
    optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ 1 = optBarycentricMeasure xᵢ xⱼ γⱼ := by
  simp [optInterpolatingCurve_def, optBarycentricMeasure_def]

/-- Active transport index set `D_T = {k | 0 < min (qᵢ k) (qⱼ k)}` for LOPT interpolation. -/
def loptTransportSet {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) : Finset (Fin N₀) :=
  @Finset.filter (Fin N₀) (fun k ↦ 0 < min (qᵢ k) (qⱼ k)) (Classical.decPred _) Finset.univ
/-- Explicit filter formula for `loptTransportSet`. -/
theorem loptTransportSet_def {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) :
    loptTransportSet qᵢ qⱼ = @Finset.filter (Fin N₀) (fun k ↦ 0 < min (qᵢ k) (qⱼ k))
      (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization of `loptTransportSet`. -/
@[simp, grind =]
theorem mem_loptTransportSet {N₀ : ℕ} {qᵢ qⱼ : Fin N₀ → ℝ} {k : Fin N₀} :
    k ∈ loptTransportSet qᵢ qⱼ ↔ 0 < min (qᵢ k) (qⱼ k) := by simp [loptTransportSet_def]

/-- Mass-destruction index set `D_D = {k | min (qᵢ k) (qⱼ k) < qᵢ k}` for LOPT interpolation. -/
def loptDestroySet {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) : Finset (Fin N₀) :=
  @Finset.filter (Fin N₀) (fun k ↦ min (qᵢ k) (qⱼ k) < qᵢ k) (Classical.decPred _) Finset.univ
/-- Explicit filter formula for `loptDestroySet`. -/
theorem loptDestroySet_def {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) :
    loptDestroySet qᵢ qⱼ = @Finset.filter (Fin N₀) (fun k ↦ min (qᵢ k) (qⱼ k) < qᵢ k)
      (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization of `loptDestroySet`. -/
@[simp, grind =]
theorem mem_loptDestroySet {N₀ : ℕ} {qᵢ qⱼ : Fin N₀ → ℝ} {k : Fin N₀} :
    k ∈ loptDestroySet qᵢ qⱼ ↔ min (qᵢ k) (qⱼ k) < qᵢ k := by simp [loptDestroySet_def]

/-- Mass-creation index set `D_C = {k | min (qᵢ k) (qⱼ k) < qⱼ k}` for LOPT interpolation. -/
def loptCreateSet {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) : Finset (Fin N₀) :=
  @Finset.filter (Fin N₀) (fun k ↦ min (qᵢ k) (qⱼ k) < qⱼ k) (Classical.decPred _) Finset.univ
/-- Explicit filter formula for `loptCreateSet`. -/
theorem loptCreateSet_def {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) :
    loptCreateSet qᵢ qⱼ = @Finset.filter (Fin N₀) (fun k ↦ min (qᵢ k) (qⱼ k) < qⱼ k)
      (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization of `loptCreateSet`. -/
@[simp, grind =]
theorem mem_loptCreateSet {N₀ : ℕ} {qᵢ qⱼ : Fin N₀ → ℝ} {k : Fin N₀} :
    k ∈ loptCreateSet qᵢ qⱼ ↔ min (qᵢ k) (qⱼ k) < qⱼ k := by simp [loptCreateSet_def]

/-- Disjointness of `loptDestroySet` and `loptCreateSet`. -/
theorem disjoint_loptDestroySet_loptCreateSet {N₀ : ℕ} (qᵢ qⱼ : Fin N₀ → ℝ) :
    Disjoint (loptDestroySet qᵢ qⱼ) (loptCreateSet qᵢ qⱼ) := by
  rw [Finset.disjoint_left]; intro k hkD hkC
  rw [mem_loptDestroySet] at hkD; rw [mem_loptCreateSet] at hkC
  rcases min_cases (qᵢ k) (qⱼ k) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact lt_irrefl _ (hmin ▸ hkD)
  · exact lt_irrefl _ (hmin ▸ hkC)

/-- Discrete LOPT interpolating curve decomposing transport on `loptTransportSet`, linear mass
destruction on `loptDestroySet`, and linear mass creation on `loptCreateSet`. -/
def loptInterpolatingCurve {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (qᵢ qⱼ : Fin N₀ → ℝ) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (∑ k ∈ loptTransportSet qᵢ qⱼ,
      ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) +
    ENNReal.ofReal (1 - t) • (∑ k ∈ loptDestroySet qᵢ qⱼ,
      ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) +
    ENNReal.ofReal t • (∑ k ∈ loptCreateSet qᵢ qⱼ,
      ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k))
/-- Explicit sum formula for `loptInterpolatingCurve`. -/
theorem loptInterpolatingCurve_def {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (qᵢ qⱼ : Fin N₀ → ℝ) (t : ℝ) :
    loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t =
      (∑ k ∈ loptTransportSet qᵢ qⱼ,
          ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) +
        ENNReal.ofReal (1 - t) • (∑ k ∈ loptDestroySet qᵢ qⱼ,
          ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) +
        ENNReal.ofReal t • (∑ k ∈ loptCreateSet qᵢ qⱼ,
          ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k)) := by rfl

/-- Left endpoint `t = 0` of `loptInterpolatingCurve` for nonnegative weights `qᵢ, qⱼ ≥ 0`. -/
theorem loptInterpolatingCurve_zero {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {qᵢ qⱼ : Fin N₀ → ℝ} (hqᵢ : ∀ k, 0 ≤ qᵢ k) (hqⱼ : ∀ k, 0 ≤ qⱼ k) :
    loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ 0 =
      MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uᵢ k) qᵢ := by
  have hT : (∑ k ∈ loptTransportSet qᵢ qⱼ,
      ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) =
      ∑ k : Fin N₀, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptTransportSet, not_lt] at hk; rw [ENNReal.ofReal_of_nonpos hk, zero_smul]
  have hD : (∑ k ∈ loptDestroySet qᵢ qⱼ,
      ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) =
      ∑ k : Fin N₀, ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptDestroySet, not_lt] at hk
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hk), zero_smul]
  simp only [loptInterpolatingCurve_def, lotGeodesicVec_zero, sub_zero, ENNReal.ofReal_one,
    one_smul, ENNReal.ofReal_zero, zero_smul, add_zero, hT, hD, ← Finset.sum_add_distrib,
    MeasureTheory.finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul,
    ← ENNReal.ofReal_add (le_min (hqᵢ k) (hqⱼ k)) (sub_nonneg.mpr (min_le_left _ _)),
    add_sub_cancel]

/-- Right endpoint `t = 1` of `loptInterpolatingCurve` for nonnegative weights `qᵢ, qⱼ ≥ 0`. -/
theorem loptInterpolatingCurve_one {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {qᵢ qⱼ : Fin N₀ → ℝ} (hqᵢ : ∀ k, 0 ≤ qᵢ k) (hqⱼ : ∀ k, 0 ≤ qⱼ k) :
    loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ 1 =
      MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uⱼ k) qⱼ := by
  have hT : (∑ k ∈ loptTransportSet qᵢ qⱼ,
      ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k)) =
      ∑ k : Fin N₀, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptTransportSet, not_lt] at hk; rw [ENNReal.ofReal_of_nonpos hk, zero_smul]
  have hC : (∑ k ∈ loptCreateSet qᵢ qⱼ,
      ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k)) =
      ∑ k : Fin N₀, ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptCreateSet, not_lt] at hk
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hk), zero_smul]
  simp only [loptInterpolatingCurve_def, lotGeodesicVec_one, sub_self, ENNReal.ofReal_zero,
    zero_smul, add_zero, ENNReal.ofReal_one, one_smul, hT, hC, ← Finset.sum_add_distrib,
    MeasureTheory.finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul,
    ← ENNReal.ofReal_add (le_min (hqᵢ k) (hqⱼ k)) (sub_nonneg.mpr (min_le_right _ _)),
    add_sub_cancel]

end Papers.arxiv_2302_03232
