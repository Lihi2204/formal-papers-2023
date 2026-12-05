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

public import Papers.arxiv_2302_03232.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.MapInterpolation
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.DisplacementInterpolation

/-!
# Continuous and Discrete Linear Optimal Transport and LOT Geodesics

This module formalizes the static and dynamic Optimal Transport (OT) theory, continuous and
discrete Linear Optimal Transport (LOT) embeddings, the optimality of the discrete OT barycentric
projection, discrete convex interpolation of optimal diagonal plans, and the constant-speed LOT
geodesic property, proved under standard Lean axioms:

1. **Continuous OT, Monge cost, dynamic OT, and continuous LOT**:
   `exists_isOptimalCoupling_otCost`, `transportCost_sqDistCost_ne_top_of_isCompact`,
   `otCost_le_otPlanCost`, `otCost_eq_otPlanCost_of_isOptimalCoupling`,
   `IsPlanInducedByMap.measure_prod`, `otCost_eq_integral_of_monge`,
   `lotEmbeddingMap_tangentNormSq_eq_otCost`, `benamouBrenier_otCost_isLeast`,
   `exists_isContinuityEquation_interpMap_of_monge`, `sqrt_otCost_map_interpMap_eq`,
   `sqrt_otCost_finiteProbMeasure_interpMap_eq`, `lotSqDist_zero_lotEmbeddingMap_eq_otCost`,
   `lotSqDist_lotEmbeddingMap_eq`, `sqrt_lotSqDist_triangle`, `discreteLOTDiscrepancy_eq_zero_iff`,
   `sqrt_discreteLOTDiscrepancy_triangle`.
2. **Optimality, consistency, and idempotence of discrete OT barycentric projection**:
   `isOptimalCoupling_discreteCouplingMeasure_iff`, `otCost_finiteProbMeasure_eq_discreteOTCost`,
   `discreteOTCost_diag_barycentric_le`, `isOptimalCoupling_otBarycentricMeasure`,
   `isKantorovichOptimalTransportMap_otBarycentricPoint`,
   `exists_measurable_isKantorovichOptimalTransportMap_otBarycentricMeasure`,
   `otBarycentricPoint_eq_of_graphPlan`, `otBarycentricMeasure_eq_of_graphPlan`,
   `discreteLOTEmbedding_tangentNormSq_eq_otCost_barycentric`,
   `discreteLOTEmbedding_tangentNormSq_eq_otCost_of_graphPlan`,
   `discreteLOTEmbedding_tangentNormSq_eq_otCost_of_isPlanInducedByMap`,
   `otBarycentricPoint_idempotent`, `otBarycentricMeasure_idempotent`,
   `otBarycentricPoint_mem_of_convex`.
3. **Convex interpolation of optimal discrete diagonal plans**:
   `discreteOTCost_diag_interp_le`, `isOptimalCoupling_diag_interp`,
   `isKantorovichOptimalTransportMap_interp_of_diag`.
4. **Constant-speed discrete LOT geodesics**:
   `lotGeodesic_zero_eq_otBarycentricMeasure`, `lotGeodesic_one_eq_otBarycentricMeasure`,
   `isOptimalCoupling_lotGeodesic`, `isKantorovichOptimalTransportMap_lotGeodesic`,
   `discreteLOTEmbedding_lotGeodesic_eq`, `discreteLOTDiscrepancy_lotGeodesicVec_eq`,
   `sqrt_discreteLOTDiscrepancy_lotGeodesicVec`, `lotGeodesic_isOptimal_and_constantSpeed`.
5. **Non-vacuity and non-injectivity witnesses**: explicit 2-dimensional discrete probability
   measures with mass splitting (`otBarycentricMeasure ≠ target`) simultaneously satisfying all
   hypotheses of the barycentric projection and LOT geodesic results
   (`exists_discreteLOT_massSplitting_witness`), and demonstrating that discrete LOT discrepancy
   can vanish between distinct probability measures
   (`exists_distinct_measures_same_discreteLOTEmbedding`).

## Source correspondence

Formalizes Section 2 (`\label{sec: background}`) and Appendices B and C of Y. Bai, I. Medri,
R. Diaz Martin, R. M. S. Khan, and S. Kolouri, *Linear Optimal Partial Transport Embedding*,
`arXiv:2302.03232v5` (`arxiv.tex`):
- Section 2.1–2.3: `\eqref{eq: OT}`, `\eqref{eq: OT cost}`, `\eqref{eq: OT map cost}`,
  `\eqref{eq: OT dynamic}`, `\eqref{eq: ot X}`, `\eqref{eq: ot v}`, `\eqref{eq: ot rho}`,
  `\eqref{eq: OT geodesic cond}`, `\eqref{eq: ot dynamic solution}`, `\eqref{eq: LOT norm}`,
  `\eqref{eq: LOT continuous}`.
- Section 2.4 & Appendix B: Lemma 2.1 (`\label{lem: ot barycentric projection}`),
  `\eqref{pf: gamma margin 1}`, `\eqref{pf: gamma margin 2}`, `\eqref{pf: C(gamma*_hat)}`,
  `\eqref{pf: C(gamma_hat)}`, Monge-map consistency `\eqref{eq: OT and embedding}`, idempotence,
  convexity preservation, and embedding-space metric structure `\eqref{eq: discrete LOT}`.
- Section 2.5 & Appendix C: `\eqref{eq: ot geodesic discrete general}`, Lemma C.1
  (`\label{lem: lot geodesic}`), and Proposition 2.2 (`\label{thm: lot geodesic}`,
  `\eqref{eq: lot geodesic}`, `\eqref{eq: lot geodesic cond}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Continuous OT, Monge cost, dynamic OT, and continuous LOT -/

private lemma transportCost_sqDistCost_eq_wassersteinEDist_sq {d : ℕ}
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) :
    TauCeti.transportCost sqDistCost μ₀ μⱼ =
      TauCeti.wassersteinEDist 2 μ₀ μⱼ ^ (2 : ℝ≥0∞).toReal := by
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2 := continuous_edist.measurable
  have hcost : (sqDistCost (d := d)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
    ext z; simpa using sqDistCost_eq_edist_rpow_two z
  rw [hcost,
    ← TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top]

private lemma wassersteinEDist_two_ne_top_of_transportCost {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    TauCeti.wassersteinEDist 2 μ₀ μⱼ ≠ ∞ := by
  intro htop
  apply hfin
  rw [transportCost_sqDistCost_eq_wassersteinEDist_sq, htop]
  norm_num

/-- Existence of an optimal transport coupling for `sqDistCost` between any two Borel
probability measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isOptimalCoupling_otCost {d : ℕ}
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μⱼ] :
    ∃ γ, TauCeti.IsOptimalCoupling sqDistCost γ μ₀ μⱼ :=
  TauCeti.exists_isOptimalCoupling μ₀ μⱼ continuous_sqDistCost.lowerSemicontinuous

/-- Finiteness of the optimal transport cost `TauCeti.transportCost sqDistCost μ₀ μⱼ` when `μ₀`
and `μⱼ` are Borel probability measures concentrated on a compact subset `Ω`. -/
theorem transportCost_sqDistCost_ne_top_of_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μⱼ]
    (hμ₀ : μ₀ Ωᶜ = 0) (hμⱼ : μⱼ Ωᶜ = 0) :
    TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞ := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hcompl : (μ₀.prod μⱼ) (Ω ×ˢ Ω)ᶜ = 0 := by
    have hsub : (Ω ×ˢ Ω)ᶜ ⊆ Ωᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Ωᶜ := by
      rintro ⟨x, y⟩ hxy
      by_cases hx : x ∈ Ω
      · exact Or.inr ⟨trivial, fun hy ↦ hxy ⟨hx, hy⟩⟩
      · exact Or.inl ⟨hx, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ₀, zero_mul]
    · rw [Measure.prod_prod, hμⱼ, mul_zero]
  have hae : ∀ᵐ z ∂(μ₀.prod μⱼ), sqDistCost z ≤ ENNReal.ofReal ((R + R) ^ 2) := by
    filter_upwards [mem_ae_iff.mpr hcompl] with z ⟨hx, hy⟩
    rw [sqDistCost_apply]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le z.1 z.2).trans
        (add_le_add (mem_closedBall_zero_iff.mp (hR hx)) (mem_closedBall_zero_iff.mp (hR hy))))
      2)
  have hint : ∫⁻ z, sqDistCost z ∂(μ₀.prod μⱼ) ≤ ENNReal.ofReal ((R + R) ^ 2) := by
    calc
      ∫⁻ z, sqDistCost z ∂(μ₀.prod μⱼ)
          ≤ ∫⁻ _, ENNReal.ofReal ((R + R) ^ 2) ∂(μ₀.prod μⱼ) := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((R + R) ^ 2) := by
            rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod,
              measure_univ, measure_univ, mul_one, mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ₀ μⱼ) sqDistCost).trans hint)

/-- Every coupling `γ` with integrable squared displacement upper-bounds `otCost μ₀ μⱼ`. -/
theorem otCost_le_otPlanCost {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} (hγ : TauCeti.IsCoupling γ μ₀ μⱼ)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ) :
    otCost μ₀ μⱼ ≤ otPlanCost γ := by
  have hle : TauCeti.transportCost sqDistCost μ₀ μⱼ ≤ ENNReal.ofReal (otPlanCost γ) := by
    rw [ofReal_otPlanCost hint]
    exact TauCeti.transportCost_le_lintegral hγ sqDistCost
  rw [otCost_apply, ← ENNReal.toReal_ofReal (otPlanCost_nonneg γ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- An optimal coupling at finite transport cost attains `otCost μ₀ μⱼ` via `otPlanCost`. -/
theorem otCost_eq_otPlanCost_of_isOptimalCoupling {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsOptimalCoupling sqDistCost γ μ₀ μⱼ)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    otCost μ₀ μⱼ = otPlanCost γ := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ := by
    refine ⟨((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖‖z.1 - z.2‖ ^ 2‖ₑ) = sqDistCost := by
      ext z
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), sqDistCost_apply]
    rw [heq, hγ.lintegral_eq]
    exact hfin.lt_top
  have hof : ENNReal.ofReal (otPlanCost γ) = TauCeti.transportCost sqDistCost μ₀ μⱼ := by
    rw [ofReal_otPlanCost hint, hγ.lintegral_eq]
  rw [otCost_apply, ← hof, ENNReal.toReal_ofReal (otPlanCost_nonneg γ)]

/-- A coupling induced by a map `T` evaluates product sets via `μ₀ (A ∩ T ⁻¹' B)`. -/
theorem IsPlanInducedByMap.measure_prod {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsPlanInducedByMap γ T) (hγ : TauCeti.IsCoupling γ μ₀ μⱼ)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    γ (A ×ˢ B) = μ₀ (A ∩ T ⁻¹' B) := by
  rw [h.eq_graphPlan, hγ.fst_eq, TauCeti.graphPlan_prod h.measurable.aemeasurable hA hB]

/-- When `T` is a Kantorovich-optimal Monge map from `μ₀` to `μⱼ` at finite transport cost,
`otCost μ₀ μⱼ` equals the Bochner integral `∫ x, ‖x - T x‖ ^ 2 ∂μ₀`. -/
theorem otCost_eq_integral_of_monge {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost μ₀ μⱼ T)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    otCost μ₀ μⱼ = ∫ x, ‖x - T x‖ ^ 2 ∂μ₀ := by
  have hopt : TauCeti.IsOptimalCoupling sqDistCost (TauCeti.graphPlan T μ₀) μ₀ μⱼ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT.toHasLaw measurable_sqDistCost.aemeasurable).mp hT
  have hf : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2)
      (TauCeti.graphPlan T μ₀) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  rw [otCost_eq_otPlanCost_of_isOptimalCoupling hopt hfin, otPlanCost_apply,
    TauCeti.integral_graphPlan hT.aemeasurable hf]

/-- Isometric norm preservation of the continuous LOT embedding: for a Kantorovich-optimal Monge
map `T`, the squared tangent norm `tangentNormSq μ₀ (lotEmbeddingMap T)` equals `otCost μ₀ μⱼ`. -/
theorem lotEmbeddingMap_tangentNormSq_eq_otCost {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost μ₀ μⱼ T)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    tangentNormSq μ₀ (lotEmbeddingMap T) = otCost μ₀ μⱼ := by
  rw [tangentNormSq_apply, otCost_eq_integral_of_monge hT hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [lotEmbeddingMap_apply, norm_sub_rev])

/-- Benamou–Brenier dynamic formulation of `otCost`: for probability measures `μ₀, μⱼ` at finite
transport cost, `ENNReal.ofReal (otCost μ₀ μⱼ)` is the least kinetic action over narrowly
continuous solutions of the continuity equation joining `μ₀` to `μⱼ`. -/
theorem benamouBrenier_otCost_isLeast {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μⱼ]
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    IsLeast {A | ∃ (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
        (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin d)))) v 0 1 ∧
          ContinuousOn ν (Set.Icc 0 1) ∧
          (ν 0 : Measure (EuclideanSpace ℝ (Fin d))) = μ₀ ∧
          (ν 1 : Measure (EuclideanSpace ℝ (Fin d))) = μⱼ ∧
          ∫⁻ t in Set.Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ)
            ∂(ν t : Measure (EuclideanSpace ℝ (Fin d))) = A}
      (ENNReal.ofReal (otCost μ₀ μⱼ)) := by
  have hwfin : TauCeti.wassersteinEDist 2 μ₀ μⱼ ≠ ∞ :=
    wassersteinEDist_two_ne_top_of_transportCost hfin
  have hleast := TauCeti.isLeast_lintegral_isContinuityEquation
    (μ₀ := μ₀) (μ₁ := μⱼ) (p := 2) one_le_two ENNReal.ofNat_ne_top hwfin
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have heq : TauCeti.wassersteinEDist 2 μ₀ μⱼ ^ (2 : ℝ) = ENNReal.ofReal (otCost μ₀ μⱼ) := by
    rw [← htwo, ← transportCost_sqDistCost_eq_wassersteinEDist_sq, otCost_apply,
      ENNReal.ofReal_toReal hfin]
  rwa [htwo, heq] at hleast

/-- Dynamic OT solution along an optimal Monge map `T`: the pushforward curve
`t ↦ μ₀.map (interpMap T t)` solves the continuity equation with boundary laws `μ₀` and `μⱼ`,
almost-everywhere particle velocity `lotEmbeddingMap T x = T x - x`, and kinetic action equal to
`otCost μ₀ μⱼ`. -/
theorem exists_isContinuityEquation_interpMap_of_monge {d : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    {μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hTm : Measurable T)
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost μ₀ μⱼ T)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      TauCeti.IsContinuityEquation (fun t ↦ μ₀.map (interpMap T t)) v 0 1 ∧
      μ₀.map (interpMap T 0) = μ₀ ∧
      μ₀.map (interpMap T 1) = μⱼ ∧
      (∀ᵐ t, t ∈ Set.Ioo 0 1 → ∀ᵐ x ∂μ₀, v t (interpMap T t x) = lotEmbeddingMap T x) ∧
      (∫⁻ t in Set.Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ) ∂μ₀.map (interpMap T t)).toReal =
        otCost μ₀ μⱼ := by
  have hopt_sq : TauCeti.IsOptimalCoupling sqDistCost (TauCeti.graphPlan T μ₀) μ₀ μⱼ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT.toHasLaw measurable_sqDistCost.aemeasurable).mp hT
  have hcost : (sqDistCost (d := d)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
    ext z; simpa using sqDistCost_eq_edist_rpow_two z
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal)
      (TauCeti.graphPlan T μ₀) μ₀ μⱼ := hcost ▸ hopt_sq
  have hwfin : TauCeti.wassersteinEDist 2 μ₀ μⱼ ≠ ∞ :=
    wassersteinEDist_two_ne_top_of_transportCost hfin
  obtain ⟨v, hce, hv, hact⟩ :=
    TauCeti.exists_isContinuityEquation_map_smul_add_smul_of_isOptimalCoupling
      μ₀ hTm (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top hopt hwfin
  have hinterp : ∀ t, interpMap T t = fun x ↦ (1 - t) • x + t • T x := interpMap_def T
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  refine ⟨v, ?_, by simp, by simpa using hT.toHasLaw.map_eq, ?_, ?_⟩
  · simpa only [hinterp] using hce
  · exact hv.mono fun t ht hmem ↦ (ht hmem).mono fun x hx ↦ by
      simpa only [interpMap_apply, lotEmbeddingMap_apply] using hx
  · have hact' : ∫⁻ t in Set.Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ) ∂μ₀.map (interpMap T t) =
        TauCeti.transportCost sqDistCost μ₀ μⱼ := by
      rw [transportCost_sqDistCost_eq_wassersteinEDist_sq]
      simpa only [hinterp, htwo] using hact
    rw [hact', otCost_apply]

/-- Constant-speed Wasserstein geodesic law along the displacement interpolation `interpMap T` of
a Kantorovich-optimal Monge map `T`. -/
theorem sqrt_otCost_map_interpMap_eq {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost μ₀ μⱼ T)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Real.sqrt (otCost (μ₀.map (interpMap T s)) (μ₀.map (interpMap T t))) =
      (t - s) * Real.sqrt (otCost μ₀ μⱼ) := by
  have hae : ∀ r : ℝ, AEMeasurable (interpMap T r) μ₀ := fun r ↦ by
    rw [interpMap_def]
    exact (measurable_id.aemeasurable.const_smul (1 - r)).add (hT.aemeasurable.const_smul r)
  let ρ : unitInterval → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun r ↦
    ⟨μ₀.map (interpMap T r), ⟨by
      rw [Measure.map_apply_of_aemeasurable (hae r) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hρ_coe : ∀ r : unitInterval, (ρ r : Measure (EuclideanSpace ℝ (Fin d))) =
      μ₀.map (interpMap T r) := fun _ ↦ rfl
  have hρ0 : (ρ 0 : Measure (EuclideanSpace ℝ (Fin d))) = μ₀ := by
    rw [hρ_coe, Set.Icc.coe_zero, interpMap_zero, Measure.map_id]
  have hρ1 : (ρ 1 : Measure (EuclideanSpace ℝ (Fin d))) = μⱼ := by
    rw [hρ_coe, Set.Icc.coe_one, interpMap_one]
    exact hT.toHasLaw.map_eq
  have hlaw_ρ : HasLaw T (ρ 1 : Measure (EuclideanSpace ℝ (Fin d)))
      (ρ 0 : Measure (EuclideanSpace ℝ (Fin d))) :=
    { aemeasurable := by rw [hρ0]; exact hT.aemeasurable
      map_eq := by rw [hρ0, hρ1]; exact hT.toHasLaw.map_eq }
  have hopt_sq : TauCeti.IsOptimalCoupling sqDistCost (TauCeti.graphPlan T μ₀) μ₀ μⱼ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT.toHasLaw measurable_sqDistCost.aemeasurable).mp hT
  have hcost : (sqDistCost (d := d)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
    ext z; simpa using sqDistCost_eq_edist_rpow_two z
  have hopt_edist : eLpNorm
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) 2
      (TauCeti.graphPlan T μ₀) = TauCeti.wassersteinEDist 2 μ₀ μⱼ :=
    ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).mp (hcost ▸ hopt_sq)).2
  have hdisp : TauCeti.IsDisplacementInterpolation 2 ρ := by
    refine ProbabilityTheory.HasLaw.isDisplacementInterpolation_smul_add_smul
      hlaw_ρ (by simpa only [hρ0, hρ1] using hopt_edist) fun r ↦ ?_
    rw [hρ_coe, hρ0, interpMap_def]
  have hwfin : TauCeti.wassersteinEDist 2 μ₀ μⱼ ≠ ∞ :=
    wassersteinEDist_two_ne_top_of_transportCost hfin
  let sI : unitInterval := ⟨s, hs, hst.trans ht⟩
  let tI : unitInterval := ⟨t, hs.trans hst, ht⟩
  have hgeo := hdisp.wassersteinEDist_eq one_le_two (by simpa only [hρ0, hρ1] using hwfin) sI tI
  rw [hρ_coe sI, hρ_coe tI, hρ0, hρ1] at hgeo
  change TauCeti.wassersteinEDist 2 (μ₀.map (interpMap T s)) (μ₀.map (interpMap T t)) =
      edist sI tI * TauCeti.wassersteinEDist 2 μ₀ μⱼ at hgeo
  rw [otCost_eq_wassersteinEDist_sq, otCost_eq_wassersteinEDist_sq,
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg, hgeo,
    ENNReal.toReal_mul]
  congr 1
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Discrete OT constant-speed geodesic (`\eqref{eq: ot geodesic discrete general}`): when `T` is a
measurable Kantorovich-optimal Monge map between `finiteProbMeasure xᵢ pᵢ` and
`finiteProbMeasure xⱼ pⱼ`, `(finiteProbMeasure xᵢ pᵢ).map (interpMap T t)` equals
`finiteProbMeasure (fun n ↦ (1 - t) • xᵢ n + t • T (xᵢ n)) pᵢ` and satisfies the constant-speed
2-Wasserstein geodesic identity for `0 ≤ s ≤ t ≤ 1`. -/
theorem sqrt_otCost_finiteProbMeasure_interpMap_eq {d Nᵢ Nⱼ : ℕ}
    {xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)} {pᵢ : Fin Nᵢ → ℝ}
    (hpᵢ : MeasureTheory.IsWeightVec pᵢ)
    {xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)} {pⱼ : Fin Nⱼ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hTm : Measurable T)
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) T)
    (hfin : TauCeti.transportCost sqDistCost
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (MeasureTheory.finiteProbMeasure xᵢ pᵢ).map (interpMap T t) =
        MeasureTheory.finiteProbMeasure (fun n ↦ (1 - t) • xᵢ n + t • T (xᵢ n)) pᵢ ∧
      Real.sqrt (otCost ((MeasureTheory.finiteProbMeasure xᵢ pᵢ).map (interpMap T s))
          ((MeasureTheory.finiteProbMeasure xᵢ pᵢ).map (interpMap T t))) =
        (t - s) * Real.sqrt (otCost (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
          (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) := by
  have : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure xᵢ pᵢ) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure xᵢ hpᵢ
  refine ⟨?_, sqrt_otCost_map_interpMap_eq hT hfin hs hst ht⟩
  rw [MeasureTheory.map_finiteProbMeasure xᵢ pᵢ (measurable_interpMap hTm t)]
  simp only [Function.comp_def, interpMap_apply]

/-- Against `0`, `lotSqDist` recovers `tangentNormSq`. -/
@[simp]
theorem lotSqDist_zero_left {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ 0 u = tangentNormSq μ₀ u := by
  simp only [lotSqDist_eq_integral, tangentNormSq_apply, Pi.zero_apply, zero_sub, norm_neg]

/-- Against `0` on the right, `lotSqDist` recovers `tangentNormSq`. -/
@[simp]
theorem lotSqDist_zero_right {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ u 0 = tangentNormSq μ₀ u := by
  rw [lotSqDist_comm, lotSqDist_zero_left]

/-- For a Kantorovich-optimal Monge map `T`, `lotSqDist μ₀ 0 (lotEmbeddingMap T)` equals
`otCost μ₀ μⱼ`. -/
theorem lotSqDist_zero_lotEmbeddingMap_eq_otCost {d : ℕ}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : TauCeti.IsKantorovichOptimalTransportMap sqDistCost μ₀ μⱼ T)
    (hfin : TauCeti.transportCost sqDistCost μ₀ μⱼ ≠ ∞) :
    lotSqDist μ₀ 0 (lotEmbeddingMap T) = otCost μ₀ μⱼ := by
  rw [lotSqDist_zero_left, lotEmbeddingMap_tangentNormSq_eq_otCost hT hfin]

/-- Cancellation of the basepoint identity map in `lotSqDist` between two LOT embeddings. -/
theorem lotSqDist_lotEmbeddingMap_eq {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Tᵢ Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    lotSqDist μ₀ (lotEmbeddingMap Tᵢ) (lotEmbeddingMap Tⱼ) = ∫ x, ‖Tᵢ x - Tⱼ x‖ ^ 2 ∂μ₀ := by
  rw [lotSqDist_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [lotEmbeddingMap_apply, sub_sub_sub_cancel_right])

/-- Triangle inequality for `Real.sqrt (lotSqDist μ₀ · ·)` on `L²(μ₀)` vector fields. -/
theorem sqrt_lotSqDist_triangle {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {uᵢ uⱼ uₖ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huᵢ : MemLp uᵢ 2 μ₀) (huⱼ : MemLp uⱼ 2 μ₀) (huₖ : MemLp uₖ 2 μ₀) :
    Real.sqrt (lotSqDist μ₀ uᵢ uₖ) ≤
      Real.sqrt (lotSqDist μ₀ uᵢ uⱼ) + Real.sqrt (lotSqDist μ₀ uⱼ uₖ) := by
  have h1 : Real.sqrt (lotSqDist μ₀ uᵢ uₖ) = ‖(huᵢ.sub huₖ).toLp (uᵢ - uₖ)‖ := by
    rw [lotSqDist_apply, tangentNormSq_apply, ← (huᵢ.sub huₖ).norm_toLp_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h2 : Real.sqrt (lotSqDist μ₀ uᵢ uⱼ) = ‖(huᵢ.sub huⱼ).toLp (uᵢ - uⱼ)‖ := by
    rw [lotSqDist_apply, tangentNormSq_apply, ← (huᵢ.sub huⱼ).norm_toLp_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h3 : Real.sqrt (lotSqDist μ₀ uⱼ uₖ) = ‖(huⱼ.sub huₖ).toLp (uⱼ - uₖ)‖ := by
    rw [lotSqDist_apply, tangentNormSq_apply, ← (huⱼ.sub huₖ).norm_toLp_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hsum : (huᵢ.sub huₖ).toLp (uᵢ - uₖ) =
      (huᵢ.sub huⱼ).toLp (uᵢ - uⱼ) + (huⱼ.sub huₖ).toLp (uⱼ - uₖ) := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [h1, h2, h3, hsum]
  exact norm_add_le _ _

/-- Positive-definiteness of `discreteLOTDiscrepancy` on the discrete embedding space when all
reference weights `p₀ n` are strictly positive. -/
theorem discreteLOTDiscrepancy_eq_zero_iff {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : ∀ n, 0 < p₀ n) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteLOTDiscrepancy p₀ uᵢ uⱼ = 0 ↔ uᵢ = uⱼ := by
  constructor
  · intro h0
    rw [discreteLOTDiscrepancy_eq_sum] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hp₀ n).le).mp h0
    funext n
    have hn := mul_eq_zero.mp (hall n (Finset.mem_univ n))
    rcases hn with hsq | hp
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · exact absurd hp (hp₀ n).ne'
  · rintro rfl
    exact discreteLOTDiscrepancy_self p₀ uᵢ

/-- Triangle inequality for `Real.sqrt (discreteLOTDiscrepancy p₀ · ·)` on the discrete embedding
space for nonnegative weights `p₀`. -/
theorem sqrt_discreteLOTDiscrepancy_triangle {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : ∀ n, 0 ≤ p₀ n) (uᵢ uⱼ uₖ : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (discreteLOTDiscrepancy p₀ uᵢ uₖ) ≤
      Real.sqrt (discreteLOTDiscrepancy p₀ uᵢ uⱼ) +
        Real.sqrt (discreteLOTDiscrepancy p₀ uⱼ uₖ) := by
  let embed : (Fin N₀ → EuclideanSpace ℝ (Fin d)) →
      PiLp 2 (fun _ : Fin N₀ ↦ EuclideanSpace ℝ (Fin d)) :=
    fun v ↦ WithLp.toLp 2 (fun n ↦ Real.sqrt (p₀ n) • v n)
  have hnorm : ∀ v : Fin N₀ → EuclideanSpace ℝ (Fin d),
      Real.sqrt (discreteTangentNormSq p₀ v) = ‖embed v‖ := fun v ↦ by
    have hsq : ‖embed v‖ ^ 2 = discreteTangentNormSq p₀ v := by
      rw [PiLp.norm_sq_eq_of_L2, discreteTangentNormSq_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [WithLp.ofLp_toLp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hp₀ n), mul_comm]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hadd : embed (uᵢ - uₖ) = embed (uᵢ - uⱼ) + embed (uⱼ - uₖ) := by
    apply WithLp.ofLp_injective
    ext n i
    simp only [embed, WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply, smul_sub,
      sub_add_sub_cancel]
  rw [discreteLOTDiscrepancy_apply, discreteLOTDiscrepancy_apply, discreteLOTDiscrepancy_apply,
    hnorm, hnorm, hnorm, hadd]
  exact norm_add_le _ _

/-! ### 2. Discrete OT barycentric projection: optimality, consistency, and idempotence -/

private lemma discreteOTCost_nonneg {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γ : Fin N₀ → Fin Nⱼ → ℝ} (hγ : ∀ n m, 0 ≤ γ n m) :
    0 ≤ discreteOTCost x₀ xⱼ γ := by
  rw [discreteOTCost_apply]
  exact Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (hγ n m)

private lemma isWeightVec_right_of_isDiscreteCoupling {N₀ Nⱼ : ℕ}
    {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ} {γ : Fin N₀ → Fin Nⱼ → ℝ}
    (hp₀ : MeasureTheory.IsWeightVec p₀) (hγ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ) :
    MeasureTheory.IsWeightVec pⱼ := by
  refine ⟨fun m ↦ hγ.sum_fst m ▸ Finset.sum_nonneg fun n _ ↦ hγ.nonneg n m, ?_⟩
  rw [← hγ.sum_sum_eq_sum_right, hγ.sum_sum_eq_one hp₀]

/-- Equivalence between Kantorovich optimality of `discreteCouplingMeasure x₀ xⱼ γ` and matrix
cost optimality of `γ` over `IsDiscreteCoupling p₀ pⱼ`, without injectivity on `x₀` or `xⱼ`. -/
theorem isOptimalCoupling_discreteCouplingMeasure_iff {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀)
    {pⱼ : Fin Nⱼ → ℝ} {γ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ) :
    TauCeti.IsOptimalCoupling sqDistCost
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ↔
      ∀ γ' : Fin N₀ → Fin Nⱼ → ℝ, MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ' →
        discreteOTCost x₀ xⱼ γ ≤ discreteOTCost x₀ xⱼ γ' := by
  have hpⱼ : MeasureTheory.IsWeightVec pⱼ := isWeightVec_right_of_isDiscreteCoupling hp₀ hγ
  constructor
  · intro hopt γ' hγ'
    have hle := hopt.lintegral_le (MeasureTheory.isCoupling_discreteCouplingMeasure x₀ xⱼ hγ')
    rw [lintegral_sqDistCost_discreteCouplingMeasure x₀ xⱼ hγ.nonneg,
      lintegral_sqDistCost_discreteCouplingMeasure x₀ xⱼ hγ'.nonneg,
      ENNReal.ofReal_le_ofReal_iff (discreteOTCost_nonneg x₀ xⱼ hγ'.nonneg)] at hle
    exact hle
  · intro hmin
    rw [TauCeti.isOptimalCoupling_iff]
    refine ⟨MeasureTheory.isCoupling_discreteCouplingMeasure x₀ xⱼ hγ, fun σ hσ ↦ ?_⟩
    obtain ⟨γ', hγ', rfl⟩ :=
      MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq x₀ xⱼ hp₀ hpⱼ hσ
    rw [lintegral_sqDistCost_discreteCouplingMeasure x₀ xⱼ hγ.nonneg,
      lintegral_sqDistCost_discreteCouplingMeasure x₀ xⱼ hγ'.nonneg]
    exact ENNReal.ofReal_le_ofReal (hmin γ' hγ')

/-- For an optimal discrete coupling `γ`, `otCost` between the associated `finiteProbMeasure`s
equals `discreteOTCost x₀ xⱼ γ`. -/
theorem otCost_finiteProbMeasure_eq_discreteOTCost {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ} {γ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    otCost (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      discreteOTCost x₀ xⱼ γ := by
  have htc : TauCeti.transportCost sqDistCost
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      ENNReal.ofReal (discreteOTCost x₀ xⱼ γ) := by
    rw [← hopt.lintegral_eq, lintegral_sqDistCost_discreteCouplingMeasure x₀ xⱼ hγ.nonneg]
  rw [otCost_apply, htc, ENNReal.toReal_ofReal (discreteOTCost_nonneg x₀ xⱼ hγ.nonneg)]

private def pivotCoupling {N₀ Nⱼ : ℕ} (p₀ : Fin N₀ → ℝ)
    (γ_hat : Fin N₀ → Fin N₀ → ℝ) (γ_star : Fin N₀ → Fin Nⱼ → ℝ)
    (n : Fin N₀) (m : Fin Nⱼ) : ℝ :=
  ∑ l : Fin N₀, γ_hat n l * (p₀ l)⁻¹ * γ_star l m

private lemma isDiscreteCoupling_pivotCoupling {N₀ Nⱼ : ℕ}
    {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n) {pⱼ : Fin Nⱼ → ℝ}
    {γ_hat : Fin N₀ → Fin N₀ → ℝ} (hγ_hat : MeasureTheory.IsDiscreteCoupling p₀ p₀ γ_hat)
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star) :
    MeasureTheory.IsDiscreteCoupling p₀ pⱼ (pivotCoupling p₀ γ_hat γ_star) := by
  refine ⟨fun n m ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (hγ_hat.nonneg n l) (inv_nonneg.mpr (hp₀ l).le))
      (hγ_star.nonneg l m), fun n ↦ ?_, fun m ↦ ?_⟩
  · simp only [pivotCoupling]
    rw [Finset.sum_comm]
    calc
      ∑ l : Fin N₀, ∑ m : Fin Nⱼ, γ_hat n l * (p₀ l)⁻¹ * γ_star l m
          = ∑ l : Fin N₀, γ_hat n l * (p₀ l)⁻¹ * ∑ m : Fin Nⱼ, γ_star l m := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.mul_sum]
      _ = ∑ l : Fin N₀, γ_hat n l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hγ_star.sum_snd l, mul_assoc, inv_mul_cancel₀ (hp₀ l).ne', mul_one]
      _ = p₀ n := hγ_hat.sum_snd n
  · simp only [pivotCoupling]
    rw [Finset.sum_comm]
    calc
      ∑ l : Fin N₀, ∑ n : Fin N₀, γ_hat n l * (p₀ l)⁻¹ * γ_star l m
          = ∑ l : Fin N₀, (∑ n : Fin N₀, γ_hat n l) * ((p₀ l)⁻¹ * γ_star l m) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [mul_assoc, ← Finset.sum_mul]
      _ = ∑ l : Fin N₀, γ_star l m := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hγ_hat.sum_fst l, ← mul_assoc, mul_inv_cancel₀ (hp₀ l).ne', one_mul]
      _ = pⱼ m := hγ_star.sum_fst m

private lemma pivotCoupling_diag {N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (γ_star : Fin N₀ → Fin Nⱼ → ℝ) :
    pivotCoupling p₀ (discreteDiagPlan p₀) γ_star = γ_star := by
  ext n m
  simp only [pivotCoupling]
  rw [Finset.sum_eq_single n
    (fun l _ hl ↦ by simp [discreteDiagPlan_of_ne p₀ hl.symm])
    (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  rw [discreteDiagPlan_self, mul_inv_cancel₀ (hp₀ n).ne', one_mul]

private lemma discreteOTCost_eq_marginals_sub_two_inner {d N M : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin M → EuclideanSpace ℝ (Fin d))
    {p : Fin N → ℝ} {q : Fin M → ℝ} {γ : Fin N → Fin M → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p q γ) :
    discreteOTCost x y γ =
      (∑ n : Fin N, ‖x n‖ ^ 2 * p n) + (∑ m : Fin M, ‖y m‖ ^ 2 * q m) -
        2 * ∑ n : Fin N, ∑ m : Fin M, inner ℝ (x n) (y m) * γ n m := by
  rw [discreteOTCost_apply]
  have hexp : ∑ n : Fin N, ∑ m : Fin M, ‖x n - y m‖ ^ 2 * γ n m =
      (∑ n : Fin N, ∑ m : Fin M, ‖x n‖ ^ 2 * γ n m) +
        (∑ n : Fin N, ∑ m : Fin M, ‖y m‖ ^ 2 * γ n m) -
        2 * ∑ n : Fin N, ∑ m : Fin M, inner ℝ (x n) (y m) * γ n m := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [norm_sub_sq_real]
    ring
  rw [hexp]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum, hγ.sum_snd n]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, hγ.sum_fst m]

private lemma sum_inner_otBarycentricPoint_eq_pivotCoupling {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    (γ_hat : Fin N₀ → Fin N₀ → ℝ) (γ_star : Fin N₀ → Fin Nⱼ → ℝ) :
    ∑ n : Fin N₀, ∑ l : Fin N₀,
        inner ℝ (x₀ n) (otBarycentricPoint p₀ xⱼ γ_star l) * γ_hat n l =
      ∑ n : Fin N₀, ∑ m : Fin Nⱼ,
        inner ℝ (x₀ n) (xⱼ m) * pivotCoupling p₀ γ_hat γ_star n m := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc
    ∑ l : Fin N₀, inner ℝ (x₀ n) (otBarycentricPoint p₀ xⱼ γ_star l) * γ_hat n l
        = ∑ l : Fin N₀, ∑ m : Fin Nⱼ,
            inner ℝ (x₀ n) (xⱼ m) * (γ_hat n l * (p₀ l)⁻¹ * γ_star l m) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [otBarycentricPoint_apply, inner_smul_right, inner_sum]
            simp_rw [inner_smul_right]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m : Fin Nⱼ, ∑ l : Fin N₀,
          inner ℝ (x₀ n) (xⱼ m) * (γ_hat n l * (p₀ l)⁻¹ * γ_star l m) := Finset.sum_comm
    _ = ∑ m : Fin Nⱼ, inner ℝ (x₀ n) (xⱼ m) * pivotCoupling p₀ γ_hat γ_star n m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pivotCoupling, Finset.mul_sum]

/-- **Lemma 2.1 (`\label{lem: ot barycentric projection}`, `arxiv.tex:L304-307`, Appendix B
`arxiv.tex:L958-1005`)**: matrix optimality of the diagonal plan for the discrete OT barycentric
projection: if `γ_star` minimizes `discreteOTCost x₀ xⱼ` over `IsDiscreteCoupling p₀ pⱼ` with
strictly positive weights `p₀`, then `discreteDiagPlan p₀` minimizes
`discreteOTCost x₀ (otBarycentricPoint p₀ xⱼ γ_star)` over `IsDiscreteCoupling p₀ p₀`. -/
theorem discreteOTCost_diag_barycentric_le {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : ∀ γ : Fin N₀ → Fin Nⱼ → ℝ, MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ →
      discreteOTCost x₀ xⱼ γ_star ≤ discreteOTCost x₀ xⱼ γ)
    {γ_hat : Fin N₀ → Fin N₀ → ℝ} (hγ_hat : MeasureTheory.IsDiscreteCoupling p₀ p₀ γ_hat) :
    discreteOTCost x₀ (otBarycentricPoint p₀ xⱼ γ_star) (discreteDiagPlan p₀) ≤
      discreteOTCost x₀ (otBarycentricPoint p₀ xⱼ γ_star) γ_hat := by
  have hdiag : MeasureTheory.IsDiscreteCoupling p₀ p₀ (discreteDiagPlan p₀) :=
    isDiscreteCoupling_discreteDiagPlan fun n ↦ (hp₀ n).le
  have hpiv : MeasureTheory.IsDiscreteCoupling p₀ pⱼ (pivotCoupling p₀ γ_hat γ_star) :=
    isDiscreteCoupling_pivotCoupling hp₀ hγ_hat hγ_star
  have hle := hopt (pivotCoupling p₀ γ_hat γ_star) hpiv
  rw [discreteOTCost_eq_marginals_sub_two_inner x₀ xⱼ hγ_star,
    discreteOTCost_eq_marginals_sub_two_inner x₀ xⱼ hpiv] at hle
  rw [discreteOTCost_eq_marginals_sub_two_inner x₀ _ hdiag,
    discreteOTCost_eq_marginals_sub_two_inner x₀ _ hγ_hat,
    sum_inner_otBarycentricPoint_eq_pivotCoupling,
    sum_inner_otBarycentricPoint_eq_pivotCoupling,
    pivotCoupling_diag hp₀ γ_star]
  linarith

/-- **Lemma 2.1 (`\label{lem: ot barycentric projection}`, `arxiv.tex:L304-307`)**: Kantorovich
coupling optimality of `discreteDiagPlan p₀` between `finiteProbMeasure x₀ p₀` and
`otBarycentricMeasure p₀ xⱼ γ_star`. -/
theorem isOptimalCoupling_otBarycentricMeasure {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ (otBarycentricPoint p₀ xⱼ γ_star)
        (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (otBarycentricMeasure p₀ xⱼ γ_star) := by
  rw [otBarycentricMeasure_def]
  have hmin := (isOptimalCoupling_discreteCouplingMeasure_iff x₀ xⱼ hp₀ hγ_star).mp hopt
  exact (isOptimalCoupling_discreteCouplingMeasure_iff x₀ (otBarycentricPoint p₀ xⱼ γ_star) hp₀
    (isDiscreteCoupling_discreteDiagPlan hp₀.nonneg)).mpr fun γ_hat hγ_hat ↦
      discreteOTCost_diag_barycentric_le x₀ hp₀_pos xⱼ hγ_star hmin hγ_hat

/-- **Lemma 2.1 (`\label{lem: ot barycentric projection}`, `arxiv.tex:L304-307`)**: Monge-map
optimality of the discrete OT barycentric projection: for any Borel-measurable map `T` sending each
`x₀ n` to `otBarycentricPoint p₀ xⱼ γ_star n`, `T` is a Kantorovich-optimal transport map from
`finiteProbMeasure x₀ p₀` to `otBarycentricMeasure p₀ xⱼ γ_star`, and its graph plan is an optimal
coupling. -/
theorem isKantorovichOptimalTransportMap_otBarycentricPoint {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)}
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hTm : Measurable T)
    (hTx : ∀ n, T (x₀ n) = otBarycentricPoint p₀ xⱼ γ_star n) :
    TauCeti.IsKantorovichOptimalTransportMap sqDistCost
        (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) T ∧
      TauCeti.IsOptimalCoupling sqDistCost
        (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀))
        (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) := by
  have hgraph : MeasureTheory.discreteCouplingMeasure x₀ (otBarycentricPoint p₀ xⱼ γ_star)
      (discreteDiagPlan p₀) = TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀) :=
    discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀
      (otBarycentricPoint p₀ xⱼ γ_star) p₀ hTm hTx
  have hopt_graph : TauCeti.IsOptimalCoupling sqDistCost
      (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) :=
    hgraph ▸ isOptimalCoupling_otBarycentricMeasure x₀ hp₀ hp₀_pos xⱼ hγ_star hopt
  have hlaw : HasLaw T (otBarycentricMeasure p₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀) :=
    (TauCeti.isCoupling_graphPlan_iff hTm.aemeasurable).mp hopt_graph.toIsCoupling
  exact ⟨(TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw
    measurable_sqDistCost.aemeasurable).mpr hopt_graph, hopt_graph⟩

/-- **Lemma 2.1 (`\label{lem: ot barycentric projection}`, `arxiv.tex:L304-307`)**: existence of a
Borel-measurable Kantorovich-optimal Monge map sending each `x₀ n` to
`otBarycentricPoint p₀ xⱼ γ_star n` whenever `x₀` is injective. -/
theorem exists_measurable_isKantorovichOptimalTransportMap_otBarycentricMeasure {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧ (∀ n, T (x₀ n) = otBarycentricPoint p₀ xⱼ γ_star n) ∧
        TauCeti.IsKantorovichOptimalTransportMap sqDistCost
          (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) T := by
  refine ⟨discretePointMap x₀ (otBarycentricPoint p₀ xⱼ γ_star),
    measurable_discretePointMap _ _,
    discretePointMap_apply_of_injective hx₀ _, ?_⟩
  exact (isKantorovichOptimalTransportMap_otBarycentricPoint hp₀ hp₀_pos xⱼ hγ_star hopt
    (measurable_discretePointMap _ _) (discretePointMap_apply_of_injective hx₀ _)).1

/-- If a discrete coupling `γ_star` is induced by a map `T` on injective reference atoms `x₀` with
positive weights `p₀`, then `otBarycentricPoint p₀ xⱼ γ_star n = T (x₀ n)`. -/
theorem otBarycentricPoint_eq_of_graphPlan {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀))
    (n : Fin N₀) :
    otBarycentricPoint p₀ xⱼ γ_star n = T (x₀ n) := by
  classical
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ if z.1 = x₀ n then z.2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurable_fst (measurableSet_singleton (x₀ n))) measurable_snd
      measurable_const
  have hT_ae : AEMeasurable T (MeasureTheory.finiteProbMeasure x₀ p₀) :=
    MeasureTheory.aemeasurable_finiteProbMeasure x₀ p₀ T
  have hint_lhs : ∫ z, f z ∂MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star =
      ∑ m : Fin Nⱼ, γ_star n m • xⱼ m := by
    rw [MeasureTheory.integral_discreteCouplingMeasure x₀ xⱼ hγ_star.nonneg f,
      Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hk
      exact Finset.sum_eq_zero fun m _ ↦ by simp [f, hx₀.ne hk]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hint_rhs : ∫ z, f z ∂TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀) =
      p₀ n • T (x₀ n) := by
    rw [TauCeti.integral_graphPlan hT_ae hf_meas.aestronglyMeasurable,
      MeasureTheory.integral_finiteProbMeasure x₀ (fun k ↦ (hp₀ k).le),
      Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hk; simp [f, hx₀.ne hk]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have heq : ∑ m : Fin Nⱼ, γ_star n m • xⱼ m = p₀ n • T (x₀ n) := by
    rw [← hint_lhs, hgraph, hint_rhs]
  rw [otBarycentricPoint_apply, heq, smul_smul, inv_mul_cancel₀ (hp₀ n).ne', one_smul]

/-- If `discreteCouplingMeasure x₀ xⱼ γ_star` is induced by a map `T` on injective reference atoms
`x₀` with positive weights `p₀`, then `otBarycentricMeasure p₀ xⱼ γ_star` coincides with the
target measure `finiteProbMeasure xⱼ pⱼ`. -/
theorem otBarycentricMeasure_eq_of_graphPlan {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀)) :
    otBarycentricMeasure p₀ xⱼ γ_star = MeasureTheory.finiteProbMeasure xⱼ pⱼ := by
  have hpts : ∀ n, otBarycentricPoint p₀ xⱼ γ_star n = T (x₀ n) :=
    otBarycentricPoint_eq_of_graphPlan hx₀ hp₀ xⱼ hγ_star hgraph
  let T' := discretePointMap x₀ (otBarycentricPoint p₀ xⱼ γ_star)
  have hT'_meas : Measurable T' := measurable_discretePointMap _ _
  have hae : T =ᵐ[MeasureTheory.finiteProbMeasure x₀ p₀] T' := by
    rw [Filter.EventuallyEq, ae_iff,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have heq : T (x₀ n) = T' (x₀ n) := by
      rw [← hpts n]; exact (discretePointMap_apply_of_injective hx₀ _ n).symm
    simp [heq]
  have hsnd₁ : (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star).snd =
      MeasureTheory.finiteProbMeasure xⱼ pⱼ :=
    (MeasureTheory.isCoupling_discreteCouplingMeasure x₀ xⱼ hγ_star).snd_eq
  have hsnd₂ : (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀)).snd =
      otBarycentricMeasure p₀ xⱼ γ_star := by
    rw [TauCeti.graphPlan_congr hae, TauCeti.snd_graphPlan hT'_meas.aemeasurable,
      MeasureTheory.map_finiteProbMeasure x₀ p₀ hT'_meas, otBarycentricMeasure_def]
    congr 1; funext n
    exact discretePointMap_apply_of_injective hx₀ _ n
  rw [← hsnd₂, ← hgraph, hsnd₁]

/-- For every optimal discrete coupling `γ_star`, the squared discrete tangent norm of
`discreteLOTEmbedding x₀ p₀ xⱼ γ_star` equals `otCost` between `finiteProbMeasure x₀ p₀` and
`otBarycentricMeasure p₀ xⱼ γ_star`. -/
theorem discreteLOTEmbedding_tangentNormSq_eq_otCost_barycentric {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star) =
      otCost (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) := by
  have hopt_bary := isOptimalCoupling_otBarycentricMeasure x₀ hp₀ hp₀_pos xⱼ hγ_star hopt
  rw [otBarycentricMeasure_def] at hopt_bary ⊢
  rw [otCost_finiteProbMeasure_eq_discreteOTCost x₀ (otBarycentricPoint p₀ xⱼ γ_star)
    (isDiscreteCoupling_discreteDiagPlan hp₀.nonneg) hopt_bary,
    discreteTangentNormSq_apply, discreteOTCost_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n
    (fun m _ hm ↦ by simp [discreteDiagPlan_of_ne p₀ hm.symm])
    (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  rw [discreteDiagPlan_self, discreteLOTEmbedding_apply, norm_sub_rev]

/-- Monge-map norm consistency of discrete LOT: when an optimal coupling `γ_star` is induced by a
map `T` on injective reference atoms `x₀` with positive probability weights `p₀`,
`discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star)` equals both
`otCost (finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star)` and
`otCost (finiteProbMeasure x₀ p₀) (finiteProbMeasure xⱼ pⱼ)`. -/
theorem discreteLOTEmbedding_tangentNormSq_eq_otCost_of_graphPlan {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀)) :
    discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star) =
        otCost (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) ∧
      discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star) =
        otCost (MeasureTheory.finiteProbMeasure x₀ p₀)
          (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
  have h1 :=
    discreteLOTEmbedding_tangentNormSq_eq_otCost_barycentric x₀ hp₀ hp₀_pos xⱼ hγ_star hopt
  refine ⟨h1, ?_⟩
  rw [h1, otBarycentricMeasure_eq_of_graphPlan hx₀ hp₀_pos xⱼ hγ_star hgraph]

/-- Full consistency of discrete LOT under `IsPlanInducedByMap`: if an optimal discrete coupling
`γ_star` satisfies `IsPlanInducedByMap (discreteCouplingMeasure x₀ xⱼ γ_star) T` on injective
reference atoms `x₀` with positive probability weights `p₀`, then `otBarycentricPoint` agrees with
`T` on `x₀`, `otBarycentricMeasure` equals `finiteProbMeasure xⱼ pⱼ`, and the squared discrete
tangent norm equals both `otCost` to `otBarycentricMeasure` and `otCost` to `μⱼ`. -/
theorem discreteLOTEmbedding_tangentNormSq_eq_otCost_of_isPlanInducedByMap {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ} (hγ_star : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    (hopt : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hind : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star) T) :
    (∀ n, otBarycentricPoint p₀ xⱼ γ_star n = T (x₀ n)) ∧
      otBarycentricMeasure p₀ xⱼ γ_star = MeasureTheory.finiteProbMeasure xⱼ pⱼ ∧
      discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star) =
        otCost (MeasureTheory.finiteProbMeasure x₀ p₀) (otBarycentricMeasure p₀ xⱼ γ_star) ∧
      discreteTangentNormSq p₀ (discreteLOTEmbedding x₀ p₀ xⱼ γ_star) =
        otCost (MeasureTheory.finiteProbMeasure x₀ p₀)
          (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
  have hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γ_star =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ p₀) := by
    rw [hind.eq_graphPlan,
      (MeasureTheory.isCoupling_discreteCouplingMeasure x₀ xⱼ hγ_star).fst_eq]
  exact ⟨otBarycentricPoint_eq_of_graphPlan hx₀ hp₀_pos xⱼ hγ_star hgraph,
    otBarycentricMeasure_eq_of_graphPlan hx₀ hp₀_pos xⱼ hγ_star hgraph,
    discreteLOTEmbedding_tangentNormSq_eq_otCost_of_graphPlan hx₀ hp₀ hp₀_pos xⱼ hγ_star hopt
      hgraph⟩

/-- Pointwise idempotence of `otBarycentricPoint` under `discreteDiagPlan p₀` for strictly
positive weights `p₀`. -/
@[simp]
theorem otBarycentricPoint_idempotent {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (y : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    otBarycentricPoint p₀ y (discreteDiagPlan p₀) = y := by
  ext n
  rw [otBarycentricPoint_apply, Finset.sum_eq_single n
    (fun m _ hm ↦ by simp [discreteDiagPlan_of_ne p₀ hm.symm])
    (fun hn ↦ absurd (Finset.mem_univ n) hn),
    discreteDiagPlan_self, smul_smul, inv_mul_cancel₀ (hp₀ n).ne', one_smul]

/-- Measure-level idempotence of the discrete OT barycentric projection: projecting
`otBarycentricMeasure p₀ xⱼ γ_star` onto `μ₀` along its optimal coupling `discreteDiagPlan p₀`
returns `otBarycentricMeasure p₀ xⱼ γ_star` unchanged. -/
@[simp]
theorem otBarycentricMeasure_idempotent {d N₀ Nⱼ : ℕ} {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γ_star : Fin N₀ → Fin Nⱼ → ℝ) :
    otBarycentricMeasure p₀ (otBarycentricPoint p₀ xⱼ γ_star) (discreteDiagPlan p₀) =
      otBarycentricMeasure p₀ xⱼ γ_star := by
  rw [otBarycentricMeasure_def, otBarycentricMeasure_def, otBarycentricPoint_idempotent hp₀]

/-- Convexity preservation of the discrete OT barycentric projection: when target points `xⱼ` lie
in a convex set `Ω` and `γ_star` is a discrete coupling with `0 < p₀ n`, each barycentric point
`otBarycentricPoint p₀ xⱼ γ_star n` lies in `Ω`. -/
theorem otBarycentricPoint_mem_of_convex {d N₀ Nⱼ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω)
    {p₀ : Fin N₀ → ℝ} {pⱼ : Fin Nⱼ → ℝ}
    {xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)} (hxⱼ : ∀ m, xⱼ m ∈ Ω)
    {γ_star : Fin N₀ → Fin Nⱼ → ℝ}
    (hγ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γ_star)
    {n : Fin N₀} (hp₀ : 0 < p₀ n) :
    otBarycentricPoint p₀ xⱼ γ_star n ∈ Ω := by
  have hcm : otBarycentricPoint p₀ xⱼ γ_star n =
      Finset.univ.centerMass (γ_star n) xⱼ := by
    rw [otBarycentricPoint_apply, Finset.centerMass, hγ.sum_snd n]
  rw [hcm]
  exact hΩ.centerMass_mem (fun m _ ↦ hγ.nonneg n m)
    ((hγ.sum_snd n).symm ▸ hp₀) (fun m _ ↦ hxⱼ m)

/-! ### 3. Convex interpolation of optimal discrete diagonal plans -/

/-- **Lemma C.1 (`\label{lem: lot geodesic}`, `arxiv.tex:L1022-1025`)**: matrix form of convex
stability of optimal diagonal plans: if `discreteDiagPlan p₀` minimizes `discreteOTCost x₀ x₁` and
`discreteOTCost x₀ x₂` over `IsDiscreteCoupling p₀ p₀`, then for every `t ∈ [0, 1]` it also
minimizes `discreteOTCost x₀ (fun k ↦ (1 - t) • x₁ k + t • x₂ k)`. -/
theorem discreteOTCost_diag_interp_le {d N₀ : ℕ}
    (x₀ x₁ x₂ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (hopt₁ : ∀ γ : Fin N₀ → Fin N₀ → ℝ, MeasureTheory.IsDiscreteCoupling p₀ p₀ γ →
      discreteOTCost x₀ x₁ (discreteDiagPlan p₀) ≤ discreteOTCost x₀ x₁ γ)
    (hopt₂ : ∀ γ : Fin N₀ → Fin N₀ → ℝ, MeasureTheory.IsDiscreteCoupling p₀ p₀ γ →
      discreteOTCost x₀ x₂ (discreteDiagPlan p₀) ≤ discreteOTCost x₀ x₂ γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {γ : Fin N₀ → Fin N₀ → ℝ} (hγ : MeasureTheory.IsDiscreteCoupling p₀ p₀ γ) :
    discreteOTCost x₀ (fun k ↦ (1 - t) • x₁ k + t • x₂ k) (discreteDiagPlan p₀) ≤
      discreteOTCost x₀ (fun k ↦ (1 - t) • x₁ k + t • x₂ k) γ := by
  have hdiag : MeasureTheory.IsDiscreteCoupling p₀ p₀ (discreteDiagPlan p₀) :=
    isDiscreteCoupling_discreteDiagPlan hp₀
  have h₁ := hopt₁ γ hγ
  have h₂ := hopt₂ γ hγ
  rw [discreteOTCost_eq_marginals_sub_two_inner x₀ x₁ hdiag,
    discreteOTCost_eq_marginals_sub_two_inner x₀ x₁ hγ] at h₁
  rw [discreteOTCost_eq_marginals_sub_two_inner x₀ x₂ hdiag,
    discreteOTCost_eq_marginals_sub_two_inner x₀ x₂ hγ] at h₂
  have hlin : ∀ γ' : Fin N₀ → Fin N₀ → ℝ,
      (∑ k : Fin N₀, ∑ k' : Fin N₀,
          inner ℝ (x₀ k) ((1 - t) • x₁ k' + t • x₂ k') * γ' k k') =
        (1 - t) * (∑ k : Fin N₀, ∑ k' : Fin N₀, inner ℝ (x₀ k) (x₁ k') * γ' k k') +
          t * (∑ k : Fin N₀, ∑ k' : Fin N₀, inner ℝ (x₀ k) (x₂ k') * γ' k k') := fun γ' ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [discreteOTCost_eq_marginals_sub_two_inner x₀ _ hdiag,
    discreteOTCost_eq_marginals_sub_two_inner x₀ _ hγ,
    hlin (discreteDiagPlan p₀), hlin γ]
  nlinarith

/-- **Lemma C.1 (`\label{lem: lot geodesic}`, `arxiv.tex:L1022-1025`)**: Kantorovich coupling
optimality of `discreteDiagPlan p₀` along the convex interpolation
`k ↦ (1 - t) • x₁ k + t • x₂ k` of two target configurations for which `discreteDiagPlan p₀` is
optimal. -/
theorem isOptimalCoupling_diag_interp {d N₀ : ℕ}
    (x₀ x₁ x₂ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀)
    (hopt₁ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ x₁ (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure x₁ p₀))
    (hopt₂ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ x₂ (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure x₂ p₀))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ (fun k ↦ (1 - t) • x₁ k + t • x₂ k)
        (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure (fun k ↦ (1 - t) • x₁ k + t • x₂ k) p₀) := by
  have hdiag := isDiscreteCoupling_discreteDiagPlan hp₀.nonneg
  have hmin₁ := (isOptimalCoupling_discreteCouplingMeasure_iff x₀ x₁ hp₀ hdiag).mp hopt₁
  have hmin₂ := (isOptimalCoupling_discreteCouplingMeasure_iff x₀ x₂ hp₀ hdiag).mp hopt₂
  exact (isOptimalCoupling_discreteCouplingMeasure_iff x₀ _ hp₀ hdiag).mpr fun γ hγ ↦
    discreteOTCost_diag_interp_le x₀ x₁ x₂ hp₀.nonneg hmin₁ hmin₂ ht hγ

/-- **Lemma C.1 (`\label{lem: lot geodesic}`, `arxiv.tex:L1022-1025`)**: Monge-map form of convex
interpolation: if measurable maps `T₁` and `T₂` send `x₀ k` to `x₁ k` and `x₂ k` and solve
`OT(μ₀, μ₁)` and `OT(μ₀, μ₂)`, then for `t ∈ [0, 1]` any measurable map `Tₜ` sending `x₀ k` to
`(1 - t) • x₁ k + t • x₂ k` solves `OT(μ₀, μₜ)`. -/
theorem isKantorovichOptimalTransportMap_interp_of_diag {d N₀ : ℕ}
    (x₀ x₁ x₂ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀)
    {T₁ T₂ Tₜ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT₁m : Measurable T₁) (hT₁x : ∀ k, T₁ (x₀ k) = x₁ k)
    (hT₁ : TauCeti.IsKantorovichOptimalTransportMap sqDistCost
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure x₁ p₀) T₁)
    (hT₂m : Measurable T₂) (hT₂x : ∀ k, T₂ (x₀ k) = x₂ k)
    (hT₂ : TauCeti.IsKantorovichOptimalTransportMap sqDistCost
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure x₂ p₀) T₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hTₜm : Measurable Tₜ) (hTₜx : ∀ k, Tₜ (x₀ k) = (1 - t) • x₁ k + t • x₂ k) :
    TauCeti.IsKantorovichOptimalTransportMap sqDistCost
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure (fun k ↦ (1 - t) • x₁ k + t • x₂ k) p₀) Tₜ := by
  have hopt₁ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ x₁ (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure x₁ p₀) := by
    rw [discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ x₁ p₀ hT₁m hT₁x]
    exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT₁.toHasLaw measurable_sqDistCost.aemeasurable).mp hT₁
  have hopt₂ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ x₂ (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure x₂ p₀) := by
    rw [discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ x₂ p₀ hT₂m hT₂x]
    exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT₂.toHasLaw measurable_sqDistCost.aemeasurable).mp hT₂
  have hopt_t : TauCeti.IsOptimalCoupling sqDistCost
      (TauCeti.graphPlan Tₜ (MeasureTheory.finiteProbMeasure x₀ p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure (fun k ↦ (1 - t) • x₁ k + t • x₂ k) p₀) := by
    rw [← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ _ p₀ hTₜm hTₜx]
    exact isOptimalCoupling_diag_interp x₀ x₁ x₂ hp₀ hopt₁ hopt₂ ht
  have hlaw : HasLaw Tₜ (MeasureTheory.finiteProbMeasure (fun k ↦ (1 - t) • x₁ k + t • x₂ k) p₀)
      (MeasureTheory.finiteProbMeasure x₀ p₀) :=
    (TauCeti.isCoupling_graphPlan_iff hTₜm.aemeasurable).mp hopt_t.toIsCoupling
  exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hlaw measurable_sqDistCost.aemeasurable).mpr hopt_t

/-! ### 4. Constant-speed discrete LOT geodesics -/

private lemma add_lotGeodesicVec_discreteLOTEmbedding {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (γᵢ : Fin N₀ → Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ)
    (t : ℝ) (n : Fin N₀) :
    x₀ n + lotGeodesicVec (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) t n =
      (1 - t) • otBarycentricPoint p₀ xᵢ γᵢ n + t • otBarycentricPoint p₀ xⱼ γⱼ n := by
  simp only [lotGeodesicVec_apply, discreteLOTEmbedding_apply]
  module

/-- Left endpoint `t = 0` of `lotGeodesic` between two discrete LOT embeddings recovers the OT
barycentric projection `otBarycentricMeasure p₀ xᵢ γᵢ`. -/
theorem lotGeodesic_zero_eq_otBarycentricMeasure {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (γᵢ : Fin N₀ → Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) 0 =
      otBarycentricMeasure p₀ xᵢ γᵢ := by
  rw [lotGeodesic_zero, otBarycentricMeasure_def]
  congr 1; funext n
  simp [discreteLOTEmbedding_apply]

/-- Right endpoint `t = 1` of `lotGeodesic` between two discrete LOT embeddings recovers the OT
barycentric projection `otBarycentricMeasure p₀ xⱼ γⱼ`. -/
theorem lotGeodesic_one_eq_otBarycentricMeasure {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (p₀ : Fin N₀ → ℝ)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (γᵢ : Fin N₀ → Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) 1 =
      otBarycentricMeasure p₀ xⱼ γⱼ := by
  rw [lotGeodesic_one, otBarycentricMeasure_def]
  congr 1; funext n
  simp [discreteLOTEmbedding_apply]

/-- For every `s ∈ [0, 1]`, the diagonal coupling `discreteDiagPlan p₀` solves the OT problem
between `finiteProbMeasure x₀ p₀` and `lotGeodesic x₀ p₀ uᵢ uⱼ s`. -/
theorem isOptimalCoupling_lotGeodesic {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    {γᵢ : Fin N₀ → Fin Nᵢ → ℝ} (hγᵢ : MeasureTheory.IsDiscreteCoupling p₀ pᵢ γᵢ)
    (hoptᵢ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ))
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ)
    (hoptⱼ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀
        (fun n ↦ x₀ n + lotGeodesicVec (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
          (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s n)
        (discreteDiagPlan p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s) := by
  have h₁ := isOptimalCoupling_otBarycentricMeasure x₀ hp₀ hp₀_pos xᵢ hγᵢ hoptᵢ
  have h₂ := isOptimalCoupling_otBarycentricMeasure x₀ hp₀ hp₀_pos xⱼ hγⱼ hoptⱼ
  rw [otBarycentricMeasure_def] at h₁ h₂
  have hpts : (fun n ↦ x₀ n + lotGeodesicVec (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s n) =
      fun n ↦ (1 - s) • otBarycentricPoint p₀ xᵢ γᵢ n + s • otBarycentricPoint p₀ xⱼ γⱼ n :=
    funext (add_lotGeodesicVec_discreteLOTEmbedding x₀ p₀ xᵢ γᵢ xⱼ γⱼ s)
  rw [lotGeodesic_def, hpts]
  exact isOptimalCoupling_diag_interp x₀ _ _ hp₀ h₁ h₂ hs

/-- When `x₀` is injective, `discretePointMap` sending `x₀ n` to `x₀ n + lotGeodesicVec uᵢ uⱼ s n`
is a Kantorovich-optimal Monge map from `finiteProbMeasure x₀ p₀` to `lotGeodesic x₀ p₀ uᵢ uⱼ s`
for every `s ∈ [0, 1]`. -/
theorem isKantorovichOptimalTransportMap_lotGeodesic {d N₀ Nᵢ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    {γᵢ : Fin N₀ → Fin Nᵢ → ℝ} (hγᵢ : MeasureTheory.IsDiscreteCoupling p₀ pᵢ γᵢ)
    (hoptᵢ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ))
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ)
    (hoptⱼ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsKantorovichOptimalTransportMap sqDistCost
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s)
      (discretePointMap x₀ (fun n ↦ x₀ n + lotGeodesicVec (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s n)) := by
  let yₛ := fun n ↦ x₀ n + lotGeodesicVec (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
    (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s n
  let Tₛ := discretePointMap x₀ yₛ
  have hTm : Measurable Tₛ := measurable_discretePointMap _ _
  have hopt_graph : TauCeti.IsOptimalCoupling sqDistCost
      (TauCeti.graphPlan Tₛ (MeasureTheory.finiteProbMeasure x₀ p₀))
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s) := by
    rw [← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ yₛ p₀ hTm
      (discretePointMap_apply_of_injective hx₀ yₛ)]
    exact isOptimalCoupling_lotGeodesic x₀ hp₀ hp₀_pos xᵢ hγᵢ hoptᵢ xⱼ hγⱼ hoptⱼ hs
  have hlaw : HasLaw Tₛ
      (lotGeodesic x₀ p₀ (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ)
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) s)
      (MeasureTheory.finiteProbMeasure x₀ p₀) :=
    (TauCeti.isCoupling_graphPlan_iff hTm.aemeasurable).mp hopt_graph.toIsCoupling
  exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hlaw measurable_sqDistCost.aemeasurable).mpr hopt_graph

/-- Under `discreteDiagPlan p₀` with strictly positive weights `p₀`, the discrete LOT embedding of
`n ↦ x₀ n + u n` equals `u`. -/
@[simp]
theorem discreteLOTEmbedding_lotGeodesic_eq {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ} (hp₀ : ∀ n, 0 < p₀ n)
    (u : Fin N₀ → EuclideanSpace ℝ (Fin d)) :
    discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + u n) (discreteDiagPlan p₀) = u := by
  ext n
  rw [discreteLOTEmbedding_apply, otBarycentricPoint_idempotent hp₀, add_sub_cancel_left]

/-- Quadratic scaling of `discreteLOTDiscrepancy` along `lotGeodesicVec`. -/
theorem discreteLOTDiscrepancy_lotGeodesicVec_eq {d N₀ : ℕ} (p₀ : Fin N₀ → ℝ)
    (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    discreteLOTDiscrepancy p₀ (lotGeodesicVec uᵢ uⱼ s) (lotGeodesicVec uᵢ uⱼ t) =
      (t - s) ^ 2 * discreteLOTDiscrepancy p₀ uᵢ uⱼ := by
  rw [discreteLOTDiscrepancy_eq_sum, discreteLOTDiscrepancy_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lotGeodesicVec_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]

/-- Constant-speed scaling of `Real.sqrt (discreteLOTDiscrepancy p₀ · ·)` along `lotGeodesicVec`
for `s ≤ t` and nonnegative weights `p₀`. -/
theorem sqrt_discreteLOTDiscrepancy_lotGeodesicVec {d N₀ : ℕ} {p₀ : Fin N₀ → ℝ}
    (hp₀ : ∀ n, 0 ≤ p₀ n) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {s t : ℝ} (hst : s ≤ t) :
    Real.sqrt (discreteLOTDiscrepancy p₀ (lotGeodesicVec uᵢ uⱼ s) (lotGeodesicVec uᵢ uⱼ t)) =
      (t - s) *
        Real.sqrt (discreteLOTDiscrepancy p₀ (lotGeodesicVec uᵢ uⱼ 0) (lotGeodesicVec uᵢ uⱼ 1)) ∧
    Real.sqrt (discreteLOTDiscrepancy p₀ (lotGeodesicVec uᵢ uⱼ s) (lotGeodesicVec uᵢ uⱼ t)) =
      (t - s) * Real.sqrt (discreteLOTDiscrepancy p₀ uᵢ uⱼ) := by
  have hmain :
      Real.sqrt (discreteLOTDiscrepancy p₀ (lotGeodesicVec uᵢ uⱼ s) (lotGeodesicVec uᵢ uⱼ t)) =
        (t - s) * Real.sqrt (discreteLOTDiscrepancy p₀ uᵢ uⱼ) := by
    rw [discreteLOTDiscrepancy_lotGeodesicVec_eq,
      Real.sqrt_mul' ((t - s) ^ 2) (discreteLOTDiscrepancy_nonneg hp₀ uᵢ uⱼ),
      Real.sqrt_sq (sub_nonneg.mpr hst)]
  refine ⟨?_, hmain⟩
  simpa only [lotGeodesicVec_zero, lotGeodesicVec_one] using hmain

/-- **Proposition 2.2 (`\label{thm: lot geodesic}`, `arxiv.tex:L351-356`, Appendix C
`arxiv.tex:L1056-1072`)**: full discrete LOT geodesic theorem: for injective reference atoms `x₀`
with positive probability weights `p₀` and optimal couplings `γᵢ, γⱼ`, the curve
`ρ̂ = lotGeodesic x₀ p₀ uᵢ uⱼ` connects `otBarycentricMeasure p₀ xᵢ γᵢ` at `0` to
`otBarycentricMeasure p₀ xⱼ γⱼ` at `1`, admits `discreteDiagPlan p₀` (and `discretePointMap`) as
an optimal transport plan from `μ₀` at every `r ∈ [0, 1]` with discrete LOT embedding
`lotGeodesicVec uᵢ uⱼ r`, and satisfies the constant-speed LOT geodesic equation on those
embeddings for all `0 ≤ s ≤ t ≤ 1`. -/
theorem lotGeodesic_isOptimal_and_constantSpeed {d N₀ Nᵢ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (hp₀ : MeasureTheory.IsWeightVec p₀) (hp₀_pos : ∀ n, 0 < p₀ n)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    {γᵢ : Fin N₀ → Fin Nᵢ → ℝ} (hγᵢ : MeasureTheory.IsDiscreteCoupling p₀ pᵢ γᵢ)
    (hoptᵢ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ))
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ)
    (hoptⱼ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    let uᵢ := discreteLOTEmbedding x₀ p₀ xᵢ γᵢ
    let uⱼ := discreteLOTEmbedding x₀ p₀ xⱼ γⱼ
    lotGeodesic x₀ p₀ uᵢ uⱼ 0 = otBarycentricMeasure p₀ xᵢ γᵢ ∧
    lotGeodesic x₀ p₀ uᵢ uⱼ 1 = otBarycentricMeasure p₀ xⱼ γⱼ ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.IsKantorovichOptimalTransportMap sqDistCost
        (MeasureTheory.finiteProbMeasure x₀ p₀) (lotGeodesic x₀ p₀ uᵢ uⱼ r)
        (discretePointMap x₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ r n)) ∧
      discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ r n)
        (discreteDiagPlan p₀) = lotGeodesicVec uᵢ uⱼ r) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Real.sqrt (discreteLOTDiscrepancy p₀
        (discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ s n)
          (discreteDiagPlan p₀))
        (discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ t n)
          (discreteDiagPlan p₀))) =
      (t - s) * Real.sqrt (discreteLOTDiscrepancy p₀
        (discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ 0 n)
          (discreteDiagPlan p₀))
        (discreteLOTEmbedding x₀ p₀ (fun n ↦ x₀ n + lotGeodesicVec uᵢ uⱼ 1 n)
          (discreteDiagPlan p₀)))) := by
  refine ⟨lotGeodesic_zero_eq_otBarycentricMeasure x₀ p₀ xᵢ γᵢ xⱼ γⱼ,
    lotGeodesic_one_eq_otBarycentricMeasure x₀ p₀ xᵢ γᵢ xⱼ γⱼ,
    fun r hr ↦ ⟨isKantorovichOptimalTransportMap_lotGeodesic hx₀ hp₀ hp₀_pos xᵢ hγᵢ hoptᵢ
      xⱼ hγⱼ hoptⱼ hr, discreteLOTEmbedding_lotGeodesic_eq x₀ hp₀_pos _⟩,
    fun s t _ hst _ ↦ ?_⟩
  simp only [discreteLOTEmbedding_lotGeodesic_eq x₀ hp₀_pos]
  exact (sqrt_discreteLOTDiscrepancy_lotGeodesicVec hp₀.nonneg _ _ hst).1

/-! ### 5. Concrete non-vacuity witness with genuine mass splitting -/

private def witnessPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma inner_witnessPt (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (witnessPt a₁ b₁) (witnessPt a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [witnessPt, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `N₀ = 2`, `Nᵢ = 2`, and `Nⱼ = 3`:
exhibits injective reference atoms `x₀` with strictly positive probability weights `p₀`, target
measures `(xᵢ, pᵢ)` and `(xⱼ, pⱼ)`, and optimal discrete couplings `γᵢ` and `γⱼ` where mass
genuinely splits (`otBarycentricMeasure p₀ xⱼ γⱼ ≠ finiteProbMeasure xⱼ pⱼ`) and the LOT geodesic
has strictly positive speed (`0 < discreteLOTDiscrepancy p₀ uᵢ uⱼ`), simultaneously satisfying all
hypotheses of the barycentric projection and LOT geodesic theorems. -/
theorem exists_discreteLOT_massSplitting_witness :
    ∃ (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (pᵢ : Fin 2 → ℝ) (γᵢ : Fin 2 → Fin 2 → ℝ)
      (xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pⱼ : Fin 3 → ℝ) (γⱼ : Fin 2 → Fin 3 → ℝ),
      Function.Injective x₀ ∧
      MeasureTheory.IsWeightVec p₀ ∧
      (∀ n, 0 < p₀ n) ∧
      MeasureTheory.IsDiscreteCoupling p₀ pᵢ γᵢ ∧
      TauCeti.IsOptimalCoupling sqDistCost
        (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xᵢ pᵢ) ∧
      MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ ∧
      TauCeti.IsOptimalCoupling sqDistCost
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      otBarycentricMeasure p₀ xⱼ γⱼ ≠ MeasureTheory.finiteProbMeasure xⱼ pⱼ ∧
      0 < discreteLOTDiscrepancy p₀
        (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ) (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) := by
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![witnessPt 0 0, witnessPt 1 0]
  let p₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![witnessPt 0 1, witnessPt 1 1]
  let pᵢ : Fin 2 → ℝ := p₀
  let γᵢ : Fin 2 → Fin 2 → ℝ := discreteDiagPlan p₀
  let xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![witnessPt 0 1, witnessPt 0 (-1), witnessPt 2 0]
  let pⱼ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let γⱼ : Fin 2 → Fin 3 → ℝ := ![![1 / 4, 1 / 4, 0], ![0, 0, 1 / 2]]
  have hx₀ : Function.Injective x₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have h0 : (x₀ 0).ofLp 0 = (x₀ 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hab
      norm_num [x₀, witnessPt] at h0
    · exfalso
      have h0 : (x₀ 1).ofLp 0 = (x₀ 0).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hab
      norm_num [x₀, witnessPt] at h0
    · rfl
  have hp₀_pos : ∀ n : Fin 2, 0 < p₀ n := by intro n; fin_cases n <;> norm_num [p₀]
  have hp₀ : MeasureTheory.IsWeightVec p₀ := by
    refine ⟨fun n ↦ (hp₀_pos n).le, ?_⟩
    norm_num [p₀, Fin.sum_univ_two]
  have hγᵢ : MeasureTheory.IsDiscreteCoupling p₀ pᵢ γᵢ :=
    isDiscreteCoupling_discreteDiagPlan hp₀.nonneg
  have hoptᵢ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ) := by
    rw [isOptimalCoupling_discreteCouplingMeasure_iff x₀ xᵢ hp₀ hγᵢ]
    intro γ hγ
    have hle11 : γ 1 1 ≤ 1 / 2 := by simpa [pᵢ, p₀] using hγ.le_right 1 1
    rw [discreteOTCost_eq_marginals_sub_two_inner x₀ xᵢ hγᵢ,
      discreteOTCost_eq_marginals_sub_two_inner x₀ xᵢ hγ]
    simp only [Fin.sum_univ_two, x₀, xᵢ, γᵢ, p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, discreteDiagPlan_self,
      discreteDiagPlan_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
      discreteDiagPlan_of_ne _ (by decide : (1 : Fin 2) ≠ 0), inner_witnessPt]
    linarith
  have hγⱼ : MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ := by
    refine ⟨?_, ?_, ?_⟩
    · intro n m; fin_cases n <;> fin_cases m <;> norm_num [γⱼ]
    · intro n; fin_cases n <;> norm_num [γⱼ, p₀, Fin.sum_univ_three]
    · intro m; fin_cases m <;> norm_num [γⱼ, pⱼ, Fin.sum_univ_two]
  have hoptⱼ : TauCeti.IsOptimalCoupling sqDistCost
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀)
      (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
    rw [isOptimalCoupling_discreteCouplingMeasure_iff x₀ xⱼ hp₀ hγⱼ]
    intro γ hγ
    have hle12 : γ 1 2 ≤ 1 / 2 := by simpa [pⱼ] using hγ.le_right 1 2
    rw [discreteOTCost_eq_marginals_sub_two_inner x₀ xⱼ hγⱼ,
      discreteOTCost_eq_marginals_sub_two_inner x₀ xⱼ hγ]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, x₀, xⱼ, γⱼ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, inner_witnessPt]
    linarith
  have hsplit : otBarycentricMeasure p₀ xⱼ γⱼ ≠ MeasureTheory.finiteProbMeasure xⱼ pⱼ := by
    intro heq
    have hb0 : otBarycentricPoint p₀ xⱼ γⱼ 0 = witnessPt 0 0 := by
      ext k; fin_cases k <;>
        simp [otBarycentricPoint_apply, Fin.sum_univ_three, p₀, xⱼ, γⱼ, witnessPt]
    have hb1 : otBarycentricPoint p₀ xⱼ γⱼ 1 = witnessPt 2 0 := by
      ext k; fin_cases k <;>
        simp [otBarycentricPoint_apply, Fin.sum_univ_three, p₀, xⱼ, γⱼ, witnessPt]
    have hne0 : witnessPt 0 0 ≠ witnessPt 0 1 := by
      intro h
      have h1 : (witnessPt 0 0).ofLp 1 = (witnessPt 0 1).ofLp 1 := congrArg (fun v ↦ v.ofLp 1) h
      norm_num [witnessPt] at h1
    have hne1 : witnessPt 2 0 ≠ witnessPt 0 1 := by
      intro h
      have h0 : (witnessPt 2 0).ofLp 0 = (witnessPt 0 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
      norm_num [witnessPt] at h0
    have hlhs : otBarycentricMeasure p₀ xⱼ γⱼ {witnessPt 0 1} = 0 := by
      rw [otBarycentricMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
        Fin.sum_univ_two, hb0, hb1]
      simp [hne0, hne1]
    have hrhs : MeasureTheory.finiteProbMeasure xⱼ pⱼ {witnessPt 0 1} ≠ 0 := by
      rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fin.sum_univ_three]
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (pⱼ 0) *
          ({witnessPt 0 1} : Set (EuclideanSpace ℝ (Fin 2))).indicator 1 (xⱼ 0) := by
        simp [xⱼ, pⱼ]
      exact ne_of_gt (lt_of_lt_of_le hpos (le_self_add.trans le_self_add))
    exact hrhs (heq ▸ hlhs)
  have hdisc_pos : 0 < discreteLOTDiscrepancy p₀
      (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ) (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) := by
    have hne : discreteLOTEmbedding x₀ p₀ xᵢ γᵢ ≠ discreteLOTEmbedding x₀ p₀ xⱼ γⱼ := by
      intro heq
      have h0 : (discreteLOTEmbedding x₀ p₀ xᵢ γᵢ 0).ofLp 1 =
          (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ 0).ofLp 1 :=
        congrArg (fun u ↦ (u 0).ofLp 1) heq
      simp [discreteLOTEmbedding_apply, otBarycentricPoint_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, discreteDiagPlan_self,
        discreteDiagPlan_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
        x₀, xᵢ, xⱼ, p₀, γᵢ, γⱼ, witnessPt] at h0
    exact lt_of_le_of_ne (discreteLOTDiscrepancy_nonneg hp₀.nonneg _ _)
      (Ne.symm ((discreteLOTDiscrepancy_eq_zero_iff hp₀_pos _ _).not.mpr hne))
  exact ⟨x₀, p₀, xᵢ, pᵢ, γᵢ, xⱼ, pⱼ, γⱼ, hx₀, hp₀, hp₀_pos, hγᵢ, hoptᵢ, hγⱼ, hoptⱼ,
    hsplit, hdisc_pos⟩

/-- Non-injectivity of the discrete LOT embedding on discrete probability measures: the
barycentric projection `otBarycentricMeasure p₀ xⱼ γⱼ` and the target measure
`finiteProbMeasure xⱼ pⱼ` can be distinct while having identical discrete LOT embeddings (and
zero discrete LOT discrepancy). -/
theorem exists_distinct_measures_same_discreteLOTEmbedding :
    ∃ (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pⱼ : Fin 3 → ℝ)
      (γⱼ : Fin 2 → Fin 3 → ℝ),
      Function.Injective x₀ ∧
      MeasureTheory.IsWeightVec p₀ ∧
      (∀ n, 0 < p₀ n) ∧
      MeasureTheory.IsDiscreteCoupling p₀ pⱼ γⱼ ∧
      TauCeti.IsOptimalCoupling sqDistCost
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      otBarycentricMeasure p₀ xⱼ γⱼ ≠ MeasureTheory.finiteProbMeasure xⱼ pⱼ ∧
      discreteLOTDiscrepancy p₀
        (discreteLOTEmbedding x₀ p₀ (otBarycentricPoint p₀ xⱼ γⱼ) (discreteDiagPlan p₀))
        (discreteLOTEmbedding x₀ p₀ xⱼ γⱼ) = 0 := by
  obtain ⟨x₀, p₀, _, _, _, xⱼ, pⱼ, γⱼ, hx₀, hp₀, hp₀_pos, _, _, hγⱼ, hoptⱼ, hsplit, _⟩ :=
    exists_discreteLOT_massSplitting_witness
  refine ⟨x₀, p₀, xⱼ, pⱼ, γⱼ, hx₀, hp₀, hp₀_pos, hγⱼ, hoptⱼ, hsplit, ?_⟩
  have heq : discreteLOTEmbedding x₀ p₀ (otBarycentricPoint p₀ xⱼ γⱼ) (discreteDiagPlan p₀) =
      discreteLOTEmbedding x₀ p₀ xⱼ γⱼ := by
    ext n
    simp only [discreteLOTEmbedding_apply, otBarycentricPoint_idempotent hp₀_pos]
  rw [heq, discreteLOTDiscrepancy_self]

end Papers.arxiv_2302_03232
