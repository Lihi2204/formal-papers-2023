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

public import Papers.arxiv_2302_03232.DiscreteOPT

import PaperLib.MeasureTheory.Measure.Lattice

/-!
# Discrete Linear Optimal Partial Transport Discrepancy

This module formalizes OPT cost recovery via the discrete OPT barycentric projection, discrete
Linear Optimal Partial Transport (LOPT) embeddings and discrepancy identities, and an overlapping
created-mass non-vacuity witness, proved under standard Lean axioms:

1. **OPT cost recovery via barycentric projection (Theorem 3.6)**:
   `fst_discreteCouplingMeasure_eq_optBarycentricWeight`, `optBarycentricPoint_eq_of_graphPlan`,
   `optBarycentricMeasure_eq_snd_of_graphPlan`, `optCost_barycentricMeasure_eq`,
   `optCost_eq_barycentric_add_mass_diff`, `optCost_eq_barycentric_closed_form`.
2. **Discrete LOPT embedding, unconditional Proposition 3.7, and overlapping-mass witness**:
   `loptEmbeddingOfPlan_optBarycentricMeasure_eq`, `finiteProbMeasure_inf_eq_min`,
   `tvDist_finiteProbMeasure_eq_sum_abs`,
   `loptDiscrepancy_barycentric_eq_discreteBarycentricLOPT`,
   `loptDiscrepancy_eq_barycentric_add_mass_diff`,
   `loptDiscrepancy_eq_discreteBarycentricLOPT_add_mass_diff`,
   `exists_proposition_3_7_overlapping_witness`.

## Source correspondence

Formalizes Theorem 3.6, the discrete LOPT embedding and Proposition 3.7, and Appendices F–G of
Y. Bai, I. Medri, R. Diaz Martin, R. M. S. Khan, and S. Kolouri,
*Linear Optimal Partial Transport Embedding*, `arXiv:2302.03232v5` (`arxiv.tex`):
- Theorem 3.6 (`\label{thm: barycentric projection recover opt}`) and Appendix F: cost recovery.
- Discrete LOPT embedding (`\eqref{eq: lopt embedding discrete}`) and unconditional
  Proposition 3.7 (`\label{pro: lopt dist barycentric}`, `\eqref{eq: lopt discrete general}`,
  `arxiv.tex:L502-508`) with Appendix G (`arxiv.tex:L1566-1577`): exact barycentric discrepancy
  identity, discrete sum expansion, and 2D overlapping created-mass witness (also witnessing
  `0 < loptDiscrepancy 1 eᵢ eᵢ`, `arxiv.tex:L445`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Theorem 3.6: OPT cost recovery via barycentric projection -/

/-- The first marginal of `discreteCouplingMeasure x₀ xⱼ γⱼ` (for `γⱼ ≥ 0`) equals
`finiteProbMeasure x₀ (optBarycentricWeight γⱼ)`. -/
theorem fst_discreteCouplingMeasure_eq_optBarycentricWeight {d N₀ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d))
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) :
    (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ).fst =
      MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ) :=
  (MeasureTheory.isCoupling_discreteCouplingMeasure x₀ xⱼ
    ⟨hγⱼ, fun k ↦ (optBarycentricWeight_apply γⱼ k).symm, fun _ ↦ rfl⟩).fst_eq

/-- If `discreteCouplingMeasure x₀ xⱼ γⱼ` (`γⱼ ≥ 0`) is induced by a map `T` on injective `x₀`,
then `optBarycentricPoint x₀ xⱼ γⱼ n = T (x₀ n)` whenever `0 < optBarycentricWeight γⱼ n`. -/
theorem optBarycentricPoint_eq_of_graphPlan {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hind : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) T)
    {n : Fin N₀} (hn : 0 < optBarycentricWeight γⱼ n) :
    optBarycentricPoint x₀ xⱼ γⱼ n = T (x₀ n) := by
  classical
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ if z.1 = x₀ n then z.2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurable_fst (measurableSet_singleton (x₀ n))) measurable_snd
      measurable_const
  have hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)) := by
    rw [hind.eq_graphPlan, fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xⱼ hγⱼ]
  have hint_lhs : ∫ z, f z ∂MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ =
      ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m := by
    rw [MeasureTheory.integral_discreteCouplingMeasure x₀ xⱼ hγⱼ f, Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hk
      exact Finset.sum_eq_zero fun m _ ↦ by simp [f, hx₀.ne hk]
    · intro hmem; exact absurd (Finset.mem_univ n) hmem
  have hint_rhs :
      ∫ z, f z ∂TauCeti.graphPlan T
          (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)) =
        optBarycentricWeight γⱼ n • T (x₀ n) := by
    rw [TauCeti.integral_graphPlan hind.measurable.aemeasurable hf_meas.aestronglyMeasurable,
      MeasureTheory.integral_finiteProbMeasure x₀ (optBarycentricWeight_nonneg hγⱼ),
      Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hk; simp [f, hx₀.ne hk]
    · intro hmem; exact absurd (Finset.mem_univ n) hmem
  have heq : ∑ m : Fin Nⱼ, γⱼ n m • xⱼ m = optBarycentricWeight γⱼ n • T (x₀ n) := by
    rw [← hint_lhs, hgraph, hint_rhs]
  rw [optBarycentricPoint_of_pos _ _ _ hn, heq, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

/-- If `discreteCouplingMeasure x₀ xⱼ γⱼ` (`γⱼ ≥ 0`) is induced by a map `T` on injective `x₀`,
then `optBarycentricMeasure x₀ xⱼ γⱼ` coincides with the second marginal
`(discreteCouplingMeasure x₀ xⱼ γⱼ).snd`. -/
theorem optBarycentricMeasure_eq_snd_of_graphPlan {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hind : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) T) :
    optBarycentricMeasure x₀ xⱼ γⱼ = (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ).snd := by
  let q := optBarycentricWeight γⱼ
  let T' := discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ)
  have hT'_meas : Measurable T' := measurable_discretePointMap _ _
  have hae : T =ᵐ[MeasureTheory.finiteProbMeasure x₀ q] T' := by
    rw [Filter.EventuallyEq, ae_iff,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hn : 0 < q n
    · have heq : T (x₀ n) = T' (x₀ n) := by
        rw [← optBarycentricPoint_eq_of_graphPlan hx₀ xⱼ hγⱼ hind hn]
        exact (discretePointMap_apply_of_injective hx₀ _ n).symm
      simp [heq]
    · have hq0 : q n ≤ 0 := not_lt.mp hn
      simp [ENNReal.ofReal_of_nonpos hq0]
  have hgraph : MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ =
      TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ q) := by
    rw [hind.eq_graphPlan, fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xⱼ hγⱼ]
  rw [hgraph, TauCeti.graphPlan_congr hae, TauCeti.snd_graphPlan hT'_meas.aemeasurable,
    MeasureTheory.map_finiteProbMeasure x₀ q hT'_meas, optBarycentricMeasure_def]
  congr 1; funext n
  rw [Function.comp_apply]
  exact (discretePointMap_apply_of_injective hx₀ _ n).symm

/-- Discrete closed form for `optCost lam μ⁰ (optBarycentricMeasure x₀ xⱼ γʲ)` when `γʲ` is
optimal for `OPT_λ(μ⁰, μʲ)`. -/
theorem optCost_barycentricMeasure_eq {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) {p₀ : Fin N₀ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀) (optBarycentricMeasure x₀ xⱼ γⱼ) =
      (∑ k : Fin N₀,
          optBarycentricWeight γⱼ k * ‖x₀ k - optBarycentricPoint x₀ xⱼ γⱼ k‖ ^ 2) +
        lam * ∑ k : Fin N₀, |p₀ k - optBarycentricWeight γⱼ k| := by
  have hopt_hat := isOptimalSubCoupling_optBarycentric hlam x₀ xⱼ hγⱼ hopt
  have hdiag : IsDiscreteSubCoupling p₀ (optBarycentricWeight γⱼ)
      (discreteDiagPlan (optBarycentricWeight γⱼ)) :=
    isDiscreteSubCoupling_discreteDiagPlan fun k ↦
      ⟨optBarycentricWeight_nonneg hγⱼ.nonneg k, optBarycentricWeight_le hγⱼ k⟩
  rw [optBarycentricMeasure_def] at hopt_hat ⊢
  rw [optCost_finiteProbMeasure_eq_discreteOPTPlanCost hlam x₀ _ hdiag hopt_hat,
    discreteOPTPlanCost_of_nonneg lam x₀ hγⱼ.left_nonneg _
      (optBarycentricWeight_nonneg hγⱼ.nonneg) hdiag.nonneg]
  have htrans :
      (∑ k : Fin N₀, ∑ k' : Fin N₀,
          ‖x₀ k - optBarycentricPoint x₀ xⱼ γⱼ k'‖ ^ 2 *
            discreteDiagPlan (optBarycentricWeight γⱼ) k k') =
        ∑ k : Fin N₀, optBarycentricWeight γⱼ k *
          ‖x₀ k - optBarycentricPoint x₀ xⱼ γⱼ k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [discreteDiagPlan_of_ne _ hk'.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), discreteDiagPlan_self, mul_comm]
  have hpen :
      ((∑ k : Fin N₀, p₀ k) + (∑ k : Fin N₀, optBarycentricWeight γⱼ k) -
          2 * ∑ k : Fin N₀, ∑ k' : Fin N₀, discreteDiagPlan (optBarycentricWeight γⱼ) k k') =
        ∑ k : Fin N₀, |p₀ k - optBarycentricWeight γⱼ k| := by
    simp_rw [sum_discreteDiagPlan_right]
    rw [← Finset.sum_add_distrib]
    have h2 : 2 * ∑ k : Fin N₀, optBarycentricWeight γⱼ k =
        ∑ k : Fin N₀, 2 * optBarycentricWeight γⱼ k := Finset.mul_sum ..
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (optBarycentricWeight_le hγⱼ k))]
    ring
  rw [htrans, hpen]

/-- **Theorem 3.6**: in the setting of Definition 3.4 with injective `x₀`, if an optimal discrete
sub-coupling `γʲ` is induced by a map `T`, then
`optCost lam μ⁰ μʲ = optCost lam μ⁰ μ̂ʲ + lam * (μʲ.real Set.univ - μ̂ʲ.real Set.univ)`. -/
theorem optCost_eq_barycentric_add_mass_diff {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hind : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) T) :
    optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀) (optBarycentricMeasure x₀ xⱼ γⱼ) +
        lam * ((MeasureTheory.finiteProbMeasure xⱼ pⱼ).real Set.univ -
          (optBarycentricMeasure x₀ xⱼ γⱼ).real Set.univ) := by
  let μ₀ := MeasureTheory.finiteProbMeasure x₀ p₀
  let μⱼ := MeasureTheory.finiteProbMeasure xⱼ pⱼ
  let π := MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ
  have hsnd : optBarycentricMeasure x₀ xⱼ γⱼ = π.snd :=
    optBarycentricMeasure_eq_snd_of_graphPlan hx₀ xⱼ hγⱼ.nonneg hind
  have hopt_snd : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) π μ₀ π.snd :=
    hopt.to_snd ENNReal.ofReal_ne_top
  have h1 : optCost lam μ₀ μⱼ = optPlanCost lam π μ₀ μⱼ :=
    optCost_eq_optPlanCost_of_isOptimalSubCoupling hlam hopt
  have h2 : optCost lam μ₀ π.snd = optPlanCost lam π μ₀ π.snd :=
    optCost_eq_optPlanCost_of_isOptimalSubCoupling hlam hopt_snd
  have hdiff : (μⱼ - π.snd).real Set.univ = μⱼ.real Set.univ - π.snd.real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.measureReal_def,
      Measure.sub_apply MeasurableSet.univ hopt.snd_le,
      ENNReal.toReal_sub_of_le (hopt.snd_le univ) (measure_ne_top μⱼ univ)]
  have hzero_snd : (π.snd - π.snd).real Set.univ = 0 := by
    rw [MeasureTheory.measureReal_def, Measure.sub_apply MeasurableSet.univ le_rfl,
      tsub_self, ENNReal.toReal_zero]
  rw [hsnd, h1, h2, optPlanCost_apply, optPlanCost_apply, hzero_snd, add_zero, hdiff]
  ring

/-- Discrete closed-form expansion of Theorem 3.6 (`arxiv.tex:L1560`). -/
theorem optCost_eq_barycentric_closed_form {d N₀ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hind : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) T) :
    optCost lam (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) =
      (∑ k : Fin N₀,
          optBarycentricWeight γⱼ k * ‖x₀ k - optBarycentricPoint x₀ xⱼ γⱼ k‖ ^ 2) +
        lam * (∑ k : Fin N₀, |p₀ k - optBarycentricWeight γⱼ k|) +
        lam * ((∑ m : Fin Nⱼ, pⱼ m) - ∑ k : Fin N₀, optBarycentricWeight γⱼ k) := by
  have hμj : (MeasureTheory.finiteProbMeasure xⱼ pⱼ).real Set.univ = ∑ m : Fin Nⱼ, pⱼ m := by
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.finiteProbMeasure_apply xⱼ pⱼ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hγⱼ.right_nonneg m,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ hγⱼ.right_nonneg m)]
  rw [optCost_eq_barycentric_add_mass_diff hlam hx₀ xⱼ hγⱼ hopt hind,
    optCost_barycentricMeasure_eq hlam x₀ xⱼ hγⱼ hopt, hμj,
    optBarycentricMeasure_real_univ x₀ xⱼ hγⱼ.nonneg, add_assoc]

/-! ### 2. Discrete LOPT embedding, Proposition 3.7, and overlapping-mass witness -/

/-- Under injective `x₀`, the general LOPT embedding of `optBarycentricMeasure x₀ xⱼ γʲ` along the
optimal graph plan of `T := discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γʲ)` coincides with
`discreteBarycentricLOPTEmbedding x₀ xⱼ γʲ` (with zero created mass). -/
theorem loptEmbeddingOfPlan_optBarycentricMeasure_eq {d N₀ Nⱼ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin N₀ → Fin Nⱼ → ℝ) :
    let T := discretePointMap x₀ (optBarycentricPoint x₀ xⱼ γⱼ)
    loptEmbeddingOfPlan (optBarycentricMeasure x₀ xⱼ γⱼ)
        (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ)))
        T =
      discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ := by
  intro T
  have hTm : Measurable T := measurable_discretePointMap _ _
  have hsnd :
      (TauCeti.graphPlan T
          (MeasureTheory.finiteProbMeasure x₀ (optBarycentricWeight γⱼ))).snd =
        optBarycentricMeasure x₀ xⱼ γⱼ := by
    rw [TauCeti.snd_graphPlan hTm.aemeasurable,
      MeasureTheory.map_finiteProbMeasure x₀ _ hTm, optBarycentricMeasure_def]
    congr 1; funext n; exact discretePointMap_apply_of_injective hx₀ _ n
  ext : 1
  · rw [loptEmbeddingOfPlan_velocity, discreteBarycentricLOPTEmbedding_def]
  · rw [loptEmbeddingOfPlan_transportedRef, discreteBarycentricLOPTEmbedding_transportedRef,
      TauCeti.fst_graphPlan hTm.aemeasurable]
  · rw [loptEmbeddingOfPlan_createdMass, discreteBarycentricLOPTEmbedding_createdMass, hsnd,
      Measure.sub_self]

/-- On an injective point array `x₀`, the measure lattice meet of two `finiteProbMeasure`s is
given by the entrywise minimum of their weight vectors. -/
theorem finiteProbMeasure_inf_eq_min {d N₀ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (qᵢ qⱼ : Fin N₀ → ℝ) :
    MeasureTheory.finiteProbMeasure x₀ qᵢ ⊓ MeasureTheory.finiteProbMeasure x₀ qⱼ =
      MeasureTheory.finiteProbMeasure x₀ (fun n ↦ min (qᵢ n) (qⱼ n)) := by
  classical
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sum fun n : Fin N₀ ↦ Measure.dirac (x₀ n)
  let dens : (Fin N₀ → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w x ↦
    ∑ n : Fin N₀, ({x₀ n} : Set _).indicator (fun _ ↦ ENNReal.ofReal (w n)) x
  have hmeas (w : Fin N₀ → ℝ) : Measurable (dens w) :=
    Finset.measurable_sum Finset.univ fun n _ ↦
      measurable_const.indicator (measurableSet_singleton (x₀ n))
  have hval (w : Fin N₀ → ℝ) (n : Fin N₀) : dens w (x₀ n) = ENNReal.ofReal (w n) := by
    simp only [dens]
    rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hx₀.ne hk])
      (fun h ↦ absurd (Finset.mem_univ n) h)]
    simp
  have hwd (w : Fin N₀ → ℝ) : ρ.withDensity (dens w) = MeasureTheory.finiteProbMeasure x₀ w := by
    rw [MeasureTheory.withDensity_sum, Measure.sum_fintype, MeasureTheory.finiteProbMeasure_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_dirac (dens w) s, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    by_cases hmem : x₀ n ∈ s <;> simp [hmem, hval]
  have hfg : dens qᵢ ⊓ dens qⱼ = dens (fun n ↦ min (qᵢ n) (qⱼ n)) := by
    ext x
    change min (dens qᵢ x) (dens qⱼ x) = _
    by_cases hex : ∃ n : Fin N₀, x = x₀ n
    · obtain ⟨n, rfl⟩ := hex
      rw [hval qᵢ, hval qⱼ, hval (fun n ↦ min (qᵢ n) (qⱼ n)), ENNReal.ofReal_min]
    · have hzero (w : Fin N₀ → ℝ) : dens w x = 0 := Finset.sum_eq_zero fun k _ ↦ by
        simp [show x ≠ x₀ k from fun h ↦ hex ⟨k, h⟩]
      rw [hzero qᵢ, hzero qⱼ, hzero _, min_self]
  rw [← hwd qᵢ, ← hwd qⱼ, Measure.withDensity_inf ρ (hmeas qᵢ) (hmeas qⱼ), hfg, hwd]

/-- Total variation distance between two `finiteProbMeasure`s sharing an injective support `x₀`
with nonnegative weights `qᵢ, qⱼ` equals `∑ n, |qᵢ n - qⱼ n|`. -/
theorem tvDist_finiteProbMeasure_eq_sum_abs {d N₀ : ℕ}
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {qᵢ qⱼ : Fin N₀ → ℝ} (hqᵢ : ∀ n, 0 ≤ qᵢ n) (hqⱼ : ∀ n, 0 ≤ qⱼ n) :
    MeasureTheory.tvDist (MeasureTheory.finiteProbMeasure x₀ qᵢ)
        (MeasureTheory.finiteProbMeasure x₀ qⱼ) =
      ∑ n : Fin N₀, |qᵢ n - qⱼ n| := by
  have huniv (w : Fin N₀ → ℝ) (hw : ∀ n, 0 ≤ w n) :
      (MeasureTheory.finiteProbMeasure x₀ w).real Set.univ = ∑ n : Fin N₀, w n := by
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.finiteProbMeasure_apply x₀ w MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hw n,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hw n)]
  have hid := ProbabilityTheory.two_mul_inf_real_univ_add_tvDist
    (μ := MeasureTheory.finiteProbMeasure x₀ qᵢ) (ν := MeasureTheory.finiteProbMeasure x₀ qⱼ)
  rw [finiteProbMeasure_inf_eq_min hx₀ qᵢ qⱼ,
    huniv _ (fun n ↦ le_min (hqᵢ n) (hqⱼ n)), huniv qᵢ hqᵢ, huniv qⱼ hqⱼ] at hid
  have hsum : (∑ n : Fin N₀, qᵢ n) + (∑ n : Fin N₀, qⱼ n) -
      2 * ∑ n : Fin N₀, min (qᵢ n) (qⱼ n) = ∑ n : Fin N₀, |qᵢ n - qⱼ n| := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases le_total (qᵢ n) (qⱼ n) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  linarith

/-- On injective `x₀`, `loptDiscrepancy` between two discrete barycentric LOPT embeddings equals
`discreteBarycentricLOPT`. -/
theorem loptDiscrepancy_barycentric_eq_discreteBarycentricLOPT {d N₀ Nᵢ Nⱼ : ℕ} (lam : ℝ)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {γᵢ : Fin N₀ → Fin Nᵢ → ℝ}
    (hγᵢ : ∀ n m, 0 ≤ γᵢ n m)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) :
    loptDiscrepancy lam (discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ)
        (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ) =
      discreteBarycentricLOPT lam (discreteLOPTVelocity x₀ xᵢ γᵢ)
        (discreteLOPTVelocity x₀ xⱼ γⱼ) (optBarycentricWeight γᵢ)
        (optBarycentricWeight γⱼ) := by
  have hqi := optBarycentricWeight_nonneg hγᵢ
  have hqj := optBarycentricWeight_nonneg hγⱼ
  have htrunc : truncTangentNormSq lam
      ((discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ).transportedRef ⊓
        (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ).transportedRef)
      ((discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ).velocity -
        (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ).velocity) =
      discreteTruncNormSq lam (fun n ↦ min (optBarycentricWeight γᵢ n)
          (optBarycentricWeight γⱼ n))
        (discreteLOPTVelocity x₀ xᵢ γᵢ - discreteLOPTVelocity x₀ xⱼ γⱼ) := by
    rw [discreteBarycentricLOPTEmbedding_transportedRef,
      discreteBarycentricLOPTEmbedding_transportedRef, finiteProbMeasure_inf_eq_min hx₀,
      truncTangentNormSq_finiteProbMeasure lam x₀ (fun n ↦ le_min (hqi n) (hqj n))]
    congr 1; funext n
    simp only [Pi.sub_apply, discreteBarycentricLOPTEmbedding_velocity_apply_of_injective hx₀]
  rw [loptDiscrepancy_apply, htrunc, discreteBarycentricLOPTEmbedding_transportedRef,
    discreteBarycentricLOPTEmbedding_transportedRef,
    discreteBarycentricLOPTEmbedding_createdMass, discreteBarycentricLOPTEmbedding_createdMass,
    MeasureTheory.measureReal_zero_apply, add_zero, add_zero,
    tvDist_finiteProbMeasure_eq_sum_abs hx₀ hqi hqj, discreteBarycentricLOPT_apply]

/-- **Proposition 3.7 (`\label{pro: lopt dist barycentric}`, `\eqref{eq: lopt discrete general}`,
`arxiv.tex:L502-508`, Appendix G `arxiv.tex:L1566-1577`)**: under injective `x₀` and map-induced
discrete sub-couplings `γᵢ, γⱼ`, `loptDiscrepancy lam eᵢ eⱼ` equals
`loptDiscrepancy lam êᵢ êⱼ + lam * C_ij`, where
`C_ij = (μᵢ.real univ - μ̂ᵢ.real univ) + (μⱼ.real univ - μ̂ⱼ.real univ)`. -/
theorem loptDiscrepancy_eq_barycentric_add_mass_diff {d N₀ Nᵢ Nⱼ : ℕ} (lam : ℝ)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    {γᵢ : Fin N₀ → Fin Nᵢ → ℝ} (hγᵢ : IsDiscreteSubCoupling p₀ pᵢ γᵢ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    {Tᵢ Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hindᵢ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ)
    (hindⱼ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ) :
    loptDiscrepancy lam
        (loptEmbeddingOfPlan (finiteProbMeasure xᵢ pᵢ) (discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ)
        (loptEmbeddingOfPlan (finiteProbMeasure xⱼ pⱼ) (discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ) =
      loptDiscrepancy lam (discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ)
          (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ) +
        lam * ((finiteProbMeasure xᵢ pᵢ).real univ - (optBarycentricMeasure x₀ xᵢ γᵢ).real univ +
          ((finiteProbMeasure xⱼ pⱼ).real univ - (optBarycentricMeasure x₀ xⱼ γⱼ).real univ)) := by
  set eᵢ := loptEmbeddingOfPlan (finiteProbMeasure xᵢ pᵢ) (discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ
  set eⱼ := loptEmbeddingOfPlan (finiteProbMeasure xⱼ pⱼ) (discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ
  set ehatᵢ := discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ
  set ehatⱼ := discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ
  have hfstᵢ : eᵢ.transportedRef = ehatᵢ.transportedRef := by
    rw [loptEmbeddingOfPlan_transportedRef, discreteBarycentricLOPTEmbedding_transportedRef,
      fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xᵢ hγᵢ.nonneg]
  have hfstⱼ : eⱼ.transportedRef = ehatⱼ.transportedRef := by
    rw [loptEmbeddingOfPlan_transportedRef, discreteBarycentricLOPTEmbedding_transportedRef,
      fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xⱼ hγⱼ.nonneg]
  have hvel : ∀ᵐ x ∂(eᵢ.transportedRef ⊓ eⱼ.transportedRef),
      (eᵢ.velocity - eⱼ.velocity) x = (ehatᵢ.velocity - ehatⱼ.velocity) x := by
    rw [hfstᵢ, hfstⱼ, discreteBarycentricLOPTEmbedding_transportedRef,
      discreteBarycentricLOPTEmbedding_transportedRef, finiteProbMeasure_inf_eq_min hx₀,
      ae_iff, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hpos : 0 < min (optBarycentricWeight γᵢ n) (optBarycentricWeight γⱼ n)
    · have hTi := optBarycentricPoint_eq_of_graphPlan hx₀ xᵢ hγᵢ.nonneg hindᵢ
        (hpos.trans_le (min_le_left _ _))
      have hTj := optBarycentricPoint_eq_of_graphPlan hx₀ xⱼ hγⱼ.nonneg hindⱼ
        (hpos.trans_le (min_le_right _ _))
      have heq : (eᵢ.velocity - eⱼ.velocity) (x₀ n) =
          (ehatᵢ.velocity - ehatⱼ.velocity) (x₀ n) := by
        simp only [eᵢ, eⱼ, ehatᵢ, ehatⱼ, Pi.sub_apply, loptEmbeddingOfPlan_velocity_apply,
          discreteBarycentricLOPTEmbedding_velocity_apply_of_injective hx₀,
          discreteLOPTVelocity_apply, hTi, hTj]
      simp only [mem_ofPred_eq, Pi.sub_apply, not_not, indicator_apply_eq_zero,
        Pi.one_apply, one_ne_zero, imp_false, mul_eq_zero, ENNReal.ofReal_eq_zero, min_le_iff]
      exact Or.inr heq
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hpos)]
  have htrunc : truncTangentNormSq lam (eᵢ.transportedRef ⊓ eⱼ.transportedRef)
      (eᵢ.velocity - eⱼ.velocity) =
      truncTangentNormSq lam (ehatᵢ.transportedRef ⊓ ehatⱼ.transportedRef)
        (ehatᵢ.velocity - ehatⱼ.velocity) := by
    rw [truncTangentNormSq_apply, truncTangentNormSq_apply, ← hfstᵢ, ← hfstⱼ]
    exact integral_congr_ae (hvel.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsubᵢ := isSubCoupling_discreteCouplingMeasure x₀ xᵢ hγᵢ
  have hsubⱼ := isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγⱼ
  have hsndᵢ := optBarycentricMeasure_eq_snd_of_graphPlan hx₀ xᵢ hγᵢ.nonneg hindᵢ
  have hsndⱼ := optBarycentricMeasure_eq_snd_of_graphPlan hx₀ xⱼ hγⱼ.nonneg hindⱼ
  have hcreᵢ : eᵢ.createdMass.real univ =
      (finiteProbMeasure xᵢ pᵢ).real univ - (optBarycentricMeasure x₀ xᵢ γᵢ).real univ := by
    rw [loptEmbeddingOfPlan_createdMass, hsndᵢ, measureReal_def, measureReal_def, measureReal_def,
      Measure.sub_apply MeasurableSet.univ hsubᵢ.snd_le,
      ENNReal.toReal_sub_of_le (hsubᵢ.snd_le univ) (measure_ne_top _ univ)]
  have hcreⱼ : eⱼ.createdMass.real univ =
      (finiteProbMeasure xⱼ pⱼ).real univ - (optBarycentricMeasure x₀ xⱼ γⱼ).real univ := by
    rw [loptEmbeddingOfPlan_createdMass, hsndⱼ, measureReal_def, measureReal_def, measureReal_def,
      Measure.sub_apply MeasurableSet.univ hsubⱼ.snd_le,
      ENNReal.toReal_sub_of_le (hsubⱼ.snd_le univ) (measure_ne_top _ univ)]
  rw [loptDiscrepancy_apply, loptDiscrepancy_apply, htrunc, hfstᵢ, hfstⱼ, hcreᵢ, hcreⱼ,
    discreteBarycentricLOPTEmbedding_createdMass, discreteBarycentricLOPTEmbedding_createdMass,
    MeasureTheory.measureReal_zero_apply, add_zero, add_zero]
  ring

/-- Explicit discrete sum form of Proposition 3.7 (`\eqref{eq: lopt discrete general}`, Appendix G
`arxiv.tex:L1573-1574`): under injective `x₀` and map-induced discrete sub-couplings `γᵢ, γⱼ`,
`loptDiscrepancy lam eᵢ eⱼ` equals `discreteBarycentricLOPT` plus `lam * C_ij`. -/
theorem loptDiscrepancy_eq_discreteBarycentricLOPT_add_mass_diff {d N₀ Nᵢ Nⱼ : ℕ} (lam : ℝ)
    {x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective x₀)
    {p₀ : Fin N₀ → ℝ} (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    {γᵢ : Fin N₀ → Fin Nᵢ → ℝ} (hγᵢ : IsDiscreteSubCoupling p₀ pᵢ γᵢ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin N₀ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ)
    {Tᵢ Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hindᵢ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ)
    (hindⱼ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ) :
    loptDiscrepancy lam
        (loptEmbeddingOfPlan (finiteProbMeasure xᵢ pᵢ) (discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ)
        (loptEmbeddingOfPlan (finiteProbMeasure xⱼ pⱼ) (discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ) =
      discreteBarycentricLOPT lam (discreteLOPTVelocity x₀ xᵢ γᵢ)
          (discreteLOPTVelocity x₀ xⱼ γⱼ) (optBarycentricWeight γᵢ)
          (optBarycentricWeight γⱼ) +
        lam * ((finiteProbMeasure xᵢ pᵢ).real univ - (optBarycentricMeasure x₀ xᵢ γᵢ).real univ +
          ((finiteProbMeasure xⱼ pⱼ).real univ - (optBarycentricMeasure x₀ xⱼ γⱼ).real univ)) := by
  rw [loptDiscrepancy_eq_barycentric_add_mass_diff lam hx₀ xᵢ hγᵢ xⱼ hγⱼ hindᵢ hindⱼ,
    loptDiscrepancy_barycentric_eq_discreteBarycentricLOPT lam hx₀ xᵢ hγᵢ.nonneg xⱼ hγⱼ.nonneg]

/-- **2D Overlapping Created-Mass Non-Vacuity Witness (`pro: lopt dist barycentric`,
`arxiv.tex:L445`, `arxiv.tex:L502-508`)**: on `EuclideanSpace ℝ (Fin 2)` with compact convex domain
`Ω = [0, 10] × [0, 10]`, `lam = 1`, `μ⁰ = δ_{(0,0)} + δ_{(1,0)}`, distinct target measures
`μⁱ = δ_{(0,0)} + δ_{(10,0)}` and `μʲ = δ_{(0,0)} + δ_{(1,0)} + δ_{(10,0)}`, optimal sub-couplings
`γⁱ = diag(1, 0)` and `γʲ = [diag(1, 1) | 0]`, and domain-preserving maps `Tᵢ = Tⱼ = id`, all
standing and local hypotheses of Definition 3.3 and Proposition 3.7 hold while the created masses
overlap (`(eⁱ.createdMass ⊓ eʲ.createdMass) ≠ 0`, both equal to `δ_{(10,0)}`),
`0 < loptDiscrepancy 1 eⁱ eⁱ = 2` (witnessing that `LOPT_λ` is not a metric), and
`loptDiscrepancy 1 eⁱ eʲ = loptDiscrepancy 1 êⁱ êʲ + 1 * C_ij = 3` with
`loptDiscrepancy 1 êⁱ êʲ = 1` and `C_ij = 2`. -/
theorem exists_proposition_3_7_overlapping_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (pᵢ : Fin 2 → ℝ)
      (xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pⱼ : Fin 3 → ℝ)
      (γᵢ : Fin 2 → Fin 2 → ℝ) (γⱼ : Fin 2 → Fin 3 → ℝ)
      (Tᵢ Tⱼ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Ω.Nonempty ∧ Convex ℝ Ω ∧ IsCompact Ω ∧
      Function.Injective x₀ ∧ Function.Injective xᵢ ∧ Function.Injective xⱼ ∧
      (∀ n, 0 < p₀ n) ∧ (∀ m, 0 < pᵢ m) ∧ (∀ m, 0 < pⱼ m) ∧
      (∀ n, x₀ n ∈ Ω) ∧ (∀ m, xᵢ m ∈ Ω) ∧ (∀ m, xⱼ m ∈ Ω) ∧
      MeasureTheory.finiteProbMeasure xᵢ pᵢ ≠ MeasureTheory.finiteProbMeasure xⱼ pⱼ ∧
      IsDiscreteSubCoupling p₀ pᵢ γᵢ ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
        (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xᵢ pᵢ) ∧
      IsDiscreteSubCoupling p₀ pⱼ γⱼ ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
        (MeasureTheory.finiteProbMeasure x₀ p₀)
        (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      Measurable Tᵢ ∧ (∀ x ∈ Ω, Tᵢ x ∈ Ω) ∧
      IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ ∧
      Measurable Tⱼ ∧ (∀ x ∈ Ω, Tⱼ x ∈ Ω) ∧
      IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ ∧
      let μᵢ := MeasureTheory.finiteProbMeasure xᵢ pᵢ
      let μⱼ := MeasureTheory.finiteProbMeasure xⱼ pⱼ
      let eᵢ := loptEmbeddingOfPlan μᵢ (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ
      let eⱼ := loptEmbeddingOfPlan μⱼ (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ
      let ehatᵢ := discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ
      let ehatⱼ := discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ
      let Cij := μᵢ.real Set.univ - (optBarycentricMeasure x₀ xᵢ γᵢ).real Set.univ +
        (μⱼ.real Set.univ - (optBarycentricMeasure x₀ xⱼ γⱼ).real Set.univ)
      eᵢ.createdMass ⊓ eⱼ.createdMass ≠ 0 ∧
        0 < loptDiscrepancy 1 eᵢ eᵢ ∧
        loptDiscrepancy 1 eᵢ eᵢ = 2 ∧
        loptDiscrepancy 1 eᵢ eⱼ = loptDiscrepancy 1 ehatᵢ ehatⱼ + 1 * Cij ∧
        loptDiscrepancy 1 eᵢ eⱼ = 3 ∧
        loptDiscrepancy 1 ehatᵢ ehatⱼ = 1 ∧
        Cij = 2 := by
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ WithLp.toLp 2 ![a, b]
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (0 : ℝ) 10 ∧ x 1 ∈ Icc (0 : ℝ) 10}
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun n ↦ if n = 0 then pt 0 0 else pt 1 0
  let p₀ : Fin 2 → ℝ := fun _ ↦ 1
  let xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then pt 0 0 else pt 10 0
  let pᵢ : Fin 2 → ℝ := fun _ ↦ 1
  let xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt 0 0, pt 1 0, pt 10 0]
  let pⱼ : Fin 3 → ℝ := fun _ ↦ 1
  let γᵢ : Fin 2 → Fin 2 → ℝ := fun n m ↦ if n = 0 ∧ m = 0 then 1 else 0
  let γⱼ : Fin 2 → Fin 3 → ℝ := fun n m ↦ if (n = 0 ∧ m = 0) ∨ (n = 1 ∧ m = 1) then 1 else 0
  let Tᵢ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let Tⱼ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hΩ_ne : Ω.Nonempty := ⟨pt 0 0, by simp [Ω, pt]⟩
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  have hΩ_comp : IsCompact Ω := by
    have hΩ_eq : Ω = (fun p : ℝ × ℝ ↦ pt p.1 p.2) '' (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10) := by
      ext x
      refine ⟨fun hx ↦ ⟨(x 0, x 1), hx, ?_⟩, ?_⟩
      · ext k; fin_cases k <;> rfl
      · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact hab
    have hcont : Continuous (fun p : ℝ × ℝ ↦ pt p.1 p.2) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_fst; exact continuous_snd])
    exact hΩ_eq ▸ (isCompact_Icc.prod isCompact_Icc).image hcont
  have hx₀ : Function.Injective x₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exact False.elim (by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      norm_num [x₀, pt] at h0)
  have hxᵢ : Function.Injective xᵢ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exact False.elim (by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      norm_num [xᵢ, pt] at h0)
  have hxⱼ : Function.Injective xⱼ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exact False.elim (by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      norm_num [xⱼ, pt] at h0)
  have hμ_ne : MeasureTheory.finiteProbMeasure xᵢ pᵢ ≠ MeasureTheory.finiteProbMeasure xⱼ pⱼ := by
    intro heq
    have huniv := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ.real Set.univ) heq
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.finiteProbMeasure_apply xᵢ pᵢ MeasurableSet.univ,
      MeasureTheory.finiteProbMeasure_apply xⱼ pⱼ MeasurableSet.univ] at huniv
    norm_num [pᵢ, pⱼ, Fin.sum_univ_two, Fin.sum_univ_three] at huniv
  have hγᵢ : IsDiscreteSubCoupling p₀ pᵢ γᵢ :=
    isDiscreteSubCoupling_iff.mpr
      ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [γᵢ],
        fun n ↦ by fin_cases n <;> simp [γᵢ, p₀],
        fun m ↦ by fin_cases m <;> simp [γᵢ, pᵢ]⟩
  have hγⱼ : IsDiscreteSubCoupling p₀ pⱼ γⱼ :=
    isDiscreteSubCoupling_iff.mpr
      ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [γⱼ],
        fun n ↦ by fin_cases n <;> simp [γⱼ, p₀],
        fun m ↦ by fin_cases m <;> simp [γⱼ, pⱼ]⟩
  have hoptᵢ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
      (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xᵢ pᵢ) := by
    rw [isOptimalSubCoupling_discreteCouplingMeasure_iff zero_le_one x₀ p₀ xᵢ pᵢ hγᵢ]
    intro γ hγ
    have hcol0 : γ 0 0 + γ 1 0 ≤ 1 := by
      have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_two] at hc; simpa [pᵢ] using hc
    have hnn01 : 0 ≤ γ 0 1 := hγ.nonneg 0 1
    have hnn10 : 0 ≤ γ 1 0 := hγ.nonneg 1 0
    have hnn11 : 0 ≤ γ 1 1 := hγ.nonneg 1 1
    have hd01 : ‖x₀ 0 - xᵢ 1‖ ^ 2 = 100 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, xᵢ, pt]; norm_num
    have hd10 : ‖x₀ 1 - xᵢ 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, xᵢ, pt]
    have hd11 : ‖x₀ 1 - xᵢ 1‖ ^ 2 = 81 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, xᵢ, pt]; norm_num
    rw [discreteOPTPlanCost_of_nonneg 1 x₀ hγᵢ.left_nonneg xᵢ hγᵢ.right_nonneg hγᵢ.nonneg,
      discreteOPTPlanCost_of_nonneg 1 x₀ hγᵢ.left_nonneg xᵢ hγᵢ.right_nonneg hγ.nonneg]
    simp only [Fin.sum_univ_two, Fin.isValue, γᵢ, p₀, pᵢ, x₀, xᵢ, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      add_zero, zero_add, mul_one, one_mul] at hd01 hd10 hd11 ⊢
    nlinarith
  have hoptⱼ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
      (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) := by
    rw [isOptimalSubCoupling_discreteCouplingMeasure_iff zero_le_one x₀ p₀ xⱼ pⱼ hγⱼ]
    intro γ hγ
    have hr0 : ∑ m : Fin 3, γ 0 m ≤ 1 := by simpa [p₀] using hγ.row_sum_le 0
    have hr1 : ∑ m : Fin 3, γ 1 m ≤ 1 := by simpa [p₀] using hγ.row_sum_le 1
    have hsum_le : ∑ n : Fin 2, ∑ m : Fin 3, γ n m ≤ 2 := by
      rw [Fin.sum_univ_two]; linarith
    have hsq_nn : 0 ≤ ∑ n : Fin 2, ∑ m : Fin 3, ‖x₀ n - xⱼ m‖ ^ 2 * γ n m :=
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (sq_nonneg _) (hγ.nonneg n m)
    rw [discreteOPTPlanCost_of_nonneg 1 x₀ hγⱼ.left_nonneg xⱼ hγⱼ.right_nonneg hγⱼ.nonneg,
      discreteOPTPlanCost_of_nonneg 1 x₀ hγⱼ.left_nonneg xⱼ hγⱼ.right_nonneg hγ.nonneg]
    have hcost_γⱼ :
        (∑ n : Fin 2, ∑ m : Fin 3, ‖x₀ n - xⱼ m‖ ^ 2 * γⱼ n m) +
          1 * ((∑ n : Fin 2, p₀ n) + (∑ m : Fin 3, pⱼ m) -
            2 * ∑ n : Fin 2, ∑ m : Fin 3, γⱼ n m) = 1 := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, γⱼ, p₀, pⱼ, x₀, xⱼ]
      norm_num
    have hp_sum : (∑ n : Fin 2, p₀ n) + (∑ m : Fin 3, pⱼ m) = 5 := by
      simp [p₀, pⱼ]; norm_num
    linarith
  have hindᵢ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ := by
    refine isPlanInducedByMap_iff.mpr ⟨measurable_id, ?_⟩
    rw [fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xᵢ hγᵢ.nonneg,
      ← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ x₀
        (optBarycentricWeight γᵢ) measurable_id (fun _ ↦ rfl)]
    simp [MeasureTheory.discreteCouplingMeasure_def, Fin.sum_univ_two, γᵢ, x₀, xᵢ,
      optBarycentricWeight_apply, discreteDiagPlan_of_ne]
  have hindⱼ : IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ := by
    refine isPlanInducedByMap_iff.mpr ⟨measurable_id, ?_⟩
    rw [fst_discreteCouplingMeasure_eq_optBarycentricWeight x₀ xⱼ hγⱼ.nonneg,
      ← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan x₀ x₀
        (optBarycentricWeight γⱼ) measurable_id (fun _ ↦ rfl)]
    simp [MeasureTheory.discreteCouplingMeasure_def, Fin.sum_univ_two, Fin.sum_univ_three,
      γⱼ, x₀, xⱼ, optBarycentricWeight_apply, discreteDiagPlan_of_ne]
  refine ⟨Ω, x₀, p₀, xᵢ, pᵢ, xⱼ, pⱼ, γᵢ, γⱼ, Tᵢ, Tⱼ,
    hΩ_ne, hΩ_conv, hΩ_comp, hx₀, hxᵢ, hxⱼ,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun n ↦ by fin_cases n <;> simp [Ω, x₀, pt],
    fun m ↦ by fin_cases m <;> simp [Ω, xᵢ, pt],
    fun m ↦ by fin_cases m <;> simp [Ω, xⱼ, pt],
    hμ_ne, hγᵢ, hoptᵢ, hγⱼ, hoptⱼ,
    measurable_id, fun _ hx ↦ hx, hindᵢ,
    measurable_id, fun _ hx ↦ hx, hindⱼ, ?_⟩
  dsimp only
  have hqi0 : optBarycentricWeight γᵢ 0 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_two]; norm_num [γᵢ]
  have hqi1 : optBarycentricWeight γᵢ 1 = 0 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_two]; norm_num [γᵢ]
  have hqj0 : optBarycentricWeight γⱼ 0 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [γⱼ]
  have hqj1 : optBarycentricWeight γⱼ 1 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [γⱼ]
  have hpi0 : optBarycentricPoint x₀ xᵢ γᵢ 0 = pt 0 0 := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith), hqi0, Fin.sum_univ_two]; simp [γᵢ, xᵢ]
  have hpi1 : optBarycentricPoint x₀ xᵢ γᵢ 1 = pt 1 0 := by
    rw [optBarycentricPoint_of_le_zero _ _ _ hqi1.le]; simp [x₀]
  have hpj0 : optBarycentricPoint x₀ xⱼ γⱼ 0 = pt 0 0 := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith), hqj0, Fin.sum_univ_three]; simp [γⱼ, xⱼ]
  have hpj1 : optBarycentricPoint x₀ xⱼ γⱼ 1 = pt 1 0 := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith), hqj1, Fin.sum_univ_three]; simp [γⱼ, xⱼ]
  have hsndᵢ := optBarycentricMeasure_eq_snd_of_graphPlan hx₀ xᵢ hγᵢ.nonneg hindᵢ
  have hsndⱼ := optBarycentricMeasure_eq_snd_of_graphPlan hx₀ xⱼ hγⱼ.nonneg hindⱼ
  have : IsFiniteMeasure (optBarycentricMeasure x₀ xᵢ γᵢ) := by
    rw [optBarycentricMeasure_def]; infer_instance
  have : IsFiniteMeasure (optBarycentricMeasure x₀ xⱼ γⱼ) := by
    rw [optBarycentricMeasure_def]; infer_instance
  have hcreᵢ :
      (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
        (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ).createdMass =
        Measure.dirac (pt 10 0) := by
    rw [loptEmbeddingOfPlan_createdMass, ← hsndᵢ]
    ext s hs
    rw [Measure.sub_apply hs (hsndᵢ ▸ (isSubCoupling_discreteCouplingMeasure x₀ xᵢ hγᵢ).snd_le),
      optBarycentricMeasure_def, Measure.dirac_apply' _ hs,
      MeasureTheory.finiteProbMeasure_apply _ _ hs,
      MeasureTheory.finiteProbMeasure_apply _ _ hs]
    simp only [Fin.sum_univ_two, Fin.isValue, xᵢ, pᵢ, hqi0, hqi1, hpi0, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul,
      zero_mul, add_zero]
    by_cases h0 : pt 0 0 ∈ s <;> by_cases h10 : pt 10 0 ∈ s <;> simp [h0, h10]
  have hcreⱼ :
      (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xⱼ pⱼ)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ).createdMass =
        Measure.dirac (pt 10 0) := by
    rw [loptEmbeddingOfPlan_createdMass, ← hsndⱼ]
    ext s hs
    rw [Measure.sub_apply hs (hsndⱼ ▸ (isSubCoupling_discreteCouplingMeasure x₀ xⱼ hγⱼ).snd_le),
      optBarycentricMeasure_def, Measure.dirac_apply' _ hs,
      MeasureTheory.finiteProbMeasure_apply _ _ hs,
      MeasureTheory.finiteProbMeasure_apply _ _ hs]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, xⱼ, pⱼ, hqj0, hqj1, hpj0,
      hpj1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ENNReal.ofReal_one,
      one_mul]
    by_cases h0 : pt 0 0 ∈ s <;> by_cases h1 : pt 1 0 ∈ s <;>
      by_cases h10 : pt 10 0 ∈ s <;> simp [h0, h1, h10]
  have hinf_ne :
      (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
          (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ).createdMass ⊓
        (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xⱼ pⱼ)
          (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ).createdMass ≠ 0 := by
    rw [hcreᵢ, hcreⱼ, inf_idem]
    intro h0
    have := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ univ) h0
    simp at this
  have hself_eq :
      loptDiscrepancy 1
        (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
          (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ)
        (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
          (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ) = 2 := by
    rw [loptDiscrepancy_self zero_le_one, hcreᵢ, MeasureTheory.measureReal_def,
      Measure.dirac_apply' _ MeasurableSet.univ]
    norm_num
  have hhat_eq :
      loptDiscrepancy 1 (discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ)
        (discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ) = 1 := by
    rw [loptDiscrepancy_barycentric_eq_discreteBarycentricLOPT 1 hx₀ xᵢ hγᵢ.nonneg xⱼ hγⱼ.nonneg,
      discreteBarycentricLOPT_apply, discreteTruncNormSq_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, discreteLOPTVelocity_apply,
      hqi0, hqi1, hqj0, hqj1, hpi0, hpi1, hpj0, hpj1, x₀, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    norm_num
  have hCij :
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ).real univ -
        (optBarycentricMeasure x₀ xᵢ γᵢ).real univ +
        ((MeasureTheory.finiteProbMeasure xⱼ pⱼ).real univ -
        (optBarycentricMeasure x₀ xⱼ γⱼ).real univ) = 2 := by
    rw [optBarycentricMeasure_real_univ x₀ xᵢ hγᵢ.nonneg,
      optBarycentricMeasure_real_univ x₀ xⱼ hγⱼ.nonneg]
    simp only [MeasureTheory.measureReal_def,
      MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      mul_one, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, optBarycentricWeight_apply,
      γᵢ, γⱼ, pᵢ, pⱼ]
    norm_num
  have hprop := loptDiscrepancy_eq_barycentric_add_mass_diff 1 hx₀ xᵢ hγᵢ xⱼ hγⱼ hindᵢ hindⱼ
  refine ⟨hinf_ne, by linarith [hself_eq], hself_eq, hprop, ?_, hhat_eq, hCij⟩
  rw [hprop, hhat_eq, hCij]
  norm_num

end Papers.arxiv_2302_03232
