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

public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import Papers.arxiv_2302_03232.DynamicOPT

/-!
# Continuous Linear Optimal Partial Transport, Signed-Source Witness, and 2D Witness

Formalizes Section 3.3 (`arxiv.tex:L427-456`), including Definition 3.2
(`\eqref{eq: lopt embedding general}`, `arxiv.tex:L428-434`), `\eqref{eq: opt and opt embedding}`
(`arxiv.tex:L442-444`), and `\eqref{eq: LOPT general}` (`arxiv.tex:L449, L454`) of
`arXiv:2302.03232v5` (`arxiv.tex`), together with a signed-source necessity witness for dynamic
OPT forcing (`\eqref{eq: opt dynamic}`, `\eqref{eq: continuity equation opt}`, `arxiv.tex:L384-393`)
and 2D non-vacuity witnesses for Proposition 3.1 (`\label{pro: opt dynamic}`, `arxiv.tex:L396-423`),
proved under standard Lean axioms:

1. **Continuous LOPT recovery (Section 3.3, `arxiv.tex:L427-456`)**:
   - `isOptimalSubCoupling_graphPlan_id` (`arxiv.tex:L439`)
   - `loptEmbeddingOfPlan_self` (`\eqref{eq: lopt embedding general}`, `arxiv.tex:L428-439`)
   - `optCost_eq_truncTangentNormSq_add_tvDist_add_createdMass`
     (`\eqref{eq: opt and opt embedding}`, `arxiv.tex:L442-444`)
   - `loptDiscrepancy_ref_eq_optCost` (`\eqref{eq: LOPT general}`, `arxiv.tex:L449, L454`)
2. **Signed-source necessity witness (`\eqref{eq: opt dynamic}`,
   `\eqref{eq: continuity equation opt}`, `arxiv.tex:L384-393`)**:
   - `exists_not_isContinuityEquationWithSource_pure_destruction`
3. **2D Proposition 3.1 (`\label{pro: opt dynamic}`, `arxiv.tex:L396-423`) non-vacuity
   witnesses**:
   - `exists_optDynamic_witness_twoD`
   - `exists_optDynamic_standing_witness_twoD`
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Continuous LOPT Discrepancy Recovers Static OPT (Section 3.3, arxiv.tex:L427-456) -/

/-- **Self-optimality of the identity graph plan (`arxiv.tex:L439`)**: for any `lam : ℝ` and
finite measure `μ₀`, `TauCeti.graphPlan id μ₀` is an optimal sub-coupling of `μ₀` with itself
under squared Euclidean cost. -/
theorem isOptimalSubCoupling_graphPlan_id {d : ℕ} (lam : ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (TauCeti.graphPlan id μ₀) μ₀ μ₀ := by
  have hcoup := TauCeti.isCoupling_graphPlan_id μ₀
  refine MeasureTheory.isOptimalSubCoupling_iff.2 ⟨hcoup.isSubCoupling, fun σ _ ↦ ?_⟩
  rw [MeasureTheory.unbalancedPlanCost_of_isCoupling hcoup,
    TauCeti.lintegral_graphPlan measurable_id.aemeasurable measurable_sqDistCost.aemeasurable]
  simp

/-- **Reference LOPT embedding identity (`\eqref{eq: lopt embedding general}`,
`arxiv.tex:L428-439`)**: evaluating `loptEmbeddingOfPlan` at the reference measure `μ₀`, identity
graph plan `TauCeti.graphPlan id μ₀`, and identity map `id` yields
`loptRefEmbedding μ₀ = (0, μ₀, 0)`. -/
theorem loptEmbeddingOfPlan_self {d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    loptEmbeddingOfPlan μ₀ (TauCeti.graphPlan id μ₀) id = loptRefEmbedding μ₀ := by
  refine LOPTEmbedding.ext ?_ ?_ ?_
  · ext x
    simp
  · rw [loptEmbeddingOfPlan_transportedRef, loptRefEmbedding_transportedRef]
    exact (TauCeti.isCoupling_graphPlan_id μ₀).fst_eq
  · rw [loptEmbeddingOfPlan_createdMass, loptRefEmbedding_createdMass,
      (TauCeti.isCoupling_graphPlan_id μ₀).snd_eq, Measure.sub_self]

/-- **Continuous LOPT embedding identity (`\eqref{eq: opt and opt embedding}`,
`arxiv.tex:L442-444`)**: rewriting Proposition 3.1's `optCost_eq_truncTangentNormSq_add_residuals`
in terms of the reference LOPT embedding `loptRefEmbedding μ₀ = (0, μ₀, 0)` and
`loptEmbeddingOfPlan μⱼ γ T = (T - id, γ.fst, μⱼ - γ.snd)`. -/
theorem optCost_eq_truncTangentNormSq_add_tvDist_add_createdMass {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    optCost lam μ₀ μⱼ =
      truncTangentNormSq lam
          ((loptRefEmbedding μ₀).transportedRef ⊓ (loptEmbeddingOfPlan μⱼ γ T).transportedRef)
          ((loptRefEmbedding μ₀).velocity - (loptEmbeddingOfPlan μⱼ γ T).velocity) +
        lam *
          (MeasureTheory.tvDist (loptRefEmbedding μ₀).transportedRef
              (loptEmbeddingOfPlan μⱼ γ T).transportedRef +
            ((loptRefEmbedding μ₀).createdMass.real Set.univ +
              (loptEmbeddingOfPlan μⱼ γ T).createdMass.real Set.univ)) := by
  have : IsFiniteMeasure γ.fst := isFiniteMeasure_of_le μ₀ hγ.fst_le
  have hinf : (loptRefEmbedding μ₀).transportedRef ⊓ (loptEmbeddingOfPlan μⱼ γ T).transportedRef =
      γ.fst := by
    simp only [loptRefEmbedding_transportedRef, loptEmbeddingOfPlan_transportedRef]
    exact inf_of_le_right hγ.fst_le
  have htrunc :
      truncTangentNormSq lam
          ((loptRefEmbedding μ₀).transportedRef ⊓ (loptEmbeddingOfPlan μⱼ γ T).transportedRef)
          ((loptRefEmbedding μ₀).velocity - (loptEmbeddingOfPlan μⱼ γ T).velocity) =
        truncTangentNormSq lam γ.fst (lotEmbeddingMap T) := by
    rw [hinf, truncTangentNormSq_apply, truncTangentNormSq_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [loptRefEmbedding_velocity, loptEmbeddingOfPlan_velocity, lotEmbeddingMap_apply,
      norm_sub_rev]
  have htv₁ : MeasureTheory.tvDist (loptRefEmbedding μ₀).transportedRef
      (loptEmbeddingOfPlan μⱼ γ T).transportedRef = (μ₀ - γ.fst).real Set.univ := by
    rw [loptRefEmbedding_transportedRef, loptEmbeddingOfPlan_transportedRef,
      ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add, inf_of_le_right hγ.fst_le,
      Measure.sub_eq_zero_of_le le_rfl, measureReal_zero_apply, add_zero]
  have htv₂ : (loptRefEmbedding μ₀).createdMass.real Set.univ +
      (loptEmbeddingOfPlan μⱼ γ T).createdMass.real Set.univ = (μⱼ - γ.snd).real Set.univ := by
    rw [loptRefEmbedding_createdMass, loptEmbeddingOfPlan_createdMass,
      MeasureTheory.measureReal_zero_apply, zero_add]
  rw [htrunc, htv₁, htv₂]
  exact optCost_eq_truncTangentNormSq_add_residuals hlam hγ hT

/-- **Continuous LOPT discrepancy recovers OPT (`\eqref{eq: LOPT general}`,
`arxiv.tex:L449, L454`)**: when `πⱼ` is an optimal sub-coupling of `μ₀` and `μⱼ` induced by a
measurable map `Tⱼ`,
`loptDiscrepancy lam (loptRefEmbedding μ₀) (loptEmbeddingOfPlan μⱼ πⱼ Tⱼ) = optCost lam μ₀ μⱼ`. -/
theorem loptDiscrepancy_ref_eq_optCost {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    {πⱼ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) πⱼ μ₀ μⱼ)
    {Tⱼ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap πⱼ Tⱼ) :
    loptDiscrepancy lam (loptRefEmbedding μ₀) (loptEmbeddingOfPlan μⱼ πⱼ Tⱼ) =
      optCost lam μ₀ μⱼ := by
  rw [loptDiscrepancy_apply]
  exact (optCost_eq_truncTangentNormSq_add_tvDist_add_createdMass hlam hπ hT).symm

/-! ### 2. Signed-Source Necessity Witness (`arxiv.tex:L384-393`) -/

/-- **Signed-source necessity witness for `\eqref{eq: opt dynamic}` and
`\eqref{eq: continuity equation opt}` (`arxiv.tex:L384-393`)**: where `arxiv.tex:L387` specifies
signed measures `ζ ∈ M([0, 1] × Ω)`, on `EuclideanSpace ℝ (Fin 1)` with convex compact domain
`Ω = {x | x 0 ∈ Icc 0 1}`, penalty `lam = 1`, `μ₀ = δ_0`, and `μ₁ = 0`, all standing hypotheses
hold, yet:
1. No narrowly continuous curve `(η, w, h)` with a nonnegative source `h` solves
   `MeasureTheory.IsContinuityEquationWithSource` from `μ₀` to `μ₁`;
2. Using a signed source `ζ` in `MeasureTheory.IsContinuityEquationWithSignedSource` as required
   by `arxiv.tex:L387`, the dynamic curve from Proposition 3.1 attains `optCost 1 μ₀ μ₁ = 1`. -/
theorem exists_not_isContinuityEquationWithSource_pure_destruction :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (pt 0)
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) := 0
    Convex ℝ Ω ∧ IsCompact Ω ∧ μ₀ Ωᶜ = 0 ∧ μ₁ Ωᶜ = 0 ∧
      (¬ ∃ (η : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 1)))
          (w : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (h : ℝ → Measure (EuclideanSpace ℝ (Fin 1))),
        ContinuousOn η (Icc 0 1) ∧ (η 0 : Measure _) = μ₀ ∧ (η 1 : Measure _) = μ₁ ∧
        MeasureTheory.IsContinuityEquationWithSource (fun t ↦ (η t : Measure _)) w h 0 1) ∧
      (∃ (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 1)))
          (w : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (ζ : ℝ → SignedMeasure (EuclideanSpace ℝ (Fin 1))),
        ContinuousOn ν (Icc 0 1) ∧ (ν 0 : Measure _) = μ₀ ∧ (ν 1 : Measure _) = μ₁ ∧
        MeasureTheory.IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure _)) w ζ 0 1 ∧
        (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖w t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
          ENNReal.ofReal 1 * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation Set.univ =
            ENNReal.ofReal (optCost 1 μ₀ μ₁) ∧
        optCost 1 μ₀ μ₁ = 1) := by
  intro pt Ω μ₀ μ₁
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hΩ_comp : IsCompact Ω := by
    have hΩ_eq : Ω = pt '' Icc (0 : ℝ) 1 := by
      ext x; refine ⟨fun hx ↦ ⟨x 0, hx, by ext k; fin_cases k; rfl⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩; exact hr
    exact hΩ_eq ▸ isCompact_Icc.image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  have hμ₀_supp : μ₀ Ωᶜ = 0 := by
    have hmem : pt 0 ∈ Ω := by simp [Ω, pt]
    simp [μ₀, hmem]
  have hμ₁_supp : μ₁ Ωᶜ = 0 := by simp [μ₁]
  have hno_pos : ¬ ∃ (η : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 1)))
      (w : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : ℝ → Measure (EuclideanSpace ℝ (Fin 1))),
      ContinuousOn η (Icc 0 1) ∧ (η 0 : Measure _) = μ₀ ∧ (η 1 : Measure _) = μ₁ ∧
      MeasureTheory.IsContinuityEquationWithSource (fun t ↦ (η t : Measure _)) w h 0 1 := by
    rintro ⟨η, w, h, hcont, h0, h1, hce⟩
    have hbal := hce.measureReal_univ_sub_eq_intervalIntegral hcont
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [h0, h1] at hbal
    have hsub : μ₁.real Set.univ - μ₀.real Set.univ = -1 := by
      simp [μ₀, μ₁]
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..1, (h r).real Set.univ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ MeasureTheory.measureReal_nonneg
    linarith
  have hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1) 0 μ₀ μ₁ := by
    refine MeasureTheory.isOptimalSubCoupling_iff.2 ⟨MeasureTheory.isSubCoupling_zero _ _,
      fun σ hσ ↦ ?_⟩
    have hσ0 : σ = 0 := Measure.measure_univ_eq_zero.1
      (nonpos_iff_eq_zero.1 ((Measure.snd_univ (ρ := σ)).symm.trans_le (hσ.snd_le Set.univ)))
    subst hσ0; exact le_rfl
  have hT : IsPlanInducedByMap (d := 1) 0 id := isPlanInducedByMap_iff.2 ⟨measurable_id, by
    rw [TauCeti.graphPlan_def, Measure.fst_zero, Measure.map_zero]⟩
  have hcost : optCost 1 μ₀ μ₁ = 1 := by
    rw [← optPlanCost_eq_optCost_of_isOptimalSubCoupling zero_le_one hopt, optPlanCost_apply]
    simp [μ₀, μ₁]
  let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 1)) := fun t ↦
    ⟨optDynamicCurve μ₀ μ₁ 0 id t,
      isFiniteMeasure_optDynamicCurve μ₀ μ₁ 0 hopt.toIsSubCoupling id t⟩
  let w := optDynamicVelocity μ₀ μ₁ 0 id
  let ζ : ℝ → SignedMeasure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦
    (μ₁ - (0 : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).snd).toSignedMeasure -
      (μ₀ - (0 : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).fst).toSignedMeasure
  have hcont : ContinuousOn ν (Icc 0 1) :=
    continuousOn_optDynamicCurve hopt.toIsSubCoupling hT.measurable
  have h0 : (ν 0 : Measure _) = μ₀ := optDynamicCurve_zero hopt.toIsSubCoupling id
  have h1 : (ν 1 : Measure _) = μ₁ := optDynamicCurve_one hopt.toIsSubCoupling hT
  have hce : MeasureTheory.IsContinuityEquationWithSignedSource
      (fun t ↦ (ν t : Measure _)) w ζ 0 1 := by
    have hν : (fun t ↦ (ν t : Measure _)) = optDynamicCurve μ₀ μ₁ 0 id := funext fun _ ↦ rfl
    rw [hν]
    exact optDynamicCurve_isContinuityEquationWithSignedSource zero_le_one hopt hT
  have hact : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖w t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
      ENNReal.ofReal 1 * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation Set.univ =
      ENNReal.ofReal (optCost 1 μ₀ μ₁) := by
    have hν : ∀ t, (ν t : Measure _) = optDynamicCurve μ₀ μ₁ 0 id t := fun _ ↦ rfl
    simp_rw [hν]
    exact optDynamicCurve_action_eq zero_le_one hopt hT
  exact ⟨hΩ_conv, hΩ_comp, hμ₀_supp, hμ₁_supp, hno_pos, ν, w, ζ, hcont, h0, h1, hce, hact, hcost⟩

/-! ### 3. Two-Dimensional Proposition 3.1 Non-Vacuity Witness (`arxiv.tex:L396-423`) -/

private def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma pt2_apply_zero (a b : ℝ) : pt2 a b 0 = a := rfl

private lemma pt2_apply_one (a b : ℝ) : pt2 a b 1 = b := rfl

private lemma norm_sq_pt2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖pt2 a₁ b₁ - pt2 a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [pt2_apply_zero, pt2_apply_one]

/-- **2D Proposition 3.1 non-vacuity witness (`\label{pro: opt dynamic}`, `arxiv.tex:L396-423`)**:
on `EuclideanSpace ℝ (Fin 2)` with `lam = 1`, `μ₀ = δ_{(0, 0)} + δ_{(10, 0)}`,
`μ₁ = δ_{(1, 0)} + δ_{(0, 10)}`, `γ = δ_{((0, 0), (1, 0))}`, and `T _ = (1, 0)`, all hypotheses of
Proposition 3.1 hold jointly with nontrivial transport (`γ.fst ≠ 0` and `T x ≠ x` on
`γ.fst.support`) and nontrivial mass destruction and creation (`μ₀ - γ.fst ≠ 0` and
`μ₁ - γ.snd ≠ 0`), and `optDynamicCurve` attains `optCost 1 μ₀ μ₁ = 3`. -/
theorem exists_optDynamic_witness_twoD :
    ∃ (μ₀ μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
      (γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 2))),
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1) γ ↑μ₀ ↑μ₁ ∧
      IsPlanInducedByMap γ T ∧
      γ.fst ≠ 0 ∧ (↑μ₀ - γ.fst) ≠ 0 ∧ (↑μ₁ - γ.snd) ≠ 0 ∧
      (∃ x ∈ γ.fst.support, T x ≠ x) ∧
      (∀ t, (ν t : Measure _) = optDynamicCurve ↑μ₀ ↑μ₁ γ T t) ∧
      ContinuousOn ν (Icc 0 1) ∧
      (ν 0 : Measure (EuclideanSpace ℝ (Fin 2))) = ↑μ₀ ∧
      (ν 1 : Measure (EuclideanSpace ℝ (Fin 2))) = ↑μ₁ ∧
      MeasureTheory.IsContinuityEquationWithSignedSource
        (fun t ↦ (ν t : Measure _)) (optDynamicVelocity ↑μ₀ ↑μ₁ γ T)
        (fun _ ↦ ((↑μ₁ - γ.snd).toSignedMeasure - (↑μ₀ - γ.fst).toSignedMeasure)) 0 1 ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x,
          ‖optDynamicVelocity ↑μ₀ ↑μ₁ γ T t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
        ENNReal.ofReal 1 * ∫⁻ _ in Ioo (0 : ℝ) 1,
          ((↑μ₁ - γ.snd).toSignedMeasure -
            (↑μ₀ - γ.fst).toSignedMeasure).totalVariation Set.univ =
          ENNReal.ofReal (optCost (d := 2) 1 ↑μ₀ ↑μ₁) ∧
      optCost (d := 2) 1 ↑μ₀ ↑μ₁ = 3 := by
  let a₀ := pt2 0 0; let a₁ := pt2 10 0; let b₀ := pt2 1 0; let b₁ := pt2 0 10
  let μ₀m : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac a₀ + Measure.dirac a₁
  let μ₁m : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac b₀ + Measure.dirac b₁
  let μ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨μ₀m, inferInstance⟩
  let μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨μ₁m, inferInstance⟩
  let γ := Measure.dirac (a₀, b₀)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b₀
  have hγ_fst : γ.fst = Measure.dirac a₀ := by
    simp [γ, Measure.fst, Measure.map_dirac' measurable_fst]
  have hγ_snd : γ.snd = Measure.dirac b₀ := by
    simp [γ, Measure.snd, Measure.map_dirac' measurable_snd]
  have hsub : MeasureTheory.IsSubCoupling γ μ₀m μ₁m :=
    ⟨hγ_fst.symm ▸ Measure.le_add_right le_rfl, hγ_snd.symm ▸ Measure.le_add_right le_rfl⟩
  have hT : IsPlanInducedByMap γ T := isPlanInducedByMap_iff.2 ⟨measurable_const, by
    rw [hγ_fst, TauCeti.graphPlan_def]
    exact (Measure.map_dirac' (measurable_id'.prodMk measurable_const) a₀).symm⟩
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a₀, a₁, pt2_apply_zero] at this
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a₀, b₀, pt2_apply_zero] at this
  have hc00 : sqDistCost (a₀, b₀) = 1 := by
    rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
  have hμ₀_u : μ₀m Set.univ = 2 := by simp [μ₀m]; norm_num
  have hμ₁_u : μ₁m Set.univ = 2 := by simp [μ₁m]; norm_num
  have h21 : (2 : ℝ≥0∞) - 1 = 1 := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
  have hplan_γ : MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal 1) γ μ₀m μ₁m = 3 := by
    rw [MeasureTheory.unbalancedPlanCost_def, lintegral_dirac' _ measurable_sqDistCost, hc00,
      hμ₀_u, hμ₁_u, show γ Set.univ = 1 by simp [γ], ENNReal.ofReal_one, one_mul, h21]
    norm_num
  have hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1) γ μ₀m μ₁m := by
    refine MeasureTheory.isOptimalSubCoupling_iff.2 ⟨hsub, fun σ hσ ↦ ?_⟩
    rw [hplan_γ, MeasureTheory.unbalancedPlanCost_def, ENNReal.ofReal_one, one_mul, hμ₀_u, hμ₁_u]
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {a₀, a₁}
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {b₀, b₁}
    let P : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {(a₀, b₀)}
    let Q : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := (S₁ ×ˢ S₂) \ P
    have hP : MeasurableSet P := measurableSet_singleton _
    have hS₁ : MeasurableSet S₁ := (measurableSet_singleton a₁).insert a₀
    have hS₂ : MeasurableSet S₂ := (measurableSet_singleton b₁).insert b₀
    have hS : MeasurableSet (S₁ ×ˢ S₂) := hS₁.prod hS₂
    have hQ : MeasurableSet Q := hS.diff hP
    have hσ_out : σ (S₁ ×ˢ S₂)ᶜ = 0 := nonpos_iff_eq_zero.1 <| by
      have hc : (S₁ ×ˢ S₂)ᶜ ⊆ (Prod.fst ⁻¹' S₁ᶜ) ∪ (Prod.snd ⁻¹' S₂ᶜ) := by
        rintro ⟨x, y⟩ hxy
        by_cases hx : x ∈ S₁
        · exact Or.inr fun hy ↦ hxy ⟨hx, hy⟩
        · exact Or.inl hx
      refine (measure_mono hc).trans ((measure_union_le _ _).trans_eq ?_)
      have h1 : σ (Prod.fst ⁻¹' S₁ᶜ) = 0 := nonpos_iff_eq_zero.1 <| by
        rw [← Measure.fst_apply hS₁.compl]
        exact (hσ.fst_le S₁ᶜ).trans_eq (by simp [μ₀m, S₁])
      have h2 : σ (Prod.snd ⁻¹' S₂ᶜ) = 0 := nonpos_iff_eq_zero.1 <| by
        rw [← Measure.snd_apply hS₂.compl]
        exact (hσ.snd_le S₂ᶜ).trans_eq (by simp [μ₁m, S₂])
      rw [h1, h2, add_zero]
    let m := σ P; let r := σ Q
    have hσ_u : σ Set.univ = m + r := by
      have hPc : σ Pᶜ = r := by
        rw [← inter_union_compl Pᶜ (S₁ ×ˢ S₂), measure_union (Disjoint.mono inter_subset_right
          inter_subset_right disjoint_compl_right) (hP.compl.inter hS.compl)]
        have hnil : σ (Pᶜ ∩ (S₁ ×ˢ S₂)ᶜ) = 0 :=
          nonpos_iff_eq_zero.1 ((measure_mono inter_subset_right).trans_eq hσ_out)
        rw [hnil, add_zero, show Pᶜ ∩ (S₁ ×ˢ S₂) = Q by ext z; simp [Q, and_comm]]
      rw [← measure_add_measure_compl hP (μ := σ), hPc]
    have hm1 : m ≤ 1 := by
      have hle : P ⊆ Prod.fst ⁻¹' {a₀} := by rintro z hz; simp [P] at hz; simp [hz]
      refine (measure_mono hle).trans ?_
      rw [← Measure.fst_apply (measurableSet_singleton a₀)]
      exact (hσ.fst_le {a₀}).trans_eq (by simp [μ₀m, ha₀₁.symm])
    have hm_top : m ≠ ∞ := (hm1.trans_lt ENNReal.one_lt_top).ne
    have hσ_le2 : m + r ≤ 2 :=
      hσ_u ▸ (Measure.fst_univ (ρ := σ)).symm.trans_le ((hσ.fst_le Set.univ).trans_eq hμ₀_u)
    have hq_cost : ∀ z ∈ Q, (2 : ℝ≥0∞) ≤ sqDistCost z := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
    have hint_lb : m + 2 * r ≤ ∫⁻ z, sqDistCost z ∂σ := by
      have hp : m ≤ ∫⁻ z in P, sqDistCost z ∂σ := by
        rw [setLIntegral_congr_fun hP (g := fun _ ↦ (1 : ℝ≥0∞)) (fun z hz ↦ by
          simp [P] at hz; simp [hz, hc00]), setLIntegral_const, one_mul]
      have hq : 2 * r ≤ ∫⁻ z in Q, sqDistCost z ∂σ := by
        have heq : 2 * r = ∫⁻ _ in Q, (2 : ℝ≥0∞) ∂σ := by rw [setLIntegral_const, mul_comm]
        exact heq ▸ lintegral_mono_ae ((ae_restrict_mem hQ).mono fun z hz ↦ hq_cost z hz)
      have hPQ : Disjoint P Q := by
        rw [disjoint_left]; intro z hz hzq; exact hzq.2 hz
      calc m + 2 * r ≤ (∫⁻ z in P, sqDistCost z ∂σ) + ∫⁻ z in Q, sqDistCost z ∂σ :=
            add_le_add hp hq
        _ = ∫⁻ z in P ∪ Q, sqDistCost z ∂σ := (lintegral_union hQ hPQ).symm
        _ ≤ ∫⁻ z, sqDistCost z ∂σ := setLIntegral_le_lintegral _ _
    have h4 : (3 : ℝ≥0∞) + m ≤ (m + 2 * r + ((2 - (m + r)) + (2 - (m + r)))) + m := by
      calc (3 : ℝ≥0∞) + m ≤ 3 + 1 := add_le_add le_rfl hm1
        _ = 4 := by norm_num
        _ = ((m + r) + (2 - (m + r))) + ((m + r) + (2 - (m + r))) := by
            rw [add_tsub_cancel_of_le hσ_le2]; norm_num
        _ = (m + 2 * r + ((2 - (m + r)) + (2 - (m + r)))) + m := by rw [two_mul r]; ac_rfl
    rw [hσ_u]
    exact ((ENNReal.add_le_add_iff_right hm_top).1 h4).trans (add_le_add hint_lb le_rfl)
  have hfst_ne : γ.fst ≠ 0 := by
    intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0
    simp [hγ_fst] at hu
  have hres₀_ne : (μ₀m - γ.fst) ≠ 0 := by
    have hres : μ₀m - γ.fst = Measure.dirac a₁ := by
      rw [hγ_fst, show μ₀m = Measure.dirac a₁ + Measure.dirac a₀ from add_comm _ _,
        Measure.add_sub_cancel]
    rw [hres]; intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0; simp at hu
  have hres₁_ne : (μ₁m - γ.snd) ≠ 0 := by
    have hres : μ₁m - γ.snd = Measure.dirac b₁ := by
      rw [hγ_snd, show μ₁m = Measure.dirac b₁ + Measure.dirac b₀ from add_comm _ _,
        Measure.add_sub_cancel]
    rw [hres]; intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0; simp at hu
  have hsupp : ∃ x ∈ γ.fst.support, T x ≠ x := by
    refine ⟨a₀, ?_, fun heq ↦ ha₀b₀ heq.symm⟩
    simp [hγ_fst]
  have hcost : optCost 1 μ₀m μ₁m = 3 := by
    rw [optCost_apply, ← hopt.cost_eq, hplan_γ]; norm_num
  let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := fun t ↦
    ⟨optDynamicCurve μ₀m μ₁m γ T t,
      isFiniteMeasure_optDynamicCurve μ₀m μ₁m γ hopt.toIsSubCoupling T t⟩
  have hcont : ContinuousOn ν (Icc 0 1) :=
    continuousOn_optDynamicCurve hopt.toIsSubCoupling hT.measurable
  have h0 : (ν 0 : Measure (EuclideanSpace ℝ (Fin 2))) = μ₀m :=
    optDynamicCurve_zero hopt.toIsSubCoupling T
  have h1 : (ν 1 : Measure (EuclideanSpace ℝ (Fin 2))) = μ₁m :=
    optDynamicCurve_one hopt.toIsSubCoupling hT
  have hce : MeasureTheory.IsContinuityEquationWithSignedSource
      (fun t ↦ (ν t : Measure _)) (optDynamicVelocity μ₀m μ₁m γ T)
      (fun _ ↦ (μ₁m - γ.snd).toSignedMeasure - (μ₀m - γ.fst).toSignedMeasure) 0 1 := by
    have hν : (fun t ↦ (ν t : Measure _)) = optDynamicCurve μ₀m μ₁m γ T := funext fun _ ↦ rfl
    rw [hν]
    exact optDynamicCurve_isContinuityEquationWithSignedSource zero_le_one hopt hT
  have hact : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x,
        ‖optDynamicVelocity μ₀m μ₁m γ T t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
      ENNReal.ofReal 1 * ∫⁻ _ in Ioo (0 : ℝ) 1,
        ((μ₁m - γ.snd).toSignedMeasure - (μ₀m - γ.fst).toSignedMeasure).totalVariation
          Set.univ =
      ENNReal.ofReal (optCost (d := 2) 1 μ₀m μ₁m) := by
    have hν : ∀ t, (ν t : Measure _) = optDynamicCurve μ₀m μ₁m γ T t := fun _ ↦ rfl
    simp_rw [hν]
    exact optDynamicCurve_action_eq zero_le_one hopt hT
  exact ⟨μ₀, μ₁, γ, T, ν, hopt, hT, hfst_ne, hres₀_ne, hres₁_ne, hsupp,
    fun _ ↦ rfl, hcont, h0, h1, hce, hact, hcost⟩

/-- **2D Proposition 3.1 standing-hypothesis non-vacuity witness (`\label{pro: opt dynamic}`,
`arxiv.tex:L396-423`)**: extends `exists_optDynamic_witness_twoD` with an explicit nonempty convex
compact domain `Ω = [0, 10] × [0, 10] ⊆ EuclideanSpace ℝ (Fin 2)` supporting both `μ₀` and `μ₁`
and invariant under `T`. -/
theorem exists_optDynamic_standing_witness_twoD :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (μ₀ μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
      (γ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 2))),
      Ω.Nonempty ∧ Convex ℝ Ω ∧ IsCompact Ω ∧
      (↑μ₀ : Measure _) Ωᶜ = 0 ∧ (↑μ₁ : Measure _) Ωᶜ = 0 ∧
      (∀ x ∈ Ω, T x ∈ Ω) ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1) γ ↑μ₀ ↑μ₁ ∧
      IsPlanInducedByMap γ T ∧
      γ.fst ≠ 0 ∧ (↑μ₀ - γ.fst) ≠ 0 ∧ (↑μ₁ - γ.snd) ≠ 0 ∧
      (∃ x ∈ γ.fst.support, T x ≠ x) ∧
      (∀ t, (ν t : Measure _) = optDynamicCurve ↑μ₀ ↑μ₁ γ T t) ∧
      ContinuousOn ν (Icc 0 1) ∧
      (ν 0 : Measure (EuclideanSpace ℝ (Fin 2))) = ↑μ₀ ∧
      (ν 1 : Measure (EuclideanSpace ℝ (Fin 2))) = ↑μ₁ ∧
      MeasureTheory.IsContinuityEquationWithSignedSource
        (fun t ↦ (ν t : Measure _)) (optDynamicVelocity ↑μ₀ ↑μ₁ γ T)
        (fun _ ↦ ((↑μ₁ - γ.snd).toSignedMeasure - (↑μ₀ - γ.fst).toSignedMeasure)) 0 1 ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x,
          ‖optDynamicVelocity ↑μ₀ ↑μ₁ γ T t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
        ENNReal.ofReal 1 * ∫⁻ _ in Ioo (0 : ℝ) 1,
          ((↑μ₁ - γ.snd).toSignedMeasure -
            (↑μ₀ - γ.fst).toSignedMeasure).totalVariation Set.univ =
          ENNReal.ofReal (optCost (d := 2) 1 ↑μ₀ ↑μ₁) ∧
      optCost (d := 2) 1 ↑μ₀ ↑μ₁ = 3 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (0 : ℝ) 10 ∧ x 1 ∈ Icc (0 : ℝ) 10}
  let a₀ := pt2 0 0; let a₁ := pt2 10 0; let b₀ := pt2 1 0; let b₁ := pt2 0 10
  let μ₀m : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac a₀ + Measure.dirac a₁
  let μ₁m : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac b₀ + Measure.dirac b₁
  let μ₀ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨μ₀m, inferInstance⟩
  let μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨μ₁m, inferInstance⟩
  let γ := Measure.dirac (a₀, b₀)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b₀
  have ha₀_mem : a₀ ∈ Ω := by simp [Ω, a₀, pt2_apply_zero, pt2_apply_one]
  have ha₁_mem : a₁ ∈ Ω := by simp [Ω, a₁, pt2_apply_zero, pt2_apply_one]
  have hb₀_mem : b₀ ∈ Ω := by simp [Ω, b₀, pt2_apply_zero, pt2_apply_one]
  have hb₁_mem : b₁ ∈ Ω := by simp [Ω, b₁, pt2_apply_zero, pt2_apply_one]
  have hΩ_ne : Ω.Nonempty := ⟨a₀, ha₀_mem⟩
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  have hΩ_comp : IsCompact Ω := by
    have hΩ_eq : Ω = (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10) := by
      ext x
      refine ⟨fun hx ↦ ⟨(x 0, x 1), hx, by ext k; fin_cases k <;> rfl⟩, ?_⟩
      rintro ⟨⟨r₀, r₁⟩, hr, rfl⟩
      exact hr
    have hcont_pt2 : Continuous fun p : ℝ × ℝ ↦ pt2 p.1 p.2 :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd)
    exact hΩ_eq ▸ (isCompact_Icc.prod isCompact_Icc).image hcont_pt2
  have hμ₀_supp : (↑μ₀ : Measure _) Ωᶜ = 0 := by simp [μ₀, μ₀m, ha₀_mem, ha₁_mem]
  have hμ₁_supp : (↑μ₁ : Measure _) Ωᶜ = 0 := by simp [μ₁, μ₁m, hb₀_mem, hb₁_mem]
  have hT_inv : ∀ x ∈ Ω, T x ∈ Ω := fun _ _ ↦ hb₀_mem
  have hγ_fst : γ.fst = Measure.dirac a₀ := by
    simp [γ, Measure.fst, Measure.map_dirac' measurable_fst]
  have hγ_snd : γ.snd = Measure.dirac b₀ := by
    simp [γ, Measure.snd, Measure.map_dirac' measurable_snd]
  have hsub : MeasureTheory.IsSubCoupling γ μ₀m μ₁m :=
    ⟨hγ_fst.symm ▸ Measure.le_add_right le_rfl, hγ_snd.symm ▸ Measure.le_add_right le_rfl⟩
  have hT : IsPlanInducedByMap γ T := isPlanInducedByMap_iff.2 ⟨measurable_const, by
    rw [hγ_fst, TauCeti.graphPlan_def]
    exact (Measure.map_dirac' (measurable_id'.prodMk measurable_const) a₀).symm⟩
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a₀, a₁, pt2_apply_zero] at this
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a₀, b₀, pt2_apply_zero] at this
  have hc00 : sqDistCost (a₀, b₀) = 1 := by
    rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
  have hμ₀_u : μ₀m Set.univ = 2 := by simp [μ₀m]; norm_num
  have hμ₁_u : μ₁m Set.univ = 2 := by simp [μ₁m]; norm_num
  have h21 : (2 : ℝ≥0∞) - 1 = 1 := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
  have hplan_γ : MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal 1) γ μ₀m μ₁m = 3 := by
    rw [MeasureTheory.unbalancedPlanCost_def, lintegral_dirac' _ measurable_sqDistCost, hc00,
      hμ₀_u, hμ₁_u, show γ Set.univ = 1 by simp [γ], ENNReal.ofReal_one, one_mul, h21]
    norm_num
  have hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1) γ μ₀m μ₁m := by
    refine MeasureTheory.isOptimalSubCoupling_iff.2 ⟨hsub, fun σ hσ ↦ ?_⟩
    rw [hplan_γ, MeasureTheory.unbalancedPlanCost_def, ENNReal.ofReal_one, one_mul, hμ₀_u, hμ₁_u]
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {a₀, a₁}
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {b₀, b₁}
    let P : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {(a₀, b₀)}
    let Q : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := (S₁ ×ˢ S₂) \ P
    have hP : MeasurableSet P := measurableSet_singleton _
    have hS₁ : MeasurableSet S₁ := (measurableSet_singleton a₁).insert a₀
    have hS₂ : MeasurableSet S₂ := (measurableSet_singleton b₁).insert b₀
    have hS : MeasurableSet (S₁ ×ˢ S₂) := hS₁.prod hS₂
    have hQ : MeasurableSet Q := hS.diff hP
    have hσ_out : σ (S₁ ×ˢ S₂)ᶜ = 0 := nonpos_iff_eq_zero.1 <| by
      have hc : (S₁ ×ˢ S₂)ᶜ ⊆ (Prod.fst ⁻¹' S₁ᶜ) ∪ (Prod.snd ⁻¹' S₂ᶜ) := by
        rintro ⟨x, y⟩ hxy
        by_cases hx : x ∈ S₁
        · exact Or.inr fun hy ↦ hxy ⟨hx, hy⟩
        · exact Or.inl hx
      refine (measure_mono hc).trans ((measure_union_le _ _).trans_eq ?_)
      have h1 : σ (Prod.fst ⁻¹' S₁ᶜ) = 0 := nonpos_iff_eq_zero.1 <| by
        rw [← Measure.fst_apply hS₁.compl]
        exact (hσ.fst_le S₁ᶜ).trans_eq (by simp [μ₀m, S₁])
      have h2 : σ (Prod.snd ⁻¹' S₂ᶜ) = 0 := nonpos_iff_eq_zero.1 <| by
        rw [← Measure.snd_apply hS₂.compl]
        exact (hσ.snd_le S₂ᶜ).trans_eq (by simp [μ₁m, S₂])
      rw [h1, h2, add_zero]
    let m := σ P; let r := σ Q
    have hσ_u : σ Set.univ = m + r := by
      have hPc : σ Pᶜ = r := by
        rw [← inter_union_compl Pᶜ (S₁ ×ˢ S₂), measure_union (Disjoint.mono inter_subset_right
          inter_subset_right disjoint_compl_right) (hP.compl.inter hS.compl)]
        have hnil : σ (Pᶜ ∩ (S₁ ×ˢ S₂)ᶜ) = 0 :=
          nonpos_iff_eq_zero.1 ((measure_mono inter_subset_right).trans_eq hσ_out)
        rw [hnil, add_zero, show Pᶜ ∩ (S₁ ×ˢ S₂) = Q by ext z; simp [Q, and_comm]]
      rw [← measure_add_measure_compl hP (μ := σ), hPc]
    have hm1 : m ≤ 1 := by
      have hle : P ⊆ Prod.fst ⁻¹' {a₀} := by rintro z hz; simp [P] at hz; simp [hz]
      refine (measure_mono hle).trans ?_
      rw [← Measure.fst_apply (measurableSet_singleton a₀)]
      exact (hσ.fst_le {a₀}).trans_eq (by simp [μ₀m, ha₀₁.symm])
    have hm_top : m ≠ ∞ := (hm1.trans_lt ENNReal.one_lt_top).ne
    have hσ_le2 : m + r ≤ 2 :=
      hσ_u ▸ (Measure.fst_univ (ρ := σ)).symm.trans_le ((hσ.fst_le Set.univ).trans_eq hμ₀_u)
    have hq_cost : ∀ z ∈ Q, (2 : ℝ≥0∞) ≤ sqDistCost z := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
      · rw [sqDistCost_mk, norm_sq_pt2_sub]; norm_num
    have hint_lb : m + 2 * r ≤ ∫⁻ z, sqDistCost z ∂σ := by
      have hp : m ≤ ∫⁻ z in P, sqDistCost z ∂σ := by
        rw [setLIntegral_congr_fun hP (g := fun _ ↦ (1 : ℝ≥0∞)) (fun z hz ↦ by
          simp [P] at hz; simp [hz, hc00]), setLIntegral_const, one_mul]
      have hq : 2 * r ≤ ∫⁻ z in Q, sqDistCost z ∂σ := by
        have heq : 2 * r = ∫⁻ _ in Q, (2 : ℝ≥0∞) ∂σ := by rw [setLIntegral_const, mul_comm]
        exact heq ▸ lintegral_mono_ae ((ae_restrict_mem hQ).mono fun z hz ↦ hq_cost z hz)
      have hPQ : Disjoint P Q := by
        rw [disjoint_left]; intro z hz hzq; exact hzq.2 hz
      calc m + 2 * r ≤ (∫⁻ z in P, sqDistCost z ∂σ) + ∫⁻ z in Q, sqDistCost z ∂σ :=
            add_le_add hp hq
        _ = ∫⁻ z in P ∪ Q, sqDistCost z ∂σ := (lintegral_union hQ hPQ).symm
        _ ≤ ∫⁻ z, sqDistCost z ∂σ := setLIntegral_le_lintegral _ _
    have h4 : (3 : ℝ≥0∞) + m ≤ (m + 2 * r + ((2 - (m + r)) + (2 - (m + r)))) + m := by
      calc (3 : ℝ≥0∞) + m ≤ 3 + 1 := add_le_add le_rfl hm1
        _ = 4 := by norm_num
        _ = ((m + r) + (2 - (m + r))) + ((m + r) + (2 - (m + r))) := by
            rw [add_tsub_cancel_of_le hσ_le2]; norm_num
        _ = (m + 2 * r + ((2 - (m + r)) + (2 - (m + r)))) + m := by rw [two_mul r]; ac_rfl
    rw [hσ_u]
    exact ((ENNReal.add_le_add_iff_right hm_top).1 h4).trans (add_le_add hint_lb le_rfl)
  have hfst_ne : γ.fst ≠ 0 := by
    intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0
    simp [hγ_fst] at hu
  have hres₀_ne : (μ₀m - γ.fst) ≠ 0 := by
    have hres : μ₀m - γ.fst = Measure.dirac a₁ := by
      rw [hγ_fst, show μ₀m = Measure.dirac a₁ + Measure.dirac a₀ from add_comm _ _,
        Measure.add_sub_cancel]
    rw [hres]; intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0; simp at hu
  have hres₁_ne : (μ₁m - γ.snd) ≠ 0 := by
    have hres : μ₁m - γ.snd = Measure.dirac b₁ := by
      rw [hγ_snd, show μ₁m = Measure.dirac b₁ + Measure.dirac b₀ from add_comm _ _,
        Measure.add_sub_cancel]
    rw [hres]; intro h0; have hu := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0; simp at hu
  have hsupp : ∃ x ∈ γ.fst.support, T x ≠ x := by
    refine ⟨a₀, ?_, fun heq ↦ ha₀b₀ heq.symm⟩
    simp [hγ_fst]
  have hcost : optCost 1 μ₀m μ₁m = 3 := by
    rw [optCost_apply, ← hopt.cost_eq, hplan_γ]; norm_num
  let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := fun t ↦
    ⟨optDynamicCurve μ₀m μ₁m γ T t,
      isFiniteMeasure_optDynamicCurve μ₀m μ₁m γ hopt.toIsSubCoupling T t⟩
  have hcont : ContinuousOn ν (Icc 0 1) :=
    continuousOn_optDynamicCurve hopt.toIsSubCoupling hT.measurable
  have h0 : (ν 0 : Measure (EuclideanSpace ℝ (Fin 2))) = μ₀m :=
    optDynamicCurve_zero hopt.toIsSubCoupling T
  have h1 : (ν 1 : Measure (EuclideanSpace ℝ (Fin 2))) = μ₁m :=
    optDynamicCurve_one hopt.toIsSubCoupling hT
  have hce : MeasureTheory.IsContinuityEquationWithSignedSource
      (fun t ↦ (ν t : Measure _)) (optDynamicVelocity μ₀m μ₁m γ T)
      (fun _ ↦ (μ₁m - γ.snd).toSignedMeasure - (μ₀m - γ.fst).toSignedMeasure) 0 1 := by
    have hν : (fun t ↦ (ν t : Measure _)) = optDynamicCurve μ₀m μ₁m γ T := funext fun _ ↦ rfl
    rw [hν]
    exact optDynamicCurve_isContinuityEquationWithSignedSource zero_le_one hopt hT
  have hact : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x,
        ‖optDynamicVelocity μ₀m μ₁m γ T t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
      ENNReal.ofReal 1 * ∫⁻ _ in Ioo (0 : ℝ) 1,
        ((μ₁m - γ.snd).toSignedMeasure - (μ₀m - γ.fst).toSignedMeasure).totalVariation
          Set.univ =
      ENNReal.ofReal (optCost (d := 2) 1 μ₀m μ₁m) := by
    have hν : ∀ t, (ν t : Measure _) = optDynamicCurve μ₀m μ₁m γ T t := fun _ ↦ rfl
    simp_rw [hν]
    exact optDynamicCurve_action_eq zero_le_one hopt hT
  exact ⟨Ω, μ₀, μ₁, γ, T, ν, hΩ_ne, hΩ_conv, hΩ_comp, hμ₀_supp, hμ₁_supp, hT_inv, hopt, hT,
    hfst_ne, hres₀_ne, hres₁_ne, hsupp, fun _ ↦ rfl, hcont, h0, h1, hce, hact, hcost⟩

end Papers.arxiv_2302_03232
