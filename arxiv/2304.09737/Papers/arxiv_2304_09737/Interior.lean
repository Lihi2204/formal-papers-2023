module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Measure.TotalVariationTopology
public import Papers.arxiv_2304_09737.Basic

/-!
# Weak and Total Variation Interiors of Negatively Correlated and Associated Laws

Interiors of the classes of negatively correlated (`negCorrelatedSet`, `negCorrelatedSetReal`) and
negatively associated (`negAssociatedSet`, `negAssociatedSetReal`) probability distributions in the
weak topology and in the total variation topology (`ProbabilityMeasure.tvTopology`).

## Main declarations

* `Papers.arxiv_2304_09737.exists_not_negAssociated_mem_nhds_of_isOpen`,
  `Papers.arxiv_2304_09737.weakInterior_negAssociatedSet_eq_empty_of_isOpen`,
  `Papers.arxiv_2304_09737.exists_not_negAssociatedReal_mem_nhds`,
  `Papers.arxiv_2304_09737.weakInterior_negAssociatedSetReal_eq_empty`: for `2 ≤ n`, the weak
  interior of negatively associated distributions on any open `G ⊆ ℝ^n` and on `ℝ^n` is empty.
* `isOpen_strictlyNegCorrelatedSet_of_isCompact`,
  `strictlyNegCorrelatedSet_subset_weakInterior_negCorrelatedSet_of_isCompact`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_box`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_interior_nonempty`:
  on a compact `X ⊆ ℝ^n`, `strictlyNegCorrelatedSet X` is weakly open inside the weak interior of
  `negCorrelatedSet X`, yielding nonempty weak interior whenever a strictly negatively correlated
  distribution exists (in particular when `X` contains the corners of a non-degenerate box or has
  nonempty interior).
* `Papers.arxiv_2304_09737.exists_not_negCorrelatedReal_tvDist_lt`,
  `Papers.arxiv_2304_09737.tvInterior_negCorrelatedSetReal_eq_empty`,
  `Papers.arxiv_2304_09737.weakInterior_negCorrelatedSetReal_eq_empty`,
  `Papers.arxiv_2304_09737.exists_not_negAssociatedReal_tvDist_lt`,
  `Papers.arxiv_2304_09737.tvInterior_negAssociatedSetReal_eq_empty`: for `2 ≤ n`, both
  `negCorrelatedSetReal n` and `negAssociatedSetReal n` have empty total variation and weak
  interiors.
* `Papers.arxiv_2304_09737.tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered`,
  `Papers.arxiv_2304_09737.tvInterior_negAssociatedSet_Icc_nonempty`,
  `Papers.arxiv_2304_09737.tvInterior_negAssociatedSet_pi_nonempty`,
  `Papers.arxiv_2304_09737.tvInterior_negAssociatedSet_booleanCubeSet_nonempty`,
  `Papers.arxiv_2304_09737.tvInterior_negCorrelatedSet_nonempty_of_boundingBoxCornered`,
  `Papers.arxiv_2304_09737.tvInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly`:
  nonempty total variation interior for `negAssociatedSet X` and `negCorrelatedSet X` on
  bounding-box cornered subsets (including closed boxes, compact products, and Boolean cubes).
* `Papers.arxiv_2304_09737.exists_isCompact_nonempty_empty_interiors`: sharpness witness showing
  a nonempty compact two-point diagonal subset of `ℝ^2` whose negatively correlated and negatively
  associated classes have empty weak and total variation interiors.

## Source correspondence

* Section 2.1, Proposition 1 in `arXiv:2304.09737v1`:
  `exists_not_negAssociated_mem_nhds_of_isOpen`,
  `weakInterior_negAssociatedSet_eq_empty_of_isOpen`,
  `exists_not_negAssociatedReal_mem_nhds`, `weakInterior_negAssociatedSetReal_eq_empty`.
* Section 2.1, Proposition 2 (weak interior of `M_{NC}(X)` on compact `X`) in `arXiv:2304.09737v1`:
  `isOpen_strictlyNegCorrelatedSet_of_isCompact`,
  `strictlyNegCorrelatedSet_subset_weakInterior_negCorrelatedSet_of_isCompact`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_box`,
  `weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_interior_nonempty`.
* Section 2.1, Proposition 3 in `arXiv:2304.09737v1`:
  `exists_not_negCorrelatedReal_tvDist_lt`, `tvInterior_negCorrelatedSetReal_eq_empty`,
  `weakInterior_negCorrelatedSetReal_eq_empty`.
* Section 2.1, Proposition 4 (empty TV and weak interiors of `M_{NA}(ℝ^n)`) in `arXiv:2304.09737v1`:
  `exists_not_negAssociatedReal_tvDist_lt`, `tvInterior_negAssociatedSetReal_eq_empty`,
  `weakInterior_negAssociatedSetReal_eq_empty`.
* Section 2.1, Proposition 5 and Corollary 1 (nonempty TV interiors on compact `X`) in
  `arXiv:2304.09737v1`:
  `tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered`,
  `tvInterior_negAssociatedSet_Icc_nonempty`, `tvInterior_negAssociatedSet_pi_nonempty`,
  `tvInterior_negAssociatedSet_booleanCubeSet_nonempty`,
  `tvInterior_negCorrelatedSet_nonempty_of_boundingBoxCornered`,
  `tvInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly`.

## Formalization Notes

* Dimension condition `2 ≤ n` in Propositions 1, 3, and 4: for `n ≤ 1`, disjoint coordinate index
  sets cannot both be nonempty, so `negAssociatedSet X` and `negAssociatedSetReal n` equal
  `Set.univ` (`negAssociatedSet_eq_univ_of_le_one`, `negAssociatedSetReal_eq_univ_of_le_one`),
  and `negCorrelatedSetReal n` equals `{μ | ∀ i, Integrable (fun x ↦ x i) μ}`
  (`negCorrelatedSetReal_eq_integrable_of_le_one`), which is `Set.univ` when `n = 0`.
* Construction in Proposition 1: the source text writes a discrete signed
  combination `∑ α_j δ_{x_j}` without establishing `α_j ≥ 0` or `∑ α_j = 1`. The formalization
  replaces it with an explicit convex atom-splitting perturbation of a finitely supported weak
  approximation, yielding the stronger conclusion for every probability measure on `↥G`.
* Non-degeneracy hypotheses in Propositions 2 and 5 and Corollary 1: compact subsets supporting
  no strictly negatively correlated or negatively associated laws (such as the two-point diagonal
  `{(0, 0), (1, 1)} ⊆ ℝ^2`, formalized in `exists_isCompact_nonempty_empty_interiors`) have empty
  weak and total variation interiors. We add `(strictlyNegCorrelatedSet X).Nonempty` (or box /
  interior non-degeneracy) for Proposition 2 and `IsBoundingBoxCornered X` for Proposition 5 and
  Corollary 1.
* Moment assumptions in Propositions 3 and 4: the proof of Proposition 3 accounts explicitly for
  the `- α^2 (∫ x_i dμ)(∫ x_j dμ)` mean-product term in the mixture covariance, and Proposition 4
  is proved directly using bounded monotone threshold indicators so that no ambient finite-moment
  hypothesis on `μ` is needed.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Empty weak interior on open subsets and ℝ^n -/

section OpenWeakInterior

private lemma integral_finset_dirac_add_two {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : ProbabilityMeasure α) (s : Finset α)
    (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (p₁ p₂ : α) (φ : α → ℝ) (hφ_meas : Measurable φ)
    (hφ_bd : ∃ C, ∀ x, |φ x| ≤ C) :
    let ν : Measure α := (∑ y ∈ s, (μ₀ : Measure α) {y} • Measure.dirac y) +
      ENNReal.ofReal (w₀ / 2) • Measure.dirac p₁ +
      ENNReal.ofReal (w₀ / 2) • Measure.dirac p₂
    ∫ x, φ x ∂ν = (∑ y ∈ s, (μ₀ : Measure α).real {y} * φ y) +
      (w₀ / 2) * φ p₁ + (w₀ / 2) * φ p₂ := by
  classical
  intro ν
  have h_sum_finite : ∀ t : Finset α,
      IsFiniteMeasure (∑ y ∈ t, (μ₀ : Measure α) {y} • Measure.dirac y) := fun t ↦ by
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply',
      MeasurableSet.univ, Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun y _ ↦ measure_lt_top _ _
  have h1_fin : IsFiniteMeasure (ENNReal.ofReal (w₀ / 2) • Measure.dirac p₁) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have h2_fin : IsFiniteMeasure (ENNReal.ofReal (w₀ / 2) • Measure.dirac p₂) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  obtain ⟨C, hC⟩ := hφ_bd
  have h_bdd_int : ∀ (m : Measure α), IsFiniteMeasure m → Integrable φ m := fun m _ ↦
    Integrable.of_bound hφ_meas.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have h_int_1 : Integrable φ (ENNReal.ofReal (w₀ / 2) • Measure.dirac p₁) :=
    h_bdd_int _ h1_fin
  have h_int_2 : Integrable φ (ENNReal.ofReal (w₀ / 2) • Measure.dirac p₂) :=
    h_bdd_int _ h2_fin
  have h_int_sum : Integrable φ (∑ y ∈ s, (μ₀ : Measure α) {y} • Measure.dirac y) :=
    h_bdd_int _ (h_sum_finite s)
  have h_int_sum1 : Integrable φ
      ((∑ y ∈ s, (μ₀ : Measure α) {y} • Measure.dirac y) +
        ENNReal.ofReal (w₀ / 2) • Measure.dirac p₁) :=
    h_int_sum.add_measure h_int_1
  dsimp only [ν]
  rw [integral_add_measure h_int_sum1 h_int_2, integral_add_measure h_int_sum h_int_1]
  have h_dirac : ∀ (a : ℝ≥0∞) (p : α),
      ∫ x, φ x ∂(a • Measure.dirac p) = a.toReal * φ p := fun a p ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  have h_sum_eq : ∀ t : Finset α,
      ∫ x, φ x ∂(∑ y ∈ t, (μ₀ : Measure α) {y} • Measure.dirac y) =
        ∑ y ∈ t, (μ₀ : Measure α).real {y} * φ y := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_fin : IsFiniteMeasure ((μ₀ : Measure α) {a} • Measure.dirac a) :=
        ⟨by simp [measure_lt_top]⟩
      rw [integral_add_measure (h_bdd_int _ ha_fin) (h_bdd_int _ (h_sum_finite u)),
        h_dirac _ a, ih]
      rfl
  rw [h_sum_eq s, h_dirac _ p₁, h_dirac _ p₂, ENNReal.toReal_ofReal (by linarith)]

private lemma memLp_two_of_abs_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (h1 : ∀ x, |f x| ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using h1 x)

/-- On any open subset `G ⊆ Fin n → ℝ` with `2 ≤ n`, every weak neighborhood of any probability
measure `μ` on `↥G` contains a probability measure `ν` that is not negatively associated. -/
theorem exists_not_negAssociated_mem_nhds_of_isOpen {n : ℕ} (hn : 2 ≤ n)
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) (μ : ProbabilityMeasure ↥G)
    {U : Set (ProbabilityMeasure ↥G)} (hU : U ∈ 𝓝 μ) :
    ∃ ν ∈ U, ν ∉ negAssociatedSet G := by
  classical
  obtain ⟨V, hVU, hV_open, hμV⟩ := mem_nhds_iff.mp hU
  obtain ⟨ν₀, s, hν₀V, hs_ne, hs_pos, hν₀_sum⟩ :=
    ProbabilityMeasure.exists_finset_support_mem_nhds μ (hV_open.mem_nhds hμV)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  obtain ⟨x₀, hx₀s, hx₀_max⟩ := Finset.exists_max_image s (fun y : ↥G ↦ y.1 i₀) hs_ne
  let w₀ : ℝ := (ν₀ : Measure ↥G).real {x₀}
  have hw₀_pos : 0 < w₀ := hs_pos x₀ hx₀s
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hG x₀.1 x₀.2
  have hball : ∀ (t : ℝ), |t| < r₀ →
      (fun i ↦ x₀.1 i + t) ∈ G ∧ (fun i ↦ x₀.1 i - t) ∈ G := by
    intro t ht
    refine ⟨hr₀_ball ?_, hr₀_ball ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
      intro i; simpa [Real.dist_eq] using ht
    · rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
      intro i; simpa [Real.dist_eq, abs_neg] using ht
  let ptPlus : ℝ → ↥G := fun t ↦
    if ht : |t| < r₀ then ⟨fun i ↦ x₀.1 i + t, (hball t ht).1⟩ else x₀
  let ptMinus : ℝ → ↥G := fun t ↦
    if ht : |t| < r₀ then ⟨fun i ↦ x₀.1 i - t, (hball t ht).2⟩ else x₀
  have hptPlus_tendsto : Tendsto ptPlus (𝓝 0) (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (ptPlus t).1 = fun i ↦ x₀.1 i + t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with t ht
      have htabs : |t| < r₀ := by simpa [Real.dist_eq] using ht
      simp [ptPlus, htabs]
    refine Tendsto.congr' (h_ev.mono fun t ht ↦ ht.symm) ?_
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun t : ℝ ↦ x₀.1 i + t) (𝓝 0) (𝓝 (x₀.1 i + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa using h0
  have hptMinus_tendsto : Tendsto ptMinus (𝓝 0) (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (ptMinus t).1 = fun i ↦ x₀.1 i - t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with t ht
      have htabs : |t| < r₀ := by simpa [Real.dist_eq] using ht
      simp [ptMinus, htabs]
    refine Tendsto.congr' (h_ev.mono fun t ht ↦ ht.symm) ?_
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun t : ℝ ↦ x₀.1 i - t) (𝓝 0) (𝓝 (x₀.1 i - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h0
  let μBase : Measure ↥G := ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G) {y} • Measure.dirac y
  have hw₀_eq : ENNReal.ofReal (w₀ / 2) + ENNReal.ofReal (w₀ / 2) = (ν₀ : Measure ↥G) {x₀} := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    exact ENNReal.ofReal_toReal (measure_ne_top (ν₀ : Measure ↥G) {x₀})
  have h_base_add : μBase Set.univ + (ν₀ : Measure ↥G) {x₀} = 1 := by
    have h1 : (ν₀ : Measure ↥G) Set.univ = 1 := measure_univ
    rw [hν₀_sum] at h1
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply',
      MeasurableSet.univ, Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul,
      mul_one] at h1
    have h1' : (ν₀ : Measure ↥G) {x₀} + μBase Set.univ = 1 := by
      have h_er := Finset.add_sum_erase s (fun y ↦ (ν₀ : Measure ↥G) {y}) hx₀s
      have h_ub : μBase Set.univ = ∑ x ∈ s.erase x₀, (ν₀ : Measure ↥G) {x} := by
        simp only [μBase, FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply',
          MeasurableSet.univ, Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul,
          mul_one]
      rw [← h_ub] at h_er
      exact h_er.trans h1
    rw [add_comm]
    exact h1'
  let νMeas : ℝ → Measure ↥G := fun t ↦ μBase +
    ENNReal.ofReal (w₀ / 2) • Measure.dirac (ptPlus t) +
    ENNReal.ofReal (w₀ / 2) • Measure.dirac (ptMinus t)
  have h_prob : ∀ t, IsProbabilityMeasure (νMeas t) := fun t ↦ ⟨by
    dsimp only [νMeas]
    simp only [add_apply, smul_apply, Measure.dirac_apply', MeasurableSet.univ,
      Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [add_assoc, hw₀_eq, h_base_add]⟩
  let ν : ℝ → ProbabilityMeasure ↥G := fun t ↦ ⟨νMeas t, h_prob t⟩
  have hν_tendsto : Tendsto ν (𝓝 0) (𝓝 ν₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hφ_bd : ∃ C, ∀ x, |φ x| ≤ C := ⟨‖φ‖, fun x ↦ by
      simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩
    have hφ_meas : Measurable (φ : ↥G → ℝ) := φ.continuous.measurable
    have h_ν₀_int : ∫ x, φ x ∂(ν₀ : Measure ↥G) =
        (∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * φ y) + w₀ * φ x₀ := by
      have h_split : (ν₀ : Measure ↥G) = μBase + (ν₀ : Measure ↥G) {x₀} • Measure.dirac x₀ := by
        conv_lhs => rw [hν₀_sum]
        rw [← Finset.add_sum_erase s (fun y ↦ (ν₀ : Measure ↥G) {y} • Measure.dirac y) hx₀s,
          add_comm]
      have h_zero : ∫ x, φ x ∂(μBase + ENNReal.ofReal (w₀ / 2) • Measure.dirac x₀ +
          ENNReal.ofReal (w₀ / 2) • Measure.dirac x₀) =
          (∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * φ y) +
          (w₀ / 2) * φ x₀ + (w₀ / 2) * φ x₀ :=
        integral_finset_dirac_add_two ν₀ (s.erase x₀) w₀ hw₀_pos.le x₀ x₀ φ hφ_meas hφ_bd
      have h_meas_eq : (ν₀ : Measure ↥G) = μBase + ENNReal.ofReal (w₀ / 2) • Measure.dirac x₀ +
          ENNReal.ofReal (w₀ / 2) • Measure.dirac x₀ := by
        rw [h_split, add_assoc, ← add_smul, hw₀_eq]
      conv_lhs => rw [h_meas_eq]
      rw [h_zero]; ring
    have h_ν_int : ∀ t, ∫ x, φ x ∂(ν t : Measure ↥G) =
        (∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * φ y) +
        (w₀ / 2) * φ (ptPlus t) + (w₀ / 2) * φ (ptMinus t) := fun t ↦
      integral_finset_dirac_add_two ν₀ (s.erase x₀) w₀ hw₀_pos.le (ptPlus t) (ptMinus t) φ
        hφ_meas hφ_bd
    simp_rw [h_ν_int, h_ν₀_int]
    have h_p : Tendsto (fun t ↦ (w₀ / 2) * φ (ptPlus t)) (𝓝 0) (𝓝 ((w₀ / 2) * φ x₀)) :=
      tendsto_const_nhds.mul (φ.continuous.continuousAt.tendsto.comp hptPlus_tendsto)
    have h_m : Tendsto (fun t ↦ (w₀ / 2) * φ (ptMinus t)) (𝓝 0) (𝓝 ((w₀ / 2) * φ x₀)) :=
      tendsto_const_nhds.mul (φ.continuous.continuousAt.tendsto.comp hptMinus_tendsto)
    have h_target : (∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * φ y) + w₀ * φ x₀ =
        (∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * φ y) + (w₀ / 2) * φ x₀ +
          (w₀ / 2) * φ x₀ := by ring
    rw [h_target]
    exact (tendsto_const_nhds.add h_p).add h_m
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hν_tendsto (hV_open.mem_nhds hν₀V))
  let t : ℝ := min δ r₀ / 2
  have ht_pos : 0 < t := div_pos (lt_min hδ_pos hr₀_pos) two_pos
  have ht_δ : t < δ := by
    calc t < min δ r₀ := half_lt_self (lt_min hδ_pos hr₀_pos)
      _ ≤ δ := min_le_left _ _
  have ht_r₀ : |t| < r₀ := by
    rw [abs_of_pos ht_pos]
    calc t < min δ r₀ := half_lt_self (lt_min hδ_pos hr₀_pos)
      _ ≤ r₀ := min_le_right _ _
  have hν_memU : ν t ∈ U := hVU (hδ_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]; exact ht_δ))
  refine ⟨ν t, hν_memU, ?_⟩
  intro hNA
  rw [mem_negAssociatedSet_iff, isNegAssociated_iff] at hNA
  let I : Finset (Fin n) := {i₀}
  let J : Finset (Fin n) := {i₁}
  have hIJ : Disjoint I J := Finset.disjoint_singleton.mpr hi_ne
  let ui₀ : I := ⟨i₀, Finset.mem_singleton_self i₀⟩
  let vj₁ : J := ⟨i₁, Finset.mem_singleton_self i₁⟩
  let f : ((i : I) → ℝ) → ℝ := fun u ↦ if x₀.1 i₀ + t / 2 ≤ u ui₀ then 1 else 0
  let g : ((j : J) → ℝ) → ℝ := fun v ↦ if x₀.1 i₁ + t / 2 ≤ v vj₁ then 1 else 0
  have hf_mono : Monotone f := fun u₁ u₂ hu ↦ by
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans (hu ui₀)) h2
    · exact zero_le_one
    · exact le_rfl
  have hg_mono : Monotone g := fun v₁ v₂ hv ↦ by
    dsimp only [g]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans (hv vj₁)) h2
    · exact zero_le_one
    · exact le_rfl
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply ui₀))
      measurable_const measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply vj₁))
      measurable_const measurable_const
  let F : ↥G → ℝ := fun x ↦ f (fun i ↦ x.1 i.1)
  let Gfn : ↥G → ℝ := fun x ↦ g (fun j ↦ x.1 j.1)
  have hF_meas : Measurable F :=
    Measurable.ite
      (measurableSet_le measurable_const
        ((measurable_pi_apply i₀).comp continuous_subtype_val.measurable))
      measurable_const measurable_const
  have hG_meas : Measurable Gfn :=
    Measurable.ite
      (measurableSet_le measurable_const
        ((measurable_pi_apply i₁).comp continuous_subtype_val.measurable))
      measurable_const measurable_const
  have hF_bd : ∀ x, |F x| ≤ 1 := fun x ↦ by dsimp only [F, f]; split_ifs <;> norm_num
  have hG_bd : ∀ x, |Gfn x| ≤ 1 := fun x ↦ by dsimp only [Gfn, g]; split_ifs <;> norm_num
  have hF_memLp : MemLp F 2 (ν t : Measure ↥G) := memLp_two_of_abs_le_one hF_meas hF_bd
  have hG_memLp : MemLp Gfn 2 (ν t : Measure ↥G) := memLp_two_of_abs_le_one hG_meas hG_bd
  have hcov_le : cov[F, Gfn; (ν t : Measure ↥G)] ≤ 0 :=
    hNA hIJ hf_mono hg_mono hf_meas hg_meas hF_memLp hG_memLp
  have hF_erase : ∀ y ∈ s.erase x₀, F y = 0 := fun y hy ↦ by
    have hy_le : y.1 i₀ ≤ x₀.1 i₀ := hx₀_max y (Finset.mem_of_mem_erase hy)
    have hnot : ¬ (x₀.1 i₀ + t / 2 ≤ y.1 i₀) := by linarith
    change f (fun i ↦ y.1 i.1) = 0
    dsimp only [f]
    exact ite_eq_right fun h ↦ absurd h hnot
  have hF_plus : F (ptPlus t) = 1 := by
    have hval : (ptPlus t).1 i₀ = x₀.1 i₀ + t := by simp [ptPlus, ht_r₀]
    change (if x₀.1 i₀ + t / 2 ≤ (ptPlus t).1 i₀ then (1 : ℝ) else 0) = 1
    split_ifs <;> linarith
  have hF_minus : F (ptMinus t) = 0 := by
    have hval : (ptMinus t).1 i₀ = x₀.1 i₀ - t := by simp [ptMinus, ht_r₀]
    change (if x₀.1 i₀ + t / 2 ≤ (ptMinus t).1 i₀ then (1 : ℝ) else 0) = 0
    split_ifs <;> linarith
  have hG_plus : Gfn (ptPlus t) = 1 := by
    have hval : (ptPlus t).1 i₁ = x₀.1 i₁ + t := by simp [ptPlus, ht_r₀]
    change (if x₀.1 i₁ + t / 2 ≤ (ptPlus t).1 i₁ then (1 : ℝ) else 0) = 1
    split_ifs <;> linarith
  have hG_minus : Gfn (ptMinus t) = 0 := by
    have hval : (ptMinus t).1 i₁ = x₀.1 i₁ - t := by simp [ptMinus, ht_r₀]
    change (if x₀.1 i₁ + t / 2 ≤ (ptMinus t).1 i₁ then (1 : ℝ) else 0) = 0
    split_ifs <;> linarith
  have h_int_F : ∫ x, F x ∂(ν t : Measure ↥G) = w₀ / 2 := by
    have h_eq := integral_finset_dirac_add_two ν₀ (s.erase x₀) w₀ hw₀_pos.le (ptPlus t) (ptMinus t)
      F hF_meas ⟨1, hF_bd⟩
    change ∫ x, F x ∂(νMeas t) = w₀ / 2
    dsimp only [νMeas] at h_eq ⊢
    rw [h_eq]
    have h_sum0 : ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * F y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hF_erase y hy, mul_zero]
    rw [h_sum0, hF_plus, hF_minus]; ring
  have h_int_FG : ∫ x, F x * Gfn x ∂(ν t : Measure ↥G) = w₀ / 2 := by
    have hFG_bd : ∀ x, |F x * Gfn x| ≤ 1 := fun x ↦ by
      rw [abs_mul]
      calc |F x| * |Gfn x| ≤ 1 * 1 := mul_le_mul (hF_bd x) (hG_bd x) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h_eq := integral_finset_dirac_add_two ν₀ (s.erase x₀) w₀ hw₀_pos.le (ptPlus t) (ptMinus t)
      (fun x ↦ F x * Gfn x) (hF_meas.mul hG_meas) ⟨1, hFG_bd⟩
    change ∫ x, F x * Gfn x ∂(νMeas t) = w₀ / 2
    dsimp only [νMeas] at h_eq ⊢
    rw [h_eq]
    have h_sum0 : ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * (F y * Gfn y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hF_erase y hy, zero_mul, mul_zero]
    rw [h_sum0, hF_plus, hG_plus, hF_minus, hG_minus]; ring
  have h_int_G_le : ∫ x, Gfn x ∂(ν t : Measure ↥G) ≤ 1 - w₀ / 2 := by
    have h_eq := integral_finset_dirac_add_two ν₀ (s.erase x₀) w₀ hw₀_pos.le (ptPlus t) (ptMinus t)
      Gfn hG_meas ⟨1, hG_bd⟩
    change ∫ x, Gfn x ∂(νMeas t) ≤ 1 - w₀ / 2
    dsimp only [νMeas] at h_eq ⊢
    rw [h_eq, hG_plus, hG_minus, mul_one, mul_zero, add_zero]
    have hG_le1 : ∀ y, Gfn y ≤ 1 := fun y ↦ (abs_le.mp (hG_bd y)).2
    have h_sum_le : ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} * Gfn y ≤
        ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_of_le_one_right measureReal_nonneg (hG_le1 y)
    have h_sum_real : ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} = 1 - w₀ := by
      have h_eq_enn := congrArg ENNReal.toReal h_base_add
      have h_ne1 : μBase Set.univ ≠ ⊤ := by
        have hlt : μBase Set.univ ≤ 1 := by
          calc μBase Set.univ ≤ μBase Set.univ + (ν₀ : Measure ↥G) {x₀} := le_self_add
            _ = 1 := h_base_add
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hlt
      rw [ENNReal.toReal_add h_ne1 (measure_ne_top _ _), ENNReal.toReal_one] at h_eq_enn
      have h_base_real : (μBase Set.univ).toReal =
          ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G).real {y} := by
        have h_eq_sum : μBase Set.univ = ∑ y ∈ s.erase x₀, (ν₀ : Measure ↥G) {y} := by
          simp only [μBase, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            Measure.dirac_apply', MeasurableSet.univ, Set.indicator_of_mem, Set.mem_univ,
            Pi.one_apply, smul_eq_mul, mul_one]
        rw [h_eq_sum, ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _]
        rfl
      rw [h_base_real] at h_eq_enn
      have hw₀_real : ((ν₀ : Measure ↥G) {x₀}).toReal = w₀ := rfl
      rw [hw₀_real] at h_eq_enn
      linarith
    linarith
  rw [covariance_eq_sub hF_memLp hG_memLp] at hcov_le
  simp only [Pi.mul_apply] at hcov_le
  rw [h_int_FG, h_int_F] at hcov_le
  have h_gap : (w₀ / 2) * (w₀ / 2) ≤ w₀ / 2 - (w₀ / 2) * ∫ x, Gfn x ∂(ν t : Measure ↥G) := by
    have h1 : w₀ / 2 - (w₀ / 2) * ∫ x, Gfn x ∂(ν t : Measure ↥G) =
        (w₀ / 2) * (1 - ∫ x, Gfn x ∂(ν t : Measure ↥G)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_pos_gap : 0 < (w₀ / 2) * (w₀ / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- On any open subset `G ⊆ Fin n → ℝ` with `2 ≤ n`, the weak interior of `negAssociatedSet G`
is empty. -/
theorem weakInterior_negAssociatedSet_eq_empty_of_isOpen {n : ℕ} (hn : 2 ≤ n)
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) :
    interior (negAssociatedSet G) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  obtain ⟨ν, hν_in, hν_not⟩ :=
    exists_not_negAssociated_mem_nhds_of_isOpen hn hG μ (mem_interior_iff_mem_nhds.mp hμ)
  exact hν_not hν_in

/-- For `2 ≤ n`, every weak neighborhood of any Borel probability measure `μ` on `Fin n → ℝ`
contains a probability measure `ν` that is not negatively associated. -/
theorem exists_not_negAssociatedReal_mem_nhds {n : ℕ} (hn : 2 ≤ n)
    (μ : ProbabilityMeasure (Fin n → ℝ))
    {U : Set (ProbabilityMeasure (Fin n → ℝ))} (hU : U ∈ 𝓝 μ) :
    ∃ ν ∈ U, ν ∉ negAssociatedSetReal n := by
  let e : ↥(Set.univ : Set (Fin n → ℝ)) ≃ₜ (Fin n → ℝ) := Homeomorph.Set.univ (Fin n → ℝ)
  have hcont_e : Continuous fun ρ : ProbabilityMeasure ↥(Set.univ : Set (Fin n → ℝ)) ↦ ρ.map e :=
    ProbabilityMeasure.continuous_map e.continuous
  let μ₀ : ProbabilityMeasure ↥(Set.univ : Set (Fin n → ℝ)) := μ.map e.symm
  have h_map_self : μ₀.map e = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    change Measure.map (fun x ↦ e (e.symm x)) (μ : Measure (Fin n → ℝ)) = (μ : Measure (Fin n → ℝ))
    simp
  have hU' : (fun ρ : ProbabilityMeasure ↥(Set.univ : Set (Fin n → ℝ)) ↦ ρ.map e) ⁻¹' U ∈ 𝓝 μ₀ :=
    hcont_e.continuousAt.preimage_mem_nhds (h_map_self.symm ▸ hU)
  obtain ⟨ρ, hρ_mem, hρ_not⟩ :=
    exists_not_negAssociated_mem_nhds_of_isOpen hn isOpen_univ μ₀ hU'
  refine ⟨ρ.map e, hρ_mem, fun hNA ↦ hρ_not ?_⟩
  rw [mem_negAssociatedSetReal_iff] at hNA
  rw [mem_negAssociatedSet_iff]
  refine hNA.of_map_eq (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ ((measurable_pi_apply i).comp continuous_subtype_val.measurable).aemeasurable)
    fun S ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_pi_iff.mpr fun i : S ↦ measurable_pi_apply i.1)
      e.continuous.measurable]
  rfl

/-- For `2 ≤ n`, the weak interior of `negAssociatedSetReal n` is empty. -/
theorem weakInterior_negAssociatedSetReal_eq_empty {n : ℕ} (hn : 2 ≤ n) :
    interior (negAssociatedSetReal n) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  obtain ⟨ν, hν_in, hν_not⟩ :=
    exists_not_negAssociatedReal_mem_nhds hn μ (mem_interior_iff_mem_nhds.mp hμ)
  exact hν_not hν_in

/-- When `n ≤ 1`, every probability measure on any subset `X : Set (Fin n → ℝ)` is negatively
associated. -/
theorem negAssociatedSet_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) (X : Set (Fin n → ℝ)) :
    negAssociatedSet X = Set.univ := by
  have : Subsingleton (Fin n) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  ext μ
  simp only [mem_negAssociatedSet_iff, Set.mem_univ, iff_true]
  exact isNegAssociated_of_subsingleton _

/-- When `n ≤ 1`, every Borel probability measure on `Fin n → ℝ` is negatively associated. -/
theorem negAssociatedSetReal_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) :
    negAssociatedSetReal n = Set.univ := by
  have : Subsingleton (Fin n) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  ext μ
  simp only [mem_negAssociatedSetReal_iff, Set.mem_univ, iff_true]
  exact isNegAssociated_of_subsingleton _

end OpenWeakInterior

/-! ### 2. Weak interior of negatively correlated distributions on compact subsets -/

section CompactWeakInterior

private lemma continuous_coord_on_compact {n : ℕ} {X : Set (Fin n → ℝ)}
    [CompactSpace ↥X] (i : Fin n) :
    Continuous fun μ : ProbabilityMeasure ↥X ↦ ∫ x, x.1 i ∂(μ : Measure ↥X) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x : ↥X ↦ x.1 i, (continuous_apply i).comp continuous_subtype_val⟩ : C(↥X, ℝ))

private lemma continuous_coord_mul_on_compact {n : ℕ} {X : Set (Fin n → ℝ)}
    [CompactSpace ↥X] (i j : Fin n) :
    Continuous fun μ : ProbabilityMeasure ↥X ↦ ∫ x, x.1 i * x.1 j ∂(μ : Measure ↥X) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x : ↥X ↦ x.1 i * x.1 j,
      ((continuous_apply i).comp continuous_subtype_val).mul
        ((continuous_apply j).comp continuous_subtype_val)⟩ : C(↥X, ℝ))

/-- On any compact subset `X ⊆ Fin n → ℝ`, the set `strictlyNegCorrelatedSet X` is open in the
weak topology. -/
theorem isOpen_strictlyNegCorrelatedSet_of_isCompact {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) : IsOpen (strictlyNegCorrelatedSet X) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  have h_eq : strictlyNegCorrelatedSet X =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        (fun μ : ProbabilityMeasure ↥X ↦
          (∫ x, x.1 i * x.1 j ∂(μ : Measure ↥X)) -
            (∫ x, x.1 i ∂(μ : Measure ↥X)) * (∫ x, x.1 j ∂(μ : Measure ↥X))) ⁻¹' Set.Iio 0 := by
    ext μ
    simp only [mem_strictlyNegCorrelatedSet_iff, isStrictlyNegCorrelated_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iio, sub_neg]
    refine ⟨fun ⟨_, h⟩ i j hij ↦ (h hij).2, fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ⟨?_, h i j hij⟩⟩⟩
    · exact Continuous.integrable_of_hasCompactSupport
        ((continuous_apply i).comp continuous_subtype_val) (HasCompactSupport.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport
        (((continuous_apply i).comp continuous_subtype_val).mul
          ((continuous_apply j).comp continuous_subtype_val))
        (HasCompactSupport.of_compactSpace _)
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_Iio.preimage ((continuous_coord_mul_on_compact i j).sub
    ((continuous_coord_on_compact i).mul (continuous_coord_on_compact j)))

/-- On any compact subset `X ⊆ Fin n → ℝ`, `strictlyNegCorrelatedSet X` is contained in the weak
interior of `negCorrelatedSet X`. -/
theorem strictlyNegCorrelatedSet_subset_weakInterior_negCorrelatedSet_of_isCompact {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) :
    strictlyNegCorrelatedSet X ⊆ interior (negCorrelatedSet X) :=
  interior_maximal (fun _ hμ ↦
    mem_negCorrelatedSet_iff.mpr (mem_strictlyNegCorrelatedSet_iff.mp hμ).isNegCorrelated)
    (isOpen_strictlyNegCorrelatedSet_of_isCompact hX)

/-- On any compact subset `X ⊆ Fin n → ℝ` admitting at least one strictly negatively correlated
probability measure, `negCorrelatedSet X` has nonempty weak interior. -/
theorem weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (hne : (strictlyNegCorrelatedSet X).Nonempty) :
    (interior (negCorrelatedSet X)).Nonempty :=
  hne.mono (strictlyNegCorrelatedSet_subset_weakInterior_negCorrelatedSet_of_isCompact hX)

/-- If a compact subset `X ⊆ Fin n → ℝ` contains all `2^n` corners of a non-degenerate
axis-aligned box (`∀ i, a i < b i`), then `negCorrelatedSet X` has nonempty weak interior. -/
theorem weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_box {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hbox : ∀ y : Fin n → Bool, (fun i ↦ if y i then b i else a i) ∈ X) :
    (interior (negCorrelatedSet X)).Nonempty := by
  classical
  refine weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly hX ?_
  let φ : (Fin n → Bool) → ↥X := fun y ↦ ⟨fun i ↦ if y i then b i else a i, hbox y⟩
  let μ : ProbabilityMeasure ↥X := (strictlyNAMeasureBool n).map φ
  refine ⟨μ, ?_⟩
  have h2 : ∀ i : Fin n, MemLp (fun x : ↥X ↦ x.1 i) 2 (μ : Measure ↥X) := fun i ↦ by
    obtain ⟨C, hC⟩ := hX.isBounded.subset_closedBall 0
    refine MemLp.of_bound ((continuous_apply i).comp continuous_subtype_val).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ (norm_le_pi_norm x.1 i).trans ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hC x.2
  rw [mem_strictlyNegCorrelatedSet_iff, isStrictlyNegCorrelated_iff_cov_neg_of_memLp h2]
  intro i j hij
  have hcoord_meas : ∀ k : Fin n, Measurable (fun x : ↥X ↦ x.1 k) := fun k ↦
    ((continuous_apply k).comp continuous_subtype_val).measurable
  have hφ_meas : Measurable φ := continuous_of_discreteTopology.measurable
  rw [show μ = (strictlyNAMeasureBool n).map φ from rfl, ProbabilityMeasure.toMeasure_map,
    covariance_map_fun (hcoord_meas i).aestronglyMeasurable (hcoord_meas j).aestronglyMeasurable
      hφ_meas.aemeasurable]
  let I : Finset (Fin n) := {i}
  let J : Finset (Fin n) := {j}
  let ui : I := ⟨i, Finset.mem_singleton_self i⟩
  let vj : J := ⟨j, Finset.mem_singleton_self j⟩
  let f : ((k : I) → Bool) → ℝ := fun u ↦ if u ui then b i else a i
  let g : ((l : J) → Bool) → ℝ := fun v ↦ if v vj then b j else a j
  have hf_mono : Monotone f := fun u₁ u₂ hu ↦ by
    dsimp only [f]
    have hle := hu ui
    cases h1 : u₁ ui <;> cases h2 : u₂ ui
    · simp
    · exact (hab i).le
    · exfalso; rw [h1, h2] at hle; exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
    · simp
  have hg_mono : Monotone g := fun v₁ v₂ hv ↦ by
    dsimp only [g]
    have hle := hv vj
    cases h1 : v₁ vj <;> cases h2 : v₂ vj
    · simp
    · exact (hab j).le
    · exfalso; rw [h1, h2] at hle; exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
    · simp
  have h_nc : ∀ (k : Fin n) (F : (Fin n → Bool) → ℝ)
      (hF0 : F (fun _ ↦ false) = a k) (hF1 : F (fun _ ↦ true) = b k),
      ¬ ∃ c, F =ᵐ[(strictlyNAMeasureBool n : Measure (Fin n → Bool))] fun _ ↦ c := by
    intro k F hF0 hF1 ⟨c, hc⟩
    have h0 : F (fun _ ↦ false) = c := by
      by_contra hne
      have hnull : (strictlyNAMeasureBool n : Measure (Fin n → Bool)) {(fun _ ↦ false)} = 0 :=
        measure_mono_null (fun y hy ↦ by
          rw [Set.mem_singleton_iff] at hy; simpa [hy] using hne) hc
      have hpos := strictlyNAMeasureBool_pos (n := n) (fun _ ↦ false)
      rw [measureReal_def, hnull, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have h1 : F (fun _ ↦ true) = c := by
      by_contra hne
      have hnull : (strictlyNAMeasureBool n : Measure (Fin n → Bool)) {(fun _ ↦ true)} = 0 :=
        measure_mono_null (fun y hy ↦ by
          rw [Set.mem_singleton_iff] at hy; simpa [hy] using hne) hc
      have hpos := strictlyNAMeasureBool_pos (n := n) (fun _ ↦ true)
      rw [measureReal_def, hnull, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    linarith [hab k]
  have h_strictNA := mem_strictlyNegAssociatedSetBool_iff.mp
    (strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool n)
  rw [isStrictlyNegAssociated_iff] at h_strictNA
  have h_memLp : ∀ (h : (Fin n → Bool) → ℝ),
      MemLp h 2 (strictlyNAMeasureBool n : Measure (Fin n → Bool)) := fun h ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ y : Fin n → Bool, |h y|)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (h y)) (Finset.mem_univ x))
  exact h_strictNA (Finset.disjoint_singleton.mpr hij) hf_mono hg_mono
    Measurable.of_discrete Measurable.of_discrete
    (h_memLp _) (h_memLp _)
    (h_nc i _ (by simp [f]) (by simp [f]))
    (h_nc j _ (by simp [g]) (by simp [g]))

/-- Every compact subset `X ⊆ Fin n → ℝ` with nonempty interior has nonempty weak interior of
`negCorrelatedSet X`. -/
theorem weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_interior_nonempty {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (hX_int : (interior X).Nonempty) :
    (interior (negCorrelatedSet X)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  refine weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_box hX
    (a := fun i ↦ x₀ i - r / 2) (b := fun i ↦ x₀ i + r / 2)
    (fun i ↦ by linarith) fun y ↦ hr_ball ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
  intro i
  cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq]
  · rw [show x₀ i - r / 2 - x₀ i = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr_pos)]
    linarith
  · rw [show x₀ i + r / 2 - x₀ i = r / 2 by ring, abs_of_pos (half_pos hr_pos)]
    linarith

end CompactWeakInterior

/-! ### 3. Empty total variation and weak interiors on ℝ^n -/

section RealEmptyInterior

/-- For `2 ≤ n`, every total variation ball around any Borel probability measure `μ` on
`Fin n → ℝ` contains a probability measure `ν` that is not negatively correlated. -/
theorem exists_not_negCorrelatedReal_tvDist_lt {n : ℕ} (hn : 2 ≤ n)
    (μ : ProbabilityMeasure (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (Fin n → ℝ),
      tvDist (ν : Measure (Fin n → ℝ)) (μ : Measure (Fin n → ℝ)) < ε ∧
        ν ∉ negCorrelatedSetReal n := by
  by_cases hμ : μ ∈ negCorrelatedSetReal n
  · have hμ_nc := mem_negCorrelatedSetReal_iff.mp hμ
    rw [isNegCorrelated_iff] at hμ_nc
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    have h_int₀ : Integrable (fun x : Fin n → ℝ ↦ x i₀) (μ : Measure (Fin n → ℝ)) := hμ_nc.1 i₀
    have h_int₁ : Integrable (fun x : Fin n → ℝ ↦ x i₁) (μ : Measure (Fin n → ℝ)) := hμ_nc.1 i₁
    have h_int₀₁ : Integrable (fun x : Fin n → ℝ ↦ x i₀ * x i₁) (μ : Measure (Fin n → ℝ)) :=
      (hμ_nc.2 hi_ne).1
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have h2δ_lt : 2 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]
    let M : ℝ := (1 - δ) * (∫ x, x i₀ * x i₁ ∂(μ : Measure (Fin n → ℝ))) -
      (1 - δ) ^ 2 * ((∫ x, x i₀ ∂(μ : Measure (Fin n → ℝ))) *
        (∫ x, x i₁ ∂(μ : Measure (Fin n → ℝ))))
    let c : ℝ := max 1 ((|M| + 1) / δ)
    have hc_ge1 : 1 ≤ c := le_max_left _ _
    have hc_ge_M : (|M| + 1) / δ ≤ c := le_max_right _ _
    have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 - 1 / 2) = 1 :=
      ProbabilityMeasure.ofReal_add_ofReal_one_sub (by norm_num) (by norm_num)
    let η₁ : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac (fun _ ↦ -c), inferInstance⟩
    let η₂ : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac (fun _ ↦ c), inferInstance⟩
    let η : ProbabilityMeasure (Fin n → ℝ) := ProbabilityMeasure.convexComb hhalf η₁ η₂
    have hab : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      simpa [sub_sub_cancel] using
        ProbabilityMeasure.ofReal_add_ofReal_one_sub (t := 1 - δ) (by linarith) (by linarith)
    let ρ : ProbabilityMeasure (Fin n → ℝ) := ProbabilityMeasure.convexComb hab μ η
    refine ⟨ρ, ?_, ?_⟩
    · have hle := ProbabilityMeasure.tvDist_convexComb_left_le hab μ η
      rw [ENNReal.toReal_ofReal hδ_pos.le] at hle
      exact hle.trans_lt h2δ_lt
    · have h_dirac_int : ∀ (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ),
          Integrable f (Measure.dirac a) := fun a f ↦ integrable_dirac (by simp)
      have hη_int : ∀ (f : (Fin n → ℝ) → ℝ), Integrable f (η : Measure (Fin n → ℝ)) := fun f ↦ by
        change Integrable f (ProbabilityMeasure.convexComb hhalf η₁ η₂ : Measure (Fin n → ℝ))
        rw [ProbabilityMeasure.toMeasure_convexComb]
        exact ((h_dirac_int (fun _ ↦ -c) f).smul_measure ENNReal.ofReal_ne_top).add_measure
          ((h_dirac_int (fun _ ↦ c) f).smul_measure ENNReal.ofReal_ne_top)
      have hη₀ : ∫ x, x i₀ ∂(η : Measure (Fin n → ℝ)) = 0 := by
        change ∫ x, x i₀ ∂(ProbabilityMeasure.convexComb hhalf η₁ η₂ : Measure (Fin n → ℝ)) = 0
        rw [integral_convexComb hhalf η₁ η₂ (h_dirac_int _ _) (h_dirac_int _ _)]
        change ENNReal.toReal (ENNReal.ofReal (1 / 2)) * ∫ x, x i₀ ∂(Measure.dirac (fun _ ↦ -c)) +
            ENNReal.toReal (ENNReal.ofReal (1 - 1 / 2)) *
              ∫ x, x i₀ ∂(Measure.dirac (fun _ ↦ c)) = 0
        rw [integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        ring
      have hη₁ : ∫ x, x i₁ ∂(η : Measure (Fin n → ℝ)) = 0 := by
        change ∫ x, x i₁ ∂(ProbabilityMeasure.convexComb hhalf η₁ η₂ : Measure (Fin n → ℝ)) = 0
        rw [integral_convexComb hhalf η₁ η₂ (h_dirac_int _ _) (h_dirac_int _ _)]
        change ENNReal.toReal (ENNReal.ofReal (1 / 2)) * ∫ x, x i₁ ∂(Measure.dirac (fun _ ↦ -c)) +
            ENNReal.toReal (ENNReal.ofReal (1 - 1 / 2)) *
              ∫ x, x i₁ ∂(Measure.dirac (fun _ ↦ c)) = 0
        rw [integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        ring
      have hη₀₁ : ∫ x, x i₀ * x i₁ ∂(η : Measure (Fin n → ℝ)) = c ^ 2 := by
        change ∫ x, x i₀ * x i₁ ∂(ProbabilityMeasure.convexComb hhalf η₁ η₂ :
            Measure (Fin n → ℝ)) = c ^ 2
        rw [integral_convexComb hhalf η₁ η₂ (h_dirac_int _ _) (h_dirac_int _ _)]
        change ENNReal.toReal (ENNReal.ofReal (1 / 2)) *
              ∫ x, x i₀ * x i₁ ∂(Measure.dirac (fun _ ↦ -c)) +
            ENNReal.toReal (ENNReal.ofReal (1 - 1 / 2)) *
              ∫ x, x i₀ * x i₁ ∂(Measure.dirac (fun _ ↦ c)) = c ^ 2
        rw [integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        ring
      have hρ₀ : ∫ x, x i₀ ∂(ρ : Measure (Fin n → ℝ)) =
          (1 - δ) * ∫ x, x i₀ ∂(μ : Measure (Fin n → ℝ)) := by
        change ∫ x, x i₀ ∂(ProbabilityMeasure.convexComb hab μ η : Measure (Fin n → ℝ)) = _
        rw [integral_convexComb hab μ η h_int₀ (hη_int _), hη₀,
          ENNReal.toReal_ofReal (by linarith), mul_zero, add_zero]
      have hρ₁ : ∫ x, x i₁ ∂(ρ : Measure (Fin n → ℝ)) =
          (1 - δ) * ∫ x, x i₁ ∂(μ : Measure (Fin n → ℝ)) := by
        change ∫ x, x i₁ ∂(ProbabilityMeasure.convexComb hab μ η : Measure (Fin n → ℝ)) = _
        rw [integral_convexComb hab μ η h_int₁ (hη_int _), hη₁,
          ENNReal.toReal_ofReal (by linarith), mul_zero, add_zero]
      have hρ₀₁ : ∫ x, x i₀ * x i₁ ∂(ρ : Measure (Fin n → ℝ)) =
          (1 - δ) * (∫ x, x i₀ * x i₁ ∂(μ : Measure (Fin n → ℝ))) + δ * c ^ 2 := by
        change ∫ x, x i₀ * x i₁ ∂(ProbabilityMeasure.convexComb hab μ η : Measure (Fin n → ℝ)) = _
        rw [integral_convexComb hab μ η h_int₀₁ (hη_int _), hη₀₁,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hδ_pos.le]
      have hc_le_sq : c ≤ c ^ 2 := by nlinarith
      have hδc_ge : |M| + 1 ≤ δ * c := (div_le_iff₀ hδ_pos).mp hc_ge_M |>.trans_eq (mul_comm _ _)
      have h_pos : (∫ x, x i₀ ∂(ρ : Measure (Fin n → ℝ))) *
            (∫ x, x i₁ ∂(ρ : Measure (Fin n → ℝ))) <
          ∫ x, x i₀ * x i₁ ∂(ρ : Measure (Fin n → ℝ)) := by
        rw [hρ₀, hρ₁, hρ₀₁]
        have h_diff : (1 - δ) * (∫ x, x i₀ * x i₁ ∂(μ : Measure (Fin n → ℝ))) + δ * c ^ 2 -
            ((1 - δ) * ∫ x, x i₀ ∂(μ : Measure (Fin n → ℝ))) *
              ((1 - δ) * ∫ x, x i₁ ∂(μ : Measure (Fin n → ℝ))) = M + δ * c ^ 2 := by
          dsimp only [M]; ring
        have h_ge1 : 1 ≤ M + δ * c ^ 2 := by
          have hδc2 : |M| + 1 ≤ δ * c ^ 2 :=
            hδc_ge.trans (mul_le_mul_of_nonneg_left hc_le_sq hδ_pos.le)
          linarith [neg_abs_le M]
        linarith
      intro hρ
      rw [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff] at hρ
      exact absurd (hρ.2 hi_ne).2 (not_le.mpr h_pos)
  · exact ⟨μ, by simpa using hε, hμ⟩

/-- For `2 ≤ n`, the total variation interior of `negCorrelatedSetReal n` is empty. -/
theorem tvInterior_negCorrelatedSetReal_eq_empty {n : ℕ} (hn : 2 ≤ n) :
    @interior _ (ProbabilityMeasure.tvTopology (Fin n → ℝ)) (negCorrelatedSetReal n) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  rw [ProbabilityMeasure.mem_tvInterior_iff] at hμ
  obtain ⟨ε, hε_pos, hball⟩ := hμ
  obtain ⟨ν, hdist, hν_not⟩ := exists_not_negCorrelatedReal_tvDist_lt hn μ hε_pos
  rw [tvDist_comm] at hdist
  exact hν_not (hball ν hdist)

/-- For `2 ≤ n`, the weak interior of `negCorrelatedSetReal n` is empty. -/
theorem weakInterior_negCorrelatedSetReal_eq_empty {n : ℕ} (hn : 2 ≤ n) :
    interior (negCorrelatedSetReal n) = ∅ :=
  ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty
    (tvInterior_negCorrelatedSetReal_eq_empty hn)

/-- When `n ≤ 1`, a Borel probability measure on `Fin n → ℝ` lies in `negCorrelatedSetReal n`
if and only if every coordinate function is integrable. -/
theorem negCorrelatedSetReal_eq_integrable_of_le_one {n : ℕ} (hn : n ≤ 1) :
    negCorrelatedSetReal n =
      {μ : ProbabilityMeasure (Fin n → ℝ) |
        ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ x i) (μ : Measure (Fin n → ℝ))} := by
  ext μ
  simp only [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i j hij ↦ (hij (Fin.ext (by omega))).elim⟩⟩

/-- For `2 ≤ n`, every total variation ball around any Borel probability measure `μ` on
`Fin n → ℝ` contains a probability measure `ν` that is not negatively associated. -/
theorem exists_not_negAssociatedReal_tvDist_lt {n : ℕ} (hn : 2 ≤ n)
    (μ : ProbabilityMeasure (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (Fin n → ℝ),
      tvDist (ν : Measure (Fin n → ℝ)) (μ : Measure (Fin n → ℝ)) < ε ∧
        ν ∉ negAssociatedSetReal n := by
  classical
  let δ : ℝ := min (ε / 4) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 8 := min_le_right _ _
  have h2δ_lt : 2 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 8)]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h_tail : ∀ i : Fin n, ∃ K : ℕ,
      (μ : Measure (Fin n → ℝ)).real {x : Fin n → ℝ | (K : ℝ) ≤ x i} ≤ δ := by
    intro i
    let E : ℕ → Set (Fin n → ℝ) := fun k ↦ {x | (k : ℝ) ≤ x i}
    have hE_anti : Antitone E := fun k m hkm x hx ↦
      le_trans (Nat.cast_le.mpr hkm) (Set.mem_ofPred_eq.mp hx)
    have hE_null : ∀ k, NullMeasurableSet (E k) (μ : Measure (Fin n → ℝ)) := fun k ↦
      (measurableSet_le measurable_const (measurable_pi_apply i)).nullMeasurableSet
    have hE_iInter : (⋂ k : ℕ, E k) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E]
      refine ⟨Nat.floor (max (x i) 0) + 1, ?_⟩
      have hgt : x i < (Nat.floor (max (x i) 0) + 1 : ℕ) := by
        have := Nat.lt_floor_add_one (max (x i) 0)
        push_cast
        linarith [le_max_left (x i) 0]
      exact not_le.mpr hgt
    have h_lim := tendsto_measure_iInter_atTop hE_null hE_anti
      ⟨0, measure_ne_top (μ : Measure (Fin n → ℝ)) (E 0)⟩
    rw [hE_iInter, measure_empty] at h_lim
    have h_real : Tendsto (fun k : ℕ ↦ (μ : Measure (Fin n → ℝ)).real (E k)) atTop (𝓝 0) := by
      have h_comp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_lim
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using h_comp
    exact (h_real.eventually (Iic_mem_nhds hδ_pos)).exists
  obtain ⟨K₀, hK₀⟩ := h_tail i₀
  obtain ⟨K₁, hK₁⟩ := h_tail i₁
  let R : ℝ := ((max K₀ K₁ : ℕ) : ℝ)
  have hR₀ : (μ : Measure (Fin n → ℝ)).real {x : Fin n → ℝ | R ≤ x i₀} ≤ δ := by
    refine (measureReal_mono ?_).trans hK₀
    intro x hx
    exact (Nat.cast_le (α := ℝ).mpr (le_max_left K₀ K₁)).trans (Set.mem_ofPred_eq.mp hx)
  have hR₁ : (μ : Measure (Fin n → ℝ)).real {x : Fin n → ℝ | R ≤ x i₁} ≤ δ := by
    refine (measureReal_mono ?_).trans hK₁
    intro x hx
    exact (Nat.cast_le (α := ℝ).mpr (le_max_right K₀ K₁)).trans (Set.mem_ofPred_eq.mp hx)
  let pt : Fin n → ℝ := fun _ ↦ R
  have hab : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
    simpa [sub_sub_cancel] using
      ProbabilityMeasure.ofReal_add_ofReal_one_sub (t := 1 - δ) (by linarith) (by linarith)
  let diracPt : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac pt, inferInstance⟩
  let ν : ProbabilityMeasure (Fin n → ℝ) :=
    ProbabilityMeasure.convexComb hab μ diracPt
  refine ⟨ν, ?_, ?_⟩
  · have hle := ProbabilityMeasure.tvDist_convexComb_left_le hab μ diracPt
    rw [ENNReal.toReal_ofReal hδ_pos.le] at hle
    exact hle.trans_lt h2δ_lt
  · intro hNA
    rw [mem_negAssociatedSetReal_iff, isNegAssociated_iff] at hNA
    let I : Finset (Fin n) := {i₀}
    let J : Finset (Fin n) := {i₁}
    have hIJ : Disjoint I J := Finset.disjoint_singleton.mpr hi_ne
    let ui₀ : I := ⟨i₀, Finset.mem_singleton_self i₀⟩
    let vj₁ : J := ⟨i₁, Finset.mem_singleton_self i₁⟩
    let f : ((i : I) → ℝ) → ℝ := fun u ↦ if R ≤ u ui₀ then 1 else 0
    let g : ((j : J) → ℝ) → ℝ := fun v ↦ if R ≤ v vj₁ then 1 else 0
    have hf_mono : Monotone f := fun u₁ u₂ hu ↦ by
      dsimp only [f]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (hu ui₀)) h2
      · exact zero_le_one
      · exact le_rfl
    have hg_mono : Monotone g := fun v₁ v₂ hv ↦ by
      dsimp only [g]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (hv vj₁)) h2
      · exact zero_le_one
      · exact le_rfl
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply ui₀))
        measurable_const measurable_const
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply vj₁))
        measurable_const measurable_const
    let A : Set (Fin n → ℝ) := {x | R ≤ x i₀}
    let B : Set (Fin n → ℝ) := {x | R ≤ x i₁}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const (measurable_pi_apply i₀)
    have hB_meas : MeasurableSet B := measurableSet_le measurable_const (measurable_pi_apply i₁)
    let F : (Fin n → ℝ) → ℝ := fun x ↦ f (fun i ↦ x i.1)
    let Gfn : (Fin n → ℝ) → ℝ := fun x ↦ g (fun j ↦ x j.1)
    have hF_ind : F = A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ A
      · have hx' : R ≤ x i₀ := hx
        simp [F, f, ui₀, hx, hx']
      · have hx' : ¬ R ≤ x i₀ := hx
        simp [F, f, ui₀, hx, hx']
    have hG_ind : Gfn = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ B
      · have hx' : R ≤ x i₁ := hx
        simp [Gfn, g, vj₁, hx, hx']
      · have hx' : ¬ R ≤ x i₁ := hx
        simp [Gfn, g, vj₁, hx, hx']
    have hFG_ind : (fun x ↦ F x * Gfn x) = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      have h1 := congr_fun hF_ind x
      have h2 := congr_fun hG_ind x
      rw [h1, h2]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    have hF_meas : Measurable F :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i₀))
        measurable_const measurable_const
    have hG_meas : Measurable Gfn :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i₁))
        measurable_const measurable_const
    have hF_memLp : MemLp F 2 (ν : Measure (Fin n → ℝ)) :=
      memLp_two_of_abs_le_one hF_meas fun x ↦ by dsimp only [F, f]; split_ifs <;> norm_num
    have hG_memLp : MemLp Gfn 2 (ν : Measure (Fin n → ℝ)) :=
      memLp_two_of_abs_le_one hG_meas fun x ↦ by dsimp only [Gfn, g]; split_ifs <;> norm_num
    have hcov_le : cov[F, Gfn; (ν : Measure (Fin n → ℝ))] ≤ 0 :=
      hNA hIJ hf_mono hg_mono hf_meas hg_meas hF_memLp hG_memLp
    rw [covariance_eq_sub hF_memLp hG_memLp] at hcov_le
    change ∫ x, F x * Gfn x ∂(ν : Measure (Fin n → ℝ)) -
        (∫ x, F x ∂(ν : Measure (Fin n → ℝ))) *
          (∫ x, Gfn x ∂(ν : Measure (Fin n → ℝ))) ≤ 0 at hcov_le
    rw [hFG_ind, hF_ind, hG_ind] at hcov_le
    change ∫ x, (A ∩ B).indicator 1 x ∂(ν : Measure (Fin n → ℝ)) -
        (∫ x, A.indicator 1 x ∂(ν : Measure (Fin n → ℝ))) *
          (∫ x, B.indicator 1 x ∂(ν : Measure (Fin n → ℝ))) ≤ 0 at hcov_le
    rw [integral_indicator_one hA_meas, integral_indicator_one hB_meas,
      integral_indicator_one (hA_meas.inter hB_meas)] at hcov_le
    have hν_real : ∀ (S : Set (Fin n → ℝ)),
        (ν : Measure (Fin n → ℝ)).real S =
          (1 - δ) * (μ : Measure (Fin n → ℝ)).real S +
            δ * (diracPt : Measure (Fin n → ℝ)).real S := fun S ↦ by
      change (ProbabilityMeasure.convexComb hab μ diracPt : Measure (Fin n → ℝ)).real S = _
      rw [ProbabilityMeasure.toMeasure_convexComb,
        measureReal_add_apply (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
      simp only [measureReal_def, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ),
        ENNReal.toReal_ofReal hδ_pos.le]
    have h_dirac_A : (diracPt : Measure (Fin n → ℝ)).real A = 1 := by
      change (Measure.dirac pt).real A = 1
      simp [measureReal_def, Measure.dirac_apply' _ hA_meas, A, pt]
    have h_dirac_B : (diracPt : Measure (Fin n → ℝ)).real B = 1 := by
      change (Measure.dirac pt).real B = 1
      simp [measureReal_def, Measure.dirac_apply' _ hB_meas, B, pt]
    have h_dirac_AB : (diracPt : Measure (Fin n → ℝ)).real (A ∩ B) = 1 := by
      change (Measure.dirac pt).real (A ∩ B) = 1
      simp [measureReal_def, Measure.dirac_apply' _ (hA_meas.inter hB_meas), A, B, pt]
    have hνA : (ν : Measure (Fin n → ℝ)).real A ≤ 2 * δ := by
      rw [hν_real A, h_dirac_A]
      nlinarith [measureReal_nonneg (μ := (μ : Measure (Fin n → ℝ))) (s := A)]
    have hνB : (ν : Measure (Fin n → ℝ)).real B ≤ 2 * δ := by
      rw [hν_real B, h_dirac_B]
      nlinarith [measureReal_nonneg (μ := (μ : Measure (Fin n → ℝ))) (s := B)]
    have hνAB : δ ≤ (ν : Measure (Fin n → ℝ)).real (A ∩ B) := by
      rw [hν_real (A ∩ B), h_dirac_AB]
      have h1 : 0 ≤ (1 - δ) * (μ : Measure (Fin n → ℝ)).real (A ∩ B) :=
        mul_nonneg (by linarith) measureReal_nonneg
      linarith
    have hprod : (ν : Measure (Fin n → ℝ)).real A * (ν : Measure (Fin n → ℝ)).real B ≤
        (2 * δ) * (2 * δ) :=
      mul_le_mul hνA hνB measureReal_nonneg (by positivity)
    have h_pos : 0 < δ - (2 * δ) * (2 * δ) := by
      have : δ - (2 * δ) * (2 * δ) = δ * (1 - 4 * δ) := by ring
      rw [this]; exact mul_pos hδ_pos (by linarith)
    linarith

/-- For `2 ≤ n`, the total variation interior of `negAssociatedSetReal n` is empty. -/
theorem tvInterior_negAssociatedSetReal_eq_empty {n : ℕ} (hn : 2 ≤ n) :
    @interior _ (ProbabilityMeasure.tvTopology (Fin n → ℝ)) (negAssociatedSetReal n) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  rw [ProbabilityMeasure.mem_tvInterior_iff] at hμ
  obtain ⟨ε, hε_pos, hball⟩ := hμ
  obtain ⟨ν, hdist, hν_not⟩ := exists_not_negAssociatedReal_tvDist_lt hn μ hε_pos
  rw [tvDist_comm] at hdist
  exact hν_not (hball ν hdist)

end RealEmptyInterior

/-! ### 4. Nonempty total variation interior on bounding-box cornered subsets -/

section TVInteriorBoundingBox

/-- Every negatively associated probability measure on a bounding-box cornered subset `X ⊆ ℝ^n`
is negatively correlated. -/
theorem negAssociatedSet_subset_negCorrelatedSet_of_boundingBoxCornered {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsBoundingBoxCornered X) :
    negAssociatedSet X ⊆ negCorrelatedSet X := by
  intro μ hμ
  obtain ⟨a, b, hab_box, _⟩ := isBoundingBoxCornered_iff.mp hX
  rw [mem_negCorrelatedSet_iff]
  refine IsNegAssociated.isNegCorrelated_of_memLp (mem_negAssociatedSet_iff.mp hμ) fun i ↦ ?_
  let C : ℝ := max |a i| |b i|
  refine MemLp.of_bound ((continuous_apply i).comp continuous_subtype_val).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hax := (hab_box x.1 x.2 i).1
  have hxb := (hab_box x.1 x.2 i).2
  exact ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|],
    by linarith [le_abs_self (b i), le_max_right |a i| |b i|]⟩

/-- For any bounding-box cornered subset `X ⊆ Fin n → ℝ`, `negAssociatedSet X` has nonempty
interior in the total variation topology. -/
theorem tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsBoundingBoxCornered X) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥X) (negAssociatedSet X)).Nonempty := by
  obtain ⟨μ, ε, hε_pos, h_unif⟩ := exists_uniform_negAssociated_on_boundingBoxCornered hX
  obtain ⟨a, b, hab_box, hcorners⟩ := isBoundingBoxCornered_iff.mp hX
  have ha_mem : a ∈ X := by simpa using hcorners (fun _ ↦ false)
  have hb_mem : b ∈ X := by simpa using hcorners (fun _ ↦ true)
  refine ⟨μ, ProbabilityMeasure.mem_tvInterior_iff.mpr ⟨ε / 6, by positivity, fun ν hdist ↦ ?_⟩⟩
  rw [tvDist_comm] at hdist
  rw [mem_negAssociatedSet_iff, isNegAssociated_iff]
  intro I J hIJ f g hf hg hfm hgm hf2 hg2
  let F : ↥X → ℝ := fun x ↦ f (fun i ↦ x.1 i.1)
  let Gfn : ↥X → ℝ := fun x ↦ g (fun j ↦ x.1 j.1)
  have h_bounds : ∀ {S : Finset (Fin n)} {h : ((s : S) → ℝ) → ℝ}, Monotone h →
      let H : ↥X → ℝ := fun x ↦ h (fun s ↦ x.1 s.1)
      let m := sInf (Set.range H)
      let M := sSup (Set.range H)
      m = h (fun s ↦ a s.1) ∧ M = h (fun s ↦ b s.1) ∧
        (∀ x : ↥X, m ≤ H x ∧ H x ≤ M) ∧ 0 ≤ M - m := by
    intro S h hh H m M
    have hmin : IsLeast (Set.range H) (h (fun s ↦ a s.1)) :=
      ⟨⟨⟨a, ha_mem⟩, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hh fun s ↦ (hab_box x.1 x.2 s.1).1⟩
    have hmax : IsGreatest (Set.range H) (h (fun s ↦ b s.1)) :=
      ⟨⟨⟨b, hb_mem⟩, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hh fun s ↦ (hab_box x.1 x.2 s.1).2⟩
    have hm : m = h (fun s ↦ a s.1) := hmin.csInf_eq
    have hM : M = h (fun s ↦ b s.1) := hmax.csSup_eq
    refine ⟨hm, hM, fun x ↦ ⟨hm ▸ hh fun s ↦ (hab_box x.1 x.2 s.1).1,
      hM ▸ hh fun s ↦ (hab_box x.1 x.2 s.1).2⟩, ?_⟩
    have hxa := hh fun s : S ↦ (hab_box a ha_mem s.1).2
    linarith
  obtain ⟨_, _, hF_bd, hVF_nn⟩ := h_bounds hf
  obtain ⟨_, _, hG_bd, hVG_nn⟩ := h_bounds hg
  let mF := sInf (Set.range F)
  let MF := sSup (Set.range F)
  let VF := MF - mF
  let mG := sInf (Set.range Gfn)
  let MG := sSup (Set.range Gfn)
  let VG := MG - mG
  by_cases hVF0 : VF = 0
  · have hF_const : F = fun _ ↦ mF := by
      ext x
      have h1 := (hF_bd x).1
      have h2 := (hF_bd x).2
      have h3 : MF = mF := by dsimp only [VF] at hVF0; linarith
      linarith
    change cov[F, Gfn; (ν : Measure ↥X)] ≤ 0
    rw [hF_const, covariance_const_left]
  · by_cases hVG0 : VG = 0
    · have hG_const : Gfn = fun _ ↦ mG := by
        ext x
        have h1 := (hG_bd x).1
        have h2 := (hG_bd x).2
        have h3 : MG = mG := by dsimp only [VG] at hVG0; linarith
        linarith
      change cov[F, Gfn; (ν : Measure ↥X)] ≤ 0
      rw [hG_const, covariance_const_right]
    · have hVF_pos : 0 < VF := lt_of_le_of_ne hVF_nn (Ne.symm hVF0)
      have hVG_pos : 0 < VG := lt_of_le_of_ne hVG_nn (Ne.symm hVG0)
      let F_norm : ↥X → ℝ := fun x ↦ (F x - mF) / VF
      let G_norm : ↥X → ℝ := fun x ↦ (Gfn x - mG) / VG
      have hF_meas : Measurable F := hfm.comp
        (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply i.1).comp continuous_subtype_val.measurable)
      have hG_meas : Measurable Gfn := hgm.comp
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply j.1).comp continuous_subtype_val.measurable)
      have hF_norm_meas : Measurable F_norm := (hF_meas.sub measurable_const).div_const VF
      have hG_norm_meas : Measurable G_norm := (hG_meas.sub measurable_const).div_const VG
      have hF_norm_bd : ∀ x, |F_norm x| ≤ 1 := fun x ↦ by
        rw [abs_le]
        have hx1 := (hF_bd x).1
        have hx2 := (hF_bd x).2
        have h0 : 0 ≤ F_norm x := div_nonneg (by linarith) hVF_pos.le
        have h1 : F_norm x ≤ 1 := (div_le_one hVF_pos).mpr (by dsimp only [VF]; linarith)
        exact ⟨by linarith, h1⟩
      have hG_norm_bd : ∀ x, |G_norm x| ≤ 1 := fun x ↦ by
        rw [abs_le]
        have hx1 := (hG_bd x).1
        have hx2 := (hG_bd x).2
        have h0 : 0 ≤ G_norm x := div_nonneg (by linarith) hVG_pos.le
        have h1 : G_norm x ≤ 1 := (div_le_one hVG_pos).mpr (by dsimp only [VG]; linarith)
        exact ⟨by linarith, h1⟩
      have hF_int_μ : Integrable F (μ : Measure ↥X) :=
        (MemLp.of_bound hF_meas.aestronglyMeasurable (max |mF| |MF|)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hF_bd x).1, neg_abs_le mF, le_max_left |mF| |MF|],
              by linarith [(hF_bd x).2, le_abs_self MF, le_max_right |mF| |MF|]⟩)).integrable
          one_le_two
      have hG_int_μ : Integrable Gfn (μ : Measure ↥X) :=
        (MemLp.of_bound hG_meas.aestronglyMeasurable (max |mG| |MG|)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hG_bd x).1, neg_abs_le mG, le_max_left |mG| |MG|],
              by linarith [(hG_bd x).2, le_abs_self MG, le_max_right |mG| |MG|]⟩)).integrable
          one_le_two
      have hF_int_ν : Integrable F (ν : Measure ↥X) := hf2.integrable one_le_two
      have hG_int_ν : Integrable Gfn (ν : Measure ↥X) := hg2.integrable one_le_two
      have h_cov_norm_eq : ∀ (ρ : ProbabilityMeasure ↥X),
          Integrable F (ρ : Measure ↥X) → Integrable Gfn (ρ : Measure ↥X) →
          cov[F_norm, G_norm; (ρ : Measure ↥X)] = cov[F, Gfn; (ρ : Measure ↥X)] / (VF * VG) := by
        intro ρ hFρ hGρ
        dsimp only [F_norm, G_norm]
        rw [covariance_fun_div_left, covariance_fun_div_right]
        simp_rw [sub_eq_add_neg]
        rw [covariance_add_const_left hFρ (-mF), covariance_add_const_right hGρ (-mG)]
        rw [div_div, mul_comm VG VF]
      have h_tv := abs_covariance_sub_covariance_le_three_mul_tvDist
        (μ := (ν : Measure ↥X)) (ν := (μ : Measure ↥X)) hF_norm_meas hG_norm_meas
        hF_norm_bd hG_norm_bd
      have h_μ_norm : cov[F_norm, G_norm; (μ : Measure ↥X)] ≤ -ε := by
        rw [h_cov_norm_eq μ hF_int_μ hG_int_μ]
        have h_base := h_unif hIJ hf hg hfm hgm
        have h_base' : cov[F, Gfn; (μ : Measure ↥X)] ≤ -ε * (VF * VG) := by
          change cov[F, Gfn; (μ : Measure ↥X)] ≤ -ε * VF * VG at h_base
          linarith
        exact (div_le_iff₀ (mul_pos hVF_pos hVG_pos)).mpr (by linarith)
      have h_ν_norm_neg : cov[F_norm, G_norm; (ν : Measure ↥X)] < 0 := by
        have h_upper : cov[F_norm, G_norm; (ν : Measure ↥X)] ≤
            cov[F_norm, G_norm; (μ : Measure ↥X)] + 3 * tvDist (ν : Measure ↥X) (μ : Measure ↥X) :=
          by linarith [(abs_le.mp h_tv).2]
        linarith
      have h_ν_eq : cov[F, Gfn; (ν : Measure ↥X)] =
          (VF * VG) * cov[F_norm, G_norm; (ν : Measure ↥X)] := by
        rw [h_cov_norm_eq ν hF_int_ν hG_int_ν]
        field_simp
      change cov[F, Gfn; (ν : Measure ↥X)] ≤ 0
      rw [h_ν_eq]
      exact (mul_neg_of_pos_of_neg (mul_pos hVF_pos hVG_pos) h_ν_norm_neg).le

/-- On every nonempty closed box `Set.Icc a b` (`a ≤ b`) in `Fin n → ℝ`, `negAssociatedSet` has
nonempty total variation interior. -/
theorem tvInterior_negAssociatedSet_Icc_nonempty {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥(Set.Icc a b))
      (negAssociatedSet (Set.Icc a b))).Nonempty :=
  tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered (isBoundingBoxCornered_Icc hab)

/-- On every Cartesian product `Set.univ.pi K` of nonempty compact subsets `K i ⊆ ℝ`,
`negAssociatedSet` has nonempty total variation interior. -/
theorem tvInterior_negAssociatedSet_pi_nonempty {n : ℕ} {K : Fin n → Set ℝ}
    (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥(Set.univ.pi K))
      (negAssociatedSet (Set.univ.pi K))).Nonempty :=
  tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered
    (isBoundingBoxCornered_pi_of_isCompact hK hne)

/-- On the Euclidean Boolean cube `booleanCubeSet n`, `negAssociatedSet` has nonempty total
variation interior. -/
theorem tvInterior_negAssociatedSet_booleanCubeSet_nonempty (n : ℕ) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥(booleanCubeSet n))
      (negAssociatedSet (booleanCubeSet n))).Nonempty :=
  tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered
    (isBoundingBoxCornered_booleanCubeSet n)

/-- On any bounding-box cornered subset `X ⊆ Fin n → ℝ`, `negCorrelatedSet X` has nonempty interior
in the total variation topology. -/
theorem tvInterior_negCorrelatedSet_nonempty_of_boundingBoxCornered {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsBoundingBoxCornered X) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥X) (negCorrelatedSet X)).Nonempty :=
  (tvInterior_negAssociatedSet_nonempty_of_boundingBoxCornered hX).mono
    (@interior_mono _ (ProbabilityMeasure.tvTopology ↥X) _ _
      (negAssociatedSet_subset_negCorrelatedSet_of_boundingBoxCornered hX))

/-- On any compact subset `X ⊆ Fin n → ℝ` admitting a strictly negatively correlated probability
measure, `negCorrelatedSet X` has nonempty interior in the total variation topology. -/
theorem tvInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (hne : (strictlyNegCorrelatedSet X).Nonempty) :
    (@interior _ (ProbabilityMeasure.tvTopology ↥X) (negCorrelatedSet X)).Nonempty :=
  (weakInterior_negCorrelatedSet_nonempty_of_isCompact_of_exists_strictly hX hne).mono
    (ProbabilityMeasure.weakInterior_subset_tvInterior (negCorrelatedSet X))

end TVInteriorBoundingBox

/-! ### 5. Sharpness counterexample on a compact two-point diagonal -/

section Sharpness

/-- There exists a nonempty compact subset `X ⊆ Fin 2 → ℝ` (namely the two-point diagonal
`{(0, 0), (1, 1)}`) for which both `negCorrelatedSet X` and `negAssociatedSet X` have empty weak
and total variation interiors. -/
theorem exists_isCompact_nonempty_empty_interiors :
    ∃ X : Set (Fin 2 → ℝ), IsCompact X ∧ X.Nonempty ∧
      interior (negCorrelatedSet X) = ∅ ∧
      @interior _ (ProbabilityMeasure.tvTopology ↥X) (negCorrelatedSet X) = ∅ ∧
      interior (negAssociatedSet X) = ∅ ∧
      @interior _ (ProbabilityMeasure.tvTopology ↥X) (negAssociatedSet X) = ∅ := by
  classical
  let p₀ : Fin 2 → ℝ := fun _ ↦ 0
  let p₁ : Fin 2 → ℝ := fun _ ↦ 1
  let X : Set (Fin 2 → ℝ) := {p₀, p₁}
  have hX_compact : IsCompact X := (Set.toFinite X).isCompact
  have hX_ne : X.Nonempty := ⟨p₀, Or.inl rfl⟩
  let q₀ : ↥X := ⟨p₀, Or.inl rfl⟩
  let q₁ : ↥X := ⟨p₁, Or.inr rfl⟩
  have hq_ne : q₀ ≠ q₁ := by
    intro h
    have h0 : p₀ 0 = p₁ 0 := congr_fun (congrArg Subtype.val h) 0
    simp [p₀, p₁] at h0
  have h_tv_nc : @interior _ (ProbabilityMeasure.tvTopology ↥X) (negCorrelatedSet X) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
    rw [ProbabilityMeasure.mem_tvInterior_iff] at hμ
    obtain ⟨ε, hε_pos, hball⟩ := hμ
    have h_univ : ({q₀, q₁} : Set ↥X) = Set.univ := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases x.2 with hx | hx
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hx)
    have h_sum1 : (μ : Measure ↥X).real {q₀} + (μ : Measure ↥X).real {q₁} = 1 := by
      have h_disj : Disjoint ({q₀} : Set ↥X) {q₁} := Set.disjoint_singleton.mpr hq_ne
      rw [← measureReal_union h_disj (measurableSet_singleton q₁), Set.singleton_union, h_univ,
        probReal_univ]
    have h_cov_eq : ∀ ρ : ProbabilityMeasure ↥X,
        cov[fun x : ↥X ↦ x.1 0, fun x : ↥X ↦ x.1 1; (ρ : Measure ↥X)] =
          (ρ : Measure ↥X).real {q₁} * (1 - (ρ : Measure ↥X).real {q₁}) := by
      intro ρ
      have h_coord : ∀ k : Fin 2,
          (fun x : ↥X ↦ x.1 k) = ({q₁} : Set ↥X).indicator (fun _ ↦ 1) := by
        intro k; ext x; rcases x.2 with hx | hx
        · have hx' : x ≠ q₁ := fun h ↦ hq_ne ((Subtype.ext hx).symm.trans h)
          simp [hx, hx', p₀]
        · have hx' : x = q₁ := Subtype.ext hx
          rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hx')]
          have hval : x.1 = p₁ := hx
          simp [hval, p₁]
      have h_prod : (fun x : ↥X ↦ x.1 0 * x.1 1) =
          ({q₁} : Set ↥X).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        have h0 := congr_fun (h_coord 0) x
        have h1 := congr_fun (h_coord 1) x
        rw [h0, h1]
        by_cases hx : x ∈ ({q₁} : Set ↥X) <;> simp [hx]
      have h2 : ∀ k : Fin 2, MemLp (fun x : ↥X ↦ x.1 k) 2 (ρ : Measure ↥X) := fun k ↦
        memLp_two_of_abs_le_one ((continuous_apply k).comp continuous_subtype_val).measurable
          fun x ↦ by
            rcases x.2 with hx | hx
            · simp [hx, p₀]
            · have hx1 : x.1 = p₁ := hx
              simp [hx1, p₁]
      rw [covariance_eq_sub (h2 0) (h2 1)]
      have h_mul_eq : (fun x : ↥X ↦ (fun y : ↥X ↦ y.1 0) x * (fun y : ↥X ↦ y.1 1) x) =
          ({q₁} : Set ↥X).indicator (fun _ ↦ (1 : ℝ)) := h_prod
      have h_c0 : (fun x : ↥X ↦ x.1 0) = ({q₁} : Set ↥X).indicator (fun _ ↦ (1 : ℝ)) :=
        h_coord 0
      have h_c1 : (fun x : ↥X ↦ x.1 1) = ({q₁} : Set ↥X).indicator (fun _ ↦ (1 : ℝ)) :=
        h_coord 1
      change ∫ x, (fun y : ↥X ↦ y.1 0) x * (fun y : ↥X ↦ y.1 1) x ∂(ρ : Measure ↥X) -
          (∫ x, x.1 0 ∂(ρ : Measure ↥X)) * (∫ x, x.1 1 ∂(ρ : Measure ↥X)) = _
      rw [h_mul_eq, h_c0, h_c1]
      change ∫ x, ({q₁} : Set ↥X).indicator 1 x ∂(ρ : Measure ↥X) -
          (∫ x, ({q₁} : Set ↥X).indicator 1 x ∂(ρ : Measure ↥X)) *
            (∫ x, ({q₁} : Set ↥X).indicator 1 x ∂(ρ : Measure ↥X)) = _
      rw [integral_indicator_one (measurableSet_singleton q₁)]
      ring
    have hμ_nc : μ ∈ negCorrelatedSet X := by
      refine hball μ ?_
      simpa using hε_pos
    have hμ_cov_le : cov[fun x : ↥X ↦ x.1 0, fun x : ↥X ↦ x.1 1; (μ : Measure ↥X)] ≤ 0 := by
      rw [mem_negCorrelatedSet_iff, isNegCorrelated_iff] at hμ_nc
      have h01 := hμ_nc.2 (by decide : (0 : Fin 2) ≠ 1)
      have h2 : ∀ k : Fin 2, MemLp (fun x : ↥X ↦ x.1 k) 2 (μ : Measure ↥X) := fun k ↦
        memLp_two_of_abs_le_one ((continuous_apply k).comp continuous_subtype_val).measurable
          fun x ↦ by
            rcases x.2 with hx | hx
            · simp [hx, p₀]
            · have hx1 : x.1 = p₁ := hx
              simp [hx1, p₁]
      rw [covariance_eq_sub (h2 0) (h2 1)]
      exact sub_nonpos.mpr h01.2
    rw [h_cov_eq μ] at hμ_cov_le
    have hμ_q1_01 : (μ : Measure ↥X).real {q₁} = 0 ∨ (μ : Measure ↥X).real {q₁} = 1 := by
      have hnn : 0 ≤ (μ : Measure ↥X).real {q₁} := measureReal_nonneg
      have hle1 : (μ : Measure ↥X).real {q₁} ≤ 1 := by
        linarith [measureReal_nonneg (μ := (μ : Measure ↥X)) (s := {q₀})]
      have h_prod_nonpos : (μ : Measure ↥X).real {q₁} * (1 - (μ : Measure ↥X).real {q₁}) ≤ 0 :=
        hμ_cov_le
      have h_prod_nonneg : 0 ≤ (μ : Measure ↥X).real {q₁} * (1 - (μ : Measure ↥X).real {q₁}) :=
        mul_nonneg hnn (by linarith)
      have h_eq0 : (μ : Measure ↥X).real {q₁} * (1 - (μ : Measure ↥X).real {q₁}) = 0 :=
        le_antisymm h_prod_nonpos h_prod_nonneg
      rcases mul_eq_zero.mp h_eq0 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have h2δ_lt : 2 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]
    have hab : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      simpa [sub_sub_cancel] using
        ProbabilityMeasure.ofReal_add_ofReal_one_sub (t := 1 - δ) (by linarith) (by linarith)
    let q : ↥X := if (μ : Measure ↥X).real {q₁} = 0 then q₁ else q₀
    let diracQ : ProbabilityMeasure ↥X := ⟨Measure.dirac q, inferInstance⟩
    let ν : ProbabilityMeasure ↥X := ProbabilityMeasure.convexComb hab μ diracQ
    have hdist : tvDist (μ : Measure ↥X) (ν : Measure ↥X) < ε := by
      rw [tvDist_comm]
      have hle := ProbabilityMeasure.tvDist_convexComb_left_le hab μ diracQ
      rw [ENNReal.toReal_ofReal hδ_pos.le] at hle
      exact hle.trans_lt h2δ_lt
    have hν_real : (ν : Measure ↥X).real {q₁} =
        (1 - δ) * (μ : Measure ↥X).real {q₁} + δ * (diracQ : Measure ↥X).real {q₁} := by
      change (ProbabilityMeasure.convexComb hab μ diracQ : Measure ↥X).real {q₁} = _
      rw [ProbabilityMeasure.toMeasure_convexComb,
        measureReal_add_apply (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
      simp only [measureReal_def, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ),
        ENNReal.toReal_ofReal hδ_pos.le]
    have hν_val : (ν : Measure ↥X).real {q₁} = δ ∨ (ν : Measure ↥X).real {q₁} = 1 - δ := by
      rcases hμ_q1_01 with h0 | h1
      · left
        have hq_eq : q = q₁ := by simp [q, h0]
        rw [hν_real, h0, mul_zero, zero_add]
        change δ * (Measure.dirac q).real {q₁} = δ
        rw [hq_eq]
        simp [measureReal_def]
      · right
        have hq_eq : q = q₀ := by simp [q, h1]
        rw [hν_real, h1, mul_one]
        change (1 - δ) + δ * (Measure.dirac q).real {q₁} = 1 - δ
        rw [hq_eq]
        simp [measureReal_def, hq_ne.symm]
    have hν_cov_pos : 0 < cov[fun x : ↥X ↦ x.1 0, fun x : ↥X ↦ x.1 1; (ν : Measure ↥X)] := by
      rw [h_cov_eq ν]
      rcases hν_val with hδ | h1δ
      · rw [hδ]; exact mul_pos hδ_pos (by linarith)
      · rw [h1δ, show 1 - (1 - δ) = δ by ring]; exact mul_pos (by linarith) hδ_pos
    have hν_nc := hball ν hdist
    rw [mem_negCorrelatedSet_iff, isNegCorrelated_iff] at hν_nc
    have h2 : ∀ k : Fin 2, MemLp (fun x : ↥X ↦ x.1 k) 2 (ν : Measure ↥X) := fun k ↦
      memLp_two_of_abs_le_one ((continuous_apply k).comp continuous_subtype_val).measurable
        fun x ↦ by
          rcases x.2 with hx | hx
          · simp [hx, p₀]
          · have hx1 : x.1 = p₁ := hx
            simp [hx1, p₁]
    rw [covariance_eq_sub (h2 0) (h2 1)] at hν_cov_pos
    change 0 < ∫ x, (fun y : ↥X ↦ y.1 0) x * (fun y : ↥X ↦ y.1 1) x ∂(ν : Measure ↥X) -
        (∫ x, x.1 0 ∂(ν : Measure ↥X)) * (∫ x, x.1 1 ∂(ν : Measure ↥X)) at hν_cov_pos
    linarith [(hν_nc.2 (by decide : (0 : Fin 2) ≠ 1)).2]
  have h_wk_nc : interior (negCorrelatedSet X) = ∅ :=
    ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty h_tv_nc
  have h_sub : negAssociatedSet X ⊆ negCorrelatedSet X :=
    negAssociatedSet_subset_negCorrelatedSet_of_isCompact hX_compact
  have h_tv_na : @interior _ (ProbabilityMeasure.tvTopology ↥X) (negAssociatedSet X) = ∅ :=
    Set.eq_empty_of_subset (@interior_mono _ (ProbabilityMeasure.tvTopology ↥X) _ _ h_sub) h_tv_nc
  have h_wk_na : interior (negAssociatedSet X) = ∅ :=
    ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty h_tv_na
  exact ⟨X, hX_compact, hX_ne, h_wk_nc, h_tv_nc, h_wk_na, h_tv_na⟩

end Sharpness

end Papers.arxiv_2304_09737
