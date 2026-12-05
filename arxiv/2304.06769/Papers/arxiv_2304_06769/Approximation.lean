module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.Clustering
public import Papers.arxiv_2304_06769.Containment

/-!
# Multi-Battery Hausdorff Upper Bound, Convex Program, and Disaggregation

This module formalizes Sections IV-B and IV-C (`Approximation.tex`) of `arXiv:2304.06769v1`
using `Metric.directedHausdorffDist` and
`Metric.hausdorffDist`:

1. **Section IV-B (`\label{sec:approx_haus}`: Hausdorff Distance Upper Bound)**:
   - Inclusion sandwich $d_{\mathrm{H}}(\mathbb{X}, \mathbb{Y}) \le
     d_{\mathrm{H}}(\mathbb{X}, \mathbb{Z})$ for $\mathbb{X} \subseteq \mathbb{Y} \subseteq
     \mathbb{Z}$ (`hausdorffDist_le_of_subset_of_subset`) and Minkowski-sum subadditivity
     (`directedHausdorffDist_finset_sum_le`, `hausdorffDist_finset_sum_le`).
   - **Theorem 5 (`\label{thm:obj_fnct}`, Eq. (23) `\label{eq:upper_bound}`)**:
     `hausdorffDist_seminorm_multiBatterySet_le`,
     `hausdorffDist_seminorm_multiBatterySet_centroid_le`, and
     `hausdorffDist_multiBatterySet_centroid_le`.
   - Conservative convex program (Eq. (24)):
     `IsConvexProgramFeasible` (including $\sigma_k \ge 0$), `convexProgramObjective`,
     feasibility-set and objective convexity (`convex_isConvexProgramFeasible`,
     `convexOn_convexProgramObjective`, `convexOn_convexProgramObjective_on_feasible`),
     `isFeasibleMultiBattery_of_isConvexProgramFeasible`, and polynomial variable and constraint
     counts (`convexProgramNumVars_eq`, `convexProgramNumConstraints_eq`).
   - **Remark 2 (Cluster-wise problem decomposition)**:
     `multiBatterySet_subset_of_clusterwise_subset`, `isConvexProgramFeasible_of_clusterwise`,
     `inf_convexProgramObjective_le_of_clusterwise`, and
     `sum_convexProgramNumVars_clusterwise_le`.
   - (Exact recovery under homothety and the Case-1 redundant-inequality counterexample at
     `Approximation.tex:112` are formalized in `Papers.arxiv_2304_06769.ExactRecovery`.)
2. **Section IV-C (`\label{sec:disagg}`: Disaggregating Aggregate Power Profiles)**:
   - `disaggregateProfile`, `sum_disaggregateProfile_eq` (Eq. (25) `\label{eq:disagg}`),
     `disaggregateProfile_mem_flexibilityPolytope`, `exists_disaggregation_of_mem_multiBatterySet`,
     and `exists_disaggregation_of_isConvexProgramFeasible`.

## Source correspondence

- `Approximation.tex`: Section IV, Theorem 5
  (`\label{thm:obj_fnct}`, Eq. `\label{eq:upper_bound}`), Convex Program, Remark 2 (lines
  115–118), and Section IV-C (`\label{sec:disagg}`,
  Eq. `\label{eq:disagg}`).

## Formalization Notes

None (see `Papers.arxiv_2304_06769.ExactRecovery` and `README.md#formalization-notes` for the
Case-1 discrepancy at `Approximation.tex:112`).
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

/-! ### 1. Hausdorff Inclusion Sandwich and Minkowski-Sum Subadditivity -/

section HausdorffHelpers

/-- **Inclusion sandwich monotonicity of Hausdorff distance (`Approximation.tex`, line 94).**
For nonempty compact sets $\mathbb{X} \subseteq \mathbb{Y} \subseteq \mathbb{Z}$ in any metric
space, $d_{\mathrm{H}}(\mathbb{X}, \mathbb{Y}) \le d_{\mathrm{H}}(\mathbb{X}, \mathbb{Z})$. -/
theorem hausdorffDist_le_of_subset_of_subset {X : Type*} [MetricSpace X] {A B C : Set X}
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (hAB : A ⊆ B) (hBC : B ⊆ C) :
    Metric.hausdorffDist A B ≤ Metric.hausdorffDist A C := by
  have hAB_zero : Metric.directedHausdorffDist A B = 0 :=
    (Metric.directedHausdorffDist_eq_zero_iff_subset hA_comp hB_comp.isClosed hB_ne).mpr hAB
  have hAC_zero : Metric.directedHausdorffDist A C = 0 :=
    (Metric.directedHausdorffDist_eq_zero_iff_subset hA_comp hC_comp.isClosed hC_ne).mpr
      (hAB.trans hBC)
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hA_comp hA_ne hB_comp hB_ne,
    ← Metric.max_directedHausdorffDist_eq_hausdorffDist hA_comp hA_ne hC_comp hC_ne,
    hAB_zero, hAC_zero, max_eq_right Metric.directedHausdorffDist_nonneg,
    max_eq_right Metric.directedHausdorffDist_nonneg]
  exact Metric.directedHausdorffDist_mono_left hC_comp.isBounded hBC

private lemma isCompact_finset_sum_set {κ X : Type*} [NormedAddCommGroup X] (s : Finset κ)
    {A : κ → Set X} (hA : ∀ k ∈ s, IsCompact (A k)) :
    IsCompact (∑ k ∈ s, A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompact_singleton
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hA k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

private lemma nonempty_finset_sum_set {κ X : Type*} [AddCommMonoid X] (s : Finset κ)
    {A : κ → Set X} (hA : ∀ k ∈ s, (A k).Nonempty) :
    (∑ k ∈ s, A k).Nonempty := by
  classical
  choose a ha using fun k : s ↦ hA k.1 k.2
  let f : κ → X := fun k ↦ if hk : k ∈ s then a ⟨k, hk⟩ else 0
  refine ⟨∑ k ∈ s, f k, (mem_finset_sum_set_iff s A _).mpr ⟨f, fun k hk ↦ ?_, rfl⟩⟩
  simpa [f, hk] using ha ⟨k, hk⟩

/-- Subadditivity of `Metric.directedHausdorffDist` over finite Minkowski sums of nonempty compact
sets in any normed additive commutative group. -/
theorem directedHausdorffDist_finset_sum_le {κ X : Type*} [NormedAddCommGroup X] (s : Finset κ)
    {A C : κ → Set X}
    (hA_comp : ∀ k ∈ s, IsCompact (A k)) (hA_ne : ∀ k ∈ s, (A k).Nonempty)
    (hC_comp : ∀ k ∈ s, IsCompact (C k)) (hC_ne : ∀ k ∈ s, (C k).Nonempty) :
    Metric.directedHausdorffDist (∑ k ∈ s, A k) (∑ k ∈ s, C k) ≤
      ∑ k ∈ s, Metric.directedHausdorffDist (A k) (C k) := by
  classical
  have hsumA_comp : IsCompact (∑ k ∈ s, A k) := isCompact_finset_sum_set s hA_comp
  have hsumA_ne : (∑ k ∈ s, A k).Nonempty := nonempty_finset_sum_set s hA_ne
  rw [Metric.directedHausdorffDist_le_iff hsumA_comp hsumA_ne]
  intro a ha
  rcases (mem_finset_sum_set_iff s A a).mp ha with ⟨f, hf, rfl⟩
  have hex_c : ∀ k : s, ∃ ck ∈ C k.1,
      dist (f k.1) ck = Metric.infDist (f k.1) (C k.1) := fun k ↦ by
    obtain ⟨ck, hck, h⟩ := (hC_comp k.1 k.2).exists_infDist_eq_dist (hC_ne k.1 k.2) (f k.1)
    exact ⟨ck, hck, h.symm⟩
  choose c hc_mem hc_dist using hex_c
  let g : κ → X := fun k ↦ if hk : k ∈ s then c ⟨k, hk⟩ else 0
  have hg_mem : (∑ k ∈ s, g k) ∈ ∑ k ∈ s, C k := by
    refine (mem_finset_sum_set_iff s C _).mpr ⟨g, fun k hk ↦ ?_, rfl⟩
    simpa [g, hk] using hc_mem ⟨k, hk⟩
  calc
    Metric.infDist (∑ k ∈ s, f k) (∑ k ∈ s, C k) ≤
        dist (∑ k ∈ s, f k) (∑ k ∈ s, g k) := Metric.infDist_le_dist_of_mem hg_mem
    _ = ‖∑ k ∈ s, (f k - g k)‖ := by rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ s, ‖f k - g k‖ := norm_sum_le s (fun k ↦ f k - g k)
    _ ≤ ∑ k ∈ s, Metric.directedHausdorffDist (A k) (C k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hgk : g k = c ⟨k, hk⟩ := by simp [g, hk]
      rw [hgk, ← dist_eq_norm, hc_dist ⟨k, hk⟩]
      exact Metric.infDist_le_directedHausdorffDist (hA_comp k hk) (hf k hk)

/-- **Minkowski-sum subadditivity of Hausdorff distance (`Approximation.tex`, line 95).**
For any finite family of nonempty compact sets $A_k, C_k$ in a normed additive commutative group,
$$d_{\mathrm{H}}\left(\sum_{k \in s} A_k, \; \sum_{k \in s} C_k\right) \le
\sum_{k \in s} d_{\mathrm{H}}(A_k, C_k).$$ -/
theorem hausdorffDist_finset_sum_le {κ X : Type*} [NormedAddCommGroup X] (s : Finset κ)
    {A C : κ → Set X}
    (hA_comp : ∀ k ∈ s, IsCompact (A k)) (hA_ne : ∀ k ∈ s, (A k).Nonempty)
    (hC_comp : ∀ k ∈ s, IsCompact (C k)) (hC_ne : ∀ k ∈ s, (C k).Nonempty) :
    Metric.hausdorffDist (∑ k ∈ s, A k) (∑ k ∈ s, C k) ≤
      ∑ k ∈ s, Metric.hausdorffDist (A k) (C k) := by
  have hsumA_comp : IsCompact (∑ k ∈ s, A k) := isCompact_finset_sum_set s hA_comp
  have hsumA_ne : (∑ k ∈ s, A k).Nonempty := nonempty_finset_sum_set s hA_ne
  have hsumC_comp : IsCompact (∑ k ∈ s, C k) := isCompact_finset_sum_set s hC_comp
  have hsumC_ne : (∑ k ∈ s, C k).Nonempty := nonempty_finset_sum_set s hC_ne
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hsumA_comp hsumA_ne hsumC_comp hsumC_ne,
    max_le_iff]
  constructor
  · refine (directedHausdorffDist_finset_sum_le s hA_comp hA_ne hC_comp hC_ne).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist
      (hA_comp k hk) (hA_ne k hk) (hC_comp k hk) (hC_ne k hk)]
    exact le_max_left _ _
  · refine (directedHausdorffDist_finset_sum_le s hC_comp hC_ne hA_comp hA_ne).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist
      (hA_comp k hk) (hA_ne k hk) (hC_comp k hk) (hC_ne k hk)]
    exact le_max_right _ _

end HausdorffHelpers

/-! ### 2. Section IV-B: Theorem 5 and Conservative Convex Program -/

section HausdorffUpperBound

/-- **Theorem 5 (`\label{thm:obj_fnct}`, Eq. (23) `\label{eq:upper_bound}`).**
Given clusters $\{\mathcal{C}_k\}_{k \in \mathcal{K}}$ and nonempty base sets
$\{\mathbb{B}_k\}_{k \in \mathcal{K}}$ satisfying $\mathbb{U} \subseteq
\sum_{k \in \mathcal{K}} |\mathcal{C}_k| \mathbb{B}_k$, a feasible multi-battery
$\mathbb{B} = \mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$
($\sigma_k \ge 0$), and vectors $\mu_1, \dots, \mu_K \in \mathbb{R}^T$ with
$\sum_{k \in \mathcal{K}} \mu_k = \mu$, it holds in `NP.NormedSpace hNP` that
$$d_{\mathrm{H}}(\mathbb{B}, \mathbb{U}) \le
L(H) \sum_{k \in \mathcal{K}} NQ(H \mu_k + (\sigma_k - |\mathcal{C}_k|) b_k).$$ -/
theorem hausdorffDist_seminorm_multiBatterySet_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (NP : Seminorm ℝ (Fin T → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (hNQ : NQ.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ) (μVec : κ → Fin T → ℝ)
    (hUne : (aggregateFlexibilitySet δ h).Nonempty)
    (hB_ne : ∀ k : κ, (flexibilityPolytope δ (b k)).Nonempty)
    (hσ : ∀ k : κ, 0 ≤ σ k)
    (hBU : multiBatterySet δ b μ σ ⊆ aggregateFlexibilitySet δ h)
    (hU_sub : aggregateFlexibilitySet δ h ⊆
      ∑ k : κ, ((C k).card : ℝ) • flexibilityPolytope δ (b k))
    (hμ_sum : ∑ k : κ, μVec k = μ) :
    Metric.hausdorffDist
        (Seminorm.NormedSpace.toSeminorm NP hNP '' multiBatterySet δ b μ σ)
        (Seminorm.NormedSpace.toSeminorm NP hNP '' aggregateFlexibilitySet δ h) ≤
      polytopeLipschitzConst NP hNP NQ hNQ (batteryMatrix T δ) *
        ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k) := by
  let e := Seminorm.NormedSpace.linearEquiv NP hNP
  let toS : (Fin T → ℝ) →ₗ[ℝ] NP.NormedSpace hNP := e.symm.toLinearMap
  have hcont : Continuous toS := toS.continuous_of_finiteDimensional
  have himg_B :
      toS '' multiBatterySet δ b μ σ =
        ∑ k : κ, toS '' ({μVec k} + σ k • flexibilityPolytope δ (b k)) := by
    have hB_decomp :
        multiBatterySet δ b μ σ =
          ∑ k : κ, ({μVec k} + σ k • flexibilityPolytope δ (b k)) := by
      ext u
      rw [mem_multiBatterySet_iff, mem_finset_sum_set_iff]
      constructor
      · rintro ⟨uTilde, huTilde, rfl⟩
        refine ⟨fun k ↦ μVec k + σ k • uTilde k, fun k _ ↦ ?_, ?_⟩
        · rw [Set.singleton_add, mem_image]
          exact ⟨σ k • uTilde k, ⟨uTilde k, huTilde k, rfl⟩, rfl⟩
        · rw [Finset.sum_add_distrib, hμ_sum]
      · rintro ⟨f, hf, rfl⟩
        have hex : ∀ k : κ, ∃ uk ∈ flexibilityPolytope δ (b k),
            μVec k + σ k • uk = f k := by
          intro k
          have hfk := hf k (Finset.mem_univ k)
          rw [Set.singleton_add, mem_image] at hfk
          rcases hfk with ⟨w, ⟨uk, huk, hw⟩, hfw⟩
          exact ⟨uk, huk, by simpa [← hw] using hfw⟩
        choose uTilde huTilde hfu using hex
        refine ⟨uTilde, huTilde, ?_⟩
        rw [← hμ_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hfu k
    rw [hB_decomp]
    ext y
    simp only [mem_image, mem_finset_sum_set_iff]
    constructor
    · rintro ⟨u, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨fun k ↦ toS (f k), fun k _ ↦ ⟨f k, hf k (Finset.mem_univ k), rfl⟩, ?_⟩
      exact (map_sum toS f Finset.univ).symm
    · rintro ⟨g, hg, rfl⟩
      choose f hf hgf using fun k ↦ hg k (Finset.mem_univ k)
      refine ⟨∑ k : κ, f k, ⟨f, fun k _ ↦ hf k, rfl⟩, ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hgf k
  let Z : Set (Fin T → ℝ) := ∑ k : κ, ((C k).card : ℝ) • flexibilityPolytope δ (b k)
  have hZ_comp : IsCompact Z := by
    simpa [Z, multiBatterySet_def] using
      isCompact_multiBatterySet δ b 0 (fun k ↦ ((C k).card : ℝ))
  have hZ_ne : Z.Nonempty := by
    simpa [Z, multiBatterySet_def] using
      multiBatterySet_nonempty hB_ne 0 (fun k ↦ ((C k).card : ℝ))
  have himg_Z :
      toS '' Z = ∑ k : κ, toS '' (((C k).card : ℝ) • flexibilityPolytope δ (b k)) := by
    ext y
    simp only [Z, mem_image, mem_finset_sum_set_iff]
    constructor
    · rintro ⟨u, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨fun k ↦ toS (f k), fun k _ ↦ ⟨f k, hf k (Finset.mem_univ k), rfl⟩, ?_⟩
      exact (map_sum toS f Finset.univ).symm
    · rintro ⟨g, hg, rfl⟩
      choose f hf hgf using fun k ↦ hg k (Finset.mem_univ k)
      refine ⟨∑ k : κ, f k, ⟨f, fun k _ ↦ hf k, rfl⟩, ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hgf k
  have hstep_a :
      Metric.hausdorffDist
          (toS '' multiBatterySet δ b μ σ)
          (toS '' aggregateFlexibilitySet δ h) ≤
        Metric.hausdorffDist
          (∑ k : κ, toS '' ({μVec k} + σ k • flexibilityPolytope δ (b k)))
          (∑ k : κ, toS '' (((C k).card : ℝ) • flexibilityPolytope δ (b k))) := by
    rw [← himg_B, ← himg_Z]
    exact hausdorffDist_le_of_subset_of_subset
      ((isCompact_multiBatterySet δ b μ σ).image hcont)
      ((multiBatterySet_nonempty hB_ne μ σ).image toS)
      ((isCompact_aggregateFlexibilitySet δ h).image hcont)
      (hUne.image toS)
      (hZ_comp.image hcont)
      (hZ_ne.image toS)
      (Set.image_mono hBU)
      (Set.image_mono hU_sub)
  have hA_comp : ∀ k ∈ (Finset.univ : Finset κ),
      IsCompact (toS '' ({μVec k} + σ k • flexibilityPolytope δ (b k))) :=
    fun k _ ↦ (isCompact_singleton.add
      ((isCompact_flexibilityPolytope δ (b k)).image (continuous_const_smul (σ k)))).image hcont
  have hA_ne : ∀ k ∈ (Finset.univ : Finset κ),
      (toS '' ({μVec k} + σ k • flexibilityPolytope δ (b k))).Nonempty := by
    intro k _
    obtain ⟨uk, huk⟩ := hB_ne k
    exact ⟨toS (μVec k + σ k • uk), μVec k + σ k • uk,
      by rw [Set.singleton_add, mem_image]; exact ⟨σ k • uk, ⟨uk, huk, rfl⟩, rfl⟩, rfl⟩
  have hC_comp : ∀ k ∈ (Finset.univ : Finset κ),
      IsCompact (toS '' (((C k).card : ℝ) • flexibilityPolytope δ (b k))) :=
    fun k _ ↦ ((isCompact_flexibilityPolytope δ (b k)).image
      (continuous_const_smul ((C k).card : ℝ))).image hcont
  have hC_ne : ∀ k ∈ (Finset.univ : Finset κ),
      (toS '' (((C k).card : ℝ) • flexibilityPolytope δ (b k))).Nonempty := by
    intro k _
    obtain ⟨uk, huk⟩ := hB_ne k
    exact ⟨toS (((C k).card : ℝ) • uk), ((C k).card : ℝ) • uk, ⟨uk, huk, rfl⟩, rfl⟩
  have hstep_b := hausdorffDist_finset_sum_le Finset.univ hA_comp hA_ne hC_comp hC_ne
  have hstep_c :
      (∑ k : κ,
        Metric.hausdorffDist
          (toS '' ({μVec k} + σ k • flexibilityPolytope δ (b k)))
          (toS '' (((C k).card : ℝ) • flexibilityPolytope δ (b k)))) ≤
      polytopeLipschitzConst NP hNP NQ hNQ (batteryMatrix T δ) *
        ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hAk_eq :
        {μVec k} + σ k • flexibilityPolytope δ (b k) =
          flexibilityPolytope δ (batteryMatrix T δ *ᵥ μVec k + σ k • b k) :=
      vadd_smul_flexibilityPolytope_eq δ (hB_ne k) (μVec k) (hσ k)
    have hCk_eq :
        ((C k).card : ℝ) • flexibilityPolytope δ (b k) =
          flexibilityPolytope δ (((C k).card : ℝ) • b k) := by
      have h0 := vadd_smul_flexibilityPolytope_eq δ (hB_ne k) 0 (Nat.cast_nonneg (C k).card)
      simpa using h0
    have hAk_comp :
        IsCompact (Matrix.matrixPolyhedron (batteryMatrix T δ)
          (batteryMatrix T δ *ᵥ μVec k + σ k • b k)) := by
      simpa [flexibilityPolytope_def] using
        isCompact_flexibilityPolytope δ (batteryMatrix T δ *ᵥ μVec k + σ k • b k)
    have hCk_comp :
        IsCompact (Matrix.matrixPolyhedron (batteryMatrix T δ) (((C k).card : ℝ) • b k)) := by
      simpa [flexibilityPolytope_def] using
        isCompact_flexibilityPolytope δ (((C k).card : ℝ) • b k)
    have hAk_ne :
        (Matrix.matrixPolyhedron (batteryMatrix T δ)
          (batteryMatrix T δ *ᵥ μVec k + σ k • b k)).Nonempty := by
      obtain ⟨uk, huk⟩ := hB_ne k
      refine ⟨μVec k + σ k • uk, ?_⟩
      have hmem : μVec k + σ k • uk ∈
          flexibilityPolytope δ (batteryMatrix T δ *ᵥ μVec k + σ k • b k) := by
        rw [← hAk_eq, Set.singleton_add, mem_image]
        exact ⟨σ k • uk, ⟨uk, huk, rfl⟩, rfl⟩
      simpa [flexibilityPolytope_def] using hmem
    have hCk_ne :
        (Matrix.matrixPolyhedron (batteryMatrix T δ) (((C k).card : ℝ) • b k)).Nonempty := by
      obtain ⟨uk, huk⟩ := hB_ne k
      refine ⟨((C k).card : ℝ) • uk, ?_⟩
      have hmem : ((C k).card : ℝ) • uk ∈ flexibilityPolytope δ (((C k).card : ℝ) • b k) := by
        rw [← hCk_eq]
        exact ⟨uk, huk, rfl⟩
      simpa [flexibilityPolytope_def] using hmem
    have hsub_rhs :
        (batteryMatrix T δ *ᵥ μVec k + σ k • b k) - ((C k).card : ℝ) • b k =
          batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k := by
      ext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have htoS : (⇑toS : (Fin T → ℝ) → NP.NormedSpace hNP) =
        Seminorm.NormedSpace.toSeminorm NP hNP :=
      rfl
    rw [htoS, hAk_eq, hCk_eq]
    simp only [flexibilityPolytope_def]
    simpa [hsub_rhs] using hausdorffDist_seminorm_matrixPolyhedron_le hNP hNQ
      (batteryMatrix T δ) hAk_comp hAk_ne hCk_comp hCk_ne
  exact le_trans hstep_a (le_trans hstep_b hstep_c)

/-- **Theorem 5 for cluster-centroid base sets (Eq. (10)).**
For any genuine partition $\{\mathcal{C}_k\}_{k \in \mathcal{K}}$ of $\mathcal{N}$ into nonempty
clusters, centroid base sets $b_k = \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$,
feasible multi-battery $\mathbb{B} \subseteq \mathbb{U}$ ($\sigma \ge 0$), and decomposition
$\sum_{k \in \mathcal{K}} \mu_k = \mu$,
$$d_{\mathrm{H}}(\mathbb{B}, \mathbb{U}) \le
L(H) \sum_{k \in \mathcal{K}} NQ(H \mu_k + (\sigma_k - |\mathcal{C}_k|) b_k).$$ -/
theorem hausdorffDist_seminorm_multiBatterySet_centroid_le {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {T : ℕ}
    (NP : Seminorm ℝ (Fin T → ℝ)) (hNP : NP.IsDefinite)
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (hNQ : NQ.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ) (μVec : κ → Fin T → ℝ)
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hCk_ne : ∀ k : κ, (C k).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hσ : ∀ k : κ, 0 ≤ σ k)
    (hBU : multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) μ σ ⊆
      aggregateFlexibilitySet δ h)
    (hμ_sum : ∑ k : κ, μVec k = μ) :
    Metric.hausdorffDist
        (Seminorm.NormedSpace.toSeminorm NP hNP ''
          multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) μ σ)
        (Seminorm.NormedSpace.toSeminorm NP hNP '' aggregateFlexibilitySet δ h) ≤
      polytopeLipschitzConst NP hNP NQ hNQ (batteryMatrix T δ) *
        ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k +
          (σ k - ((C k).card : ℝ)) • clusterCentroidRhs (C k) h) := by
  have hB_ne : ∀ k : κ, (flexibilityPolytope δ (clusterCentroidRhs (C k) h)).Nonempty :=
    fun k ↦ clusterBaseSet_nonempty (C k) (fun i _ ↦ hUne i)
  have hpart := aggregateFlexibilitySet_eq_sum_clusters_of_partition δ C h hC_disj hC_cover
  have hU_sub :
      aggregateFlexibilitySet δ h ⊆
        ∑ k : κ, ((C k).card : ℝ) • flexibilityPolytope δ (clusterCentroidRhs (C k) h) := by
    intro u hu
    rw [← hpart] at hu
    rcases (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ ∑ i ∈ C k, flexibilityPolytope δ (h i)) u).mp hu with ⟨f, hf, rfl⟩
    refine (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ ((C k).card : ℝ) • flexibilityPolytope δ (clusterCentroidRhs (C k) h)) _).mpr
      ⟨f, fun k _ ↦ ?_, rfl⟩
    exact clusterSum_subset_card_smul_clusterBaseSet δ (hCk_ne k) h (hf k (Finset.mem_univ k))
  exact hausdorffDist_seminorm_multiBatterySet_le NP hNP NQ hNQ δ C h
    (fun k ↦ clusterCentroidRhs (C k) h) μ σ μVec (aggregateFlexibilitySet_nonempty hUne)
    hB_ne hσ hBU hU_sub hμ_sum

/-- Specialization of **Theorem 5** to `Metric.hausdorffDist` on
`Fin T → ℝ`. -/
theorem hausdorffDist_multiBatterySet_centroid_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (hNQ : NQ.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ) (μVec : κ → Fin T → ℝ)
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hCk_ne : ∀ k : κ, (C k).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hσ : ∀ k : κ, 0 ≤ σ k)
    (hBU : multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) μ σ ⊆
      aggregateFlexibilitySet δ h)
    (hμ_sum : ∑ k : κ, μVec k = μ) :
    Metric.hausdorffDist
        (multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) μ σ)
        (aggregateFlexibilitySet δ h) ≤
      polytopeLipschitzConst (normSeminorm ℝ (Fin T → ℝ))
        (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ)) NQ hNQ (batteryMatrix T δ) *
        ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k +
          (σ k - ((C k).card : ℝ)) • clusterCentroidRhs (C k) h) := by
  have hisom :=
    (Seminorm.NormedSpace.linearIsometryEquivNormSeminorm (Fin T → ℝ)).isometry
  rw [← Metric.hausdorffDist_image hisom]
  exact hausdorffDist_seminorm_multiBatterySet_centroid_le
    (normSeminorm ℝ (Fin T → ℝ)) (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ))
    NQ hNQ δ C h μ σ μVec hUne hCk_ne hC_disj hC_cover hσ hBU hμ_sum

/-- Feasibility predicate for the conservative convex program (Eq. (24)) together with the
Problem 1 sign restriction $\sigma_k \ge 0$
(Eq. (6)). -/
def IsConvexProgramFeasible {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ}
    (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (μVec : κ → Fin T → ℝ) (σ : κ → ℝ)
    (Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) : Prop :=
  (∀ k : κ, 0 ≤ σ k) ∧
  (∑ k : κ, μVec k = ∑ i : ι, γ i) ∧
  (∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i) ∧
  (∀ k i p q, 0 ≤ Λ k i p q) ∧
  (∀ k i, Λ k i * batteryMatrix T δ = batteryMatrix T δ * Γ k i) ∧
  (∀ i : ι, (∑ k : κ, Λ k i *ᵥ b k) ≤ h i - batteryMatrix T δ *ᵥ γ i)

/-- Definitional unfolding of `IsConvexProgramFeasible`. -/
lemma isConvexProgramFeasible_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ}
    (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (μVec : κ → Fin T → ℝ) (σ : κ → ℝ)
    (Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) :
    IsConvexProgramFeasible δ h b γ Γ μVec σ Λ ↔
      (∀ k : κ, 0 ≤ σ k) ∧
      (∑ k : κ, μVec k = ∑ i : ι, γ i) ∧
      (∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i) ∧
      (∀ k i p q, 0 ≤ Λ k i p q) ∧
      (∀ k i, Λ k i * batteryMatrix T δ = batteryMatrix T δ * Γ k i) ∧
      (∀ i : ι, (∑ k : κ, Λ k i *ᵥ b k) ≤ h i - batteryMatrix T δ *ᵥ γ i) := by
  rfl

/-- Surrogate objective function of the conservative convex program (Eq. (24)):
$$\sum_{k \in \mathcal{K}} NQ(H \mu_k + (\sigma_k - |\mathcal{C}_k|) b_k).$$ -/
def convexProgramObjective {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (δ : ℝ) (C : κ → Finset ι)
    (b : κ → Fin 4 × Fin T → ℝ) (μVec : κ → Fin T → ℝ) (σ : κ → ℝ) : ℝ :=
  ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k)

/-- Definitional equality for `convexProgramObjective`. -/
lemma convexProgramObjective_def {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (δ : ℝ) (C : κ → Finset ι)
    (b : κ → Fin 4 × Fin T → ℝ) (μVec : κ → Fin T → ℝ) (σ : κ → ℝ) :
    convexProgramObjective NQ δ C b μVec σ =
      ∑ k : κ, NQ (batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k) := by
  rfl

/-- Nonnegativity of `convexProgramObjective`. -/
theorem convexProgramObjective_nonneg {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (δ : ℝ) (C : κ → Finset ι)
    (b : κ → Fin 4 × Fin T → ℝ) (μVec : κ → Fin T → ℝ) (σ : κ → ℝ) :
    0 ≤ convexProgramObjective NQ δ C b μVec σ :=
  Finset.sum_nonneg fun _ _ ↦ apply_nonneg NQ _

/-- Closure of `IsConvexProgramFeasible` under convex combinations of decision variables
(`Approximation.tex`, line 109). -/
theorem isConvexProgramFeasible_convex_comb {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ}
    {δ : ℝ} {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    {γ₁ γ₂ : ι → Fin T → ℝ} {Γ₁ Γ₂ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec₁ μVec₂ : κ → Fin T → ℝ} {σ₁ σ₂ : κ → ℝ}
    {Λ₁ Λ₂ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (h1 : IsConvexProgramFeasible δ h b γ₁ Γ₁ μVec₁ σ₁ Λ₁)
    (h2 : IsConvexProgramFeasible δ h b γ₂ Γ₂ μVec₂ σ₂ Λ₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    IsConvexProgramFeasible δ h b (t₁ • γ₁ + t₂ • γ₂) (t₁ • Γ₁ + t₂ • Γ₂)
      (t₁ • μVec₁ + t₂ • μVec₂) (t₁ • σ₁ + t₂ • σ₂) (t₁ • Λ₁ + t₂ • Λ₂) := by
  rw [isConvexProgramFeasible_iff] at h1 h2 ⊢
  rcases h1 with ⟨hσ₁, hμ₁, hΓ₁, hΛ₁_nn, hΛH₁, hΛb₁⟩
  rcases h2 with ⟨hσ₂, hμ₂, hΓ₂, hΛ₂_nn, hΛH₂, hΛb₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht₁ (hσ₁ k)) (mul_nonneg ht₂ (hσ₂ k))
  · calc
      ∑ k : κ, (t₁ • μVec₁ + t₂ • μVec₂) k =
          t₁ • (∑ k : κ, μVec₁ k) + t₂ • (∑ k : κ, μVec₂ k) := by
        simp [Finset.sum_add_distrib, Finset.smul_sum]
      _ = t₁ • (∑ i : ι, γ₁ i) + t₂ • (∑ i : ι, γ₂ i) := by rw [hμ₁, hμ₂]
      _ = ∑ i : ι, (t₁ • γ₁ + t₂ • γ₂) i := by
        simp [Finset.sum_add_distrib, Finset.smul_sum]
  · intro k
    calc
      (t₁ • σ₁ + t₂ • σ₂) k • (1 : Matrix (Fin T) (Fin T) ℝ) =
          t₁ • (σ₁ k • (1 : Matrix (Fin T) (Fin T) ℝ)) +
            t₂ • (σ₂ k • (1 : Matrix (Fin T) (Fin T) ℝ)) := by
        simp [add_smul, mul_smul]
      _ = t₁ • (∑ i : ι, Γ₁ k i) + t₂ • (∑ i : ι, Γ₂ k i) := by rw [hΓ₁ k, hΓ₂ k]
      _ = ∑ i : ι, (t₁ • Γ₁ + t₂ • Γ₂) k i := by
        simp [Finset.sum_add_distrib, Finset.smul_sum]
  · intro k i p q
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht₁ (hΛ₁_nn k i p q)) (mul_nonneg ht₂ (hΛ₂_nn k i p q))
  · intro k i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hΛH₁ k i, hΛH₂ k i]
  · intro i p
    have hlin1 := hΛb₁ i p
    have hlin2 := hΛb₂ i p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, smul_eq_mul] at hlin1 hlin2 ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hlin1 ht₁
    have h2 := mul_le_mul_of_nonneg_left hlin2 ht₂
    have hsum := add_le_add h1 h2
    have hhi : t₁ * h i p + t₂ * h i p = h i p := by
      rw [← add_mul, ht, one_mul]
    linarith

/-- **Convexity of the feasible set of Eq. (24) (`Approximation.tex`, line 109).**
The set of feasible decision variable tuples $(\gamma, \Gamma, \mu, \sigma, \Lambda)$ for Eq. (24)
(with $\sigma \ge 0$) is a convex subset of the decision space. -/
theorem convex_isConvexProgramFeasible {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ}
    (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) :
    Convex ℝ {x : (ι → Fin T → ℝ) × (κ → ι → Matrix (Fin T) (Fin T) ℝ) ×
      (κ → Fin T → ℝ) × (κ → ℝ) × (κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) |
        IsConvexProgramFeasible δ h b x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
  intro x hx y hy a b_c ha hb hab
  exact isConvexProgramFeasible_convex_comb hx hy ha hb hab

/-- **Convexity of the surrogate objective of Eq. (24) (`Approximation.tex`, line 109).**
The objective $(\mu, \sigma) \mapsto \sum_{k \in \mathcal{K}} NQ(H \mu_k + (\sigma_k -
|\mathcal{C}_k|) b_k)$ is convex on the entire space. -/
theorem convexOn_convexProgramObjective {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (δ : ℝ) (C : κ → Finset ι)
    (b : κ → Fin 4 × Fin T → ℝ) :
    ConvexOn ℝ (Set.univ : Set ((κ → Fin T → ℝ) × (κ → ℝ)))
      fun x ↦ convexProgramObjective NQ δ C b x.1 x.2 := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [convexProgramObjective_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have harg :
      batteryMatrix T δ *ᵥ (s • x + t • y).1 k +
          ((s • x + t • y).2 k - ((C k).card : ℝ)) • b k =
        s • (batteryMatrix T δ *ᵥ x.1 k + (x.2 k - ((C k).card : ℝ)) • b k) +
          t • (batteryMatrix T δ *ᵥ y.1 k + (y.2 k - ((C k).card : ℝ)) • b k) := by
    ext p
    change (batteryMatrix T δ *ᵥ (s • x.1 + t • y.1) k) p +
        ((s * x.2 k + t * y.2 k) - ((C k).card : ℝ)) * b k p =
      s * ((batteryMatrix T δ *ᵥ x.1 k) p + (x.2 k - ((C k).card : ℝ)) * b k p) +
        t * ((batteryMatrix T δ *ᵥ y.1 k) p + (y.2 k - ((C k).card : ℝ)) * b k p)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      s * (batteryMatrix T δ *ᵥ x.1 k) p + t * (batteryMatrix T δ *ᵥ y.1 k) p +
          (s * x.2 k + t * y.2 k - ((C k).card : ℝ)) * b k p
        = s * (batteryMatrix T δ *ᵥ x.1 k) p + t * (batteryMatrix T δ *ᵥ y.1 k) p +
            (s * x.2 k + t * y.2 k - (s + t) * ((C k).card : ℝ)) * b k p := by
          rw [hst, one_mul]
      _ = s * ((batteryMatrix T δ *ᵥ x.1 k) p + (x.2 k - ((C k).card : ℝ)) * b k p) +
            t * ((batteryMatrix T δ *ᵥ y.1 k) p + (y.2 k - ((C k).card : ℝ)) * b k p) := by
          ring
  rw [harg]
  calc
    NQ (s • (batteryMatrix T δ *ᵥ x.1 k + (x.2 k - ((C k).card : ℝ)) • b k) +
        t • (batteryMatrix T δ *ᵥ y.1 k + (y.2 k - ((C k).card : ℝ)) • b k)) ≤
      NQ (s • (batteryMatrix T δ *ᵥ x.1 k + (x.2 k - ((C k).card : ℝ)) • b k)) +
        NQ (t • (batteryMatrix T δ *ᵥ y.1 k + (y.2 k - ((C k).card : ℝ)) • b k)) :=
      map_add_le_add NQ _ _
    _ = s * NQ (batteryMatrix T δ *ᵥ x.1 k + (x.2 k - ((C k).card : ℝ)) • b k) +
        t * NQ (batteryMatrix T δ *ᵥ y.1 k + (y.2 k - ((C k).card : ℝ)) • b k) := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

/-- Convexity of the surrogate objective on the feasible set of Eq. (24) (`Approximation.tex`,
line 109). -/
theorem convexOn_convexProgramObjective_on_feasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (δ : ℝ) (C : κ → Finset ι)
    (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) :
    ConvexOn ℝ
      {x : (ι → Fin T → ℝ) × (κ → ι → Matrix (Fin T) (Fin T) ℝ) ×
        (κ → Fin T → ℝ) × (κ → ℝ) × (κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) |
          IsConvexProgramFeasible δ h b x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
      fun x ↦ convexProgramObjective NQ δ C b x.2.2.1 x.2.2.2.1 := by
  refine ⟨convex_isConvexProgramFeasible δ h b, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hconv := (convexOn_convexProgramObjective NQ δ C b).2
    (x := (x.2.2.1, x.2.2.2.1)) (Set.mem_univ _)
    (y := (y.2.2.1, y.2.2.2.1)) (Set.mem_univ _) hs ht hst
  exact hconv

/-- Any feasible solution of the convex program (Eq. (24)) yields a feasible multi-battery
inner approximation for Problem 1 (`IsFeasibleMultiBattery`). -/
theorem isFeasibleMultiBattery_of_isConvexProgramFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} {δ : ℝ} {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    {γ : ι → Fin T → ℝ} {Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec : κ → Fin T → ℝ} {σ : κ → ℝ}
    {Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ) :
    IsFeasibleMultiBattery δ h b (∑ k : κ, μVec k) σ := by
  rw [isConvexProgramFeasible_iff] at hfeas
  rw [isFeasibleMultiBattery_iff]
  refine ⟨hfeas.1, ?_⟩
  exact multiBatterySet_subset_of_linear_feasibility δ h b (∑ k : κ, μVec k) σ Λ γ Γ
    hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2

/-- Any feasible solution of the convex program (Eq. (24)) satisfies
$\mathbb{B} = (\sum_{k \in \mathcal{K}} \mu_k) + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k
\subseteq \mathbb{U}$. -/
theorem multiBatterySet_subset_of_isConvexProgramFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} {δ : ℝ} {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    {γ : ι → Fin T → ℝ} {Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec : κ → Fin T → ℝ} {σ : κ → ℝ}
    {Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ) :
    multiBatterySet δ b (∑ k : κ, μVec k) σ ⊆ aggregateFlexibilitySet δ h :=
  (isFeasibleMultiBattery_iff.mp (isFeasibleMultiBattery_of_isConvexProgramFeasible hfeas)).2

/-- Hausdorff distance bound directly in terms of `convexProgramObjective` for any feasible point
of Eq. (24). -/
theorem hausdorffDist_multiBatterySet_of_isConvexProgramFeasible {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ))
    (hNQ : NQ.IsDefinite) (δ : ℝ) (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    {γ : ι → Fin T → ℝ} {Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec : κ → Fin T → ℝ} {σ : κ → ℝ}
    {Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hCk_ne : ∀ k : κ, (C k).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hfeas : IsConvexProgramFeasible δ h
      (fun k ↦ clusterCentroidRhs (C k) h) γ Γ μVec σ Λ) :
    Metric.hausdorffDist
        (multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : κ, μVec k) σ)
        (aggregateFlexibilitySet δ h) ≤
      polytopeLipschitzConst (normSeminorm ℝ (Fin T → ℝ))
        (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ)) NQ hNQ (batteryMatrix T δ) *
        convexProgramObjective NQ δ C (fun k ↦ clusterCentroidRhs (C k) h) μVec σ := by
  have hmb :=
    isFeasibleMultiBattery_iff.mp (isFeasibleMultiBattery_of_isConvexProgramFeasible hfeas)
  simpa only [convexProgramObjective_def] using
    hausdorffDist_multiBatterySet_centroid_le NQ hNQ δ C h (∑ k : κ, μVec k) σ μVec
      hUne hCk_ne hC_disj hC_cover hmb.1 hmb.2 rfl

/-- Total number of scalar decision variables in Eq. (24) (`Approximation.tex`, line 110). -/
def convexProgramNumVars (N K T : ℕ) : ℕ :=
  N * T + K * N * (T * T) + K * T + K + K * N * ((4 * T) * (4 * T))

/-- Total number of scalar linear constraints in Eq. (24) together with $\sigma_k \ge 0$
(`Approximation.tex`, line 110). -/
def convexProgramNumConstraints (N K T : ℕ) : ℕ :=
  K + T + K * (T * T) + K * N * ((4 * T) * (4 * T)) + K * N * ((4 * T) * T) + N * (4 * T)

/-- Polynomial scaling formula for `convexProgramNumVars`:
$N T + 17 K N T^2 + K T + K$. -/
theorem convexProgramNumVars_eq (N K T : ℕ) :
    convexProgramNumVars N K T = N * T + 17 * K * N * T ^ 2 + K * T + K := by
  dsimp [convexProgramNumVars]
  ring

/-- Polynomial scaling formula for `convexProgramNumConstraints`:
$K + T + K T^2 + 20 K N T^2 + 4 N T$. -/
theorem convexProgramNumConstraints_eq (N K T : ℕ) :
    convexProgramNumConstraints N K T = K + T + K * T ^ 2 + 20 * K * N * T ^ 2 + 4 * N * T := by
  dsimp [convexProgramNumConstraints]
  ring

/-- **Remark 2 (`Approximation.tex`, lines 115–118): Cluster-wise problem decomposition.**
If $\{\mathcal{C}_k\}_{k \in \mathcal{K}}$ partitions $\mathcal{N}$ and each cluster satisfies
$\mu_k + \sigma_k \mathbb{B}_k \subseteq \sum_{i \in \mathcal{C}_k} \mathbb{U}_i$, then
$\mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$ holds for
$\mu = \sum_{k \in \mathcal{K}} \mu_k$. -/
theorem multiBatterySet_subset_of_clusterwise_subset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {T : ℕ} (δ : ℝ) (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (b : κ → Fin 4 × Fin T → ℝ) (μVec : κ → Fin T → ℝ) (σ : κ → ℝ)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hcluster : ∀ k : κ,
      {μVec k} + σ k • flexibilityPolytope δ (b k) ⊆
        ∑ i ∈ C k, flexibilityPolytope δ (h i)) :
    multiBatterySet δ b (∑ k : κ, μVec k) σ ⊆ aggregateFlexibilitySet δ h := by
  intro u hu
  rcases mem_multiBatterySet_iff.mp hu with ⟨uTilde, huTilde, rfl⟩
  rw [← aggregateFlexibilitySet_eq_sum_clusters_of_partition δ C h hC_disj hC_cover]
  refine (mem_finset_sum_set_iff Finset.univ
    (fun k ↦ ∑ i ∈ C k, flexibilityPolytope δ (h i)) _).mpr ?_
  refine ⟨fun k ↦ μVec k + σ k • uTilde k, fun k _ ↦ ?_, by rw [Finset.sum_add_distrib]⟩
  apply hcluster k
  rw [Set.singleton_add, mem_image]
  exact ⟨σ k • uTilde k, ⟨uTilde k, huTilde k, rfl⟩, rfl⟩

/-- **Remark 2 (`Approximation.tex`, lines 115–118): Decomposed cluster-wise convex program.**
Under a partition $\{\mathcal{C}_k\}_{k \in \mathcal{K}}$ of $\mathcal{N}$, solving $K$ separate
single-cluster inner-approximation problems (zero-padding $\Gamma_{k,i} = 0$,
$\Lambda_{k,i} = 0$ for $i \notin \mathcal{C}_k$) produces a feasible solution to the global
convex program Eq. (24) with unchanged objective variables $(\mu, \sigma)$. -/
theorem isConvexProgramFeasible_of_clusterwise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {T : ℕ} (δ : ℝ) (C : κ → Finset ι)
    (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (Γc : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (μVec : κ → Fin T → ℝ) (σ : κ → ℝ)
    (Λc : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hσ : ∀ k : κ, 0 ≤ σ k)
    (hμ_k : ∀ k : κ, μVec k = ∑ i ∈ C k, γ i)
    (hσ_k : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i ∈ C k, Γc k i)
    (hΛ_nn : ∀ k : κ, ∀ i ∈ C k, ∀ p q, 0 ≤ Λc k i p q)
    (hΛH_k : ∀ k : κ, ∀ i ∈ C k, Λc k i * batteryMatrix T δ = batteryMatrix T δ * Γc k i)
    (hΛb_k : ∀ k : κ, ∀ i ∈ C k, Λc k i *ᵥ b k ≤ h i - batteryMatrix T δ *ᵥ γ i) :
    IsConvexProgramFeasible δ h b γ
      (fun k i ↦ if i ∈ C k then Γc k i else 0) μVec σ
      (fun k i ↦ if i ∈ C k then Λc k i else 0) := by
  classical
  have hpart_unique : ∀ i : ι, ∃! k : κ, i ∈ C k := by
    intro i
    have hi : i ∈ Finset.univ.biUnion C := hC_cover ▸ Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨k₀, _, hk₀⟩
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hC_disj hne) hk hk₀
  rw [isConvexProgramFeasible_iff]
  refine ⟨hσ, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ k : κ, μVec k = ∑ k : κ, ∑ i ∈ C k, γ i :=
        Finset.sum_congr rfl fun k _ ↦ hμ_k k
      _ = ∑ i ∈ Finset.univ.biUnion C, γ i :=
        (Finset.sum_biUnion fun k₁ _ k₂ _ hk ↦ hC_disj hk).symm
      _ = ∑ i : ι, γ i := by rw [hC_cover]
  · intro k
    rw [hσ_k k, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  · intro k i p q
    split_ifs with hik
    · exact hΛ_nn k i hik p q
    · exact le_rfl
  · intro k i
    split_ifs with hik
    · exact hΛH_k k i hik
    · simp
  · intro i
    obtain ⟨k₀, hk₀_mem, hk₀_uniq⟩ := hpart_unique i
    have hsum :
        (∑ k : κ, (if i ∈ C k then Λc k i else 0) *ᵥ b k) = Λc k₀ i *ᵥ b k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_mem]
      · intro k _ hk_ne
        have hik : i ∉ C k := fun hm ↦ hk_ne (hk₀_uniq k hm)
        simp [hik]
      · intro hk₀
        exact False.elim (hk₀ (Finset.mem_univ k₀))
    rw [hsum]
    exact hΛb_k k₀ i hk₀_mem

/-- **Remark 2 conservatism (`Approximation.tex`, lines 115–118).**
Every cluster-wise feasible decomposition yields a valid multi-battery inner approximation
$\mathbb{B} \subseteq \mathbb{U}$ and its surrogate objective upper-bounds the global optimal value
of Eq. (24), quantifying the additional conservatism of cluster-wise decomposition. -/
theorem inf_convexProgramObjective_le_of_clusterwise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ))
    (δ : ℝ) (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (Γc : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (μVec : κ → Fin T → ℝ) (σ : κ → ℝ)
    (Λc : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hσ : ∀ k : κ, 0 ≤ σ k)
    (hμ_k : ∀ k : κ, μVec k = ∑ i ∈ C k, γ i)
    (hσ_k : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i ∈ C k, Γc k i)
    (hΛ_nn : ∀ k : κ, ∀ i ∈ C k, ∀ p q, 0 ≤ Λc k i p q)
    (hΛH_k : ∀ k : κ, ∀ i ∈ C k, Λc k i * batteryMatrix T δ = batteryMatrix T δ * Γc k i)
    (hΛb_k : ∀ k : κ, ∀ i ∈ C k, Λc k i *ᵥ b k ≤ h i - batteryMatrix T δ *ᵥ γ i) :
    multiBatterySet δ b (∑ k : κ, μVec k) σ ⊆ aggregateFlexibilitySet δ h ∧
      sInf {val : ℝ | ∃ γ₁ Γ₁ μVec₁ σ₁ Λ₁,
        IsConvexProgramFeasible δ h b γ₁ Γ₁ μVec₁ σ₁ Λ₁ ∧
        val = convexProgramObjective NQ δ C b μVec₁ σ₁} ≤
        convexProgramObjective NQ δ C b μVec σ := by
  have hfeas := isConvexProgramFeasible_of_clusterwise δ C h b γ Γc μVec σ Λc
    hC_disj hC_cover hσ hμ_k hσ_k hΛ_nn hΛH_k hΛb_k
  refine ⟨multiBatterySet_subset_of_isConvexProgramFeasible hfeas, ?_⟩
  refine csInf_le ⟨0, ?_⟩ ⟨γ, _, μVec, σ, _, hfeas, rfl⟩
  rintro _ ⟨_, _, μVec₁, σ₁, _, _, rfl⟩
  exact convexProgramObjective_nonneg NQ δ C b μVec₁ σ₁

/-- Variable count reduction in **Remark 2 (`Approximation.tex`, lines 115–118)**:
summing single-cluster variable counts across a partition of $N$ EVs into $K$ clusters gives
$N T + 17 N T^2 + K T + K \le \mathrm{convexProgramNumVars}\ N\ K\ T$ whenever $K \ge 1$. -/
theorem sum_convexProgramNumVars_clusterwise_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (C : κ → Finset ι) (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hK : 1 ≤ Fintype.card κ) (T : ℕ) :
    (∑ k : κ, convexProgramNumVars (C k).card 1 T) =
      Fintype.card ι * T + 17 * Fintype.card ι * T ^ 2 +
        Fintype.card κ * T + Fintype.card κ ∧
      (∑ k : κ, convexProgramNumVars (C k).card 1 T) ≤
        convexProgramNumVars (Fintype.card ι) (Fintype.card κ) T := by
  have hcard : (∑ k : κ, (C k).card) = Fintype.card ι := by
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hk ↦ hC_disj hk), hC_cover, Finset.card_univ]
  have hsum :
      (∑ k : κ, convexProgramNumVars (C k).card 1 T) =
        Fintype.card ι * T + 17 * Fintype.card ι * T ^ 2 +
          Fintype.card κ * T + Fintype.card κ := by
    simp only [convexProgramNumVars_eq, one_mul, mul_one, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hs1 : (∑ k : κ, (C k).card * T) = Fintype.card ι * T := by
      rw [← Finset.sum_mul, hcard]
    have hs2 : (∑ k : κ, 17 * (C k).card * T ^ 2) = 17 * Fintype.card ι * T ^ 2 := by
      have hfactor : ∀ k : κ, 17 * (C k).card * T ^ 2 = (C k).card * (17 * T ^ 2) := fun k ↦ by
        ring
      simp_rw [hfactor, ← Finset.sum_mul, hcard]
      ring
    rw [hs1, hs2]
  refine ⟨hsum, ?_⟩
  rw [hsum, convexProgramNumVars_eq]
  have hmul :
      17 * Fintype.card ι * T ^ 2 ≤ 17 * Fintype.card κ * Fintype.card ι * T ^ 2 := by
    have h1 : Fintype.card ι ≤ Fintype.card κ * Fintype.card ι :=
      Nat.le_mul_of_pos_left _ hK
    calc
      17 * Fintype.card ι * T ^ 2 = 17 * (Fintype.card ι * T ^ 2) := by ring
      _ ≤ 17 * ((Fintype.card κ * Fintype.card ι) * T ^ 2) := by gcongr
      _ = 17 * Fintype.card κ * Fintype.card ι * T ^ 2 := by ring
  omega

end HausdorffUpperBound

/-! ### 3. Section IV-C: Disaggregating Aggregate Power Profiles -/

section Disaggregation

/-- The affine disaggregation rule (Eq. (26) in Section IV-C):
$$u_i := \gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \tilde{u}_k.$$ -/
def disaggregateProfile {κ : Type*} [Fintype κ] {T : ℕ}
    (γi : Fin T → ℝ) (Γi : κ → Matrix (Fin T) (Fin T) ℝ)
    (uTilde : κ → Fin T → ℝ) : Fin T → ℝ :=
  γi + ∑ k : κ, Γi k *ᵥ uTilde k

/-- Definitional equality for `disaggregateProfile`. -/
lemma disaggregateProfile_def {κ : Type*} [Fintype κ] {T : ℕ}
    (γi : Fin T → ℝ) (Γi : κ → Matrix (Fin T) (Fin T) ℝ)
    (uTilde : κ → Fin T → ℝ) :
    disaggregateProfile γi Γi uTilde = γi + ∑ k : κ, Γi k *ᵥ uTilde k := by
  rfl

/-- **Disaggregation aggregation identity (Eq. (25)).**
Under conditions (18)–(19), for any virtual-battery profiles $\tilde{u}_k \in \mathbb{R}^T$,
$$\mu + \sum_{k \in \mathcal{K}} \sigma_k \tilde{u}_k =
\sum_{i \in \mathcal{N}} \left(\gamma_i +
\sum_{k \in \mathcal{K}} \Gamma_{k,i} \tilde{u}_k\right).$$ -/
theorem sum_disaggregateProfile_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ}
    {μ : Fin T → ℝ} {σ : κ → ℝ} {γ : ι → Fin T → ℝ}
    {Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    (hμ : μ = ∑ i : ι, γ i)
    (hσ : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i)
    (uTilde : κ → Fin T → ℝ) :
    μ + ∑ k : κ, σ k • uTilde k =
      ∑ i : ι, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde := by
  simp only [disaggregateProfile_def, Finset.sum_add_distrib, ← hμ]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrArg (fun M : Matrix (Fin T) (Fin T) ℝ ↦ M *ᵥ uTilde k) (hσ k)
  simpa [smul_mulVec, one_mulVec, sum_mulVec] using hk

/-- **Individual feasibility of disaggregated profiles (`Approximation.tex`, lines 133–138).** -/
theorem disaggregateProfile_mem_flexibilityPolytope {κ : Type*} [Fintype κ] {T : ℕ}
    (δ : ℝ) (hi : Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (Λi : κ → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)
    (γi : Fin T → ℝ) (Γi : κ → Matrix (Fin T) (Fin T) ℝ)
    (hΛ_nonneg : ∀ k p q, 0 ≤ Λi k p q)
    (hΛH : ∀ k, Λi k * batteryMatrix T δ = batteryMatrix T δ * Γi k)
    (hΛb : (∑ k : κ, Λi k *ᵥ b k) ≤ hi - batteryMatrix T δ *ᵥ γi)
    {uTilde : κ → Fin T → ℝ}
    (huTilde : ∀ k : κ, uTilde k ∈ flexibilityPolytope δ (b k)) :
    disaggregateProfile γi Γi uTilde ∈ flexibilityPolytope δ hi := by
  rw [disaggregateProfile_def, mem_flexibilityPolytope_iff, mulVec_add, mulVec_sum]
  intro p
  have hterm : ∀ k : κ,
      (batteryMatrix T δ *ᵥ (Γi k *ᵥ uTilde k)) p ≤ (Λi k *ᵥ b k) p := by
    intro k
    rw [mulVec_mulVec, ← hΛH k, ← mulVec_mulVec]
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_left (mem_flexibilityPolytope_iff.mp (huTilde k) q) (hΛ_nonneg k p q)
  have hsum_le :
      (∑ k : κ, (batteryMatrix T δ *ᵥ (Γi k *ᵥ uTilde k)) p) ≤
        ∑ k : κ, (Λi k *ᵥ b k) p :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hbi := hΛb p
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hbi ⊢
  linarith

/-- **Complete affine disaggregation theorem (`Approximation.tex`, Section IV-C).**
Under conditions (18)–(22) of Theorem 4, every aggregate power profile $u \in \mathbb{B}$ can be
disaggregated via $u_i := \gamma_i + \sum_{k \in \mathcal{K}} \Gamma_{k,i} \tilde{u}_k$ into
individually realizable profiles $u_i \in \mathbb{U}_i$ summing to $u$. -/
theorem exists_disaggregation_of_mem_multiBatterySet {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} (δ : ℝ) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ)
    (Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)
    (γ : ι → Fin T → ℝ) (Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ)
    (hμ : μ = ∑ i : ι, γ i)
    (hσ : ∀ k : κ, σ k • (1 : Matrix (Fin T) (Fin T) ℝ) = ∑ i : ι, Γ k i)
    (hΛ_nonneg : ∀ k i p q, 0 ≤ Λ k i p q)
    (hΛH : ∀ k i, Λ k i * batteryMatrix T δ = batteryMatrix T δ * Γ k i)
    (hΛb : ∀ i : ι, (∑ k : κ, Λ k i *ᵥ b k) ≤ h i - batteryMatrix T δ *ᵥ γ i)
    {u : Fin T → ℝ} (hu : u ∈ multiBatterySet δ b μ σ) :
    ∃ uTilde : κ → Fin T → ℝ,
      (∀ k : κ, uTilde k ∈ flexibilityPolytope δ (b k)) ∧
      (∀ i : ι, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde ∈
        flexibilityPolytope δ (h i)) ∧
      (∑ i : ι, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde) = u := by
  rcases mem_multiBatterySet_iff.mp hu with ⟨uTilde, huTilde, rfl⟩
  refine ⟨uTilde, huTilde, fun i ↦ ?_, (sum_disaggregateProfile_eq hμ hσ uTilde).symm⟩
  exact disaggregateProfile_mem_flexibilityPolytope δ (h i) b (fun k ↦ Λ k i) (γ i)
    (fun k ↦ Γ k i) (fun k ↦ hΛ_nonneg k i) (fun k ↦ hΛH k i) (hΛb i) huTilde

/-- Disaggregation directly from any `IsConvexProgramFeasible` solution tuple. -/
theorem exists_disaggregation_of_isConvexProgramFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ℕ} {δ : ℝ} {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    {γ : ι → Fin T → ℝ} {Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec : κ → Fin T → ℝ} {σ : κ → ℝ}
    {Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ)
    {u : Fin T → ℝ} (hu : u ∈ multiBatterySet δ b (∑ k : κ, μVec k) σ) :
    ∃ uTilde : κ → Fin T → ℝ,
      (∀ k : κ, uTilde k ∈ flexibilityPolytope δ (b k)) ∧
      (∀ i : ι, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde ∈
        flexibilityPolytope δ (h i)) ∧
      (∑ i : ι, disaggregateProfile (γ i) (fun k ↦ Γ k i) uTilde) = u := by
  rw [isConvexProgramFeasible_iff] at hfeas
  exact exists_disaggregation_of_mem_multiBatterySet δ h b (∑ k : κ, μVec k) σ Λ γ Γ
    hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2 hu

end Disaggregation

end Papers.arxiv_2304_06769
