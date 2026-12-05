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

public import Papers.arxiv_2304_06769.Approximation

/-!
# Exact Recovery Under Homothety and Redundant-Inequality Counterexample

This module formalizes the exact recovery results for the conservative convex program Eq. (24)
(`Approximation.tex`, line 112) together with the Case-1
source discrepancy analysis:

1. **Zero-objective exactness (`eq_of_isConvexProgramFeasible_of_objective_eq_zero`)**:
   any feasible solution of Eq. (24) with centroid base sets achieving zero surrogate objective
   recovers $\mathbb{B} = \mathbb{U}$ exactly.
2. **Exact recovery under RHS homothety (`homothetic_cluster_exact_recovery`,
   `homothetic_cluster_optimal_recovery`)**:
   when each right-hand side vector satisfies $h_i = H \gamma_i + \beta_i b_k$ ($\beta_i \ge 0$),
   an explicit feasible point attains zero objective and every global minimizer of Eq. (24)
   recovers $\mathbb{B} = \mathbb{U}$.
3. **Set-level homothety (`homothetic_cluster_exists_exact_feasible`,
   `homothetic_cluster_set_equality_minimizer_ne_counterexample`)**:
   under the set-equality condition $\mathbb{U}_i = \gamma_i + \beta_i \mathbb{B}_k$, Eq. (24)
   admits an exact-recovery feasible point, whereas a global minimizer need not achieve zero
   objective or recover $\mathbb{B} = \mathbb{U}$ when $h_i$ contains redundant inequalities
   that distort the centroid $b_k$.

## Main declarations

- `Papers.arxiv_2304_06769.eq_of_isConvexProgramFeasible_of_objective_eq_zero`
- `Papers.arxiv_2304_06769.homothetic_cluster_exact_recovery`
- `Papers.arxiv_2304_06769.homothetic_cluster_optimal_recovery`
- `Papers.arxiv_2304_06769.homothetic_cluster_exists_exact_feasible`
- `Papers.arxiv_2304_06769.homothetic_cluster_set_equality_minimizer_ne_counterexample`

## Source correspondence

- `Approximation.tex`: Section IV-B, exact recovery claim at
  line 112 for the convex program.

## Formalization Notes

- `Approximation.tex:112` (Case 1, repairable discrepancy): the
  claim that set homothety $\mathbb{U}_i = \gamma_i + \beta_i \mathbb{B}_k$ makes every solution
  of Eq. (24) recover $\mathbb{B} = \mathbb{U}$ fails when $h_i$ has redundant inequalities; see
  `homothetic_cluster_set_equality_minimizer_ne_counterexample` and repairs
  `homothetic_cluster_optimal_recovery` / `homothetic_cluster_exists_exact_feasible`. Logged in
  `README.md#formalization-notes`.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

section ExactRecovery

/-- If a feasible solution of Eq. (24) with centroid base sets achieves zero objective value, then
its multi-battery flexibility set equals the aggregate flexibility set exactly. -/
theorem eq_of_isConvexProgramFeasible_of_objective_eq_zero {ι κ : Type*} [Fintype ι]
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
      (fun k ↦ clusterCentroidRhs (C k) h) γ Γ μVec σ Λ)
    (hobj : convexProgramObjective NQ δ C
      (fun k ↦ clusterCentroidRhs (C k) h) μVec σ = 0) :
    multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : κ, μVec k) σ =
      aggregateFlexibilitySet δ h := by
  let b := fun k ↦ clusterCentroidRhs (C k) h
  have hB_ne : ∀ k : κ, (flexibilityPolytope δ (b k)).Nonempty :=
    fun k ↦ clusterBaseSet_nonempty (C k) (fun i _ ↦ hUne i)
  have hdist_le :=
    hausdorffDist_multiBatterySet_of_isConvexProgramFeasible NQ hNQ δ C h
      hUne hCk_ne hC_disj hC_cover hfeas
  rw [hobj, mul_zero] at hdist_le
  have hdist_zero :
      Metric.hausdorffDist (multiBatterySet δ b (∑ k : κ, μVec k) σ)
        (aggregateFlexibilitySet δ h) = 0 :=
    le_antisymm hdist_le Metric.hausdorffDist_nonneg
  have hMB_comp := isCompact_multiBatterySet δ b (∑ k : κ, μVec k) σ
  have hMB_ne := multiBatterySet_nonempty hB_ne (∑ k : κ, μVec k) σ
  have hU_comp := isCompact_aggregateFlexibilitySet δ h
  have hU_ne := aggregateFlexibilitySet_nonempty hUne
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hMB_comp hMB_ne hU_comp hU_ne]
    at hdist_zero
  have h1 : Metric.directedHausdorffDist (multiBatterySet δ b (∑ k : κ, μVec k) σ)
      (aggregateFlexibilitySet δ h) = 0 :=
    le_antisymm (le_trans (le_max_left _ _) hdist_zero.le) Metric.directedHausdorffDist_nonneg
  have h2 : Metric.directedHausdorffDist (aggregateFlexibilitySet δ h)
      (multiBatterySet δ b (∑ k : κ, μVec k) σ) = 0 :=
    le_antisymm (le_trans (le_max_right _ _) hdist_zero.le) Metric.directedHausdorffDist_nonneg
  exact Metric.eq_of_directedHausdorffDist_eq_zero hMB_comp hMB_ne hU_comp hU_ne h1 h2

/-- **Exact recovery for cluster-wise RHS-homothetic flexibility polytopes (`Approximation.tex`,
line 112).**
When each right-hand side vector satisfies $h_i = H \gamma_i + \beta_i b_k$ ($\beta_i \ge 0$) for
$i \in \mathcal{C}_k$ where $b_k = \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$, the
explicit tuple $(\gamma, \Gamma, \mu, \sigma, \Lambda)$ is feasible for Eq. (24), achieves zero
objective value, and recovers $\mathbb{B} = \mathbb{U}$ exactly. -/
theorem homothetic_cluster_exact_recovery {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (hNQ : NQ.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (β : ι → ℝ)
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hCk_ne : ∀ k : κ, (C k).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hβ_nonneg : ∀ i : ι, 0 ≤ β i)
    (hhom : ∀ k : κ, ∀ i ∈ C k,
      h i = batteryMatrix T δ *ᵥ γ i + β i • clusterCentroidRhs (C k) h) :
    let b := fun k ↦ clusterCentroidRhs (C k) h
    let μVec := fun k ↦ ∑ i ∈ C k, γ i
    let σ := fun k ↦ ∑ i ∈ C k, β i
    let Γ := fun k i ↦
      by classical exact if i ∈ C k then β i • (1 : Matrix (Fin T) (Fin T) ℝ) else 0
    let Λ := fun k i ↦
      by classical
         exact if i ∈ C k then β i • (1 : Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) else 0
    IsConvexProgramFeasible δ h b γ Γ μVec σ Λ ∧
      convexProgramObjective NQ δ C b μVec σ = 0 ∧
      multiBatterySet δ b (∑ k : κ, μVec k) σ = aggregateFlexibilitySet δ h := by
  classical
  dsimp only
  let b := fun k ↦ clusterCentroidRhs (C k) h
  let μVec := fun k ↦ ∑ i ∈ C k, γ i
  let σ := fun k ↦ ∑ i ∈ C k, β i
  let Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ :=
    fun k i ↦ if i ∈ C k then β i • (1 : Matrix (Fin T) (Fin T) ℝ) else 0
  let Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ :=
    fun k i ↦ if i ∈ C k then β i • (1 : Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ) else 0
  have hpart_unique : ∀ i : ι, ∃! k : κ, i ∈ C k := by
    intro i
    have hi : i ∈ Finset.univ.biUnion C := hC_cover ▸ Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨k₀, _, hk₀⟩
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    by_contra hne
    exact (Finset.disjoint_left.mp (hC_disj hne) hk hk₀)
  have hpart_sum : ∀ f : ι → Fin T → ℝ, (∑ k : κ, ∑ i ∈ C k, f i) = ∑ i : ι, f i := by
    intro f
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hk ↦ hC_disj hk), hC_cover]
  have hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ := by
    rw [isConvexProgramFeasible_iff]
    refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ hβ_nonneg i, hpart_sum γ, ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [Γ, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_smul, σ]
    · intro k i p q
      dsimp [Λ]
      split_ifs
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> positivity [hβ_nonneg i]
      · simp
    · intro k i
      dsimp [Λ, Γ]
      split_ifs <;> simp
    · intro i
      obtain ⟨k₀, hk₀_mem, hk₀_uniq⟩ := hpart_unique i
      have hsum_Λ : (∑ k : κ, Λ k i *ᵥ b k) = β i • b k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [Λ, hk₀_mem, smul_mulVec, one_mulVec]
        · intro k _ hk_ne
          have hik : i ∉ C k := fun hm ↦ hk_ne (hk₀_uniq k hm)
          simp [Λ, hik]
        · intro hk₀
          exact False.elim (hk₀ (Finset.mem_univ k₀))
      rw [hsum_Λ, hhom k₀ i hk₀_mem, add_sub_cancel_left]
  have hobj : convexProgramObjective NQ δ C b μVec σ = 0 := by
    rw [convexProgramObjective_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hzero :
        batteryMatrix T δ *ᵥ μVec k + (σ k - ((C k).card : ℝ)) • b k = 0 := by
      have hcard_b : ((C k).card : ℝ) • b k = ∑ i ∈ C k, h i :=
        card_smul_clusterCentroidRhs (hCk_ne k) h
      have hsum_h :
          (∑ i ∈ C k, h i) = batteryMatrix T δ *ᵥ μVec k + σ k • b k := by
        rw [Finset.sum_congr rfl (hhom k), Finset.sum_add_distrib, ← mulVec_sum,
          ← Finset.sum_smul]
      rw [sub_smul, ← add_sub_assoc, ← hsum_h, hcard_b, sub_self]
    rw [hzero, map_zero]
  exact ⟨hfeas, hobj,
    eq_of_isConvexProgramFeasible_of_objective_eq_zero NQ hNQ δ C h hUne hCk_ne hC_disj hC_cover
      hfeas hobj⟩

/-- **Global-minimizer exactness under RHS homothety (`Approximation.tex`, line 112 repair).**
Under the RHS-homothetic assumption $h_i = H \gamma_i + \beta_i b_k$ ($\beta_i \ge 0$), every
global minimizer of the convex program (Eq. (24)) achieves objective value $0$ and recovers
$\mathbb{B} = \mathbb{U}$ exactly. -/
theorem homothetic_cluster_optimal_recovery {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {T : ℕ} (NQ : Seminorm ℝ (Fin 4 × Fin T → ℝ)) (hNQ : NQ.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (β : ι → ℝ)
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hCk_ne : ∀ k : κ, (C k).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hβ_nonneg : ∀ i : ι, 0 ≤ β i)
    (hhom : ∀ k : κ, ∀ i ∈ C k,
      h i = batteryMatrix T δ *ᵥ γ i + β i • clusterCentroidRhs (C k) h)
    {γ' : ι → Fin T → ℝ} {Γ' : κ → ι → Matrix (Fin T) (Fin T) ℝ}
    {μVec' : κ → Fin T → ℝ} {σ' : κ → ℝ}
    {Λ' : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ}
    (hfeas' : IsConvexProgramFeasible δ h
      (fun k ↦ clusterCentroidRhs (C k) h) γ' Γ' μVec' σ' Λ')
    (hmin : ∀ γ₁ Γ₁ μVec₁ σ₁ Λ₁,
      IsConvexProgramFeasible δ h
        (fun k ↦ clusterCentroidRhs (C k) h) γ₁ Γ₁ μVec₁ σ₁ Λ₁ →
      convexProgramObjective NQ δ C (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' ≤
        convexProgramObjective NQ δ C (fun k ↦ clusterCentroidRhs (C k) h) μVec₁ σ₁) :
    convexProgramObjective NQ δ C (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' = 0 ∧
      multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : κ, μVec' k) σ' =
        aggregateFlexibilitySet δ h := by
  classical
  have hex := homothetic_cluster_exact_recovery NQ hNQ δ C h γ β hUne hCk_ne hC_disj hC_cover
    hβ_nonneg hhom
  dsimp only at hex
  have hle0 := hmin _ _ _ _ _ hex.1
  rw [hex.2.1] at hle0
  have hobj0 : convexProgramObjective NQ δ C
      (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' = 0 :=
    le_antisymm hle0 (convexProgramObjective_nonneg NQ δ C _ μVec' σ')
  exact ⟨hobj0, eq_of_isConvexProgramFeasible_of_objective_eq_zero NQ hNQ δ C h hUne
    hCk_ne hC_disj hC_cover hfeas' hobj0⟩

/-- **Existence of an exact-recovery feasible point under set homothety (`Approximation.tex`,
line 112).**
If each individual flexibility set satisfies the set-level homothety
$\mathbb{U}_i = \gamma_i + \beta_i \mathbb{B}_k$ ($\beta_i \ge 0$), then Eq. (24) admits a feasible
solution whose multi-battery set equals $\mathbb{U}$ exactly. -/
theorem homothetic_cluster_exists_exact_feasible {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {T : ℕ} (δ : ℝ) (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (γ : ι → Fin T → ℝ) (β : ι → ℝ)
    (hUne : ∀ i : ι, (flexibilityPolytope δ (h i)).Nonempty)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ)
    (hβ_nonneg : ∀ i : ι, 0 ≤ β i)
    (hset : ∀ k : κ, ∀ i ∈ C k,
      flexibilityPolytope δ (h i) =
        {γ i} + β i • flexibilityPolytope δ (clusterCentroidRhs (C k) h)) :
    let b := fun k ↦ clusterCentroidRhs (C k) h
    ∃ Γ μVec σ Λ,
      IsConvexProgramFeasible δ h b γ Γ μVec σ Λ ∧
      multiBatterySet δ b (∑ k : κ, μVec k) σ = aggregateFlexibilitySet δ h := by
  classical
  let b := fun k ↦ clusterCentroidRhs (C k) h
  let μVec : κ → Fin T → ℝ := fun k ↦ ∑ i ∈ C k, γ i
  let σ : κ → ℝ := fun k ↦ ∑ i ∈ C k, β i
  let Γ : κ → ι → Matrix (Fin T) (Fin T) ℝ :=
    fun k i ↦ if i ∈ C k then β i • (1 : Matrix (Fin T) (Fin T) ℝ) else 0
  have hBne : ∀ k : κ, (flexibilityPolytope δ (b k)).Nonempty :=
    fun k ↦ clusterBaseSet_nonempty (C k) (fun i _ ↦ hUne i)
  have hpart_unique : ∀ i : ι, ∃! k : κ, i ∈ C k := by
    intro i
    have hi : i ∈ Finset.univ.biUnion C := hC_cover ▸ Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨k₀, _, hk₀⟩
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hC_disj hne) hk hk₀
  have hind : ∀ i : ι,
      ({γ i} + (∑ k : κ, (Γ k i).mulVec '' flexibilityPolytope δ (b k)) ⊆
        flexibilityPolytope δ (h i)) := by
    intro i u hu
    obtain ⟨k₀, hk₀_mem, hk₀_uniq⟩ := hpart_unique i
    rw [hset k₀ i hk₀_mem]
    rw [Set.singleton_add, mem_image] at hu ⊢
    rcases hu with ⟨w, hw, rfl⟩
    rcases (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ (Γ k i).mulVec '' flexibilityPolytope δ (b k)) w).mp hw with ⟨g, hg, rfl⟩
    have hg0 : ∀ k : κ, k ≠ k₀ → g k = 0 := by
      intro k hk
      have hik : i ∉ C k := fun hm ↦ hk (hk₀_uniq k hm)
      rcases hg k (Finset.mem_univ k) with ⟨v, _, hv⟩
      simp [Γ, hik] at hv
      exact hv.symm
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hg0 k hk)
      (fun hk₀ ↦ False.elim (hk₀ (Finset.mem_univ _)))]
    rcases hg k₀ (Finset.mem_univ k₀) with ⟨v, hv, hgv⟩
    refine ⟨β i • v, ⟨v, hv, rfl⟩, ?_⟩
    simpa [Γ, hk₀_mem, smul_mulVec, one_mulVec] using hgv
  have hex_Λ : ∀ i : ι, ∃ Λi : κ → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ,
      (∀ k p q, 0 ≤ Λi k p q) ∧
      (∀ k, Λi k * batteryMatrix T δ = batteryMatrix T δ * Γ k i) ∧
      (∑ k : κ, Λi k *ᵥ b k) ≤ h i - batteryMatrix T δ *ᵥ γ i :=
    fun i ↦
      (individual_containment_iff_exists_lambda δ hBne (h i) (γ i) (fun k ↦ Γ k i)).mp (hind i)
  choose Λi hΛi_nonneg hΛi_eq hΛi_le using hex_Λ
  let Λ : κ → ι → Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ := fun k i ↦ Λi i k
  have hpart_sum : ∀ f : ι → Fin T → ℝ, (∑ k : κ, ∑ i ∈ C k, f i) = ∑ i : ι, f i := by
    intro f
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hk ↦ hC_disj hk), hC_cover]
  have hfeas : IsConvexProgramFeasible δ h b γ Γ μVec σ Λ := by
    rw [isConvexProgramFeasible_iff]
    refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ hβ_nonneg i, hpart_sum γ, ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [Γ, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_smul, σ]
    · intro k i p q
      exact hΛi_nonneg i k p q
    · intro k i
      exact hΛi_eq i k
    · intro i
      exact hΛi_le i
  refine ⟨Γ, μVec, σ, Λ, hfeas, Subset.antisymm
    (multiBatterySet_subset_of_isConvexProgramFeasible hfeas) ?_⟩
  intro u hu
  rw [← aggregateFlexibilitySet_eq_sum_clusters_of_partition δ C h hC_disj hC_cover] at hu
  rcases (mem_finset_sum_set_iff Finset.univ
    (fun k ↦ ∑ i ∈ C k, flexibilityPolytope δ (h i)) u).mp hu with ⟨uk, huk, rfl⟩
  have hex_vk : ∀ k : κ, ∃ v ∈ flexibilityPolytope δ (b k),
      μVec k + σ k • v = uk k := by
    intro k
    rcases (mem_finset_sum_set_iff (C k) (fun i ↦ flexibilityPolytope δ (h i)) (uk k)).mp
      (huk k (Finset.mem_univ k)) with ⟨fi, hfi, hsum_fi⟩
    have hex_w : ∀ i : C k, ∃ w ∈ flexibilityPolytope δ (b k), γ i.1 + β i.1 • w = fi i.1 := by
      intro i
      have hmem := hfi i.1 i.2
      rw [hset k i.1 i.2, Set.singleton_add, mem_image] at hmem
      rcases hmem with ⟨z, ⟨w, hw, rfl⟩, hwz⟩
      exact ⟨w, hw, hwz⟩
    choose wi hwi hfi_eq using hex_w
    by_cases hσ0 : σ k = 0
    · obtain ⟨v₀, hv₀⟩ := hBne k
      refine ⟨v₀, hv₀, ?_⟩
      have hβ0 : ∀ i ∈ C k, β i = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hβ_nonneg i) |>.mp hσ0
      rw [hσ0, zero_smul, add_zero, ← hsum_fi]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 := hfi_eq ⟨i, hi⟩
      rw [hβ0 i hi, zero_smul, add_zero] at h1
      exact h1
    · have hσ_pos : 0 < σ k :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hβ_nonneg i) (Ne.symm hσ0)
      let v : Fin T → ℝ := (σ k)⁻¹ • ∑ i ∈ C k, (if hi : i ∈ C k then β i • wi ⟨i, hi⟩ else 0)
      have hv_mem : v ∈ flexibilityPolytope δ (b k) := by
        have hconv := (convex_flexibilityPolytope δ (b k)).sum_mem
          (w := fun i ↦ β i / σ k) (z := fun i ↦ if hi : i ∈ C k then wi ⟨i, hi⟩ else 0)
          (fun i _ ↦ div_nonneg (hβ_nonneg i) hσ_pos.le)
          (by rw [← Finset.sum_div, div_self hσ0])
          (fun i hi ↦ by simp [hi, hwi ⟨i, hi⟩])
        simpa [v, div_eq_inv_mul, mul_smul, Finset.smul_sum, Finset.centerMass] using hconv
      refine ⟨v, hv_mem, ?_⟩
      rw [smul_inv_smul₀ hσ0, ← hsum_fi]
      have hsum_split :
          (∑ i ∈ C k, fi i) =
            (∑ i ∈ C k, γ i) + ∑ i ∈ C k, (if hi : i ∈ C k then β i • wi ⟨i, hi⟩ else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hi, (hfi_eq ⟨i, hi⟩).symm]
      exact hsum_split.symm
  choose v hv hv_eq using hex_vk
  rw [mem_multiBatterySet_iff]
  refine ⟨v, hv, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hv_eq k

private lemma batteryMatrix_one_mulVec (δ : ℝ) (u : Fin 1 → ℝ) (p : Fin 4) (t : Fin 1) :
    (batteryMatrix 1 δ *ᵥ u) (p, t) =
      match p with
      | 0 => δ * u 0
      | 1 => -(δ * u 0)
      | 2 => u 0
      | 3 => -u 0 := by
  obtain rfl : t = 0 := Subsingleton.elim t 0
  fin_cases p
  · change (batteryMatrix 1 δ *ᵥ u) (0, 0) = δ * u 0
    rw [batteryMatrix_mulVec_zero]
    simp [mulVec, dotProduct, cumulEnergyMatrix_apply]
  · change (batteryMatrix 1 δ *ᵥ u) (1, 0) = -(δ * u 0)
    rw [batteryMatrix_mulVec_one]
    simp [mulVec, dotProduct, cumulEnergyMatrix_apply]
  · change (batteryMatrix 1 δ *ᵥ u) (2, 0) = u 0
    rw [batteryMatrix_mulVec_two]
  · change (batteryMatrix 1 δ *ᵥ u) (3, 0) = -u 0
    rw [batteryMatrix_mulVec_three]

/-- **Case-1 Counterexample for `Approximation.tex:112` under set-level homothety.**
Even when every individual flexibility polytope $\mathbb{U}_i$ satisfies exact set equality
$\mathbb{U}_i = \gamma_i + \beta_i \mathbb{B}_k$ ($\beta_i \ge 0$), redundant inequalities in
$h_i$ can distort the centroid $b_k = \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$ so
that a global minimizer of the convex program Eq. (24) produces $\mathbb{B} \subsetneq \mathbb{U}$
rather than $\mathbb{B} = \mathbb{U}$. -/
theorem homothetic_cluster_set_equality_minimizer_ne_counterexample :
    ∃ (δ : ℝ) (h : Fin 2 → Fin 4 × Fin 1 → ℝ) (C : Fin 1 → Finset (Fin 2))
      (γ : Fin 2 → Fin 1 → ℝ) (β : Fin 2 → ℝ)
      (γ' : Fin 2 → Fin 1 → ℝ) (Γ' : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (μVec' : Fin 1 → Fin 1 → ℝ) (σ' : Fin 1 → ℝ)
      (Λ' : Fin 1 → Fin 2 → Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ),
      0 < δ ∧
      (∀ i : Fin 2, (flexibilityPolytope δ (h i)).Nonempty) ∧
      (∀ k : Fin 1, (C k).Nonempty) ∧
      (Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
      Finset.univ.biUnion C = Finset.univ ∧
      (∀ i : Fin 2, 0 ≤ β i) ∧
      (∀ k : Fin 1, ∀ i ∈ C k,
        flexibilityPolytope δ (h i) =
          {γ i} + β i • flexibilityPolytope δ (clusterCentroidRhs (C k) h)) ∧
      IsConvexProgramFeasible δ h (fun k ↦ clusterCentroidRhs (C k) h) γ' Γ' μVec' σ' Λ' ∧
      (∀ γ₁ Γ₁ μVec₁ σ₁ Λ₁,
        IsConvexProgramFeasible δ h (fun k ↦ clusterCentroidRhs (C k) h) γ₁ Γ₁ μVec₁ σ₁ Λ₁ →
        convexProgramObjective (normSeminorm ℝ (Fin 4 × Fin 1 → ℝ)) δ C
          (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' ≤
        convexProgramObjective (normSeminorm ℝ (Fin 4 × Fin 1 → ℝ)) δ C
          (fun k ↦ clusterCentroidRhs (C k) h) μVec₁ σ₁) ∧
      multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : Fin 1, μVec' k) σ' ≠
        aggregateFlexibilitySet δ h := by
  let δ : ℝ := 1
  let h : Fin 2 → Fin 4 × Fin 1 → ℝ := fun i p ↦
    match i, p.1 with
    | 0, 0 => 12
    | 0, 1 => 1000
    | 0, 2 => 1000
    | 0, 3 => -10
    | 1, 0 => 1000
    | 1, 1 => -10
    | 1, 2 => 12
    | 1, 3 => 1000
  let C : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let b0 : Fin 4 × Fin 1 → ℝ := clusterCentroidRhs (C 0) h
  let γ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 10 + 990 / 1001
  let β : Fin 2 → ℝ := fun _ ↦ 2 / 1001
  let γ' : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 10
  let Γ' : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let μVec' : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 20
  let σ' : Fin 1 → ℝ := fun _ ↦ 0
  let Λ' : Fin 1 → Fin 2 → Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ := fun _ _ ↦ 0
  have hb0_eval : ∀ t : Fin 1,
      b0 (0, t) = 506 ∧ b0 (1, t) = 495 ∧ b0 (2, t) = 506 ∧ b0 (3, t) = 495 := by
    intro t
    obtain rfl : t = 0 := Subsingleton.elim t 0
    simp only [b0, clusterCentroidRhs_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      C, h]
    norm_num
  have hUi_iff : ∀ (i : Fin 2) (u : Fin 1 → ℝ),
      u ∈ flexibilityPolytope δ (h i) ↔ 10 ≤ u 0 ∧ u 0 ≤ 12 := by
    intro i u
    rw [mem_flexibilityPolytope_iff]
    fin_cases i
    · constructor
      · intro hu
        have h0 := hu (0, 0)
        have h3 := hu (3, 0)
        rw [batteryMatrix_one_mulVec] at h0 h3
        dsimp [δ, h] at h0 h3
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h10, h12⟩ ⟨p, t⟩
        obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [batteryMatrix_one_mulVec]
        fin_cases p <;> dsimp [δ, h] <;> linarith
    · constructor
      · intro hu
        have h1 := hu (1, 0)
        have h2 := hu (2, 0)
        rw [batteryMatrix_one_mulVec] at h1 h2
        dsimp [δ, h] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h10, h12⟩ ⟨p, t⟩
        obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [batteryMatrix_one_mulVec]
        fin_cases p <;> dsimp [δ, h] <;> linarith
  have hB0_iff : ∀ v : Fin 1 → ℝ,
      v ∈ flexibilityPolytope δ b0 ↔ -495 ≤ v 0 ∧ v 0 ≤ 506 := by
    intro v
    obtain ⟨hb00, hb01, hb02, hb03⟩ := hb0_eval 0
    rw [mem_flexibilityPolytope_iff]
    constructor
    · intro hv
      have h0 := hv (0, 0)
      have h1 := hv (1, 0)
      rw [batteryMatrix_one_mulVec] at h0 h1
      dsimp [δ] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlow, hhigh⟩ ⟨p, t⟩
      obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [batteryMatrix_one_mulVec]
      fin_cases p <;> dsimp [δ]
      · linarith
      · linarith
      · linarith
      · linarith
  have hUne : ∀ i : Fin 2, (flexibilityPolytope δ (h i)).Nonempty :=
    fun i ↦ ⟨fun _ ↦ 10, (hUi_iff i _).mpr ⟨by norm_num, by norm_num⟩⟩
  have hset : ∀ k : Fin 1, ∀ i ∈ C k,
      flexibilityPolytope δ (h i) =
        {γ i} + β i • flexibilityPolytope δ (clusterCentroidRhs (C k) h) := by
    intro k i _
    obtain rfl : k = 0 := Subsingleton.elim k 0
    ext u
    rw [hUi_iff i u, Set.singleton_add, mem_image]
    constructor
    · rintro ⟨h10, h12⟩
      let v : Fin 1 → ℝ := fun _ ↦ (1001 / 2) * (u 0 - (10 + 990 / 1001))
      refine ⟨β i • v, ⟨v, (hB0_iff v).mpr ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩, rfl⟩,
        ?_⟩
      ext t
      obtain rfl : t = 0 := Subsingleton.elim t 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, β, v]
      ring
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨hv1, hv2⟩ := (hB0_iff v).mp hv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, β]
      exact ⟨by linarith, by linarith⟩
  have hfeas' : IsConvexProgramFeasible δ h (fun k ↦ clusterCentroidRhs (C k) h)
      γ' Γ' μVec' σ' Λ' := by
    rw [isConvexProgramFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, ?_, ?_, fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by simp [Λ', Γ'], fun i ↦ ?_⟩
    · ext t
      obtain rfl : t = 0 := Subsingleton.elim t 0
      simp [μVec', γ']
      norm_num
    · intro k; simp [σ', Γ']
    · intro ⟨p, t⟩
      obtain rfl : t = 0 := Subsingleton.elim t 0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_mulVec,
        smul_zero, Pi.zero_apply, Pi.sub_apply, sub_nonneg, Λ']
      have h10 : (fun _ : Fin 1 ↦ (10 : ℝ)) ∈ flexibilityPolytope δ (h i) :=
        (hUi_iff i _).mpr ⟨by norm_num, by norm_num⟩
      exact (mem_flexibilityPolytope_iff.mp h10) (p, 0)
  have hobj' :
      convexProgramObjective (normSeminorm ℝ (Fin 4 × Fin 1 → ℝ)) δ C
        (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' = 1010 := by
    rw [convexProgramObjective_def, Fin.sum_univ_one]
    change ‖batteryMatrix 1 δ *ᵥ μVec' 0 + (σ' 0 - ((C 0).card : ℝ)) • b0‖ = 1010
    have hval : ∀ p : Fin 4 × Fin 1,
        |(batteryMatrix 1 δ *ᵥ μVec' 0 + (σ' 0 - ((C 0).card : ℝ)) • b0) p| ≤ 1010 := by
      intro ⟨p, t⟩
      obtain rfl : t = 0 := Subsingleton.elim t 0
      obtain ⟨hb00, hb01, hb02, hb03⟩ := hb0_eval 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat, σ', zero_sub]
      rw [batteryMatrix_one_mulVec]
      fin_cases p <;> dsimp [δ, μVec'] <;>
        [rw [hb00]; rw [hb01]; rw [hb02]; rw [hb03]] <;> norm_num
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro p
      simpa [Real.norm_eq_abs] using hval p
    · have h1 := norm_le_pi_norm
        (batteryMatrix 1 δ *ᵥ μVec' 0 + (σ' 0 - ((C 0).card : ℝ)) • b0) (1, 0)
      obtain ⟨_, hb01, _, _⟩ := hb0_eval 0
      have hcoord :
          |(batteryMatrix 1 δ *ᵥ μVec' 0 + (σ' 0 - ((C 0).card : ℝ)) • b0) (1, 0)| = 1010 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C, Finset.card_univ, Fintype.card_fin,
          Nat.cast_ofNat, σ', zero_sub]
        rw [batteryMatrix_one_mulVec, hb01]
        dsimp [δ, μVec']
        norm_num
      rw [Real.norm_eq_abs, hcoord] at h1
      exact h1
  have hopt :
      ∀ γ₁ Γ₁ μVec₁ σ₁ Λ₁,
        IsConvexProgramFeasible δ h (fun k ↦ clusterCentroidRhs (C k) h) γ₁ Γ₁ μVec₁ σ₁ Λ₁ →
        convexProgramObjective (normSeminorm ℝ (Fin 4 × Fin 1 → ℝ)) δ C
          (fun k ↦ clusterCentroidRhs (C k) h) μVec' σ' ≤
        convexProgramObjective (normSeminorm ℝ (Fin 4 × Fin 1 → ℝ)) δ C
          (fun k ↦ clusterCentroidRhs (C k) h) μVec₁ σ₁ := by
    intro γ₁ Γ₁ μVec₁ σ₁ Λ₁ hfeas₁
    rw [hobj', convexProgramObjective_def, Fin.sum_univ_one]
    have hsub := multiBatterySet_subset_of_isConvexProgramFeasible hfeas₁
    have hv : (fun _ : Fin 1 ↦ (-495 : ℝ)) ∈ flexibilityPolytope δ b0 :=
      (hB0_iff _).mpr ⟨le_rfl, by norm_num⟩
    have hmem_B :
        ((∑ k : Fin 1, μVec₁ k) + σ₁ 0 • (fun _ : Fin 1 ↦ (-495 : ℝ))) ∈
          multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : Fin 1, μVec₁ k) σ₁ := by
      rw [mem_multiBatterySet_iff]
      exact ⟨fun _ _ ↦ -495, fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact hv,
        by simp⟩
    have hmem_U := hsub hmem_B
    rw [mem_aggregateFlexibilitySet_iff] at hmem_U
    rcases hmem_U with ⟨f, hf, hsum_f⟩
    have hf0 := ((hUi_iff 0 (f 0)).mp (hf 0)).1
    have hf1 := ((hUi_iff 1 (f 1)).mp (hf 1)).1
    have hlow20 : 20 ≤ μVec₁ 0 0 - 495 * σ₁ 0 := by
      have hcoord0 := congrFun hsum_f 0
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hcoord0
      linarith
    obtain ⟨_, hb01, _, _⟩ := hb0_eval 0
    have hcoord_val :
        (batteryMatrix 1 δ *ᵥ μVec₁ 0 + (σ₁ 0 - ((C 0).card : ℝ)) • b0) (1, 0) =
          -μVec₁ 0 0 + (σ₁ 0 - 2) * 495 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat]
      rw [batteryMatrix_one_mulVec, hb01]
      dsimp [δ]
      ring
    have h1010 :
        1010 ≤
          ‖batteryMatrix 1 δ *ᵥ μVec₁ 0 + (σ₁ 0 - ((C 0).card : ℝ)) • b0‖ := by
      have hle := norm_le_pi_norm
        (batteryMatrix 1 δ *ᵥ μVec₁ 0 + (σ₁ 0 - ((C 0).card : ℝ)) • b0) (1, 0)
      rw [hcoord_val, Real.norm_eq_abs] at hle
      have hneg : -μVec₁ 0 0 + (σ₁ 0 - 2) * 495 ≤ -1010 := by linarith
      exact le_trans (by linarith [neg_le_abs (-μVec₁ 0 0 + (σ₁ 0 - 2) * 495)]) hle
    exact h1010
  have hne_sets :
      multiBatterySet δ (fun k ↦ clusterCentroidRhs (C k) h) (∑ k : Fin 1, μVec' k) σ' ≠
        aggregateFlexibilitySet δ h := by
    intro heq
    have h24 : (fun _ : Fin 1 ↦ (24 : ℝ)) ∈ aggregateFlexibilitySet δ h := by
      rw [mem_aggregateFlexibilitySet_iff]
      refine ⟨fun _ _ ↦ 12, fun i ↦ (hUi_iff i _).mpr ⟨by norm_num, le_rfl⟩, ?_⟩
      ext t
      obtain rfl : t = 0 := Subsingleton.elim t 0
      simp
      norm_num
    rw [← heq, mem_multiBatterySet_iff] at h24
    rcases h24 with ⟨_, _, hsum⟩
    have h20 := congrFun hsum 0
    simp only [Fin.sum_univ_one, Pi.add_apply, σ', zero_smul, μVec',
      Pi.zero_apply, add_zero] at h20
    norm_num at h20
  refine ⟨δ, h, C, γ, β, γ', Γ', μVec', σ', Λ', by norm_num [δ], hUne,
    fun _ ↦ Finset.univ_nonempty, fun k₁ k₂ hne ↦ absurd (Subsingleton.elim k₁ k₂) hne,
    by simp [C], fun _ ↦ by norm_num [β], hset, hfeas', hopt, hne_sets⟩

end ExactRecovery

end Papers.arxiv_2304_06769
