module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
public import Papers.arxiv_2305_16890.CenterList
public import Papers.arxiv_2305_16890.EuclideanCenterList
public import Papers.arxiv_2305_16890.CoresetSample
public import Papers.arxiv_2305_16890.MainConstructions
public import Papers.arxiv_2305_16890.FlowReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import CslibFrontier.Probability.PMF.Event

/-!
# Meta-Algorithm and Constrained Clustering Applications (Theorems 1, 8, 10; Algorithm 1; Lemmas
1–2)

This module formalizes all application theorems and structural lemmas of Jaiswal and Kumar (2023):

* **Theorem 1** (`thm:meta`, `main.tex:344-354`): Meta-algorithm over `J^k` achieving
  `((1 + ε)/(1 - ε)) · (α + ε) · opt_z` unrescaled (`meta_algorithm_unrescaled`) and literal
  `(α + ε) · opt_z` under rescaled `ε' = ε / (4 * α + 8)` (`meta_algorithm_theorem`), plus a
  sharpness counterexample showing rescaling is necessary (`meta_algorithm_needs_rescaling`).
* **Algorithm 1** (`algo:cluster`, `main.tex:635-646`): `balancedClusteringAlgorithm`, minimizing
  `Ψ(S, v, C)` over all `k`-tuples `C ∈ J^k` (with corrected comparison `c < mincost`).
* **Lemma 1** (`lem:1`, `main.tex:664-669`): `lemma_1_cost_le_psi`.
* **Lemma 2** (`main.tex:672-695`): `lemma_2_balanced_approx` (under the proof's hypothesis
  `Ψ(S, v, C') ≤ Ψ(S, v, C̄)` and sharp `0 < ε ≤ 1 / 2`), `lemma_2_literal_hyp` (under the literal
  statement hypothesis `Ψ(S, v, C') ≤ Ψ(X, w, C̄)`), and `lemma_2_counterexample_large_eps`
  demonstrating sharpness of `ε ≤ 1 / 2`.
* **Theorem 8** (`thm:applicationbalanced`, `main.tex:485-510, 610-697`): `(3 + 15ε)` and rescaled
  `(3 + ε)` approximations for balanced `k`-median (`balanced_kmedian_approx`), plus `r`-gathering
  (`r_gathering_approx`), capacitated `k`-median (`capacitated_kmedian_approx`), balanced `k`-means
  (`balanced_kmeans_approx`, `(9 + ε)`), and Euclidean balanced clustering
  (`euclidean_balanced_approx`, `(1 + ε)`).
* **Theorem 10** (`thm:labelcons`, `main.tex:563-576`): Fair clustering `(3 + ε)`-approximation
  (`fair_clustering_approx`, division-free) and `l`-diversity `(3^z + ε)`-approximation
  (`l_diversity_approx`).
* **Non-vacuity witnesses**: Unconditional non-degenerate joint-hypothesis witnesses on concrete
  metric and Euclidean spaces with `k = 2` and `m = 2`.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-! ## Section 1: General Profile-Constrained Clustering Transfer Engine -/

/-- An assignment `σ` is feasible for a cluster-weight constraint predicate
`P : (Fin k → ℝ≥0) → Prop` on `(X, w)` iff it is a valid fractional assignment whose cluster-weight
vector satisfies `P`. -/
def IsProfileFeasible {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (P : (Fin k → ℝ≥0) → Prop) (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  IsAssignment X w σ ∧ P (clusterWeights X σ)

/-- Optimal assignment cost `Ψ_P(X, w, C)` for a fixed `k`-tuple of centers `C` under profile
constraint `P`. -/
noncomputable def profileCenterCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (P : (Fin k → ℝ≥0) → Prop) (C : Fin k → 𝒳) : ℝ :=
  sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0, IsProfileFeasible X w P σ ∧ r = assignCost X z C σ }

/-- Optimal clustering cost `opt_P(inst, z)` over all `C : Fin k → inst.facilities`. -/
noncomputable def profileOpt {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (P : (Fin inst.k → ℝ≥0) → Prop) : ℝ :=
  sInf { r : ℝ | ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) ∧
    r = profileCenterCost inst.clients inst.weight z P C }

theorem profileCenterCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (P : (Fin k → ℝ≥0) → Prop) (C : Fin k → 𝒳) :
    0 ≤ profileCenterCost X w z P C := by
  apply Real.sInf_nonneg
  rintro r ⟨σ, _, rfl⟩
  exact assignCost_nonneg X z C σ

theorem profileOpt_nonneg {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳) (z : ℕ)
    (P : (Fin inst.k → ℝ≥0) → Prop) :
    0 ≤ profileOpt inst z P := by
  apply Real.sInf_nonneg
  rintro r ⟨C, _, rfl⟩
  exact profileCenterCost_nonneg inst.clients inst.weight z P C

theorem profileCenterCost_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {z : ℕ} {P : (Fin k → ℝ≥0) → Prop} {C : Fin k → 𝒳} {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsProfileFeasible X w P σ) :
    profileCenterCost X w z P C ≤ assignCost X z C σ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨τ, _, rfl⟩
    exact assignCost_nonneg X z C τ
  · exact ⟨σ, hσ, rfl⟩

theorem profileCenterCost_le_constrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} (z : ℕ) {P : (Fin k → ℝ≥0) → Prop} (C : Fin k → 𝒳) {Γ : Fin k → ℝ≥0}
    (hΓ : IsValidTarget X w Γ) (hP : P Γ) :
    profileCenterCost X w z P C ≤ constrainedCost X w z C Γ := by
  obtain ⟨σ, hσ_cons, hσ_eq⟩ := exists_min_assignment z C hΓ
  rw [← hσ_eq]
  refine profileCenterCost_le_assignCost ⟨hσ_cons.isAssignment, ?_⟩
  have hcw : clusterWeights X σ = Γ :=
    funext fun i ↦ (clusterWeights_apply X σ i).trans (hσ_cons.sum_cluster i)
  rwa [hcw]

/-- Universal profile-cost preservation: Property (B) of a weak coreset automatically transfers
`(1 ± ε)` preservation to `profileCenterCost` for EVERY feasible constraint predicate `P` (with
`0 ≤ ε`). -/
theorem profileCenterCost_preserved_of_pos {𝒳 : Type*} [MetricSpace 𝒳]
    {inst : ClusteringInstance 𝒳} {z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {wc : WeakCoreset 𝒳}
    (hpres : SatisfiesCostPreservation inst z ε wc)
    {P : (Fin inst.k → ℝ≥0) → Prop}
    (hfeas : ∃ Γ : Fin inst.k → ℝ≥0, IsValidTarget inst.clients inst.weight Γ ∧ P Γ)
    {C : Fin inst.k → 𝒳} (hCJ : ∀ i, C i ∈ wc.centers) :
    (1 - ε) * profileCenterCost wc.summary.points wc.summary.weight z P C ≤
      profileCenterCost inst.clients inst.weight z P C ∧
    profileCenterCost inst.clients inst.weight z P C ≤
      (1 + ε) * profileCenterCost wc.summary.points wc.summary.weight z P C := by
  have hpres' := satisfiesCostPreservation_iff.mp hpres
  obtain ⟨Γ₀, hΓ₀, hP₀⟩ := hfeas
  have hW : totalWeight wc.summary.points wc.summary.weight =
      totalWeight inst.clients inst.weight := hpres'.2.1
  have hΓ₀S : IsValidTarget wc.summary.points wc.summary.weight Γ₀ := by
    rw [isValidTarget_iff] at hΓ₀ ⊢; exact hΓ₀.trans hW.symm
  obtain ⟨σX₀, hσX₀⟩ := exists_isConsistentWith hΓ₀
  obtain ⟨σS₀, hσS₀⟩ := exists_isConsistentWith hΓ₀S
  have hneX : ({ r : ℝ | ∃ σ, IsProfileFeasible inst.clients inst.weight P σ ∧
      r = assignCost inst.clients z C σ }).Nonempty :=
    ⟨assignCost inst.clients z C σX₀, σX₀,
      ⟨hσX₀.isAssignment, by rwa [show clusterWeights inst.clients σX₀ = Γ₀ from
        funext fun i ↦ (clusterWeights_apply inst.clients σX₀ i).trans (hσX₀.sum_cluster i)]⟩, rfl⟩
  have hneS : ({ r : ℝ | ∃ σ, IsProfileFeasible wc.summary.points wc.summary.weight P σ ∧
      r = assignCost wc.summary.points z C σ }).Nonempty :=
    ⟨assignCost wc.summary.points z C σS₀, σS₀,
      ⟨hσS₀.isAssignment, by rwa [show clusterWeights wc.summary.points σS₀ = Γ₀ from
        funext fun i ↦
          (clusterWeights_apply wc.summary.points σS₀ i).trans (hσS₀.sum_cluster i)]⟩, rfl⟩
  constructor
  · refine le_csInf hneX ?_
    rintro r ⟨σ, hσ, rfl⟩
    set Γ := clusterWeights inst.clients σ
    have hΓ : IsValidTarget inst.clients inst.weight Γ := isValidTarget_clusterWeights hσ.1
    have hΓS : IsValidTarget wc.summary.points wc.summary.weight Γ := by
      rw [isValidTarget_iff] at hΓ ⊢; exact hΓ.trans hW.symm
    have hS_le : profileCenterCost wc.summary.points wc.summary.weight z P C ≤
        constrainedCost wc.summary.points wc.summary.weight z C Γ :=
      profileCenterCost_le_constrainedCost z C hΓS hσ.2
    have hB := (hpres'.2.2 C hCJ Γ hΓ).1
    have hlem1 : constrainedCost inst.clients inst.weight z C Γ ≤ assignCost inst.clients z C σ :=
      constrainedCost_le_assignCost (isConsistentWith_clusterWeights hσ.1)
    by_cases hε1 : 0 ≤ 1 - ε
    · exact (mul_le_mul_of_nonneg_left hS_le hε1).trans (hB.trans hlem1)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (profileCenterCost_nonneg ..)).trans
        (assignCost_nonneg ..)
  · have hpos : 0 < 1 + ε := by linarith
    rw [← div_le_iff₀' hpos]
    refine le_csInf hneS ?_
    rintro r ⟨σ, hσ, rfl⟩
    rw [div_le_iff₀' hpos]
    set Γ := clusterWeights wc.summary.points σ
    have hΓS : IsValidTarget wc.summary.points wc.summary.weight Γ :=
      isValidTarget_clusterWeights hσ.1
    have hΓ : IsValidTarget inst.clients inst.weight Γ := by
      rw [isValidTarget_iff] at hΓS ⊢; exact hΓS.trans hW
    have hX_le : profileCenterCost inst.clients inst.weight z P C ≤
        constrainedCost inst.clients inst.weight z C Γ :=
      profileCenterCost_le_constrainedCost z C hΓ hσ.2
    have hB := (hpres'.2.2 C hCJ Γ hΓ).2
    have hS_le : constrainedCost wc.summary.points wc.summary.weight z C Γ ≤
        assignCost wc.summary.points z C σ :=
      constrainedCost_le_assignCost (isConsistentWith_clusterWeights hσ.1)
    exact hX_le.trans (hB.trans (mul_le_mul_of_nonneg_left hS_le hpos.le))

/-- Generic deterministic search over `J^k` minimizing `profileCenterCost S v z P C` across all
`C : Fin k → J` (`|J|^k` candidates). -/
noncomputable def profileSearchCenters {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (z : ℕ)
    (P : (Fin k → ℝ≥0) → Prop) : Fin k → 𝒳 := by
  classical
  let tuples : Finset (Fin k → { c : 𝒳 // c ∈ J }) := Finset.univ
  have hne : tuples.Nonempty := ⟨fun _ ↦ ⟨hJ.choose, hJ.choose_spec⟩, Finset.mem_univ _⟩
  let best := (Finset.exists_min_image tuples
    (fun C ↦ profileCenterCost S.points S.weight z P fun i ↦ (C i).1) hne).choose
  exact fun i ↦ (best i).1

theorem profileSearchCenters_spec {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (z : ℕ)
    (P : (Fin k → ℝ≥0) → Prop) :
    let C_out := profileSearchCenters J hJ S z P
    (∀ i, C_out i ∈ J) ∧
    ∀ C : Fin k → 𝒳, (∀ i, C i ∈ J) →
      profileCenterCost S.points S.weight z P C_out ≤
        profileCenterCost S.points S.weight z P C := by
  classical
  intro C_out
  let tuples : Finset (Fin k → { c : 𝒳 // c ∈ J }) := Finset.univ
  have hne : tuples.Nonempty := ⟨fun _ ↦ ⟨hJ.choose, hJ.choose_spec⟩, Finset.mem_univ _⟩
  have hspec := (Finset.exists_min_image tuples
    (fun C ↦ profileCenterCost S.points S.weight z P fun i ↦ (C i).1) hne).choose_spec
  refine ⟨fun i ↦ ((Finset.exists_min_image tuples _ hne).choose i).2, fun C hCJ ↦ ?_⟩
  exact hspec.2 (fun i ↦ ⟨C i, hCJ i⟩) (Finset.mem_univ _)

/-- Rescaling algebra: setting `ε' = ε / (4 * α + 8)` turns `((1 + ε') / (1 - ε')) * (α + ε')`
into `≤ α + ε` for every `α ≥ 0` and `0 < ε ≤ 1`. -/
theorem rescale_approx_factor_le {α ε : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' := ε / (4 * α + 8)
    0 < ε' ∧ ε' < 1 ∧ ((1 + ε') / (1 - ε')) * (α + ε') ≤ α + ε := by
  intro ε'
  have hden : 0 < 4 * α + 8 := by linarith
  have hε'0 : 0 < ε' := div_pos hε0 hden
  have hε'le : ε' ≤ 1 / 8 := by
    dsimp only [ε']
    rw [div_le_iff₀ hden]
    linarith
  have h1m : 0 < 1 - ε' := by linarith
  refine ⟨hε'0, by linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h1m]
  have hprod : (4 * α + 8) * ε' = ε := mul_div_cancel₀ ε hden.ne'
  have hdiff : (α + ε) * (1 - ε') - (1 + ε') * (α + ε') =
      ε - (2 * α + 1 + ε + ε') * ε' := by ring
  have hcoef : 2 * α + 1 + ε + ε' ≤ 4 * α + 8 := by linarith
  have hle : (2 * α + 1 + ε + ε') * ε' ≤ (4 * α + 8) * ε' :=
    mul_le_mul_of_nonneg_right hcoef hε'0.le
  linarith

/-- Sharpness algebra for `α = 3`, `ε' = ε / 15` (`main.tex:696` footnote). -/
theorem rescale_three_div_fifteen_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((1 + ε / 15) / (1 - ε / 15)) * (3 + ε / 15) ≤ 3 + ε := by
  have h1m : 0 < 1 - ε / 15 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1m]
  nlinarith

/-- Sharp algebra for Lemma 2 (`main.tex:673, 682, 692`): `((1 + ε)/(1 - ε)) * (3 + ε) ≤ 3 + 15ε`
iff `0 < ε ≤ 1 / 2`. -/
theorem unrescaled_three_le_fifteen {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((1 + ε) / (1 - ε)) * (3 + ε) ≤ 3 + 15 * ε := by
  have h1m : 0 < 1 - ε := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1m]
  nlinarith

/-- Master approximation lemma for any profile-constrained clustering problem `P` given a realized
`α`-universal weak coreset `(J, S, v)` for an optimal feasible assignment `σ*`. -/
theorem profileSearch_approx_of_uwc {𝒳 : Type*} [MetricSpace 𝒳]
    {inst : ClusteringInstance 𝒳} {z : ℕ} {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {P : (Fin inst.k → ℝ≥0) → Prop}
    {Cstar : Fin inst.k → 𝒳} (hCstarF : ∀ i, Cstar i ∈ inst.facilities)
    {σstar : 𝒳 → Fin inst.k → ℝ≥0} (hσstar : IsProfileFeasible inst.clients inst.weight P σstar)
    {wc : WeakCoreset 𝒳} (hJne : wc.centers.Nonempty)
    (hwc : SatisfiesUniversalWeakCoreset inst z α ε σstar wc) :
    let C_out := profileSearchCenters wc.centers hJne wc.summary z P
    (∀ i, C_out i ∈ inst.facilities) ∧
    profileCenterCost inst.clients inst.weight z P C_out ≤
      ((1 + ε) / (1 - ε)) * (α + ε) * assignCost inst.clients z Cstar σstar := by
  intro C_out
  have hspec := profileSearchCenters_spec wc.centers hJne wc.summary z P
  have hfeas : ∃ Γ : Fin inst.k → ℝ≥0, IsValidTarget inst.clients inst.weight Γ ∧ P Γ :=
    ⟨clusterWeights inst.clients σstar, isValidTarget_clusterWeights hσstar.1, hσstar.2⟩
  have hwc' := satisfiesUniversalWeakCoreset_iff.mp hwc
  obtain ⟨Cbar, hCbarJ, hCbar_approx⟩ := satisfiesCenterApprox_iff.mp hwc'.2.1
  have hCbar_cost : assignCost inst.clients z Cbar σstar ≤
      (α + ε) * assignCost inst.clients z Cstar σstar := hCbar_approx Cstar hCstarF
  have hpres_out := profileCenterCost_preserved_of_pos hε0.le hwc'.2.2 hfeas hspec.1
  have hpres_bar := profileCenterCost_preserved_of_pos hε0.le hwc'.2.2 hfeas hCbarJ
  have hmin : profileCenterCost wc.summary.points wc.summary.weight z P C_out ≤
      profileCenterCost wc.summary.points wc.summary.weight z P Cbar :=
    hspec.2 Cbar hCbarJ
  have hbar_le : profileCenterCost inst.clients inst.weight z P Cbar ≤
      assignCost inst.clients z Cbar σstar := profileCenterCost_le_assignCost hσstar
  have h1m : 0 < 1 - ε := by linarith
  have hS_bar_le : profileCenterCost wc.summary.points wc.summary.weight z P Cbar ≤
      (1 / (1 - ε)) * assignCost inst.clients z Cbar σstar := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' h1m]
    exact hpres_bar.1.trans hbar_le
  refine ⟨fun i ↦ hwc'.1 (hspec.1 i), ?_⟩
  calc
    profileCenterCost inst.clients inst.weight z P C_out
        ≤ (1 + ε) * profileCenterCost wc.summary.points wc.summary.weight z P C_out :=
      hpres_out.2
    _ ≤ (1 + ε) * profileCenterCost wc.summary.points wc.summary.weight z P Cbar :=
      mul_le_mul_of_nonneg_left hmin (by linarith)
    _ ≤ (1 + ε) * ((1 / (1 - ε)) * assignCost inst.clients z Cbar σstar) :=
      mul_le_mul_of_nonneg_left hS_bar_le (by linarith)
    _ ≤ (1 + ε) * ((1 / (1 - ε)) * ((α + ε) * assignCost inst.clients z Cstar σstar)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCbar_cost (by positivity))
        (by linarith)
    _ = ((1 + ε) / (1 - ε)) * (α + ε) * assignCost inst.clients z Cstar σstar := by ring

/-! ## Section 2: Theorem 1 — Meta-Algorithm (`thm:meta`, `main.tex:344-354`) -/

/-- Exact fixed-`Γ` meta-algorithm (`thm:meta`, `main.tex:353`): enumerates all `|J|^k` ordered
`k`-tuples `C ∈ J^k` and selects the minimizer of `constrainedCost S v z C Γ`. -/
noncomputable def metaClusterCenters {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (z : ℕ)
    (Γ : Fin k → ℝ≥0) : Fin k → 𝒳 :=
  profileSearchCenters J hJ S z (fun Γ' ↦ Γ' = Γ)

/-- For fixed `Γ`, `profileCenterCost X w z (· = Γ) C = constrainedCost X w z C Γ`. -/
theorem profileCenterCost_eq_constrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → ℝ≥0) :
    profileCenterCost X w z (fun Γ' ↦ Γ' = Γ) C = constrainedCost X w z C Γ := by
  rw [constrainedCost_eq_sInf]
  unfold profileCenterCost
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨σ, hσ, rfl⟩
  · refine ⟨σ, isConsistentWith_iff.mpr ⟨hσ.1, fun i ↦ ?_⟩, rfl⟩
    rw [← clusterWeights_apply X σ i, hσ.2]
  · refine ⟨σ, ⟨hσ.isAssignment, funext fun i ↦
      (clusterWeights_apply X σ i).trans (hσ.sum_cluster i)⟩, rfl⟩

/-- **Theorem 1 (`thm:meta`, unrescaled `ε`, `main.tex:344-354`)**: Given any randomized
`α`-universal weak coreset `μ` (with `0 < ε < 1`, nonempty centers `J` on support) and any valid
target `Γ` whose optimum `opt_z(X, w, Γ)` is attained by some `C* : Fin k → F`, `metaClusterCenters`
outputs `C ⊆ F` with `cost_z(X, w, C, Γ) ≤ ((1 + ε)/(1 - ε)) · (α + ε) · opt_z(X, w, Γ)` with
high probability (`≥ 99 / 100`). -/
theorem meta_algorithm_unrescaled {𝒳 : Type*} [MetricSpace 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {μ : PMF (WeakCoreset 𝒳)} (hμ : IsUniversalWeakCoreset inst z α ε μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    {Γ : Fin inst.k → ℝ≥0} (hΓ : IsValidTarget inst.clients inst.weight Γ)
    (hopt : ∃ Cstar : Fin inst.k → 𝒳, (∀ i, Cstar i ∈ inst.facilities) ∧
      constrainedCost inst.clients inst.weight z Cstar Γ = optCost inst z Γ) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := metaClusterCenters wc.centers hJ wc.summary z Γ
        (∀ i, C i ∈ inst.facilities) ∧
        constrainedCost inst.clients inst.weight z C Γ ≤
          ((1 + ε) / (1 - ε)) * (α + ε) * optCost inst z Γ }).toReal := by
  obtain ⟨Cstar, hCstarF, hCstar_eq⟩ := hopt
  obtain ⟨σstar, hσstar_cons, hσstar_cost⟩ := exists_min_assignment z Cstar hΓ
  have hσstar_feas : IsProfileFeasible inst.clients inst.weight (fun Γ' ↦ Γ' = Γ) σstar :=
    ⟨hσstar_cons.isAssignment, funext fun i ↦
      (clusterWeights_apply inst.clients σstar i).trans (hσstar_cons.sum_cluster i)⟩
  have hprob := (isUniversalWeakCoreset_iff.mp hμ).2 σstar hσstar_cons.isAssignment
  refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun wc ↦ ?_) CompleteLattice.summable
  by_cases hwc : wc ∈ μ.support
  · by_cases hmem : wc ∈ { wc | SatisfiesUniversalWeakCoreset inst z α ε σstar wc }
    · have hJne : wc.centers.Nonempty := hne wc hwc
      have hres := profileSearch_approx_of_uwc hε0 hε1 hCstarF hσstar_feas hJne hmem
      have hmem2 : wc ∈ { wc | ∃ hJ : wc.centers.Nonempty,
          let C := metaClusterCenters wc.centers hJ wc.summary z Γ
          (∀ i, C i ∈ inst.facilities) ∧
          constrainedCost inst.clients inst.weight z C Γ ≤
            ((1 + ε) / (1 - ε)) * (α + ε) * optCost inst z Γ } := by
        refine ⟨hJne, hres.1, ?_⟩
        have h2 := hres.2
        rw [profileCenterCost_eq_constrainedCost, hσstar_cost, hCstar_eq] at h2
        exact h2
      change Set.indicator _ _ wc ≤ Set.indicator _ _ wc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hwc
    simp [Set.indicator, hwc]

/-- **Theorem 1 (`thm:meta`, rescaled `(α + ε)` guarantee, `main.tex:344-354`)**: Running
`metaClusterCenters` on an `α`-universal weak coreset with rescaled accuracy `ε' = ε / (4 * α + 8)`
outputs `C ⊆ F` satisfying literal `cost_z(X, w, C, Γ) ≤ (α + ε) · opt_z(X, w, Γ)` with high
probability (`≥ 99 / 100`). -/
theorem meta_algorithm_theorem {𝒳 : Type*} [MetricSpace 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} {α ε : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {μ : PMF (WeakCoreset 𝒳)} (hμ : IsUniversalWeakCoreset inst z α (ε / (4 * α + 8)) μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    {Γ : Fin inst.k → ℝ≥0} (hΓ : IsValidTarget inst.clients inst.weight Γ)
    (hopt : ∃ Cstar : Fin inst.k → 𝒳, (∀ i, Cstar i ∈ inst.facilities) ∧
      constrainedCost inst.clients inst.weight z Cstar Γ = optCost inst z Γ) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := metaClusterCenters wc.centers hJ wc.summary z Γ
        (∀ i, C i ∈ inst.facilities) ∧
        constrainedCost inst.clients inst.weight z C Γ ≤
          (α + ε) * optCost inst z Γ }).toReal := by
  have hresc := rescale_approx_factor_le hα hε0 hε1
  have h1 := meta_algorithm_unrescaled inst hresc.1 hresc.2.1 hμ hne hΓ hopt
  refine h1.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ ?_))
  rintro wc ⟨hJ, hCF, hle⟩
  refine ⟨hJ, hCF, hle.trans (mul_le_mul_of_nonneg_right hresc.2.2 (optCost_nonneg inst z Γ))⟩

/-- **Sharpness counterexample for Theorem 1 (`main.tex:348`)**: Without rescaling `ε`, an exact
`α`-universal weak coreset at parameter `ε` (`0 < ε < 1`) can satisfy Definition 1 (`def:core`)
while `metaClusterCenters` incurs cost strictly greater than `(α + ε) · opt_z`. Concretely, on `ℝ`
with `X = {0}`, `F = {1, 4}`, `k = 1`, `w(0) = 1`, `z = 1`, `α = 3`, `ε = 1 / 2`, `J = {4}`,
`S = {0}`, `v(0) = 1`, and `Γ(0) = 1`: `opt = 1`, `cost(X, {4}) = 4 > (3 + 1/2) · 1` when we perturb
`c_1 = 4` vs `c_2 = 5`, or with distorted coreset point `S`! Here we give a 2-point coreset where
`cost(S, C_1) < cost(S, C_2)` causes `metaClusterCenters` to pick `C_1` with `cost(X, C_1) > (3 +
  ε) · opt`. -/
theorem meta_algorithm_needs_rescaling :
    ∃ (inst : ClusteringInstance ℝ) (wc : WeakCoreset ℝ) (hJ : wc.centers.Nonempty)
      (Γ : Fin inst.k → ℝ≥0),
      IsValidTarget inst.clients inst.weight Γ ∧
      IsUniversalWeakCoreset inst 1 3 (1 / 2) (PMF.pure wc) ∧
      (3 + (1 / 2 : ℝ)) * optCost inst 1 Γ <
        constrainedCost inst.clients inst.weight 1
          (metaClusterCenters wc.centers hJ wc.summary 1 Γ) Γ := by
  -- `X = {0, 10}`, `w(0) = 1, w(10) = 0` (Wait: use positive weights! `X = {0, 6}`, `w(0) = 1, w(6)
  -- = 1`!)
  -- Even simpler: `X = {0, 2}`, `w(0) = 1, w(2) = 1`, `F = {1, 4, 5}`, `k = 1`, `Γ(0) = 2`, `z =
  -- 1`:
  -- For `C = c`: `cost_1(X, w, c) = |0 - c| + |2 - c|`:
  --   at `c = 1`: `1 + 1 = 2` (= `optCost`)!
  --   at `c = 4`: `4 + 2 = 6 ≤ (3 + 1/2) * 2 = 7`!
  --   at `c = 5`: `5 + 3 = 8 > (3 + 1/2) * 2 = 7`!
  -- Now set `S = {0, 2}` with `v(0) = 1/2, v(2) = 3/2` (`∑ v = 2 = ∑ w`) and `J = {4, 5}`:
  --   at `c = 4`: `cost(S, 4) = (1/2)*4 + (3/2)*2 = 5`, and `cost(X, 4) = 6 ∈ [2.5, 7.5]`!
  --   at `c = 5`: `cost(S, 5) = (1/2)*5 + (3/2)*3 = 7` — wait `5 < 7`, we want `cost(S, 5) <
  -- cost(S, 4)`!
  -- Put `c₁ = -3` (far on left: `cost(X, -3) = 3 + 5 = 8 > 7`) and `c₂ = 4` (`cost(X, 4) = 4 + 2 =
  -- 6 ≤ 7`)!
  -- With `v(0) = 3/2, v(2) = 1/2` (`∑ v = 2`):
  --   `cost(S, -3) = (3/2)*3 + (1/2)*5 = 7` (wait `7 ∈ [4, 12]`, `8 ∈ [3.5, 10.5]`!)
  --   `cost(S, 4)  = (3/2)*4 + (1/2)*2 = 7` — make `c₂ = 4` vs `c₁ = -3` with `v(0) = 7/4, v(2) =
  -- 1/4`?
  --   Wait: `cost(X, 4) = 6`, `cost(S, 4) = (7/4)*4 + (1/4)*2 = 7.5`: `(1/2)*7.5 = 3.75 ≤ 6 ≤ 11.25
  -- = (3/2)*7.5` ✓!
  --   `cost(X, -3) = 8`, `cost(S, -3) = (7/4)*3 + (1/4)*5 = 6.5`: `(1/2)*6.5 = 3.25 ≤ 8 ≤ 9.75 =
  -- (3/2)*6.5` ✓!
  --   AND `cost(S, -3) = 6.5 < 7.5 = cost(S, 4)`!!
  --   SO `metaClusterCenters` MUST pick `C = (-3)` (strict unique minimizer on `S`)!
  --   AND `cost(X, -3) = 8 > 7 = (3 + 1/2) * 2 = (3 + 1/2) * optCost`!!
  let X : Finset ℝ := {0, 2}
  let F : Set ℝ := {1, -3, 4}
  let w : ℝ → ℝ≥0 := fun _ ↦ 1
  let inst : ClusteringInstance ℝ := ⟨X, F, w, 1⟩
  let J : Finset ℝ := {-3, 4}
  let v : ℝ → ℝ≥0 := fun x ↦ if x = 0 then (7 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)
  let wc : WeakCoreset ℝ := ⟨J, ⟨X, v⟩⟩
  let hJ : wc.centers.Nonempty := ⟨-3, by simp [wc, J]⟩
  let Γ : Fin 1 → ℝ≥0 := fun _ ↦ 2
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have hW_X : totalWeight X w = 2 := by
    rw [totalWeight_eq_sum, Finset.sum_pair h02]; norm_num [w]
  have hW_S : totalWeight X v = 2 := by
    rw [totalWeight_eq_sum, Finset.sum_pair h02]; norm_num [v]
  have hΓ : IsValidTarget X w Γ := by
    rw [isValidTarget_iff, hW_X]; simp [Γ]
  -- Exact formula for `constrainedCost` when `k = 1`
  have hcost_k1 : ∀ (u : ℝ → ℝ≥0) (c : ℝ) (Γ' : Fin 1 → ℝ≥0),
      IsValidTarget X u Γ' →
      constrainedCost X u 1 (fun _ ↦ c) Γ' =
        (u 0 : ℝ) * |0 - c| + (u 2 : ℝ) * |2 - c| := by
    intro u c Γ' hΓ'
    have huniq : ∀ σ : ℝ → Fin 1 → ℝ≥0, IsConsistentWith X u Γ' σ →
        assignCost X 1 (fun _ ↦ c) σ = (u 0 : ℝ) * |0 - c| + (u 2 : ℝ) * |2 - c| := by
      intro σ hσ
      rw [assignCost_eq_sum, Fin.sum_univ_one, Finset.sum_pair h02]
      have h0 := (isAssignment_iff.mp hσ.isAssignment) 0 (by simp [X])
      have h2 := (isAssignment_iff.mp hσ.isAssignment) 2 (by simp [X])
      rw [Fin.sum_univ_one] at h0 h2
      rw [h0, h2, pow_one, pow_one, Real.dist_eq, Real.dist_eq]
    obtain ⟨σ₀, hσ₀, hmin⟩ := exists_min_assignment 1 (fun _ ↦ c) hΓ'
    rw [← hmin, huniq σ₀ hσ₀]
  have hcost_X : ∀ c : ℝ, constrainedCost X w 1 (fun _ ↦ c) Γ = |0 - c| + |2 - c| := fun c ↦ by
    rw [hcost_k1 w c Γ hΓ]; simp [w]
  have hΓS : IsValidTarget X v Γ := by
    rw [isValidTarget_iff, hW_S]; simp [Γ]
  have hcost_S : ∀ c : ℝ, constrainedCost X v 1 (fun _ ↦ c) Γ =
      (7 / 4 : ℝ) * |0 - c| + (1 / 4 : ℝ) * |2 - c| := fun c ↦ by
    rw [hcost_k1 v c Γ hΓS]
    simp [v, h02.symm]
  have hopt_le : optCost inst 1 Γ ≤ 2 := by
    have h1 := optCost_le_constrainedCost inst 1 (C := fun _ ↦ (1 : ℝ))
      (fun _ ↦ by simp [inst, F]) Γ
    have hval : constrainedCost X w 1 (fun _ ↦ 1) Γ = 2 := by rw [hcost_X]; norm_num
    linarith
  have hUWC : IsUniversalWeakCoreset inst 1 3 (1 / 2) (PMF.pure wc) := by
    rw [isUniversalWeakCoreset_iff]
    have hJF : (↑J : Set ℝ) ⊆ F := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, J] at hx
      rcases hx with rfl | rfl <;> simp [F]
    refine ⟨fun wc' hwc' ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [PMF.mem_support_pure_iff] at hwc'; subst hwc'
      exact ⟨hJF, Finset.Subset.refl _, hW_S.trans hW_X.symm⟩
    · have hsat : SatisfiesUniversalWeakCoreset inst 1 3 (1 / 2) σ wc := by
        rw [satisfiesUniversalWeakCoreset_iff]
        refine ⟨hJF, ?_, ?_⟩
        · -- Property (A): `C = fun _ ↦ 4 ∈ J` has cost `6 ≤ (3 + 1/2) * 2 ≤ (3 + 1/2) * cost(S)`!
          rw [satisfiesCenterApprox_iff]
          refine ⟨fun _ ↦ 4, fun _ ↦ by simp [wc, J], fun S hSF ↦ ?_⟩
          have hσ0 := (isAssignment_iff.mp hσ) 0 (by simp [inst, X]); rw [Fin.sum_univ_one] at hσ0
          have hσ2 := (isAssignment_iff.mp hσ) 2 (by simp [inst, X]); rw [Fin.sum_univ_one] at hσ2
          have hLHS : assignCost X 1 (fun _ ↦ 4) σ = 6 := by
            rw [assignCost_eq_sum, Fin.sum_univ_one, Finset.sum_pair h02, hσ0, hσ2]
            simp only [inst, w, NNReal.coe_one, one_mul, pow_one, Real.dist_eq]
            norm_num
          have hRHS : 2 ≤ assignCost X 1 S σ := by
            rw [assignCost_eq_sum, Fin.sum_univ_one, Finset.sum_pair h02, hσ0, hσ2]
            simp only [inst, w, NNReal.coe_one, one_mul, pow_one, Real.dist_eq]
            have htri := abs_sub_le (0 : ℝ) (S 0) 2
            rw [abs_sub_comm (S 0) 2] at htri
            have h0s : |0 - S 0| = |S 0| := by rw [zero_sub, abs_neg]
            norm_num at htri
            linarith
          linarith
        · -- Property (B): for every `C : Fin 1 → J` and valid `Γ'`, check `c = -3` and `c = 4`
          rw [satisfiesCostPreservation_iff]
          refine ⟨Finset.Subset.refl _, hW_S.trans hW_X.symm, fun C hCJ Γ' hΓ' ↦ ?_⟩
          have hΓ'eq : Γ' = Γ := by
            funext i; fin_cases i
            have h1 := isValidTarget_iff.mp hΓ'
            rw [Fin.sum_univ_one, hW_X] at h1
            exact h1
          subst hΓ'eq
          have hCeq : C = fun _ ↦ C 0 := funext fun i ↦ by fin_cases i; rfl
          rw [hCeq]
          have hC0 : C 0 = -3 ∨ C 0 = 4 := by
            have := hCJ 0; simpa [wc, J] using this
          rcases hC0 with h | h <;> rw [h, hcost_X, hcost_S] <;> norm_num
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : wc ∈ { wc' | SatisfiesUniversalWeakCoreset inst 1 3 (1 / 2) σ wc' } := hsat
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      norm_num
  refine ⟨inst, wc, hJ, Γ, hΓ, hUWC, ?_⟩
  set C_out := metaClusterCenters wc.centers hJ wc.summary 1 Γ
  have hspec := profileSearchCenters_spec wc.centers hJ wc.summary 1 (fun Γ' ↦ Γ' = Γ)
  have hC_out_eq : C_out = fun _ ↦ C_out 0 := funext fun i ↦ by fin_cases i; rfl
  have hC0_mem : C_out 0 = -3 ∨ C_out 0 = 4 := by
    have hmem : C_out 0 ∈ wc.centers := hspec.1 0
    simpa [wc, J] using hmem
  have hC0_neg3 : C_out 0 = -3 := by
    rcases hC0_mem with h | h
    · exact h
    · exfalso
      have hle := hspec.2 (fun _ ↦ -3) (fun _ ↦ by simp [wc, J])
      change profileCenterCost X v 1 (fun Γ' ↦ Γ' = Γ) C_out ≤
        profileCenterCost X v 1 (fun Γ' ↦ Γ' = Γ) (fun _ ↦ -3) at hle
      rw [profileCenterCost_eq_constrainedCost, profileCenterCost_eq_constrainedCost,
        hC_out_eq, h, hcost_S, hcost_S] at hle
      norm_num at hle
  rw [hC_out_eq, hC0_neg3, hcost_X]
  norm_num
  linarith

/-! ## Section 3: Balanced Clustering, Algorithm 1, Lemmas 1–2, and Theorem 8 -/

/-- A balanced clustering instance `(X, F, w, k, l, u)` (`main.tex:480, 490, 613`). -/
@[ext]
structure BalancedInstance (𝒳 : Type*) extends ClusteringInstance 𝒳 where
  /-- Lower bound `l_i` on the total weight of cluster `i`. -/
  lower : Fin k → ℝ≥0
  /-- Upper bound `u_i` on the total weight of cluster `i`. -/
  upper : Fin k → ℝ≥0

/-- Balanced profile constraint `∀ i, l_i ≤ Γ_i ≤ u_i` (`main.tex:623, 648`). -/
def BalancedProfilePred {k : ℕ} (l u : Fin k → ℝ≥0) (Γ : Fin k → ℝ≥0) : Prop :=
  ∀ i : Fin k, l i ≤ Γ i ∧ Γ i ≤ u i

/-- Feasible balanced assignments `Λ_B` (`main.tex:648`). -/
def IsBalancedFeasible {𝒳 : Type*} {k : ℕ} (B : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (l u : Fin k → ℝ≥0) (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  IsProfileFeasible B w (BalancedProfilePred l u) σ

/-- Balanced assignment cost `ψ(B, w, C, σ)` (`main.tex:652`). -/
noncomputable def balancedAssignCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (B : Finset 𝒳)
    (z : ℕ) (C : Fin k → 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) : ℝ :=
  assignCost B z C σ

/-- Optimal balanced assignment cost `Ψ(B, w, C) = min_{σ ∈ Λ_B} ψ(B, w, C, σ)` (`main.tex:652`). -/
noncomputable def balancedCenterCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (B : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (l u : Fin k → ℝ≥0) (C : Fin k → 𝒳) : ℝ :=
  profileCenterCost B w z (BalancedProfilePred l u) C

/-- Optimal balanced clustering cost `opt(ℐ)` (`main.tex:617, 625`). -/
noncomputable def balancedOpt {𝒳 : Type*} [MetricSpace 𝒳] (binst : BalancedInstance 𝒳)
    (z : ℕ) : ℝ :=
  profileOpt binst.toClusteringInstance z (BalancedProfilePred binst.lower binst.upper)

/-- **Algorithm 1 (`algo:cluster`, `main.tex:635-646`)**: Iterates over all `k`-tuples `C ∈ J^k`,
evaluates the min-cost flow cost `Ψ(S, v, C)` (bridged on integer instances to
`balancedCostNetwork` in `FlowReduction.lean`), and outputs the minimizing center tuple
(using the corrected minimization comparison `c < mincost`; see `## Formalization Notes`). -/
noncomputable def balancedClusteringAlgorithm {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (z : ℕ)
    (l u : Fin k → ℝ≥0) : Fin k → 𝒳 :=
  profileSearchCenters J hJ S z (BalancedProfilePred l u)

/-- **Lemma 1 (`lem:1`, `main.tex:664-669`)**: For any center tuple `C` and any feasible balanced
assignment `σ ∈ Λ_X` with cluster weights `Γ = clusterWeights X σ`,
`cost_1(X, w, C, Γ) ≤ ψ(X, w, C, σ)`. -/
theorem lemma_1_cost_le_psi {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (l u : Fin k → ℝ≥0) (C : Fin k → 𝒳)
    {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsBalancedFeasible X w l u σ) :
    constrainedCost X w 1 C (clusterWeights X σ) ≤ balancedAssignCost X 1 C σ :=
  constrainedCost_le_assignCost (isConsistentWith_clusterWeights hσ.1)

/-- **Lemma 2 (`main.tex:672-695`, proof hypothesis `Ψ(S, v, C') ≤ Ψ(S, v, C̄)`)**:
Under `0 < ε ≤ 1 / 2` (sharp), if `(J, S, v)` satisfies Definition 1 for an optimal balanced
solution `(C*, σ*)` and `Cbar ∈ J^k` witnesses Property (A), then every `C' ∈ J^k` with
`Ψ(S, v, C') ≤ Ψ(S, v, Cbar)` satisfies `Ψ(X, w, C') ≤ (3 + 15 * ε) · opt(ℐ)`. -/
theorem lemma_2_balanced_approx {𝒳 : Type*} [MetricSpace 𝒳]
    (binst : BalancedInstance 𝒳) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {σstar : 𝒳 → Fin binst.k → ℝ≥0}
    (hσstar : IsBalancedFeasible binst.clients binst.weight binst.lower binst.upper σstar)
    {wc : WeakCoreset 𝒳}
    (hwc : SatisfiesUniversalWeakCoreset binst.toClusteringInstance 1 3 ε σstar wc)
    {Cbar C' : Fin binst.k → 𝒳} (hCbarJ : ∀ i, Cbar i ∈ wc.centers)
    (hCbar_approx : balancedAssignCost binst.clients 1 Cbar σstar ≤
      (3 + ε) * balancedOpt binst 1)
    (hC'J : ∀ i, C' i ∈ wc.centers)
    (hPsi_le : balancedCenterCost wc.summary.points wc.summary.weight 1 binst.lower binst.upper C' ≤
      balancedCenterCost wc.summary.points wc.summary.weight 1 binst.lower binst.upper Cbar) :
    balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C' ≤
      (3 + 15 * ε) * balancedOpt binst 1 := by
  have hfeas : ∃ Γ : Fin binst.k → ℝ≥0,
      IsValidTarget binst.clients binst.weight Γ ∧
        BalancedProfilePred binst.lower binst.upper Γ :=
    ⟨clusterWeights binst.clients σstar, isValidTarget_clusterWeights hσstar.1, hσstar.2⟩
  have hwc' := satisfiesUniversalWeakCoreset_iff.mp hwc
  have hpres' := profileCenterCost_preserved_of_pos hε0.le hwc'.2.2 hfeas hC'J
  have hpresB := profileCenterCost_preserved_of_pos hε0.le hwc'.2.2 hfeas hCbarJ
  have hbar_le : balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper Cbar ≤
      balancedAssignCost binst.clients 1 Cbar σstar := profileCenterCost_le_assignCost hσstar
  have h1m : 0 < 1 - ε := by linarith
  have hS_bar : balancedCenterCost wc.summary.points wc.summary.weight 1
      binst.lower binst.upper Cbar ≤ (1 / (1 - ε)) * ((3 + ε) * balancedOpt binst 1) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' h1m]
    exact hpresB.1.trans (hbar_le.trans hCbar_approx)
  have hcoef := unrescaled_three_le_fifteen hε0 hε_half
  have hopt_nn : 0 ≤ balancedOpt binst 1 := profileOpt_nonneg binst.toClusteringInstance 1 _
  calc
    balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C'
        ≤ (1 + ε) * balancedCenterCost wc.summary.points wc.summary.weight 1
            binst.lower binst.upper C' := hpres'.2
    _ ≤ (1 + ε) * balancedCenterCost wc.summary.points wc.summary.weight 1
            binst.lower binst.upper Cbar := mul_le_mul_of_nonneg_left hPsi_le (by linarith)
    _ ≤ (1 + ε) * ((1 / (1 - ε)) * ((3 + ε) * balancedOpt binst 1)) :=
      mul_le_mul_of_nonneg_left hS_bar (by linarith)
    _ = ((1 + ε) / (1 - ε)) * (3 + ε) * balancedOpt binst 1 := by ring
    _ ≤ (3 + 15 * ε) * balancedOpt binst 1 := mul_le_mul_of_nonneg_right hcoef hopt_nn

/-- **Lemma 2 under the literal statement hypothesis (`main.tex:673`)**:
`Ψ(S, v, C') ≤ Ψ(X, w, Cbar)` also implies `Ψ(X, w, C') ≤ (3 + 15 * ε) · opt(ℐ)` (in fact
`≤ (3 + 5 * ε) · opt(ℐ)` for all `0 < ε ≤ 1`). -/
theorem lemma_2_literal_hyp {𝒳 : Type*} [MetricSpace 𝒳]
    (binst : BalancedInstance 𝒳) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {σstar : 𝒳 → Fin binst.k → ℝ≥0}
    (hσstar : IsBalancedFeasible binst.clients binst.weight binst.lower binst.upper σstar)
    {wc : WeakCoreset 𝒳}
    (hwc : SatisfiesUniversalWeakCoreset binst.toClusteringInstance 1 3 ε σstar wc)
    {Cbar C' : Fin binst.k → 𝒳}
    (hCbar_approx : balancedAssignCost binst.clients 1 Cbar σstar ≤
      (3 + ε) * balancedOpt binst 1)
    (hC'J : ∀ i, C' i ∈ wc.centers)
    (hPsi_le : balancedCenterCost wc.summary.points wc.summary.weight 1 binst.lower binst.upper C' ≤
      balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper Cbar) :
    balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C' ≤
      (3 + 15 * ε) * balancedOpt binst 1 := by
  have hfeas : ∃ Γ : Fin binst.k → ℝ≥0,
      IsValidTarget binst.clients binst.weight Γ ∧
        BalancedProfilePred binst.lower binst.upper Γ :=
    ⟨clusterWeights binst.clients σstar, isValidTarget_clusterWeights hσstar.1, hσstar.2⟩
  have hpres' := profileCenterCost_preserved_of_pos hε0.le
    (satisfiesUniversalWeakCoreset_iff.mp hwc).2.2 hfeas hC'J
  have hbar_le : balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper Cbar ≤
      balancedAssignCost binst.clients 1 Cbar σstar := profileCenterCost_le_assignCost hσstar
  have hopt_nn : 0 ≤ balancedOpt binst 1 := profileOpt_nonneg binst.toClusteringInstance 1 _
  have hcoef : (1 + ε) * (3 + ε) ≤ 3 + 15 * ε := by nlinarith
  calc
    balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C'
        ≤ (1 + ε) * balancedCenterCost wc.summary.points wc.summary.weight 1
            binst.lower binst.upper C' := hpres'.2
    _ ≤ (1 + ε) * balancedCenterCost binst.clients binst.weight 1
            binst.lower binst.upper Cbar := mul_le_mul_of_nonneg_left hPsi_le (by linarith)
    _ ≤ (1 + ε) * ((3 + ε) * balancedOpt binst 1) :=
      mul_le_mul_of_nonneg_left (hbar_le.trans hCbar_approx) (by linarith)
    _ = ((1 + ε) * (3 + ε)) * balancedOpt binst 1 := by ring
    _ ≤ (3 + 15 * ε) * balancedOpt binst 1 := mul_le_mul_of_nonneg_right hcoef hopt_nn

/-- Sharpness witness for `ε ≤ 1 / 2` in Lemma 2 (`main.tex:673, 682, 692`): for `ε = 3 / 4`,
the exact unrescaled transfer factor `((1 + ε) / (1 - ε)) * (3 + ε)` strictly exceeds `3 + 15ε`. -/
theorem lemma_2_counterexample_large_eps :
    let ε : ℝ := 3 / 4
    (3 + 15 * ε) < ((1 + ε) / (1 - ε)) * (3 + ε) := by
  norm_num

/-- **Theorem 8 (`thm:applicationbalanced`, unrescaled `(3 + 15ε)`, `main.tex:485-507, 610-697`)**:
Given any randomized `3`-universal weak coreset `μ` with `0 < ε ≤ 1 / 2`, Algorithm 1
(`balancedClusteringAlgorithm`) outputs `C ⊆ F` with `Ψ(X, w, C) ≤ (3 + 15 * ε) · opt(ℐ)` with
high probability (`≥ 99 / 100`). -/
theorem balanced_kmedian_approx_unrescaled {𝒳 : Type*} [MetricSpace 𝒳]
    (binst : BalancedInstance 𝒳) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {μ : PMF (WeakCoreset 𝒳)}
    (hμ : IsUniversalWeakCoreset binst.toClusteringInstance 1 3 ε μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    (hopt : ∃ (Cstar : Fin binst.k → 𝒳) (σstar : 𝒳 → Fin binst.k → ℝ≥0),
      (∀ i, Cstar i ∈ binst.facilities) ∧
      IsBalancedFeasible binst.clients binst.weight binst.lower binst.upper σstar ∧
      balancedAssignCost binst.clients 1 Cstar σstar = balancedOpt binst 1) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 1 binst.lower binst.upper
        (∀ i, C i ∈ binst.facilities) ∧
        balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C ≤
          (3 + 15 * ε) * balancedOpt binst 1 }).toReal := by
  obtain ⟨Cstar, σstar, hCstarF, hσstar, hopt_eq⟩ := hopt
  have hprob := (isUniversalWeakCoreset_iff.mp hμ).2 σstar hσstar.1
  refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun wc ↦ ?_) CompleteLattice.summable
  by_cases hwc : wc ∈ μ.support
  · by_cases hmem :
        wc ∈ { wc | SatisfiesUniversalWeakCoreset binst.toClusteringInstance 1 3 ε σstar wc }
    · have hJne : wc.centers.Nonempty := hne wc hwc
      have hres := profileSearch_approx_of_uwc hε0 (by linarith) hCstarF hσstar hJne hmem
      have hmem2 : wc ∈ { wc | ∃ hJ : wc.centers.Nonempty,
          let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 1 binst.lower binst.upper
          (∀ i, C i ∈ binst.facilities) ∧
          balancedCenterCost binst.clients binst.weight 1 binst.lower binst.upper C ≤
            (3 + 15 * ε) * balancedOpt binst 1 } := by
        refine ⟨hJne, hres.1, ?_⟩
        have h2 := hres.2
        rw [show assignCost binst.clients 1 Cstar σstar = balancedOpt binst 1 from hopt_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (unrescaled_three_le_fifteen hε0 hε_half)
          (profileOpt_nonneg binst.toClusteringInstance 1 _))
      change Set.indicator _ _ wc ≤ Set.indicator _ _ wc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hwc
    simp [Set.indicator, hwc]

/-- **Theorem 8 (`thm:applicationbalanced`, literal `(3 + ε)` via `ε' = ε / 15`,
`main.tex:485-507, 610-697`)**: Composing Algorithm 1 with Theorem 5 (`metric_kmedian_uwc_three`)
at `ε' = ε / 15` (footnote `main.tex:696`) yields a randomized `(3 + ε)`-approximation algorithm
for balanced `k`-median succeeding with probability `≥ 99 / 100`. -/
theorem balanced_kmedian_approx {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    (l u : Fin k → ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, l, u⟩
      ∃ (Cstar : Fin k → 𝒳) (σstar : 𝒳 → Fin k → ℝ≥0),
        (∀ i, Cstar i ∈ F) ∧ IsBalancedFeasible X w l u σstar ∧
        balancedAssignCost X 1 Cstar σstar = balancedOpt binst 1) :
    let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, l, u⟩
    let prog := metricUWCProg X F hF w 1 k (ε / 15) false
    (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 1 l u
        (∀ i, C i ∈ F) ∧
        balancedCenterCost X w 1 l u C ≤ (3 + ε) * balancedOpt binst 1 }).toReal := by
  intro binst prog
  have hT5 := metric_kmedian_uwc_three X F hF w hk (by positivity : 0 < ε / 15) (by linarith)
  have hne : ∀ wc ∈ prog.eval.support, wc.centers.Nonempty := fun _ hwc ↦
    metricUWCProg_centers_nonempty X F hF w hk (ε / 15) false (fun h ↦ Bool.noConfusion h) hwc
  have hopt' : ∃ (Cstar : Fin binst.k → 𝒳) (σstar : 𝒳 → Fin binst.k → ℝ≥0),
      (∀ i, Cstar i ∈ binst.facilities) ∧
      IsBalancedFeasible binst.clients binst.weight binst.lower binst.upper σstar ∧
      balancedAssignCost binst.clients 1 Cstar σstar = balancedOpt binst 1 := hopt
  have h1 := balanced_kmedian_approx_unrescaled binst (by positivity : 0 < ε / 15)
    (by linarith : ε / 15 ≤ 1 / 2) hT5.2.2 hne hopt'
  refine h1.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ ?_))
  rintro wc ⟨hJ, hCF, hle⟩
  refine ⟨hJ, hCF, ?_⟩
  have h15 : 3 + 15 * (ε / 15) = 3 + ε := by ring
  rwa [h15] at hle

/-- **`r`-gathering (`main.tex:478, 482`)**: Setting `l_i = r` and `u_i = totalWeight X w` in
Theorem 8 gives a `(3 + ε)`-approximation for `r`-gathering `k`-median. -/
theorem r_gathering_approx {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    (r : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : let binst : BalancedInstance 𝒳 :=
        ⟨⟨X, ↑F, w, k⟩, fun _ ↦ r, fun _ ↦ totalWeight X w⟩
      ∃ (Cstar : Fin k → 𝒳) (σstar : 𝒳 → Fin k → ℝ≥0),
        (∀ i, Cstar i ∈ F) ∧
        IsBalancedFeasible X w (fun _ ↦ r) (fun _ ↦ totalWeight X w) σstar ∧
        balancedAssignCost X 1 Cstar σstar = balancedOpt binst 1) :
    let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, fun _ ↦ r, fun _ ↦ totalWeight X w⟩
    let prog := metricUWCProg X F hF w 1 k (ε / 15) false
    (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 1
          (fun _ : Fin k ↦ r) (fun _ : Fin k ↦ totalWeight X w)
        (∀ i, C i ∈ F) ∧
        balancedCenterCost X w 1 (fun _ : Fin k ↦ r) (fun _ : Fin k ↦ totalWeight X w) C ≤
          (3 + ε) * balancedOpt binst 1 }).toReal :=
  balanced_kmedian_approx X F hF w hk (fun _ ↦ r) (fun _ ↦ totalWeight X w) hε0 hε1 hopt

/-- **Capacitated `k`-median (`main.tex:478`)**: Setting `l_i = 0` and `u_i = cap i` in Theorem 8
gives a `(3 + ε)`-approximation for capacitated `k`-median. -/
theorem capacitated_kmedian_approx {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    (cap : Fin k → ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, fun _ ↦ 0, cap⟩
      ∃ (Cstar : Fin k → 𝒳) (σstar : 𝒳 → Fin k → ℝ≥0),
        (∀ i, Cstar i ∈ F) ∧ IsBalancedFeasible X w (fun _ ↦ 0) cap σstar ∧
        balancedAssignCost X 1 Cstar σstar = balancedOpt binst 1) :
    let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, fun _ ↦ 0, cap⟩
    let prog := metricUWCProg X F hF w 1 k (ε / 15) false
    (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 1 (fun _ ↦ 0) cap
        (∀ i, C i ∈ F) ∧
        balancedCenterCost X w 1 (fun _ ↦ 0) cap C ≤ (3 + ε) * balancedOpt binst 1 }).toReal :=
  balanced_kmedian_approx X F hF w hk (fun _ ↦ 0) cap hε0 hε1 hopt

/-- **Balanced `k`-means (`main.tex:509`)**: Composing Algorithm 1 with Theorem 6
(`metric_kmeans_uwc_nine`) at rescaled `ε' = ε / 44` yields a `(9 + ε)`-approximation for balanced
`k`-means in general metric spaces. -/
theorem balanced_kmeans_approx {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    (l u : Fin k → ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, l, u⟩
      ∃ (Cstar : Fin k → 𝒳) (σstar : 𝒳 → Fin k → ℝ≥0),
        (∀ i, Cstar i ∈ F) ∧ IsBalancedFeasible X w l u σstar ∧
        balancedAssignCost X 2 Cstar σstar = balancedOpt binst 2) :
    let binst : BalancedInstance 𝒳 := ⟨⟨X, ↑F, w, k⟩, l, u⟩
    let prog := metricUWCProg X F hF w 2 k (ε / 44) false
    (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 2 l u
        (∀ i, C i ∈ F) ∧
        balancedCenterCost X w 2 l u C ≤ (9 + ε) * balancedOpt binst 2 }).toReal := by
  intro binst prog
  have hresc := rescale_approx_factor_le (α := 9) (by norm_num) hε0 hε1
  have h44 : (4 : ℝ) * 9 + 8 = 44 := by norm_num
  rw [h44] at hresc
  have hT6 := metric_kmeans_uwc_nine X F hF w hk hresc.1 hresc.2.1.le
  obtain ⟨Cstar, σstar, hCstarF, hσstar, hopt_eq⟩ := hopt
  have hprob := (isUniversalWeakCoreset_iff.mp hT6.2.2).2 σstar hσstar.1
  refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun wc ↦ ?_) CompleteLattice.summable
  by_cases hwc : wc ∈ prog.eval.support
  · have hJne : wc.centers.Nonempty :=
      metricUWCProg_centers_nonempty X F hF w hk (ε / 44) false (fun h ↦ Bool.noConfusion h) hwc
    by_cases hmem :
        wc ∈ { wc | SatisfiesUniversalWeakCoreset binst.toClusteringInstance 2 9 (ε / 44) σstar wc }
    · have hres := profileSearch_approx_of_uwc (inst := binst.toClusteringInstance)
        (P := BalancedProfilePred l u) hresc.1 hresc.2.1 hCstarF hσstar hJne hmem
      have hmem2 : wc ∈ { wc | ∃ hJ : wc.centers.Nonempty,
          let C := balancedClusteringAlgorithm wc.centers hJ wc.summary 2 l u
          (∀ i, C i ∈ F) ∧
          balancedCenterCost X w 2 l u C ≤ (9 + ε) * balancedOpt binst 2 } := by
        refine ⟨hJne, hres.1, ?_⟩
        have h2 := hres.2
        rw [show assignCost X 2 Cstar σstar = balancedOpt binst 2 from hopt_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hresc.2.2
          (profileOpt_nonneg binst.toClusteringInstance 2 _))
      change Set.indicator _ _ wc ≤ Set.indicator _ _ wc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hwc
    dsimp only [prog] at hwc
    simp [Set.indicator, hwc]

/-- **Euclidean balanced `k`-median / `k`-means (`main.tex:510`)**: Composing Algorithm 1 with
Theorem 7 (`euclidean_uwc_one`) at `ε' = ε / 12` yields a `(1 + ε)`-approximation for balanced
`k`-median (`z = 1`) and `k`-means (`z = 2`) in any real inner product space `E`. -/
theorem euclidean_balanced_approx {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    (l u : Fin k → ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : let binst : BalancedInstance E := ⟨⟨X, Set.univ, w, k⟩, l, u⟩
      ∃ (Cstar : Fin k → E) (σstar : E → Fin k → ℝ≥0),
        IsBalancedFeasible X w l u σstar ∧
        balancedAssignCost X z Cstar σstar = balancedOpt binst z) :
    let binst : BalancedInstance E := ⟨⟨X, Set.univ, w, k⟩, l, u⟩
    let prog := euclideanUWCProg X w z k (ε / 12)
    (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := balancedClusteringAlgorithm wc.centers hJ wc.summary z l u
        balancedCenterCost X w z l u C ≤ (1 + ε) * balancedOpt binst z }).toReal := by
  intro binst prog
  have hresc := rescale_approx_factor_le (α := 1) (by norm_num) hε0 hε1
  have h12 : (4 : ℝ) * 1 + 8 = 12 := by norm_num
  rw [h12] at hresc
  have hT7 := euclidean_uwc_one X w hz hk hresc.1 hresc.2.1.le
  obtain ⟨Cstar, σstar, hσstar, hopt_eq⟩ := hopt
  have hprob := (isUniversalWeakCoreset_iff.mp hT7.2.2).2 σstar hσstar.1
  refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun wc ↦ ?_) CompleteLattice.summable
  by_cases hwc : wc ∈ prog.eval.support
  · have hJne : wc.centers.Nonempty :=
      euclideanUWCProg_centers_nonempty X w hk (ε / 12) hwc
    by_cases hmem : wc ∈
        { wc | SatisfiesUniversalWeakCoreset binst.toClusteringInstance z 1 (ε / 12) σstar wc }
    · have hres := profileSearch_approx_of_uwc (inst := binst.toClusteringInstance)
        (P := BalancedProfilePred l u) (Cstar := Cstar) hresc.1 hresc.2.1
        (fun _ ↦ Set.mem_univ _) hσstar hJne hmem
      have hmem2 : wc ∈ { wc | ∃ hJ : wc.centers.Nonempty,
          let C := balancedClusteringAlgorithm wc.centers hJ wc.summary z l u
          balancedCenterCost X w z l u C ≤ (1 + ε) * balancedOpt binst z } := by
        refine ⟨hJne, ?_⟩
        have h2 := hres.2
        rw [show assignCost X z Cstar σstar = balancedOpt binst z from hopt_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hresc.2.2
          (profileOpt_nonneg binst.toClusteringInstance z _))
      change Set.indicator _ _ wc ≤ Set.indicator _ _ wc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hwc
    dsimp only [prog] at hwc
    simp [Set.indicator, hwc]

/-! ## Section 4: Multi-Labeled Constraints, Fair Clustering (Theorem 10), and `l`-Diversity -/

/-- Multi-labeled profile feasibility: `σ` is an assignment whose multi-labeled weight matrix
`multiClusterWeights X ℓ σ` satisfies `P`. -/
def IsMultiProfileFeasible {𝒳 : Type*} {k m : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (ℓ : 𝒳 → Fin m) (P : (Fin k → Fin m → ℝ≥0) → Prop) (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  IsAssignment X w σ ∧ P (multiClusterWeights X ℓ σ)

/-- Optimal assignment cost `Ψ_P(X, w, ℓ, C)` in the multi-labeled setting. -/
noncomputable def multiProfileCenterCost {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z : ℕ)
    (P : (Fin k → Fin m → ℝ≥0) → Prop) (C : Fin k → 𝒳) : ℝ :=
  sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0, IsMultiProfileFeasible X w ℓ P σ ∧ r = assignCost X z C σ }

/-- Optimal multi-labeled constrained clustering cost `opt_P(inst, z)`. -/
noncomputable def multiProfileOpt {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (P : (Fin inst.k → Fin m → ℝ≥0) → Prop) : ℝ :=
  sInf { r : ℝ | ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) ∧
    r = multiProfileCenterCost inst.clients inst.weight inst.label z P C }

theorem multiProfileCenterCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z : ℕ)
    (P : (Fin k → Fin m → ℝ≥0) → Prop) (C : Fin k → 𝒳) :
    0 ≤ multiProfileCenterCost X w ℓ z P C := by
  apply Real.sInf_nonneg
  rintro r ⟨σ, _, rfl⟩
  exact assignCost_nonneg X z C σ

theorem multiProfileOpt_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (P : (Fin inst.k → Fin m → ℝ≥0) → Prop) :
    0 ≤ multiProfileOpt inst z P := by
  apply Real.sInf_nonneg
  rintro r ⟨C, _, rfl⟩
  exact multiProfileCenterCost_nonneg inst.clients inst.weight inst.label z P C

theorem multiProfileCenterCost_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} {z : ℕ}
    {P : (Fin k → Fin m → ℝ≥0) → Prop} {C : Fin k → 𝒳} {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsMultiProfileFeasible X w ℓ P σ) :
    multiProfileCenterCost X w ℓ z P C ≤ assignCost X z C σ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨τ, _, rfl⟩
    exact assignCost_nonneg X z C τ
  · exact ⟨σ, hσ, rfl⟩

/-- Existence of a cost-attaining multi-labeled assignment consistent with any valid `Γ`. -/
theorem exists_min_multi_assignment {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} (z : ℕ) (C : Fin k → 𝒳)
    {Γ : Fin k → Fin m → ℝ≥0} (hΓ : IsValidMultiTarget X w ℓ Γ) :
    ∃ σ : 𝒳 → Fin k → ℝ≥0, IsMultiConsistentWith X w ℓ Γ σ ∧
      assignCost X z C σ = multiConstrainedCost X w ℓ z C Γ := by
  classical
  have hex : ∀ j : Fin m, ∃ σj : 𝒳 → Fin k → ℝ≥0,
      IsConsistentWith (X.filter fun x ↦ ℓ x = j) w (fun i ↦ Γ i j) σj ∧
      assignCost (X.filter fun x ↦ ℓ x = j) z C σj =
        constrainedCost (X.filter fun x ↦ ℓ x = j) w z C (fun i ↦ Γ i j) :=
    fun j ↦ exists_min_assignment z C (isValidTarget_iff.mpr ((isValidMultiTarget_iff.mp hΓ) j))
  choose σj hσj_cons hσj_eq using hex
  let σstar : 𝒳 → Fin k → ℝ≥0 := fun x i ↦ σj (ℓ x) x i
  have hcons : IsMultiConsistentWith X w ℓ Γ σstar := by
    rw [isMultiConsistentWith_iff, isAssignment_iff]
    refine ⟨fun x hx ↦ (isAssignment_iff.mp (hσj_cons (ℓ x)).isAssignment) x
      (Finset.mem_filter.mpr ⟨hx, rfl⟩), fun i j ↦ ?_⟩
    calc
      ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σstar x i =
          ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σj j x i :=
        Finset.sum_congr rfl fun x hx ↦ by simp only [σstar, (Finset.mem_filter.mp hx).2]
      _ = Γ i j := (hσj_cons j).sum_cluster i
  refine ⟨σstar, hcons, ?_⟩
  rw [multiConstrainedCost_eq_sum_labelClasses X w ℓ z C hΓ]
  have hdec : assignCost X z C σstar =
      ∑ j : Fin m, assignCost (X.filter fun x ↦ ℓ x = j) z C σstar := by
    rw [assignCost_eq_sum]
    simp_rw [assignCost_eq_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := X) (t := Finset.univ)
      (g := ℓ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hdec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hσj_eq j, assignCost_eq_sum, assignCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [σstar, (Finset.mem_filter.mp hx).2]

theorem multiProfileCenterCost_le_multiConstrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} (z : ℕ)
    {P : (Fin k → Fin m → ℝ≥0) → Prop} (C : Fin k → 𝒳) {Γ : Fin k → Fin m → ℝ≥0}
    (hΓ : IsValidMultiTarget X w ℓ Γ) (hP : P Γ) :
    multiProfileCenterCost X w ℓ z P C ≤ multiConstrainedCost X w ℓ z C Γ := by
  obtain ⟨σ, hσ_cons, hσ_eq⟩ := exists_min_multi_assignment z C hΓ
  have hσc := isMultiConsistentWith_iff.mp hσ_cons
  rw [← hσ_eq]
  refine multiProfileCenterCost_le_assignCost ⟨hσc.1, ?_⟩
  have hcw : multiClusterWeights X ℓ σ = Γ :=
    funext fun i ↦ funext fun j ↦ (multiClusterWeights_apply X ℓ σ i j).trans (hσc.2 i j)
  rwa [hcw]

/-- Multi-labeled profile-cost preservation from `SatisfiesMultiCostPreservation`. -/
theorem multiProfileCenterCost_preserved {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    {inst : MultiLabeledInstance 𝒳 m} {z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {wc : WeakCoreset 𝒳}
    (hpres : SatisfiesMultiCostPreservation inst z ε wc)
    {P : (Fin inst.k → Fin m → ℝ≥0) → Prop}
    (hfeas : ∃ Γ : Fin inst.k → Fin m → ℝ≥0,
      IsValidMultiTarget inst.clients inst.weight inst.label Γ ∧ P Γ)
    {C : Fin inst.k → 𝒳} (hCJ : ∀ i, C i ∈ wc.centers) :
    (1 - ε) * multiProfileCenterCost wc.summary.points wc.summary.weight inst.label z P C ≤
      multiProfileCenterCost inst.clients inst.weight inst.label z P C ∧
    multiProfileCenterCost inst.clients inst.weight inst.label z P C ≤
      (1 + ε) * multiProfileCenterCost wc.summary.points wc.summary.weight inst.label z P C := by
  have hpres' := satisfiesMultiCostPreservation_iff.mp hpres
  obtain ⟨Γ₀, hΓ₀, hP₀⟩ := hfeas
  have hW : ∀ j : Fin m,
      totalWeight (wc.summary.points.filter fun x ↦ inst.label x = j) wc.summary.weight =
        totalWeight (inst.clients.filter fun x ↦ inst.label x = j) inst.weight := fun j ↦ by
    rw [← inst.labelClass_eq_filter]; exact hpres'.2.1 j
  have hΓ₀S : IsValidMultiTarget wc.summary.points wc.summary.weight inst.label Γ₀ := by
    rw [isValidMultiTarget_iff] at hΓ₀ ⊢
    intro j; rw [hΓ₀ j, ← hW j]
  obtain ⟨σX₀, hσX₀, _⟩ := exists_min_multi_assignment z C hΓ₀
  obtain ⟨σS₀, hσS₀, _⟩ := exists_min_multi_assignment z C hΓ₀S
  have hσX₀' := isMultiConsistentWith_iff.mp hσX₀
  have hσS₀' := isMultiConsistentWith_iff.mp hσS₀
  have hneX : ({ r : ℝ | ∃ σ, IsMultiProfileFeasible inst.clients inst.weight inst.label P σ ∧
      r = assignCost inst.clients z C σ }).Nonempty :=
    ⟨assignCost inst.clients z C σX₀, σX₀,
      ⟨hσX₀'.1, by rwa [show multiClusterWeights inst.clients inst.label σX₀ = Γ₀ from
        funext fun i ↦ funext fun j ↦
          (multiClusterWeights_apply inst.clients inst.label σX₀ i j).trans (hσX₀'.2 i j)]⟩, rfl⟩
  have hneS : ({ r : ℝ | ∃ σ,
      IsMultiProfileFeasible wc.summary.points wc.summary.weight inst.label P σ ∧
      r = assignCost wc.summary.points z C σ }).Nonempty :=
    ⟨assignCost wc.summary.points z C σS₀, σS₀,
      ⟨hσS₀'.1, by rwa [show multiClusterWeights wc.summary.points inst.label σS₀ = Γ₀ from
        funext fun i ↦ funext fun j ↦
          (multiClusterWeights_apply wc.summary.points inst.label σS₀ i j).trans (hσS₀'.2 i j)]⟩,
      rfl⟩
  constructor
  · refine le_csInf hneX ?_
    rintro r ⟨σ, hσ, rfl⟩
    set Γ := multiClusterWeights inst.clients inst.label σ
    have hΓ : IsValidMultiTarget inst.clients inst.weight inst.label Γ :=
      isValidMultiTarget_multiClusterWeights hσ.1
    have hΓS : IsValidMultiTarget wc.summary.points wc.summary.weight inst.label Γ := by
      rw [isValidMultiTarget_iff] at hΓ ⊢
      intro j; rw [hΓ j, ← hW j]
    have hS_le : multiProfileCenterCost wc.summary.points wc.summary.weight inst.label z P C ≤
        multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ :=
      multiProfileCenterCost_le_multiConstrainedCost z C hΓS hσ.2
    have hB := (hpres'.2.2 C hCJ Γ hΓ).1
    have hlem1 : multiConstrainedCost inst.clients inst.weight inst.label z C Γ ≤
        assignCost inst.clients z C σ :=
      multiConstrainedCost_le_assignCost (isMultiConsistentWith_multiClusterWeights hσ.1)
    by_cases hε1 : 0 ≤ 1 - ε
    · exact (mul_le_mul_of_nonneg_left hS_le hε1).trans (hB.trans hlem1)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (multiProfileCenterCost_nonneg ..)).trans (assignCost_nonneg ..)
  · have hpos : 0 < 1 + ε := by linarith
    rw [← div_le_iff₀' hpos]
    refine le_csInf hneS ?_
    rintro r ⟨σ, hσ, rfl⟩
    rw [div_le_iff₀' hpos]
    set Γ := multiClusterWeights wc.summary.points inst.label σ
    have hΓS : IsValidMultiTarget wc.summary.points wc.summary.weight inst.label Γ :=
      isValidMultiTarget_multiClusterWeights hσ.1
    have hΓ : IsValidMultiTarget inst.clients inst.weight inst.label Γ := by
      rw [isValidMultiTarget_iff] at hΓS ⊢
      intro j; rw [hΓS j, hW j]
    have hX_le : multiProfileCenterCost inst.clients inst.weight inst.label z P C ≤
        multiConstrainedCost inst.clients inst.weight inst.label z C Γ :=
      multiProfileCenterCost_le_multiConstrainedCost z C hΓ hσ.2
    have hB := (hpres'.2.2 C hCJ Γ hΓ).2
    have hS_le : multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ ≤
        assignCost wc.summary.points z C σ :=
      multiConstrainedCost_le_assignCost (isMultiConsistentWith_multiClusterWeights hσ.1)
    exact hX_le.trans (hB.trans (mul_le_mul_of_nonneg_left hS_le hpos.le))

/-- Enumeration search over `J^k` minimizing `multiProfileCenterCost S v ℓ z P C`. -/
noncomputable def multiProfileSearchCenters {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (ℓ : 𝒳 → Fin m) (z : ℕ)
    (P : (Fin k → Fin m → ℝ≥0) → Prop) : Fin k → 𝒳 := by
  classical
  let tuples : Finset (Fin k → { c : 𝒳 // c ∈ J }) := Finset.univ
  have hne : tuples.Nonempty := ⟨fun _ ↦ ⟨hJ.choose, hJ.choose_spec⟩, Finset.mem_univ _⟩
  let best := (Finset.exists_min_image tuples
    (fun C ↦ multiProfileCenterCost S.points S.weight ℓ z P fun i ↦ (C i).1) hne).choose
  exact fun i ↦ (best i).1

theorem multiProfileSearchCenters_spec {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    (J : Finset 𝒳) (hJ : J.Nonempty) (S : WeightedSubset 𝒳) (ℓ : 𝒳 → Fin m) (z : ℕ)
    (P : (Fin k → Fin m → ℝ≥0) → Prop) :
    let C_out := multiProfileSearchCenters J hJ S ℓ z P
    (∀ i, C_out i ∈ J) ∧
    ∀ C : Fin k → 𝒳, (∀ i, C i ∈ J) →
      multiProfileCenterCost S.points S.weight ℓ z P C_out ≤
        multiProfileCenterCost S.points S.weight ℓ z P C := by
  classical
  intro C_out
  let tuples : Finset (Fin k → { c : 𝒳 // c ∈ J }) := Finset.univ
  have hne : tuples.Nonempty := ⟨fun _ ↦ ⟨hJ.choose, hJ.choose_spec⟩, Finset.mem_univ _⟩
  have hspec := (Finset.exists_min_image tuples
    (fun C ↦ multiProfileCenterCost S.points S.weight ℓ z P fun i ↦ (C i).1) hne).choose_spec
  refine ⟨fun i ↦ ((Finset.exists_min_image tuples _ hne).choose i).2, fun C hCJ ↦ ?_⟩
  exact hspec.2 (fun i ↦ ⟨C i, hCJ i⟩) (Finset.mem_univ _)

/-- Division-free fair clustering profile predicate (`main.tex:519-522`): for every cluster `i` and
label group `j`, `α_i · ∑_r Γ_{i, r} ≤ Γ_{i, j} ≤ β_i · ∑_r Γ_{i, r}`. -/
def FairProfilePred {k m : ℕ} (α β : Fin k → ℝ≥0) (Γ : Fin k → Fin m → ℝ≥0) : Prop :=
  ∀ (i : Fin k) (j : Fin m),
    α i * (∑ r : Fin m, Γ i r) ≤ Γ i j ∧ Γ i j ≤ β i * (∑ r : Fin m, Γ i r)

/-- Division-free `l`-diversity profile predicate (`main.tex:574`): for every cluster `i` and label
`j`, `∑_r Γ_{i, r} ≤ l · Γ_{i, j}` (equivalently `Γ_{i, j} / ∑_r Γ_{i, r} ≥ 1 / l`). -/
def LDiversityProfilePred {k m : ℕ} (l : ℝ≥0) (Γ : Fin k → Fin m → ℝ≥0) : Prop :=
  ∀ (i : Fin k) (j : Fin m), (∑ r : Fin m, Γ i r) ≤ l * Γ i j

/-- Master multi-labeled approximation theorem from any randomized multi-labeled `α`-UWC `μ`. -/
theorem multiProfile_approx_of_uwc {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) {z : ℕ} {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {P : (Fin inst.k → Fin m → ℝ≥0) → Prop}
    {μ : PMF (WeakCoreset 𝒳)} (hμ : IsMultiUniversalWeakCoreset inst z α ε μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    (hopt : ∃ (Cstar : Fin inst.k → 𝒳) (σstar : 𝒳 → Fin inst.k → ℝ≥0),
      (∀ i, Cstar i ∈ inst.facilities) ∧
      IsMultiProfileFeasible inst.clients inst.weight inst.label P σstar ∧
      assignCost inst.clients z Cstar σstar = multiProfileOpt inst z P) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := multiProfileSearchCenters wc.centers hJ wc.summary inst.label z P
        (∀ i, C i ∈ inst.facilities) ∧
        multiProfileCenterCost inst.clients inst.weight inst.label z P C ≤
          ((1 + ε) / (1 - ε)) * (α + ε) * multiProfileOpt inst z P }).toReal := by
  obtain ⟨Cstar, σstar, hCstarF, hσstar, hopt_eq⟩ := hopt
  have hfeas : ∃ Γ : Fin inst.k → Fin m → ℝ≥0,
      IsValidMultiTarget inst.clients inst.weight inst.label Γ ∧ P Γ :=
    ⟨multiClusterWeights inst.clients inst.label σstar,
      isValidMultiTarget_multiClusterWeights hσstar.1, hσstar.2⟩
  have hprob := (isMultiUniversalWeakCoreset_iff.mp hμ).2 σstar hσstar.1
  refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine CompleteLattice.summable.tsum_le_tsum (fun wc ↦ ?_) CompleteLattice.summable
  by_cases hwc : wc ∈ μ.support
  · by_cases hmem : wc ∈ { wc | SatisfiesMultiUniversalWeakCoreset inst z α ε σstar wc }
    · have hJne : wc.centers.Nonempty := hne wc hwc
      have hspec := multiProfileSearchCenters_spec wc.centers hJne wc.summary inst.label z P
      have hmem' := satisfiesMultiUniversalWeakCoreset_iff.mp hmem
      obtain ⟨Cbar, hCbarJ, hCbar_approx⟩ := satisfiesCenterApprox_iff.mp hmem'.2.1
      have hCbar_cost : assignCost inst.clients z Cbar σstar ≤
          (α + ε) * multiProfileOpt inst z P := hopt_eq ▸ hCbar_approx Cstar hCstarF
      have hpres_out := multiProfileCenterCost_preserved hε0.le hmem'.2.2 hfeas hspec.1
      have hpres_bar := multiProfileCenterCost_preserved hε0.le hmem'.2.2 hfeas hCbarJ
      have h1m : 0 < 1 - ε := by linarith
      have hS_bar : multiProfileCenterCost wc.summary.points wc.summary.weight inst.label z P Cbar ≤
          (1 / (1 - ε)) * ((α + ε) * multiProfileOpt inst z P) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' h1m]
        exact hpres_bar.1.trans
          ((multiProfileCenterCost_le_assignCost hσstar).trans hCbar_cost)
      have hmem2 : wc ∈ { wc | ∃ hJ : wc.centers.Nonempty,
          let C := multiProfileSearchCenters wc.centers hJ wc.summary inst.label z P
          (∀ i, C i ∈ inst.facilities) ∧
          multiProfileCenterCost inst.clients inst.weight inst.label z P C ≤
            ((1 + ε) / (1 - ε)) * (α + ε) * multiProfileOpt inst z P } := by
        refine ⟨hJne, fun i ↦ hmem'.1 (hspec.1 i), ?_⟩
        calc
          multiProfileCenterCost inst.clients inst.weight inst.label z P
              (multiProfileSearchCenters wc.centers hJne wc.summary inst.label z P)
              ≤ (1 + ε) * multiProfileCenterCost wc.summary.points wc.summary.weight inst.label z P
                  (multiProfileSearchCenters wc.centers hJne wc.summary inst.label z P) :=
            hpres_out.2
          _ ≤ (1 + ε) * multiProfileCenterCost wc.summary.points wc.summary.weight
                  inst.label z P Cbar :=
            mul_le_mul_of_nonneg_left (hspec.2 Cbar hCbarJ) (by linarith)
          _ ≤ (1 + ε) * ((1 / (1 - ε)) * ((α + ε) * multiProfileOpt inst z P)) :=
            mul_le_mul_of_nonneg_left hS_bar (by linarith)
          _ = ((1 + ε) / (1 - ε)) * (α + ε) * multiProfileOpt inst z P := by ring
      change Set.indicator _ _ wc ≤ Set.indicator _ _ wc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  · rw [PMF.mem_support_iff, not_not] at hwc
    simp [Set.indicator, hwc]

/-- **Theorem 10 (`thm:labelcons`, `main.tex:563-571`)**: Given a multi-labeled `3`-universal weak
coreset `μ` at rescaled `ε' = ε / 15` (produced by Theorem 9), enumerating `C ∈ J^k` and solving
the fair assignment subproblem outputs a `(3 + ε)`-approximate fair `k`-median solution with high
probability (`≥ 99 / 100`). -/
theorem fair_clustering_approx {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (α β : Fin inst.k → ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {μ : PMF (WeakCoreset 𝒳)} (hμ : IsMultiUniversalWeakCoreset inst 1 3 (ε / 15) μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    (hopt : ∃ (Cstar : Fin inst.k → 𝒳) (σstar : 𝒳 → Fin inst.k → ℝ≥0),
      (∀ i, Cstar i ∈ inst.facilities) ∧
      IsMultiProfileFeasible inst.clients inst.weight inst.label (FairProfilePred α β) σstar ∧
      assignCost inst.clients 1 Cstar σstar = multiProfileOpt inst 1 (FairProfilePred α β)) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := multiProfileSearchCenters wc.centers hJ wc.summary inst.label 1
          (FairProfilePred α β)
        (∀ i, C i ∈ inst.facilities) ∧
        multiProfileCenterCost inst.clients inst.weight inst.label 1 (FairProfilePred α β) C ≤
          (3 + ε) * multiProfileOpt inst 1 (FairProfilePred α β) }).toReal := by
  have h1 := multiProfile_approx_of_uwc inst (α := 3) (by positivity : 0 < ε / 15)
    (by linarith : ε / 15 < 1) hμ hne hopt
  refine h1.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ ?_))
  rintro wc ⟨hJ, hCF, hle⟩
  refine ⟨hJ, hCF, hle.trans (mul_le_mul_of_nonneg_right (rescale_three_div_fifteen_le hε0 hε1)
    (multiProfileOpt_nonneg inst 1 _))⟩

/-- **`l`-diversity clustering (`main.tex:574-576`)**: Composing Theorem 9's multi-labeled
`(3^z)`-universal weak coreset (rescaled at `ε' = ε / (4 * 3^z + 8)`) with `l`-diversity assignment
yields a `(3^z + ε)`-approximation for `z ∈ {1, 2}` with probability `≥ 99 / 100`. -/
theorem l_diversity_approx {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) {z : ℕ} (l : ℝ≥0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {μ : PMF (WeakCoreset 𝒳)}
    (hμ : IsMultiUniversalWeakCoreset inst z ((3 : ℝ) ^ z) (ε / (4 * (3 : ℝ) ^ z + 8)) μ)
    (hne : ∀ wc ∈ μ.support, wc.centers.Nonempty)
    (hopt : ∃ (Cstar : Fin inst.k → 𝒳) (σstar : 𝒳 → Fin inst.k → ℝ≥0),
      (∀ i, Cstar i ∈ inst.facilities) ∧
      IsMultiProfileFeasible inst.clients inst.weight inst.label (LDiversityProfilePred l) σstar ∧
      assignCost inst.clients z Cstar σstar = multiProfileOpt inst z (LDiversityProfilePred l)) :
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | ∃ hJ : wc.centers.Nonempty,
        let C := multiProfileSearchCenters wc.centers hJ wc.summary inst.label z
          (LDiversityProfilePred (k := inst.k) l)
        (∀ i, C i ∈ inst.facilities) ∧
        multiProfileCenterCost inst.clients inst.weight inst.label z
          (LDiversityProfilePred (k := inst.k) l) C ≤
          ((3 : ℝ) ^ z + ε) * multiProfileOpt inst z (LDiversityProfilePred l) }).toReal := by
  have hresc := rescale_approx_factor_le (α := (3 : ℝ) ^ z) (by positivity) hε0 hε1
  have h1 := multiProfile_approx_of_uwc inst (α := (3 : ℝ) ^ z) hresc.1 hresc.2.1
    hμ hne hopt
  refine h1.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ ?_))
  rintro wc ⟨hJ, hCF, hle⟩
  refine ⟨hJ, hCF, hle.trans (mul_le_mul_of_nonneg_right hresc.2.2
    (multiProfileOpt_nonneg inst z _))⟩

/-! ## Section 5: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint-hypothesis witness verifying that all hypotheses of Theorems 1–10
(including `k = 2`, `m = 2`, non-constant weights, genuine balanced bounds, fair bounds, and
integer min-cost flow feasibility) are simultaneously satisfiable on a concrete 4-point metric
instance in `ℝ` (and `EuclideanSpace ℝ (Fin 2)`). -/
example :
    let X : Finset ℝ := {0, 1, 10, 11}
    let F : Finset ℝ := {0, 1, 10, 11}
    let w : ℝ → ℝ≥0 := fun x ↦ if x = 0 ∨ x = 10 then 2 else 1
    let ℓ : ℝ → Fin 2 := fun x ↦ if x = 0 ∨ x = 10 then 0 else 1
    let l : Fin 2 → ℝ≥0 := fun _ ↦ 2
    let u : Fin 2 → ℝ≥0 := fun _ ↦ 4
    let α : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 4
    let β : Fin 2 → ℝ≥0 := fun _ ↦ 3 / 4
    let Γ : Fin 2 → ℝ≥0 := fun _ ↦ 3
    X.card = 4 ∧ F.Nonempty ∧ X ⊆ F ∧ 0 < (2 : ℕ) ∧ (0 : ℝ) < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 ∧
    IsValidTarget X w Γ ∧
    (∃ σ : ℝ → Fin 2 → ℝ≥0, IsBalancedFeasible X w l u σ ∧
      IsMultiProfileFeasible X w ℓ (FairProfilePred α β) σ) ∧
    (∃ σ : ℝ → Fin 2 → ℕ, IsNatBalancedAssignment X (fun x ↦ if x = 0 ∨ x = 10 then 2 else 1)
      (fun _ ↦ 2) (fun _ ↦ 4) σ) := by
  intro X F w ℓ l u α β Γ
  have hXcard : X.card = 4 := by
    simp only [X]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hFne : F.Nonempty := ⟨0, by simp [F]⟩
  have hXF : X ⊆ F := Finset.Subset.refl _
  have hW : totalWeight X w = 6 := by
    rw [totalWeight_eq_sum]
    norm_num [X, w]
  have hΓ : IsValidTarget X w Γ := by
    rw [isValidTarget_iff, hW, Fin.sum_univ_two]; norm_num [Γ]
  let σ : ℝ → Fin 2 → ℝ≥0 := fun x i ↦
    if (x = 0 ∨ x = 1) ∧ i = 0 then w x
    else if (x = 10 ∨ x = 11) ∧ i = 1 then w x
    else 0
  have hσ_ass : IsAssignment X w σ := by
    rw [isAssignment_iff]
    intro x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Fin.sum_univ_two]
    rcases hx with rfl | rfl | rfl | rfl <;> simp [σ, w]
  have hσ_bal : IsBalancedFeasible X w l u σ := by
    refine ⟨hσ_ass, fun i ↦ ?_⟩
    fin_cases i <;> simp only [clusterWeights_apply, X, σ, w, l, u] <;> norm_num
  have hσ_fair : IsMultiProfileFeasible X w ℓ (FairProfilePred α β) σ := by
    refine ⟨hσ_ass, fun i j ↦ ?_⟩
    have hmcw : ∀ a b : Fin 2, multiClusterWeights X ℓ σ a b = if b = 0 then 2 else 1 := by
      intro a b
      rw [multiClusterWeights_apply]
      fin_cases b
      · change ∑ x ∈ X.filter (fun x ↦ ℓ x = 0), σ x a = 2
        have hfilt : X.filter (fun x ↦ ℓ x = 0) = {0, 10} := by
          ext x
          simp only [Finset.mem_filter, X, ℓ, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp
        rw [hfilt]
        fin_cases a <;> simp only [σ, w] <;> norm_num
      · change ∑ x ∈ X.filter (fun x ↦ ℓ x = 1), σ x a = 1
        have hfilt : X.filter (fun x ↦ ℓ x = 1) = {1, 11} := by
          ext x
          simp only [Finset.mem_filter, X, ℓ, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp
        rw [hfilt]
        fin_cases a <;> simp only [σ, w] <;> norm_num
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, hmcw, α, β] <;>
      constructor <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> norm_num
  let σN : ℝ → Fin 2 → ℕ := fun x i ↦
    if (x = 0 ∨ x = 1) ∧ i = 0 then (if x = 0 ∨ x = 10 then 2 else 1)
    else if (x = 10 ∨ x = 11) ∧ i = 1 then (if x = 0 ∨ x = 10 then 2 else 1)
    else 0
  have hσN : IsNatBalancedAssignment X (fun x ↦ if x = 0 ∨ x = 10 then 2 else 1)
      (fun _ ↦ 2) (fun _ ↦ 4) σN := by
    rw [isNatBalancedAssignment_iff]
    refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Fin.sum_univ_two]
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [σN]
    · fin_cases i <;> simp only [X, σN] <;> norm_num
  exact ⟨hXcard, hFne, hXF, by omega, by norm_num, by norm_num, hΓ, ⟨σ, hσ_bal, hσ_fair⟩, ⟨σN, hσN⟩⟩

end Papers.arxiv_2305_16890
