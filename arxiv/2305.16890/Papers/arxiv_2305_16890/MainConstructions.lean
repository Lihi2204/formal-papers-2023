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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Main Universal Weak Coreset Constructions (Theorems 5, 6, 7, and 9)

This module composes the center-list constructions (`CenterList.lean`, `EuclideanCenterList.lean`)
with the assignment-preserving coreset sampler (`CoresetSample.lean`) to prove:

* **Theorem 5** (`thm:kmed3`, `main.tex:449-451`): `3`-universal weak coreset of size `poly(k/ε)`
  for metric `k`-median (`z = 1`), improving to `2` when `X ⊆ F` (`main.tex:453`).
* **Theorem 6** (`thm:kmean9`, `main.tex:455-457`): `9`-universal weak coreset of size `poly(k/ε)`
  for metric `k`-means (`z = 2`), improving to `4` when `X ⊆ F` (`main.tex:459`).
* **Theorem 7** (`thm:kmm1`, `main.tex:461-463`): `1`-universal weak coreset for Euclidean
  `k`-median and `k`-means (`z ∈ {1, 2}`).
* **Theorem 9** (`main.tex:553-558`): multi-labeled `(3^z + ε)`-universal weak coreset of exact
  size `m · poly(k/ε)` (`multi_labeled_uwc_exists`), together with an explicit randomized
  `MetricProg` (`multi_labeled_uwc_alg`) of size `m · poly(k/ε) · (log(m+1) + 1)`.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-! ## Section 1: Generic Universal Weak Coreset Composition -/

/-- Compose any center-list oracle program `progJ` (bounded by `jBound`) with `consSProg` at
failure probability `1 / 200` to form a joint `WeakCoreset` oracle program. -/
noncomputable def composeUWCProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z k : ℕ) (ε : ℝ) (jBound : ℕ)
    (progJ : MetricProg 𝒳 (Finset 𝒳)) : MetricProg 𝒳 (WeakCoreset 𝒳) :=
  progJ.bind fun J ↦
    if J.card ≤ jBound then
      (consSProg X w z k ε (1 / 200) J).map fun S ↦ ⟨J, S⟩
    else
      .ret ⟨J, ⟨∅, fun _ ↦ 0⟩⟩

/-- Generic composition theorem: if `progJ` succeeds with probability `≥ 199 / 200` (`δ = 1 / 200`)
and outputs `J ⊆ F` with `|J| ≤ jBound`, then `composeUWCProg` yields an `α`-universal weak
coreset (`≥ 99 / 100`) with bounded size and oracle query complexity. -/
private theorem composeUWCProg_spec {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (jBound : ℕ)
    (progJ : MetricProg 𝒳 (Finset 𝒳))
    (hJ_supp : ∀ J ∈ progJ.eval.support, (↑J ⊆ inst.facilities) ∧ J.card ≤ jBound)
    (hJ_prob : ∀ σ : 𝒳 → Fin inst.k → ℝ≥0, IsAssignment inst.clients inst.weight σ →
      (199 / 200 : ℝ) ≤ (progJ.eval.toOuterMeasure
        { J | SatisfiesCenterApprox inst z α ε σ J }).toReal) :
    let prog := composeUWCProg inst.clients inst.weight z inst.k ε jBound progJ
    let sBound := consSSizeBound z inst.k ε (1 / 200) jBound
    prog.cost ≤ progJ.cost +
        (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * inst.clients.card * sBound ∧
    (∀ wc ∈ prog.eval.support, (↑wc.centers ⊆ inst.facilities) ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ inst.clients ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight =
        totalWeight inst.clients inst.weight) ∧
    IsUniversalWeakCoreset inst z α ε prog.eval := by
  intro prog sBound
  have hδ200 : (0 : ℝ) < 1 / 200 := by norm_num
  have hcost : prog.cost ≤ progJ.cost +
      (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * inst.clients.card * sBound := by
    unfold prog composeUWCProg
    refine MetricProg.cost_bind_le (B := (2 * (gjkKMeansReps (1 / 200) + 1) + 2) *
      inst.clients.card * sBound) progJ _ fun J ↦ ?_
    by_cases hJc : J.card ≤ jBound
    · simp only [hJc, ↓reduceIte, MetricProg.cost_map_eq]
      have hS := (consS_theorem inst hz hk hε0 hε1 hδ200 J).1
      have hmono := consSSizeBound_mono_card (z := z) hk hε0 hδ200 hJc
      exact hS.trans (Nat.mul_le_mul_left _ hmono)
    · simp only [hJc, ↓reduceIte, MetricProg.cost_ret]
      exact Nat.zero_le _
  have hsupp : ∀ wc ∈ prog.eval.support, (↑wc.centers ⊆ inst.facilities) ∧
      wc.centers.card ≤ jBound ∧ wc.summary.points ⊆ inst.clients ∧
      wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight =
        totalWeight inst.clients inst.weight := by
    intro wc hwc
    unfold prog composeUWCProg at hwc
    rw [MetricProg.eval_bind, PMF.mem_support_bind_iff] at hwc
    obtain ⟨J, hJ, hwc'⟩ := hwc
    have hJs := hJ_supp J hJ
    simp only [hJs.2, ↓reduceIte, MetricProg.eval_map, PMF.mem_support_map_iff] at hwc'
    obtain ⟨S, hS, rfl⟩ := hwc'
    have hSs := (consS_theorem inst hz hk hε0 hε1 hδ200 J).2.1 S hS
    exact ⟨hJs.1, hJs.2, hSs.1, hSs.2.1.trans (consSSizeBound_mono_card hk hε0 hδ200 hJs.2),
      hSs.2.2⟩
  refine ⟨hcost, hsupp, ?_⟩
  rw [isUniversalWeakCoreset_iff]
  refine ⟨fun wc hwc ↦ ⟨(hsupp wc hwc).1, (hsupp wc hwc).2.2.1, (hsupp wc hwc).2.2.2.2⟩,
    fun σ hσ ↦ ?_⟩
  let GoodW : Set (WeakCoreset 𝒳) := { wc | SatisfiesUniversalWeakCoreset inst z α ε σ wc }
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl prog.eval GoodW
  suffices hbad : (prog.eval.toOuterMeasure GoodWᶜ).toReal ≤ 1 / 100 by linarith
  let GoodJ : Set (Finset 𝒳) := { J | SatisfiesCenterApprox inst z α ε σ J }
  have hbadJ : (progJ.eval.toOuterMeasure GoodJᶜ).toReal ≤ 1 / 200 := by
    have h1 := hJ_prob σ hσ
    have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl progJ.eval GoodJ
    linarith
  unfold prog composeUWCProg
  rw [MetricProg.eval_bind]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le progJ.eval _ GoodJ _
    (error := 1 / 200) (by norm_num) ?_).trans (by linarith)
  intro J hJ hJgood
  have hJs := hJ_supp J hJ
  simp only [hJs.2, ↓reduceIte, MetricProg.eval_map, PMF.toOuterMeasure_map_apply]
  have hcons := (consS_theorem inst hz hk hε0 hε1 hδ200 J).2.2
  let GoodS : Set (WeightedSubset 𝒳) := { S | SatisfiesCostPreservation inst z ε ⟨J, S⟩ }
  have hbadS : ((consSProg inst.clients inst.weight z inst.k ε (1 / 200) J).eval.toOuterMeasure
      GoodSᶜ).toReal ≤ 1 / 200 := by
    have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (consSProg inst.clients inst.weight z inst.k ε (1 / 200) J).eval GoodS
    linarith
  have hsub : (fun S ↦ (⟨J, S⟩ : WeakCoreset 𝒳)) ⁻¹' GoodWᶜ ⊆ GoodSᶜ := by
    intro S hS hgoodS
    apply hS
    exact satisfiesUniversalWeakCoreset_iff.mpr ⟨hJs.1, hJgood, hgoodS⟩
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)).trans hbadS

/-! ## Section 2: General Metric Universal Weak Coresets (Theorems 5 and 6) -/

/-- Explicit randomized oracle program constructing a `(3^z)`-universal weak coreset (or `(2^z)`
when `useClientsDirectly = true` and `X ⊆ F`) for general metric spaces. -/
noncomputable def metricUWCProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (z k : ℕ) (ε : ℝ)
    (useClientsDirectly : Bool) : MetricProg 𝒳 (WeakCoreset 𝒳) :=
  composeUWCProg X w z k ε (gjkSizeBound z k ε (1 / 200))
    (gjkCenterListProg X F hF w z k ε (1 / 200) useClientsDirectly)

theorem metricUWCProg_centers_nonempty {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {z k : ℕ} (hk : 0 < k) (ε : ℝ)
    (useClientsDirectly : Bool) (hsub : useClientsDirectly = true → X ⊆ F)
    {wc : WeakCoreset 𝒳}
    (hwc : wc ∈ (metricUWCProg X F hF w z k ε useClientsDirectly).eval.support) :
    wc.centers.Nonempty := by
  unfold metricUWCProg composeUWCProg at hwc
  rw [MetricProg.eval_bind, PMF.mem_support_bind_iff] at hwc
  obtain ⟨J, hJ, hwc'⟩ := hwc
  have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 200) useClientsDirectly hsub hJ
  simp only [hJs.2.2, ↓reduceIte, MetricProg.eval_map, PMF.mem_support_map_iff] at hwc'
  obtain ⟨_, _, rfl⟩ := hwc'
  exact hJs.2.1

/-- Unified general-metric `(3^z)` / `(2^z)` universal weak coreset theorem. -/
theorem metric_uwc_construction {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (useClientsDirectly : Bool) (hsub : useClientsDirectly = true → X ⊆ F) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let α : ℝ := if useClientsDirectly then (2 : ℝ) ^ z else (3 : ℝ) ^ z
    let jBound := gjkSizeBound z k ε (1 / 200)
    let sBound := consSSizeBound z k ε (1 / 200) jBound
    let prog := metricUWCProg X F hF w z k ε useClientsDirectly
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * (X.card + F.card) * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst z α ε prog.eval := by
  intro inst α jBound sBound prog
  have hδ200 : (0 : ℝ) < 1 / 200 := by norm_num
  have hspec := composeUWCProg_spec inst hz hk (α := α) hε0 hε1 jBound
    (gjkCenterListProg X F hF w z k ε (1 / 200) useClientsDirectly)
    (fun J hJ ↦ by
      have hs := gjkCenterListProg_support X F hF w z k hk ε (1 / 200) useClientsDirectly hsub hJ
      exact ⟨Finset.coe_subset.mpr hs.1, hs.2.2⟩)
    (fun σ hσ ↦ by
      have hp := gjkCenterListProg_prob_success X F hF w hz hk hε0 hε1 hδ200
        useClientsDirectly hsub hσ
      dsimp only at hp
      have hαeq : ((if useClientsDirectly then (2 : ℝ) else 3) ^ z) = α := by
        cases useClientsDirectly <;> rfl
      rw [hαeq] at hp
      linarith)
  have hJcost := gjkCenterListProg_cost_le X F hF w z k hk ε (1 / 200) useClientsDirectly
  set C := 2 * (gjkKMeansReps (1 / 200) + 1)
  have hcost_le : prog.cost ≤ (C + 2) * (X.card + F.card) * (jBound + sBound) := by
    have h1 : (C + 1) * (X.card + F.card) * jBound ≤ (C + 2) * (X.card + F.card) * jBound :=
      Nat.mul_le_mul_right jBound (Nat.mul_le_mul_right _ (by omega))
    have h2 : (C + 2) * X.card * sBound ≤ (C + 2) * (X.card + F.card) * sBound :=
      Nat.mul_le_mul_right sBound (Nat.mul_le_mul_left _ (Nat.le_add_right X.card F.card))
    calc
      prog.cost ≤ (gjkCenterListProg X F hF w z k ε (1 / 200) useClientsDirectly).cost +
            (C + 2) * X.card * sBound := hspec.1
      _ ≤ (C + 1) * (X.card + F.card) * jBound + (C + 2) * X.card * sBound :=
        Nat.add_le_add_right hJcost _
      _ ≤ (C + 2) * (X.card + F.card) * jBound + (C + 2) * (X.card + F.card) * sBound :=
        Nat.add_le_add h1 h2
      _ = (C + 2) * (X.card + F.card) * (jBound + sBound) := by ring
  refine ⟨hcost_le, fun wc hwc ↦ ?_, hspec.2.2⟩
  have hw := hspec.2.1 wc hwc
  exact ⟨Finset.coe_subset.mp hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- **Theorem 5 (`thm:kmed3`, `main.tex:449-451`)**: For metric `k`-median (`z = 1`), there is a
randomized `3`-universal weak coreset `(J, S, v)` of size `poly(k / ε)` constructed in
`O(n · (|J| + |S|))` metric oracle queries (where `n = |X| + |F|`). -/
theorem metric_kmedian_uwc_three {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let jBound := gjkSizeBound 1 k ε (1 / 200)
    let sBound := consSSizeBound 1 k ε (1 / 200) jBound
    let prog := metricUWCProg X F hF w 1 k ε false
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * (X.card + F.card) * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 1 3 ε prog.eval := by
  simpa using metric_uwc_construction X F hF w (Or.inl rfl) hk hε0 hε1 false
    (fun h ↦ Bool.noConfusion h)

/-- **Theorem 5 special case `X ⊆ F` (`main.tex:453`)**: When `X ⊆ F`, the approximation guarantee
for metric `k`-median improves from `3` to `2`. -/
theorem metric_kmedian_uwc_two {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (hXF : X ⊆ F) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let jBound := gjkSizeBound 1 k ε (1 / 200)
    let sBound := consSSizeBound 1 k ε (1 / 200) jBound
    let prog := metricUWCProg X F hF w 1 k ε true
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * (X.card + F.card) * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 1 2 ε prog.eval := by
  simpa using metric_uwc_construction X F hF w (Or.inl rfl) hk hε0 hε1 true (fun _ ↦ hXF)

/-- **Theorem 6 (`thm:kmean9`, `main.tex:455-457`)**: For metric `k`-means (`z = 2`), there is a
randomized `9`-universal weak coreset `(J, S, v)` of size `poly(k / ε)` constructed in
`O(n · (|J| + |S|))` metric oracle queries. -/
theorem metric_kmeans_uwc_nine {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let jBound := gjkSizeBound 2 k ε (1 / 200)
    let sBound := consSSizeBound 2 k ε (1 / 200) jBound
    let prog := metricUWCProg X F hF w 2 k ε false
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * (X.card + F.card) * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 2 9 ε prog.eval := by
  have h := metric_uwc_construction X F hF w (Or.inr rfl) hk hε0 hε1 false
    (fun h ↦ Bool.noConfusion h)
  have h9 : ((3 : ℝ) ^ 2) = 9 := by norm_num
  simpa [h9] using h

/-- **Theorem 6 special case `X ⊆ F` (`main.tex:459`)**: When `X ⊆ F`, the approximation guarantee
for metric `k`-means improves from `9` to `4`. -/
theorem metric_kmeans_uwc_four {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X F : Finset 𝒳) (hF : F.Nonempty) (hXF : X ⊆ F) (w : 𝒳 → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance 𝒳 := ⟨X, ↑F, w, k⟩
    let jBound := gjkSizeBound 2 k ε (1 / 200)
    let sBound := consSSizeBound 2 k ε (1 / 200) jBound
    let prog := metricUWCProg X F hF w 2 k ε true
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * (X.card + F.card) * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 2 4 ε prog.eval := by
  have h := metric_uwc_construction X F hF w (Or.inr rfl) hk hε0 hε1 true (fun _ ↦ hXF)
  have h4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
  simpa [h4] using h

/-! ## Section 3: Euclidean Universal Weak Coreset (Theorem 7) -/

/-- Randomized oracle program constructing a `1`-universal weak coreset in any real inner product
space `E` for `z ∈ {1, 2}`. -/
noncomputable def euclideanUWCProg {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) (z k : ℕ) (ε : ℝ) :
    MetricProg E (WeakCoreset E) :=
  composeUWCProg X w z k ε (euclidSizeBound z k ε (1 / 200))
    (euclidCenterListProg X w z k ε (1 / 200))

theorem euclideanUWCProg_centers_nonempty {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hk : 0 < k)
    (ε : ℝ) {wc : WeakCoreset E} (hwc : wc ∈ (euclideanUWCProg X w z k ε).eval.support) :
    wc.centers.Nonempty := by
  unfold euclideanUWCProg composeUWCProg at hwc
  rw [MetricProg.eval_bind, PMF.mem_support_bind_iff] at hwc
  obtain ⟨J, hJ, hwc'⟩ := hwc
  have hJs := euclidCenterListProg_support X w hk ε (1 / 200) hJ
  simp only [hJs.2, ↓reduceIte, MetricProg.eval_map, PMF.mem_support_map_iff] at hwc'
  obtain ⟨_, _, rfl⟩ := hwc'
  exact hJs.1

/-- **Theorem 7 (`thm:kmm1`, `main.tex:461-463`)**: In any real inner product space `E`, for
`z ∈ {1, 2}`, `0 < k`, and `0 < ε ≤ 1`, there is a `1`-universal weak coreset `(J, S, v)` with
`|J| ≤ euclidSizeBound z k ε (1/200)` (`poly_ε(k)`) and `|S| ≤ consSSizeBound z k ε (1/200) |J|`
(`poly(k / ε)`), constructed in `O(|X| · (|J| + |S|))` metric oracle queries. -/
theorem euclidean_uwc_one {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance E := ⟨X, Set.univ, w, k⟩
    let jBound := euclidSizeBound z k ε (1 / 200)
    let sBound := consSSizeBound z k ε (1 / 200) jBound
    let prog := euclideanUWCProg X w z k ε
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * X.card * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst z 1 ε prog.eval := by
  intro inst jBound sBound prog
  have hδ200 : (0 : ℝ) < 1 / 200 := by norm_num
  have hspec := composeUWCProg_spec inst hz hk (α := 1) hε0 hε1 jBound
    (euclidCenterListProg X w z k ε (1 / 200))
    (fun J hJ ↦ ⟨Set.subset_univ _, (euclidCenterListProg_support X w hk ε (1 / 200) hJ).2⟩)
    (fun σ hσ ↦ by
      have hp := euclidCenterListProg_prob_success X w hz hk hε0 hε1 hδ200 hσ
      dsimp only at hp
      linarith)
  have hJcost := euclidCenterListProg_cost_le (z := z) X w hk ε (1 / 200)
  set C := 2 * (gjkKMeansReps (1 / 200) + 1)
  have hcost_le : prog.cost ≤ (C + 2) * X.card * (jBound + sBound) := by
    have h1 : (C + 1) * X.card * jBound ≤ (C + 2) * X.card * jBound :=
      Nat.mul_le_mul_right jBound (Nat.mul_le_mul_right _ (by omega))
    calc
      prog.cost ≤ (euclidCenterListProg X w z k ε (1 / 200)).cost +
            (C + 2) * X.card * sBound := hspec.1
      _ ≤ (C + 1) * X.card * jBound + (C + 2) * X.card * sBound :=
        Nat.add_le_add_right hJcost _
      _ ≤ (C + 2) * X.card * jBound + (C + 2) * X.card * sBound :=
        Nat.add_le_add_right h1 _
      _ = (C + 2) * X.card * (jBound + sBound) := by ring
  refine ⟨hcost_le, fun wc hwc ↦ ?_, hspec.2.2⟩
  have hw := hspec.2.1 wc hwc
  exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- Theorem 7 (`thm:kmm1`) specialized to Euclidean `k`-median (`z = 1`). -/
theorem euclidean_kmedian_uwc_one {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance E := ⟨X, Set.univ, w, k⟩
    let jBound := euclidSizeBound 1 k ε (1 / 200)
    let sBound := consSSizeBound 1 k ε (1 / 200) jBound
    let prog := euclideanUWCProg X w 1 k ε
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * X.card * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 1 1 ε prog.eval :=
  euclidean_uwc_one X w (Or.inl rfl) hk hε0 hε1

/-- Theorem 7 (`thm:kmm1`) specialized to Euclidean `k`-means (`z = 2`). -/
theorem euclidean_kmeans_uwc_one {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance E := ⟨X, Set.univ, w, k⟩
    let jBound := euclidSizeBound 2 k ε (1 / 200)
    let sBound := consSSizeBound 2 k ε (1 / 200) jBound
    let prog := euclideanUWCProg X w 2 k ε
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 2) * X.card * (jBound + sBound) ∧
    (∀ wc ∈ prog.eval.support, wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound ∧
      totalWeight wc.summary.points wc.summary.weight = totalWeight X w) ∧
    IsUniversalWeakCoreset inst 2 1 ε prog.eval :=
  euclidean_uwc_one X w (Or.inr rfl) hk hε0 hε1

/-! ## Section 4: Multi-Labeled Universal Weak Coreset (Theorem 9, `main.tex:553-558`) -/

/-- Combine `m` per-label weighted subsets `(S_j, v_j)` with `S_j ⊆ X_j` into a single labeled
weighted subset `S = ⋃_j S_j` with `v(x) = v_{ℓ(x)}(x)`. -/
def combineLabeledSubsets {𝒳 : Type*} [DecidableEq 𝒳] {m : ℕ}
    (ℓ : 𝒳 → Fin m) (sub : Fin m → WeightedSubset 𝒳) : WeightedSubset 𝒳 :=
  ⟨Finset.univ.biUnion fun j ↦ (sub j).points, fun x ↦ (sub (ℓ x)).weight x⟩

private theorem combineLabeledSubsets_filter {𝒳 : Type*} [DecidableEq 𝒳] {m : ℕ}
    (X : Finset 𝒳) (ℓ : 𝒳 → Fin m) (sub : Fin m → WeightedSubset 𝒳)
    (hsub : ∀ j : Fin m, (sub j).points ⊆ X.filter fun x ↦ ℓ x = j) (j : Fin m) :
    (combineLabeledSubsets ℓ sub).points.filter (fun x ↦ ℓ x = j) = (sub j).points := by
  ext x
  simp only [combineLabeledSubsets, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨j', hj'⟩, hℓx⟩
    have hj'x : ℓ x = j' := (Finset.mem_filter.mp (hsub j' hj')).2
    have hjj : j' = j := hj'x.symm.trans hℓx
    subst hjj
    exact hj'
  · intro hj
    exact ⟨⟨j, hj⟩, (Finset.mem_filter.mp (hsub j hj)).2⟩

private theorem combineLabeledSubsets_spec {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) {z : ℕ} {ε : ℝ} {J : Finset 𝒳}
    (sub : Fin m → WeightedSubset 𝒳)
    (hpres : ∀ j : Fin m,
      SatisfiesCostPreservation ⟨inst.labelClass j, inst.facilities, inst.weight, inst.k⟩
        z ε ⟨J, sub j⟩) :
    SatisfiesMultiCostPreservation inst z ε ⟨J, combineLabeledSubsets inst.label sub⟩ := by
  have hpres' := fun j ↦ satisfiesCostPreservation_iff.mp (hpres j)
  have hsub : ∀ j : Fin m, (sub j).points ⊆ inst.clients.filter fun x ↦ inst.label x = j :=
    fun j ↦ by rw [← inst.labelClass_eq_filter]; exact (hpres' j).1
  have hfilt : ∀ j : Fin m,
      (combineLabeledSubsets inst.label sub).points.filter (fun x ↦ inst.label x = j) =
        (sub j).points := fun j ↦
    combineLabeledSubsets_filter inst.clients inst.label sub hsub j
  have hwt_eq : ∀ j : Fin m,
      totalWeight ((combineLabeledSubsets inst.label sub).points.filter
        fun x ↦ inst.label x = j) (combineLabeledSubsets inst.label sub).weight =
      totalWeight (sub j).points (sub j).weight := fun j ↦ by
    rw [hfilt j, totalWeight_eq_sum, totalWeight_eq_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hℓx : inst.label x = j := (Finset.mem_filter.mp (hsub j hx)).2
    simp only [combineLabeledSubsets, hℓx]
  have hpts_sub : (combineLabeledSubsets inst.label sub).points ⊆ inst.clients := by
    intro x hx
    simp only [combineLabeledSubsets, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨j, hj⟩ := hx
    exact (Finset.mem_filter.mp (hsub j hj)).1
  rw [satisfiesMultiCostPreservation_iff]
  refine ⟨hpts_sub, fun j ↦ (hwt_eq j).trans (hpres' j).2.1, fun C hCJ Γ hΓ ↦ ?_⟩
  have hΓS : IsValidMultiTarget (combineLabeledSubsets inst.label sub).points
      (combineLabeledSubsets inst.label sub).weight inst.label Γ := by
    rw [isValidMultiTarget_iff] at hΓ ⊢
    intro j
    rw [hΓ j, ← inst.labelClass_eq_filter, ← (hpres' j).2.1, ← hwt_eq j]
  rw [multiConstrainedCost_eq_sum_labelClasses inst.clients inst.weight inst.label z C hΓ,
    multiConstrainedCost_eq_sum_labelClasses _ _ inst.label z C hΓS]
  have hcost_j : ∀ j : Fin m,
      constrainedCost
        ((combineLabeledSubsets inst.label sub).points.filter fun x ↦ inst.label x = j)
        (combineLabeledSubsets inst.label sub).weight z C (fun i ↦ Γ i j) =
      constrainedCost (sub j).points (sub j).weight z C (fun i ↦ Γ i j) := fun j ↦ by
    rw [hfilt j]
    have hw_agree : ∀ x ∈ (sub j).points,
        (combineLabeledSubsets inst.label sub).weight x = (sub j).weight x := fun x hx ↦ by
      have hℓx : inst.label x = j := (Finset.mem_filter.mp (hsub j hx)).2
      simp only [combineLabeledSubsets, hℓx]
    have hcons_iff : ∀ σ : 𝒳 → Fin inst.k → ℝ≥0,
        IsConsistentWith (sub j).points (combineLabeledSubsets inst.label sub).weight
          (fun i ↦ Γ i j) σ ↔
        IsConsistentWith (sub j).points (sub j).weight (fun i ↦ Γ i j) σ := fun σ ↦ by
      rw [isConsistentWith_iff, isConsistentWith_iff, isAssignment_iff, isAssignment_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun x hx ↦ ?_, h2⟩
      · rw [← hw_agree x hx]; exact h1 x hx
      · rw [hw_agree x hx]; exact h1 x hx
    rw [constrainedCost_eq_sInf, constrainedCost_eq_sInf]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, hcons_iff]
  simp_rw [hcost_j, Finset.mul_sum]
  have hΓj : ∀ j : Fin m, IsValidTarget (inst.labelClass j) inst.weight (fun i ↦ Γ i j) := by
    intro j
    rw [isValidTarget_iff, inst.labelClass_eq_filter]
    exact (isValidMultiTarget_iff.mp hΓ) j
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← inst.labelClass_eq_filter]
    exact ((hpres' j).2.2 C hCJ (fun i ↦ Γ i j) (hΓj j)).1
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← inst.labelClass_eq_filter]
    exact ((hpres' j).2.2 C hCJ (fun i ↦ Γ i j) (hΓj j)).2

/-- **Theorem 9 (Existential, exact `m · poly(k / ε)` size, `main.tex:553-558`)**: For any
multi-labeled clustering instance `(X, F, w, k, ℓ)` with `m` labels and `z ∈ {1, 2}`, there is a
randomized `(3^z)`-universal weak coreset `μ` with `|J| ≤ gjkSizeBound z k ε (1/100)` (`poly(k/ε)`)
and `|S| ≤ m · consSSizeBound z k ε (1/2) (gjkSizeBound z k ε (1/100))` (`m · poly(k / ε)`, with
no `log m` overhead). -/
theorem multi_labeled_uwc_exists {𝒳 : Type u} [MetricSpace 𝒳] {m : ℕ}
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : MultiLabeledInstance 𝒳 m := ⟨⟨X, ↑F, w, k⟩, ℓ⟩
    let jBound := gjkSizeBound z k ε (1 / 100)
    let sBound := m * consSSizeBound z k ε (1 / 2) jBound
    ∃ μ : PMF (WeakCoreset 𝒳),
      (∀ wc ∈ μ.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
        wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ sBound) ∧
      IsMultiUniversalWeakCoreset inst z ((3 : ℝ) ^ z) ε μ := by
  classical
  intro inst jBound sBound
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  -- Probabilistic method on Theorem 4 (`δ = 1/2`): for every `J` and label `j`, a good `S_j` exists
  have hex_S : ∀ (J : Finset 𝒳) (j : Fin m), ∃ S : WeightedSubset 𝒳,
      S.points ⊆ inst.labelClass j ∧
      S.points.card ≤ consSSizeBound z k ε (1 / 2) J.card ∧
      SatisfiesCostPreservation ⟨inst.labelClass j, ↑F, w, k⟩ z ε ⟨J, S⟩ := by
    intro J j
    let instJ : ClusteringInstance 𝒳 := ⟨inst.labelClass j, ↑F, w, k⟩
    have hT4 := consS_theorem instJ hz hk hε0 hε1 hhalf J
    let μj := (consSProg (inst.labelClass j) w z k ε (1 / 2) J).eval
    have hpos : (0 : ℝ) < (μj.toOuterMeasure
        { S | SatisfiesCostPreservation instJ z ε ⟨J, S⟩ }).toReal := by
      have h1 := hT4.2.2
      linarith
    have hne0 : μj.toOuterMeasure { S | SatisfiesCostPreservation instJ z ε ⟨J, S⟩ } ≠ 0 := by
      intro h0; rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
    rw [PMF.toOuterMeasure_apply] at hne0
    have hex : ∃ S : WeightedSubset 𝒳,
        ({ S | SatisfiesCostPreservation instJ z ε ⟨J, S⟩ } : Set (WeightedSubset 𝒳)).indicator
          μj S ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0 (by simp [hall])
    obtain ⟨S, hS⟩ := hex
    have hSpres : SatisfiesCostPreservation instJ z ε ⟨J, S⟩ := by
      by_contra hnot
      exact hS (Set.indicator_of_notMem hnot μj)
    have hSsupp : S ∈ μj.support := by
      rw [PMF.mem_support_iff]
      intro h0
      exact hS (by simp [Set.indicator, h0])
    have hs := hT4.2.1 S hSsupp
    exact ⟨S, hs.1, hs.2.1, hSpres⟩
  choose goodS hgoodS_sub hgoodS_card hgoodS_pres using hex_S
  let progJ := gjkCenterListProg X F hF w z k ε (1 / 100) false
  let μ : PMF (WeakCoreset 𝒳) :=
    progJ.eval.map fun J ↦ ⟨J, combineLabeledSubsets ℓ (goodS J)⟩
  refine ⟨μ, ?_, ?_⟩
  · intro wc hwc
    rw [PMF.mem_support_map_iff] at hwc
    obtain ⟨J, hJ, rfl⟩ := hwc
    have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 100) false
      (fun h ↦ Bool.noConfusion h) hJ
    refine ⟨hJs.1, hJs.2.2, ?_, ?_⟩
    · intro x hx
      simp only [combineLabeledSubsets, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := hx
      have hsub_j := hgoodS_sub J j hj
      rw [inst.labelClass_eq_filter] at hsub_j
      exact (Finset.mem_filter.mp hsub_j).1
    · calc
        (combineLabeledSubsets ℓ (goodS J)).points.card
            ≤ ∑ j : Fin m, (goodS J j).points.card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, consSSizeBound z k ε (1 / 2) jBound :=
          Finset.sum_le_sum fun j _ ↦
            (hgoodS_card J j).trans (consSSizeBound_mono_card hk hε0 hhalf hJs.2.2)
        _ = sBound := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [isMultiUniversalWeakCoreset_iff]
    refine ⟨fun wc hwc ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [PMF.mem_support_map_iff] at hwc
      obtain ⟨J, hJ, rfl⟩ := hwc
      have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 100) false
        (fun h ↦ Bool.noConfusion h) hJ
      have hmp := satisfiesMultiCostPreservation_iff.mp
        (combineLabeledSubsets_spec inst (goodS J) (hgoodS_pres J))
      exact ⟨Finset.coe_subset.mpr hJs.1, hmp.1, hmp.2.1⟩
    · rw [PMF.toOuterMeasure_map_apply]
      have hgjk := (gjk_center_list_general X F hF w hz hk hε0 hε1).2.2 σ hσ
      refine hgjk.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine CompleteLattice.summable.tsum_le_tsum (fun J ↦ ?_) CompleteLattice.summable
      by_cases hJ : J ∈ progJ.eval.support
      · have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 100) false
          (fun h ↦ Bool.noConfusion h) hJ
        by_cases hmem : J ∈ { M | SatisfiesCenterApprox inst.toClusteringInstance z
            ((3 : ℝ) ^ z) ε σ M }
        · have hmem2 : J ∈ (fun J ↦ (⟨J, combineLabeledSubsets ℓ (goodS J)⟩ : WeakCoreset 𝒳)) ⁻¹'
              { wc | SatisfiesMultiUniversalWeakCoreset inst z ((3 : ℝ) ^ z) ε σ wc } :=
            satisfiesMultiUniversalWeakCoreset_iff.mpr
              ⟨Finset.coe_subset.mpr hJs.1, hmem,
                combineLabeledSubsets_spec inst (goodS J) (hgoodS_pres J)⟩
          change Set.indicator _ _ J ≤ Set.indicator _ _ J
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
        · change Set.indicator _ _ J ≤ Set.indicator _ _ J
          rw [Set.indicator_of_notMem hmem]
          exact bot_le
      · rw [PMF.mem_support_iff, not_not] at hJ
        have hJ' : (gjkCenterListProg X F hF w z k ε (1 / 100) false).eval J = 0 := hJ
        rw [Set.indicator_apply, Set.indicator_apply, hJ']
        simp

/-- Helper oracle program sampling per-label coresets sequentially over a list of labels. -/
noncomputable def sampleLabelsListProg {𝒳 : Type u} [DecidableEq 𝒳] {m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z k : ℕ) (ε δ_j : ℝ) (J : Finset 𝒳) :
    List (Fin m) → MetricProg 𝒳 (Fin m → WeightedSubset 𝒳)
  | [] => .ret fun _ ↦ ⟨∅, fun _ ↦ 0⟩
  | j :: js =>
      (consSProg (X.filter fun x ↦ ℓ x = j) w z k ε δ_j J).bind fun Sj ↦
        (sampleLabelsListProg X w ℓ z k ε δ_j J js).map fun rest j' ↦
          if j' = j then Sj else rest j'

private theorem sampleLabelsListProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳] {m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε δ_j : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδj : 0 < δ_j) (J : Finset 𝒳)
    (L : List (Fin m)) (hnd : L.Nodup) :
    (sampleLabelsListProg X w ℓ z k ε δ_j J L).cost ≤
      (2 * (gjkKMeansReps δ_j + 1) + 2) *
        (∑ j ∈ L.toFinset, (X.filter fun x ↦ ℓ x = j).card) *
        consSSizeBound z k ε δ_j J.card := by
  induction L with
  | nil => simp [sampleLabelsListProg]
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    have hj_not : j ∉ js.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp only [sampleLabelsListProg, List.toFinset_cons, Finset.sum_insert hj_not]
    have hhead := (consS_theorem ⟨X.filter fun x ↦ ℓ x = j, Set.univ, w, k⟩ hz hk hε0 hε1 hδj J).1
    refine (MetricProg.cost_bind_le
      (B := (2 * (gjkKMeansReps δ_j + 1) + 2) *
        (∑ j' ∈ js.toFinset, (X.filter fun x ↦ ℓ x = j').card) *
        consSSizeBound z k ε δ_j J.card)
      (consSProg (X.filter fun x ↦ ℓ x = j) w z k ε δ_j J) _
      (fun _ ↦ by rw [MetricProg.cost_map_eq]; exact ih hnd.2)).trans ?_
    calc
      _ ≤ (2 * (gjkKMeansReps δ_j + 1) + 2) * (X.filter fun x ↦ ℓ x = j).card *
            consSSizeBound z k ε δ_j J.card +
          (2 * (gjkKMeansReps δ_j + 1) + 2) *
            (∑ j' ∈ js.toFinset, (X.filter fun x ↦ ℓ x = j').card) *
            consSSizeBound z k ε δ_j J.card := Nat.add_le_add_right hhead _
      _ = _ := by ring

private theorem sampleLabelsListProg_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳] {m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε δ_j : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδj : 0 < δ_j) (J : Finset 𝒳)
    (L : List (Fin m)) {sub : Fin m → WeightedSubset 𝒳}
    (hsub : sub ∈ (sampleLabelsListProg X w ℓ z k ε δ_j J L).eval.support) :
    ∀ j ∈ L, (sub j).points ⊆ (X.filter fun x ↦ ℓ x = j) ∧
      (sub j).points.card ≤ consSSizeBound z k ε δ_j J.card ∧
      totalWeight (sub j).points (sub j).weight =
        totalWeight (X.filter fun x ↦ ℓ x = j) w := by
  induction L generalizing sub with
  | nil => intro _ hj; nomatch hj
  | cons j js ih =>
    simp only [sampleLabelsListProg, MetricProg.eval_bind, MetricProg.eval_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsub
    obtain ⟨Sj, hSj, rest, hrest, rfl⟩ := hsub
    intro j' hj'
    by_cases hjj : j' = j
    · subst hjj
      simp only [↓reduceIte]
      exact (consS_theorem ⟨X.filter fun x ↦ ℓ x = j', Set.univ, w, k⟩ hz hk hε0 hε1 hδj J).2.1
        Sj hSj
    · simp only [hjj, ↓reduceIte]
      rcases List.mem_cons.mp hj' with rfl | hmem
      · exact absurd rfl hjj
      · exact ih hrest j' hmem

private theorem sampleLabelsListProg_prob_bad_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {m : ℕ} (inst : MultiLabeledInstance 𝒳 m) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    {ε δ_j : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδj : 0 < δ_j) (J : Finset 𝒳)
    (L : List (Fin m)) :
    let μL := (sampleLabelsListProg inst.clients inst.weight inst.label z inst.k ε δ_j J L).eval
    (μL.toOuterMeasure
      { sub | ∃ j ∈ L, ¬ SatisfiesCostPreservation
          ⟨inst.labelClass j, inst.facilities, inst.weight, inst.k⟩ z ε ⟨J, sub j⟩ }).toReal ≤
      (L.length : ℝ) * δ_j := by
  intro μL
  dsimp only [μL]
  induction L with
  | nil =>
    simp only [sampleLabelsListProg, MetricProg.eval_ret, List.not_mem_nil, false_and, exists_false,
      List.length_nil, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | cons j js ih =>
    simp only [sampleLabelsListProg, MetricProg.eval_bind, MetricProg.eval_map, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    let Good1 : Set (WeightedSubset 𝒳) :=
      { Sj | SatisfiesCostPreservation ⟨inst.labelClass j, inst.facilities, inst.weight, inst.k⟩
          z ε ⟨J, Sj⟩ }
    have hbad1 : ((consSProg (inst.labelClass j) inst.weight z inst.k ε δ_j J).eval.toOuterMeasure
        Good1ᶜ).toReal ≤ δ_j := by
      have h1 := (consS_theorem ⟨inst.labelClass j, inst.facilities, inst.weight, inst.k⟩
        hz hk hε0 hε1 hδj J).2.2
      have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (consSProg (inst.labelClass j) inst.weight z inst.k ε δ_j J).eval Good1
      linarith
    rw [← inst.labelClass_eq_filter j]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (consSProg (inst.labelClass j) inst.weight z inst.k ε δ_j J).eval _ Good1 _
      (error := (js.length : ℝ) * δ_j) (by positivity) ?_).trans (by linarith)
    intro Sj _ hSjG
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (fun (rest : Fin m → WeightedSubset 𝒳) j' ↦ if j' = j then Sj else rest j') ⁻¹'
        { sub | ∃ j' ∈ j :: js, ¬ SatisfiesCostPreservation
            ⟨inst.labelClass j', inst.facilities, inst.weight, inst.k⟩ z ε ⟨J, sub j'⟩ } ⊆
        { rest | ∃ j' ∈ js, ¬ SatisfiesCostPreservation
            ⟨inst.labelClass j', inst.facilities, inst.weight, inst.k⟩ z ε ⟨J, rest j'⟩ } := by
      rintro rest ⟨j', hj', hbad'⟩
      rcases List.mem_cons.mp hj' with rfl | hmem
      · simp only [↓reduceIte] at hbad'
        exact absurd hSjG hbad'
      · by_cases hjj : j' = j
        · subst hjj; simp only [↓reduceIte] at hbad'; exact absurd hSjG hbad'
        · simp only [hjj, ↓reduceIte] at hbad'; exact ⟨j', hmem, hbad'⟩
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)).trans ih

/-- Explicit randomized oracle program constructing a multi-labeled `(3^z)`-universal weak coreset
with `|S| ≤ m · consSSizeBound z k ε (1/(200*m)) |J|`. -/
noncomputable def multiLabeledUWCProg {𝒳 : Type u} [DecidableEq 𝒳] {m : ℕ}
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z k : ℕ) (ε : ℝ) :
    MetricProg 𝒳 (WeakCoreset 𝒳) :=
  let jBound := gjkSizeBound z k ε (1 / 200)
  let δ_j : ℝ := 1 / (200 * ((m : ℝ) + 1))
  (gjkCenterListProg X F hF w z k ε (1 / 200) false).bind fun J ↦
    if J.card ≤ jBound then
      (sampleLabelsListProg X w ℓ z k ε δ_j J (Finset.univ : Finset (Fin m)).toList).map
        fun sub ↦ ⟨J, combineLabeledSubsets ℓ sub⟩
    else
      .ret ⟨J, ⟨∅, fun _ ↦ 0⟩⟩

/-- **Theorem 9 (Explicit randomized algorithm, `main.tex:553-558`)**: Explicit metric-oracle
program constructing a multi-labeled `(3^z)`-universal weak coreset with
`|J| ≤ gjkSizeBound z k ε (1/200)`,
`|S| ≤ m · consSSizeBound z k ε (1 / (200 * (m + 1))) |J| = m · poly(k/ε) · (log(m+1) + 1)`, and
total oracle cost `O((|X| + |F|) · |J| + |X| · (|S_per_class| · log(m + 1)))`. -/
theorem multi_labeled_uwc_alg {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳] {m : ℕ}
    (X F : Finset 𝒳) (hF : F.Nonempty) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : MultiLabeledInstance 𝒳 m := ⟨⟨X, ↑F, w, k⟩, ℓ⟩
    let jBound := gjkSizeBound z k ε (1 / 200)
    let δ_j : ℝ := 1 / (200 * ((m : ℝ) + 1))
    let sPerClass := consSSizeBound z k ε δ_j jBound
    let prog := multiLabeledUWCProg X F hF w ℓ z k ε
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 1) * (X.card + F.card) * jBound +
        (2 * (gjkKMeansReps δ_j + 1) + 2) * X.card * sPerClass ∧
    (∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ m * sPerClass) ∧
    IsMultiUniversalWeakCoreset inst z ((3 : ℝ) ^ z) ε prog.eval := by
  intro inst jBound δ_j sPerClass prog
  have hδj : 0 < δ_j := by dsimp only [δ_j]; positivity
  have hδ200 : (0 : ℝ) < 1 / 200 := by norm_num
  have hsum_card : ∑ j ∈ (Finset.univ : Finset (Fin m)).toList.toFinset,
      (X.filter fun x ↦ ℓ x = j).card = X.card := by
    have htoF : (Finset.univ : Finset (Fin m)).toList.toFinset = Finset.univ := by ext x; simp
    rw [htoF]
    have := Finset.card_eq_sum_card_fiberwise (f := ℓ) (s := X) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    exact this.symm
  have hcost : prog.cost ≤ (2 * (gjkKMeansReps (1 / 200) + 1) + 1) * (X.card + F.card) * jBound +
      (2 * (gjkKMeansReps δ_j + 1) + 2) * X.card * sPerClass := by
    unfold prog multiLabeledUWCProg
    dsimp only
    refine (MetricProg.cost_bind_le
      (B := (2 * (gjkKMeansReps δ_j + 1) + 2) * X.card * sPerClass)
      (gjkCenterListProg X F hF w z k ε (1 / 200) false) _ fun J ↦ ?_).trans
        (Nat.add_le_add_right (gjkCenterListProg_cost_le X F hF w z k hk ε (1 / 200) false) _)
    by_cases hJc : J.card ≤ gjkSizeBound z k ε (1 / 200)
    · simp only [hJc, ↓reduceIte, MetricProg.cost_map_eq]
      have hcl := sampleLabelsListProg_cost_le X w ℓ hz hk hε0 hε1 hδj J
        (Finset.univ : Finset (Fin m)).toList (Finset.nodup_toList _)
      rw [hsum_card] at hcl
      exact hcl.trans (Nat.mul_le_mul_left _ (consSSizeBound_mono_card hk hε0 hδj hJc))
    · simp only [hJc, ↓reduceIte, MetricProg.cost_ret]
      exact Nat.zero_le _
  have hsupp : ∀ wc ∈ prog.eval.support, wc.centers ⊆ F ∧ wc.centers.card ≤ jBound ∧
      wc.summary.points ⊆ X ∧ wc.summary.points.card ≤ m * sPerClass ∧
      ∀ j : Fin m,
        totalWeight (wc.summary.points.filter fun x ↦ ℓ x = j) wc.summary.weight =
          totalWeight (inst.labelClass j) w := by
    intro wc hwc
    unfold prog multiLabeledUWCProg at hwc
    dsimp only at hwc
    rw [MetricProg.eval_bind, PMF.mem_support_bind_iff] at hwc
    obtain ⟨J, hJ, hwc'⟩ := hwc
    have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 200) false
      (fun h ↦ Bool.noConfusion h) hJ
    simp only [hJs.2.2, ↓reduceIte, MetricProg.eval_map, PMF.mem_support_map_iff] at hwc'
    obtain ⟨sub, hsub_supp, rfl⟩ := hwc'
    have hsubs := sampleLabelsListProg_support X w ℓ hz hk hε0 hε1 hδj J
      (Finset.univ : Finset (Fin m)).toList hsub_supp
    have hsub_all : ∀ j : Fin m, (sub j).points ⊆ X.filter fun x ↦ ℓ x = j := fun j ↦
      (hsubs j (Finset.mem_toList.mpr (Finset.mem_univ j))).1
    refine ⟨hJs.1, hJs.2.2, ?_, ?_, fun j ↦ ?_⟩
    · intro x hx
      simp only [combineLabeledSubsets, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := hx
      exact (Finset.mem_filter.mp (hsub_all j hj)).1
    · calc
        (combineLabeledSubsets ℓ sub).points.card
            ≤ ∑ j : Fin m, (sub j).points.card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, sPerClass := Finset.sum_le_sum fun j _ ↦
          (hsubs j (Finset.mem_toList.mpr (Finset.mem_univ j))).2.1.trans
            (consSSizeBound_mono_card hk hε0 hδj hJs.2.2)
        _ = m * sPerClass := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rw [combineLabeledSubsets_filter X ℓ sub hsub_all j]
      have hwt : totalWeight (sub j).points (combineLabeledSubsets ℓ sub).weight =
          totalWeight (sub j).points (sub j).weight := by
        rw [totalWeight_eq_sum, totalWeight_eq_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hℓx : ℓ x = j := (Finset.mem_filter.mp (hsub_all j hx)).2
        simp only [combineLabeledSubsets, hℓx]
      rw [hwt, inst.labelClass_eq_filter]
      exact (hsubs j (Finset.mem_toList.mpr (Finset.mem_univ j))).2.2
  refine ⟨hcost, fun wc hwc ↦ ⟨(hsupp wc hwc).1, (hsupp wc hwc).2.1, (hsupp wc hwc).2.2.1,
    (hsupp wc hwc).2.2.2.1⟩, ?_⟩
  rw [isMultiUniversalWeakCoreset_iff]
  refine ⟨fun wc hwc ↦ ⟨Finset.coe_subset.mpr (hsupp wc hwc).1, (hsupp wc hwc).2.2.1,
    (hsupp wc hwc).2.2.2.2⟩, fun σ hσ ↦ ?_⟩
  let GoodW : Set (WeakCoreset 𝒳) :=
    { wc | SatisfiesMultiUniversalWeakCoreset inst z ((3 : ℝ) ^ z) ε σ wc }
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl prog.eval GoodW
  suffices hbad : (prog.eval.toOuterMeasure GoodWᶜ).toReal ≤ 1 / 100 by linarith
  let progJ := gjkCenterListProg X F hF w z k ε (1 / 200) false
  let GoodJ : Set (Finset 𝒳) :=
    { J | SatisfiesCenterApprox inst.toClusteringInstance z ((3 : ℝ) ^ z) ε σ J }
  have hbadJ : (progJ.eval.toOuterMeasure GoodJᶜ).toReal ≤ 1 / 200 := by
    have hp := gjkCenterListProg_prob_success X F hF w hz hk hε0 hε1 hδ200 false
      (fun h ↦ Bool.noConfusion h) hσ
    dsimp only at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl progJ.eval GoodJ
    linarith
  unfold prog multiLabeledUWCProg
  dsimp only
  rw [MetricProg.eval_bind]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le progJ.eval _ GoodJ _
    (error := 1 / 200) (by norm_num) ?_).trans (by linarith)
  intro J hJ hJgood
  have hJs := gjkCenterListProg_support X F hF w z k hk ε (1 / 200) false
    (fun h ↦ Bool.noConfusion h) hJ
  simp only [hJs.2.2, ↓reduceIte, MetricProg.eval_map, PMF.toOuterMeasure_map_apply]
  have hsub : (fun sub ↦ (⟨J, combineLabeledSubsets ℓ sub⟩ : WeakCoreset 𝒳)) ⁻¹' GoodWᶜ ⊆
      { sub | ∃ j ∈ (Finset.univ : Finset (Fin m)).toList, ¬ SatisfiesCostPreservation
          ⟨inst.labelClass j, inst.facilities, inst.weight, inst.k⟩ z ε ⟨J, sub j⟩ } := by
    intro sub hsub_bad
    by_contra hall
    simp only [Set.mem_ofPred_eq, not_exists] at hall
    apply hsub_bad
    exact satisfiesMultiUniversalWeakCoreset_iff.mpr
      ⟨Finset.coe_subset.mpr hJs.1, hJgood,
        combineLabeledSubsets_spec inst sub fun j ↦ by
          by_contra hbad
          exact hall j ⟨Finset.mem_toList.mpr (Finset.mem_univ j), hbad⟩⟩
  have hprob := sampleLabelsListProg_prob_bad_le inst hz hk hε0 hε1 hδj J
    (Finset.univ : Finset (Fin m)).toList
  have hlen : ((Finset.univ : Finset (Fin m)).toList.length : ℝ) * δ_j ≤ 1 / 200 := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    dsimp only [δ_j]
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hrew : (m : ℝ) * (1 / (200 * ((m : ℝ) + 1))) =
        ((m : ℝ) / ((m : ℝ) + 1)) * (1 / 200) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    rw [hrew]
    exact mul_le_of_le_one_left (by norm_num) hfrac
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)).trans (hprob.trans hlen)

end Papers.arxiv_2305_16890
