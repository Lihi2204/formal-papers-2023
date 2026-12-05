module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.Measures

import Mathlib.Analysis.Convex.PathConnected

/-!
# Hausdorff Distance Theory, Nonexistence, and Construction of `cihi`

This module formalizes the Hausdorff-metric theory, nonexistence theorem on all nonempty compact
sets, topological lemmas, construction of the continuous similarity-invariant convexity measure
`ConvexityMeasure.cihi` on non-point compact sets, and counterexamples to proximity and remoteness
stability from Abel Douzal and Ferdinand Jacobé de Naurois, *Continuous Convexity Measures*
(arXiv:2306.02041v1).

## Main declarations

- **Hausdorff neighborhoods, finite density, and closed-neighborhood witness**:
  - `ConvexityMeasure.closedEpsNbhd`, `ConvexityMeasure.dist_le_iff_subset_closedEpsNbhd`,
    `ConvexityMeasure.dist_le_iff_exists_euclidean`,
    `ConvexityMeasure.dist_lt_iff_exists_euclidean`
  - `ConvexityMeasure.euclidean_exists_finset_subset_dist_lt`,
    `ConvexityMeasure.euclidean_dense_setOf_finite`
  - `ConvexityMeasure.erratum_one_real_witness`,
    `ConvexityMeasure.erratum_one_euclidean_witness`
- **Nonexistence on `NonemptyCompacts`**:
  - `ConvexityMeasure.eq_one_of_continuous_homothety_convex`,
    `ConvexityMeasure.not_exists_standardisedTwo_continuous_homothety`,
    `ConvexityMeasure.not_isConvexityMeasure`,
    `ConvexityMeasure.not_isConvexityMeasure_euclidean`,
    `ConvexityMeasure.not_exists_standardisedTwo_continuous_homothety_euclidean`
- **Closedness of convex compacts and continuity of diameter**:
  - `ConvexityMeasure.isClosed_setOf_convex_compacts`,
    `ConvexityMeasure.isOpen_setOf_not_convex_compacts`,
    `ConvexityMeasure.isClosed_setOf_convex_nontrivialCompacts`
  - `ConvexityMeasure.lipschitzWith_two_diam_compacts`,
    `ConvexityMeasure.continuous_diam_compacts`,
    `ConvexityMeasure.lipschitzWith_two_diam_nontrivialCompacts`,
    `ConvexityMeasure.continuous_diam_nontrivialCompacts`,
    `ConvexityMeasure.continuous_distToConvex_nontrivialCompacts`
- **Construction and properties of `cihi` on `NontrivialCompacts`**:
  - `ConvexityMeasure.isStandardisedOneNontrivial_cihi`,
    `ConvexityMeasure.cihi_mem_Icc_of_properSpace`,
    `ConvexityMeasure.isStandardisedTwoNontrivial_cihi`,
    `ConvexityMeasure.continuous_cihi`
  - `ConvexityMeasure.isIsometryInvariantNontrivial_cihi`,
    `ConvexityMeasure.isHomothetyInvariantNontrivial_cihi`,
    `ConvexityMeasure.isNonzeroHomothetyInvariantNontrivial_cihi`,
    `ConvexityMeasure.isTranslationInvariantNontrivial_cihi`,
    `ConvexityMeasure.isSimilarityInvariantNontrivial_cihi`
  - `ConvexityMeasure.isConvexityMeasureWithoutProximityNontrivial_cihi`,
    `ConvexityMeasure.euclidean_cihi_convexityMeasureWithoutProximity`,
    `ConvexityMeasure.euclidean_nontrivialCompacts_witness`
- **Proximity and remoteness-stability counterexamples for `cihi`**:
  - `ConvexityMeasure.not_hasProximityNontrivial_cihi`,
    `ConvexityMeasure.not_isRemotelyStableNontrivial_cihi`

## Source correspondence

References to arXiv:2306.02041v1 (`main_eng.tex`):
- Section 2.2 (lines 171–198): Hausdorff distance, $\varepsilon$-neighborhood characterization,
  and density of finite subsets.
- Section 3.1 (lines 202–218): nonexistence of continuous similarity-invariant convexity measures
  on $\mathbf{C}(\mathbb{R}^n)$ and restriction to $\mathbf{C}'(\mathbb{R}^n)$.
- Section 3.2 (lines 220–236): Hausdorff-closedness of convex compact sets.
- Section 3.3 (lines 238–253): $2$-Lipschitzness and continuity of diameter.
- Section 3.4 (lines 255–284): existence and invariance properties of $m_{\mathrm{cihi}}$.

## Formalization Notes

- Section 2.2 (lines 183–185): the closed $\varepsilon$-neighborhood characterization
  $A \subseteq V_\varepsilon(B) \land B \subseteq V_\varepsilon(A)$ is equivalent to the non-strict
  bound $d_H(A, B) \le \varepsilon$ (`ConvexityMeasure.dist_le_iff_subset_closedEpsNbhd`) rather
  than the strict bound $d_H(A, B) < \varepsilon$, as witnessed by $\{0\}$ and $\{e_0\}$ at
  $\varepsilon = 1$ (`ConvexityMeasure.erratum_one_euclidean_witness`).
- Section 3.4 (lines 256–284) and Section 4.3 (line 424): $m_{\mathrm{cihi}}(A) \ge 2/3$ for all
  $A \in \mathbf{C}'(E)$ (`ConvexityMeasure.two_div_three_le_cihi`), so `cihi` fails proximity
  (`ConvexityMeasure.not_hasProximityNontrivial_cihi`); moreover, on two separated translates of
  $[0, 1]^n$ in $\mathbb{R}^n$ ($n \ge 1$), `cihi` strictly decreases with the separation parameter
  $t \ge 2$, so `cihi` is not remotely stable
  (`ConvexityMeasure.not_isRemotelyStableNontrivial_cihi`).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped NNReal Pointwise RealInnerProductSpace Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 1: Hausdorff Neighborhoods, Finite Density, and Closed-Neighborhood Witness -/

section Neighborhoods

variable {E : Type*} [PseudoMetricSpace E]

/-- Closed $\varepsilon$-neighborhood $V_\varepsilon(K) = \{x \in E \mid d(x, K) \le \varepsilon\}$
of a nonempty compact set `K`. -/
def closedEpsNbhd (K : NonemptyCompacts E) (ε : ℝ) : Set E :=
  {x : E | Metric.infDist x (K : Set E) ≤ ε}

/-- Definitional unfolding of `ConvexityMeasure.closedEpsNbhd`. -/
theorem closedEpsNbhd_def (K : NonemptyCompacts E) (ε : ℝ) :
    closedEpsNbhd K ε = {x : E | Metric.infDist x (K : Set E) ≤ ε} := rfl

@[simp, grind =]
theorem mem_closedEpsNbhd {K : NonemptyCompacts E} {ε : ℝ} {x : E} :
    x ∈ closedEpsNbhd K ε ↔ Metric.infDist x (K : Set E) ≤ ε := Iff.rfl

end Neighborhoods

section MetricNeighborhoods

variable {E : Type*} [MetricSpace E]

/-- Non-strict Hausdorff distance `dist A B ≤ ε` (`0 ≤ ε`) holds if and only if each set lies in
the closed `ε`-neighborhood of the other. -/
theorem dist_le_iff_subset_closedEpsNbhd {A B : NonemptyCompacts E} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔ (A : Set E) ⊆ closedEpsNbhd B ε ∧ (B : Set E) ⊆ closedEpsNbhd A ε := by
  simpa only [Set.subset_def, SetLike.mem_coe, mem_closedEpsNbhd] using
    NonemptyCompacts.dist_le_iff hε

/-- Strict Hausdorff distance `dist A B < ε` holds if and only if each set lies in the open
`ε`-neighborhood `{x | Metric.infDist x K < ε}` of the other. -/
theorem dist_lt_iff_subset_openEpsNbhd {A B : NonemptyCompacts E} {ε : ℝ} :
    dist A B < ε ↔
      (A : Set E) ⊆ {x : E | Metric.infDist x (B : Set E) < ε} ∧
        (B : Set E) ⊆ {x : E | Metric.infDist x (A : Set E) < ε} := by
  simpa only [Set.subset_def, SetLike.mem_coe, Set.mem_ofPred_eq] using
    (NonemptyCompacts.dist_lt_iff (A := A) (B := B) (ε := ε))

end MetricNeighborhoods

section EuclideanNeighborhoodsAndDensity

/-- Non-strict `ε`-witness pair characterization of Hausdorff distance on
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem dist_le_iff_exists_euclidean {n : ℕ}
    {A B : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b ≤ ε) :=
  NonemptyCompacts.dist_le_iff_exists hε

/-- Strict `ε`-witness pair characterization of Hausdorff distance on
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem dist_lt_iff_exists_euclidean {n : ℕ}
    {A B : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    dist A B < ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b < ε) :=
  NonemptyCompacts.dist_lt_iff_exists

/-- Every nonempty compact subset `A` of `EuclideanSpace ℝ (Fin n)` admits a nonempty finite subset
`F ⊆ A` within Hausdorff distance `< ε` of `A` for any `ε > 0`. -/
theorem euclidean_exists_finset_subset_dist_lt {n : ℕ}
    (A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin n))) (hF : F.Nonempty),
      (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ A ∧ dist (NonemptyCompacts.ofFinset F hF) A < ε := by
  obtain ⟨F, hF, hsub, hdist⟩ := NonemptyCompacts.exists_finset_subset_dist_lt A hε
  refine ⟨F, hF, hsub, ?_⟩
  rwa [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_ofFinset]

/-- Finite nonempty compact subsets are dense in `NonemptyCompacts (EuclideanSpace ℝ (Fin n))` for
the Hausdorff metric. -/
theorem euclidean_dense_setOf_finite (n : ℕ) :
    Dense {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
      (A : Set (EuclideanSpace ℝ (Fin n))).Finite} :=
  NonemptyCompacts.dense_setOf_finite_of_metric

/-- One-dimensional closed-neighborhood sharpness witness: `{0}` and `{1}` in `ℝ` satisfy
`dist {0} {1} ≤ 1` and its closed-`1`-neighborhood witness condition, yet `¬ dist {0} {1} < 1`. -/
theorem erratum_one_real_witness :
    dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) ≤ 1 ∧
      ¬ dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) < 1 :=
  ⟨NonemptyCompacts.dist_singleton_zero_one_le_one.1,
    NonemptyCompacts.not_dist_singleton_zero_one_lt_one⟩

/-- Intended-domain closed-neighborhood witness on `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`:
`{0}` and `{e₀}` satisfy `{0} ⊆ closedEpsNbhd {e₀} 1` and `{e₀} ⊆ closedEpsNbhd {0} 1` as well as
`dist {0} {e₀} = 1`, refuting the strict-inequality characterization `dist < 1` with closed
`1`-neighborhoods. -/
theorem erratum_one_euclidean_witness {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    let A₀ : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := {0}
    let B₀ : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := {e₀}
    (A₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedEpsNbhd B₀ 1 ∧
      (B₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedEpsNbhd A₀ 1 ∧
        dist A₀ B₀ = 1 ∧ ¬ dist A₀ B₀ < 1 := by
  intro e₀ A₀ B₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hd_eq : dist (0 : EuclideanSpace ℝ (Fin n)) e₀ = 1 := by
    rw [dist_zero_left, he₀_norm]
  have hdist : dist A₀ B₀ = 1 := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton,
      NonemptyCompacts.coe_singleton, Metric.hausdorffDist_singleton, hd_eq]
  have hle : dist A₀ B₀ ≤ 1 := hdist.le
  have hsub := (dist_le_iff_subset_closedEpsNbhd zero_le_one).mp hle
  exact ⟨hsub.1, hsub.2, hdist, by rw [hdist]; exact lt_irrefl 1⟩

end EuclideanNeighborhoodsAndDensity

/-! ### Part 2: Nonexistence Theorem on `NonemptyCompacts` -/

section Nonexistence

/-- On any real normed vector space `E`, a continuous homothety-invariant functional
`f : NonemptyCompacts E → ℝ` satisfying `f {0} = 1` is identically `1`. -/
theorem eq_one_of_continuous_homothety_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : NonemptyCompacts E → ℝ} (hf_cont : Continuous f) (hf_hom : IsHomothetyInvariant f)
    (hf_zero : f {0} = 1) (K : NonemptyCompacts E) : f K = 1 := by
  have hconst : Tendsto (fun _ : ℕ ↦ f K) atTop (𝓝 (f {(0 : E)})) := by
    have ht := (hf_cont.tendsto _).comp (NonemptyCompacts.tendsto_inv_nat_smul_singleton_zero K)
    have heq : (fun k : ℕ ↦ f (((k + 1 : ℝ)⁻¹) • K)) = fun _ : ℕ ↦ f K := by
      ext k
      exact isHomothetyInvariant_iff.mp hf_hom K ((k + 1 : ℝ)⁻¹) (by positivity)
    simpa only [Function.comp_def, heq] using ht
  rw [tendsto_const_nhds_iff] at hconst
  exact hconst.trans hf_zero

/-- On any nontrivial real normed vector space `E`, there is no continuous homothety-invariant
functional `m : NonemptyCompacts E → ℝ` satisfying Standardisation 2 (`m A = 1 ↔ Convex ℝ A`). -/
theorem not_exists_standardisedTwo_continuous_homothety (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∃ m : NonemptyCompacts E → ℝ,
      IsStandardisedTwo m ∧ Continuous m ∧ IsHomothetyInvariant m := by
  rintro ⟨m, hm2, hm_cont, hm_hom⟩
  have hm_zero : m {(0 : E)} = 1 :=
    (isStandardisedTwo_iff.mp hm2 {(0 : E)}).mpr (by
      rw [NonemptyCompacts.coe_singleton]
      exact convex_singleton (0 : E))
  have hm_all : ∀ K : NonemptyCompacts E, m K = 1 :=
    eq_one_of_continuous_homothety_convex hm_cont hm_hom hm_zero
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let K : NonemptyCompacts E :=
    ⟨⟨({0, v} : Set E), (isCompact_singleton (x := v)).insert 0⟩, ⟨0, Set.mem_insert 0 {v}⟩⟩
  have hconv : Convex ℝ (K : Set E) := (isStandardisedTwo_iff.mp hm2 K).mp (hm_all K)
  have h0 : (0 : E) ∈ (K : Set E) := Set.mem_insert 0 {v}
  have hvK : v ∈ (K : Set E) := Set.mem_insert_of_mem 0 rfl
  have hmid : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • v ∈ (K : Set E) :=
    hconv h0 hvK (by positivity) (by positivity) (by norm_num)
  simp only [smul_zero, zero_add] at hmid
  rcases hmid with hhalf0 | hhalfv
  · exact hv ((smul_eq_zero.mp hhalf0).resolve_left (by norm_num))
  · have hsub : (1 / 2 - 1 : ℝ) • v = 0 := by
      rw [sub_smul, one_smul, hhalfv, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- On every real normed vector space `E` (including the zero-dimensional space), no functional
`m : NonemptyCompacts E → ℝ` satisfies all five convexity-measure axioms. -/
theorem not_isConvexityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : NonemptyCompacts E → ℝ) : ¬ IsConvexityMeasure m := by
  intro hm
  obtain ⟨-, hm2, hm_cont, hm_sim, hm_prox⟩ := isConvexityMeasure_iff.mp hm
  have hm_hom : IsHomothetyInvariant m := (isSimilarityInvariant_iff.mp hm_sim).2
  have hm_zero : m {(0 : E)} = 1 :=
    (isStandardisedTwo_iff.mp hm2 {(0 : E)}).mpr (by
      rw [NonemptyCompacts.coe_singleton]
      exact convex_singleton (0 : E))
  have hm_all : ∀ K : NonemptyCompacts E, m K = 1 :=
    eq_one_of_continuous_homothety_convex hm_cont hm_hom hm_zero
  obtain ⟨A, hA⟩ := hasProximity_iff.mp hm_prox
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hm_all] using hA
  rw [tendsto_const_nhds_iff] at h1
  exact one_ne_zero h1

/-- For every `n : ℕ` (including `n = 0`), there is no convexity measure on
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isConvexityMeasure_euclidean (n : ℕ)
    (m : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) → ℝ) : ¬ IsConvexityMeasure m :=
  not_isConvexityMeasure m

/-- For every `n : ℕ` with `1 ≤ n`, there is no continuous homothety-invariant functional on
`NonemptyCompacts (EuclideanSpace ℝ (Fin n))` satisfying Standardisation 2. -/
theorem not_exists_standardisedTwo_continuous_homothety_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ m : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) → ℝ,
      IsStandardisedTwo m ∧ Continuous m ∧ IsHomothetyInvariant m := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact not_exists_standardisedTwo_continuous_homothety (EuclideanSpace ℝ (Fin n))

end Nonexistence

/-! ### Part 3: Closedness of Convex Compacts and Continuity of Diameter -/

section ClosednessAndDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of convex nonempty compact subsets of a real normed space `E` is closed in the
Hausdorff metric topology on `NonemptyCompacts E`. -/
theorem isClosed_setOf_convex_compacts :
    IsClosed {A : NonemptyCompacts E | Convex ℝ (A : Set E)} :=
  NonemptyCompacts.isClosed_setOf_convex

/-- The set of non-convex nonempty compact subsets of `E` is open in `NonemptyCompacts E`. -/
theorem isOpen_setOf_not_convex_compacts :
    IsOpen {A : NonemptyCompacts E | ¬ Convex ℝ (A : Set E)} :=
  isClosed_setOf_convex_compacts.isOpen_compl

/-- The set of convex non-point compact subsets is closed in `NontrivialCompacts E`. -/
theorem isClosed_setOf_convex_nontrivialCompacts :
    IsClosed {A : NontrivialCompacts E | Convex ℝ (A.1 : Set E)} :=
  isClosed_setOf_convex_compacts.preimage continuous_subtype_val

omit [NormedSpace ℝ E] in
/-- Diameter is `2`-Lipschitz on `NonemptyCompacts E` with respect to the Hausdorff metric. -/
theorem lipschitzWith_two_diam_compacts :
    LipschitzWith 2 (fun A : NonemptyCompacts E ↦ Metric.diam (A : Set E)) :=
  NonemptyCompacts.lipschitzWith_two_diam

omit [NormedSpace ℝ E] in
/-- Diameter is continuous on `NonemptyCompacts E` with respect to the Hausdorff metric. -/
theorem continuous_diam_compacts :
    Continuous (fun A : NonemptyCompacts E ↦ Metric.diam (A : Set E)) :=
  NonemptyCompacts.continuous_diam

omit [NormedSpace ℝ E] in
/-- Diameter is `2`-Lipschitz on `NontrivialCompacts E`. -/
theorem lipschitzWith_two_diam_nontrivialCompacts :
    LipschitzWith 2 (fun A : NontrivialCompacts E ↦ Metric.diam (A.1 : Set E)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa only [Real.dist_eq, NNReal.coe_ofNat, Subtype.dist_eq] using
      NonemptyCompacts.abs_diam_sub_diam_le A.1 B.1

omit [NormedSpace ℝ E] in
/-- Diameter is continuous on `NontrivialCompacts E`. -/
@[continuity, fun_prop]
theorem continuous_diam_nontrivialCompacts :
    Continuous (fun A : NontrivialCompacts E ↦ Metric.diam (A.1 : Set E)) :=
  continuous_diam_compacts.comp continuous_subtype_val

/-- Distance to convex compacts `distToConvex` is continuous on `NontrivialCompacts E`. -/
@[continuity, fun_prop]
theorem continuous_distToConvex_nontrivialCompacts :
    Continuous (fun A : NontrivialCompacts E ↦ distToConvex A.1) :=
  continuous_distToConvex.comp continuous_subtype_val

end ClosednessAndDiameter

/-! ### Part 4: Construction and Properties of `cihi` on `NontrivialCompacts` -/

section CihiProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `cihi` satisfies Standardisation 1 on `NontrivialCompacts E`. -/
theorem isStandardisedOneNontrivial_cihi :
    IsStandardisedOneNontrivial (cihi (E := E)) :=
  isStandardisedOneNontrivial_iff.mpr fun A ↦ ⟨(cihi_pos A).le, cihi_le_one A⟩

/-- In a proper real normed space `E`, `cihi A` lies in `[2 / 3, 1]` for every
`A : NontrivialCompacts E`. -/
theorem cihi_mem_Icc_of_properSpace [ProperSpace E] (A : NontrivialCompacts E) :
    cihi A ∈ Set.Icc ((2 : ℝ) / 3) 1 :=
  ⟨two_div_three_le_cihi A, cihi_le_one A⟩

/-- `cihi` satisfies Standardisation 2 on `NontrivialCompacts E`: `cihi A = 1 ↔ Convex ℝ A`. -/
theorem isStandardisedTwoNontrivial_cihi :
    IsStandardisedTwoNontrivial (cihi (E := E)) :=
  isStandardisedTwoNontrivial_iff.mpr fun A ↦ cihi_eq_one_iff A

/-- `cihi` is continuous on `NontrivialCompacts E` for the Hausdorff metric. -/
@[continuity, fun_prop]
theorem continuous_cihi : Continuous (cihi (E := E)) := by
  have hfn : (cihi (E := E)) =
      fun A : NontrivialCompacts E ↦
        Metric.diam (A.1 : Set E) / (Metric.diam (A.1 : Set E) + distToConvex A.1) :=
    funext cihi_def
  rw [hfn]
  refine Continuous.div continuous_diam_nontrivialCompacts
    (continuous_diam_nontrivialCompacts.add continuous_distToConvex_nontrivialCompacts) ?_
  intro A
  exact (add_pos_of_pos_of_nonneg A.diam_pos (distToConvex_nonneg A.1)).ne'

/-- `cihi` is invariant under all isometric equivalences of `E`. -/
theorem isIsometryInvariantNontrivial_cihi :
    IsIsometryInvariantNontrivial (cihi (E := E)) :=
  isIsometryInvariantNontrivial_iff.mpr fun A f ↦ cihi_map_isometryEquiv f A

/-- `cihi` is invariant under positive homotheties on `NontrivialCompacts E`. -/
theorem isHomothetyInvariantNontrivial_cihi :
    IsHomothetyInvariantNontrivial (cihi (E := E)) :=
  isHomothetyInvariantNontrivial_iff.mpr fun A c hc ↦ cihi_smul c hc.ne' A

/-- `cihi` is invariant under all nonzero homotheties `c ≠ 0` on `NontrivialCompacts E`. -/
theorem isNonzeroHomothetyInvariantNontrivial_cihi :
    IsNonzeroHomothetyInvariantNontrivial (cihi (E := E)) :=
  isNonzeroHomothetyInvariantNontrivial_iff.mpr fun A c hc ↦ cihi_smul c hc A

/-- `cihi` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_cihi :
    IsTranslationInvariantNontrivial (cihi (E := E)) :=
  isTranslationInvariantNontrivial_iff.mpr fun A v ↦ cihi_vadd v A

/-- `cihi` is invariant under similarities on `NontrivialCompacts E`. -/
theorem isSimilarityInvariantNontrivial_cihi :
    IsSimilarityInvariantNontrivial (cihi (E := E)) :=
  isSimilarityInvariantNontrivial_iff.mpr
    ⟨isIsometryInvariantNontrivial_cihi, isHomothetyInvariantNontrivial_cihi⟩

/-- `cihi` satisfies all convexity-measure axioms except proximity on `NontrivialCompacts E`. -/
theorem isConvexityMeasureWithoutProximityNontrivial_cihi :
    IsConvexityMeasureWithoutProximityNontrivial (cihi (E := E)) :=
  isConvexityMeasureWithoutProximityNontrivial_iff.mpr
    ⟨isStandardisedOneNontrivial_cihi, isStandardisedTwoNontrivial_cihi,
      continuous_cihi, isSimilarityInvariantNontrivial_cihi⟩

/-- On `EuclideanSpace ℝ (Fin n)`, `cihi` is a continuous similarity-invariant convexity measure
without proximity on `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem euclidean_cihi_convexityMeasureWithoutProximity (n : ℕ) :
    IsConvexityMeasureWithoutProximityNontrivial
      (cihi (E := EuclideanSpace ℝ (Fin n))) :=
  isConvexityMeasureWithoutProximityNontrivial_cihi

end CihiProperties

/-! ### Part 5: Coordinate Hyperplane Bounds, Non-Vacuity, and Errata Counterexamples for `cihi` -/

private lemma abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  have hsq : |x i - y i| ^ 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, sq_abs]
    have hsingle : dist (x i) (y i) ^ 2 ≤ ∑ j, dist (x j) (y j) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ dist (x j) (y j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rwa [Real.dist_eq, sq_abs] at hsingle
  exact le_of_sq_le_sq hsq dist_nonneg

private lemma dist_ge_of_hyperplane_separation {n : ℕ}
    {A : NonemptyCompacts (EuclideanSpace ℝ (Fin n))} {i₀ : Fin n} {M δ : ℝ}
    (hsep : ∀ a ∈ A, δ ≤ |M - a i₀|) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ A)
    (h1 : ∃ x ∈ A, 2 * M = x i₀) (hδM : δ ≤ M) : δ ≤ distToConvex A := by
  rw [distToConvex_def]
  refine (Metric.le_infDist ⟨{(0 : EuclideanSpace ℝ (Fin n))}, by
    simp [convex_singleton]⟩).mpr fun C hC ↦ ?_
  by_contra! hlt
  obtain ⟨c₀, hc₀, hc₀_dist⟩ := A.exists_mem_dist_le C h0
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := h1
  obtain ⟨c₁, hc₁, hc₁_dist⟩ := A.exists_mem_dist_le C hx₁
  have hc₀_lt : c₀ i₀ < M := by
    have h1' : |c₀ i₀| ≤ dist (0 : EuclideanSpace ℝ (Fin n)) c₀ := by
      simpa using abs_coord_sub_le_dist 0 c₀ i₀
    have h2' : c₀ i₀ ≤ |c₀ i₀| := le_abs_self _
    linarith [hc₀_dist.trans_lt hlt]
  have hc₁_gt : M < c₁ i₀ := by
    have h1' : |x₁ i₀ - c₁ i₀| ≤ dist x₁ c₁ := abs_coord_sub_le_dist x₁ c₁ i₀
    have h2' : x₁ i₀ - c₁ i₀ ≤ |x₁ i₀ - c₁ i₀| := le_abs_self _
    linarith [hc₁_dist.trans_lt hlt]
  let s : ℝ := (M - c₀ i₀) / (c₁ i₀ - c₀ i₀)
  have hden : 0 < c₁ i₀ - c₀ i₀ := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  let m : EuclideanSpace ℝ (Fin n) := (1 - s) • c₀ + s • c₁
  have hmC : m ∈ C := hC hc₀ hc₁ h1s hs0 (by ring)
  have hm_coord : m i₀ = M := by
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
    field_simp [hden.ne']
    ring
  obtain ⟨a, haA, hma⟩ := C.exists_mem_dist_le A hmC
  have hma_lt : dist m a < δ := hma.trans_lt (by rwa [dist_comm])
  have hma_ge : δ ≤ dist m a :=
    (hsep a haA).trans (hm_coord ▸ abs_coord_sub_le_dist m a i₀)
  linarith

section NonVacuityWitness

/-- Intended-domain non-vacuity and sharpness witness for `cihi` on
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`): the space `NontrivialCompacts (EuclideanSpace ℝ (Fin n))`
contains both a convex segment with `cihi = 1` and the two-point set `{0, e₀}` with
`cihi = 2 / 3`. -/
theorem euclidean_nontrivialCompacts_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ A_conv A_nonconv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)),
      Convex ℝ (A_conv.1 : Set (EuclideanSpace ℝ (Fin n))) ∧
        ¬ Convex ℝ (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) ∧
        cihi A_conv = 1 ∧ cihi A_nonconv = 2 / 3 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) h
    simp [e₀] at h0
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  let seg_set : Set (EuclideanSpace ℝ (Fin n)) := segment ℝ 0 e₀
  have hseg_ne : seg_set.Nonempty := ⟨0, left_mem_segment ℝ 0 e₀⟩
  have hseg_comp : IsCompact seg_set := by
    rw [show seg_set = convexHull ℝ ({0, e₀} : Set (EuclideanSpace ℝ (Fin n))) from
      (convexHull_pair (0 : EuclideanSpace ℝ (Fin n)) e₀).symm]
    exact ((Set.finite_singleton e₀).insert 0).isCompact_convexHull ℝ
  have hseg_conv : Convex ℝ seg_set := convex_segment 0 e₀
  have hseg_nt : seg_set.Nontrivial :=
    ⟨0, left_mem_segment ℝ 0 e₀, e₀, right_mem_segment ℝ 0 e₀, he₀_ne.symm⟩
  let A_conv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨⟨seg_set, hseg_comp⟩, hseg_ne⟩, hseg_nt⟩
  let pair_set : Set (EuclideanSpace ℝ (Fin n)) := {0, e₀}
  have hpair_ne : pair_set.Nonempty := ⟨0, Set.mem_insert 0 {e₀}⟩
  have hpair_comp : IsCompact pair_set := (isCompact_singleton (x := e₀)).insert 0
  have hpair_nt : pair_set.Nontrivial :=
    ⟨0, Set.mem_insert 0 {e₀}, e₀, Set.mem_insert_of_mem 0 rfl, he₀_ne.symm⟩
  let A_nonconv : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨⟨pair_set, hpair_comp⟩, hpair_ne⟩, hpair_nt⟩
  have hnot_conv : ¬ Convex ℝ (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) := by
    intro h
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (A_nonconv.1 : Set _) := Set.mem_insert 0 {e₀}
    have h1 : e₀ ∈ (A_nonconv.1 : Set _) := Set.mem_insert_of_mem 0 rfl
    have hmid := h h0 h1 (by positivity) (by positivity) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_zero, zero_add] at hmid
    rcases hmid with hh0 | hhe
    · exact he₀_ne ((smul_eq_zero.mp hh0).resolve_left (by norm_num))
    · have hsub : (1 / 2 - 1 : ℝ) • e₀ = 0 := by rw [sub_smul, one_smul, hhe, sub_self]
      exact he₀_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hdiam_pair : Metric.diam (A_nonconv.1 : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun a ha b hb ↦ ?_
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · rw [dist_zero_left, he₀_norm]
      · rw [dist_zero_right, he₀_norm]
      · simp
    · have hd01 : dist (0 : EuclideanSpace ℝ (Fin n)) e₀ = 1 := by
        rw [dist_zero_left, he₀_norm]
      exact hd01 ▸ Metric.dist_le_diam_of_mem A_nonconv.isCompact.isBounded
        (Set.mem_insert 0 {e₀}) (Set.mem_insert_of_mem 0 rfl)
  have hdtc_pair : distToConvex A_nonconv.1 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · exact (distToConvex_le_diam_half A_nonconv.1).trans (by rw [hdiam_pair])
    · refine dist_ge_of_hyperplane_separation (i₀ := i₀) (M := 1 / 2) (δ := 1 / 2) ?_
        (Set.mem_insert 0 {e₀}) ⟨e₀, Set.mem_insert_of_mem 0 rfl, by simp [e₀]⟩ le_rfl
      intro a ha
      rcases ha with rfl | rfl
      · norm_num
      · simp [e₀]; norm_num
  refine ⟨A_conv, A_nonconv, hseg_conv, hnot_conv, (cihi_eq_one_iff A_conv).mpr hseg_conv, ?_⟩
  rw [cihi_def, hdiam_pair, hdtc_pair]
  norm_num

end NonVacuityWitness

section ErratumTwo

/-- `cihi` fails the proximity axiom in every proper real normed space `E` (since `2 / 3 ≤ cihi A`
on all of `NontrivialCompacts E`). -/
theorem not_hasProximityNontrivial_cihi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] : ¬ HasProximityNontrivial (cihi (E := E)) := by
  intro hprox
  obtain ⟨A, hA⟩ := hasProximityNontrivial_iff.mp hprox
  have hle : (2 : ℝ) / 3 ≤ 0 :=
    ge_of_tendsto hA (Eventually.of_forall fun k ↦ two_div_three_le_cihi (A k))
  norm_num at hle

private noncomputable def unitCube (n : ℕ) : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  let s : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}
  have hs_eq : s = (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  have hs_comp : IsCompact s := by
    rw [hs_eq]
    exact (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  ⟨⟨s, hs_comp⟩, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

private lemma convex_unitCube (n : ℕ) : Convex ℝ (unitCube n : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

private lemma isConnected_unitCube (n : ℕ) :
    IsConnected (unitCube n : Set (EuclideanSpace ℝ (Fin n))) :=
  (convex_unitCube n).isConnected (unitCube n).nonempty

private noncomputable def separatedCubes {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  CompactsOps.unionFin fun i : Fin 2 ↦ CompactsOps.vadd (if i = 0 then 0 else t • e₀) (unitCube n)

private lemma mem_separatedCubes_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ separatedCubes hn t ↔
      x ∈ unitCube n ∨ x ∈ CompactsOps.vadd (t • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (unitCube
          n) := by
  rw [separatedCubes, CompactsOps.mem_unionFin, Fin.exists_fin_two]
  simp

private lemma zero_mem_separatedCubes {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ separatedCubes hn t :=
  (mem_separatedCubes_iff hn t).mpr (Or.inl fun _ ↦ ⟨le_rfl, zero_le_one⟩)

private lemma ones_shift_mem_separatedCubes {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then t + 1 else (1 : ℝ)) ∈
      separatedCubes hn t := by
  refine (mem_separatedCubes_iff hn t).mpr (Or.inr ?_)
  refine CompactsOps.mem_vadd.mpr
    ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · simp [hi]

private lemma top_axis_mem_separatedCubes {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (t + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ separatedCubes hn t := by
  refine (mem_separatedCubes_iff hn t).mpr (Or.inr ?_)
  refine CompactsOps.mem_vadd.mpr
    ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun i ↦ ?_, ?_⟩
  · by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp
    · simp [hi]
  · ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    ring

private lemma separatedCubes_nontrivial {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))).Nontrivial := by
  refine ⟨0, zero_mem_separatedCubes hn t,
    (t + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), top_axis_mem_separatedCubes hn t, ?_⟩
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h
  simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one] at h0
  linarith

private lemma diam_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    Metric.diam (separatedCubes hn t : Set (EuclideanSpace ℝ (Fin n))) =
      √((t + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum_ones : (∑ _ ∈ Finset.univ.erase i₀, (1 : ℝ) ^ 2) = ((n - 1 : ℕ) : ℝ) := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun a ha b hb ↦ ?_
    have hcoord : ∀ x ∈ separatedCubes hn t,
        x i₀ ∈ Set.Icc (0 : ℝ) (t + 1) ∧ ∀ i, i ≠ i₀ → x i ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      rcases (mem_separatedCubes_iff hn t).mp hx with hx0 | hxt
      · exact ⟨⟨(hx0 i₀).1, (hx0 i₀).2.trans (by linarith)⟩, fun i _ ↦ hx0 i⟩
      · rcases CompactsOps.mem_vadd.mp hxt with ⟨y, hy, rfl⟩
        refine ⟨?_, fun i hi ↦ ?_⟩
        · have hy0 := hy i₀
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [show (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) i₀ = 1 from PiLp.single_eq_same 2 i₀ 1]
          exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
        · have hyi := hy i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [PiLp.single_eq_of_ne (p := 2) hi, mul_zero, zero_add]
          exact hyi
    obtain ⟨ha0, ha_rest⟩ := hcoord a ha
    obtain ⟨hb0, hb_rest⟩ := hcoord b hb
    have hsq : dist a b ^ 2 ≤ (t + 1) ^ 2 + ((n - 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.dist_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hd0 : dist (a i₀) (b i₀) ^ 2 ≤ (t + 1) ^ 2 := by
        rw [Real.dist_eq, sq_abs]
        have hab : |a i₀ - b i₀| ≤ t + 1 := abs_le.mpr ⟨by linarith [ha0.1, hb0.2],
          by linarith [ha0.2, hb0.1]⟩
        nlinarith [abs_nonneg (a i₀ - b i₀), sq_abs (a i₀ - b i₀)]
      have hdrest : ∑ i ∈ Finset.univ.erase i₀, dist (a i) (b i) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [← hsum_ones]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hai := ha_rest i hine
        have hbi := hb_rest i hine
        rw [Real.dist_eq, sq_abs]
        have hab : |a i - b i| ≤ 1 := abs_le.mpr ⟨by linarith [hai.1, hbi.2],
          by linarith [hai.2, hbi.1]⟩
        nlinarith [abs_nonneg (a i - b i), sq_abs (a i - b i)]
      linarith
    exact (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)
  · let b : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i = i₀ then t + 1 else (1 : ℝ))
    have hdist_sq : dist (0 : EuclideanSpace ℝ (Fin n)) b ^ 2 =
        (t + 1) ^ 2 + ((n - 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.dist_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hb0 : dist ((0 : EuclideanSpace ℝ (Fin n)) i₀) (b i₀) ^ 2 = (t + 1) ^ 2 := by
        simp only [PiLp.zero_apply, Real.dist_eq, zero_sub, abs_neg, sq_abs, b, ↓reduceIte]
      have hbrest : ∑ i ∈ Finset.univ.erase i₀,
          dist ((0 : EuclideanSpace ℝ (Fin n)) i) (b i) ^ 2 = ((n - 1 : ℕ) : ℝ) := by
        rw [← hsum_ones]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [b, hine, Real.dist_eq]
      rw [hb0, hbrest]
    have hdist_eq : dist (0 : EuclideanSpace ℝ (Fin n)) b =
        √((t + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq dist_nonneg, hdist_sq]
    exact hdist_eq ▸ Metric.dist_le_diam_of_mem (separatedCubes hn t).isCompact.isBounded
      (zero_mem_separatedCubes hn t) (ones_shift_mem_separatedCubes hn t)

private lemma distToConvex_separatedCubes {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    distToConvex (separatedCubes hn t) = (t - 1) / 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  refine le_antisymm ?_ ?_
  · let K_set : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) (if i = i₀ then t + 1 else 1)}
    have hK_eq : K_set = (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) (if i = i₀ then t + 1 else 1)) := by
      ext x
      simp only [K_set, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      rfl
    have hK_comp : IsCompact K_set := by
      rw [hK_eq]
      exact (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isCompact_preimage.mpr
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    let K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨K_set, hK_comp⟩, ⟨0, fun i ↦ ⟨le_rfl, by
        change (0 : ℝ) ≤ if i = i₀ then t + 1 else 1
        split_ifs <;> linarith⟩⟩⟩
    have hK_conv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) :=
      fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) _ (hx i) (hy i) ha hb hab
    have hdist_le : dist (separatedCubes hn t) K ≤ (t - 1) / 2 := by
      refine (NonemptyCompacts.dist_le_iff_exists (by linarith)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · refine ⟨a, ?_, by simp; linarith⟩
        intro j
        rcases (mem_separatedCubes_iff hn t).mp ha with ha0 | hat
        · exact ⟨(ha0 j).1, (ha0 j).2.trans (by split_ifs <;> linarith)⟩
        · rcases CompactsOps.mem_vadd.mp hat with ⟨y, hy, rfl⟩
          by_cases hj : j = i₀
          · have hyj := hy j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hj, ↓reduceIte]
            rw [show (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) i₀ = 1 from
              PiLp.single_eq_same 2 i₀ 1]
            exact ⟨by linarith [hj ▸ hyj.1], by linarith [hj ▸ hyj.2]⟩
          · have hyj := hy j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [PiLp.single_eq_of_ne (p := 2) hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
              mul_zero, zero_add]
            exact hyj
      · by_cases hb_lo : b i₀ ≤ 1
        · refine ⟨b, (mem_separatedCubes_iff hn t).mpr (Or.inl fun j ↦ ?_), by simp; linarith⟩
          by_cases hj : j = i₀
          · exact ⟨(hb j).1, hj ▸ hb_lo⟩
          · simpa [hj] using hb j
        · by_cases hb_hi : t ≤ b i₀
          · refine ⟨b, (mem_separatedCubes_iff hn t).mpr (Or.inr ?_), by simp; linarith⟩
            refine CompactsOps.mem_vadd.mpr ⟨b - t • e₀, fun j ↦ ?_, by abel⟩
            by_cases hj : j = i₀
            · have hbj : b j ∈ Set.Icc (0 : ℝ) (t + 1) := by simpa [hj] using hb j
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₀]
              rw [hj, PiLp.single_eq_same, mul_one]
              exact ⟨by linarith [hj ▸ hb_hi], by linarith [hj ▸ hbj.2]⟩
            · have hbj : b j ∈ Set.Icc (0 : ℝ) 1 := by simpa [hj] using hb j
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₀]
              rw [PiLp.single_eq_of_ne (p := 2) hj, mul_zero, sub_zero]
              exact hbj
          · push Not at hb_lo hb_hi
            by_cases hb_mid : b i₀ ≤ (t + 1) / 2
            · let a : EuclideanSpace ℝ (Fin n) := b + (1 - b i₀) • e₀
              have ha_mem : a ∈ separatedCubes hn t := by
                refine (mem_separatedCubes_iff hn t).mpr (Or.inl fun j ↦ ?_)
                by_cases hj : j = i₀
                · subst hj
                  simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀,
                    PiLp.single_eq_same, mul_one]
                  exact ⟨by linarith, by linarith⟩
                · have hbj : b j ∈ Set.Icc (0 : ℝ) 1 := by simpa [hj] using hb j
                  simp only [a, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀]
                  rw [PiLp.single_eq_of_ne (p := 2) hj, mul_zero, add_zero]
                  exact hbj
              refine ⟨a, ha_mem, ?_⟩
              have hd : dist a b = |1 - b i₀| := by
                rw [dist_eq_norm, show a - b = (1 - b i₀) • e₀ by simp [a], norm_smul,
                  Real.norm_eq_abs, he₀_norm, mul_one]
              rw [hd, abs_of_nonpos (by linarith)]
              linarith
            · push Not at hb_mid
              let a : EuclideanSpace ℝ (Fin n) := b + (t - b i₀) • e₀
              have ha_mem : a ∈ separatedCubes hn t := by
                refine (mem_separatedCubes_iff hn t).mpr (Or.inr ?_)
                refine CompactsOps.mem_vadd.mpr ⟨a - t • e₀, fun j ↦ ?_, by abel⟩
                by_cases hj : j = i₀
                · subst hj
                  simp only [a, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀,
                    PiLp.single_eq_same, mul_one]
                  exact ⟨by linarith, by linarith⟩
                · have hbj : b j ∈ Set.Icc (0 : ℝ) 1 := by simpa [hj] using hb j
                  simp only [a, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀]
                  rw [PiLp.single_eq_of_ne (p := 2) hj, mul_zero, mul_zero, add_zero, sub_zero]
                  exact hbj
              refine ⟨a, ha_mem, ?_⟩
              have hd : dist a b = |t - b i₀| := by
                rw [dist_eq_norm, show a - b = (t - b i₀) • e₀ by simp [a], norm_smul,
                  Real.norm_eq_abs, he₀_norm, mul_one]
              rw [hd, abs_of_nonneg (by linarith)]
              linarith
    exact (Metric.infDist_le_dist_of_mem hK_conv).trans hdist_le
  · refine dist_ge_of_hyperplane_separation (i₀ := i₀) (M := (t + 1) / 2) (δ := (t - 1) / 2) ?_
      (zero_mem_separatedCubes hn t)
      ⟨(t + 1) • e₀, top_axis_mem_separatedCubes hn t, by
        simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_eq_same, mul_one]; ring⟩
      (by linarith)
    intro a ha
    rcases (mem_separatedCubes_iff hn t).mp ha with ha0 | hat
    · rw [abs_of_nonneg (by linarith [(ha0 i₀).1, (ha0 i₀).2])]
      linarith [(ha0 i₀).2]
    · rcases CompactsOps.mem_vadd.mp hat with ⟨y, hy, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) i₀ = 1 from PiLp.single_eq_same 2 i₀ 1,
        mul_one]
      rw [abs_of_nonpos (by linarith [(hy i₀).1, (hy i₀).2])]
      linarith [(hy i₀).1]

private lemma cihi_separatedCubes_strictAnti {n : ℕ} (hn : 1 ≤ n) {t₁ t₂ : ℝ}
    (ht₁ : 2 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    cihi ⟨separatedCubes hn t₂, separatedCubes_nontrivial hn (by linarith)⟩ <
      cihi ⟨separatedCubes hn t₁, separatedCubes_nontrivial hn (by linarith)⟩ := by
  have ht₂ : 2 ≤ t₂ := ht₁.trans ht₁₂.le
  let A₁ : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨separatedCubes hn t₁, separatedCubes_nontrivial hn (by linarith)⟩
  let A₂ : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨separatedCubes hn t₂, separatedCubes_nontrivial hn (by linarith)⟩
  let D₁ := Metric.diam (A₁.1 : Set (EuclideanSpace ℝ (Fin n)))
  let D₂ := Metric.diam (A₂.1 : Set (EuclideanSpace ℝ (Fin n)))
  let H₁ := distToConvex A₁.1
  let H₂ := distToConvex A₂.1
  have hD₁ : D₁ = √((t₁ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) := diam_separatedCubes hn (by linarith)
  have hD₂ : D₂ = √((t₂ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) := diam_separatedCubes hn (by linarith)
  have hH₁ : H₁ = (t₁ - 1) / 2 := distToConvex_separatedCubes hn ht₁
  have hH₂ : H₂ = (t₂ - 1) / 2 := distToConvex_separatedCubes hn ht₂
  have hD₁_pos : 0 < D₁ := A₁.diam_pos
  have hD₂_pos : 0 < D₂ := A₂.diam_pos
  have hden₁ : 0 < D₁ + H₁ := add_pos hD₁_pos (by rw [hH₁]; linarith)
  have hden₂ : 0 < D₂ + H₂ := add_pos hD₂_pos (by rw [hH₂]; linarith)
  change D₂ / (D₂ + H₂) < D₁ / (D₁ + H₁)
  rw [div_lt_div_iff₀ hden₂ hden₁]
  suffices hcross : D₂ * H₁ < D₁ * H₂ by linarith
  have hsq_lt : (D₂ * (t₁ - 1)) ^ 2 < (D₁ * (t₂ - 1)) ^ 2 := by
    have hk : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hD₁_sq : D₁ ^ 2 = (t₁ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ) := by
      rw [hD₁, Real.sq_sqrt (by positivity)]
    have hD₂_sq : D₂ ^ 2 = (t₂ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ) := by
      rw [hD₂, Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, hD₁_sq, hD₂_sq]
    have hdiff : ((t₁ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) * (t₂ - 1) ^ 2 -
        ((t₂ + 1) ^ 2 + ((n - 1 : ℕ) : ℝ)) * (t₁ - 1) ^ 2 =
        4 * (t₂ - t₁) * (t₁ * t₂ - 1) +
          ((n - 1 : ℕ) : ℝ) * (t₂ - t₁) * (t₂ + t₁ - 2) := by ring
    have hpos1 : 0 < 4 * (t₂ - t₁) * (t₁ * t₂ - 1) := by
      have h1 : 0 < t₂ - t₁ := by linarith
      have h2 : 0 < t₁ * t₂ - 1 := by nlinarith
      positivity
    have hpos2 : 0 ≤ ((n - 1 : ℕ) : ℝ) * (t₂ - t₁) * (t₂ + t₁ - 2) := by
      exact mul_nonneg (mul_nonneg hk (by linarith)) (by linarith)
    linarith
  have hprod_lt : D₂ * (t₁ - 1) < D₁ * (t₂ - 1) := by
    nlinarith [mul_pos hD₁_pos (show 0 < t₂ - 1 by linarith),
      mul_pos hD₂_pos (show 0 < t₁ - 1 by linarith)]
  rw [hH₁, hH₂]
  linarith

/-- For every `n ≥ 1`, `cihi` fails remoteness stability on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`: two separated translates of the unit cube
`[0, 1]^n` yield a strictly decreasing value `cihi (A(t))` for `t ≥ 2`. -/
theorem not_isRemotelyStableNontrivial_cihi {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsRemotelyStableNontrivial (cihi (E := EuclideanSpace ℝ (Fin n))) := by
  intro hstab
  let C : Fin 2 → NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := fun _ ↦ unitCube n
  obtain ⟨R, -, c, hc⟩ := isRemotelyStableNontrivial_iff.mp hstab C (fun _ ↦ isConnected_unitCube n)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  let t₁ : ℝ := max 2 R
  let t₂ : ℝ := t₁ + 1
  have ht₁ : 2 ≤ t₁ := le_max_left 2 R
  have ht₁₂ : t₁ < t₂ := lt_add_one t₁
  have hsep_dist : ∀ t, 2 ≤ t → R ≤ t → ∀ i j : Fin 2, i ≠ j →
      R ≤ dist (if i = 0 then (0 : EuclideanSpace ℝ (Fin n)) else t • e₀)
        (if j = 0 then (0 : EuclideanSpace ℝ (Fin n)) else t • e₀) := by
    intro t ht2 htR i j hij
    have hnorm : dist (0 : EuclideanSpace ℝ (Fin n)) (t • e₀) = t := by
      rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he₀_norm,
        mul_one]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact absurd rfl hij
    · simp [hnorm, htR]
    · rw [dist_comm]
      exact htR.trans_eq hnorm.symm
    · exact absurd rfl hij
  have hc₁ : cihi ⟨separatedCubes hn t₁, separatedCubes_nontrivial hn (by linarith)⟩ = c :=
    hc (fun i ↦ if i = 0 then 0 else t₁ • e₀) (separatedCubes_nontrivial hn (by linarith))
      (hsep_dist t₁ ht₁ (le_max_right 2 R))
  have hc₂ : cihi ⟨separatedCubes hn t₂, separatedCubes_nontrivial hn (by linarith)⟩ = c :=
    hc (fun i ↦ if i = 0 then 0 else t₂ • e₀) (separatedCubes_nontrivial hn (by linarith))
      (hsep_dist t₂ (by linarith) ((le_max_right 2 R).trans ht₁₂.le))
  linarith [cihi_separatedCubes_strictAnti hn ht₁ ht₁₂]

end ErratumTwo

end ConvexityMeasure

end Papers.arxiv_2306_02041

end
