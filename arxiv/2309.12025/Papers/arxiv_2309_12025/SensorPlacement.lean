module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2309_12025.Defs
public import Papers.arxiv_2309_12025.Knapsack
public import Papers.arxiv_2309_12025.LinearApprox
public import Papers.arxiv_2309_12025.Override
public import Papers.arxiv_2309_12025.RobustLinearApprox
public import Papers.arxiv_2309_12025.Submodular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# $k$-Type Sensor Placement under a Knapsack Constraint ($\mathsf{kSPK}$) and Witnesses

Formalization of the $k$-type Sensor Placement under Knapsack constraint ($\mathsf{kSPK}$)
application from Section V.B (Definition 4 and eq. (7), `KSE.tex` lines 488–496) of Dung T. K. Ha,
Canh V. Pham, Tan D. Tran, and Huan X. Hoang (`arXiv:2309.12025v1`), reusing canonical
`Optimization.KSubpartition` (`KSet`) and `InformationTheory.SubmodularInformation.Basic`,
together with two concrete witnesses and end-to-end specializations of Theorems 1 and 2:

* **$\mathsf{kSPK}$ objective**: `spkObjective` via `InformationTheory.subsetEntropyRVReal` on
  `s.indexedGraph`, `IsKSPKOptimal` (Definition 4), `isKSubmodular_spkObjective`,
  `spkObjective_nonneg`, `spkObjective_mono_supp`, `exists_isKSPKOptimal`, and
  `laa_rla_spkObjective_approx`.
* **Strict non-monotone $k$-submodular witness**: complete-graph $K_3$ component cut
  `nonMonotoneCutFn` on `KSet 2 (Fin 3)`, `nonMonotoneCutFn_ksmk_witness`, and the joint
  non-vacuity witness `rla_nonMonotoneCutFn_joint_witness` for `laa_theorem1` and `rla_theorem2`.
* **Correlated binary sensor witness**: `witnessSensorObs` under `witnessSensorMeasure` on
  `Fin 4` (`k = 2`, `V = Fin 2`), with strict submodularity and `witnessSensor_kspk_optimal`.
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function MeasureTheory Optimization ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### The $k$-type Sensor Placement under Knapsack constraint ($\mathsf{kSPK}$) problem -/

section SensorPlacementProblem

variable {Ω V : Type*} {k : ℕ} [MeasurableSpace Ω] [DecidableEq V]
  {X : V × Fin k → Type*} [∀ p, Fintype (X p)] [∀ p, MeasurableSpace (X p)]

/-- Joint subset Shannon entropy of a.e.-measurable finite-valued random variables is an
`IsPolymatroidFn`, obtained from `InformationTheory.IsPolymatroidRank.isPolymatroidFn`. -/
theorem isPolymatroidFn_subsetEntropyRVReal {I : Type*} [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSingletonClass (Y i)] {R : ∀ i : I, Ω → Y i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hR : ∀ i, AEMeasurable (R i) P) :
    IsPolymatroidFn (InformationTheory.subsetEntropyRVReal R P) :=
  PaperLib.InformationTheory.IsPolymatroidRank.isPolymatroidFn
    (InformationTheory.isPolymatroidRank_subsetEntropyRVReal hR)

/-- Information-gain objective $f(\mathbf{s}) = H(\bigcup_{e \in \mathrm{supp}(\mathbf{s})}
\{R_e^{\mathbf{s}(e)}\})$ of the $\mathsf{kSPK}$ problem via
`InformationTheory.subsetEntropyRVReal` on `s.indexedGraph`. -/
noncomputable def spkObjective (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (s : KSet k V) : ℝ :=
  InformationTheory.subsetEntropyRVReal R P s.indexedGraph

/-- Definitional unfolding of `spkObjective`. -/
theorem spkObjective_def (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω) (s : KSet k V) :
    spkObjective R P s = InformationTheory.subsetEntropyRVReal R P s.indexedGraph := by rfl

/-- The empty sensor placement `⊥` has zero information gain. -/
@[simp, grind =]
theorem spkObjective_bot (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    [IsProbabilityMeasure P] : spkObjective R P (⊥ : KSet k V) = 0 := by
  have hbot : (⊥ : KSet k V).indexedGraph = ∅ := by
    ext ⟨a, j⟩; simp
  rw [spkObjective_def, hbot, InformationTheory.subsetEntropyRVReal_empty]

/-- Express `spkObjective R P s` via `InformationTheory.shannonEntropyRVReal`. -/
theorem spkObjective_eq_shannonEntropyRVReal (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (s : KSet k V) :
    spkObjective R P s =
      InformationTheory.shannonEntropyRVReal (fun ω (p : s.indexedGraph) ↦ R p.1 ω) P := by
  rw [spkObjective_def, InformationTheory.subsetEntropyRVReal_eq_shannonEntropyRVReal]

/-- On a singleton placement `(e, i)`, `spkObjective` equals the Shannon entropy of `R (e, i)`. -/
theorem spkObjective_kSingleton [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} (e : V) (i : Fin k)
    (hRei : AEMeasurable (R (e, i)) P) :
    spkObjective R P (kSingleton e i) =
      InformationTheory.shannonEntropyRVReal (R (e, i)) P := by
  rw [spkObjective_eq_shannonEntropyRVReal, indexedGraph_kSingleton]
  let evalEquiv : (∀ p : ({(e, i)} : Finset (V × Fin k)), X p.1) ≃ᵐ X (e, i) :=
    { toFun := fun f ↦ f ⟨(e, i), Finset.mem_singleton_self (e, i)⟩
      invFun := fun x p ↦ (Finset.mem_singleton.mp p.2).symm ▸ x
      left_inv := fun f ↦ funext fun ⟨q, hq⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hq; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun ⟨q, hq⟩ ↦ by
        obtain rfl := Finset.mem_singleton.mp hq; exact measurable_id }
  have hae : AEMeasurable (fun ω (p : ({(e, i)} : Finset (V × Fin k))) ↦ R p.1 ω) P :=
    AEMeasurable.of_eval fun ⟨q, hq⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hq; exact hRei
  exact (InformationTheory.shannonEntropyRVReal_comp_equiv evalEquiv hae).symm

/-- The $\mathsf{kSPK}$ entropy objective `spkObjective R P` is $k$-submodular. -/
theorem isKSubmodular_spkObjective [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P) : IsKSubmodular (spkObjective R P) := by
  have hpoly := isPolymatroidFn_subsetEntropyRVReal hR
  exact (isKSubmodular_comp_indexedGraph_of_isPolymatroidFn hpoly).1

/-- The $\mathsf{kSPK}$ entropy objective is everywhere nonnegative. -/
theorem spkObjective_nonneg (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    [IsProbabilityMeasure P] (s : KSet k V) : 0 ≤ spkObjective R P s := by
  rw [spkObjective_eq_shannonEntropyRVReal, InformationTheory.shannonEntropyRVReal_def]
  exact InformationTheory.shannonEntropyReal_nonneg _

/-- Monotonicity of `spkObjective` under coordinatewise $k$-set inclusion `x ≤ y`. -/
theorem spkObjective_mono_supp [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P) {x y : KSet k V} (hxy : x ≤ y) :
    spkObjective R P x ≤ spkObjective R P y := by
  have hsub : x.indexedGraph ⊆ y.indexedGraph := fun ⟨a, j⟩ h ↦
    KSubpartition.mem_indexedGraph_iff.mpr (hxy j (KSubpartition.mem_indexedGraph_iff.mp h))
  rw [spkObjective_def, spkObjective_def]
  exact (InformationTheory.isPolymatroidRank_subsetEntropyRVReal hR).mono hsub

/-- `spkObjective R P` is monotone on `KSet k V`. -/
theorem spkObjective_monotone [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P) : Monotone (spkObjective R P) :=
  fun _ _ hxy ↦ spkObjective_mono_supp hR hxy

/-- Adding `(e, i)` at `e ∉ x.supp` yields nonnegative marginal information gain. -/
theorem spkObjective_marginalGain_nonneg [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P) {x : KSet k V} {e : V} (he : e ∉ x.supp) (i : Fin k) :
    0 ≤ marginalGain (spkObjective R P) e i x := by
  rw [marginalGain_def, sub_nonneg]
  exact spkObjective_mono_supp hR (KSubpartition.le_assign_of_notMem_supp i he)

/-- Joint sensor entropy is at most the sum of marginal entropies of the selected sensors. -/
theorem spkObjective_le_sum_singleton [∀ p, MeasurableSingletonClass (X p)]
    {R : ∀ p : V × Fin k, Ω → X p} {P : Measure Ω} [IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P) (s : KSet k V) :
    spkObjective R P s ≤
      ∑ p ∈ s.indexedGraph, InformationTheory.shannonEntropyRVReal (R p) P := by
  have hle := (isPolymatroidFn_subsetEntropyRVReal hR).le_sum_singleton s.indexedGraph
  rw [← spkObjective_def] at hle
  refine hle.trans_eq (Finset.sum_congr rfl fun ⟨e, i⟩ _ ↦ ?_)
  rw [← indexedGraph_kSingleton e i, ← spkObjective_def, spkObjective_kSingleton e i (hR _)]

/-- A $k$-set $\mathbf{o} \in (k+1)^V$ is **$\mathsf{kSPK}$-optimal** if $c(\mathbf{o}) \le B$
and $\mathbf{o}$ maximizes `spkObjective R P` among all knapsack-feasible $k$-sets. -/
def IsKSPKOptimal (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (c : V → ℝ) (B : ℝ) (o : KSet k V) : Prop :=
  IsKnapsackOptimal (spkObjective R P) c B o

/-- Definitional equality for `IsKSPKOptimal`. -/
theorem isKSPKOptimal_def (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (c : V → ℝ) (B : ℝ) (o : KSet k V) :
    IsKSPKOptimal R P c B o = IsKnapsackOptimal (spkObjective R P) c B o := by rfl

/-- Characterization of `IsKSPKOptimal`. -/
@[simp, grind =]
theorem isKSPKOptimal_iff (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (c : V → ℝ) (B : ℝ) (o : KSet k V) :
    IsKSPKOptimal R P c B o ↔
      kCost c o ≤ B ∧
        ∀ x : KSet k V, kCost c x ≤ B → spkObjective R P x ≤ spkObjective R P o := by
  rw [isKSPKOptimal_def, isKnapsackOptimal_def, isKnapsackFeasible_iff]
  simp [isKnapsackFeasible_iff]

/-- On any finite location set `V` with `0 ≤ B`, every $\mathsf{kSPK}$ instance attains an
optimal placement. -/
theorem exists_isKSPKOptimal [Finite V] (R : ∀ p : V × Fin k, Ω → X p) (P : Measure Ω)
    (c : V → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ o : KSet k V, IsKSPKOptimal R P c B o :=
  exists_isKnapsackOptimal (spkObjective R P) c hB

end SensorPlacementProblem

/-! ### Strict non-monotone $k$-submodular witness via graph cuts -/

section NonMonotoneCutWitness

private def graphCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then (1 : ℝ) else 0

private lemma graphCut_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    graphCut G S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then (1 : ℝ) else 0 := rfl

private lemma card_edgeBoundaryFinset_cast_eq_graphCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((G.edgeBoundaryFinset S).card : ℝ) = graphCut G S := by
  rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S, graphCut_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hflt : G.neighborFinset u \ S = (Finset.univ \ S).filter (G.Adj u) := by
    ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [hflt, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

private lemma graphCut_insert_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {e : V} (he : e ∉ S) :
    graphCut G (insert e S) - graphCut G S =
      (∑ v : V, if G.Adj e v then (1 : ℝ) else 0) -
        2 * ∑ v ∈ S, if G.Adj e v then (1 : ℝ) else 0 := by
  let w : V → V → ℝ := fun u v ↦ if G.Adj u v then (1 : ℝ) else 0
  let T : Finset V := Finset.univ \ insert e S
  have heT : e ∉ T := by simp [T]
  have hsdiff : Finset.univ \ S = insert e T := by
    ext v; simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hve : v = e <;> simp [hve, he]
  have h1 : graphCut G (insert e S) = (∑ v ∈ T, w e v) + ∑ u ∈ S, ∑ v ∈ T, w u v := by
    rw [graphCut_def, Finset.sum_insert he]
  have h2 : graphCut G S = (∑ u ∈ S, w u e) + ∑ u ∈ S, ∑ v ∈ T, w u v := by
    rw [graphCut_def, hsdiff,
      Finset.sum_congr rfl (fun u _ ↦ Finset.sum_insert heT), Finset.sum_add_distrib]
  have hsymm : (∑ u ∈ S, w u e) = ∑ v ∈ S, w e v :=
    Finset.sum_congr rfl fun u _ ↦ by simp only [w, G.adj_comm]
  have hT_add : (∑ v ∈ T, w e v) + ∑ v ∈ S, w e v = ∑ v : V, w e v := by
    have hsplit := Finset.sum_sdiff (f := w e) (Finset.subset_univ S)
    rw [hsdiff, Finset.sum_insert heT, show w e e = 0 by simp [w], zero_add] at hsplit
    exact hsplit
  linarith

/-- Sum of component edge-boundary sizes $f(\mathbf{x}) = \sum_{i \in [k]} |\partial_G(X_i)|$ via
`SimpleGraph.edgeBoundaryFinset`. -/
def sumGraphCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : KSet k V) : ℝ :=
  ∑ i : Fin k, ((G.edgeBoundaryFinset (x.parts i)).card : ℝ)

/-- Definitional unfolding of `sumGraphCut`. -/
theorem sumGraphCut_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : KSet k V) :
    sumGraphCut G k x = ∑ i : Fin k, ((G.edgeBoundaryFinset (x.parts i)).card : ℝ) := by rfl

private lemma sumGraphCut_eq_sum_graphCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : KSet k V) :
    sumGraphCut G k x = ∑ i : Fin k, graphCut G (x.parts i) :=
  Finset.sum_congr rfl fun i _ ↦ card_edgeBoundaryFinset_cast_eq_graphCut G (x.parts i)

/-- `sumGraphCut` vanishes on `⊥`. -/
@[simp, grind =]
theorem sumGraphCut_bot {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : sumGraphCut G k ⊥ = 0 := by simp [sumGraphCut_def]

/-- `sumGraphCut` is everywhere nonnegative. -/
theorem sumGraphCut_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (x : KSet k V) : 0 ≤ sumGraphCut G k x := by
  rw [sumGraphCut_def]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma marginalGain_sumGraphCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {x : KSet k V} {e : V} (he : e ∉ x.supp) (i : Fin k) :
    marginalGain (sumGraphCut G k) e i x =
      (∑ v : V, if G.Adj e v then (1 : ℝ) else 0) -
        2 * ∑ v ∈ x.parts i, if G.Adj e v then (1 : ℝ) else 0 := by
  rw [marginalGain_eq_sqcup_kSingleton he, sumGraphCut_eq_sum_graphCut, sumGraphCut_eq_sum_graphCut,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin k,
      graphCut G ((x.sqcup (kSingleton e i)).parts j) - graphCut G (x.parts j) =
        if j = i then graphCut G (insert e (x.parts i)) - graphCut G (x.parts i) else 0 :=
    fun j ↦ by
      rw [sqcup_kSingleton_parts_of_notMem_supp he i j]
      by_cases hji : j = i <;> simp [hji]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i))]
  exact graphCut_insert_sub G fun hei ↦ he (x.subset_supp i hei)

/-- `sumGraphCut G k` is $k$-submodular for every finite simple graph `G` and every `k`. -/
theorem isKSubmodular_sumGraphCut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : IsKSubmodular (sumGraphCut G k) := by
  rw [isKSubmodular_iff_orthantSubmodular_and_pairwiseMonotone]
  constructor
  · intro x y hxy i e hey
    have hex : e ∉ x.supp := fun h ↦ hey (KSubpartition.supp_mono hxy h)
    change marginalGain (sumGraphCut G k) e i y ≤ marginalGain (sumGraphCut G k) e i x
    rw [marginalGain_sumGraphCut G k hey i, marginalGain_sumGraphCut G k hex i]
    have hle : (∑ v ∈ x.parts i, if G.Adj e v then (1 : ℝ) else 0) ≤
        ∑ v ∈ y.parts i, if G.Adj e v then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (hxy i) fun _ _ _ ↦ by split_ifs <;> norm_num
    linarith
  · intro x i j hij e hex
    change 0 ≤ marginalGain (sumGraphCut G k) e i x + marginalGain (sumGraphCut G k) e j x
    rw [marginalGain_sumGraphCut G k hex i, marginalGain_sumGraphCut G k hex j]
    have hunion :
        (∑ v ∈ x.parts i, if G.Adj e v then (1 : ℝ) else 0) +
          (∑ v ∈ x.parts j, if G.Adj e v then (1 : ℝ) else 0) =
        ∑ v ∈ x.parts i ∪ x.parts j, if G.Adj e v then (1 : ℝ) else 0 :=
      (Finset.sum_union (x.disjoint_parts_of_ne hij)).symm
    have hle :
        (∑ v ∈ x.parts i ∪ x.parts j, if G.Adj e v then (1 : ℝ) else 0) ≤
          ∑ v : V, if G.Adj e v then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> norm_num
    linarith

/-- Strict non-monotone $2$-submodular witness on `Fin 3` given by the sum of component cuts on
the complete graph $K_3$: $f(X_0, X_1) = |\partial_{K_3}(X_0)| + |\partial_{K_3}(X_1)|$. -/
def nonMonotoneCutFn (x : KSet 2 (Fin 3)) : ℝ :=
  sumGraphCut (⊤ : SimpleGraph (Fin 3)) 2 x

/-- Definitional unfolding of `nonMonotoneCutFn` as a function. -/
theorem nonMonotoneCutFn_def : nonMonotoneCutFn = sumGraphCut (⊤ : SimpleGraph (Fin 3)) 2 := by rfl

/-- Two-component edge-boundary formula for `nonMonotoneCutFn`. -/
theorem nonMonotoneCutFn_apply (x : KSet 2 (Fin 3)) :
    nonMonotoneCutFn x =
      (((⊤ : SimpleGraph (Fin 3)).edgeBoundaryFinset (x.parts 0)).card : ℝ) +
        (((⊤ : SimpleGraph (Fin 3)).edgeBoundaryFinset (x.parts 1)).card : ℝ) := by
  rw [nonMonotoneCutFn_def, sumGraphCut_def, Fin.sum_univ_two]

/-- `nonMonotoneCutFn` is normalized at `⊥`. -/
@[simp, grind =]
theorem nonMonotoneCutFn_bot : nonMonotoneCutFn ⊥ = 0 :=
  sumGraphCut_bot (⊤ : SimpleGraph (Fin 3)) 2

/-- `nonMonotoneCutFn` is everywhere nonnegative. -/
theorem nonMonotoneCutFn_nonneg (x : KSet 2 (Fin 3)) : 0 ≤ nonMonotoneCutFn x :=
  sumGraphCut_nonneg (⊤ : SimpleGraph (Fin 3)) 2 x

/-- `nonMonotoneCutFn` is $2$-submodular. -/
theorem isKSubmodular_nonMonotoneCutFn : IsKSubmodular nonMonotoneCutFn :=
  isKSubmodular_sumGraphCut (⊤ : SimpleGraph (Fin 3)) 2

/-- Evaluating `nonMonotoneCutFn` at `kSingleton 0 0` gives `2 > 0`. -/
theorem nonMonotoneCutFn_kSingleton_zero_pos :
    0 < nonMonotoneCutFn (kSingleton (0 : Fin 3) (0 : Fin 2)) := by
  rw [nonMonotoneCutFn_apply, card_edgeBoundaryFinset_cast_eq_graphCut,
    card_edgeBoundaryFinset_cast_eq_graphCut, kSingleton_parts, kSingleton_parts,
    graphCut_def, graphCut_def]
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Finset.sum_singleton, Finset.sum_empty,
    add_zero, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Fin.sum_univ_three]
  norm_num

private lemma graphCut_top_fin3_le_two (S : Finset (Fin 3)) :
    graphCut (⊤ : SimpleGraph (Fin 3)) S ≤ 2 := by
  have hsdiff : (Finset.univ \ S).card = 3 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hle : graphCut (⊤ : SimpleGraph (Fin 3)) S ≤ (S.card : ℝ) * ((3 - S.card : ℕ) : ℝ) := by
    calc graphCut (⊤ : SimpleGraph (Fin 3)) S
        = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
            if (⊤ : SimpleGraph (Fin 3)).Adj u v then (1 : ℝ) else 0 := rfl
      _ ≤ ∑ _u ∈ S, ∑ _v ∈ Finset.univ \ S, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
      _ = (S.card : ℝ) * ((3 - S.card : ℕ) : ℝ) := by simp [hsdiff, nsmul_eq_mul]
  have hcard : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
  have hprod : (S.card : ℝ) * ((3 - S.card : ℕ) : ℝ) ≤ 2 := by
    interval_cases hc : S.card <;> norm_num
  exact hle.trans hprod

private lemma nonMonotoneCutFn_gain_at_pair :
    let x : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 0)]
    (2 : Fin 3) ∉ x.supp ∧ marginalGain nonMonotoneCutFn 2 0 x = -2 := by
  dsimp only
  let x : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 0)]
  have hex : (2 : Fin 3) ∉ x.supp := by simp [x, supp_kOfPairs]
  have hnodup : (([(0, 0), (1, 0)] : List (Fin 3 × Fin 2)).map Prod.fst).Nodup := by decide
  have hx0 : x.parts 0 = {0, 1} := by
    ext a; rw [mem_kOfPairs_parts_iff hnodup]; fin_cases a <;> decide
  have hgain : marginalGain nonMonotoneCutFn 2 0 x = -2 := by
    rw [nonMonotoneCutFn_def, marginalGain_sumGraphCut _ 2 hex 0, hx0,
      Fin.sum_univ_three, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  exact ⟨hex, hgain⟩

/-- `nonMonotoneCutFn` is strictly non-monotone (`marginalGain nonMonotoneCutFn 2 0 x = -2 < 0`). -/
theorem nonMonotoneCutFn_strict_nonmonotone :
    ∃ x : KSet 2 (Fin 3), ∃ e : Fin 3, ∃ i : Fin 2,
      e ∉ x.supp ∧ marginalGain nonMonotoneCutFn e i x < 0 :=
  ⟨kOfPairs [(0, 0), (1, 0)], 2, 0, nonMonotoneCutFn_gain_at_pair.1,
    by linarith [nonMonotoneCutFn_gain_at_pair.2]⟩

/-- Concrete $\mathsf{kSMK}$ witness on `k = 2`, `V = Fin 3`, budget `B = 2`, and positive
distinct costs `c = ![1/2, 1, 3/2]`. -/
theorem nonMonotoneCutFn_ksmk_witness :
    let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    let B : ℝ := 2
    let o : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 1)]
    (∀ e, 0 < c e ∧ c e ≤ B) ∧ Function.Injective c ∧
      nonMonotoneCutFn ⊥ = 0 ∧ (∀ x, 0 ≤ nonMonotoneCutFn x) ∧
      IsKSubmodular nonMonotoneCutFn ∧ IsKnapsackOptimal nonMonotoneCutFn c B o ∧
      (∃ x : KSet 2 (Fin 3), ∃ e : Fin 3, ∃ i : Fin 2,
        IsKnapsackFeasible c B x ∧ e ∉ x.supp ∧ marginalGain nonMonotoneCutFn e i x < 0) := by
  dsimp only
  let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
  let B : ℝ := 2
  let o : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 1)]
  have hc_pos_le : ∀ e : Fin 3, 0 < c e ∧ c e ≤ B := fun e ↦ by
    fin_cases e <;> norm_num [c, B]
  have hc_inj : Function.Injective c := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> (first | rfl | norm_num [c] at hab)
  have hnodup_o : (([(0, 0), (1, 1)] : List (Fin 3 × Fin 2)).map Prod.fst).Nodup := by decide
  have ho_cost : kCost c o = 3 / 2 := by rw [kCost_kOfPairs_of_nodup c hnodup_o]; norm_num [c]
  have ho0 : o.parts 0 = {0} := by
    ext a; rw [mem_kOfPairs_parts_iff hnodup_o]; fin_cases a <;> decide
  have ho1 : o.parts 1 = {1} := by
    ext a; rw [mem_kOfPairs_parts_iff hnodup_o]; fin_cases a <;> decide
  have ho_val : nonMonotoneCutFn o = 4 := by
    rw [nonMonotoneCutFn_apply, card_edgeBoundaryFinset_cast_eq_graphCut,
      card_edgeBoundaryFinset_cast_eq_graphCut, ho0, ho1, graphCut_def, graphCut_def]
    simp only [Finset.sum_singleton, Finset.sum_sdiff_eq_sub, Finset.subset_univ,
      Fin.sum_univ_three]
    norm_num
  have hopt : IsKnapsackOptimal nonMonotoneCutFn c B o := by
    rw [isKnapsackOptimal_def]
    refine ⟨by rw [isKnapsackFeasible_iff, ho_cost]; norm_num [B], fun x _ ↦ ?_⟩
    rw [nonMonotoneCutFn_apply, card_edgeBoundaryFinset_cast_eq_graphCut,
      card_edgeBoundaryFinset_cast_eq_graphCut, ho_val]
    linarith [graphCut_top_fin3_le_two (x.parts 0), graphCut_top_fin3_le_two (x.parts 1)]
  let x : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 0)]
  have hnodup_x : (([(0, 0), (1, 0)] : List (Fin 3 × Fin 2)).map Prod.fst).Nodup := by decide
  have hx_feas : IsKnapsackFeasible c B x := by
    rw [isKnapsackFeasible_iff, kCost_kOfPairs_of_nodup c hnodup_x]; norm_num [c, B]
  exact ⟨hc_pos_le, hc_inj, nonMonotoneCutFn_bot, nonMonotoneCutFn_nonneg,
    isKSubmodular_nonMonotoneCutFn, hopt,
    ⟨x, 2, 0, hx_feas, nonMonotoneCutFn_gain_at_pair.1,
      by linarith [nonMonotoneCutFn_gain_at_pair.2]⟩⟩

end NonMonotoneCutWitness

/-! ### Non-degenerate correlated binary sensor witness for $\mathsf{kSPK}$ -/

section SensorPlacementWitness

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def witnessSensorMeasure : Measure (Fin 4) :=
  (PMF.uniformFintype (Fin 4)).toMeasure

/-- Definitional unfolding of `witnessSensorMeasure`. -/
theorem witnessSensorMeasure_def :
    witnessSensorMeasure = (PMF.uniformFintype (Fin 4)).toMeasure := by rfl

/-- `witnessSensorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessSensorMeasure : IsProbabilityMeasure witnessSensorMeasure := by
  rw [witnessSensorMeasure_def]; infer_instance

/-- Correlated binary sensor observations (`k = 2`, `V = Fin 2`, `Ω = Fin 4`). -/
def witnessSensorObs (p : Fin 2 × Fin 2) (ω : Fin 4) : Bool :=
  if p.1 = 0 then
    if p.2 = 0 then decide (ω.val < 2) else decide (ω.val % 2 = 0)
  else
    if p.2 = 0 then decide (ω.val = 0 ∨ ω.val = 3) else decide (ω.val = 1 ∨ ω.val = 2)

/-- Definitional unfolding of `witnessSensorObs`. -/
theorem witnessSensorObs_def (p : Fin 2 × Fin 2) (ω : Fin 4) :
    witnessSensorObs p ω =
      (if p.1 = 0 then
        if p.2 = 0 then decide (ω.val < 2) else decide (ω.val % 2 = 0)
      else
        if p.2 = 0 then decide (ω.val = 0 ∨ ω.val = 3) else decide (ω.val = 1 ∨ ω.val = 2)) := by
  rfl

/-- Every `witnessSensorObs p` is a.e.-measurable under `witnessSensorMeasure`. -/
theorem aemeasurable_witnessSensorObs (p : Fin 2 × Fin 2) :
    AEMeasurable (witnessSensorObs p) witnessSensorMeasure :=
  Measurable.of_discrete.aemeasurable

/-- The correlated binary sensor `spkObjective` is $2$-submodular. -/
theorem isKSubmodular_witnessSensorSpk :
    IsKSubmodular (spkObjective witnessSensorObs witnessSensorMeasure) := by
  have : IsProbabilityMeasure witnessSensorMeasure := isProbabilityMeasure_witnessSensorMeasure
  exact isKSubmodular_spkObjective aemeasurable_witnessSensorObs

private lemma spkObjective_witness_eq_pmf (s : KSet 2 (Fin 2)) :
    spkObjective witnessSensorObs witnessSensorMeasure s =
      InformationTheory.pmfShannonEntropyReal ((PMF.uniformFintype (Fin 4)).map
        (fun ω (p : s.indexedGraph) ↦ witnessSensorObs p.1 ω)) := by
  let f : Fin 4 → ∀ p : s.indexedGraph, Bool := fun ω p ↦ witnessSensorObs p.1 ω
  rw [spkObjective_eq_shannonEntropyRVReal, InformationTheory.shannonEntropyRVReal_def,
    witnessSensorMeasure_def, PMF.toMeasure_map f _ Measurable.of_discrete,
    InformationTheory.shannonEntropyReal_toMeasure]

private lemma spkObjective_witness_eq_log_four_of_inj {s : KSet 2 (Fin 2)}
    (hinj : Function.Injective (fun (ω : Fin 4) (p : s.indexedGraph) ↦ witnessSensorObs p.1 ω)) :
    spkObjective witnessSensorObs witnessSensorMeasure s = Real.log 4 := by
  rw [spkObjective_witness_eq_pmf s,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hinj,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fin]
  norm_num

/-- Every placement `s` on the `Fin 4` witness has information gain at most `Real.log 4`. -/
theorem spkObjective_witness_le_log_four (s : KSet 2 (Fin 2)) :
    spkObjective witnessSensorObs witnessSensorMeasure s ≤ Real.log 4 := by
  rw [spkObjective_witness_eq_pmf s]
  have hle := InformationTheory.pmfShannonEntropyReal_map_le (PMF.uniformFintype (Fin 4))
    (fun ω (p : s.indexedGraph) ↦ witnessSensorObs p.1 ω)
  have huniv : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin 4)) =
      Real.log 4 := by
    rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fin]
    norm_num
  exact hle.trans_eq huniv

/-- Placing a type-`0` sensor at location `0` has entropy `Real.log 2 > 0`. -/
theorem spkObjective_witness_kSingleton :
    spkObjective witnessSensorObs witnessSensorMeasure (kSingleton 0 0) = Real.log 2 ∧
      0 < spkObjective witnessSensorObs witnessSensorMeasure (kSingleton 0 0) := by
  have : IsProbabilityMeasure witnessSensorMeasure := isProbabilityMeasure_witnessSensorMeasure
  have hsing : spkObjective witnessSensorObs witnessSensorMeasure (kSingleton 0 0) =
      InformationTheory.pmfShannonEntropyReal
        ((PMF.uniformFintype (Fin 4)).map (witnessSensorObs (0, 0))) := by
    rw [spkObjective_kSingleton 0 0 (aemeasurable_witnessSensorObs (0, 0)),
      InformationTheory.shannonEntropyRVReal_def, witnessSensorMeasure_def,
      PMF.toMeasure_map _ _ Measurable.of_discrete, InformationTheory.shannonEntropyReal_toMeasure]
  have hmap : (PMF.uniformFintype (Fin 4)).map (witnessSensorObs (0, 0)) =
      PMF.uniformFintype Bool := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, Fintype.card_bool]
    have h4 : ((4 : ℝ≥0∞)⁻¹) + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h24 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      rw [← two_mul, h24]
    fin_cases b <;> simp [witnessSensorObs_def, h4]
  rw [hsing, hmap, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool]
  exact ⟨by norm_num, Real.log_pos (by norm_num)⟩

/-- Placing type-`0` sensors at locations `0` and `1` attains entropy `Real.log 4 > 0`. -/
theorem spkObjective_witness_pair :
    spkObjective witnessSensorObs witnessSensorMeasure (kOfPairs [(0, 0), (1, 0)]) =
        Real.log 4 ∧
      0 < spkObjective witnessSensorObs witnessSensorMeasure (kOfPairs [(0, 0), (1, 0)]) := by
  let s₀ : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
  have hnd : (([(0, 0), (1, 0)] : List (Fin 2 × Fin 2)).map Prod.fst).Nodup := by decide
  have hm0 : (0, 0) ∈ s₀.indexedGraph := by
    rw [KSubpartition.mem_indexedGraph_iff, mem_kOfPairs_parts_iff hnd]; simp
  have hm1 : (1, 0) ∈ s₀.indexedGraph := by
    rw [KSubpartition.mem_indexedGraph_iff, mem_kOfPairs_parts_iff hnd]; simp
  have hinj : Function.Injective (fun (ω : Fin 4) (p : s₀.indexedGraph) ↦
      witnessSensorObs p.1 ω) := fun ω₁ ω₂ h ↦ by
    have h0 := congrFun h ⟨(0, 0), hm0⟩
    have h1 := congrFun h ⟨(1, 0), hm1⟩
    fin_cases ω₁ <;> fin_cases ω₂ <;> simp [witnessSensorObs_def] at h0 h1 ⊢
  have hval := spkObjective_witness_eq_log_four_of_inj hinj
  exact ⟨hval, hval ▸ Real.log_pos (by norm_num)⟩

/-- The correlated sensor `spkObjective` exhibits strict $2$-submodularity between
`kOfPairs [(0, 0), (1, 0)]` and `kOfPairs [(0, 0), (1, 1)]`. -/
theorem witnessSensor_strict_submodular :
    let x : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
    let y : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 1)]
    spkObjective witnessSensorObs witnessSensorMeasure (x ⊓ y) +
        spkObjective witnessSensorObs witnessSensorMeasure (x.sqcup y) <
      spkObjective witnessSensorObs witnessSensorMeasure x +
        spkObjective witnessSensorObs witnessSensorMeasure y := by
  dsimp only
  let x : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
  let y : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 1)]
  have hx_nd : (([(0, 0), (1, 0)] : List (Fin 2 × Fin 2)).map Prod.fst).Nodup := by decide
  have hy_nd : (([(0, 0), (1, 1)] : List (Fin 2 × Fin 2)).map Prod.fst).Nodup := by decide
  have hmeet : x ⊓ y = kSingleton 0 0 := by
    ext i a
    rw [KSubpartition.inf_parts, Finset.mem_inter, mem_kOfPairs_parts_iff hx_nd,
      mem_kOfPairs_parts_iff hy_nd, kSingleton_parts]
    fin_cases i <;> fin_cases a <;> decide
  have hjoin : x.sqcup y = kSingleton 0 0 := by
    ext i a
    rw [KSubpartition.mem_sqcup_parts_iff, kSingleton_parts]
    simp only [x, y, mem_kOfPairs_parts_iff hx_nd, mem_kOfPairs_parts_iff hy_nd]
    fin_cases i <;> fin_cases a <;> simp [Fin.forall_fin_two]
  have hm0 : (0, 0) ∈ y.indexedGraph := by
    rw [KSubpartition.mem_indexedGraph_iff, mem_kOfPairs_parts_iff hy_nd]; simp
  have hm1 : (1, 1) ∈ y.indexedGraph := by
    rw [KSubpartition.mem_indexedGraph_iff, mem_kOfPairs_parts_iff hy_nd]; simp
  have hinj_y : Function.Injective (fun (ω : Fin 4) (p : y.indexedGraph) ↦
      witnessSensorObs p.1 ω) := fun ω₁ ω₂ h ↦ by
    have h0 := congrFun h ⟨(0, 0), hm0⟩
    have h1 := congrFun h ⟨(1, 1), hm1⟩
    fin_cases ω₁ <;> fin_cases ω₂ <;> simp [witnessSensorObs_def] at h0 h1 ⊢
  have hy_val : spkObjective witnessSensorObs witnessSensorMeasure y = Real.log 4 :=
    spkObjective_witness_eq_log_four_of_inj hinj_y
  have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hmeet, hjoin, spkObjective_witness_kSingleton.1, spkObjective_witness_pair.1, hy_val, hlog4]
  linarith

/-- Non-degenerate concrete $\mathsf{kSPK}$ witness (`k = 2`, `V = Fin 2`, `Ω = Fin 4`,
`c = ![1, 2]`, `B = 3`): `spkObjective` is $2$-submodular, strictly positive on singletons and
pairs, and attains its knapsack optimum at `kOfPairs [(0, 0), (1, 0)]`. -/
theorem witnessSensor_kspk_optimal :
    let c : Fin 2 → ℝ := ![1, 2]
    let B : ℝ := 3
    let o : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
    IsProbabilityMeasure witnessSensorMeasure ∧
      (∀ p, AEMeasurable (witnessSensorObs p) witnessSensorMeasure) ∧
      IsKSubmodular (spkObjective witnessSensorObs witnessSensorMeasure) ∧
      0 < spkObjective witnessSensorObs witnessSensorMeasure (kSingleton 0 0) ∧
      0 < spkObjective witnessSensorObs witnessSensorMeasure o ∧
      IsKSPKOptimal witnessSensorObs witnessSensorMeasure c B o := by
  dsimp only
  let c : Fin 2 → ℝ := ![1, 2]
  let B : ℝ := 3
  let o : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
  have hnd : (([(0, 0), (1, 0)] : List (Fin 2 × Fin 2)).map Prod.fst).Nodup := by decide
  have ho_cost : kCost c o ≤ B := by rw [kCost_kOfPairs_of_nodup c hnd]; norm_num [c, B]
  have hopt : IsKSPKOptimal witnessSensorObs witnessSensorMeasure c B o := by
    rw [isKSPKOptimal_iff]
    exact ⟨ho_cost, fun x _ ↦
      (spkObjective_witness_le_log_four x).trans_eq spkObjective_witness_pair.1.symm⟩
  exact ⟨isProbabilityMeasure_witnessSensorMeasure, aemeasurable_witnessSensorObs,
    isKSubmodular_witnessSensorSpk, spkObjective_witness_kSingleton.2,
    spkObjective_witness_pair.2, hopt⟩

end SensorPlacementWitness

section JointNonMonotoneAndKSPKGuarantees

/-- Joint non-vacuity witness for `laa_theorem1` and `rla_theorem2` on the strictly non-monotone
complete-graph cut objective `nonMonotoneCutFn` (`k = 2`, `V = Fin 3`, `c = ![1/2, 1, 3/2]`,
`B = 2`, `ε = 1/10`, `stream = [0, 1, 2]`), verifying all hypotheses, strict non-monotonicity on a
knapsack-feasible $k$-set, positive optimal value, and all approximation/query bounds. -/
theorem rla_nonMonotoneCutFn_joint_witness :
    let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    let B : ℝ := 2
    let ε : ℝ := 1 / 10
    let stream : List (Fin 3) := [0, 1, 2]
    let o : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 1)]
    let laaRes := laa nonMonotoneCutFn c B (by omega) stream
    let rlaRes := rla nonMonotoneCutFn c B ε (by omega) stream
    IsKSubmodular nonMonotoneCutFn ∧ nonMonotoneCutFn ⊥ = 0 ∧ (∀ x, 0 ≤ nonMonotoneCutFn x) ∧
      (∀ e, 0 < c e ∧ c e ≤ B) ∧ IsKnapsackOptimal nonMonotoneCutFn c B o ∧
      0 < nonMonotoneCutFn o ∧
      (∃ x : KSet 2 (Fin 3), ∃ e : Fin 3, ∃ i : Fin 2,
        IsKnapsackFeasible c B x ∧ e ∉ x.supp ∧ marginalGain nonMonotoneCutFn e i x < 0) ∧
      (IsKnapsackFeasible c B laaRes.output ∧
        nonMonotoneCutFn o ≤ 19 * nonMonotoneCutFn laaRes.output ∧
        laaRes.loopQueries = stream.length * 2 ∧ laaRes.totalQueries ≤ stream.length * 2 + 1) ∧
      (IsKnapsackFeasible c B rlaRes.output ∧
        (1 / 5 - ε) * nonMonotoneCutFn o ≤ nonMonotoneCutFn rlaRes.output ∧
        (rlaRes.totalQueries : ℝ) ≤
          (3 + 2 * Real.log 19 / ε) * (stream.length * 2 : ℝ) + 1) := by
  dsimp only
  rcases nonMonotoneCutFn_ksmk_witness with ⟨hc_bounds, _, hf0, hf_nn, hf_sub, ho_opt, hnonmono⟩
  let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
  let B : ℝ := 2
  let ε : ℝ := 1 / 10
  let stream : List (Fin 3) := [0, 1, 2]
  let o : KSet 2 (Fin 3) := kOfPairs [(0, 0), (1, 1)]
  have hnd : stream.Nodup := by decide
  have hcov : ∀ e : Fin 3, e ∈ stream := fun e ↦ by fin_cases e <;> decide
  have hs00_feas : IsKnapsackFeasible c B (kSingleton (0 : Fin 3) (0 : Fin 2)) := by
    rw [isKnapsackFeasible_iff, kCost_kSingleton]; norm_num [c, B]
  have hs00_pos : 0 < nonMonotoneCutFn (kSingleton (0 : Fin 3) (0 : Fin 2)) :=
    nonMonotoneCutFn_kSingleton_zero_pos
  have ho_pos : 0 < nonMonotoneCutFn o :=
    hs00_pos.trans_le (((isKnapsackOptimal_def nonMonotoneCutFn c B o).mp ho_opt).2 _ hs00_feas)
  have hlaa := laa_theorem1 hf_sub hf0 hf_nn (by norm_num [B])
    (fun e ↦ (hc_bounds e).1) (fun e ↦ (hc_bounds e).2) (by omega) hnd hcov ho_opt
  have hrla := rla_theorem2 (ε := ε) hf_sub hf0 hf_nn (by norm_num [B])
    (fun e ↦ (hc_bounds e).1) (fun e ↦ (hc_bounds e).2) (by omega) hnd hcov
    (by norm_num [ε]) (by norm_num [ε]) ho_opt
  exact ⟨hf_sub, hf0, hf_nn, hc_bounds, ho_opt, ho_pos, hnonmono, hlaa, hrla⟩

/-- End-to-end specialization of $\mathsf{LAA}$ (Theorem 1) and $\mathsf{RLA}$ (Theorem 2) to the
$k$-type Sensor Placement under Knapsack constraint ($\mathsf{kSPK}$) entropy objective
`spkObjective R P` (Section V.B, Definition 4 and eq. (7)). -/
theorem laa_rla_spkObjective_approx {Ω V : Type*} {k : ℕ} [MeasurableSpace Ω] [DecidableEq V]
    {X : V × Fin k → Type*} [∀ p, Fintype (X p)] [∀ p, MeasurableSpace (X p)]
    [∀ p, MeasurableSingletonClass (X p)] {R : ∀ p : V × Fin k, Ω → X p}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (hR : ∀ p, AEMeasurable (R p) P)
    {B : ℝ} (hB : 0 < B) {c : V → ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ B)
    (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup) (hcov : ∀ e, e ∈ stream)
    {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε < 1 / 5) {o : KSet k V} (ho : IsKSPKOptimal R P c B o) :
    let laaRes := laa (spkObjective R P) c B hk stream
    let rlaRes := rla (spkObjective R P) c B ε hk stream
    (IsKnapsackFeasible c B laaRes.output ∧
      spkObjective R P o ≤ 19 * spkObjective R P laaRes.output ∧
      laaRes.loopQueries = stream.length * k ∧ laaRes.totalQueries ≤ stream.length * k + 1) ∧
    (IsKnapsackFeasible c B rlaRes.output ∧
      (1 / 5 - ε) * spkObjective R P o ≤ spkObjective R P rlaRes.output ∧
      (rlaRes.totalQueries : ℝ) ≤ (3 + 2 * Real.log 19 / ε) * (stream.length * k : ℝ) + 1) := by
  have ho' : IsKnapsackOptimal (spkObjective R P) c B o := by
    rwa [isKSPKOptimal_def] at ho
  exact ⟨laa_theorem1 (isKSubmodular_spkObjective hR) (spkObjective_bot R P)
      (spkObjective_nonneg R P) hB hc_pos hc_le hk hnodup hcov ho',
    rla_theorem2 (isKSubmodular_spkObjective hR) (spkObjective_bot R P)
      (spkObjective_nonneg R P) hB hc_pos hc_le hk hnodup hcov hε0 hε5 ho'⟩

/-- Joint non-vacuity witness for `laa_rla_spkObjective_approx` on the correlated binary sensor
instance `witnessSensorObs` under `witnessSensorMeasure` (`k = 2`, `V = Fin 2`, `Ω = Fin 4`,
`c = ![1, 2]`, `B = 3`, `ε = 1 / 10`, `stream = [0, 1]`, `o = kOfPairs [(0, 0), (1, 0)]`). -/
theorem witnessSensor_laa_rla_joint_witness :
    let c : Fin 2 → ℝ := ![1, 2]
    let B : ℝ := 3
    let ε : ℝ := 1 / 10
    let stream : List (Fin 2) := [0, 1]
    let o : KSet 2 (Fin 2) := kOfPairs [(0, 0), (1, 0)]
    let laaRes := laa (spkObjective witnessSensorObs witnessSensorMeasure) c B (by omega) stream
    let rlaRes := rla (spkObjective witnessSensorObs witnessSensorMeasure) c B ε (by omega) stream
    IsProbabilityMeasure witnessSensorMeasure ∧
      (∀ p, AEMeasurable (witnessSensorObs p) witnessSensorMeasure) ∧
      (∀ e, 0 < c e ∧ c e ≤ B) ∧
      IsKSPKOptimal witnessSensorObs witnessSensorMeasure c B o ∧
      0 < spkObjective witnessSensorObs witnessSensorMeasure o ∧
      (IsKnapsackFeasible c B laaRes.output ∧
        spkObjective witnessSensorObs witnessSensorMeasure o ≤
          19 * spkObjective witnessSensorObs witnessSensorMeasure laaRes.output ∧
        laaRes.loopQueries = stream.length * 2 ∧ laaRes.totalQueries ≤ stream.length * 2 + 1) ∧
      (IsKnapsackFeasible c B rlaRes.output ∧
        (1 / 5 - ε) * spkObjective witnessSensorObs witnessSensorMeasure o ≤
          spkObjective witnessSensorObs witnessSensorMeasure rlaRes.output ∧
        (rlaRes.totalQueries : ℝ) ≤
          (3 + 2 * Real.log 19 / ε) * (stream.length * 2 : ℝ) + 1) := by
  dsimp only
  let c : Fin 2 → ℝ := ![1, 2]
  let B : ℝ := 3
  let ε : ℝ := 1 / 10
  let stream : List (Fin 2) := [0, 1]
  have : IsProbabilityMeasure witnessSensorMeasure := isProbabilityMeasure_witnessSensorMeasure
  have hc_bounds : ∀ e : Fin 2, 0 < c e ∧ c e ≤ B := fun e ↦ by
    fin_cases e <;> norm_num [c, B]
  have hnd : stream.Nodup := by decide
  have hcov : ∀ e : Fin 2, e ∈ stream := fun e ↦ by fin_cases e <;> decide
  rcases witnessSensor_kspk_optimal with ⟨hprob, hae, _, _, ho_pos, ho_opt⟩
  have happrox := laa_rla_spkObjective_approx (P := witnessSensorMeasure) (ε := ε) hae
    (by norm_num [B]) (fun e ↦ (hc_bounds e).1) (fun e ↦ (hc_bounds e).2) (by omega)
    hnd hcov (by norm_num [ε]) (by norm_num [ε]) ho_opt
  exact ⟨hprob, hae, hc_bounds, ho_opt, ho_pos, happrox.1, happrox.2⟩

end JointNonMonotoneAndKSPKGuarantees

end Papers.arxiv_2309_12025
