module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cantor Tree Mass Distribution and Mass Distribution Principle

General metric-space formalization of Falconer's Proposition 1.7 (mass distribution on a nested
Cantor tree of sets, corresponding to the construction of the mass distribution $\mu$ on $\cD(B)$)
and Falconer's Proposition 4.2 (the Mass Distribution Principle in open-ball and localized
ball-subset forms), together with a concrete binary Cantor tree witness on $\mathbb{R}$.

## Main declarations

- `cantorLimitSet`, `cantorLimitSet_def`, `mem_cantorLimitSet_iff`: limit Cantor set
  $D = \bigcap_{n=0}^{\infty} \bigcup_{u \in \mathrm{nodes}(n)} U_u$.
- `cantorCoveringPreMeasure`, `cantorOuterMeasure`, `cantorOuterMeasure_apply`: Falconer's covering
  outer measure $\mu^*(F) = \inf \{ \sum_i w(B_i) : F \cap D \subseteq \bigcup_i B_i \}$.
- `cantorLimitSet_eq_iInter_compact`, `isCompact_cantorLimitSet`, `nonempty_cantorLimitSet`:
  equivalence of open-node and compact-node intersections, compactness, and nonemptiness.
- `cantorOuterMeasure_isMetric`, `cantorMeasure`, `cantorMeasure_apply_eq_outerMeasure`,
  `cantorMeasure_compl_limitSet_eq_zero`, `cantorMeasure_openSet_eq`, `cantorMeasure_limitSet_eq`,
  `cantorMeasure_le_sum_filter`: Carathéodory Borel measure extension of Cantor tree weights.
- `hausdorffMeasure_ne_zero_of_measure_ball_le`, `ofReal_le_dimH_of_measure_ball_le`,
  `hausdorffMeasure_ne_zero_of_measure_ball_subset_le`,
  `ofReal_le_dimH_of_measure_ball_subset_le`: open-ball and localized Mass Distribution Principle.
- `binaryCantorNodes`, `binaryCantorOpenSet`, `binaryCantorCompactSet`, `binaryCantorWeight`,
  `binaryCantorChildren`, `binaryCantor_cantorMeasure_limitSet_eq`,
  `binaryCantor_cantorMeasure_openSet_eq`: concrete binary Cantor tree witness on $\mathbb{R}$.

## Source correspondence

- `compiler.tex` (`arXiv:2310.01947v1`), lines 1031, 1033–1049
  (Falconer Proposition 1.7 mass distribution on $\cD(B)$): `cantorLimitSet`,
  `cantorCoveringPreMeasure`, `cantorOuterMeasure`, `cantorLimitSet_eq_iInter_compact`,
  `cantorOuterMeasure_isMetric`, `cantorMeasure`, `cantorMeasure_compl_limitSet_eq_zero`,
  `cantorMeasure_openSet_eq`, `cantorMeasure_limitSet_eq`, `cantorMeasure_le_sum_filter`.
- `compiler.tex` (`arXiv:2310.01947v1`), lines 1031, 1152–1156
  (Falconer Proposition 4.2, Mass Distribution Principle):
  `hausdorffMeasure_ne_zero_of_measure_ball_le`, `ofReal_le_dimH_of_measure_ball_le`,
  `hausdorffMeasure_ne_zero_of_measure_ball_subset_le`,
  `ofReal_le_dimH_of_measure_ball_subset_le`.

-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Part A: Cantor Tree Mass Distribution (Falconer Proposition 1.7) -/

section CantorTreeDefinitions

variable {X ι : Type*}

/-- Limit Cantor set $D = \bigcap_{n=0}^{\infty} \bigcup_{u \in \mathrm{nodes}(n)} U_u$
associated with a tree of open sets `openSet` indexed by finite level sets `nodes n`. -/
def cantorLimitSet (nodes : ℕ → Finset ι) (openSet : ι → Set X) : Set X :=
  ⋂ n : ℕ, ⋃ u ∈ nodes n, openSet u

/-- Definitional unfolding of `cantorLimitSet`. -/
lemma cantorLimitSet_def (nodes : ℕ → Finset ι) (openSet : ι → Set X) :
    cantorLimitSet nodes openSet = ⋂ n : ℕ, ⋃ u ∈ nodes n, openSet u :=
  rfl

/-- Membership characterization for `cantorLimitSet`. -/
@[simp, grind =]
lemma mem_cantorLimitSet_iff {nodes : ℕ → Finset ι} {openSet : ι → Set X} {x : X} :
    x ∈ cantorLimitSet nodes openSet ↔ ∀ n : ℕ, ∃ u ∈ nodes n, x ∈ openSet u := by
  simp [cantorLimitSet]

/-- Pre-measure assigning to any nonempty set `S` the infimum of `ENNReal.ofReal (weight u)`
over all levels `n` and nodes `u ∈ nodes n` whose `openSet u` equals `S`, and `0` to `∅`. -/
noncomputable def cantorCoveringPreMeasure (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) (S : Set X) : ℝ≥0∞ :=
  if S = ∅ then 0 else ⨅ (n : ℕ) (u ∈ nodes n) (_ : S = openSet u), ENNReal.ofReal (weight u)

/-- Definitional unfolding of `cantorCoveringPreMeasure`. -/
lemma cantorCoveringPreMeasure_def (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) (S : Set X) :
    cantorCoveringPreMeasure nodes openSet weight S =
      if S = ∅ then 0
      else ⨅ (n : ℕ) (u ∈ nodes n) (_ : S = openSet u), ENNReal.ofReal (weight u) :=
  rfl

@[simp]
lemma cantorCoveringPreMeasure_empty (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) :
    cantorCoveringPreMeasure nodes openSet weight ∅ = 0 := by
  simp [cantorCoveringPreMeasure]

private lemma cantorCoveringPreMeasure_le_openSet (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) {n : ℕ} {u : ι} (hu : u ∈ nodes n) :
    cantorCoveringPreMeasure nodes openSet weight (openSet u) ≤ ENNReal.ofReal (weight u) := by
  rw [cantorCoveringPreMeasure_def]
  split_ifs
  · exact bot_le
  · exact iInf_le_of_le n (iInf₂_le_of_le u hu (iInf_le_of_le rfl le_rfl))

/-- Falconer's covering outer measure associated with a weighted Cantor tree, given by restricting
the `OuterMeasure.ofFunction` cover infimum to `cantorLimitSet nodes openSet`. -/
noncomputable def cantorOuterMeasure (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) : OuterMeasure X :=
  (OuterMeasure.ofFunction (cantorCoveringPreMeasure nodes openSet weight)
    (cantorCoveringPreMeasure_empty nodes openSet weight)).restrict
      (cantorLimitSet nodes openSet)

/-- Definitional unfolding of `cantorOuterMeasure`. -/
lemma cantorOuterMeasure_def (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) :
    cantorOuterMeasure nodes openSet weight =
      (OuterMeasure.ofFunction (cantorCoveringPreMeasure nodes openSet weight)
        (cantorCoveringPreMeasure_empty nodes openSet weight)).restrict
          (cantorLimitSet nodes openSet) :=
  rfl

/-- Explicit evaluation of `cantorOuterMeasure` on any subset `F : Set X`. -/
@[simp]
lemma cantorOuterMeasure_apply (nodes : ℕ → Finset ι) (openSet : ι → Set X)
    (weight : ι → ℝ) (F : Set X) :
    cantorOuterMeasure nodes openSet weight F =
      OuterMeasure.ofFunction (cantorCoveringPreMeasure nodes openSet weight)
        (cantorCoveringPreMeasure_empty nodes openSet weight)
          (F ∩ cantorLimitSet nodes openSet) := by
  rw [cantorOuterMeasure_def, OuterMeasure.restrict_apply]

end CantorTreeDefinitions

section CantorTreeProperties

variable {X ι : Type*}

private noncomputable def treeDescendants (children : ℕ → ι → Finset ι) (n : ℕ) :
    ℕ → ι → Finset ι
  | 0, u => {u}
  | k + 1, u => by
    classical
    exact (treeDescendants children n k u).biUnion (children (n + k))

private lemma treeDescendants_zero (children : ℕ → ι → Finset ι) (n : ℕ) (u : ι) :
    treeDescendants children n 0 u = {u} := rfl

private lemma treeDescendants_succ (children : ℕ → ι → Finset ι) (n k : ℕ) (u : ι) :
    treeDescendants children n (k + 1) u =
      (by classical exact (treeDescendants children n k u).biUnion (children (n + k))) := rfl

private lemma nodes_nonempty_of_tree
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hnodes_ne : (nodes 0).Nonempty)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (n : ℕ) : (nodes n).Nonempty := by
  induction n with
  | zero => exact hnodes_ne
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨⟨v, hv⟩, hsub⟩ := hchildren_sub n u hu
    exact ⟨v, (hsub v hv).1⟩

section TopologicalSpaceTree

variable [TopologicalSpace X]

private lemma mem_treeDescendants_props
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    (treeDescendants children n k u).Nonempty ∧
      ∀ v ∈ treeDescendants children n k u,
        v ∈ nodes (n + k) ∧ openSet v ⊆ openSet u ∧ compactSet v ⊆ compactSet u := by
  classical
  induction k with
  | zero =>
    refine ⟨Finset.singleton_nonempty u, fun v hv ↦ ?_⟩
    rw [treeDescendants_zero, Finset.mem_singleton] at hv
    subst hv
    exact ⟨hu, Subset.rfl, Subset.rfl⟩
  | succ k ih =>
    obtain ⟨⟨w₀, hw₀⟩, hdesc⟩ := ih
    obtain ⟨hw₀_mem, -, -⟩ := hdesc w₀ hw₀
    obtain ⟨⟨v₀, hv₀⟩, -⟩ := hchildren_sub (n + k) w₀ hw₀_mem
    refine ⟨⟨v₀, ?_⟩, fun v hv ↦ ?_⟩
    · rw [treeDescendants_succ]
      exact Finset.mem_biUnion.mpr ⟨w₀, hw₀, hv₀⟩
    · rw [treeDescendants_succ, Finset.mem_biUnion] at hv
      obtain ⟨w, hw, hwv⟩ := hv
      obtain ⟨hw_mem, hw_open, hw_comp⟩ := hdesc w hw
      obtain ⟨-, hch⟩ := hchildren_sub (n + k) w hw_mem
      obtain ⟨hv_mem, hv_open_sub⟩ := hch v hwv
      have hv_comp_sub : compactSet v ⊆ compactSet w :=
        (hcomp (n + k + 1) v hv_mem).2.2.trans hv_open_sub
      refine ⟨hv_mem, ?_, hv_comp_sub.trans hw_comp⟩
      exact hv_open_sub.trans ((hcomp (n + k) w hw_mem).2.2.trans hw_open)

private lemma mem_treeDescendants_of_inter_nonempty
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u) :
    ∀ k n {u w : ι}, u ∈ nodes n → w ∈ nodes (n + k) → (openSet w ∩ openSet u).Nonempty →
      w ∈ treeDescendants children n k u := by
  intro k
  induction k with
  | zero =>
    intro n u w hu hw hne
    rw [add_zero] at hw
    have huw : u = w := by
      by_contra hne_uw
      have hdj := hdisj n (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hu) (Ne.symm hne_uw)
      exact Set.not_nonempty_iff_eq_empty.mpr hdj.inter_eq hne
    subst huw
    simp [treeDescendants_zero]
  | succ k ih =>
    intro n u w hu hw hne
    rw [← Nat.add_assoc] at hw
    obtain ⟨v, hv_mem, hwv⟩ := hnodes_succ (n + k) w hw
    have hch_sub := (hchildren_sub (n + k) v hv_mem).2 w hwv
    have hw_sub_v : openSet w ⊆ openSet v :=
      hch_sub.2.trans (hcomp (n + k) v hv_mem).2.2
    have hne_vu : (openSet v ∩ openSet u).Nonempty :=
      hne.mono (inter_subset_inter_left (openSet u) hw_sub_v)
    have hv_desc := ih n hu hv_mem hne_vu
    classical
    rw [treeDescendants_succ]
    exact Finset.mem_biUnion.mpr ⟨v, hv_desc, hwv⟩

private lemma treeDescendants_pairwise_disjoint
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    ((treeDescendants children n k u : Finset ι) : Set ι).PairwiseDisjoint (children (n + k)) := by
  intro w₁ hw₁ w₂ hw₂ hne
  change Disjoint (children (n + k) w₁) (children (n + k) w₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hw₁_mem := (mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w₁ hw₁ |>.1
  have hw₂_mem := (mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w₂ hw₂ |>.1
  have hv_mem := ((hchildren_sub (n + k) w₁ hw₁_mem).2 v hv₁).1
  have hv_nonempty : (openSet v).Nonempty :=
    (hcomp (n + k + 1) v hv_mem).2.1.mono (hcomp (n + k + 1) v hv_mem).2.2
  obtain ⟨x, hx⟩ := hv_nonempty
  have hx₁ : x ∈ openSet w₁ :=
    (hcomp (n + k) w₁ hw₁_mem).2.2 (((hchildren_sub (n + k) w₁ hw₁_mem).2 v hv₁).2 hx)
  have hx₂ : x ∈ openSet w₂ :=
    (hcomp (n + k) w₂ hw₂_mem).2.2 (((hchildren_sub (n + k) w₂ hw₂_mem).2 v hv₂).2 hx)
  have hdj := hdisj (n + k) (Finset.mem_coe.mpr hw₁_mem) (Finset.mem_coe.mpr hw₂_mem) hne
  exact (Set.disjoint_left.mp hdj) hx₁ hx₂

private lemma sum_weight_treeDescendants
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    ∑ v ∈ treeDescendants children n k u, weight v = weight u := by
  classical
  induction k with
  | zero => simp [treeDescendants_zero]
  | succ k ih =>
    rw [treeDescendants_succ]
    rw [Finset.sum_biUnion]
    · calc
        ∑ w ∈ treeDescendants children n k u, ∑ v ∈ children (n + k) w, weight v
            = ∑ w ∈ treeDescendants children n k u, weight w := by
              refine Finset.sum_congr rfl fun w hw ↦ hweight_sum (n + k) w ?_
              exact ((mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w hw).1
        _ = weight u := ih
    · exact treeDescendants_pairwise_disjoint hcomp hdisj hchildren_sub n k hu

private lemma treeDescendants_mono_openSet_inter_limit
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    openSet u ∩ cantorLimitSet nodes openSet ⊆
      ⋃ v ∈ treeDescendants children n k u, openSet v := by
  intro x ⟨hx_u, hx_lim⟩
  obtain ⟨w, hw_mem, hx_w⟩ := (mem_cantorLimitSet_iff.mp hx_lim) (n + k)
  have hw_desc : w ∈ treeDescendants children n k u :=
    mem_treeDescendants_of_inter_nonempty hcomp hdisj hchildren_sub hnodes_succ
      k n hu hw_mem ⟨x, hx_w, hx_u⟩
  exact mem_iUnion₂.mpr ⟨w, hw_desc, hx_w⟩

private lemma treeDescendants_biUnion_compactSet_sub
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    (⋃ v ∈ treeDescendants children n (k + 1) u, compactSet v) ⊆
      ⋃ w ∈ treeDescendants children n k u, compactSet w := by
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨v, hv, hx_v⟩
  classical
  rw [treeDescendants_succ, Finset.mem_biUnion] at hv
  obtain ⟨w, hw, hwv⟩ := hv
  have hw_mem := ((mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w hw).1
  have hv_mem := ((hchildren_sub (n + k) w hw_mem).2 v hwv).1
  have hv_sub_w : compactSet v ⊆ compactSet w :=
    (hcomp (n + k + 1) v hv_mem).2.2.trans ((hchildren_sub (n + k) w hw_mem).2 v hwv).2
  exact mem_iUnion₂.mpr ⟨w, hw, hv_sub_w hx_v⟩

/-- **Cantor limit set equals intersection of compact sets**: under the nested-tree hypotheses,
`cantorLimitSet nodes openSet` coincides with `⋂ n : ℕ, ⋃ u ∈ nodes n, compactSet u`. -/
theorem cantorLimitSet_eq_iInter_compact
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (children : ℕ → ι → Finset ι)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u) :
    cantorLimitSet nodes openSet = ⋂ n : ℕ, ⋃ u ∈ nodes n, compactSet u := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_iInter]
    intro n
    obtain ⟨v, hv_mem, hx_v⟩ := (mem_cantorLimitSet_iff.mp hx) (n + 1)
    obtain ⟨u, hu_mem, hvu⟩ := hnodes_succ n v hv_mem
    have hv_sub : openSet v ⊆ compactSet u := (hchildren_sub n u hu_mem).2 v hvu |>.2
    exact mem_iUnion₂.mpr ⟨u, hu_mem, hv_sub hx_v⟩
  · intro x hx
    rw [mem_cantorLimitSet_iff]
    intro n
    rcases mem_iUnion₂.mp (mem_iInter.mp hx n) with ⟨u, hu_mem, hx_u⟩
    exact ⟨u, hu_mem, (hcomp n u hu_mem).2.2 hx_u⟩

/-- The limit Cantor set `cantorLimitSet nodes openSet` is compact. -/
theorem isCompact_cantorLimitSet [T2Space X]
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (children : ℕ → ι → Finset ι)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u) :
    IsCompact (cantorLimitSet nodes openSet) := by
  rw [cantorLimitSet_eq_iInter_compact nodes openSet compactSet children hcomp hchildren_sub
    hnodes_succ]
  have hcomp_lvl : ∀ n : ℕ, IsCompact (⋃ u ∈ nodes n, compactSet u) := fun n ↦
    (nodes n).finite_toSet.isCompact_biUnion fun u hu ↦ (hcomp n u hu).1
  exact (hcomp_lvl 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ (hcomp_lvl n).isClosed) (iInter_subset _ 0)

/-- The limit Cantor set `cantorLimitSet nodes openSet` is nonempty. -/
theorem nonempty_cantorLimitSet [T2Space X]
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (children : ℕ → ι → Finset ι)
    (hnodes_ne : (nodes 0).Nonempty)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u) :
    (cantorLimitSet nodes openSet).Nonempty := by
  rw [cantorLimitSet_eq_iInter_compact nodes openSet compactSet children hcomp hchildren_sub
    hnodes_succ]
  let K : ℕ → Set X := fun n ↦ ⋃ u ∈ nodes n, compactSet u
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨v, hv, hx_v⟩
    obtain ⟨u, hu, hvu⟩ := hnodes_succ n v hv
    have hv_sub_u : compactSet v ⊆ compactSet u :=
      (hcomp (n + 1) v hv).2.2.trans ((hchildren_sub n u hu).2 v hvu).2
    exact mem_iUnion₂.mpr ⟨u, hu, hv_sub_u hx_v⟩
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
    obtain ⟨u, hu⟩ := nodes_nonempty_of_tree hnodes_ne hchildren_sub n
    obtain ⟨x, hx⟩ := (hcomp n u hu).2.1
    exact ⟨x, mem_iUnion₂.mpr ⟨u, hu, hx⟩⟩
  have hK_comp : IsCompact (K 0) :=
    (nodes 0).finite_toSet.isCompact_biUnion fun u hu ↦ (hcomp 0 u hu).1
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    ((nodes n).finite_toSet.isCompact_biUnion fun u hu ↦ (hcomp n u hu).1).isClosed
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti hK_ne hK_comp
    hK_closed

private lemma ofReal_sum_weight_treeDescendants
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (n k : ℕ) {u : ι} (hu : u ∈ nodes n) :
    ∑ v ∈ treeDescendants children n k u, ENNReal.ofReal (weight v) =
      ENNReal.ofReal (weight u) := by
  have hnn : ∀ v ∈ treeDescendants children n k u, 0 ≤ weight v := fun v hv ↦ by
    have hv_mem := ((mem_treeDescendants_props hcomp hchildren_sub n k hu).2 v hv).1
    exact (hweight_pos (n + k) v hv_mem).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  rw [sum_weight_treeDescendants hcomp hdisj hchildren_sub hweight_sum n k hu]

end TopologicalSpaceTree

private lemma pick_cover_nodes_of_tsum_ne_top
    {nodes : ℕ → Finset ι} {openSet : ι → Set X} {weight : ι → ℝ}
    (hne_ι : Nonempty ι)
    {f : ℕ → Set X}
    (hsum_top : (∑' i, cantorCoveringPreMeasure nodes openSet weight (f i)) ≠ ⊤)
    {δ : ℝ≥0} (hδ_pos : 0 < δ) :
    ∃ (δ' : ℕ → ℝ≥0) (n_f : ℕ → ℕ) (v_f : ℕ → ι),
      (∑' i, (δ' i : ℝ≥0∞)) ≤ δ ∧
      ∀ i, f i ≠ ∅ →
        v_f i ∈ nodes (n_f i) ∧ f i = openSet (v_f i) ∧
          ENNReal.ofReal (weight (v_f i)) ≤
            cantorCoveringPreMeasure nodes openSet weight (f i) + δ' i := by
  have hδ_pos_coe : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr hδ_pos
  rcases ENNReal.exists_pos_sum_of_countable hδ_pos_coe.ne' ℕ with ⟨δ', hδ'_pos, hδ'_sum⟩
  have hterm_lt_top : ∀ i, cantorCoveringPreMeasure nodes openSet weight (f i) < ⊤ := fun i ↦
    (ne_top_of_tsum_ne_top hsum_top i).lt_top
  have hpick : ∀ i : ℕ, ∃ (n_i : ℕ) (v_i : ι),
      (f i ≠ ∅ → v_i ∈ nodes n_i ∧ f i = openSet v_i ∧
        ENNReal.ofReal (weight v_i) ≤
          cantorCoveringPreMeasure nodes openSet weight (f i) + δ' i) := by
    intro i
    by_cases hfi : f i = ∅
    · exact ⟨0, hne_ι.some, fun h ↦ absurd hfi h⟩
    · have hlt : cantorCoveringPreMeasure nodes openSet weight (f i) <
          cantorCoveringPreMeasure nodes openSet weight (f i) + δ' i :=
        ENNReal.lt_add_right (hterm_lt_top i).ne (ENNReal.coe_ne_zero.mpr (hδ'_pos i).ne')
      simp only [cantorCoveringPreMeasure_def, hfi, ↓reduceIte] at hlt
      rcases iInf_lt_iff.mp hlt with ⟨n_i, hn_i⟩
      rcases iInf_lt_iff.mp hn_i with ⟨v_i, hv_i⟩
      rcases iInf_lt_iff.mp hv_i with ⟨hv_mem, hS_lt⟩
      rcases iInf_lt_iff.mp hS_lt with ⟨hS_eq, hw_lt⟩
      refine ⟨n_i, v_i, fun _ ↦ ⟨hv_mem, hS_eq, ?_⟩⟩
      simpa [cantorCoveringPreMeasure_def, hfi] using hw_lt.le
  choose n_f v_f h_f using hpick
  exact ⟨δ', n_f, v_f, hδ'_sum.le, h_f⟩

section MetricSpaceTree

variable [MetricSpace X]

/-- When the node diameters shrink uniformly to `0` with level,
`cantorOuterMeasure nodes openSet weight` is a metric outer measure in the sense of
`MeasureTheory.OuterMeasure.IsMetric`. -/
theorem cantorOuterMeasure_isMetric
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (weight : ι → ℝ)
    (children : ℕ → ι → Finset ι)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε) :
    (cantorOuterMeasure nodes openSet weight).IsMetric := by
  classical
  intro s t hsep
  refine le_antisymm (measure_union_le _ _) ?_
  by_cases hne_ι : Nonempty ι
  · rcases hsep with ⟨r, hr0, hsep_ed⟩
    have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
    obtain ⟨ε, _, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr_pos
    have hε_pos' : 0 < ε := ENNReal.ofReal_pos.mp hε_lt.1
    obtain ⟨N, hN_diam⟩ := hdiam_tend ε hε_pos'
    let μ := cantorOuterMeasure nodes openSet weight
    let m := cantorCoveringPreMeasure nodes openSet weight
    rw [cantorOuterMeasure_apply, OuterMeasure.ofFunction_apply]
    refine le_iInf₂ fun f hf_cov ↦ ?_
    by_cases hsum_top : (∑' i, m (f i)) = ⊤
    · rw [hsum_top]
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ_pos _ ↦ ?_
    obtain ⟨δ', n_f, u_f, hδ'_sum, h_f⟩ :=
      pick_cover_nodes_of_tsum_ne_top hne_ι hsum_top hδ_pos
    let desc : ℕ → Finset ι := fun i ↦
      if f i = ∅ then ∅ else treeDescendants children (n_f i) (max (n_f i) N - n_f i) (u_f i)
    have hdesc_props : ∀ i v, v ∈ desc i →
        v ∈ nodes (max (n_f i) N) ∧ Bornology.IsBounded (openSet v) ∧
          Metric.diam (openSet v) < ε := by
      intro i v hv
      dsimp only [desc] at hv
      split_ifs at hv with hfi
      · simp at hv
      · obtain ⟨hu_mem, -, -⟩ := h_f i hfi
        have hv_mem := ((mem_treeDescendants_props hcomp hchildren_sub (n_f i)
          (max (n_f i) N - n_f i) hu_mem).2 v hv).1
        rw [Nat.add_sub_cancel' (le_max_left _ _)] at hv_mem
        obtain ⟨hbdd, hdiam⟩ := hN_diam (max (n_f i) N) (le_max_right _ _) v hv_mem
        exact ⟨hv_mem, hbdd, hdiam⟩
    have hnot_both : ∀ i, ∀ v ∈ desc i,
        ¬ ((s ∩ openSet v).Nonempty ∧ (t ∩ openSet v).Nonempty) := by
      intro i v hv ⟨⟨x, hxs, hxv⟩, ⟨y, hyt, hyv⟩⟩
      obtain ⟨-, hbdd, hdiam⟩ := hdesc_props i v hv
      have hed_lt : edist x y < r := by
        rw [edist_dist]
        exact (ENNReal.ofReal_le_ofReal
          ((Metric.dist_le_diam_of_mem hbdd hxv hyv).trans hdiam.le)).trans_lt hε_lt.2
      exact not_lt_of_ge (hsep_ed x hxs y hyt) hed_lt
    let descS : ℕ → Finset ι := fun i ↦ (desc i).filter fun v ↦ (s ∩ openSet v).Nonempty
    let descT : ℕ → Finset ι := fun i ↦ (desc i).filter fun v ↦ (t ∩ openSet v).Nonempty
    have hcov_sub : ∀ A ⊆ s ∪ t, ∀ descA : ℕ → Finset ι,
        (∀ i, descA i = (desc i).filter fun v ↦ (A ∩ openSet v).Nonempty) →
        A ∩ cantorLimitSet nodes openSet ⊆ ⋃ i : ℕ, ⋃ v ∈ descA i, openSet v := by
      intro A hAs descA hdescA x ⟨hxA, hx_lim⟩
      have hx_st : x ∈ (Subtype.val '' (Subtype.val ⁻¹' (s ∪ t) :
          Set (cantorLimitSet nodes openSet))) := ⟨⟨x, hx_lim⟩, hAs hxA, rfl⟩
      rcases mem_iUnion.mp (hf_cov hx_st) with ⟨i, hxi⟩
      have hfi_ne : f i ≠ ∅ := fun h ↦ by simp [h] at hxi
      obtain ⟨hu_mem, hfi_eq, -⟩ := h_f i hfi_ne
      have hsub := treeDescendants_mono_openSet_inter_limit hcomp hdisj hchildren_sub hnodes_succ
        (n_f i) (max (n_f i) N - n_f i) hu_mem
      rcases mem_iUnion₂.mp (hsub ⟨hfi_eq ▸ hxi, hx_lim⟩) with ⟨v, hv_desc, hxv⟩
      have hv_A : v ∈ descA i := by
        rw [hdescA i]
        exact Finset.mem_filter.mpr ⟨by simpa [desc, hfi_ne] using hv_desc, ⟨x, hxA, hxv⟩⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨v, hv_A, hxv⟩⟩
    have hμ_sub : ∀ (A : Set X) (descA : ℕ → Finset ι),
        (∀ i, descA i ⊆ desc i) →
        A ∩ cantorLimitSet nodes openSet ⊆ (⋃ i : ℕ, ⋃ v ∈ descA i, openSet v) →
        μ A ≤ ∑' i : ℕ, ∑ v ∈ descA i, ENNReal.ofReal (weight v) := by
      intro A descA hsubA hcovA
      calc μ A ≤ μ (⋃ i : ℕ, ⋃ v ∈ descA i, openSet v) := by
            rw [cantorOuterMeasure_apply, cantorOuterMeasure_apply]
            exact OuterMeasure.mono _ (subset_inter hcovA inter_subset_right)
        _ ≤ ∑' i : ℕ, μ (⋃ v ∈ descA i, openSet v) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, ∑ v ∈ descA i, μ (openSet v) :=
            tsum_le_tsum fun i ↦ measure_biUnion_finset_le (descA i) openSet
        _ ≤ ∑' i : ℕ, ∑ v ∈ descA i, ENNReal.ofReal (weight v) :=
            tsum_le_tsum fun i ↦ Finset.sum_le_sum fun v hv ↦ by
              rw [cantorOuterMeasure_apply]
              exact (OuterMeasure.mono _ inter_subset_left).trans
                ((OuterMeasure.ofFunction_le _).trans
                  (cantorCoveringPreMeasure_le_openSet nodes openSet weight
                    (hdesc_props i v (hsubA i hv)).1))
    have hμ_s : μ s ≤ ∑' i : ℕ, ∑ v ∈ descS i, ENNReal.ofReal (weight v) :=
      hμ_sub s descS (fun _ ↦ Finset.filter_subset _ _)
        (hcov_sub s subset_union_left descS (fun _ ↦ rfl))
    have hμ_t : μ t ≤ ∑' i : ℕ, ∑ v ∈ descT i, ENNReal.ofReal (weight v) :=
      hμ_sub t descT (fun _ ↦ Finset.filter_subset _ _)
        (hcov_sub t subset_union_right descT (fun _ ↦ rfl))
    have hdisj_ST : ∀ i : ℕ, Disjoint (descS i) (descT i) := fun i ↦ by
      rw [Finset.disjoint_left]; intro v hvS hvT
      exact hnot_both i v (Finset.mem_filter.mp hvS).1
        ⟨(Finset.mem_filter.mp hvS).2, (Finset.mem_filter.mp hvT).2⟩
    have hsum_ST : ∀ i : ℕ,
        (∑ v ∈ descS i, ENNReal.ofReal (weight v)) +
            (∑ v ∈ descT i, ENNReal.ofReal (weight v)) ≤
          m (f i) + δ' i := by
      intro i
      have hsub_u : descS i ∪ descT i ⊆ desc i :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_union (hdisj_ST i)]
      refine (Finset.sum_le_sum_of_subset hsub_u).trans ?_
      by_cases hfi : f i = ∅
      · simp [desc, hfi]
      · obtain ⟨hu_mem, -, hw_le⟩ := h_f i hfi
        have hdesc_eq : desc i =
            treeDescendants children (n_f i) (max (n_f i) N - n_f i) (u_f i) := by
          simp [desc, hfi]
        rw [hdesc_eq, ofReal_sum_weight_treeDescendants hcomp hdisj hweight_pos hchildren_sub
          hweight_sum (n_f i) (max (n_f i) N - n_f i) hu_mem]
        exact hw_le
    have hres : μ s + μ t ≤ (∑' i : ℕ, m (f i)) + δ := by
      calc μ s + μ t
          ≤ (∑' i : ℕ, ∑ v ∈ descS i, ENNReal.ofReal (weight v)) +
              (∑' i : ℕ, ∑ v ∈ descT i, ENNReal.ofReal (weight v)) := add_le_add hμ_s hμ_t
        _ = ∑' i : ℕ, ((∑ v ∈ descS i, ENNReal.ofReal (weight v)) +
              (∑ v ∈ descT i, ENNReal.ofReal (weight v))) := tsum_add.symm
        _ ≤ ∑' i : ℕ, (m (f i) + δ' i) := tsum_le_tsum hsum_ST
        _ = (∑' i : ℕ, m (f i)) + (∑' i : ℕ, (δ' i : ℝ≥0∞)) := tsum_add
        _ ≤ (∑' i : ℕ, m (f i)) + δ := add_le_add_right hδ'_sum _
    have hres' : (OuterMeasure.ofFunction m (cantorCoveringPreMeasure_empty nodes openSet weight))
        (s ∩ cantorLimitSet nodes openSet) +
        (OuterMeasure.ofFunction m (cantorCoveringPreMeasure_empty nodes openSet weight))
          (t ∩ cantorLimitSet nodes openSet) ≤
        (∑' i : ℕ, m (f i)) + δ := by
      simpa [μ, cantorOuterMeasure_apply] using hres
    simpa [OuterMeasure.ofFunction_apply] using hres'
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne_ι
    have hD_empty : cantorLimitSet nodes openSet = ∅ := by
      ext x
      simp [mem_cantorLimitSet_iff]
    simp [cantorOuterMeasure_apply, hD_empty]

end MetricSpaceTree

section BorelMeasure

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Carathéodory Borel measure extension of `cantorOuterMeasure nodes openSet weight` to a
Borel measure on `X`. -/
noncomputable def cantorMeasure
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (weight : ι → ℝ)
    (children : ℕ → ι → Finset ι)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε) :
    Measure X :=
  (cantorOuterMeasure nodes openSet weight).toMeasure
    (cantorOuterMeasure_isMetric nodes openSet compactSet weight children
      hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend).le_caratheodory

/-- Definitional unfolding of `cantorMeasure`. -/
lemma cantorMeasure_def
    (nodes : ℕ → Finset ι) (openSet compactSet : ι → Set X) (weight : ι → ℝ)
    (children : ℕ → ι → Finset ι)
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε) :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend =
      (cantorOuterMeasure nodes openSet weight).toMeasure
        (cantorOuterMeasure_isMetric nodes openSet compactSet weight children
          hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum
          hdiam_tend).le_caratheodory :=
  rfl

/-- On every Borel measurable set `s`, `cantorMeasure` agrees with `cantorOuterMeasure`. -/
@[simp]
theorem cantorMeasure_apply_eq_outerMeasure
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    {hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u}
    {hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet}
    {hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u}
    {hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u}
    {hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u}
    {hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u}
    {hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε}
    {s : Set X} (hs : MeasurableSet s) :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend s =
      cantorOuterMeasure nodes openSet weight s := by
  rw [cantorMeasure_def, MeasureTheory.toMeasure_apply _ _ hs]

/-- The Borel measure `cantorMeasure` is supported on `cantorLimitSet nodes openSet`: its
complement has measure zero. -/
theorem cantorMeasure_compl_limitSet_eq_zero
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    {hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u}
    {hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet}
    {hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u}
    {hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u}
    {hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u}
    {hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u}
    {hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε} :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend
        (cantorLimitSet nodes openSet)ᶜ = 0 := by
  have hcomp_D : IsCompact (cantorLimitSet nodes openSet) :=
    isCompact_cantorLimitSet nodes openSet compactSet children hcomp hchildren_sub hnodes_succ
  rw [cantorMeasure_apply_eq_outerMeasure hcomp_D.isClosed.measurableSet.compl,
    cantorOuterMeasure_apply, compl_inter_self]
  exact OuterMeasure.empty _

omit [MeasurableSpace X] [BorelSpace X] in
private lemma compactSet_sub_biUnion_ancestor
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    {m : ℕ} :
    ∀ k : ℕ, ∀ {u : ι}, u ∈ nodes (m + k) →
      compactSet u ⊆ ⋃ a ∈ nodes m, compactSet a := by
  intro k
  induction k with
  | zero =>
    intro u hu
    rw [add_zero] at hu
    exact subset_biUnion_of_mem hu
  | succ k ih =>
    intro u hu
    rw [← Nat.add_assoc] at hu
    obtain ⟨p, hp_mem, hup⟩ := hnodes_succ (m + k) u hu
    have hpu_sub : compactSet u ⊆ compactSet p :=
      (hcomp (m + k + 1) u hu).2.2.trans ((hchildren_sub (m + k) p hp_mem).2 u hup).2
    exact hpu_sub.trans (ih hp_mem)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma openSet_inter_limitSet_eq_iInter_compact
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {children : ℕ → ι → Finset ι}
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    {n : ℕ} {u : ι} (hu : u ∈ nodes n) :
    openSet u ∩ cantorLimitSet nodes openSet =
      ⋂ k : ℕ, ⋃ w ∈ treeDescendants children n k u, compactSet w := by
  apply Subset.antisymm
  · intro x ⟨hx_u, hx_lim⟩
    rw [mem_iInter]
    intro k
    obtain ⟨v, hv_mem, hx_v⟩ := (mem_cantorLimitSet_iff.mp hx_lim) (n + k + 1)
    obtain ⟨w, hw_mem, hvw⟩ := hnodes_succ (n + k) v hv_mem
    have hv_sub_w : openSet v ⊆ compactSet w := (hchildren_sub (n + k) w hw_mem).2 v hvw |>.2
    have hxw_open : x ∈ openSet w := (hcomp (n + k) w hw_mem).2.2 (hv_sub_w hx_v)
    have hw_desc : w ∈ treeDescendants children n k u :=
      mem_treeDescendants_of_inter_nonempty hcomp hdisj hchildren_sub hnodes_succ
        k n hu hw_mem ⟨x, hxw_open, hx_u⟩
    exact mem_iUnion₂.mpr ⟨w, hw_desc, hv_sub_w hx_v⟩
  · intro x hx
    have h0 := mem_iInter.mp hx 0
    simp only [treeDescendants_zero, Finset.mem_singleton, iUnion_iUnion_eq_left] at h0
    refine ⟨(hcomp n u hu).2.2 h0, ?_⟩
    rw [cantorLimitSet_eq_iInter_compact nodes openSet compactSet children hcomp hchildren_sub
      hnodes_succ, mem_iInter]
    intro m
    rcases le_or_gt n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rcases mem_iUnion₂.mp (mem_iInter.mp hx k) with ⟨w, hw_desc, hxw⟩
      have hw_mem := ((mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w hw_desc).1
      exact mem_iUnion₂.mpr ⟨w, hw_mem, hxw⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn.le
      exact compactSet_sub_biUnion_ancestor hcomp hchildren_sub hnodes_succ k (hk ▸ hu) h0

/-- Exact measure of every node open set: for every level `n` and node `u ∈ nodes n`,
`cantorMeasure (openSet u) = ENNReal.ofReal (weight u)`. -/
theorem cantorMeasure_openSet_eq
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    (hopen : ∀ n, ∀ u ∈ nodes n, IsOpen (openSet u))
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε)
    {n : ℕ} {u : ι} (hu : u ∈ nodes n) :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend (openSet u) =
      ENNReal.ofReal (weight u) := by
  classical
  rw [cantorMeasure_apply_eq_outerMeasure (hopen n u hu).measurableSet, cantorOuterMeasure_apply]
  refine le_antisymm ?_ ?_
  · exact (OuterMeasure.mono _ inter_subset_left).trans
      ((OuterMeasure.ofFunction_le _).trans
        (cantorCoveringPreMeasure_le_openSet nodes openSet weight hu))
  · rw [OuterMeasure.ofFunction_apply]
    refine le_iInf₂ fun f hf_cov ↦ ?_
    by_cases hsum_top : (∑' i, cantorCoveringPreMeasure nodes openSet weight (f i)) = ⊤
    · rw [hsum_top]
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ_pos _ ↦ ?_
    obtain ⟨δ', n_f, v_f, hδ'_sum, h_f⟩ :=
      pick_cover_nodes_of_tsum_ne_top ⟨u⟩ hsum_top hδ_pos
    let U : ℕ → Set X := fun i ↦ if f i = ∅ then ∅ else openSet (v_f i)
    have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
      dsimp only [U]
      split_ifs with hfi
      · exact isOpen_empty
      · exact hopen (n_f i) (v_f i) (h_f i hfi).1
    have hU_eq : ∀ i, U i = f i := fun i ↦ by
      dsimp only [U]
      split_ifs with hfi
      · exact hfi.symm
      · exact (h_f i hfi).2.1.symm
    let K_u : Set X := openSet u ∩ cantorLimitSet nodes openSet
    have hKu_eq : K_u = ⋂ k : ℕ, ⋃ w ∈ treeDescendants children n k u, compactSet w :=
      openSet_inter_limitSet_eq_iInter_compact hcomp hdisj hchildren_sub hnodes_succ hu
    have hlevel_comp : ∀ k : ℕ, IsCompact (⋃ w ∈ treeDescendants children n k u, compactSet w) :=
      fun k ↦ (treeDescendants children n k u).finite_toSet.isCompact_biUnion fun w hw ↦
        (hcomp (n + k) w ((mem_treeDescendants_props hcomp hchildren_sub n k hu).2 w hw).1).1
    have hKu_comp : IsCompact K_u := by
      rw [hKu_eq]
      exact (hlevel_comp 0).of_isClosed_subset
        (isClosed_iInter fun k ↦ (hlevel_comp k).isClosed) (iInter_subset _ 0)
    have hKu_cov : K_u ⊆ ⋃ i : ℕ, U i := by
      intro x hx
      have hx_cov : x ∈ ⋃ i, f i := hf_cov hx
      rcases mem_iUnion.mp hx_cov with ⟨i, hxi⟩
      exact mem_iUnion.mpr ⟨i, (hU_eq i).symm ▸ hxi⟩
    obtain ⟨F, hF_cov⟩ := hKu_comp.elim_finite_subcover U hU_open hKu_cov
    let F_ne : Finset ℕ := F.filter fun i ↦ f i ≠ ∅
    let W : Set X := ⋃ i ∈ F_ne, U i
    have hW_open : IsOpen W := isOpen_biUnion fun i _ ↦ hU_open i
    have hKu_sub_W : K_u ⊆ W := by
      intro x hx
      rcases mem_iUnion₂.mp (hF_cov hx) with ⟨i, hiF, hxi⟩
      have hfi_ne : f i ≠ ∅ := fun h ↦ by
        rw [hU_eq, h] at hxi
        exact hxi
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiF, hfi_ne⟩, hxi⟩
    have hK_step_sub : ∃ k : ℕ,
        (⋃ w ∈ treeDescendants children n k u, compactSet w) ⊆ W := by
      by_contra hnot
      push Not at hnot
      let D_seq : ℕ → Set X := fun k ↦ (⋃ w ∈ treeDescendants children n k u, compactSet w) \ W
      have hD_anti : ∀ k, D_seq (k + 1) ⊆ D_seq k := fun k ↦
        sdiff_subset_sdiff_left
          (treeDescendants_biUnion_compactSet_sub hcomp hchildren_sub n k hu)
      have hD_ne : ∀ k, (D_seq k).Nonempty := fun k ↦
        Set.nonempty_iff_ne_empty.mpr fun h ↦ hnot k (Set.sdiff_eq_empty.mp h)
      have hD0_comp : IsCompact (D_seq 0) := (hlevel_comp 0).diff hW_open
      have hD_closed : ∀ k, IsClosed (D_seq k) := fun k ↦
        (hlevel_comp k).isClosed.sdiff hW_open
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        D_seq hD_anti hD_ne hD0_comp hD_closed
      have hp_Ku : p ∈ K_u := by
        rw [hKu_eq, mem_iInter]
        exact fun k ↦ (mem_iInter.mp hp k).1
      exact (mem_iInter.mp hp 0).2 (hKu_sub_W hp_Ku)
    obtain ⟨k₀, hk₀_sub⟩ := hK_step_sub
    let M : ℕ := max k₀ (F_ne.sup fun i ↦ n_f i - n)
    have hk₀_le_M : k₀ ≤ M := le_max_left _ _
    have hM_sub : (⋃ w ∈ treeDescendants children n M u, compactSet w) ⊆ W := by
      have hanti : Antitone (fun k ↦ ⋃ w ∈ treeDescendants children n k u, compactSet w) :=
        antitone_nat_of_succ_le fun k ↦
          treeDescendants_biUnion_compactSet_sub hcomp hchildren_sub n k hu
      exact (hanti hk₀_le_M).trans hk₀_sub
    have hdesc_hit : ∀ w ∈ treeDescendants children n M u,
        ∃ i ∈ F_ne, w ∈ treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i) := by
      intro w hw
      have hw_mem := ((mem_treeDescendants_props hcomp hchildren_sub n M hu).2 w hw).1
      obtain ⟨x, hx_comp⟩ := (hcomp (n + M) w hw_mem).2.1
      have hx_W : x ∈ W := hM_sub (mem_iUnion₂.mpr ⟨w, hw, hx_comp⟩)
      rcases mem_iUnion₂.mp hx_W with ⟨i, hiF, hxi⟩
      have hfi_ne : f i ≠ ∅ := (Finset.mem_filter.mp hiF).2
      obtain ⟨hv_mem, -, -⟩ := h_f i hfi_ne
      have hni_le : n_f i ≤ n + M := by
        have h1 : n_f i - n ≤ M :=
          (Finset.le_sup (f := fun j ↦ n_f j - n) hiF).trans (le_max_right _ _)
        omega
      have hxw_open : x ∈ openSet w := (hcomp (n + M) w hw_mem).2.2 hx_comp
      have hxv_open : x ∈ openSet (v_f i) := by
        dsimp only [U] at hxi; simpa [hfi_ne] using hxi
      have hw_mem' : w ∈ nodes (n_f i + ((n + M) - n_f i)) := by rwa [Nat.add_sub_cancel' hni_le]
      exact ⟨i, hiF, mem_treeDescendants_of_inter_nonempty hcomp hdisj hchildren_sub hnodes_succ
        ((n + M) - n_f i) (n_f i) hv_mem hw_mem' ⟨x, hxw_open, hxv_open⟩⟩
    have hsub_fin : treeDescendants children n M u ⊆
        F_ne.biUnion fun i ↦ treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i) :=
      fun w hw ↦ let ⟨i, hiF, hwi⟩ := hdesc_hit w hw; Finset.mem_biUnion.mpr ⟨i, hiF, hwi⟩
    have hsum_biUnion_le :
        (∑ w ∈ F_ne.biUnion (fun i ↦
            treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i)),
            ENNReal.ofReal (weight w)) ≤
          ∑ i ∈ F_ne, ∑ w ∈ treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i),
            ENNReal.ofReal (weight w) := by
      induction F_ne using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hle_un : ∀ (A B : Finset ι) (g : ι → ℝ≥0∞),
            ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := fun A B g ↦ by
          rw [← Finset.sum_union_inter]; exact le_self_add
        exact (hle_un _ _ _).trans (add_le_add_right ih _)
    calc ENNReal.ofReal (weight u)
        = ∑ w ∈ treeDescendants children n M u, ENNReal.ofReal (weight w) :=
          (ofReal_sum_weight_treeDescendants hcomp hdisj hweight_pos hchildren_sub hweight_sum
            n M hu).symm
      _ ≤ ∑ w ∈ F_ne.biUnion (fun i ↦
            treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i)),
            ENNReal.ofReal (weight w) := Finset.sum_le_sum_of_subset hsub_fin
      _ ≤ ∑ i ∈ F_ne, ∑ w ∈ treeDescendants children (n_f i) ((n + M) - n_f i) (v_f i),
            ENNReal.ofReal (weight w) := hsum_biUnion_le
      _ = ∑ i ∈ F_ne, ENNReal.ofReal (weight (v_f i)) :=
          Finset.sum_congr rfl fun i hiF ↦ ofReal_sum_weight_treeDescendants hcomp hdisj
            hweight_pos hchildren_sub hweight_sum (n_f i) ((n + M) - n_f i)
            (h_f i (Finset.mem_filter.mp hiF).2).1
      _ ≤ ∑ i ∈ F_ne, (cantorCoveringPreMeasure nodes openSet weight (f i) + δ' i) :=
          Finset.sum_le_sum fun i hiF ↦ (h_f i (Finset.mem_filter.mp hiF).2).2.2
      _ = (∑ i ∈ F_ne, cantorCoveringPreMeasure nodes openSet weight (f i)) +
            ∑ i ∈ F_ne, (δ' i : ℝ≥0∞) := Finset.sum_add_distrib
      _ ≤ (∑' i : ℕ, cantorCoveringPreMeasure nodes openSet weight (f i)) +
            ∑' i : ℕ, (δ' i : ℝ≥0∞) :=
          add_le_add (sum_le_tsum F_ne) (sum_le_tsum F_ne)
      _ ≤ (∑' i : ℕ, cantorCoveringPreMeasure nodes openSet weight (f i)) + δ :=
          add_le_add_right hδ'_sum _

/-- **Total measure of the limit Cantor set**: under the nested-tree hypotheses,
`cantorMeasure (cantorLimitSet nodes openSet) = ENNReal.ofReal (∑ u ∈ nodes 0, weight u)`. -/
theorem cantorMeasure_limitSet_eq
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    (hopen : ∀ n, ∀ u ∈ nodes n, IsOpen (openSet u))
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε) :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend
        (cantorLimitSet nodes openSet) =
      ENNReal.ofReal (∑ u ∈ nodes 0, weight u) := by
  let μ := cantorMeasure nodes openSet compactSet weight children
    hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend
  have hsub0 : cantorLimitSet nodes openSet ⊆ ⋃ u ∈ nodes 0, openSet u := iInter_subset _ 0
  have hcompl : μ (cantorLimitSet nodes openSet)ᶜ = 0 := cantorMeasure_compl_limitSet_eq_zero
  have h_eq_union : μ (cantorLimitSet nodes openSet) = μ (⋃ u ∈ nodes 0, openSet u) := by
    refine le_antisymm (measure_mono hsub0) ?_
    calc μ (⋃ u ∈ nodes 0, openSet u)
        ≤ μ (cantorLimitSet nodes openSet) + μ (cantorLimitSet nodes openSet)ᶜ :=
          (measure_mono (by simp)).trans (measure_union_le _ _)
      _ = μ (cantorLimitSet nodes openSet) := by rw [hcompl, add_zero]
  rw [h_eq_union, measure_biUnion_finset (hdisj 0) (fun u hu ↦ (hopen 0 u hu).measurableSet)]
  rw [Finset.sum_congr rfl fun u hu ↦ cantorMeasure_openSet_eq hopen hcomp hdisj hweight_pos
    hchildren_sub hnodes_succ hweight_sum hdiam_tend hu]
  exact (ENNReal.ofReal_sum_of_nonneg fun u hu ↦ (hweight_pos 0 u hu).le).symm

/-- **Finite-level covering bound**: for any subset `F : Set X` and any level `n : ℕ`,
`cantorMeasure F` is bounded above by the sum of `weight u` over nodes `u ∈ nodes n` whose
`openSet u` intersects `F`. -/
theorem cantorMeasure_le_sum_filter
    {nodes : ℕ → Finset ι} {openSet compactSet : ι → Set X} {weight : ι → ℝ}
    {children : ℕ → ι → Finset ι}
    (hopen : ∀ n, ∀ u ∈ nodes n, IsOpen (openSet u))
    (hcomp : ∀ n, ∀ u ∈ nodes n,
      IsCompact (compactSet u) ∧ (compactSet u).Nonempty ∧ compactSet u ⊆ openSet u)
    (hdisj : ∀ n, (nodes n : Set ι).PairwiseDisjoint openSet)
    (hweight_pos : ∀ n, ∀ u ∈ nodes n, 0 < weight u)
    (hchildren_sub : ∀ n, ∀ u ∈ nodes n,
      (children n u).Nonempty ∧ ∀ v ∈ children n u, v ∈ nodes (n + 1) ∧ openSet v ⊆ compactSet u)
    (hnodes_succ : ∀ n, ∀ v ∈ nodes (n + 1), ∃ u ∈ nodes n, v ∈ children n u)
    (hweight_sum : ∀ n, ∀ u ∈ nodes n, ∑ v ∈ children n u, weight v = weight u)
    (hdiam_tend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ nodes n,
      Bornology.IsBounded (openSet u) ∧ Metric.diam (openSet u) < ε)
    (F : Set X) (n : ℕ) :
    cantorMeasure nodes openSet compactSet weight children
        hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend F ≤
      ENNReal.ofReal (∑ u ∈ (by classical
        exact (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty)), weight u) := by
  classical
  let μ := cantorMeasure nodes openSet compactSet weight children
    hcomp hdisj hweight_pos hchildren_sub hnodes_succ hweight_sum hdiam_tend
  let D := cantorLimitSet nodes openSet
  have hsub_union : F ∩ D ⊆ ⋃ u ∈ (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty),
      openSet u := by
    intro x ⟨hxF, hxD⟩
    obtain ⟨u, hu_mem, hxu⟩ := (mem_cantorLimitSet_iff.mp hxD) n
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_mem, ⟨x, hxu, hxF⟩⟩, hxu⟩
  have hcompl : μ Dᶜ = 0 := cantorMeasure_compl_limitSet_eq_zero
  calc μ F
      ≤ μ (F ∩ D) + μ Dᶜ :=
        (measure_mono fun x hx ↦ (em (x ∈ D)).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr).trans
          (measure_union_le _ _)
    _ = μ (F ∩ D) := by rw [hcompl, add_zero]
    _ ≤ μ (⋃ u ∈ (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty), openSet u) :=
        measure_mono hsub_union
    _ ≤ ∑ u ∈ (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty), μ (openSet u) :=
        measure_biUnion_finset_le _ _
    _ = ∑ u ∈ (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty), ENNReal.ofReal (weight u) :=
        Finset.sum_congr rfl fun u hu ↦ cantorMeasure_openSet_eq hopen hcomp hdisj hweight_pos
          hchildren_sub hnodes_succ hweight_sum hdiam_tend (Finset.mem_filter.mp hu).1
    _ = ENNReal.ofReal (∑ u ∈ (nodes n).filter (fun u ↦ (openSet u ∩ F).Nonempty), weight u) :=
        (ENNReal.ofReal_sum_of_nonneg fun u hu ↦
          (hweight_pos n u (Finset.mem_filter.mp hu).1).le).symm

end BorelMeasure

end CantorTreeProperties

/-! ### Part B: Mass Distribution Principle (Falconer Proposition 4.2) -/

section MassDistributionPrinciple

private lemma isFrostmanMeasure_of_measure_ball_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s C r₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    IsFrostmanMeasure μ s (ENNReal.ofReal (C * 2 ^ s)) (ENNReal.ofReal (r₀ / 2)) := by
  let r₀' : ℝ≥0 := ⟨r₀ / 2, by positivity⟩
  have hcoe : (r₀' : ℝ≥0∞) = ENNReal.ofReal (r₀ / 2) := (ENNReal.ofReal_coe_nnreal).symm
  rw [← hcoe]
  refine isFrostmanMeasure_of_closedBall_le (r₀ := r₀')
    (Subtype.mk_lt_mk.mpr (half_pos hr₀)) ENNReal.ofReal_ne_top fun x r hr ↦ ?_
  rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hr_pos
  · have hr_zero : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    subst hr_zero
    simp only [NNReal.coe_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs, mul_zero,
      nonpos_iff_eq_zero]
    rw [Metric.closedBall_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let δ : ℝ := min r₀ (((ε / (2 * C)) ^ (1 / s)) / 2)
    have hδ_pos : 0 < δ :=
      lt_min hr₀ (half_pos (Real.rpow_pos_of_pos (div_pos hε_pos (by positivity)) _))
    calc μ {x} ≤ μ (Metric.ball x δ) := measure_mono (by simp [Metric.mem_ball, hδ_pos])
      _ ≤ ENNReal.ofReal (C * δ ^ s) := hball x δ hδ_pos (min_le_left _ _)
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal <| by
          have hδ_lt : δ ≤ (ε / (2 * C)) ^ (1 / s) := (min_le_right _ _).trans
            (half_le_self (Real.rpow_nonneg (div_nonneg hε_pos.le (by positivity)) _))
          calc C * δ ^ s ≤ C * ((ε / (2 * C)) ^ (1 / s)) ^ s :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_pos.le hδ_lt hs.le) hC.le
            _ = C * (ε / (2 * C)) := by
                rw [← Real.rpow_mul (div_nonneg hε_pos.le (by positivity)),
                  one_div_mul_cancel hs.ne', Real.rpow_one]
            _ = ε / 2 := by field_simp [hC.ne']
      _ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (half_le_self hε_pos.le)
  · have h2r_le : 2 * (r : ℝ) ≤ r₀ := by
      have hr' : (r : ℝ) ≤ r₀ / 2 := by exact_mod_cast hr
      linarith
    calc μ (Metric.closedBall x (r : ℝ))
        ≤ μ (Metric.ball x (2 * (r : ℝ))) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal (C * (2 * (r : ℝ)) ^ s) := hball x (2 * (r : ℝ)) (by linarith) h2r_le
      _ = ENNReal.ofReal ((C * 2 ^ s) * (r : ℝ) ^ s) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le]; ring_nf
      _ = ENNReal.ofReal (C * 2 ^ s) * (r : ℝ≥0∞) ^ s := by
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hr_pos,
            ENNReal.ofReal_coe_nnreal]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Mass Distribution Principle (Hausdorff measure non-vanishing): if `μ` assigns positive mass to
`E` and obeys `μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` for all `x : X` and
`0 < r ≤ r₀`, then `μH[s] E ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_measure_ball_le
    {μ : Measure X} {E : Set X} {s C r₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hμE_pos : 0 < μ E)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    μH[s] E ≠ 0 :=
  (isFrostmanMeasure_of_measure_ball_le hs hC hr₀ hball).hausdorffMeasure_ne_zero hμE_pos.ne'

/-- Mass Distribution Principle (Hausdorff dimension lower bound): if `μ` assigns positive mass to
`E` and satisfies `μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` for all `x : X` and
`0 < r ≤ r₀`, then `ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_measure_ball_le
    {μ : Measure X} {E : Set X} {s C r₀ : ℝ} (hs : 0 < s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hμE_pos : 0 < μ E)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH E :=
  (isFrostmanMeasure_of_measure_ball_le hs hC hr₀ hball).ofReal_le_dimH hμE_pos.ne'

/-- **Localized Mass Distribution Principle (Hausdorff measure non-vanishing)**: if `μ` is
supported on `E ⊆ Metric.closedBall z ρ` for some `ρ < R`, assigns positive mass to `E`,
and satisfies `μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` for all small balls contained in
`Metric.ball z R`, then `μH[s] E ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_measure_ball_subset_le
    {μ : Measure X} {E : Set X} {z : X} {R ρ s C r₀ : ℝ}
    (hρ : ρ < R) (hs : 0 < s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hsupp : μ Eᶜ = 0) (hμE_pos : 0 < μ E)
    (hsub : E ⊆ Metric.closedBall z ρ)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ r₀ → Metric.ball x r ⊆ Metric.ball z R →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    μH[s] E ≠ 0 := by
  let r₁ : ℝ := min r₀ ((R - ρ) / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (half_pos (sub_pos.mpr hρ))
  refine hausdorffMeasure_ne_zero_of_measure_ball_le hs hC hr₁_pos hμE_pos fun x r hr hr_le ↦ ?_
  by_cases hhit : (Metric.ball x r ∩ E).Nonempty
  · obtain ⟨y, hyB, hyE⟩ := hhit
    have hxy : dist x y < r := by simpa [Metric.mem_ball, dist_comm] using hyB
    have hyz : dist y z ≤ ρ := hsub hyE
    have hball_sub : Metric.ball x r ⊆ Metric.ball z R := fun w hw ↦ by
      have hwx : dist w x < r := hw
      have hwz : dist w z ≤ dist w x + (dist x y + dist y z) :=
        (dist_triangle w x z).trans (add_le_add (le_refl _) (dist_triangle x y z))
      have hr_half : r ≤ (R - ρ) / 2 := hr_le.trans (min_le_right _ _)
      rw [Metric.mem_ball]; linarith
    exact hball x r hr (hr_le.trans (min_le_left _ _)) hball_sub
  · rw [Set.not_nonempty_iff_eq_empty] at hhit
    have hsub_compl : Metric.ball x r ⊆ Eᶜ := fun w hw hwE ↦ by
      have : w ∈ Metric.ball x r ∩ E := ⟨hw, hwE⟩
      rw [hhit] at this; exact this
    calc μ (Metric.ball x r) ≤ μ Eᶜ := measure_mono hsub_compl
      _ = 0 := hsupp
      _ ≤ ENNReal.ofReal (C * r ^ s) := bot_le

/-- **Localized Mass Distribution Principle (Hausdorff dimension lower bound)**: if `μ` is supported
on `E ⊆ Metric.closedBall z ρ` for some `ρ < R`, assigns positive mass to `E`, and
satisfies `μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` for all small balls contained in
`Metric.ball z R`, then `ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_measure_ball_subset_le
    {μ : Measure X} {E : Set X} {z : X} {R ρ s C r₀ : ℝ}
    (hρ : ρ < R) (hs : 0 < s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hsupp : μ Eᶜ = 0) (hμE_pos : 0 < μ E)
    (hsub : E ⊆ Metric.closedBall z ρ)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ r₀ → Metric.ball x r ⊆ Metric.ball z R →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH E := by
  have hH : μH[s] E ≠ 0 :=
    hausdorffMeasure_ne_zero_of_measure_ball_subset_le hρ hs hC hr₀ hsupp hμE_pos hsub hball
  lift s to ℝ≥0 using hs.le
  simpa using le_dimH_of_hausdorffMeasure_ne_zero hH

end MassDistributionPrinciple

/-! ### Part C: Concrete Non-Vacuity Witness (Binary Cantor Tree on ℝ) -/

section BinaryCantorWitness

/-- Level-`n` nodes of the concrete binary Cantor tree on `ℝ`, encoded as pairs `(n, k)` with
`0 ≤ k < 2 ^ n`. -/
def binaryCantorNodes (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ n)).map ⟨fun k ↦ (n, k), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

private lemma mem_binaryCantorNodes_iff {n m k : ℕ} :
    (m, k) ∈ binaryCantorNodes n ↔ m = n ∧ k < 2 ^ n := by
  simp only [binaryCantorNodes, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, h⟩
    have hmk : (n, a) = (m, k) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨k, h2, rfl⟩

/-- Left endpoint of the compact interval at node `(n, k)` in the `5`-adic binary Cantor tree. -/
noncomputable def binaryCantorLeft (u : ℕ × ℕ) : ℝ :=
  ∑ i ∈ Finset.range u.1,
    (if (u.2 / 2 ^ (u.1 - 1 - i)) % 2 = 1 then (3 : ℝ) else 1) / (5 : ℝ) ^ (i + 1)

/-- Open interval `(L(u) - 5^{-n}/2, L(u) + 3 * 5^{-n}/2)` around the compact interval
`[L(u), L(u) + 5^{-n}]` at node `u = (n, k)`. -/
noncomputable def binaryCantorOpenSet (u : ℕ × ℕ) : Set ℝ :=
  Set.Ioo (binaryCantorLeft u - 1 / (2 * (5 : ℝ) ^ u.1))
    (binaryCantorLeft u + 1 / (5 : ℝ) ^ u.1 + 1 / (2 * (5 : ℝ) ^ u.1))

/-- Compact subinterval `[L(u), L(u) + 5^{-n}]` strictly inside `binaryCantorOpenSet u`. -/
noncomputable def binaryCantorCompactSet (u : ℕ × ℕ) : Set ℝ :=
  Set.Icc (binaryCantorLeft u) (binaryCantorLeft u + 1 / (5 : ℝ) ^ u.1)

/-- Uniform level-`n` weight `2 ^ (-n)` at node `u = (n, k)`. -/
noncomputable def binaryCantorWeight (u : ℕ × ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ u.1

/-- Children of node `(n, k)` at level `n + 1`: `(n + 1, 2 * k)` and `(n + 1, 2 * k + 1)`. -/
def binaryCantorChildren (_ : ℕ) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(u.1 + 1, 2 * u.2), (u.1 + 1, 2 * u.2 + 1)}

private lemma binaryCantorLeft_two_mul (n k : ℕ) :
    binaryCantorLeft (n + 1, 2 * k) = binaryCantorLeft (n, k) + 1 / (5 : ℝ) ^ (n + 1) := by
  dsimp only [binaryCantorLeft]
  rw [Finset.sum_range_succ]
  have hlast : (2 * k / 2 ^ (n + 1 - 1 - n)) % 2 = 0 := by simp
  have hprev : ∀ i ∈ Finset.range n,
      ((if (2 * k / 2 ^ (n + 1 - 1 - i)) % 2 = 1 then (3 : ℝ) else 1) / (5 : ℝ) ^ (i + 1)) =
        (if (k / 2 ^ (n - 1 - i)) % 2 = 1 then (3 : ℝ) else 1) / (5 : ℝ) ^ (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
    rw [hexp, pow_succ', Nat.mul_div_mul_left _ _ (by positivity)]
  rw [Finset.sum_congr rfl hprev, hlast]
  simp

private lemma binaryCantorLeft_two_mul_add_one (n k : ℕ) :
    binaryCantorLeft (n + 1, 2 * k + 1) = binaryCantorLeft (n, k) + 3 / (5 : ℝ) ^ (n + 1) := by
  dsimp only [binaryCantorLeft]
  rw [Finset.sum_range_succ]
  have hlast : ((2 * k + 1) / 2 ^ (n + 1 - 1 - n)) % 2 = 1 := by simp
  have hprev : ∀ i ∈ Finset.range n,
      ((if ((2 * k + 1) / 2 ^ (n + 1 - 1 - i)) % 2 = 1 then (3 : ℝ) else 1) / (5 : ℝ) ^ (i + 1)) =
        (if (k / 2 ^ (n - 1 - i)) % 2 = 1 then (3 : ℝ) else 1) / (5 : ℝ) ^ (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
    have hdiv : (2 * k + 1) / (2 * 2 ^ (n - 1 - i)) = k / 2 ^ (n - 1 - i) := by
      rw [← Nat.div_div_eq_div_mul]
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h2]
    rw [hdiv]
  rw [Finset.sum_congr rfl hprev, hlast]
  simp

private lemma binaryCantorCompact_sub_of_ancestor (n k : ℕ) :
    ∀ m ≥ n, ∀ j : ℕ, (m, j) ∈ binaryCantorNodes m → j / 2 ^ (m - n) = k →
      binaryCantorCompactSet (m, j) ⊆ binaryCantorCompactSet (n, k) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro j _ hj
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hj
    subst hj
    exact Subset.rfl
  | succ m hm ih =>
    intro j hj_mem hj_div
    rw [mem_binaryCantorNodes_iff] at hj_mem
    have hdiv_prev : (j / 2) / 2 ^ (m - n) = k := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hexp : m + 1 - n = (m - n) + 1 := by omega
      rwa [← hexp]
    have hj_half_lt : j / 2 < 2 ^ m := by omega
    have hprev := ih (j / 2) (mem_binaryCantorNodes_iff.mpr ⟨rfl, hj_half_lt⟩) hdiv_prev
    refine Subset.trans ?_ hprev
    intro x hx
    rw [binaryCantorCompactSet, mem_Icc] at hx ⊢
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hq_eq : j / 2 = q := by omega
      rw [hq, binaryCantorLeft_two_mul m q] at hx
      rw [hq_eq]
      have hpow : 1 / (5 : ℝ) ^ (m + 1) + 1 / (5 : ℝ) ^ (m + 1) ≤ 1 / (5 : ℝ) ^ m := by
        rw [pow_succ]; field_simp; norm_num
      exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (5 : ℝ) ^ (m + 1) by positivity], by linarith⟩
    · have hq_eq : j / 2 = q := by omega
      rw [hq, binaryCantorLeft_two_mul_add_one m q] at hx
      rw [hq_eq]
      have hpow : 3 / (5 : ℝ) ^ (m + 1) + 1 / (5 : ℝ) ^ (m + 1) ≤ 1 / (5 : ℝ) ^ m := by
        rw [pow_succ]; field_simp; norm_num
      exact ⟨by linarith [show (0 : ℝ) ≤ 3 / (5 : ℝ) ^ (m + 1) by positivity], by linarith⟩

/-- Each open set in the binary Cantor tree is open. -/
lemma binaryCantor_open :
    ∀ n, ∀ u ∈ binaryCantorNodes n, IsOpen (binaryCantorOpenSet u) := by
  intro _ _ _; exact isOpen_Ioo

/-- Each compact set in the binary Cantor tree is compact, nonempty, and contained in its open
set. -/
lemma binaryCantor_comp :
    ∀ n, ∀ u ∈ binaryCantorNodes n,
      IsCompact (binaryCantorCompactSet u) ∧ (binaryCantorCompactSet u).Nonempty ∧
        binaryCantorCompactSet u ⊆ binaryCantorOpenSet u := by
  intro _ u _
  refine ⟨isCompact_Icc, ⟨binaryCantorLeft u, ?_⟩, ?_⟩
  · simp [binaryCantorCompactSet]
  · intro x hx
    rw [binaryCantorCompactSet, mem_Icc] at hx
    rw [binaryCantorOpenSet, mem_Ioo]
    have hpos : (0 : ℝ) < 1 / (2 * (5 : ℝ) ^ u.1) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Each node in the binary Cantor tree has nonempty children whose open sets lie inside its
compact set. -/
lemma binaryCantor_children_sub :
    ∀ n, ∀ u ∈ binaryCantorNodes n,
      (binaryCantorChildren n u).Nonempty ∧
        ∀ v ∈ binaryCantorChildren n u, v ∈ binaryCantorNodes (n + 1) ∧
          binaryCantorOpenSet v ⊆ binaryCantorCompactSet u := by
  intro n ⟨m, k⟩ hu
  rw [mem_binaryCantorNodes_iff] at hu
  obtain ⟨rfl, hk⟩ := hu
  refine ⟨⟨(m + 1, 2 * k), by simp [binaryCantorChildren]⟩, fun v hv ↦ ?_⟩
  rw [binaryCantorChildren, Finset.mem_insert, Finset.mem_singleton] at hv
  have hpow_succ : (5 : ℝ) ^ (m + 1) = (5 : ℝ) ^ m * 5 := pow_succ (5 : ℝ) m
  rcases hv with rfl | rfl
  · refine ⟨mem_binaryCantorNodes_iff.mpr ⟨rfl, by omega⟩, fun x hx ↦ ?_⟩
    rw [binaryCantorOpenSet, mem_Ioo, binaryCantorLeft_two_mul m k] at hx
    rw [binaryCantorCompactSet, mem_Icc]
    have h1 : 1 / (2 * (5 : ℝ) ^ (m + 1)) ≤ 1 / (5 : ℝ) ^ (m + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [show (0 : ℝ) ≤ (5 : ℝ) ^ (m + 1) by positivity]
    have h2 : 1 / (5 : ℝ) ^ (m + 1) + 1 / (5 : ℝ) ^ (m + 1) + 1 / (2 * (5 : ℝ) ^ (m + 1)) ≤
        1 / (5 : ℝ) ^ m := by
      rw [hpow_succ]; field_simp; norm_num
    exact ⟨by linarith, by linarith⟩
  · refine ⟨mem_binaryCantorNodes_iff.mpr ⟨rfl, by omega⟩, fun x hx ↦ ?_⟩
    rw [binaryCantorOpenSet, mem_Ioo, binaryCantorLeft_two_mul_add_one m k] at hx
    rw [binaryCantorCompactSet, mem_Icc]
    have h1 : 1 / (2 * (5 : ℝ) ^ (m + 1)) ≤ 3 / (5 : ℝ) ^ (m + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) ≤ (5 : ℝ) ^ (m + 1) by positivity]
    have h2 : 3 / (5 : ℝ) ^ (m + 1) + 1 / (5 : ℝ) ^ (m + 1) + 1 / (2 * (5 : ℝ) ^ (m + 1)) ≤
        1 / (5 : ℝ) ^ m := by
      rw [hpow_succ]; field_simp; norm_num
    exact ⟨by linarith, by linarith⟩

private lemma binaryCantor_disj_aux {n k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ n) (hk₂ : k₂ < 2 ^ n)
    (hlt : k₁ < k₂) : Disjoint (binaryCantorOpenSet (n, k₁)) (binaryCantorOpenSet (n, k₂)) := by
  have hex : ∃ t < n, k₁ / 2 ^ (n - t) = k₂ / 2 ^ (n - t) ∧
      k₁ / 2 ^ (n - 1 - t) ≠ k₂ / 2 ^ (n - 1 - t) := by
    let S : Finset ℕ := (Finset.range n).filter fun t ↦
      k₁ / 2 ^ (n - 1 - t) ≠ k₂ / 2 ^ (n - 1 - t)
    have hS_ne : S.Nonempty := by
      by_cases hn0 : n = 0
      · subst hn0; omega
      · exact ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hlt.ne]⟩⟩
    let t₀ := S.min' hS_ne
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hS_ne
    have ht₀_lt : t₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
    refine ⟨t₀, ht₀_lt, ?_, (Finset.mem_filter.mp ht₀_mem).2⟩
    by_cases ht₀0 : t₀ = 0
    · rw [ht₀0]; simp only [Nat.sub_zero]; rw [Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂]
    · have hprev_not : t₀ - 1 ∉ S := fun h ↦
        not_lt_of_ge (Finset.min'_le S (t₀ - 1) h) (by omega)
      have hprev_eq : k₁ / 2 ^ (n - 1 - (t₀ - 1)) = k₂ / 2 ^ (n - 1 - (t₀ - 1)) := by
        by_contra hcon
        exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩)
      rwa [show n - 1 - (t₀ - 1) = n - t₀ by omega] at hprev_eq
  obtain ⟨t, ht_lt, hdiv_eq, hdiv_ne⟩ := hex
  let p := k₁ / 2 ^ (n - t)
  have hp_lt : p < 2 ^ t := by
    dsimp only [p]; rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show t + (n - t) = n by omega]
  have h1_lt : k₁ / 2 ^ (n - 1 - t) < k₂ / 2 ^ (n - 1 - t) :=
    lt_of_le_of_ne (Nat.div_le_div_right hlt.le) hdiv_ne
  have hpow : 2 ^ (n - t) = 2 * 2 ^ (n - 1 - t) := by
    rw [show n - t = 1 + (n - 1 - t) by omega, pow_add, pow_one]
  have hdiv2 : (k₁ / 2 ^ (n - 1 - t)) / 2 = p := by
    dsimp only [p]; rw [Nat.div_div_eq_div_mul, mul_comm, ← hpow]
  have hdiv2' : (k₂ / 2 ^ (n - 1 - t)) / 2 = p := by
    dsimp only [p]; rw [hdiv_eq, Nat.div_div_eq_div_mul, mul_comm, ← hpow]
  have hq1_eq : k₁ / 2 ^ (n - 1 - t) = 2 * p := by omega
  have hq2_eq : k₂ / 2 ^ (n - 1 - t) = 2 * p + 1 := by omega
  have hsub_open_ancestor : ∀ m ≥ t + 1, ∀ j < 2 ^ m, ∀ c : ℕ,
      j / 2 ^ (m - (t + 1)) = c → c < 2 ^ (t + 1) →
      binaryCantorOpenSet (m, j) ⊆ binaryCantorOpenSet (t + 1, c) := by
    intro m hm j hj c hjc hc
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simp only [Nat.sub_self, pow_zero, Nat.div_one] at hjc; subst hjc; exact Subset.rfl
    · have hm_pos : 1 ≤ m := by omega
      have hj_half_lt : j / 2 < 2 ^ (m - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        have hpow_m : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        omega
      have hch_mem : (m - 1, j / 2) ∈ binaryCantorNodes (m - 1) :=
        mem_binaryCantorNodes_iff.mpr ⟨rfl, hj_half_lt⟩
      have hchild_in : (m, j) ∈ binaryCantorChildren (m - 1) (m - 1, j / 2) := by
        rw [binaryCantorChildren, Finset.mem_insert, Finset.mem_singleton]
        rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩ <;> [left; right] <;> ext <;> omega
      have h1 : binaryCantorOpenSet (m, j) ⊆ binaryCantorCompactSet (m - 1, j / 2) := by
        have hch :=
          ((binaryCantor_children_sub (m - 1) (m - 1, j / 2) hch_mem).2 (m, j) hchild_in).2
        simpa [Nat.sub_add_cancel hm_pos] using hch
      have h2 : binaryCantorCompactSet (m - 1, j / 2) ⊆ binaryCantorCompactSet (t + 1, c) := by
        apply binaryCantorCompact_sub_of_ancestor (t + 1) c (m - 1) (by omega) (j / 2) hch_mem
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rwa [show m - 1 - (t + 1) + 1 = m - (t + 1) by omega]
      have h3 : binaryCantorCompactSet (t + 1, c) ⊆ binaryCantorOpenSet (t + 1, c) :=
        (binaryCantor_comp (t + 1) (t + 1, c) (mem_binaryCantorNodes_iff.mpr ⟨rfl, hc⟩)).2.2
      exact h1.trans (h2.trans h3)
  have hk₁_sub := hsub_open_ancestor n (by omega) k₁ hk₁ (2 * p)
    (by rwa [show n - (t + 1) = n - 1 - t by omega]) (by omega)
  have hk₂_sub := hsub_open_ancestor n (by omega) k₂ hk₂ (2 * p + 1)
    (by rwa [show n - (t + 1) = n - 1 - t by omega]) (by omega)
  refine Disjoint.mono hk₁_sub hk₂_sub ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [binaryCantorOpenSet, mem_Ioo, binaryCantorLeft_two_mul t p] at hx₁
  rw [binaryCantorOpenSet, mem_Ioo, binaryCantorLeft_two_mul_add_one t p] at hx₂
  have hpow5_pos : (0 : ℝ) < (5 : ℝ) ^ (t + 1) := by positivity
  have hmid : 1 / (5 : ℝ) ^ (t + 1) + 1 / (5 : ℝ) ^ (t + 1) + 1 / (2 * (5 : ℝ) ^ (t + 1)) =
      3 / (5 : ℝ) ^ (t + 1) - 1 / (2 * (5 : ℝ) ^ (t + 1)) := by field_simp; ring
  linarith

/-- Open sets at each level of the binary Cantor tree are pairwise disjoint. -/
lemma binaryCantor_disj :
    ∀ n, (binaryCantorNodes n : Set (ℕ × ℕ)).PairwiseDisjoint binaryCantorOpenSet := by
  intro n ⟨m₁, k₁⟩ hu ⟨m₂, k₂⟩ hv huv
  rw [Finset.mem_coe, mem_binaryCantorNodes_iff] at hu hv
  rcases hu with ⟨rfl, hk₁⟩; rcases hv with ⟨rfl, hk₂⟩
  have hne : k₁ ≠ k₂ := fun h ↦ huv (by simp [h])
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact binaryCantor_disj_aux hk₁ hk₂ hlt
  · exact absurd rfl hne
  · exact (binaryCantor_disj_aux hk₂ hk₁ hgt).symm

/-- Every node weight in the binary Cantor tree is strictly positive. -/
lemma binaryCantor_weight_pos :
    ∀ n, ∀ u ∈ binaryCantorNodes n, 0 < binaryCantorWeight u := by
  intro _ _ _; dsimp only [binaryCantorWeight]; positivity

/-- Every node at level `n + 1` of the binary Cantor tree is a child of a level-`n` node. -/
lemma binaryCantor_nodes_succ :
    ∀ n, ∀ v ∈ binaryCantorNodes (n + 1),
      ∃ u ∈ binaryCantorNodes n, v ∈ binaryCantorChildren n u := by
  intro n ⟨m, k⟩ hv
  rw [mem_binaryCantorNodes_iff] at hv; obtain ⟨rfl, hk⟩ := hv
  refine ⟨(n, k / 2), mem_binaryCantorNodes_iff.mpr ⟨rfl, by omega⟩, ?_⟩
  rw [binaryCantorChildren, Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.even_or_odd' k with ⟨q, hq | hq⟩ <;> [left; right] <;> ext <;> omega

/-- Child weights sum to the parent weight at every node of the binary Cantor tree. -/
lemma binaryCantor_weight_sum :
    ∀ n, ∀ u ∈ binaryCantorNodes n,
      ∑ v ∈ binaryCantorChildren n u, binaryCantorWeight v = binaryCantorWeight u := by
  intro _ ⟨m, k⟩ _
  rw [binaryCantorChildren, Finset.sum_pair (by simp), binaryCantorWeight, binaryCantorWeight,
    binaryCantorWeight, pow_succ']
  ring

/-- Node diameters in the binary Cantor tree shrink uniformly to `0` with level. -/
lemma binaryCantor_diam_tend :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ binaryCantorNodes n,
      Bornology.IsBounded (binaryCantorOpenSet u) ∧ Metric.diam (binaryCantorOpenSet u) < ε := by
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * ((5 : ℝ)⁻¹ ^ n)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5⁻¹)
      (by norm_num)).const_mul (2 : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn ⟨m, k⟩ hu ↦ ?_⟩
  rw [mem_binaryCantorNodes_iff] at hu; obtain ⟨rfl, _⟩ := hu
  refine ⟨Metric.isBounded_Ioo _ _, ?_⟩
  have hle : binaryCantorLeft (m, k) - 1 / (2 * (5 : ℝ) ^ m) ≤
      binaryCantorLeft (m, k) + 1 / (5 : ℝ) ^ m + 1 / (2 * (5 : ℝ) ^ m) := by
    linarith [show (0 : ℝ) ≤ 1 / (5 : ℝ) ^ m by positivity,
      show (0 : ℝ) ≤ 1 / (2 * (5 : ℝ) ^ m) by positivity]
  rw [binaryCantorOpenSet, Real.diam_Ioo hle]
  have hlen : binaryCantorLeft (m, k) + 1 / (5 : ℝ) ^ m + 1 / (2 * (5 : ℝ) ^ m) -
      (binaryCantorLeft (m, k) - 1 / (2 * (5 : ℝ) ^ m)) = 2 / (5 : ℝ) ^ m := by ring
  rw [hlen]
  simpa [div_eq_mul_inv, inv_pow] using hN m hn

/-- Concrete non-vacuity witness on `ℝ`: the binary Cantor measure assigns total mass `1` to
`cantorLimitSet binaryCantorNodes binaryCantorOpenSet`. -/
theorem binaryCantor_cantorMeasure_limitSet_eq :
    cantorMeasure binaryCantorNodes binaryCantorOpenSet binaryCantorCompactSet binaryCantorWeight
        binaryCantorChildren binaryCantor_comp binaryCantor_disj binaryCantor_weight_pos
        binaryCantor_children_sub binaryCantor_nodes_succ binaryCantor_weight_sum
        binaryCantor_diam_tend
        (cantorLimitSet binaryCantorNodes binaryCantorOpenSet) = 1 := by
  rw [cantorMeasure_limitSet_eq binaryCantor_open]
  have h0 : binaryCantorNodes 0 = {(0, 0)} := by
    ext ⟨m, k⟩; simp [mem_binaryCantorNodes_iff]
  simp [h0, binaryCantorWeight]

/-- Concrete non-vacuity witness on `ℝ`: for every level `n` and `k < 2 ^ n`, the binary Cantor
measure assigns mass `ENNReal.ofReal (2⁻¹ ^ n)` to `binaryCantorOpenSet (n, k)`. -/
theorem binaryCantor_cantorMeasure_openSet_eq {n k : ℕ} (hk : k < 2 ^ n) :
    cantorMeasure binaryCantorNodes binaryCantorOpenSet binaryCantorCompactSet binaryCantorWeight
        binaryCantorChildren binaryCantor_comp binaryCantor_disj binaryCantor_weight_pos
        binaryCantor_children_sub binaryCantor_nodes_succ binaryCantor_weight_sum
        binaryCantor_diam_tend (binaryCantorOpenSet (n, k)) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) :=
  cantorMeasure_openSet_eq binaryCantor_open binaryCantor_comp binaryCantor_disj
    binaryCantor_weight_pos binaryCantor_children_sub binaryCantor_nodes_succ
    binaryCantor_weight_sum binaryCantor_diam_tend (mem_binaryCantorNodes_iff.mpr ⟨rfl, hk⟩)

end BinaryCantorWitness

end Papers.arxiv_2310_01947
