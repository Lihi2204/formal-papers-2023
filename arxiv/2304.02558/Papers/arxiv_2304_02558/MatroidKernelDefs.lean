module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Sum
public import PaperLib.Combinatorics.Matroid.Kernel
public import Papers.arxiv_2304_02558.CopyOrder
public import Papers.arxiv_2304_02558.Defs
public import Papers.arxiv_2304_02558.MatroidPrelims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Two-Sided Matroid Instance Definitions, Extended Matroids, and Dominance Characterization

This module defines the $\textsc{Max-}c\gamma\textsc{-kernel}$ model of Section 4.2 of Gergely
Csáji, *"A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems"*
(`arXiv:2304.02558`, `main.tex:433-478`), constructs the extended parallel-copy matroids
$\mathcal{M}'_U, \mathcal{M}'_W$ and Fleiner-based approximation output, and proves the master
dominance and $U \leftrightarrow W$ duality theorems used in Claims 7–9 (`MatroidKernel.lean`).

## Main definitions

- `MaxCGKernelInstance`: bipartite multigraph instance with preference valuations, critical sets,
  thresholds $0 < \gamma_e^v < \delta_e^v$, and per-vertex matroids $\mathcal{M}_u, \mathcal{M}_w$.
- `MaxCGKernelInstance.matroidU`, `MaxCGKernelInstance.matroidW`,
  `MaxCGKernelInstance.IsCommonIndep`, `MaxCGKernelInstance.IsCriticalCommonIndep`: direct-sum
  matroids, common independent sets, and criticality (`main.tex:436-441`).
- `MaxCGKernelInstance.MatCGBlocks`, `MaxCGKernelInstance.IsMatCGStable`,
  `MaxCGKernelInstance.MatCGMinBlocks`, `MaxCGKernelInstance.IsMatCGMinStable`: matroid
  $c\gamma$-stability and $c\gamma$-min stability (`main.tex:443, 541`).
- `MaxCGKernelInstance.extMatU`, `MaxCGKernelInstance.extMatW`, `MaxCGKernelInstance.extMatUAt`,
  `MaxCGKernelInstance.extMatWAt`, `MaxCGKernelInstance.matKernelPreimage`,
  `MaxCGKernelInstance.matKernelApproxSet`, `MaxCGKernelInstance.matKernelOracleQueries`,
  `MaxCGKernelInstance.matKernelRejections`: extended matroids and Fleiner algorithm output.

## Main results

- `MaxCGKernelInstance.critCount_eq_sum_places`: equivalence of `critCount` with
  $\sum_{v \in C} |M(v) \cap E_c|$ (`main.tex:441`).
- `MaxCGKernelInstance.extMatUAt_isLaminar`, `MaxCGKernelInstance.extMatWAt_isLaminar`:
  extended per-vertex matroids remain laminar whenever the input vertex matroids are laminar.
- `MaxCGKernelInstance.matKernelOracleQueries_le`, `MaxCGKernelInstance.matKernelRejections_le`:
  `O((s + t)^2 |E|^2)` oracle-query and `O((s + t) |E|)` rejection bounds (`main.tex:483, 571`).
- `MaxCGKernelInstance.mem_extMatU_domSet_iff_of_notMem`,
  `MaxCGKernelInstance.mem_extMatW_domSet_iff_of_notMem`,
  `MaxCGKernelInstance.isMatroidKernel_image_swap`: fundamental-circuit dominance and duality
  lemmas powering Claims 7–9.
-/

public section

namespace Papers.arxiv_2304_02558

open Set Function
open scoped BigOperators

/-! ### 1. Two-Sided Matroid Instance, Criticality, and $c\gamma$-Stability (`main.tex:433-451`) -/

/-- An instance of $\textsc{Max-}c\gamma\textsc{-kernel}$ (`arXiv:2304.02558`, `main.tex:436-451`):
an underlying `MaxCGSMTIInstance` equipped with per-vertex matroids $\mathcal{M}_u$ on $E(u)$
and $\mathcal{M}_w$ on $E(w)$. -/
@[ext]
structure MaxCGKernelInstance (U W E : Type*) where
  /-- Underlying bipartite multigraph, valuations, critical sets, and thresholds. -/
  toSMTI : MaxCGSMTIInstance U W E
  /-- Matroid constraint $\mathcal{M}_u$ on edges incident to $u \in U$. -/
  matU : U → Matroid E
  /-- Matroid constraint $\mathcal{M}_w$ on edges incident to $w \in W$. -/
  matW : W → Matroid E
  /-- Ground set of $\mathcal{M}_u$ is $E(u)$. -/
  matU_ground : ∀ u : U, (matU u).E = toSMTI.graph.incU u
  /-- Ground set of $\mathcal{M}_w$ is $E(w)$. -/
  matW_ground : ∀ w : W, (matW w).E = toSMTI.graph.incW w

namespace MaxCGKernelInstance

variable {U W E : Type*}

/-- Swap sides $U \leftrightarrow W$ of a `MaxCGKernelInstance`. -/
abbrev swap (I : MaxCGKernelInstance U W E) : MaxCGKernelInstance W U E where
  toSMTI := I.toSMTI.swap
  matU := I.matW
  matW := I.matU
  matU_ground w := by
    rw [I.matW_ground w]
    ext e
    simp only [BipartiteMultigraph.mem_incW_iff, BipartiteMultigraph.mem_incU_iff,
      MaxCGSMTIInstance.swap_left]
  matW_ground u := by
    rw [I.matU_ground u]
    ext e
    simp only [BipartiteMultigraph.mem_incU_iff, BipartiteMultigraph.mem_incW_iff,
      MaxCGSMTIInstance.swap_right]

/-- Edges of `M` incident to $u \in U$ (`M(u)`). -/
noncomputable def incU (I : MaxCGKernelInstance U W E) (M : Finset E) (u : U) : Finset E := by
  classical
  exact M.filter (fun e ↦ I.toSMTI.graph.left e = u)

/-- Edges of `M` incident to $w \in W$ (`M(w)`). -/
noncomputable def incW (I : MaxCGKernelInstance U W E) (M : Finset E) (w : W) : Finset E := by
  classical
  exact M.filter (fun e ↦ I.toSMTI.graph.right e = w)

/-- Membership in `I.incU M u`. -/
theorem mem_incU_iff {I : MaxCGKernelInstance U W E} {M : Finset E} {u : U} {e : E} :
    e ∈ I.incU M u ↔ e ∈ M ∧ I.toSMTI.graph.left e = u := by
  classical
  simp only [incU, Finset.mem_filter]

/-- Membership in `I.incW M w`. -/
theorem mem_incW_iff {I : MaxCGKernelInstance U W E} {M : Finset E} {w : W} {e : E} :
    e ∈ I.incW M w ↔ e ∈ M ∧ I.toSMTI.graph.right e = w := by
  classical
  simp only [incW, Finset.mem_filter]

/-- Coercion of `I.incU M u` equals `(M : Set E) ∩ I.toSMTI.graph.incU u`. -/
theorem coe_incU (I : MaxCGKernelInstance U W E) (M : Finset E) (u : U) :
    (I.incU M u : Set E) = (M : Set E) ∩ I.toSMTI.graph.incU u := by
  ext e
  simp only [Finset.mem_coe, mem_incU_iff, Set.mem_inter_iff, BipartiteMultigraph.mem_incU_iff]

/-- Coercion of `I.incW M w` equals `(M : Set E) ∩ I.toSMTI.graph.incW w`. -/
theorem coe_incW (I : MaxCGKernelInstance U W E) (M : Finset E) (w : W) :
    (I.incW M w : Set E) = (M : Set E) ∩ I.toSMTI.graph.incW w := by
  ext e
  simp only [Finset.mem_coe, mem_incW_iff, Set.mem_inter_iff, BipartiteMultigraph.mem_incW_iff]

/-- `incU` on `I.swap` coincides with `incW` on `I`. -/
theorem swap_incU (I : MaxCGKernelInstance U W E) (M : Finset E) (w : W) :
    I.swap.incU M w = I.incW M w := by
  ext e
  simp only [mem_incU_iff, mem_incW_iff, swap, MaxCGSMTIInstance.swap_left]

/-- `incW` on `I.swap` coincides with `incU` on `I`. -/
theorem swap_incW (I : MaxCGKernelInstance U W E) (M : Finset E) (u : U) :
    I.swap.incW M u = I.incU M u := by
  ext e
  simp only [mem_incW_iff, mem_incU_iff, swap, MaxCGSMTIInstance.swap_right]

/-- Pairwise disjointness of the ground sets of `I.matU`. -/
private theorem pairwise_disjoint_matU (I : MaxCGKernelInstance U W E) :
    Pairwise (Disjoint on fun u : U ↦ (I.matU u).E) := fun u₁ u₂ hne ↦ by
  change Disjoint (I.matU u₁).E (I.matU u₂).E
  rw [I.matU_ground u₁, I.matU_ground u₂]
  exact I.toSMTI.graph.pairwise_disjoint_incU hne

/-- Pairwise disjointness of the ground sets of `I.matW`. -/
private theorem pairwise_disjoint_matW (I : MaxCGKernelInstance U W E) :
    Pairwise (Disjoint on fun w : W ↦ (I.matW w).E) := fun w₁ w₂ hne ↦ by
  change Disjoint (I.matW w₁).E (I.matW w₂).E
  rw [I.matW_ground w₁, I.matW_ground w₂]
  exact I.toSMTI.graph.pairwise_disjoint_incW hne

/-- Direct-sum matroid $\mathcal{M}_U = \bigoplus_{u \in U} \mathcal{M}_u$ on `E`
(`main.tex:436`). -/
def matroidU (I : MaxCGKernelInstance U W E) : Matroid E :=
  Matroid.disjointSigma I.matU I.pairwise_disjoint_matU

/-- Direct-sum matroid $\mathcal{M}_W = \bigoplus_{w \in W} \mathcal{M}_w$ on `E`
(`main.tex:436`). -/
def matroidW (I : MaxCGKernelInstance U W E) : Matroid E :=
  Matroid.disjointSigma I.matW I.pairwise_disjoint_matW

/-- Ground set of `I.matroidU` is `Set.univ`. -/
@[simp]
theorem matroidU_ground (I : MaxCGKernelInstance U W E) : I.matroidU.E = Set.univ := by
  rw [matroidU, Matroid.disjointSigma_ground_eq]
  simp_rw [I.matU_ground]
  exact I.toSMTI.graph.iUnion_incU

/-- Ground set of `I.matroidW` is `Set.univ`. -/
@[simp]
theorem matroidW_ground (I : MaxCGKernelInstance U W E) : I.matroidW.E = Set.univ := by
  rw [matroidW, Matroid.disjointSigma_ground_eq]
  simp_rw [I.matW_ground]
  exact I.toSMTI.graph.iUnion_incW

/-- Independence in `I.matroidU` is componentwise independence in every `I.matU u`. -/
theorem matroidU_indep_iff {I : MaxCGKernelInstance U W E} {M : Set E} :
    I.matroidU.Indep M ↔ ∀ u : U, (I.matU u).Indep (M ∩ I.toSMTI.graph.incU u) := by
  rw [matroidU, Matroid.disjointSigma_indep_iff]
  simp_rw [I.matU_ground]
  rw [I.toSMTI.graph.iUnion_incU]
  exact and_iff_left (Set.subset_univ M)

/-- Independence in `I.matroidW` is componentwise independence in every `I.matW w`. -/
theorem matroidW_indep_iff {I : MaxCGKernelInstance U W E} {M : Set E} :
    I.matroidW.Indep M ↔ ∀ w : W, (I.matW w).Indep (M ∩ I.toSMTI.graph.incW w) := by
  rw [matroidW, Matroid.disjointSigma_indep_iff]
  simp_rw [I.matW_ground]
  rw [I.toSMTI.graph.iUnion_incW]
  exact and_iff_left (Set.subset_univ M)

/-- Basis characterization in `I.matroidU` by componentwise bases. -/
theorem matroidU_isBasis_iff {I : MaxCGKernelInstance U W E} {B X : Set E} :
    I.matroidU.IsBasis B X ↔
      (∀ u : U, (I.matU u).IsBasis (B ∩ I.toSMTI.graph.incU u) (X ∩ I.toSMTI.graph.incU u)) ∧
      B ⊆ X := by
  rw [matroidU, Matroid.disjointSigma_isBasis_iff]
  simp_rw [I.matU_ground]
  rw [I.toSMTI.graph.iUnion_incU]
  exact and_congr_right fun _ ↦ and_iff_left (Set.subset_univ X)

/-- `I.swap.matroidU = I.matroidW`. -/
theorem swap_matroidU (I : MaxCGKernelInstance U W E) : I.swap.matroidU = I.matroidW := by
  refine Matroid.ext_indep (by simp) fun M _ ↦ ?_
  rw [matroidU_indep_iff, matroidW_indep_iff]
  refine forall_congr' fun w ↦ ?_
  have heq : I.swap.toSMTI.graph.incU w = I.toSMTI.graph.incW w := by
    ext e
    simp only [BipartiteMultigraph.mem_incU_iff, BipartiteMultigraph.mem_incW_iff,
      MaxCGSMTIInstance.swap_left]
  rw [heq]

/-- `I.swap.matroidW = I.matroidU`. -/
theorem swap_matroidW (I : MaxCGKernelInstance U W E) : I.swap.matroidW = I.matroidU := by
  refine Matroid.ext_indep (by simp) fun M _ ↦ ?_
  rw [matroidW_indep_iff, matroidU_indep_iff]
  refine forall_congr' fun u ↦ ?_
  have heq : I.swap.toSMTI.graph.incW u = I.toSMTI.graph.incU u := by
    ext e
    simp only [BipartiteMultigraph.mem_incW_iff, BipartiteMultigraph.mem_incU_iff,
      MaxCGSMTIInstance.swap_right]
  rw [heq]

/-- A common independent set (`main.tex:437`): independent in both $\mathcal{M}_U$ and
$\mathcal{M}_W$. -/
def IsCommonIndep (I : MaxCGKernelInstance U W E) (M : Finset E) : Prop :=
  I.matroidU.Indep (M : Set E) ∧ I.matroidW.Indep (M : Set E)

/-- Characterization of `IsCommonIndep`. -/
theorem isCommonIndep_iff {I : MaxCGKernelInstance U W E} {M : Finset E} :
    I.IsCommonIndep M ↔ I.matroidU.Indep (M : Set E) ∧ I.matroidW.Indep (M : Set E) :=
  Iff.rfl

/-- Componentwise characterization of `IsCommonIndep`. -/
theorem isCommonIndep_iff_forall {I : MaxCGKernelInstance U W E} {M : Finset E} :
    I.IsCommonIndep M ↔
      (∀ u : U, (I.matU u).Indep (I.incU M u : Set E)) ∧
      (∀ w : W, (I.matW w).Indep (I.incW M w : Set E)) := by
  rw [isCommonIndep_iff, matroidU_indep_iff, matroidW_indep_iff]
  simp_rw [← I.coe_incU, ← I.coe_incW]

/-- `IsCommonIndep` is invariant under `swap`. -/
theorem swap_isCommonIndep_iff {I : MaxCGKernelInstance U W E} {M : Finset E} :
    I.swap.IsCommonIndep M ↔ I.IsCommonIndep M := by
  rw [isCommonIndep_iff, isCommonIndep_iff, swap_matroidU, swap_matroidW, and_comm]

/-- Sum of ranks of critical agents in $U$: $s = \sum_{u \in U \cap C} r(u)$ (`main.tex:455`). -/
noncomputable def sumRankCritU [Fintype U] (I : MaxCGKernelInstance U W E) : ℕ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (· ∈ I.toSMTI.critU), (I.matU u).eRank.toNat

/-- Any $U$-independent finset `B` whose left endpoints all lie in `I.toSMTI.critU` has size at
most `I.sumRankCritU`. -/
theorem card_le_sumRankCritU [Fintype U] [Finite E] {I : MaxCGKernelInstance U W E}
    {B : Finset E} (hB_ind : I.matroidU.Indep (B : Set E))
    (hB_crit : ∀ e ∈ B, I.toSMTI.graph.left e ∈ I.toSMTI.critU) :
    B.card ≤ I.sumRankCritU := by
  classical
  have hcard_fib : B.card =
      ∑ u ∈ Finset.univ.filter (· ∈ I.toSMTI.critU),
        (B.filter (fun f ↦ I.toSMTI.graph.left f = u)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := I.toSMTI.graph.left) (f := fun _ ↦ (1 : ℕ))
      (t := Finset.univ.filter (· ∈ I.toSMTI.critU))
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_crit f hf⟩)]
    refine Finset.sum_congr rfl fun u _ ↦ (Finset.card_eq_sum_ones _).symm
  rw [hcard_fib, sumRankCritU]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  let Bu := B.filter (fun f ↦ I.toSMTI.graph.left f = u)
  have hBu_sub : (Bu : Set E) ⊆ (B : Set E) ∩ I.toSMTI.graph.incU u := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfB, hfu⟩
    exact ⟨hfB, BipartiteMultigraph.mem_incU_iff.mpr hfu⟩
  have hBu_ind : (I.matU u).Indep (Bu : Set E) := (matroidU_indep_iff.mp hB_ind u).subset hBu_sub
  have henc : (Bu : Set E).encard ≤ (I.matU u).eRank := hBu_ind.encard_le_eRank
  have hfinE : (I.matU u).E.Finite := Set.toFinite _
  have htop : (I.matU u).eRank ≠ ⊤ :=
    ne_top_of_le_ne_top hfinE.encard_lt_top.ne (I.matU u).eRank_le_encard_ground
  have hnc : (Bu : Set E).ncard ≤ (I.matU u).eRank.toNat := by
    rw [Set.ncard_def]; exact ENat.toNat_le_toNat henc htop
  simpa [Set.ncard_coe_finset] using hnc

/-- Sum of ranks of critical agents in $W$: $t = \sum_{w \in W \cap C} r(w)$ (`main.tex:455`). -/
noncomputable def sumRankCritW [Fintype W] (I : MaxCGKernelInstance U W E) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (· ∈ I.toSMTI.critW), (I.matW w).eRank.toNat

/-- `sumRankCritU` on `I.swap` equals `sumRankCritW I`. -/
theorem sumRankCritU_swap [Fintype W] (I : MaxCGKernelInstance U W E) :
    I.swap.sumRankCritU = I.sumRankCritW := by
  classical
  simp only [sumRankCritU, sumRankCritW]
  congr 1

/-- `sumRankCritW` on `I.swap` equals `sumRankCritU I`. -/
theorem sumRankCritW_swap [Fintype U] (I : MaxCGKernelInstance U W E) :
    I.swap.sumRankCritW = I.sumRankCritU := by
  classical
  simp only [sumRankCritU, sumRankCritW]
  congr 1

/-- Decomposition of `critCount K` into $U$-side and $W$-side critical-edge counts. -/
theorem critCount_eq_card_critU_add_critW (I : MaxCGKernelInstance U W E) (K : Finset E) :
    I.toSMTI.critCount K =
      (by classical
        exact ((K.filter (· ∈ I.toSMTI.critEdge)).filter
            (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card +
          ((K.filter (· ∈ I.toSMTI.critEdge)).filter
            (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card) := by
  classical
  have hcard1 : ((K.filter (· ∈ I.toSMTI.critEdge)).filter
      (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card =
      ∑ e ∈ K,
        if e ∈ I.toSMTI.critEdge ∧ I.toSMTI.graph.left e ∈ I.toSMTI.critU then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext e; simp [Finset.mem_filter, and_assoc]
  have hcard2 : ((K.filter (· ∈ I.toSMTI.critEdge)).filter
      (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card =
      ∑ e ∈ K,
        if e ∈ I.toSMTI.critEdge ∧ I.toSMTI.graph.right e ∈ I.toSMTI.critW then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext e; simp [Finset.mem_filter, and_assoc]
  have hmain : I.toSMTI.critCount K =
      ((K.filter (· ∈ I.toSMTI.critEdge)).filter
          (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card +
        ((K.filter (· ∈ I.toSMTI.critEdge)).filter
          (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card := by
    rw [MaxCGSMTIInstance.critCount_eq_sum, hcard1, hcard2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MaxCGSMTIInstance.critWeight_eq_ite]
    by_cases hc : e ∈ I.toSMTI.critEdge <;>
      by_cases hu : I.toSMTI.graph.left e ∈ I.toSMTI.critU <;>
      by_cases hw : I.toSMTI.graph.right e ∈ I.toSMTI.critW <;>
      simp [hc, hu, hw]
  convert hmain using 1

/-- Exact identity relating `I.toSMTI.critCount M` to the sum of covered critical places
$\sum_{u \in U \cap C} |M(u) \cap E_c| + \sum_{w \in W \cap C} |M(w) \cap E_c|$
(`main.tex:441`). -/
theorem critCount_eq_sum_places [Fintype U] [Fintype W] (I : MaxCGKernelInstance U W E)
    (M : Finset E) :
    I.toSMTI.critCount M =
      (by classical
        exact (∑ u ∈ Finset.univ.filter (· ∈ I.toSMTI.critU),
            (I.incU (M.filter (· ∈ I.toSMTI.critEdge)) u).card) +
          (∑ w ∈ Finset.univ.filter (· ∈ I.toSMTI.critW),
            (I.incW (M.filter (· ∈ I.toSMTI.critEdge)) w).card)) := by
  classical
  let Mc := M.filter (· ∈ I.toSMTI.critEdge)
  have hU : ∑ u ∈ Finset.univ.filter (· ∈ I.toSMTI.critU), (I.incU Mc u).card =
      (Mc.filter (fun e ↦ I.toSMTI.graph.left e ∈ I.toSMTI.critU)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := I.toSMTI.graph.left) (f := fun _ ↦ (1 : ℕ))
      (t := Finset.univ.filter (· ∈ I.toSMTI.critU))
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    congr 1; ext e
    simp only [mem_incU_iff, Finset.mem_filter]
    exact ⟨fun ⟨heMc, hlu⟩ ↦ ⟨⟨heMc, hlu.symm ▸ (Finset.mem_filter.mp hu).2⟩, hlu⟩,
      fun ⟨⟨heMc, _⟩, hlu⟩ ↦ ⟨heMc, hlu⟩⟩
  have hW : ∑ w ∈ Finset.univ.filter (· ∈ I.toSMTI.critW), (I.incW Mc w).card =
      (Mc.filter (fun e ↦ I.toSMTI.graph.right e ∈ I.toSMTI.critW)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := I.toSMTI.graph.right) (f := fun _ ↦ (1 : ℕ))
      (t := Finset.univ.filter (· ∈ I.toSMTI.critW))
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    congr 1; ext e
    simp only [mem_incW_iff, Finset.mem_filter]
    exact ⟨fun ⟨heMc, hrw⟩ ↦ ⟨⟨heMc, hrw.symm ▸ (Finset.mem_filter.mp hw).2⟩, hrw⟩,
      fun ⟨⟨heMc, _⟩, hrw⟩ ↦ ⟨heMc, hrw⟩⟩
  have hmain : I.toSMTI.critCount M =
      (∑ u ∈ Finset.univ.filter (· ∈ I.toSMTI.critU), (I.incU Mc u).card) +
        (∑ w ∈ Finset.univ.filter (· ∈ I.toSMTI.critW), (I.incW Mc w).card) := by
    rw [hU, hW]
    convert I.critCount_eq_card_critU_add_critW M using 1
  convert hmain using 1

/-- A common independent set `M` is *critical* (`main.tex:441`) if it maximizes
`I.toSMTI.critCount` among all common independent sets. -/
def IsCriticalCommonIndep (I : MaxCGKernelInstance U W E) (M : Finset E) : Prop :=
  I.IsCommonIndep M ∧
    ∀ N : Finset E, I.IsCommonIndep N → I.toSMTI.critCount N ≤ I.toSMTI.critCount M

/-- Characterization of `IsCriticalCommonIndep`. -/
theorem isCriticalCommonIndep_iff {I : MaxCGKernelInstance U W E} {M : Finset E} :
    I.IsCriticalCommonIndep M ↔
      I.IsCommonIndep M ∧
        ∀ N : Finset E, I.IsCommonIndep N → I.toSMTI.critCount N ≤ I.toSMTI.critCount M :=
  Iff.rfl

/-- Optional deletion from a finset (`M \ {x}` if `some x`, `M` if `none`). -/
noncomputable def optErase (M : Finset E) : Option E → Finset E
  | none => M
  | some x => by classical exact M.erase x

/-- `optErase M none = M`. -/
@[simp]
theorem optErase_none (M : Finset E) : optErase M none = M := by rfl

/-- `optErase M (some x) = M.erase x` for any `DecidableEq E`. -/
theorem optErase_some [DecidableEq E] (M : Finset E) (x : E) :
    optErase M (some x) = M.erase x := by
  classical
  ext y; simp [optErase, Finset.mem_erase]

/-- Matroid swap set $M \setminus \{f, g\} \cup \{e\}$ (`main.tex:443`). -/
noncomputable def matSwap (M : Finset E) (e : E) (f g : Option E) : Finset E := by
  classical
  exact insert e (optErase (optErase M f) g)

/-- Membership characterization of `matSwap M e f g`. -/
theorem mem_matSwap_iff {M : Finset E} {e x : E} {f g : Option E} :
    x ∈ matSwap M e f g ↔ x = e ∨ (x ∈ M ∧ f ≠ some x ∧ g ≠ some x) := by
  classical
  simp only [matSwap, Finset.mem_insert]
  refine or_congr_right ?_
  cases f <;> cases g <;> simp [optErase_some, Finset.mem_erase] <;> tauto

/-- Valuation of an optional replaced edge $f \in M(u) \cup \{\emptyset\}$ at $u \in U$. -/
@[expose]
def optValU (I : MaxCGSMTIInstance U W E) (u : U) : Option E → ℝ
  | none => I.unmatchedU u
  | some f => I.prefU f

/-- Valuation of an optional replaced edge $g \in M(w) \cup \{\emptyset\}$ at $w \in W$. -/
@[expose]
def optValW (I : MaxCGSMTIInstance U W E) (w : W) : Option E → ℝ
  | none => I.unmatchedW w
  | some g => I.prefW g

/-- Matroid $c\gamma$-blocking (`arXiv:2304.02558`, `main.tex:443`, with the standing
$e \notin M$ convention from `main.tex:143`): there exist $f \in M(u) \cup \{\emptyset\}$ and
$g \in M(w) \cup \{\emptyset\}$ such that $M \setminus \{f, g\} \cup \{e\}$ is critical,
$M - f + e \in \mathcal{I}_U$, $M - g + e \in \mathcal{I}_W$, and the $(\gamma, \delta)$ or
$(\delta, \gamma)$ improvement holds. -/
def MatCGBlocks (I : MaxCGKernelInstance U W E) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧ ∃ f g : Option E,
    (∀ x, f = some x → x ∈ M ∧ I.toSMTI.graph.left x = I.toSMTI.graph.left e) ∧
    (∀ y, g = some y → y ∈ M ∧ I.toSMTI.graph.right y = I.toSMTI.graph.right e) ∧
    I.IsCriticalCommonIndep (matSwap M e f g) ∧
    I.matroidU.Indep (insert e (optErase M f : Set E)) ∧
    I.matroidW.Indep (insert e (optErase M g : Set E)) ∧
    ((I.toSMTI.gammaU e ≤ I.toSMTI.prefU e - optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
        I.toSMTI.deltaW e ≤ I.toSMTI.prefW e - optValW I.toSMTI (I.toSMTI.graph.right e) g) ∨
      (I.toSMTI.deltaU e ≤ I.toSMTI.prefU e - optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
        I.toSMTI.gammaW e ≤ I.toSMTI.prefW e - optValW I.toSMTI (I.toSMTI.graph.right e) g))

/-- Characterization of `MatCGBlocks`. -/
theorem matCGBlocks_iff {I : MaxCGKernelInstance U W E} {M : Finset E} {e : E} :
    I.MatCGBlocks M e ↔
      e ∉ M ∧ ∃ f g : Option E,
        (∀ x, f = some x → x ∈ M ∧ I.toSMTI.graph.left x = I.toSMTI.graph.left e) ∧
        (∀ y, g = some y → y ∈ M ∧ I.toSMTI.graph.right y = I.toSMTI.graph.right e) ∧
        I.IsCriticalCommonIndep (matSwap M e f g) ∧
        I.matroidU.Indep (insert e (optErase M f : Set E)) ∧
        I.matroidW.Indep (insert e (optErase M g : Set E)) ∧
        ((I.toSMTI.gammaU e ≤ I.toSMTI.prefU e - optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
            I.toSMTI.deltaW e ≤ I.toSMTI.prefW e - optValW I.toSMTI (I.toSMTI.graph.right e) g) ∨
          (I.toSMTI.deltaU e ≤ I.toSMTI.prefU e - optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
            I.toSMTI.gammaW e ≤ I.toSMTI.prefW e - optValW I.toSMTI (I.toSMTI.graph.right e) g)) :=
  Iff.rfl

/-- Matroid $c\gamma$-stability (`arXiv:2304.02558`, `main.tex:443`): `M` is a critical common
independent set with no $c\gamma$-blocking edge. -/
def IsMatCGStable (I : MaxCGKernelInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalCommonIndep M ∧ ∀ e : E, ¬ I.MatCGBlocks M e

/-- Characterization of `IsMatCGStable`. -/
theorem isMatCGStable_iff {I : MaxCGKernelInstance U W E} {M : Finset E} :
    I.IsMatCGStable M ↔ I.IsCriticalCommonIndep M ∧ ∀ e : E, ¬ I.MatCGBlocks M e :=
  Iff.rfl

/-- Matroid $c\gamma$-min blocking (stronger blocking condition using $\gamma_e^u, \gamma_e^w$,
used in Claim 9's `\cminstab` wording, `main.tex:541`). -/
def MatCGMinBlocks (I : MaxCGKernelInstance U W E) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧ ∃ f g : Option E,
    (∀ x, f = some x → x ∈ M ∧ I.toSMTI.graph.left x = I.toSMTI.graph.left e) ∧
    (∀ y, g = some y → y ∈ M ∧ I.toSMTI.graph.right y = I.toSMTI.graph.right e) ∧
    I.IsCriticalCommonIndep (matSwap M e f g) ∧
    I.matroidU.Indep (insert e (optErase M f : Set E)) ∧
    I.matroidW.Indep (insert e (optErase M g : Set E)) ∧
    I.toSMTI.gammaU e ≤ I.toSMTI.prefU e - optValU I.toSMTI (I.toSMTI.graph.left e) f ∧
    I.toSMTI.gammaW e ≤ I.toSMTI.prefW e - optValW I.toSMTI (I.toSMTI.graph.right e) g

/-- Matroid $c\gamma$-min stability (`main.tex:541`). -/
def IsMatCGMinStable (I : MaxCGKernelInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalCommonIndep M ∧ ∀ e : E, ¬ I.MatCGMinBlocks M e

/-- Every $c\gamma$-min stable common independent set is $c\gamma$-stable (since
$\gamma_e^v < \delta_e^v$). -/
theorem IsMatCGMinStable.isMatCGStable {I : MaxCGKernelInstance U W E} {M : Finset E}
    (h : I.IsMatCGMinStable M) : I.IsMatCGStable M := by
  refine ⟨h.1, fun e hb ↦ h.2 e ?_⟩
  rcases I.matCGBlocks_iff.mp hb with ⟨heM, f, g, hf, hg, hcrit, hU, hW, hineq⟩
  refine ⟨heM, f, g, hf, hg, hcrit, hU, hW, ?_⟩
  have hgu := I.toSMTI.gammaU_lt_deltaU e
  have hgw := I.toSMTI.gammaW_lt_deltaW e
  rcases hineq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, by linarith⟩
  · exact ⟨by linarith, h2⟩

/-! ### 2. Extended Parallel-Copy Matroids and Fleiner Kernel (`main.tex:455-478`) -/

/-- Per-vertex extended matroid $\mathcal{M}'_u$ on `ExtEdgeGen I.toSMTI s t` (`main.tex:476`). -/
def extMatUAt (I : MaxCGKernelInstance U W E) (s t : ℕ) (u : U) :
    Matroid (ExtEdgeGen I.toSMTI s t) :=
  (I.matU u).comapOn ((ExtEdgeGen.graph I.toSMTI s t).incU u) ExtEdgeGen.edge

/-- Per-vertex extended matroid $\mathcal{M}'_w$ on `ExtEdgeGen I.toSMTI s t` (`main.tex:476`). -/
def extMatWAt (I : MaxCGKernelInstance U W E) (s t : ℕ) (w : W) :
    Matroid (ExtEdgeGen I.toSMTI s t) :=
  (I.matW w).comapOn ((ExtEdgeGen.graph I.toSMTI s t).incW w) ExtEdgeGen.edge

/-- Extended $U$-side direct-sum matroid $\mathcal{M}'_U$ on `ExtEdgeGen I.toSMTI s t`
(`main.tex:476-477`). -/
def extMatU (I : MaxCGKernelInstance U W E) (s t : ℕ) : Matroid (ExtEdgeGen I.toSMTI s t) :=
  I.matroidU.comapOn Set.univ ExtEdgeGen.edge

/-- Extended $W$-side direct-sum matroid $\mathcal{M}'_W$ on `ExtEdgeGen I.toSMTI s t`
(`main.tex:476-477`). -/
def extMatW (I : MaxCGKernelInstance U W E) (s t : ℕ) : Matroid (ExtEdgeGen I.toSMTI s t) :=
  I.matroidW.comapOn Set.univ ExtEdgeGen.edge

/-- Ground set of `I.extMatU s t` is `Set.univ`. -/
@[simp]
theorem extMatU_ground (I : MaxCGKernelInstance U W E) (s t : ℕ) :
    (I.extMatU s t).E = Set.univ :=
  Matroid.comapOn_ground_eq

/-- Ground set of `I.extMatW s t` is `Set.univ`. -/
@[simp]
theorem extMatW_ground (I : MaxCGKernelInstance U W E) (s t : ℕ) :
    (I.extMatW s t).E = Set.univ :=
  Matroid.comapOn_ground_eq

/-- Independence in `extMatU`: at most one copy of each edge and projection independent in
`I.matroidU` (`main.tex:476-477`). -/
theorem extMatU_indep_iff {I : MaxCGKernelInstance U W E} {s t : ℕ}
    {M' : Set (ExtEdgeGen I.toSMTI s t)} :
    (I.extMatU s t).Indep M' ↔
      I.matroidU.Indep (ExtEdgeGen.edge '' M') ∧ Set.InjOn ExtEdgeGen.edge M' := by
  rw [extMatU, Matroid.comapOn_indep_iff]
  exact and_congr_right fun _ ↦ and_iff_left (Set.subset_univ _)

/-- Independence in `extMatW`: at most one copy of each edge and projection independent in
`I.matroidW` (`main.tex:476-477`). -/
theorem extMatW_indep_iff {I : MaxCGKernelInstance U W E} {s t : ℕ}
    {M' : Set (ExtEdgeGen I.toSMTI s t)} :
    (I.extMatW s t).Indep M' ↔
      I.matroidW.Indep (ExtEdgeGen.edge '' M') ∧ Set.InjOn ExtEdgeGen.edge M' := by
  rw [extMatW, Matroid.comapOn_indep_iff]
  exact and_congr_right fun _ ↦ and_iff_left (Set.subset_univ _)

/-- Pairwise disjointness of the ground sets of `I.extMatUAt s t`. -/
theorem pairwise_disjoint_extMatUAt (I : MaxCGKernelInstance U W E) (s t : ℕ) :
    Pairwise (Disjoint on fun u : U ↦ (I.extMatUAt s t u).E) := fun u₁ u₂ hne ↦ by
  change Disjoint (I.extMatUAt s t u₁).E (I.extMatUAt s t u₂).E
  simp only [extMatUAt, Matroid.comapOn_ground_eq]
  exact (ExtEdgeGen.graph I.toSMTI s t).pairwise_disjoint_incU hne

/-- `extMatU` equals the direct sum of the per-vertex extended matroids `extMatUAt u`. -/
theorem extMatU_eq_disjointSigma (I : MaxCGKernelInstance U W E) (s t : ℕ) :
    I.extMatU s t =
      Matroid.disjointSigma (I.extMatUAt s t) (I.pairwise_disjoint_extMatUAt s t) := by
  refine Matroid.ext_indep ?_ fun M' _ ↦ ?_
  · rw [extMatU_ground, Matroid.disjointSigma_ground_eq]
    simp only [extMatUAt, Matroid.comapOn_ground_eq]
    exact (ExtEdgeGen.graph I.toSMTI s t).iUnion_incU.symm
  · rw [extMatU_indep_iff, Matroid.disjointSigma_indep_iff, matroidU_indep_iff]
    simp only [extMatUAt, Matroid.comapOn_ground_eq, Matroid.comapOn_indep_iff]
    rw [(ExtEdgeGen.graph I.toSMTI s t).iUnion_incU]
    have himg : ∀ u : U,
        ExtEdgeGen.edge '' (M' ∩ (ExtEdgeGen.graph I.toSMTI s t).incU u) =
          (ExtEdgeGen.edge '' M') ∩ I.toSMTI.graph.incU u := by
      intro u; ext e
      simp only [Set.mem_image, Set.mem_inter_iff, BipartiteMultigraph.mem_incU_iff,
        ExtEdgeGen.graph_left]
      exact ⟨fun ⟨x, ⟨hxM, hxu⟩, hxe⟩ ↦ ⟨⟨x, hxM, hxe⟩, hxe ▸ hxu⟩,
        fun ⟨⟨x, hxM, hxe⟩, heu⟩ ↦ ⟨x, ⟨hxM, hxe.symm ▸ heu⟩, hxe⟩⟩
    constructor
    · rintro ⟨hind, hinj⟩
      refine ⟨fun u ↦ ⟨?_, hinj.mono Set.inter_subset_left, Set.inter_subset_right⟩,
        Set.subset_univ _⟩
      rw [himg u]; exact hind u
    · rintro ⟨hall, _⟩
      refine ⟨fun u ↦ by rw [← himg u]; exact (hall u).1, fun a ha b hb hab ↦ ?_⟩
      let u := I.toSMTI.graph.left a.edge
      have hau : a ∈ M' ∩ (ExtEdgeGen.graph I.toSMTI s t).incU u :=
        ⟨ha, by simp [BipartiteMultigraph.mem_incU_iff, u]⟩
      have hbu : b ∈ M' ∩ (ExtEdgeGen.graph I.toSMTI s t).incU u :=
        ⟨hb, by simp [BipartiteMultigraph.mem_incU_iff, u, hab]⟩
      exact (hall u).2.1 hau hbu hab

/-- If `I.matU u` is laminar, then the extended per-vertex matroid `I.extMatUAt s t u` is also
laminar (`arXiv:2304.02558`, `main.tex:571`). -/
theorem extMatUAt_isLaminar [Finite E] [DecidableEq E]
    (I : MaxCGKernelInstance U W E) (s t : ℕ) (u : U) (hlam : IsLaminarMatroid (I.matU u)) :
    IsLaminarMatroid (I.extMatUAt s t u) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let E' : Finset (ExtEdgeGen I.toSMTI s t) :=
    Finset.univ.filter fun e' ↦ I.toSMTI.graph.left e'.edge = u
  have hE' : (E' : Set (ExtEdgeGen I.toSMTI s t)) = (ExtEdgeGen.graph I.toSMTI s t).incU u := by
    ext e'
    simp only [Finset.mem_coe, E', Finset.mem_filter, Finset.mem_univ, true_and,
      BipartiteMultigraph.mem_incU_iff, ExtEdgeGen.graph_left]
  rw [extMatUAt, ← hE']
  refine comapOn_isLaminarMatroid hlam E' ExtEdgeGen.edge fun e' he' ↦ ?_
  rw [I.matU_ground u, BipartiteMultigraph.mem_incU_iff]
  exact (Finset.mem_filter.mp he').2

/-- If `I.matW w` is laminar, then the extended per-vertex matroid `I.extMatWAt s t w` is also
laminar (`arXiv:2304.02558`, `main.tex:571`). -/
theorem extMatWAt_isLaminar [Finite E] [DecidableEq E]
    (I : MaxCGKernelInstance U W E) (s t : ℕ) (w : W) (hlam : IsLaminarMatroid (I.matW w)) :
    IsLaminarMatroid (I.extMatWAt s t w) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let E' : Finset (ExtEdgeGen I.toSMTI s t) :=
    Finset.univ.filter fun e' ↦ I.toSMTI.graph.right e'.edge = w
  have hE' : (E' : Set (ExtEdgeGen I.toSMTI s t)) = (ExtEdgeGen.graph I.toSMTI s t).incW w := by
    ext e'
    simp only [Finset.mem_coe, E', Finset.mem_filter, Finset.mem_univ, true_and,
      BipartiteMultigraph.mem_incW_iff, ExtEdgeGen.graph_right]
  rw [extMatWAt, ← hE']
  refine comapOn_isLaminarMatroid hlam E' ExtEdgeGen.edge fun e' he' ↦ ?_
  rw [I.matW_ground w, BipartiteMultigraph.mem_incW_iff]
  exact (Finset.mem_filter.mp he').2

/-- Strict total order proof for `genBetterU` on `ExtEdgeGen I s t`. -/
theorem genBetterU_isStrictTotalOrder [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    IsStrictTotalOrder (ExtEdgeGen I s t) (genBetterU I s t) :=
  { irrefl := genBetterU_irrefl I s t
    trans := fun _ _ _ ↦ genBetterU_trans
    trichotomous := fun a b h1 h2 ↦ by
      by_contra hne
      exact (genBetterU_total hne).elim h1 h2 }

/-- Strict total order proof for `genBetterW` on `ExtEdgeGen I s t`. -/
theorem genBetterW_isStrictTotalOrder [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) :
    IsStrictTotalOrder (ExtEdgeGen I s t) (genBetterW I s t) :=
  { irrefl := genBetterW_irrefl I s t
    trans := fun _ _ _ ↦ genBetterW_trans
    trichotomous := fun a b h1 h2 ↦ by
      by_contra hne
      exact (genBetterW_total hne).elim h1 h2 }

/-- Preimage matroid kernel $M'$ produced by iterative Fleiner's algorithm on
`(I.extMatU s t, I.extMatW s t)` with $s = \sum_{u \in U \cap C} r(u)$ and
$t = \sum_{w \in W \cap C} r(w)$ (`main.tex:463`). -/
noncomputable def matKernelPreimage [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    Finset (ExtEdgeGen I.toSMTI I.sumRankCritU I.sumRankCritW) := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  exact fleinerKernel (I.extMatU I.sumRankCritU I.sumRankCritW)
    (I.extMatW I.sumRankCritU I.sumRankCritW)
    (genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
    (genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW) Finset.univ

/-- Projection of a finite set of extended edges to original edges. -/
noncomputable def projEdges {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    (M' : Finset (ExtEdgeGen I s t)) : Finset E := by
  classical
  exact M'.image ExtEdgeGen.edge

/-- Membership in `projEdges M'`. -/
theorem mem_projEdges_iff {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I s t)} {e : E} :
    e ∈ projEdges M' ↔ ∃ e' ∈ M', e'.edge = e := by
  classical
  simp only [projEdges, Finset.mem_image]

/-- Coercion of `projEdges M'` equals `ExtEdgeGen.edge '' M'`. -/
theorem coe_projEdges {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    (M' : Finset (ExtEdgeGen I s t)) :
    (projEdges M' : Set E) = ExtEdgeGen.edge '' (M' : Set (ExtEdgeGen I s t)) := by
  classical
  simp only [projEdges, Finset.coe_image]

/-- Swapping extended edges in `M'` does not change `projEdges`. -/
theorem projEdges_image_swap {I : MaxCGSMTIInstance U W E} {s t : ℕ}
    (M' : Finset (ExtEdgeGen I s t)) :
    projEdges (by classical exact M'.image ExtEdgeGen.swap : Finset (ExtEdgeGen I.swap t s)) =
      projEdges M' := by
  classical
  ext e
  simp only [mem_projEdges_iff, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x.swap, ⟨x, hx, rfl⟩, h⟩⟩

/-- Projected output common independent set $M$ in $I$ (`main.tex:465`). -/
noncomputable def matKernelApproxSet [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) : Finset E :=
  projEdges I.matKernelPreimage

/-- `matKernelApproxSet I` equals `projEdges I.matKernelPreimage`. -/
theorem matKernelApproxSet_eq_projEdges [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.matKernelApproxSet = projEdges I.matKernelPreimage := by
  rfl

/-- Total independence-oracle queries executed by `matKernelPreimage I`. -/
noncomputable def matKernelOracleQueries [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) : ℕ := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  exact fleinerOracleQueries (I.extMatU I.sumRankCritU I.sumRankCritW)
    (I.extMatW I.sumRankCritU I.sumRankCritW)
    (genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
    (genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW) Finset.univ

/-- Total permanent rejections executed by `matKernelPreimage I`. -/
noncomputable def matKernelRejections [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) : ℕ := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  exact fleinerRejections (I.extMatU I.sumRankCritU I.sumRankCritW)
    (I.extMatW I.sumRankCritU I.sumRankCritW)
    (genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
    (genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW) Finset.univ

/-- `matKernelPreimage I` is a matroid kernel of `(extMatU, extMatW)`. -/
theorem matKernelPreimage_isMatroidKernel [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    Matroid.IsMatroidKernel (I.extMatU I.sumRankCritU I.sumRankCritW)
      (I.extMatW I.sumRankCritU I.sumRankCritW)
      (genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
      (genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW)
      (I.matKernelPreimage : Set _) := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  exact fleinerKernel_isMatroidKernel (by simp) (by simp)

/-- `matKernelApproxSet I` is a common independent set of `I`. -/
theorem matKernelApproxSet_isCommonIndep [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.IsCommonIndep I.matKernelApproxSet := by
  have hker := Matroid.isMatroidKernel_iff.mp I.matKernelPreimage_isMatroidKernel
  have hU := (extMatU_indep_iff.mp hker.2.1).1
  have hW := (extMatW_indep_iff.mp hker.2.2.1).1
  rw [isCommonIndep_iff, matKernelApproxSet, coe_projEdges]
  exact ⟨hU, hW⟩

/-- Oracle-query bound for `matKernelApproxSet`:
`O((s + t)^2 |E|^2)` (`arXiv:2304.02558`, `main.tex:483, 571`). -/
theorem matKernelOracleQueries_le [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.matKernelOracleQueries ≤
      2 * ((I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E) *
        ((I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E + 1) := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  have hq : I.matKernelOracleQueries ≤
      2 * Fintype.card (ExtEdgeGen I.toSMTI I.sumRankCritU I.sumRankCritW) *
        (Fintype.card (ExtEdgeGen I.toSMTI I.sumRankCritU I.sumRankCritW) + 1) := by
    simpa [matKernelOracleQueries] using
      fleinerOracleQueries_le (M₁ := I.extMatU I.sumRankCritU I.sumRankCritW)
        (M₂ := I.extMatW I.sumRankCritU I.sumRankCritW)
        (lt₁ := genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
        (lt₂ := genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW)
        (E := Finset.univ) (by simp) (by simp)
  have hcard := ExtEdgeGen.card_le I.toSMTI I.sumRankCritU I.sumRankCritW
  exact hq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard) (Nat.add_le_add_right hcard 1))

/-- Linear rejection bound for `matKernelApproxSet`:
at most `(s + t + 20) * |E|` permanent rejections (`arXiv:2304.02558`, `main.tex:483, 571`). -/
theorem matKernelRejections_le [Fintype U] [Fintype W] [Fintype E]
    (I : MaxCGKernelInstance U W E) :
    I.matKernelRejections ≤ (I.sumRankCritU + I.sumRankCritW + 20) * Fintype.card E := by
  classical
  let _ := genBetterU_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  let _ := genBetterW_isStrictTotalOrder I.toSMTI I.sumRankCritU I.sumRankCritW
  have hr : I.matKernelRejections ≤
      Fintype.card (ExtEdgeGen I.toSMTI I.sumRankCritU I.sumRankCritW) := by
    simpa [matKernelRejections] using
      fleinerRejections_le_card (M₁ := I.extMatU I.sumRankCritU I.sumRankCritW)
        (M₂ := I.extMatW I.sumRankCritU I.sumRankCritW)
        (lt₁ := genBetterU I.toSMTI I.sumRankCritU I.sumRankCritW)
        (lt₂ := genBetterW I.toSMTI I.sumRankCritU I.sumRankCritW)
        (E := Finset.univ) (by simp) (by simp)
  exact hr.trans (ExtEdgeGen.card_le I.toSMTI I.sumRankCritU I.sumRankCritW)

/-! ### 3. Master Dominance, Swap Duality, and Arithmetic Helpers -/

/-- Master dominance characterization on the $U$-side for `e'.edge ∉ projEdges M'`:
`e' ∈ (I.extMatU s t).domSet (genBetterU ...) M'` holds iff `M(u) + e ∉ I_u` and every `f' ∈ M'`
whose underlying edge lies in `(I.matU u).fundCircuit e M(u)` satisfies `genBetterU f' e'`. -/
theorem mem_extMatU_domSet_iff_of_notMem [Fintype E]
    {I : MaxCGKernelInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I.toSMTI s t)}
    (hM'U : (I.extMatU s t).Indep (M' : Set _))
    {e' : ExtEdgeGen I.toSMTI s t}
    (heNotM : e'.edge ∉ projEdges M') :
    e' ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ↔
      ¬ (I.matU (I.toSMTI.graph.left e'.edge)).Indep
          (insert e'.edge (I.incU (projEdges M') (I.toSMTI.graph.left e'.edge) : Set E)) ∧
      ∀ f' ∈ M',
        f'.edge ∈ (I.matU (I.toSMTI.graph.left e'.edge)).fundCircuit e'.edge
          (I.incU (projEdges M') (I.toSMTI.graph.left e'.edge) : Set E) →
        genBetterU I.toSMTI s t f' e' := by
  classical
  set M : Finset E := projEdges M'
  set u : U := I.toSMTI.graph.left e'.edge
  set Mu : Finset E := I.incU M u
  obtain ⟨hMU, hinj⟩ := extMatU_indep_iff.mp hM'U
  have hMu_ind : (I.matU u).Indep (Mu : Set E) := by
    rw [I.coe_incU, show (M : Set E) = ExtEdgeGen.edge '' (M' : Set (ExtEdgeGen I.toSMTI s t))
      from coe_projEdges M']
    exact matroidU_indep_iff.mp hMU u
  have he_notM' : e' ∉ M' := fun h ↦ heNotM (mem_projEdges_iff.mpr ⟨e', h, rfl⟩)
  have he_notMu : e'.edge ∉ (Mu : Set E) := fun h ↦ heNotM (I.mem_incU_iff.mp h).1
  have he_E : e'.edge ∈ (I.matU u).E := by
    rw [I.matU_ground u, BipartiteMultigraph.mem_incU_iff]
  let S : Set (ExtEdgeGen I.toSMTI s t) := {f' ∈ (M' : Set _) | genBetterU I.toSMTI s t f' e'}
  have hS_ind : (I.extMatU s t).Indep S := hM'U.subset (fun _ hf ↦ hf.1)
  have he_notS : e' ∉ S := fun h ↦ he_notM' h.1
  let Klt : Set E := (ExtEdgeGen.edge '' S) ∩ I.toSMTI.graph.incU u
  have hKlt_sub_Mu : Klt ⊆ (Mu : Set E) := by
    rintro x ⟨⟨f', hf'S, rfl⟩, hxu⟩
    exact I.mem_incU_iff.mpr ⟨mem_projEdges_iff.mpr ⟨f', hf'S.1, rfl⟩,
      BipartiteMultigraph.mem_incU_iff.mp hxu⟩
  have hKlt_ind : (I.matU u).Indep Klt := hMu_ind.subset hKlt_sub_Mu
  have he_notKlt : e'.edge ∉ Klt := fun h ↦ he_notMu (hKlt_sub_Mu h)
  have hcl_iff : e' ∈ (I.extMatU s t).closure S ↔ e'.edge ∈ (I.matU u).closure Klt := by
    rw [← not_iff_not]
    have h1 : (I.extMatU s t).Indep (insert e' S) ↔ e' ∉ (I.extMatU s t).closure S := by
      rw [hS_ind.insert_indep_iff_of_notMem he_notS, extMatU_ground]
      exact and_iff_right (Set.mem_univ _)
    have h2 : (I.matU u).Indep (insert e'.edge Klt) ↔ e'.edge ∉ (I.matU u).closure Klt := by
      rw [hKlt_ind.insert_indep_iff_of_notMem he_notKlt]
      exact and_iff_right he_E
    rw [← h1, ← h2, extMatU_indep_iff, matroidU_indep_iff]
    have hinj_ins : Set.InjOn ExtEdgeGen.edge (insert e' S) := by
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbS
      · rfl
      · exact absurd (hab ▸ mem_projEdges_iff.mpr ⟨b, hbS.1, rfl⟩) heNotM
      · exact absurd (hab.symm ▸ mem_projEdges_iff.mpr ⟨a, haS.1, rfl⟩) heNotM
      · exact hinj haS.1 hbS.1 hab
    rw [and_iff_left hinj_ins]
    have heq_u : (ExtEdgeGen.edge '' insert e' S) ∩ I.toSMTI.graph.incU u =
        insert e'.edge Klt := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff,
        BipartiteMultigraph.mem_incU_iff, Klt]
      constructor
      · rintro ⟨⟨y, rfl | hyS, rfl⟩, hxu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨y, hyS, rfl⟩, hxu⟩
      · rintro (rfl | ⟨⟨y, hyS, rfl⟩, hxu⟩)
        · exact ⟨⟨e', Or.inl rfl, rfl⟩, rfl⟩
        · exact ⟨⟨y, Or.inr hyS, rfl⟩, hxu⟩
    constructor
    · intro hall
      have hu := hall u
      rwa [heq_u] at hu
    · intro hu_ind v
      by_cases hvu : v = u
      · subst hvu; rwa [heq_u]
      · have hsub : (ExtEdgeGen.edge '' insert e' S) ∩ I.toSMTI.graph.incU v ⊆
            (ExtEdgeGen.edge '' (M' : Set (ExtEdgeGen I.toSMTI s t))) ∩ I.toSMTI.graph.incU v := by
          rintro x ⟨⟨y, rfl | hyS, rfl⟩, hxv⟩
          · exact absurd (BipartiteMultigraph.mem_incU_iff.mp hxv).symm hvu
          · exact ⟨⟨y, hyS.1, rfl⟩, hxv⟩
        exact (matroidU_indep_iff.mp hMU v).subset hsub
  rw [Matroid.mem_domSet_iff, extMatU_ground]
  simp only [Set.mem_univ, true_and, Finset.mem_coe, he_notM', false_or]
  change e' ∈ (I.extMatU s t).closure S ↔ _
  rw [hcl_iff]
  constructor
  · intro he_clKlt
    have he_clMu : e'.edge ∈ (I.matU u).closure (Mu : Set E) :=
      (I.matU u).closure_mono hKlt_sub_Mu he_clKlt
    refine ⟨fun hind ↦ ((hMu_ind.insert_indep_iff_of_notMem he_notMu).mp hind).2 he_clMu,
      fun f' hf'M' hf'C ↦ ?_⟩
    rw [(I.matU u).fundCircuit_eq_sInter he_clMu] at hf'C
    have hf'_ne : f'.edge ≠ e'.edge := fun h ↦
      heNotM (h ▸ mem_projEdges_iff.mpr ⟨f', hf'M', rfl⟩)
    have hf'_sInter : f'.edge ∈ ⋂₀ {J | J ⊆ (Mu : Set E) ∧ e'.edge ∈ (I.matU u).closure J} :=
      (Set.mem_insert_iff.mp hf'C).resolve_left hf'_ne
    have hf'_Klt : f'.edge ∈ Klt := hf'_sInter Klt ⟨hKlt_sub_Mu, he_clKlt⟩
    rcases hf'_Klt.1 with ⟨g', hg'S, hg'e⟩
    have hfg : f' = g' := hinj hf'M' hg'S.1 hg'e.symm
    exact hfg ▸ hg'S.2
  · rintro ⟨hdep, hfc⟩
    have he_clMu : e'.edge ∈ (I.matU u).closure (Mu : Set E) := by
      by_contra hnot
      exact hdep ((hMu_ind.insert_indep_iff_of_notMem he_notMu).mpr ⟨he_E, hnot⟩)
    have hC : (I.matU u).IsCircuit ((I.matU u).fundCircuit e'.edge (Mu : Set E)) :=
      hMu_ind.fundCircuit_isCircuit he_clMu he_notMu
    have he_clC : e'.edge ∈ (I.matU u).closure
        ((I.matU u).fundCircuit e'.edge (Mu : Set E) \ {e'.edge}) :=
      hC.mem_closure_sdiff_singleton_of_mem ((I.matU u).mem_fundCircuit e'.edge (Mu : Set E))
    refine (I.matU u).closure_mono ?_ he_clC
    rintro x ⟨hxC, hxe⟩
    have hxMu : x ∈ Mu := (Set.mem_insert_iff.mp
      ((I.matU u).fundCircuit_subset_insert e'.edge (Mu : Set E) hxC)).resolve_left hxe
    rcases I.mem_incU_iff.mp hxMu with ⟨hxM, hxu⟩
    rcases mem_projEdges_iff.mp hxM with ⟨f', hf'M', rfl⟩
    exact ⟨⟨f', ⟨hf'M', hfc f' hf'M' hxC⟩, rfl⟩, BipartiteMultigraph.mem_incU_iff.mpr hxu⟩

/-- Inverse duality map `ExtEdgeGen I.toSMTI.swap t s → ExtEdgeGen I.toSMTI s t` avoiding
double-`swap` type coercions. -/
private def swapBack {I : MaxCGKernelInstance U W E} {s t : ℕ}
    (x : ExtEdgeGen I.toSMTI.swap t s) : ExtEdgeGen I.toSMTI s t :=
  ⟨x.edge, x.copy.swap,
    (GenCopy.valid_swap_iff I.toSMTI x.edge x.copy.swap).mp
      (by simpa only [GenCopy.swap_swap] using x.valid)⟩

private theorem swapBack_swap {I : MaxCGKernelInstance U W E} {s t : ℕ}
    (x : ExtEdgeGen I.toSMTI s t) : swapBack (I := I) x.swap = x :=
  ExtEdgeGen.ext rfl (GenCopy.swap_swap x.copy)

private theorem swap_swapBack {I : MaxCGKernelInstance U W E} {s t : ℕ}
    (x : ExtEdgeGen I.toSMTI.swap t s) : (swapBack (I := I) x).swap = x :=
  ExtEdgeGen.ext rfl (GenCopy.swap_swap x.copy)

private theorem swapBack_injective {I : MaxCGKernelInstance U W E} {s t : ℕ} :
    Function.Injective (swapBack (I := I) (s := s) (t := t)) :=
  Function.LeftInverse.injective (swap_swapBack (I := I))

private theorem extEdgeGen_swap_injective {I : MaxCGKernelInstance U W E} {s t : ℕ} :
    Function.Injective (ExtEdgeGen.swap (I := I.toSMTI) (s := s) (t := t)) :=
  Function.LeftInverse.injective (swapBack_swap (I := I))

/-- Exact $U \leftrightarrow W$ duality of `Matroid.IsMatroidKernel` on `(extMatU, extMatW)`. -/
theorem isMatroidKernel_image_swap [Fintype E]
    {I : MaxCGKernelInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I.toSMTI s t)}
    (hker : Matroid.IsMatroidKernel (I.extMatU s t) (I.extMatW s t)
      (genBetterU I.toSMTI s t) (genBetterW I.toSMTI s t) (M' : Set _)) :
    Matroid.IsMatroidKernel (I.swap.extMatU t s) (I.swap.extMatW t s)
      (genBetterU I.toSMTI.swap t s) (genBetterW I.toSMTI.swap t s)
      (((by classical exact M'.image ExtEdgeGen.swap : Finset (ExtEdgeGen I.swap.toSMTI t s)) :
        Set (ExtEdgeGen I.swap.toSMTI t s))) := by
  classical
  have hker' := Matroid.isMatroidKernel_iff.mp hker
  let sw : ExtEdgeGen I.toSMTI.swap t s → ExtEdgeGen I.toSMTI s t := swapBack (I := I)
  have hsw_inj : Function.Injective sw := swapBack_injective (I := I)
  have hsw_edge : ∀ x, (sw x).edge = x.edge := fun _ ↦ rfl
  have himg_edge : ∀ S : Set (ExtEdgeGen I.toSMTI.swap t s),
      ExtEdgeGen.edge '' S = ExtEdgeGen.edge '' (sw '' S) := by
    intro S; ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨sw x, ⟨x, hx, rfl⟩, hsw_edge x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hsw_edge x).symm⟩
  have hswap_indepU : ∀ S : Set (ExtEdgeGen I.toSMTI.swap t s),
      (I.swap.extMatU t s).Indep S ↔ (I.extMatW s t).Indep (sw '' S) := by
    intro S
    rw [extMatU_indep_iff, extMatW_indep_iff, swap_matroidU, himg_edge S]
    refine and_congr_right fun _ ↦ ⟨fun hinj a ha b hb hab ↦ ?_, fun hinj a ha b hb hab ↦ ?_⟩
    · rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact congrArg sw (hinj hx hy hab)
    · exact hsw_inj (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  have hswap_indepW : ∀ S : Set (ExtEdgeGen I.toSMTI.swap t s),
      (I.swap.extMatW t s).Indep S ↔ (I.extMatU s t).Indep (sw '' S) := by
    intro S
    rw [extMatW_indep_iff, extMatU_indep_iff, swap_matroidW, himg_edge S]
    refine and_congr_right fun _ ↦ ⟨fun hinj a ha b hb hab ↦ ?_, fun hinj a ha b hb hab ↦ ?_⟩
    · rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact congrArg sw (hinj hx hy hab)
    · exact hsw_inj (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  let M's : Finset (ExtEdgeGen I.toSMTI.swap t s) := M'.image ExtEdgeGen.swap
  have hM'swap_img : sw '' (M's : Set (ExtEdgeGen I.toSMTI.swap t s)) =
      (M' : Set (ExtEdgeGen I.toSMTI s t)) := by
    ext x
    simp only [M's, Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [show sw y.swap = y from swapBack_swap (I := I) y]
    · intro hx
      exact ⟨x.swap, ⟨x, hx, rfl⟩, swapBack_swap (I := I) x⟩
  have hIndU_sw : (I.swap.extMatU t s).Indep (M's : Set _) := by
    rw [hswap_indepU, hM'swap_img]; exact hker'.2.2.1
  have hIndW_sw : (I.swap.extMatW t s).Indep (M's : Set _) := by
    rw [hswap_indepW, hM'swap_img]; exact hker'.2.1
  change Matroid.IsMatroidKernel (I.swap.extMatU t s) (I.swap.extMatW t s)
    (genBetterU I.toSMTI.swap t s) (genBetterW I.toSMTI.swap t s) (M's : Set _)
  rw [Matroid.isMatroidKernel_iff]
  refine ⟨by simp, hIndU_sw, hIndW_sw, Set.Subset.antisymm (by simp) fun c _ ↦ ?_⟩
  by_cases hcM : c ∈ M's
  · exact Or.inl (Matroid.mem_domSet_iff.mpr ⟨by simp, Or.inl hcM⟩)
  · have hcs_notM' : sw c ∉ (M' : Set (ExtEdgeGen I.toSMTI s t)) := fun h ↦ by
      have hmem : (sw c).swap ∈ M's := Finset.mem_image_of_mem ExtEdgeGen.swap h
      rw [show (sw c).swap = c from swap_swapBack (I := I) c] at hmem
      exact hcM hmem
    have hcov : sw c ∈ (I.extMatU s t).domSet (genBetterU I.toSMTI s t) (M' : Set _) ∪
        (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) := by
      rw [hker'.2.2.2]; simp
    rcases hcov with hU | hW
    · right
      have hcl : sw c ∈ (I.extMatU s t).closure
          {f' ∈ (M' : Set _) | genBetterU I.toSMTI s t f' (sw c)} :=
        (Matroid.mem_domSet_iff.mp hU).2.resolve_left hcs_notM'
      refine Matroid.mem_domSet_iff.mpr ⟨by simp, Or.inr ?_⟩
      let S : Set (ExtEdgeGen I.toSMTI.swap t s) :=
        {g' ∈ (M's : Set _) | genBetterW I.toSMTI.swap t s g' c}
      have hS_ind : (I.swap.extMatW t s).Indep S := hIndW_sw.subset fun _ h ↦ h.1
      have hc_notS : c ∉ S := fun h ↦ hcM h.1
      by_contra hnot
      have hins : (I.swap.extMatW t s).Indep (insert c S) :=
        (hS_ind.insert_indep_iff_of_notMem hc_notS).mpr ⟨by simp, hnot⟩
      rw [hswap_indepW] at hins
      have heqS : sw '' insert c S =
          insert (sw c) {f' ∈ (M' : Set _) | genBetterU I.toSMTI s t f' (sw c)} := by
        ext x
        simp only [Set.mem_image, Set.mem_insert_iff, S, Set.mem_ofPred_eq, Finset.mem_coe,
          M's, Finset.mem_image]
        constructor
        · rintro ⟨y, rfl | ⟨⟨z, hz, rfl⟩, hbw⟩, rfl⟩
          · exact Or.inl rfl
          · have hsz : sw z.swap = z := swapBack_swap (I := I) z
            rw [hsz]
            refine Or.inr ⟨hz, (genBetterU_iff_swap I.toSMTI s t z (sw c)).mpr ?_⟩
            rwa [show (sw c).swap = c from swap_swapBack (I := I) c]
        · rintro (rfl | ⟨hxM', hbu⟩)
          · exact ⟨c, Or.inl rfl, rfl⟩
          · refine ⟨x.swap, Or.inr ⟨⟨x, hxM', rfl⟩, ?_⟩, swapBack_swap (I := I) x⟩
            have h := (genBetterU_iff_swap I.toSMTI s t x (sw c)).mp hbu
            rwa [show (sw c).swap = c from swap_swapBack (I := I) c] at h
      rw [heqS] at hins
      have hS'_ind : (I.extMatU s t).Indep
          {f' ∈ (M' : Set _) | genBetterU I.toSMTI s t f' (sw c)} :=
        hker'.2.1.subset fun _ h ↦ h.1
      exact ((hS'_ind.insert_indep_iff_of_notMem (fun h ↦ hcs_notM' h.1)).mp hins).2 hcl
    · left
      have hcl : sw c ∈ (I.extMatW s t).closure
          {f' ∈ (M' : Set _) | genBetterW I.toSMTI s t f' (sw c)} :=
        (Matroid.mem_domSet_iff.mp hW).2.resolve_left hcs_notM'
      refine Matroid.mem_domSet_iff.mpr ⟨by simp, Or.inr ?_⟩
      let S : Set (ExtEdgeGen I.toSMTI.swap t s) :=
        {g' ∈ (M's : Set _) | genBetterU I.toSMTI.swap t s g' c}
      have hS_ind : (I.swap.extMatU t s).Indep S := hIndU_sw.subset fun _ h ↦ h.1
      have hc_notS : c ∉ S := fun h ↦ hcM h.1
      by_contra hnot
      have hins : (I.swap.extMatU t s).Indep (insert c S) :=
        (hS_ind.insert_indep_iff_of_notMem hc_notS).mpr ⟨by simp, hnot⟩
      rw [hswap_indepU] at hins
      have heqS : sw '' insert c S =
          insert (sw c) {f' ∈ (M' : Set _) | genBetterW I.toSMTI s t f' (sw c)} := by
        ext x
        simp only [Set.mem_image, Set.mem_insert_iff, S, Set.mem_ofPred_eq, Finset.mem_coe,
          M's, Finset.mem_image]
        constructor
        · rintro ⟨y, rfl | ⟨⟨z, hz, rfl⟩, hbu⟩, rfl⟩
          · exact Or.inl rfl
          · have hsz : sw z.swap = z := swapBack_swap (I := I) z
            rw [hsz]
            refine Or.inr ⟨hz, (genBetterW_iff_swap I.toSMTI s t z (sw c)).mpr ?_⟩
            rwa [show (sw c).swap = c from swap_swapBack (I := I) c]
        · rintro (rfl | ⟨hxM', hbw⟩)
          · exact ⟨c, Or.inl rfl, rfl⟩
          · refine ⟨x.swap, Or.inr ⟨⟨x, hxM', rfl⟩, ?_⟩, swapBack_swap (I := I) x⟩
            have h := (genBetterW_iff_swap I.toSMTI s t x (sw c)).mp hbw
            rwa [show (sw c).swap = c from swap_swapBack (I := I) c] at h
      rw [heqS] at hins
      have hS'_ind : (I.extMatW s t).Indep
          {f' ∈ (M' : Set _) | genBetterW I.toSMTI s t f' (sw c)} :=
        hker'.2.2.1.subset fun _ h ↦ h.1
      exact ((hS'_ind.insert_indep_iff_of_notMem (fun h ↦ hcs_notM' h.1)).mp hins).2 hcl

/-- Master dominance characterization on the $W$-side (dual of
`mem_extMatU_domSet_iff_of_notMem`). -/
theorem mem_extMatW_domSet_iff_of_notMem [Fintype E]
    {I : MaxCGKernelInstance U W E} {s t : ℕ}
    {M' : Finset (ExtEdgeGen I.toSMTI s t)}
    (hM'W : (I.extMatW s t).Indep (M' : Set _))
    {e' : ExtEdgeGen I.toSMTI s t}
    (heNotM : e'.edge ∉ projEdges M') :
    e' ∈ (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) ↔
      ¬ (I.matW (I.toSMTI.graph.right e'.edge)).Indep
          (insert e'.edge (I.incW (projEdges M') (I.toSMTI.graph.right e'.edge) : Set E)) ∧
      ∀ g' ∈ M',
        g'.edge ∈ (I.matW (I.toSMTI.graph.right e'.edge)).fundCircuit e'.edge
          (I.incW (projEdges M') (I.toSMTI.graph.right e'.edge) : Set E) →
        genBetterW I.toSMTI s t g' e' := by
  classical
  let M's : Finset (ExtEdgeGen I.swap.toSMTI t s) := M'.image ExtEdgeGen.swap
  have himg_eq : projEdges M's = projEdges M' := projEdges_image_swap M'
  have hM'sU : (I.swap.extMatU t s).Indep (M's : Set (ExtEdgeGen I.swap.toSMTI t s)) := by
    rw [extMatU_indep_iff, swap_matroidU]
    obtain ⟨hMW, hinj⟩ := extMatW_indep_iff.mp hM'W
    refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
    · rw [← coe_projEdges, himg_eq, coe_projEdges]
      exact hMW
    · rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      exact congrArg ExtEdgeGen.swap (hinj hx hy hab)
  have heNotMs : e'.swap.edge ∉ projEdges M's := by simpa [himg_eq] using heNotM
  have hmain := mem_extMatU_domSet_iff_of_notMem (I := I.swap) hM'sU heNotMs
  have hdom_iff : e' ∈ (I.extMatW s t).domSet (genBetterW I.toSMTI s t) (M' : Set _) ↔
      e'.swap ∈ (I.swap.extMatU t s).domSet (genBetterU I.toSMTI.swap t s) (M's : Set _) := by
    have he_notM' : e' ∉ M' := fun h ↦ heNotM (mem_projEdges_iff.mpr ⟨e', h, rfl⟩)
    have hes_notM's : e'.swap ∉ M's := fun h ↦ heNotMs (mem_projEdges_iff.mpr ⟨e'.swap, h, rfl⟩)
    rw [Matroid.mem_domSet_iff, Matroid.mem_domSet_iff, extMatW_ground, extMatU_ground]
    simp only [Set.mem_univ, true_and, Finset.mem_coe, he_notM', hes_notM's, false_or]
    let S := {f' ∈ (M' : Set _) | genBetterW I.toSMTI s t f' e'}
    let Ss := {g' ∈ (M's : Set _) | genBetterU I.toSMTI.swap t s g' e'.swap}
    have hS_ind : (I.extMatW s t).Indep S := hM'W.subset fun _ h ↦ h.1
    have hSs_ind : (I.swap.extMatU t s).Indep Ss := hM'sU.subset fun _ h ↦ h.1
    change e' ∈ (I.extMatW s t).closure S ↔ e'.swap ∈ (I.swap.extMatU t s).closure Ss
    rw [← not_iff_not]
    have h1 : (I.extMatW s t).Indep (insert e' S) ↔ e' ∉ (I.extMatW s t).closure S := by
      rw [hS_ind.insert_indep_iff_of_notMem (fun h ↦ he_notM' h.1), extMatW_ground]
      exact and_iff_right (Set.mem_univ _)
    have h2 : (I.swap.extMatU t s).Indep (insert e'.swap Ss) ↔
        e'.swap ∉ (I.swap.extMatU t s).closure Ss := by
      rw [hSs_ind.insert_indep_iff_of_notMem (fun h ↦ hes_notM's h.1), extMatU_ground]
      exact and_iff_right (Set.mem_univ _)
    rw [← h1, ← h2, extMatW_indep_iff, extMatU_indep_iff, swap_matroidU]
    have hSs_eq : insert e'.swap Ss = ExtEdgeGen.swap '' insert e' S := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_image, S, Ss, Set.mem_ofPred_eq, Finset.mem_coe,
        M's, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨⟨x, hx, rfl⟩, hbu⟩)
        · exact ⟨e', Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨hx, (genBetterW_iff_swap I.toSMTI s t x e').mpr hbu⟩, rfl⟩
      · rintro ⟨x, rfl | ⟨hx, hbw⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, hx, rfl⟩, (genBetterW_iff_swap I.toSMTI s t x e').mp hbw⟩
    rw [hSs_eq]
    have himg2 : ExtEdgeGen.edge '' (ExtEdgeGen.swap '' insert e' S) =
        ExtEdgeGen.edge '' insert e' S := by
      ext e; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x.swap, ⟨x, hx, rfl⟩, h⟩⟩
    rw [himg2]
    refine and_congr_right fun _ ↦ ⟨fun hinj a ha b hb hab ↦ ?_, fun hinj a ha b hb hab ↦ ?_⟩
    · rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact congrArg ExtEdgeGen.swap (hinj hx hy hab)
    · exact extEdgeGen_swap_injective (I := I) (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  rw [hdom_iff, hmain]
  have hinc_eq : I.swap.incU (projEdges M's) (I.swap.toSMTI.graph.left e'.swap.edge) =
      I.incW (projEdges M') (I.toSMTI.graph.right e'.edge) := by
    rw [himg_eq, swap_incU]
    simp only [ExtEdgeGen.swap_edge, MaxCGSMTIInstance.swap_left]
  rw [hinc_eq]
  refine and_congr Iff.rfl ⟨fun h g' hg'M' hg'C ↦ ?_, fun h g' hg'Ms hg'C ↦ ?_⟩
  · exact (genBetterW_iff_swap I.toSMTI s t g' e').mpr
      (h g'.swap (Finset.mem_image_of_mem ExtEdgeGen.swap hg'M') hg'C)
  · rcases Finset.mem_image.mp hg'Ms with ⟨x, hxM', rfl⟩
    exact (genBetterW_iff_swap I.toSMTI s t x e').mp (h x hxM' hg'C)

/-- If `e ∉ M`, `f ∈ M(u)`, `M(u) + e` is dependent, and `M - f + e` is independent in
`I.matroidU`, then `f ∈ (I.matU u).fundCircuit e M(u)`. -/
theorem mem_fundCircuit_of_swap_indepU {I : MaxCGKernelInstance U W E}
    {M : Finset E} (hMU : I.matroidU.Indep (M : Set E)) {e f : E}
    (heNotM : e ∉ M) (hfM : f ∈ M)
    (hdep : ¬ (I.matU (I.toSMTI.graph.left e)).Indep
      (insert e (I.incU M (I.toSMTI.graph.left e) : Set E)))
    (hswap : I.matroidU.Indep (insert e (optErase M (some f) : Set E))) :
    f ∈ (I.matU (I.toSMTI.graph.left e)).fundCircuit e
      (I.incU M (I.toSMTI.graph.left e) : Set E) := by
  classical
  set u := I.toSMTI.graph.left e
  have hMu_ind : (I.matU u).Indep (I.incU M u : Set E) := by
    rw [I.coe_incU]; exact matroidU_indep_iff.mp hMU u
  have he_notMu : e ∉ (I.incU M u : Set E) := fun h ↦ heNotM (I.mem_incU_iff.mp h).1
  have he_cl : e ∈ (I.matU u).closure (I.incU M u : Set E) := by
    by_contra hnot
    exact hdep ((hMu_ind.insert_indep_iff_of_notMem he_notMu).mpr
      ⟨by rw [I.matU_ground u, BipartiteMultigraph.mem_incU_iff], hnot⟩)
  rw [hMu_ind.mem_fundCircuit_iff he_cl he_notMu]
  rw [optErase_some] at hswap
  have h1 := matroidU_indep_iff.mp hswap u
  have heq : insert e (I.incU M u : Set E) \ {f} =
      (insert e ((M.erase f : Finset E) : Set E)) ∩ I.toSMTI.graph.incU u := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe, mem_incU_iff,
      Set.mem_singleton_iff, Set.mem_inter_iff, Finset.mem_erase, BipartiteMultigraph.mem_incU_iff]
    have hef : e ≠ f := fun h ↦ heNotM (h ▸ hfM)
    constructor
    · rintro ⟨rfl | ⟨hxM, hxu⟩, hxf⟩
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr ⟨hxf, hxM⟩, hxu⟩
    · rintro ⟨rfl | ⟨hxf, hxM⟩, hxu⟩
      · exact ⟨Or.inl rfl, hef⟩
      · exact ⟨Or.inr ⟨hxM, hxu⟩, hxf⟩
  rwa [heq]

/-- $W$-side dual of `mem_fundCircuit_of_swap_indepU`. -/
theorem mem_fundCircuit_of_swap_indepW {I : MaxCGKernelInstance U W E}
    {M : Finset E} (hMW : I.matroidW.Indep (M : Set E)) {e g : E}
    (heNotM : e ∉ M) (hgM : g ∈ M)
    (hdep : ¬ (I.matW (I.toSMTI.graph.right e)).Indep
      (insert e (I.incW M (I.toSMTI.graph.right e) : Set E)))
    (hswap : I.matroidW.Indep (insert e (optErase M (some g) : Set E))) :
    g ∈ (I.matW (I.toSMTI.graph.right e)).fundCircuit e
      (I.incW M (I.toSMTI.graph.right e) : Set E) := by
  have hdep' : ¬ (I.swap.matU (I.swap.toSMTI.graph.left e)).Indep
      (insert e (I.swap.incU M (I.swap.toSMTI.graph.left e) : Set E)) := by
    rw [swap_incU]; exact hdep
  have h := mem_fundCircuit_of_swap_indepU (I := I.swap)
    (by rwa [swap_matroidU]) heNotM hgM hdep' (by rwa [swap_matroidU])
  rw [swap_incU] at h
  exact h

/-- `critCount` arithmetic for `matSwap M e f g`. -/
theorem critCount_matSwap_eq (I : MaxCGSMTIInstance U W E)
    {M : Finset E} {e : E} (heNotM : e ∉ M) (f g : Option E)
    (hf : ∀ x, f = some x → x ∈ M) (hg : ∀ y, g = some y → y ∈ M) :
    match f, g with
    | none, none => I.critCount (matSwap M e none none) = I.critCount M + I.critWeight e
    | some x, none =>
        I.critCount (matSwap M e (some x) none) + I.critWeight x = I.critCount M + I.critWeight e
    | none, some y =>
        I.critCount (matSwap M e none (some y)) + I.critWeight y = I.critCount M + I.critWeight e
    | some x, some y =>
        (x = y → I.critCount (matSwap M e (some x) (some y)) + I.critWeight x =
            I.critCount M + I.critWeight e) ∧
        (x ≠ y → I.critCount (matSwap M e (some x) (some y)) + I.critWeight x + I.critWeight y =
            I.critCount M + I.critWeight e) := by
  classical
  cases f with
  | none =>
    cases g with
    | none =>
      dsimp only
      have hset : matSwap M e none none = insert e M := by
        ext z; simp [mem_matSwap_iff, Finset.mem_insert]
      rw [hset, MaxCGSMTIInstance.critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum,
        Finset.sum_insert heNotM, add_comm]
    | some y =>
      dsimp only
      have hyM : y ∈ M := hg y rfl
      have he_not : e ∉ M.erase y := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
      have hset : matSwap M e none (some y) = insert e (M.erase y) := by
        ext z; simp only [mem_matSwap_iff, Finset.mem_insert, Finset.mem_erase,
          Option.some.injEq, ne_eq]; tauto
      rw [hset, MaxCGSMTIInstance.critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum,
        Finset.sum_insert he_not]
      have hsum := Finset.sum_erase_add M I.critWeight hyM
      omega
  | some x =>
    have hxM : x ∈ M := hf x rfl
    cases g with
    | none =>
      dsimp only
      have he_not : e ∉ M.erase x := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
      have hset : matSwap M e (some x) none = insert e (M.erase x) := by
        ext z; simp only [mem_matSwap_iff, Finset.mem_insert, Finset.mem_erase,
          Option.some.injEq, ne_eq]; tauto
      rw [hset, MaxCGSMTIInstance.critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum,
        Finset.sum_insert he_not]
      have hsum := Finset.sum_erase_add M I.critWeight hxM
      omega
    | some y =>
      dsimp only
      have hyM : y ∈ M := hg y rfl
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
      · subst hxy
        have he_not : e ∉ M.erase x := fun h ↦ heNotM (Finset.mem_of_mem_erase h)
        have hset : matSwap M e (some x) (some x) = insert e (M.erase x) := by
          ext z; simp only [mem_matSwap_iff, Finset.mem_insert, Finset.mem_erase,
            Option.some.injEq, ne_eq]; tauto
        rw [hset, MaxCGSMTIInstance.critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum,
          Finset.sum_insert he_not]
        have hsum := Finset.sum_erase_add M I.critWeight hxM
        omega
      · have hy_in : y ∈ M.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hyM⟩
        have he_not : e ∉ (M.erase x).erase y :=
          fun h ↦ heNotM (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hset : matSwap M e (some x) (some y) = insert e ((M.erase x).erase y) := by
          ext z
          simp only [mem_matSwap_iff, Finset.mem_insert, Finset.mem_erase, Option.some.injEq,
            ne_eq]
          tauto
        rw [hset, MaxCGSMTIInstance.critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum,
          Finset.sum_insert he_not]
        have hsum1 := Finset.sum_erase_add (M.erase x) I.critWeight hy_in
        have hsum2 := Finset.sum_erase_add M I.critWeight hxM
        omega

end MaxCGKernelInstance

end Papers.arxiv_2304_02558

end
