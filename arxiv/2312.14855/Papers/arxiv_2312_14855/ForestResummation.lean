module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_14855.MatrixTreeForest

import PaperLib.Combinatorics.LabeledTree.RootedAut
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Multi-Particle Forest Factorization, Exponential Resummation, and Schwinger–Dyson Equation

This module formalizes the multi-particle `ENNReal` forest-integral factorization
(`\eqref{termforest}`), determinant-backed Gaudin forest expansion, exponential resummation
(`\eqref{eq:ZlimiN}`), Schwinger–Dyson tree generating equation (`\eqref{Yequation}`), the
intermediate-step counterexample for line 1296 of `arXiv:2312.14855v1`, and small-particle
forest/symmetry-factor sanity checks, under standard Lean axioms.

## Main declarations

- `canonTreesUpTo`, `forestType`, `forestCounts`, `mem_forestCounts_iff`
- `multiParticle_integral_eq_sum_forestCounts`, `multiParticle_det_integral_eq_sum_forestCounts`
  (`\eqref{termforest}`)
- `expENN`, `expENN_zero`, `expENN_add`, `expENN_sum`
- `partitionSeries_eq_iSup_exp`, `partitionSeries_eq_exp_tsum` (`\eqref{eq:ZlimiN}`)
- `treeGeneratingFun`, `measurable_treeGeneratingFun`, `treeGeneratingFun_schwingerDyson`
  (`\eqref{Yequation}`), `yEquation_intermediate_step_counterexample`
- `card_rootedForest_fin`, `card_rootedForest_fin1`, `card_rootedForest_fin2`,
  `card_rootedForest_fin3`, `symFactor_node_nil`, `symFactor_pathThree_endpoint`,
  `symFactor_pathThree_center`, `sum_inv_symFactor_canonTreesOfSize_three`,
  `partition_integrated_three_vertex_coeff_ne`, `three_vertex_treeGeneratingFun_coeff_eq`

## Source correspondence

- `main.tex`, Section 5.3 lines 1209–1299 and Appendix A
  lines 1541–1596.

## Formalization notes

- Section 5.3, Eq. `\eqref{Yequation}` (`arXiv:2312.14855v1`, line 1296): the intermediate sum
  places `(2π)⁻¹` outside the `n`-th power as `1 / (2π n!) * (∫ dx' dθ' ...)^n` instead of
  `1 / n! * ((1 / 2π) ∫ dx' dθ' ...)^n`, disagreeing with the exponential right-hand side at line
  1297 (`yEquation_intermediate_step_counterexample`). The corrected identity is proved in
  `treeGeneratingFun_schwingerDyson`.
-/

public section

open scoped BigOperators Matrix ENNReal Nat
open SimpleGraph MeasureTheory

namespace Papers.arxiv_2312_14855

section ForestResummation

/-- Finset of all canonical rooted trees with `1 ≤ τ.size ≤ M`. -/
@[expose] noncomputable def canonTreesUpTo (M : ℕ) : Finset CanonTree :=
  (Finset.Icc 1 M).biUnion canonTreesOfSize

theorem mem_canonTreesUpTo_iff {M : ℕ} {τ : CanonTree} :
    τ ∈ canonTreesUpTo M ↔ τ.IsCanon ∧ τ.size ≤ M := by
  simp only [canonTreesUpTo, Finset.mem_biUnion, Finset.mem_Icc, mem_canonTreesOfSize_iff]
  constructor
  · rintro ⟨n, ⟨_, hnM⟩, _, hcan, rfl⟩; exact ⟨hcan, hnM⟩
  · rintro ⟨hcan, hsz⟩; exact ⟨τ.size, ⟨τ.size_pos, hsz⟩, τ.size_pos, hcan, rfl⟩

/-- Canonical tree multiplicity profile `n : CanonTree →₀ ℕ` of a finite rooted forest `F`. -/
@[expose] noncomputable def forestType {V : Type*} [Fintype V] (F : RootedForest V) :
    CanonTree →₀ ℕ := by
  classical
  let T := optionTreeOfForest F.1.1 F.1.2
  let hT := isTree_optionTreeOfForest F.2
  exact ∑ c ∈ T.neighborFinset none, Finsupp.single (canonLabel T hT none c) 1

/-- Finset of all canonical tree multiplicity profiles of total vertex count `N`. -/
@[expose] noncomputable def forestCounts (N : ℕ) : Finset (CanonTree →₀ ℕ) :=
  ((Finset.univ : Finset (canonTreesUpTo N → Fin (N + 1))).image fun f ↦
    ∑ τ : canonTreesUpTo N, Finsupp.single τ.1 (f τ).1).filter
      fun n ↦ n.sum (fun τ k ↦ k * τ.size) = N

theorem mem_forestCounts_iff {N : ℕ} {n : CanonTree →₀ ℕ} :
    n ∈ forestCounts N ↔ (∀ τ ∈ n.support, τ.IsCanon) ∧ n.sum (fun τ k ↦ k * τ.size) = N := by
  classical
  simp only [forestCounts, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hsum⟩
    refine ⟨fun τ hτ ↦ ?_, hsum⟩
    have hmem : τ ∈ canonTreesUpTo N := by
      by_contra hnot
      have h0 : (∑ σ : canonTreesUpTo N, Finsupp.single σ.1 (f σ).1) τ = 0 := by
        rw [Finset.sum_apply']
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        exact Finsupp.single_eq_of_ne (fun h ↦ hnot (h ▸ σ.2))
      exact (Finsupp.mem_support_iff.mp hτ) h0
    exact (mem_canonTreesUpTo_iff.mp hmem).1
  · rintro ⟨hcan, hsum⟩
    have hle : ∀ τ ∈ n.support, τ.size ≤ N ∧ n τ < N + 1 := by
      intro τ hτ
      have hpos_k : 1 ≤ n τ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hτ)
      have hterm : n τ * τ.size ≤ N := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun τ ↦ n τ * τ.size) (fun _ _ ↦ Nat.zero_le _) hτ
      have h1 : τ.size ≤ n τ * τ.size := Nat.le_mul_of_pos_left τ.size hpos_k
      have h2 : n τ ≤ n τ * τ.size := Nat.le_mul_of_pos_right (n τ) τ.size_pos
      exact ⟨h1.trans hterm, Nat.lt_succ_of_le (h2.trans hterm)⟩
    have hlt : ∀ τ : CanonTree, n τ < N + 1 := fun τ ↦
      if h : τ ∈ n.support then (hle τ h).2
      else by rw [Finsupp.notMem_support_iff.mp h]; exact Nat.succ_pos N
    let f : canonTreesUpTo N → Fin (N + 1) := fun τ ↦ ⟨n τ.1, hlt τ.1⟩
    refine ⟨⟨f, ?_⟩, hsum⟩
    ext τ
    rw [Finset.sum_apply']
    by_cases hτ : τ ∈ n.support
    · have hmem : τ ∈ canonTreesUpTo N := mem_canonTreesUpTo_iff.mpr ⟨hcan τ hτ, (hle τ hτ).1⟩
      rw [Finset.sum_eq_single ⟨τ, hmem⟩]
      · exact Finsupp.single_eq_same
      · intro σ _ hne
        exact Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hn0 : n τ = 0 := Finsupp.notMem_support_iff.mp hτ
      rw [hn0]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      by_cases heq : σ.1 = τ
      · change Finsupp.single σ.1 (n σ.1) τ = 0
        rw [heq, hn0, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]
      · exact Finsupp.single_eq_of_ne (Ne.symm heq)

private def finsuppToMultiset (n : CanonTree →₀ ℕ) : Multiset CanonTree :=
  ∑ τ ∈ n.support, Multiset.replicate (n τ) τ

private lemma count_finsuppToMultiset (n : CanonTree →₀ ℕ) (τ : CanonTree) :
    (finsuppToMultiset n).count τ = n τ := by
  classical
  simp only [finsuppToMultiset, Multiset.count_sum']
  by_cases hτ : τ ∈ n.support
  · rw [Finset.sum_eq_single τ (fun σ _ hne ↦ by simp [Multiset.count_replicate, hne])
      (fun h ↦ absurd hτ h), Multiset.count_replicate]
    simp
  · rw [Finsupp.notMem_support_iff.mp hτ]
    exact Finset.sum_eq_zero fun σ hσ ↦ by
      have hne : σ ≠ τ := fun h ↦ hτ (h ▸ hσ)
      simp [Multiset.count_replicate, hne]

private noncomputable def multisetToFinsupp (ms : Multiset CanonTree) : CanonTree →₀ ℕ :=
  Finsupp.onFinset ms.toFinset (fun c ↦ ms.count c)
    (fun _ hc ↦ Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)))

private lemma multisetToFinsupp_apply (ms : Multiset CanonTree) (c : CanonTree) :
    multisetToFinsupp ms c = ms.count c :=
  Finsupp.onFinset_apply

private lemma finsuppToMultiset_multisetToFinsupp (ms : Multiset CanonTree) :
    finsuppToMultiset (multisetToFinsupp ms) = ms := by
  ext c
  rw [count_finsuppToMultiset, multisetToFinsupp_apply]

private lemma multisetToFinsupp_finsuppToMultiset (n : CanonTree →₀ ℕ) :
    multisetToFinsupp (finsuppToMultiset n) = n := by
  ext c
  rw [multisetToFinsupp_apply, count_finsuppToMultiset]

private lemma forestType_eq_iff_canonLabel {N : ℕ} {n : CanonTree →₀ ℕ} (_hn : n ∈ forestCounts N)
    (F : RootedForest (Fin N)) :
    forestType F = n ↔
      canonLabel (optionTreeOfForest F.1.1 F.1.2) (isTree_optionTreeOfForest F.2) none none =
        CanonTree.node ((finsuppToMultiset n).sort (· ≤ ·)) := by
  classical
  let T := optionTreeOfForest F.1.1 F.1.2
  let hT := isTree_optionTreeOfForest F.2
  have hchild : (hT.children none none).toFinset = T.neighborFinset none := by
    ext c; rw [Set.mem_toFinset, mem_neighborFinset]
    exact (isTree_optionTreeOfForest F.2).isChild_root_iff_mem_neighborSet
  have hcount : ∀ τ, ((T.neighborFinset none).val.map (canonLabel T hT none)).count τ =
      forestType F τ := fun τ ↦ by
    simp only [forestType, Finset.sum_apply', Multiset.count_map]
    change (Finset.card (Finset.filter (fun a ↦ τ = canonLabel T hT none a)
      (T.neighborFinset none))) = _
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (if τ = canonLabel T hT none c then 1 else 0) =
      Finsupp.single (canonLabel T hT none c) 1 τ
    rcases eq_or_ne (canonLabel T hT none c) τ with h | h
    · simp [h]
    · have h' : τ ≠ canonLabel T hT none c := Ne.symm h
      simp [h']
  constructor
  · intro hft
    have hms : (T.neighborFinset none).val.map (canonLabel T hT none) = finsuppToMultiset n := by
      ext τ; rw [hcount, hft, count_finsuppToMultiset]
    rw [canonLabel_eq_node_sort T hT none none, hchild, hms]
  · intro hlab
    rw [canonLabel_eq_node_sort T hT none none, hchild] at hlab
    have hsort := CanonTree.node.inj hlab
    have hcoe := Multiset.sort_eq ((T.neighborFinset none).val.map (canonLabel T hT none)) (· ≤ ·)
    rw [hsort, Multiset.sort_eq] at hcoe
    ext τ
    rw [← hcount, ← hcoe, count_finsuppToMultiset]

private lemma prod_finsupp_single_one_mul {α M : Type*} [CommMonoid M] (s : Finset α)
    (g : α → CanonTree) (f : CanonTree → ℕ → M) (hf0 : ∀ τ, f τ 0 = 1)
    (hfadd : ∀ τ a b, f τ (a + b) = f τ a * f τ b) :
    (∑ x ∈ s, Finsupp.single (g x) 1).prod f = ∏ x ∈ s, f (g x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      Finsupp.prod_add_index (fun _ _ ↦ hf0 _) (fun _ _ _ _ ↦ hfadd _ _ _),
      Finsupp.prod_single_index (hf0 _), ih]

private lemma forestType_isCanon_and_sum {V : Type*} [Fintype V] (F : RootedForest V) :
    (∀ τ ∈ (forestType F).support, τ.IsCanon) ∧
      (forestType F).sum (fun τ k ↦ k * τ.size) = Fintype.card V := by
  classical
  let T := optionTreeOfForest F.1.1 F.1.2
  let hT := isTree_optionTreeOfForest F.2
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have hmem : ∃ c ∈ T.neighborFinset none, canonLabel T hT none c = τ := by
      by_contra hno; push Not at hno
      have h0 : forestType F τ = 0 := by
        simp only [forestType, Finset.sum_apply']
        exact Finset.sum_eq_zero fun c hc ↦ Finsupp.single_eq_of_ne (Ne.symm (hno c hc))
      exact (Finsupp.mem_support_iff.mp hτ) h0
    rcases hmem with ⟨c, _, rfl⟩
    exact isCanon_canonLabel T hT none c
  · have hsum : (forestType F).sum (fun τ k ↦ k * τ.size) =
        ∑ c ∈ T.neighborFinset none, (canonLabel T hT none c).size := by
      change (∑ c ∈ T.neighborFinset none, Finsupp.single (canonLabel T hT none c) 1).sum
        (fun τ k ↦ k * τ.size) = _
      induction (T.neighborFinset none) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by ring),
          Finsupp.sum_single_index (by simp), one_mul, ih]
    rw [hsum]
    have hcard : ∀ c ∈ T.neighborFinset none,
        (canonLabel T hT none c).size = Nat.card (subtreeVerts T hT none c) :=
      fun c _ ↦ canonLabel_size_eq_natCard_subtreeVerts hT none c
    rw [Finset.sum_congr rfl hcard]
    let eN : T.neighborSet none ≃ T.neighborFinset none :=
      { toFun := fun c ↦ ⟨c.1, (mem_neighborFinset T none c.1).mpr c.2⟩
        invFun := fun c ↦ ⟨c.1, (mem_neighborFinset T none c.1).mp c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eOpt : {v : Option V // v ≠ none} ≃ V :=
      { toFun := fun ⟨v, hv⟩ ↦ Option.get v (Option.isSome_iff_ne_none.mpr hv)
        invFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
        left_inv := fun ⟨v, hv⟩ ↦ by cases v with | none => exact (hv rfl).elim | some _ => rfl
        right_inv := fun _ ↦ rfl }
    have htot := Nat.card_congr ((hT.rootChildrenSubtreeSigmaEquiv none).trans eOpt)
    rw [Nat.card_sigma, Nat.card_eq_fintype_card] at htot
    rw [← htot, ← Finset.sum_coe_sort (T.neighborFinset none)]
    exact (Fintype.sum_equiv eN _ _ (fun _ ↦ rfl)).symm

private lemma multiset_map_sum_finset {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (m : α → Multiset β) (f : β → M) :
    (Multiset.map f (∑ x ∈ s, m x)).sum = ∑ x ∈ s, (Multiset.map f (m x)).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
      Finset.sum_insert ha]

private lemma multiset_map_prod_finset {α β M : Type*} [CommMonoid M] (s : Finset α)
    (m : α → Multiset β) (f : β → M) :
    (Multiset.map f (∑ x ∈ s, m x)).prod = ∏ x ∈ s, (Multiset.map f (m x)).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih,
      Finset.prod_insert ha]

private lemma card_rootedForest_with_forestType {N : ℕ} {n : CanonTree →₀ ℕ}
    (hn : n ∈ forestCounts N) :
    ((∏ τ ∈ n.support, (symFactor τ) ^ (n τ)) * ∏ τ ∈ n.support, (n τ)!) ∣ N ! ∧
      Nat.card {F : RootedForest (Fin N) // forestType F = n} =
        N ! / ((∏ τ ∈ n.support, (symFactor τ) ^ (n τ)) * ∏ τ ∈ n.support, (n τ)!) := by
  classical
  let cs := (finsuppToMultiset n).sort (· ≤ ·)
  let τ₀ := CanonTree.node cs
  have hn_prop := mem_forestCounts_iff.mp hn
  have hcs_canon : τ₀.IsCanon := by
    rw [CanonTree.isCanon_node]
    refine ⟨Multiset.pairwise_sort _ _, fun c hc ↦ ?_⟩
    rw [← Multiset.mem_coe, Multiset.sort_eq] at hc
    by_contra hncan
    have h0 : (finsuppToMultiset n).count c = 0 := by
      rw [count_finsuppToMultiset, Finsupp.notMem_support_iff.mp
        (fun h ↦ hncan (hn_prop.1 c h))]
    exact Multiset.count_eq_zero.mp h0 hc
  have hcs_size : τ₀.size = N + 1 := by
    simp only [τ₀, CanonTree.size_node]
    have hsum_list : (cs.map CanonTree.size).sum = n.sum (fun τ k ↦ k * τ.size) := by
      have hms : (cs : Multiset CanonTree) = finsuppToMultiset n := Multiset.sort_eq _ _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hms, finsuppToMultiset,
        multiset_map_sum_finset]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
    rw [hsum_list, hn_prop.2, add_comm]
  have hsym_eq : symFactor τ₀ =
      (∏ τ ∈ n.support, (symFactor τ) ^ (n τ)) * ∏ τ ∈ n.support, (n τ)! := by
    rw [symFactor_node hcs_canon]
    have hms : (cs : Multiset CanonTree) = finsuppToMultiset n := Multiset.sort_eq _ _
    congr 1
    · rw [← Multiset.prod_coe, ← Multiset.map_coe, hms, finsuppToMultiset,
        multiset_map_prod_finset]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Multiset.map_replicate, Multiset.prod_replicate]
    · have hsupp : cs.toFinset = n.support := by
        ext τ
        rw [List.mem_toFinset, ← Multiset.mem_coe, hms, ← Multiset.count_pos,
          count_finsuppToMultiset, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
      rw [hsupp]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [hms, count_finsuppToMultiset]
  let eOptFin : Option (Fin N) ≃ Fin (N + 1) :=
    { toFun := fun | none => 0 | some i => i.succ
      invFun := Fin.cases none some
      left_inv := fun | none => rfl | some _ => rfl
      right_inv := Fin.cases rfl fun _ ↦ rfl }
  let eFib : {F : RootedForest (Fin N) // forestType F = n} ≃
      {T : {T : SimpleGraph (Fin (N + 1)) // T.IsTree} //
        canonLabel T.1 T.2 (0 : Fin (N + 1)) (0 : Fin (N + 1)) = τ₀} :=
    { toFun := fun ⟨F, hF⟩ ↦
        let Topt := rootedForestEquivTreeOption F
        let Tfin : SimpleGraph (Fin (N + 1)) := Topt.1.comap eOptFin.symm
        let hiso : RootedTreeIso Topt.1 none Tfin (0 : Fin (N + 1)) :=
          ⟨{ toEquiv := eOptFin, map_rel_iff' := by simp [Tfin] }, rfl⟩
        have hTfin : Tfin.IsTree := (SimpleGraph.Iso.isTree_iff hiso.1).mp Topt.2
        ⟨⟨Tfin, hTfin⟩, by
          rw [← (canonLabel_eq_iff_nonempty_rootedTreeIso Topt.2 hTfin).mpr ⟨hiso⟩]
          exact (forestType_eq_iff_canonLabel hn F).mp hF⟩
      invFun := fun ⟨Tfin, hTfin⟩ ↦
        let Topt : SimpleGraph (Option (Fin N)) := Tfin.1.comap eOptFin
        let hiso : RootedTreeIso Topt none Tfin.1 (0 : Fin (N + 1)) :=
          ⟨{ toEquiv := eOptFin, map_rel_iff' := by simp [Topt] }, rfl⟩
        have hTopt : Topt.IsTree := (SimpleGraph.Iso.isTree_iff hiso.1).mpr Tfin.2
        let F := rootedForestEquivTreeOption.symm ⟨Topt, hTopt⟩
        ⟨F, (forestType_eq_iff_canonLabel hn F).mpr <| by
          have hback : rootedForestEquivTreeOption F = ⟨Topt, hTopt⟩ :=
            rootedForestEquivTreeOption.apply_symm_apply _
          have hcanon : canonLabel Topt hTopt none none = τ₀ := by
            rw [← hTfin]
            exact (canonLabel_eq_iff_nonempty_rootedTreeIso hTopt Tfin.2).mpr ⟨hiso⟩
          have hTopt_eq : optionTreeOfForest F.1.1 F.1.2 = Topt := congrArg Subtype.val hback
          change canonLabel (optionTreeOfForest F.1.1 F.1.2)
            (isTree_optionTreeOfForest F.2) none none = τ₀
          have hiso2 : RootedTreeIso (optionTreeOfForest F.1.1 F.1.2) none Topt none :=
            ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by simp [hTopt_eq] }, rfl⟩
          rw [(canonLabel_eq_iff_nonempty_rootedTreeIso (isTree_optionTreeOfForest F.2)
            hTopt).mpr ⟨hiso2⟩]
          exact hcanon⟩
      left_inv := fun ⟨F, _⟩ ↦ Subtype.ext <| by
        dsimp only
        apply rootedForestEquivTreeOption.injective
        rw [rootedForestEquivTreeOption.apply_symm_apply]
        refine Subtype.ext ?_
        ext u v
        simp
      right_inv := fun ⟨⟨Tfin, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only
        ext u v
        simp }
  have hmem : τ₀ ∈ canonTreesOfSize (N + 1) :=
    mem_canonTreesOfSize_iff.mpr ⟨Nat.succ_pos N, hcs_canon, hcs_size⟩
  have hcard := card_trees_with_canonLabel (0 : Fin (N + 1)) hmem
  rw [hsym_eq, Nat.add_sub_cancel] at hcard
  rw [Nat.card_congr eFib]
  exact hcard

private lemma lintegral_rootedForest_eq_prod {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w) (hκ_meas : Measurable (Function.uncurry κ))
    {N : ℕ} (F : RootedForest (Fin N)) :
    (∫⁻ p : Fin N → PhasePt, graphWeight w κ hκ F.1.1 p) =
      ∏ τ ∈ (forestType F).support,
        (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (forestType F τ) := by
  classical
  let T := optionTreeOfForest F.1.1 F.1.2
  let hT := isTree_optionTreeOfForest F.2
  let _ : Fintype (T.neighborSet none) := Fintype.ofFinite _
  let _ : ∀ c : T.neighborSet none, Fintype (subtreeVerts T hT none c.1) :=
    fun _ ↦ Fintype.ofFinite _
  let eOpt : {v : Option (Fin N) // v ≠ none} ≃ Fin N :=
    { toFun := fun ⟨v, hv⟩ ↦ Option.get v (Option.isSome_iff_ne_none.mpr hv)
      invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | none => exact (hv rfl).elim | some _ => rfl
      right_inv := fun _ ↦ rfl }
  let eV : (Σ c : T.neighborSet none, subtreeVerts T hT none c.1) ≃ Fin N :=
    (hT.rootChildrenSubtreeSigmaEquiv none).trans eOpt
  have h_some_eV : ∀ c (x : subtreeVerts T hT none c.1), some (eV ⟨c, x⟩) = x.1 := fun c x ↦ by
    change some (Option.get x.1 _) = x.1
    exact Option.some_get _
  have heV_adj : ∀ {c₁ c₂ : T.neighborSet none} {u : subtreeVerts T hT none c₁.1}
      {v : subtreeVerts T hT none c₂.1},
      F.1.1.Adj (eV ⟨c₁, u⟩) (eV ⟨c₂, v⟩) ↔
        ∃ h : c₁ = c₂, (subtreeGraph T hT none c₁.1).Adj u (h ▸ v) := by
    intro c₁ c₂ u v
    constructor
    · intro huv
      have hTuv : T.Adj u.1 v.1 := by
        rw [← h_some_eV c₁ u, ← h_some_eV c₂ v]; exact huv
      have hu_ne : u.1 ≠ none := fun h ↦
        hT.root_notMem_subtreeVerts_neighborSet c₁.2 (Set.mem_of_eq_of_mem h.symm u.2)
      have hv_ne : v.1 ≠ none := fun h ↦
        hT.root_notMem_subtreeVerts_neighborSet c₂.2 (Set.mem_of_eq_of_mem h.symm v.2)
      have hv_in : v.1 ∈ subtreeVerts T hT none c₁.1 :=
        adj_mem_subtreeVerts_of_mem_subtreeVerts hT c₁.2 u.2 hv_ne hTuv
      have hc : c₁ = c₂ := by
        by_contra hne
        have hdisj := hT.disjoint_subtreeVerts_neighborSet c₁.2 c₂.2
          (fun h' ↦ hne (Subtype.ext h'))
        exact Set.disjoint_left.mp hdisj hv_in v.2
      subst hc
      exact ⟨rfl, hTuv⟩
    · rintro ⟨rfl, huv⟩
      have hTuv : T.Adj (some (eV ⟨c₁, u⟩)) (some (eV ⟨c₁, v⟩)) := by
        rw [h_some_eV c₁ u, h_some_eV c₁ v]; exact huv
      exact hTuv
  let fEdge : (Σ c : T.neighborSet none, (subtreeGraph T hT none c.1).edgeFinsetClassical) →
      F.1.1.edgeFinsetClassical := fun ⟨c, e⟩ ↦
    ⟨Sym2.map (fun x : subtreeVerts T hT none c.1 ↦ eV ⟨c, x⟩) e.1, by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with | _ u v =>
      rw [mem_edgeFinsetClassical] at he' ⊢
      rw [Sym2.map_mk]
      exact heV_adj.mpr ⟨rfl, he'⟩⟩
  let eEdge : (Σ c : T.neighborSet none, (subtreeGraph T hT none c.1).edgeFinsetClassical) ≃
      F.1.1.edgeFinsetClassical := by
    refine Equiv.ofBijective fEdge ⟨?_, ?_⟩
    · rintro ⟨c₁, ⟨e₁, he₁⟩⟩ ⟨c₂, ⟨e₂, he₂⟩⟩ h
      have hval := congrArg Subtype.val h
      dsimp only [fEdge] at hval
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hval
      have hc : c₁ = c₂ := by
        rcases hval with ⟨hu, _⟩ | ⟨hu, _⟩
        · have h12 : u₁.1 = u₂.1 := by rw [← h_some_eV c₁ u₁, ← h_some_eV c₂ u₂, hu]
          by_contra hne
          have hdisj := hT.disjoint_subtreeVerts_neighborSet c₁.2 c₂.2
            (fun h' ↦ hne (Subtype.ext h'))
          exact Set.disjoint_left.mp hdisj u₁.2 (Set.mem_of_eq_of_mem h12 u₂.2)
        · have h12 : u₁.1 = v₂.1 := by rw [← h_some_eV c₁ u₁, ← h_some_eV c₂ v₂, hu]
          by_contra hne
          have hdisj := hT.disjoint_subtreeVerts_neighborSet c₁.2 c₂.2
            (fun h' ↦ hne (Subtype.ext h'))
          exact Set.disjoint_left.mp hdisj u₁.2 (Set.mem_of_eq_of_mem h12 v₂.2)
      subst hc
      congr 1
      refine Subtype.ext ?_
      simp only [Sym2.eq_iff]
      rcases hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Subtype.ext (by rw [← h_some_eV c₁ u₁, ← h_some_eV c₁ u₂, hu]),
          Subtype.ext (by rw [← h_some_eV c₁ v₁, ← h_some_eV c₁ v₂, hv])⟩
      · exact Or.inr ⟨Subtype.ext (by rw [← h_some_eV c₁ u₁, ← h_some_eV c₁ v₂, hu]),
          Subtype.ext (by rw [← h_some_eV c₁ v₁, ← h_some_eV c₁ u₂, hv])⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : F.1.1.Adj a b := (mem_edgeFinsetClassical _ _).mp he
      have hTab : T.Adj (some a) (some b) := hab
      obtain ⟨c, ⟨hc, hac⟩, _⟩ := hT.existsUnique_child_mem_subtreeVerts (Option.some_ne_none a)
      have hbc := adj_mem_subtreeVerts_of_mem_subtreeVerts hT hc hac (Option.some_ne_none b) hTab
      refine ⟨⟨⟨c, hc⟩, ⟨s(⟨some a, hac⟩, ⟨some b, hbc⟩),
        (mem_edgeFinsetClassical _ _).mpr hTab⟩⟩, Subtype.ext ?_⟩
      simp only [fEdge, Sym2.map_mk]
      rfl
  let ePi := MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eV
  have hmp : MeasurePreserving ePi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eV
  rw [← hmp.lintegral_comp_emb ePi.measurableEmbedding]
  have hsplit : (fun p : (Σ c : T.neighborSet none, subtreeVerts T hT none c.1) → PhasePt ↦
      graphWeight w κ hκ F.1.1 (ePi p)) =
      fun p ↦ ∏ c : T.neighborSet none,
        graphWeight w κ hκ (subtreeGraph T hT none c.1) (fun x ↦ p ⟨c, x⟩) := by
    funext p
    simp only [graphWeight_def]
    have hv_eq : (∏ v : Fin N, w (ePi p v)) =
        ∏ c : T.neighborSet none, ∏ x : subtreeVerts T hT none c.1, w (p ⟨c, x⟩) := by
      rw [(Fintype.prod_equiv eV (fun z ↦ w (p z)) (fun v ↦ w (ePi p v)) fun z ↦ by
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]).symm,
        Fintype.prod_sigma]
    have he_eq : (∏ e ∈ F.1.1.edgeFinsetClassical, Sym2.lift ⟨fun u v ↦
          κ (ePi p u) (ePi p v), fun _ _ ↦ hκ _ _⟩ e) =
        ∏ c : T.neighborSet none, ∏ e ∈ (subtreeGraph T hT none c.1).edgeFinsetClassical,
          Sym2.lift ⟨fun u v ↦ κ (p ⟨c, u⟩) (p ⟨c, v⟩), fun _ _ ↦ hκ _ _⟩ e := by
      let lhsSym2 (e : Sym2 (Fin N)) : ℝ≥0∞ :=
        Sym2.lift ⟨fun u v ↦ κ (ePi p u) (ePi p v), fun _ _ ↦ hκ _ _⟩ e
      let rhsEdge : (Σ c : T.neighborSet none,
          (subtreeGraph T hT none c.1).edgeFinsetClassical) → ℝ≥0∞ := fun ⟨c, e⟩ ↦
        Sym2.lift ⟨fun u v ↦ κ (p ⟨c, u⟩) (p ⟨c, v⟩), fun _ _ ↦ hκ _ _⟩ e.1
      rw [← Finset.prod_coe_sort F.1.1.edgeFinsetClassical lhsSym2,
        (Fintype.prod_equiv eEdge rhsEdge (fun e ↦ lhsSym2 e.1) fun ⟨c, ⟨e', he'⟩⟩ ↦ by
          have heEdge : eEdge ⟨c, ⟨e', he'⟩⟩ = fEdge ⟨c, ⟨e', he'⟩⟩ :=
            Equiv.ofBijective_apply _ _ _
          rw [heEdge]
          induction e' using Sym2.ind with | _ u v =>
          dsimp only [rhsEdge, lhsSym2, fEdge]
          simp only [Sym2.map_mk, Sym2.lift_mk]
          have hu : ePi p (eV ⟨c, u⟩) = p ⟨c, u⟩ := by
            rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
          have hv : ePi p (eV ⟨c, v⟩) = p ⟨c, v⟩ := by
            rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
          rw [hu, hv]).symm, Fintype.prod_sigma]
      refine Fintype.prod_congr _ _ fun c ↦ ?_
      rw [Finset.prod_coe_sort]
    rw [hv_eq, he_eq, Finset.prod_mul_distrib]
  rw [hsplit]
  let g (c : T.neighborSet none) (q : subtreeVerts T hT none c.1 → PhasePt) : ℝ≥0∞ :=
    graphWeight w κ hκ (subtreeGraph T hT none c.1) q
  have hg : ∀ c : T.neighborSet none, Measurable (g c) :=
    fun c ↦ measurable_graphWeight hκ hw hκ_meas (subtreeGraph T hT none c.1)
  have hpi := lintegral_pi_prod_finset
    (fun c : T.neighborSet none ↦ subtreeVerts T hT none c.1) g hg Finset.univ
  have hpi_univ : (∫⁻ p : (Σ c : T.neighborSet none, subtreeVerts T hT none c.1) → PhasePt,
      ∏ c : T.neighborSet none, g c (fun x ↦ p ⟨c, x⟩)) =
      ∏ c : T.neighborSet none, ∫⁻ q : subtreeVerts T hT none c.1 → PhasePt, g c q := by
    let eAll : (Σ c : (Finset.univ : Finset (T.neighborSet none)),
        subtreeVerts T hT none c.1.1) ≃
        (Σ c : T.neighborSet none, subtreeVerts T hT none c.1) :=
      { toFun := fun p ↦ ⟨p.1.1, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, Finset.mem_univ _⟩, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmp2 := volume_measurePreserving_piCongrLeft (fun _ ↦ PhasePt) eAll
    rw [← hmp2.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ eAll).measurableEmbedding]
    let eFinsetUniv : ↥(Finset.univ : Finset (T.neighborSet none)) ≃ T.neighborSet none :=
      { toFun := fun i ↦ i.1
        invFun := fun c ↦ ⟨c, Finset.mem_univ _⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← hpi]
    refine lintegral_congr fun p ↦ ?_
    exact (Fintype.prod_equiv eFinsetUniv (fun i ↦ g i.1 (fun b ↦ p ⟨i, b⟩))
      (fun c ↦ g c (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ PhasePt) eAll) p ⟨c, x⟩))
      fun _ ↦ rfl).symm
  rw [hpi_univ]
  have hsub : ∀ c : T.neighborSet none,
      (∫⁻ q : subtreeVerts T hT none c.1 → PhasePt, g c q) =
      ∫⁻ q : Fin (canonLabel T hT none c.1).size → PhasePt,
        graphWeight w κ hκ (repTree (canonLabel T hT none c.1)) q := by
    intro c
    let c_sub : subtreeVerts T hT none c.1 := ⟨c.1, self_mem_subtreeVerts hT none c.1⟩
    have hceq : canonLabel (subtreeGraph T hT none c.1) (hT.isTree_subtreeGraph none c.1)
        c_sub c_sub = canonLabel (repTree (canonLabel T hT none c.1))
        (isTree_repTree (canonLabel T hT none c.1))
        ⟨0, (canonLabel T hT none c.1).size_pos⟩ ⟨0, (canonLabel T hT none c.1).size_pos⟩ := by
      rw [canonLabel_subtreeGraph, canonLabel_repTree (isCanon_canonLabel T hT none c.1)]
    obtain ⟨eIso⟩ := (canonLabel_eq_iff_nonempty_rootedTreeIso (hT.isTree_subtreeGraph none c.1)
      (isTree_repTree (canonLabel T hT none c.1))).mp hceq
    exact (lintegral_graphWeight_congr w κ hκ eIso.1).symm
  rw [Fintype.prod_congr _ _ hsub]
  let eN : T.neighborSet none ≃ T.neighborFinset none :=
    { toFun := fun c ↦ ⟨c.1, (mem_neighborFinset T none c.1).mpr c.2⟩
      invFun := fun c ↦ ⟨c.1, (mem_neighborFinset T none c.1).mp c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod_N : (∏ c : T.neighborSet none,
      ∫⁻ q : Fin (canonLabel T hT none c.1).size → PhasePt,
        graphWeight w κ hκ (repTree (canonLabel T hT none c.1)) q) =
      ∏ c ∈ T.neighborFinset none,
        ∫⁻ q : Fin (canonLabel T hT none c).size → PhasePt,
          graphWeight w κ hκ (repTree (canonLabel T hT none c)) q := by
    rw [← Finset.prod_coe_sort (T.neighborFinset none)]
    exact Fintype.prod_equiv eN (fun c : T.neighborSet none ↦
      ∫⁻ q : Fin (canonLabel T hT none c.1).size → PhasePt,
        graphWeight w κ hκ (repTree (canonLabel T hT none c.1)) q)
      (fun c : T.neighborFinset none ↦
        ∫⁻ q : Fin (canonLabel T hT none c.1).size → PhasePt,
          graphWeight w κ hκ (repTree (canonLabel T hT none c.1)) q) (fun _ ↦ rfl)
  rw [hprod_N]
  let val (τ : CanonTree) : ℝ≥0∞ :=
    ∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q
  have hprod := prod_finsupp_single_one_mul (T.neighborFinset none) (canonLabel T hT none)
    (fun τ k ↦ (val τ) ^ k) (fun τ ↦ pow_zero _) (fun τ a b ↦ pow_add _ a b)
  have hft_eq : forestType F =
      ∑ c ∈ T.neighborFinset none, Finsupp.single (canonLabel T hT none c) 1 := by
    rw [forestType]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp [T, mem_neighborFinset]
  rw [hft_eq]
  change (∏ c ∈ T.neighborFinset none, val (canonLabel T hT none c)) =
    (∑ c ∈ T.neighborFinset none, Finsupp.single (canonLabel T hT none c) 1).prod
      (fun τ k ↦ (val τ) ^ k)
  rw [hprod]
  exact Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm

/-- **Multi-Particle Forest Factorization (`\eqref{termforest}`)**:
for every `N : ℕ`, the `N`-particle integral of the rooted-forest sum factors into the canonical
tree multiplicity sum
`∑ n ∈ forestCounts N, ∏ τ ∈ n.support, (n τ)!⁻¹ * (treeTotalValue τ) ^ (n τ)`. -/
theorem multiParticle_integral_eq_sum_forestCounts {w : PhasePt → ℝ≥0∞}
    {κ : PhasePt → PhasePt → ℝ≥0∞} (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) (N : ℕ) :
    ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N *
      ∫⁻ p : Fin N → PhasePt,
        (∑ F : RootedForest (Fin N), graphWeight w κ hκ F.1.1 p) =
      ∑ n ∈ forestCounts N,
        ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) * (treeTotalValue w κ hκ τ) ^ (n τ) := by
  classical
  rw [lintegral_finsetSum _ fun F _ ↦ measurable_graphWeight hκ hw hκ_meas F.1.1,
    Finset.mul_sum]
  have hfib : (∑ F : RootedForest (Fin N),
      ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∫⁻ p : Fin N → PhasePt, graphWeight w κ hκ F.1.1 p) =
      ∑ n ∈ forestCounts N, ∑ F ∈ Finset.univ.filter (fun F : RootedForest (Fin N) ↦
        forestType F = n), ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N *
          ∫⁻ p : Fin N → PhasePt, graphWeight w κ hκ F.1.1 p := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro F _
    simpa using mem_forestCounts_iff.mpr (forestType_isCanon_and_sum F)
  rw [hfib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hconst : ∀ F ∈ Finset.univ.filter (fun F : RootedForest (Fin N) ↦ forestType F = n),
      ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∫⁻ p : Fin N → PhasePt, graphWeight w κ hκ F.1.1 p =
      ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∏ τ ∈ n.support,
        (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (n τ) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    rw [lintegral_rootedForest_eq_prod hκ hw hκ_meas F, hF.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard := card_rootedForest_with_forestType hn
  have hfilt : (Finset.univ.filter (fun F : RootedForest (Fin N) ↦ forestType F = n)).card =
      Nat.card {F : RootedForest (Fin N) // forestType F = n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfilt, hcard.2]
  let D := (∏ τ ∈ n.support, (symFactor τ) ^ (n τ)) * ∏ τ ∈ n.support, (n τ)!
  have hmul_D : ((N ! / D : ℕ) : ℝ≥0∞) * (N ! : ℝ≥0∞)⁻¹ = (D : ℝ≥0∞)⁻¹ := by
    have hEq : N ! = (N ! / D) * D := (Nat.div_mul_cancel hcard.1).symm
    have hD_top : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D
    have hq0 : N ! / D ≠ 0 := fun h ↦ by rw [h, zero_mul] at hEq; exact Nat.factorial_ne_zero N hEq
    calc
      ((N ! / D : ℕ) : ℝ≥0∞) * (N ! : ℝ≥0∞)⁻¹
          = ((N ! / D : ℕ) : ℝ≥0∞) * (((N ! / D * D : ℕ) : ℝ≥0∞))⁻¹ := by rw [← hEq]
      _ = ((N ! / D : ℕ) : ℝ≥0∞) * (((N ! / D : ℕ) : ℝ≥0∞)⁻¹ * (D : ℝ≥0∞)⁻¹) := by
          rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr hD_top) (Or.inl (ENNReal.natCast_ne_top _))]
      _ = (((N ! / D : ℕ) : ℝ≥0∞) * ((N ! / D : ℕ) : ℝ≥0∞)⁻¹) * (D : ℝ≥0∞)⁻¹ := by ring
      _ = 1 * (D : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hq0) (ENNReal.natCast_ne_top _)]
      _ = (D : ℝ≥0∞)⁻¹ := one_mul _
  have hD_inv : (D : ℝ≥0∞)⁻¹ =
      (∏ τ ∈ n.support, ((symFactor τ : ℝ≥0∞)⁻¹) ^ (n τ)) *
        ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) := by
    dsimp only [D]
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]
    have hprod_inv : ∀ (S : Finset CanonTree) (f : CanonTree → ℕ) (hf : ∀ τ ∈ S, f τ ≠ 0),
        ((∏ τ ∈ S, f τ : ℕ) : ℝ≥0∞)⁻¹ = ∏ τ ∈ S, ((f τ : ℝ≥0∞)⁻¹) := fun S f hf ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.prod_insert ha, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inl (ENNReal.natCast_ne_top _)),
          ih (fun τ hτ ↦ hf τ (Finset.mem_insert_of_mem hτ)), Finset.prod_insert ha]
    rw [hprod_inv n.support (fun τ ↦ (symFactor τ) ^ (n τ))
      (fun τ _ ↦ pow_ne_zero _ (symFactor_pos τ).ne'),
      hprod_inv n.support (fun τ ↦ (n τ)!) (fun τ _ ↦ Nat.factorial_ne_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Nat.cast_pow, ENNReal.inv_pow]
  have hN_pow : invTwoPi ^ N = ∏ τ ∈ n.support, (invTwoPi ^ τ.size) ^ (n τ) := by
    have hsum : N = ∑ τ ∈ n.support, n τ * τ.size := (mem_forestCounts_iff.mp hn).2.symm
    rw [hsum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← pow_mul, mul_comm]
  calc
    ((N ! / D : ℕ) : ℝ≥0∞) * (((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∏ τ ∈ n.support,
        (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (n τ))
        = (((N ! / D : ℕ) : ℝ≥0∞) * (N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∏ τ ∈ n.support,
            (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (n τ) := by ring
    _ = (D : ℝ≥0∞)⁻¹ * invTwoPi ^ N * ∏ τ ∈ n.support,
          (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (n τ) := by
        rw [hmul_D]
    _ = (∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹)) *
          ((∏ τ ∈ n.support, ((symFactor τ : ℝ≥0∞)⁻¹) ^ (n τ)) *
            (∏ τ ∈ n.support, (invTwoPi ^ τ.size) ^ (n τ)) *
            ∏ τ ∈ n.support,
              (∫⁻ q : Fin τ.size → PhasePt, graphWeight w κ hκ (repTree τ) q) ^ (n τ)) := by
        rw [hD_inv, hN_pow]; ring
    _ = ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) * (treeTotalValue w κ hκ τ) ^ (n τ) := by
        simp only [treeTotalValue_def, mul_pow, Finset.prod_mul_distrib]

/-- Determinant-backed bridge for `\eqref{termforest}`: when `κ_R : PhasePt → PhasePt → ℝ` is
symmetric, non-negative, and measurable, integrating the Gaudin-type determinant
`(1 + outLapMatrix (Matrix.of fun i j ↦ κ_R (p i) (p j))).det` against `∏ v, w (p v)` yields the
same canonical-tree forest sum. -/
theorem multiParticle_det_integral_eq_sum_forestCounts {w : PhasePt → ℝ≥0∞}
    {κ_R : PhasePt → PhasePt → ℝ} (hκ_sym : ∀ p q, κ_R p q = κ_R q p)
    (hκ_nonneg : ∀ p q, 0 ≤ κ_R p q) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ_R)) (N : ℕ) :
    ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N * ∫⁻ p : Fin N → PhasePt, (∏ v : Fin N, w (p v)) *
        ENNReal.ofReal ((1 + outLapMatrix (Matrix.of fun i j ↦ κ_R (p i) (p j))).det) =
      ∑ n ∈ forestCounts N, ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) *
        (treeTotalValue w (fun p q ↦ ENNReal.ofReal (κ_R p q))
          (fun p q ↦ congrArg ENNReal.ofReal (hκ_sym p q)) τ) ^ (n τ) := by
  let κ := fun p q ↦ ENNReal.ofReal (κ_R p q)
  have hκ : ∀ p q, κ p q = κ q p := fun p q ↦ congrArg ENNReal.ofReal (hκ_sym p q)
  have hκm : Measurable (Function.uncurry κ) := ENNReal.measurable_ofReal.comp hκ_meas
  have heq : (fun p : Fin N → PhasePt ↦ (∏ v : Fin N, w (p v)) *
      ENNReal.ofReal ((1 + outLapMatrix (Matrix.of fun i j ↦ κ_R (p i) (p j))).det)) =
      fun p ↦ ∑ F : RootedForest (Fin N), graphWeight w κ hκ F.1.1 p := by
    funext p
    rw [det_one_add_outLapMatrix_eq_rootedForestWeightSum _ (fun i j ↦ hκ_sym (p i) (p j)),
      rootedForestWeightSum_def, ENNReal.ofReal_sum_of_nonneg (fun F _ ↦ Finset.prod_nonneg
        fun e _ ↦ by induction e using Sym2.ind with | _ a b => exact hκ_nonneg _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [graphWeight_def]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ by
      induction e using Sym2.ind with | _ a b => exact hκ_nonneg _ _)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => rfl
  rw [heq]
  exact multiParticle_integral_eq_sum_forestCounts hκ hw hκm N

/-- Extended-nonnegative exponential series `∑' k, (k ! : ℝ≥0∞)⁻¹ * x ^ k`. -/
@[expose] noncomputable def expENN (x : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ((k ! : ℝ≥0∞)⁻¹) * x ^ k

@[simp] theorem expENN_zero : expENN 0 = 1 := by
  rw [expENN, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_prod.symm

/-- Multiplicative law `expENN (a + b) = expENN a * expENN b` on `ℝ≥0∞`. -/
theorem expENN_add (a b : ℝ≥0∞) : expENN (a + b) = expENN a * expENN b := by
  rw [expENN, expENN, expENN, ennreal_tsum_mul_tsum]
  have hterm : ∀ k : ℕ, ((k ! : ℝ≥0∞)⁻¹) * (a + b) ^ k =
      ∑ p ∈ Finset.antidiagonal k,
        (((p.1 ! : ℝ≥0∞)⁻¹) * a ^ p.1) * (((p.2 ! : ℝ≥0∞)⁻¹) * b ^ p.2) := fun k ↦ by
    rw [add_pow, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hfact : ((k ! : ℝ≥0∞)⁻¹) * (k.choose m : ℝ≥0∞) =
        ((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹) := by
      have hmul : (m ! * (k - m)! * k.choose m : ℕ) = k ! := by
        rw [← Nat.choose_mul_factorial_mul_factorial hmk]; ring
      have hmulE : (m ! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞) * (k.choose m : ℝ≥0∞) = (k ! : ℝ≥0∞) := by
        exact_mod_cast hmul
      have hm0 : (m ! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hkm0 : ((k - m)! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
      have hk0 : (k ! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h1 : ((m ! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞)) *
          (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹)) = 1 := by
        calc
          ((m ! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞)) * (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹))
              = ((m ! : ℝ≥0∞) * (m ! : ℝ≥0∞)⁻¹) *
                  (((k - m)! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞)⁻¹) := by ring
          _ = 1 * 1 := by
              rw [ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _),
                ENNReal.mul_inv_cancel hkm0 (ENNReal.natCast_ne_top _)]
          _ = 1 := mul_one 1
      calc
        ((k ! : ℝ≥0∞)⁻¹) * (k.choose m : ℝ≥0∞)
            = ((k ! : ℝ≥0∞)⁻¹) * (k.choose m : ℝ≥0∞) *
                (((m ! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞)) *
                  (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹))) := by rw [h1, mul_one]
        _ = ((k ! : ℝ≥0∞)⁻¹ * ((m ! : ℝ≥0∞) * ((k - m)! : ℝ≥0∞) * (k.choose m : ℝ≥0∞))) *
              (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹)) := by ring
        _ = ((k ! : ℝ≥0∞)⁻¹ * (k ! : ℝ≥0∞)) *
              (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹)) := by rw [hmulE]
        _ = ((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.inv_mul_cancel hk0 (ENNReal.natCast_ne_top _), one_mul]
    calc
      ((k ! : ℝ≥0∞)⁻¹) * (a ^ m * b ^ (k - m) * (k.choose m : ℝ≥0∞))
          = (((k ! : ℝ≥0∞)⁻¹) * (k.choose m : ℝ≥0∞)) * (a ^ m * b ^ (k - m)) := by ring
      _ = (((m ! : ℝ≥0∞)⁻¹) * (((k - m)! : ℝ≥0∞)⁻¹)) * (a ^ m * b ^ (k - m)) := by rw [hfact]
      _ = (((m ! : ℝ≥0∞)⁻¹) * a ^ m) * (((k - m)! : ℝ≥0∞)⁻¹ * b ^ (k - m)) := by ring
  simp_rw [hterm]
  let e : (Σ k : ℕ, ↥(Finset.antidiagonal k)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨_, p⟩ ↦ p.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨k, ⟨p, hp⟩⟩ ↦ by
        have hk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        subst hk; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k,
      (((p.1 ! : ℝ≥0∞)⁻¹) * a ^ p.1) * (((p.2 ! : ℝ≥0∞)⁻¹) * b ^ p.2) =
      ∑' x : (Σ k : ℕ, ↥(Finset.antidiagonal k)),
        (((x.2.1.1 ! : ℝ≥0∞)⁻¹) * a ^ x.2.1.1) * (((x.2.1.2 ! : ℝ≥0∞)⁻¹) * b ^ x.2.1.2) := by
    rw [tsum_sigma']
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.antidiagonal k), tsum_fintype]
  rw [hsig, ← Equiv.tsum_eq e.symm]
  exact tsum_congr fun _ ↦ rfl

theorem expENN_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ≥0∞) :
    expENN (∑ i ∈ S, f i) = ∏ i ∈ S, expENN (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, expENN_add, ih]

private lemma expENN_sum_eq_tsum_finsupp (S : Finset CanonTree) (f : CanonTree → ℝ≥0∞) :
    expENN (∑ τ ∈ S, f τ) =
      ∑' n : {n : CanonTree →₀ ℕ // n.support ⊆ S},
        ∏ τ ∈ n.1.support, (((n.1 τ)! : ℝ≥0∞)⁻¹) * (f τ) ^ (n.1 τ) := by
  classical
  let g (τ : CanonTree) (k : ℕ) : ℝ≥0∞ := ((k ! : ℝ≥0∞)⁻¹) * (f τ) ^ k
  have hg0 : ∀ τ, g τ 0 = 1 := fun τ ↦ by simp [g]
  have hprod_tsum : ∏ τ ∈ S, expENN (f τ) =
      ∑' u : ↥S → ℕ, ∏ τ : ↥S, g τ.1 (u τ) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      rw [tsum_fintype]
      simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, expENN, ennreal_tsum_mul_tsum]
      let eIns : (ℕ × (↥s → ℕ)) ≃ (↥(insert a s) → ℕ) :=
        { toFun := fun ⟨k, ψ⟩ τ ↦
            if hτ : τ.1 = a then k
            else ψ ⟨τ.1, (Finset.mem_insert.mp τ.2).resolve_left hτ⟩
          invFun := fun u ↦ ⟨u ⟨a, Finset.mem_insert_self a s⟩,
            fun τ ↦ u ⟨τ.1, Finset.mem_insert_of_mem τ.2⟩⟩
          left_inv := fun ⟨k, ψ⟩ ↦ Prod.ext (by simp) (funext fun τ ↦ by
            have hne : τ.1 ≠ a := fun h ↦ ha (h ▸ τ.2)
            simp [hne])
          right_inv := fun u ↦ funext fun ⟨τ, hτ⟩ ↦ by
            by_cases h : τ = a
            · subst h; simp
            · simp [h] }
      rw [← Equiv.tsum_eq eIns.symm]
      refine tsum_congr fun u ↦ ?_
      let eSub : Unit ⊕ ↥s ≃ ↥(insert a s) :=
        { toFun := fun | Sum.inl () => ⟨a, Finset.mem_insert_self a s⟩
                       | Sum.inr τ => ⟨τ.1, Finset.mem_insert_of_mem τ.2⟩
          invFun := fun ⟨τ, hτ⟩ ↦ if h : τ = a then Sum.inl ()
            else Sum.inr ⟨τ, (Finset.mem_insert.mp hτ).resolve_left h⟩
          left_inv := fun | Sum.inl () => by simp
                          | Sum.inr ⟨τ, hτ⟩ => by
                              have hne : τ ≠ a := fun h ↦ ha (h ▸ hτ); simp [hne]
          right_inv := fun ⟨τ, hτ⟩ ↦ by by_cases h : τ = a <;> simp [h] }
      let lhsSub : Unit ⊕ ↥s → ℝ≥0∞ := fun
        | Sum.inl () => g a (u ⟨a, Finset.mem_insert_self a s⟩)
        | Sum.inr τ => g τ.1 (u ⟨τ.1, Finset.mem_insert_of_mem τ.2⟩)
      rw [← Fintype.prod_equiv eSub lhsSub (fun τ : ↥(insert a s) ↦ g τ.1 (u τ))
          (fun | Sum.inl () => rfl | Sum.inr τ => rfl),
        Fintype.prod_sum_type]
      simp [lhsSub, eIns, g]
  let eFin : (↥S → ℕ) ≃ {n : CanonTree →₀ ℕ // n.support ⊆ S} :=
    { toFun := fun u ↦
        ⟨Finsupp.onFinset S (fun τ ↦ if h : τ ∈ S then u ⟨τ, h⟩ else 0)
          (fun _ hx ↦ by by_contra hnot; simp [hnot] at hx),
          Finsupp.support_onFinset_subset⟩
      invFun := fun n τ ↦ n.1 τ.1
      left_inv := fun u ↦ funext fun τ ↦ by simp [Finsupp.onFinset_apply, τ.2]
      right_inv := fun n ↦ Subtype.ext <| Finsupp.ext fun τ ↦ by
        by_cases hτ : τ ∈ S
        · simp [Finsupp.onFinset_apply, hτ]
        · have hn0 : n.1 τ = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hτ (n.2 h))
          simp [Finsupp.onFinset_apply, hτ, hn0] }
  rw [expENN_sum, hprod_tsum, ← Equiv.tsum_eq eFin]
  refine tsum_congr fun u ↦ ?_
  have hsub : (eFin u).1.support ⊆ S := (eFin u).2
  symm
  rw [Finset.prod_subset hsub (fun τ _ hτ ↦ by
    rw [Finsupp.notMem_support_iff.mp hτ]; exact hg0 τ),
    ← Finset.prod_coe_sort S]
  refine Fintype.prod_congr _ _ fun τ ↦ ?_
  change g τ.1 (eFin.symm (eFin u) τ) = g τ.1 (u τ)
  rw [eFin.symm_apply_apply]

private lemma expENN_iSup_of_monotone {a : ℕ → ℝ≥0∞} (ha : Monotone a) :
    expENN (⨆ M : ℕ, a M) = ⨆ M : ℕ, expENN (a M) := by
  refine le_antisymm ?_ (iSup_le fun M ↦ ?_)
  · have hpow : ∀ k : ℕ, (⨆ M : ℕ, a M) ^ k = ⨆ M : ℕ, (a M) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        refine le_antisymm ?_ (iSup_le fun M ↦ ?_)
        · rw [ENNReal.iSup_mul]
          refine iSup_le fun (i : ℕ) ↦ ?_
          have hmul_i : (a i) ^ k * (⨆ j : ℕ, a j) = ⨆ j : ℕ, (a i) ^ k * a j :=
            ENNReal.mul_iSup _ _
          rw [hmul_i]
          refine iSup_le fun (j : ℕ) ↦ ?_
          calc
            (a i) ^ k * a j ≤ (a (max i j)) ^ k * a (max i j) :=
              mul_le_mul' (pow_le_pow_left' (ha (le_max_left i j)) k) (ha (le_max_right i j))
            _ = (a (max i j)) ^ (k + 1) := (pow_succ _ _).symm
            _ ≤ ⨆ M : ℕ, (a M) ^ (k + 1) := le_iSup (fun M ↦ (a M) ^ (k + 1)) (max i j)
        · rw [pow_succ]
          exact mul_le_mul' (le_iSup (fun i : ℕ ↦ (a i) ^ k) M) (le_iSup a M)
    rw [expENN, tsum_eq_iSup_sum (f := fun k : ℕ ↦ ((k ! : ℝ≥0∞)⁻¹) * (⨆ M : ℕ, a M) ^ k)]
    refine iSup_le fun s ↦ ?_
    have hcomm : (∑ k ∈ s, ((k ! : ℝ≥0∞)⁻¹) * ⨆ M : ℕ, (a M) ^ k) =
        ⨆ M : ℕ, ∑ k ∈ s, ((k ! : ℝ≥0∞)⁻¹) * (a M) ^ k := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih =>
        have hmul_b : ((b ! : ℝ≥0∞)⁻¹) * (⨆ M : ℕ, (a M) ^ b) =
            ⨆ M : ℕ, ((b ! : ℝ≥0∞)⁻¹) * (a M) ^ b := ENNReal.mul_iSup _ _
        rw [Finset.sum_insert hb, ih, hmul_b]
        refine le_antisymm ?_ (iSup_le fun M ↦ ?_)
        · rw [ENNReal.iSup_add]
          refine iSup_le fun (i : ℕ) ↦ ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun (j : ℕ) ↦ le_trans ?_
            (le_iSup (fun M : ℕ ↦ ∑ k ∈ insert b t, ((k ! : ℝ≥0∞)⁻¹) * (a M) ^ k) (max i j))
          rw [Finset.sum_insert hb]
          refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
          · gcongr; exact ha (le_max_left i j)
          · gcongr; exact ha (le_max_right i j)
        · rw [Finset.sum_insert hb]
          exact add_le_add (le_iSup (fun M : ℕ ↦ ((b ! : ℝ≥0∞)⁻¹) * (a M) ^ b) M)
            (le_iSup (fun M : ℕ ↦ ∑ k ∈ t, ((k ! : ℝ≥0∞)⁻¹) * (a M) ^ k) M)
    simp_rw [hpow]
    rw [hcomm]
    exact iSup_le fun M ↦ le_trans (sum_le_tsum s) (le_iSup (fun M ↦ expENN (a M)) M)
  · refine tsum_le_tsum fun k ↦ ?_
    gcongr
    exact le_iSup a M

private lemma tsum_canon_eq_iSup_canonTreesUpTo (f : CanonTree → ℝ≥0∞) :
    ∑' τ : {τ : CanonTree // τ.IsCanon}, f τ.1 =
      ⨆ M : ℕ, ∑ τ ∈ canonTreesUpTo M, f τ := by
  let emb (M : ℕ) : ↥(canonTreesUpTo M) ↪ {τ : CanonTree // τ.IsCanon} :=
    ⟨fun τ ↦ ⟨τ.1, (mem_canonTreesUpTo_iff.mp τ.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {τ : CanonTree // τ.IsCanon} ↦ x.1) h)⟩
  let s : ℕ → Finset {τ : CanonTree // τ.IsCanon} := fun M ↦
    Finset.map (emb M) (canonTreesUpTo M).attach
  have hs : ∀ t : Finset {τ : CanonTree // τ.IsCanon}, ∃ M, t ⊆ s M := fun t ↦ by
    refine ⟨t.sup (fun τ ↦ τ.1.size), fun τ hτ ↦ ?_⟩
    simp only [s, emb, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨⟨τ.1, mem_canonTreesUpTo_iff.mpr
      ⟨τ.2, Finset.le_sup (f := fun σ : {τ : CanonTree // τ.IsCanon} ↦ σ.1.size) hτ⟩⟩,
      Subtype.ext rfl⟩
  rw [tsum_eq_iSup_sum' s hs]
  refine iSup_congr fun M ↦ ?_
  simp only [s, emb, Finset.sum_map]
  exact Finset.sum_attach (canonTreesUpTo M) f

private lemma mono_sum_canonTreesUpTo (f : CanonTree → ℝ≥0∞) :
    Monotone fun M : ℕ ↦ ∑ τ ∈ canonTreesUpTo M, f τ := fun _ _ hM ↦
  Finset.sum_le_sum_of_subset fun _ hτ ↦ mem_canonTreesUpTo_iff.mpr
    ⟨(mem_canonTreesUpTo_iff.mp hτ).1, (mem_canonTreesUpTo_iff.mp hτ).2.trans hM⟩

private lemma expENN_tsum_canon_eq_tsum_finsupp (f : CanonTree → ℝ≥0∞) :
    expENN (∑' τ : {τ : CanonTree // τ.IsCanon}, f τ.1) =
      ∑' n : {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon},
        ∏ τ ∈ n.1.support, (((n.1 τ)! : ℝ≥0∞)⁻¹) * (f τ) ^ (n.1 τ) := by
  classical
  let term (n : CanonTree →₀ ℕ) : ℝ≥0∞ :=
    ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) * (f τ) ^ (n τ)
  have hRHS_sup : ∑' n : {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon}, term n.1 =
      ⨆ M : ℕ, expENN (∑ τ ∈ canonTreesUpTo M, f τ) := by
    refine le_antisymm ?_ (iSup_le fun M ↦ ?_)
    · rw [tsum_eq_iSup_sum (f := fun n : {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon} ↦
        term n.1)]
      refine iSup_le fun T ↦ ?_
      let M := T.sup fun n ↦ n.1.support.sup CanonTree.size
      have hsub : ∀ n ∈ T, n.1.support ⊆ canonTreesUpTo M := fun n hn τ hτ ↦
        mem_canonTreesUpTo_iff.mpr ⟨n.2 τ hτ,
          (Finset.le_sup (f := CanonTree.size) hτ).trans
            (Finset.le_sup (f := fun m : {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon} ↦
              m.1.support.sup CanonTree.size) hn)⟩
      let inj : T → {n : CanonTree →₀ ℕ // n.support ⊆ canonTreesUpTo M} :=
        fun n ↦ ⟨n.1.1, hsub n.1 n.2⟩
      have hinj : Function.Injective inj := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : {n : CanonTree →₀ ℕ //
          n.support ⊆ canonTreesUpTo M} ↦ x.1) h))
      calc
        ∑ n ∈ T, term n.1 = ∑ n : T, term (inj n).1 := (Finset.sum_coe_sort T _).symm
        _ = ∑' n : T, term (inj n).1 := (tsum_fintype _).symm
        _ ≤ ∑' n : {n : CanonTree →₀ ℕ // n.support ⊆ canonTreesUpTo M}, term n.1 :=
            tsum_comp_le_tsum_of_injective hinj (fun n ↦ term n.1)
        _ = expENN (∑ τ ∈ canonTreesUpTo M, f τ) := (expENN_sum_eq_tsum_finsupp _ f).symm
        _ ≤ ⨆ M : ℕ, expENN (∑ τ ∈ canonTreesUpTo M, f τ) :=
            le_iSup (fun M ↦ expENN (∑ τ ∈ canonTreesUpTo M, f τ)) M
    · rw [expENN_sum_eq_tsum_finsupp]
      let inj : {n : CanonTree →₀ ℕ // n.support ⊆ canonTreesUpTo M} →
          {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon} :=
        fun n ↦ ⟨n.1, fun _ hτ ↦ (mem_canonTreesUpTo_iff.mp (n.2 hτ)).1⟩
      have hinj : Function.Injective inj := fun _ _ h ↦
        Subtype.ext (congrArg (fun x : {n : CanonTree →₀ ℕ //
          ∀ τ ∈ n.support, τ.IsCanon} ↦ x.1) h)
      exact tsum_comp_le_tsum_of_injective hinj (fun n ↦
        ∏ τ ∈ n.1.support, (((n.1 τ)! : ℝ≥0∞)⁻¹) * (f τ) ^ (n.1 τ))
  rw [hRHS_sup, tsum_canon_eq_iSup_canonTreesUpTo,
    expENN_iSup_of_monotone (mono_sum_canonTreesUpTo f)]

/-- **Exponential Resummation via Increasing Tree-Size Cutoff (`\eqref{eq:ZlimiN}`)**:
the grand-canonical partition series equals `⨆ M, expENN (∑ τ ∈ canonTreesUpTo M, V_τ)`. -/
theorem partitionSeries_eq_iSup_exp {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) :
    (∑' N : ℕ, ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N *
        ∫⁻ p : Fin N → PhasePt, (∑ F : RootedForest (Fin N), graphWeight w κ hκ F.1.1 p)) =
      ⨆ M : ℕ, expENN (∑ τ ∈ canonTreesUpTo M, treeTotalValue w κ hκ τ) := by
  classical
  simp_rw [multiParticle_integral_eq_sum_forestCounts hκ hw hκ_meas]
  let term (n : CanonTree →₀ ℕ) : ℝ≥0∞ :=
    ∏ τ ∈ n.support, (((n τ)! : ℝ≥0∞)⁻¹) * (treeTotalValue w κ hκ τ) ^ (n τ)
  let e : (Σ N : ℕ, ↥(forestCounts N)) ≃
      {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon} :=
    { toFun := fun ⟨_, n⟩ ↦ ⟨n.1, (mem_forestCounts_iff.mp n.2).1⟩
      invFun := fun ⟨n, hn⟩ ↦ ⟨n.sum (fun τ k ↦ k * τ.size),
        ⟨n, mem_forestCounts_iff.mpr ⟨hn, rfl⟩⟩⟩
      left_inv := fun ⟨N, ⟨n, hn⟩⟩ ↦ by
        have hN := (mem_forestCounts_iff.mp hn).2
        subst hN; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : ∑' N : ℕ, ∑ n ∈ forestCounts N, term n =
      ∑' x : (Σ N : ℕ, ↥(forestCounts N)), term x.2.1 := by
    rw [tsum_sigma']
    refine tsum_congr fun N ↦ ?_
    rw [← Finset.sum_coe_sort (forestCounts N), tsum_fintype]
  rw [hsig, ← Equiv.tsum_eq e.symm]
  change (∑' n : {n : CanonTree →₀ ℕ // ∀ τ ∈ n.support, τ.IsCanon}, term n.1) = _
  rw [← expENN_tsum_canon_eq_tsum_finsupp, tsum_canon_eq_iSup_canonTreesUpTo,
    expENN_iSup_of_monotone (mono_sum_canonTreesUpTo (treeTotalValue w κ hκ))]

/-- **Exponential Resummation over All Canonical Trees (`\eqref{eq:ZlimiN}`)**:
the grand-canonical partition series equals `expENN (∑' τ : {τ // τ.IsCanon}, treeTotalValue τ)`. -/
theorem partitionSeries_eq_exp_tsum {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) :
    (∑' N : ℕ, ((N ! : ℝ≥0∞)⁻¹) * invTwoPi ^ N *
        ∫⁻ p : Fin N → PhasePt, (∑ F : RootedForest (Fin N), graphWeight w κ hκ F.1.1 p)) =
      expENN (∑' τ : {τ : CanonTree // τ.IsCanon}, treeTotalValue w κ hκ τ.1) := by
  rw [partitionSeries_eq_iSup_exp hκ hw hκ_meas, tsum_canon_eq_iSup_canonTreesUpTo,
    expENN_iSup_of_monotone (mono_sum_canonTreesUpTo (treeTotalValue w κ hκ))]

/-- Rooted tree generating function `Y(p₀) = w(p₀) * ∑' τ : IsCanon, V_τ(p₀)` from Eq. `(1271)`.
-/
noncomputable def treeGeneratingFun (w : PhasePt → ℝ≥0∞)
    (κ : PhasePt → PhasePt → ℝ≥0∞) (hκ : ∀ p q, κ p q = κ q p) (p₀ : PhasePt) : ℝ≥0∞ :=
  w p₀ * ∑' τ : {τ : CanonTree // τ.IsCanon}, treeRootedValue w κ hκ τ.1 p₀

theorem treeGeneratingFun_def (w : PhasePt → ℝ≥0∞)
    (κ : PhasePt → PhasePt → ℝ≥0∞) (hκ : ∀ p q, κ p q = κ q p) (p₀ : PhasePt) :
    treeGeneratingFun w κ hκ p₀ =
      w p₀ * ∑' τ : {τ : CanonTree // τ.IsCanon}, treeRootedValue w κ hκ τ.1 p₀ := by
  rfl

theorem measurable_treeGeneratingFun {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) :
    Measurable (treeGeneratingFun w κ hκ) := by
  unfold treeGeneratingFun
  refine hw.mul ?_
  have htsum : (fun p₀ ↦ ∑' τ : {τ : CanonTree // τ.IsCanon},
      treeRootedValue w κ hκ τ.1 p₀) =
      fun p₀ ↦ ⨆ M : ℕ, ∑ τ ∈ canonTreesUpTo M, treeRootedValue w κ hκ τ p₀ :=
    funext fun p₀ ↦ tsum_canon_eq_iSup_canonTreesUpTo (fun τ ↦ treeRootedValue w κ hκ τ p₀)
  rw [htsum]
  exact Measurable.iSup fun M ↦
    Finset.measurable_sum _ fun τ _ ↦ measurable_treeRootedValue hκ hw hκ_meas τ

/-- **Schwinger–Dyson Tree Generating Equation (`\eqref{Yequation}`)**:
`Y(p₀) = w(p₀) * expENN (invTwoPi * ∫⁻ q, κ p₀ q * Y q)`. -/
theorem treeGeneratingFun_schwingerDyson {w : PhasePt → ℝ≥0∞} {κ : PhasePt → PhasePt → ℝ≥0∞}
    (hκ : ∀ p q, κ p q = κ q p) (hw : Measurable w)
    (hκ_meas : Measurable (Function.uncurry κ)) (p₀ : PhasePt) :
    treeGeneratingFun w κ hκ p₀ =
      w p₀ * expENN (invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * treeGeneratingFun w κ hκ q) := by
  classical
  have _ : Countable CanonTree := countable_canonTree
  let childInt (τ : CanonTree) : ℝ≥0∞ :=
    invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * (w q * treeRootedValue w κ hκ τ q)
  have hton : (invTwoPi * ∫⁻ q : PhasePt, κ p₀ q * treeGeneratingFun w κ hκ q) =
      ∑' τ : {τ : CanonTree // τ.IsCanon}, childInt τ.1 := by
    have hm_term : ∀ τ : {τ : CanonTree // τ.IsCanon},
        AEMeasurable (fun q : PhasePt ↦ κ p₀ q * (w q * treeRootedValue w κ hκ τ.1 q)) volume :=
      fun τ ↦ ((hκ_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hw.mul (measurable_treeRootedValue hκ hw hκ_meas τ.1))).aemeasurable
    have hfun : (fun q : PhasePt ↦ κ p₀ q * treeGeneratingFun w κ hκ q) =
        fun q ↦ ∑' τ : {τ : CanonTree // τ.IsCanon},
          κ p₀ q * (w q * treeRootedValue w κ hκ τ.1 q) := by
      funext q
      rw [treeGeneratingFun_def, ← mul_assoc, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ ↦ mul_assoc _ _ _
    rw [hfun, lintegral_tsum hm_term]
    exact (ENNReal.tsum_mul_left).symm
  let eTreeFinsupp : {τ : CanonTree // τ.IsCanon} ≃
      {n : CanonTree →₀ ℕ // ∀ c ∈ n.support, c.IsCanon} :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        ⟨match τ with | .node cs => multisetToFinsupp (cs : Multiset CanonTree), by
          cases τ with | node cs =>
          rw [CanonTree.isCanon_node] at hτ
          intro c hc
          rw [Finsupp.mem_support_iff, multisetToFinsupp_apply, ← Nat.pos_iff_ne_zero,
            Multiset.count_pos, Multiset.mem_coe] at hc
          exact hτ.2 c hc⟩
      invFun := fun ⟨n, hn⟩ ↦
        ⟨CanonTree.node ((finsuppToMultiset n).sort (· ≤ ·)), by
          rw [CanonTree.isCanon_node]
          refine ⟨Multiset.pairwise_sort _ _, fun c hc ↦ ?_⟩
          rw [← Multiset.mem_coe, Multiset.sort_eq] at hc
          by_contra hncan
          have h0 : (finsuppToMultiset n).count c = 0 := by
            rw [count_finsuppToMultiset, Finsupp.notMem_support_iff.mp (fun h ↦ hncan (hn c h))]
          exact Multiset.count_eq_zero.mp h0 hc⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| by
        cases τ with | node cs =>
        dsimp only
        congr 1
        rw [finsuppToMultiset_multisetToFinsupp]
        have hsort := Multiset.coe_eq_coe.mp (Multiset.sort_eq (cs : Multiset CanonTree) (· ≤ ·))
        exact hsort.eq_of_pairwise' (Multiset.pairwise_sort _ _) (CanonTree.isCanon_node.mp hτ).1
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [Multiset.sort_eq, multisetToFinsupp_finsuppToMultiset] }
  have hval_n : ∀ n : {n : CanonTree →₀ ℕ // ∀ c ∈ n.support, c.IsCanon},
      treeRootedValue w κ hκ (eTreeFinsupp.symm n).1 p₀ =
        ∏ c ∈ n.1.support, (((n.1 c)! : ℝ≥0∞)⁻¹) * (childInt c) ^ (n.1 c) := fun n ↦ by
    let cs := (finsuppToMultiset n.1).sort (· ≤ ·)
    have hcs : (CanonTree.node cs).IsCanon := (eTreeFinsupp.symm n).2
    change treeRootedValue w κ hκ (.node cs) p₀ = _
    rw [treeRootedValue_node hκ hw hκ_meas hcs p₀]
    have hms : (cs : Multiset CanonTree) = finsuppToMultiset n.1 := Multiset.sort_eq _ _
    have hsupp : cs.toFinset = n.1.support := by
      ext c
      rw [List.mem_toFinset, ← Multiset.mem_coe, hms, ← Multiset.count_pos,
        count_finsuppToMultiset, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
    have hprod_fac : (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) =
        ∏ c ∈ n.1.support, (((n.1 c)! : ℝ≥0∞)⁻¹) := by
      rw [hsupp]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [hms, count_finsuppToMultiset]
    have hprod_child : (cs.map childInt).prod = ∏ c ∈ n.1.support, (childInt c) ^ (n.1 c) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hms, finsuppToMultiset,
        multiset_map_prod_finset]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [Multiset.map_replicate, Multiset.prod_replicate]
    change (∏ s ∈ cs.toFinset, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) *
        (cs.map childInt).prod = _
    rw [hprod_fac, hprod_child, ← Finset.prod_mul_distrib]
  rw [treeGeneratingFun_def, hton, expENN_tsum_canon_eq_tsum_finsupp,
    ← Equiv.tsum_eq eTreeFinsupp.symm]
  congr 1
  exact tsum_congr hval_n

/-- Counterexample demonstrating the typo on line 1296 of `arXiv:2312.14855v1`
(`\eqref{Yequation}`): placing `(2π)⁻¹` outside the `n`-th power yields `(2π)⁻¹` instead of `1`
even for non-interacting (`κ = 0`) particles with compactly supported unit Boltzmann weight at
`(0, 0)`. -/
theorem yEquation_intermediate_step_counterexample :
    let w₀ : PhasePt → ℝ≥0∞ := fun p ↦ if |p.1| ≤ 1 ∧ |p.2| ≤ 1 then 1 else 0
    let κ₀ : PhasePt → PhasePt → ℝ≥0∞ := fun _ _ ↦ 0
    let Y₀ := treeGeneratingFun w₀ κ₀ (fun _ _ ↦ rfl)
    Y₀ (0, 0) = 1 ∧
      (w₀ (0, 0) * ∑' n : ℕ, invTwoPi * ((n ! : ℝ≥0∞)⁻¹) *
        (∫⁻ q : PhasePt, κ₀ (0, 0) q * Y₀ q) ^ n) = invTwoPi ∧
      invTwoPi ≠ 1 := by
  intro w₀ κ₀ Y₀
  have hY : Y₀ (0, 0) = 1 := by
    have hw0 : w₀ (0, 0) = 1 := by simp [w₀]
    have hset : MeasurableSet {p : PhasePt | |p.1| ≤ 1 ∧ |p.2| ≤ 1} :=
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
    have hm_w0 : Measurable w₀ := Measurable.ite hset measurable_const measurable_const
    have hSD := treeGeneratingFun_schwingerDyson (w := w₀) (κ := κ₀) (fun _ _ ↦ rfl)
      hm_w0 measurable_const (0, 0)
    change Y₀ (0, 0) = _ at hSD
    rw [hSD, hw0]
    simp [κ₀]
  have hbad : (w₀ (0, 0) * ∑' n : ℕ, invTwoPi * ((n ! : ℝ≥0∞)⁻¹) *
      (∫⁻ q : PhasePt, κ₀ (0, 0) q * Y₀ q) ^ n) = invTwoPi := by
    have hw0 : w₀ (0, 0) = 1 := by simp [w₀]
    simp only [hw0, κ₀, zero_mul, lintegral_zero, one_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  exact ⟨hY, hbad, invTwoPi_ne_one⟩

/-!
### 5. Small-Particle Sanity Checks (`1particle.pdf`–`3particle.pdf`, `partition_integrated.pdf`)
-/

/-- Exact count `(N + 1) ^ (N - 1)` of rooted forests on `Fin N`. -/
theorem card_rootedForest_fin (N : ℕ) :
    Fintype.card (RootedForest (Fin N)) = (N + 1) ^ (N - 1) := by
  classical
  let _ : Fintype {T : SimpleGraph (Option (Fin N)) // T.IsTree} := Fintype.ofFinite _
  rw [Fintype.card_congr rootedForestEquivTreeOption, fintypeCard_isTree, Fintype.card_option,
    Fintype.card_fin]
  simp

theorem card_rootedForest_fin1 : Fintype.card (RootedForest (Fin 1)) = 1 := by
  simpa using card_rootedForest_fin 1

theorem card_rootedForest_fin2 : Fintype.card (RootedForest (Fin 2)) = 3 := by
  simpa using card_rootedForest_fin 2

theorem card_rootedForest_fin3 : Fintype.card (RootedForest (Fin 3)) = 16 := by
  simpa using card_rootedForest_fin 3

/-- Symmetry factor of the single-vertex canonical tree `.node []` is `1`. -/
theorem symFactor_node_nil : symFactor (.node []) = 1 := by
  have h : (CanonTree.node []).IsCanon := CanonTree.isCanon_node.mpr (by simp)
  simp [symFactor_node h]

/-- Symmetry factor of the 3-vertex path rooted at an endpoint (`.node [.node [.node []]]`) is
`1`, matching the unit coefficient in `partition_integrated.pdf`. -/
theorem symFactor_pathThree_endpoint : symFactor (.node [.node [.node []]]) = 1 := by
  have h1 : (CanonTree.node []).IsCanon := CanonTree.isCanon_node.mpr (by simp)
  have h2 : (CanonTree.node [.node []]).IsCanon := CanonTree.isCanon_node.mpr (by simp [h1])
  have h3 : (CanonTree.node [.node [.node []]]).IsCanon :=
    CanonTree.isCanon_node.mpr (by simp [h2])
  simp [symFactor_node h3, symFactor_node h2, symFactor_node h1]

/-- Symmetry factor of the 3-vertex path rooted at its center (`.node [.node [], .node []]`) is
`2`, matching the `1/2!` symmetry factor in `partition_integrated.pdf`. -/
theorem symFactor_pathThree_center : symFactor (.node [.node [], .node []]) = 2 := by
  have h1 : (CanonTree.node []).IsCanon := CanonTree.isCanon_node.mpr (by simp)
  have h3 : (CanonTree.node [.node [], .node []]).IsCanon :=
    CanonTree.isCanon_node.mpr (by simp [h1])
  rw [symFactor_node h3]
  simp [symFactor_node_nil]

/-- Sum of inverse rooted symmetry factors over all 3-vertex canonical trees is `3 / 2`. -/
theorem sum_inv_symFactor_canonTreesOfSize_three :
    ∑ τ ∈ canonTreesOfSize 3, ((symFactor τ : ℝ)⁻¹) = 3 / 2 := by
  have h := sum_inv_symFactor_eq_cayley (N := 3) (by decide)
  simp only [one_div] at h
  rw [h]; norm_num

/-- In `partition_integrated.pdf` (`\eqref{Ztrees}`), the two 3-vertex connected rooted trees carry
prefactors `1` (`S_τ = 1`) and `1 / 2!` (`S_τ = 2`), so their unrooted average is
`(1 / 3) * ∑_{|τ| = 3} S_τ⁻¹ = 3^(3 - 2) / 3! = 1 / 2!` (`= 1 / 2`, distinct from the `1 / 3!`
multiplicity factor for three disconnected 1-vertex trees). -/
theorem partition_integrated_three_vertex_coeff_ne :
    (1 / 3 : ℝ) * ∑ τ ∈ canonTreesOfSize 3, ((symFactor τ : ℝ)⁻¹) =
      ((Nat.factorial 2 : ℝ)⁻¹) ∧
    (1 / 3 : ℝ) * ∑ τ ∈ canonTreesOfSize 3, ((symFactor τ : ℝ)⁻¹) ≠
      ((Nat.factorial 3 : ℝ)⁻¹) := by
  rw [sum_inv_symFactor_canonTreesOfSize_three]; norm_num

private lemma treeRootedValue_unitCell :
    ∀ n (τ : CanonTree), τ.size ≤ n → τ.IsCanon → ∀ p₀ : PhasePt,
      treeRootedValue ((Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) (fun _ _ ↦ 1) (fun _ _ ↦ rfl) τ p₀ =
        ((symFactor τ : ℝ≥0∞)⁻¹) := by
  let w₀ : PhasePt → ℝ≥0∞ :=
    (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hw : Measurable w₀ := measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hint : invTwoPi * ∫⁻ q : PhasePt, w₀ q = 1 := by
    rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), lintegral_const,
      Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one, one_mul, invTwoPi_def,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le)),
      one_div_mul_cancel (mul_ne_zero two_pos.ne' Real.pi_pos.ne'), ENNReal.ofReal_one]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hsz hτ p₀; cases τ with | node cs =>
    rw [treeRootedValue_node (fun _ _ ↦ rfl) hw measurable_const hτ p₀]
    have hmap : (cs.map fun c ↦ invTwoPi * ∫⁻ q : PhasePt,
        (1 : ℝ≥0∞) * (w₀ q * treeRootedValue w₀ (fun _ _ ↦ 1) (fun _ _ ↦ rfl) c q)).prod =
        (cs.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod := by
      congr 1; refine List.map_congr_left fun c hc ↦ ?_
      have hlt : c.size < n := by
        have hle : c.size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        rw [CanonTree.size_node] at hsz; omega
      have hc_eq : ∀ q : PhasePt, (1 : ℝ≥0∞) * (w₀ q * treeRootedValue w₀
          (fun _ _ ↦ 1) (fun _ _ ↦ rfl) c q) = ((symFactor c : ℝ≥0∞)⁻¹) * w₀ q := fun q ↦
        (ih c.size hlt c le_rfl ((CanonTree.isCanon_node.mp hτ).2 c hc) q) ▸
          (by rw [one_mul, mul_comm])
      simp_rw [hc_eq]
      rw [lintegral_const_mul ((symFactor c : ℝ≥0∞)⁻¹) hw, mul_left_comm, hint, mul_one]
    have hL : ∀ l : List CanonTree, (l.map fun c ↦ ((symFactor c : ℝ≥0∞)⁻¹)).prod =
        (((l.map symFactor).prod : ℕ) : ℝ≥0∞)⁻¹ := fun l ↦ by
      induction l with
      | nil => simp
      | cons c cs' ih' => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih',
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    have hF : ∀ S : Finset CanonTree, (∏ s ∈ S, (((cs : Multiset CanonTree).count s)! : ℝ≥0∞)⁻¹) =
        ((∏ s ∈ S, ((cs : Multiset CanonTree).count s)! : ℕ) : ℝ≥0∞)⁻¹ := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert s S' hs ihS => simp only [Finset.prod_insert hs, Nat.cast_mul, ihS,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hmap, hL, hF, symFactor_node hτ, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm]

/-- For the constant unit weight `w₀ = 1` on `[0, 2π] × [0, 1]` (so `(2π)⁻¹ ∫ w₀ = 1`) and unit
kernel `κ₀ ≡ 1`, each canonical tree `τ` has `treeRootedValue w₀ κ₀ _ τ p₀ = (symFactor τ)⁻¹`, so
the 3-vertex `treeRootedValue` expansion in `\eqref{Ztrees}` (`partition_integrated.pdf`) has
prefactor `(1 / 3) * ∑_{|τ| = 3} V_τ(p₀) = 1 / 2! ≠ 1 / 3!`. -/
theorem three_vertex_treeGeneratingFun_coeff_eq (p₀ : PhasePt) :
    let w₀ : PhasePt → ℝ≥0∞ :=
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    let κ₀ : PhasePt → PhasePt → ℝ≥0∞ := fun _ _ ↦ 1
    (1 / 3 : ℝ) * ∑ τ ∈ canonTreesOfSize 3,
      (treeRootedValue w₀ κ₀ (fun _ _ ↦ rfl) τ p₀).toReal = ((Nat.factorial 2 : ℝ)⁻¹) ∧
    (1 / 3 : ℝ) * ∑ τ ∈ canonTreesOfSize 3,
      (treeRootedValue w₀ κ₀ (fun _ _ ↦ rfl) τ p₀).toReal ≠ ((Nat.factorial 3 : ℝ)⁻¹) := by
  intro w₀ κ₀
  rw [Finset.sum_congr rfl fun τ hτ ↦ by
    rw [treeRootedValue_unitCell τ.size τ le_rfl (isCanon_of_mem_canonTreesOfSize hτ) p₀,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]]
  exact partition_integrated_three_vertex_coeff_ne

end ForestResummation

end Papers.arxiv_2312_14855
