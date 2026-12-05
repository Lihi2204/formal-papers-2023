module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.Amenability

import Mathlib.Data.Set.Card
import Papers.arxiv_2311_02920.TreeApplications

/-!
# Excess-Point Elimination and Binary Steiner Trees (`prop:addTooManyPoints`)

Formalization of `prop:addTooManyPoints` (L417–443) of Marek Cúth and Tomáš Raunig,
"Canonical embedding of Lipschitz-free $p$-spaces", `arXiv:2311.02920v1`
(`pNorm_arxiv.tex`), working over standard Lean axioms.

## Main declarations

* `addTooManyPoints_isLeast`, `addTooManyPoints_norm_finite`, `addTooManyPoints_norm`:
  elimination of excess ambient points in `Nᶜ` down to `(F \ N).ncard = N.ncard - 2`
  (`IsLeast` for finite `M`, `sInf` for general `M`).
* `not_isLeast_addTooManyPoints_infinite`: counterexample on `Fin 3 ⊕ ℕ` showing the minimum
  in `prop:addTooManyPoints(a)` need not be attained when `M` is infinite.
* `absAmen_eq_absAmenBounded_two_mul_sub_one`: `absAmen p q n = absAmenBounded p q n (2 * n - 1)`
  for `0 < p ≤ q ≤ 1` and `2 ≤ n`.
* `binarySteinerTrees`, `binarySteinerTrees_nonempty`,
  `addTooManyPoints_binarySteinerTrees_isLeast`, `addTooManyPoints_binarySteinerTrees`:
  exact binary Steiner tree reduction at `(Nᶜ).ncard = N.ncard - 2` (`prop:addTooManyPoints(b)`).

## Source correspondence

* `prop:addTooManyPoints(a)` (L420–424): `addTooManyPoints_isLeast`,
  `addTooManyPoints_norm_finite`, `addTooManyPoints_norm`,
  `not_isLeast_addTooManyPoints_infinite`, `absAmen_eq_absAmenBounded_two_mul_sub_one`.
* `prop:addTooManyPoints(b)` (L425–429): `binarySteinerTrees`, `binarySteinerTrees_nonempty`,
  `addTooManyPoints_binarySteinerTrees_isLeast`, `addTooManyPoints_binarySteinerTrees`.

## Formalization Notes

* In `prop:addTooManyPoints(a)` (`arXiv:2311.02920v1`, L420–423), when `M` is infinite the
  infimum over finite supersets `F` with `|F \ N| = |N| - 2` equals the ambient norm (`sInf`),
  but need not be attained as a minimum (`not_isLeast_addTooManyPoints_infinite`). We prove
  `IsLeast` when `[Finite M]` and `sInf` for general `M`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

/-! ### 1. Tree-Degree Cardinality Bounds and Excess-Point Elimination -/

section CardinalityAndOmit

private lemma finset_ncard_compl_eq {M : Type u} [Fintype M] (S : Set M) :
    (Sᶜ : Set M).ncard = Fintype.card M - S.ncard := by
  have h1 := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at h1
  omega

private lemma norm_deltaSum_preimage_eq {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {K F : Set M} (hKF : K ⊆ F) {o : M} (hoK : o ∈ K)
    {a : M → ℝ} (hfin : {u : ↥K | a u.1 ≠ 0}.Finite) :
    ‖deltaSum p (subDist (subDist d F) (Subtype.val ⁻¹' K))
        ⟨⟨o, hKF hoK⟩, hoK⟩ (fun u ↦ a u.1.1)‖ =
      ‖deltaSum p (subDist d K) ⟨o, hoK⟩ (fun u ↦ a u.1)‖ := by
  let KF : Set ↥F := Subtype.val ⁻¹' K
  let e : ↥KF ≃ ↥K :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, hKF v.2⟩, v.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hfin' : {u : ↥KF | a u.1.1 ≠ 0}.Finite := by
    have heq : {u : ↥KF | a u.1.1 ≠ 0} = e.symm '' {v : ↥K | a v.1 ≠ 0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hu ↦ ⟨e u, hu, e.symm_apply_apply u⟩,
        fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu, e] using hv⟩
    rw [heq]; exact hfin.image e.symm
  have hiso := norm_deltaSum_eq_of_isometry ((hd.restrict F).restrict KF) (hd.restrict K) e
    (fun _ _ ↦ rfl) ⟨⟨o, hKF hoK⟩, hoK⟩ hfin'
  have he_o : e ⟨⟨o, hKF hoK⟩, hoK⟩ = ⟨o, hoK⟩ := Subtype.ext rfl
  rw [← hiso, he_o]
  exact congrArg norm (deltaSum_congr_of_ne fun v _ ↦ rfl)

private lemma norm_deltaSum_image_eq {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {K : Set M} (F' : Set ↥K) (hF'fin : F'.Finite)
    {o' : ↥K} (ho' : o' ∈ F') {a : M → ℝ} :
    ‖deltaSum p (subDist d (Subtype.val '' F')) ⟨o'.1, ⟨o', ho', rfl⟩⟩ (fun v ↦ a v.1)‖ =
      ‖deltaSum p (subDist (subDist d K) F') ⟨o', ho'⟩ (fun u ↦ a u.1.1)‖ := by
  let _ : Finite ↥F' := hF'fin
  let F : Set M := Subtype.val '' F'
  let e : ↥F' ≃ ↥F :=
    { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, by rcases v.2 with ⟨u, _, hvu⟩; exact hvu ▸ u.2⟩,
        by rcases v.2 with ⟨u, hu, hvu⟩; exact (Subtype.ext hvu : u = ⟨v.1, hvu ▸ u.2⟩) ▸ hu⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hiso := norm_deltaSum_eq_of_isometry ((hd.restrict K).restrict F') (hd.restrict F) e
    (fun _ _ ↦ rfl) ⟨o', ho'⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
  have he_o : e ⟨o', ho'⟩ = ⟨o'.1, ⟨o', ho', rfl⟩⟩ := Subtype.ext rfl
  rw [← hiso, he_o]
  exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)

private lemma treePred_of_parentMap {V : Type u} {o : V} {p : V → V}
    (hp0 : p o = o) (hp : ∀ v : V, ∃ k, p^[k] v = o) (v : V) :
    treePred (SimpleGraph.isTree_graphOfParentMap hp0 hp) o v = p v := by
  let hT := SimpleGraph.isTree_graphOfParentMap hp0 hp
  rcases eq_or_ne v o with rfl | hv
  · rw [treePred_root, hp0]
  · have hroot : hT.rootParent o v = p v := congrFun
      (congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap o).right_inv ⟨p, hp0, hp⟩)) v
    refine (treePred_eq_iff hT hv).mpr ((hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨by have hadj := (hT.adj_rootParent_of_ne hv).symm; rwa [hroot] at hadj, by
        have hdist := hT.dist_rootParent_add_one hv
        rw [hroot, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := o)] at hdist
        exact hdist.symm⟩)

private lemma sum_ncard_treeDesc_eq {M : Type u} [Finite M] {T : SimpleGraph M} (hT : T.IsTree)
    (o : M) :
    ∑ᶠ x : M, (treeDesc hT o x).ncard = ({o}ᶜ : Set M).ncard := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  rw [finsum_eq_sum_of_fintype]
  let f : M → Finset M := fun x ↦ (Set.toFinite (treeDesc hT o x)).toFinset
  have hdisj : (↑(Finset.univ : Finset M) : Set M).PairwiseDisjoint f := fun x _ y _ hxy ↦
    Finset.disjoint_left.mpr fun z hzx hzy ↦
      Set.disjoint_left.mp (disjoint_treeDesc_of_ne hT hxy)
        ((Set.Finite.mem_toFinset _).mp hzx) ((Set.Finite.mem_toFinset _).mp hzy)
  have hcard : ∀ x : M, (treeDesc hT o x).ncard = (f x).card := fun x ↦
    ((congrArg Set.ncard (Set.Finite.coe_toFinset (Set.toFinite _))).symm).trans
      (Set.ncard_coe_finset (f x))
  have hsum_eq : ∑ x : M, (treeDesc hT o x).ncard = ∑ x : M, (f x).card :=
    Finset.sum_congr rfl fun x _ ↦ hcard x
  rw [hsum_eq, ← Finset.card_biUnion hdisj]
  have hunion : Finset.univ.biUnion f = Finset.univ.erase o := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Set.Finite.mem_toFinset,
      Finset.mem_erase]
    rw [← Set.mem_iUnion, iUnion_treeDesc_eq_compl_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  rw [hunion, ← Set.ncard_coe_finset]
  congr 1; ext z; simp

private lemma ncard_compl_le_of_two_le_treeDesc {M : Type u} [Finite M] {N : Set M} {o : M}
    (ho : o ∈ N) {T : SimpleGraph M} (hT : T.IsTree)
    (hdeg : ∀ z ∈ (Nᶜ : Set M), 2 ≤ (treeDesc hT o z).ncard) :
    (Nᶜ : Set M).ncard ≤ N.ncard - 2 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  rcases Set.eq_empty_or_nonempty (Nᶜ : Set M) with hE | ⟨y₀, hy₀⟩
  · simp [hE]
  have hMnt : Nontrivial M := ⟨⟨y₀, o, fun h ↦ hy₀ (h ▸ ho)⟩⟩
  have hroot_pos : 1 ≤ (treeDesc hT o o).ncard := by
    by_contra h0
    exact root_notMem_treeLeaves hT o
      ((mem_treeLeaves_iff hT).mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)))
  have hsum := sum_ncard_treeDesc_eq hT o
  rw [finsum_eq_sum_of_fintype] at hsum
  let C : Finset M := (Set.toFinite (Nᶜ : Set M)).toFinset
  have hC_sub : C ⊆ Finset.univ.erase o := Finset.subset_iff.mpr fun z hz ↦
    Finset.mem_erase.mpr ⟨fun h ↦ (Set.Finite.mem_toFinset _).mp hz (h ▸ ho), Finset.mem_univ z⟩
  have hC_card : C.card = (Nᶜ : Set M).ncard := by
    rw [← Set.ncard_coe_finset C]; congr 1; exact Set.Finite.coe_toFinset _
  have hsum_lb : 2 * (Nᶜ : Set M).ncard + 1 ≤ ({o}ᶜ : Set M).ncard := by
    rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o)]
    have hC_lb : 2 * C.card ≤ ∑ x ∈ Finset.univ.erase o, (treeDesc hT o x).ncard :=
      (show 2 * C.card = ∑ _x ∈ C, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
        ((Finset.sum_le_sum fun z hz ↦ hdeg z (by simpa [C] using hz)).trans
          (Finset.sum_le_sum_of_subset hC_sub))
    omega
  have hcompl_eq : ({o}ᶜ : Set M).ncard = (Nᶜ : Set M).ncard + (N.ncard - 1) := by
    rw [finset_ncard_compl_eq, finset_ncard_compl_eq, Set.ncard_singleton]
    have h1 : 1 ≤ N.ncard := (Set.ncard_pos (Set.toFinite N)).mpr ⟨o, ho⟩
    have hNle : N.ncard ≤ Fintype.card M := by
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ N)
    omega
  omega

private lemma norm_sub_le_treeFunctional_of_lt_two {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {o z : M} (hz : z ≠ o) {a : M → ℝ}
    (haz : a z = 0) (T : RootedTree M o) (hlt : (treeDesc T.2 o z).ncard < 2) :
    ‖deltaSum p (subDist d ({z}ᶜ : Set M)) ⟨o, hz.symm⟩ (fun u ↦ a u.1)‖ ≤
      treeFunctional p d o T.2 a := by
  refine removeNullVertex_le hd hz haz T ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · simp [vertexCost_def, (Set.ncard_eq_zero (Set.toFinite _)).mp h0, Real.zero_rpow hd.pos.ne']
  · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h1
    rw [hy, finsum_mem_singleton, vertexCost_def, hy, finsum_mem_singleton, finsum_mem_singleton,
      abs_mul, abs_mul, abs_of_nonneg (hd.nonneg _ _), abs_of_nonneg (hd.nonneg _ _),
      Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _),
      ← mul_add, add_comm (d z y ^ p)]
    exact mul_le_mul_of_nonneg_left (hd.rpow_triangle (treePred T.2 o z) z y)
      (Real.rpow_nonneg (abs_nonneg _) p)

private lemma one_step_drop_of_gt {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hgt : N.ncard - 2 < (Nᶜ : Set M).ncard) {a : M → ℝ} (ha : ∀ x ∉ N, a x = 0) :
    ∃ (y : M) (hy : y ∈ (Nᶜ : Set M)), ‖deltaSum p d o a‖ =
      ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, fun h ↦ hy (h ▸ ho)⟩ (fun u ↦ a u.1)‖ := by
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Nᶜ : Set M).ncard ≠ 0)
  have _ : Nontrivial M := ⟨⟨y₀, o, fun h ↦ hy₀ (h ▸ ho)⟩⟩
  obtain ⟨T, hTa⟩ := exists_rootedTree_treeFunctional_eq_norm hd a
  have hnot : ¬ ∀ z ∈ (Nᶜ : Set M), 2 ≤ (treeDesc T.2 o z).ncard := fun hdeg ↦ by
    have hle := ncard_compl_le_of_two_le_treeDesc ho T.2 hdeg; omega
  push Not at hnot
  obtain ⟨y, hy, hlt⟩ := hnot
  have hyo : y ≠ o := fun h ↦ hy (h ▸ ho)
  refine ⟨y, hy, le_antisymm ((isLeast_omitPoints hd hyo (ha y hy)).2 (Set.mem_insert _ _))
    ((norm_sub_le_treeFunctional_of_lt_two hd hyo (ha y hy) T hlt).trans_eq hTa)⟩

private lemma exists_subset_sdiff_ncard_eq_of_gt :
    ∀ k : ℕ, ∀ {M : Type u} [Finite M] {p : ℝ} {d : M → M → ℝ},
      Metric.IsPMetric p d → ∀ {N : Set M} {o : M} (ho : o ∈ N),
      N.ncard - 2 < (Nᶜ : Set M).ncard → (Nᶜ : Set M).ncard = k →
      ∀ {a : M → ℝ}, (∀ x ∉ N, a x = 0) →
      ∃ (F : Set M) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
        ‖deltaSum p d o a‖ =
          ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M _ p d hd N o ho hgt hk a ha
    obtain ⟨y, hy, hstep⟩ := one_step_drop_of_gt hd ho hgt ha
    let M' : Type u := ↥({y}ᶜ : Set M)
    let N' : Set M' := Subtype.val ⁻¹' N
    let o' : M' := ⟨o, fun h ↦ hy (h ▸ ho)⟩
    have ho' : o' ∈ N' := ho
    have hN'_eq : N'.ncard = N.ncard := by
      have himg : (Subtype.val : M' → M) '' N' = N := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx; exact ⟨⟨x, fun h ↦ hy (h ▸ hx)⟩, hx, rfl⟩
      rw [← himg, Set.ncard_image_of_injective N' Subtype.val_injective]
    have hM'_compl : (N'ᶜ : Set M').ncard + 1 = (Nᶜ : Set M).ncard := by
      have himg : insert y ((Subtype.val : M' → M) '' (N'ᶜ : Set M')) = (Nᶜ : Set M) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_compl_iff,
          Subtype.exists, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨x, _, hxN, rfl⟩); exacts [hy, hxN]
        · intro hxN; rcases eq_or_ne x y with rfl | hxy
          · exact Or.inl rfl
          · exact Or.inr ⟨x, hxy, hxN, rfl⟩
      have hy_not : y ∉ (Subtype.val : M' → M) '' (N'ᶜ : Set M') := by
        rintro ⟨u, _, hu⟩; exact u.2 hu
      rw [← himg, Set.ncard_insert_of_notMem hy_not (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : N'.ncard - 2 < (N'ᶜ : Set M').ncard + 1))
        with heq | hlt
    · refine ⟨({y}ᶜ : Set M), fun x hx hxy ↦ hy (hxy ▸ hx), ?_, hstep⟩
      have himg : (Subtype.val : M' → M) '' (N'ᶜ : Set M') = ({y}ᶜ : Set M) \ N := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff,
          Subtype.exists, Set.mem_singleton_iff, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, ← heq, hN'_eq]
    · have hk' : (N'ᶜ : Set M').ncard < k := by omega
      obtain ⟨F', hN'F', hF'card, hF'eq⟩ :=
        ih (N'ᶜ : Set M').ncard hk' (hd.restrict ({y}ᶜ : Set M)) ho' hlt rfl (fun u hu ↦ ha u.1 hu)
      let F : Set M := Subtype.val '' F'
      have hNF : N ⊆ F := fun x hx ↦ ⟨⟨x, fun h ↦ hy (h ▸ hx)⟩, hN'F' hx, rfl⟩
      have hFsdiff : F \ N = Subtype.val '' (F' \ N') := by
        ext x; simp only [F, Set.mem_sdiff, Set.mem_image]
        exact ⟨fun ⟨⟨u, huF, hux⟩, hxN⟩ ↦ ⟨u, ⟨huF, fun h ↦ hxN (hux ▸ h)⟩, hux⟩,
          fun ⟨u, ⟨huF, huN⟩, hux⟩ ↦
            ⟨⟨u, huF, hux⟩, fun h ↦ huN (show (u : M) ∈ N from hux ▸ h)⟩⟩
      have hFcard : (F \ N).ncard = N.ncard - 2 := by
        rw [hFsdiff, Set.ncard_image_of_injective _ Subtype.val_injective, hF'card, hN'_eq]
      refine ⟨F, hNF, hFcard, ?_⟩
      exact hstep.trans (hF'eq.trans (norm_deltaSum_image_eq hd F' (Set.toFinite _)
        (hN'F' ho') (a := a)).symm)

/-- Finite-space `IsLeast` form of excess-point elimination: for a finite `p`-metric space
`(M, d, o)` with `0 < p ≤ 1`, `o ∈ N`, `N.ncard - 2 < (Nᶜ : Set M).ncard`, and `a` supported in
`N`, `‖deltaSum p d o a‖` is the minimum over supersets `N ⊆ F` with
`(F \ N).ncard = N.ncard - 2`. -/
theorem addTooManyPoints_isLeast {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hgt : N.ncard - 2 < (Nᶜ : Set M).ncard) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) :
    IsLeast
      {r : ℝ | ∃ (F : Set M) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
        r = ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖}
      ‖deltaSum p d o a‖ := by
  obtain ⟨F, hNF, hcard, heq⟩ :=
    exists_subset_sdiff_ncard_eq_of_gt (Nᶜ : Set M).ncard hd ho hgt rfl ha
  refine ⟨⟨F, hNF, hcard, heq⟩, ?_⟩
  rintro r ⟨F', hNF', _, rfl⟩
  exact norm_deltaSum_le_of_subset hd (hNF' ho) (fun x hx ↦ ha x fun hxN ↦ hx (hNF' hxN))
    (Set.toFinite _)

/-- Finite-space `sInf` form of excess-point elimination. -/
theorem addTooManyPoints_norm_finite {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hgt : N.ncard - 2 < (Nᶜ : Set M).ncard) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) :
    ‖deltaSum p d o a‖ =
      sInf {r : ℝ | ∃ (F : Set M) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
        r = ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖} :=
  (addTooManyPoints_isLeast hd ho hgt ha).csInf_eq.symm

/-- General (possibly infinite) excess-point elimination: for any `p`-metric space `(M, d, o)`
with `0 < p ≤ 1`, finite `N ⊆ M` with `o ∈ N`, and `((N.ncard - 2 : ℕ) : ℕ∞) < (Nᶜ : Set M).encard`,
the ambient norm equals the `sInf` over finite supersets `N ⊆ F ⊆ M` with
`(F \ N).ncard = N.ncard - 2`. -/
theorem addTooManyPoints_norm {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {N : Set M} (hNfin : N.Finite) {o : M} (ho : o ∈ N)
    (hgt : ((N.ncard - 2 : ℕ) : ℕ∞) < (Nᶜ : Set M).encard) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) :
    ‖deltaSum p d o a‖ =
      sInf {r : ℝ | ∃ (F : Set M) (_ : F.Finite) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
        r = ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖} := by
  classical
  let _ : DecidableEq M := Classical.decEq M
  let Sopt : Set ℝ :=
    {r : ℝ | ∃ (F : Set M) (_ : F.Finite) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
      r = ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖}
  let FN : Finset M := hNfin.toFinset
  have hoFN : o ∈ FN := hNfin.mem_toFinset.mpr ho
  have haFN : ∀ x ∉ FN, a x = 0 := fun x hx ↦ ha x fun hxN ↦ hx (hNfin.mem_toFinset.mpr hxN)
  have hSfin_eq := wlogFinite_deltaSum hd hoFN haFN
  have hFN_eq : (FN : Set M) = N := hNfin.coe_toFinset
  have hSopt_ne : Sopt.Nonempty := by
    obtain ⟨T, hTM, hTenc⟩ := Set.exists_subset_encard_eq hgt.le
    have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTenc
    have hTnc : T.ncard = N.ncard - 2 := by rw [Set.ncard_def, hTenc, ENat.toNat_natCast]
    have hF_sdiff : (N ∪ T) \ N = T := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, hTM hx⟩⟩
    exact ⟨_, N ∪ T, hNfin.union hTfin, Set.subset_union_left, by rw [hF_sdiff, hTnc], rfl⟩
  have hbdd : BddBelow Sopt := ⟨0, by
    rintro r ⟨F, _, hNF, _, rfl⟩
    exact (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, hNF ho⟩) (hd.restrict F)).norm_nonneg
      _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSopt_ne ?_
    rintro r ⟨F, hFfin, hNF, _, rfl⟩
    exact norm_deltaSum_le_of_subset hd (hNF ho)
      (fun x hx ↦ ha x fun hxN ↦ hx (hNF hxN))
      (hFfin.subset fun x hx ↦ hx.1)
  · rw [hSfin_eq]
    refine le_csInf ⟨_, N, hNfin, hFN_eq.subset, rfl⟩ ?_
    rintro r ⟨K, hKfin, hFK, rfl⟩
    have hNK : N ⊆ K := hFN_eq ▸ hFK
    let _ : Finite K := hKfin
    by_cases hKgt : N.ncard - 2 < (K \ N).ncard
    · let NK : Set K := Subtype.val ⁻¹' N
      let oK : K := ⟨o, hNK ho⟩
      have hoK : oK ∈ NK := ho
      have hNK_img : (Subtype.val : K → M) '' NK = N := by
        ext x; exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ hu, fun hx ↦ ⟨⟨x, hNK hx⟩, hx, rfl⟩⟩
      have hNK_nc : NK.ncard = N.ncard := by
        rw [← hNK_img, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hKs_img : (Subtype.val : K → M) '' (NKᶜ : Set K) = K \ N := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxK, hxN⟩ ↦ ⟨hxK, hxN⟩, fun ⟨hxK, hxN⟩ ↦ ⟨hxK, hxN⟩⟩
      have hKs_nc : (NKᶜ : Set K).ncard = (K \ N).ncard := by
        rw [← hKs_img, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hKgt' : NK.ncard - 2 < (NKᶜ : Set K).ncard := by rwa [hNK_nc, hKs_nc]
      obtain ⟨F₀, hNKF₀, hF₀card, hF₀eq⟩ := exists_subset_sdiff_ncard_eq_of_gt
        (NKᶜ : Set K).ncard (hd.restrict K) hoK hKgt' rfl (fun u hu ↦ ha u.1 hu)
      let F : Set M := Subtype.val '' F₀
      have hFfin : F.Finite := hKfin.subset fun _ ⟨u, _, hu_eq⟩ ↦ hu_eq ▸ u.2
      have hNF : N ⊆ F := fun x hx ↦ ⟨⟨x, hNK hx⟩, hNKF₀ hx, rfl⟩
      have hFs_img : (Subtype.val : K → M) '' (F₀ \ NK) = F \ N := by
        ext x; simp only [F, Set.mem_image, Set.mem_sdiff]
        exact ⟨fun ⟨u, ⟨huF, huN⟩, hux⟩ ↦
            ⟨⟨u, huF, hux⟩, fun h ↦ huN (show (u : M) ∈ N from hux ▸ h)⟩,
          fun ⟨⟨u, huF, hux⟩, hxN⟩ ↦ ⟨u, ⟨huF, fun h ↦ hxN (hux ▸ h)⟩, hux⟩⟩
      have hFcard : (F \ N).ncard = N.ncard - 2 := by
        rw [← hFs_img, Set.ncard_image_of_injective _ Subtype.val_injective, hF₀card, hNK_nc]
      have hmem : ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun v ↦ a v.1)‖ ∈ Sopt :=
        ⟨F, hFfin, hNF, hFcard, rfl⟩
      have hle_opt : ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun v ↦ a v.1)‖ =
          ‖deltaSum p (subDist d K) oK (fun u ↦ a u.1)‖ :=
        (norm_deltaSum_image_eq hd F₀ (Set.toFinite _) (hNKF₀ hoK) (a := a)).trans hF₀eq.symm
      exact (csInf_le hbdd hmem).trans_eq hle_opt
    · push Not at hKgt
      have hdisj : Disjoint (K \ N) Kᶜ :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂ hx₁.1
      have hunion : (K \ N) ∪ Kᶜ = (Nᶜ : Set M) := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
        exact ⟨by rintro (⟨_, hxN⟩ | hxK); exacts [hxN, fun hxN ↦ hxK (hNK hxN)],
          fun hxN ↦ by by_cases hxK : x ∈ K <;> [exact Or.inl ⟨hxK, hxN⟩; exact Or.inr hxK]⟩
      have henc_add : (((K \ N).ncard : ℕ) : ℕ∞) + Kᶜ.encard = (Nᶜ : Set M).encard := by
        rw [Set.ncard_def, ← (hKfin.sdiff (t := N)).encard_eq_coe,
          ← Set.encard_union_eq hdisj, hunion]
      have hrem_le : (((N.ncard - 2) - (K \ N).ncard : ℕ) : ℕ∞) ≤ Kᶜ.encard := by
        have hlt_enc : ((N.ncard - 2 : ℕ) : ℕ∞) <
            (((K \ N).ncard : ℕ) : ℕ∞) + Kᶜ.encard := henc_add ▸ hgt
        rcases eq_or_ne Kᶜ.encard ⊤ with htop | hntop
        · rw [htop]; exact le_top
        · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hntop
          rw [← hc] at hlt_enc ⊢; norm_cast at hlt_enc ⊢; omega
      obtain ⟨T, hTKc, hTenc⟩ := Set.exists_subset_encard_eq hrem_le
      have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTenc
      have hTnc : T.ncard = (N.ncard - 2) - (K \ N).ncard := by
        rw [Set.ncard_def, hTenc, ENat.toNat_natCast]
      let F : Set M := K ∪ T
      have hFfin : F.Finite := hKfin.union hTfin
      let _ : Finite ↥F := hFfin
      have hNF : N ⊆ F := hNK.trans Set.subset_union_left
      have hKF : K ⊆ F := Set.subset_union_left
      have hFs_eq : F \ N = (K \ N) ∪ T := by
        ext x; simp only [F, Set.mem_sdiff, Set.mem_union]
        exact ⟨by rintro ⟨hxK | hxT, hxN⟩; exacts [Or.inl ⟨hxK, hxN⟩, Or.inr hxT],
          by rintro (⟨hxK, hxN⟩ | hxT); exacts [⟨Or.inl hxK, hxN⟩,
            ⟨Or.inr hxT, fun hxN ↦ hTKc hxT (hNK hxN)⟩]⟩
      have hdisj_KT : Disjoint (K \ N) T :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hTKc hx₂ hx₁.1
      have hFcard : (F \ N).ncard = N.ncard - 2 := by
        rw [hFs_eq, Set.ncard_union_eq hdisj_KT (hKfin.sdiff (t := N)) hTfin, hTnc]; omega
      let KF : Set ↥F := Subtype.val ⁻¹' K
      have hoKF : (⟨o, hNF ho⟩ : ↥F) ∈ KF := hNK ho
      have hle_KF : ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖ ≤
          ‖deltaSum p (subDist (subDist d F) KF) ⟨⟨o, hNF ho⟩, hoKF⟩ (fun u ↦ a u.1.1)‖ :=
        norm_deltaSum_le_of_subset (hd.restrict F) hoKF
          (fun u hu ↦ ha u.1 fun hxN ↦ hu (hNK hxN)) (Set.toFinite _)
      have hmem : ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun v ↦ a v.1)‖ ∈ Sopt :=
        ⟨F, hFfin, hNF, hFcard, rfl⟩
      refine (csInf_le hbdd hmem).trans (hle_KF.trans_eq ?_)
      exact norm_deltaSum_preimage_eq hd hKF (hFK hoFN) (Set.toFinite _)

end CardinalityAndOmit

/-! ### 2. Infinite Counterexample for Attaining the Minimum (`prop:addTooManyPoints(a)`) -/

section InfiniteCounterexample

private noncomputable def ceSeq (m : ℕ) : ℝ := 1 / 2 + 1 / (20 * ((m : ℝ) + 1))

private lemma ceSeq_gt_half (m : ℕ) : (1 : ℝ) / 2 < ceSeq m := by
  dsimp only [ceSeq]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 20 * ((m : ℝ) + 1))]

private lemma ceSeq_le_eleven_twentieth (m : ℕ) : ceSeq m ≤ 11 / 20 := by
  dsimp only [ceSeq]
  have h1 : (20 : ℝ) ≤ 20 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [one_div_le_one_div_of_le (by norm_num) h1]

private lemma ceSeq_strictAnti : StrictAnti ceSeq := fun m n hmn ↦ by
  dsimp only [ceSeq]
  have hlt : (20 : ℝ) * ((m : ℝ) + 1) < 20 * ((n : ℝ) + 1) := by
    have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; linarith
  linarith [one_div_lt_one_div_of_lt (by positivity) hlt]

private noncomputable def ceRawDist : Fin 3 ⊕ ℕ → Fin 3 ⊕ ℕ → ℝ
  | .inl i, .inl j => if i = j then 0 else 1
  | .inl _, .inr m => ceSeq m
  | .inr m, .inl _ => ceSeq m
  | .inr m, .inr n => if m = n then 0 else ceSeq m + ceSeq n

private lemma ceRawDist_nonneg (x y : Fin 3 ⊕ ℕ) : 0 ≤ ceRawDist x y := by
  rcases x with i | m <;> rcases y with j | n <;> dsimp only [ceRawDist]
  · split_ifs <;> norm_num
  · linarith [ceSeq_gt_half n]
  · linarith [ceSeq_gt_half m]
  · split_ifs <;> linarith [ceSeq_gt_half m, ceSeq_gt_half n]

private lemma ceRawDist_eq_zero_iff (x y : Fin 3 ⊕ ℕ) : ceRawDist x y = 0 ↔ x = y := by
  rcases x with i | m <;> rcases y with j | n <;>
    simp only [ceRawDist, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  · split_ifs with h <;> simp [h]
  · exact ⟨fun h ↦ by linarith [ceSeq_gt_half n], False.elim⟩
  · exact ⟨fun h ↦ by linarith [ceSeq_gt_half m], False.elim⟩
  · split_ifs with h <;> simp [h]; linarith [ceSeq_gt_half m, ceSeq_gt_half n]

private lemma ceRawDist_symm (x y : Fin 3 ⊕ ℕ) : ceRawDist x y = ceRawDist y x := by
  rcases x with i | m <;> rcases y with j | n <;> simp only [ceRawDist]
  · by_cases h : i = j <;> simp [h, eq_comm]
  · by_cases h : m = n <;> simp [h, eq_comm, add_comm]

private lemma ceRawDist_triangle (x y z : Fin 3 ⊕ ℕ) :
    ceRawDist x z ≤ ceRawDist x y + ceRawDist y z := by
  rcases x with i | m <;> rcases y with j | n <;> rcases z with k | l <;> simp only [ceRawDist]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  · split_ifs with hij <;> linarith [ceSeq_gt_half l]
  · split_ifs with hik <;> linarith [ceSeq_gt_half n]
  · have hn := ceSeq_gt_half n; have hl := ceSeq_gt_half l
    split_ifs with hnl <;> (try subst hnl) <;> linarith
  · split_ifs with hjk <;> linarith [ceSeq_gt_half m]
  · have hm := ceSeq_gt_half m; have hl := ceSeq_gt_half l
    split_ifs with hml <;> (try subst hml) <;> linarith
  · have hm := ceSeq_gt_half m; have hn := ceSeq_gt_half n
    split_ifs with hmn <;> (try subst hmn) <;> linarith
  · have hm := ceSeq_gt_half m; have hn := ceSeq_gt_half n; have hl := ceSeq_gt_half l
    by_cases hml : m = l <;> by_cases hmn : m = n <;> by_cases hnl : n = l <;> simp_all <;> linarith

private noncomputable def ceDist (x y : Fin 3 ⊕ ℕ) : ℝ := (ceRawDist x y) ^ 2

private lemma isPMetric_ceDist : Metric.IsPMetric (1 / 2 : ℝ) ceDist := by
  refine Metric.isPMetric_iff.mpr
    ⟨by norm_num, by norm_num, fun _ _ ↦ sq_nonneg _, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun x y z ↦ ?_⟩
  · simp only [ceDist, sq_eq_zero_iff, ceRawDist_eq_zero_iff]
  · simp only [ceDist, ceRawDist_symm]
  · have hrpow : ∀ u v, ceDist u v ^ (1 / 2 : ℝ) = ceRawDist u v := fun u v ↦ by
      dsimp only [ceDist]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ceRawDist_nonneg u v)]
      norm_num
    rw [hrpow, hrpow, hrpow]; exact ceRawDist_triangle x y z

private lemma ceFinset_norm (m : ℕ) :
    ‖deltaSum (1 / 2 : ℝ) (subDist ceDist (insert (Sum.inr m) (Set.range Sum.inl)))
      ⟨Sum.inl 0, Set.mem_insert_of_mem _ (Set.mem_range_self 0)⟩
      (fun u ↦ match u.1 with | .inl 1 => 1 | .inl 2 => 1 | _ => 0)‖ =
      ((2 ^ (1 / 2 : ℝ) + 2) * ceSeq m) ^ 2 := by
  classical
  let F : Set (Fin 3 ⊕ ℕ) := insert (Sum.inr m) (Set.range Sum.inl)
  let oF : F := ⟨Sum.inl 0, Set.mem_insert_of_mem _ (Set.mem_range_self 0)⟩
  let x₁ : F := ⟨Sum.inl 1, Set.mem_insert_of_mem _ (Set.mem_range_self 1)⟩
  let x₂ : F := ⟨Sum.inl 2, Set.mem_insert_of_mem _ (Set.mem_range_self 2)⟩
  let zm : F := ⟨Sum.inr m, Set.mem_insert _ _⟩
  let aF : F → ℝ := fun u ↦ match u.1 with | .inl 1 => 1 | .inl 2 => 1 | _ => 0
  have _ : Finite F := (Set.finite_range Sum.inl).insert (Sum.inr m)
  let _ : Fintype F := Fintype.ofFinite F
  let dF := subDist ceDist F
  have hdF : Metric.IsPMetric (1 / 2 : ℝ) dF := isPMetric_ceDist.restrict F
  have hF_cases : ∀ u : F, u = oF ∨ u = x₁ ∨ u = x₂ ∨ u = zm := by
    rintro ⟨k | n, hk⟩
    · fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases hk with h | ⟨i, hi⟩
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
      · exact (Sum.inl_ne_inr hi).elim
  have hne01 : x₁ ≠ oF := by intro h; have := congrArg Subtype.val h; simp [x₁, oF] at this
  have hne02 : x₂ ≠ oF := by intro h; have := congrArg Subtype.val h; simp [x₂, oF] at this
  have hne0z : zm ≠ oF := by intro h; have := congrArg Subtype.val h; simp [zm, oF] at this
  have hne12 : x₁ ≠ x₂ := by intro h; have := congrArg Subtype.val h; simp [x₁, x₂] at this
  have hne1z : x₁ ≠ zm := by intro h; have := congrArg Subtype.val h; simp [x₁, zm] at this
  have hne2z : x₂ ≠ zm := by intro h; have := congrArg Subtype.val h; simp [x₂, zm] at this
  let _ : Nontrivial F := ⟨⟨zm, oF, hne0z⟩⟩
  let pMap : F → F := fun u ↦ if u = x₁ ∨ u = x₂ then zm else oF
  have hp0 : pMap oF = oF := by
    dsimp only [pMap]; rw [ite_eq_right_iff]; rintro (h | h) <;>
      exact absurd h.symm (by first | exact hne01 | exact hne02)
  have hpit : ∀ u : F, ∃ k, pMap^[k] u = oF := fun u ↦ by
    rcases hF_cases u with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, by simp [pMap, hne1z.symm, hne2z.symm]⟩
    · exact ⟨2, by simp [pMap, hne1z.symm, hne2z.symm]⟩
    · exact ⟨1, by simp [pMap, hne1z.symm, hne2z.symm]⟩
  let T₀ : RootedTree F oF :=
    ⟨SimpleGraph.graphOfParentMap pMap, SimpleGraph.isTree_graphOfParentMap hp0 hpit⟩
  have hT₀_pred : ∀ u : F, treePred T₀.2 oF u = pMap u := treePred_of_parentMap hp0 hpit
  have hT₀_val : treeFunctionalRpow (1 / 2 : ℝ) dF oF T₀.2 aF =
      (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m := by
    have herase : Finset.univ.erase oF = ({zm, x₁, x₂} : Finset F) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hu ↦ by rcases hF_cases u with h | h | h | h <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    have hsub_z : subtreeVertices T₀.2 oF zm = ({zm, x₁, x₂} : Finset F) := by
      ext u; simp only [mem_subtreeVertices_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hu; rcases hF_cases u with rfl | rfl | rfl | rfl
        · exact absurd (T₀.2.isAncestor_root_iff.mp hu) hne0z
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact T₀.2.isAncestor_refl oF zm
        · rw [← show treePred T₀.2 oF x₁ = zm by rw [hT₀_pred]; simp [pMap], treePred_def]
          exact T₀.2.treeParent_isAncestor hne01
        · rw [← show treePred T₀.2 oF x₂ = zm by rw [hT₀_pred]; simp [pMap], treePred_def]
          exact T₀.2.treeParent_isAncestor hne02
    have hsub_1 : subtreeVertices T₀.2 oF x₁ = {x₁} := by
      ext u; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ T₀.2.isAncestor_refl oF x₁⟩
      rcases hF_cases u with rfl | rfl | rfl | rfl
      · exact absurd (T₀.2.isAncestor_root_iff.mp hu) hne01
      · rfl
      · exfalso
        rw [T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne02, ← treePred_def, hT₀_pred,
          show pMap x₂ = zm by simp [pMap],
          T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne0z, ← treePred_def, hT₀_pred,
          show pMap zm = oF by simp [pMap, hne1z.symm, hne2z.symm],
          T₀.2.isAncestor_root_iff] at hu
        rcases hu with h | h | h; exacts [hne12 h, hne1z h, hne01 h]
      · exfalso
        rw [T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne0z, ← treePred_def, hT₀_pred,
          show pMap zm = oF by simp [pMap, hne1z.symm, hne2z.symm],
          T₀.2.isAncestor_root_iff] at hu
        exact hu.elim hne1z hne01
    have hsub_2 : subtreeVertices T₀.2 oF x₂ = {x₂} := by
      ext u; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ T₀.2.isAncestor_refl oF x₂⟩
      rcases hF_cases u with rfl | rfl | rfl | rfl
      · exact absurd (T₀.2.isAncestor_root_iff.mp hu) hne02
      · exfalso
        rw [T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne01, ← treePred_def, hT₀_pred,
          show pMap x₁ = zm by simp [pMap],
          T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne0z, ← treePred_def, hT₀_pred,
          show pMap zm = oF by simp [pMap, hne1z.symm, hne2z.symm],
          T₀.2.isAncestor_root_iff] at hu
        rcases hu with h | h | h; exacts [hne12.symm h, hne2z h, hne02 h]
      · rfl
      · exfalso
        rw [T₀.2.isAncestor_iff_eq_or_isAncestor_treeParent hne0z, ← treePred_def, hT₀_pred,
          show pMap zm = oF by simp [pMap, hne1z.symm, hne2z.symm],
          T₀.2.isAncestor_root_iff] at hu
        exact hu.elim hne2z hne02
    rw [treeFunctionalRpow_eq_sum_erase, herase,
      Finset.sum_insert (by simp [hne1z.symm, hne2z.symm]), Finset.sum_pair hne12,
      hT₀_pred, hT₀_pred, hT₀_pred]
    simp only [pMap, hne1z.symm, hne2z.symm, or_self, ↓reduceIte, true_or, or_true]
    rw [subtreeCoeff_def, hsub_z, finsum_mem_coe_finset,
      Finset.sum_insert (by simp [hne1z.symm, hne2z.symm]), Finset.sum_pair hne12,
      subtreeCoeff_def, hsub_1, finsum_mem_singleton,
      subtreeCoeff_def, hsub_2, finsum_mem_singleton]
    have ha_z : aF zm = 0 := rfl
    have ha_1 : aF x₁ = 1 := rfl
    have ha_2 : aF x₂ = 1 := rfl
    have hdz : dF oF zm = (ceSeq m) ^ 2 := rfl
    have hd1 : dF zm x₁ = (ceSeq m) ^ 2 := rfl
    have hd2 : dF zm x₂ = (ceSeq m) ^ 2 := rfl
    rw [ha_z, ha_1, ha_2, hdz, hd1, hd2, zero_add]
    norm_num only
    simp only [one_mul]
    have hcs : (0 : ℝ) ≤ ceSeq m := by linarith [ceSeq_gt_half m]
    have hsq : ((ceSeq m) ^ 2) ^ (1 / 2 : ℝ) = ceSeq m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcs]; norm_num
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      Real.mul_rpow (by norm_num) (sq_nonneg _), hsq]
    ring
  have hupper : ‖deltaSum (1 / 2 : ℝ) dF oF aF‖ ^ (1 / 2 : ℝ) ≤ (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m :=
    (norm_rpow_le_treeFunctionalRpow hdF T₀.2 aF).trans_eq hT₀_val
  have hlower : (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m ≤
      ‖deltaSum (1 / 2 : ℝ) dF oF aF‖ ^ (1 / 2 : ℝ) := by
    obtain ⟨T, hT⟩ := exists_rootedTree_norm_rpow_eq hdF aF
    rw [hT]
    by_cases hdeg : (treeDesc T.2 oF zm).ncard < 2
    · exfalso
      have hN_sub : ‖deltaSum (1 / 2 : ℝ) (subDist dF ({zm}ᶜ : Set F)) ⟨oF, hne0z.symm⟩
            (fun u ↦ aF u.1)‖ ^ (1 / 2 : ℝ) ≤ treeFunctionalRpow (1 / 2 : ℝ) dF oF T.2 aF := by
        have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨oF, hne0z.symm⟩)
          (hdF.restrict ({zm}ᶜ : Set F))
        have hle := norm_sub_le_treeFunctional_of_lt_two hdF hne0z (rfl : aF zm = 0) T hdeg
        have hp := Real.rpow_le_rpow (hpb.norm_nonneg _) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [treeFunctional_rpow (by norm_num) dF oF T.2 aF] at hp
      let N₃ : Set F := ({zm}ᶜ : Set F)
      let oN : N₃ := ⟨oF, hne0z.symm⟩
      let x1N : N₃ := ⟨x₁, hne1z⟩
      let x2N : N₃ := ⟨x₂, hne2z⟩
      have hN₃_eq : ∀ w : N₃, w = oN ∨ w = x1N ∨ w = x2N := fun ⟨w, hw⟩ ↦ by
        rcases hF_cases w with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd rfl hw]
      have hds_N₃ : deltaSum (1 / 2 : ℝ) (subDist dF N₃) oN (fun u ↦ aF u.1) =
          (1 : ℝ) • (NormedSpace.LipschitzFreeP.delta x1N :
              NormedSpace.LipschitzFreeP (1 / 2 : ℝ) (subDist dF N₃) oN) +
            (1 : ℝ) • (NormedSpace.LipschitzFreeP.delta x2N :
              NormedSpace.LipschitzFreeP (1 / 2 : ℝ) (subDist dF N₃) oN) := by
        have hx12N : x1N ≠ x2N := fun h ↦ hne12 (congrArg Subtype.val h)
        have hx1oN : x1N ≠ oN := fun h ↦ hne01 (congrArg Subtype.val h)
        have hx2oN : x2N ≠ oN := fun h ↦ hne02 (congrArg Subtype.val h)
        rw [deltaSum_eq_sum_erase, show (Finset.univ.erase oN : Finset N₃) = {x1N, x2N} by
          ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun hw ↦ by rcases hN₃_eq w with h | h | h <;> tauto,
            by rintro (rfl | rfl) <;> assumption⟩,
          Finset.sum_pair hx12N]
        rfl
      have hN_two := twoPointsFormula_of_eq (hdF.restrict N₃) hN₃_eq 1 1
      have hdx1 : dF x1N.1 oN.1 = 1 := by
        change ceDist (.inl 1) (.inl 0) = 1; simp [ceDist, ceRawDist]
      have hdx2 : dF x2N.1 oN.1 = 1 := by
        change ceDist (.inl 2) (.inl 0) = 1; simp [ceDist, ceRawDist]
      have hd12 : dF x1N.1 x2N.1 = 1 := by
        change ceDist (.inl 1) (.inl 2) = 1; simp [ceDist, ceRawDist]
      rw [hdx1, hdx2, hd12] at hN_two
      have hnorm_N₃ : ‖deltaSum (1 / 2 : ℝ) (subDist dF N₃) oN (fun u ↦ aF u.1)‖ ^ (1 / 2 : ℝ) =
          2 := by
        rw [hds_N₃, hN_two]
        norm_num only
        have hsqrt2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        rw [min_self, min_eq_left (by linarith)]
      have h2lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
        have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) < (3 / 2) ^ 2) (by norm_num : (0 : ℝ) < 1 / 2)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hle_2 : (2 : ℝ) ≤ (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m :=
        hnorm_N₃.symm.trans_le (hN_sub.trans (hT.symm.trans_le hupper))
      have hlt_2 : (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m < 2 := by
        calc (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m
            ≤ (2 ^ (1 / 2 : ℝ) + 2) * (11 / 20) :=
              mul_le_mul_of_nonneg_left (ceSeq_le_eleven_twentieth m) (by positivity)
          _ < (3 / 2 + 2) * (11 / 20) := by linarith
          _ < 2 := by norm_num
      linarith
    · push Not at hdeg
      have hdesc_sub : treeDesc T.2 oF zm ⊆ {x₁, x₂} := fun u hu ↦ by
        have hmem := (mem_treeDesc_iff T.2).mp hu
        rcases hF_cases u with rfl | rfl | rfl | rfl
        · exact absurd rfl hmem.ne_root
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · exact absurd rfl hmem.ne
      have hdesc_eq : treeDesc T.2 oF zm = {x₁, x₂} := by
        refine Set.eq_of_subset_of_ncard_le hdesc_sub ?_ (Set.toFinite _)
        calc ({x₁, x₂} : Set F).ncard ≤ 2 := by rw [Set.ncard_pair hne12]
          _ ≤ (treeDesc T.2 oF zm).ncard := hdeg
      have hx1_mem : x₁ ∈ treeDesc T.2 oF zm := hdesc_eq ▸ Set.mem_insert x₁ {x₂}
      have hx2_mem : x₂ ∈ treeDesc T.2 oF zm :=
        hdesc_eq ▸ Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂)
      have hp1 : treePred T.2 oF x₁ = zm := treePred_eq_of_mem_treeDesc T.2 hx1_mem
      have hp2 : treePred T.2 oF x₂ = zm := treePred_eq_of_mem_treeDesc T.2 hx2_mem
      have hpz : treePred T.2 oF zm = oF := by
        rcases hF_cases (treePred T.2 oF zm) with h | h | h | h
        · exact h
        · exfalso; have r1 := treeRank_treePred_add_one T.2 hne01
          have rz := treeRank_treePred_add_one T.2 hne0z; rw [hp1] at r1; rw [h] at rz; omega
        · exfalso; have r2 := treeRank_treePred_add_one T.2 hne02
          have rz := treeRank_treePred_add_one T.2 hne0z; rw [hp2] at r2; rw [h] at rz; omega
        · exact absurd h (treePred_ne_self T.2 hne0z)
      have hTeq : T = T₀ := by
        apply Subtype.ext; apply SimpleGraph.ext; ext u v
        rw [adj_iff_treePred T.2 oF, adj_iff_treePred T₀.2 oF]
        have hall : ∀ w : F, treePred T.2 oF w = treePred T₀.2 oF w := fun w ↦ by
          rcases hF_cases w with rfl | rfl | rfl | rfl
          · rw [treePred_root, treePred_root]
          · rw [hp1, hT₀_pred]; simp [pMap]
          · rw [hp2, hT₀_pred]; simp [pMap]
          · rw [hpz, hT₀_pred]; simp [pMap, hne1z.symm, hne2z.symm]
        rw [hall u, hall v]
      rw [hTeq, hT₀_val]
  have hnorm_eq : ‖deltaSum (1 / 2 : ℝ) dF oF aF‖ ^ (1 / 2 : ℝ) = (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m :=
    le_antisymm hupper hlower
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := oF) hdF
  have hsq := congrArg (· ^ 2) hnorm_eq
  rw [← Real.rpow_natCast (‖deltaSum (1 / 2 : ℝ) dF oF aF‖ ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (hpb.norm_nonneg _), show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at hsq
  exact hsq

/-- Counterexample showing that when `M` is infinite, the `sInf` in excess-point elimination
over finite supersets `N ⊆ F ⊆ M` with `(F \ N).ncard = N.ncard - 2` need not be attained as a
minimum (`Fin 3 ⊕ ℕ` with `p = 1 / 2` and a strictly decreasing auxiliary sequence). -/
theorem not_isLeast_addTooManyPoints_infinite :
    ∃ (M : Type) (d : M → M → ℝ) (N : Set M) (o : M) (ho : o ∈ N) (a : M → ℝ),
      Metric.IsPMetric (1 / 2 : ℝ) d ∧ N.Finite ∧ 3 ≤ N.ncard ∧
      ((N.ncard - 2 : ℕ) : ℕ∞) < (Nᶜ : Set M).encard ∧ (∀ x ∉ N, a x = 0) ∧
      ¬ ∃ r₀ : ℝ, IsLeast
        {r : ℝ | ∃ (F : Set M) (_ : F.Finite) (hNF : N ⊆ F), (F \ N).ncard = N.ncard - 2 ∧
          r = ‖deltaSum (1 / 2 : ℝ) (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖}
        r₀ := by
  let N : Set (Fin 3 ⊕ ℕ) := Set.range Sum.inl
  let o : Fin 3 ⊕ ℕ := Sum.inl 0
  let a : Fin 3 ⊕ ℕ → ℝ := fun x ↦ match x with | .inl 1 => 1 | .inl 2 => 1 | _ => 0
  have ho : o ∈ N := Set.mem_range_self 0
  have hNfin : N.Finite := Set.finite_range Sum.inl
  have hN3_eq : N.ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hMNinf : (Nᶜ : Set (Fin 3 ⊕ ℕ)).Infinite := by
    have heq : (Nᶜ : Set (Fin 3 ⊕ ℕ)) = Set.range Sum.inr := by
      ext x; rcases x with i | m <;> simp [N]
    rw [heq]; exact Set.infinite_range_of_injective Sum.inr_injective
  refine ⟨Fin 3 ⊕ ℕ, ceDist, N, o, ho, a, isPMetric_ceDist, hNfin, by omega, ?_, ?_, ?_⟩
  · rw [hMNinf.encard_eq]; exact WithTop.coe_lt_top _
  · rintro (_ | m) hx
    · exact absurd ⟨_, rfl⟩ hx
    · rfl
  · rintro ⟨r₀, hmem, hlb⟩
    rcases hmem with ⟨F, hFfin, hNF, hFcard, rfl⟩
    have hF_sdiff_ne : (F \ N).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x₀, hx₀F, hx₀N⟩ := hF_sdiff_ne
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, x₀ = Sum.inr m := by
      rcases x₀ with i | m
      · exact absurd ⟨i, rfl⟩ hx₀N
      · exact ⟨m, rfl⟩
    let Fm : Set (Fin 3 ⊕ ℕ) := insert (Sum.inr m) N
    have hF_eq : F = Fm := by
      have hsdiff_eq : F \ N = {Sum.inr m} :=
        (Set.eq_of_subset_of_ncard_le
          (Set.singleton_subset_iff.mpr (⟨hx₀F, hx₀N⟩ : Sum.inr m ∈ F \ N))
          (by rw [Set.ncard_singleton, hFcard, hN3_eq]) (hFfin.sdiff (t := N))).symm
      ext x; constructor
      · intro hx; by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · have hx' : x ∈ F \ N := ⟨hx, hxN⟩
          rw [hsdiff_eq, Set.mem_singleton_iff] at hx'; exact Or.inl hx'
      · rintro (rfl | hxN)
        · exact hx₀F
        · exact hNF hxN
    let Fmp : Set (Fin 3 ⊕ ℕ) := insert (Sum.inr (m + 1)) N
    have hNFmp : N ⊆ Fmp := Set.subset_insert _ _
    have hFmp_card : (Fmp \ N).ncard = N.ncard - 2 := by
      have hs : Fmp \ N = {Sum.inr (m + 1)} := by
        ext x; simp only [Fmp, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, fun ⟨i, hi⟩ ↦ by
          rw [h] at hi; exact Sum.inl_ne_inr hi⟩⟩
      rw [hs, Set.ncard_singleton, hN3_eq]
    have hle_m := hlb ⟨Fmp, hNfin.insert _, hNFmp, hFmp_card, rfl⟩
    have hv_m := ceFinset_norm m
    have hv_mp := ceFinset_norm (m + 1)
    have hlt_seq : (2 ^ (1 / 2 : ℝ) + 2) * ceSeq (m + 1) <
        (2 ^ (1 / 2 : ℝ) + 2) * ceSeq m :=
      mul_lt_mul_of_pos_left (ceSeq_strictAnti (Nat.lt_succ_self m)) (by positivity)
    have hlt_sq : ((2 ^ (1 / 2 : ℝ) + 2) * ceSeq (m + 1)) ^ 2 <
        ((2 ^ (1 / 2 : ℝ) + 2) * ceSeq m) ^ 2 := by
      have hpos : 0 < (2 ^ (1 / 2 : ℝ) + 2) * ceSeq (m + 1) :=
        mul_pos (by positivity) ((ceSeq_gt_half (m + 1)).trans' (by norm_num))
      exact sq_lt_sq' (by linarith) hlt_seq
    have heq_sub : ‖deltaSum (1 / 2 : ℝ) (subDist ceDist F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖ =
        ‖deltaSum (1 / 2 : ℝ) (subDist ceDist Fm)
          ⟨o, Set.mem_insert_of_mem _ (Set.mem_range_self 0)⟩ (fun u ↦ a u.1)‖ := by
      let e : ↥F ≃ ↥Fm :=
        { toFun := fun u ↦ ⟨u.1, hF_eq ▸ u.2⟩
          invFun := fun v ↦ ⟨v.1, hF_eq.symm ▸ v.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      let _ : Finite ↥F := hFfin
      have hfin_a : {u : ↥F | a u.1 ≠ 0}.Finite := Set.toFinite _
      have he := norm_deltaSum_eq_of_isometry (isPMetric_ceDist.restrict F)
        (isPMetric_ceDist.restrict Fm) e (fun _ _ ↦ rfl) ⟨o, hNF ho⟩ hfin_a
      have he_o : e ⟨o, hNF ho⟩ = ⟨o, Set.mem_insert_of_mem _ (Set.mem_range_self 0)⟩ :=
        Subtype.ext rfl
      rw [← he, he_o]
      exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
    rw [heq_sub, hv_m] at hle_m
    rw [hv_mp] at hle_m
    linarith

end InfiniteCounterexample

/-! ### 3. Reduction of `absAmen p q n` to `absAmenBounded p q n (2 * n - 1)` -/

section AbsAmenReduction

private lemma bddAbove_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), ?_⟩
  rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans ?_
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le
  have hsub : (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) := fun _ hx h ↦ hx (h ▸ ho)
  have hle_k : (Nᶜ : Set M).ncard ≤ k :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simpa [Nat.card_coe_set_eq] using hM)
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

private lemma one_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) :
    1 ≤ absAmenBounded p q n k := by
  have hdq : Metric.IsPMetric q (discreteDist : Fin 2 → Fin 2 → ℝ) :=
    isPMetric_discreteDist (hp0.trans_le hpq) hq1
  have hdp := hdq.mono hp0 hpq
  have hne : {C : ℝ | IsPAmenableWith p (discreteDist : Fin 2 → Fin 2 → ℝ) Set.univ C}.Nonempty :=
    exists_isPAmenableWith_of_finite hdp Set.univ
  have h1 : 1 ≤ amenConst p (discreteDist : Fin 2 → Fin 2 → ℝ) Set.univ :=
    one_le_amenConst ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩ hne
  have hNcard : Nat.card ↥((Set.univ : Set (Fin 2)) \ {0}) ≤ n := by
    have hs : (Set.univ : Set (Fin 2)) \ {0} = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  have hMcard : Nat.card ↥({0}ᶜ : Set (Fin 2)) ≤ k := by
    have hs : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]; omega
  rw [absAmenBounded_def]
  exact h1.trans (le_csSup (bddAbove_absAmenBounded hp0 hpq n k)
    ⟨Fin 2, inferInstance, discreteDist, Set.univ, 0, hdq, Set.mem_univ 0, hNcard, hMcard, rfl⟩)

private lemma amenConst_le_of_finite_supersets {p q C : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hC_pos : 0 < C) (h1C : 1 ≤ C) {M : Type u} {d : M → M → ℝ}
    (hdq : Metric.IsPMetric q d) {N : Set M} (hNfin : N.Finite) {o : M} (ho : o ∈ N)
    (hsmall_bd : (Nᶜ : Set M).encard ≤ ((N.ncard - 2 : ℕ) : ℕ∞) → amenConst p d N ≤ C)
    (hlarge_bd : ∀ (F : Set M), F.Finite → N ⊆ F → (F \ N).ncard = N.ncard - 2 →
      @amenConst p ↥F (subDist d F) (Subtype.val ⁻¹' N) ≤ C) :
    amenConst p d N ≤ C := by
  have hdp := hdq.mono hp0 hpq
  let _ : Finite N := hNfin
  rcases le_or_gt N.ncard 2 with hN2 | hN3
  · exact (amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two hdp hNfin hN2)).trans h1C
  · by_cases hsmall : (Nᶜ : Set M).encard ≤ ((N.ncard - 2 : ℕ) : ℕ∞)
    · exact hsmall_bd hsmall
    · push Not at hsmall
      refine amenConst_le_of_isPAmenableWith
        ((isPAmenableWith_iff_forall_deltaSum_of_finite hdp ho).mpr ⟨hC_pos.le, fun a ha ↦ ?_⟩)
      rw [addTooManyPoints_norm hdp hNfin ho hsmall ha]
      have hSopt_ne : {r : ℝ | ∃ (F : Set M) (_ : F.Finite) (hNF : N ⊆ F),
          (F \ N).ncard = N.ncard - 2 ∧
          r = ‖deltaSum p (subDist d F) ⟨o, hNF ho⟩ (fun u ↦ a u.1)‖}.Nonempty := by
        obtain ⟨T, hTM, hTenc⟩ := Set.exists_subset_encard_eq hsmall.le
        have hTfin := Set.finite_of_encard_eq_coe hTenc
        have hTnc : T.ncard = N.ncard - 2 := by rw [Set.ncard_def, hTenc, ENat.toNat_natCast]
        have hs : (N ∪ T) \ N = T := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, hTM hx⟩⟩
        exact ⟨_, N ∪ T, hNfin.union hTfin, Set.subset_union_left, by rw [hs, hTnc], rfl⟩
      rw [mul_comm]; refine (div_le_iff₀ hC_pos).mp (le_csInf hSopt_ne ?_)
      rintro r ⟨F, hFfin, hNF, hFcard, rfl⟩
      refine (div_le_iff₀ hC_pos).mpr ?_
      let _ : Finite F := hFfin
      let oF : ↥F := ⟨o, hNF ho⟩
      let NF : Set ↥F := Subtype.val ⁻¹' N
      rw [← norm_deltaSum_preimage_eq hdp hNF ho (Set.toFinite _)]
      have hFbd := norm_deltaSum_le_amenConst_mul (hdp.restrict F) (show oF ∈ NF from ho)
        (exists_isPAmenableWith_of_finite (hdp.restrict F) NF)
        (fun u hu ↦ ha u.1 hu) (Set.toFinite _)
      exact hFbd.trans ((mul_le_mul_of_nonneg_right (hlarge_bd F hFfin hNF hFcard)
        ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := oF) (hdp.restrict F)).norm_nonneg
          (deltaSum p (subDist d F) oF (fun u ↦ a u.1)))).trans_eq (mul_comm C _))

/-- Reduction of `absAmen p q n` to `absAmenBounded p q n (2 * n - 1)` for `0 < p ≤ q ≤ 1` and
`2 ≤ n`. -/
theorem absAmen_eq_absAmenBounded_two_mul_sub_one {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n : ℕ} (hn2 : 2 ≤ n) :
    absAmen p q n = absAmenBounded p q n (2 * n - 1) := by
  have h1_le_bdd : 1 ≤ absAmenBounded p q n (2 * n - 1) :=
    one_le_absAmenBounded hp0 hpq hq1 (by omega) (by omega)
  have h0_lt_bdd : 0 < absAmenBounded p q n (2 * n - 1) := by linarith
  have hbdd_absBounded := bddAbove_absAmenBounded hp0 hpq n (2 * n - 1)
  have hle_space : ∀ (N : Type) [Finite N] (dN : N → N → ℝ) (o : N),
      Metric.IsPMetric q dN → Nat.card ↥({o}ᶜ : Set N) ≤ n →
      absAmenSpace p q dN ≤ absAmenBounded p q n (2 * n - 1) := by
    intro N _ dN o hdN hNle
    have hSsp_ne : {r : ℝ | ∃ (M' : Type) (dM' : M' → M' → ℝ) (ι : N → M'),
        Metric.IsPMetric q dM' ∧ Function.Injective ι ∧
        (∀ x y : N, dM' (ι x) (ι y) = dN x y) ∧
        r = amenConst p dM' (Set.range ι)}.Nonempty :=
      ⟨amenConst p dN (Set.range id), N, dN, id, hdN, Function.injective_id, fun _ _ ↦ rfl, rfl⟩
    rw [absAmenSpace_def]
    refine csSup_le hSsp_ne ?_
    rintro r ⟨M', dM', ι, hdM', hι_inj, _, rfl⟩
    let N' : Set M' := Set.range ι; let o' : M' := ι o
    have ho' : o' ∈ N' := ⟨o, rfl⟩; have hN'fin : N'.Finite := Set.finite_range ι
    have hN'card_sdiff : (N' \ {o'}).ncard = Nat.card ↥({o}ᶜ : Set N) := by
      have himg : ι '' ({o}ᶜ : Set N) = N' \ {o'} := by
        ext y; simp only [N', o', Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_sdiff, Set.mem_range]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, h⟩, fun h' ↦ hx (hι_inj (h.trans h'))⟩,
          fun ⟨⟨x, h⟩, hx⟩ ↦ ⟨x, fun h' ↦ hx (h.symm.trans (congrArg ι h')), h⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ hι_inj, Nat.card_coe_set_eq]
    have hN'card : N'.ncard = (N' \ {o'}).ncard + 1 :=
      (Set.ncard_sdiff_singleton_add_one ho' hN'fin).symm
    refine amenConst_le_of_finite_supersets hp0 hpq h0_lt_bdd h1_le_bdd hdM' hN'fin ho' ?_ ?_
    · intro hsmall
      have hM's_fin : (N'ᶜ : Set M').Finite := Set.finite_of_encard_le_coe hsmall
      have hM'fin : Finite M' := Set.finite_univ_iff.mp <|
        (show (Set.univ : Set M') = N' ∪ (N'ᶜ : Set M') by simp) ▸ hN'fin.union hM's_fin
      have hM's_nc : (N'ᶜ : Set M').ncard ≤ N'.ncard - 2 := by
        have hs : (N'ᶜ : Set M').encard ≤ ((N'.ncard - 2 : ℕ) : ℕ∞) := hsmall
        rw [hM's_fin.encard_eq_coe] at hs; exact_mod_cast hs
      have hNcard_le : Nat.card ↥(N' \ {o'}) ≤ n := by rwa [Nat.card_coe_set_eq, hN'card_sdiff]
      have hMcard_le : Nat.card ↥({o'}ᶜ : Set M') ≤ 2 * n - 1 := by
        rw [Nat.card_coe_set_eq]
        have hdisj : Disjoint (N' \ {o'}) (N'ᶜ : Set M') :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
        have hunion : (N' \ {o'}) ∪ (N'ᶜ : Set M') = ({o'}ᶜ : Set M') := by
          ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
          exact ⟨by rintro (⟨_, hxo⟩ | hxN); exacts [hxo, fun h ↦ hxN (h ▸ ho')],
            fun hxo ↦ by by_cases hxN : x ∈ N' <;> [exact Or.inl ⟨hxN, hxo⟩; exact Or.inr hxN]⟩
        rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) hM's_fin]; omega
      rw [absAmenBounded_def]
      exact le_csSup hbdd_absBounded ⟨M', hM'fin, dM', N', o', hdM', ho', hNcard_le, hMcard_le,
        rfl⟩
    · intro F hFfin hNF hFcard
      let _ : Finite F := hFfin
      let oF : ↥F := ⟨o', hNF ho'⟩; let NF : Set ↥F := Subtype.val ⁻¹' N'
      rw [absAmenBounded_def]
      refine le_csSup hbdd_absBounded ⟨↥F, hFfin, subDist dM' F, NF, oF, hdM'.restrict F,
        (show oF ∈ NF from ho'), ?_, ?_, rfl⟩
      · have himg : (Subtype.val : ↥F → M') '' (NF \ {oF}) = N' \ {o'} := by
          ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff,
            Subtype.exists, exists_and_right, exists_eq_right, NF, oF]
          exact ⟨fun ⟨_, hxN, hxo⟩ ↦ ⟨hxN, fun h ↦ hxo (Subtype.ext h)⟩,
            fun ⟨hxN, hxo⟩ ↦ ⟨hNF hxN, hxN, fun h ↦ hxo (congrArg Subtype.val h)⟩⟩
        rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
          hN'card_sdiff]
        exact hNle
      · have himg : (Subtype.val : ↥F → M') '' ({oF}ᶜ : Set ↥F) = (N' \ {o'}) ∪ (F \ N') := by
          ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
            Set.mem_union, Set.mem_sdiff, Subtype.exists, exists_and_right, exists_eq_right, oF]
          constructor
          · rintro ⟨hxF, hxo⟩
            by_cases hxN : x ∈ N'
            · exact Or.inl ⟨hxN, fun h ↦ hxo (Subtype.ext h)⟩
            · exact Or.inr ⟨hxF, hxN⟩
          · rintro (⟨hxN, hxo⟩ | ⟨hxF, hxN⟩)
            · exact ⟨hNF hxN, fun h ↦ hxo (congrArg Subtype.val h)⟩
            · exact ⟨hxF, fun h ↦ hxN (by rw [show x = o' from congrArg Subtype.val h]; exact ho')⟩
        have hdisj : Disjoint (N' \ {o'}) (F \ N') :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
        rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
          Set.ncard_union_eq hdisj (hN'fin.sdiff (t := _)) (hFfin.sdiff (t := _)), hFcard,
          hN'card, hN'card_sdiff]
        omega
  refine le_antisymm ?_ ?_
  · rw [absAmen_def]
    refine Real.sSup_le ?_ (absAmenBounded_nonneg p q n (2 * n - 1))
    rintro r ⟨N, _, dN, o, hdN, hNle, rfl⟩
    exact hle_space N dN o hdN hNle
  · have hbdd_absAmen : BddAbove {r : ℝ | ∃ (N : Type) (_ : Finite N) (dN : N → N → ℝ) (o : N),
        Metric.IsPMetric q dN ∧ Nat.card ↥({o}ᶜ : Set N) ≤ n ∧ r = absAmenSpace p q dN} :=
      ⟨absAmenBounded p q n (2 * n - 1), by
        rintro r ⟨N, _, dN, o, hdN, hNle, rfl⟩; exact hle_space N dN o hdN hNle⟩
    rw [absAmenBounded_def]
    refine Real.sSup_le ?_ (absAmen_nonneg p q n)
    rintro r ⟨M, _, d, N, o, hdq, hoN, hNle, _, rfl⟩
    have _ : Finite N := Set.finite_coe_iff.mpr (Set.toFinite N)
    have hbdd_sp : BddAbove {r : ℝ | ∃ (M' : Type) (dM' : M' → M' → ℝ) (ι : ↥N → M'),
        Metric.IsPMetric q dM' ∧ Function.Injective ι ∧
        (∀ x y : ↥N, dM' (ι x) (ι y) = subDist d N x y) ∧
        r = amenConst p dM' (Set.range ι)} := by
      refine ⟨(n : ℝ) ^ (1 / q), ?_⟩
      rintro r ⟨M', dM', ι, hdM', hι_inj, _, rfl⟩
      let N' : Set M' := Set.range ι; let o' : M' := ι ⟨o, hoN⟩
      have ho' : o' ∈ N' := ⟨⟨o, hoN⟩, rfl⟩; have hN'fin : N'.Finite := Set.finite_range ι
      have hnq_pos : (0 : ℝ) < (n : ℝ) ^ (1 / q) := by positivity
      have h1_nq : (1 : ℝ) ≤ (n : ℝ) ^ (1 / q) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (one_div_pos.mpr hdM'.pos).le
      have hN's_le : (N' \ {o'}).ncard ≤ n := by
        have hsub : N' \ {o'} = (ι : ↥N → M') '' {u : ↥N | u ≠ ⟨o, hoN⟩} := by
          ext y; simp only [N', o', Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff,
            Set.mem_image, ne_eq]
          exact ⟨fun ⟨⟨u, hu⟩, huo⟩ ↦ ⟨u, fun h ↦ huo (hu.symm.trans (congrArg ι h)), hu⟩,
            fun ⟨u, huo, hu⟩ ↦ ⟨⟨u, hu⟩, fun h ↦ huo (hι_inj (hu.trans h))⟩⟩
        rw [hsub, Set.ncard_image_of_injective _ hι_inj]
        have heq : (Subtype.val : ↥N → M) '' {u : ↥N | u ≠ ⟨o, hoN⟩} = N \ {o} := by
          ext x; simp only [Set.mem_image, ne_eq, Set.mem_ofPred_eq, Set.mem_sdiff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨u, huo, hux⟩ ↦ ⟨hux ▸ u.2, fun h ↦ huo (Subtype.ext (hux.trans h))⟩,
            fun ⟨hxN, hxo⟩ ↦ ⟨⟨x, hxN⟩, fun h ↦ hxo (congrArg Subtype.val h), rfl⟩⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, ← Nat.card_coe_set_eq]
        exact hNle
      have hN'card : N'.ncard = (N' \ {o'}).ncard + 1 :=
        (Set.ncard_sdiff_singleton_add_one ho' hN'fin).symm
      refine amenConst_le_of_finite_supersets hp0 hpq hnq_pos h1_nq hdM' hN'fin ho' ?_ ?_
      · intro hsmall
        have hM's_fin : (N'ᶜ : Set M').Finite := Set.finite_of_encard_le_coe hsmall
        have hM'fin : Finite M' := Set.finite_univ_iff.mp <|
          (show (Set.univ : Set M') = N' ∪ (N'ᶜ : Set M') by simp) ▸ hN'fin.union hM's_fin
        have hM's_nc : (N'ᶜ : Set M').ncard ≤ N'.ncard - 2 := by
          have hs : (N'ᶜ : Set M').encard ≤ ((N'.ncard - 2 : ℕ) : ℕ∞) := hsmall
          rw [hM's_fin.encard_eq_coe] at hs; exact_mod_cast hs
        refine (amenConst_le_rpow_of_finite hp0 hpq hdM' ho').2.trans ?_
        refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdM'.pos).le
        exact_mod_cast (by omega : (N'ᶜ : Set M').ncard + 1 ≤ n)
      · intro F hFfin hNF' hFcard
        let _ : Finite F := hFfin
        let oF : ↥F := ⟨o', hNF' ho'⟩; let NF : Set ↥F := Subtype.val ⁻¹' N'
        have hFc_img : (Subtype.val : ↥F → M') '' (NFᶜ : Set ↥F) = F \ N' := by
          ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff, NF]
          exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨hux ▸ u.2, hux ▸ hu⟩,
            fun ⟨hxF, hxN⟩ ↦ ⟨⟨x, hxF⟩, hxN, rfl⟩⟩
        have hFc_nc : (NFᶜ : Set ↥F).ncard = N'.ncard - 2 := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hFc_img, hFcard]
        refine (amenConst_le_rpow_of_finite hp0 hpq (hdM'.restrict F)
          (show oF ∈ NF from ho')).2.trans ?_
        rw [hFc_nc]
        refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdM'.pos).le
        exact_mod_cast (by omega : N'.ncard - 2 + 1 ≤ n)
    have hsp_mem : amenConst p d N ≤ absAmenSpace p q (subDist d N) := by
      have heq_range : Set.range (Subtype.val : ↥N → M) = N := Subtype.range_coe
      rw [absAmenSpace_def]
      exact le_csSup hbdd_sp ⟨M, d, Subtype.val, hdq, Subtype.val_injective, fun _ _ ↦ rfl,
        by rw [heq_range]⟩
    have hN_card_eq : Nat.card ↥({(⟨o, hoN⟩ : ↥N)}ᶜ : Set ↥N) ≤ n := by
      have heq : (Subtype.val : ↥N → M) '' ({(⟨o, hoN⟩ : ↥N)}ᶜ : Set ↥N) = N \ {o} := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxN, hxo⟩ ↦ ⟨hxN, fun h ↦ hxo (Subtype.ext h)⟩,
          fun ⟨hxN, hxo⟩ ↦ ⟨hxN, fun h ↦ hxo (congrArg Subtype.val h)⟩⟩
      rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective, heq,
        ← Nat.card_coe_set_eq]
      exact hNle
    rw [absAmen_def]
    exact hsp_mem.trans (le_csSup hbdd_absAmen ⟨↥N, inferInstance, subDist d N, ⟨o, hoN⟩,
      hdq.restrict N, hN_card_eq, rfl⟩)

end AbsAmenReduction

/-! ### 4. Binary Steiner Trees (`prop:addTooManyPoints(b)`) -/

section BinarySteinerTrees

/-- The family `binarySteinerTrees N o` of rooted trees `T` on `M` with root `o` satisfying
`treeLeaves T.2 o = N \ {o}`, `(treeDesc T.2 o o).ncard = 1`, and `(treeDesc T.2 o z).ncard = 2`
for every `z ∈ (Nᶜ : Set M)`. -/
def binarySteinerTrees {M : Type u} (N : Set M) (o : M) : Set (RootedTree M o) :=
  {T : RootedTree M o | treeLeaves T.2 o = N \ {o} ∧
    (treeDesc T.2 o o).ncard = 1 ∧
    ∀ z ∈ (Nᶜ : Set M), (treeDesc T.2 o z).ncard = 2}

theorem binarySteinerTrees_def {M : Type u} (N : Set M) (o : M) :
    binarySteinerTrees N o = {T : RootedTree M o | treeLeaves T.2 o = N \ {o} ∧
      (treeDesc T.2 o o).ncard = 1 ∧ ∀ z ∈ (Nᶜ : Set M), (treeDesc T.2 o z).ncard = 2} := by
  rfl

@[simp]
theorem mem_binarySteinerTrees_iff {M : Type u} {N : Set M} {o : M} {T : RootedTree M o} :
    T ∈ binarySteinerTrees N o ↔
      treeLeaves T.2 o = N \ {o} ∧ (treeDesc T.2 o o).ncard = 1 ∧
        ∀ z ∈ (Nᶜ : Set M), (treeDesc T.2 o z).ncard = 2 := by
  exact Iff.rfl

/-- Whenever `M` is finite, `o ∈ N`, `3 ≤ N.ncard`, and `(Nᶜ : Set M).ncard = N.ncard - 2`,
`binarySteinerTrees N o` is nonempty (realized by a binary caterpillar on `Nᶜ`). -/
theorem binarySteinerTrees_nonempty {M : Type u} [Finite M] {N : Set M} {o : M} (ho : o ∈ N)
    (hN3 : 3 ≤ N.ncard) (heq : (Nᶜ : Set M).ncard = N.ncard - 2) :
    (binarySteinerTrees N o).Nonempty := by
  classical
  let _ : Fintype ↥(Nᶜ : Set M) := Fintype.ofFinite _
  let _ : Fintype ↥(N \ {o}) := Fintype.ofFinite _
  let k : ℕ := (Nᶜ : Set M).ncard
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hL_card : (N \ {o}).ncard = k + 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
    dsimp only [k]; omega
  let eS : Fin k ≃ ↥(Nᶜ : Set M) :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let eL : Fin (k + 1) ≃ ↥(N \ {o}) :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      hL_card])).symm
  let p : M → M := fun w ↦
    if hw : w ∈ (Nᶜ : Set M) then
      let i := eS.symm ⟨w, hw⟩
      if h0 : (i : ℕ) = 0 then o else (eS ⟨(i : ℕ) - 1, by omega⟩).1
    else if hwN : w ∈ N \ {o} then
      let j := eL.symm ⟨w, hwN⟩
      if hj : (j : ℕ) < k then (eS ⟨j, hj⟩).1 else (eS ⟨k - 1, by omega⟩).1
    else o
  have hp0 : p o = o := by
    have h1 : o ∉ (Nᶜ : Set M) := fun h ↦ h ho
    have h2 : o ∉ N \ {o} := fun h ↦ h.2 rfl
    simp only [p, h1, ↓reduceDIte, h2]
  let rk : M → ℕ := fun w ↦
    if hw : w ∈ (Nᶜ : Set M) then (eS.symm ⟨w, hw⟩ : ℕ) + 1
    else if _ : w ∈ N \ {o} then k + 1 else 0
  have hp_rk : ∀ w : M, w ≠ o → rk (p w) < rk w := fun w hwo ↦ by
    by_cases hw : w ∈ (Nᶜ : Set M)
    · dsimp only [p]; simp only [hw, ↓reduceDIte]
      split_ifs with h0
      · have hrk_o : rk o = 0 := by
          have h1 : o ∉ (Nᶜ : Set M) := fun h ↦ h ho
          have h2 : o ∉ N \ {o} := fun h ↦ h.2 rfl
          simp only [rk, h1, ↓reduceDIte, h2]
        have hrk_pos : 0 < rk w := by
          dsimp only [rk]; simp only [hw, ↓reduceDIte]; exact Nat.zero_lt_succ _
        rw [hrk_o]; exact hrk_pos
      · let u := eS ⟨(eS.symm ⟨w, hw⟩ : ℕ) - 1, by omega⟩
        change rk u.1 < rk w
        dsimp only [rk]; simp only [hw, u.2, ↓reduceDIte]
        have hu_eq : eS.symm ⟨u.1, u.2⟩ = ⟨(eS.symm ⟨w, hw⟩ : ℕ) - 1, by omega⟩ := by
          simp [u]
        rw [hu_eq]; exact Nat.add_lt_add_right (by dsimp; omega) 1
    · have hwN : w ∈ N \ {o} := ⟨by_contra fun hn ↦ hw hn, hwo⟩
      have hp_cases : p w ∈ (Nᶜ : Set M) := by
        dsimp only [p]; simp only [hw, ↓reduceDIte, hwN]; split_ifs <;> exact Subtype.prop _
      dsimp only [rk]; simp only [hw, ↓reduceDIte, hwN, hp_cases]
      dsimp only [p]; simp only [hw, ↓reduceDIte, hwN]
      split_ifs <;> simp only [Subtype.coe_eta, eS.symm_apply_apply] <;>
        exact Nat.add_lt_add_right (by omega) 1
  have hpit : ∀ w : M, ∃ n, p^[n] w = o := by
    suffices h : ∀ n : ℕ, ∀ w : M, rk w ≤ n → ∃ m, p^[m] w = o from fun w ↦ h (rk w) w le_rfl
    intro n; induction n with
    | zero =>
      intro w hw; by_cases hwo : w = o
      · exact ⟨0, hwo⟩
      · exfalso; have := hp_rk w hwo; omega
    | succ n ih =>
      intro w hw; by_cases hwo : w = o
      · exact ⟨0, hwo⟩
      · have := hp_rk w hwo; obtain ⟨m, hm⟩ := ih (p w) (by omega)
        exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩
  let T : RootedTree M o :=
    ⟨SimpleGraph.graphOfParentMap p, SimpleGraph.isTree_graphOfParentMap hp0 hpit⟩
  have hT_pred : ∀ w : M, treePred T.2 o w = p w := treePred_of_parentMap hp0 hpit
  have hmem_desc : ∀ x v : M, v ∈ treeDesc T.2 o x ↔ v ≠ o ∧ p v = x := fun x v ↦ by
    rw [mem_treeDesc_iff]; constructor
    · intro hv; exact ⟨hv.ne_root, (hT_pred v).symm.trans ((treePred_eq_iff T.2 hv.ne_root).mpr hv)⟩
    · rintro ⟨hvo, rfl⟩; rw [← hT_pred v]; exact isChild_treePred T.2 hvo
  have hp_S0 : p (eS ⟨0, hk_pos⟩).1 = o := by
    have hm := (eS ⟨0, hk_pos⟩).2
    have h0 : ((⟨0, hk_pos⟩ : Fin k) : ℕ) = 0 := rfl
    dsimp only [p]
    simp only [hm, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply, h0]
  have hp_Ssucc : ∀ j (hj : j + 1 < k),
      p (eS ⟨j + 1, hj⟩).1 = (eS ⟨j, Nat.lt_of_succ_lt hj⟩).1 := fun j hj ↦ by
    have hm := (eS ⟨j + 1, hj⟩).2
    have hne0 : ¬ ((⟨j + 1, hj⟩ : Fin k) : ℕ) = 0 := by dsimp; omega
    dsimp only [p]
    simp only [hm, ↓reduceDIte, Subtype.coe_eta, eS.symm_apply_apply, hne0]
    exact congrArg Subtype.val (congrArg eS (Fin.ext (Nat.add_sub_cancel j 1)))
  have hp_Llt : ∀ j (hj : j < k), p (eL ⟨j, Nat.lt_succ_of_lt hj⟩).1 = (eS ⟨j, hj⟩).1 :=
    fun j hj ↦ by
      have hm := (eL ⟨j, Nat.lt_succ_of_lt hj⟩).2
      have hn : (eL ⟨j, Nat.lt_succ_of_lt hj⟩).1 ∉ (Nᶜ : Set M) := fun h ↦ h hm.1
      have hjk : ((⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (k + 1)) : ℕ) < k := hj
      dsimp only [p]
      simp only [hn, ↓reduceDIte, hm, Subtype.coe_eta, eL.symm_apply_apply, hjk]
  have hp_Lk : p (eL ⟨k, Nat.lt_succ_self k⟩).1 = (eS ⟨k - 1, by omega⟩).1 := by
    have hm := (eL ⟨k, Nat.lt_succ_self k⟩).2
    have hn : (eL ⟨k, Nat.lt_succ_self k⟩).1 ∉ (Nᶜ : Set M) := fun h ↦ h hm.1
    have hjk : ¬ ((⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) : ℕ) < k := Nat.not_lt.mpr le_rfl
    dsimp only [p]
    simp only [hn, ↓reduceDIte, hm, Subtype.coe_eta, eL.symm_apply_apply, hjk]
  have hdesc_o : treeDesc T.2 o o = {(eS ⟨0, hk_pos⟩).1} := by
    ext v; rw [hmem_desc, Set.mem_singleton_iff]; constructor
    · rintro ⟨hvo, hpo⟩; by_cases hv : v ∈ (Nᶜ : Set M)
      · have h0 : (eS.symm ⟨v, hv⟩ : ℕ) = 0 := by
          by_contra hne0
          have hpv : p v ∈ (Nᶜ : Set M) := by
            dsimp only [p]; simp only [hv, ↓reduceDIte, hne0, ↓reduceDIte]; exact Subtype.prop _
          rw [hpo] at hpv; exact hpv ho
        have heq0 : eS.symm ⟨v, hv⟩ = ⟨0, hk_pos⟩ := Fin.ext h0
        simpa [Subtype.ext_iff] using (Equiv.symm_apply_eq eS).mp heq0
      · exfalso; have hvN : v ∈ N \ {o} := ⟨by_contra fun hn ↦ hv hn, hvo⟩
        have hpv : p v ∈ (Nᶜ : Set M) := by
          dsimp only [p]; simp only [hv, ↓reduceDIte, hvN]; split_ifs <;> exact Subtype.prop _
        rw [hpo] at hpv; exact hpv ho
    · rintro rfl; have hm := (eS ⟨0, hk_pos⟩).2
      exact ⟨fun h ↦ hm (by rw [show (eS ⟨0, hk_pos⟩).1 = o from h]; exact ho), hp_S0⟩
  have hdesc_z : ∀ z ∈ (Nᶜ : Set M), (treeDesc T.2 o z).ncard = 2 := fun z hz ↦ by
    let i := (eS.symm ⟨z, hz⟩ : ℕ)
    have hi_lt : i < k := (eS.symm ⟨z, hz⟩).2
    by_cases hi1 : i + 1 < k
    · let v₁ : M := (eS ⟨i + 1, hi1⟩).1; let v₂ : M := (eL ⟨i, by omega⟩).1
      have hv12 : v₁ ≠ v₂ := fun h ↦ (eS ⟨i + 1, hi1⟩).2
        (by rw [show (eS ⟨i + 1, hi1⟩).1 = v₁ from rfl, h]; exact (eL ⟨i, by omega⟩).2.1)
      have hset : treeDesc T.2 o z = {v₁, v₂} := by
        ext v; rw [hmem_desc, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
        · rintro ⟨hvo, hpv⟩; by_cases hv : v ∈ (Nᶜ : Set M)
          · by_cases h0 : (eS.symm ⟨v, hv⟩ : ℕ) = 0
            · exfalso
              have hv0 : v = (eS ⟨0, hk_pos⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eS).mp (Fin.ext h0 : eS.symm ⟨v, hv⟩ = ⟨0, hk_pos⟩))
              rw [hv0, hp_S0] at hpv; exact hz (hpv ▸ ho)
            · let j := (eS.symm ⟨v, hv⟩ : ℕ) - 1
              have hj1 : j + 1 < k := by have := (eS.symm ⟨v, hv⟩).2; dsimp [j]; omega
              have hv_eq : v = (eS ⟨j + 1, hj1⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eS).mp
                  (Fin.ext (by dsimp [j]; omega) : eS.symm ⟨v, hv⟩ = ⟨j + 1, hj1⟩))
              rw [hv_eq, hp_Ssucc j hj1] at hpv
              have heq_idx : j = i := congrArg Fin.val
                (eS.injective ((Subtype.ext hpv).trans (eS.apply_symm_apply ⟨z, hz⟩).symm))
              exact Or.inl (hv_eq.trans (congrArg (fun idx ↦ (eS idx).1)
                (Fin.ext (by dsimp; omega))))
          · have hvN : v ∈ N \ {o} := ⟨by_contra fun hn ↦ hv hn, hvo⟩
            by_cases hj : (eL.symm ⟨v, hvN⟩ : ℕ) < k
            · let j := (eL.symm ⟨v, hvN⟩ : ℕ)
              have hv_eq : v = (eL ⟨j, Nat.lt_succ_of_lt hj⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eL).mp
                  (Fin.ext rfl : eL.symm ⟨v, hvN⟩ = ⟨j, Nat.lt_succ_of_lt hj⟩))
              rw [hv_eq, hp_Llt j hj] at hpv
              have heq_idx : j = i := congrArg Fin.val
                (eS.injective ((Subtype.ext hpv).trans (eS.apply_symm_apply ⟨z, hz⟩).symm))
              exact Or.inr (hv_eq.trans (congrArg (fun idx ↦ (eL idx).1)
                (Fin.ext (by dsimp; exact heq_idx))))
            · exfalso
              have hjk : eL.symm ⟨v, hvN⟩ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
                have := (eL.symm ⟨v, hvN⟩).2; dsimp; omega)
              have hv_eq : v = (eL ⟨k, Nat.lt_succ_self k⟩).1 :=
                congrArg Subtype.val ((Equiv.symm_apply_eq eL).mp hjk)
              rw [hv_eq, hp_Lk] at hpv
              have heq_idx : k - 1 = i := congrArg Fin.val
                (eS.injective ((Subtype.ext hpv).trans (eS.apply_symm_apply ⟨z, hz⟩).symm))
              omega
        · rintro (rfl | rfl)
          · refine ⟨fun h ↦ (eS ⟨i + 1, hi1⟩).2
              (by rw [show (eS ⟨i + 1, hi1⟩).1 = o from h]; exact ho), ?_⟩
            dsimp only [v₁]; rw [hp_Ssucc i hi1]
            exact congrArg Subtype.val (eS.apply_symm_apply ⟨z, hz⟩)
          · refine ⟨(eL ⟨i, by omega⟩).2.2, ?_⟩
            dsimp only [v₂]; rw [hp_Llt i hi_lt]
            exact congrArg Subtype.val (eS.apply_symm_apply ⟨z, hz⟩)
      rw [hset, Set.ncard_pair hv12]
    · have hik : i = k - 1 := by omega
      let v₁ : M := (eL ⟨k - 1, by omega⟩).1; let v₂ : M := (eL ⟨k, by omega⟩).1
      have hv12 : v₁ ≠ v₂ := fun h ↦ by
        have := congrArg Fin.val (eL.injective (Subtype.ext h)); dsimp at this; omega
      have hset : treeDesc T.2 o z = {v₁, v₂} := by
        ext v; rw [hmem_desc, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
        · rintro ⟨hvo, hpv⟩; by_cases hv : v ∈ (Nᶜ : Set M)
          · exfalso; by_cases h0 : (eS.symm ⟨v, hv⟩ : ℕ) = 0
            · have hv0 : v = (eS ⟨0, hk_pos⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eS).mp (Fin.ext h0 : eS.symm ⟨v, hv⟩ = ⟨0, hk_pos⟩))
              rw [hv0, hp_S0] at hpv; exact hz (hpv ▸ ho)
            · let j := (eS.symm ⟨v, hv⟩ : ℕ) - 1
              have hj1 : j + 1 < k := by have := (eS.symm ⟨v, hv⟩).2; dsimp [j]; omega
              have hv_eq : v = (eS ⟨j + 1, hj1⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eS).mp
                  (Fin.ext (by dsimp [j]; omega) : eS.symm ⟨v, hv⟩ = ⟨j + 1, hj1⟩))
              rw [hv_eq, hp_Ssucc j hj1] at hpv
              have heq_idx : j = i := congrArg Fin.val
                (eS.injective ((Subtype.ext hpv).trans (eS.apply_symm_apply ⟨z, hz⟩).symm))
              omega
          · have hvN : v ∈ N \ {o} := ⟨by_contra fun hn ↦ hv hn, hvo⟩
            by_cases hj : (eL.symm ⟨v, hvN⟩ : ℕ) < k
            · let j := (eL.symm ⟨v, hvN⟩ : ℕ)
              have hv_eq : v = (eL ⟨j, Nat.lt_succ_of_lt hj⟩).1 := congrArg Subtype.val
                ((Equiv.symm_apply_eq eL).mp
                  (Fin.ext rfl : eL.symm ⟨v, hvN⟩ = ⟨j, Nat.lt_succ_of_lt hj⟩))
              rw [hv_eq, hp_Llt j hj] at hpv
              have heq_idx : j = i := congrArg Fin.val
                (eS.injective ((Subtype.ext hpv).trans (eS.apply_symm_apply ⟨z, hz⟩).symm))
              exact Or.inl (hv_eq.trans (congrArg (fun idx ↦ (eL idx).1)
                (Fin.ext (by dsimp; omega))))
            · have hjk : eL.symm ⟨v, hvN⟩ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
                have := (eL.symm ⟨v, hvN⟩).2; dsimp; omega)
              exact Or.inr (congrArg Subtype.val ((Equiv.symm_apply_eq eL).mp hjk))
        · rintro (rfl | rfl)
          · refine ⟨(eL ⟨k - 1, by omega⟩).2.2, ?_⟩
            rw [hp_Llt (k - 1) (by omega),
              show (⟨k - 1, by omega⟩ : Fin k) = eS.symm ⟨z, hz⟩ from Fin.ext hik.symm,
              eS.apply_symm_apply]
          · refine ⟨(eL ⟨k, by omega⟩).2.2, ?_⟩
            rw [hp_Lk,
              show (⟨k - 1, by omega⟩ : Fin k) = eS.symm ⟨z, hz⟩ from Fin.ext hik.symm,
              eS.apply_symm_apply]
      rw [hset, Set.ncard_pair hv12]
  have hleaves : treeLeaves T.2 o = N \ {o} := by
    ext x; rw [mem_treeLeaves_iff]; constructor
    · intro hemp; by_contra hxN; by_cases hxo : x = o
      · rw [hxo, hdesc_o] at hemp; exact Set.singleton_ne_empty _ hemp
      · have h2 := hdesc_z x (fun h ↦ hxN ⟨h, hxo⟩); rw [hemp, Set.ncard_empty] at h2; omega
    · rintro ⟨hxN, hxo⟩; refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      rcases (hmem_desc x v).mp hv with ⟨hvo, hpv⟩
      by_cases hvN : v ∈ (Nᶜ : Set M)
      · by_cases h0 : (eS.symm ⟨v, hvN⟩ : ℕ) = 0
        · have hv0 : v = (eS ⟨0, hk_pos⟩).1 := congrArg Subtype.val
            ((Equiv.symm_apply_eq eS).mp (Fin.ext h0 : eS.symm ⟨v, hvN⟩ = ⟨0, hk_pos⟩))
          rw [hv0, hp_S0] at hpv; exact hxo hpv.symm
        · have hpmem : p v ∈ (Nᶜ : Set M) := by
            dsimp only [p]; simp only [hvN, ↓reduceDIte, h0, ↓reduceDIte]; exact Subtype.prop _
          rw [hpv] at hpmem; exact hpmem hxN
      · have hvS : v ∈ N \ {o} := ⟨by_contra fun hn ↦ hvN hn, hvo⟩
        have hpmem : p v ∈ (Nᶜ : Set M) := by
          dsimp only [p]; simp only [hvN, ↓reduceDIte, hvS]; split_ifs <;> exact Subtype.prop _
        rw [hpv] at hpmem; exact hpmem hxN
  exact ⟨T, hleaves, by rw [hdesc_o, Set.ncard_singleton], hdesc_z⟩

/-- `IsLeast` formulation of binary Steiner tree reduction when `(Nᶜ : Set M).ncard = N.ncard - 2`
(`prop:addTooManyPoints(b)`). -/
theorem addTooManyPoints_binarySteinerTrees_isLeast {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hN3 : 3 ≤ N.ncard) (heq : (Nᶜ : Set M).ncard = N.ncard - 2) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) :
    IsLeast
      ({r : ℝ | ∃ (y : M) (hy : y ∈ (Nᶜ : Set M)),
          r = ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, fun h ↦ hy (h ▸ ho)⟩
            (fun u ↦ a u.1)‖} ∪
        {r : ℝ | ∃ T ∈ binarySteinerTrees N o, r = treeFunctional p d o T.2 a})
      ‖deltaSum p d o a‖ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Nᶜ : Set M).ncard ≠ 0)
    have _ : Nontrivial M := ⟨⟨y₀, o, fun h ↦ hy₀ (h ▸ ho)⟩⟩
    obtain ⟨T, hTa⟩ := exists_rootedTree_treeFunctional_eq_norm hd a
    by_cases hdeg : ∀ z ∈ (Nᶜ : Set M), 2 ≤ (treeDesc T.2 o z).ncard
    · refine Set.mem_union_right _ ⟨T, ?_, hTa.symm⟩
      have hroot_pos : 1 ≤ (treeDesc T.2 o o).ncard := by
        by_contra h0
        exact root_notMem_treeLeaves T.2 o
          ((mem_treeLeaves_iff T.2).mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)))
      have hsum := sum_ncard_treeDesc_eq T.2 o; rw [finsum_eq_sum_of_fintype] at hsum
      let C : Finset M := (Set.toFinite (Nᶜ : Set M)).toFinset
      let L : Finset M := (Set.toFinite (N \ {o})).toFinset
      have hC_disj : Disjoint C L := Finset.disjoint_left.mpr fun z hzC hzL ↦ by
        rw [Set.Finite.mem_toFinset] at hzC hzL; exact hzC hzL.1
      have hCL_union : C ∪ L = Finset.univ.erase o := by
        ext z; simp only [C, L, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_compl_iff,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        exact ⟨by rintro (hz | ⟨_, hzo⟩); exacts [fun h ↦ hz (h ▸ ho), hzo],
          fun hzo ↦ by by_cases hzN : z ∈ N <;> [exact Or.inr ⟨hzN, hzo⟩; exact Or.inl hzN]⟩
      have hC_card : C.card = (Nᶜ : Set M).ncard := by
        rw [← Set.ncard_coe_finset C]; congr 1; exact Set.Finite.coe_toFinset _
      have hL_card : L.card = N.ncard - 1 := by
        rw [← Set.ncard_coe_finset L, Set.Finite.coe_toFinset, Set.ncard_sdiff_singleton_of_mem ho]
      have hcompl_eq : ({o}ᶜ : Set M).ncard = C.card + L.card := by
        rw [← Finset.card_union_of_disjoint hC_disj, hCL_union, ← Set.ncard_coe_finset]
        congr 1; ext z; simp
      have hsum_split : ({o}ᶜ : Set M).ncard = (treeDesc T.2 o o).ncard +
          ∑ z ∈ C, (treeDesc T.2 o z).ncard + ∑ x ∈ L, (treeDesc T.2 o x).ncard := by
        rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o), ← hCL_union,
          Finset.sum_union hC_disj, add_assoc]
      have hC_lb : 2 * C.card ≤ ∑ z ∈ C, (treeDesc T.2 o z).ncard :=
        (show 2 * C.card = ∑ _z ∈ C, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm]).trans_le
          (Finset.sum_le_sum fun z hz ↦ hdeg z (by simpa [C] using hz))
      have htot : (treeDesc T.2 o o).ncard + ∑ z ∈ C, (treeDesc T.2 o z).ncard +
          ∑ x ∈ L, (treeDesc T.2 o x).ncard = 2 * C.card + 1 := by
        rw [← hsum_split, hcompl_eq, hC_card, hL_card, heq]; omega
      have hdeg_z : ∀ z ∈ (Nᶜ : Set M), (treeDesc T.2 o z).ncard = 2 := fun z hz ↦ by
        have hzC : z ∈ C := (Set.Finite.mem_toFinset _).mpr hz
        have hrest : ∑ _w ∈ C.erase z, 2 ≤ ∑ w ∈ C.erase z, (treeDesc T.2 o w).ncard :=
          Finset.sum_le_sum fun w hw ↦
            hdeg w ((Set.Finite.mem_toFinset _).mp (Finset.erase_subset _ _ hw))
        have hC_sum := Finset.add_sum_erase C (fun w ↦ (treeDesc T.2 o w).ncard) hzC
        have hC2 : ∑ _w ∈ C.erase z, 2 = 2 * C.card - 2 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hzC]; omega
        have hdz := hdeg z hz; omega
      have hdeg_x : ∀ x ∈ N \ {o}, (treeDesc T.2 o x).ncard = 0 := fun x hx ↦ by
        have hL_le := Finset.single_le_sum (f := fun w ↦ (treeDesc T.2 o w).ncard)
          (fun _ _ ↦ Nat.zero_le _) (show x ∈ L from (Set.Finite.mem_toFinset _).mpr hx)
        omega
      refine ⟨?_, by omega, hdeg_z⟩
      ext x; rw [mem_treeLeaves_iff]; constructor
      · intro hemp; by_contra hxN; by_cases hxo : x = o
        · rw [hxo] at hemp; rw [hemp, Set.ncard_empty] at hroot_pos; omega
        · have h2 := hdeg_z x (fun h ↦ hxN ⟨h, hxo⟩); rw [hemp, Set.ncard_empty] at h2; omega
      · intro hx; exact (Set.ncard_eq_zero (Set.toFinite _)).mp (hdeg_x x hx)
    · push Not at hdeg
      obtain ⟨y, hy, hlt⟩ := hdeg
      have hyo : y ≠ o := fun h ↦ hy (h ▸ ho)
      have hle_sub : ‖deltaSum p d o a‖ ≤
          ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, hyo.symm⟩ (fun u ↦ a u.1)‖ :=
        (isLeast_omitPoints hd hyo (ha y hy)).2 (Set.mem_insert _ _)
      have hge_sub : ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, hyo.symm⟩ (fun u ↦ a u.1)‖ ≤
          ‖deltaSum p d o a‖ :=
        (norm_sub_le_treeFunctional_of_lt_two hd hyo (ha y hy) T hlt).trans_eq hTa
      exact Set.mem_union_left _ ⟨y, hy, le_antisymm hle_sub hge_sub⟩
  · rintro r (⟨y, hy, rfl⟩ | ⟨T, _, rfl⟩)
    · exact norm_deltaSum_le_of_subset hd (N := ({y}ᶜ : Set M)) (fun h ↦ hy (h ▸ ho))
        (fun x hx ↦ ha x fun hxN ↦ hx fun h ↦ hy (h ▸ hxN)) (Set.toFinite _)
    · exact norm_le_treeFunctional hd T.2 a

/-- Minimum formula (`min (sInf ...) (sInf ...)`) for binary Steiner tree reduction when
`(Nᶜ : Set M).ncard = N.ncard - 2` (`prop:addTooManyPoints(b)`). -/
theorem addTooManyPoints_binarySteinerTrees {p : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric p d) {N : Set M} {o : M} (ho : o ∈ N)
    (hN3 : 3 ≤ N.ncard) (heq : (Nᶜ : Set M).ncard = N.ncard - 2) {a : M → ℝ}
    (ha : ∀ x ∉ N, a x = 0) :
    ‖deltaSum p d o a‖ =
      min (sInf {r : ℝ | ∃ (y : M) (hy : y ∈ (Nᶜ : Set M)),
          r = ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, fun h ↦ hy (h ▸ ho)⟩
            (fun u ↦ a u.1)‖})
        (sInf {r : ℝ | ∃ T ∈ binarySteinerTrees N o, r = treeFunctional p d o T.2 a}) := by
  have hl := addTooManyPoints_binarySteinerTrees_isLeast hd ho hN3 heq ha
  have hS1_ne : {r : ℝ | ∃ (y : M) (hy : y ∈ (Nᶜ : Set M)),
      r = ‖deltaSum p (subDist d ({y}ᶜ : Set M)) ⟨o, fun h ↦ hy (h ▸ ho)⟩
        (fun u ↦ a u.1)‖}.Nonempty := by
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Nᶜ : Set M).ncard ≠ 0)
    exact ⟨_, y, hy, rfl⟩
  obtain ⟨T₀, hT₀⟩ := binarySteinerTrees_nonempty ho hN3 heq
  have hS2_ne : {r : ℝ | ∃ T ∈ binarySteinerTrees N o,
      r = treeFunctional p d o T.2 a}.Nonempty := ⟨_, T₀, hT₀, rfl⟩
  refine le_antisymm (le_min (le_csInf hS1_ne fun r hr ↦ hl.2 (Set.mem_union_left _ hr))
    (le_csInf hS2_ne fun r hr ↦ hl.2 (Set.mem_union_right _ hr))) ?_
  rcases hl.1 with hm1 | hm2
  · refine min_le_of_left_le (csInf_le ⟨0, ?_⟩ hm1)
    rintro _ ⟨y, hy, rfl⟩
    exact (NormedSpace.LipschitzFreeP.isPBanachSpace
      (o := (⟨o, fun h ↦ hy (h ▸ ho)⟩ : ({y}ᶜ : Set M))) (hd.restrict _)).norm_nonneg _
  · refine min_le_of_right_le (csInf_le ⟨0, ?_⟩ hm2)
    rintro _ ⟨T, _, rfl⟩
    exact treeFunctional_nonneg p d o T.2 a

end BinarySteinerTrees

end Papers.arxiv_2311_02920
