module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.ReductionForward
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Exact-Cover-by-3-Sets Reduction Correctness

Completes the Section 3 reduction correctness proof of Wetzels, Anders, and Garth
(`arXiv:2308.08484`, `main.tex:846-866`) by proving the reverse direction
`editDist T₁ T₂ ≤ 3n - 2k → HasExactCover S` and combining it with
`editDist_redTree_eq_of_hasExactCover`.

## Main results

* `hasExactCover_of_editDist_redTree_le`: `editDist T₁ T₂ ≤ 3n - 2k` implies `HasExactCover S`.
* `editDist_redTree_le_iff`: `editDist T₁ T₂ ≤ 3n - 2k ↔ HasExactCover S`.
* `editDist_redTree_gt_of_not_hasExactCover`: `¬ HasExactCover S → 3n - 2k < editDist T₁ T₂`.
-/

public section

namespace Papers.arxiv_2308_08484

/-- **Reverse Reduction Correctness (`main.tex:863-866`)**: if `editDist T₁ T₂ ≤ 3n - 2k`,
then `S` admits an exact 3-cover. -/
theorem hasExactCover_of_editDist_redTree_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n)
    {S : Fin n → Fin 3 → Fin (3 * k)}
    (hdist : editDist (redTree1 k n hk hn S) (redTree2 k n hk) ≤ 3 * (n : ℝ) - 2 * (k : ℝ)) :
    HasExactCover S := by
  classical
  let T₁ := redTree1 k n hk hn S
  let T₂ := redTree2 k n hk
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist T₁ T₂
  have hcost_le : M.cost ≤ 3 * (n : ℝ) - 2 * (k : ℝ) := by linarith
  -- Step 1: Force `M.K₂ = T₂.verts` and `ℓ₂ ≤ ℓ₁` everywhere via `M.cost_eq_diff_add_two`.
  have hdiff := M.cost_eq_diff_add_two
  rw [totalPersistence_redTree1_sub_redTree2 k n hk hn hkn S] at hdiff
  have hdel2_nn : 0 ≤ T₂.delCost M.K₂ := T₂.delCost_nonneg M.K₂
  have hmax_nn : 0 ≤ ∑ v ∈ M.K₁.erase T₁.root,
      max 0 (T₂.inducedWeight M.K₂ (M.iso.toFun v) - T₁.inducedWeight M.K₁ v) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hdel2_zero : T₂.delCost M.K₂ = 0 := by linarith
  have hK₂_eq : M.K₂ = T₂.verts :=
    T₂.eq_verts_of_delCost_eq_zero M.hK₂.subset M.hK₂.root_mem hdel2_zero
  have hcost_eq : M.cost = 3 * (n : ℝ) - 2 * (k : ℝ) := by linarith
  let hisoR : TreeIso (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem) T₂.toRootedTree :=
    { toFun := M.iso.toFun
      invFun := M.iso.invFun
      map_mem := fun v hv ↦ by
        rw [RootedTree.restrictRooted_verts] at hv
        have hm := M.iso.map_mem v (by rw [T₁.restrict_verts]; exact hv)
        rw [T₂.restrict_verts] at hm
        exact M.hK₂.subset hm
      inv_mem := fun w hw ↦ by
        rw [RootedTree.restrictRooted_verts]
        have hm := M.iso.inv_mem w (by rw [T₂.restrict_verts, hK₂_eq]; exact hw)
        rwa [T₁.restrict_verts] at hm
      left_inv := fun v hv ↦
        M.iso.left_inv v (by rw [T₁.restrict_verts]; rwa [RootedTree.restrictRooted_verts] at hv)
      right_inv := fun w hw ↦
        M.iso.right_inv w (by rw [T₂.restrict_verts, hK₂_eq]; exact hw)
      map_root := by
        rw [RootedTree.restrictRooted_root, ← T₁.restrict_root M.K₁ M.hK₁, M.iso.map_root,
          T₂.restrict_root]
      map_parent := fun v hv ↦ by
        rw [RootedTree.restrictRooted_verts] at hv
        have hm := M.iso.map_mem v (by rw [T₁.restrict_verts]; exact hv)
        rw [T₂.restrict_verts] at hm
        have hmV : M.iso.toFun v ∈ T₂.verts := M.hK₂.subset hm
        have hp := M.iso.map_parent v (by rw [T₁.restrict_verts]; exact hv)
        have hp1 : (T₁.restrict M.K₁ M.hK₁).parent v =
            (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).parent v :=
          congrArg (fun R : RootedTree (RedVert k n) ↦ R.parent v)
            (T₁.restrict_toRootedTree M.K₁ M.hK₁)
        have hp2 :
            (T₂.restrict M.K₂ M.hK₂).parent (M.iso.toFun v) = T₂.parent (M.iso.toFun v) := by
          rw [congrArg (fun R : RootedTree (RedVert k n) ↦ R.parent (M.iso.toFun v))
            (T₂.restrict_toRootedTree M.K₂ M.hK₂), RootedTree.restrictRooted_parent]
          exact (congrArg (fun K ↦ T₂.parentIn K (M.iso.toFun v)) hK₂_eq).trans
            (T₂.parentIn_verts_self hmV)
        rw [← hp1, hp, hp2] }
  have hisoR_toFun : ∀ v, hisoR.toFun v = M.iso.toFun v := fun _ ↦ rfl
  -- Step 2: Cardinalities of `T₁.verts \ M.K₁` and deleted leaves `Ldel`.
  let P := (T₁.verts \ M.K₁).filter (T₁.IsPruned M.K₁)
  let U := (T₁.verts \ M.K₁) \ P
  let Ldel := (T₁.verts \ M.K₁).filter T₁.IsLeaf
  have hK₁_card : M.K₁.card = 2 + 4 * n + 5 * k + 9 * n * k := by
    have h := hisoR.verts_card_eq
    rw [RootedTree.restrictRooted_verts, redTree2_verts_card k n hk hkn] at h
    exact h
  have hdiff_card : (T₁.verts \ M.K₁).card = 6 * n - 5 * k := by
    rw [Finset.card_sdiff_of_subset M.hK₁.subset, redTree1_verts_card k n hk hn S, hK₁_card]
    omega
  have hK₁_leaves_card : (M.K₁.filter T₁.IsLeaf).card = 3 * k + 9 * n * k := by
    have h := hisoR.leaves_card_eq
    rw [RootedTree.restrictRooted_verts, redTree2_leaves_card k n hk hkn] at h
    have hfilt : M.K₁.filter (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf =
        M.K₁.filter T₁.IsLeaf := by
      ext v; simp only [Finset.mem_filter]
      refine and_congr_right fun hvK ↦ ?_
      have hv_symm := leaf_symmetry_of_mapping M hvK
      rw [← hisoR_toFun] at hv_symm
      exact (hisoR.map_isLeaf_iff
        (by rw [RootedTree.restrictRooted_verts]; exact hvK)).symm.trans hv_symm.symm
    rwa [hfilt] at h
  have hLdel_card : Ldel.card = 3 * (n - k) := by
    have hpart : (T₁.verts.filter T₁.IsLeaf) = (M.K₁.filter T₁.IsLeaf) ∪ Ldel := by
      ext v; simp only [Ldel, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvT, hvl⟩; by_cases hvK : v ∈ M.K₁
        · exact Or.inl ⟨hvK, hvl⟩
        · exact Or.inr ⟨⟨hvT, hvK⟩, hvl⟩
      · rintro (⟨hvK, hvl⟩ | ⟨⟨hvT, _⟩, hvl⟩)
        · exact ⟨M.hK₁.subset hvK, hvl⟩
        · exact ⟨hvT, hvl⟩
    have hdisj : Disjoint (M.K₁.filter T₁.IsLeaf) Ldel := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have h1 := redTree1_leaves_card k n hk hn S
    rw [hpart, Finset.card_union_of_disjoint hdisj, hK₁_leaves_card] at h1
    omega
  -- Step 3: Inject `P` into `Ldel`, giving `P.card ≤ 3(n - k)` and `U.card ≥ 3n - 2k`.
  obtain ⟨fPr, hfPr_mem, hfPr_inj⟩ := exists_inj_pruned_to_deleted_leaves T₁ M.hK₁
  have hP_le : P.card ≤ 3 * (n - k) := by
    rw [← hLdel_card]
    exact Finset.card_le_card_of_injOn fPr (fun u hu ↦ (hfPr_mem u hu).1) hfPr_inj
  have hU_card_eq : U.card = (T₁.verts \ M.K₁).card - P.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hU_ge : 3 * n - 2 * k ≤ U.card := by omega
  -- Step 4: Every `u ∈ U` is uncovered and has weight `≥ 1`, forcing all equalities.
  have hU_sub_uncov : U ⊆ (T₁.verts.erase T₁.root) \ T₁.coveredEdges M.K₁ := by
    intro u hu
    have hum := Finset.mem_sdiff.mp hu
    have hu_sd := Finset.mem_sdiff.mp hum.1
    have hur : u ≠ T₁.root := fun h ↦ hu_sd.2 (h ▸ M.hK₁.root_mem)
    have hnpr : ¬ T₁.IsPruned M.K₁ u := fun hp ↦ hum.2 (Finset.mem_filter.mpr ⟨hum.1, hp⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hur, hu_sd.1⟩,
      T₁.notMem_coveredEdges_of_not_pruned hu_sd.2 hnpr⟩
  have hwt_ge1 : ∀ u ∈ T₁.verts.erase T₁.root, (1 : ℝ) ≤ T₁.weight u := by
    intro u hu
    have hum := Finset.mem_erase.mp hu
    cases u with
    | topRoot => simp [T₁] at hum
    | mainRoot => norm_num [T₁]
    | setRoot _ => norm_num [T₁]
    | elemRoot _ _ => norm_num [T₁]
    | elemSplit j s =>
      simp only [T₁, redTree1_weight, redTree1Weight_elemSplit]
      have : (1 : ℕ) ≤ (S j s).1 + 1 := by omega
      exact_mod_cast this
    | elemSplitLeaf _ _ => norm_num [T₁]
    | elemLeaf j s t =>
      simp only [T₁, redTree1_weight, redTree1Weight_elemLeaf]
      by_cases ht : t = S j s
      · simp only [ht, ↓reduceIte]
        have : (1 : ℕ) ≤ (S j s).1 + 1 := by omega
        exact_mod_cast this
      · simp only [ht, ↓reduceIte]
        have : (1 : ℕ) ≤ 2 * (t.1 + 1) := by omega
        exact_mod_cast this
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hum; simp at hum
  have hdel1_le : T₁.delCost M.K₁ ≤ 3 * (n : ℝ) - 2 * (k : ℝ) := by
    have hc := M.cost_eq
    have hrel_nn : 0 ≤ M.relabelCost := by
      rw [DeformationMapping.relabelCost_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hsumU_le_del1 : ∑ u ∈ U, T₁.weight u ≤ T₁.delCost M.K₁ := by
    rw [T₁.delCost_eq_sum_uncovered]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub_uncov fun u hu _ ↦
      le_of_lt (T₁.weight_pos u (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1)
  have hU_le_sumU : (U.card : ℝ) ≤ ∑ u ∈ U, T₁.weight u := by
    calc (U.card : ℝ) = ∑ _u ∈ U, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ U, T₁.weight u :=
          Finset.sum_le_sum fun u hu ↦ hwt_ge1 u (Finset.mem_sdiff.mp (hU_sub_uncov hu)).1
  have hU_ge_real : 3 * (n : ℝ) - 2 * (k : ℝ) ≤ (U.card : ℝ) := by
    have h1 : (3 * n - 2 * k : ℕ) ≤ U.card := hU_ge
    have h2 : ((3 * n - 2 * k : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2; linarith
  have hU_card_exact : U.card = 3 * n - 2 * k := by
    have h1 : (U.card : ℝ) = 3 * (n : ℝ) - 2 * (k : ℝ) := by linarith
    have h2 : (U.card : ℝ) = ((3 * n - 2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    exact_mod_cast h2
  have hP_card_exact : P.card = 3 * (n - k) := by omega
  have hdel1_eq : T₁.delCost M.K₁ = 3 * (n : ℝ) - 2 * (k : ℝ) := by linarith
  have hrel_zero : M.relabelCost = 0 := by
    have hc := M.cost_eq; linarith
  have hwt_eq_iso : ∀ v ∈ M.K₁.erase T₁.root,
      T₁.inducedWeight M.K₁ v = T₂.weight (M.iso.toFun v) := by
    intro v hv
    rw [DeformationMapping.relabelCost_eq_sum] at hrel_zero
    have h0 : |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hrel_zero v hv
    have heq := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hvK := (Finset.mem_erase.mp hv).2
    have hvr := (Finset.mem_erase.mp hv).1
    have hfvV : M.iso.toFun v ∈ T₂.verts := by
      rw [← hisoR_toFun]
      exact hisoR.map_mem v (by rw [RootedTree.restrictRooted_verts]; exact hvK)
    have hfvr : M.iso.toFun v ≠ T₂.root := by
      intro hr
      rw [← hisoR_toFun] at hr
      have hfr : hisoR.toFun T₁.root = T₂.root := by
        simpa [RootedTree.restrictRooted_root] using hisoR.map_root
      exact hvr (hisoR.injOn (by rw [RootedTree.restrictRooted_verts]; exact hvK)
        (by rw [RootedTree.restrictRooted_verts]; exact M.hK₁.root_mem) (hr.trans hfr.symm))
    have hind2 : ∀ w ∈ T₂.verts, w ≠ T₂.root → T₂.inducedWeight M.K₂ w = T₂.weight w := by
      intro w hw hwr; rw [hK₂_eq]; exact T₂.inducedWeight_verts hw hwr
    rwa [hind2 _ hfvV hfvr] at heq
  have hU_wt1 : ∀ u ∈ U, T₁.weight u = 1 := by
    intro u hu
    have hsum_eq : ∑ x ∈ U, (T₁.weight x - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
      sub_nonneg.mpr (hwt_ge1 x (Finset.mem_sdiff.mp (hU_sub_uncov hx)).1)).mp hsum_eq u hu
    linarith
  have hLdel_has_P : ∀ ℓ ∈ Ldel, ∃ u ∈ P, T₁.IsStrictAncestor u ℓ := by
    have hsurj := Finset.surjOn_of_injOn_of_card_le (s := P) (t := Ldel) fPr
      (fun u hu ↦ (hfPr_mem u hu).1) hfPr_inj (by omega)
    intro ℓ hℓ
    obtain ⟨u, huP, rfl⟩ := hsurj hℓ
    exact ⟨u, huP, (hfPr_mem u huP).2⟩
  -- Step 5: Every non-split leaf `elemLeaf j s t` (`t ≠ S j s`) has weight `≥ 2`, hence ∈ `M.K₁`.
  have hleaf_mem : ∀ (j : Fin n) (s : Fin 3) (t : Fin (3 * k)),
      t ≠ S j s → RedVert.elemLeaf j s t ∈ M.K₁ := by
    intro j s t ht
    by_contra hnot
    have hnpr : ¬ T₁.IsPruned M.K₁ (RedVert.elemLeaf j s t) := by
      intro hp
      have h1 := hp.2.2
      rw [RootedTree.activeBranchCount_eq_card] at h1
      have hch : T₁.children (RedVert.elemLeaf j s t) = ∅ := by
        rw [redTree1_toRootedTree, redTree1Rooted_children_elemLeaf]
      have hact : T₁.activeChildren M.K₁ (RedVert.elemLeaf j s t) = ∅ :=
        Finset.subset_empty.mp (hch ▸ T₁.activeChildren_subset M.K₁ _)
      rw [hact, Finset.card_empty] at h1; omega
    have hu : RedVert.elemLeaf j s t ∈ U :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨by simp [T₁], hnot⟩,
        fun hp ↦ hnpr (Finset.mem_filter.mp hp).2⟩
    have hw1 := hU_wt1 _ hu
    simp only [T₁, redTree1_weight, redTree1Weight_elemLeaf, ht, ↓reduceIte] at hw1
    have hge2 : (2 : ℝ) ≤ (2 * (t.1 + 1) : ℝ) := by
      have : (2 : ℕ) ≤ 2 * (t.1 + 1) := by omega
      exact_mod_cast this
    linarith
  -- Step 6: `P` can ONLY contain `elemSplit j s` vertices.
  have hP_only_split : ∀ u ∈ P, ∃ j s, u = RedVert.elemSplit j s := by
    intro u hu
    have hum := Finset.mem_filter.mp hu
    have huT := (Finset.mem_sdiff.mp hum.1).1
    have huK := (Finset.mem_sdiff.mp hum.1).2
    have hact1 : (T₁.activeChildren M.K₁ u).card = 1 := by
      rw [← RootedTree.activeBranchCount_eq_card]; exact hum.2.2.2
    have hex_leaf : ∀ j s, ∃ t : Fin (3 * k), t ≠ S j s := fun j s ↦ by
      by_cases h0 : (⟨0, by omega⟩ : Fin (3 * k)) = S j s
      · exact ⟨⟨1, by omega⟩, fun heq ↦ by rw [← h0] at heq; cases heq⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    cases u with
    | topRoot => exact absurd (by simpa [T₁] using M.hK₁.root_mem) huK
    | mainRoot =>
      have hsub : (Finset.univ.image RedVert.setRoot : Finset (RedVert k n)) ⊆
          T₁.activeChildren M.K₁ RedVert.mainRoot := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨t, ht⟩ := hex_leaf j 0
        refine RootedTree.mem_activeChildren.mpr ⟨by
          rw [redTree1_toRootedTree, redTree1Rooted_children_mainRoot]; exact hc,
          RedVert.elemLeaf j 0 t, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr ?_,
            hleaf_mem j 0 t ht⟩⟩
        exact RootedTree.isAncestor_iff.mpr
          ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁, ht]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.setRoot.inj h),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    | setRoot j =>
      have hsub : (Finset.univ.image (RedVert.elemRoot j) : Finset (RedVert k n)) ⊆
          T₁.activeChildren M.K₁ (RedVert.setRoot j) := by
        intro c hc
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨t, ht⟩ := hex_leaf j s
        refine RootedTree.mem_activeChildren.mpr ⟨by
          rw [redTree1_toRootedTree, redTree1Rooted_children_setRoot]; exact hc,
          RedVert.elemLeaf j s t, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr ?_,
            hleaf_mem j s t ht⟩⟩
        exact RootedTree.isAncestor_iff.mpr
          ⟨by simp [T₁], by simp [T₁], 1, by simp [T₁, ht]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemRoot.inj h).2),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    | elemRoot j s =>
      have hsub :
          ((Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s) : Finset (RedVert k n)) ⊆
            T₁.activeChildren M.K₁ (RedVert.elemRoot j s) := by
        intro c hc
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
        have hne := (Finset.mem_erase.mp ht).1
        refine RootedTree.mem_activeChildren.mpr ⟨by
          rw [redTree1_toRootedTree, redTree1Rooted_children_elemRoot]
          exact Finset.mem_insert_of_mem hc,
          RedVert.elemLeaf j s t, Finset.mem_inter.mpr
            ⟨RootedTree.mem_descendants.mpr (T₁.isAncestor_refl (by simp [T₁])),
              hleaf_mem j s t hne⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemLeaf.inj h).2.2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    | elemSplit j s => exact ⟨j, s, rfl⟩
    | elemSplitLeaf j s =>
      have hch : T₁.children (RedVert.elemSplitLeaf j s) = ∅ := by
        rw [redTree1_toRootedTree, redTree1Rooted_children_elemSplitLeaf]
      have hact : T₁.activeChildren M.K₁ (RedVert.elemSplitLeaf j s) = ∅ :=
        Finset.subset_empty.mp (hch ▸ T₁.activeChildren_subset M.K₁ _)
      rw [hact, Finset.card_empty] at hact1; omega
    | elemLeaf j s t =>
      have hch : T₁.children (RedVert.elemLeaf j s t) = ∅ := by
        rw [redTree1_toRootedTree, redTree1Rooted_children_elemLeaf]
      have hact : T₁.activeChildren M.K₁ (RedVert.elemLeaf j s t) = ∅ :=
        Finset.subset_empty.mp (hch ▸ T₁.activeChildren_subset M.K₁ _)
      rw [hact, Finset.card_empty] at hact1; omega
    | _ => rw [redTree1_verts, mem_redTree1Verts] at huT; simp at huT
  -- Depth helpers in `T₁`.
  have hdepth_main : T₁.depth RedVert.mainRoot = 1 := by
    have d0 : T₁.depth RedVert.topRoot = 0 := by simpa [T₁] using T₁.depth_root
    have d1 := T₁.depth_eq_succ_parent (v := RedVert.mainRoot) (by simp [T₁]) (by simp [T₁])
    rw [redTree1_parent] at d1; change T₁.depth RedVert.mainRoot =
      T₁.depth RedVert.topRoot + 1 at d1
    omega
  have hdepth_set : ∀ j : Fin n, T₁.depth (RedVert.setRoot j) = 2 := fun j ↦ by
    have d := T₁.depth_eq_succ_parent (v := RedVert.setRoot j) (by simp [T₁]) (by simp [T₁])
    rw [redTree1_parent] at d; change T₁.depth (RedVert.setRoot j) =
      T₁.depth RedVert.mainRoot + 1 at d
    omega
  have hdepth_er : ∀ (j : Fin n) (s : Fin 3), T₁.depth (RedVert.elemRoot j s) = 3 := fun j s ↦ by
    have d := T₁.depth_eq_succ_parent (v := RedVert.elemRoot j s) (by simp [T₁]) (by simp [T₁])
    rw [redTree1_parent] at d
    change T₁.depth (RedVert.elemRoot j s) = T₁.depth (RedVert.setRoot j) + 1 at d
    have := hdepth_set j; omega
  have hdepth_sp : ∀ (j : Fin n) (s : Fin 3), T₁.depth (RedVert.elemSplit j s) = 4 := fun j s ↦ by
    have d := T₁.depth_eq_succ_parent (v := RedVert.elemSplit j s) (by simp [T₁]) (by simp [T₁])
    rw [redTree1_parent] at d
    change T₁.depth (RedVert.elemSplit j s) = T₁.depth (RedVert.elemRoot j s) + 1 at d
    have := hdepth_er j s; omega
  -- Step 7: `mainRoot ∈ M.K₁` and `hisoR.toFun mainRoot = mainRoot`.
  have hmain_mem : RedVert.mainRoot ∈ M.K₁ := by
    by_contra hnot
    let R₁ := T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem
    have hdeg1 : R₁.deg T₁.root = 1 := by
      rcases M.hK₁.root_deg with h1 | h1
      · omega
      · exact h1
    have hex_ch : ∀ j : Fin n, ∃ x ∈ R₁.children T₁.root, T₁.IsAncestor (RedVert.setRoot j) x := by
      intro j
      obtain ⟨t, ht⟩ : ∃ t : Fin (3 * k), t ≠ S j 0 := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (3 * k)) = S j 0
        · exact ⟨⟨1, by omega⟩, fun heq ↦ by rw [← h0] at heq; cases heq⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      let Ssub := M.K₁.filter fun y ↦ T₁.IsAncestor (RedVert.setRoot j) y
      have hneS : Ssub.Nonempty := ⟨RedVert.elemLeaf j 0 t, Finset.mem_filter.mpr
        ⟨hleaf_mem j 0 t ht, RootedTree.isAncestor_iff.mpr
          ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁, ht]⟩⟩⟩
      obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image Ssub T₁.depth hneS
      have hxm := Finset.mem_filter.mp hxS
      have hxr : x ≠ T₁.root := by
        rintro rfl
        have h1 := hxm.2.depth_le
        have h2 := hdepth_set j
        rw [T₁.depth_root] at h1; omega
      have hpx : T₁.parentIn M.K₁ x = T₁.root := by
        have hsp := T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hxm.1) hxr
        by_contra hne_r
        have hpx_anc := hsp.2.1
        rcases T₁.isAncestor_total_of_descendant hpx_anc.1 hxm.2 with h1 | h2
        · by_cases heq : T₁.parentIn M.K₁ x = RedVert.setRoot j
          · have hle := hx_min _ (Finset.mem_filter.mpr
              ⟨hsp.1, heq ▸ T₁.isAncestor_refl (M.hK₁.subset hsp.1)⟩)
            have hlt := hpx_anc.depth_lt; omega
          · have h3 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, heq⟩).2.2
            rw [redTree1_parent] at h3
            change T₁.IsAncestor (T₁.parentIn M.K₁ x) RedVert.mainRoot at h3
            by_cases hm : T₁.parentIn M.K₁ x = RedVert.mainRoot
            · exact hnot (hm ▸ hsp.1)
            · have h4 := (T₁.isStrictAncestor_iff_parent.mp ⟨h3, hm⟩).2.2
              rw [redTree1_parent] at h4
              change T₁.IsAncestor (T₁.parentIn M.K₁ x) RedVert.topRoot at h4
              have h5 := h4.depth_le
              have hr0 : T₁.depth RedVert.topRoot = 0 := by simpa [T₁] using T₁.depth_root
              exact hne_r ((T₁.depth_eq_zero_iff (M.hK₁.subset hsp.1)).mp (by omega))
        · have hle := hx_min _ (Finset.mem_filter.mpr ⟨hsp.1, h2⟩)
          have hlt := hpx_anc.depth_lt; omega
      exact ⟨x, RootedTree.mem_children.mpr
        ⟨by rw [RootedTree.restrictRooted_verts]; exact hxm.1,
         by rw [RootedTree.restrictRooted_root]; exact hxr,
         by rw [RootedTree.restrictRooted_parent]; exact hpx⟩, hxm.2⟩
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    obtain ⟨x0, hx0_ch, hx0_anc⟩ := hex_ch j0
    obtain ⟨x1, hx1_ch, hx1_anc⟩ := hex_ch j1
    have hne : x0 ≠ x1 := by
      rintro rfl
      have hd0 := hdepth_set j0; have hd1 := hdepth_set j1
      rcases T₁.isAncestor_total_of_descendant hx0_anc hx1_anc with h | h
      · have heq : (RedVert.setRoot j0 : RedVert k n) = RedVert.setRoot j1 := by
          by_contra hne'; have := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne'⟩; omega
        have := RedVert.setRoot.inj heq; simp [j0, j1] at this
      · have heq : (RedVert.setRoot j1 : RedVert k n) = RedVert.setRoot j0 := by
          by_contra hne'; have := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne'⟩; omega
        have := RedVert.setRoot.inj heq; simp [j0, j1] at this
    rw [RootedTree.deg_eq_card_children] at hdeg1
    have h2 : 2 ≤ (R₁.children T₁.root).card := by
      calc 2 = ({x0, x1} : Finset (RedVert k n)).card := (Finset.card_pair hne).symm
        _ ≤ (R₁.children T₁.root).card := Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hx0_ch
            · rw [Finset.mem_singleton.mp hz]; exact hx1_ch
    omega
  have hmain_iso : hisoR.toFun RedVert.mainRoot = RedVert.mainRoot := by
    have hch : RedVert.mainRoot ∈ (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).children
        (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).root := by
      rw [RootedTree.mem_children, RootedTree.restrictRooted_verts, RootedTree.restrictRooted_root,
        RootedTree.restrictRooted_parent]
      refine ⟨hmain_mem, by simp [T₁], ?_⟩
      refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁]) (by simp [T₁]) M.hK₁.root_mem
        (by
          have h := T₁.parent_isStrictAncestor' (v :=
            RedVert.mainRoot) (by simp [T₁]) (by simp [T₁])
          simpa [T₁] using h)
        fun u _ hu ↦ by
          have h := (T₁.isStrictAncestor_iff_parent.mp hu).2.2
          simpa [T₁] using h
    have hch2 : hisoR.toFun RedVert.mainRoot ∈ T₂.children T₂.root := by
      rw [← hisoR.map_root,
        hisoR.map_children (by
          rw [RootedTree.restrictRooted_verts, RootedTree.restrictRooted_root]
          exact M.hK₁.root_mem)]
      exact Finset.mem_image_of_mem _ hch
    have hch2' : hisoR.toFun RedVert.mainRoot ∈
        (redTree2Rooted k n).children RedVert.topRoot := by
      simpa [T₂, redTree2_toRootedTree, redTree2_root] using hch2
    rw [redTree2Rooted_children_topRoot, Finset.mem_singleton] at hch2'
    exact hch2'
  -- Step 8: Every `elemRoot j s` belongs to `M.K₁`.
  have helemRoot_mem : ∀ (j : Fin n) (s : Fin 3), RedVert.elemRoot j s ∈ M.K₁ := by
    intro j s
    by_contra hnot
    let R₁ := T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem
    by_cases hset : RedVert.setRoot j ∈ M.K₁
    · have hne_main : hisoR.toFun (RedVert.setRoot j) ≠ RedVert.mainRoot := by
        rw [← hmain_iso]
        intro heq
        have := hisoR.injOn (by rw [RootedTree.restrictRooted_verts]; exact hset)
          (by rw [RootedTree.restrictRooted_verts]; exact hmain_mem) heq
        cases this
      have hdeg_le : R₁.deg (RedVert.setRoot j) ≤ 3 * k := by
        rw [← hisoR.map_deg (v := RedVert.setRoot j)
          (by rw [RootedTree.restrictRooted_verts]; exact hset)]
        exact redTree2_deg_le_of_ne_mainRoot hk
          (hisoR.map_mem _ (by rw [RootedTree.restrictRooted_verts]; exact hset)) hne_main
      have hleaves_ch : (Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s) ⊆
          R₁.children (RedVert.setRoot j) := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have hne := (Finset.mem_erase.mp ht).1
        rw [RootedTree.mem_children, RootedTree.restrictRooted_verts,
          RootedTree.restrictRooted_root,
          RootedTree.restrictRooted_parent]
        refine ⟨hleaf_mem j s t hne, by simp [T₁], ?_⟩
        refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁]) (by simp [T₁]) hset
          ⟨RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁, hne]⟩, by simp⟩ ?_
        intro u huK hux
        have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
        have hp : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemRoot j s := by
          simp [T₁, hne]
        rw [hp] at h1
        have hne' : u ≠ RedVert.elemRoot j s := fun h ↦ hnot (h ▸ huK)
        have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, hne'⟩).2.2
        rwa [redTree1_parent] at h2
      have hex_other : ∀ s' : Fin 3, s' ≠ s →
          ∃ x ∈ R₁.children (RedVert.setRoot j), T₁.IsAncestor (RedVert.elemRoot j s') x := by
        intro s' _
        obtain ⟨t, ht⟩ : ∃ t : Fin (3 * k), t ≠ S j s' := by
          by_cases h0 : (⟨0, by omega⟩ : Fin (3 * k)) = S j s'
          · exact ⟨⟨1, by omega⟩, fun heq ↦ by rw [← h0] at heq; cases heq⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        let Ssub := M.K₁.filter fun y ↦ T₁.IsAncestor (RedVert.elemRoot j s') y
        have hneS : Ssub.Nonempty := ⟨RedVert.elemLeaf j s' t, Finset.mem_filter.mpr
          ⟨hleaf_mem j s' t ht, RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 1, by simp [T₁, ht]⟩⟩⟩
        obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image Ssub T₁.depth hneS
        have hxm := Finset.mem_filter.mp hxS
        have hxr : x ≠ T₁.root := by
          rintro rfl
          have h1 := hxm.2.depth_le; have h2 := hdepth_er j s'
          rw [T₁.depth_root] at h1; omega
        have hpx : T₁.parentIn M.K₁ x = RedVert.setRoot j := by
          refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (M.hK₁.subset hxm.1) hxr hset ?_ ?_
          · have h1 := T₁.parent_isStrictAncestor' (v := RedVert.elemRoot j s')
              (by simp [T₁]) (by simp [T₁])
            rw [redTree1_parent] at h1
            change T₁.IsStrictAncestor (RedVert.setRoot j) (RedVert.elemRoot j s') at h1
            exact ⟨h1.1.trans hxm.2, fun h ↦ by
              have a := h1.depth_lt; have b := hxm.2.depth_le; rw [h] at a; omega⟩
          · intro u huK hux
            rcases T₁.isAncestor_total_of_descendant hux.1 hxm.2 with h1 | h2
            · by_cases heq : u = RedVert.elemRoot j s'
              · have hle := hx_min _ (Finset.mem_filter.mpr
                  ⟨huK, heq ▸ T₁.isAncestor_refl (M.hK₁.subset huK)⟩)
                have hlt := hux.depth_lt; omega
              · have h3 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, heq⟩).2.2
                rwa [redTree1_parent] at h3
            · have hle := hx_min _ (Finset.mem_filter.mpr ⟨huK, h2⟩)
              have hlt := hux.depth_lt; omega
        exact ⟨x, RootedTree.mem_children.mpr
          ⟨by rw [RootedTree.restrictRooted_verts]; exact hxm.1,
           by rw [RootedTree.restrictRooted_root]; exact hxr,
           by rw [RootedTree.restrictRooted_parent]; exact hpx⟩, hxm.2⟩
      have hpair_s : ∃ s₁ s₂ : Fin 3, s₁ ≠ s ∧ s₂ ≠ s ∧ s₁ ≠ s₂ := by
        fin_cases s
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂⟩ := hpair_s
      obtain ⟨x₁, hx₁_ch, hx₁_anc⟩ := hex_other s₁ hs₁
      obtain ⟨x₂, hx₂_ch, hx₂_anc⟩ := hex_other s₂ hs₂
      have hdisj_er : ∀ (a b : Fin 3) (y : RedVert k n),
          T₁.IsAncestor (RedVert.elemRoot j a) y → T₁.IsAncestor (RedVert.elemRoot j b) y →
          a = b := by
        intro a b y ha hb
        have da := hdepth_er j a; have db := hdepth_er j b
        rcases T₁.isAncestor_total_of_descendant ha hb with h | h
        · have heq : (RedVert.elemRoot j a : RedVert k n) = RedVert.elemRoot j b := by
            by_contra hne'; have := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne'⟩; omega
          exact (RedVert.elemRoot.inj heq).2
        · have heq : (RedVert.elemRoot j b : RedVert k n) = RedVert.elemRoot j a := by
            by_contra hne'; have := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne'⟩; omega
          exact (RedVert.elemRoot.inj heq).2.symm
      have hx₁_not : x₁ ∉ (Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s) := by
        intro hm; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
        have hne := (Finset.mem_erase.mp ht).1
        have hs_anc : T₁.IsAncestor (RedVert.elemRoot j s) (RedVert.elemLeaf j s t) :=
          RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 1, by simp [T₁, hne]⟩
        exact hs₁ (hdisj_er s₁ s _ hx₁_anc hs_anc)
      have hx₂_not : x₂ ∉ (Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s) := by
        intro hm; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
        have hne := (Finset.mem_erase.mp ht).1
        have hs_anc : T₁.IsAncestor (RedVert.elemRoot j s) (RedVert.elemLeaf j s t) :=
          RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 1, by simp [T₁, hne]⟩
        exact hs₂ (hdisj_er s₂ s _ hx₂_anc hs_anc)
      have hx₁₂_ne : x₁ ≠ x₂ := fun h ↦ hs₁₂ (hdisj_er s₁ s₂ x₁ hx₁_anc (h ▸ hx₂_anc))
      have hcard_ge : 3 * k + 1 ≤ (R₁.children (RedVert.setRoot j)).card := by
        have hsub :
            insert x₁ (insert x₂ ((Finset.univ.erase (S j s)).image (RedVert.elemLeaf j s))) ⊆
              R₁.children (RedVert.setRoot j) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hx₁_ch
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hx₂_ch
            · exact hleaves_ch hz
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hx₁₂_ne, hx₁_not]),
          Finset.card_insert_of_notMem hx₂_not,
          Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemLeaf.inj h).2.2),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        omega
      rw [RootedTree.deg_eq_card_children] at hdeg_le
      omega
    · obtain ⟨t, ht⟩ : ∃ t : Fin (3 * k), t ≠ S j s := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (3 * k)) = S j s
        · exact ⟨⟨1, by omega⟩, fun heq ↦ by rw [← h0] at heq; cases heq⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      have hch_main : RedVert.elemLeaf j s t ∈ R₁.children RedVert.mainRoot := by
        rw [RootedTree.mem_children, RootedTree.restrictRooted_verts,
          RootedTree.restrictRooted_root,
          RootedTree.restrictRooted_parent]
        refine ⟨hleaf_mem j s t ht, by simp [T₁], ?_⟩
        refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁]) (by simp [T₁]) hmain_mem
          ⟨RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 3, by simp [T₁, ht]⟩, by simp⟩ ?_
        intro u huK hux
        have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
        have hp : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemRoot j s := by
          simp [T₁, ht]
        rw [hp] at h1
        have hne1 : u ≠ RedVert.elemRoot j s := fun h ↦ hnot (h ▸ huK)
        have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, hne1⟩).2.2
        rw [redTree1_parent] at h2
        change T₁.IsAncestor u (RedVert.setRoot j) at h2
        have hne2 : u ≠ RedVert.setRoot j := fun h ↦ hset (h ▸ huK)
        have h3 := (T₁.isStrictAncestor_iff_parent.mp ⟨h2, hne2⟩).2.2
        rwa [redTree1_parent] at h3
      have hch2 : hisoR.toFun (RedVert.elemLeaf j s t) ∈ T₂.children RedVert.mainRoot := by
        rw [← hmain_iso,
          hisoR.map_children (by rw [RootedTree.restrictRooted_verts]; exact hmain_mem)]
        exact Finset.mem_image_of_mem _ hch_main
      have hleaf2 : T₂.IsLeaf (hisoR.toFun (RedVert.elemLeaf j s t)) := by
        rw [hisoR_toFun]
        exact (leaf_symmetry_of_mapping M (hleaf_mem j s t ht)).mp
          ((redTree1_isLeaf_iff hk hn S _).mpr (Or.inl ⟨j, s, t, rfl⟩))
      have hch2' : hisoR.toFun (RedVert.elemLeaf j s t) ∈
          (redTree2Rooted k n).children RedVert.mainRoot := by
        simpa [T₂, redTree2_toRootedTree] using hch2
      rw [redTree2Rooted_children_mainRoot, Finset.mem_union] at hch2'
      rw [redTree2_isLeaf_iff] at hleaf2
      rcases hch2' with h1 | h1
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; rw [← hi] at hleaf2; simp at hleaf2
      · obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h1; rw [← hd] at hleaf2; simp at hleaf2
  -- Helper: if `elemSplit j s ∉ P`, then both of its leaf children belong to `M.K₁`.
  have hsplit_children_mem : ∀ (j : Fin n) (s : Fin 3), RedVert.elemSplit j s ∉ P →
      RedVert.elemSplitLeaf j s ∈ M.K₁ ∧ RedVert.elemLeaf j s (S j s) ∈ M.K₁ := by
    intro j s hnotP
    have hch : ∀ c ∈ ({RedVert.elemSplitLeaf j s, RedVert.elemLeaf j s (S j s)} :
        Finset (RedVert k n)), c ∈ M.K₁ := by
      intro c hc
      by_contra hc_not
      have hc_leaf : T₁.IsLeaf c := by
        rw [redTree1_isLeaf_iff]
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Or.inr ⟨j, s, rfl⟩
        · rw [Finset.mem_singleton.mp hc]; exact Or.inl ⟨j, s, S j s, rfl⟩
      obtain ⟨u, huP, huc⟩ := hLdel_has_P c
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hc_leaf.1, hc_not⟩, hc_leaf⟩)
      obtain ⟨j', s', rfl⟩ := hP_only_split u huP
      have hpar_c : T₁.parent c = RedVert.elemSplit j s := by
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp [T₁]
        · rw [Finset.mem_singleton.mp hc]; simp [T₁]
      have hanc := (T₁.isStrictAncestor_iff_parent.mp huc).2.2
      rw [hpar_c] at hanc
      have hd1 := hdepth_sp j' s'; have hd2 := hdepth_sp j s
      have heq : (RedVert.elemSplit j' s' : RedVert k n) = RedVert.elemSplit j s := by
        by_contra hne'; have := RootedTree.IsStrictAncestor.depth_lt ⟨hanc, hne'⟩; omega
      exact hnotP (heq ▸ huP)
    exact ⟨hch _ (Finset.mem_insert_self _ _),
      hch _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  -- Step 9: Every `elemSplit j s ∉ P` belongs to `M.K₁`.
  have helemSplit_mem_or_P : ∀ (j : Fin n) (s : Fin 3),
      RedVert.elemSplit j s ∈ M.K₁ ∨ RedVert.elemSplit j s ∈ P := by
    intro j s
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hnotK, hnotP⟩
    obtain ⟨hsl_K, hal_K⟩ := hsplit_children_mem j s hnotP
    let R₁ := T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem
    have hne_main : hisoR.toFun (RedVert.elemRoot j s) ≠ RedVert.mainRoot := by
      rw [← hmain_iso]; intro heq
      have := hisoR.injOn (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s)
        (by rw [RootedTree.restrictRooted_verts]; exact hmain_mem) heq
      cases this
    have hdeg_le : R₁.deg (RedVert.elemRoot j s) ≤ 3 * k := by
      rw [← hisoR.map_deg (v := RedVert.elemRoot j s)
        (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s)]
      exact redTree2_deg_le_of_ne_mainRoot hk
        (hisoR.map_mem _ (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s))
        hne_main
    have hsub : insert (RedVert.elemSplitLeaf j s) (Finset.univ.image (RedVert.elemLeaf j s)) ⊆
        R₁.children (RedVert.elemRoot j s) := by
      intro z hz
      rw [RootedTree.mem_children, RootedTree.restrictRooted_verts, RootedTree.restrictRooted_root,
        RootedTree.restrictRooted_parent]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine ⟨hsl_K, by simp [T₁], T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁])
          (by simp [T₁]) (helemRoot_mem j s)
          ⟨RootedTree.isAncestor_iff.mpr
            ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁]⟩, by simp⟩ ?_⟩
        intro u huK hux
        have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
        rw [redTree1_parent] at h1
        change T₁.IsAncestor u (RedVert.elemSplit j s) at h1
        have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, fun h ↦ hnotK (h ▸ huK)⟩).2.2
        rwa [redTree1_parent] at h2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
        by_cases ht : t = S j s
        · subst ht
          refine ⟨hal_K, by simp [T₁], T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁])
            (by simp [T₁]) (helemRoot_mem j s)
            ⟨RootedTree.isAncestor_iff.mpr
              ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁]⟩, by simp⟩ ?_⟩
          intro u huK hux
          have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
          have hp : T₁.parent (RedVert.elemLeaf j s (S j s)) = RedVert.elemSplit j s := by
            simp [T₁]
          rw [hp] at h1
          have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, fun h ↦ hnotK (h ▸ huK)⟩).2.2
          rwa [redTree1_parent] at h2
        · refine ⟨hleaf_mem j s t ht, by simp [T₁], T₁.parentIn_eq_of_spec M.hK₁.root_mem
            (by simp [T₁]) (by simp [T₁]) (helemRoot_mem j s)
            ⟨RootedTree.isAncestor_iff.mpr
              ⟨by simp [T₁], by simp [T₁], 1, by simp [T₁, ht]⟩, by simp⟩ ?_⟩
          intro u _ hux
          have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
          have hp : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemRoot j s := by
            simp [T₁, ht]
          rwa [hp] at h1
    have hcard_ge := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.elemLeaf.inj h).2.2),
      Finset.card_univ, Fintype.card_fin] at hcard_ge
    rw [RootedTree.deg_eq_card_children] at hdeg_le
    omega
  -- Step 10: Extract the exact cover `C := {j | setRoot j ∉ M.K₁}` and prove `C.card = k`.
  let C : Finset (Fin n) := Finset.univ.filter fun j ↦ RedVert.setRoot j ∉ M.K₁
  have hUnl_eq : U \ Ldel = C.image RedVert.setRoot := by
    ext v
    simp only [U, Ldel, P, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hvT, hvK⟩, hnotP⟩, hnotL⟩
      cases v with
      | topRoot => exact absurd (by simpa [T₁] using M.hK₁.root_mem) hvK
      | mainRoot => exact absurd hmain_mem hvK
      | setRoot j => exact ⟨j, hvK, rfl⟩
      | elemRoot j s => exact absurd (helemRoot_mem j s) hvK
      | elemSplit j s =>
        rcases helemSplit_mem_or_P j s with hK' | hP'
        · exact absurd hK' hvK
        · exact absurd ⟨⟨hvT, hvK⟩, (Finset.mem_filter.mp hP').2⟩ hnotP
      | elemSplitLeaf j s =>
        exact absurd ⟨⟨hvT, hvK⟩, (redTree1_isLeaf_iff hk hn S _).mpr (Or.inr ⟨j, s, rfl⟩)⟩ hnotL
      | elemLeaf j s t =>
        exact absurd ⟨⟨hvT, hvK⟩, (redTree1_isLeaf_iff hk hn S _).mpr (Or.inl ⟨j, s, t, rfl⟩)⟩ hnotL
      | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨⟨by simp [T₁], hj⟩, fun hP' ↦ ?_⟩, fun hL' ↦ ?_⟩
      · obtain ⟨_, _, h⟩ :=
        hP_only_split _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr hP'.1, hP'.2⟩)
        cases h
      · have := (redTree1_isLeaf_iff hk hn S _).mp hL'.2; simp at this
  have hLdel_sub_U : Ldel ⊆ U := by
    intro v hv
    have hvm := Finset.mem_filter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hvm.1, fun hp ↦ ?_⟩
    obtain ⟨j, s, rfl⟩ := hP_only_split _ hp
    have := (redTree1_isLeaf_iff hk hn S _).mp hvm.2; simp at this
  have hC_card : C.card = k := by
    have h1 : (U \ Ldel).card = C.card := by
      rw [hUnl_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.setRoot.inj h)]
    rw [Finset.card_sdiff_of_subset hLdel_sub_U, hU_card_exact, hLdel_card] at h1
    omega
  -- Step 11: For `j ∉ C`, `elemSplit j s ∈ P`, hence for `j ∈ C`, `elemSplit j s ∈ M.K₁`.
  have hnotC_in_P : ∀ (j : Fin n) (s : Fin 3), j ∉ C → RedVert.elemSplit j s ∈ P := by
    intro j s hj
    have hsetK : RedVert.setRoot j ∈ M.K₁ := by
      by_contra hnot; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
    rcases helemSplit_mem_or_P j s with hspK | hspP
    · let R₁ := T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem
      have hnotLeaf : ¬ R₁.IsLeaf (RedVert.elemSplit j s) := by
        intro hl
        have := (redTree1_isLeaf_iff hk hn S _).mp (M.hK₁.leaf_preserving _ hspK hl)
        simp at this
      have hne_ch : (R₁.children (RedVert.elemSplit j s)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hnotLeaf ⟨by rw [RootedTree.restrictRooted_verts]; exact hspK,
          by simp [R₁, T₁], by rw [RootedTree.deg_eq_card_children, hemp, Finset.card_empty]⟩
      obtain ⟨c, hc⟩ := hne_ch
      have hcm := RootedTree.mem_children.mp hc
      have hpar_eq : ∀ u ∈ M.K₁, u ≠ T₁.root → T₁.parent u ∈ M.K₁ → R₁.parent u = T₁.parent u :=
        fun u hu hne hpK ↦ by
          rw [RootedTree.restrictRooted_parent]
          exact T₁.parentIn_eq_of_spec M.hK₁.root_mem (M.hK₁.subset hu) hne hpK
            (T₁.parent_isStrictAncestor' (M.hK₁.subset hu) hne)
            fun _ _ hux ↦ (T₁.isStrictAncestor_iff_parent.mp hux).2.2
      have hpar_sp : R₁.parent (RedVert.elemSplit j s) = RedVert.elemRoot j s := by
        simpa [T₁] using hpar_eq (RedVert.elemSplit j s) hspK (by simp [T₁])
          (by simpa [T₁] using helemRoot_mem j s)
      have hpar_er : R₁.parent (RedVert.elemRoot j s) = RedVert.setRoot j := by
        simpa [T₁] using hpar_eq (RedVert.elemRoot j s) (helemRoot_mem j s)
          (by simp [T₁]) (by simpa [T₁] using hsetK)
      have hpar_sr : R₁.parent (RedVert.setRoot j) = RedVert.mainRoot := by
        simpa [T₁] using hpar_eq (RedVert.setRoot j) hsetK (by simp [T₁])
          (by simpa [T₁] using hmain_mem)
      have hpar_mr : R₁.parent RedVert.mainRoot = RedVert.topRoot := by
        simpa [T₁] using hpar_eq RedVert.mainRoot hmain_mem (by simp [T₁])
          (by simpa [T₁] using M.hK₁.root_mem)
      have hd_c : R₁.depth c = 5 := by
        have d0 : R₁.depth RedVert.topRoot = 0 := by simpa [R₁, T₁] using R₁.depth_root
        have d1 := R₁.depth_eq_succ_parent (v := RedVert.mainRoot)
          (by rw [RootedTree.restrictRooted_verts]; exact hmain_mem) (by simp [R₁, T₁])
        have d2 := R₁.depth_eq_succ_parent (v := RedVert.setRoot j)
          (by rw [RootedTree.restrictRooted_verts]; exact hsetK) (by simp [R₁, T₁])
        have d3 := R₁.depth_eq_succ_parent (v := RedVert.elemRoot j s)
          (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s) (by simp [R₁, T₁])
        have d4 := R₁.depth_eq_succ_parent (v := RedVert.elemSplit j s)
          (by rw [RootedTree.restrictRooted_verts]; exact hspK) (by simp [R₁, T₁])
        have d5 := R₁.depth_eq_succ_parent hcm.1 hcm.2.1
        rw [hpar_mr] at d1; rw [hpar_sr] at d2; rw [hpar_er] at d3; rw [hpar_sp] at d4
        rw [hcm.2.2] at d5; omega
      have hd2 : T₂.depth (hisoR.toFun c) = R₁.depth c := hisoR.map_depth hcm.1
      have hle4 : T₂.depth (hisoR.toFun c) ≤ 4 := redTree2_depth_le_four hk (hisoR.map_mem c hcm.1)
      omega
    · exact hspP
  have hC_split_mem : ∀ (j : Fin n) (s : Fin 3), j ∈ C → RedVert.elemSplit j s ∈ M.K₁ := by
    let Q : Finset (RedVert k n) := ((Finset.univ \ C) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun p ↦ RedVert.elemSplit p.1 p.2)
    have hQ_sub : Q ⊆ P := by
      intro v hv
      obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hv
      exact hnotC_in_P j s (Finset.mem_sdiff.mp (Finset.mem_product.mp hjs).1).2
    have hQ_card : Q.card = 3 * (n - k) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Prod.ext (RedVert.elemSplit.inj h).1 (RedVert.elemSplit.inj h).2),
        Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ C),
        Finset.card_univ, Fintype.card_fin, hC_card, Finset.card_univ, Fintype.card_fin]
      ring
    have hQ_eq : Q = P := Finset.eq_of_subset_of_card_le hQ_sub (by omega)
    intro j s hj
    rcases helemSplit_mem_or_P j s with hK' | hP'
    · exact hK'
    · rw [← hQ_eq] at hP'
      obtain ⟨⟨j', s'⟩, hjs, heq⟩ := Finset.mem_image.mp hP'
      have hj' := (RedVert.elemSplit.inj heq).1
      subst hj'
      exact absurd hj (Finset.mem_sdiff.mp (Finset.mem_product.mp hjs).1).2
  -- Step 12: Every `(j, s)` with `j ∈ C` maps `elemRoot j s ↦ t2ElemRoot (S j s)`.
  have hC_map_er : ∀ (j : Fin n) (s : Fin 3), j ∈ C →
      hisoR.toFun (RedVert.elemRoot j s) = RedVert.t2ElemRoot (S j s) := by
    intro j s hj
    have hj_notK : RedVert.setRoot j ∉ M.K₁ := (Finset.mem_filter.mp hj).2
    let R₁ := T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem
    have hpar_er : R₁.parent (RedVert.elemRoot j s) = RedVert.mainRoot := by
      rw [RootedTree.restrictRooted_parent]
      refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁]) (by simp [T₁]) hmain_mem
        ⟨RootedTree.isAncestor_iff.mpr
          ⟨by simp [T₁], by simp [T₁], 2, by simp [T₁]⟩, by simp⟩ ?_
      intro u huK hux
      have h1 := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
      rw [redTree1_parent] at h1
      change T₁.IsAncestor u (RedVert.setRoot j) at h1
      have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨h1, fun h ↦ hj_notK (h ▸ huK)⟩).2.2
      rwa [redTree1_parent] at h2
    have hch_main : RedVert.elemRoot j s ∈ R₁.children RedVert.mainRoot :=
      RootedTree.mem_children.mpr
        ⟨by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s,
         by simp [R₁, T₁], hpar_er⟩
    have hch2 : hisoR.toFun (RedVert.elemRoot j s) ∈ T₂.children RedVert.mainRoot := by
      rw [← hmain_iso,
        hisoR.map_children (by rw [RootedTree.restrictRooted_verts]; exact hmain_mem)]
      exact Finset.mem_image_of_mem _ hch_main
    have hspK := hC_split_mem j s hj
    have hsp_notP : RedVert.elemSplit j s ∉ P :=
      fun hp ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 hspK
    have hpar_sp : R₁.parent (RedVert.elemSplit j s) = RedVert.elemRoot j s := by
      rw [RootedTree.restrictRooted_parent]
      refine T₁.parentIn_eq_of_spec M.hK₁.root_mem (by simp [T₁]) (by simp [T₁])
        (helemRoot_mem j s) (by
          have h := T₁.parent_isStrictAncestor' (v := RedVert.elemSplit j s)
            (by simp [T₁]) (by simp [T₁])
          rw [redTree1_parent] at h; exact h)
        fun _ _ hux ↦ by
          have h := (T₁.isStrictAncestor_iff_parent.mp hux).2.2
          rw [redTree1_parent] at h; exact h
    have hsp_ch : RedVert.elemSplit j s ∈ R₁.children (RedVert.elemRoot j s) :=
      RootedTree.mem_children.mpr
        ⟨by rw [RootedTree.restrictRooted_verts]; exact hspK, by simp [R₁, T₁], hpar_sp⟩
    have hsp_ch2 : hisoR.toFun (RedVert.elemSplit j s) ∈
        T₂.children (hisoR.toFun (RedVert.elemRoot j s)) := by
      rw [hisoR.map_children (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem j s)]
      exact Finset.mem_image_of_mem _ hsp_ch
    have hsp_deg2 : R₁.deg (RedVert.elemSplit j s) = 2 := by
      obtain ⟨hsl_K, hal_K⟩ := hsplit_children_mem j s hsp_notP
      have hch_eq : R₁.children (RedVert.elemSplit j s) =
          {RedVert.elemSplitLeaf j s, RedVert.elemLeaf j s (S j s)} := by
        ext c
        rw [RootedTree.mem_children, RootedTree.restrictRooted_verts,
          RootedTree.restrictRooted_root,
          RootedTree.restrictRooted_parent]
        constructor
        · rintro ⟨hcK, hcr, hpc⟩
          have hsp_anc := (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hcK) hcr).2.1
          rw [hpc] at hsp_anc
          obtain ⟨ch, hch_mem, hch_anc, _⟩ := T₁.exists_unique_child_isAncestor hsp_anc
          rw [redTree1_toRootedTree, redTree1Rooted_children_elemSplit] at hch_mem
          have hch_leaf : T₁.IsLeaf ch := by
            rw [redTree1_isLeaf_iff]
            rcases Finset.mem_insert.mp hch_mem with rfl | hm
            · exact Or.inr ⟨j, s, rfl⟩
            · rw [Finset.mem_singleton.mp hm]; exact Or.inl ⟨j, s, S j s, rfl⟩
          have heq : c = ch := by
            rcases RootedTree.isAncestor_iff.mp hch_anc with ⟨_, hcV, m, hm⟩
            cases m with
            | zero => exact hm
            | succ m' =>
              have hdeg0 : T₁.deg ch = 0 := hch_leaf.2.2
              have hmem_ch : T₁.parent^[m'] c ∈ T₁.children ch := by
                rw [RootedTree.mem_children]
                refine ⟨T₁.iterate_parent_mem hcV m', ?_, ?_⟩
                · intro hr
                  rw [Function.iterate_succ_apply', hr, T₁.parent_root] at hm
                  exact hch_leaf.2.1 hm.symm
                · rwa [Function.iterate_succ_apply'] at hm
              have hpos : 0 < T₁.deg ch := by
                rw [RootedTree.deg_eq_card_children]; exact Finset.card_pos.mpr ⟨_, hmem_ch⟩
              omega
          rwa [heq]
        · intro hc
          have hpar_c : T₁.parent c = RedVert.elemSplit j s := by
            rcases Finset.mem_insert.mp hc with rfl | hm
            · simp [T₁]
            · rw [Finset.mem_singleton.mp hm]; simp [T₁]
          have hcK : c ∈ M.K₁ := by
            rcases Finset.mem_insert.mp hc with rfl | hm
            · exact hsl_K
            · rw [Finset.mem_singleton.mp hm]; exact hal_K
          have hcT : c ∈ T₁.verts := M.hK₁.subset hcK
          have hcr : c ≠ T₁.root := by
            rcases Finset.mem_insert.mp hc with rfl | hm
            · simp [T₁]
            · rw [Finset.mem_singleton.mp hm]; simp [T₁]
          refine ⟨hcK, hcr, T₁.parentIn_eq_of_spec M.hK₁.root_mem hcT hcr hspK
            (hpar_c ▸ T₁.parent_isStrictAncestor' hcT hcr)
            fun _ _ hux ↦ hpar_c ▸ (T₁.isStrictAncestor_iff_parent.mp hux).2.2⟩
      rw [RootedTree.deg_eq_card_children, hch_eq, Finset.card_pair (by simp)]
    have hsp_deg2' : T₂.deg (hisoR.toFun (RedVert.elemSplit j s)) = 2 := by
      rw [hisoR.map_deg (v := RedVert.elemSplit j s)
        (by rw [RootedTree.restrictRooted_verts]; exact hspK)]
      exact hsp_deg2
    have hch2' : hisoR.toFun (RedVert.elemRoot j s) ∈
        (redTree2Rooted k n).children RedVert.mainRoot := by
      simpa [T₂, redTree2_toRootedTree] using hch2
    rw [redTree2Rooted_children_mainRoot, Finset.mem_union] at hch2'
    rcases hch2' with h1 | h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      have hsp_ch2' : hisoR.toFun (RedVert.elemSplit j s) ∈
          (redTree2Rooted k n).children (RedVert.t2ElemRoot i) := by
        simpa [T₂, redTree2_toRootedTree, ← hi] using hsp_ch2
      rw [redTree2Rooted_children_t2ElemRoot, Finset.mem_insert] at hsp_ch2'
      rcases hsp_ch2' with hsp_eq | hsp_leaf
      · have hw := hwt_eq_iso (RedVert.elemSplit j s)
          (Finset.mem_erase.mpr ⟨by simp [T₁], hspK⟩)
        rw [← hisoR_toFun, hsp_eq] at hw
        have hind_sp : T₁.inducedWeight M.K₁ (RedVert.elemSplit j s) =
            T₁.weight (RedVert.elemSplit j s) := by
          have hpar_not_pr : ¬ T₁.IsPruned M.K₁ (T₁.parent (RedVert.elemSplit j s)) := by
            intro hp; rw [redTree1_parent] at hp; exact hp.2.1 (helemRoot_mem j s)
          exact T₁.inducedWeight_eq_weight_of_not_isPruned_parent (by simp [T₁]) (by simp [T₁])
            hpar_not_pr
        rw [hind_sp] at hw
        simp only [T₁, T₂, redTree1_weight, redTree2_weight, redTree1Weight_elemSplit,
          redTree2Weight_t2ElemSplit] at hw
        have hval : (S j s).1 + 1 = i.1 + 1 := by exact_mod_cast hw
        have hSi : S j s = i := Fin.ext (by omega)
        rw [hSi, hi]
      · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hsp_leaf
        have hdeg0 : (redTree2Rooted k n).deg (RedVert.t2ElemLeaf i t) = 2 := by
          simpa [T₂, redTree2_toRootedTree, ← ht] using hsp_deg2'
        rw [RootedTree.deg_eq_card_children, redTree2Rooted_children_t2ElemLeaf,
          Finset.card_empty] at hdeg0
        omega
    · obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h1
      have hsp_ch2' : hisoR.toFun (RedVert.elemSplit j s) ∈
          (redTree2Rooted k n).children (RedVert.t2DummyRoot d) := by
        simpa [T₂, redTree2_toRootedTree, ← hd] using hsp_ch2
      rw [redTree2Rooted_children_t2DummyRoot] at hsp_ch2'
      obtain ⟨s', _, hs'⟩ := Finset.mem_image.mp hsp_ch2'
      have hdeg_d : (redTree2Rooted k n).deg (RedVert.t2DummyElemRoot d s') = 2 := by
        simpa [T₂, redTree2_toRootedTree, ← hs'] using hsp_deg2'
      rw [RootedTree.deg_eq_card_children, redTree2Rooted_children_t2DummyElemRoot,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2DummyElemLeaf.inj h).2.2),
        Finset.card_univ, Fintype.card_fin] at hdeg_d
      omega
  -- Step 13: `(j, s) ↦ S j s` is an injection from `C × Fin 3` (card `3k`) to `Fin (3k)`.
  refine ⟨C, hC_card, ?_⟩
  let dom : Finset (Fin n × Fin 3) := C ×ˢ Finset.univ
  have hinj : Set.InjOn (fun p : Fin n × Fin 3 ↦ S p.1 p.2) ↑dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hp₁C : p₁.1 ∈ C := (Finset.mem_product.mp hp₁).1
    have hp₂C : p₂.1 ∈ C := (Finset.mem_product.mp hp₂).1
    have h1 := hC_map_er p₁.1 p₁.2 hp₁C
    have h2 := hC_map_er p₂.1 p₂.2 hp₂C
    have hf_eq : hisoR.toFun (RedVert.elemRoot p₁.1 p₁.2) =
        hisoR.toFun (RedVert.elemRoot p₂.1 p₂.2) := by rw [h1, h2, heq]
    have her_eq := hisoR.injOn
      (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem p₁.1 p₁.2)
      (by rw [RootedTree.restrictRooted_verts]; exact helemRoot_mem p₂.1 p₂.2) hf_eq
    exact Prod.ext (RedVert.elemRoot.inj her_eq).1 (RedVert.elemRoot.inj her_eq).2
  have hdom_card : dom.card = (Finset.univ : Finset (Fin (3 * k))).card := by
    rw [Finset.card_product, hC_card, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; ring
  have hsurj := Finset.surjOn_of_injOn_of_card_le (s := dom) (t := Finset.univ)
    (fun p : Fin n × Fin 3 ↦ S p.1 p.2) (fun _ _ ↦ Finset.mem_univ _) hinj (le_of_eq hdom_card.symm)
  intro i
  obtain ⟨p, hp_dom, hp_eq⟩ := hsurj (Finset.mem_univ i)
  refine ⟨p, ⟨(Finset.mem_product.mp hp_dom).1, hp_eq⟩, fun q ⟨hqC, hq_eq⟩ ↦ ?_⟩
  exact hinj (Finset.mem_product.mpr ⟨hqC, Finset.mem_univ _⟩) hp_dom (hq_eq.trans hp_eq.symm)

/-! ### Main Section 3 Reduction Correctness Theorems (`main.tex:846`) -/

/-- **Section 3 X3C Reduction Equivalence (`main.tex:846`)**: `editDist T₁ T₂ ≤ 3n - 2k` if and
only if the X3C instance `S` admits an exact 3-cover. -/
theorem editDist_redTree_le_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    editDist (redTree1 k n hk hn S) (redTree2 k n hk) ≤ 3 * (n : ℝ) - 2 * (k : ℝ) ↔
      HasExactCover S :=
  ⟨hasExactCover_of_editDist_redTree_le hk hn hkn,
   fun h ↦ le_of_eq (editDist_redTree_eq_of_hasExactCover hk hn hkn h)⟩

/-- **Strict Inequality for No-Instances (`main.tex:846, 863`)**: if `S` has no exact 3-cover,
then `editDist T₁ T₂ > 3n - 2k`. -/
theorem editDist_redTree_gt_of_not_hasExactCover {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hkn : k ≤ n) {S : Fin n → Fin 3 → Fin (3 * k)} (hno : ¬ HasExactCover S) :
    3 * (n : ℝ) - 2 * (k : ℝ) < editDist (redTree1 k n hk hn S) (redTree2 k n hk) :=
  lt_of_not_ge fun hle ↦ hno (hasExactCover_of_editDist_redTree_le hk hn hkn hle)

end Papers.arxiv_2308_08484
