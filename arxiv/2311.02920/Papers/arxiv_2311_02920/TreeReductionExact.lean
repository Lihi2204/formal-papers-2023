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

public import Papers.arxiv_2311_02920.TreeReduction

import Mathlib.Data.Set.Card

/-!
# Exact-Leaf Weighted Tree Characterization (`thm:reductionExamples`)

Formalization of the exact-leaf "In particular" characterization in `thm:reductionExamples`
(L641–644) of Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `absAmenBounded_le_absAmen`: monotonicity bound `absAmenBounded p q n k ≤ absAmen p q n`.
* `absAmen_eq_sup_weightedTrees_exact`: exact-leaf weighted tree formula for `absAmen p q n`
  over `T : WeightedRootedTrees k` with `n ≤ k ≤ 2 * n - 1` and `(treeLeaves T.isTree 0).ncard = n`.
* `absAmen_eq_sup_weightedTrees_exact_ratio`: ratio supremum form of
  `absAmen_eq_sup_weightedTrees_exact` over leaf-supported vectors `a` with `0 < treeFunctional`.

## Source correspondence

* `thm:reductionExamples` ("In particular", L641–644): `absAmenBounded_le_absAmen`,
  `absAmen_eq_sup_weightedTrees_exact`, `absAmen_eq_sup_weightedTrees_exact_ratio`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

/-! ### 1. Bounds and Monotonicity for `absAmenBounded` -/

section BoundedToGlobal

private lemma bddAbove_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), fun r ⟨M, _, d, N, o, hdq, ho, _, hM, hr⟩ ↦ hr ▸ ?_⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
    (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le)
  have hle_k : (Nᶜ : Set M).ncard ≤ k :=
    (Set.ncard_le_ncard (show (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) from fun _ hx h ↦ hx (h ▸ ho))
      (Set.toFinite _)).trans (by rwa [← Nat.card_coe_set_eq])
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

private lemma fin_compl_zero_ncard (k : ℕ) :
    ({(0 : Fin (k + 1))}ᶜ : Set (Fin (k + 1))).ncard = k := by
  have h := Set.ncard_add_ncard_compl ({(0 : Fin (k + 1))} : Set (Fin (k + 1)))
  rw [Set.ncard_singleton, Nat.card_fin] at h; omega

private noncomputable def starWeightedTree (k : ℕ) : WeightedRootedTrees k :=
  ⟨(starRootedTree (Fin (k + 1)) 0).1, (starRootedTree (Fin (k + 1)) 0).2, fun _ ↦ 1,
    fun _ _ ↦ zero_lt_one⟩

private lemma treeLeaves_starWeightedTree {k : ℕ} (hk : 1 ≤ k) :
    treeLeaves (starWeightedTree k).isTree 0 = ({0}ᶜ : Set (Fin (k + 1))) := by
  have _ : Nontrivial (Fin (k + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  ext x; simp only [mem_treeLeaves_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hx h ↦ root_notMem_treeLeaves (starWeightedTree k).isTree 0
      ((mem_treeLeaves_iff _).mpr (h ▸ hx)),
    fun hx ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ?_⟩
  have hc := (mem_treeDesc_iff (starWeightedTree k).isTree).mp hy
  exact (((starRootedTree_adj _ _ _ _).mp hc.adj).2.resolve_left hc.ne_root.symm).symm

private lemma one_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) : 1 ≤ absAmenBounded p q n k := by
  let T := starWeightedTree 1; let d := weightedTreeDist q T.isTree T.weight
  have hdq : Metric.IsPMetric q d := T.isPMetric (hp0.trans_le hpq) hq1
  have h1 : 1 ≤ amenConst p d Set.univ :=
    one_le_amenConst ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩
      (exists_isPAmenableWith_of_finite (hdq.mono hp0 hpq) Set.univ)
  have hN : Nat.card ↥((Set.univ : Set (Fin 2)) \ {0}) ≤ n := by
    rw [show (Set.univ : Set (Fin 2)) \ {0} = {1} by ext x; fin_cases x <;> simp,
      Nat.card_coe_set_eq, Set.ncard_singleton]; exact hn1
  rw [absAmenBounded_def]
  exact h1.trans (le_csSup (bddAbove_absAmenBounded hp0 hpq n k)
    ⟨Fin 2, inferInstance, d, Set.univ, 0, hdq, Set.mem_univ 0, hN,
      by rwa [Nat.card_coe_set_eq, fin_compl_zero_ncard 1], rfl⟩)

private lemma amenConst_univ_le_one {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) : amenConst p d Set.univ ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty M with _ | ⟨⟨o⟩⟩
  · exact amenConst_le_of_isPAmenableWith
      (isPAmenableWith_iff.mpr ⟨hd, zero_le_one, fun x ↦ isEmptyElim x⟩)
  · refine amenConst_le_of_isPAmenableWith
      ((isPAmenableWith_iff_forall_deltaSum_of_finite hd (Set.mem_univ o)).mpr ⟨zero_le_one,
        fun a _ ↦ ?_⟩)
    have h := norm_deltaSum_eq_of_isometry (hd.restrict Set.univ) hd (Equiv.Set.univ M)
      (fun _ _ ↦ rfl) ⟨o, Set.mem_univ o⟩ (a := fun u ↦ a u.1) (Set.toFinite _)
    rw [one_mul, show Equiv.Set.univ M ⟨o, Set.mem_univ o⟩ = o from rfl] at *
    rw [← h]; exact le_of_eq (congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl))

private lemma ncard_compl_le_of_sdiff {M : Type*} [Finite M] {N : Set M} {o : M} (ho : o ∈ N)
    {n : ℕ} (hNn : (N \ {o}).ncard ≤ n) :
    ({o}ᶜ : Set M).ncard ≤ n + (Nᶜ : Set M).ncard := by
  have hdisj : Disjoint (N \ {o}) (Nᶜ : Set M) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
  have hunion : (N \ {o}) ∪ (Nᶜ : Set M) = ({o}ᶜ : Set M) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.elim And.right fun hx hxo ↦ hx (hxo ▸ ho),
      fun hx ↦ by by_cases hxN : x ∈ N <;> [exact Or.inl ⟨hxN, hx⟩; exact Or.inr hxN]⟩
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]; omega

private lemma bddAbove_absAmenSpace_of_card_le_two {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {N : Type} [Finite N] (dN : N → N → ℝ) (hN2 : Nat.card N ≤ 2) :
    ∀ r ∈ {r : ℝ | ∃ (M' : Type) (dM' : M' → M' → ℝ) (ι : N → M'),
      Metric.IsPMetric q dM' ∧ Function.Injective ι ∧
      (∀ x y : N, dM' (ι x) (ι y) = dN x y) ∧ r = amenConst p dM' (Set.range ι)}, r ≤ 1 := by
  rintro _ ⟨M', dM', ι, hdM', hι_inj, _, rfl⟩
  have hnc : (Set.range ι).ncard ≤ 2 := by
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ hι_inj, Set.ncard_univ]
  exact amenConst_le_of_isPAmenableWith
    (isPAmenableWith_of_ncard_le_two (hdM'.mono hp0 hpq) (Set.finite_range ι) hnc)

/-- Monotonicity bound `absAmenBounded p q n k ≤ absAmen p q n`. -/
theorem absAmenBounded_le_absAmen {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (n k : ℕ) : absAmenBounded p q n k ≤ absAmen p q n := by
  rw [absAmenBounded_def]
  refine Real.sSup_le ?_ (absAmen_nonneg p q n)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, _, rfl⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    rw [hn_eq, Nat.card_coe_set_eq, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at hNn
    have hsub : Subsingleton N := ⟨fun u v ↦ Subtype.ext <| by_contra fun huv ↦
      Set.eq_empty_iff_forall_notMem.mp hNn _ ⟨u.2, fun huo ↦
        Set.eq_empty_iff_forall_notMem.mp hNn v.1 ⟨v.2, fun h ↦ huv (huo.trans h.symm)⟩⟩⟩
    exact (amenConst_le_of_isPAmenableWith ((isPAmenableWith_iff_forall_deltaSum_of_finite
      (hdq.mono hp0 hpq) ho).mpr ⟨le_rfl, fun a _ ↦ by
        rw [zero_mul, (deltaSum_congr_of_ne (b := 0) fun u hu ↦
          absurd (Subsingleton.elim u ⟨o, ho⟩) hu).trans deltaSum_zero,
          (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨o, ho⟩)
            ((hdq.mono hp0 hpq).restrict N)).norm_zero]⟩)).trans (absAmen_nonneg p q n)
  · have hN2 : N.ncard ≤ 2 := by
      have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
      rw [Nat.card_coe_set_eq] at hNn; omega
    have h1 : amenConst p d N ≤ 1 := amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two (hdq.mono hp0 hpq) (Set.toFinite N) hN2)
    have hbdd : BddAbove {r : ℝ | ∃ (N' : Type) (_ : Finite N') (dN : N' → N' → ℝ) (o' : N'),
        Metric.IsPMetric q dN ∧ Nat.card ↥({o'}ᶜ : Set N') ≤ 1 ∧ r = absAmenSpace p q dN} :=
      ⟨1, fun _ ⟨N', _, dN, o', _, hN'1, hr⟩ ↦ hr ▸ by
        rw [absAmenSpace_def]
        refine Real.sSup_le (bddAbove_absAmenSpace_of_card_le_two hp0 hpq dN ?_) zero_le_one
        have h := Set.ncard_add_ncard_compl ({o'} : Set N')
        rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h; omega⟩
    let T := starWeightedTree 1; let dT := weightedTreeDist q T.isTree T.weight
    have hdT : Metric.IsPMetric q dT := T.isPMetric (hp0.trans_le hpq) hq1
    have h1_le_T : 1 ≤ amenConst p dT (Set.range id) := by
      rw [Set.range_id]
      exact one_le_amenConst ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩
        (exists_isPAmenableWith_of_finite (hdT.mono hp0 hpq) Set.univ)
    have hT_sp : amenConst p dT (Set.range id) ≤ absAmenSpace p q dT := by
      rw [absAmenSpace_def]
      exact le_csSup ⟨1, bddAbove_absAmenSpace_of_card_le_two hp0 hpq dT (by simp)⟩
        ⟨Fin 2, dT, id, hdT, Function.injective_id, fun _ _ ↦ rfl, rfl⟩
    exact h1.trans (h1_le_T.trans (hT_sp.trans (by
      rw [absAmen_def]; exact le_csSup hbdd ⟨Fin 2, inferInstance, dT, 0, hdT,
        by rw [Nat.card_coe_set_eq, fin_compl_zero_ncard 1], rfl⟩)))
  · rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2]
    let C := absAmenBounded p q n (2 * n - 1)
    have hC1 : 1 ≤ C := one_le_absAmenBounded hp0 hpq hq1 (by omega) (by omega)
    have hbdd := bddAbove_absAmenBounded hp0 hpq n (2 * n - 1)
    rcases le_or_gt N.ncard 2 with hN2 | hN3
    · exact (amenConst_le_of_isPAmenableWith
        (isPAmenableWith_of_ncard_le_two (hdq.mono hp0 hpq) (Set.toFinite N) hN2)).trans hC1
    · have hN_le : N.ncard ≤ n + 1 := by
        have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
        rw [Nat.card_coe_set_eq] at hNn; omega
      by_cases hsmall : (Nᶜ : Set M).ncard ≤ N.ncard - 2
      · have hMc : Nat.card ↥({o}ᶜ : Set M) ≤ 2 * n - 1 := by
          rw [Nat.card_coe_set_eq] at hNn ⊢
          exact (ncard_compl_le_of_sdiff ho hNn).trans (by omega)
        rw [absAmenBounded_def]
        exact le_csSup hbdd ⟨M, inferInstance, d, N, o, hdq, ho, hNn, hMc, rfl⟩
      · push Not at hsmall
        have hdp := hdq.mono hp0 hpq
        refine amenConst_le_of_isPAmenableWith ((isPAmenableWith_iff_forall_deltaSum_of_finite
          hdp ho).mpr ⟨zero_le_one.trans hC1, fun a ha ↦ ?_⟩)
        obtain ⟨F, hNF, hFcard, hFeq⟩ := (addTooManyPoints_isLeast hdp ho hsmall ha).1
        let _ : Finite F := Set.toFinite F; let oF : ↥F := ⟨o, hNF ho⟩
        let NF : Set ↥F := Subtype.val ⁻¹' N
        have hNF_nc : (NF \ {oF}).ncard ≤ n := by
          have himg : (Subtype.val : ↥F → M) '' (NF \ {oF}) = N \ {o} := by
            ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff,
              Subtype.exists, exists_and_right, exists_eq_right, NF, oF]
            exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Subtype.ext h)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨hNF h1, h1, fun h ↦ h2 (congrArg Subtype.val h)⟩⟩
          rwa [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ← Nat.card_coe_set_eq]
        have hFc_nc : (NFᶜ : Set ↥F).ncard = N.ncard - 2 := by
          have himg : (Subtype.val : ↥F → M) '' (NFᶜ : Set ↥F) = F \ N := by
            ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff, NF]
            exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨hux ▸ u.2, hux ▸ hu⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hFcard]
        have hF_mc : Nat.card ↥({oF}ᶜ : Set ↥F) ≤ 2 * n - 1 := by
          rw [Nat.card_coe_set_eq]
          exact (ncard_compl_le_of_sdiff (show oF ∈ NF from ho) hNF_nc).trans (by omega)
        have hF_le_C : amenConst p (subDist d F) NF ≤ C := by
          dsimp only [C]; rw [absAmenBounded_def]
          exact le_csSup hbdd ⟨↥F, inferInstance, subDist d F, NF, oF, hdq.restrict F,
            (show oF ∈ NF from ho), by rwa [Nat.card_coe_set_eq], hF_mc, rfl⟩
        let e : ↥NF ≃ ↥N := ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun v ↦ ⟨⟨v.1, hNF v.2⟩, v.2⟩,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
        have he := norm_deltaSum_eq_of_isometry ((hdp.restrict F).restrict NF) (hdp.restrict N) e
          (fun _ _ ↦ rfl) ⟨oF, ho⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
        rw [show e ⟨oF, ho⟩ = ⟨o, ho⟩ from Subtype.ext rfl] at he
        have hN_eq : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ =
            ‖deltaSum p (subDist (subDist d F) NF) ⟨oF, ho⟩ (fun u ↦ a u.1.1)‖ := by
          rw [← he]; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
        rw [hN_eq, hFeq]
        exact (norm_deltaSum_le_amenConst_mul (hdp.restrict F) (show oF ∈ NF from ho)
          (exists_isPAmenableWith_of_finite (hdp.restrict F) NF)
          (fun u hu ↦ ha u.1 hu) (Set.toFinite _)).trans (mul_le_mul_of_nonneg_right hF_le_C
          ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := oF) (hdp.restrict F)).norm_nonneg _))

end BoundedToGlobal

/-! ### 2. Pendant-Leaf Attachment on Weighted Rooted Trees -/

section PendantAttachment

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
        have hd := hT.dist_rootParent_add_one hv
        rw [hroot, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := o)] at hd
        exact hd.symm⟩)

private lemma norm_deltaSum_eq_of_oneLipschitz_retract {p : ℝ} {M₁ : Type u} {M₂ : Type v}
    [Finite M₁] [Finite M₂] {d₁ : M₁ → M₁ → ℝ} {d₂ : M₂ → M₂ → ℝ}
    (hd₁ : Metric.IsPMetric p d₁) (hd₂ : Metric.IsPMetric p d₂)
    {o₁ : M₁} {o₂ : M₂} (f : M₁ → M₂) (g : M₂ → M₁) (hfo : f o₁ = o₂) (hgo : g o₂ = o₁)
    (hf_lip : ∀ x y : M₁, d₂ (f x) (f y) ≤ d₁ x y)
    (hg_lip : ∀ x y : M₂, d₁ (g x) (g y) ≤ d₂ x y)
    (hf_inj : Function.Injective f) (hgf : ∀ x : M₁, g (f x) = x)
    (a₁ : M₁ → ℝ) (a₂ : M₂ → ℝ) (ha_eq : ∀ x : M₁, a₂ (f x) = a₁ x)
    (ha_zero : ∀ y : M₂, y ∉ Set.range f → a₂ y = 0) :
    ‖deltaSum p d₂ o₂ a₂‖ = ‖deltaSum p d₁ o₁ a₁‖ := by
  classical
  let _ : Fintype M₁ := Fintype.ofFinite M₁; let _ : Fintype M₂ := Fintype.ofFinite M₂
  let _ : DecidableEq M₂ := Classical.decEq M₂
  have hf_dl : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d₁ d₂ L f :=
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun x y ↦ by simpa only [one_mul] using hf_lip x y⟩⟩
  have hg_dl : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d₂ d₁ L g :=
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun x y ↦ by simpa only [one_mul] using hg_lip x y⟩⟩
  let Φ := NormedSpace.LipschitzFreeP.canonicalLinearization (o := o₁) (oN := o₂) hd₁ hd₂ f
  let Ψ := NormedSpace.LipschitzFreeP.canonicalLinearization (o := o₂) (oN := o₁) hd₂ hd₁ g
  have hsum₂ : deltaSum p d₂ o₂ a₂ =
      ∑ x : M₁, a₁ x • (NormedSpace.LipschitzFreeP.delta (f x) :
        NormedSpace.LipschitzFreeP p d₂ o₂) := by
    rw [deltaSum_eq_sum_univ, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf_inj⟩))
      fun y _ hy ↦ by
        rw [ha_zero y fun ⟨x, hx⟩ ↦ hy (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, hx⟩),
          zero_smul], Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp; rw [ha_eq]
  have hΦ_eq : Φ (deltaSum p d₁ o₁ a₁) = deltaSum p d₂ o₂ a₂ := by
    rw [deltaSum_eq_sum_univ, map_sum, hsum₂]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul, NormedSpace.LipschitzFreeP.canonicalLinearization_delta hd₁ hd₂ hfo hf_dl x]
  have hΨ_eq : Ψ (deltaSum p d₂ o₂ a₂) = deltaSum p d₁ o₁ a₁ := by
    rw [hsum₂, map_sum, deltaSum_eq_sum_univ]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul, NormedSpace.LipschitzFreeP.canonicalLinearization_delta hd₂ hd₁ hgo hg_dl (f x),
        hgf]
  refine le_antisymm ?_ ?_
  · rw [← hΦ_eq]
    simpa only [one_mul] using NormedSpace.LipschitzFreeP.norm_canonicalLinearization_le
      hd₁ hd₂ zero_le_one (fun x y ↦ by simpa only [one_mul] using hf_lip x y) (deltaSum p d₁ o₁ a₁)
  · rw [← hΨ_eq]
    simpa only [one_mul] using NormedSpace.LipschitzFreeP.norm_canonicalLinearization_le
      hd₂ hd₁ zero_le_one (fun x y ↦ by simpa only [one_mul] using hg_lip x y) (deltaSum p d₂ o₂ a₂)

private def attachEmbed {k₁ : ℕ} (d : ℕ) (i : Fin (k₁ + 1)) : Fin (k₁ + d + 1) := ⟨i.1, by omega⟩

private lemma attachEmbed_injective {k₁ d : ℕ} : Function.Injective (attachEmbed (k₁ := k₁) d) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) h)

private lemma attachEmbed_zero {k₁ d : ℕ} : attachEmbed (k₁ := k₁) d 0 = 0 := rfl

private def attachRetract (k₁ d : ℕ) (j : Fin (k₁ + d + 1)) : Fin (k₁ + 1) :=
  if hj : j.1 < k₁ + 1 then ⟨j.1, hj⟩ else 0

private lemma attachRetract_embed {k₁ d : ℕ} (i : Fin (k₁ + 1)) :
    attachRetract k₁ d (attachEmbed d i) = i := by
  simp only [attachRetract, attachEmbed, Fin.isLt, ↓reduceDIte, Fin.eta]

private lemma attachRetract_zero (k₁ d : ℕ) : attachRetract k₁ d 0 = 0 := by
  simp only [attachRetract, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; rfl

private noncomputable def attachParent {k₁ : ℕ} (d : ℕ) (T₁ : WeightedRootedTrees k₁)
    (j : Fin (k₁ + d + 1)) : Fin (k₁ + d + 1) :=
  if hj : j.1 < k₁ + 1 then attachEmbed d (treePred T₁.isTree 0 ⟨j.1, hj⟩) else 0

private lemma attachParent_embed {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁) (x : Fin (k₁ + 1)) :
    attachParent d T₁ (attachEmbed d x) = attachEmbed d (treePred T₁.isTree 0 x) := by
  simp only [attachParent, attachEmbed, Fin.isLt, ↓reduceDIte, Fin.eta]

private lemma attachParent_zero {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁) :
    attachParent d T₁ 0 = 0 := by
  change attachParent d T₁ (attachEmbed d 0) = attachEmbed d 0
  rw [attachParent_embed, treePred_root]

private lemma attachParent_iter_zero {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁)
    (v : Fin (k₁ + d + 1)) : ∃ m, (attachParent d T₁)^[m] v = 0 := by
  let rk : Fin (k₁ + d + 1) → ℕ := fun j ↦
    if hj : j.1 < k₁ + 1 then treeRank T₁.graph 0 ⟨j.1, hj⟩ else 1
  have hrk_lt : ∀ j : Fin (k₁ + d + 1), j ≠ 0 → rk (attachParent d T₁ j) < rk j := fun j hj0 ↦ by
    by_cases hj : j.1 < k₁ + 1
    · have hj1 : (⟨j.1, hj⟩ : Fin (k₁ + 1)) ≠ 0 :=
        fun h ↦ hj0 (Fin.ext (congrArg (Fin.val : Fin (k₁ + 1) → ℕ) h))
      have hp : attachParent d T₁ j = attachEmbed d (treePred T₁.isTree 0 ⟨j.1, hj⟩) := by
        simp only [attachParent, hj, ↓reduceDIte]
      have hst := treeRank_treePred_add_one T₁.isTree hj1
      rw [hp]; simp only [rk, attachEmbed, Fin.isLt, ↓reduceDIte, Fin.eta, hj]; omega
    · have hp0 : attachParent d T₁ j = 0 := by simp only [attachParent, hj, ↓reduceDIte]
      rw [hp0]; simp only [rk, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, hj]
      rw [show (⟨0, Nat.zero_lt_succ k₁⟩ : Fin (k₁ + 1)) = 0 from rfl, treeRank_root]
      exact Nat.zero_lt_one
  suffices h : ∀ n w, rk w ≤ n → ∃ m, (attachParent d T₁)^[m] w = 0 from h (rk v) v le_rfl
  intro n; induction n with
  | zero => intro w hw; exact ⟨0, by_contra fun hw0 ↦ by have := hrk_lt w hw0; omega⟩
  | succ n ih =>
    intro w hw; by_cases hw0 : w = 0
    · exact ⟨0, hw0⟩
    · have := hrk_lt w hw0; obtain ⟨m, hm⟩ := ih (attachParent d T₁ w) (by omega)
      exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

private noncomputable def attachWeight {k₁ : ℕ} (d : ℕ) (T₁ : WeightedRootedTrees k₁) :
    Sym2 (Fin (k₁ + d + 1)) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if h : u.1 < k₁ + 1 ∧ v.1 < k₁ + 1 then T₁.weight s(⟨u.1, h.1⟩, ⟨v.1, h.2⟩) else 1,
    fun u v ↦ by
      dsimp only; by_cases h1 : u.1 < k₁ + 1 ∧ v.1 < k₁ + 1
      · simp only [h1, Sym2.eq_swap]
      · have h2 : ¬(v.1 < k₁ + 1 ∧ u.1 < k₁ + 1) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp only [h1, h2, ↓reduceDIte]⟩

private lemma attachWeight_embed {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁) (x y : Fin (k₁ + 1)) :
    attachWeight d T₁ s(attachEmbed d x, attachEmbed d y) = T₁.weight s(x, y) := by
  simp only [attachWeight, Sym2.lift_mk, attachEmbed, Fin.isLt, and_self, ↓reduceDIte, Fin.eta]

private noncomputable def attachLeaves {k₁ : ℕ} (d : ℕ) (T₁ : WeightedRootedTrees k₁) :
    WeightedRootedTrees (k₁ + d) where
  graph := SimpleGraph.graphOfParentMap (attachParent d T₁)
  isTree := SimpleGraph.isTree_graphOfParentMap (attachParent_zero T₁) (attachParent_iter_zero T₁)
  weight := attachWeight d T₁
  weight_pos e he := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.graphOfParentMap_adj] at he
      dsimp only [attachWeight]; rw [Sym2.lift_mk]; dsimp only; split_ifs with h
      · refine T₁.weight_pos _ (T₁.graph.mem_edgeSet.mpr ((adj_iff_treePred T₁.isTree 0 _ _).mpr
          ⟨fun hxy ↦ he.1 (Fin.ext (congrArg (Fin.val : Fin (k₁ + 1) → ℕ) hxy)), ?_⟩))
        rcases he.2 with hpu | hpv
        · left; simp only [attachParent, h.1, ↓reduceDIte, attachEmbed] at hpu
          exact Fin.ext (congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hpu)
        · right; simp only [attachParent, h.2, ↓reduceDIte, attachEmbed] at hpv
          exact Fin.ext (congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hpv)
      · exact zero_lt_one

private lemma attachLeaves_adj_embed {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁) (x y : Fin (k₁ + 1)) :
    (attachLeaves d T₁).graph.Adj (attachEmbed d x) (attachEmbed d y) ↔ T₁.graph.Adj x y := by
  change (SimpleGraph.graphOfParentMap (attachParent d T₁)).Adj _ _ ↔ _
  rw [SimpleGraph.graphOfParentMap_adj, adj_iff_treePred T₁.isTree 0 x y,
    attachParent_embed, attachParent_embed]
  simp only [ne_eq, attachEmbed_injective.eq_iff]

private lemma attachLeaves_adj_leaf {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁)
    {j : Fin (k₁ + d + 1)} (hj : k₁ + 1 ≤ j.1) : (attachLeaves d T₁).graph.Adj 0 j := by
  change (SimpleGraph.graphOfParentMap (attachParent d T₁)).Adj 0 j
  rw [SimpleGraph.graphOfParentMap_adj]
  refine ⟨fun h ↦ by have h0 : (0 : ℕ) = j.1 := congrArg Fin.val h; omega, Or.inr ?_⟩
  simp only [attachParent, show ¬j.1 < k₁ + 1 by omega, ↓reduceDIte]

private lemma attachLeaves_uniquePath_embed {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁)
    (x y : Fin (k₁ + 1)) :
    (attachLeaves d T₁).isTree.uniquePath (attachEmbed d x) (attachEmbed d y) =
      (T₁.isTree.uniquePath x y).map
        ⟨attachEmbed d, fun h ↦ (attachLeaves_adj_embed T₁ _ _).mpr h⟩ :=
  ((attachLeaves d T₁).isTree.uniquePath_eq_of_isPath ((T₁.isTree.uniquePath_isPath x y).map
    (f := ⟨attachEmbed d, fun h ↦ (attachLeaves_adj_embed T₁ _ _).mpr h⟩)
    attachEmbed_injective)).symm

private lemma weightedTreeDist_attachLeaves_embed {q : ℝ} {k₁ d : ℕ}
    (T₁ : WeightedRootedTrees k₁) (x y : Fin (k₁ + 1)) :
    weightedTreeDist q (attachLeaves d T₁).isTree (attachLeaves d T₁).weight
        (attachEmbed d x) (attachEmbed d y) =
      weightedTreeDist q T₁.isTree T₁.weight x y := by
  rw [weightedTreeDist_def, weightedTreeDist_def, attachLeaves_uniquePath_embed,
    SimpleGraph.Walk.edges_map, List.map_map]
  congr 1; refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  induction e using Sym2.inductionOn with
  | _ u v =>
    dsimp only [Function.comp_apply, Sym2.map_mk]
    change attachWeight d T₁ s(attachEmbed d u, attachEmbed d v) ^ q = _
    rw [attachWeight_embed]

private lemma weightedTreeDist_attachLeaves_retract {q : ℝ} (hq0 : 0 < q) {k₁ d : ℕ}
    (T₁ : WeightedRootedTrees k₁) (u v : Fin (k₁ + d + 1)) :
    weightedTreeDist q T₁.isTree T₁.weight (attachRetract k₁ d u) (attachRetract k₁ d v) ≤
      weightedTreeDist q (attachLeaves d T₁).isTree (attachLeaves d T₁).weight u v := by
  let d₁ := weightedTreeDist q T₁.isTree T₁.weight
  let d₂ := weightedTreeDist q (attachLeaves d T₁).isTree (attachLeaves d T₁).weight
  have hstep : ∀ (x : Fin (k₁ + 1)) (b : Fin (k₁ + d + 1)), k₁ + 1 ≤ b.1 →
      d₁ x 0 ≤ d₂ (attachEmbed d x) b := by
    intro x b hb; dsimp only [d₁]
    rw [← weightedTreeDist_attachLeaves_embed (q := q) (d := d) T₁ x 0, attachEmbed_zero]
    let p₀ := (attachLeaves d T₁).isTree.uniquePath (attachEmbed d x) 0
    have hb_not : b ∉ p₀.support := by
      dsimp only [p₀]; rw [← attachEmbed_zero (k₁ := k₁) (d := d),
        attachLeaves_uniquePath_embed, SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨y, _, hyb⟩
      have h1 : y.1 = b.1 := congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hyb; omega
    have hadj : (attachLeaves d T₁).graph.Adj 0 b := attachLeaves_adj_leaf T₁ hb
    have hup : (attachLeaves d T₁).isTree.uniquePath (attachEmbed d x) b = p₀.concat hadj :=
      ((attachLeaves d T₁).isTree.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' <| by
        rw [SimpleGraph.Walk.support_concat, List.nodup_append]
        exact ⟨((attachLeaves d T₁).isTree.uniquePath_isPath _ 0).support_nodup,
          List.nodup_singleton b, fun _ hw _ hwb heq ↦
            hb_not ((List.mem_singleton.mp hwb) ▸ heq ▸ hw)⟩)).symm
    dsimp only [d₂]
    rw [weightedTreeDist_def, weightedTreeDist_def, hup, SimpleGraph.Walk.edges_concat,
      List.concat_eq_append, List.map_append, List.sum_append]
    refine Real.rpow_le_rpow (List.sum_nonneg fun _ hr ↦ ?_) (le_add_of_nonneg_right ?_)
      (one_div_pos.mpr hq0).le
    · rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      exact Real.rpow_nonneg ((attachLeaves d T₁).weight_pos e (p₀.edges_subset_edgeSet he)).le q
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Real.rpow_nonneg
        ((attachLeaves d T₁).weight_pos _ ((attachLeaves d T₁).graph.mem_edgeSet.mpr hadj)).le q
  by_cases hu : u.1 < k₁ + 1 <;> by_cases hv : v.1 < k₁ + 1
  · conv_rhs =>
      rw [show u = attachEmbed d (attachRetract k₁ d u) by
          simp only [attachEmbed, attachRetract, hu, ↓reduceDIte],
        show v = attachEmbed d (attachRetract k₁ d v) by
          simp only [attachEmbed, attachRetract, hv, ↓reduceDIte]]
    rw [weightedTreeDist_attachLeaves_embed]
  · simp only [attachRetract, hu, hv, ↓reduceDIte]
    conv_rhs => rw [show u = attachEmbed d ⟨u.1, hu⟩ from Fin.ext rfl]
    exact hstep ⟨u.1, hu⟩ v (by omega)
  · simp only [attachRetract, hu, hv, ↓reduceDIte]
    rw [weightedTreeDist_symm q T₁.isTree T₁.weight,
      weightedTreeDist_symm q (attachLeaves d T₁).isTree]
    conv_rhs => rw [show v = attachEmbed d ⟨v.1, hv⟩ from Fin.ext rfl]
    exact hstep ⟨v.1, hv⟩ u (by omega)
  · simp only [attachRetract, hu, hv, ↓reduceDIte, weightedTreeDist_self hq0.ne']
    exact weightedTreeDist_nonneg q (attachLeaves d T₁).isTree
      (fun e he ↦ ((attachLeaves d T₁).weight_pos e he).le) u v

private lemma attachLeaves_treePred {k₁ d : ℕ} (T₁ : WeightedRootedTrees k₁)
    (v : Fin (k₁ + d + 1)) :
    treePred (attachLeaves d T₁).isTree 0 v = attachParent d T₁ v :=
  treePred_of_parentMap (attachParent_zero T₁) (attachParent_iter_zero T₁) v

private lemma disjoint_attachEmbed_ge (k₁ d : ℕ) (S : Set (Fin (k₁ + 1))) :
    Disjoint (attachEmbed d '' S) {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1} :=
  Set.disjoint_left.mpr fun _ ⟨x, _, hx⟩ hj ↦ by
    have h1 : x.1 = _ := congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hx
    have h2 : k₁ + 1 ≤ x.1 := h1.symm ▸ hj; omega

private lemma treeLeaves_attachLeaves {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (d : ℕ)
    (T₁ : WeightedRootedTrees k₁) :
    treeLeaves (attachLeaves d T₁).isTree 0 =
      (attachEmbed d '' treeLeaves T₁.isTree 0) ∪
        {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1} ∧
      (treeLeaves (attachLeaves d T₁).isTree 0).ncard =
        (treeLeaves T₁.isTree 0).ncard + d := by
  let T₂ := attachLeaves d T₁
  have hdesc₂ : ∀ x w : Fin (k₁ + d + 1),
      w ∈ treeDesc T₂.isTree 0 x ↔ w ≠ 0 ∧ attachParent d T₁ w = x := fun x w ↦ by
    rw [mem_treeDesc_iff]; exact ⟨fun hw ↦ ⟨hw.ne_root, (attachLeaves_treePred T₁ w).symm.trans
      ((treePred_eq_iff T₂.isTree hw.ne_root).mpr hw)⟩,
      fun ⟨hw0, h⟩ ↦ h ▸ attachLeaves_treePred T₁ w ▸ isChild_treePred T₂.isTree hw0⟩
  have _ : Nontrivial (Fin (k₁ + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hset : treeLeaves T₂.isTree 0 =
      (attachEmbed d '' treeLeaves T₁.isTree 0) ∪ {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1} := by
    ext v; simp only [mem_treeLeaves_iff, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hv_emp; by_cases hv : v.1 < k₁ + 1
      · refine Or.inl ⟨⟨v.1, hv⟩, Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_, Fin.ext rfl⟩
        rw [mem_treeDesc_iff] at hy
        have hmem : attachEmbed d y ∈ treeDesc T₂.isTree 0 v := (hdesc₂ v _).mpr
          ⟨fun h ↦ hy.ne_root (attachEmbed_injective (h.trans attachEmbed_zero.symm)), by
            rw [attachParent_embed,
              treePred_eq_of_mem_treeDesc T₁.isTree ((mem_treeDesc_iff T₁.isTree).mpr hy)]
            exact Fin.ext rfl⟩
        rw [hv_emp] at hmem; exact hmem
      · exact Or.inr (by omega)
    · rintro (⟨x, hx, rfl⟩ | hv) <;> refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      · rcases (hdesc₂ _ w).mp hw with ⟨hw0, hpw⟩; by_cases hwk : w.1 < k₁ + 1
        · simp only [attachParent, hwk, ↓reduceDIte] at hpw
          have hmem : (⟨w.1, hwk⟩ : Fin (k₁ + 1)) ∈ treeDesc T₁.isTree 0 x := by
            rw [← attachEmbed_injective hpw]
            exact mem_treeDesc_treePred T₁.isTree
              fun h ↦ hw0 (Fin.ext (congrArg (Fin.val : Fin (k₁ + 1) → ℕ) h))
          rw [hx] at hmem; exact hmem
        · simp only [attachParent, hwk, ↓reduceDIte] at hpw
          have hx0 : x = 0 := attachEmbed_injective (hpw.symm.trans attachEmbed_zero.symm)
          exact root_notMem_treeLeaves T₁.isTree 0 ((mem_treeLeaves_iff T₁.isTree).mpr (hx0 ▸ hx))
      · rcases (hdesc₂ _ w).mp hw with ⟨_, hpw⟩; by_cases hwk : w.1 < k₁ + 1
        · simp only [attachParent, hwk, ↓reduceDIte, attachEmbed] at hpw
          have h1 := (treePred T₁.isTree 0 ⟨w.1, hwk⟩).isLt
          have h2 : (treePred T₁.isTree 0 ⟨w.1, hwk⟩).1 = v.1 :=
            congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hpw
          omega
        · simp only [attachParent, hwk, ↓reduceDIte] at hpw
          have h1 : (0 : ℕ) = v.1 := congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hpw; omega
  have hnew_card : {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1}.ncard = d := by
    let e : Fin d ≃ {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1} :=
      ⟨fun i ↦ ⟨⟨k₁ + 1 + i.1, by omega⟩, by dsimp; omega⟩,
       fun j ↦ ⟨j.1.1 - (k₁ + 1), by have h1 := j.1.isLt; have h2 : k₁ + 1 ≤ j.1.1 := j.2; omega⟩,
       fun i ↦ Fin.ext (by dsimp; omega),
       fun j ↦ Subtype.ext (Fin.ext (by dsimp; have h2 : k₁ + 1 ≤ j.1.1 := j.2; omega))⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_fin]
  refine ⟨hset, ?_⟩
  rw [hset, Set.ncard_union_eq (disjoint_attachEmbed_ge k₁ d _) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ attachEmbed_injective, hnew_card]

private def attachCoeff {k₁ : ℕ} (d : ℕ) (a₁ : Fin (k₁ + 1) → ℝ) (j : Fin (k₁ + d + 1)) : ℝ :=
  if hj : j.1 < k₁ + 1 then a₁ ⟨j.1, hj⟩ else 0

private lemma attachCoeff_embed {k₁ d : ℕ} (a₁ : Fin (k₁ + 1) → ℝ) (x : Fin (k₁ + 1)) :
    attachCoeff d a₁ (attachEmbed d x) = a₁ x := by
  simp only [attachCoeff, attachEmbed, Fin.isLt, ↓reduceDIte, Fin.eta]

private lemma attachCoeff_of_ge {k₁ d : ℕ} (a₁ : Fin (k₁ + 1) → ℝ) {j : Fin (k₁ + d + 1)}
    (hj : k₁ + 1 ≤ j.1) : attachCoeff d a₁ j = 0 := by
  simp only [attachCoeff, show ¬j.1 < k₁ + 1 by omega, ↓reduceDIte]

private lemma treeFunctional_attachLeaves {p q : ℝ} (hp0 : 0 < p) {k₁ : ℕ} (hk₁ : 1 ≤ k₁)
    (d : ℕ) (T₁ : WeightedRootedTrees k₁) (a₁ : Fin (k₁ + 1) → ℝ) :
    treeFunctional p (weightedTreeDist q (attachLeaves d T₁).isTree (attachLeaves d T₁).weight)
        0 (attachLeaves d T₁).isTree (attachCoeff d a₁) =
      treeFunctional p (weightedTreeDist q T₁.isTree T₁.weight) 0 T₁.isTree a₁ := by
  let T₂ := attachLeaves d T₁
  let d₁ := weightedTreeDist q T₁.isTree T₁.weight; let d₂ := weightedTreeDist q T₂.isTree T₂.weight
  have hcompl_part : ({(0 : Fin (k₁ + d + 1))}ᶜ : Set (Fin (k₁ + d + 1))) =
      (attachEmbed d '' ({(0 : Fin (k₁ + 1))}ᶜ : Set (Fin (k₁ + 1)))) ∪
        {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1} := by
    ext j; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image,
      Set.mem_ofPred_eq]
    refine ⟨fun hj0 ↦ if hj : j.1 < k₁ + 1 then Or.inl ⟨⟨j.1, hj⟩, fun h ↦
        hj0 (Fin.ext (congrArg (Fin.val : Fin (k₁ + 1) → ℕ) h)), Fin.ext rfl⟩ else
          Or.inr (by omega),
      fun h ↦ h.elim (fun ⟨x, hx0, hx⟩ h0 ↦ hx0 (attachEmbed_injective
        ((hx.trans h0).trans attachEmbed_zero.symm))) fun hj h0 ↦
          by have h1 : j.1 = 0 := congrArg Fin.val h0; omega⟩
  have hzero_new : ∑ᶠ j ∈ {j : Fin (k₁ + d + 1) | k₁ + 1 ≤ j.1},
      |subtreeCoeff T₂.isTree 0 j (attachCoeff d a₁) * d₂ (treePred T₂.isTree 0 j) j| ^ p = 0 := by
    rw [finsum_mem_def]
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ Set.indicator_apply_eq_zero.mpr fun hj ↦ ?_
    rw [subtreeCoeff_of_mem_treeLeaves T₂.isTree ((treeLeaves_attachLeaves hk₁ d T₁).1 ▸ Or.inr hj),
      attachCoeff_of_ge a₁ hj, zero_mul, abs_zero, Real.zero_rpow hp0.ne']
  have hsub_embed : ∀ {x : Fin (k₁ + 1)}, x ≠ 0 →
      subtreeVertices T₂.isTree 0 (attachEmbed d x) =
        attachEmbed d '' subtreeVertices T₁.isTree 0 x := by
    intro x hx0; ext w; simp only [mem_subtreeVertices_iff, Set.mem_image]; constructor
    · intro hw
      have hwk : w.1 < k₁ + 1 := by
        by_contra hge
        have hadj : T₂.graph.Adj 0 w := attachLeaves_adj_leaf T₁ (by omega)
        have hup : T₂.isTree.uniquePath 0 w = SimpleGraph.Walk.cons hadj .nil :=
          (T₂.isTree.uniquePath_eq_of_isPath (by simp [hadj.ne])).symm
        rw [T₂.isTree.isAncestor_def, hup] at hw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with h0 | hw_eq
        · exact hx0 (attachEmbed_injective (h0.trans attachEmbed_zero.symm))
        · have h1 : x.1 = w.1 := congrArg (Fin.val : Fin (k₁ + d + 1) → ℕ) hw_eq; omega
      refine ⟨⟨w.1, hwk⟩, ?_, Fin.ext rfl⟩
      rw [T₂.isTree.isAncestor_def, show w = attachEmbed d ⟨w.1, hwk⟩ from Fin.ext rfl,
        ← attachEmbed_zero (k₁ := k₁) (d := d), attachLeaves_uniquePath_embed T₁ 0 ⟨w.1, hwk⟩,
        SimpleGraph.Walk.support_map, List.mem_map] at hw
      rcases hw with ⟨y, hy, hyx⟩; exact (attachEmbed_injective hyx) ▸ hy
    · rintro ⟨y, hy, rfl⟩
      rw [T₂.isTree.isAncestor_def, ← attachEmbed_zero (k₁ := k₁) (d := d),
        attachLeaves_uniquePath_embed T₁ 0 y, SimpleGraph.Walk.support_map, List.mem_map]
      exact ⟨x, hy, rfl⟩
  rw [treeFunctional_def, treeFunctional_def, treeFunctionalRpow_def, treeFunctionalRpow_def]
  congr 1
  change ∑ᶠ x ∈ ({(0 : Fin (k₁ + d + 1))}ᶜ : Set (Fin (k₁ + d + 1))),
      |subtreeCoeff T₂.isTree 0 x (attachCoeff d a₁) * d₂ (treePred T₂.isTree 0 x) x| ^ p =
    ∑ᶠ x ∈ ({(0 : Fin (k₁ + 1))}ᶜ : Set (Fin (k₁ + 1))),
      |subtreeCoeff T₁.isTree 0 x a₁ * d₁ (treePred T₁.isTree 0 x) x| ^ p
  rw [hcompl_part, finsum_mem_union (disjoint_attachEmbed_ge k₁ d _) (Set.toFinite _)
      (Set.toFinite _), hzero_new, add_zero, finsum_mem_image attachEmbed_injective.injOn]
  refine finsum_mem_congr rfl fun x hx ↦ ?_
  have hcoeff : subtreeCoeff T₂.isTree 0 (attachEmbed d x) (attachCoeff d a₁) =
      subtreeCoeff T₁.isTree 0 x a₁ := by
    rw [subtreeCoeff_def, hsub_embed (Set.mem_compl_singleton_iff.mp hx),
      finsum_mem_image attachEmbed_injective.injOn, subtreeCoeff_def]
    exact finsum_mem_congr rfl fun y _ ↦ attachCoeff_embed a₁ y
  have hpred : treePred T₂.isTree 0 (attachEmbed d x) = attachEmbed d (treePred T₁.isTree 0 x) :=
    (attachLeaves_treePred T₁ _).trans (attachParent_embed T₁ x)
  dsimp only [d₁, d₂]; rw [hcoeff, hpred, weightedTreeDist_attachLeaves_embed T₁]

private lemma attachLeaves_deltaSum_sub_eq {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (d : ℕ) (T₁ : WeightedRootedTrees k₁) (a₁ : Fin (k₁ + 1) → ℝ) :
    ‖deltaSum p (subDist (weightedTreeDist q (attachLeaves d T₁).isTree (attachLeaves d T₁).weight)
        (insert 0 (treeLeaves (attachLeaves d T₁).isTree 0)))
        ⟨0, Set.mem_insert _ _⟩ (fun u ↦ attachCoeff d a₁ u.1)‖ =
      ‖deltaSum p (subDist (weightedTreeDist q T₁.isTree T₁.weight)
        (insert 0 (treeLeaves T₁.isTree 0)))
        ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a₁ u.1)‖ := by
  let T₂ := attachLeaves d T₁
  let N₁ : Set (Fin (k₁ + 1)) := insert 0 (treeLeaves T₁.isTree 0)
  let N₂ : Set (Fin (k₁ + d + 1)) := insert 0 (treeLeaves T₂.isTree 0)
  have hq0 : 0 < q := hp0.trans_le hpq
  have hleaves₂ := (treeLeaves_attachLeaves hk₁ d T₁).1
  exact norm_deltaSum_eq_of_oneLipschitz_retract
    (((T₁.isPMetric hq0 hq1).mono hp0 hpq).restrict N₁)
    (((T₂.isPMetric hq0 hq1).mono hp0 hpq).restrict N₂)
    (fun u ↦ ⟨attachEmbed d u.1, u.2.elim (fun h ↦ h ▸ attachEmbed_zero ▸ Set.mem_insert _ _)
      fun h ↦ Set.mem_insert_of_mem _ (hleaves₂ ▸ Or.inl ⟨u.1, h, rfl⟩)⟩)
    (fun v ↦ ⟨attachRetract k₁ d v.1, by
      rcases v.2 with hv0 | hv
      · rw [hv0, attachRetract_zero]; exact Set.mem_insert _ _
      · rcases hleaves₂ ▸ hv with ⟨x, hx, hxv⟩ | hv_ge
        · rw [← hxv, attachRetract_embed]; exact Set.mem_insert_of_mem _ hx
        · dsimp only [Set.mem_ofPred_eq] at hv_ge
          simp only [attachRetract, show ¬v.1.1 < k₁ + 1 by omega, ↓reduceDIte]
          exact Set.mem_insert _ _⟩)
    (Subtype.ext attachEmbed_zero) (Subtype.ext (attachRetract_zero k₁ d))
    (fun x y ↦ (weightedTreeDist_attachLeaves_embed (q := q) T₁ x.1 y.1).le)
    (fun x y ↦ weightedTreeDist_attachLeaves_retract hq0 T₁ x.1 y.1)
    (fun _ _ h ↦ Subtype.ext (attachEmbed_injective (congrArg Subtype.val h)))
    (fun x ↦ Subtype.ext (attachRetract_embed x.1))
    (fun u ↦ a₁ u.1) (fun u ↦ attachCoeff d a₁ u.1) (fun x ↦ attachCoeff_embed a₁ x.1)
    fun v hv ↦ by
      by_cases hvk : v.1.1 < k₁ + 1
      · exfalso; rcases v.2 with hv0 | hv_leaf
        · exact hv ⟨⟨0, Set.mem_insert _ _⟩, Subtype.ext (attachEmbed_zero.trans hv0.symm)⟩
        · rcases hleaves₂ ▸ hv_leaf with ⟨x, hx, hx_eq⟩ | hv_ge
          · exact hv ⟨⟨x, Set.mem_insert_of_mem _ hx⟩, Subtype.ext hx_eq⟩
          · dsimp only [Set.mem_ofPred_eq] at hv_ge; omega
      · exact attachCoeff_of_ge a₁ (by omega)

end PendantAttachment

/-! ### 3. Exact-Leaf Weighted Tree Characterization (`thm:reductionExamples`) -/

section ExactTreeCharacterization

private lemma starWeightedTree_ratio_eq_one {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ a : Fin (n + 1) → ℝ,
      (∀ x ∉ treeLeaves (starWeightedTree n).isTree 0, a x = 0) ∧
      0 < treeFunctional p (weightedTreeDist q (starWeightedTree n).isTree
        (starWeightedTree n).weight) 0 (starWeightedTree n).isTree a ∧
      ‖deltaSum p (subDist (weightedTreeDist q (starWeightedTree n).isTree
          (starWeightedTree n).weight) (insert 0 (treeLeaves (starWeightedTree n).isTree 0)))
          ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
        treeFunctional p (weightedTreeDist q (starWeightedTree n).isTree
          (starWeightedTree n).weight) 0 (starWeightedTree n).isTree a = 1 := by
  let T := starWeightedTree n; let d := weightedTreeDist q T.isTree T.weight
  let N : Set (Fin (n + 1)) := insert 0 (treeLeaves T.isTree 0)
  let x₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hx₁0 : x₁ ≠ 0 := by simp [x₁, Fin.ext_iff]
  have hleaves := treeLeaves_starWeightedTree (k := n) (by omega)
  have hx₁_mem : x₁ ∈ treeLeaves T.isTree 0 := hleaves ▸ hx₁0
  let a : Fin (n + 1) → ℝ := fun x ↦ if x = x₁ then 1 else 0
  have hq0 : 0 < q := hp0.trans_le hpq
  have hdx₁ : d 0 x₁ = 1 := weightedTreeDist_adj hq0.ne' T.isTree
    ((starRootedTree_adj _ _ _ _).mpr ⟨hx₁0.symm, Or.inr rfl⟩) zero_le_one
  have hfunc : treeFunctional p d 0 T.isTree a = 1 := by
    rw [treeFunctional_def, treeFunctionalRpow_eq_sum_erase, Finset.sum_eq_single x₁]
    · have hpred : treePred T.isTree 0 x₁ = 0 := by
        rw [treePred_def]; exact starRootedTree_treeParent (Fin (n + 1)) 0 x₁
      rw [subtreeCoeff_of_mem_treeLeaves T.isTree hx₁_mem, hpred, hdx₁]; simp [a]
    · intro x hx hne
      rw [subtreeCoeff_of_mem_treeLeaves T.isTree (hleaves ▸ (Finset.mem_erase.mp hx).1)]
      simp [a, hne, Real.zero_rpow hp0.ne']
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hx₁0, Finset.mem_univ _⟩) h
  have hnorm : ‖deltaSum p (subDist d N) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ = 1 := by
    let _ : Fintype N := (Set.toFinite N).fintype
    let u₁ : N := ⟨x₁, Set.mem_insert_of_mem _ hx₁_mem⟩
    have hds : deltaSum p (subDist d N) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1) =
        (NormedSpace.LipschitzFreeP.delta u₁ :
          NormedSpace.LipschitzFreeP p (subDist d N) ⟨0, Set.mem_insert _ _⟩) := by
      rw [deltaSum_eq_sum_univ, Finset.sum_eq_single u₁]
      · simp [a, u₁]
      · intro u _ hne; simp [a, show u.1 ≠ x₁ from fun h ↦ hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ u₁) h
    rw [hds, NormedSpace.LipschitzFreeP.norm_delta (((T.isPMetric hq0 hq1).mono hp0 hpq).restrict N)
      u₁]
    dsimp only [d, u₁]
    rw [weightedTreeDist_symm q T.isTree T.weight x₁ 0]; exact hdx₁
  exact ⟨a, fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx₁_mem) hx,
    hfunc ▸ zero_lt_one, by rw [hnorm, hfunc, div_one]⟩

private lemma ratio_le_amenConst_weightedTree {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {k : ℕ} (T : WeightedRootedTrees k) {a : Fin (k + 1) → ℝ}
    (ha : ∀ x ∉ treeLeaves T.isTree 0, a x = 0)
    (hTa : 0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a) :
    ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight) (insert 0 (treeLeaves T.isTree 0)))
        ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
      treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ≤
        amenConst p (weightedTreeDist q T.isTree T.weight)
          (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) := by
  have hdp := (T.isPMetric (hp0.trans_le hpq) hq1).mono hp0 hpq
  exact (div_le_iff₀ hTa).mpr <| (norm_deltaSum_le_amenConst_mul hdp (Set.mem_insert _ _)
      (exists_isPAmenableWith_of_finite hdp _)
      (fun x hx ↦ ha x fun h ↦ hx (Set.mem_insert_of_mem _ h)) (Set.toFinite _)).trans
    (mul_le_mul_of_nonneg_left (norm_le_treeFunctional hdp T.isTree a) (amenConst_nonneg p _ _))

private lemma amenConst_weightedTree_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n k : ℕ} (T : WeightedRootedTrees k)
    (hTn : (treeLeaves T.isTree (0 : Fin (k + 1))).ncard ≤ n) :
    amenConst p (weightedTreeDist q T.isTree T.weight)
      (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0)) ≤ absAmenBounded p q n k := by
  have hNs : (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0) \ {0}).ncard ≤ n :=
    (Set.ncard_le_ncard
      (show insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0) \ {0} ⊆ treeLeaves T.isTree 0 from
        fun _ hx ↦ hx.1.resolve_left hx.2) (Set.toFinite _)).trans hTn
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded hp0 hpq n k) ⟨Fin (k + 1), inferInstance,
    weightedTreeDist q T.isTree T.weight, insert 0 (treeLeaves T.isTree 0), 0,
    T.isPMetric (hp0.trans_le hpq) hq1, Set.mem_insert _ _, by rwa [Nat.card_coe_set_eq],
    by rw [Nat.card_coe_set_eq, fin_compl_zero_ncard], rfl⟩

private noncomputable def exactTreeSet (p q : ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ k : ℕ, n ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ T : WeightedRootedTrees k,
    (treeLeaves T.isTree (0 : Fin (k + 1))).ncard = n ∧
      r = amenConst p (weightedTreeDist q T.isTree T.weight)
        (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))}

private noncomputable def exactRatioSet (p q : ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ k : ℕ, n ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ (T : WeightedRootedTrees k)
    (a : Fin (k + 1) → ℝ), (treeLeaves T.isTree (0 : Fin (k + 1))).ncard = n ∧
      (∀ x ∉ treeLeaves T.isTree 0, a x = 0) ∧
      0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ∧
      r = ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight)
        (insert 0 (treeLeaves T.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
          treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a}

private lemma one_mem_exactRatioSet {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) : (1 : ℝ) ∈ exactRatioSet p q n := by
  obtain ⟨a, ha, hTa, hrat⟩ := starWeightedTree_ratio_eq_one hp0 hpq hq1 hn2
  exact ⟨n, le_rfl, by omega, starWeightedTree n, a,
    by rw [treeLeaves_starWeightedTree (by omega), fin_compl_zero_ncard], ha, hTa, hrat.symm⟩

private lemma exactTreeSet_le_absAmen {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {r : ℝ} (hr : r ∈ exactTreeSet p q n) : r ≤ absAmen p q n := by
  rcases hr with ⟨k, _, _, T, hTn, rfl⟩
  exact (amenConst_weightedTree_le_absAmenBounded hp0 hpq hq1 T hTn.le).trans
    (absAmenBounded_le_absAmen hp0 hpq hq1 n k)

private lemma exactRatioSet_le_absAmen {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {r : ℝ} (hr : r ∈ exactRatioSet p q n) : r ≤ absAmen p q n := by
  rcases hr with ⟨k, hk_lb, hk_ub, T, a, hTn, ha, hTa, rfl⟩
  exact (ratio_le_amenConst_weightedTree hp0 hpq hq1 T ha hTa).trans
    (exactTreeSet_le_absAmen hp0 hpq hq1 ⟨k, hk_lb, hk_ub, T, hTn, rfl⟩)

private lemma bddAbove_exactTreeSet {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : BddAbove (exactTreeSet p q n) :=
  ⟨absAmen p q n, fun _ hr ↦ exactTreeSet_le_absAmen hp0 hpq hq1 hr⟩

private lemma bddAbove_exactRatioSet {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : BddAbove (exactRatioSet p q n) :=
  ⟨absAmen p q n, fun _ hr ↦ exactRatioSet_le_absAmen hp0 hpq hq1 hr⟩

private lemma sSup_exactRatioSet_mono {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {m n : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    sSup (exactRatioSet p q m) ≤ sSup (exactRatioSet p q n) := by
  have h1n : (1 : ℝ) ≤ sSup (exactRatioSet p q n) :=
    le_csSup (bddAbove_exactRatioSet hp0 hpq hq1 n) (one_mem_exactRatioSet hp0 hpq hq1 (by omega))
  refine Real.sSup_le ?_ (by linarith)
  rintro r ⟨k₁, hmk₁, hk₁_ub, T₁, a₁, hleaf₁, ha₁, hTa₁, rfl⟩
  let d := n - m; let T₂ := attachLeaves d T₁; let a₂ := attachCoeff d a₁
  have hleaf₂ := treeLeaves_attachLeaves (by omega : 1 ≤ k₁) d T₁
  have ha₂ : ∀ j ∉ treeLeaves T₂.isTree 0, a₂ j = 0 := fun j hj ↦ by
    by_cases hjk : j.1 < k₁ + 1
    · exact (ha₁ ⟨j.1, hjk⟩ fun h ↦ hj (hleaf₂.1 ▸ Or.inl ⟨⟨j.1, hjk⟩, h, Fin.ext rfl⟩)).symm ▸
        attachCoeff_embed a₁ ⟨j.1, hjk⟩
    · exact attachCoeff_of_ge a₁ (by omega)
  have hfunc := treeFunctional_attachLeaves (q := q) hp0 (by omega : 1 ≤ k₁) d T₁ a₁
  have hds := attachLeaves_deltaSum_sub_eq hp0 hpq hq1 (by omega : 1 ≤ k₁) d T₁ a₁
  exact le_csSup (bddAbove_exactRatioSet hp0 hpq hq1 n) ⟨k₁ + d, by omega, by omega, T₂, a₂,
    by rw [hleaf₂.2, hleaf₁]; omega, ha₂, hfunc.symm ▸ hTa₁, by rw [hds, hfunc]⟩

private lemma absAmen_le_sSup_exactRatioSet {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) : ∀ n : ℕ, 2 ≤ n → absAmen p q n ≤ sSup (exactRatioSet p q n) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2
    have h1_le : (1 : ℝ) ≤ sSup (exactRatioSet p q n) :=
      le_csSup (bddAbove_exactRatioSet hp0 hpq hq1 n) (one_mem_exactRatioSet hp0 hpq hq1 hn2)
    have hm_bound : ∀ {M : Type} [Finite M] {d : M → M → ℝ} {N : Set M} {o : M},
        Metric.IsPMetric q d → o ∈ N → (N \ {o}).ncard < n →
        amenConst p d N ≤ sSup (exactRatioSet p q n) := by
      intro M _ d N o hdq ho hm_lt
      let m := (N \ {o}).ncard
      rcases lt_or_ge m 2 with hm1 | hm2
      · have hN2 : N.ncard ≤ 2 := by
          have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
          dsimp only [m] at hm1; omega
        exact (amenConst_le_of_isPAmenableWith
          (isPAmenableWith_of_ncard_le_two (hdq.mono hp0 hpq) (Set.toFinite N) hN2)).trans h1_le
      · have hm_le : amenConst p d N ≤ absAmenBounded p q m (Nat.card ↥({o}ᶜ : Set M)) := by
          rw [absAmenBounded_def]
          exact le_csSup (bddAbove_absAmenBounded hp0 hpq m _) ⟨M, inferInstance, d, N, o, hdq,
            ho, by rw [Nat.card_coe_set_eq], le_rfl, rfl⟩
        exact hm_le.trans ((absAmenBounded_le_absAmen hp0 hpq hq1 m _).trans
          ((ih m hm_lt hm2).trans (sSup_exactRatioSet_mono hp0 hpq hq1 hm2 hm_lt.le)))
    have hk_le : ∀ k : ℕ, n ≤ k → k ≤ 2 * n - 1 →
        absAmenBounded p q n k ≤ sSup (exactRatioSet p q n) := by
      intro k; induction k with
      | zero => intro hnk; omega
      | succ k ihk =>
        intro hnk hk_ub
        rcases eq_or_lt_of_le hnk with hkn_eq | hlt
        · rw [absAmenBounded_def]; refine Real.sSup_le ?_ (by linarith)
          rintro r ⟨M, _, d, N, o, hdq, ho, _, hMn, rfl⟩
          by_cases hNu : N = Set.univ
          · subst hNu; exact (amenConst_univ_le_one (hdq.mono hp0 hpq)).trans h1_le
          · obtain ⟨z, hzN⟩ : ∃ z : M, z ∉ N := by
              by_contra h; push Not at h; exact hNu (Set.eq_univ_iff_forall.mpr h)
            have hzo : z ≠ o := fun h ↦ hzN (h ▸ ho)
            have hlt_nc : (N \ {o}).ncard < ({o}ᶜ : Set M).ncard := Set.ncard_lt_ncard
              ⟨fun _ h ↦ h.2, fun hsub ↦ hzN (hsub hzo).1⟩ (Set.toFinite _)
            rw [Nat.card_coe_set_eq] at hMn
            exact hm_bound hdq ho (hlt_nc.trans_le (by omega))
        · rw [absAmenBounded_eq_sup_weightedTrees_ratio hp0 hpq hq1 hn2 (by omega : n < k + 1)]
          refine Real.sSup_le ?_ (by linarith)
          rintro r (rfl | ⟨T, a, hTn, ha, hTa, rfl⟩)
          · exact ihk (by omega) (by omega)
          · rcases eq_or_lt_of_le hTn with hm_eq | hm_lt
            · exact le_csSup (bddAbove_exactRatioSet hp0 hpq hq1 n)
                ⟨k + 1, by omega, hk_ub, T, a, hm_eq, ha, hTa, rfl⟩
            · have hlt_sdiff : (insert (0 : Fin (k + 2)) (treeLeaves T.isTree 0) \ {0}).ncard < n :=
                (Set.ncard_le_ncard (show insert (0 : Fin (k + 2)) (treeLeaves T.isTree 0) \ {0} ⊆
                  treeLeaves T.isTree 0 from fun _ hx ↦ hx.1.resolve_left hx.2)
                  (Set.toFinite _)).trans_lt hm_lt
              exact (ratio_le_amenConst_weightedTree hp0 hpq hq1 T ha hTa).trans
                (hm_bound (T.isPMetric (hp0.trans_le hpq) hq1) (Set.mem_insert _ _) hlt_sdiff)
    rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2]
    exact hk_le (2 * n - 1) (by omega) le_rfl

/-- Exact-leaf weighted tree characterization of `absAmen p q n` (`thm:reductionExamples`,
"In particular"). -/
theorem absAmen_eq_sup_weightedTrees_exact {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n : ℕ} (hn2 : 2 ≤ n) :
    absAmen p q n =
      sSup {r : ℝ | ∃ k : ℕ, n ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ T : WeightedRootedTrees k,
        (treeLeaves T.isTree (0 : Fin (k + 1))).ncard = n ∧
          r = amenConst p (weightedTreeDist q T.isTree T.weight)
            (insert (0 : Fin (k + 1)) (treeLeaves T.isTree 0))} := by
  have hbdd := bddAbove_exactTreeSet hp0 hpq hq1 n
  have h1 : sSup (exactRatioSet p q n) ≤ sSup (exactTreeSet p q n) :=
    csSup_le ⟨1, one_mem_exactRatioSet hp0 hpq hq1 hn2⟩ fun _ ⟨k, h1, h2, T, a, hTn, ha, hTa, h⟩ ↦
      h ▸ (ratio_le_amenConst_weightedTree hp0 hpq hq1 T ha hTa).trans
        (le_csSup hbdd ⟨k, h1, h2, T, hTn, rfl⟩)
  exact le_antisymm ((absAmen_le_sSup_exactRatioSet hp0 hpq hq1 n hn2).trans h1)
    (Real.sSup_le (fun _ hr ↦ exactTreeSet_le_absAmen hp0 hpq hq1 hr) (absAmen_nonneg p q n))

/-- Ratio supremum characterization of `absAmen p q n` over exact-leaf weighted trees
(`thm:reductionExamples`, "In particular"). -/
theorem absAmen_eq_sup_weightedTrees_exact_ratio {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n : ℕ} (hn2 : 2 ≤ n) :
    absAmen p q n =
      sSup {r : ℝ | ∃ k : ℕ, n ≤ k ∧ k ≤ 2 * n - 1 ∧ ∃ (T : WeightedRootedTrees k)
        (a : Fin (k + 1) → ℝ), (treeLeaves T.isTree (0 : Fin (k + 1))).ncard = n ∧
          (∀ x ∉ treeLeaves T.isTree 0, a x = 0) ∧
          0 < treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a ∧
          r = ‖deltaSum p (subDist (weightedTreeDist q T.isTree T.weight)
            (insert 0 (treeLeaves T.isTree 0))) ⟨0, Set.mem_insert _ _⟩ (fun u ↦ a u.1)‖ /
              treeFunctional p (weightedTreeDist q T.isTree T.weight) 0 T.isTree a} :=
  le_antisymm (absAmen_le_sSup_exactRatioSet hp0 hpq hq1 n hn2)
    (Real.sSup_le (fun _ hr ↦ exactRatioSet_le_absAmen hp0 hpq hq1 hr) (absAmen_nonneg p q n))

end ExactTreeCharacterization

end Papers.arxiv_2311_02920
