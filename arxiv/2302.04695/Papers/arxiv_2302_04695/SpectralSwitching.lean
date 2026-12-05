/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Preliminaries

/-!
# Spectral Switching Claims and Barrier Partition Structure

This module formalizes the structural part of Section 3 of Wang, Hou, and Ma (arXiv:2302.04695):
- `isoComponentCount` (`|I_G(A)|`) and `barrierClassCount` (number of neighborhood equivalence
  classes in `B`);
- **Claim 1** (`\label{2.1}`, `claim1_same_neighbor_of_optimal`): in an optimal spectral-extremal
  partition, every two non-adjacent vertices of `B` have the same neighborhood;
- **Claim 2** (`\label{2.2}`, `claim2_at_most_one_non_singleton_of_optimal`): at most one odd
  component of `G - B` has size other than `1`;
- `exists_optimal_spectral_partition`: existence of a `{K_{k+1}, M_{s+1}}`-free graph attaining
  `spexCliqueMatching n k s` together with an odd-component partition satisfying Claims 1 and 2;
- `exists_barrierClasses_of_claim1`: decomposition of `B` into `ℓ ≤ k` complete multipartite
  neighborhood classes.
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix

section Counts

/-- Number of isolated-vertex components `|I_G(A)| = #{i : |A_i| = 1}`. -/
def isoComponentCount {V : Type*} (m : ℕ) (A : Fin m → Finset V) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (A i).card = 1).card

theorem isoComponentCount_def {V : Type*} (m : ℕ) (A : Fin m → Finset V) :
    isoComponentCount m A = (Finset.univ.filter fun i : Fin m ↦ (A i).card = 1).card := by
  rfl

/-- Number of neighborhood equivalence classes inside `B`. -/
def barrierClassCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) : ℕ :=
  (B.image fun v ↦ G.neighborFinset v).card

theorem barrierClassCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    barrierClassCount G B = (B.image fun v ↦ G.neighborFinset v).card := by
  rfl

private lemma barrierClassCount_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) (B : Finset V) :
    @barrierClassCount V _ _ G d₁ B = @barrierClassCount V _ _ G d₂ B := by
  rw [Subsingleton.elim d₁ d₂]

private lemma isoComponentCount_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (hP : OddComponentPartition G B A) :
    isoComponentCount m A ≤ Fintype.card V := by
  have hm_le : m ≤ Fintype.card V := calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (A i).card := Finset.sum_le_sum fun i _ ↦ hP.card_pos i
    _ ≤ B.card + ∑ i : Fin m, (A i).card := Nat.le_add_left _ _
    _ = Fintype.card V := hP.card_add_sum_card
  exact le_trans (Finset.card_filter_le _ _) (by simpa using hm_le)

private lemma barrierClassCount_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    barrierClassCount G B ≤ Fintype.card V :=
  le_trans Finset.card_image_le (Finset.card_le_univ B)

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hxy : x = y := Subtype.ext (by
    have hx := x.2; have hy := y.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact hx.trans hy.symm)
  subst hxy
  exact Reachable.refl x

private lemma cliqueFree_setSwitch_singleton {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hcf : G.CliqueFree (k + 1))
    (S : Finset V) (v₁ : V) : (setSwitch G S {v₁}).CliqueFree (k + 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine cliqueFree_setSwitch_of_uniform_neighbor hcf ⟨v₁, Finset.mem_singleton_self v₁⟩ ?_ ?_
  · intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  · intro v hv
    rw [Finset.mem_singleton.mp hv, setNeighbor_singleton]

private lemma exists_adj_of_connected_two_le {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hcard : 2 ≤ S.card)
    {v : V} (hv : v ∈ S) : ∃ z ∈ S, G.Adj v z := by
  classical
  obtain ⟨w, hw, hne⟩ : ∃ w ∈ S, w ≠ v := Finset.exists_mem_ne (by omega) v
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj _ => exact ⟨z.1, z.2, hadj⟩

end Counts

section SwitchingSteps

private lemma spectral_switch_classes_step {n k s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) {B : Finset (Fin n)} {m : ℕ}
    {A : Fin m → Finset (Fin n)} (hP : OddComponentPartition G B A)
    (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s) {u₀ w₀ : Fin n} (hu₀ : u₀ ∈ B)
    (hw₀ : w₀ ∈ B) (hne : G.neighborFinset u₀ ≠ G.neighborFinset w₀)
    (hnoadj : ¬ G.Adj u₀ w₀) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      IsForbiddenFree G' k s ∧ OddComponentPartition G' B A ∧
        G.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
        barrierClassCount G' B < barrierClassCount G B := by
  let U := B.filter fun u ↦ G.neighborFinset u = G.neighborFinset u₀
  let W := B.filter fun w ↦ G.neighborFinset w = G.neighborFinset w₀
  have hclass_ind : ∀ c₀ : Fin n, G.IsIndepSet
      ((B.filter fun x ↦ G.neighborFinset x = G.neighborFinset c₀) : Set (Fin n)) :=
    fun c₀ x hx y hy _ hadj ↦ by
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hmem : y ∈ G.neighborFinset x := by rw [mem_neighborFinset]; exact hadj
      rw [hx', ← hy', mem_neighborFinset] at hmem
      exact G.loopless.irrefl y hmem
  have hclass_unif : ∀ c₀ : Fin n,
      ∀ x ∈ B.filter fun u ↦ G.neighborFinset u = G.neighborFinset c₀,
      G.neighborFinset x =
        setNeighbor G (B.filter fun u ↦ G.neighborFinset u = G.neighborFinset c₀) :=
    fun c₀ x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      ext z
      simp only [mem_setNeighbor, mem_neighborFinset]
      refine ⟨fun hxz ↦ ⟨x, hx, hxz⟩, ?_⟩
      rintro ⟨y, hy, hyz⟩
      have hy' := (Finset.mem_filter.mp hy).2
      rw [← mem_neighborFinset, hy', ← hx', mem_neighborFinset] at hyz
      exact hyz
  have hU_ind := hclass_ind u₀
  have hW_ind := hclass_ind w₀
  have hU_unif := hclass_unif u₀
  have hW_unif := hclass_unif w₀
  have hu₀U : u₀ ∈ U := Finset.mem_filter.mpr ⟨hu₀, rfl⟩
  have hw₀W : w₀ ∈ W := Finset.mem_filter.mpr ⟨hw₀, rfl⟩
  have hUW_no : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w := fun u hu w hw hadj ↦ by
    have hu' := (Finset.mem_filter.mp hu).2
    have hw' := (Finset.mem_filter.mp hw).2
    have h1 : w ∈ G.neighborFinset u₀ := by rw [← hu', mem_neighborFinset]; exact hadj
    rw [mem_neighborFinset] at h1
    have h2 : u₀ ∈ G.neighborFinset w₀ := by rw [← hw', mem_neighborFinset]; exact h1.symm
    rw [mem_neighborFinset] at h2
    exact hnoadj h2.symm
  have hdir :
      ∀ {c₀ c₁ : Fin n} (hc₀ : c₀ ∈ B) (hc₁ : c₁ ∈ B)
        (hcne : G.neighborFinset c₀ ≠ G.neighborFinset c₁),
      let S := B.filter fun u ↦ G.neighborFinset u = G.neighborFinset c₀
      let T := B.filter fun w ↦ G.neighborFinset w = G.neighborFinset c₁
      G.IsIndepSet (T : Set (Fin n)) →
      (∀ w ∈ T, G.neighborFinset w = setNeighbor G T) →
      G.adjSpectralRadius ≤ (setSwitch G S T).adjSpectralRadius →
      ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
        IsForbiddenFree G' k s ∧ OddComponentPartition G' B A ∧
          G.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
          barrierClassCount G' B < barrierClassCount G B := by
    intro c₀ c₁ hc₀ hc₁ hcne S T hT_ind hT_unif hspec
    let G' := setSwitch G S T
    have hc₁T : c₁ ∈ T := Finset.mem_filter.mpr ⟨hc₁, rfl⟩
    have hcf' : G'.CliqueFree (k + 1) := cliqueFree_setSwitch_of_uniform_neighbor
      (isForbiddenFree_iff.mp hG).1 ⟨c₁, hc₁T⟩ hT_ind hT_unif
    have hP' : OddComponentPartition G' B A := by
      have hnotS : ∀ i, ∀ v ∈ A i, v ∉ S := fun i v hv hvS ↦
        Finset.disjoint_left.mp (hP.disjoint_B i) (Finset.mem_filter.mp hvS).1 hv
      refine ⟨hP.disjoint_B, hP.pairwise_disjoint, hP.cover, ?_, ?_, hP.odd_card⟩
      · intro i
        rw [show G'.induce (A i : Set (Fin n)) = G.induce (A i : Set (Fin n)) by
          ext ⟨x, hx⟩ ⟨y, hy⟩
          simp only [comap_adj, Function.Embedding.coe_subtype, G', setSwitch_adj,
            hnotS i x hx, hnotS i y hy, and_self, ↓reduceIte]]
        exact hP.connected i
      · intro i j hij u hu v hv
        simp only [G', setSwitch_adj, hnotS i u hu, hnotS j v hv, and_self, ↓reduceIte]
        exact hP.no_cross_adj hij hu hv
    have hfree' : IsForbiddenFree G' k s :=
      isForbiddenFree_iff.mpr ⟨hcf', isMatchingFree_succ_of_oddComponentPartition hP' hsum⟩
    have hclass : barrierClassCount G' B < barrierClassCount G B := by
      classical
      let φ : Finset (Fin n) → Finset (Fin n) :=
        fun X ↦ (X \ S) ∪ (if c₁ ∈ X then S else ∅)
      have hφ_eq : ∀ x ∈ B \ S, G'.neighborFinset x = φ (G.neighborFinset x) := fun x hx ↦ by
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        ext y
        simp only [mem_neighborFinset, G', setSwitch_adj, hxS, false_and, ↓reduceIte,
          Finset.mem_union, Finset.mem_sdiff, φ]
        by_cases hyS : y ∈ S
        · simp only [hyS, ↓reduceIte, not_true_eq_false, and_false, false_or]
          refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun h ↦ ?_⟩
          · have hxc₁ : G.Adj c₁ x := by
              rw [← mem_neighborFinset, ← (Finset.mem_filter.mp hw).2, mem_neighborFinset]
              exact hwy
            simp only [hxc₁.symm, ↓reduceIte, hyS]
          · split_ifs at h with hc₁x
            · exact ⟨c₁, hc₁T, hc₁x.symm⟩
            · exact (Finset.notMem_empty _ h).elim
        · simp only [hyS, ↓reduceIte, not_false_eq_true, and_true]
          refine ⟨Or.inl, fun h ↦ ?_⟩
          rcases h with h | h
          · exact h
          · split_ifs at h <;> [exact (hyS h).elim; exact (Finset.notMem_empty _ h).elim]
      have hc₁_notS : c₁ ∉ S := fun h ↦ hcne ((Finset.mem_filter.mp h).2.symm)
      have hS_eq : ∀ x ∈ S, G'.neighborFinset x = G'.neighborFinset c₁ := fun x hxS ↦ by
        ext y
        simp only [mem_neighborFinset, G', setSwitch_adj, hxS, hc₁_notS, false_and, ↓reduceIte]
        by_cases hyS : y ∈ S
        · simp only [hyS, and_self, ↓reduceIte, false_iff]
          rintro ⟨w, hw, hwc₁⟩
          have hm : c₁ ∈ G.neighborFinset c₁ := by
            rw [← (Finset.mem_filter.mp hw).2, mem_neighborFinset]
            exact hwc₁
          rw [mem_neighborFinset] at hm
          exact G.loopless.irrefl c₁ hm
        · simp only [hyS, and_false, ↓reduceIte]
          refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun h ↦ ⟨c₁, hc₁T, h⟩⟩
          rw [← mem_neighborFinset, (Finset.mem_filter.mp hw).2, mem_neighborFinset] at hwy
          exact hwy
      have himg_sub : B.image (fun v ↦ G'.neighborFinset v) ⊆
          ((B \ S).image (fun v ↦ G.neighborFinset v)).image φ := fun X hX ↦ by
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hX
        by_cases hxS : x ∈ S
        · have hm : c₁ ∈ B \ S := Finset.mem_sdiff.mpr ⟨hc₁, hc₁_notS⟩
          rw [hS_eq x hxS, hφ_eq c₁ hm]
          exact Finset.mem_image_of_mem φ (Finset.mem_image_of_mem _ hm)
        · have hm : x ∈ B \ S := Finset.mem_sdiff.mpr ⟨hxB, hxS⟩
          rw [hφ_eq x hm]
          exact Finset.mem_image_of_mem φ (Finset.mem_image_of_mem _ hm)
      have hnotmem : G.neighborFinset c₀ ∉ (B \ S).image (fun v ↦ G.neighborFinset v) := by
        intro hmem
        obtain ⟨x, hxBS, hxeq⟩ := Finset.mem_image.mp hmem
        rw [Finset.mem_sdiff] at hxBS
        exact hxBS.2 (Finset.mem_filter.mpr ⟨hxBS.1, hxeq⟩)
      rw [barrierClassCount_def, barrierClassCount_def]
      exact lt_of_le_of_lt ((Finset.card_le_card himg_sub).trans Finset.card_image_le)
        (Finset.card_lt_card ⟨Finset.image_subset_image Finset.sdiff_subset,
          fun hsub ↦ hnotmem (hsub (Finset.mem_image_of_mem _ hc₀))⟩)
    exact ⟨G', inferInstance, hfree', hP', hspec,
      (barrierClassCount_congr G' inferInstance _ B) ▸ hclass⟩
  rcases setSwitch_adjSpectralRadius_ge_or hU_ind hW_ind hU_unif hW_unif hUW_no with h1 | h2
  · exact hdir hu₀ hw₀ hne hW_ind hW_unif h1
  · exact hdir hw₀ hu₀ hne.symm hU_ind hU_unif h2

private lemma spectral_switch_all_singletons_step {n k s : ℕ} (hsn : s ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsForbiddenFree G k s)
    {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    {x : Fin n → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {i₁ j₁ : Fin m} {v₁ : Fin n} (hv₁ : v₁ ∈ A i₁) (ha₁ : (A i₁).card = 1)
    (hj₁ : 3 ≤ (A j₁).card)
    (hmax : ∀ u ∈ Finset.univ.biUnion A,
      ∑ z ∈ G.neighborFinset u, x z ≤ ∑ z ∈ G.neighborFinset v₁, x z) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj)
      (B' : Finset (Fin n)) (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s ∧ OddComponentPartition G' B' A' ∧
        B'.card + ∑ j, ((A' j).card - 1) / 2 = s ∧
        G.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
        isoComponentCount m A < isoComponentCount m' A' := by
  let Aall := Finset.univ.biUnion A
  let S := Aall \ {v₁}
  let G' := setSwitch G S {v₁}
  have hi₁_eq : A i₁ = {v₁} := Finset.card_eq_one.mp ha₁ |>.elim fun y hy ↦ by
    have hvy : v₁ = y := Finset.mem_singleton.mp (hy ▸ hv₁)
    rw [hy, hvy]
  have hno : ∀ u ∈ S, ¬ G.Adj v₁ u := fun u hu ↦ by
    obtain ⟨j, -, huj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
    have hji : j ≠ i₁ := by
      rintro rfl
      rw [hi₁_eq] at huj
      exact (Finset.mem_sdiff.mp hu).2 huj
    exact hP.no_cross_adj hji.symm hv₁ huj
  have hspec : G.adjSpectralRadius ≤ G'.adjSpectralRadius :=
    dotProduct_adjMatrix_setSwitch_subset_ge hx_nn hx_ne hx_eig hno fun u hu ↦
      hmax u (Finset.mem_sdiff.mp hu).1
  have hcf' : G'.CliqueFree (k + 1) :=
    cliqueFree_setSwitch_singleton (isForbiddenFree_iff.mp hG).1 S v₁
  have hdisj_BA : Disjoint B Aall :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ hP.disjoint_B i
  have hunion_univ : B ∪ Aall = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Aall, Finset.mem_biUnion, true_and]
    exact hP.cover v
  have hAall_card : Aall.card = ∑ i : Fin m, (A i).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hP.pairwise_disjoint hij
  have hcard_total : B.card + Aall.card = n := by
    rw [hAall_card]
    simpa [Fintype.card_fin] using hP.card_add_sum_card
  let d : ℕ := s - B.card
  have hd_eq : d = ∑ i : Fin m, ((A i).card - 1) / 2 := by omega
  have hd_le : d ≤ Aall.card := by omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hd_le
  let B' := B ∪ D
  let A'_rem := Aall \ D
  classical
  let f : Fin A'_rem.card ≃ A'_rem := (Fintype.equivFinOfCardEq (Fintype.card_coe A'_rem)).symm
  let A' : Fin A'_rem.card → Finset (Fin n) := fun j ↦ {(f j).1}
  have heq_v1 : ∀ {y : Fin n}, y ∈ Aall → y ∉ S → y = v₁ := fun hy hS ↦
    by_contra fun hne' ↦ hS (Finset.mem_sdiff.mpr ⟨hy, Finset.mem_singleton.not.mpr hne'⟩)
  have hP' : OddComponentPartition G' B' A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun j ↦ by simp [A']⟩
    · intro j
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      have hj := Finset.mem_sdiff.mp (f j).2
      exact not_or.mpr ⟨Finset.disjoint_left.mp hdisj_BA.symm hj.1, hj.2⟩
    · intro k₁ k₂ hk
      rw [Function.onFun, Finset.disjoint_singleton]
      exact fun hEq ↦ hk (f.injective (Subtype.ext hEq))
    · intro v
      rcases hP.cover v with hvB | ⟨i, hvi⟩
      · exact Or.inl (Finset.mem_union_left _ hvB)
      · have hvA : v ∈ Aall := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
        by_cases hvD : v ∈ D
        · exact Or.inl (Finset.mem_union_right _ hvD)
        · exact Or.inr ⟨f.symm ⟨v, Finset.mem_sdiff.mpr ⟨hvA, hvD⟩⟩, by simp [A']⟩
    · intro j
      dsimp only [A']
      exact connected_induce_singleton G' (f j).1
    · intro k₁ k₂ hk u hu v hv
      dsimp only [A'] at hu hv
      rw [Finset.mem_singleton] at hu hv
      rcases hu with rfl; rcases hv with rfl
      have hne : (f k₁).1 ≠ (f k₂).1 := fun h ↦ hk (f.injective (Subtype.ext h))
      have hk1A : (f k₁).1 ∈ Aall := (Finset.mem_sdiff.mp (f k₁).2).1
      have hk2A : (f k₂).1 ∈ Aall := (Finset.mem_sdiff.mp (f k₂).2).1
      change ¬ (setSwitch G S {v₁}).Adj (f k₁).1 (f k₂).1
      by_cases huS : (f k₁).1 ∈ S <;> by_cases hvS : (f k₂).1 ∈ S
      · simp [setSwitch_adj, huS, hvS]
      · simp only [setSwitch_adj, huS, hvS, and_false, ↓reduceIte,
          Finset.mem_singleton, exists_eq_left]
        rw [heq_v1 hk2A hvS]
        exact G.loopless.irrefl v₁
      · simp only [setSwitch_adj, huS, hvS, false_and, ↓reduceIte,
          Finset.mem_singleton, exists_eq_left]
        rw [heq_v1 hk1A huS]
        exact G.loopless.irrefl v₁
      · exact (hne ((heq_v1 hk1A huS).trans (heq_v1 hk2A hvS).symm)).elim
  have hdisj_BD : Disjoint B D := hdisj_BA.mono_right hD_sub
  have hsum' : B'.card + ∑ j, ((A' j).card - 1) / 2 = s := by
    have hB' : B'.card = B.card + d := by
      rw [Finset.card_union_of_disjoint hdisj_BD, hD_card]
    have hzero : ∑ j : Fin A'_rem.card, ((A' j).card - 1) / 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [A']
    have hBd : B.card ≤ s := by
      have : ∑ i : Fin m, ((A i).card - 1) / 2 ≥ 0 := Nat.zero_le _
      omega
    rw [hB', hzero, add_zero]
    omega
  have hfree' : IsForbiddenFree G' k s :=
    isForbiddenFree_iff.mpr ⟨hcf', isMatchingFree_succ_of_oddComponentPartition hP' hsum'⟩
  have hiso : isoComponentCount m A < isoComponentCount A'_rem.card A' := by
    have hiso' : isoComponentCount A'_rem.card A' = A'_rem.card := by
      simp [isoComponentCount, A']
    have hrem_card : A'_rem.card = Aall.card - d := by
      rw [Finset.card_sdiff_of_subset hD_sub, hD_card]
    let I₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (A i).card = 1
    let I₃ : Finset (Fin m) := Finset.univ \ I₁
    have hI_disj : Disjoint I₁ I₃ := disjoint_sdiff_self_right
    have hI_union : I₁ ∪ I₃ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsum_A : Aall.card =
        ∑ i ∈ I₁, (A i).card + ∑ i ∈ I₃, (A i).card := by
      rw [hAall_card, ← hI_union, Finset.sum_union hI_disj]
    have hsum_d : d =
        ∑ i ∈ I₁, ((A i).card - 1) / 2 + ∑ i ∈ I₃, ((A i).card - 1) / 2 := by
      rw [hd_eq, ← hI_union, Finset.sum_union hI_disj]
    have hI₁_A : ∑ i ∈ I₁, (A i).card = I₁.card := by
      calc ∑ i ∈ I₁, (A i).card = ∑ _i ∈ I₁, 1 :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = I₁.card := by simp
    have hI₁_d : ∑ i ∈ I₁, ((A i).card - 1) / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
    have hI₃_le : ∑ i ∈ I₃, ((A i).card - 1) / 2 + 2 ≤ ∑ i ∈ I₃, (A i).card := by
      have hj₁_mem : j₁ ∈ I₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      rw [← Finset.add_sum_erase I₃ (fun i ↦ ((A i).card - 1) / 2) hj₁_mem,
        ← Finset.add_sum_erase I₃ (fun i ↦ (A i).card) hj₁_mem]
      have hterm_j₁ : ((A j₁).card - 1) / 2 + 2 ≤ (A j₁).card := by omega
      have htail : ∑ i ∈ I₃.erase j₁, ((A i).card - 1) / 2 ≤
          ∑ i ∈ I₃.erase j₁, (A i).card :=
        Finset.sum_le_sum fun i _ ↦ by omega
      omega
    rw [hiso', hrem_card, isoComponentCount_def]
    change I₁.card < Aall.card - d
    omega
  exact ⟨G', inferInstance, B', A'_rem.card, A', hfree', hP', hsum', hspec, hiso⟩

private lemma spectral_switch_merge_to_singleton_step {n k s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) {B : Finset (Fin n)} {m : ℕ}
    {A : Fin m → Finset (Fin n)} (hP : OddComponentPartition G B A)
    (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    {x : Fin n → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {v₁ w₀ : Fin n} (hv₁ : v₁ ∈ A i₁) (hw₀ : w₀ ∈ A i₂)
    (ha₁ : 3 ≤ (A i₁).card) (ha₂ : 3 ≤ (A i₂).card)
    (hmax : ∀ u ∈ Finset.univ.biUnion A,
      ∑ z ∈ G.neighborFinset u, x z ≤ ∑ z ∈ G.neighborFinset v₁, x z) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj) (A' : Fin m → Finset (Fin n)),
      IsForbiddenFree G' k s ∧ OddComponentPartition G' B A' ∧
        B.card + ∑ i, ((A' i).card - 1) / 2 = s ∧
        G.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
        isoComponentCount m A' = isoComponentCount m A + 1 := by
  let S := A i₂ \ {w₀}
  let G' := setSwitch G S {v₁}
  let A' : Fin m → Finset (Fin n) :=
    fun i ↦ if i = i₁ then A i₁ ∪ S else if i = i₂ then {w₀} else A i
  have hno : ∀ u ∈ S, ¬ G.Adj v₁ u := fun u hu ↦
    hP.no_cross_adj hne hv₁ (Finset.mem_sdiff.mp hu).1
  have hspec : G.adjSpectralRadius ≤ G'.adjSpectralRadius :=
    dotProduct_adjMatrix_setSwitch_subset_ge hx_nn hx_ne hx_eig hno fun u hu ↦
      hmax u (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, (Finset.mem_sdiff.mp hu).1⟩)
  have hcf' : G'.CliqueFree (k + 1) :=
    cliqueFree_setSwitch_singleton (isForbiddenFree_iff.mp hG).1 S v₁
  have hS_sub : S ⊆ A i₂ := Finset.sdiff_subset
  have hA'_sub_S : ∀ j, A' j \ S ⊆ A j := fun j y hy ↦ by
    rw [Finset.mem_sdiff] at hy
    by_cases h1 : j = i₁ <;> [subst h1; by_cases h2 : j = i₂ <;> [subst h2; skip]]
    · simp only [A', ↓reduceIte, Finset.mem_union] at hy; exact hy.1.resolve_right hy.2
    · simp only [A', h1, ↓reduceIte, Finset.mem_singleton] at hy; exact hy.1 ▸ hw₀
    · simp only [A', h1, h2, ↓reduceIte] at hy; exact hy.1
  have hmem_S_eq : ∀ {j : Fin m} {y : Fin n}, y ∈ A' j → y ∈ S → j = i₁ := fun {j y} hyj hyS ↦ by
    by_contra h1
    by_cases h2 : j = i₂
    · subst h2
      simp only [A', h1, ↓reduceIte, Finset.mem_singleton] at hyj
      exact (Finset.mem_sdiff.mp hyS).2 (Finset.mem_singleton.mpr hyj)
    · simp only [A', h1, h2, ↓reduceIte] at hyj
      exact Finset.disjoint_left.mp (hP.pairwise_disjoint h2) hyj (hS_sub hyS)
  have hdisj1 : Disjoint (A i₁) S := (hP.pairwise_disjoint hne).mono_right hS_sub
  have hScard : S.card = (A i₂).card - 1 := by
    simp [S, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw₀)]
  have hP' : OddComponentPartition G' B A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h1 : i = i₁
      · subst h1
        simpa only [A', ↓reduceIte, Finset.disjoint_union_right] using
          ⟨hP.disjoint_B i, (hP.disjoint_B i₂).mono_right hS_sub⟩
      · by_cases h2 : i = i₂
        · subst h2
          simpa only [A', h1, ↓reduceIte] using
            (hP.disjoint_B i).mono_right (Finset.singleton_subset_iff.mpr hw₀)
        · simpa only [A', h1, h2, ↓reduceIte] using hP.disjoint_B i
    · intro j₁ j₂ hj
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      by_cases hyS : y ∈ S
      · exact hj ((hmem_S_eq hy1 hyS).trans (hmem_S_eq hy2 hyS).symm)
      · exact Finset.disjoint_left.mp (hP.pairwise_disjoint hj)
          (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hy1, hyS⟩))
          (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hy2, hyS⟩))
    · intro v
      rcases hP.cover v with hvB | ⟨i, hvi⟩
      · exact Or.inl hvB
      · by_cases h1 : i = i₁
        · subst h1; exact Or.inr ⟨i, by simp [A', hvi]⟩
        · by_cases h2 : i = i₂
          · subst h2
            by_cases hvw : v = w₀
            · exact Or.inr ⟨i, by simp [A', h1, hvw]⟩
            · exact Or.inr ⟨i₁, by simp [A', S, hvi, hvw]⟩
          · exact Or.inr ⟨i, by simp [A', h1, h2, hvi]⟩
    · intro i
      by_cases h1 : i = i₁
      · subst h1
        let Uset : Finset (Fin n) := A i ∪ S
        rw [show A' i = Uset by simp [A', Uset]]
        obtain ⟨z, hzA, hvz⟩ := exists_adj_of_connected_two_le (hP.connected i) (by omega) hv₁
        have hz_notS : z ∉ S := Finset.disjoint_left.mp hdisj1 hzA
        have hzU : z ∈ (Uset : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_union_left _ hzA)
        have hreach_z : ∀ y : (Uset : Set (Fin n)),
            (G'.induce (Uset : Set (Fin n))).Reachable y ⟨z, hzU⟩ := by
          rintro ⟨y, hy⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyA | hyS
          · obtain ⟨p⟩ := (hP.connected i).preconnected ⟨y, hyA⟩ ⟨z, hzA⟩
            exact ⟨p.map (⟨fun w ↦ ⟨w.1, Finset.mem_coe.mpr (Finset.mem_union_left _ w.2)⟩,
              fun {a b} hab ↦ by
                change G'.Adj a.1 b.1
                simp only [G', setSwitch_adj, Finset.disjoint_left.mp hdisj1 a.2,
                  Finset.disjoint_left.mp hdisj1 b.2, and_self, ↓reduceIte]
                exact hab⟩ :
              G.induce (A i : Set (Fin n)) →g G'.induce (Uset : Set (Fin n)))⟩
          · refine Adj.reachable ?_
            change G'.Adj y z
            simp only [G', setSwitch_adj, hyS, hz_notS, and_false, ↓reduceIte]
            exact ⟨v₁, Finset.mem_singleton_self v₁, hvz⟩
        have : Nonempty (Uset : Set (Fin n)) := ⟨⟨z, hzU⟩⟩
        exact ⟨fun a b ↦ (hreach_z a).trans (hreach_z b).symm⟩
      · by_cases h2 : i = i₂
        · rw [show A' i = {w₀} by simp [A', h2, hne.symm]]
          exact connected_induce_singleton G' w₀
        · have hdisj : Disjoint (A i) S := (hP.pairwise_disjoint h2).mono_right hS_sub
          rw [show A' i = A i by simp [A', h1, h2], show G'.induce (A i : Set (Fin n)) =
            G.induce (A i : Set (Fin n)) by
              ext ⟨a, ha⟩ ⟨b, hb⟩
              simp only [comap_adj, Function.Embedding.coe_subtype, G', setSwitch_adj,
                Finset.disjoint_left.mp hdisj ha, Finset.disjoint_left.mp hdisj hb,
                and_self, ↓reduceIte]]
          exact hP.connected i
    · intro j₁ j₂ hj u hu v hv hadj
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · simp [G', setSwitch_adj, huS, hvS] at hadj
      · obtain rfl := hmem_S_eq hu huS
        simp only [G', setSwitch_adj, huS, hvS, and_false, ↓reduceIte] at hadj
        obtain ⟨y, hy, hyv⟩ := hadj
        rw [Finset.mem_singleton.mp hy] at hyv
        exact hP.no_cross_adj hj hv₁ (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)) hyv
      · obtain rfl := hmem_S_eq hv hvS
        simp only [G', setSwitch_adj, huS, hvS, false_and, ↓reduceIte] at hadj
        obtain ⟨y, hy, hyu⟩ := hadj
        rw [Finset.mem_singleton.mp hy] at hyu
        exact hP.no_cross_adj hj.symm hv₁ (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hu, huS⟩)) hyu
      · simp only [G', setSwitch_adj, huS, hvS, and_self, ↓reduceIte] at hadj
        exact hP.no_cross_adj hj (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hu, huS⟩))
          (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)) hadj
    · intro i
      by_cases h1 : i = i₁
      · subst h1
        simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1, hScard]
        obtain ⟨q₁, _⟩ := hP.odd_card i; obtain ⟨q₂, _⟩ := hP.odd_card i₂
        exact ⟨q₁ + q₂, by omega⟩
      · by_cases h2 : i = i₂
        · subst h2; simp [A', hne.symm]
        · simp only [A', h1, h2, ↓reduceIte]; exact hP.odd_card i
  have hsum' : B.card + ∑ i, ((A' i).card - 1) / 2 = s := by
    have hc1 : (A' i₁).card = (A i₁).card + ((A i₂).card - 1) := by
      simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1, hScard]
    have hc2 : (A' i₂).card = 1 := by simp [A', hne.symm]
    have hsplit : ∀ f : Fin m → ℕ,
        ∑ i, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f ↦ by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      ring
    have htail : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ((A' i).card - 1) / 2 =
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ((A i).card - 1) / 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [A', (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
    rw [hsplit (fun i ↦ ((A' i).card - 1) / 2), htail,
      show ((A' i₁).card - 1) / 2 + ((A' i₂).card - 1) / 2 =
        ((A i₁).card - 1) / 2 + ((A i₂).card - 1) / 2 by
          rcases hP.odd_card i₁ with ⟨q₁, _⟩
          rcases hP.odd_card i₂ with ⟨q₂, _⟩
          rw [hc1, hc2]; omega,
      ← hsplit (fun i ↦ ((A i).card - 1) / 2)]
    exact hsum
  have hfree' : IsForbiddenFree G' k s :=
    isForbiddenFree_iff.mpr ⟨hcf', isMatchingFree_succ_of_oddComponentPartition hP' hsum'⟩
  have hiso : isoComponentCount m A' = isoComponentCount m A + 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ (A' i).card = 1) =
        insert i₂ (Finset.univ.filter fun i : Fin m ↦ (A i).card = 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h1 : i = i₁
      · subst h1
        have hcard1 : 3 ≤ (A' i).card := by
          simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1]
          omega
        refine ⟨fun h ↦ by omega, ?_⟩
        rintro (rfl | _) <;> [exact (hne rfl).elim; omega]
      · by_cases h2 : i = i₂
        · subst h2; simp [A', hne.symm]
        · simp [A', h1, h2]
    rw [isoComponentCount_def, isoComponentCount_def, hfilt,
      Finset.card_insert_of_notMem (by simp; omega)]
  exact ⟨G', inferInstance, A', hfree', hP', hsum', hspec, hiso⟩

end SwitchingSteps

section ClaimsAndOptimalPartition

/-- **Claim 1 (`\label{2.1}`)**: for any spectral-extremal `{K_{k+1}, M_{s+1}}`-free graph `G`
with odd-component partition `(B, A)` maximizing `isoComponentCount` and minimizing
`barrierClassCount` among all such spectral-extremal partitions, every two non-adjacent vertices of
`B` share the same neighborhood in `G`. -/
theorem claim1_same_neighbor_of_optimal {n k s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s)
    (hspec : G.adjSpectralRadius = spexCliqueMatching n k s)
    {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    (hopt : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (B' : Finset (Fin n))
      (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s → G'.adjSpectralRadius = spexCliqueMatching n k s →
      OddComponentPartition G' B' A' → B'.card + ∑ i, ((A' i).card - 1) / 2 = s →
      isoComponentCount m' A' ≤ isoComponentCount m A ∧
        (isoComponentCount m' A' = isoComponentCount m A →
          barrierClassCount G B ≤ barrierClassCount G' B')) :
    ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w := by
  intro u hu w hw hnoadj
  by_contra hne
  obtain ⟨G', dG', hfree', hP', hge, hlt⟩ :=
    spectral_switch_classes_step hG hP hsum hu hw hne hnoadj
  have hspec' : G'.adjSpectralRadius = spexCliqueMatching n k s :=
    le_antisymm (adjSpectralRadius_le_spexCliqueMatching G' hfree') (hspec ▸ hge)
  have hmin := (hopt G' B m A hfree' hspec' hP' hsum).2 rfl
  omega

/-- **Claim 2 (`\label{2.2}`)**: for any spectral-extremal `{K_{k+1}, M_{s+1}}`-free graph `G`
with odd-component partition `(B, A)` maximizing `isoComponentCount`, at most one odd component of
`G - B` has cardinality different from `1`. -/
theorem claim2_at_most_one_non_singleton_of_optimal {n k s : ℕ} (hsn : s ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsForbiddenFree G k s)
    (hspec : G.adjSpectralRadius = spexCliqueMatching n k s)
    {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    (hopt : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (B' : Finset (Fin n))
      (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s → G'.adjSpectralRadius = spexCliqueMatching n k s →
      OddComponentPartition G' B' A' → B'.card + ∑ i, ((A' i).card - 1) / 2 = s →
      isoComponentCount m' A' ≤ isoComponentCount m A) :
    ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → (A i₁).card = 1 ∨ (A i₂).card = 1 := by
  classical
  intro j₁ j₂ hne
  by_contra hnot
  rw [not_or] at hnot
  have hj1_ge : 3 ≤ (A j₁).card := by obtain ⟨q, _⟩ := hP.odd_card j₁; omega
  have hj2_ge : 3 ≤ (A j₂).card := by obtain ⟨q, _⟩ := hP.odd_card j₂; omega
  let Aall := Finset.univ.biUnion A
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hP.card_pos j₁)
  have : Nonempty (Fin n) := ⟨x₀⟩
  have hAall_ne : Aall.Nonempty := ⟨x₀, Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨x, hx_nn, hxx, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := by
    intro hzero
    subst hzero
    simp at hxx
  obtain ⟨v₁, hv₁_all, hv₁_max⟩ :=
    Finset.exists_max_image Aall (fun v ↦ ∑ z ∈ G.neighborFinset v, x z) hAall_ne
  obtain ⟨i₁, -, hv₁⟩ := Finset.mem_biUnion.mp hv₁_all
  by_cases hi1_one : (A i₁).card = 1
  · obtain ⟨G', dG', B', m', A', hfree', hP', hsum', hge, hiso⟩ :=
      spectral_switch_all_singletons_step hsn hG hP hsum hx_nn hx_ne hx_eig
        hv₁ hi1_one hj1_ge hv₁_max
    have hspec' : G'.adjSpectralRadius = spexCliqueMatching n k s :=
      le_antisymm (adjSpectralRadius_le_spexCliqueMatching G' hfree') (hspec ▸ hge)
    have hle := hopt G' B' m' A' hfree' hspec' hP' hsum'
    omega
  · have hi1_ge : 3 ≤ (A i₁).card := by obtain ⟨q, _⟩ := hP.odd_card i₁; omega
    obtain ⟨i₂, hi2_ne, hi2_ge⟩ : ∃ i₂ : Fin m, i₁ ≠ i₂ ∧ 3 ≤ (A i₂).card := by
      by_cases h : i₁ = j₁
      · exact ⟨j₂, h ▸ hne, hj2_ge⟩
      · exact ⟨j₁, h, hj1_ge⟩
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (hP.card_pos i₂)
    obtain ⟨G', dG', A', hfree', hP', hsum', hge, hiso⟩ :=
      spectral_switch_merge_to_singleton_step hG hP hsum hx_nn hx_ne hx_eig
        hi2_ne hv₁ hw₀ hi1_ge hi2_ge hv₁_max
    have hspec' : G'.adjSpectralRadius = spexCliqueMatching n k s :=
      le_antisymm (adjSpectralRadius_le_spexCliqueMatching G' hfree') (hspec ▸ hge)
    have hle := hopt G' B m A' hfree' hspec' hP' hsum'
    omega

private lemma score_lt_sq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) :
    (n + 1) * isoComponentCount m A + (n - barrierClassCount G B) < (n + 1) * (n + 1) := by
  have h1 : (n + 1) * isoComponentCount m A ≤ (n + 1) * n :=
    Nat.mul_le_mul_left _ (by simpa [Fintype.card_fin] using isoComponentCount_le_card hP)
  have h2 : n - barrierClassCount G B ≤ n := Nat.sub_le _ _
  have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
  omega

/-- Existence of a `{K_{k+1}, M_{s+1}}`-free graph on `n` vertices attaining
`spexCliqueMatching n k s` together with an odd-component partition `(B, A)` satisfying
Claims 1 and 2 (`\label{2.1}`, `\label{2.2}`). -/
theorem exists_optimal_spectral_partition {n k s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (m : ℕ) (A : Fin m → Finset (Fin n)),
      IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.adjSpectralRadius = spexCliqueMatching n k s) ∧
      OddComponentPartition G B A ∧
      B.card + ∑ i, ((A i).card - 1) / 2 = s ∧
      (∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w →
        (let := Classical.decRel G.Adj; G.neighborFinset u = G.neighborFinset w)) ∧
      (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → (A i₁).card = 1 ∨ (A i₂).card = 1) := by
  classical
  let valid (sc : ℕ) : Prop :=
    ∃ (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (m : ℕ) (A : Fin m → Finset (Fin n)),
      IsForbiddenFree G k s ∧ G.adjSpectralRadius = spexCliqueMatching n k s ∧
      OddComponentPartition G B A ∧ B.card + ∑ i, ((A i).card - 1) / 2 = s ∧
      sc = (n + 1) * isoComponentCount m A + (n - barrierClassCount G B)
  let S : Finset ℕ := (Finset.range ((n + 1) * (n + 1))).filter valid
  have hS_ne : S.Nonempty := by
    obtain ⟨G₀, hG₀_free, hG₀_spec⟩ := exists_spexCliqueMatching_eq (n := n) (k := k) (s := s)
      (by omega)
    obtain ⟨B₀, m₀, A₀, hP₀, hsum₀⟩ := (isMatchingFree_succ_iff_exists_oddComponentPartition
      (by rw [Fintype.card_fin]; exact hsn)).mp (isForbiddenFree_iff.mp hG₀_free).2
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (score_lt_sq hP₀),
      G₀, B₀, m₀, A₀, hG₀_free, ?_, hP₀, hsum₀, rfl⟩⟩
    exact (adjSpectralRadius_congr _ (Classical.decRel G₀.Adj)).trans hG₀_spec
  let scMax := S.max' hS_ne
  obtain ⟨G, B, m, A, hGfree, hGspec, hP, hsum, hsc⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hmax_val : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (B' : Finset (Fin n))
      (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s → G'.adjSpectralRadius = spexCliqueMatching n k s →
      OddComponentPartition G' B' A' → B'.card + ∑ i, ((A' i).card - 1) / 2 = s →
      (n + 1) * isoComponentCount m' A' + (n - barrierClassCount G' B') ≤ scMax := by
    intro G' dG' B' m' A' h1 h2 h3 h4
    refine Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (score_lt_sq h3), G', B', m', A', h1,
        (adjSpectralRadius_congr _ dG').trans h2, h3, h4,
        congrArg _ (congrArg (n - ·) (barrierClassCount_congr G' dG' _ B'))⟩)
  have hclass_le : barrierClassCount G B ≤ n := by
    simpa [Fintype.card_fin] using barrierClassCount_le_card G B
  have hopt1 : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (B' : Finset (Fin n))
      (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s → G'.adjSpectralRadius = spexCliqueMatching n k s →
      OddComponentPartition G' B' A' → B'.card + ∑ i, ((A' i).card - 1) / 2 = s →
      isoComponentCount m' A' ≤ isoComponentCount m A ∧
        (isoComponentCount m' A' = isoComponentCount m A →
          barrierClassCount G B ≤ barrierClassCount G' B') := by
    intro G' dG' B' m' A' h1 h2 h3 h4
    have hle := hmax_val G' B' m' A' h1 h2 h3 h4
    have hclass_le' : barrierClassCount G' B' ≤ n := by
      simpa [Fintype.card_fin] using barrierClassCount_le_card G' B'
    dsimp only [scMax] at hle
    rw [hsc] at hle
    refine ⟨?_, fun heq ↦ ?_⟩
    · by_contra! hlt
      have h1' : isoComponentCount m A + 1 ≤ isoComponentCount m' A' := hlt
      have hmul : (n + 1) * (isoComponentCount m A + 1) ≤ (n + 1) * isoComponentCount m' A' :=
        Nat.mul_le_mul_left _ h1'
      have hmul' : (n + 1) * (isoComponentCount m A + 1) =
          (n + 1) * isoComponentCount m A + (n + 1) := by ring
      omega
    · rw [heq] at hle
      omega
  have hclaim1 := claim1_same_neighbor_of_optimal hGfree hGspec hP hsum hopt1
  have hclaim2 := claim2_at_most_one_non_singleton_of_optimal hsn hGfree hGspec hP hsum
    (fun G' dG' B' m' A' h1 h2 h3 h4 ↦ (hopt1 G' B' m' A' h1 h2 h3 h4).1)
  exact ⟨G, B, m, A, hGfree, hGspec, hP, hsum, hclaim1, hclaim2⟩

/-- Partition of the barrier `B` into `ℓ ≤ k` nonempty independent neighborhood classes when
Claim 1 holds on a `K_{k+1}`-free graph. -/
theorem exists_barrierClasses_of_claim1 {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcf : G.CliqueFree (k + 1)) (B : Finset (Fin n))
    (hclaim1 : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w) :
    ∃ (ℓ : ℕ) (part : Fin ℓ → Finset (Fin n)),
      ℓ ≤ k ∧
      (∀ j, 1 ≤ (part j).card) ∧
      Pairwise (Function.onFun Disjoint part) ∧
      Finset.univ.biUnion part = B ∧
      (∀ j, G.IsIndepSet (part j : Set (Fin n))) ∧
      (∀ ⦃i j : Fin ℓ⦄, i ≠ j → ∀ u ∈ part i, ∀ v ∈ part j, G.Adj u v) ∧
      (∀ v : Fin n, ∀ j : Fin ℓ, (∃ w ∈ part j, G.Adj v w) → ∀ w ∈ part j, G.Adj v w) ∧
      (ℓ = k → ∀ v ∉ B, ∃ j : Fin ℓ, ∀ w ∈ part j, ¬ G.Adj v w) := by
  classical
  let 𝒞 : Finset (Finset (Fin n)) := B.image fun v ↦ G.neighborFinset v
  let ℓ := 𝒞.card
  let eC : Fin ℓ ≃ 𝒞 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞)).symm
  let part : Fin ℓ → Finset (Fin n) :=
    fun j ↦ B.filter fun v ↦ G.neighborFinset v = (eC j).1
  have hcard : ∀ j : Fin ℓ, 1 ≤ (part j).card := fun j ↦ by
    obtain ⟨v, hvB, hvEq⟩ := Finset.mem_image.mp (eC j).2
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hvEq⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint part) := by
    intro i j hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    have hi := (Finset.mem_filter.mp hvi).2
    have hj := (Finset.mem_filter.mp hvj).2
    exact hij (eC.injective (Subtype.ext (hi.symm.trans hj)))
  have hunion : Finset.univ.biUnion part = B := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    constructor
    · rintro ⟨j, hvB, -⟩; exact hvB
    · intro hvB
      have hmem : G.neighborFinset v ∈ 𝒞 := Finset.mem_image_of_mem _ hvB
      refine ⟨eC.symm ⟨G.neighborFinset v, hmem⟩, hvB, ?_⟩
      simp
  have hind : ∀ j : Fin ℓ, G.IsIndepSet (part j : Set (Fin n)) := by
    intro j u hu v hv _ hadj
    have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have hmem : v ∈ G.neighborFinset u := by rw [mem_neighborFinset]; exact hadj
    rw [hu', ← hv', mem_neighborFinset] at hmem
    exact G.loopless.irrefl v hmem
  have hjoin : ∀ ⦃i j : Fin ℓ⦄, i ≠ j → ∀ u ∈ part i, ∀ v ∈ part j, G.Adj u v := by
    intro i j hij u hu v hv
    by_contra hnoadj
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hEq := hclaim1 u hu'.1 v hv'.1 hnoadj
    exact hij (eC.injective (Subtype.ext (hu'.2.symm.trans (hEq.trans hv'.2))))
  have hrep_ex : ∀ j : Fin ℓ, ∃ w : Fin n, w ∈ part j :=
    fun j ↦ Finset.card_pos.mp (hcard j)
  choose rep hrep_mem using hrep_ex
  have hrep_inj : Function.Injective rep := by
    intro i j hEq
    by_contra hij
    exact G.loopless.irrefl (rep i) (hEq ▸ hjoin hij _ (hrep_mem i) _ (hrep_mem j))
  let K : Finset (Fin n) := Finset.univ.image rep
  have hK_card : K.card = ℓ := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  have hK_clq : G.IsClique (K : Set (Fin n)) := by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hjoin (fun h ↦ huv (congrArg rep h)) _ (hrep_mem i) _ (hrep_mem j)
  have hℓ_le : ℓ ≤ k := by
    by_contra! hk_lt
    obtain ⟨K', hK'_sub, hK'_card⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ K.card)
    exact hcf K' ⟨hK_clq.subset hK'_sub, hK'_card⟩
  have hunif : ∀ v : Fin n, ∀ j : Fin ℓ,
      (∃ w ∈ part j, G.Adj v w) → ∀ w ∈ part j, G.Adj v w := by
    rintro v j ⟨w₀, hw₀, hvw₀⟩ w hw
    have hw₀' := (Finset.mem_filter.mp hw₀).2
    have hw' := (Finset.mem_filter.mp hw).2
    have hm : v ∈ G.neighborFinset w₀ := by rw [mem_neighborFinset]; exact hvw₀.symm
    rw [hw₀', ← hw', mem_neighborFinset] at hm
    exact hm.symm
  have hmiss : ℓ = k → ∀ v ∉ B, ∃ j : Fin ℓ, ∀ w ∈ part j, ¬ G.Adj v w := by
    intro hℓk v hvB
    by_contra! hnot
    have hv_notK : v ∉ K := fun hmem ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmem
      exact hvB (Finset.mem_filter.mp (hrep_mem j)).1
    have hv_adj : ∀ j : Fin ℓ, G.Adj v (rep j) := fun j ↦
      hunif v j (hnot j) (rep j) (hrep_mem j)
    refine hcf (insert v K) ⟨?_, by rw [Finset.card_insert_of_notMem hv_notK, hK_card, hℓk]⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp
        ((Finset.mem_insert.mp (Finset.mem_coe.mp hy)).resolve_left hxy.symm)
      exact hv_adj j
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
        exact (hv_adj j).symm
      · exact hK_clq hx' hy' hxy
  exact ⟨ℓ, part, hℓ_le, hcard, hdisj, hunion, hind, hjoin, hunif, hmiss⟩

end ClaimsAndOptimalPartition

end Papers.arxiv_2302_04695
