module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08803.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Disjoint Optimal Balls and No-Empty-Half Lemma

This module proves the two structural lemmas of Section 2 (Preliminaries) of
Abrahamsen, de Berg, Meijer, Nusser, and Theocharous, *"Clustering with Few Disks to Minimize the
Sum of Radii"* (`arXiv:2312.08803`, `main.tex` L190–203):

* `exists_optimalClustering_disjoint_meb`: Lemma 1 (, L190–198) —
  every $k$-MinSumRadius instance ($k > 0$) admits an optimal clustering whose minimum enclosing
  balls are pairwise disjoint.
* `no_empty_half` and `no_empty_half_card_eq`: Lemma 2 (, L201–203,
  citing Bădoiu–Har-Peled–Indyk STOC 2002 Lemma 2.2) — no hyperplane through the center of
  $\mathrm{MEB}(Q)$ leaves all points of $Q$ strictly on one side.
-/

public section

namespace Papers.arxiv_2312_08803

open scoped RealInnerProductSpace

section DisjointBalls

variable {d : ℕ}

/-- If two finite point sets `A, B ⊂ ℝ^d` have intersecting minimum enclosing balls, then the
minimum enclosing ball of `A ∪ B` has radius at most `mebRadius A + mebRadius B`. -/
theorem mebRadius_union_le_add_of_nonempty_inter {A B : Finset (Point d)}
    (hinter : (meb A ∩ meb B).Nonempty) :
    mebRadius (A ∪ B) ≤ mebRadius A + mebRadius B := by
  rcases hinter with ⟨z, hzA, hzB⟩
  have hA : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hzA
    exact hzA
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hzB
    exact hzB
  set c₁ := mebCenter A hA
  set c₂ := mebCenter B hB
  set r₁ := mebRadius A
  set r₂ := mebRadius B
  have hr₁ : 0 ≤ r₁ := mebRadius_nonneg A
  have hr₂ : 0 ≤ r₂ := mebRadius_nonneg B
  rw [meb_of_nonempty hA, Metric.mem_closedBall] at hzA
  rw [meb_of_nonempty hB, Metric.mem_closedBall] at hzB
  set δ := dist c₁ c₂
  have hδ_le : δ ≤ r₁ + r₂ := by
    calc dist c₁ c₂ ≤ dist c₁ z + dist z c₂ := dist_triangle c₁ z c₂
      _ = dist z c₁ + dist z c₂ := by rw [dist_comm c₁ z]
      _ ≤ r₁ + r₂ := add_le_add hzA hzB
  by_cases h1 : δ + r₁ ≤ r₂
  · refine (mebRadius_le_of_subset_closedBall (c := c₂) hr₂ ?_).trans (by linarith)
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rw [Metric.mem_closedBall]
    rcases hx with hxA | hxB
    · calc dist x c₂ ≤ dist x c₁ + dist c₁ c₂ := dist_triangle x c₁ c₂
        _ ≤ r₁ + δ := add_le_add (dist_le_mebRadius hA hxA) le_rfl
        _ ≤ r₂ := by linarith
    · exact dist_le_mebRadius hB hxB
  · by_cases h2 : δ + r₂ ≤ r₁
    · refine (mebRadius_le_of_subset_closedBall (c := c₁) hr₁ ?_).trans (by linarith)
      intro x hx
      rw [Finset.mem_coe, Finset.mem_union] at hx
      rw [Metric.mem_closedBall]
      rcases hx with hxA | hxB
      · exact dist_le_mebRadius hA hxA
      · calc dist x c₁ ≤ dist x c₂ + dist c₂ c₁ := dist_triangle x c₂ c₁
          _ = dist x c₂ + δ := by rw [dist_comm c₂ c₁]
          _ ≤ r₂ + δ := add_le_add (dist_le_mebRadius hB hxB) le_rfl
          _ ≤ r₁ := by linarith
    · push Not at h1 h2
      have hδ_pos : 0 < δ := by linarith
      set t : ℝ := (δ + r₂ - r₁) / (2 * δ)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have ht_lt_one : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      set c' : Point d := (1 - t) • c₁ + t • c₂
      set R : ℝ := (δ + r₁ + r₂) / 2
      have hR_nonneg : 0 ≤ R := by simp only [R]; linarith
      have hc'1 : dist c' c₁ = (δ + r₂ - r₁) / 2 := by
        rw [dist_eq_norm]
        have hsub : c' - c₁ = t • (c₂ - c₁) := by
          simp only [c', sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm c₂ c₁]
        change t * δ = (δ + r₂ - r₁) / 2
        simp only [t]
        field_simp [hδ_pos.ne']
      have hc'2 : dist c' c₂ = (δ + r₁ - r₂) / 2 := by
        rw [dist_eq_norm]
        have hsub : c' - c₂ = (1 - t) • (c₁ - c₂) := by
          simp only [c', sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        change (1 - t) * δ = (δ + r₁ - r₂) / 2
        have h1t : 1 - t = (δ + r₁ - r₂) / (2 * δ) := by
          simp only [t]
          field_simp [hδ_pos.ne']
          ring
        rw [h1t]
        field_simp [hδ_pos.ne']
      have hR_le : R ≤ r₁ + r₂ := by simp only [R]; linarith
      refine (mebRadius_le_of_subset_closedBall (c := c') hR_nonneg ?_).trans hR_le
      intro x hx
      rw [Finset.mem_coe, Finset.mem_union] at hx
      rw [Metric.mem_closedBall]
      rcases hx with hxA | hxB
      · calc dist x c' ≤ dist x c₁ + dist c₁ c' := dist_triangle x c₁ c'
          _ = dist x c₁ + dist c' c₁ := by rw [dist_comm c₁ c']
          _ ≤ r₁ + (δ + r₂ - r₁) / 2 := by
              rw [hc'1]; exact add_le_add (dist_le_mebRadius hA hxA) le_rfl
          _ = R := by simp only [R]; ring
      · calc dist x c' ≤ dist x c₂ + dist c₂ c' := dist_triangle x c₂ c'
          _ = dist x c₂ + dist c' c₂ := by rw [dist_comm c₂ c']
          _ ≤ r₂ + (δ + r₁ - r₂) / 2 := by
              rw [hc'2]; exact add_le_add (dist_le_mebRadius hB hxB) le_rfl
          _ = R := by simp only [R]; ring

/-- Number of nonempty clusters in a `k`-clustering. -/
private noncomputable def nonemptyClusterCount {k : ℕ} (C : Fin k → Finset (Point d)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin k ↦ (C i).Nonempty).card

/-- **Lemma 1 (, `main.tex:190–198`)**:
Given a $k$-MinSumRadius instance (`P ⊂ ℝ^d`, `k > 0`), there exists an optimal solution with
clusters `C 0, ..., C (k - 1)` such that `meb (C i)` and `meb (C j)` are disjoint for all
distinct `i, j : Fin k`. -/
theorem exists_optimalClustering_disjoint_meb (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) :
    ∃ C : Fin k → Finset (Point d), IsOptimalClustering P C ∧
      ∀ i j : Fin k, i ≠ j → Disjoint (meb (C i)) (meb (C j)) := by
  classical
  have hex : ∃ m : ℕ, ∃ C : Fin k → Finset (Point d),
      IsOptimalClustering P C ∧ nonemptyClusterCount C = m := by
    rcases exists_optimalClustering P hk with ⟨C, hC⟩
    exact ⟨nonemptyClusterCount C, C, hC, rfl⟩
  let m₀ : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨C, hC_opt, hC_cnt⟩
  refine ⟨C, hC_opt, fun i j hij ↦ ?_⟩
  by_contra hnotdisj
  have hinter : (meb (C i) ∩ meb (C j)).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnotdisj
  rcases hinter with ⟨z, hz_i, hz_j⟩
  have hCi_ne : (C i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hz_i
    exact hz_i
  have hCj_ne : (C j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hz_j
    exact hz_j
  let C' : Fin k → Finset (Point d) := fun l ↦
    if l = i then C i ∪ C j else if l = j then ∅ else C l
  have hC'_clust : IsClustering P C' := by
    rw [isClustering_iff]
    refine ⟨?_, ?_⟩
    · rw [← hC_opt.isClustering.biUnion_eq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C']
      constructor
      · rintro ⟨l, hl⟩
        split_ifs at hl with hli hlj
        · rcases Finset.mem_union.mp hl with hxi | hxj
          · exact ⟨i, hxi⟩
          · exact ⟨j, hxj⟩
        · exact absurd hl (Finset.notMem_empty x)
        · exact ⟨l, hl⟩
      · rintro ⟨l, hl⟩
        by_cases hli : l = i
        · exact ⟨i, by simp [hli ▸ hl]⟩
        · by_cases hlj : l = j
          · exact ⟨i, by simp [hlj ▸ hl]⟩
          · exact ⟨l, by simp [hli, hlj, hl]⟩
    · intro a b hab
      simp only [C']
      by_cases hai : a = i
      · simp only [hai, ↓reduceIte]
        by_cases hbi : b = i
        · exact absurd (hai.trans hbi.symm) hab
        · by_cases hbj : b = j
          · simp [hbj, hij.symm]
          · simp only [hbi, hbj, ↓reduceIte]
            exact Finset.disjoint_union_left.mpr
              ⟨hC_opt.isClustering.pairwise_disjoint (Ne.symm hbi),
               hC_opt.isClustering.pairwise_disjoint (Ne.symm hbj)⟩
      · by_cases haj : a = j
        · simp [haj, hij.symm]
        · simp only [hai, haj, ↓reduceIte]
          by_cases hbi : b = i
          · simp only [hbi, ↓reduceIte]
            exact Finset.disjoint_union_right.mpr
              ⟨hC_opt.isClustering.pairwise_disjoint hai,
               hC_opt.isClustering.pairwise_disjoint haj⟩
          · by_cases hbj : b = j
            · simp [hbj, hij.symm]
            · simp only [hbi, hbj, ↓reduceIte]
              exact hC_opt.isClustering.pairwise_disjoint hab
  have hC'_cost : clusteringCost C' ≤ clusteringCost C := by
    have hsplit : ∀ f : Fin k → ℝ,
        ∑ l : Fin k, f l = f i + f j + ∑ l ∈ (Finset.univ.erase i).erase j, f l := by
      intro f
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
    rw [clusteringCost_eq_sum, clusteringCost_eq_sum]
    rw [hsplit (fun l ↦ mebRadius (C' l)), hsplit (fun l ↦ mebRadius (C l))]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, mebRadius (C' l) =
        ∑ l ∈ (Finset.univ.erase i).erase j, mebRadius (C l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [C', hli, hlj]
    rw [hrest]
    have hmerge : mebRadius (C' i) + mebRadius (C' j) ≤ mebRadius (C i) + mebRadius (C j) := by
      simp only [C', ↓reduceIte, hij.symm, mebRadius_empty, add_zero]
      exact mebRadius_union_le_add_of_nonempty_inter ⟨z, hz_i, hz_j⟩
    linarith
  have hC'_opt : IsOptimalClustering P C' :=
    isOptimalClustering_iff.mpr
      ⟨hC'_clust, fun D hD ↦ hC'_cost.trans (hC_opt.le_of_isClustering hD)⟩
  have hlt : nonemptyClusterCount C' < Nat.find hex := by
    rw [← hC_cnt]
    simp only [nonemptyClusterCount]
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C'] at hl ⊢
      split_ifs at hl with hli hlj
      · rwa [hli]
      · exact absurd hl Finset.not_nonempty_empty
      · exact hl
    · intro hsub
      have hj_in : j ∈ Finset.univ.filter fun l : Fin k ↦ (C l).Nonempty := by
        simp [hCj_ne]
      have hj_in' := hsub hj_in
      simp [C', hij.symm] at hj_in'
  exact Nat.find_min hex hlt ⟨C', hC'_opt, rfl⟩

end DisjointBalls

/-! ### No-Empty-Half Lemma (, `main.tex:201–203`) -/

section NoEmptyHalf

variable {d : ℕ}

/-- **No-empty-half lemma (general finite form)**:
For any nonempty finite point set `Q ⊂ ℝ^d`, there is no hyperplane `H` through the center of
`MEB(Q)` such that all points of `Q` lie strictly on one side of `H`. -/
theorem no_empty_half {Q : Finset (Point d)} (hQ : Q.Nonempty) (H : Hyperplane d)
    (hc : mebCenter Q hQ ∈ H.carrier) :
    ¬ ((∀ q ∈ Q, ⟪q, H.normal⟫ < H.offset) ∨ (∀ q ∈ Q, H.offset < ⟪q, H.normal⟫)) := by
  rintro (hlt | hgt)
  · have hconv : Convex ℝ {x : Point d | ⟪x, H.normal⟫ < H.offset} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc a * ⟪x, H.normal⟫ + b * ⟪y, H.normal⟫
            < a * H.offset + b * H.offset := by nlinarith
          _ = H.offset := by rw [← add_mul, hab, one_mul]
    have hsub : convexHull ℝ (Q : Set (Point d)) ⊆ {x : Point d | ⟪x, H.normal⟫ < H.offset} :=
      convexHull_min (fun q hq ↦ hlt q hq) hconv
    have hmem := hsub (mebCenter_mem_convexHull hQ)
    simp only [Set.mem_ofPred_eq] at hmem
    exact (ne_of_lt hmem) (Hyperplane.mem_carrier_iff.mp hc)
  · have hconv : Convex ℝ {x : Point d | H.offset < ⟪x, H.normal⟫} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc H.offset = (a + b) * H.offset := by rw [hab, one_mul]
          _ = a * H.offset + b * H.offset := add_mul a b H.offset
          _ < a * ⟪x, H.normal⟫ + b * ⟪y, H.normal⟫ := by nlinarith
    have hsub : convexHull ℝ (Q : Set (Point d)) ⊆ {x : Point d | H.offset < ⟪x, H.normal⟫} :=
      convexHull_min (fun q hq ↦ hgt q hq) hconv
    have hmem := hsub (mebCenter_mem_convexHull hQ)
    simp only [Set.mem_ofPred_eq] at hmem
    exact (ne_of_gt hmem) (Hyperplane.mem_carrier_iff.mp hc)

/-- **Lemma 2 (, `main.tex:201–203`)**:
Let `Q ⊂ ℝ^d` with `|Q| = d + 1` be a set of points and let `MEB(Q)` be their minimum enclosing
ball. There exists no hyperplane `H` through the center of `MEB(Q)` such that all points of `Q`
are strictly on one side of `H`. -/
theorem no_empty_half_card_eq {Q : Finset (Point d)} (hcard : Q.card = d + 1) (H : Hyperplane d)
    (hc : mebCenter Q (Finset.card_pos.mp (by omega)) ∈ H.carrier) :
    ¬ ((∀ q ∈ Q, ⟪q, H.normal⟫ < H.offset) ∨ (∀ q ∈ Q, H.offset < ⟪q, H.normal⟫)) :=
  no_empty_half (Finset.card_pos.mp (by omega)) H hc

/-- Inner-product corollary of `no_empty_half`: for any nonempty finite `Q ⊂ ℝ^d` and any vector
`u : Point d` (possibly zero), there exists `q ∈ Q` with `⟪q - mebCenter Q hQ, u⟫ ≤ 0`. -/
theorem exists_inner_sub_center_le_zero {Q : Finset (Point d)} (hQ : Q.Nonempty) (u : Point d) :
    ∃ q ∈ Q, ⟪q - mebCenter Q hQ, u⟫ ≤ 0 := by
  by_contra h
  push Not at h
  by_cases hu : u = 0
  · rcases hQ with ⟨q, hq⟩
    have := h q hq
    simp [hu] at this
  · let H : Hyperplane d := ⟨u, hu, ⟪mebCenter Q hQ, u⟫⟩
    have hc : mebCenter Q hQ ∈ H.carrier := Hyperplane.mem_carrier_iff.mpr rfl
    have hgt : ∀ q ∈ Q, H.offset < ⟪q, H.normal⟫ := fun q hq ↦ by
      have := h q hq
      rw [inner_sub_left] at this
      linarith
    exact no_empty_half hQ H hc (Or.inr hgt)

end NoEmptyHalf

end Papers.arxiv_2312_08803
