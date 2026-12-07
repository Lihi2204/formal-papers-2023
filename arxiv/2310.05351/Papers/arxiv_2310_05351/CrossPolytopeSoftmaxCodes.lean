module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v3), https://arxiv.org/abs/2310.05351v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_05351.Setup

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Overcomplete Upper Bound and Cross-Polytope Softmax Codes (`arXiv:2310.05351v3`)

Characterization of Softmax Codes in the overcomplete regime `K ≥ d + 2` and the cross-polytope
window `d + 1 < K ≤ 2 * d` (`arXiv:2310.05351v3`, Section 3.2 Theorem 3.3 bullet 3, Appendix A
Theorem A.2, and Appendix C.4 Lemma C.9):

1. **Carathéodory's theorem on `ℝ^d` (`caratheodory_fin_euclidean`)**: every point in the convex
   hull of a set `S ⊆ EuclideanSpace ℝ (Fin d)` lies in the convex hull of a subset of `S` of
   cardinality at most `d + 1`.
2. **Overcomplete upper bound (`rhoOneVsRest_le_one_of_succ_succ_le`)**: when `1 ≤ d` and
   `d + 2 ≤ K`, every `W : OB d K` satisfies `rhoOneVsRest W ≤ 1`, with equality only if
   `0 ∈ conv({w_j | j ∈ Fin K})`.
3. **Cross-polytope window (`d + 1 < K ≤ 2 * d`)**: explicit `crossPolytopeOB` construction and
   proof that every `K`-element subset of vertices of a rotated cross-polytope
   (`IsCrossPolytopeSubset W`) is a rattler-free Softmax Code achieving `rhoOneVsRest W = 1`
   (`crossPolytope_softmaxCode_of_between`).

## Main declarations

* `Papers.arxiv_2310_05351.caratheodory_fin_euclidean`,
  `Papers.arxiv_2310_05351.IsCrossPolytopeSubset`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_le_one_of_succ_succ_le`,
  `Papers.arxiv_2310_05351.crossPolytopeOB`.
* `Papers.arxiv_2310_05351.oneVsRestDist_of_isCrossPolytopeSubset`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_of_isCrossPolytopeSubset`,
  `Papers.arxiv_2310_05351.isSoftmaxCode_of_isCrossPolytopeSubset`,
  `Papers.arxiv_2310_05351.no_softmaxRattler_of_isCrossPolytopeSubset`.
* `Papers.arxiv_2310_05351.oneVsRestDist_crossPolytopeOB`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_crossPolytopeOB`,
  `Papers.arxiv_2310_05351.isSoftmaxCode_crossPolytopeOB`,
  `Papers.arxiv_2310_05351.no_softmaxRattler_crossPolytopeOB`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_eq_one_of_isSoftmaxCode_of_between`,
  `Papers.arxiv_2310_05351.crossPolytope_softmaxCode_of_between`.

## Source correspondence

* Appendix A: `caratheodory_fin_euclidean`.
* Section 3.2 (, bullet 3) & Appendix C.4:
  `IsCrossPolytopeSubset`, `rhoOneVsRest_le_one_of_succ_succ_le`, `crossPolytopeOB`,
  `crossPolytope_softmaxCode_of_between`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

private abbrev obV {d K : ℕ} (W : OB d K) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (W k : EuclideanSpace ℝ (Fin d))

/-- Carathéodory's theorem on `EuclideanSpace ℝ (Fin d)`: every point `v` in the convex hull of
a set `S ⊆ EuclideanSpace ℝ (Fin d)` lies in the convex hull of a finite subset `t ⊆ S` with
`t.card ≤ d + 1`. -/
theorem caratheodory_fin_euclidean {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ convexHull ℝ S) :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin d))),
      (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      t.card ≤ d + 1 ∧
      v ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [convexHull_eq_union] at hv
  simp only [Set.mem_iUnion, exists_prop] at hv
  obtain ⟨t, ht_sub, ht_ind, hv_t⟩ := hv
  have ht_card : t.card ≤ d + 1 := by
    have h1 := AffineIndependent.card_le_finrank_succ ht_ind
    simp only [Fintype.card_coe] at h1
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin d))))
    rw [finrank_euclideanSpace_fin] at h2
    omega
  exact ⟨t, ht_sub, ht_card, hv_t⟩

/-- Predicate asserting that `W : OB d K` consists of `K` distinct vertices of a cross-polytope
`{±b_i | i ∈ Fin d}` for some orthonormal basis `b` of `EuclideanSpace ℝ (Fin d)`. -/
def IsCrossPolytopeSubset {d K : ℕ} (W : OB d K) : Prop :=
  ∃ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (f : Fin K → Fin d) (s : Fin K → ℝ), Function.Injective W ∧ (∀ k, s k = 1 ∨ s k = -1) ∧
    (∀ k, (W k : EuclideanSpace ℝ (Fin d)) = s k • b (f k))

/-- Definitional unfolding of `IsCrossPolytopeSubset`. -/
theorem isCrossPolytopeSubset_def {d K : ℕ} (W : OB d K) :
    IsCrossPolytopeSubset W ↔
      ∃ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
        (f : Fin K → Fin d) (s : Fin K → ℝ), Function.Injective W ∧
        (∀ k, s k = 1 ∨ s k = -1) ∧
        (∀ k, (W k : EuclideanSpace ℝ (Fin d)) = s k • b (f k)) := Iff.rfl

/-- Characterization of `IsCrossPolytopeSubset`. -/
@[simp, grind =]
theorem isCrossPolytopeSubset_iff {d K : ℕ} {W : OB d K} :
    IsCrossPolytopeSubset W ↔
      ∃ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
        (f : Fin K → Fin d) (s : Fin K → ℝ), Function.Injective W ∧
        (∀ k, s k = 1 ∨ s k = -1) ∧
        (∀ k, (W k : EuclideanSpace ℝ (Fin d)) = s k • b (f k)) := Iff.rfl

private lemma inner_self_sub_le_norm {d K : ℕ} (W : OB d K) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪obV W k, obV W k - v⟫ ≤ ‖obV W k - v‖ :=
  (by simpa [ob_norm_eq_one W k, one_mul] using real_inner_le_norm (obV W k) (obV W k - v))
private lemma erase_sum_eq_one {K : ℕ} (w : Fin K → ℝ) (k : Fin K)
    (hwk : w k = 0) (hw_sum : ∑ j : Fin K, w j = 1) : ∑ j ∈ Finset.univ.erase k, w j = 1 :=
  (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_add] at hw_sum; exact hw_sum)
private lemma convexComb_two_mem_otherWeightsHull {d K : ℕ} (W : OB d K)
    {k j₁ j₂ : Fin K} (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    w₁ • obV W j₁ + w₂ • obV W j₂ ∈ otherWeightsHull W k := by
  rw [otherWeightsHull_def]; refine convex_convexHull ℝ _ ?_ ?_ hw₁ hw₂ hw
  · exact subset_convexHull ℝ _ ⟨j₁, Finset.mem_erase.2 ⟨hj₁, Finset.mem_univ _⟩, rfl⟩
  · exact subset_convexHull ℝ _ ⟨j₂, Finset.mem_erase.2 ⟨hj₂, Finset.mem_univ _⟩, rfl⟩
private lemma inf'_eq_const_of_forall {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x = c) : s.inf' hs f = c :=
  le_antisymm (by obtain ⟨x₀, hx₀⟩ := hs; exact (Finset.inf'_le f hx₀).trans_eq (h x₀ hx₀))
    (Finset.le_inf' hs _ fun x hx ↦ (h x hx).ge)
/-! ### 4. Overcomplete Regime `K ≥ d + 2` & Cross-Polytope Window `d + 1 < K ≤ 2 * d` -/

/-- Overcomplete one-vs-rest upper bound: when `1 ≤ d` and `d + 2 ≤ K`, every `W : OB d K`
satisfies `rhoOneVsRest W ≤ 1`, and equality `rhoOneVsRest W = 1` implies
`0 ∈ convexHull ℝ (Set.range fun j ↦ (W j : EuclideanSpace ℝ (Fin d)))`. -/
theorem rhoOneVsRest_le_one_of_succ_succ_le {d K : ℕ} (hd : 1 ≤ d) (hK : d + 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W ≤ 1 ∧ (rhoOneVsRest W = 1 → (0 : EuclideanSpace ℝ (Fin d)) ∈
          convexHull ℝ (Set.range fun j : Fin K ↦ (W j : EuclideanSpace ℝ (Fin d)))) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range fun j : Fin K ↦ obV W j
  have hS_ne : S.Nonempty := ⟨obV W ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hC_conv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  obtain ⟨v, hv_mem, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hS_ne.convexHull
    ((Set.finite_range fun j : Fin K ↦ obV W j).isCompact_convexHull (𝕜 := ℝ)).isComplete
    hC_conv (0 : EuclideanSpace ℝ (Fin d))
  have hinner_ge : ∀ y ∈ convexHull ℝ S, ‖v‖ ^ 2 ≤ ⟪y, v⟫ := fun y hy ↦ by
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hC_conv hv_mem).1 hv_min y hy
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      (real_inner_comm v y).symm] at h1; linarith
  obtain ⟨t, ht_sub, ht_card, hv_t⟩ := caratheodory_fin_euclidean hv_mem
  have hex_idx : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ t → ∃ j : Fin K, obV W j = x :=
    fun x hx ↦ ht_sub hx
  choose idx hidx using hex_idx
  let J : Finset (Fin K) := t.attach.image fun x ↦ idx x.1 x.2
  have hJ_card : J.card ≤ d + 1 := (Finset.card_image_le).trans (by simpa using ht_card)
  have hex_k : ∃ k : Fin K, k ∉ J := by
    by_contra hnot; push Not at hnot
    have hK_le := Finset.card_le_card (fun k _ ↦ hnot k : (Finset.univ : Finset (Fin K)) ⊆ J)
    rw [Finset.card_univ, Fintype.card_fin] at hK_le; omega
  obtain ⟨k, hk_notMem⟩ := hex_k; have ht_sub_other : (t : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (fun j : Fin K ↦ obV W j) '' ↑(Finset.univ.erase k) := fun x hx ↦
    ⟨idx x hx, Finset.mem_erase.2 ⟨fun heq ↦ hk_notMem
      (heq ▸ Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach t ⟨x, hx⟩, rfl⟩),
      Finset.mem_univ _⟩, hidx x hx⟩
  have hv_other : v ∈ otherWeightsHull W k :=
    (by rw [otherWeightsHull_def]; exact convexHull_mono ht_sub_other hv_t)
  have hWk_v : ‖v‖ ^ 2 ≤ ⟪obV W k, v⟫ := hinner_ge (obV W k) (subset_convexHull ℝ S ⟨k, rfl⟩)
  have hdist_sq : ‖obV W k - v‖ ^ 2 ≤ 1 - ‖v‖ ^ 2 :=
    (by rw [norm_sub_sq_real, ob_norm_eq_one W k]; linarith)
  have hdist_le : ‖obV W k - v‖ ≤ 1 := (abs_le_of_sq_le_sq'
    (by linarith [sq_nonneg ‖v‖] : ‖obV W k - v‖ ^ 2 ≤ 1 ^ 2) zero_le_one).2
  refine ⟨(rhoOneVsRest_le W k).trans ((oneVsRestDist_le_norm_sub hv_other).trans hdist_le),
    fun hrho_eq ↦ ?_⟩
  have h1_le : 1 ≤ ‖obV W k - v‖ :=
    hrho_eq.symm.trans_le ((rhoOneVsRest_le W k).trans (oneVsRestDist_le_norm_sub hv_other))
  have h1_sq : 1 ≤ ‖obV W k - v‖ ^ 2 := (by nlinarith)
  have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
  exact hv0 ▸ hv_mem

/-- Explicit cross-polytope configuration `crossPolytopeOB` in `OB d K` when `d + 1 < K ≤ 2 * d`:
the first `d` classes are `+e_0, ..., +e_{d-1}` and the remaining `K - d` classes are
`-e_0, ..., -e_{K - d - 1}`. -/
noncomputable def crossPolytopeOB {d K : ℕ} (_hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) : OB d K :=
  fun k ↦ ⟨if h : k.1 < d then EuclideanSpace.single ⟨k.1, h⟩ (1 : ℝ)
      else -EuclideanSpace.single ⟨k.1 - d, by omega⟩ (1 : ℝ), by split_ifs <;> simp⟩

/-- Underlying vector of `crossPolytopeOB hKd1 hK2d k`. -/
@[simp, grind =]
theorem crossPolytopeOB_coe {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) (k : Fin K) :
    (crossPolytopeOB hKd1 hK2d k : EuclideanSpace ℝ (Fin d)) =
      if h : k.1 < d then EuclideanSpace.single ⟨k.1, h⟩ (1 : ℝ)
      else -EuclideanSpace.single ⟨k.1 - d, by omega⟩ (1 : ℝ) := rfl

/-- `crossPolytopeOB hKd1 hK2d` is a valid cross-polytope subset (`IsCrossPolytopeSubset`). -/
theorem isCrossPolytopeSubset_crossPolytopeOB {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) :
    IsCrossPolytopeSubset (crossPolytopeOB hKd1 hK2d) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin K → Fin d := fun k ↦ if h : k.1 < d then ⟨k.1, h⟩ else ⟨k.1 - d, by omega⟩
  let s : Fin K → ℝ := fun k ↦ if k.1 < d then 1 else -1
  refine ⟨b, f, s, ?_, fun k ↦ by dsimp only [s]; split_ifs <;> simp,
    fun k ↦ by
      dsimp only [crossPolytopeOB, b, f, s]
      split_ifs <;> simp [EuclideanSpace.basisFun_apply]⟩
  intro k₁ k₂ hW; have hk1_lt : k₁.1 < K := k₁.isLt; have hk2_lt : k₂.1 < K := k₂.isLt
  have hvec := congrArg Subtype.val hW; dsimp only [crossPolytopeOB] at hvec
  by_cases h1 : k₁.1 < d
  · rw [dite_eq_left h1] at hvec
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨k₁.1, h1⟩) hvec
    split_ifs at hc with h2 <;> simp only [PiLp.neg_apply, PiLp.single_apply, ite_true] at hc
    · by_contra hne
      have hne' : (⟨k₂.1, h2⟩ : Fin d) ≠ ⟨k₁.1, h1⟩ := fun h ↦ hne (Fin.ext (Fin.mk.inj h).symm)
      rw [ite_eq_right hne'.symm] at hc; norm_num at hc
    · split_ifs at hc <;> norm_num at hc
  · rw [dite_eq_right h1] at hvec
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨k₁.1 - d, by omega⟩) hvec
    split_ifs at hc with h2 <;> simp only [PiLp.neg_apply, PiLp.single_apply, ite_true] at hc
    · split_ifs at hc <;> norm_num at hc
    · by_contra hne
      have hne' : (⟨k₂.1 - d, by omega⟩ : Fin d) ≠ ⟨k₁.1 - d, by omega⟩ :=
        fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega))
      rw [ite_eq_right hne'.symm] at hc; norm_num at hc

/-- Every vertex of any `W : OB d K` satisfying `IsCrossPolytopeSubset W` (`d + 1 < K`) has
one-vs-rest distance `1` (since `0 ∈ otherWeightsHull W k` by the pigeonhole principle). -/
theorem oneVsRestDist_of_isCrossPolytopeSubset {d K : ℕ} (hKd1 : d + 1 < K) {W : OB d K}
    (hCP : IsCrossPolytopeSubset W) (k : Fin K) :
    oneVsRestDist W k = 1 := by
  obtain ⟨b, f, s, hinj, hs, hW⟩ := hCP; have hK2 : 2 ≤ K := (by omega)
  have hupper : oneVsRestDist W k ≤ 1 := by
    have hcard_lt : (Finset.univ : Finset (Fin d)).card < (Finset.univ.erase k).card :=
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega)
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12, hf_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun j _ ↦ Finset.mem_univ (f j))
    have hs_add : s j₁ + s j₂ = 0 := by
      have hne : s j₁ ≠ s j₂ := fun hseq ↦ hj12 (hinj (by
        ext i; change obV W j₁ i = obV W j₂ i; rw [obV, obV, hW j₁, hW j₂, hseq, hf_eq]))
      rcases hs j₁ with h1 | h1 <;> rcases hs j₂ with h2 | h2 <;> simp_all
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ otherWeightsHull W k := by
      rw [show (0 : EuclideanSpace ℝ (Fin d)) = (1 / 2 : ℝ) • obV W j₁ + (1 / 2 : ℝ) • obV W j₂ by
        rw [obV, obV, hW j₁, hW j₂, hf_eq, ← smul_add, ← add_smul, hs_add, zero_smul, smul_zero]]
      exact convexComb_two_mem_otherWeightsHull W
        (Finset.mem_erase.1 hj₁).1 (Finset.mem_erase.1 hj₂).1
        (by norm_num) (by norm_num) (by norm_num)
    have hle := oneVsRestDist_le_norm_sub hzero_mem; rwa [sub_zero, ob_norm_eq_one W k] at hle
  have hlower : 1 ≤ oneVsRestDist W k := by
    rw [le_oneVsRestDist_iff hK2]; intro y hy
    obtain ⟨w, hw_nn, hwk, _, rfl⟩ := (mem_otherWeightsHull_iff W k).1 hy
    have hpair_nonpos : ∀ j ∈ Finset.univ.erase k, ⟪obV W k, obV W j⟫ ≤ 0 := fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      rw [obV, obV, hW k, hW j, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.1 b.orthonormal]
      by_cases hfkj : f k = f j
      · have hs_ne : s k ≠ s j := fun hseq ↦ hjk.symm (hinj (by
          ext i; change obV W k i = obV W j i; rw [obV, obV, hW k, hW j, hseq, hfkj]))
        rw [ite_eq_left hfkj]; rcases hs k with h1 | h1 <;> rcases hs j with h2 | h2 <;> simp_all
      · rw [ite_eq_right hfkj]; simp
    have hinner_y : ⟪obV W k, ∑ j : Fin K, w j • obV W j⟫ ≤ 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_smul, zero_add, inner_sum]
      exact Finset.sum_nonpos fun j hj ↦ by
        rw [real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (hw_nn j) (hpair_nonpos j hj)
    have hcs := inner_self_sub_le_norm W k (∑ j : Fin K, w j • obV W j)
    rw [inner_sub_right, ob_inner_self_eq_one W k] at hcs; linarith
  exact le_antisymm hupper hlower

/-- Any `W : OB d K` satisfying `IsCrossPolytopeSubset W` (`d + 1 < K`) has
`rhoOneVsRest W = 1`. -/
theorem rhoOneVsRest_of_isCrossPolytopeSubset {d K : ℕ} (hKd1 : d + 1 < K) {W : OB d K}
    (hCP : IsCrossPolytopeSubset W) : rhoOneVsRest W = 1 := by
  have hK2 : 2 ≤ K := (by omega); rw [rhoOneVsRest_eq_inf' hK2]
  exact inf'_eq_const_of_forall ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦
    oneVsRestDist_of_isCrossPolytopeSubset hKd1 hCP k

/-- Any `W : OB d K` satisfying `IsCrossPolytopeSubset W` (`d + 1 < K`) is a Softmax Code. -/
theorem isSoftmaxCode_of_isCrossPolytopeSubset {d K : ℕ} (hKd1 : d + 1 < K) {W : OB d K}
    (hCP : IsCrossPolytopeSubset W) : IsSoftmaxCode W := by
  have hrho := rhoOneVsRest_of_isCrossPolytopeSubset hKd1 hCP; obtain ⟨_, f, _, _, _, _⟩ := hCP
  rw [isSoftmaxCode_iff]
  intro W'; rw [hrho]
  exact (rhoOneVsRest_le_one_of_succ_succ_le (Fin.pos (f ⟨0, by omega⟩)) (by omega) W').1

/-- Any `W : OB d K` satisfying `IsCrossPolytopeSubset W` (`d + 1 < K`) has no rattlers. -/
theorem no_softmaxRattler_of_isCrossPolytopeSubset {d K : ℕ} (hKd1 : d + 1 < K) {W : OB d K}
    (hCP : IsCrossPolytopeSubset W) (k : Fin K) : ¬ IsSoftmaxRattler W k := by
  rw [isSoftmaxRattler_iff, rhoOneVsRest_of_isCrossPolytopeSubset hKd1 hCP,
    oneVsRestDist_of_isCrossPolytopeSubset hKd1 hCP k]
  exact not_not.mpr rfl

/-- Every vertex of `crossPolytopeOB hKd1 hK2d` (`d + 1 < K ≤ 2 * d`) has one-vs-rest distance
`1`. -/
theorem oneVsRestDist_crossPolytopeOB {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d)
    (k : Fin K) : oneVsRestDist (crossPolytopeOB hKd1 hK2d) k = 1 :=
  oneVsRestDist_of_isCrossPolytopeSubset hKd1 (isCrossPolytopeSubset_crossPolytopeOB hKd1 hK2d) k

/-- Global one-vs-rest margin of `crossPolytopeOB hKd1 hK2d` (`d + 1 < K ≤ 2 * d`) equals `1`. -/
theorem rhoOneVsRest_crossPolytopeOB {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) :
    rhoOneVsRest (crossPolytopeOB hKd1 hK2d) = 1 :=
  rhoOneVsRest_of_isCrossPolytopeSubset hKd1 (isCrossPolytopeSubset_crossPolytopeOB hKd1 hK2d)

/-- `crossPolytopeOB hKd1 hK2d` (`d + 1 < K ≤ 2 * d`) is a Softmax Code. -/
theorem isSoftmaxCode_crossPolytopeOB {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) :
    IsSoftmaxCode (crossPolytopeOB hKd1 hK2d) :=
  isSoftmaxCode_of_isCrossPolytopeSubset hKd1 (isCrossPolytopeSubset_crossPolytopeOB hKd1 hK2d)

/-- `crossPolytopeOB hKd1 hK2d` (`d + 1 < K ≤ 2 * d`) has no rattlers. -/
theorem no_softmaxRattler_crossPolytopeOB {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d)
    (k : Fin K) : ¬ IsSoftmaxRattler (crossPolytopeOB hKd1 hK2d) k :=
  no_softmaxRattler_of_isCrossPolytopeSubset hKd1
    (isCrossPolytopeSubset_crossPolytopeOB hKd1 hK2d) k

/-- Every Softmax Code `WStar : OB d K` in the window `d + 1 < K ≤ 2 * d` achieves
`rhoOneVsRest WStar = 1`. -/
theorem rhoOneVsRest_eq_one_of_isSoftmaxCode_of_between {d K : ℕ}
    (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) {WStar : OB d K} (hSC : IsSoftmaxCode WStar) :
    rhoOneVsRest WStar = 1 := by
  refine le_antisymm (rhoOneVsRest_le_one_of_succ_succ_le (by omega) (by omega) WStar).1 ?_
  rw [← rhoOneVsRest_crossPolytopeOB hKd1 hK2d]; exact hSC (crossPolytopeOB hKd1 hK2d)

/-- Cross-polytope window characterization (`d + 1 < K ≤ 2 * d`):
1. Every Softmax Code `WStar : OB d K` satisfies `rhoOneVsRest WStar = 1`.
2. There exists a rattler-free Softmax Code `W : OB d K` formed by `K` vertices of the
   cross-polytope (`IsCrossPolytopeSubset W`) achieving `rhoOneVsRest W = 1`. -/
theorem crossPolytope_softmaxCode_of_between {d K : ℕ} (hKd1 : d + 1 < K) (hK2d : K ≤ 2 * d) :
    (∀ {WStar : OB d K}, IsSoftmaxCode WStar → rhoOneVsRest WStar = 1) ∧
    (∃ W : OB d K, IsCrossPolytopeSubset W ∧ IsSoftmaxCode W ∧ rhoOneVsRest W = 1 ∧
      ∀ k : Fin K, ¬ IsSoftmaxRattler W k) :=
  ⟨fun hSC ↦ rhoOneVsRest_eq_one_of_isSoftmaxCode_of_between hKd1 hK2d hSC,
    ⟨crossPolytopeOB hKd1 hK2d, isCrossPolytopeSubset_crossPolytopeOB hKd1 hK2d,
      isSoftmaxCode_crossPolytopeOB hKd1 hK2d, rhoOneVsRest_crossPolytopeOB hKd1 hK2d,
      no_softmaxRattler_crossPolytopeOB hKd1 hK2d⟩⟩


end Papers.arxiv_2310_05351
