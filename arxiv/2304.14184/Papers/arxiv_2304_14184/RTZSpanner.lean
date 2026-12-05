module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2304_14184.Defs

import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Roditty–Thorup–Zwick Hierarchy, Bunches, Clusters, and Compatible Spanner

Self-contained deterministic construction of the Roditty–Thorup–Zwick hierarchy
$V = A_0 \supseteq A_1 \supseteq \dots \supseteq A_{k-1} \supseteq A_k = \emptyset$, bunches
$B(v)$, clusters $C(x)$, rooted cluster shortest-path trees $T(x)$, and weighted spanner
$S = \bigcup_{x \in V} T(x)$ using `CslibFrontier`'s greedy set cover
(`Cslib.Algorithms.Lean.SetCover.greedy`).

## Main definitions

* `Papers.arxiv_2304_14184.edgeCard`, `vertDeg`: edge count and vertex degree on finite graphs.
* `Papers.arxiv_2304_14184.bunchCap`: deterministic per-level bunch cap
  $\max(1, \lceil n^{1/k} H_n \rceil)$.
* `Papers.arxiv_2304_14184.rtzHierarchy`, `rtzDist`, `rtzBunch`, `rtzWitness`, `rtzCluster`,
  `rtzClusterTree`, `rtzSpanner`: hierarchy, distances, bunches, witnesses, clusters, and spanner.

## Main results

* `Papers.arxiv_2304_14184.rtzHierarchy_card_le`: $|A_i| \le n^{1 - i/k}$.
* `Papers.arxiv_2304_14184.card_rtzBunch_le`: $|B(v)| \le k \cdot \mathrm{bunchCap}(n, k)$.
* `Papers.arxiv_2304_14184.rtzWitness_spec`: $p_i(v) \in A_i \cap B(v)$ attains $r_i(v)$.
* `Papers.arxiv_2304_14184.wdist_rtzSpanner_le_of_common_bunch`: common bunch witness gives
  $d_S(u, v) \le d_G(u, x) + d_G(v, x)$.
* `Papers.arxiv_2304_14184.rtzSpanner_edgeCard_le`: $|E(S)| \le k n \cdot \mathrm{bunchCap}(n,k)$.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

variable {V : Type u}

/-! ### Graph size helpers and deterministic bunch cap -/

/-- Number of edges of a finite simple graph. -/
noncomputable def edgeCard [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.edgeFinset.card

/-- Semantic characterization of `edgeCard` as `G.edgeFinset.card`. -/
theorem edgeCard_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCard G = G.edgeFinset.card := by
  classical
  unfold edgeCard
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Degree of a vertex in a finite simple graph. -/
noncomputable def vertDeg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v

/-- Handshaking lemma in terms of `vertDeg` and `edgeCard`. -/
theorem sum_vertDeg_eq_two_mul_edgeCard [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, vertDeg G v = 2 * edgeCard G := by
  classical
  simpa [vertDeg, edgeCard] using G.sum_degrees_eq_twice_card_edges

/-- Subgraph monotonicity for `edgeCard`. -/
theorem edgeCard_mono [Fintype V] {H G : SimpleGraph V} (h : H ≤ G) :
    edgeCard H ≤ edgeCard G := by
  classical
  refine Finset.card_le_card fun e he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono h he

/-- Per-level deterministic bunch-size cap `max 1 ⌈n ^ (1 / k) * H_n⌉₊`. -/
noncomputable def bunchCap (n k : ℕ) : ℕ :=
  max 1 ⌈(n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ)⌉₊

/-- `bunchCap n k` is always at least `1`. -/
theorem one_le_bunchCap (n k : ℕ) : 1 ≤ bunchCap n k :=
  le_max_left _ _

/-- `bunchCap n k` is always strictly positive. -/
theorem bunchCap_pos (n k : ℕ) : 0 < bunchCap n k :=
  one_le_bunchCap n k

/-- `n ^ (1 / k) * H_n ≤ bunchCap n k`. -/
theorem rpow_mul_harmonic_le_bunchCap (n k : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) ≤ (bunchCap n k : ℝ) := by
  have h1 : (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) ≤
      (⌈(n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈(n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ)⌉₊ : ℝ) ≤ (bunchCap n k : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact h1.trans h2

/-- When `1 ≤ n`, `n ^ (1 / k) ≤ bunchCap n k`. -/
theorem rpow_le_bunchCap {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / k) ≤ (bunchCap n k : ℝ) := by
  have hH : (1 : ℝ) ≤ (harmonic n : ℝ) := by
    have h1 : harmonic 1 ≤ harmonic n := harmonic_mono hn
    have h1' : (harmonic 1 : ℝ) ≤ (harmonic n : ℝ) := by exact_mod_cast h1
    simpa [harmonic] using h1'
  have hr : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / k) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc (n : ℝ) ^ ((1 : ℝ) / k)
      = (n : ℝ) ^ ((1 : ℝ) / k) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) := mul_le_mul_of_nonneg_left hH hr
    _ ≤ (bunchCap n k : ℝ) := rpow_mul_harmonic_le_bunchCap n k

/-- Logarithmic upper bound `bunchCap n k ≤ n ^ (1 / k) * (1 + log n) + 1`. -/
theorem bunchCap_le_rpow_mul_one_add_log_add_one (n k : ℕ) :
    (bunchCap n k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) + 1 := by
  have hH : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hr : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / k) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hH0 : 0 ≤ (harmonic n : ℝ) := by exact_mod_cast harmonic_nonneg n
  have hprod0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) := mul_nonneg hr hH0
  have hceil : (⌈(n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ)⌉₊ : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hprod0).le
  have hprod_le : (n : ℝ) ^ ((1 : ℝ) / k) * (harmonic n : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) := mul_le_mul_of_nonneg_left hH hr
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) + 1 := by
    have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) := hprod0.trans hprod_le
    linarith
  unfold bunchCap
  push_cast
  exact max_le h1 (by linarith)

/-- Simplified bound `bunchCap n k ≤ 2 * n ^ (1 / k) * (1 + log n)` for `1 ≤ n`. -/
theorem bunchCap_le_two_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (bunchCap n k : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) := by
  have hbase := bunchCap_le_rpow_mul_one_add_log_add_one n k
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) := Real.one_le_rpow hn1 (by positivity)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) * (1 + Real.log n) := by nlinarith
  linarith

/-! ### Deterministic Roditty–Thorup–Zwick hierarchy via greedy set cover -/

section RTZHierarchy

private noncomputable def canonIdx (V : Type u) [Fintype V] : V ≃ Fin (Fintype.card V) := by
  classical exact Fintype.equivFin V

variable [Fintype V]

private def distLt (G : SimpleGraph V) (w : V → V → ℝ≥0) (v x y : V) : Prop :=
  wdist G w v x < wdist G w v y ∨
    (wdist G w v x = wdist G w v y ∧ canonIdx V x < canonIdx V y)

private theorem distLt_irrefl (G : SimpleGraph V) (w : V → V → ℝ≥0) (v x : V) :
    ¬ distLt G w v x x := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

private theorem distLt_trans (G : SimpleGraph V) (w : V → V → ℝ≥0) {v x y z : V}
    (h1 : distLt G w v x y) (h2 : distLt G w v y z) : distLt G w v x z := by
  rcases h1 with hlt1 | ⟨heq1, hidx1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h2 with hlt2 | ⟨heq2, hidx2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, lt_trans hidx1 hidx2⟩

private theorem distLt_trichotomous (G : SimpleGraph V) (w : V → V → ℝ≥0) (v x y : V)
    (hne : x ≠ y) : distLt G w v x y ∨ distLt G w v y x := by
  rcases lt_trichotomy (wdist G w v x) (wdist G w v y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hidx_ne : canonIdx V x ≠ canonIdx V y := fun h ↦ hne ((canonIdx V).injective h)
    rcases lt_or_gt_of_ne hidx_ne with h1 | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inr (Or.inl hgt)

private noncomputable def distRank (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (A : Finset V) (v x : V) : ℕ := by
  classical exact (A.filter (fun y ↦ distLt G w v y x)).card

private noncomputable def closestSub (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (A : Finset V) (v : V) (s : ℕ) : Finset V := by
  classical exact A.filter (fun x ↦ distRank G w A v x < s)

private theorem distRank_lt_of_distLt (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (A : Finset V) (v : V) {x y : V} (hx : x ∈ A) (hxy : distLt G w v x y) :
    distRank G w A v x < distRank G w A v y := by
  classical
  unfold distRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩,
      fun h ↦ distLt_irrefl G w v x (Finset.mem_filter.mp h).2⟩
  · intro z hz
    obtain ⟨hzA, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzA, distLt_trans G w hzx hxy⟩

private theorem closestSub_subset (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (A : Finset V) (v : V) (s : ℕ) : closestSub G w A v s ⊆ A := by
  classical exact Finset.filter_subset _ _

private theorem mem_closestSub_of_wdist_lt (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {A : Finset V} {v x z : V} {s : ℕ}
    (hx : x ∈ A) (hz : z ∈ closestSub G w A v s) (hlt : wdist G w v x < wdist G w v z) :
    x ∈ closestSub G w A v s := by
  classical
  have hzrank : distRank G w A v z < s := (Finset.mem_filter.mp hz).2
  have hlt' : distRank G w A v x < distRank G w A v z :=
    distRank_lt_of_distLt G w A v hx (Or.inl hlt)
  exact Finset.mem_filter.mpr ⟨hx, lt_trans hlt' hzrank⟩

private theorem card_closestSub_eq (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (A : Finset V) (v : V) {s : ℕ} (hs : s ≤ A.card) :
    (closestSub G w A v s).card = s := by
  classical
  have hinj : Set.InjOn (distRank G w A v) (A : Set V) := by
    intro x hx y hy heq
    by_contra hne
    rcases distLt_trichotomous G w v x y hne with h1 | h2
    · exact ne_of_lt (distRank_lt_of_distLt G w A v hx h1) heq
    · exact ne_of_gt (distRank_lt_of_distLt G w A v hy h2) heq
  have hsub : A.image (distRank G w A v) ⊆ Finset.range A.card := by
    intro r hr
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range]
    unfold distRank
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, hxA, fun h ↦ distLt_irrefl G w v x (Finset.mem_filter.mp h).2⟩
  have himg_eq : A.image (distRank G w A v) = Finset.range A.card := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hfilt_img : (closestSub G w A v s).image (distRank G w A v) = Finset.range s := by
    ext r
    simp only [closestSub, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hr
      have hr' : r ∈ Finset.range A.card := Finset.mem_range.mpr (lt_of_lt_of_le hr hs)
      rw [← himg_eq, Finset.mem_image] at hr'
      obtain ⟨x, hxA, hrx⟩ := hr'
      exact ⟨x, ⟨hxA, hrx.symm ▸ hr⟩, hrx⟩
  have hcard := congrArg Finset.card hfilt_img
  rw [Finset.card_image_of_injOn (hinj.mono (closestSub_subset G w A v s)),
    Finset.card_range] at hcard
  exact hcard

/-- One deterministic greedy hitting-set step from `A` to the next hierarchy level via
`Cslib.Algorithms.Lean.SetCover.greedy`. -/
private noncomputable def rtzStep (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (s : ℕ) (A : Finset V) : Finset V := by
  classical
  exact if A.card ≤ s then ∅ else
    let S : V → Finset V := fun x ↦ Finset.univ.filter (fun v ↦ x ∈ closestSub G w A v s)
    (Cslib.Algorithms.Lean.SetCover.greedy S (fun _ : V ↦ (1 : ℝ)) A.toList Finset.univ).toFinset

private theorem rtzStep_subset (G : SimpleGraph V) (w : V → V → ℝ≥0) (s : ℕ) (A : Finset V) :
    rtzStep G w s A ⊆ A := by
  classical
  unfold rtzStep
  split_ifs
  · exact Finset.empty_subset _
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_toList.mp (Cslib.Algorithms.Lean.SetCover.greedy_subset hx)

private theorem rtzStep_hits (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {s : ℕ} (hs : 1 ≤ s) {A : Finset V} (hgt : s < A.card) (v : V) :
    ∃ z ∈ rtzStep G w s A, z ∈ closestSub G w A v s := by
  classical
  unfold rtzStep
  simp only [not_le.mpr hgt, ↓reduceIte]
  let S : V → Finset V := fun x ↦ Finset.univ.filter (fun u ↦ x ∈ closestSub G w A u s)
  have hcov : ∀ u ∈ (Finset.univ : Finset V), ∃ x ∈ A.toList, u ∈ S x := by
    intro u _
    have hcard : (closestSub G w A u s).card = s := card_closestSub_eq G w A u (le_of_lt hgt)
    have hne : (closestSub G w A u s).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_toList.mpr (closestSub_subset G w A u s hx),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨z, hzmem, hzv⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (w := fun _ : V ↦ (1 : ℝ)) hcov v (Finset.mem_univ v)
  exact ⟨z, List.mem_toFinset.mpr hzmem, (Finset.mem_filter.mp hzv).2⟩

private theorem rtzStep_card_le (G : SimpleGraph V) (w : V → V → ℝ≥0)
    {s : ℕ} (hs : 1 ≤ s) (A : Finset V) :
    ((rtzStep G w s A).card : ℝ) ≤
      ((harmonic (Fintype.card V) : ℝ) / (s : ℝ)) * (A.card : ℝ) := by
  classical
  unfold rtzStep
  split_ifs with hle
  · simp only [Finset.card_empty, Nat.cast_zero]
    have hH : 0 ≤ (harmonic (Fintype.card V) : ℝ) := by exact_mod_cast harmonic_nonneg _
    positivity
  · push Not at hle
    let S : V → Finset V := fun x ↦ Finset.univ.filter (fun u ↦ x ∈ closestSub G w A u s)
    let L := Cslib.Algorithms.Lean.SetCover.greedy S (fun _ : V ↦ (1 : ℝ)) A.toList Finset.univ
    have hnodup : L.Nodup := Cslib.Algorithms.Lean.SetCover.nodup_greedy
    have hcard_eq : (L.toFinset.card : ℝ) = (L.map (fun _ : V ↦ (1 : ℝ))).sum := by
      rw [List.toFinset_card_of_nodup hnodup]
      simp
    rw [hcard_eq]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hcov : ∀ u ∈ (Finset.univ : Finset V),
        (1 : ℝ) ≤ ∑ x ∈ A with u ∈ S x, (1 : ℝ) / (s : ℝ) := by
      intro u _
      have hfilt : A.filter (fun x ↦ u ∈ S x) = closestSub G w A u s := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨closestSub_subset G w A u s h, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_closestSub_eq G w A u (le_of_lt hle),
        mul_one_div, div_self (ne_of_gt hs_pos)]
    have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional
      (S := S) (w := fun _ : V ↦ (1 : ℝ)) (J := A.toList) (U := Finset.univ) (C := A)
      (x := fun _ ↦ (1 : ℝ) / (s : ℝ)) (d := Fintype.card V)
      (fun _ _ ↦ zero_le_one)
      (fun j hj ↦ Finset.mem_toList.mpr hj)
      (fun _ _ ↦ by positivity)
      hcov
      (fun j _ ↦ by
        calc (S j ∩ Finset.univ).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = Fintype.card V := Finset.card_univ)
    simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div,
      mul_div_assoc, mul_comm, mul_left_comm] using
      hbound.trans (le_of_eq (by
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul]
        ring))

/-- Deterministic Roditty–Thorup–Zwick hierarchy levels `A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_{k-1} ⊇ A_k = ∅`. -/
noncomputable def rtzHierarchy (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) :
    ℕ → Finset V
  | 0 => Finset.univ
  | i + 1 =>
    if i + 1 < k then
      rtzStep G w (bunchCap (Fintype.card V) k) (rtzHierarchy G w k i)
    else ∅

/-- `A_0 = V`. -/
theorem rtzHierarchy_zero (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) :
    rtzHierarchy G w k 0 = Finset.univ := by rfl

/-- `A_i = ∅` for all `i ≥ k` (assuming `1 ≤ k`). -/
theorem rtzHierarchy_eq_empty {G : SimpleGraph V} {w : V → V → ℝ≥0} {k i : ℕ}
    (hk : 1 ≤ k) (hi : k ≤ i) : rtzHierarchy G w k i = ∅ := by
  cases i with
  | zero => omega
  | succ i' =>
    simp only [rtzHierarchy, show ¬ (i' + 1 < k) by omega, ↓reduceIte]

/-- The hierarchy is nested: `A_{i+1} ⊆ A_i`. -/
theorem rtzHierarchy_antitone_step (G : SimpleGraph V) (w : V → V → ℝ≥0) (k i : ℕ) :
    rtzHierarchy G w k (i + 1) ⊆ rtzHierarchy G w k i := by
  simp only [rtzHierarchy]
  split_ifs
  · exact rtzStep_subset G w _ _
  · exact Finset.empty_subset _

/-- The hierarchy is antitone: `i ≤ j → A_j ⊆ A_i`. -/
theorem rtzHierarchy_anti (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) {i j : ℕ}
    (hij : i ≤ j) : rtzHierarchy G w k j ⊆ rtzHierarchy G w k i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact Finset.Subset.refl _
  | succ j ih =>
    rcases Nat.le_succ_iff.mp hij with hle | rfl
    · exact (rtzHierarchy_antitone_step G w k j).trans (ih hle)
    · exact Finset.Subset.refl _

/-- Level size bound `|A_i| ≤ n ^ (1 - i / k)` for `i < k` and `1 ≤ n`. -/
theorem rtzHierarchy_card_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) {i : ℕ} (hi : i < k) :
    ((rtzHierarchy G w k i).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (1 - (i : ℝ) / (k : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  induction i with
  | zero =>
    simp [rtzHierarchy_zero, n]
  | succ i ih =>
    have hprev := ih (by omega)
    simp only [rtzHierarchy, hi, ↓reduceIte]
    have hstep := rtzStep_card_le G w (one_le_bunchCap n k) (rtzHierarchy G w k i)
    have hs_pos : (0 : ℝ) < (bunchCap n k : ℝ) := by exact_mod_cast bunchCap_pos n k
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hratio : (harmonic n : ℝ) / (bunchCap n k : ℝ) ≤
        ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ := by
      rw [div_le_iff₀ hs_pos, inv_mul_eq_div, le_div_iff₀ hrpow_pos, mul_comm]
      have hcap := rpow_mul_harmonic_le_bunchCap n k
      linarith
    have hmul : ((rtzStep G w (bunchCap n k) (rtzHierarchy G w k i)).card : ℝ) ≤
        ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (1 - (i : ℝ) / (k : ℝ)) := by
      calc ((rtzStep G w (bunchCap n k) (rtzHierarchy G w k i)).card : ℝ)
          ≤ ((harmonic n : ℝ) / (bunchCap n k : ℝ)) * ((rtzHierarchy G w k i).card : ℝ) := hstep
        _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (1 - (i : ℝ) / (k : ℝ)) :=
            mul_le_mul hratio hprev (Nat.cast_nonneg _) (by positivity)
    refine hmul.trans (le_of_eq ?_)
    rw [← Real.rpow_neg (le_of_lt hn_pos), ← Real.rpow_add hn_pos]
    congr 1
    push_cast
    field_simp
    ring

/-! ### Hierarchy distances `r_i(v)`, witnesses `p_i(v)`, bunches `B(v)`, clusters `C(w)` -/

/-- Distance `r_i(v) = d_G(v, A_i) ∈ ℝ≥0∞` from `v` to level `A_i`. -/
noncomputable def rtzDist (G : SimpleGraph V) (w : V → V → ℝ≥0) (k i : ℕ) (v : V) : ℝ≥0∞ :=
  ⨅ x ∈ rtzHierarchy G w k i, wdist G w v x

/-- `r_0(v) = 0`. -/
theorem rtzDist_zero (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (v : V) :
    rtzDist G w k 0 v = 0 := by
  apply le_antisymm _ zero_le
  have hmem : v ∈ rtzHierarchy G w k 0 := Finset.mem_univ v
  exact (biInf_le (fun x ↦ wdist G w v x) hmem).trans (by simp)

/-- `r_i(v) = ⊤` for all `i ≥ k` (when `1 ≤ k`). -/
theorem rtzDist_eq_top_of_ge {G : SimpleGraph V} {w : V → V → ℝ≥0} {k i : ℕ}
    (hk : 1 ≤ k) (hi : k ≤ i) (v : V) : rtzDist G w k i v = ⊤ := by
  simp [rtzDist, rtzHierarchy_eq_empty hk hi]

/-- `r_i(v) ≤ d_G(v, x)` for every `x ∈ A_i`. -/
theorem rtzDist_le_of_mem {G : SimpleGraph V} {w : V → V → ℝ≥0} {k i : ℕ} {v x : V}
    (hx : x ∈ rtzHierarchy G w k i) : rtzDist G w k i v ≤ wdist G w v x :=
  biInf_le (fun y ↦ wdist G w v y) hx

/-- `r_i(v)` is monotone in the level `i`. -/
theorem rtzDist_mono (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) {i j : ℕ}
    (hij : i ≤ j) (v : V) : rtzDist G w k i v ≤ rtzDist G w k j v :=
  le_iInf fun _ ↦ le_iInf fun hx ↦ rtzDist_le_of_mem (rtzHierarchy_anti G w k hij hx)

/-- Triangle inequality for hierarchy distances: `r_i(u) ≤ d_G(u, v) + r_i(v)`. -/
theorem rtzDist_triangle (G : SimpleGraph V) (w : V → V → ℝ≥0) (k i : ℕ) (u v : V) :
    rtzDist G w k i u ≤ wdist G w u v + rtzDist G w k i v := by
  unfold rtzDist
  rw [ENNReal.add_iInf]
  refine le_iInf fun x ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hx ↦ ?_
  exact (biInf_le (fun y ↦ wdist G w u y) hx).trans (wdist_triangle G w u v x)

private theorem exists_attaining_rtzDist (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k i : ℕ) (v : V) (hfin : rtzDist G w k i v < ⊤) :
    ∃ x ∈ rtzHierarchy G w k i, wdist G w v x = rtzDist G w k i v := by
  have hne : (rtzHierarchy G w k i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : rtzDist G w k i v = ⊤ := by simp [rtzDist, hemp]
    exact (ne_of_lt hfin) htop
  obtain ⟨x, hxA, hxmin⟩ := Finset.exists_min_image (rtzHierarchy G w k i) (wdist G w v) hne
  refine ⟨x, hxA, le_antisymm ?_ (rtzDist_le_of_mem hxA)⟩
  exact le_iInf fun y ↦ le_iInf fun hy ↦ hxmin y hy

/-- Level-`i` bunch `B_i(v) = {x ∈ A_i | d_G(v, x) < r_{i+1}(v)}`. -/
noncomputable def rtzBunchLevel (G : SimpleGraph V) (w : V → V → ℝ≥0) (k i : ℕ) (v : V) :
    Finset V := by
  classical exact (rtzHierarchy G w k i).filter (fun x ↦ wdist G w v x < rtzDist G w k (i + 1) v)

/-- Full bunch `B(v) = ⋃_{i < k} B_i(v)`. -/
noncomputable def rtzBunch (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (v : V) : Finset V := by
  classical exact (Finset.range k).biUnion fun i ↦ rtzBunchLevel G w k i v

/-- Characterization of membership in `rtzBunch`. -/
theorem mem_rtzBunch_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {k : ℕ} {v x : V} :
    x ∈ rtzBunch G w k v ↔
      ∃ i < k, x ∈ rtzHierarchy G w k i ∧ wdist G w v x < rtzDist G w k (i + 1) v := by
  classical
  simp [rtzBunch, rtzBunchLevel]

/-- Every vertex in `B(v)` is reachable from `v` (finite distance). -/
theorem wdist_lt_top_of_mem_rtzBunch {G : SimpleGraph V} {w : V → V → ℝ≥0} {k : ℕ} {v x : V}
    (hx : x ∈ rtzBunch G w k v) : wdist G w v x < ⊤ := by
  obtain ⟨_, _, _, hlt⟩ := mem_rtzBunch_iff.mp hx
  exact lt_of_lt_of_le hlt le_top

/-- Each level bunch has size at most `bunchCap n k`. -/
theorem card_rtzBunchLevel_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) {i : ℕ} (hi : i < k) (v : V) :
    (rtzBunchLevel G w k i v).card ≤ bunchCap (Fintype.card V) k := by
  classical
  set s := bunchCap (Fintype.card V) k
  by_cases hle : (rtzHierarchy G w k i).card ≤ s
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hle
  · push Not at hle
    have hi1 : i + 1 < k := by
      by_contra hge
      have hik : i = k - 1 := by omega
      have hcard := rtzHierarchy_card_le G w hk hn hi
      have hexp : (1 : ℝ) - (i : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hi_eq : (i : ℝ) = (k : ℝ) - 1 := by
          rw [hik, Nat.cast_sub hk, Nat.cast_one]
        rw [hi_eq]; field_simp; ring
      rw [hexp] at hcard
      have hs_ge := rpow_le_bunchCap hn k
      have hle' : ((rtzHierarchy G w k i).card : ℝ) ≤ (s : ℝ) := hcard.trans hs_ge
      have : (rtzHierarchy G w k i).card ≤ s := by exact_mod_cast hle'
      omega
    have hstep_eq : rtzHierarchy G w k (i + 1) = rtzStep G w s (rtzHierarchy G w k i) := by
      simp [rtzHierarchy, hi1, s]
    obtain ⟨z, hznext, hzclose⟩ := rtzStep_hits G w (one_le_bunchCap _ _) hle v
    rw [← hstep_eq] at hznext
    have hsub : rtzBunchLevel G w k i v ⊆ closestSub G w (rtzHierarchy G w k i) v s := by
      intro x hx
      obtain ⟨hxA, hxlt⟩ := Finset.mem_filter.mp hx
      have hltz : wdist G w v x < wdist G w v z := lt_of_lt_of_le hxlt (rtzDist_le_of_mem hznext)
      exact mem_closestSub_of_wdist_lt G w hxA hzclose hltz
    exact (Finset.card_le_card hsub).trans
      (le_of_eq (card_closestSub_eq G w (rtzHierarchy G w k i) v (le_of_lt hle)))

/-- Every bunch `B(v)` has size at most `k * bunchCap n k`. -/
theorem card_rtzBunch_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) (v : V) :
    (rtzBunch G w k v).card ≤ k * bunchCap (Fintype.card V) k := by
  classical
  calc (rtzBunch G w k v).card
      ≤ ∑ i ∈ Finset.range k, (rtzBunchLevel G w k i v).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range k, bunchCap (Fintype.card V) k :=
        Finset.sum_le_sum fun i hi ↦ card_rtzBunchLevel_le G w hk hn (Finset.mem_range.mp hi) v
    _ = k * bunchCap (Fintype.card V) k := by simp

/-- Witness `p_i(v) ∈ A_i`: when `r_i(v) < ⊤`, chosen from the maximal level `j ∈ [i, k - 1]`
still achieving `r_j(v) = r_i(v)` so that `p_i(v) ∈ B_j(v) ⊆ B(v)` always holds. -/
noncomputable def rtzWitness (G : SimpleGraph V) (w : V → V → ℝ≥0) (k i : ℕ) (v : V) : V := by
  classical
  exact if h : i < k ∧ rtzDist G w k i v < ⊤ then
    let S : Finset ℕ :=
      (Finset.range k).filter (fun j ↦ i ≤ j ∧ rtzDist G w k j v = rtzDist G w k i v)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, le_rfl, rfl⟩⟩
    let j := S.max' hSne
    have hj_mem : j ∈ S := Finset.max'_mem S hSne
    have hj_eq : rtzDist G w k j v = rtzDist G w k i v := (Finset.mem_filter.mp hj_mem).2.2
    Classical.choose (exists_attaining_rtzDist G w k j v (hj_eq.symm ▸ h.2))
  else v

/-- Fundamental properties of `rtzWitness`: when `i < k` and `r_i(v) < ⊤`, `p_i(v) ∈ A_i`,
`d_G(v, p_i(v)) = r_i(v)`, and `p_i(v) ∈ B(v)`. -/
theorem rtzWitness_spec {G : SimpleGraph V} {w : V → V → ℝ≥0} {k i : ℕ}
    (hk : 1 ≤ k) (hi : i < k) {v : V} (hfin : rtzDist G w k i v < ⊤) :
    rtzWitness G w k i v ∈ rtzHierarchy G w k i ∧
      wdist G w v (rtzWitness G w k i v) = rtzDist G w k i v ∧
      rtzWitness G w k i v ∈ rtzBunch G w k v := by
  classical
  have hcond : i < k ∧ rtzDist G w k i v < ⊤ := ⟨hi, hfin⟩
  let S : Finset ℕ :=
    (Finset.range k).filter (fun j ↦ i ≤ j ∧ rtzDist G w k j v = rtzDist G w k i v)
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, le_rfl, rfl⟩⟩
  let j := S.max' hSne
  have hj_mem : j ∈ S := Finset.max'_mem S hSne
  have h1 := Finset.mem_filter.mp hj_mem
  have hj_lt : j < k := Finset.mem_range.mp h1.1
  have hij : i ≤ j := h1.2.1
  have hj_eq : rtzDist G w k j v = rtzDist G w k i v := h1.2.2
  have hspec := Classical.choose_spec (exists_attaining_rtzDist G w k j v (hj_eq.symm ▸ hfin))
  have hwit : rtzWitness G w k i v =
      Classical.choose (exists_attaining_rtzDist G w k j v (hj_eq.symm ▸ hfin)) := by
    unfold rtzWitness; split_ifs; rfl
  rw [hwit]
  have hmem_Ai : Classical.choose (exists_attaining_rtzDist G w k j v (hj_eq.symm ▸ hfin)) ∈
      rtzHierarchy G w k i := rtzHierarchy_anti G w k hij hspec.1
  have hdist :
      wdist G w v (Classical.choose (exists_attaining_rtzDist G w k j v (hj_eq.symm ▸ hfin))) =
        rtzDist G w k i v := hspec.2.trans hj_eq
  have hstrict : rtzDist G w k j v < rtzDist G w k (j + 1) v := by
    have hle : rtzDist G w k j v ≤ rtzDist G w k (j + 1) v := rtzDist_mono G w k (Nat.le_succ j) v
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    by_cases hj1 : j + 1 < k
    · have hmem1 : j + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, by omega, heq.symm.trans hj_eq⟩
      have hmax : j + 1 ≤ j := Finset.le_max' S (j + 1) hmem1
      omega
    · have htop : rtzDist G w k (j + 1) v = ⊤ := rtzDist_eq_top_of_ge hk (by omega) v
      rw [htop] at heq
      exact (ne_of_lt hfin) (hj_eq.symm.trans heq)
  refine ⟨hmem_Ai, hdist, mem_rtzBunch_iff.mpr ⟨j, hj_lt, hspec.1, ?_⟩⟩
  rw [hspec.2]
  exact hstrict

/-! ### Clusters, rooted shortest-path trees, and the compatible spanner `rtzSpanner` -/

/-- Cluster `C(x) = {v ∈ V | x ∈ B(v)}`. -/
noncomputable def rtzCluster (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (x : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ x ∈ rtzBunch G w k v

/-- Duality `v ∈ C(x) ↔ x ∈ B(v)`. -/
theorem mem_rtzCluster_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {k : ℕ} {x v : V} :
    v ∈ rtzCluster G w k x ↔ x ∈ rtzBunch G w k v := by
  classical simp [rtzCluster]

/-- Double counting: `∑ x, |C(x)| = ∑ v, |B(v)|`. -/
theorem sum_card_rtzCluster (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) :
    ∑ x : V, (rtzCluster G w k x).card = ∑ v : V, (rtzBunch G w k v).card := by
  classical
  calc ∑ x : V, (rtzCluster G w k x).card
      = ∑ x : V, ∑ v : V, if x ∈ rtzBunch G w k v then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [rtzCluster]
    _ = ∑ v : V, ∑ x : V, if x ∈ rtzBunch G w k v then 1 else 0 := Finset.sum_comm
    _ = ∑ v : V, (rtzBunch G w k v).card := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp

/-- Weighted cluster-degree double counting:
`∑ x, ∑ v ∈ C(x), deg_G(v) = ∑ v, |B(v)| * deg_G(v)`. -/
theorem sum_rtzCluster_deg (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) :
    ∑ x : V, ∑ v ∈ rtzCluster G w k x, vertDeg G v =
      ∑ v : V, (rtzBunch G w k v).card * vertDeg G v := by
  classical
  calc ∑ x : V, ∑ v ∈ rtzCluster G w k x, vertDeg G v
      = ∑ x : V, ∑ v : V, if x ∈ rtzBunch G w k v then vertDeg G v else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_filter]; rfl
    _ = ∑ v : V, ∑ x : V, if x ∈ rtzBunch G w k v then vertDeg G v else 0 := Finset.sum_comm
    _ = ∑ v : V, (rtzBunch G w k v).card * vertDeg G v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1; congr 1; ext x; simp

private theorem exists_cluster_parent {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} {x v : V} (hv : v ∈ rtzCluster G w k x) (hne : v ≠ x) :
    ∃ u : V, G.Adj u v ∧ u ∈ rtzCluster G w k x ∧
      wdist G w x u + (w u v : ℝ≥0∞) = wdist G w x v ∧
      wdist G w x u < wdist G w x v := by
  have hxB : x ∈ rtzBunch G w k v := mem_rtzCluster_iff.mp hv
  obtain ⟨i, hi, hxA, hxlt⟩ := mem_rtzBunch_iff.mp hxB
  have hfin : wdist G w v x < ⊤ := lt_of_lt_of_le hxlt le_top
  have hreach : G.Reachable v x := (wdist_lt_top_iff_reachable G w v x).mp hfin
  obtain ⟨p, _, hpshort⟩ := exists_isShortestPath hw hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj p' =>
    have hcons : SimpleGraph.Walk.cons hadj p' =
        (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append p' := rfl
    have hshort_p' : IsShortestPath G w p' := by
      rw [hcons] at hpshort
      exact (isShortestPath_of_append hpshort).2
    have hsum_vx : (w v u : ℝ≥0∞) + wdist G w u x = wdist G w v x := by
      rw [← isShortestPath_iff.mp hpshort, ← isShortestPath_iff.mp hshort_p',
        walkWeight_cons, ENNReal.coe_add]
    have htri : rtzDist G w k (i + 1) v ≤ wdist G w v u + rtzDist G w k (i + 1) u :=
      rtzDist_triangle G w k (i + 1) v u
    have hvu_le : wdist G w v u ≤ (w v u : ℝ≥0∞) := wdist_le_weight_of_adj w hadj
    have hlt_u : wdist G w u x < rtzDist G w k (i + 1) u := by
      have h1 : (w v u : ℝ≥0∞) + wdist G w u x < (w v u : ℝ≥0∞) + rtzDist G w k (i + 1) u := by
        calc (w v u : ℝ≥0∞) + wdist G w u x
            = wdist G w v x := hsum_vx
          _ < rtzDist G w k (i + 1) v := hxlt
          _ ≤ wdist G w v u + rtzDist G w k (i + 1) u := htri
          _ ≤ (w v u : ℝ≥0∞) + rtzDist G w k (i + 1) u := add_le_add_left hvu_le _
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp h1
    have huC : u ∈ rtzCluster G w k x :=
      mem_rtzCluster_iff.mpr (mem_rtzBunch_iff.mpr ⟨i, hi, hxA, hlt_u⟩)
    have hsum_xv : wdist G w x u + (w u v : ℝ≥0∞) = wdist G w x v := by
      rw [wdist_comm hw.symm x u, wdist_comm hw.symm x v, hw.symm u v, add_comm]
      exact hsum_vx
    have hlt_xv : wdist G w x u < wdist G w x v := by
      rw [← hsum_xv]
      have hfin_xu : wdist G w x u ≠ ⊤ := by
        rw [wdist_comm hw.symm]
        exact ne_of_lt (lt_of_lt_of_le hlt_u le_top)
      have hpos_e : (0 : ℝ≥0∞) < (w u v : ℝ≥0∞) := by exact_mod_cast hw.pos hadj.symm
      exact ENNReal.lt_add_right hfin_xu (ne_of_gt hpos_e)
    exact ⟨u, hadj.symm, huC, hsum_xv, hlt_xv⟩

private noncomputable def clusterTreeEdges (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (k : ℕ) (x : V) : Finset (Sym2 V) := by
  classical
  exact if hw : IsPosWeight G w then
    ((rtzCluster G w k x).erase x).attach.image fun ⟨v, hv⟩ ↦
      let hmem := Finset.mem_erase.mp hv
      s(Classical.choose (exists_cluster_parent hw hmem.2 hmem.1), v)
  else ∅

/-- Rooted shortest-path tree `T(x)` spanning cluster `C(x)`. -/
noncomputable def rtzClusterTree (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (x : V) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet (clusterTreeEdges G w k x : Set (Sym2 V))

/-- `T(x) ≤ G`. -/
theorem rtzClusterTree_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) (k : ℕ) (x : V) : rtzClusterTree G w k x ≤ G := by
  classical
  intro a b hab
  have he : s(a, b) ∈ (rtzClusterTree G w k x).edgeSet := hab
  rw [rtzClusterTree, SimpleGraph.edgeSet_fromEdgeSet] at he
  have hmem : s(a, b) ∈ clusterTreeEdges G w k x := he.1
  simp only [clusterTreeEdges, hw, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists] at hmem
  obtain ⟨v, hv, hseq⟩ := hmem
  have hmem' := Finset.mem_erase.mp hv
  have hadj := (Classical.choose_spec (exists_cluster_parent hw hmem'.2 hmem'.1)).1
  have : s(a, b) ∈ G.edgeSet := by rw [← hseq]; exact hadj
  exact this

/-- Each cluster tree `T(x)` has at most `|C(x)|` edges. -/
theorem edgeCard_rtzClusterTree_le (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) (x : V) :
    edgeCard (rtzClusterTree G w k x) ≤ (rtzCluster G w k x).card := by
  classical
  have hsub : (rtzClusterTree G w k x).edgeFinset ⊆ clusterTreeEdges G w k x := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, rtzClusterTree, SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1
  calc edgeCard (rtzClusterTree G w k x)
      ≤ (clusterTreeEdges G w k x).card := Finset.card_le_card hsub
    _ ≤ (rtzCluster G w k x).card := by
        unfold clusterTreeEdges
        split_ifs
        · calc _ ≤ ((rtzCluster G w k x).erase x).attach.card := Finset.card_image_le
            _ = ((rtzCluster G w k x).erase x).card := Finset.card_attach
            _ ≤ (rtzCluster G w k x).card := Finset.card_erase_le
        · simp

/-- `T(x)` preserves exact shortest-path distances from `x` to every vertex `v ∈ C(x)`. -/
theorem wdist_rtzClusterTree_eq {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} {x v : V} (hv : v ∈ rtzCluster G w k x) :
    wdist (rtzClusterTree G w k x) w x v = wdist G w x v := by
  classical
  refine le_antisymm ?_ (wdist_anti (rtzClusterTree_le hw k x) w x v)
  induction hm : ((rtzCluster G w k x).filter (fun y ↦ wdist G w x y < wdist G w x v)).card
      using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases hvx : v = x
    · subst hvx; simp
    · have hv_er : v ∈ (rtzCluster G w k x).erase x := Finset.mem_erase.mpr ⟨hvx, hv⟩
      set u := Classical.choose (exists_cluster_parent hw hv hvx)
      have hspec := Classical.choose_spec (exists_cluster_parent hw hv hvx)
      obtain ⟨hadjG, huC, hsum, hlt⟩ := hspec
      have hcard_lt : ((rtzCluster G w k x).filter (fun y ↦ wdist G w x y < wdist G w x u)).card <
          ((rtzCluster G w k x).filter (fun y ↦ wdist G w x y < wdist G w x v)).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨u, Finset.mem_filter.mpr ⟨huC, hlt⟩,
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro y hy
          obtain ⟨hyC, hylt⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hyC, lt_trans hylt hlt⟩
      have hIH : wdist (rtzClusterTree G w k x) w x u ≤ wdist G w x u :=
        ih _ (hm ▸ hcard_lt) huC rfl
      have hadjT : (rtzClusterTree G w k x).Adj u v := by
        have hmem_e : s(u, v) ∈ clusterTreeEdges G w k x := by
          simp only [clusterTreeEdges, hw, ↓reduceDIte, Finset.mem_image, Finset.mem_attach,
            true_and, Subtype.exists]
          exact ⟨v, hv_er, rfl⟩
        have hne_uv : u ≠ v := hadjG.ne
        have he_set : s(u, v) ∈ (rtzClusterTree G w k x).edgeSet := by
          rw [rtzClusterTree, SimpleGraph.edgeSet_fromEdgeSet]
          exact ⟨hmem_e, by simpa using hne_uv⟩
        exact he_set
      calc wdist (rtzClusterTree G w k x) w x v
          ≤ wdist (rtzClusterTree G w k x) w x u + wdist (rtzClusterTree G w k x) w u v :=
            wdist_triangle _ w x u v
        _ ≤ wdist G w x u + (w u v : ℝ≥0∞) := add_le_add hIH (wdist_le_weight_of_adj w hadjT)
        _ = wdist G w x v := hsum

/-- Compatible weighted `(2k - 1)`-spanner `S = ⋃_{x ∈ V} T(x)` of `(G, w)`. -/
noncomputable def rtzSpanner (G : SimpleGraph V) (w : V → V → ℝ≥0) (k : ℕ) : SimpleGraph V :=
  ⨆ x : V, rtzClusterTree G w k x

/-- `rtzSpanner G w k ≤ G`. -/
theorem rtzSpanner_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) (k : ℕ) : rtzSpanner G w k ≤ G :=
  iSup_le fun x ↦ rtzClusterTree_le hw k x

/-- For every `x ∈ B(v)`, `d_S(v, x) = d_G(v, x)`. -/
theorem wdist_rtzSpanner_eq_of_mem_bunch {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} {v x : V} (hx : x ∈ rtzBunch G w k v) :
    wdist (rtzSpanner G w k) w v x = wdist G w v x := by
  refine le_antisymm ?_ (wdist_anti (rtzSpanner_le hw k) w v x)
  calc wdist (rtzSpanner G w k) w v x
      ≤ wdist (rtzClusterTree G w k x) w v x :=
        wdist_anti (le_iSup (fun y ↦ rtzClusterTree G w k y) x) w v x
    _ = wdist (rtzClusterTree G w k x) w x v := wdist_comm hw.symm v x
    _ = wdist G w x v := wdist_rtzClusterTree_eq hw (mem_rtzCluster_iff.mpr hx)
    _ = wdist G w v x := wdist_comm hw.symm x v

/-- For any common bunch witness `x ∈ B(u) ∩ B(v)`, `d_S(u, v) ≤ d_G(u, x) + d_G(v, x)`. -/
theorem wdist_rtzSpanner_le_of_common_bunch {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {k : ℕ} {u v x : V}
    (hu : x ∈ rtzBunch G w k u) (hv : x ∈ rtzBunch G w k v) :
    wdist (rtzSpanner G w k) w u v ≤ wdist G w u x + wdist G w v x := by
  calc wdist (rtzSpanner G w k) w u v
      ≤ wdist (rtzSpanner G w k) w u x + wdist (rtzSpanner G w k) w x v :=
        wdist_triangle _ w u x v
    _ = wdist (rtzSpanner G w k) w u x + wdist (rtzSpanner G w k) w v x := by
        rw [wdist_comm hw.symm x v]
    _ = wdist G w u x + wdist G w v x := by
        rw [wdist_rtzSpanner_eq_of_mem_bunch hw hu, wdist_rtzSpanner_eq_of_mem_bunch hw hv]

/-- Edge count bound `|E(S)| ≤ ∑ v, |B(v)| ≤ k * n * bunchCap n k`. -/
theorem rtzSpanner_edgeCard_le (G : SimpleGraph V) (w : V → V → ℝ≥0) {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    edgeCard (rtzSpanner G w k) ≤ k * Fintype.card V * bunchCap (Fintype.card V) k := by
  classical
  have hsub : (rtzSpanner G w k).edgeFinset ⊆
      Finset.univ.biUnion (fun x : V ↦ (rtzClusterTree G w k x).edgeFinset) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (rtzSpanner G w k).Adj a b := he
      rw [rtzSpanner, SimpleGraph.iSup_adj] at hadj
      obtain ⟨x, hx⟩ := hadj
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr hx⟩
  calc edgeCard (rtzSpanner G w k)
      ≤ (Finset.univ.biUnion fun x : V ↦ (rtzClusterTree G w k x).edgeFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x : V, edgeCard (rtzClusterTree G w k x) := Finset.card_biUnion_le
    _ ≤ ∑ x : V, (rtzCluster G w k x).card :=
        Finset.sum_le_sum fun x _ ↦ edgeCard_rtzClusterTree_le G w k x
    _ = ∑ v : V, (rtzBunch G w k v).card := sum_card_rtzCluster G w k
    _ ≤ ∑ _v : V, k * bunchCap (Fintype.card V) k :=
        Finset.sum_le_sum fun v _ ↦ card_rtzBunch_le G w hk hn v
    _ = k * Fintype.card V * bunchCap (Fintype.card V) k := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

end RTZHierarchy

end Papers.arxiv_2304_14184
