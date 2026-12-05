module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.MultiWalker.Events
public import Papers.arxiv_2311_08796.MultiWalker.LawInvariance

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Return or Finitely Many New Nodes

Formalization of Lemma `\label{lem:retRootOrFinManyNew}` from Gantert--Michel--Reis
(`arXiv:2311.08796v1`, §4.1): if a $K$-walker interacting edge-reinforced random walk on
$\mathbb{Z}$ starts with all but finitely many initial edge weights equal to $1$, then every
walker $i \in \mathrm{Fin}\,K$ either reaches $0$ or visits only finitely many nodes not
previously visited by any walker, almost surely.

The proof constructs the stopped Davis-type process $M^{(i)}_n$ and its compensating nonnegative
martingale $H^{(i)}_n$ via deterministic finite-prefix functionals, applies nonnegative
supermartingale convergence (`MeasureTheory.Supermartingale.exists_nonneg_ae_tendsto`) to deduce
$H^{(i)}_{n+1} - H^{(i)}_n \to 0$ almost surely, and handles negative initial positions via
spatial reflection invariance (`IsMultiWalkerERRW.neg`). All results are proved under standard
Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Deterministic Davis Potential and Martingale Increments -/

private def detCrossingCount {K : ℕ} (x : Fin K → ℕ → ℤ) (n : ℕ) (z : ℤ) : ℕ :=
  ∑ j : Fin K, ∑ m ∈ Finset.range n, if edgeTraversed (x j m) (x j (m + 1)) z then 1 else 0

private def detWeight {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (n : ℕ) (z : ℤ) : ℝ :=
  W z (detCrossingCount x n z)

private theorem detWeight_eq_multi {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    detWeight W (fun j m ↦ X j m ω) n z = multiEdgeWeight W X n z ω := by
  rw [multiEdgeWeight_def, multiCrossingCount_def, detWeight, detCrossingCount]

private theorem detCrossingCount_congr {K : ℕ} {x y : Fin K → ℕ → ℤ} {n : ℕ}
    (hxy : ∀ j, ∀ k ≤ n, x j k = y j k) (z : ℤ) :
    detCrossingCount x n z = detCrossingCount y n z :=
  Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ by
    have hm' := Finset.mem_range.mp hm; rw [hxy j m hm'.le, hxy j (m + 1) hm']

private theorem detWeight_congr {K : ℕ} (W : ℤ → ℕ → ℝ) {x y : Fin K → ℕ → ℤ} {n : ℕ}
    (hxy : ∀ j, ∀ k ≤ n, x j k = y j k) (z : ℤ) :
    detWeight W x n z = detWeight W y n z := by
  rw [detWeight, detWeight, detCrossingCount_congr hxy z]

private theorem detCrossingCount_succ {K : ℕ} (x : Fin K → ℕ → ℤ) (n : ℕ) (z : ℤ) :
    detCrossingCount x (n + 1) z = detCrossingCount x n z +
      ∑ j : Fin K, if edgeTraversed (x j n) (x j (n + 1)) z then 1 else 0 := by
  simp only [detCrossingCount, Finset.sum_range_succ, Finset.sum_add_distrib]

private theorem detCrossingCount_mono {K : ℕ} (x : Fin K → ℕ → ℤ) (z : ℤ) :
    Monotone (fun n ↦ detCrossingCount x n z) :=
  monotone_nat_of_le_succ fun n ↦ by rw [detCrossingCount_succ]; exact Nat.le_add_right _ _

private theorem detWeight_pos {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (x : Fin K → ℕ → ℤ) (n : ℕ) (z : ℤ) : 0 < detWeight W x n z :=
  hW.pos z (detCrossingCount x n z)

private theorem detWeight_inv_sub_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (x : Fin K → ℕ → ℤ) {m n : ℕ} (hmn : m ≤ n) (z : ℤ) :
    0 ≤ (detWeight W x m z)⁻¹ - (detWeight W x n z)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ (detWeight_pos hW x m z)
    (hW.mono z (detCrossingCount_mono x z hmn)))

private theorem detWeight_succ_eq_of_step {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (n : ℕ)
    (i₀ : Fin K) (hne : ∀ j ≠ i₀, x j (n + 1) = x j n) {y₀ z : ℤ}
    (hedge : ∀ y, edgeTraversed (x i₀ n) (x i₀ (n + 1)) y ↔ y = y₀) (hz : z ≠ y₀) :
    detWeight W x (n + 1) z = detWeight W x n z := by
  have hsum : (∑ j : Fin K, if edgeTraversed (x j n) (x j (n + 1)) z then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [hedge z, hz, ↓reduceIte]
      · rw [hne j hj]; simp only [not_edgeTraversed_self, ↓reduceIte]
  simp only [detWeight, detCrossingCount_succ, hsum, add_zero]

private def detStopTime {K : ℕ} (x : Fin K → ℕ → ℤ) (i : Fin K) (n : ℕ) : ℕ :=
  let s := (Finset.range (n + 1)).filter (fun k ↦ x i k ≤ 0)
  if h : s.Nonempty then s.min' h else n

private theorem detStopTime_le {K : ℕ} (x : Fin K → ℕ → ℤ) (i : Fin K) (n : ℕ) :
    detStopTime x i n ≤ n := by
  dsimp only [detStopTime]; split_ifs with h
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  · exact le_rfl

private theorem detStopTime_succ_of_exists {K : ℕ} (x : Fin K → ℕ → ℤ) (i : Fin K) {n : ℕ}
    (h : ∃ k ≤ n, x i k ≤ 0) : detStopTime x i (n + 1) = detStopTime x i n := by
  obtain ⟨k₀, hk₀, hxk₀⟩ := h
  have hn1 : ((Finset.range (n + 1)).filter (fun k ↦ x i k ≤ 0)).Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxk₀⟩⟩
  have hn2 : ((Finset.range (n + 1 + 1)).filter (fun k ↦ x i k ≤ 0)).Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxk₀⟩⟩
  dsimp only [detStopTime]
  simp only [hn1, hn2, ↓reduceDIte]
  have hmin := Finset.min'_le _ _ (Finset.filter_subset_filter _
    (Finset.range_mono (Nat.le_succ (n + 1))) (Finset.min'_mem _ hn1))
  have hs2 := Nat.lt_succ_iff.mp
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hn1)).1)
  exact le_antisymm hmin (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hmin.trans_lt (Nat.lt_succ_of_le hs2)),
      (Finset.mem_filter.mp (Finset.min'_mem _ hn2)).2⟩))

private theorem detStopTime_eq_of_pos {K : ℕ} (x : Fin K → ℕ → ℤ) (i : Fin K) {n : ℕ}
    (hpos : ∀ k ≤ n, 0 < x i k) : detStopTime x i n = n := by
  dsimp only [detStopTime]; split_ifs with h
  · obtain ⟨k, hk⟩ := h; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
    exact absurd (hpos k hk.1) hk.2.not_gt
  · rfl

private theorem detStopTime_succ_of_pos {K : ℕ} (x : Fin K → ℕ → ℤ) (i : Fin K) {n : ℕ}
    (hpos : ∀ k ≤ n, 0 < x i k) : detStopTime x i (n + 1) = n + 1 := by
  dsimp only [detStopTime]; split_ifs with h
  · refine le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
    by_contra hlt; exact absurd (hpos k (by omega)) hk.2.not_gt
  · rfl

private noncomputable def detDavis {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (n : ℕ) (z : ℤ) : ℝ :=
  if 0 < z then ∑ y ∈ Finset.range z.toNat, (detWeight W x n (y : ℤ))⁻¹ else 0

private theorem detDavis_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (x : Fin K → ℕ → ℤ) (n : ℕ) (z : ℤ) : 0 ≤ detDavis W x n z := by
  dsimp only [detDavis]; split_ifs
  · exact Finset.sum_nonneg fun y _ ↦ inv_nonneg.mpr (detWeight_pos hW x n _).le
  · exact le_rfl

private theorem detDavis_eq_sum_toNat_of_nonneg {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (n : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    detDavis W x n z = ∑ y ∈ Finset.range z.toNat, (detWeight W x n (y : ℤ))⁻¹ := by
  dsimp only [detDavis]; split_ifs with h <;> [rfl; simp [show z = 0 by omega]]

private noncomputable def detM {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (i : Fin K) (n : ℕ) : ℝ :=
  detDavis W x (detStopTime x i n) (x i (detStopTime x i n))

private theorem detM_congr {K : ℕ} (W : ℤ → ℕ → ℝ) {x y : Fin K → ℕ → ℤ} {n : ℕ} (i : Fin K)
    (hxy : ∀ j, ∀ k ≤ n, x j k = y j k) : detM W x i n = detM W y i n := by
  have hs : detStopTime x i n = detStopTime y i n := by
    have hf : (Finset.range (n + 1)).filter (fun k ↦ x i k ≤ 0) =
        (Finset.range (n + 1)).filter (fun k ↦ y i k ≤ 0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_congr_right_iff]
      exact fun hk ↦ by rw [hxy i k hk]
    dsimp only [detStopTime]; simp only [hf]
  dsimp only [detM]; have hle := detStopTime_le x i n; rw [← hs, hxy i _ hle]
  dsimp only [detDavis]; split_ifs
  · exact Finset.sum_congr rfl fun r _ ↦ by
      rw [detWeight_congr W fun j k hk ↦ hxy j k (hk.trans hle)]
  · rfl

private noncomputable def detIncF {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (i : Fin K) (m : ℕ) : ℝ :=
  ((detWeight W x m (x i m))⁻¹ - (detWeight W x (m + 1) (x i m))⁻¹) *
    (if x i m < x i (m + 1) ∧ ∀ k ≤ m, 0 < x i k then 1 else 0)

private noncomputable def detIncG {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (i : Fin K) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ y ∈ Finset.range (x i (m + 1)).toNat,
    ((detWeight W x m (y : ℤ))⁻¹ - (detWeight W x (m + 1) (y : ℤ))⁻¹) *
      (if edgeTraversed (x j m) (x j (m + 1)) (y : ℤ) ∧ ∀ k ≤ m, 0 < x i k then 1 else 0)

private noncomputable def detH {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ)
    (i : Fin K) (n : ℕ) : ℝ :=
  detM W x i n + ∑ m ∈ Finset.range n, detIncF W x i m + ∑ m ∈ Finset.range n, detIncG W x i m

private theorem detIncF_congr {K : ℕ} (W : ℤ → ℕ → ℝ) {x y : Fin K → ℕ → ℤ} {m : ℕ} (i : Fin K)
    (hxy : ∀ j, ∀ k ≤ m + 1, x j k = y j k) : detIncF W x i m = detIncF W y i m := by
  classical
  have heq : (x i m < x i (m + 1) ∧ ∀ k ≤ m, 0 < x i k) ↔
      (y i m < y i (m + 1) ∧ ∀ k ≤ m, 0 < y i k) :=
    and_congr (by rw [hxy i m m.le_succ, hxy i (m + 1) le_rfl])
      (forall_congr' fun k ↦ imp_congr_right fun hk ↦ by rw [hxy i k (hk.trans m.le_succ)])
  dsimp only [detIncF]; congr 1
  · rw [detWeight_congr W (fun j k hk ↦ hxy j k (hk.trans m.le_succ)),
      detWeight_congr W hxy, hxy i m m.le_succ]
  · split_ifs with h1 h2 h2 <;>
      [rfl; exact absurd (heq.mp h1) h2; exact absurd (heq.mpr h2) h1; rfl]

private theorem detIncG_congr {K : ℕ} (W : ℤ → ℕ → ℝ) {x y : Fin K → ℕ → ℤ} {m : ℕ} (i : Fin K)
    (hxy : ∀ j, ∀ k ≤ m + 1, x j k = y j k) : detIncG W x i m = detIncG W y i m := by
  classical
  dsimp only [detIncG]; rw [hxy i (m + 1) le_rfl]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have heq : (edgeTraversed (x j m) (x j (m + 1)) (r : ℤ) ∧ ∀ k ≤ m, 0 < x i k) ↔
      (edgeTraversed (y j m) (y j (m + 1)) (r : ℤ) ∧ ∀ k ≤ m, 0 < y i k) :=
    and_congr (by rw [hxy j m m.le_succ, hxy j (m + 1) le_rfl])
      (forall_congr' fun k ↦ imp_congr_right fun hk ↦ by rw [hxy i k (hk.trans m.le_succ)])
  rw [detWeight_congr W (fun k s hs ↦ hxy k s (hs.trans m.le_succ)), detWeight_congr W hxy]
  congr 1; split_ifs with h1 h2 h2 <;>
    [rfl; exact absurd (heq.mp h1) h2; exact absurd (heq.mpr h2) h1; rfl]

private theorem detH_congr {K : ℕ} (W : ℤ → ℕ → ℝ) {x y : Fin K → ℕ → ℤ} {n : ℕ} (i : Fin K)
    (hxy : ∀ j, ∀ k ≤ n, x j k = y j k) : detH W x i n = detH W y i n := by
  dsimp only [detH]; rw [detM_congr W i hxy]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun m hm ↦
      detIncF_congr W i fun j k hk ↦ hxy j k (hk.trans (Finset.mem_range.mp hm))
  · exact Finset.sum_congr rfl fun m hm ↦
      detIncG_congr W i fun j k hk ↦ hxy j k (hk.trans (Finset.mem_range.mp hm))

private theorem detH_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (x : Fin K → ℕ → ℤ) (i : Fin K) (n : ℕ) : 0 ≤ detH W x i n :=
  add_nonneg (add_nonneg (detDavis_nonneg hW x _ _) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (detWeight_inv_sub_nonneg hW x (Nat.le_succ _) _) (by split_ifs <;> norm_num)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (detWeight_inv_sub_nonneg hW x (Nat.le_succ _) _) (by split_ifs <;> norm_num))

private theorem detH_succ_sub {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (i : Fin K) (n : ℕ) :
    detH W x i (n + 1) - detH W x i n =
      (detM W x i (n + 1) - detM W x i n) + detIncF W x i n + detIncG W x i n := by
  simp only [detH, Finset.sum_range_succ]; ring

private theorem detH_succ_sub_of_stopped {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (i : Fin K)
    {n : ℕ} (hstop : ∃ k ≤ n, x i k ≤ 0) : detH W x i (n + 1) - detH W x i n = 0 := by
  have hnot : ¬∀ k ≤ n, 0 < x i k := fun h ↦ by
    obtain ⟨k, hkn, hxk⟩ := hstop; exact absurd (h k hkn) (not_lt.mpr hxk)
  have hm : detM W x i (n + 1) = detM W x i n := by
    simp only [detM, detStopTime_succ_of_exists x i hstop]
  have hf : detIncF W x i n = 0 := by
    dsimp only [detIncF]; split_ifs with hc <;> [exact absurd hc.2 hnot; ring]
  have hg : detIncG W x i n = 0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun y _ ↦ by
    split_ifs with hc <;> [exact absurd hc.2 hnot; ring]
  rw [detH_succ_sub, hm, sub_self, hf, hg, zero_add, zero_add]

private theorem detH_succ_sub_of_right {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (i : Fin K)
    {n : ℕ} (hpos : ∀ k ≤ n, 0 < x i k) (hstep : x i (n + 1) = x i n + 1)
    (hne : ∀ j ≠ i, x j (n + 1) = x j n) :
    detH W x i (n + 1) - detH W x i n = (detWeight W x n (x i n))⁻¹ := by
  have hzn := hpos n le_rfl
  have hm1 : detM W x i (n + 1) =
      (∑ y ∈ Finset.range (x i n).toNat, (detWeight W x (n + 1) (y : ℤ))⁻¹) +
        (detWeight W x (n + 1) (x i n))⁻¹ := by
    rw [detM, detStopTime_succ_of_pos x i hpos, detDavis]
    simp only [show 0 < x i (n + 1) by omega, ↓reduceIte,
      show (x i (n + 1)).toNat = (x i n).toNat + 1 by omega, Finset.sum_range_succ,
      Int.toNat_of_nonneg hzn.le]
  have hsum : ∑ y ∈ Finset.range (x i n).toNat, (detWeight W x (n + 1) (y : ℤ))⁻¹ =
      detM W x i n := by
    rw [detM, detStopTime_eq_of_pos x i hpos, detDavis]; simp only [hzn, ↓reduceIte]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_lt := Finset.mem_range.mp hy
    rw [detWeight_succ_eq_of_step W x n i hne (fun z ↦ by rw [hstep, edgeTraversed_add_one_iff])
      (by omega)]
  have hf : detIncF W x i n =
      (detWeight W x n (x i n))⁻¹ - (detWeight W x (n + 1) (x i n))⁻¹ := by
    dsimp only [detIncF]; split_ifs with hc <;> [ring; exact absurd ⟨by omega, hpos⟩ hc]
  have hg : detIncG W x i n = 0 := Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun y _ ↦ by
    rw [hne j (Finset.mem_erase.mp hj).1]; simp [not_edgeTraversed_self]
  rw [detH_succ_sub, hm1, hsum, hf, hg]; ring

private theorem detH_succ_sub_of_left {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (i : Fin K)
    {n : ℕ} (hpos : ∀ k ≤ n, 0 < x i k) (hstep : x i (n + 1) = x i n - 1)
    (hne : ∀ j ≠ i, x j (n + 1) = x j n) :
    detH W x i (n + 1) - detH W x i n = -(detWeight W x n (x i n - 1))⁻¹ := by
  have hzn := hpos n le_rfl
  have hm0 : detM W x i n =
      (∑ y ∈ Finset.range (x i n - 1).toNat, (detWeight W x n (y : ℤ))⁻¹) +
        (detWeight W x n (x i n - 1))⁻¹ := by
    rw [detM, detStopTime_eq_of_pos x i hpos, detDavis]
    simp only [hzn, ↓reduceIte, show (x i n).toNat = (x i n - 1).toNat + 1 by omega,
      Finset.sum_range_succ, Int.toNat_of_nonneg (show 0 ≤ x i n - 1 by omega)]
  have hm1 : detM W x i (n + 1) =
      ∑ y ∈ Finset.range (x i n - 1).toNat, (detWeight W x n (y : ℤ))⁻¹ := by
    rw [detM, detStopTime_succ_of_pos x i hpos,
      detDavis_eq_sum_toNat_of_nonneg W x (n + 1) (by omega), hstep]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_lt := Finset.mem_range.mp hy
    rw [detWeight_succ_eq_of_step W x n i hne (fun z ↦ by rw [hstep, edgeTraversed_sub_one_iff])
      (by omega)]
  have hf : detIncF W x i n = 0 := by
    dsimp only [detIncF]; split_ifs with hc <;> [exact absurd hc.1 (by omega); ring]
  have hg : detIncG W x i n = 0 := Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun y _ ↦ by
    rw [hne j (Finset.mem_erase.mp hj).1]; simp [not_edgeTraversed_self]
  rw [detH_succ_sub, hm1, hm0, hf, hg]; ring

private theorem detH_succ_sub_of_other {K : ℕ} (W : ℤ → ℕ → ℝ) (x : Fin K → ℕ → ℤ) (i : Fin K)
    {n : ℕ} (hpos : ∀ k ≤ n, 0 < x i k) {j₀ : Fin K} (hji : j₀ ≠ i)
    (hstep : x j₀ (n + 1) = x j₀ n + 1 ∨ x j₀ (n + 1) = x j₀ n - 1)
    (hne : ∀ k ≠ j₀, x k (n + 1) = x k n) : detH W x i (n + 1) - detH W x i n = 0 := by
  have hzn := hpos n le_rfl
  have hxi : x i (n + 1) = x i n := hne i hji.symm
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℤ, ∀ y : ℤ, edgeTraversed (x j₀ n) (x j₀ (n + 1)) y ↔ y = y₀ := by
    rcases hstep with hR | hL
    · exact ⟨x j₀ n, fun y ↦ by rw [hR, edgeTraversed_add_one_iff]⟩
    · exact ⟨x j₀ n - 1, fun y ↦ by rw [hL, edgeTraversed_sub_one_iff]⟩
  have hm_diff : detM W x i (n + 1) - detM W x i n =
      ∑ y ∈ Finset.range (x i n).toNat,
        ((detWeight W x (n + 1) (y : ℤ))⁻¹ - (detWeight W x n (y : ℤ))⁻¹) := by
    rw [detM, detM, detStopTime_succ_of_pos x i hpos, detStopTime_eq_of_pos x i hpos, hxi]
    simp only [detDavis, hzn, ↓reduceIte, Finset.sum_sub_distrib]
  have hf : detIncF W x i n = 0 := by
    dsimp only [detIncF]; split_ifs with hc <;> [exact absurd hc.1 (by omega); ring]
  have hg : detIncG W x i n = ∑ y ∈ Finset.range (x i n).toNat,
      ((detWeight W x n (y : ℤ))⁻¹ - (detWeight W x (n + 1) (y : ℤ))⁻¹) *
        (if (y : ℤ) = y₀ then 1 else 0) := by
    rw [detIncG, hxi, Finset.sum_eq_single j₀]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hy₀ (y : ℤ)).mp h1.1) h2
      · exact absurd ⟨(hy₀ (y : ℤ)).mpr h2, hpos⟩ h1
      · rfl
    · intro k _ hkj
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hne k hkj]; simp [not_edgeTraversed_self]
    · intro hm; exact (hm (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j₀⟩)).elim
  rw [detH_succ_sub, hm_diff, hf, add_zero, hg, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : (y : ℤ) = y₀
  · simp only [hy, ↓reduceIte, mul_one]; ring
  · simp only [hy, ↓reduceIte, mul_zero, add_zero,
      detWeight_succ_eq_of_step W x n j₀ hne hy₀ hy, sub_self]

/-! ### Prefix Extension, Adaptedness, Integrability, and Martingale Property -/

private def extPrefix {K : ℕ} (n : ℕ) (γ : Fin (n + 1) → Fin K → ℤ) : Fin K → ℕ → ℤ :=
  fun j k ↦ if hk : k ≤ n then γ ⟨k, Nat.lt_succ_of_le hk⟩ j else 0

private theorem extPrefix_multiPrefix_eq {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (ω : Ω) (j : Fin K) {k : ℕ} (hk : k ≤ n) :
    extPrefix n (multiPrefix X n ω) j k = X j k ω := by
  dsimp only [extPrefix]; split_ifs; exact multiPrefix_apply X n ω ⟨k, Nat.lt_succ_of_le hk⟩ j

private theorem extPrefix_snoc_le {K : ℕ} (n : ℕ) (γ : Fin (n + 1) → Fin K → ℤ)
    (y : Fin K → ℤ) (j : Fin K) {k : ℕ} (hk : k ≤ n) :
    extPrefix (n + 1) (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ y) j k = extPrefix n γ j k := by
  have hk1 : k ≤ n + 1 := hk.trans n.le_succ
  dsimp only [extPrefix]; split_ifs
  change (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ y)
    (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc j = _
  rw [Fin.snoc_castSucc]

private theorem extPrefix_snoc_last {K : ℕ} (n : ℕ) (γ : Fin (n + 1) → Fin K → ℤ)
    (y : Fin K → ℤ) (j : Fin K) :
    extPrefix (n + 1) (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ y) j (n + 1) = y j := by
  dsimp only [extPrefix]; split_ifs with h
  · change (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ y) (Fin.last (n + 1)) j = y j
    rw [Fin.snoc_last]
  · exact absurd (le_refl (n + 1)) h

private noncomputable def retRootH {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  detH W (fun j m ↦ X j m ω) i n

private theorem retRootH_eq_prefix {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) (n : ℕ) (ω : Ω) :
    retRootH W X i n ω = detH W (extPrefix n (multiPrefix X n ω)) i n :=
  detH_congr W i fun j _ hk ↦ (extPrefix_multiPrefix_eq X n ω j hk).symm

private noncomputable def prefixStepDiff {K : ℕ} (W : ℤ → ℕ → ℝ) (i : Fin K) (n : ℕ)
    (γ : Fin (n + 2) → Fin K → ℤ) : ℝ :=
  detH W (extPrefix (n + 1) γ) i (n + 1) - detH W (extPrefix n (Fin.init γ)) i n

private theorem retRootH_succ_sub_eq_prefixStepDiff {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) (n : ℕ) (ω : Ω) :
    retRootH W X i (n + 1) ω - retRootH W X i n ω =
      prefixStepDiff W i n (multiPrefix X (n + 1) ω) := by
  have hinit : multiPrefix X n ω = Fin.init (multiPrefix X (n + 1) ω) := by
    ext r j; simp only [Fin.init, multiPrefix_apply, Fin.val_castSucc]
  rw [prefixStepDiff, retRootH_eq_prefix W X i (n + 1) ω, retRootH_eq_prefix W X i n ω, hinit]

private theorem stronglyAdapted_retRootH {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (W : ℤ → ℕ → ℝ) {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ j n, Measurable (X j n)) (i : Fin K) :
    StronglyAdapted (multiHistory X hX) (retRootH W X i) := fun n ↦ by
  let φ : (Fin (n + 1) → Fin K → ℤ) → ℝ := fun γ ↦ detH W (extPrefix n γ) i n
  rw [show retRootH W X i n = φ ∘ multiPrefix X n from
    funext fun ω ↦ retRootH_eq_prefix W X i n ω]
  exact ((measurable_of_countable (f := φ)).comp
    (measurable_multiPrefix_history hX n)).stronglyMeasurable

private theorem integrable_retRootH {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) (i : Fin K) (n : ℕ) :
    Integrable (retRootH W X i n) P := by
  let B : ℤ := (∑ j : Fin K, |x₀ j|) + (n : ℤ)
  let S : Finset (Fin (n + 1) → Fin K → ℤ) :=
    Fintype.piFinset fun _ : Fin (n + 1) ↦ Fintype.piFinset fun _ : Fin K ↦ Finset.Icc (-B) B
  let C : ℝ := ∑ γ ∈ S, |detH W (extPrefix n γ) i n|
  have hmeas : StronglyMeasurable (retRootH W X i n) :=
    (stronglyAdapted_retRootH W h.measurable_X i n).mono ((multiHistory X h.measurable_X).le n)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [h.init_pos, ae_all_iff.mpr h.ae_abs_step_le_one] with ω h0 hstep
  have hmem : multiPrefix X n ω ∈ S := by
    rw [Fintype.mem_piFinset]; intro m; rw [Fintype.mem_piFinset]; intro j
    rw [Finset.mem_Icc, multiPrefix_apply]
    have hbd : ∀ r : ℕ, |X j r ω| ≤ |x₀ j| + (r : ℤ) := fun r ↦ by
      induction r with
      | zero => simp [h0 j]
      | succ k ih =>
        have h1 := abs_le.mp (hstep j k); have h2 := abs_le.mp ih
        exact abs_le.mpr ⟨by omega, by omega⟩
    have hle_B : |x₀ j| + (m.1 : ℤ) ≤ B := by
      have hsingle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (x₀ k)) (Finset.mem_univ j)
      have hm_le : (m.1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp m.isLt)
      omega
    exact abs_le.mp ((hbd m.1).trans hle_B)
  rw [Real.norm_eq_abs, retRootH_eq_prefix]
  exact Finset.single_le_sum (fun γ _ ↦ abs_nonneg (detH W (extPrefix n γ) i n)) hmem

private theorem prefixStepDiff_snoc_update {K : ℕ} {Ω : Type*} {W : ℤ → ℕ → ℝ}
    (X : Fin K → ℕ → Ω → ℤ) (i j : Fin K) (n : ℕ) (ω : Ω) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    prefixStepDiff W i n (Fin.snoc (multiPrefix X n ω)
        (Function.update (fun k ↦ X k n ω) j (X j n ω + d))) =
      if j = i ∧ ∀ k ≤ n, 0 < X i k ω then
        (if d = 1 then (multiEdgeWeight W X n (X i n ω) ω)⁻¹
          else -(multiEdgeWeight W X n (X i n ω - 1) ω)⁻¹)
      else 0 := by
  let γ₀ := multiPrefix X n ω
  let y := Function.update (fun k ↦ X k n ω) j (X j n ω + d)
  let x' := extPrefix (n + 1) (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ₀ y)
  have hx'_le : ∀ r, ∀ k ≤ n, x' r k = X r k ω := fun r k hk ↦ by
    dsimp only [x']; rw [extPrefix_snoc_le n γ₀ y r hk, extPrefix_multiPrefix_eq X n ω r hk]
  have hx'_last : ∀ r, x' r (n + 1) = y r := fun r ↦ extPrefix_snoc_last n γ₀ y r
  rw [prefixStepDiff, Fin.init_snoc,
    show detH W (extPrefix n γ₀) i n = detH W x' i n from
      (detH_congr W i fun r k hk ↦ extPrefix_snoc_le n γ₀ y r hk).symm]
  by_cases hpos : ∀ k ≤ n, 0 < X i k ω
  · have hpos' : ∀ k ≤ n, 0 < x' i k := fun k hk ↦ by rw [hx'_le i k hk]; exact hpos k hk
    have hne_j : ∀ r ≠ j, x' r (n + 1) = x' r n := fun r hr ↦ by
      rw [hx'_last r, hx'_le r n le_rfl]; simp [y, Function.update_of_ne hr]
    have hstep_j : x' j (n + 1) = x' j n + d := by
      rw [hx'_last j, hx'_le j n le_rfl]; simp [y]
    by_cases hji : j = i
    · subst hji; simp only [eq_true hpos, and_self, ↓reduceIte]
      rcases hd with rfl | rfl
      · simp only [↓reduceIte]
        rw [detH_succ_sub_of_right W x' j hpos' hstep_j hne_j,
          detWeight_congr W hx'_le, detWeight_eq_multi, hx'_le j n le_rfl]
      · simp only [show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
        rw [detH_succ_sub_of_left W x' j hpos' (by omega) hne_j,
          detWeight_congr W hx'_le, detWeight_eq_multi, hx'_le j n le_rfl]
    · simp only [eq_false hji, false_and, ↓reduceIte]
      have hd' : x' j (n + 1) = x' j n + 1 ∨ x' j (n + 1) = x' j n - 1 := by
        rcases hd with rfl | rfl <;> [left; right] <;> omega
      exact detH_succ_sub_of_other W x' i hpos' hji hd' hne_j
  · simp only [eq_false hpos, and_false, ↓reduceIte]
    obtain ⟨k, hkn, hxk⟩ : ∃ k ≤ n, x' i k ≤ 0 := by
      by_contra hnone; push Not at hnone
      exact hpos fun k hk ↦ by rw [← hx'_le i k hk]; exact hnone k hk
    exact detH_succ_sub_of_stopped W x' i ⟨k, hkn, hxk⟩

private theorem martingale_retRootH {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) (i : Fin K) :
    Martingale (retRootH W X i) (multiHistory X h.measurable_X) P := by
  refine martingale_of_condExp_sub_eq_zero_nat
    (stronglyAdapted_retRootH W h.measurable_X i) (integrable_retRootH h i) fun n ↦ ?_
  have heq_sub : retRootH W X i (n + 1) - retRootH W X i n =
      fun ω ↦ prefixStepDiff W i n (multiPrefix X (n + 1) ω) :=
    funext fun ω ↦ retRootH_succ_sub_eq_prefixStepDiff W X i n ω
  have hint_diff : Integrable (fun ω ↦ prefixStepDiff W i n (multiPrefix X (n + 1) ω)) P := by
    rw [← heq_sub]; exact (integrable_retRootH h i (n + 1)).sub (integrable_retRootH h i n)
  rw [heq_sub]
  filter_upwards [h.condExp_next_step hint_diff] with ω hω
  rw [hω]; simp only [Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  have hR := prefixStepDiff_snoc_update (W := W) X i j n ω (d := 1) (Or.inl rfl)
  have hL := prefixStepDiff_snoc_update (W := W) X i j n ω (d := -1) (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega, ← sub_eq_add_neg] at hR hL
  rw [hR, hL]
  by_cases hji : j = i ∧ ∀ k ≤ n, 0 < X i k ω
  · simp only [eq_true hji, ↓reduceIte]; obtain ⟨rfl, _⟩ := hji
    have hwR_ne := (multiEdgeWeight_pos h.scheme X n (X j n ω) ω).ne'
    have hwL_ne := (multiEdgeWeight_pos h.scheme X n (X j n ω - 1) ω).ne'
    have hsum_ne := (add_pos (multiEdgeWeight_pos h.scheme X n (X j n ω - 1) ω)
      (multiEdgeWeight_pos h.scheme X n (X j n ω) ω)).ne'
    field_simp; ring
  · simp only [eq_false hji, ↓reduceIte, mul_zero, add_zero]

/-! ### Pathwise Deduction from Martingale Convergence -/

private theorem ae_finite_unit_increments {K : ℕ} [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) (i : Fin K) :
    ∀ᵐ ω ∂P, {n : ℕ | retRootH W X i (n + 1) ω - retRootH W X i n ω = 1}.Finite := by
  have hsup := (martingale_retRootH h i).supermartingale
  have hnonneg : ∀ n, 0 ≤ᵐ[P] retRootH W X i n := fun n ↦
    ae_of_all _ fun ω ↦ detH_nonneg h.scheme _ i n
  filter_upwards [hsup.exists_nonneg_ae_tendsto hnonneg] with ω ⟨v, _, hv⟩
  have hv1 : Tendsto (fun n ↦ retRootH W X i (n + 1) ω) atTop (𝓝 v) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n ↦ retRootH W X i (n + 1) ω - retRootH W X i n ω) atTop (𝓝 0) := by
    simpa only [sub_self] using hv1.sub hv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff (1 / 2) (by norm_num)
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_; by_contra hge
  have hlt := hN n (not_lt.mp hge); rw [Set.mem_ofPred_eq] at hn
  rw [hn, Real.dist_eq, sub_zero, abs_one] at hlt; norm_num at hlt

private theorem visitsOnlyFinitelyManyNewNodes_of_pos_init {K : ℕ} {Ω : Type*}
    {W : ℤ → ℕ → ℝ} (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) {x₀ : Fin K → ℤ}
    {X : Fin K → ℕ → Ω → ℤ} (i : Fin K) (hx₀ : 0 < x₀ i) {ω : Ω}
    (hinit : ∀ j, X j 0 ω = x₀ j)
    (hstep : ∀ n, ∃ j : Fin K, (X j (n + 1) ω = X j n ω + 1 ∨ X j (n + 1) ω = X j n ω - 1) ∧
      ∀ k ≠ j, X k (n + 1) ω = X k n ω)
    (hfin_one : {n : ℕ | retRootH W X i (n + 1) ω - retRootH W X i n ω = 1}.Finite)
    (hne0 : ∀ n : ℕ, X i n ω ≠ 0) : ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  rw [mem_visitsOnlyFinitelyManyNewNodes_iff]
  have hstep_abs : ∀ j n, |X j (n + 1) ω - X j n ω| ≤ 1 := fun j n ↦ by
    obtain ⟨j₀, hj₀, hne⟩ := hstep n
    by_cases hjj₀ : j = j₀
    · subst hjj₀; rcases hj₀ with hj₀ | hj₀ <;> rw [hj₀] <;> norm_num
    · rw [hne j hjj₀, sub_self, abs_zero]; exact zero_le_one
  have hpos : ∀ n : ℕ, 0 < X i n ω := fun n ↦ by
    by_contra hle
    obtain ⟨m, _, hm⟩ := exists_eq_between_of_step_le_one (f := fun k ↦ X i k ω)
      (hstep_abs i) (Nat.zero_le n) (Or.inr ⟨not_lt.mp hle, by rw [hinit i]; exact hx₀.le⟩)
    exact hne0 m hm
  obtain ⟨b, hb⟩ := hW_fin.bddAbove
  let M₀ : ℤ := max (max 0 b) (x₀ i)
  have hxM₀ : x₀ i ≤ M₀ := le_max_right _ _
  have hbM₀ : b ≤ M₀ := le_trans (le_max_right 0 b) (le_max_left _ _)
  have hbM : ∀ y : ℤ, M₀ < y → W y 0 = 1 := fun y hy ↦ by
    by_contra hne; exact absurd (hb hne) (not_le.mpr (lt_of_le_of_lt hbM₀ hy))
  refine ((Set.finite_Icc 1 (M₀ + 1)).union (hfin_one.image fun m ↦ X i (m + 1) ω)).subset
    fun z ⟨n, hn_eq, hn_first⟩ ↦ ?_
  by_cases hz_le : z ≤ M₀ + 1
  · exact Or.inl ⟨by have := hpos n; omega, hz_le⟩
  · right
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [hinit i] at hn_eq; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn_pos
    have hm_eq : X i m ω = z - 1 := by
      have hbd := abs_le.mp (hstep_abs i m)
      have hne_z := hn_first i m (Nat.lt_succ_self m)
      have hne_succ : X i m ω ≠ z + 1 := fun hsucc ↦ by
        have hstep' : ∀ k, |(X i (k + 1) ω - z) - (X i k ω - z)| ≤ 1 := fun k ↦ by
          have hk := abs_le.mp (hstep_abs i k); exact abs_le.mpr ⟨by omega, by omega⟩
        obtain ⟨r, hr, hr0⟩ := exists_eq_between_of_step_le_one (f := fun k ↦ X i k ω - z)
          hstep' (Nat.zero_le m) (Or.inl ⟨by rw [hinit i]; omega, by rw [hsucc]; omega⟩)
        exact hn_first i r (Nat.lt_succ_of_le hr.2) (by omega)
      omega
    have hne_other : ∀ j ≠ i, X j (m + 1) ω = X j m ω := by
      obtain ⟨j₀, _, hne⟩ := hstep m
      have hij₀ : i = j₀ := by by_contra hij; have := hne i hij; omega
      subst hij₀; exact hne
    have hcross0 : detCrossingCount (fun j k ↦ X j k ω) m (z - 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦ by
        have hr_lt := Finset.mem_range.mp hr
        have hnot : ¬edgeTraversed (X j r ω) (X j (r + 1) ω) (z - 1) := by
          rw [edgeTraversed_iff]; rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;>
            [exact hn_first j (r + 1) (by omega) (by omega);
              exact hn_first j r (by omega) (by omega)]
        simp only [hnot, ↓reduceIte]
    have hdiff1 : retRootH W X i (m + 1) ω - retRootH W X i m ω = 1 := by
      rw [retRootH, retRootH, detH_succ_sub_of_right W (fun j k ↦ X j k ω) i (fun k _ ↦ hpos k)
        (by rw [hn_eq, hm_eq]; ring) hne_other, detWeight, hm_eq, hcross0,
        hbM (z - 1) (by omega), inv_one]
    exact ⟨m, hdiff1, hn_eq⟩

private theorem ae_hitZero_or_finNew_of_pos_init {K : ℕ} [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) (hx₀ : 0 < x₀ i) :
    ∀ᵐ ω ∂P, (∃ n : ℕ, X i n ω = 0) ∨ ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  filter_upwards [h.init_pos, ae_all_iff.mpr h.step_support, ae_finite_unit_increments h i]
    with ω hinit hstep hfin_one
  by_cases hhit : ∃ n : ℕ, X i n ω = 0
  · exact Or.inl hhit
  · push Not at hhit
    exact Or.inr
      (visitsOnlyFinitelyManyNewNodes_of_pos_init hW_fin i hx₀ hinit hstep hfin_one hhit)

/-! ### Main Lemma (`lem:retRootOrFinManyNew`) -/

/-- For every walker `i`, almost surely either `X i` hits `0` at some time `n` or `X i` visits
only finitely many nodes not previously visited by any walker, provided all but finitely many
initial edge weights are `1`. -/
theorem IsMultiWalkerERRW.ae_hitZero_or_visitsOnlyFinitelyManyNewNodes
    {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) :
    ∀ᵐ ω ∂P, (∃ n : ℕ, X i n ω = 0) ∨ ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  rcases lt_trichotomy (x₀ i) 0 with hlt | heq | hgt
  · have hW_neg : {z : ℤ | W (-z - 1) 0 ≠ 1}.Finite := hW_fin.preimage fun a _ b _ hab ↦ by omega
    filter_upwards [ae_hitZero_or_finNew_of_pos_init h.neg hW_neg i (by omega)] with ω hω
    rcases hω with ⟨n, hn⟩ | hfin
    · exact Or.inl ⟨n, by omega⟩
    · exact Or.inr (by rwa [← visitsOnlyFinitelyManyNewNodes_neg X i])
  · filter_upwards [h.init_pos] with ω hinit; exact Or.inl ⟨0, by rw [hinit i, heq]⟩
  · exact ae_hitZero_or_finNew_of_pos_init h hW_fin i hgt

/-- Translated form of `IsMultiWalkerERRW.ae_hitZero_or_visitsOnlyFinitelyManyNewNodes` for an
arbitrary target node `z₀ : ℤ`. -/
theorem IsMultiWalkerERRW.ae_hit_or_visitsOnlyFinitelyManyNewNodes
    {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) (z₀ : ℤ) :
    ∀ᵐ ω ∂P, (∃ n : ℕ, X i n ω = z₀) ∨ ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  have hW_tr : {z : ℤ | W (z - -z₀) 0 ≠ 1}.Finite := hW_fin.preimage fun a _ b _ hab ↦ by omega
  filter_upwards [(h.translate (-z₀)).ae_hitZero_or_visitsOnlyFinitelyManyNewNodes hW_tr i]
    with ω hω
  rcases hω with ⟨n, hn⟩ | hfin
  · exact Or.inl ⟨n, by omega⟩
  · exact Or.inr (by rwa [← visitsOnlyFinitelyManyNewNodes_translate X (-z₀) i])

/-- Every walker either reaches `0` or never reaches `0` and visits only finitely many nodes not
previously visited by any walker, with probabilities summing to `1` in `ℝ≥0∞`. -/
theorem IsMultiWalkerERRW.prob_hitZero_add_prob_visitsOnlyFinitelyManyNewNodes_eq_one
    {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) :
    P {ω | ∃ n : ℕ, X i n ω = 0} +
      P ({ω | ∀ n : ℕ, X i n ω ≠ 0} ∩ VisitsOnlyFinitelyManyNewNodes X i) = 1 := by
  let A : Set Ω := {ω | ∃ n : ℕ, X i n ω = 0}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋃ n : ℕ, {ω | X i n ω = 0} from by ext ω; simp [A]]
    exact MeasurableSet.iUnion fun n ↦ (h.measurable_X i n) (measurableSet_singleton 0)
  have hae : (({ω | ∀ n : ℕ, X i n ω ≠ 0} ∩ VisitsOnlyFinitelyManyNewNodes X i) : Set Ω) =ᵐ[P]
      Aᶜ := by
    filter_upwards [h.ae_hitZero_or_visitsOnlyFinitelyManyNewNodes hW_fin i] with ω hω
    refine ⟨fun ⟨hne, _⟩ ↦ by simpa [A] using hne, fun hne ↦ ?_⟩
    have hne' : ∀ n : ℕ, X i n ω ≠ 0 := by simpa [A] using hne
    rcases hω with ⟨n, hn⟩ | hfin
    · exact absurd hn (hne' n)
    · exact ⟨hne', hfin⟩
  rw [measure_congr hae, measure_add_measure_compl hA_meas, measure_univ]

/-- Real-valued probability version of
`IsMultiWalkerERRW.prob_hitZero_add_prob_visitsOnlyFinitelyManyNewNodes_eq_one`. -/
theorem IsMultiWalkerERRW.probReal_hitZero_add_probReal_visitsOnlyFinitelyManyNewNodes_eq_one
    {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) :
    P.real {ω | ∃ n : ℕ, X i n ω = 0} +
      P.real ({ω | ∀ n : ℕ, X i n ω ≠ 0} ∩ VisitsOnlyFinitelyManyNewNodes X i) = 1 := by
  have h1 := congrArg ENNReal.toReal
    (h.prob_hitZero_add_prob_visitsOnlyFinitelyManyNewNodes_eq_one hW_fin i)
  rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at h1

end Papers.arxiv_2311_08796

end
