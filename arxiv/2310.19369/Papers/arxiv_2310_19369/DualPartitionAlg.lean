module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2310_19369.MarginalCostChains
public import Papers.arxiv_2310_19369.RampingAggregation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Dual-Based Partitioning Algorithm and Marginal-Cost Ramping Criterion

Formalization of Section III-C and Appendix A Algorithm 1 of David Cardona-Vasquez, Thomas
Klatzer, and
Sonja Wogrin, *Enhancing Time Series Aggregation For Power System Optimization Models:
Incorporating Network and Ramping Constraints* (`arXiv:2310.19369v1`), including the
dual-stationarity justification for Algorithm 1's marginal-cost deviation heuristic,
closest-multiple vs. exact thermal multiplier recovery, contiguous interval partitions from
boolean transition flags, and exact dual-based decoupling, proved under standard Lean axioms.

## Main declarations

- **Dual-stationarity active-ramping criterion**:
  `Papers.arxiv_2310_19369.rmp_mc_ne_vcT_implies_active_ramping`.
- **Algorithm 1 multiplier recovery & Erratum 7**:
  `Papers.arxiv_2310_19369.closestThermalMultiplier`,
  `Papers.arxiv_2310_19369.exactThermalCoeff`,
  `Papers.arxiv_2310_19369.closestThermalMultiplier_optimal`,
  `Papers.arxiv_2310_19369.exactThermalCoeff_eq_succ`,
  `Papers.arxiv_2310_19369.alg1_closestMultiple_tableVI_comparison`.
- **Contiguous interval partitioning & dual-based decoupling**:
  `Papers.arxiv_2310_19369.linkSetoid`,
  `Papers.arxiv_2310_19369.instDecidableRelLinkSetoid`,
  `Papers.arxiv_2310_19369.intervalPartitionOfFlags`,
  `Papers.arxiv_2310_19369.mem_part_intervalPartitionOfFlags_iff`,
  `Papers.arxiv_2310_19369.intervalPartitionOfFlags_link_true`,
  `Papers.arxiv_2310_19369.intervalPartitionOfFlags_link_false`,
  `Papers.arxiv_2310_19369.intervalPartitionOfFlags_isContiguousPartition`,
  `Papers.arxiv_2310_19369.card_parts_intervalPartitionOfFlags`,
  `Papers.arxiv_2310_19369.alg1_flags_of_dual_decouples`,
  `Papers.arxiv_2310_19369.alg1_tableIII_decouples`.

## Source correspondence

- `bare_jrnl.tex`, Section III-C (`\label{ssec:rampingalg}`,
  lines 831–834) and Appendix A (`\label{sec:appAlgorithm}`, Algorithm 1 `\label{alg:cap}`,
  lines 1081–1132): `rmp_mc_ne_vcT_implies_active_ramping`, `closestThermalMultiplier`,
  `exactThermalCoeff`, `closestThermalMultiplier_optimal`, `exactThermalCoeff_eq_succ`,
  `alg1_closestMultiple_tableVI_comparison`, `linkSetoid`, `intervalPartitionOfFlags`,
  `card_parts_intervalPartitionOfFlags`, `alg1_flags_of_dual_decouples`, `alg1_tableIII_decouples`.

## Formalization Notes

- **Erratum 7 (Algorithm 1 `\label{alg:cap}` closest-multiple heuristic on Table VI
  `\label{tab_decomp}`, lines 833, 946, 1101–1103)**: for `vcW = 3, vcT = 24`, closest multiples of
  `24` give `5` for `b = 5` (`mc = 108`) and `5 ≠ 6` at `b = 6` (`mc = 129`), whereas
  `exactThermalCoeff` (`(mc - vcW) / (vcT - vcW)`) recovers `b = m + 1` identically
  (`alg1_closestMultiple_tableVI_comparison`, `exactThermalCoeff_eq_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Dual-Stationarity Justification and Thermal Multiplier Recovery -/

section DualPartitionAlg

private lemma rmpInDual_nonneg {N : ℕ} {mu : Fin N → ℝ} (hmu : ∀ j, 0 ≤ mu j) (k : Fin (N + 1)) :
    0 ≤ rmpInDual mu k := by
  rw [rmpInDual_def]; split_ifs with hk
  · exact hmu ⟨k.val - 1, by omega⟩
  · exact le_rfl

private lemma rmpOutDual_nonneg {N : ℕ} {mu : Fin N → ℝ} (hmu : ∀ j, 0 ≤ mu j) (k : Fin (N + 1)) :
    0 ≤ rmpOutDual mu k := by
  rw [rmpOutDual_def]; split_ifs with hk
  · exact hmu ⟨k.val, hk⟩
  · exact le_rfl

private lemma exists_succ_of_rmpInDual_pos {N : ℕ} {mu : Fin N → ℝ} {k : Fin (N + 1)}
    (h : 0 < rmpInDual mu k) : ∃ j : Fin N, j.succ = k ∧ 0 < mu j := by
  rw [rmpInDual_def] at h; split_ifs at h with hk
  · exact ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega), h⟩
  · exact absurd h (lt_irrefl 0)

private lemma exists_castSucc_of_rmpOutDual_pos {N : ℕ} {mu : Fin N → ℝ} {k : Fin (N + 1)}
    (h : 0 < rmpOutDual mu k) : ∃ j : Fin N, j.castSucc = k ∧ 0 < mu j := by
  rw [rmpOutDual_def] at h; split_ifs at h with hk
  · exact ⟨⟨k.val, hk⟩, Fin.ext rfl, h⟩
  · exact absurd h (lt_irrefl 0)

/-- **Dual-stationarity justification for Algorithm 1**: for any dual-feasible tuple of `(4)`,
thermal generator `t`, and period `k` whose lower and upper thermal capacity multipliers vanish
(`nuLoT t k = 0`, `nuHiT t k = 0`), a marginal cost deviation `mc k ≠ vcT t` forces at least one
incoming or outgoing ramping multiplier at `(t, k)` to be strictly positive, and equivalently
witnesses an adjacent transition `j : Fin N` incident to `k` (`j.succ = k ∨ j.castSucc = k`) with
`0 < muUp t j ∨ 0 < muDn t j`. -/
theorem rmp_mc_ne_vcT_implies_active_ramping {N : ℕ} {W Th : Type*}
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {mc : Fin (N + 1) → ℝ}
    {muUp muDn : Th → Fin N → ℝ} {nuLoW nuHiW : W → Fin (N + 1) → ℝ}
    {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (t : Th) (k : Fin (N + 1)) (hLo : nuLoT t k = 0) (hHi : nuHiT t k = 0)
    (hne : mc k ≠ vcT t) :
    (0 < rmpInDual (muUp t) k ∨ 0 < rmpOutDual (muUp t) k ∨
      0 < rmpInDual (muDn t) k ∨ 0 < rmpOutDual (muDn t) k) ∧
    ∃ j : Fin N, (j.succ = k ∨ j.castSucc = k) ∧ (0 < muUp t j ∨ 0 < muDn t j) := by
  have hdf := hd; rw [isRmpDualFeasible_iff] at hdf
  have hpos : 0 < rmpInDual (muUp t) k ∨ 0 < rmpOutDual (muUp t) k ∨
      0 < rmpInDual (muDn t) k ∨ 0 < rmpOutDual (muDn t) k := by
    by_contra hnot
    push Not at hnot
    have hstat := hdf.2.2.1 t k
    have h1 := rmpInDual_nonneg (hdf.2.2.2.1 t) k
    have h2 := rmpOutDual_nonneg (hdf.2.2.2.1 t) k
    have h3 := rmpInDual_nonneg (hdf.2.2.2.2.1 t) k
    have h4 := rmpOutDual_nonneg (hdf.2.2.2.2.1 t) k
    apply hne; linarith [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
  refine ⟨hpos, ?_⟩
  rcases hpos with h | h | h | h
  · obtain ⟨j, hj, hmu⟩ := exists_succ_of_rmpInDual_pos h
    exact ⟨j, Or.inl hj, Or.inl hmu⟩
  · obtain ⟨j, hj, hmu⟩ := exists_castSucc_of_rmpOutDual_pos h
    exact ⟨j, Or.inr hj, Or.inl hmu⟩
  · obtain ⟨j, hj, hmu⟩ := exists_succ_of_rmpInDual_pos h
    exact ⟨j, Or.inl hj, Or.inr hmu⟩
  · obtain ⟨j, hj, hmu⟩ := exists_castSucc_of_rmpOutDual_pos h
    exact ⟨j, Or.inr hj, Or.inr hmu⟩

/-- Closest-multiple heuristic in Algorithm 1: `round (MC_k / VC_t)`. -/
noncomputable def closestThermalMultiplier (vcT mc : ℝ) : ℤ := round (mc / vcT)

lemma closestThermalMultiplier_def (vcT mc : ℝ) :
    closestThermalMultiplier vcT mc = round (mc / vcT) := rfl

@[simp, grind =] lemma closestThermalMultiplier_apply (vcT mc : ℝ) :
    closestThermalMultiplier vcT mc = round (mc / vcT) := rfl

/-- Exact recovery of `(m + 1)` from `(5)` when `VC_w ≠ VC_t`: `(MC_k - VC_w) / (VC_t - VC_w)`. -/
noncomputable def exactThermalCoeff (vcW vcT mc : ℝ) : ℝ := (mc - vcW) / (vcT - vcW)

lemma exactThermalCoeff_def (vcW vcT mc : ℝ) :
    exactThermalCoeff vcW vcT mc = (mc - vcW) / (vcT - vcW) := rfl

@[simp, grind =] lemma exactThermalCoeff_apply (vcW vcT mc : ℝ) :
    exactThermalCoeff vcW vcT mc = (mc - vcW) / (vcT - vcW) := rfl

/-- When `0 < vcT`, `closestThermalMultiplier vcT mc` minimizes `|mc - z * vcT|` over `z : ℤ`. -/
theorem closestThermalMultiplier_optimal {vcT : ℝ} (hpos : 0 < vcT) (mc : ℝ) (z : ℤ) :
    |mc - (closestThermalMultiplier vcT mc : ℝ) * vcT| ≤ |mc - (z : ℝ) * vcT| := by
  have h : |mc / vcT - (closestThermalMultiplier vcT mc : ℝ)| * |vcT| ≤
      |mc / vcT - (z : ℝ)| * |vcT| := by
    rw [abs_of_pos hpos, closestThermalMultiplier_apply]
    exact mul_le_mul_of_nonneg_right (round_le (mc / vcT) z) hpos.le
  simpa only [← abs_mul, sub_mul, div_mul_cancel₀ _ hpos.ne'] using h

/-- For `vcT ≠ vcW`, `exactThermalCoeff` recovers `m + 1` from `(5)` exactly. -/
theorem exactThermalCoeff_eq_succ {vcNsp vcT vcW : ℝ} (hne : vcT ≠ vcW) (m : ℕ) :
    exactThermalCoeff vcW vcT (marginalCostCombo vcNsp vcT vcW 0 (m + 1) (-m)) = m + 1 := by
  simp only [exactThermalCoeff_apply, marginalCostCombo_apply, Int.cast_zero, zero_mul, zero_add,
    Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg]
  field_simp [sub_ne_zero.mpr hne]; ring

/-- Algorithm 1 closest-multiple vs. exact-formula comparison on Table VI (`\label{tab_decomp}`,
Erratum 7): `closestThermalMultiplier 24` rounds `108/24` to `5` (`4.5 → 5`) and `129/24` to
`5 ≠ 6`, whereas `exactThermalCoeff 3 24` recovers `5` and `6` identically. -/
theorem alg1_closestMultiple_tableVI_comparison :
    closestThermalMultiplier 24 45 = 2 ∧ closestThermalMultiplier 24 66 = 3 ∧
    closestThermalMultiplier 24 87 = 4 ∧ closestThermalMultiplier 24 108 = 5 ∧
    closestThermalMultiplier 24 129 = 5 ∧ closestThermalMultiplier 24 129 ≠ 6 ∧
    (closestThermalMultiplier 24 129 : ℝ) ≠ exactThermalCoeff 3 24 129 ∧
    exactThermalCoeff 3 24 108 = 5 ∧ exactThermalCoeff 3 24 129 = 6 := by
  have h129 : closestThermalMultiplier 24 129 = 5 := by
    rw [closestThermalMultiplier_apply, round_eq, Int.floor_eq_iff]; norm_num
  have hEx129 : exactThermalCoeff 3 24 129 = 6 := by norm_num [exactThermalCoeff_apply]
  refine ⟨?_, ?_, ?_, ?_, h129, by omega, by rw [h129, hEx129]; norm_num,
    by norm_num [exactThermalCoeff_apply], hEx129⟩ <;>
    (rw [closestThermalMultiplier_apply, round_eq, Int.floor_eq_iff]; norm_num)

/-! ### 2. Contiguous Interval Partitioning and Exact Dual-Based Decoupling -/

/-- Equivalence relation on `Fin (N + 1)` linking consecutive periods whose flag is `true`. -/
def linkSetoid {N : ℕ} (link : Fin N → Bool) : Setoid (Fin (N + 1)) where
  r a b := ∀ j : Fin N, min a.val b.val ≤ j.val → j.val < max a.val b.val → link j = true
  iseqv := ⟨fun _ _ h1 h2 ↦ by omega,
    fun hab j h1 h2 ↦ hab j (by simpa [min_comm] using h1) (by simpa [max_comm] using h2),
    fun {a b c} hab hbc j h1 h2 ↦ by
      by_cases h : min a.val b.val ≤ j.val ∧ j.val < max a.val b.val
      · exact hab j h.1 h.2
      · exact hbc j (by omega) (by omega)⟩

/-- Decidability instance for `linkSetoid`. -/
instance instDecidableRelLinkSetoid {N : ℕ} (link : Fin N → Bool) :
    DecidableRel (linkSetoid link).r := fun _ _ ↦ Fintype.decidableForallFintype

/-- Contiguous interval `Finpartition` of `Fin (N + 1)` determined by boolean transition links. -/
def intervalPartitionOfFlags {N : ℕ} (link : Fin N → Bool) :
    Finpartition (Finset.univ : Finset (Fin (N + 1))) :=
  Finpartition.ofSetoid (linkSetoid link)

lemma intervalPartitionOfFlags_def {N : ℕ} (link : Fin N → Bool) :
    intervalPartitionOfFlags link = Finpartition.ofSetoid (linkSetoid link) := rfl

/-- Membership in a part of `intervalPartitionOfFlags link` iff all intermediate flags hold. -/
theorem mem_part_intervalPartitionOfFlags_iff {N : ℕ} (link : Fin N → Bool) (a b : Fin (N + 1)) :
    b ∈ (intervalPartitionOfFlags link).part a ↔
      ∀ j : Fin N, min a.val b.val ≤ j.val → j.val < max a.val b.val → link j = true :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- Adjacent periods linked by `link j = true` lie in the same part. -/
theorem intervalPartitionOfFlags_link_true {N : ℕ} (link : Fin N → Bool) {j : Fin N}
    (hj : link j = true) : j.succ ∈ (intervalPartitionOfFlags link).part j.castSucc := by
  rw [mem_part_intervalPartitionOfFlags_iff]; intro j' h1 h2
  have heq : j' = j := Fin.ext (by
    simp only [Fin.val_castSucc, Fin.val_succ, min_eq_left (Nat.le_succ _),
      max_eq_right (Nat.le_succ _)] at h1 h2
    omega)
  exact heq ▸ hj

/-- Adjacent periods separated by `link j = false` lie in distinct parts. -/
theorem intervalPartitionOfFlags_link_false {N : ℕ} (link : Fin N → Bool) {j : Fin N}
    (hj : link j = false) :
    ∀ s ∈ (intervalPartitionOfFlags link).parts, ¬(j.castSucc ∈ s ∧ j.succ ∈ s) := by
  intro s hs ⟨h1, h2⟩
  rw [← (intervalPartitionOfFlags link).part_eq_of_mem hs h1, mem_part_intervalPartitionOfFlags_iff]
    at h2
  have ht := h2 j (by simp) (by simp); rw [hj] at ht; contradiction

/-- Every part of `intervalPartitionOfFlags link` is an order interval. -/
theorem intervalPartitionOfFlags_isContiguousPartition {N : ℕ} (link : Fin N → Bool) :
    IsContiguousPartition (intervalPartitionOfFlags link) := by
  rw [isContiguousPartition_iff]
  intro s hs a ha c hc b hab hbc
  rw [← (intervalPartitionOfFlags link).part_eq_of_mem hs ha, mem_part_intervalPartitionOfFlags_iff]
    at hc ⊢
  intro j h1 h2; exact hc j (by have := Fin.le_def.mp hab; have := Fin.le_def.mp hbc; omega)
    (by have := Fin.le_def.mp hab; have := Fin.le_def.mp hbc; omega)

/-- Number of parts of `intervalPartitionOfFlags link` equals `1 + #{j | link j = false}`. -/
theorem card_parts_intervalPartitionOfFlags {N : ℕ} (link : Fin N → Bool) :
    (intervalPartitionOfFlags link).parts.card =
      1 + (Finset.univ.filter fun j ↦ link j = false).card := by
  have hcard := Finpartition.card_filter_forall_mem_part_le (intervalPartitionOfFlags link)
  have hiff (x : Fin (N + 1)) : (∀ y ∈ (intervalPartitionOfFlags link).part x, y ≤ x) ↔
      x = Fin.last N ∨ ∃ h : x.val < N, link ⟨x.val, h⟩ = false := by
    constructor
    · intro hmax; by_cases hx : x.val < N
      · refine Or.inr ⟨hx, ?_⟩; by_contra hne
        have hlt := intervalPartitionOfFlags_link_true link (Bool.eq_true_of_not_eq_false hne)
        have hle := hmax ⟨x.val + 1, by omega⟩ (by simpa using hlt); simp [Fin.le_def] at hle
      · exact Or.inl (Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega))
    · rintro (rfl | ⟨hx, hfalse⟩) y hy
      · exact Fin.le_last y
      · rw [mem_part_intervalPartitionOfFlags_iff] at hy; by_contra hlt
        have hlt' : x.val < y.val := Fin.lt_def.mp (not_le.mp hlt)
        have ht := hy ⟨x.val, hx⟩ (by simp [hlt'.le]) (by simp [hlt'])
        rw [hfalse] at ht; contradiction
  have hbij : (Finset.univ.filter fun x : Fin (N + 1) ↦
      ∀ y ∈ (intervalPartitionOfFlags link).part x, y ≤ x).card =
      1 + (Finset.univ.filter fun j : Fin N ↦ link j = false).card := by
    let f : Fin (N + 1) → Option (Fin N) := fun x ↦ if h : x.val < N then some ⟨x.val, h⟩ else none
    have hinj : Set.InjOn f (Finset.univ.filter fun x : Fin (N + 1) ↦
        ∀ y ∈ (intervalPartitionOfFlags link).part x, y ≤ x) := by
      intro x _ y _ hxy; by_cases hx : x.val < N <;> by_cases hy : y.val < N
      · simp only [f, hx, hy, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hxy
        exact Fin.ext hxy
      · simp [f, hx, hy] at hxy
      · simp [f, hx, hy] at hxy
      · have := x.isLt; have := y.isLt; exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj]
    have himg : (Finset.univ.filter fun x : Fin (N + 1) ↦
        ∀ y ∈ (intervalPartitionOfFlags link).part x, y ≤ x).image f =
        insert none ((Finset.univ.filter fun j : Fin N ↦ link j = false).image some) := by
      ext o; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, f]
      constructor
      · rintro ⟨x, hx, rfl⟩; rcases (hiff x).mp hx with rfl | ⟨hxN, hf⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨⟨x.val, hxN⟩, hf, by simp [hxN]⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨Fin.last N, (hiff (Fin.last N)).mpr (Or.inl rfl), by simp⟩
        · exact ⟨j.castSucc, (hiff j.castSucc).mpr (Or.inr ⟨j.isLt, by simpa using hj⟩),
            by simp [j.isLt]⟩
    rw [himg, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective (α := Fin N))]; ring
  convert hbij using 1; rw [← hcard]; congr 1; ext x; simp

/-- **Algorithm 1 dual-based decoupling**: partitioning `Fin (N + 1)` at every period transition
whose up/down ramping multipliers all vanish decomposes the full optimal dispatch into independent
optimal block subproblems across a contiguous partition. -/
theorem alg1_flags_of_dual_decouples {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    let link : Fin N → Bool := fun j ↦
      @decide (∃ t, 0 < muUp t j ∨ 0 < muDn t j) (Classical.propDecidable _)
    let P := intervalPartitionOfFlags link
    IsContiguousPartition P ∧
    (∀ s ∈ P.parts, IsRmpBlockOptimal s vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) ∧
    rmpFullObj vcW vcT vcNsp pW pT nsp = ∑ s ∈ P.parts, rmpBlockObj s vcW vcT vcNsp pW pT nsp := by
  intro link P
  have hdf := hd; rw [isRmpDualFeasible_iff] at hdf
  refine ⟨intervalPartitionOfFlags_isContiguousPartition link,
    rmpFull_decouples_of_zero_boundary_duals P hp hd heq fun t j hnot ↦ ?_⟩
  have hfalse : link j = false := by
    by_contra hne
    exact hnot (P.part j.castSucc) (P.part_mem.mpr (Finset.mem_univ _))
      ⟨P.mem_part_self.mpr (Finset.mem_univ _),
        intervalPartitionOfFlags_link_true link (Bool.eq_true_of_not_eq_false hne)⟩
  have hnotEx : ¬∃ t, 0 < muUp t j ∨ 0 < muDn t j :=
    @of_decide_eq_false _ (Classical.propDecidable _) hfalse
  push Not at hnotEx
  exact ⟨le_antisymm (hnotEx t).1 (hdf.2.2.2.1 t j), le_antisymm (hnotEx t).2 (hdf.2.2.2.2.1 t j)⟩

/-- Applying `alg1_flags_of_dual_decouples` to any Table III dual-optimal member with `0 < θ ≤ 1`
(`fourHourRmp_dualOptimal_family`) yields the contiguous 2-part partition `{{0}, {1, 2, 3}}` and
exact block decoupling. -/
theorem alg1_tableIII_decouples {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let muUp : Unit → Fin 3 → ℝ := fun _ ↦ ![0, 21 * θ, 21 * (1 + θ)]
    let muDn : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
    let link : Fin 3 → Bool := fun j ↦
      @decide (∃ t, 0 < muUp t j ∨ 0 < muDn t j) (Classical.propDecidable _)
    let P := intervalPartitionOfFlags link
    P.parts = {({0} : Finset (Fin 4)), ({1, 2, 3} : Finset (Fin 4))} ∧
    P.parts.card = 2 ∧
    IsContiguousPartition P ∧
    (∀ s ∈ P.parts, IsRmpBlockOptimal s fourHourVcW fourHourVcT fourHourVcNsp
      (fun _ ↦ 0) fourHourWMax (fun _ ↦ 0) fourHourTMax fourHourDemand
      (fun _ ↦ 100) (fun _ ↦ 100) fourHourRmpPW fourHourRmpPT (fun _ ↦ 0)) ∧
    rmpFullObj fourHourVcW fourHourVcT fourHourVcNsp fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) =
      ∑ s ∈ P.parts, rmpBlockObj s fourHourVcW fourHourVcT fourHourVcNsp
        fourHourRmpPW fourHourRmpPT (fun _ ↦ 0) := by
  intro muUp muDn link P
  have hfam := fourHourRmp_dualOptimal_family hθ0.le hθ1
  have hlink : link = ![false, true, true] := by
    ext j; fin_cases j
    · change link 0 = false
      exact @decide_eq_false _ (Classical.propDecidable _) (by simp [muUp, muDn])
    · change link 1 = true
      exact @decide_eq_true _ (Classical.propDecidable _)
        ⟨(), Or.inl (by norm_num [muUp]; linarith)⟩
    · change link 2 = true
      exact @decide_eq_true _ (Classical.propDecidable _)
        ⟨(), Or.inl (by norm_num [muUp]; linarith)⟩
  have hparts : P.parts = {({0} : Finset (Fin 4)), ({1, 2, 3} : Finset (Fin 4))} := by
    change (intervalPartitionOfFlags link).parts = _; rw [hlink]; decide
  have hcard : P.parts.card = 2 := by rw [hparts]; decide
  have heq := rmp_duality_eq_of_optimal hfam.1 hfam.2
  have hpOpt := hfam.1; rw [isRmpFullOptimal_iff] at hpOpt
  have hdOpt := hfam.2; rw [isRmpDualOptimal_iff] at hdOpt
  have hdec := alg1_flags_of_dual_decouples hpOpt.1 hdOpt.1 heq
  exact ⟨hparts, hcard, hdec⟩

end DualPartitionAlg

end Papers.arxiv_2310_19369
