module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import Papers.arxiv_2302_01253.TruncatedPentagonal

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Partitions

/-!
# Combinatorial Generating Series for Truncated Pentagonal Number Theorems

This module formalizes, under standard Lean axioms, the Gaussian polynomial generating identity
for rectangular partitions and the bijective generating-series identities matching the
Andrews--Merca and Xia--Zhao truncated pentagonal sums to the partition families $M_k(n)$ and
$\widetilde{P}_k(n)$ in Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new
combinatorial properties, congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Gaussian polynomials and rectangular partitions**: `qBinom_X_add_eq_sum_rectPartitions`.
- **Andrews--Merca combinatorial series match**: `partitionSeries_mul_truncAMSeries_sub_one`,
  `pentagonalSeries_mul_mkSeries_eq`.
- **Xia--Zhao combinatorial series match and recurrence**:
  `partitionSeries_mul_truncXZSeries_sub_one`, `pentagonalSeries_mul_pTildeSeries_eq`,
  `xz_am_relation_series`, `pTildeSeries_eq_mkSeries_add`, `pTildeCount_eq_mCount_add_pInt`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 689–713 (`\label{eq:9}`): `qBinom_X_add_eq_sum_rectPartitions`,
  `partitionSeries_mul_truncAMSeries_sub_one`, `pentagonalSeries_mul_mkSeries_eq`.
- Lines 736–742 (`\label{TPNTa}`): `partitionSeries_mul_truncXZSeries_sub_one`,
  `pentagonalSeries_mul_pTildeSeries_eq`, `xz_am_relation_series`, `pTildeSeries_eq_mkSeries_add`,
  `pTildeCount_eq_mCount_add_pInt`.

## Formalization notes

In `main.tex` lines 750–753, the intermediate expanded display omits the constant ($n = 0$) terms
of $p(n)$ and $b_6(n)$ and writes $q^{n(3n-1)/2}$ instead of $q^{3n(3n-1)}$; Theorem `\ref{Th:5a}`
itself (lines 391–397) and `\eqref{TPNTa}` (line 737) are unaffected.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Gaussian Polynomials and Restricted Partition Generating Series -/

private lemma mem_restricted_iff {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {q : n.Partition} :
    q ∈ Nat.Partition.restricted n P ↔ ∀ x ∈ q.parts, P x := by
  simp [Nat.Partition.restricted]

private lemma card_rectPartitions_succ_succ (a b j : ℕ) :
    #(rectPartitions (a + 1) (b + 1) j) =
      #(rectPartitions (a + 1) b j) +
        (if b + 1 ≤ j then #(rectPartitions a (b + 1) (j - (b + 1))) else 0) := by
  have hsplit : rectPartitions (a + 1) (b + 1) j =
      (rectPartitions (a + 1) (b + 1) j).filter (fun lam ↦ lam 0 ≤ b) ∪
        (rectPartitions (a + 1) (b + 1) j).filter (fun lam ↦ lam 0 = b + 1) := by
    ext lam; simp only [Finset.mem_union, Finset.mem_filter, mem_rectPartitions_iff]
    exact ⟨fun h ↦ (Nat.lt_or_eq_of_le (h.2.1 0)).elim
        (fun hlt ↦ Or.inl ⟨h, Nat.lt_succ_iff.mp hlt⟩) (fun heq ↦ Or.inr ⟨h, heq⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ((rectPartitions (a + 1) (b + 1) j).filter (fun lam ↦ lam 0 ≤ b))
      ((rectPartitions (a + 1) (b + 1) j).filter (fun lam ↦ lam 0 = b + 1)) := by
    rw [Finset.disjoint_left]; intro lam h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have h1 : (rectPartitions (a + 1) (b + 1) j).filter (fun lam ↦ lam 0 ≤ b) =
      rectPartitions (a + 1) b j := by
    ext lam; simp only [Finset.mem_filter, mem_rectPartitions_iff, isRectPartition_iff]
    exact ⟨fun ⟨⟨ha, hb, hs⟩, h0⟩ ↦ ⟨ha, fun i ↦ (ha (Fin.zero_le i)).trans h0, hs⟩,
      fun ⟨ha, hb, hs⟩ ↦ ⟨⟨ha, fun i ↦ (hb i).trans (Nat.le_succ b), hs⟩, hb 0⟩⟩
  rw [h1]; congr 1
  split_ifs with hj
  · refine Finset.card_bij (fun lam _ ↦ Fin.tail lam) ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_filter, mem_rectPartitions_iff, isRectPartition_iff] at hlam ⊢
      obtain ⟨⟨ha, hb, hs⟩, h0⟩ := hlam
      refine ⟨fun i₁ i₂ hij ↦ ha (Fin.succ_le_succ_iff.mpr hij), fun i ↦ hb (Fin.succ i), ?_⟩
      rw [Fin.sum_univ_succ, h0] at hs; change b + 1 + ∑ i, Fin.tail lam i = j at hs; omega
    · intro lam₁ h1' lam₂ h2' heq; simp only [Finset.mem_filter] at h1' h2'
      rw [← Fin.cons_self_tail lam₁, ← Fin.cons_self_tail lam₂, h1'.2, h2'.2, heq]
    · intro mu hmu; rw [mem_rectPartitions_iff, isRectPartition_iff] at hmu
      refine ⟨Fin.cons (b + 1) mu, ?_, by ext i; rfl⟩
      rw [Finset.mem_filter, mem_rectPartitions_iff, isRectPartition_iff]
      refine ⟨⟨?_, fun i ↦ Fin.cases le_rfl (fun j' ↦ hmu.2.1 j') i, ?_⟩, Fin.cons_zero _ _⟩
      · intro i₁ i₂ hij
        revert hij
        refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
        · intro _; exact le_rfl
        · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; exact hmu.2.1 j₂
        · intro hlt; exact absurd (Fin.le_def.mp hlt) (Nat.not_succ_le_zero _)
        · intro hij'; simp only [Fin.cons_succ]; exact hmu.1 (Fin.succ_le_succ_iff.mp hij')
      · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hmu.2.2]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro lam hlam h0; rw [mem_rectPartitions_iff, isRectPartition_iff] at hlam
    have hs := hlam.2.2; rw [Fin.sum_univ_succ, h0] at hs; omega

/-- Generating polynomial of rectangular partitions inside an `a × b` bounding box:
$\binom{a + b}{a}_X = \sum_{j = 0}^{a b} |\mathrm{rectPartitions}\, a\, b\, j| X^j$. -/
theorem qBinom_X_add_eq_sum_rectPartitions (R : Type*) [CommRing R] (a b : ℕ) :
    QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a =
      ∑ j ∈ Finset.Icc 0 (a * b),
        (#(rectPartitions a b j) : R) • (PowerSeries.X : R⟦X⟧) ^ j := by
  suffices h : ∀ n a b : ℕ, a + b = n →
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a =
        ∑ j ∈ Finset.Icc 0 (a * b), (#(rectPartitions a b j) : R) • (PowerSeries.X : R⟦X⟧) ^ j from
    h (a + b) a b rfl
  intro n; induction n with
  | zero =>
    intro a b hab; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    have hc : #(rectPartitions 0 0 0) = 1 := by
      have heq : rectPartitions 0 0 0 = {fun i ↦ Fin.elim0 i} := by
        ext lam; simp only [mem_rectPartitions_iff, Finset.mem_singleton, isRectPartition_iff]
        exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ h ▸ ⟨fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, by simp⟩⟩
      rw [heq, Finset.card_singleton]
    simp [hc]
  | succ n ih =>
    intro a b hab; rcases a with _ | a
    · have hc : #(rectPartitions 0 b 0) = 1 := by
        have heq : rectPartitions 0 b 0 = {fun i ↦ Fin.elim0 i} := by
          ext lam; simp only [mem_rectPartitions_iff, Finset.mem_singleton, isRectPartition_iff]
          exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ h ▸ ⟨fun i ↦ Fin.elim0 i,
            fun i ↦ Fin.elim0 i, by simp⟩⟩
        rw [heq, Finset.card_singleton]
      simp [hc]
    · rcases b with _ | b
      · have hc : #(rectPartitions (a + 1) 0 0) = 1 := by
          have heq : rectPartitions (a + 1) 0 0 = {fun _ ↦ 0} := by
            ext lam; simp only [mem_rectPartitions_iff, Finset.mem_singleton, isRectPartition_iff]
            exact ⟨fun h ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (h.2.1 i),
              fun h ↦ h ▸ ⟨antitone_const, fun _ ↦ le_rfl, by simp⟩⟩
          rw [heq, Finset.card_singleton]
        simp [hc]
      · rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by ring, QAnalogue.qBinom_succ_succ',
          show a + 1 + b - a = b + 1 by omega, ih (a + 1) b (by omega),
          show (a + 1) + b = a + (b + 1) by omega, ih a (b + 1) (by omega)]
        have hsum_step : ∑ j ∈ Finset.Icc 0 ((a + 1) * (b + 1)),
            (#(rectPartitions (a + 1) (b + 1) j) : R) • (PowerSeries.X : R⟦X⟧) ^ j =
            ∑ j ∈ Finset.Icc 0 ((a + 1) * (b + 1)),
              (#(rectPartitions (a + 1) b j) : R) • (PowerSeries.X : R⟦X⟧) ^ j +
            ∑ j ∈ Finset.Icc 0 ((a + 1) * (b + 1)),
              (if b + 1 ≤ j then (#(rectPartitions a (b + 1) (j - (b + 1))) : R) else 0) •
                (PowerSeries.X : R⟦X⟧) ^ j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [card_rectPartitions_succ_succ, Nat.cast_add, add_smul]; congr 1
          split_ifs <;> simp
        rw [hsum_step]; congr 1
        · refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by nlinarith)) fun j _ hj ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
          rcases hj with h0 | hgt
          · omega
          · rw [card_rectPartitions_eq_zero_of_mul_lt hgt]; simp
        · rw [Finset.mul_sum]
          have hsub_sum : ∑ j ∈ Finset.Icc (b + 1) ((a + 1) * (b + 1)),
              (#(rectPartitions a (b + 1) (j - (b + 1))) : R) • (PowerSeries.X : R⟦X⟧) ^ j =
              ∑ j ∈ Finset.Icc 0 ((a + 1) * (b + 1)),
                (if b + 1 ≤ j then (#(rectPartitions a (b + 1) (j - (b + 1))) : R) else 0) •
                  (PowerSeries.X : R⟦X⟧) ^ j := by
            have hcongr : ∑ j ∈ Finset.Icc (b + 1) ((a + 1) * (b + 1)),
                (#(rectPartitions a (b + 1) (j - (b + 1))) : R) • (PowerSeries.X : R⟦X⟧) ^ j =
                ∑ j ∈ Finset.Icc (b + 1) ((a + 1) * (b + 1)),
                  (if b + 1 ≤ j then (#(rectPartitions a (b + 1) (j - (b + 1))) : R) else 0) •
                    (PowerSeries.X : R⟦X⟧) ^ j :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hj).1 h]
            rw [hcongr]
            refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le _))
              fun j hj1 hj2 ↦ ?_
            rw [Finset.mem_Icc] at hj1
            rw [Finset.mem_Icc, not_and_or, not_le] at hj2
            rcases hj2 with hlt | hgt
            · simp [hlt.not_ge]
            · omega
          rw [← hsub_sum]
          have hmul_ab : (a + 1) * (b + 1) = a * (b + 1) + (b + 1) := add_one_mul a (b + 1)
          refine Finset.sum_nbij' (fun j ↦ j + (b + 1)) (fun j ↦ j - (b + 1))
            (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun j _ ↦ by omega)
            (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
            fun j _ ↦ by rw [mul_smul_comm, Nat.add_sub_cancel, ← pow_add, add_comm (b + 1) j]

private lemma coeff_qBinom_X_add_eq (R : Type*) [CommRing R] (a b j : ℕ) :
    (QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a).coeff j =
      (#(rectPartitions a b j) : R) := by
  rw [qBinom_X_add_eq_sum_rectPartitions, map_sum]
  by_cases hj : j ≤ a * b
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)
  · rw [card_rectPartitions_eq_zero_of_mul_lt (Nat.lt_of_not_ge hj), Nat.cast_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi' := (Finset.mem_Icc.mp hi).2; simp [show j ≠ i by omega]

private lemma invOfUnit_qPochhammer_eq_mk_restricted (n : ℕ) :
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X n) 1 =
      PowerSeries.mk fun m ↦ (#(Nat.Partition.restricted m (· ≤ n)) : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hcc := constantCoeff_qPochhammer_X (R := ℤ) n
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcc, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  have h1 : QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X n =
      ∏' i : ℕ, if i + 1 ≤ n then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1 := by
    rw [QAnalogue.qPochhammer_self_eq_prod_range, tprod_eq_prod (s := Finset.range n) fun i hi ↦ ?_]
    · exact Finset.prod_congr rfl fun i hi ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) (by omega)).symm
    · rw [Finset.mem_range, not_lt] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hm1 : Multipliable fun i : ℕ ↦
      if i + 1 ≤ n then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1 :=
    multipliable_of_ne_finset_one (s := Finset.range n) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [h1, ← hm1.tprod_mul (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (· ≤ n))]
  have hfac : (fun i : ℕ ↦ (if i + 1 ≤ n then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1) *
      if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) = fun _ ↦ 1 := by
    funext i; split_ifs with hi
    · simp_rw [pow_mul]
      exact tsum_pow_mul_one_sub (f := (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) (by simp)
    · exact mul_one 1
  rw [hfac, tprod_one]

private lemma invOfUnit_tprod_tail_eq_mk_restricted (a : ℕ) (ha : 1 ≤ a) :
    PowerSeries.invOfUnit (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + m))) 1 =
      PowerSeries.mk fun m ↦ (#(Nat.Partition.restricted m (a ≤ ·)) : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hcc := constantCoeff_tprod_tail (R := ℤ) a ha
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcc, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  have heq1 : (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + m))) =
      ∏' i : ℕ, if a ≤ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1 := by
    have he : Function.Injective (fun m : ℕ ↦ a - 1 + m) := fun x y h ↦ by dsimp only at h; omega
    rw [← he.tprod_eq (f := fun i ↦
        if a ≤ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1) ?_]
    · exact tprod_congr fun m ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a ≤ a - 1 + m + 1) h,
          show a - 1 + m + 1 = a + m by omega]
    · rw [Function.mulSupport_subset_iff]; intro i hi; by_contra hnot; apply hi
      have hna : ¬ a ≤ i + 1 := fun hle ↦ hnot ⟨i + 1 - a, by dsimp only; omega⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hna
  have hm1 : Multipliable fun i : ℕ ↦
      if a ≤ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1 :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i hi ↦ by
        have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        split_ifs
        · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
        · simp).multipliable
  rw [heq1, ← hm1.tprod_mul (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (a ≤ ·))]
  have hfac : (fun i : ℕ ↦ (if a ≤ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1) *
      if a ≤ i + 1 then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) = fun _ ↦ 1 := by
    funext i; split_ifs with hi
    · simp_rw [pow_mul]
      exact tsum_pow_mul_one_sub (f := (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) (by simp)
    · exact mul_one 1
  rw [hfac, tprod_one]

/-! ### 2. Conjugate Partitions and Multiset Decomposition Helpers -/

private lemma card_parts_le_iff_conjugate_le {m : ℕ} (n : ℕ) (p : m.Partition) :
    p.parts.card ≤ n ↔ ∀ x ∈ p.conjugate.parts, x ≤ n := by
  have hrow : (YoungDiagram.ofPartition p.conjugate).rowLen 0 ≤ n ↔
      ∀ x ∈ p.conjugate.parts, x ≤ n := by
    constructor
    · intro h x hx
      have hx' : x ∈ (YoungDiagram.ofPartition p.conjugate).rowLens := by
        rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]; exact hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
      rw [YoungDiagram.get_rowLens]
      exact ((YoungDiagram.ofPartition p.conjugate).rowLen_anti 0 i (Nat.zero_le i)).trans h
    · intro h
      rcases Nat.eq_zero_or_pos ((YoungDiagram.ofPartition p.conjugate).rowLen 0) with h0 | hpos
      · rw [h0]; exact Nat.zero_le n
      · have hlt : 0 < (YoungDiagram.ofPartition p.conjugate).colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
        have hlen : 0 < (YoungDiagram.ofPartition p.conjugate).rowLens.length := by
          rwa [YoungDiagram.length_rowLens]
        have hmem : (YoungDiagram.ofPartition p.conjugate).rowLens[0] ∈ p.conjugate.parts := by
          rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
          exact List.getElem_mem hlen
        rw [YoungDiagram.get_rowLens] at hmem; exact h _ hmem
  rw [← hrow, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_zero_ofPartition]

private lemma forall_le_iff_conjugate_card_le {m : ℕ} (n : ℕ) (p : m.Partition) :
    (∀ x ∈ p.parts, x ≤ n) ↔ p.conjugate.parts.card ≤ n := by
  have h := (card_parts_le_iff_conjugate_le n p.conjugate).symm
  simpa only [Nat.Partition.conjugate_conjugate] using h

private lemma sum_Icc_one_pred (k : ℕ) : ∑ i ∈ Finset.Icc 1 (k - 1), i = k.choose 2 := by
  rw [Nat.choose_two_right]; cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hsum := Finset.sum_range_id (k + 1)
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), zero_add, Nat.add_sub_cancel] at hsum
    exact hsum

private lemma multiset_filter_add_replicate_zero (M : Multiset ℕ) :
    M.filter (· ≠ 0) + Multiset.replicate (M.count 0) 0 = M := by
  ext x; rw [Multiset.count_add, Multiset.count_replicate]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, eq_comm]

private lemma filter_ne_zero_add_replicate_zero (M : Multiset ℕ) (hM : ∀ x ∈ M, x ≠ 0)
    (c : ℕ) : (M + Multiset.replicate c 0).filter (· ≠ 0) = M := by
  have h0 : (Multiset.replicate c 0).filter (· ≠ 0) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      simp only [Multiset.mem_filter, Multiset.mem_replicate] at hx; exact hx.2 hx.1.2
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hM, h0, add_zero]

private lemma sum_Icc_val (a b : ℕ) :
    ((Finset.Icc a b).val : Multiset ℕ).sum = ∑ i ∈ Finset.Icc a b, i := by
  change (Finset.Icc a b).val.sum = ((Finset.Icc a b).val.map fun i ↦ i).sum
  rw [Multiset.map_id']

private lemma le_Icc_filter {N a b : ℕ} (p : N.Partition) (P : ℕ → Prop) [DecidablePred P]
    (h1 : ∀ m, a ≤ m → m ≤ b → m ∈ p.parts) (hP : ∀ m, a ≤ m → m ≤ b → P m) :
    (Finset.Icc a b).val ≤ p.parts.filter P :=
  Multiset.le_iff_count.mpr fun x ↦ by
    by_cases hx : x ∈ (Finset.Icc a b).val
    · have hmem := Finset.mem_Icc.mp (Finset.mem_val.mp hx)
      rw [(Multiset.nodup_iff_count_le_one.mp (Finset.Icc a b).nodup x).antisymm
        (Multiset.one_le_count_iff_mem.mpr hx)]
      exact Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_filter.mpr ⟨h1 x hmem.1 hmem.2, hP x hmem.1 hmem.2⟩)
    · simp [Multiset.count_eq_zero.mpr hx]

/-! ### 3. Bijective Decomposition for $M_k(N)$ and $\widetilde{P}_k(N)$ -/

section MkBijection

private def mkN (k : ℕ) {N : ℕ} (p : N.Partition) : ℕ := (p.parts.filter (k < ·)).card

private def mkLpp (k : ℕ) {N : ℕ} (p : N.Partition) : Multiset ℕ :=
  ((p.parts.filter (k < ·)).map (· - (k + 1))).filter (· ≠ 0)

private def mkSp (k : ℕ) {N : ℕ} (p : N.Partition) : Multiset ℕ :=
  p.parts.filter (· < k) - (Finset.Icc 1 (k - 1)).val

private def mkAB (k : ℕ) {N : ℕ} (p : N.Partition) : ℕ × ℕ :=
  ((mkLpp k p).sum, (mkSp k p).sum)

private noncomputable def mkBuildPart {k N n a b : ℕ}
    (hN : k.choose 2 + (k + 1) * n + (a + b) = N)
    (q₁ : ↥(Nat.Partition.restricted a (· ≤ n)))
    (lam : ↥(rectPartitions (k - 1) (n - k) b)) : N.Partition :=
  let I := (Finset.Icc 1 (k - 1)).val
  let q₀ := q₁.1.conjugate
  have hq₀ : q₀.parts.card ≤ n :=
    (forall_le_iff_conjugate_card_le n q₁.1).mp (mem_restricted_iff.mp q₁.2)
  let L := (q₀.parts + Multiset.replicate (n - q₀.parts.card) 0).map (· + (k + 1))
  let nu := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1.conjugate
  let parts : Multiset ℕ := I + nu.parts + L
  have hI_sum : I.sum = k.choose 2 := by rw [sum_Icc_val, sum_Icc_one_pred]
  have hL_sum : L.sum = (k + 1) * n + a := by
    dsimp [L]
    rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, Multiset.card_add, Multiset.card_replicate,
      Nat.add_sub_of_le hq₀, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero,
      add_zero, q₀.parts_sum, mul_comm n (k + 1), add_comm a _]
  have hsum : parts.sum = N := by
    dsimp [parts]; rw [Multiset.sum_add, Multiset.sum_add, hI_sum, nu.parts_sum, hL_sum]; omega
  ⟨parts, fun {y} hy ↦ by
    simp only [parts, Multiset.mem_add] at hy
    rcases hy with (hy | hy) | hy
    · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).1
    · exact nu.parts_pos hy
    · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; omega, hsum⟩

private lemma mkBuildPart_filter_lt {k N n a b : ℕ} (hk : 1 ≤ k)
    (hN : k.choose 2 + (k + 1) * n + (a + b) = N)
    (q₁ : ↥(Nat.Partition.restricted a (· ≤ n)))
    (lam : ↥(rectPartitions (k - 1) (n - k) b)) :
    (mkBuildPart hN q₁ lam).parts.filter (· < k) =
      (Finset.Icc 1 (k - 1)).val +
        (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1.conjugate.parts := by
  set nu_conj := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1
  have hnu_parts : ∀ y ∈ nu_conj.conjugate.parts, y ≤ k - 1 :=
    (card_parts_le_iff_conjugate_le (k - 1) nu_conj).mp
      (rectPartitionsEquivPartition (k - 1) (n - k) b lam).2.1
  change ((Finset.Icc 1 (k - 1)).val + nu_conj.conjugate.parts + _).filter (· < k) = _
  have h0 : (((q₁.1.conjugate.parts +
      Multiset.replicate (n - q₁.1.conjugate.parts.card) 0).map (· + (k + 1))).filter (· < k)) =
      0 :=
    Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨hy1, hlt⟩ := Multiset.mem_filter.mp hy
      obtain ⟨_, _, hxy⟩ := Multiset.mem_map.mp hy1
      omega
  rw [Multiset.filter_add, h0, add_zero, Multiset.filter_eq_self.mpr]
  intro y hy; rcases Multiset.mem_add.mp hy with hy | hy
  · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).2; omega
  · have := hnu_parts y hy; omega

private lemma mkBuildPart_filter_gt {k N n a b : ℕ}
    (hN : k.choose 2 + (k + 1) * n + (a + b) = N)
    (q₁ : ↥(Nat.Partition.restricted a (· ≤ n)))
    (lam : ↥(rectPartitions (k - 1) (n - k) b)) :
    (mkBuildPart hN q₁ lam).parts.filter (k < ·) =
      (q₁.1.conjugate.parts +
        Multiset.replicate (n - q₁.1.conjugate.parts.card) 0).map (· + (k + 1)) := by
  set nu_conj := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1
  have hnu_parts : ∀ y ∈ nu_conj.conjugate.parts, y ≤ k - 1 :=
    (card_parts_le_iff_conjugate_le (k - 1) nu_conj).mp
      (rectPartitionsEquivPartition (k - 1) (n - k) b lam).2.1
  change ((Finset.Icc 1 (k - 1)).val + nu_conj.conjugate.parts + _).filter (k < ·) = _
  have h0 : ((Finset.Icc 1 (k - 1)).val + nu_conj.conjugate.parts).filter (k < ·) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.mp hy
      rcases Multiset.mem_add.mp hy1 with hy' | hy'
      · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hy')).2; omega
      · have := hnu_parts y hy'; omega
  rw [Multiset.filter_add, h0, zero_add, Multiset.filter_eq_self.mpr]
  intro y hy; obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; omega

private noncomputable def mkFiberEquiv {k N n a b : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hN : k.choose 2 + (k + 1) * n + (a + b) = N) :
    {p : N.Partition // p ∈ mkPartitions k N ∧ mkN k p = n ∧ mkAB k p = (a, b)} ≃
      ↥(Nat.Partition.restricted a (· ≤ n)) × ↥(rectPartitions (k - 1) (n - k) b) where
  toFun p :=
    let hp := mem_mkPartitions.mp p.2.1
    let I := (Finset.Icc 1 (k - 1)).val
    let S := p.1.parts.filter (· < k)
    let L'' := mkLpp k p.1
    let S' := mkSp k p.1
    have ha : L''.sum = a := (Prod.ext_iff.mp p.2.2.2).1
    have hb : S'.sum = b := (Prod.ext_iff.mp p.2.2.2).2
    let q₀ : Nat.Partition a := ⟨L'', fun {_} hx ↦
      Nat.pos_of_ne_zero (Multiset.mem_filter.mp hx).2, ha⟩
    have hq₀ : q₀.parts.card ≤ n := by
      dsimp [q₀, L'', mkLpp]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
        ((Multiset.card_map _ _).trans p.2.2.1)
    let mu : Nat.Partition b := ⟨S', fun {_} hx ↦
      p.1.parts_pos (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).1,
      hb⟩
    have hI : I ≤ S := le_Icc_filter p.1 (· < k) (fun m hm1 hmk ↦ hp.1 m hm1 (by omega))
      (fun _ _ hmk ↦ by omega)
    have hS_add : I + S' = S := add_tsub_cancel_of_le hI
    have hScard : S.card = k - 1 + S'.card := by
      have hc := congrArg Multiset.card hS_add; simpa [I] using hc.symm
    have hmu_le : mu.conjugate.parts.card ≤ k - 1 :=
      (forall_le_iff_conjugate_card_le (k - 1) mu).mp fun x hx ↦ by
        have hxS := (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).2
        omega
    have hmu_parts : ∀ x ∈ mu.conjugate.parts, x ≤ n - k :=
      (card_parts_le_iff_conjugate_le (n - k) mu).mp (by
        have hlt : S.card < n := p.2.2.1 ▸ hp.2.2
        dsimp [mu]; omega)
    (⟨q₀.conjugate, mem_restricted_iff.mpr
        ((card_parts_le_iff_conjugate_le n q₀).mp hq₀)⟩,
     (rectPartitionsEquivPartition (k - 1) (n - k) b).symm ⟨mu.conjugate, hmu_le, hmu_parts⟩)
  invFun x :=
    let q₁ := x.1; let lam := x.2
    let p := mkBuildPart hN q₁ lam
    let q₀ := q₁.1.conjugate
    have hq₀ : q₀.parts.card ≤ n :=
      (forall_le_iff_conjugate_card_le n q₁.1).mp (mem_restricted_iff.mp q₁.2)
    let nu_conj := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1
    have hnu_conj := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).2
    let nu := nu_conj.conjugate
    have hnu_card : nu.parts.card ≤ n - k :=
      (forall_le_iff_conjugate_card_le (n - k) nu_conj).mp hnu_conj.2
    have hnu_parts : ∀ y ∈ nu.parts, y ≤ k - 1 :=
      (card_parts_le_iff_conjugate_le (k - 1) nu_conj).mp hnu_conj.1
    have hS := mkBuildPart_filter_lt hk hN q₁ lam
    have hL := mkBuildPart_filter_gt hN q₁ lam
    have hp_mem : p ∈ mkPartitions k N := by
      rw [mem_mkPartitions]; refine ⟨fun m hm1 hmk ↦ ?_, fun hk_mem ↦ ?_, ?_⟩
      · change m ∈ (Finset.Icc 1 (k - 1)).val + nu.parts + _
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
          (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)))))
      · change k ∈ (Finset.Icc 1 (k - 1)).val + nu.parts + _ at hk_mem
        simp only [Multiset.mem_add] at hk_mem
        rcases hk_mem with (hy | hy) | hy
        · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).2; omega
        · have := hnu_parts k hy; omega
        · obtain ⟨_, _, hye⟩ := Multiset.mem_map.mp hy; omega
      · rw [hS, hL, Multiset.card_add, show (Finset.Icc 1 (k - 1)).val.card = k - 1 by simp,
          Multiset.card_map, Multiset.card_add, Multiset.card_replicate, Nat.add_sub_of_le hq₀]
        change k - 1 + nu.parts.card < n; omega
    have hn_eq : mkN k p = n := by
      rw [mkN, hL, Multiset.card_map, Multiset.card_add, Multiset.card_replicate,
        Nat.add_sub_of_le hq₀]
    have hLpp_eq : mkLpp k p = q₀.parts := by
      have hid : ((fun x ↦ x - (k + 1)) ∘ fun x ↦ x + (k + 1)) = id :=
        funext fun y ↦ Nat.add_sub_cancel y (k + 1)
      rw [mkLpp, hL, Multiset.map_map, hid, Multiset.map_id]
      exact filter_ne_zero_add_replicate_zero q₀.parts (fun y hy ↦ (q₀.parts_pos hy).ne') _
    have hSp_eq : mkSp k p = nu.parts := by
      rw [mkSp, hS, add_comm, Multiset.add_sub_cancel_right]
    ⟨p, hp_mem, hn_eq, Prod.ext (by rw [mkAB, hLpp_eq, q₀.parts_sum])
      (by rw [mkAB, hSp_eq, nu.parts_sum])⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only [mkBuildPart]
    have hp := mem_mkPartitions.mp p.2.1
    set I := (Finset.Icc 1 (k - 1)).val
    set S := p.1.parts.filter (· < k)
    set L := p.1.parts.filter (k < ·)
    have hsplit : p.1.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· < k) p.1.parts]
      congr 1; exact Multiset.filter_congr fun x hx ↦ by
        have hne : x ≠ k := fun h ↦ hp.2.1 (h ▸ hx); omega
    have hS_add : I + mkSp k p.1 = S :=
      add_tsub_cancel_of_le (le_Icc_filter p.1 (· < k) (fun m hm1 hmk ↦ hp.1 m hm1 (by omega))
        (fun _ _ hmk ↦ by omega))
    have hL_eq :
        ((mkLpp k p.1) + Multiset.replicate (n - (mkLpp k p.1).card) 0).map (· + (k + 1)) = L := by
      set L' := L.map (· - (k + 1))
      have hcard : (mkLpp k p.1).card + L'.count 0 = n := by
        have hc := congrArg Multiset.card (multiset_filter_add_replicate_zero L')
        rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map] at hc
        exact hc.trans p.2.2.1
      rw [show n - (mkLpp k p.1).card = L'.count 0 by omega]
      change ((L'.filter (· ≠ 0)) + Multiset.replicate (L'.count 0) 0).map (· + (k + 1)) = L
      rw [multiset_filter_add_replicate_zero, Multiset.map_map]
      refine (Multiset.map_congr rfl fun y hy ↦ ?_).trans (Multiset.map_id L)
      have := (Multiset.mem_filter.mp hy).2
      simp only [Function.comp_apply, id_eq]; omega
    simp only [Equiv.apply_symm_apply, Nat.Partition.conjugate_conjugate]
    change I + mkSp k p.1 +
      ((mkLpp k p.1) + Multiset.replicate (n - (mkLpp k p.1).card) 0).map (· + (k + 1)) = p.1.parts
    rw [hS_add, hL_eq, ← hsplit]
  right_inv x := by
    rcases x with ⟨q₁, lam⟩
    set p := mkBuildPart hN q₁ lam
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · apply Nat.Partition.ext
      have hLpp : mkLpp k p = q₁.1.conjugate.parts := by
        have hid : ((fun x ↦ x - (k + 1)) ∘ fun x ↦ x + (k + 1)) = id :=
          funext fun y ↦ Nat.add_sub_cancel y (k + 1)
        rw [mkLpp, mkBuildPart_filter_gt hN q₁ lam, Multiset.map_map, hid, Multiset.map_id]
        exact filter_ne_zero_add_replicate_zero q₁.1.conjugate.parts
          (fun y hy ↦ (q₁.1.conjugate.parts_pos hy).ne') _
      have hq0' : (⟨mkLpp k p, fun hi ↦ q₁.1.conjugate.parts_pos (hLpp ▸ hi),
          hLpp ▸ q₁.1.conjugate.parts_sum⟩ : Nat.Partition a) = q₁.1.conjugate := by
        ext1; exact hLpp
      rw [hq0', Nat.Partition.conjugate_conjugate]
    · set nu := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1.conjugate
      have hSp : mkSp k p = nu.parts := by
        rw [mkSp, mkBuildPart_filter_lt hk hN q₁ lam, add_comm, Multiset.add_sub_cancel_right]
      have hmu : (⟨mkSp k p, fun hi ↦ nu.parts_pos (hSp ▸ hi),
          hSp ▸ nu.parts_sum⟩ : Nat.Partition b) = nu := by
        ext1; exact hSp
      have hnu_conj := (rectPartitionsEquivPartition (k - 1) (n - k) b lam).2
      have hmu_eq : (⟨mkSp k p, fun hi ↦ nu.parts_pos (hSp ▸ hi),
          hSp ▸ nu.parts_sum⟩ : Nat.Partition b).conjugate =
          (rectPartitionsEquivPartition (k - 1) (n - k) b lam).1 := by
        rw [hmu, Nat.Partition.conjugate_conjugate]
      have hmu_conj : (⟨(⟨mkSp k p, fun hi ↦ nu.parts_pos (hSp ▸ hi),
          hSp ▸ nu.parts_sum⟩ : Nat.Partition b).conjugate,
          hmu_eq ▸ hnu_conj.1, hmu_eq ▸ hnu_conj.2⟩ :
          {μ : Nat.Partition b // μ.parts.card ≤ k - 1 ∧ ∀ x ∈ μ.parts, x ≤ n - k}) =
          rectPartitionsEquivPartition (k - 1) (n - k) b lam :=
        Subtype.ext hmu_eq
      rw [hmu_conj]; exact congrArg Subtype.val ((rectPartitionsEquivPartition _ _ _).left_inv _)

private lemma card_mkPartitions_eq_sum (k N : ℕ) (hk : 1 ≤ k) :
    mCount k N =
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ k ≤ n ∧ k.choose 2 + (k + 1) * n ≤ N),
        ∑ ab ∈ Finset.antidiagonal (N - (k.choose 2 + (k + 1) * n)),
          #(Nat.Partition.restricted ab.1 (· ≤ n)) * #(rectPartitions (k - 1) (n - k) ab.2) := by
  classical
  let I := (Finset.Icc 1 (k - 1)).val
  have hI_sum : I.sum = k.choose 2 := by rw [sum_Icc_val, sum_Icc_one_pred]
  have hmem_n : ∀ p ∈ mkPartitions k N,
      mkN k p ∈ (Finset.range (N + 1)).filter (fun n ↦ k ≤ n ∧ k.choose 2 + (k + 1) * n ≤ N) := by
    intro p hp; have hhp := mem_mkPartitions.mp hp
    set S := p.parts.filter (· < k); set L := p.parts.filter (k < ·)
    have hsplit : p.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· < k) p.parts]
      congr 1; exact Multiset.filter_congr fun x hx ↦ by
        have hne : x ≠ k := fun h ↦ hhp.2.1 (h ▸ hx); omega
    have hI : I ≤ S := le_Icc_filter p (· < k) (fun m hm1 hmk ↦ hhp.1 m hm1 (by omega))
      (fun _ _ hmk ↦ by omega)
    have hS_add : I + mkSp k p = S := add_tsub_cancel_of_le hI
    have hScard : S.card = k - 1 + (mkSp k p).card := by
      have hc := congrArg Multiset.card hS_add; simpa [I] using hc.symm
    have hlt_SL : S.card < mkN k p := hhp.2.2
    have hkn : k ≤ mkN k p := by omega
    have hLge : (k + 1) * mkN k p ≤ L.sum := by
      simpa [mul_comm, mkN] using L.card_nsmul_le_sum (a := k + 1) fun x hx ↦ by
        have := (Multiset.mem_filter.mp hx).2; omega
    have hSsum : S.sum = k.choose 2 + (mkSp k p).sum := by
      have hc := (congrArg Multiset.sum hS_add).symm
      rwa [Multiset.sum_add, hI_sum] at hc
    have htot : S.sum + L.sum = N := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
    have hn_le : mkN k p ≤ (k + 1) * mkN k p := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    have hnN : mkN k p < N + 1 := by omega
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hnN, hkn, by omega⟩
  rw [mCount_def, Finset.card_eq_sum_card_fiberwise hmem_n]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  have hmem_ab : ∀ p ∈ (mkPartitions k N).filter (fun p ↦ mkN k p = n),
      mkAB k p ∈ Finset.antidiagonal (N - (k.choose 2 + (k + 1) * n)) := by
    intro p hp; obtain ⟨hp', hn'⟩ := Finset.mem_filter.mp hp; have hhp := mem_mkPartitions.mp hp'
    set S := p.parts.filter (· < k); set L := p.parts.filter (k < ·)
    have hsplit : p.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· < k) p.parts]
      congr 1; exact Multiset.filter_congr fun x hx ↦ by
        have hne : x ≠ k := fun h ↦ hhp.2.1 (h ▸ hx); omega
    have hS_add : I + mkSp k p = S :=
      add_tsub_cancel_of_le (le_Icc_filter p (· < k) (fun m hm1 hmk ↦ hhp.1 m hm1 (by omega))
        (fun _ _ hmk ↦ by omega))
    have hSsum : S.sum = k.choose 2 + (mkSp k p).sum := by
      have hc := (congrArg Multiset.sum hS_add).symm
      rwa [Multiset.sum_add, hI_sum] at hc
    have hLsum : L.sum = (k + 1) * n + (mkLpp k p).sum := by
      set L' := L.map (· - (k + 1))
      have hL_eq : L = L'.map (· + (k + 1)) := by
        rw [Multiset.map_map]
        exact ((Multiset.map_congr rfl fun x hx ↦ by
          have := (Multiset.mem_filter.mp hx).2
          simp only [Function.comp_apply, id_eq]; omega).trans (Multiset.map_id L)).symm
      have hLsum' : L.sum = L'.sum + (k + 1) * L'.card := by
        conv_lhs => rw [hL_eq, Multiset.sum_map_add]
        simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]
      have hLpp : L'.sum = (mkLpp k p).sum := by
        have hc := congrArg Multiset.sum (multiset_filter_add_replicate_zero L')
        simpa [mkLpp] using hc.symm
      have hLc : L'.card = n := by rw [Multiset.card_map]; exact hn'
      rw [hLsum', hLc, hLpp]; ring
    have htot : S.sum + L.sum = N := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
    rw [Finset.mem_antidiagonal]; dsimp [mkAB]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmem_ab]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  have hfib :
      #(((mkPartitions k N).filter (fun p ↦ mkN k p = n)).filter fun p ↦ mkAB k p = (a, b)) =
        Fintype.card {p : N.Partition // p ∈ mkPartitions k N ∧ mkN k p = n ∧ mkAB k p = (a, b)} :=
    by rw [Fintype.card_subtype]; congr 1; ext p; simp [and_assoc]
  rw [hfib, Fintype.card_congr (mkFiberEquiv hk hn.2.1 (by omega)), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

end MkBijection

section PTildeBijection

private noncomputable def pTildeIdx (k : ℕ) {N : ℕ} (p : N.Partition) : ℕ :=
  if h : (p.parts.filter (k < ·)).toFinset.Nonempty then
    (p.parts.filter (k < ·)).toFinset.min' h - (k + 1)
  else 0

private def pTildeSp (k : ℕ) {N : ℕ} (p : N.Partition) : Multiset ℕ :=
  p.parts.filter (· ≤ k) - (Finset.Icc 1 k).val

private noncomputable def pTildeLp (k : ℕ) {N : ℕ} (p : N.Partition) : Multiset ℕ :=
  p.parts.filter (k < ·) - Multiset.replicate (k + 1) (pTildeIdx k p + k + 1)

private noncomputable def pTildeCD (k : ℕ) {N : ℕ} (p : N.Partition) : ℕ × ℕ :=
  ((pTildeSp k p).sum, (pTildeLp k p).sum)

private lemma pTildeIdx_eq_of_mem {k N : ℕ} {p : N.Partition} (hp : p ∈ pTildePartitions k N) :
    ∃ a ∈ p.parts, k < a ∧ (∀ b ∈ p.parts, k < b → a ≤ b) ∧ k + 1 ≤ p.parts.count a ∧
      pTildeIdx k p + k + 1 = a := by
  obtain ⟨_, a, ha, hka, hmin, hcnt⟩ := mem_pTildePartitions.mp hp
  have hne : (p.parts.filter (k < ·)).toFinset.Nonempty :=
    ⟨a, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ha, hka⟩)⟩
  have hmin_eq : (p.parts.filter (k < ·)).toFinset.min' hne = a :=
    (Finset.min'_eq_iff _ hne a).mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ha, hka⟩), fun b hb ↦ by
        obtain ⟨hbp, hkb⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)
        exact hmin b hbp hkb⟩
  refine ⟨a, ha, hka, hmin, hcnt, ?_⟩
  rw [pTildeIdx]; split_ifs
  rw [hmin_eq]; omega

private def pTildeBuildPart {k N n c d : ℕ}
    (hN : k * (k + 1) / 2 + (n + k + 1) * (k + 1) + (c + d) = N)
    (q₁ : ↥(Nat.Partition.restricted c (· ≤ k)))
    (q₂ : ↥(Nat.Partition.restricted d (n + k + 1 ≤ ·))) : N.Partition :=
  let I := (Finset.Icc 1 k).val
  let a := n + k + 1
  let parts : Multiset ℕ := I + q₁.1.parts + Multiset.replicate (k + 1) a + q₂.1.parts
  have hI_sum : I.sum = k * (k + 1) / 2 := by
    rw [sum_Icc_val, show k = (k + 1) - 1 by omega, sum_Icc_one_pred, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm]
  have hsum : parts.sum = N := by
    simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hI_sum, q₁.1.parts_sum,
      q₂.1.parts_sum, a]
    nlinarith
  ⟨parts, fun {y} hy ↦ by
    simp only [parts, Multiset.mem_add] at hy
    rcases hy with ((hy | hy) | hy) | hy
    · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).1
    · exact q₁.1.parts_pos hy
    · rw [Multiset.eq_of_mem_replicate hy]; omega
    · exact q₂.1.parts_pos hy, hsum⟩

private lemma pTildeBuildPart_filter_le {k N n c d : ℕ}
    (hN : k * (k + 1) / 2 + (n + k + 1) * (k + 1) + (c + d) = N)
    (q₁ : ↥(Nat.Partition.restricted c (· ≤ k)))
    (q₂ : ↥(Nat.Partition.restricted d (n + k + 1 ≤ ·))) :
    (pTildeBuildPart hN q₁ q₂).parts.filter (· ≤ k) = (Finset.Icc 1 k).val + q₁.1.parts := by
  have hq₁_le := mem_restricted_iff.mp q₁.2
  have hq₂_ge := mem_restricted_iff.mp q₂.2
  change ((Finset.Icc 1 k).val + q₁.1.parts + Multiset.replicate (k + 1) (n + k + 1) +
    q₂.1.parts).filter (· ≤ k) = _
  have h0_rep : (Multiset.replicate (k + 1) (n + k + 1)).filter (· ≤ k) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.mp hy
      rw [Multiset.eq_of_mem_replicate hy1] at hy2; omega
  have h0_q2 : q₂.1.parts.filter (· ≤ k) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.mp hy
      have := hq₂_ge y hy1; omega
  rw [Multiset.filter_add, Multiset.filter_add, h0_rep, h0_q2, add_zero, add_zero,
    Multiset.filter_eq_self.mpr]
  intro y hy; rcases Multiset.mem_add.mp hy with hy | hy
  · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).2
  · exact hq₁_le y hy

private lemma pTildeBuildPart_filter_gt {k N n c d : ℕ}
    (hN : k * (k + 1) / 2 + (n + k + 1) * (k + 1) + (c + d) = N)
    (q₁ : ↥(Nat.Partition.restricted c (· ≤ k)))
    (q₂ : ↥(Nat.Partition.restricted d (n + k + 1 ≤ ·))) :
    (pTildeBuildPart hN q₁ q₂).parts.filter (k < ·) =
      Multiset.replicate (k + 1) (n + k + 1) + q₂.1.parts := by
  have hq₁_le := mem_restricted_iff.mp q₁.2
  have hq₂_ge := mem_restricted_iff.mp q₂.2
  change ((Finset.Icc 1 k).val + q₁.1.parts + Multiset.replicate (k + 1) (n + k + 1) +
    q₂.1.parts).filter (k < ·) = _
  have h0 : ((Finset.Icc 1 k).val + q₁.1.parts).filter (k < ·) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.mp hy
      rcases Multiset.mem_add.mp hy1 with hy' | hy'
      · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hy')).2; omega
      · have := hq₁_le y hy'; omega
  rw [add_assoc ((Finset.Icc 1 k).val + q₁.1.parts), Multiset.filter_add, h0, zero_add,
    Multiset.filter_eq_self.mpr]
  intro y hy; rcases Multiset.mem_add.mp hy with hy | hy
  · rw [Multiset.eq_of_mem_replicate hy]; omega
  · have := hq₂_ge y hy; omega

private lemma pTildeIdx_buildPart {k N n c d : ℕ}
    (hN : k * (k + 1) / 2 + (n + k + 1) * (k + 1) + (c + d) = N)
    (q₁ : ↥(Nat.Partition.restricted c (· ≤ k)))
    (q₂ : ↥(Nat.Partition.restricted d (n + k + 1 ≤ ·))) :
    pTildeIdx k (pTildeBuildPart hN q₁ q₂) = n := by
  have hq₂_ge := mem_restricted_iff.mp q₂.2
  have hL := pTildeBuildPart_filter_gt hN q₁ q₂
  have hmem : n + k + 1 ∈ ((pTildeBuildPart hN q₁ q₂).parts.filter (k < ·)).toFinset := by
    rw [Multiset.mem_toFinset, hL]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩))
  have hne : ((pTildeBuildPart hN q₁ q₂).parts.filter (k < ·)).toFinset.Nonempty :=
    ⟨n + k + 1, hmem⟩
  have hmin : ((pTildeBuildPart hN q₁ q₂).parts.filter (k < ·)).toFinset.min' hne = n + k + 1 := by
    refine (Finset.min'_eq_iff _ hne (n + k + 1)).mpr ⟨hmem, fun b hb ↦ ?_⟩
    rw [Multiset.mem_toFinset, hL] at hb
    rcases Multiset.mem_add.mp hb with hb | hb
    · rw [Multiset.eq_of_mem_replicate hb]
    · exact hq₂_ge b hb
  rw [pTildeIdx]; split_ifs
  rw [hmin]; omega

private noncomputable def pTildeFiberEquiv {k N n c d : ℕ}
    (hN : k * (k + 1) / 2 + (n + k + 1) * (k + 1) + (c + d) = N) :
    {p : N.Partition // p ∈ pTildePartitions k N ∧ pTildeIdx k p = n ∧ pTildeCD k p = (c, d)} ≃
      ↥(Nat.Partition.restricted c (· ≤ k)) × ↥(Nat.Partition.restricted d (n + k + 1 ≤ ·)) where
  toFun p :=
    have hc : (pTildeSp k p.1).sum = c := (Prod.ext_iff.mp p.2.2.2).1
    have hd : (pTildeLp k p.1).sum = d := (Prod.ext_iff.mp p.2.2.2).2
    let q₁ : Nat.Partition c := ⟨pTildeSp k p.1, fun {_} hx ↦
      p.1.parts_pos (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).1,
      hc⟩
    let q₂ : Nat.Partition d := ⟨pTildeLp k p.1, fun {_} hx ↦
      p.1.parts_pos (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).1,
      hd⟩
    have hq₁ : ∀ x ∈ q₁.parts, x ≤ k := fun x hx ↦
      (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).2
    have hq₂ : ∀ x ∈ q₂.parts, n + k + 1 ≤ x := fun x hx ↦ by
      obtain ⟨a, _, _, hmin, _, ha_eq⟩ := pTildeIdx_eq_of_mem p.2.1
      change x ∈ pTildeLp k p.1 at hx; rw [pTildeLp] at hx
      have hxL := Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      have := hmin x hxL.1 hxL.2; have hidx := p.2.2.1; omega
    (⟨q₁, mem_restricted_iff.mpr hq₁⟩, ⟨q₂, mem_restricted_iff.mpr hq₂⟩)
  invFun x :=
    let q₁ := x.1; let q₂ := x.2
    let p := pTildeBuildPart hN q₁ q₂
    let a := n + k + 1
    have hq₂_ge := mem_restricted_iff.mp q₂.2
    have hS := pTildeBuildPart_filter_le hN q₁ q₂
    have hL := pTildeBuildPart_filter_gt hN q₁ q₂
    have ha_mem : a ∈ p.parts := by
      change a ∈ (Finset.Icc 1 k).val + q₁.1.parts + Multiset.replicate (k + 1) a + q₂.1.parts
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩))))
    have ha_cnt : k + 1 ≤ p.parts.count a := by
      have hcntL : k + 1 ≤ (p.parts.filter (k < ·)).count a := by
        rw [hL, Multiset.count_add, Multiset.count_replicate_self]; omega
      rwa [Multiset.count_filter_of_pos (by omega : k < a)] at hcntL
    have hp_mem : p ∈ pTildePartitions k N := by
      rw [mem_pTildePartitions]
      refine ⟨fun m hm1 hmk ↦ ?_, a, ha_mem, by omega, fun b hb hkb ↦ ?_, ha_cnt⟩
      · change m ∈ (Finset.Icc 1 k).val + q₁.1.parts + Multiset.replicate (k + 1) a + q₂.1.parts
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hm1, hmk⟩)))))))
      · have hmemL : b ∈ p.parts.filter (k < ·) := Multiset.mem_filter.mpr ⟨hb, hkb⟩
        rw [hL] at hmemL; rcases Multiset.mem_add.mp hmemL with hy | hy
        · rw [Multiset.eq_of_mem_replicate hy]
        · exact hq₂_ge b hy
    have hidx := pTildeIdx_buildPart hN q₁ q₂
    have hSp : pTildeSp k p = q₁.1.parts := by
      rw [pTildeSp, hS, add_comm, Multiset.add_sub_cancel_right]
    have hLp : pTildeLp k p = q₂.1.parts := by
      rw [pTildeLp, hidx, hL, add_comm, Multiset.add_sub_cancel_right]
    ⟨p, hp_mem, hidx, Prod.ext (by rw [pTildeCD, hSp, q₁.1.parts_sum])
      (by rw [pTildeCD, hLp, q₂.1.parts_sum])⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only [pTildeBuildPart]
    obtain ⟨a, ha, hka, hmin, hcnt, ha_eq⟩ := pTildeIdx_eq_of_mem p.2.1
    set I := (Finset.Icc 1 k).val
    set S := p.1.parts.filter (· ≤ k); set L := p.1.parts.filter (k < ·)
    have hsplit : p.1.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· ≤ k) p.1.parts]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ not_le
    have hS_add : I + pTildeSp k p.1 = S :=
      add_tsub_cancel_of_le (le_Icc_filter p.1 (· ≤ k) (mem_pTildePartitions.mp p.2.1).1
        (fun _ _ hmk ↦ hmk))
    have hLa : Multiset.replicate (k + 1) (n + k + 1) ≤ L := by
      rw [← p.2.2.1, ha_eq, ← Multiset.le_count_iff_replicate_le,
        Multiset.count_filter_of_pos hka]
      exact hcnt
    have hL_add : Multiset.replicate (k + 1) (n + k + 1) + pTildeLp k p.1 = L := by
      rw [pTildeLp, p.2.2.1]; exact add_tsub_cancel_of_le hLa
    change I + pTildeSp k p.1 + Multiset.replicate (k + 1) (n + k + 1) + pTildeLp k p.1 = p.1.parts
    rw [add_assoc, hS_add, hL_add, ← hsplit]
  right_inv x := by
    rcases x with ⟨q₁, q₂⟩
    set p := pTildeBuildPart hN q₁ q₂
    apply Prod.ext <;> apply Subtype.ext <;> apply Nat.Partition.ext <;> dsimp only
    · rw [pTildeSp, pTildeBuildPart_filter_le hN q₁ q₂, add_comm, Multiset.add_sub_cancel_right]
    · rw [pTildeLp, pTildeIdx_buildPart hN q₁ q₂, pTildeBuildPart_filter_gt hN q₁ q₂, add_comm,
        Multiset.add_sub_cancel_right]

private lemma card_pTildePartitions_eq_sum (k N : ℕ) :
    pTildeCount k N =
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ k * (k + 1) / 2 + (n + k + 1) * (k + 1) ≤ N),
        ∑ cd ∈ Finset.antidiagonal (N - (k * (k + 1) / 2 + (n + k + 1) * (k + 1))),
          #(Nat.Partition.restricted cd.1 (· ≤ k)) *
            #(Nat.Partition.restricted cd.2 (n + k + 1 ≤ ·)) := by
  classical
  let I := (Finset.Icc 1 k).val
  have hI_sum : I.sum = k * (k + 1) / 2 := by
    rw [sum_Icc_val, show k = (k + 1) - 1 by omega, sum_Icc_one_pred, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm]
  have hmem_n : ∀ p ∈ pTildePartitions k N,
      pTildeIdx k p ∈ (Finset.range (N + 1)).filter
        (fun n ↦ k * (k + 1) / 2 + (n + k + 1) * (k + 1) ≤ N) := by
    intro p hp; obtain ⟨a, ha, hka, _, hcnt, ha_eq⟩ := pTildeIdx_eq_of_mem hp
    set S := p.parts.filter (· ≤ k); set L := p.parts.filter (k < ·)
    have hsplit : p.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· ≤ k) p.parts]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ not_le
    have hS_add : I + pTildeSp k p = S :=
      add_tsub_cancel_of_le (le_Icc_filter p (· ≤ k) (mem_pTildePartitions.mp hp).1
        (fun _ _ hmk ↦ hmk))
    have hSsum : S.sum = k * (k + 1) / 2 + (pTildeSp k p).sum := by
      have hc := (congrArg Multiset.sum hS_add).symm
      rwa [Multiset.sum_add, hI_sum] at hc
    have hLa : Multiset.replicate (k + 1) a ≤ L := by
      rw [← Multiset.le_count_iff_replicate_le, Multiset.count_filter_of_pos hka]; exact hcnt
    have hL_add : Multiset.replicate (k + 1) a + pTildeLp k p = L := by
      rw [pTildeLp, ha_eq]; exact add_tsub_cancel_of_le hLa
    have hLsum : L.sum = (pTildeIdx k p + k + 1) * (k + 1) + (pTildeLp k p).sum := by
      have hc := (congrArg Multiset.sum hL_add).symm
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, ← ha_eq,
        mul_comm (k + 1)] at hc
      exact hc
    have htot : S.sum + L.sum = N := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
    have hnN : pTildeIdx k p < N + 1 := by
      have : pTildeIdx k p ≤ (pTildeIdx k p + k + 1) * (k + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
      omega
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hnN, by omega⟩
  rw [pTildeCount_def, Finset.card_eq_sum_card_fiberwise hmem_n]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  have hmem_cd : ∀ p ∈ (pTildePartitions k N).filter (fun p ↦ pTildeIdx k p = n),
      pTildeCD k p ∈ Finset.antidiagonal (N - (k * (k + 1) / 2 + (n + k + 1) * (k + 1))) := by
    intro p hp; obtain ⟨hp', hn'⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, _, hka, _, hcnt, ha_eq⟩ := pTildeIdx_eq_of_mem hp'
    set S := p.parts.filter (· ≤ k); set L := p.parts.filter (k < ·)
    have hsplit : p.parts = S + L := by
      conv_lhs => rw [← Multiset.filter_add_not (· ≤ k) p.parts]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ not_le
    have hS_add : I + pTildeSp k p = S :=
      add_tsub_cancel_of_le (le_Icc_filter p (· ≤ k) (mem_pTildePartitions.mp hp').1
        (fun _ _ hmk ↦ hmk))
    have hSsum : S.sum = k * (k + 1) / 2 + (pTildeSp k p).sum := by
      have hc := (congrArg Multiset.sum hS_add).symm
      rwa [Multiset.sum_add, hI_sum] at hc
    have hLa : Multiset.replicate (k + 1) a ≤ L := by
      rw [← Multiset.le_count_iff_replicate_le, Multiset.count_filter_of_pos hka]; exact hcnt
    have hL_add : Multiset.replicate (k + 1) a + pTildeLp k p = L := by
      rw [pTildeLp, ha_eq]; exact add_tsub_cancel_of_le hLa
    have hLsum : L.sum = (n + k + 1) * (k + 1) + (pTildeLp k p).sum := by
      have hc := (congrArg Multiset.sum hL_add).symm
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, ← ha_eq, hn',
        mul_comm (k + 1)] at hc
      exact hc
    have htot : S.sum + L.sum = N := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
    rw [Finset.mem_antidiagonal]; dsimp [pTildeCD]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmem_cd]
  refine Finset.sum_congr rfl fun ⟨c, d⟩ hcd ↦ ?_
  rw [Finset.mem_antidiagonal] at hcd
  have hfib : #(((pTildePartitions k N).filter (fun p ↦ pTildeIdx k p = n)).filter
      fun p ↦ pTildeCD k p = (c, d)) =
      Fintype.card {p : N.Partition // p ∈ pTildePartitions k N ∧
        pTildeIdx k p = n ∧ pTildeCD k p = (c, d)} := by
    rw [Fintype.card_subtype]; congr 1; ext p; simp [and_assoc]
  rw [hfib, Fintype.card_congr (pTildeFiberEquiv (by omega)), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

end PTildeBijection

/-! ### 4. Generating-Series Identities for `mkSeries` and `pTildeSeries` -/

private lemma map_partitionSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (Nat.Partition.partitionSeries R) = Nat.Partition.partitionSeries S := by
  ext n; rw [PowerSeries.coeff_map, Nat.Partition.coeff_partitionSeries,
    Nat.Partition.coeff_partitionSeries, map_natCast]

private lemma partitionSeries_mul_amTailSeries_eq_mkSeries_int {k : ℕ} (hk : 1 ≤ k) :
    let _ : TopologicalSpace ℤ := ⊥
    Nat.Partition.partitionSeries ℤ * amTailSeries ℤ k = mkSeries ℤ k := by
  dsimp only
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [partitionSeries_mul_amTailSeries_eq_tsum_qBinom ℤ hk]
  let F : ℕ → ℤ⟦X⟧ := fun n ↦ if k ≤ n then
    (PowerSeries.X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * n) *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X n) 1 *
      QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (n - 1) (k - 1) else 0
  ext N
  have hFdvd : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ F n := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      dsimp [F]; split_ifs with hkn
      · have hle : d + 1 ≤ k.choose 2 + (k + 1) * n := by nlinarith
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _) _
      · simp⟩
  have htsum : (∑' n : ℕ, F n).coeff N = ∑ n ∈ Finset.range (N + 1), (F n).coeff N := by
    refine (coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hFdvd)
      (d := N) (B := N + 1) fun n hn ↦ ?_)).trans (map_sum (PowerSeries.coeff N) _ _)
    dsimp [F]; split_ifs with hkn
    · have hle : N + 1 ≤ k.choose 2 + (k + 1) * n := by nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _) _
    · simp
  change (∑' n : ℕ, F n).coeff N = (mkSeries ℤ k).coeff N
  rw [htsum, coeff_mkSeries, card_mkPartitions_eq_sum k N hk, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hn
  · dsimp [F]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn.1 h, mul_assoc, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ absurd hn.2 h, PowerSeries.coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [invOfUnit_qPochhammer_eq_mk_restricted, PowerSeries.coeff_mk,
      show n - 1 = (k - 1) + (n - k) by omega, coeff_qBinom_X_add_eq, Nat.cast_mul]
  · dsimp [F]; split_ifs with hkn
    · have hlt : N < k.choose 2 + (k + 1) * n := by
        by_contra! hle; exact hn ⟨hkn, hle⟩
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    · simp

private lemma partitionSeries_mul_xzTailSeries_eq_pTildeSeries_int (k : ℕ) :
    let _ : TopologicalSpace ℤ := ⊥
    Nat.Partition.partitionSeries ℤ * xzTailSeries ℤ k = pTildeSeries ℤ k := by
  dsimp only
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [partitionSeries_mul_xzTailSeries_eq_tsum ℤ k]
  let P : ℤ⟦X⟧ :=
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X k) 1
  let G : ℕ → ℤ⟦X⟧ := fun n ↦
    (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2 + (n + k + 1) * (k + 1)) *
      PowerSeries.invOfUnit (∏' m : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (n + k + 1 + m))) 1
  have hGdvd : ∀ d, ∃ B, ∀ n, B ≤ n → (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ G n := fun d ↦
    ⟨d + 1, fun n hn ↦ by
      have h1 : n ≤ (n + k + 1) * (k + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩
  ext N
  change (P * ∑' n : ℕ, G n).coeff N = (pTildeSeries ℤ k).coeff N
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ ab ∈ Finset.antidiagonal N,
      (∑' n : ℕ, G n).coeff ab.2 = ∑ n ∈ Finset.range (N + 1), (G n).coeff ab.2 := by
    intro ab hab; rw [Finset.mem_antidiagonal] at hab
    refine (coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_tsum_sub (summable_of_X_pow_dvd hGdvd)
      (d := ab.2) (B := N + 1) fun n hn ↦ ?_)).trans (map_sum (PowerSeries.coeff ab.2) _ _)
    have h1 : n ≤ (n + k + 1) * (k + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  calc ∑ ab ∈ Finset.antidiagonal N, P.coeff ab.1 * (∑' n : ℕ, G n).coeff ab.2
      = ∑ ab ∈ Finset.antidiagonal N, P.coeff ab.1 *
          ∑ n ∈ Finset.range (N + 1), (G n).coeff ab.2 :=
        Finset.sum_congr rfl fun ab hab ↦ by rw [hsub ab hab]
    _ = ∑ n ∈ Finset.range (N + 1),
          ∑ ab ∈ Finset.antidiagonal N, P.coeff ab.1 * (G n).coeff ab.2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ n ∈ Finset.range (N + 1), (P * G n).coeff N :=
        Finset.sum_congr rfl fun n _ ↦ (PowerSeries.coeff_mul N P (G n)).symm
    _ = (pTildeSeries ℤ k).coeff N := by
        rw [coeff_pTildeSeries, card_pTildePartitions_eq_sum k N, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hbase
        · dsimp [G]; rw [mul_left_comm, PowerSeries.coeff_X_pow_mul',
            ite_eq_left_iff.mpr fun h ↦ absurd hbase h, PowerSeries.coeff_mul, Nat.cast_sum]
          refine Finset.sum_congr rfl fun cd _ ↦ ?_
          rw [show P = PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X k) 1
              from rfl,
            invOfUnit_qPochhammer_eq_mk_restricted,
            invOfUnit_tprod_tail_eq_mk_restricted _ (by omega),
            PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.cast_mul]
        · have hlt : N < k * (k + 1) / 2 + (n + k + 1) * (k + 1) := by omega
          dsimp [G]; rw [mul_left_comm, PowerSeries.coeff_X_pow_mul',
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Combinatorial generating-series identity for $M_k(n)$ (`1 ≤ k`):
$(-1)^{k - 1} \left( \sum_{n \ge 0} p(n) X^n \sum_{j = -(k - 1)}^k (-1)^j X^{j(3j-1)/2} - 1 \right)
= \sum_{n \ge 0} M_k(n) X^n$. -/
theorem partitionSeries_mul_truncAMSeries_sub_one (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (-1 : R) ^ (k - 1) • (Nat.Partition.partitionSeries R * truncAMSeries R k - 1) =
      mkSeries R k := by
  have hint : (-1 : ℤ) ^ (k - 1) •
      (Nat.Partition.partitionSeries ℤ * truncAMSeries ℤ k - 1) = mkSeries ℤ k := by
    let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
    calc (-1 : ℤ) ^ (k - 1) • (Nat.Partition.partitionSeries ℤ * truncAMSeries ℤ k - 1)
        = (-1 : ℤ) ^ (k - 1) • (Nat.Partition.partitionSeries ℤ * truncAMSeries ℤ k -
            Nat.Partition.partitionSeries ℤ * PowerSeries.pentagonalSeries ℤ) := by
            rw [Nat.Partition.partitionSeries_mul_pentagonalSeries]
      _ = Nat.Partition.partitionSeries ℤ *
            ((-1 : ℤ) ^ (k - 1) • (truncAMSeries ℤ k - PowerSeries.pentagonalSeries ℤ)) := by
            rw [← mul_sub, mul_smul_comm]
      _ = Nat.Partition.partitionSeries ℤ * amTailSeries ℤ k := by
            rw [amTailSeries_eq_truncAMSeries_sub ℤ hk]; rfl
      _ = mkSeries ℤ k := partitionSeries_mul_amTailSeries_eq_mkSeries_int hk
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  have hsmul : PowerSeries.map (Int.castRingHom R) ((-1 : ℤ) ^ (k - 1) •
      (Nat.Partition.partitionSeries ℤ * truncAMSeries ℤ k - 1)) =
      (-1 : R) ^ (k - 1) • (Nat.Partition.partitionSeries R * truncAMSeries R k - 1) := by
    rw [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq]
    simp only [map_mul, map_sub, map_one, map_partitionSeries, map_truncAMSeries,
      Int.cast_pow, Int.cast_neg, Int.cast_one, map_pow, map_neg]
  rwa [hsmul, map_mkSeries] at hmap

/-- Pentagonal-multiplied generating identity for $M_k(n)$ (`1 ≤ k`):
$(X; X)_\infty \sum_{n \ge 0} M_k(n) X^n = (-1)^{k - 1} \left( \sum_{j = -(k - 1)}^k
(-1)^j X^{j(3j-1)/2} - (X; X)_\infty \right)$. -/
theorem pentagonalSeries_mul_mkSeries_eq (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.pentagonalSeries R * mkSeries R k =
      (-1 : R) ^ (k - 1) • (truncAMSeries R k - PowerSeries.pentagonalSeries R) := by
  rw [← partitionSeries_mul_truncAMSeries_sub_one R hk, mul_smul_comm, mul_sub, mul_one,
    ← mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]

/-- Combinatorial generating-series identity for $\widetilde{P}_k(n)$:
$(-1)^k \left( \sum_{n \ge 0} p(n) X^n \sum_{j = -k}^k (-1)^j X^{j(3j-1)/2} - 1 \right)
= \sum_{n \ge 0} \widetilde{P}_k(n) X^n$. -/
theorem partitionSeries_mul_truncXZSeries_sub_one (R : Type*) [CommRing R] (k : ℕ) :
    (-1 : R) ^ k • (Nat.Partition.partitionSeries R * truncXZSeries R k - 1) =
      pTildeSeries R k := by
  have hint : (-1 : ℤ) ^ k •
      (Nat.Partition.partitionSeries ℤ * truncXZSeries ℤ k - 1) = pTildeSeries ℤ k := by
    let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
    calc (-1 : ℤ) ^ k • (Nat.Partition.partitionSeries ℤ * truncXZSeries ℤ k - 1)
        = (-1 : ℤ) ^ k • (Nat.Partition.partitionSeries ℤ * truncXZSeries ℤ k -
            Nat.Partition.partitionSeries ℤ * PowerSeries.pentagonalSeries ℤ) := by
            rw [Nat.Partition.partitionSeries_mul_pentagonalSeries]
      _ = Nat.Partition.partitionSeries ℤ *
            ((-1 : ℤ) ^ k • (truncXZSeries ℤ k - PowerSeries.pentagonalSeries ℤ)) := by
            rw [← mul_sub, mul_smul_comm]
      _ = Nat.Partition.partitionSeries ℤ * xzTailSeries ℤ k := by
            rw [xzTailSeries_eq_truncXZSeries_sub ℤ k]; rfl
      _ = pTildeSeries ℤ k := partitionSeries_mul_xzTailSeries_eq_pTildeSeries_int k
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  have hsmul : PowerSeries.map (Int.castRingHom R) ((-1 : ℤ) ^ k •
      (Nat.Partition.partitionSeries ℤ * truncXZSeries ℤ k - 1)) =
      (-1 : R) ^ k • (Nat.Partition.partitionSeries R * truncXZSeries R k - 1) := by
    rw [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq]
    simp only [map_mul, map_sub, map_one, map_partitionSeries, map_truncXZSeries,
      Int.cast_pow, Int.cast_neg, Int.cast_one, map_pow, map_neg]
  rwa [hsmul, map_pTildeSeries] at hmap

/-- Pentagonal-multiplied generating identity for $\widetilde{P}_k(n)$:
$(X; X)_\infty \sum_{n \ge 0} \widetilde{P}_k(n) X^n = (-1)^k \left( \sum_{j = -k}^k
(-1)^j X^{j(3j-1)/2} - (X; X)_\infty \right)$. -/
theorem pentagonalSeries_mul_pTildeSeries_eq (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.pentagonalSeries R * pTildeSeries R k =
      (-1 : R) ^ k • (truncXZSeries R k - PowerSeries.pentagonalSeries R) := by
  rw [← partitionSeries_mul_truncXZSeries_sub_one R k, mul_smul_comm, mul_sub, mul_one,
    ← mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]

/-- Series bridge linking $\widetilde{P}_k$ and $M_{k + 1}$:
$(X; X)_\infty \sum_{n \ge 0} \widetilde{P}_k(n) X^n =
(X; X)_\infty \sum_{n \ge 0} M_{k + 1}(n) X^n + X^{(k + 1)(3k + 2)/2}$. -/
theorem xz_am_relation_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.pentagonalSeries R * pTildeSeries R k =
      PowerSeries.pentagonalSeries R * mkSeries R (k + 1) +
        (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) := by
  rw [pentagonalSeries_mul_pTildeSeries_eq R k,
    pentagonalSeries_mul_mkSeries_eq R (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
    truncAMSeries_succ, add_sub_right_comm, smul_add, Units.smul_def, zsmul_eq_mul,
    Int.coe_negOnePow, show ((k : ℤ) + 1).natAbs = k + 1 by omega]
  have hcast : (-1 : R⟦X⟧) ^ (k + 1) *
      (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) =
      (-1 : R) ^ (k + 1) • (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hodd : Odd (k + (k + 1)) := ⟨k, by omega⟩
  rw [hcast, smul_smul, ← pow_add, hodd.neg_one_pow, neg_one_smul]; abel

/-- Direct generating-series relation deduced from `xz_am_relation_series`:
$\sum_{n \ge 0} \widetilde{P}_k(n) X^n = \sum_{n \ge 0} M_{k + 1}(n) X^n +
X^{(k + 1)(3k + 2)/2} \sum_{n \ge 0} p(n) X^n$. -/
theorem pTildeSeries_eq_mkSeries_add (R : Type*) [CommRing R] (k : ℕ) :
    pTildeSeries R k =
      mkSeries R (k + 1) +
        (PowerSeries.X : R⟦X⟧) ^ pentagonal (k + 1 : ℤ) * Nat.Partition.partitionSeries R := by
  have h := congrArg (Nat.Partition.partitionSeries R * ·) (xz_am_relation_series R k)
  simp only [← mul_assoc, Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul, mul_add] at h
  rwa [mul_comm (Nat.Partition.partitionSeries R)] at h

/-- Exact combinatorial identity deduced from `xz_am_relation_series` via
`pTildeSeries_eq_mkSeries_add`: $\widetilde{P}_k(n) = M_{k + 1}(n) + p(n - (k + 1)(3k + 2)/2)$. -/
theorem pTildeCount_eq_mCount_add_pInt (k n : ℕ) :
    pTildeCount k n = mCount (k + 1) n + pInt ((n : ℤ) - (pentagonal (k + 1 : ℤ) : ℤ)) := by
  have h := congrArg (PowerSeries.coeff n) (pTildeSeries_eq_mkSeries_add ℤ k)
  rw [map_add, coeff_pTildeSeries, coeff_mkSeries, mul_comm, coeff_mul_X_pow_eq_extendZero] at h
  have hfun : (fun m ↦ (Nat.Partition.partitionSeries ℤ).coeff m) =
      fun m ↦ (partitionCount m : ℤ) := by
    funext m; exact coeff_partitionSeries_eq ℤ m
  rw [hfun, ← Int.natCast_extendZero partitionCount, ← pInt_def] at h
  exact Nat.cast_injective (R := ℤ) (by push_cast; exact h)

end Papers.arxiv_2302_01253
