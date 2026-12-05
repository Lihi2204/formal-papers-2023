module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GlivenkoCantelli

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Random Order `≺`, Step Functions `φ_k`, and Limit Order Function `φ`

This module formalizes Section 3.4 of Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit
of random recursive separable permutations* (`arXiv:2306.04278`), covering Lemma 3.3, Corollary 3.4,
Proposition 3.5, Corollary 3.6, and Proposition 3.7, together with joint Borel measurability of the
order level function `recPhi` and recursive separable permuton `recPermuton`.

## Main declarations

* `Papers.«arxiv-2306.04278».recInterval_triple_partition`,
  `Papers.«arxiv-2306.04278».recFirstIdx_triple`,
  `Papers.«arxiv-2306.04278».recRel_same_side_of_recFirstIdx_eq`,
  `Papers.«arxiv-2306.04278».recRel_trans`: Lemma 3.3 and Corollary 3.4 (`recRel` strict order).
* `Papers.«arxiv-2306.04278».measurable_recPhiK`, `Papers.«arxiv-2306.04278».measurable_recPhi`,
  `Papers.«arxiv-2306.04278».tendsto_recPhiK_atTop`: measurability and `φ_k ↗ φ`.
* `Papers.«arxiv-2306.04278».recFirstIdx_gt_iff_recPhiK_eq`,
  `Papers.«arxiv-2306.04278».recRel_and_recFirstIdx_le_iff_recPhiK_lt`,
  `Papers.«arxiv-2306.04278».recPhiK_eq_measureReal_lt`,
  `Papers.«arxiv-2306.04278».recGapInterval`, `Papers.«arxiv-2306.04278».recPhiK_const_on_gap`:
  Proposition 3.5 (i)–(iv).
* `Papers.«arxiv-2306.04278».abs_measureReal_recRel_sub_recPhiK_le`,
  `Papers.«arxiv-2306.04278».abs_recPhi_sub_recPhiK_le_gapMax`,
  `Papers.«arxiv-2306.04278».goodEvent_tendsto_sup_abs_recPhi_sub_empMeas`: Corollary 3.6 (i)–(ii).
* `Papers.«arxiv-2306.04278».recRel_total_of_goodEvent`,
  `Papers.«arxiv-2306.04278».tendsto_uniform_recPhiK_of_goodEvent`,
  `Papers.«arxiv-2306.04278».continuousWithinAt_recPhi_of_notMem`,
  `Papers.«arxiv-2306.04278».continuousAt_recPhi_of_notMem`,
  `Papers.«arxiv-2306.04278».isAEContinuumTotalOrder_recRel_of_goodEvent`,
  `Papers.«arxiv-2306.04278».map_recPhi_eq_unitUniformMeasure_of_goodEvent`,
  `Papers.«arxiv-2306.04278».measurePreserving_recPhi_of_goodEvent`,
  `Papers.«arxiv-2306.04278».isPermuton_graphMeasure_recPhi_of_goodEvent`,
  `Papers.«arxiv-2306.04278».ae_isAEContinuumTotalOrder_recRel`: Proposition 3.7 (i)–(iv).
* `Papers.«arxiv-2306.04278».measurable_recPhi_joint`,
  `Papers.«arxiv-2306.04278».measurable_recPermuton`,
  `Papers.«arxiv-2306.04278».measurable_sampledPermLaw_recPermuton`: joint Borel measurability.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Interval Partitions, Lemma 3.3, and Corollary 3.4 -/

private lemma recRel_mk {u : ℕ → ℝ} {s : ℕ → Bool} {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    (hn : recFirstIdx u x y = n) (hdir : (x < y ∧ s n = true) ∨ (y < x ∧ s n = false)) :
    recRel u s x y :=
  (recRel_def u s x y).mpr ⟨hx, hy, n, hn, hdir⟩

private lemma recRel_left {u : ℕ → ℝ} {s : ℕ → Bool} {x y : ℝ} (h : recRel u s x y) :
    x ∈ Set.Icc (0 : ℝ) 1 := ((recRel_def u s x y).mp h).1

private lemma recRel_right {u : ℕ → ℝ} {s : ℕ → Bool} {x y : ℝ} (h : recRel u s x y) :
    y ∈ Set.Icc (0 : ℝ) 1 := ((recRel_def u s x y).mp h).2.1

private lemma recPhi_eq_orderLevelFun (u : ℕ → ℝ) (s : ℕ → Bool) :
    recPhi u s = orderLevelFun (recRel u s) := funext (recPhi_def u s)

private lemma recInterval_union_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    recInterval a c = recInterval a b ∪ recInterval b c ∧
      Disjoint (recInterval a b) (recInterval b c) := by
  rw [recInterval_def, recInterval_def, recInterval_def,
    min_eq_left (hab.trans hbc), max_eq_right (hab.trans hbc),
    min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hbc]
  exact ⟨(Set.Ioc_union_Ioc_eq_Ioc hab hbc).symm, Set.Ioc_disjoint_Ioc_of_le le_rfl⟩

/-- For any three real numbers `x, y, z`, one of the three half-open intervals `recInterval x y`,
`recInterval y z`, `recInterval x z` is the disjoint union of the other two. -/
theorem recInterval_triple_partition (x y z : ℝ) :
    (recInterval x y = recInterval x z ∪ recInterval y z ∧
      Disjoint (recInterval x z) (recInterval y z)) ∨
    (recInterval y z = recInterval x y ∪ recInterval x z ∧
      Disjoint (recInterval x y) (recInterval x z)) ∨
    (recInterval x z = recInterval x y ∪ recInterval y z ∧
      Disjoint (recInterval x y) (recInterval y z)) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · exact Or.inr (Or.inr (recInterval_union_of_le hxy hyz))
  · exact Or.inr (Or.inr (recInterval_union_of_le hxy hyz))
  · have h := recInterval_union_of_le hxz hzy; rw [recInterval_comm z y] at h; exact Or.inl h
  · have h := recInterval_union_of_le hzx hxy
    rw [recInterval_comm z y, recInterval_comm z x, Set.union_comm] at h
    exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)
  · have h := recInterval_union_of_le hyx hxz; rw [recInterval_comm y x] at h
    exact Or.inr (Or.inl h)
  · have h := recInterval_union_of_le hyz hzx
    rw [recInterval_comm y x, recInterval_comm z x, Set.union_comm] at h
    exact Or.inl ⟨h.1, h.2.symm⟩
  · have h := recInterval_union_of_le hyx hxz; rw [recInterval_comm y x] at h
    exact Or.inr (Or.inl h)
  · have h := recInterval_union_of_le hzy hyx
    rw [recInterval_comm z x, recInterval_comm z y, recInterval_comm y x, Set.union_comm] at h
    exact Or.inr (Or.inr ⟨h.1, h.2.symm⟩)

private lemma recFirstIdx_eq_min_of_union {u : ℕ → ℝ} {a b c d e f : ℝ}
    (hun : recInterval a b = recInterval c d ∪ recInterval e f) :
    recFirstIdx u a b = min (recFirstIdx u c d) (recFirstIdx u e f) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [recFirstIdx_def u c d]; refine le_sInf ?_; rintro _ ⟨n, hn, hm, rfl⟩
    exact recFirstIdx_le_of_mem u hn (hun ▸ Set.mem_union_left _ hm)
  · rw [recFirstIdx_def u e f]; refine le_sInf ?_; rintro _ ⟨n, hn, hm, rfl⟩
    exact recFirstIdx_le_of_mem u hn (hun ▸ Set.mem_union_right _ hm)
  · rw [recFirstIdx_def u a b]; refine le_sInf ?_; rintro _ ⟨n, hn, hm, rfl⟩
    rw [hun] at hm; rcases hm with hm | hm
    · exact min_le_of_left_le (recFirstIdx_le_of_mem u hn hm)
    · exact min_le_of_right_le (recFirstIdx_le_of_mem u hn hm)

/-- **Lemma 3.3 (part 1)**: among `recFirstIdx u x y`, `recFirstIdx u y z`, `recFirstIdx u x z`,
two are equal and at most the third. -/
theorem recFirstIdx_triple (u : ℕ → ℝ) (x y z : ℝ) :
    (recFirstIdx u x z = recFirstIdx u y z ∧ recFirstIdx u y z ≤ recFirstIdx u x y) ∨
    (recFirstIdx u x y = recFirstIdx u x z ∧ recFirstIdx u x z ≤ recFirstIdx u y z) ∨
    (recFirstIdx u x y = recFirstIdx u y z ∧ recFirstIdx u y z ≤ recFirstIdx u x z) := by
  rcases recInterval_triple_partition x y z with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have hm := recFirstIdx_eq_min_of_union (u := u) h
    rcases le_total (recFirstIdx u x z) (recFirstIdx u y z) with hle | hle
    · rw [min_eq_left hle] at hm; exact Or.inr (Or.inl ⟨hm, hm ▸ hle⟩)
    · rw [min_eq_right hle] at hm; exact Or.inr (Or.inr ⟨hm, hm ▸ hle⟩)
  · have hm := recFirstIdx_eq_min_of_union (u := u) h
    rcases le_total (recFirstIdx u x y) (recFirstIdx u x z) with hle | hle
    · rw [min_eq_left hle] at hm; exact Or.inr (Or.inr ⟨hm.symm, hm ▸ hle⟩)
    · rw [min_eq_right hle] at hm; exact Or.inl ⟨hm.symm, hm ▸ hle⟩
  · have hm := recFirstIdx_eq_min_of_union (u := u) h
    rcases le_total (recFirstIdx u x y) (recFirstIdx u y z) with hle | hle
    · rw [min_eq_left hle] at hm; exact Or.inr (Or.inl ⟨hm.symm, hm ▸ hle⟩)
    · rw [min_eq_right hle] at hm; exact Or.inl ⟨hm, hm ▸ hle⟩

private lemma recFirstIdx_eq_of_lt {u : ℕ → ℝ} {x y z : ℝ}
    (hlt : recFirstIdx u x y < recFirstIdx u y z) :
    recFirstIdx u x z = recFirstIdx u x y := by
  rcases recFirstIdx_triple u x y z with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd (h2.trans_lt hlt) (lt_irrefl _)
  · exact h1.symm
  · exact absurd h1 hlt.ne

/-- If `recFirstIdx u x y < ⊤` and `x, y ∈ [0, 1]`, then `x` and `y` are comparable under
`recRel u s`. -/
theorem recRel_total_of_recFirstIdx_lt_top {u : ℕ → ℝ} (s : ℕ → Bool) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hlt : recFirstIdx u x y < ⊤) :
    recRel u s x y ∨ recRel u s y x := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  have hn' : recFirstIdx u x y = n := hn.symm
  have hmem := ((recFirstIdx_eq_coe_iff u x y n).mp hn').2.1
  have hxy : x ≠ y := fun heq ↦ by subst heq; rw [recInterval_self] at hmem; exact hmem
  rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy <;> cases hs : s n
  · exact Or.inr (recRel_mk hy hx (by rw [recFirstIdx_comm, hn']) (Or.inr ⟨hlt_xy, hs⟩))
  · exact Or.inl (recRel_mk hx hy hn' (Or.inl ⟨hlt_xy, hs⟩))
  · exact Or.inl (recRel_mk hx hy hn' (Or.inr ⟨hgt_xy, hs⟩))
  · exact Or.inr (recRel_mk hy hx (by rw [recFirstIdx_comm, hn']) (Or.inl ⟨hgt_xy, hs⟩))

/-- **Lemma 3.3 (part 2)**: if `recFirstIdx u x y = recFirstIdx u y z < ⊤` for `x, y, z ∈ [0, 1]`,
then `y` either precedes both `x` and `z` or succeeds both `x` and `z` under `recRel u s`. -/
theorem recRel_same_side_of_recFirstIdx_eq (u : ℕ → ℝ) (s : ℕ → Bool) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (heq : recFirstIdx u x y = recFirstIdx u y z) (hlt : recFirstIdx u x y < ⊤) :
    (recRel u s y x ∧ recRel u s y z) ∨ (recRel u s x y ∧ recRel u s z y) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  have hn_xy : recFirstIdx u x y = n := hn.symm
  have hn_yz : recFirstIdx u y z = n := heq.symm.trans hn_xy
  have hmem_xy := ((recFirstIdx_eq_coe_iff u x y n).mp hn_xy).2.1
  have hmem_yz := ((recFirstIdx_eq_coe_iff u y z n).mp hn_yz).2.1
  rw [recInterval_def, Set.mem_Ioc] at hmem_xy hmem_yz
  have hxy_ne : x ≠ y := fun h ↦ by
    subst h; simp only [min_self, max_self] at hmem_xy; exact hmem_xy.1.not_ge hmem_xy.2
  have hyz_ne : y ≠ z := fun h ↦ by
    subst h; simp only [min_self, max_self] at hmem_yz; exact hmem_yz.1.not_ge hmem_yz.2
  have hside : (x < y ∧ z < y) ∨ (y < x ∧ y < z) := by
    rcases lt_or_gt_of_ne hxy_ne with hxy | hyx <;> rcases lt_or_gt_of_ne hyz_ne with hyz | hzy
    · rw [min_eq_left hxy.le, max_eq_right hxy.le] at hmem_xy
      rw [min_eq_left hyz.le, max_eq_right hyz.le] at hmem_yz; linarith [hmem_xy.2, hmem_yz.1]
    · exact Or.inl ⟨hxy, hzy⟩
    · exact Or.inr ⟨hyx, hyz⟩
    · rw [min_eq_right hyx.le, max_eq_left hyx.le] at hmem_xy
      rw [min_eq_right hzy.le, max_eq_left hzy.le] at hmem_yz; linarith [hmem_xy.1, hmem_yz.2]
  rcases hside with ⟨hxy, hzy⟩ | ⟨hyx, hyz⟩ <;> cases hs : s n
  · exact Or.inl ⟨recRel_mk hy hx (by rw [recFirstIdx_comm, hn_xy]) (Or.inr ⟨hxy, hs⟩),
      recRel_mk hy hz hn_yz (Or.inr ⟨hzy, hs⟩)⟩
  · exact Or.inr ⟨recRel_mk hx hy hn_xy (Or.inl ⟨hxy, hs⟩),
      recRel_mk hz hy (by rw [recFirstIdx_comm, hn_yz]) (Or.inl ⟨hzy, hs⟩)⟩
  · exact Or.inr ⟨recRel_mk hx hy hn_xy (Or.inr ⟨hyx, hs⟩),
      recRel_mk hz hy (by rw [recFirstIdx_comm, hn_yz]) (Or.inr ⟨hyz, hs⟩)⟩
  · exact Or.inl ⟨recRel_mk hy hx (by rw [recFirstIdx_comm, hn_xy]) (Or.inl ⟨hyx, hs⟩),
      recRel_mk hy hz hn_yz (Or.inl ⟨hyz, hs⟩)⟩

private lemma lt_of_mem_recInterval_of_notMem {t x y z : ℝ} (hxy : x < y)
    (hm : t ∈ recInterval x y) (hnot : t ∉ recInterval y z) : x < z := by
  rw [recInterval_def, Set.mem_Ioc, min_eq_left hxy.le, max_eq_right hxy.le] at hm
  rw [recInterval_def, Set.mem_Ioc] at hnot
  by_contra hzx; rw [not_lt] at hzx; apply hnot
  rw [min_eq_right (hzx.trans hxy.le), max_eq_left (hzx.trans hxy.le)]
  exact ⟨hzx.trans_lt hm.1, hm.2⟩

private lemma gt_of_mem_recInterval_of_notMem {t x y z : ℝ} (hyx : y < x)
    (hm : t ∈ recInterval x y) (hnot : t ∉ recInterval y z) : z < x := by
  rw [recInterval_def, Set.mem_Ioc, min_eq_right hyx.le, max_eq_left hyx.le] at hm
  rw [recInterval_def, Set.mem_Ioc] at hnot
  by_contra hxz; rw [not_lt] at hxz; apply hnot
  rw [min_eq_left (hyx.le.trans hxz), max_eq_right (hyx.le.trans hxz)]
  exact ⟨hm.1, hm.2.trans hxz⟩

/-- **Corollary 3.4**: for all `u : ℕ → ℝ` and `s : ℕ → Bool`, `recRel u s` is transitive. -/
theorem recRel_trans (u : ℕ → ℝ) (s : ℕ → Bool) {x y z : ℝ}
    (hxy : recRel u s x y) (hyz : recRel u s y z) : recRel u s x z := by
  obtain ⟨hx, hy, n, hn, hxy_dir⟩ := (recRel_def u s x y).mp hxy
  obtain ⟨_, hz, m, hm, hyz_dir⟩ := (recRel_def u s y z).mp hyz
  have hne : recFirstIdx u x y ≠ recFirstIdx u y z := fun heq ↦ by
    rcases recRel_same_side_of_recFirstIdx_eq u s hx hy hz heq
        (hn ▸ ENat.natCast_lt_top n) with ⟨hyx, _⟩ | ⟨_, hzy⟩
    · exact recRel_asymm u s hxy hyx
    · exact recRel_asymm u s hyz hzy
  have hnm : n ≠ m := fun h ↦ hne (by rw [hn, hm, h])
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hxz_idx : recFirstIdx u x z = n := by
      rw [recFirstIdx_eq_of_lt (by rw [hn, hm]; exact Nat.cast_lt.mpr hlt), hn]
    have hn_prop := (recFirstIdx_eq_coe_iff u x y n).mp hn
    have hnot := ((recFirstIdx_eq_coe_iff u y z m).mp hm).2.2 n hn_prop.1 hlt
    rcases hxy_dir with ⟨hlt1, hsn⟩ | ⟨hgt1, hsn⟩
    · exact recRel_mk hx hz hxz_idx
        (Or.inl ⟨lt_of_mem_recInterval_of_notMem hlt1 hn_prop.2.1 hnot, hsn⟩)
    · exact recRel_mk hx hz hxz_idx
        (Or.inr ⟨gt_of_mem_recInterval_of_notMem hgt1 hn_prop.2.1 hnot, hsn⟩)
  · have hlt_idx : recFirstIdx u z y < recFirstIdx u y x := by
      rw [recFirstIdx_comm u z y, recFirstIdx_comm u y x, hm, hn]; exact Nat.cast_lt.mpr hgt
    have hxz_idx : recFirstIdx u x z = m := by
      rw [recFirstIdx_comm, recFirstIdx_eq_of_lt hlt_idx, recFirstIdx_comm, hm]
    have hm_prop := (recFirstIdx_eq_coe_iff u y z m).mp hm
    have hnot := ((recFirstIdx_eq_coe_iff u x y n).mp hn).2.2 m hm_prop.1 hgt
    rw [recInterval_comm x y] at hnot; rw [recInterval_comm y z] at hm_prop
    rcases hyz_dir with ⟨hlt1, hsm⟩ | ⟨hgt1, hsm⟩
    · exact recRel_mk hx hz hxz_idx
        (Or.inl ⟨gt_of_mem_recInterval_of_notMem hlt1 hm_prop.2.1 hnot, hsm⟩)
    · exact recRel_mk hx hz hxz_idx
        (Or.inr ⟨lt_of_mem_recInterval_of_notMem hgt1 hm_prop.2.1 hnot, hsm⟩)

/-- `recRel u s` is a strict partial order on `ℝ`. -/
theorem recRel_isStrictOrder (u : ℕ → ℝ) (s : ℕ → Bool) :
    IsStrictOrder ℝ (recRel u s) where
  irrefl := recRel_irrefl u s
  trans _ _ _ h1 h2 := recRel_trans u s h1 h2

/-! ### 2. Measurability and Pointwise Convergence of `recPhiK` -/

/-- Characterization of `recFirstIdx u x y ≤ k` via finite arrival indices `1 ≤ j ≤ k`. -/
theorem recFirstIdx_le_iff (u : ℕ → ℝ) (x y : ℝ) (k : ℕ) :
    recFirstIdx u x y ≤ k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ u j ∈ recInterval x y := by
  constructor
  · intro hle
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (hle.trans_lt (ENat.natCast_lt_top k)).ne
    have hprop := (recFirstIdx_eq_coe_iff u x y j).mp hj.symm
    exact ⟨j, hprop.1, Nat.cast_le.mp (hj ▸ hle), hprop.2.1⟩
  · rintro ⟨j, hj1, hjk, hmem⟩
    exact (recFirstIdx_le_of_mem u hj1 hmem).trans (Nat.cast_le.mpr hjk)

private lemma measurableSet_recFirstIdx_le (u : ℕ → ℝ) (k : ℕ) :
    MeasurableSet {p : ℝ × ℝ | recFirstIdx u p.2 p.1 ≤ k} := by
  have heq : {p : ℝ × ℝ | recFirstIdx u p.2 p.1 ≤ k} =
      ⋃ j ∈ Finset.Icc 1 k, {p : ℝ × ℝ | u j ∈ recInterval p.2 p.1} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop,
      recFirstIdx_le_iff, and_assoc]
  rw [heq]
  refine Finset.measurableSet_biUnion (Finset.Icc 1 k) fun j _ ↦ ?_
  have hsub : {p : ℝ × ℝ | u j ∈ recInterval p.2 p.1} =
      {p : ℝ × ℝ | min p.2 p.1 < u j} ∩ {p : ℝ × ℝ | u j ≤ max p.2 p.1} := by
    ext p; simp only [recInterval_def, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hsub]
  exact (measurableSet_lt (measurable_snd.min measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (measurable_snd.max measurable_fst))

/-- For every `k : ℕ`, `recPhiK u s k` is Borel measurable. -/
theorem measurable_recPhiK (u : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) :
    Measurable (recPhiK u s k) := by
  have hset : MeasurableSet {p : ℝ × ℝ | recRel u s p.1 p.2 ∧ recFirstIdx u p.2 p.1 ≤ k} :=
    (measurableSet_recRel u s).inter (measurableSet_recFirstIdx_le u k)
  have hfun : recPhiK u s k = fun x : ℝ ↦
      (unitUniformMeasure ((fun y : ℝ ↦ (y, x)) ⁻¹'
        {p : ℝ × ℝ | recRel u s p.1 p.2 ∧ recFirstIdx u p.2 p.1 ≤ k})).toReal := by
    ext x; rw [recPhiK_def, measureReal_def]; rfl
  rw [hfun]; exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hset)

/-- `recPhi u s` is Borel measurable. -/
theorem measurable_recPhi (u : ℕ → ℝ) (s : ℕ → Bool) : Measurable (recPhi u s) := by
  rw [recPhi_eq_orderLevelFun]; exact measurable_orderLevelFun (measurableSet_recRel u s)

/-- Pointwise monotone convergence `recPhiK u s k x → recPhi u s x` as `k → ∞`. -/
theorem tendsto_recPhiK_atTop (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ recPhiK u s k x) atTop (𝓝 (recPhi u s x)) := by
  let A : ℕ → Set ℝ := fun k ↦ {y : ℝ | recRel u s y x ∧ recFirstIdx u x y ≤ k}
  have hmono : Monotone A := fun _ _ hk _ hy ↦ ⟨hy.1, hy.2.trans (Nat.cast_le.mpr hk)⟩
  have hUnion : (⋃ k : ℕ, A k) = {y : ℝ | recRel u s y x} := by
    ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hy ↦ ?_⟩
    obtain ⟨_, _, n, hn, _⟩ := (recRel_def u s y x).mp hy
    exact ⟨n, hy, by rw [recFirstIdx_comm, hn]⟩
  have htend := (ENNReal.tendsto_toReal (measure_ne_top unitUniformMeasure _)).comp
    (tendsto_measure_iUnion_atTop hmono)
  rw [hUnion] at htend
  simpa only [Function.comp_def, recPhiK_def, recPhi_def, orderLevelFun_def, measureReal_def,
    A] using htend

/-! ### 3. Proposition 3.5: Characterization of the Discrete Order `φ_k` -/

private lemma exists_gap_Ioo {u : ℕ → ℝ} (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ z ∈ Set.Ioo a b, (k : ℕ∞) < recFirstIdx u x z := by
  classical
  let P : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) ((Finset.Icc 1 k).image u))
  have mem_P : ∀ {j}, 1 ≤ j → j ≤ k → u j ∈ P := fun hj1 hjk ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem u (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)))
  by_cases hx1 : x < 1
  · let S_le := P.filter (· ≤ x); let S_gt := P.filter (x < ·)
    have h0 : (0 : ℝ) ∈ S_le := Finset.mem_filter.mpr ⟨by simp [P], hx.1⟩
    have h1 : (1 : ℝ) ∈ S_gt := Finset.mem_filter.mpr ⟨by simp [P], hx1⟩
    let a := S_le.max' ⟨0, h0⟩; let b := S_gt.min' ⟨1, h1⟩
    refine ⟨a, b, Finset.le_max' S_le 0 h0,
      (Finset.mem_filter.mp (S_le.max'_mem ⟨0, h0⟩)).2.trans_lt
        (Finset.mem_filter.mp (S_gt.min'_mem ⟨1, h1⟩)).2,
      Finset.min'_le S_gt 1 h1, fun z hz ↦ by_contra fun hnot ↦ ?_⟩
    rw [not_lt, recFirstIdx_le_iff] at hnot
    obtain ⟨j, hj1, hjk, hmem⟩ := hnot
    rw [recInterval_def, Set.mem_Ioc] at hmem
    rcases le_or_gt (u j) x with hjx | hxj
    · exact hmem.1.not_ge (le_min hjx
        ((Finset.le_max' S_le (u j) (Finset.mem_filter.mpr ⟨mem_P hj1 hjk, hjx⟩)).trans hz.1.le))
    · exact hmem.2.not_gt (max_lt hxj
        (hz.2.trans_le (Finset.min'_le S_gt (u j) (Finset.mem_filter.mpr ⟨mem_P hj1 hjk, hxj⟩))))
  · have hx_eq : x = 1 := le_antisymm hx.2 (not_lt.mp hx1); subst hx_eq
    let S_lt := P.filter (· < 1)
    have h0 : (0 : ℝ) ∈ S_lt := Finset.mem_filter.mpr ⟨by simp [P], zero_lt_one⟩
    let a := S_lt.max' ⟨0, h0⟩
    refine ⟨a, 1, Finset.le_max' S_lt 0 h0,
      (Finset.mem_filter.mp (S_lt.max'_mem ⟨0, h0⟩)).2, le_rfl, fun z hz ↦ by_contra fun hnot ↦ ?_⟩
    rw [not_lt, recFirstIdx_le_iff] at hnot
    obtain ⟨j, hj1, hjk, hmem⟩ := hnot
    have hle_a := Finset.le_max' S_lt (u j) (Finset.mem_filter.mpr ⟨mem_P hj1 hjk, (hu j hj1).2⟩)
    rw [recInterval_def, Set.mem_Ioc, min_eq_right hz.2.le] at hmem; linarith [hmem.1, hz.1, hle_a]

private lemma recPhiK_lt_of_recRel_of_le {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x y : ℝ} (hxy : recRel u s x y) (hle : recFirstIdx u x y ≤ k) :
    recPhiK u s k x < recPhiK u s k y := by
  have hx := recRel_left hxy; have hy := recRel_right hxy
  have hxy_lt : recFirstIdx u x y < ⊤ := hle.trans_lt (ENat.natCast_lt_top k)
  let Lx : Set ℝ := {z : ℝ | recRel u s z x ∧ recFirstIdx u x z ≤ k}
  let Ly : Set ℝ := {z : ℝ | recRel u s z y ∧ recFirstIdx u y z ≤ k}
  have hsub : Lx ⊆ Ly := fun z ⟨hzx, hxz_le⟩ ↦ by
    refine ⟨recRel_trans u s hzx hxy, ?_⟩
    have hne : recFirstIdx u z x ≠ recFirstIdx u x y := fun heq ↦ by
      have hlt' : recFirstIdx u z x < ⊤ := by
        rw [recFirstIdx_comm]; exact hxz_le.trans_lt (ENat.natCast_lt_top k)
      rcases recRel_same_side_of_recFirstIdx_eq u s (recRel_left hzx) hx hy heq hlt' with
        ⟨hxz_rel, _⟩ | ⟨_, hyx_rel⟩
      · exact recRel_asymm u s hzx hxz_rel
      · exact recRel_asymm u s hxy hyx_rel
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [recFirstIdx_comm u y z, recFirstIdx_eq_of_lt hlt, recFirstIdx_comm]; exact hxz_le
    · rw [recFirstIdx_comm u x y, recFirstIdx_comm u z x] at hgt
      rw [recFirstIdx_eq_of_lt hgt, recFirstIdx_comm]; exact hle
  obtain ⟨a, b, ha0, hab, hb1, hgap⟩ := exists_gap_Ioo hu k hx
  have hgap_sub : Set.Ioo a b ⊆ Ly \ Lx := fun z hz ↦ by
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hz.1.le, hz.2.le.trans hb1⟩
    have hgt_k : (k : ℕ∞) < recFirstIdx u x z := hgap z hz
    have hlt_xz : recFirstIdx u y x < recFirstIdx u x z := by
      rw [recFirstIdx_comm]; exact hle.trans_lt hgt_k
    have hyz_idx : recFirstIdx u y z = recFirstIdx u x y := by
      rw [recFirstIdx_eq_of_lt hlt_xz, recFirstIdx_comm]
    have hzy_eq : recFirstIdx u z y = recFirstIdx u y x := by
      rw [recFirstIdx_comm u z y, recFirstIdx_comm u y x, hyz_idx]
    have hyz_rel : recRel u s z y := by
      rcases recRel_same_side_of_recFirstIdx_eq u s hzIcc hy hx hzy_eq
          (by rw [hzy_eq, recFirstIdx_comm]; exact hxy_lt) with ⟨_, hyx_rel⟩ | ⟨hzy_rel, _⟩
      · exact absurd hyx_rel (recRel_asymm u s hxy)
      · exact hzy_rel
    exact ⟨⟨hyz_rel, hyz_idx ▸ hle⟩, fun hzL ↦ hgt_k.not_ge hzL.2⟩
  have hdisj : Disjoint Lx (Set.Ioo a b) :=
    Set.disjoint_left.mpr fun _ hzL hzI ↦ (hgap_sub hzI).2 hzL
  have hvol_pos : 0 < unitUniformMeasure.real (Set.Ioo a b) := by
    rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha0 hb1)),
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    exact sub_pos.mpr hab
  have hadd := (measureReal_union hdisj measurableSet_Ioo (measure_ne_top unitUniformMeasure Lx)
    (measure_ne_top unitUniformMeasure (Set.Ioo a b))).symm
  have hle_Ly := measureReal_mono (Set.union_subset hsub (hgap_sub.trans Set.sdiff_subset))
    (measure_ne_top unitUniformMeasure Ly)
  rw [recPhiK_def, recPhiK_def]; linarith

/-- **Proposition 3.5 (i)**: for `x, y ∈ [0, 1]` and `k : ℕ` (assuming `U_j ∈ (0, 1)` for
`j ≥ 1`), `(k : ℕ∞) < recFirstIdx u x y ↔ recPhiK u s k x = recPhiK u s k y`. -/
theorem recFirstIdx_gt_iff_recPhiK_eq {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (k : ℕ∞) < recFirstIdx u x y ↔ recPhiK u s k x = recPhiK u s k y := by
  constructor
  · intro hgt
    have hsub : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        (k : ℕ∞) < recFirstIdx u a b →
        {z : ℝ | recRel u s z a ∧ recFirstIdx u a z ≤ k} ⊆
          {z : ℝ | recRel u s z b ∧ recFirstIdx u b z ≤ k} := fun a b ha hb hab z ⟨hza, haz⟩ ↦ by
      have hlt_az : recFirstIdx u z a < recFirstIdx u a b := by
        rw [recFirstIdx_comm]; exact haz.trans_lt hab
      have hbz_idx : recFirstIdx u b z = recFirstIdx u a z := by
        rw [recFirstIdx_comm u b z, recFirstIdx_eq_of_lt hlt_az, recFirstIdx_comm]
      have haz_eq : recFirstIdx u a z = recFirstIdx u z b := by
        rw [recFirstIdx_comm u z b, hbz_idx]
      have hzb : recRel u s z b := by
        rcases recRel_same_side_of_recFirstIdx_eq u s ha (recRel_left hza) hb haz_eq
            (haz.trans_lt (ENat.natCast_lt_top k)) with ⟨_, hzb⟩ | ⟨haz_r, _⟩
        · exact hzb
        · exact absurd haz_r (recRel_asymm u s hza)
      exact ⟨hzb, hbz_idx ▸ haz⟩
    rw [recPhiK_def, recPhiK_def, Set.Subset.antisymm (hsub x y hx hy hgt)
      (hsub y x hy hx (by rw [recFirstIdx_comm]; exact hgt))]
  · intro heq; by_contra hnot; rw [not_lt] at hnot
    rcases recRel_total_of_recFirstIdx_lt_top s hx hy
        (hnot.trans_lt (ENat.natCast_lt_top k)) with hxy | hyx
    · exact (recPhiK_lt_of_recRel_of_le hu s k hxy hnot).ne heq
    · exact (recPhiK_lt_of_recRel_of_le hu s k hyx
        (by rw [recFirstIdx_comm]; exact hnot)).ne' heq

/-- **Proposition 3.5 (ii)**: for `x, y ∈ [0, 1]` and `k : ℕ`,
`(recRel u s x y ∧ recFirstIdx u x y ≤ k) ↔ recPhiK u s k x < recPhiK u s k y`. -/
theorem recRel_and_recFirstIdx_le_iff_recPhiK_lt {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (recRel u s x y ∧ recFirstIdx u x y ≤ k) ↔ recPhiK u s k x < recPhiK u s k y := by
  constructor
  · exact fun ⟨hxy, hle⟩ ↦ recPhiK_lt_of_recRel_of_le hu s k hxy hle
  · intro hlt
    have hle : recFirstIdx u x y ≤ k := by
      rw [← not_lt]; exact fun hgt ↦ hlt.ne ((recFirstIdx_gt_iff_recPhiK_eq hu s k hx hy).mp hgt)
    rcases recRel_total_of_recFirstIdx_lt_top s hx hy
        (hle.trans_lt (ENat.natCast_lt_top k)) with hxy | hyx
    · exact ⟨hxy, hle⟩
    · exact absurd (recPhiK_lt_of_recRel_of_le hu s k hyx
        (by rw [recFirstIdx_comm]; exact hle)) hlt.asymm

/-- **Proposition 3.5 (iii)**: for `x ∈ [0, 1]` and `k : ℕ`,
`recPhiK u s k x = unitUniformMeasure.real {y ∈ [0, 1] | recPhiK u s k y < recPhiK u s k x}`. -/
theorem recPhiK_eq_measureReal_lt {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    recPhiK u s k x =
      unitUniformMeasure.real
        {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x} := by
  nth_rw 1 [recPhiK_def]; congr 1; ext y; constructor
  · rintro ⟨hyx, hxy⟩
    exact ⟨recRel_left hyx, (recRel_and_recFirstIdx_le_iff_recPhiK_lt hu s k
      (recRel_left hyx) hx).mp ⟨hyx, by rw [recFirstIdx_comm]; exact hxy⟩⟩
  · rintro ⟨hy, hlt⟩
    obtain ⟨hyx, hle⟩ := (recRel_and_recFirstIdx_le_iff_recPhiK_lt hu s k hy hx).mpr hlt
    exact ⟨hyx, by rw [recFirstIdx_comm]; exact hle⟩

/-- The `j`-th partition interval `[U_{(j, k)}, U_{(j+1, k)})` (or `[U_{(k, k)}, 1]` for
`j = k`) of `[0, 1]` induced by `0 ≤ U_{(1, k)} ≤ ... ≤ U_{(k, k)} ≤ 1`. -/
def recGapInterval (u : ℕ → ℝ) (k : ℕ) (j : Fin (k + 1)) : Set ℝ :=
  if j.val < k then Set.Ico (uOrderStat u k j.castSucc) (uOrderStat u k j.succ)
  else Set.Icc (uOrderStat u k j.castSucc) 1

theorem recGapInterval_def (u : ℕ → ℝ) (k : ℕ) (j : Fin (k + 1)) :
    recGapInterval u k j =
      if j.val < k then Set.Ico (uOrderStat u k j.castSucc) (uOrderStat u k j.succ)
      else Set.Icc (uOrderStat u k j.castSucc) 1 := by
  rfl

private lemma recGapInterval_of_lt (u : ℕ → ℝ) (k : ℕ) {j : Fin (k + 1)} (hj : j.val < k) :
    recGapInterval u k j = Set.Ico (uOrderStat u k j.castSucc) (uOrderStat u k j.succ) := by
  rw [recGapInterval_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

private lemma recGapInterval_of_ge (u : ℕ → ℝ) (k : ℕ) {j : Fin (k + 1)} (hj : ¬ j.val < k) :
    recGapInterval u k j = Set.Icc (uOrderStat u k j.castSucc) 1 := by
  rw [recGapInterval_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj

private lemma fin_eq_last_of_not_lt {k : ℕ} {j : Fin (k + 1)} (h : ¬ j.val < k) :
    j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)

private lemma uWithEnds_mem_Icc_of_mem_Ioo {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (i : Fin (k + 2)) :
    uWithEnds u k i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0; rw [hi, uWithEnds_zero]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases hk : i.val ≤ k
    · have hi : i = ⟨i.val, i.isLt⟩ := rfl
      rw [hi, uWithEnds_mid u k (Nat.pos_of_ne_zero h0) hk]
      exact Set.Ioo_subset_Icc_self (hu i.val (Nat.pos_of_ne_zero h0))
    · have hi : i = Fin.last (k + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hi, uWithEnds_last]; exact ⟨zero_le_one, le_rfl⟩

private lemma uOrderStat_mem_Icc_of_mem_Ioo {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (r : Fin (k + 2)) :
    uOrderStat u k r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uOrderStat_def]; exact uWithEnds_mem_Icc_of_mem_Ioo hu k _

private lemma uWithEnds_eq_zero_iff {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} {i : Fin (k + 2)} :
    uWithEnds u k i = 0 → i = 0 := fun h ↦ by_contra fun h0 ↦ by
  have hval : i.val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
  by_cases hk : i.val ≤ k
  · have hi : i = ⟨i.val, i.isLt⟩ := rfl
    rw [hi, uWithEnds_mid u k (Nat.pos_of_ne_zero hval) hk] at h
    exact (hu i.val (Nat.pos_of_ne_zero hval)).1.ne' h
  · have hi : i = Fin.last (k + 1) := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hi, uWithEnds_last] at h; exact one_ne_zero h

private lemma uWithEnds_eq_one_iff {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} {i : Fin (k + 2)} :
    uWithEnds u k i = 1 → i = Fin.last (k + 1) := fun h ↦ by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0; rw [hi, uWithEnds_zero] at h; exact absurd h zero_ne_one
  · by_cases hk : i.val ≤ k
    · have hi : i = ⟨i.val, i.isLt⟩ := rfl
      rw [hi, uWithEnds_mid u k (Nat.pos_of_ne_zero h0) hk] at h
      exact absurd h (hu i.val (Nat.pos_of_ne_zero h0)).2.ne
    · exact Fin.ext (by rw [Fin.val_last]; omega)

private lemma uOrderStat_zero_of_mem_Ioo {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) : uOrderStat u k 0 = 0 := by
  obtain ⟨m, hm⟩ := (Tuple.sort (uWithEnds u k)).surjective 0
  have h0 : uOrderStat u k m = 0 := by rw [uOrderStat_def, hm, uWithEnds_zero]
  exact le_antisymm ((monotone_uOrderStat u k (Fin.zero_le m)).trans_eq h0)
    (uOrderStat_mem_Icc_of_mem_Ioo hu k 0).1

private lemma uOrderStat_last_of_mem_Ioo {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    uOrderStat u k (Fin.last (k + 1)) = 1 := by
  obtain ⟨m, hm⟩ := (Tuple.sort (uWithEnds u k)).surjective (Fin.last (k + 1))
  have h1 : uOrderStat u k m = 1 := by rw [uOrderStat_def, hm, uWithEnds_last]
  exact le_antisymm (uOrderStat_mem_Icc_of_mem_Ioo hu k (Fin.last (k + 1))).2
    (h1.symm.trans_le (monotone_uOrderStat u k (Fin.le_last m)))

private lemma uOrderStat_eq_u_of_pos_of_lt_last {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} {r : Fin (k + 2)}
    (hr0 : 0 < r) (hr1 : r < Fin.last (k + 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ uOrderStat u k r = u m := by
  let e := Tuple.sort (uWithEnds u k)
  have he0 : e 0 = 0 :=
    uWithEnds_eq_zero_iff hu (by rw [← uOrderStat_def]; exact uOrderStat_zero_of_mem_Ioo hu k)
  have he1 : e (Fin.last (k + 1)) = Fin.last (k + 1) :=
    uWithEnds_eq_one_iff hu (by rw [← uOrderStat_def]; exact uOrderStat_last_of_mem_Ioo hu k)
  have hi0 : e r ≠ 0 := he0 ▸ e.injective.ne hr0.ne'
  have hi1 : e r ≠ Fin.last (k + 1) := he1 ▸ e.injective.ne hr1.ne
  have hm1 : 1 ≤ (e r).val := Nat.pos_of_ne_zero fun hz ↦ hi0 (Fin.ext hz)
  have hmk : (e r).val ≤ k := by_contra fun _ ↦
    hi1 (Fin.ext (by rw [Fin.val_last]; have := (e r).isLt; omega))
  refine ⟨(e r).val, hm1, hmk, ?_⟩
  rw [uOrderStat_def]
  have hi_eq : e r = ⟨(e r).val, (e r).isLt⟩ := rfl
  change uWithEnds u k (e r) = u (e r).val
  rw [hi_eq]; exact uWithEnds_mid u k hm1 hmk

/-- Each `recGapInterval u k j` is an order-interval subset of `[0, 1]`. -/
theorem recGapInterval_isUnitIntervalSubset {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (j : Fin (k + 1)) :
    IsUnitIntervalSubset (recGapInterval u k j) := by
  rw [isUnitIntervalSubset_def]
  by_cases hj : j.val < k
  · rw [recGapInterval_of_lt u k hj]
    exact ⟨fun z hz ↦ ⟨(uOrderStat_mem_Icc_of_mem_Ioo hu k j.castSucc).1.trans hz.1,
      hz.2.le.trans (uOrderStat_mem_Icc_of_mem_Ioo hu k j.succ).2⟩, Set.ordConnected_Ico⟩
  · rw [recGapInterval_of_ge u k hj]
    exact ⟨fun z hz ↦ ⟨(uOrderStat_mem_Icc_of_mem_Ioo hu k j.castSucc).1.trans hz.1, hz.2⟩,
      Set.ordConnected_Icc⟩

/-- The intervals `recGapInterval u k j` (`j : Fin (k + 1)`) are pairwise disjoint. -/
theorem pairwise_disjoint_recGapInterval (u : ℕ → ℝ) (k : ℕ) :
    Pairwise (Disjoint on recGapInterval u k) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hj₁ : j₁.val < k := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j₂.isLt)
  have hle_stat := monotone_uOrderStat u k (Fin.succ_le_castSucc_iff.mpr hlt)
  change Disjoint (recGapInterval u k j₁) (recGapInterval u k j₂)
  rw [recGapInterval_of_lt u k hj₁]
  by_cases hj₂ : j₂.val < k
  · rw [recGapInterval_of_lt u k hj₂]
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le hle_stat).not_ge h2.1
  · rw [recGapInterval_of_ge u k hj₂]
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le hle_stat).not_ge h2.1

/-- The intervals `recGapInterval u k j` (`j : Fin (k + 1)`) cover `[0, 1]`. -/
theorem iUnion_recGapInterval {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (⋃ j : Fin (k + 1), recGapInterval u k j) = Set.Icc (0 : ℝ) 1 := by
  classical
  ext x
  refine ⟨fun ⟨_, ⟨j, rfl⟩, hx⟩ ↦ (recGapInterval_isUnitIntervalSubset hu k j).subset_Icc hx,
    fun hx ↦ ?_⟩
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun j : Fin (k + 1) ↦ j.val = k ∨ x < uOrderStat u k j.succ
  have hlast : Fin.last k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  let j := S.min' ⟨Fin.last k, hlast⟩
  have hj_mem := Finset.mem_filter.mp (S.min'_mem ⟨Fin.last k, hlast⟩)
  have hlo : uOrderStat u k j.castSucc ≤ x := by
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, Fin.castSucc_zero, uOrderStat_zero_of_mem_Ioo hu k]; exact hx.1
    · let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have hj'_not : j' ∉ S := fun hm ↦
        (Fin.lt_def.mpr (by dsimp [j']; omega)).not_ge (S.min'_le j' hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hj'_not
      rw [← show j'.succ = j.castSucc from Fin.ext (by dsimp [j']; omega)]; exact hj'_not.2
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  by_cases hjk : j.val < k
  · rw [recGapInterval_of_lt u k hjk]; exact ⟨hlo, hj_mem.2.resolve_left hjk.ne⟩
  · rw [recGapInterval_of_ge u k hjk]; exact ⟨hlo, hx.2⟩

/-- **Proposition 3.5 (iv)**: `recPhiK u s k` is constant on each interval `recGapInterval u k j`
and takes distinct values on distinct intervals (when nonempty). -/
theorem recPhiK_const_on_gap {u : ℕ → ℝ} (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℕ → Bool) (k : ℕ) :
    (∀ j : Fin (k + 1), ∀ x ∈ recGapInterval u k j, ∀ y ∈ recGapInterval u k j,
      recPhiK u s k x = recPhiK u s k y) ∧
    (∀ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ →
      ∀ x ∈ recGapInterval u k j₁, ∀ y ∈ recGapInterval u k j₂,
        recPhiK u s k x ≠ recPhiK u s k y) := by
  constructor
  · intro j x hx y hy
    refine (recFirstIdx_gt_iff_recPhiK_eq hu s k
      ((recGapInterval_isUnitIntervalSubset hu k j).subset_Icc hx)
      ((recGapInterval_isUnitIntervalSubset hu k j).subset_Icc hy)).mp ?_
    by_contra hle; rw [not_lt, recFirstIdx_le_iff] at hle
    obtain ⟨m, hm1, hmk, hmem⟩ := hle
    obtain ⟨r, hr⟩ := (Tuple.sort (uWithEnds u k)).surjective ⟨m, by omega⟩
    have hr_val : uOrderStat u k r = u m := by
      rw [uOrderStat_def, hr, uWithEnds_mid u k hm1 hmk]
    rw [recInterval_def, Set.mem_Ioc] at hmem
    by_cases hj : j.val < k
    · rw [recGapInterval_of_lt u k hj] at hx hy
      rcases le_or_gt r j.castSucc with hr_le | hr_gt
      · exact hmem.1.not_ge (le_min ((hr_val ▸ monotone_uOrderStat u k hr_le).trans hx.1)
          ((hr_val ▸ monotone_uOrderStat u k hr_le).trans hy.1))
      · exact hmem.2.not_gt (max_lt (hx.2.trans_le (hr_val ▸ monotone_uOrderStat u k hr_gt))
          (hy.2.trans_le (hr_val ▸ monotone_uOrderStat u k hr_gt)))
    · rw [recGapInterval_of_ge u k hj] at hx hy
      have hj_eq := fin_eq_last_of_not_lt hj; subst hj_eq
      have hr_le : r ≤ (Fin.last k).castSucc := by
        by_contra hr_gt; rw [not_le, Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hr_gt
        have hr_last : r = Fin.last (k + 1) :=
          Fin.ext (by rw [Fin.val_last]; have := r.isLt; omega)
        exact (hu m hm1).2.ne (by rw [← hr_val, hr_last, uOrderStat_last_of_mem_Ioo hu k])
      exact hmem.1.not_ge (le_min ((hr_val ▸ monotone_uOrderStat u k hr_le).trans hx.1)
        ((hr_val ▸ monotone_uOrderStat u k hr_le).trans hy.1))
  · intro j₁ j₂ hne x hx y hy
    wlog hlt : j₁ < j₂ generalizing j₁ j₂ x y
    · exact (this j₂ j₁ hne.symm y hy x hx (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have hxI := (recGapInterval_isUnitIntervalSubset hu k j₁).subset_Icc hx
    have hyI := (recGapInterval_isUnitIntervalSubset hu k j₂).subset_Icc hy
    have hj₁ : j₁.val < k := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j₂.isLt)
    rw [recGapInterval_of_lt u k hj₁] at hx
    have hy_ge : uOrderStat u k j₁.succ ≤ y := by
      have hmono := monotone_uOrderStat u k (Fin.succ_le_castSucc_iff.mpr hlt)
      by_cases hj₂ : j₂.val < k
      · rw [recGapInterval_of_lt u k hj₂] at hy; exact hmono.trans hy.1
      · rw [recGapInterval_of_ge u k hj₂] at hy; exact hmono.trans hy.1
    have hlast : j₁.succ < Fin.last (k + 1) :=
      Fin.lt_def.mpr (by rw [Fin.val_succ, Fin.val_last]; omega)
    obtain ⟨m, hm1, hmk, hum⟩ := uOrderStat_eq_u_of_pos_of_lt_last hu (Fin.succ_pos j₁) hlast
    have hum_mem : u m ∈ recInterval x y := by
      rw [← hum, recInterval_def, Set.mem_Ioc, min_eq_left (hx.2.le.trans hy_ge),
        max_eq_right (hx.2.le.trans hy_ge)]
      exact ⟨hx.2, hy_ge⟩
    have hle : recFirstIdx u x y ≤ k := (recFirstIdx_le_iff u x y k).mpr ⟨m, hm1, hmk, hum_mem⟩
    exact fun heq ↦ hle.not_gt ((recFirstIdx_gt_iff_recPhiK_eq hu s k hxI hyI).mpr heq)

private lemma unitUniformMeasure_real_recGapInterval {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (j : Fin (k + 1)) :
    unitUniformMeasure.real (recGapInterval u k j) ≤ gapMax u k := by
  have hle_gap := sub_le_gapMax u k j
  rw [measureReal_def, unitUniformMeasure_def,
    Measure.restrict_apply (recGapInterval_isUnitIntervalSubset hu k j).measurableSet,
    Set.inter_eq_left.mpr (recGapInterval_isUnitIntervalSubset hu k j).subset_Icc]
  by_cases hj : j.val < k
  · rw [recGapInterval_of_lt u k hj, Real.volume_Ico, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (monotone_uOrderStat u k (Fin.castSucc_le_succ j)))]
    exact hle_gap
  · rw [recGapInterval_of_ge u k hj]; have hj_eq := fin_eq_last_of_not_lt hj; subst hj_eq
    rw [Real.volume_Icc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (uOrderStat_mem_Icc_of_mem_Ioo hu k (Fin.last k).castSucc).2)]
    rwa [Fin.succ_last, uOrderStat_last_of_mem_Ioo hu k] at hle_gap

/-! ### 4. Corollary 3.6: Discretization Estimate and Empirical Approximation -/

private lemma abs_measureReal_Icc_recRel_sub_recPhiK_le {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |ν.real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y x} -
        ν.real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x}| ≤
      gapMax u k +
        sSup {r : ℝ | ∃ J ∈ unionIntervals 1, r = |unitUniformMeasure.real J - ν.real J|} := by
  intro x hx
  let A : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y x}
  let B : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x}
  have hB_sub : B ⊆ A := fun y ⟨hyI, hlt⟩ ↦
    ⟨hyI, ((recRel_and_recFirstIdx_le_iff_recPhiK_lt hu s k hyI hx).mpr hlt).1⟩
  have hdiff : |ν.real A - ν.real B| = ν.real (A \ B) := by
    rw [← measureReal_sdiff hB_sub (measurableSet_Icc.inter
      (measurableSet_lt (measurable_recPhiK u s k) measurable_const)),
      abs_of_nonneg measureReal_nonneg]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu k]; exact hx)
  have hAB_sub : A \ B ⊆ recGapInterval u k j := fun y ⟨⟨hyI, hyx⟩, hyB⟩ ↦ by
    have heq : recPhiK u s k y = recPhiK u s k x :=
      (recFirstIdx_gt_iff_recPhiK_eq hu s k hyI hx).mp (by_contra fun hle ↦ by
        rw [not_lt] at hle
        exact hyB ⟨hyI, (recRel_and_recFirstIdx_le_iff_recPhiK_lt hu s k hyI hx).mp ⟨hyx, hle⟩⟩)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu k]; exact hyI)
    by_cases hij : i = j
    · exact hij ▸ hi
    · exact absurd heq ((recPhiK_const_on_gap hu s k).2 i j hij y hi x hj)
  have hJ_mem : recGapInterval u k j ∈ unionIntervals 1 := by
    rw [unionIntervals_def]
    exact ⟨1, le_rfl, fun _ ↦ recGapInterval u k j,
      fun _ ↦ recGapInterval_isUnitIntervalSubset hu k j,
      fun a b hab ↦ absurd (Subsingleton.elim a b) hab, (Set.iUnion_const _).symm⟩
  have hbdd : BddAbove
      {r : ℝ | ∃ J ∈ unionIntervals 1, r = |unitUniformMeasure.real J - ν.real J|} := ⟨1, by
    rintro _ ⟨J, _, rfl⟩
    have hU1 : unitUniformMeasure.real J ≤ 1 :=
      (measureReal_mono (Set.subset_univ J) (measure_ne_top _ _)).trans_eq probReal_univ
    have hν1 : ν.real J ≤ 1 :=
      (measureReal_mono (Set.subset_univ J) (measure_ne_top _ _)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := unitUniformMeasure) (s := J), hν1],
      by linarith [hU1, measureReal_nonneg (μ := ν) (s := J)]⟩⟩
  have hsup_le := le_csSup hbdd ⟨recGapInterval u k j, hJ_mem, rfl⟩
  have htri := neg_le_abs (unitUniformMeasure.real (recGapInterval u k j) -
    ν.real (recGapInterval u k j))
  rw [hdiff]
  linarith [measureReal_mono hAB_sub (measure_ne_top ν (recGapInterval u k j)),
    unitUniformMeasure_real_recGapInterval hu k j]

/-- **Corollary 3.6 (i)**: discretization error bound between `recRel` and `recPhiK` sublevel sets
for any probability measure `ν` supported on `[0, 1]`. -/
theorem abs_measureReal_recRel_sub_recPhiK_le {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) {k : ℕ} (_hk : 1 ≤ k)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |ν.real {y : ℝ | recRel u s y x} - ν.real {y : ℝ | recPhiK u s k y < recPhiK u s k x}| ≤
        gapMax u k +
          sSup {r : ℝ | ∃ J ∈ unionIntervals 1, r = |unitUniformMeasure.real J - ν.real J|} := by
  intro x hx
  have h1 : {y : ℝ | recRel u s y x} = {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y x} := by
    ext y; exact ⟨fun h ↦ ⟨recRel_left h, h⟩, fun h ↦ h.2⟩
  have h2 : {y : ℝ | recPhiK u s k y < recPhiK u s k x} =ᵐ[ν]
      {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x} :=
    (ae_iff.mpr hν).mono fun y hy ↦ ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
  rw [h1, measureReal_congr h2]
  exact abs_measureReal_Icc_recRel_sub_recPhiK_le hu s k ν x hx

/-- Uniform `Δ_k` bound `|φ(x) - φ_k(x)| ≤ Δ_k` on `[0, 1]`. -/
theorem abs_recPhi_sub_recPhiK_le_gapMax {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |recPhi u s x - recPhiK u s k x| ≤ gapMax u k := by
  have hphi : recPhi u s x =
      unitUniformMeasure.real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y x} := by
    rw [recPhi_def, orderLevelFun_def]; congr 1; ext y
    exact ⟨fun h ↦ ⟨recRel_left h, h⟩, fun h ↦ h.2⟩
  have hbound := abs_measureReal_Icc_recRel_sub_recPhiK_le hu s k unitUniformMeasure x hx
  rw [← hphi, ← recPhiK_eq_measureReal_lt hu s k hx] at hbound
  have hemp : (∅ : Set ℝ) ∈ unionIntervals 1 := by
    rw [unionIntervals_def]
    exact ⟨0, zero_le_one, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  have hset : {r : ℝ | ∃ J ∈ unionIntervals 1,
      r = |unitUniformMeasure.real J - unitUniformMeasure.real J|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨∅, hemp, hr⟩⟩
  rw [hset, csSup_singleton] at hbound; linarith

private lemma recPhiK_sublevel_mem_unionIntervals {u : ℕ → ℝ}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) (k : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x} ∈ unionIntervals k := by
  classical
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu k]; exact hx)
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun j : Fin (k + 1) ↦ ∃ y ∈ recGapInterval u k j,
      recPhiK u s k y < recPhiK u s k x
  have hj₀_not : j₀ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro y hy; rw [(recPhiK_const_on_gap hu s k).1 j₀ y hy x hj₀]; exact lt_irrefl _
  have hS_card : S.card ≤ k := by
    have hss : S ⊆ Finset.univ.erase j₀ := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hj₀_not (heq ▸ hj), Finset.mem_univ j⟩
    simpa using (Finset.card_le_card hss).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ j₀))
  have hS_eq : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k x} =
      ⋃ i : Fin S.card, recGapInterval u k (S.orderEmbOfFin rfl i) := by
    ext y; constructor
    · rintro ⟨hyI, hlt⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu k]; exact hyI)
      have hmem : j ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hj, hlt⟩
      obtain ⟨i, rfl⟩ := hmem; exact Set.mem_iUnion.mpr ⟨i, hj⟩
    · rintro ⟨_, ⟨i, rfl⟩, hy⟩
      obtain ⟨y₀, hy₀, hlt⟩ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2
      refine ⟨(recGapInterval_isUnitIntervalSubset hu k _).subset_Icc hy, ?_⟩
      rwa [(recPhiK_const_on_gap hu s k).1 _ y hy y₀ hy₀]
  rw [unionIntervals_def]
  exact ⟨S.card, hS_card, fun i ↦ recGapInterval u k (S.orderEmbOfFin rfl i),
    fun i ↦ recGapInterval_isUnitIntervalSubset hu k _,
    fun _ _ hab ↦ pairwise_disjoint_recGapInterval u k
      ((S.orderEmbOfFin rfl).injective.ne hab), hS_eq⟩

/-- **Corollary 3.6 (ii)**: on `goodEvent`, the empirical measures `empMeas u (n + 1)`
uniformly approximate `recPhi u s` over `[0, 1]`. -/
theorem goodEvent_tendsto_sup_abs_recPhi_sub_empMeas {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦
        |recPhi u s (x : ℝ) -
          (empMeas u (n + 1)).real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (x : ℝ)}|))
      atTop (𝓝 0) := by
  let hu_Ioo : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 := fun _ hj ↦ goodEvent_mem_Ioo hu hj
  let f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n x ↦
    |recPhi u s (x : ℝ) -
      (empMeas u (n + 1)).real {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (x : ℝ)}|
  let err : ℕ → ℕ → ℝ := fun k n ↦
    sSup {r : ℝ | ∃ J ∈ unionIntervals k,
      r = |unitUniformMeasure.real J - (empMeas u (n + 1)).real J|}
  have herr_bdd : ∀ k n, BddAbove {r : ℝ | ∃ J ∈ unionIntervals k,
      r = |unitUniformMeasure.real J - (empMeas u (n + 1)).real J|} := fun k n ↦ ⟨1, by
    rintro _ ⟨J, _, rfl⟩
    have hU1 : unitUniformMeasure.real J ≤ 1 :=
      (measureReal_mono (Set.subset_univ J) (measure_ne_top _ _)).trans_eq probReal_univ
    have hP1 : (empMeas u (n + 1)).real J ≤ 1 :=
      (measureReal_mono (Set.subset_univ J) (measure_ne_top _ _)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := unitUniformMeasure) (s := J), hP1],
      by linarith [hU1, measureReal_nonneg (μ := empMeas u (n + 1)) (s := J)]⟩⟩
  have hsup_le : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      sSup (Set.range (f n)) ≤ 2 * gapMax u k + 2 * err k n := fun k hk n ↦
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩
      let Sx : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recPhiK u s k y < recPhiK u s k (x : ℝ)}
      let Ax : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (x : ℝ)}
      have h1 := abs_recPhi_sub_recPhiK_le_gapMax hu_Ioo s k x.2
      have h2 : |recPhiK u s k (x : ℝ) - (empMeas u (n + 1)).real Sx| ≤ err k n := by
        rw [recPhiK_eq_measureReal_lt hu_Ioo s k x.2]
        exact le_csSup (herr_bdd k n) ⟨Sx, recPhiK_sublevel_mem_unionIntervals hu_Ioo s k x.2, rfl⟩
      have hemp1 : (∅ : Set ℝ) ∈ unionIntervals 1 := by
        rw [unionIntervals_def]
        exact ⟨0, zero_le_one, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
      have herr_mono : err 1 n ≤ err k n :=
        csSup_le ⟨0, ∅, hemp1, by simp⟩ fun r ⟨J, hJ, hr⟩ ↦
          le_csSup (herr_bdd k n) ⟨J, unionIntervals_mono hk hJ, hr⟩
      have h3 := (abs_measureReal_Icc_recRel_sub_recPhiK_le hu_Ioo s k (empMeas u (n + 1))
        (x : ℝ) x.2).trans (add_le_add_right herr_mono _)
      have htri1 := abs_sub_le (recPhi u s (x : ℝ)) (recPhiK u s k (x : ℝ))
        ((empMeas u (n + 1)).real Ax)
      have htri2 := abs_sub_le (recPhiK u s k (x : ℝ)) ((empMeas u (n + 1)).real Sx)
        ((empMeas u (n + 1)).real Ax)
      rw [abs_sub_comm ((empMeas u (n + 1)).real Sx)] at htri2
      change |recPhi u s (x : ℝ) - (empMeas u (n + 1)).real Ax| ≤ 2 * gapMax u k + 2 * err k n
      linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ sSup (Set.range (f n)) := fun n ↦ by
    have hbdd : BddAbove (Set.range (f n)) := ⟨1, by
      rintro _ ⟨x, rfl⟩
      let Ax : Set ℝ := {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ recRel u s y (x : ℝ)}
      have hP1 : (empMeas u (n + 1)).real Ax ≤ 1 :=
        (measureReal_mono (Set.subset_univ Ax) (measure_ne_top _ _)).trans_eq probReal_univ
      exact abs_le.mpr ⟨by linarith [recPhi_nonneg u s (x : ℝ), hP1],
        by linarith [recPhi_le_one u s (x : ℝ),
          measureReal_nonneg (μ := empMeas u (n + 1)) (s := Ax)]⟩⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (goodEvent_tendsto_gapMax hu) (ε / 4) (by linarith)
  let k := max K 1
  have hgap_lt : gapMax u k < ε / 4 := by
    have := hK k (le_max_left K 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gapMax_nonneg u k)] at this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (goodEvent_tendsto_empMeas_unionIntervals hu k)
    (ε / 4) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have herr_lt : err k n < ε / 4 := by
    have hmem0 : (0 : ℝ) ∈ {r : ℝ | ∃ J ∈ unionIntervals k,
        r = |unitUniformMeasure.real J - (empMeas u (n + 1)).real J|} :=
      ⟨∅, by rw [unionIntervals_def]; exact ⟨0, Nat.zero_le k, Fin.elim0, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, by simp⟩, by simp⟩
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup (herr_bdd k n) hmem0)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]; linarith [hsup_le k (le_max_right K 1) n]

/-! ### 5. Proposition 3.7: Total Order, Uniform Convergence, Continuity, and Permuton Law -/

/-- **Proposition 3.7 (i)**: on `goodEvent`, `recRel u s` is a strict total order on `[0, 1]`. -/
theorem recRel_total_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    recRel u s x y ∨ recRel u s y x := by
  refine recRel_total_of_recFirstIdx_lt_top s hx hy ?_
  have hu_Ioo : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 := fun _ hj ↦ goodEvent_mem_Ioo hu hj
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (goodEvent_tendsto_gapMax hu)
    (max x y - min x y) (sub_pos.mpr (min_lt_max.mpr hxy))
  have hgap : gapMax u (K + 1) < max x y - min x y := by
    have := hK (K + 1) (Nat.le_succ K)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gapMax_nonneg u (K + 1))] at this
  by_contra htop; rw [not_lt, top_le_iff, recFirstIdx_eq_top_iff] at htop
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu_Ioo (K + 1)]; exact
    ⟨le_min hx.1 hy.1, (min_le_left x y).trans hx.2⟩)
  by_cases hjlt : j.val < K + 1
  · rw [recGapInterval_of_lt u (K + 1) hjlt] at hj
    have hlast : j.succ < Fin.last (K + 2) :=
      Fin.lt_def.mpr (by rw [Fin.val_succ, Fin.val_last]; omega)
    obtain ⟨m, hm1, _, hum⟩ := uOrderStat_eq_u_of_pos_of_lt_last hu_Ioo (Fin.succ_pos j) hlast
    have hlt_max : max x y < uOrderStat u (K + 1) j.succ := by_contra fun hle_max ↦ by
      rw [not_lt] at hle_max; apply htop m hm1
      rw [← hum, recInterval_def, Set.mem_Ioc]; exact ⟨hj.2, hle_max⟩
    linarith [hj.1, hlt_max, sub_le_gapMax u (K + 1) j, hgap]
  · rw [recGapInterval_of_ge u (K + 1) hjlt] at hj
    have hj_eq := fin_eq_last_of_not_lt hjlt; subst hj_eq
    have h1 := uOrderStat_last_of_mem_Ioo hu_Ioo (K + 1)
    have hsub := sub_le_gapMax u (K + 1) (Fin.last (K + 1))
    rw [Fin.succ_last] at hsub
    linarith [hj.1, h1, hsub, max_le hx.2 hy.2, hgap]

/-- **Proposition 3.7 (ii)**: on `goodEvent`, `recPhiK u s k` converges uniformly on `[0, 1]` to
`recPhi u s` as `k → ∞`. -/
theorem tendsto_uniform_recPhiK_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool) :
    Tendsto (fun k : ℕ ↦
      sSup (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ |recPhiK u s k (x : ℝ) - recPhi u s (x : ℝ)|))
      atTop (𝓝 0) := by
  have hu_Ioo : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 := fun _ hj ↦ goodEvent_mem_Ioo hu hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (goodEvent_tendsto_gapMax hu) (fun k ↦ ?_) (fun k ↦ csSup_le (Set.range_nonempty _) ?_)
  · refine (abs_nonneg _).trans (le_csSup ⟨gapMax u k, ?_⟩ ⟨0, rfl⟩)
    rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_sub_comm]
    exact abs_recPhi_sub_recPhiK_le_gapMax hu_Ioo s k x.2
  · rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_sub_comm]
    exact abs_recPhi_sub_recPhiK_le_gapMax hu_Ioo s k x.2

/-- **Proposition 3.7 (iii)** (within `[0, 1]`): on `goodEvent`, `recPhi u s` is continuous within
`[0, 1]` at every `x ∈ [0, 1] \ {U_j}_{j ≥ 1}`. -/
theorem continuousWithinAt_recPhi_of_notMem {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxU : ∀ j : ℕ, 1 ≤ j → x ≠ u j) :
    ContinuousWithinAt (recPhi u s) (Set.Icc (0 : ℝ) 1) x := by
  have hu_Ioo : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1 := fun _ hj ↦ goodEvent_mem_Ioo hu hj
  have hconst_nhds : ∀ k : ℕ, ∃ U ∈ 𝓝[Set.Icc (0 : ℝ) 1] x,
      ∀ y ∈ U, recPhiK u s k y = recPhiK u s k x := fun k ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [iUnion_recGapInterval hu_Ioo k]; exact hx)
    have hgap_const : ∀ y ∈ recGapInterval u k j, recPhiK u s k y = recPhiK u s k x :=
      fun y hy ↦ (recPhiK_const_on_gap hu_Ioo s k).1 j y hy x hj
    by_cases hk0 : k = 0
    · subst hk0; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
      refine ⟨Set.Icc (0 : ℝ) 1, self_mem_nhdsWithin, fun y hy ↦ hgap_const y ?_⟩
      rw [recGapInterval_of_ge u 0 (Nat.not_lt_zero _), Fin.castSucc_zero,
        uOrderStat_zero_of_mem_Ioo hu_Ioo 0]; exact hy
    · have hlt_lo : j.val = 0 ∨ uOrderStat u k j.castSucc < x := by
        by_cases hj0 : j.val = 0
        · exact Or.inl hj0
        · right
          have hlast : j.castSucc < Fin.last (k + 1) :=
            Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_last]; omega)
          obtain ⟨m, hm1, _, hum⟩ :=
            uOrderStat_eq_u_of_pos_of_lt_last hu_Ioo (Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0)) hlast
          have hle : uOrderStat u k j.castSucc ≤ x := by
            by_cases hjk : j.val < k
            · rw [recGapInterval_of_lt u k hjk] at hj; exact hj.1
            · rw [recGapInterval_of_ge u k hjk] at hj; exact hj.1
          exact lt_of_le_of_ne hle (fun heq ↦ hxU m hm1 (heq.symm.trans hum))
      by_cases hjk : j.val < k
      · rw [recGapInterval_of_lt u k hjk] at hj
        rcases hlt_lo with hj0 | hgt_lo
        · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
          refine ⟨Set.Icc (0 : ℝ) 1 ∩ Set.Iio (uOrderStat u k 1),
            inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hj.2), fun y ⟨hyI, hy_lt⟩ ↦ hgap_const y ?_⟩
          rw [recGapInterval_of_lt u k hjk, Fin.castSucc_zero,
            uOrderStat_zero_of_mem_Ioo hu_Ioo k]; exact ⟨hyI.1, hy_lt⟩
        · refine ⟨Set.Ioo (uOrderStat u k j.castSucc) (uOrderStat u k j.succ),
            nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt_lo, hj.2⟩), fun y hy ↦ hgap_const y ?_⟩
          rw [recGapInterval_of_lt u k hjk]; exact ⟨hy.1.le, hy.2⟩
      · have hj_pos : 0 < j.val := by have := j.isLt; omega
        refine ⟨Set.Icc (0 : ℝ) 1 ∩ Set.Ioi (uOrderStat u k j.castSucc),
          inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds (hlt_lo.resolve_left hj_pos.ne')),
          fun y ⟨hyI, hy_gt⟩ ↦ hgap_const y ?_⟩
        rw [recGapInterval_of_ge u k hjk]; exact ⟨hy_gt.le, hyI.2⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (goodEvent_tendsto_gapMax hu) (ε / 3) (by linarith)
  have hgap : gapMax u K < ε / 3 := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gapMax_nonneg u K)] at this
  obtain ⟨U, hU_nhd, hU_const⟩ := hconst_nhds K
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨U ∩ Set.Icc (0 : ℝ) 1, inter_mem hU_nhd self_mem_nhdsWithin, fun y ⟨hyU, hyI⟩ ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_recPhi_sub_recPhiK_le_gapMax hu_Ioo s K hyI
  have h2 := abs_recPhi_sub_recPhiK_le_gapMax hu_Ioo s K hx
  rw [abs_sub_comm] at h2
  have htri : |recPhi u s y - recPhi u s x| ≤
      |recPhi u s y - recPhiK u s K y| + |recPhiK u s K x - recPhi u s x| := by
    rw [hU_const y hyU]; exact abs_sub_le (recPhi u s y) (recPhiK u s K x) (recPhi u s x)
  linarith

/-- **Proposition 3.7 (iii)** (interior points): on `goodEvent`, `recPhi u s` is continuous at
every `x ∈ (0, 1) \ {U_j}_{j ≥ 1}`. -/
theorem continuousAt_recPhi_of_notMem {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxU : ∀ j : ℕ, 1 ≤ j → x ≠ u j) :
    ContinuousAt (recPhi u s) x :=
  (continuousWithinAt_recPhi_of_notMem hu s (Set.Ioo_subset_Icc_self hx) hxU).continuousAt
    (Icc_mem_nhds hx.1 hx.2)

private lemma ae_ne_unitUniform_prod :
    ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure), p.1 ≠ p.2 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} from by ext p; simp,
    Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr
    (Eventually.of_forall fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  dsimp only; rw [hslice, measure_singleton]; rfl

/-- **Proposition 3.7 (iv)** (a.e. continuum total order): on `goodEvent`, `recRel u s` is an
almost-everywhere continuum total order with respect to `unitUniformMeasure`. -/
theorem isAEContinuumTotalOrder_recRel_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) : IsAEContinuumTotalOrder (recRel u s) := by
  rw [isAEContinuumTotalOrder_def]
  refine ⟨measurableSet_recRel u s, ?_, Eventually.of_forall fun t h1 h2 ↦ recRel_trans u s h1 h2⟩
  have hmp1 : MeasurePreserving Prod.fst (unitUniformMeasure.prod unitUniformMeasure)
      unitUniformMeasure :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hmp2 : MeasurePreserving Prod.snd (unitUniformMeasure.prod unitUniformMeasure)
      unitUniformMeasure :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  filter_upwards [hmp1.quasiMeasurePreserving.ae ae_mem_Icc_unitUniformMeasure,
    hmp2.quasiMeasurePreserving.ae ae_mem_Icc_unitUniformMeasure, ae_ne_unitUniform_prod]
    with p hp1 hp2 hne
  rcases recRel_total_of_goodEvent hu s hp1 hp2 hne with h12 | h21
  · exact Or.inl ⟨h12, recRel_asymm u s h12⟩
  · exact Or.inr ⟨h21, recRel_asymm u s h21⟩

/-- **Proposition 3.7 (iv)** (measure preservation): on `goodEvent`, `recPhi u s` pushes
`unitUniformMeasure` forward to `unitUniformMeasure`. -/
theorem map_recPhi_eq_unitUniformMeasure_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) : unitUniformMeasure.map (recPhi u s) = unitUniformMeasure := by
  rw [recPhi_eq_orderLevelFun]
  exact map_orderLevelFun_eq_unitUniformMeasure (isAEContinuumTotalOrder_recRel_of_goodEvent hu s)

/-- **Proposition 3.7 (iv)** (`MeasurePreserving` form): on `goodEvent`, `recPhi u s` preserves
`unitUniformMeasure`. -/
theorem measurePreserving_recPhi_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool) :
    MeasurePreserving (recPhi u s) unitUniformMeasure unitUniformMeasure :=
  ⟨measurable_recPhi u s, map_recPhi_eq_unitUniformMeasure_of_goodEvent hu s⟩

/-- **Proposition 3.7 (iv)** (permuton property): on `goodEvent`, `graphMeasure (recPhi u s)` is
a permuton. -/
theorem isPermuton_graphMeasure_recPhi_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) : IsPermuton (graphMeasure (recPhi u s)) := by
  rw [recPhi_eq_orderLevelFun]
  exact isPermuton_graphMeasure_orderLevelFun (isAEContinuumTotalOrder_recRel_of_goodEvent hu s)

/-- On `goodEvent`, the underlying measure of `recPermuton u s` equals
`graphMeasure (recPhi u s)`. -/
theorem toMeasure_recPermuton_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool) :
    (recPermuton u s).toMeasure = graphMeasure (recPhi u s) :=
  toMeasure_recPermuton_of_isAEContinuumTotalOrder
    (isAEContinuumTotalOrder_recRel_of_goodEvent hu s)

/-- Almost surely under `recProbMeasure p`, `recRel ω.1 ω.2` is an almost-everywhere continuum
total order. -/
theorem ae_isAEContinuumTotalOrder_recRel (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p), IsAEContinuumTotalOrder (recRel ω.1 ω.2) :=
  (ae_goodEvent p).mono fun _ hω ↦ isAEContinuumTotalOrder_recRel_of_goodEvent hω _

/-! ### 6. Joint Measurability of `recPhi` and `recPermuton` -/

/-- Joint Borel measurability of `((u, s), x) ↦ recPhi u s x`. -/
theorem measurable_recPhi_joint :
    Measurable (fun q : ΩSeq × ℝ ↦ recPhi q.1.1 q.1.2 q.2) := by
  have hset : MeasurableSet
      {p : (ΩSeq × ℝ) × ℝ | recRel p.1.1.1 p.1.1.2 p.2 p.1.2} :=
    measurableSet_recRel_joint.preimage
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hfun : (fun q : ΩSeq × ℝ ↦ recPhi q.1.1 q.1.2 q.2) =
      fun q ↦ (unitUniformMeasure (Prod.mk q ⁻¹'
        {p : (ΩSeq × ℝ) × ℝ | recRel p.1.1.1 p.1.1.2 p.2 p.1.2})).toReal := by
    ext q; rw [recPhi_def, orderLevelFun_def, measureReal_def]; rfl
  rw [hfun]; exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset)

/-- For every `x : ℝ`, `(u, s) ↦ recPhi u s x` is Borel measurable. -/
theorem measurable_recPhi_apply (x : ℝ) :
    Measurable (fun ω : ΩSeq ↦ recPhi ω.1 ω.2 x) :=
  measurable_recPhi_joint.comp (measurable_id.prodMk measurable_const)

private lemma measurableSet_isAEContinuumTotalOrder_recRel :
    MeasurableSet {ω : ΩSeq | IsAEContinuumTotalOrder (recRel ω.1 ω.2)} := by
  let R (ω : ΩSeq) := recRel ω.1 ω.2
  have hR_xy : MeasurableSet {q : ΩSeq × (ℝ × ℝ) | R q.1 q.2.1 q.2.2} := measurableSet_recRel_joint
  have hR_yx : MeasurableSet {q : ΩSeq × (ℝ × ℝ) | R q.1 q.2.2 q.2.1} :=
    measurableSet_recRel_joint.preimage
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  let B₂ : Set (ΩSeq × (ℝ × ℝ)) :=
    {q | ¬ ((R q.1 q.2.1 q.2.2 ∧ ¬ R q.1 q.2.2 q.2.1) ∨
      (R q.1 q.2.2 q.2.1 ∧ ¬ R q.1 q.2.1 q.2.2))}
  have hB₂ : MeasurableSet B₂ := ((hR_xy.inter hR_yx.compl).union (hR_yx.inter hR_xy.compl)).compl
  have hR_12 : MeasurableSet {q : ΩSeq × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.1 q.2.1.2} :=
    measurableSet_recRel_joint.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hR_23 : MeasurableSet {q : ΩSeq × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.2 q.2.2} :=
    measurableSet_recRel_joint.preimage (measurable_fst.prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hR_13 : MeasurableSet {q : ΩSeq × ((ℝ × ℝ) × ℝ) | R q.1 q.2.1.1 q.2.2} :=
    measurableSet_recRel_joint.preimage (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  let B₃ : Set (ΩSeq × ((ℝ × ℝ) × ℝ)) :=
    {q | ¬ (R q.1 q.2.1.1 q.2.1.2 → R q.1 q.2.1.2 q.2.2 → R q.1 q.2.1.1 q.2.2)}
  have hB₃ : MeasurableSet B₃ := by
    have heq : B₃ = {q | R q.1 q.2.1.1 q.2.1.2} ∩
        ({q | R q.1 q.2.1.2 q.2.2} ∩ {q | R q.1 q.2.1.1 q.2.2}ᶜ) := by
      ext q; simp only [B₃, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [heq]; exact hR_12.inter (hR_23.inter hR_13.compl)
  have htot : {ω : ΩSeq | IsAEContinuumTotalOrder (R ω)} =
      {ω : ΩSeq | (unitUniformMeasure.prod unitUniformMeasure) (Prod.mk ω ⁻¹' B₂) = 0} ∩
        {ω : ΩSeq | ((unitUniformMeasure.prod unitUniformMeasure).prod unitUniformMeasure)
          (Prod.mk ω ⁻¹' B₃) = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [isAEContinuumTotalOrder_def, ae_iff, ae_iff]
    exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨measurableSet_recRel ω.1 ω.2, h2, h3⟩⟩
  rw [htot]
  exact ((measurable_measure_prodMk_left hB₂) (measurableSet_singleton 0)).inter
    ((measurable_measure_prodMk_left hB₃) (measurableSet_singleton 0))

private lemma exists_joint_levelFun_recPermuton :
    ∃ ψ : ΩSeq → ℝ → ℝ,
      Measurable (fun q : ΩSeq × ℝ ↦ ψ q.1 q.2) ∧
      ∀ ω : ΩSeq, (recPermuton ω.1 ω.2).toMeasure = graphMeasure (ψ ω) := by
  classical
  let G : Set ΩSeq := {ω | IsAEContinuumTotalOrder (recRel ω.1 ω.2)}
  have hG : MeasurableSet G := measurableSet_isAEContinuumTotalOrder_recRel
  refine ⟨fun ω x ↦ if ω ∈ G then recPhi ω.1 ω.2 x else x,
    Measurable.ite (hG.preimage measurable_fst) measurable_recPhi_joint measurable_snd,
    fun ω ↦ ?_⟩
  dsimp only
  by_cases h : ω ∈ G
  · have hψ_eq : (fun x ↦ if ω ∈ G then recPhi ω.1 ω.2 x else x) = recPhi ω.1 ω.2 := by
      ext x; simp [h]
    rw [hψ_eq, toMeasure_recPermuton_of_isAEContinuumTotalOrder h]
  · have hψ_eq : (fun x ↦ if ω ∈ G then recPhi ω.1 ω.2 x else x) = _root_.id := by
      ext x; simp [h]
    have hperm : recPermuton ω.1 ω.2 = Permuton.id := by
      rw [recPermuton_def]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    rw [hψ_eq, hperm, graphMeasure_def, Permuton.id_def]; rfl

/-- `(u, s) ↦ recPermuton u s` is Borel measurable from `ΩSeq` into `Permuton`. -/
theorem measurable_recPermuton :
    Measurable (fun ω : ΩSeq ↦ recPermuton ω.1 ω.2) := by
  obtain ⟨ψ, hψ_joint, htoMeas⟩ := exists_joint_levelFun_recPermuton
  have hψ_slice : ∀ ω, Measurable (ψ ω) := fun ω ↦
    hψ_joint.comp ((measurable_const (a := ω)).prodMk measurable_id)
  rw [← Permuton.isClosedEmbedding_toProbMeasure.isInducing.measurable_comp_iff]
  have hcomp_eq : (Permuton.toProbMeasure ∘ fun ω : ΩSeq ↦ recPermuton ω.1 ω.2) =
      fun ω ↦ ⟨(recPermuton ω.1 ω.2).toMeasure, inferInstance⟩ :=
    funext fun _ ↦ ProbabilityMeasure.toMeasure_injective (by simp)
  rw [hcomp_eq]
  refine (Measure.measurable_of_measurable_coe
    (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).toMeasure) fun A hA ↦ ?_).subtype_mk
  have heq : (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).toMeasure A) =
      fun ω ↦ unitUniformMeasure (Prod.mk ω ⁻¹' {q | (q.2, ψ q.1 q.2) ∈ A}) := by
    ext ω
    rw [htoMeas ω, graphMeasure_def,
      Measure.map_apply (f := fun x ↦ (x, ψ ω x)) (measurable_id.prodMk (hψ_slice ω)) hA]; rfl
  rw [heq]; exact measurable_measure_prodMk_left (hA.preimage (measurable_snd.prodMk hψ_joint))

/-- For every `n ≥ 1`, `(u, s) ↦ (recPermuton u s).sampledPermLaw n hn` is Borel measurable from
`ΩSeq` into `Measure PatternPerm`. -/
theorem measurable_sampledPermLaw_recPermuton {n : ℕ} (hn : 0 < n) :
    Measurable (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).sampledPermLaw n hn) := by
  obtain ⟨ψ, hψ_joint, htoMeas⟩ := exists_joint_levelFun_recPermuton
  have hψ_slice : ∀ ω, Measurable (ψ ω) := fun ω ↦
    hψ_joint.comp ((measurable_const (a := ω)).prodMk measurable_id)
  let μU := Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)
  let F : ΩSeq × (Fin n → ℝ) → PatternPerm :=
    fun q ↦ inducedPatternPerm hn (fun i ↦ (q.2 i, ψ q.1 (q.2 i)))
  have hF_meas : Measurable F :=
    (measurable_inducedPatternPerm hn).comp <| measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        (hψ_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun ω : ΩSeq ↦ ((recPermuton ω.1 ω.2).sampledPermLaw n hn) A) =
      fun ω ↦ μU (Prod.mk ω ⁻¹' (F ⁻¹' A)) := by
    ext ω
    have hgr : Measurable (fun u : ℝ ↦ (u, ψ ω u)) := measurable_id.prodMk (hψ_slice ω)
    have htu : Measurable (fun u : Fin n → ℝ ↦ fun i : Fin n ↦ (u i, ψ ω (u i))) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
        ((hψ_slice ω).comp (measurable_pi_apply i))
    rw [Permuton.sampledPermLaw_def, htoMeas ω]; simp_rw [graphMeasure_def]
    rw [← Measure.pi_map_pi (fun _ ↦ hgr.aemeasurable),
      Measure.map_map (measurable_inducedPatternPerm hn) htu,
      Measure.map_apply ((measurable_inducedPatternPerm hn).comp htu) hA]; rfl
  rw [heq]; exact measurable_measure_prodMk_left (hA.preimage hF_meas)

end Papers.arxiv_2306_04278
