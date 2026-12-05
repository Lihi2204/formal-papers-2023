module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09363.CellPartition

import Mathlib.Data.Rat.Denumerable

/-!
# Counterexample to Null-Boundary and `L²`-Direct-Sum Claims from `(V1)–(V4)`

This module formalizes an explicit counterexample on `(ℝ, volume)` for the Delone set
`D = 2ℤ \ {0}` showing that the hypotheses of `IsManuilovPartition` (conditions
`(V0)–(V4)` of V. Manuilov, *A continuous field of Roe algebras*, `arXiv:2312.09363`, lines
423–470) do **not** imply the assertions stated on line 472, namely that `μ (closure (V u) ∩
closure (V v)) = 0` for `u ≠ v` and that `L²(X) = ⊕_{u ∈ D} L²(V u)`.

We construct disjoint open sets `A, B ⊆ (-1/3, 1/3)` built from complementary left/right half-open
intervals around a greedy sequence of rationals with total Lebesgue measure `volume (A ∪ B) ≤ 1/5`,
and graft `A` onto the `-2` cell and `B` onto the `+2` cell. All requirements of
`IsManuilovPartition` hold, while `K := (-1/3, 1/3) \ (A ∪ B)` lies in
`closure (V ⟨-2⟩) ∩ closure (V ⟨2⟩)`, has Lebesgue measure at least `7/15 > 0`, and yields a
nonzero function `1_K ∈ Lp ℂ 2 volume` orthogonal to `L²(V u)` for every `u ∈ D`.

## Main declarations

* `exists_isManuilovPartition_pos_boundary_measure_real`: explicit Manuilov
  partition on `(ℝ, volume)` with `D = 2ℤ \ {0}` satisfying `IsManuilovPartition volume D V`,
  `ENNReal.ofReal (7 / 15) ≤ volume (closure (V u) ∩ closure (V v))` for `u ≠ v`, and a nonzero
  `f : Lp ℂ 2 volume` orthogonal to every `L²(V u)`.

## Source correspondence

* Line 472 (erratum counterexample) —
  `exists_isManuilovPartition_pos_boundary_measure_real`.

## Formalization Notes

* Boundary overlap and `L²` direct-sum decomposition from `(V1)–(V3)` (line 472): line 472 claims
  that `(V1)–(V3)` imply `μ(\overline{V}_u \cap \overline{V}_v) = 0` for `u ≠ v` and
  `L²(X) = \bigoplus_{u \in D} L²(V_u)`. Theorem
  `exists_isManuilovPartition_pos_boundary_measure_real` exhibits an explicit
  counterexample on `(ℝ, volume)` for `D = 2ℤ \ {0}` violating both conclusions while satisfying
  all conditions `(V0)–(V4)`. The repaired theorem using weighted Voronoi cells appears in
  `Papers.arxiv_2312_09363.CellPartition`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

open Metric
namespace Papers.arxiv_2312_09363

section RealErratumCounterexample

private noncomputable def twoIntNZ : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, k ≠ 0 ∧ x = 2 * (k : ℝ)}

private lemma isDeloneWith_twoIntNZ : IsDeloneWith 2 2 twoIntNZ := by
  refine ⟨two_pos, two_pos, ?_, ?_⟩
  · rintro _ ⟨k₁, _, rfl⟩ _ ⟨k₂, _, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pos]; linarith
  · intro x
    let m : ℤ := ⌊x / 2⌋
    have hm_le : (m : ℝ) ≤ x / 2 := Int.floor_le _
    have hm_lt : x / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    by_cases hm0 : m = 0
    · by_cases hx0 : 0 ≤ x
      · exact ⟨2, ⟨1, one_ne_zero, by norm_num⟩, by
          rw [hm0] at hm_lt; rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith⟩
      · exact absurd (by rw [hm0] at hm_le; linarith : (0 : ℝ) ≤ x) hx0
    · by_cases hx_mid : x ≤ 2 * (m : ℝ) + 1
      · exact ⟨2 * (m : ℝ), ⟨m, hm0, rfl⟩, by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith⟩
      · push Not at hx_mid
        by_cases hm_neg1 : m = -1
        · exact ⟨-2, ⟨-1, by decide, by norm_num⟩, by
            rw [hm_neg1] at hm_lt hx_mid; norm_num at hm_lt hx_mid
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith⟩
        · exact ⟨2 * ((m + 1 : ℤ) : ℝ), ⟨m + 1, by omega, rfl⟩, by
            have hcast : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
            rw [hcast, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith⟩

private lemma deloneSep_twoIntNZ : deloneSep twoIntNZ = 2 := by
  refine le_antisymm ?_ ?_
  · rw [deloneSep_def]
    have h1 := iInf_le (fun a : twoIntNZ ↦ ⨅ (b : twoIntNZ) (_ : (a : ℝ) ≠ b),
      ENNReal.ofReal (dist a.1 b.1)) ⟨2, 1, one_ne_zero, by norm_num⟩
    have h2 := iInf_le (fun b : twoIntNZ ↦ ⨅ (_ : (2 : ℝ) ≠ b.1),
      ENNReal.ofReal (dist (2 : ℝ) b.1)) ⟨4, 2, by decide, by norm_num⟩
    have h3 := iInf_le (fun _ : (2 : ℝ) ≠ 4 ↦ ENNReal.ofReal (dist (2 : ℝ) 4)) (by norm_num)
    exact h1.trans (h2.trans (h3.trans_eq (by rw [Real.dist_eq]; norm_num)))
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
    exact isDeloneWith_twoIntNZ.ofReal_le_deloneSep

private lemma deloneCovRad_twoIntNZ : deloneCovRad twoIntNZ = 2 := by
  refine le_antisymm (deloneCovRad_le two_pos.le isDeloneWith_twoIntNZ.2.2.2) ?_
  refine isDeloneWith_twoIntNZ.isDeloneSet.le_deloneCovRad_of_forall_dist (0 : ℝ) ?_
  rintro _ ⟨k, hk0, rfl⟩
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_pos two_pos]; linarith

private lemma twoIntNZ_nontrivial : twoIntNZ.Nontrivial :=
  ⟨-2, ⟨-1, by decide, by norm_num⟩, 2, ⟨1, one_ne_zero, by norm_num⟩, by norm_num⟩

private noncomputable def enumRatIoo (n : ℕ) : ℝ :=
  let q : ℝ := ((Denumerable.ofNat ℚ n : ℚ) : ℝ)
  if (-1 / 3 : ℝ) < q ∧ q < 1 / 3 then q else 0

private lemma enumRatIoo_mem (n : ℕ) : enumRatIoo n ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := by
  dsimp only [enumRatIoo]; split_ifs with h <;> [exact h; exact ⟨by norm_num, by norm_num⟩]

private lemma enumRatIoo_surj :
    ∀ q : ℚ, (-1 / 3 : ℝ) < (q : ℝ) → (q : ℝ) < 1 / 3 → ∃ n : ℕ, enumRatIoo n = (q : ℝ) := by
  intro q hq1 hq2
  refine ⟨@Encodable.encode ℚ Rat.instDenumerable.toEncodable q, ?_⟩
  dsimp only [enumRatIoo]; rw [Denumerable.ofNat_encode q]
  split_ifs with h
  · rfl
  · exact absurd ⟨hq1, hq2⟩ h

private structure FatSplitStep where
  radius : ℝ
  active : Bool

private noncomputable def fatSplitDataAux : ℕ → FatSplitStep
  | 0 =>
    let q := enumRatIoo 0
    let d := min (q - (-1 / 3 : ℝ)) ((1 / 3 : ℝ) - q)
    ⟨min (d / 3) (1 / 20 : ℝ), true⟩
  | n + 1 =>
    let q := enumRatIoo (n + 1)
    if ∃ j : Fin (n + 1), (fatSplitDataAux j.1).active = true ∧
        |q - enumRatIoo j.1| ≤ (fatSplitDataAux j.1).radius then
      ⟨0, false⟩
    else
      let d_bd := min (q - (-1 / 3 : ℝ)) ((1 / 3 : ℝ) - q)
      let d_prev := Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (n + 1) ↦ if (fatSplitDataAux j.1).active then
          |q - enumRatIoo j.1| - (fatSplitDataAux j.1).radius else d_bd)
      ⟨min (min d_bd d_prev / 3) ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)), true⟩

private lemma fatSplitDataAux_active_iff (n : ℕ) :
    ((fatSplitDataAux n).active = true → 0 < (fatSplitDataAux n).radius ∧
      (fatSplitDataAux n).radius ≤ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n ∧
      Icc (enumRatIoo n - (fatSplitDataAux n).radius)
          (enumRatIoo n + (fatSplitDataAux n).radius) ⊆ Ioo (-1 / 3 : ℝ) (1 / 3) ∧
      ∀ j : ℕ, j < n → (fatSplitDataAux j).active = true →
        (fatSplitDataAux j).radius + (fatSplitDataAux n).radius <
          |enumRatIoo n - enumRatIoo j|) ∧
    ((fatSplitDataAux n).active = false → (fatSplitDataAux n).radius = 0) := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd
      (by simp [fatSplitDataAux] : (fatSplitDataAux 0).active = true) (by simp [h])⟩
    have hq := enumRatIoo_mem 0
    set d : ℝ := min (enumRatIoo 0 - (-1 / 3 : ℝ)) ((1 / 3 : ℝ) - enumRatIoo 0)
    have hd_pos : 0 < d := lt_min (by linarith [hq.1]) (by linarith [hq.2])
    set r : ℝ := min (d / 3) (1 / 20 : ℝ)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    have hrad : (fatSplitDataAux 0).radius = r := by simp [fatSplitDataAux, d, r]
    rw [hrad]
    have hr_le_d3 : r ≤ d / 3 := min_le_left _ _
    refine ⟨hr_pos, (min_le_right _ _).trans (by norm_num), fun x hx ↦ ?_, fun j hj ↦ by omega⟩
    have hd1 : d ≤ enumRatIoo 0 - (-1 / 3 : ℝ) := min_le_left _ _
    have hd2 : d ≤ (1 / 3 : ℝ) - enumRatIoo 0 := min_le_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | succ n =>
    rw [fatSplitDataAux.eq_2]
    split_ifs with hex
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
      push Not at hex
      have hq := enumRatIoo_mem (n + 1)
      set d_bd : ℝ := min (enumRatIoo (n + 1) - (-1 / 3 : ℝ)) ((1 / 3 : ℝ) - enumRatIoo (n + 1))
      have hd_bd_pos : 0 < d_bd := lt_min (by linarith [hq.1]) (by linarith [hq.2])
      set d_prev : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (n + 1) ↦ if (fatSplitDataAux j.1).active = true then
          |enumRatIoo (n + 1) - enumRatIoo j.1| - (fatSplitDataAux j.1).radius else d_bd)
      have hd_prev_pos : 0 < d_prev := by
        rw [Finset.lt_inf'_iff]; intro j _; split_ifs with hj
        · exact sub_pos.mpr (hex j hj)
        · exact hd_bd_pos
      set d : ℝ := min d_bd d_prev
      have hd_pos : 0 < d := lt_min hd_bd_pos hd_prev_pos
      set r : ℝ := min (d / 3) ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))
      have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
      have hr_le_d3 : r ≤ d / 3 := min_le_left _ _
      refine ⟨hr_pos, min_le_right _ _, fun x hx ↦ ?_, fun j hj hj_act ↦ ?_⟩
      · have hd1 : d ≤ d_bd := min_le_left _ _
        have hd2 : d_bd ≤ enumRatIoo (n + 1) - (-1 / 3 : ℝ) := min_le_left _ _
        have hd3 : d_bd ≤ (1 / 3 : ℝ) - enumRatIoo (n + 1) := min_le_right _ _
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · have hd_le_prev : d ≤ d_prev := min_le_right _ _
        have hprev_j : d_prev ≤ |enumRatIoo (n + 1) - enumRatIoo j| -
            (fatSplitDataAux j).radius := by
          have := Finset.inf'_le (fun k : Fin (n + 1) ↦
            if (fatSplitDataAux k.1).active = true then
              |enumRatIoo (n + 1) - enumRatIoo k.1| - (fatSplitDataAux k.1).radius else d_bd)
            (Finset.mem_univ ⟨j, hj⟩)
          simpa [hj_act] using this
        linarith

private noncomputable def fatSplitLeft (n : ℕ) : Set ℝ :=
  if (fatSplitDataAux n).active then
    Ioo (enumRatIoo n - (fatSplitDataAux n).radius) (enumRatIoo n)
  else ∅

private noncomputable def fatSplitRight (n : ℕ) : Set ℝ :=
  if (fatSplitDataAux n).active then
    Ioo (enumRatIoo n) (enumRatIoo n + (fatSplitDataAux n).radius)
  else ∅

private lemma disjoint_fatSplitLeft_fatSplitRight (m n : ℕ) :
    Disjoint (fatSplitLeft m) (fatSplitRight n) := by
  dsimp only [fatSplitLeft, fatSplitRight]
  split_ifs with hm hn
  · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    have hm_pos := ((fatSplitDataAux_active_iff m).1 hm).1
    have hn_pos := ((fatSplitDataAux_active_iff n).1 hn).1
    have h1 : |x - enumRatIoo m| ≤ (fatSplitDataAux m).radius :=
      abs_le.mpr ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    have h2 : |x - enumRatIoo n| ≤ (fatSplitDataAux n).radius :=
      abs_le.mpr ⟨by linarith [hxn.1], by linarith [hxn.2]⟩
    have htri : |enumRatIoo n - enumRatIoo m| ≤ |x - enumRatIoo n| + |x - enumRatIoo m| := by
      have heq : enumRatIoo n - enumRatIoo m = -(x - enumRatIoo n) + (x - enumRatIoo m) := by ring
      rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hsep := ((fatSplitDataAux_active_iff n).1 hn).2.2.2 m hmn hm; linarith
    · linarith [hxm.2, hxn.1]
    · have hsep := ((fatSplitDataAux_active_iff m).1 hm).2.2.2 n hnm hn
      rw [abs_sub_comm] at htri; linarith
  · simp
  · simp
  · simp

private noncomputable def fatSplitA : Set ℝ := ⋃ k : ℕ, fatSplitLeft k
private noncomputable def fatSplitB : Set ℝ := ⋃ k : ℕ, fatSplitRight k

private lemma isOpen_fatSplitA : IsOpen fatSplitA :=
  isOpen_iUnion fun n ↦ by
    dsimp only [fatSplitLeft]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_empty]

private lemma isOpen_fatSplitB : IsOpen fatSplitB :=
  isOpen_iUnion fun n ↦ by
    dsimp only [fatSplitRight]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_empty]

private lemma disjoint_fatSplitA_fatSplitB : Disjoint fatSplitA fatSplitB :=
  disjoint_iUnion_left.mpr fun m ↦ disjoint_iUnion_right.mpr fun n ↦
    disjoint_fatSplitLeft_fatSplitRight m n

private lemma fatSplitA_subset : fatSplitA ⊆ Ioo (-1 / 3 : ℝ) (1 / 3) :=
  iUnion_subset fun n ↦ by
    dsimp only [fatSplitLeft]; split_ifs with h
    · have hr := ((fatSplitDataAux_active_iff n).1 h).1
      exact fun x hx ↦
        ((fatSplitDataAux_active_iff n).1 h).2.2.1 ⟨hx.1.le, hx.2.le.trans (by linarith)⟩
    · exact empty_subset _

private lemma fatSplitB_subset : fatSplitB ⊆ Ioo (-1 / 3 : ℝ) (1 / 3) :=
  iUnion_subset fun n ↦ by
    dsimp only [fatSplitRight]; split_ifs with h
    · have hr := ((fatSplitDataAux_active_iff n).1 h).1
      exact fun x hx ↦
        ((fatSplitDataAux_active_iff n).1 h).2.2.1 ⟨by linarith [hx.1], hx.2.le⟩
    · exact empty_subset _

private lemma volume_fatSplitA_union_fatSplitB_le :
    volume (fatSplitA ∪ fatSplitB) ≤ ENNReal.ofReal (1 / 5) := by
  have hsum : ∑' n : ℕ, ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 5 := by
    rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hL : ∀ n, volume (fatSplitLeft n) ≤ ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    fun n ↦ by
      dsimp only [fatSplitLeft]; split_ifs with h
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (by linarith [((fatSplitDataAux_active_iff n).1 h).2.1])
      · simp
  have hR : ∀ n, volume (fatSplitRight n) ≤ ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    fun n ↦ by
      dsimp only [fatSplitRight]; split_ifs with h
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (by linarith [((fatSplitDataAux_active_iff n).1 h).2.1])
      · simp
  have h_le : volume (fatSplitA ∪ fatSplitB) ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    calc volume (fatSplitA ∪ fatSplitB)
      _ ≤ volume fatSplitA + volume fatSplitB := measure_union_le _ _
      _ ≤ (∑' n : ℕ, volume (fatSplitLeft n)) + (∑' n : ℕ, volume (fatSplitRight n)) :=
          add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
      _ ≤ (∑' n : ℕ, ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n)) +
            (∑' n : ℕ, ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n)) :=
          add_le_add (tsum_le_tsum hL) (tsum_le_tsum hR)
      _ = ∑' n : ℕ, (ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n) +
            ENNReal.ofReal ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n)) :=
          tsum_add.symm
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n) := by
          refine tsum_congr fun n ↦ ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hs : Summable fun n : ℕ ↦ ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_two).mul_left _
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs, hsum] at h_le

private lemma Icc_subset_closure_fatSplitA_union_B :
    Icc (-1 / 3 : ℝ) (1 / 3) ⊆ closure fatSplitA ∪ closure fatSplitB := by
  have h_rat : ∀ n : ℕ, enumRatIoo n ∈ closure fatSplitA ∪ closure fatSplitB := fun n ↦ by
    by_cases hn : (fatSplitDataAux n).active = true
    · have hr_pos := ((fatSplitDataAux_active_iff n).1 hn).1
      refine Or.inl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      set δ : ℝ := min (ε / 2) ((fatSplitDataAux n).radius / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
      refine ⟨enumRatIoo n - δ, mem_iUnion.mpr ⟨n, by
        simp only [fatSplitLeft, hn, ↓reduceIte, mem_Ioo]
        exact ⟨by linarith [min_le_right (ε / 2) ((fatSplitDataAux n).radius / 2)],
          by linarith⟩⟩, ?_⟩
      rw [Real.dist_eq, show enumRatIoo n - (enumRatIoo n - δ) = δ from by ring, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · cases n with
      | zero => exact absurd (by simp [fatSplitDataAux] : (fatSplitDataAux 0).active = true) hn
      | succ m =>
        have hex : ∃ j : Fin (m + 1), (fatSplitDataAux j.1).active = true ∧
            |enumRatIoo (m + 1) - enumRatIoo j.1| ≤ (fatSplitDataAux j.1).radius := by
          by_contra hnot
          exact hn (by simp [fatSplitDataAux, hnot])
        obtain ⟨j, hj_act, hj_dist⟩ := hex
        have hr_pos := ((fatSplitDataAux_active_iff j.1).1 hj_act).1
        have habs := abs_le.mp hj_dist
        rcases le_or_gt (enumRatIoo (m + 1)) (enumRatIoo j.1) with hle | hgt
        · refine Or.inl ?_
          have hsub : Icc (enumRatIoo j.1 - (fatSplitDataAux j.1).radius) (enumRatIoo j.1) ⊆
              closure fatSplitA := by
            rw [← closure_Ioo (by linarith :
              enumRatIoo j.1 - (fatSplitDataAux j.1).radius ≠ enumRatIoo j.1)]
            exact closure_mono fun x hx ↦
              mem_iUnion.mpr ⟨j.1, by simpa [fatSplitLeft, hj_act] using hx⟩
          exact hsub ⟨by linarith, hle⟩
        · refine Or.inr ?_
          have hsub : Icc (enumRatIoo j.1) (enumRatIoo j.1 + (fatSplitDataAux j.1).radius) ⊆
              closure fatSplitB := by
            rw [← closure_Ioo (by linarith :
              enumRatIoo j.1 ≠ enumRatIoo j.1 + (fatSplitDataAux j.1).radius)]
            exact closure_mono fun x hx ↦
              mem_iUnion.mpr ⟨j.1, by simpa [fatSplitRight, hj_act] using hx⟩
          exact hsub ⟨hgt.le, by linarith⟩
  have h_closed : IsClosed (closure fatSplitA ∪ closure fatSplitB) :=
    isClosed_closure.union isClosed_closure
  have h_Ioo : Ioo (-1 / 3 : ℝ) (1 / 3) ⊆ closure fatSplitA ∪ closure fatSplitB := fun x hx ↦ by
    rw [← h_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    set a : ℝ := max (-1 / 3 : ℝ) (x - ε / 2)
    set b : ℝ := min (1 / 3 : ℝ) (x + ε / 2)
    have hab : a < b := lt_min_iff.mpr
      ⟨max_lt (by norm_num) (by linarith [hx.2]), max_lt (by linarith [hx.1]) (by linarith)⟩
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    obtain ⟨n, hn⟩ := enumRatIoo_surj q ((le_max_left _ _).trans_lt hqa)
      (hqb.trans_le (min_le_left _ _))
    refine ⟨enumRatIoo n, h_rat n, ?_⟩
    rw [hn, Real.dist_eq, abs_lt]
    have h1 : x - ε / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hqa
    have h2 : (q : ℝ) < x + ε / 2 := hqb.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  calc Icc (-1 / 3 : ℝ) (1 / 3)
    _ = closure (Ioo (-1 / 3 : ℝ) (1 / 3)) := (closure_Ioo (by norm_num)).symm
    _ ⊆ closure (closure fatSplitA ∪ closure fatSplitB) := closure_mono h_Ioo
    _ = closure fatSplitA ∪ closure fatSplitB := h_closed.closure_eq

private lemma sdiff_fatSplit_subset_closure_inter :
    Ioo (-1 / 3 : ℝ) (1 / 3) \ (fatSplitA ∪ fatSplitB) ⊆
      closure fatSplitA ∩ closure fatSplitB := by
  let C : ℕ → Set ℝ := fun j ↦
    Icc (enumRatIoo j - (fatSplitDataAux j).radius) (enumRatIoo j + (fatSplitDataAux j).radius)
  have hC_disj : ∀ {i j : ℕ}, i ≠ j → (fatSplitDataAux i).active = true →
      (fatSplitDataAux j).active = true → Disjoint (C i) (C j) := by
    intro i j hij hi hj
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    have h1 : |y - enumRatIoo i| ≤ (fatSplitDataAux i).radius :=
      abs_le.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    have h2 : |y - enumRatIoo j| ≤ (fatSplitDataAux j).radius :=
      abs_le.mpr ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsep := ((fatSplitDataAux_active_iff j).1 hj).2.2.2 i hlt hi
      have htri : |enumRatIoo j - enumRatIoo i| ≤ |y - enumRatIoo j| + |y - enumRatIoo i| := by
        rw [show enumRatIoo j - enumRatIoo i = -(y - enumRatIoo j) + (y - enumRatIoo i) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith
    · have hsep := ((fatSplitDataAux_active_iff i).1 hi).2.2.2 j hgt hj
      have htri : |enumRatIoo i - enumRatIoo j| ≤ |y - enumRatIoo i| + |y - enumRatIoo j| := by
        rw [show enumRatIoo i - enumRatIoo j = -(y - enumRatIoo i) + (y - enumRatIoo j) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith
  have h_side : ∀ (T : Set ℝ) (seq : ℕ → Set ℝ), T = ⋃ k : ℕ, seq k →
      (∀ m : ℕ, (fatSplitDataAux m).active = true →
        seq m ⊆ Ioo (enumRatIoo m - (fatSplitDataAux m).radius)
          (enumRatIoo m + (fatSplitDataAux m).radius) ∧
        enumRatIoo m ∈ closure (seq m) ∧ (seq m).Nonempty) →
      Ioo (-1 / 3 : ℝ) (1 / 3) \ (fatSplitA ∪ fatSplitB) ⊆ closure T := by
    intro T seq hT hseq x ⟨hx_Ioo, hx_not⟩
    by_cases h_rat : ∃ m : ℕ, (fatSplitDataAux m).active = true ∧ x = enumRatIoo m
    · obtain ⟨m, hm, rfl⟩ := h_rat
      exact closure_mono (hT ▸ subset_iUnion seq m) (hseq m hm).2.1
    · push Not at h_rat
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set δ : ℝ := min (ε / 2) (min (x - (-1 / 3 : ℝ)) ((1 / 3 : ℝ) - x))
      have hδ_pos : 0 < δ :=
        lt_min (half_pos hε) (lt_min (by linarith [hx_Ioo.1]) (by linarith [hx_Ioo.2]))
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (δ / 4))
      have hr_small : ∀ m : ℕ, M ≤ m → (fatSplitDataAux m).radius < δ / 4 := fun m hm ↦ by
        by_cases hm_act : (fatSplitDataAux m).active = true
        · have hr_le := ((fatSplitDataAux_active_iff m).1 hm_act).2.1
          have h_nat : m + 1 ≤ 2 ^ m := Nat.rec (by norm_num) (fun k ih ↦ by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
              _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left this _
              _ = 2 ^ (k + 1) := by ring) m
          have h1 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by exact_mod_cast h_nat
          have h_pow_le : (1 / 2 : ℝ) ^ m ≤ 1 / ((m : ℝ) + 1) := by
            rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h1
          have hM_lt : 1 / (δ / 4) < (m : ℝ) + 1 :=
            hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
          have hinv := (one_div_lt (by positivity) (by positivity : 0 < δ / 4)).mpr hM_lt
          linarith
        · have h0 := ((fatSplitDataAux_active_iff m).2 (Bool.eq_false_iff.mpr hm_act))
          linarith [hδ_pos]
      have h_sub_disj : ∃ a b : ℝ, x - δ / 2 ≤ a ∧ a < b ∧ b ≤ x + δ / 2 ∧
          ∀ j < M, (fatSplitDataAux j).active = true → Disjoint (Ioo a b) (C j) := by
        have h_avoid : ∀ j₀ : ℕ, (∀ j < M, (fatSplitDataAux j).active = true →
            j ≠ j₀ → x ∉ C j) →
            ∃ η > 0, ∀ j < M, (fatSplitDataAux j).active = true → j ≠ j₀ →
              Disjoint (Metric.ball x η) (C j) := fun j₀ hj₀ ↦ by
          have h_closed_fin : IsClosed (⋃ j ∈ Finset.range M,
              if (fatSplitDataAux j).active = true ∧ j ≠ j₀ then C j else ∅) :=
            (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦ by
              split_ifs <;> [exact isClosed_Icc; exact isClosed_empty]
          have hx_not_in : x ∉ ⋃ j ∈ Finset.range M,
              if (fatSplitDataAux j).active = true ∧ j ≠ j₀ then C j else ∅ := by
            simp only [mem_iUnion, exists_prop, not_exists, not_and]
            intro j hj hmem
            split_ifs at hmem with hcond
            · exact hj₀ j (Finset.mem_range.mp hj) hcond.1 hcond.2 hmem
            · exact hmem
          obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp h_closed_fin.isOpen_compl x hx_not_in
          refine ⟨η, hη, fun j hj hj_act hne ↦ Set.disjoint_left.mpr fun z hz_b hz_C ↦ ?_⟩
          refine hη_sub hz_b (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩)
          split_ifs with hcond
          · exact hz_C
          · exact absurd ⟨hj_act, hne⟩ hcond
        by_cases h_mem : ∃ j₀ < M, (fatSplitDataAux j₀).active = true ∧ x ∈ C j₀
        · obtain ⟨j₀, hj₀, hj₀_act, hx_C⟩ := h_mem
          obtain ⟨η₀, hη₀, h_disj_other⟩ := h_avoid j₀ fun j hj hj_act hne hmem ↦
            Set.disjoint_left.mp (hC_disj hne hj_act hj₀_act) hmem hx_C
          set η : ℝ := min η₀ (δ / 2)
          have hη_pos : 0 < η := lt_min hη₀ (half_pos hδ_pos)
          have hη_sub_other : ∀ j < M, (fatSplitDataAux j).active = true → j ≠ j₀ →
              Disjoint (Metric.ball x η) (C j) := fun j hj hj_act hne ↦
            (h_disj_other j hj hj_act hne).mono_left (Metric.ball_subset_ball (min_le_left _ _))
          have hx_not_Ioo : x ∉ Ioo (enumRatIoo j₀ - (fatSplitDataAux j₀).radius)
              (enumRatIoo j₀ + (fatSplitDataAux j₀).radius) := fun hx_in ↦ by
            rcases lt_or_gt_of_ne (h_rat j₀ hj₀_act) with hlt | hgt
            · exact hx_not (Or.inl (mem_iUnion.mpr ⟨j₀, by
                simp only [fatSplitLeft, hj₀_act, ↓reduceIte, mem_Ioo]; exact ⟨hx_in.1, hlt⟩⟩))
            · exact hx_not (Or.inr (mem_iUnion.mpr ⟨j₀, by
                simp only [fatSplitRight, hj₀_act, ↓reduceIte, mem_Ioo]; exact ⟨hgt, hx_in.2⟩⟩))
          rcases eq_or_lt_of_le hx_C.1 with h_eq_l | h_gt_l
          · refine ⟨x - η, x, by linarith [min_le_right η₀ (δ / 2)], by linarith,
              by linarith, fun j hj hj_act ↦ ?_⟩
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              exact Set.disjoint_left.mpr fun z hz_ab hz_C ↦ by linarith [hz_ab.2, hz_C.1]
            · refine (hη_sub_other j hj hj_act hjj₀).mono_left fun z hz ↦ ?_
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hη_le : η ≤ η := le_rfl
              exact ⟨by linarith [hz.1], by linarith [hz.2, hη_pos]⟩
          · have h_eq_r : x = enumRatIoo j₀ + (fatSplitDataAux j₀).radius := by
              by_contra hne
              exact hx_not_Ioo ⟨h_gt_l, lt_of_le_of_ne hx_C.2 hne⟩
            refine ⟨x, x + η, by linarith, by linarith,
              by linarith [min_le_right η₀ (δ / 2)], fun j hj hj_act ↦ ?_⟩
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              exact Set.disjoint_left.mpr fun z hz_ab hz_C ↦ by linarith [hz_ab.1, hz_C.2]
            · refine (hη_sub_other j hj hj_act hjj₀).mono_left fun z hz ↦ ?_
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [hz.1, hη_pos], by linarith [hz.2]⟩
        · push Not at h_mem
          obtain ⟨η₀, hη₀, h_disj_all⟩ := h_avoid M fun j hj hj_act _ ↦ h_mem j hj hj_act
          set η : ℝ := min η₀ (δ / 2)
          have hη_pos : 0 < η := lt_min hη₀ (half_pos hδ_pos)
          refine ⟨x - η, x + η, by linarith [min_le_right η₀ (δ / 2)], by linarith,
            by linarith [min_le_right η₀ (δ / 2)], fun j hj hj_act ↦ ?_⟩
          refine (h_disj_all j hj hj_act hj.ne).mono_left fun z hz ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1, min_le_left η₀ (δ / 2)],
            by linarith [hz.2, min_le_left η₀ (δ / 2)]⟩
      obtain ⟨a, b, ha_lo, hab, hb_hi, h_disj_M⟩ := h_sub_disj
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq_lo : (-1 / 3 : ℝ) < (q : ℝ) := by
        have : δ ≤ x - (-1 / 3 : ℝ) := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hq_hi : (q : ℝ) < 1 / 3 := by
        have : δ ≤ (1 / 3 : ℝ) - x := (min_le_right _ _).trans (min_le_right _ _); linarith
      obtain ⟨n, hn⟩ := enumRatIoo_surj q hq_lo hq_hi
      have hqn_in_ab : enumRatIoo n ∈ Ioo a b := ⟨hn ▸ hqa, hn ▸ hqb⟩
      have hn_lt_or_ge : ∃ m : ℕ, M ≤ m ∧ (fatSplitDataAux m).active = true ∧
          |enumRatIoo n - enumRatIoo m| ≤ (fatSplitDataAux m).radius := by
        by_cases hn_act : (fatSplitDataAux n).active = true
        · have hn_ge_M : M ≤ n := by
            by_contra hlt; push Not at hlt
            have hr_pos := ((fatSplitDataAux_active_iff n).1 hn_act).1
            exact Set.disjoint_left.mp (h_disj_M n hlt hn_act) hqn_in_ab ⟨by linarith, by linarith⟩
          exact ⟨n, hn_ge_M, hn_act, by simp [((fatSplitDataAux_active_iff n).1 hn_act).1.le]⟩
        · cases n with
          | zero =>
            exact absurd (by simp [fatSplitDataAux] : (fatSplitDataAux 0).active = true) hn_act
          | succ k =>
            have hex : ∃ j : Fin (k + 1), (fatSplitDataAux j.1).active = true ∧
                |enumRatIoo (k + 1) - enumRatIoo j.1| ≤ (fatSplitDataAux j.1).radius := by
              by_contra hnot
              exact hn_act (by simp [fatSplitDataAux, hnot])
            obtain ⟨j, hj_act, hj_dist⟩ := hex
            have hj_ge_M : M ≤ j.1 := by
              by_contra hlt; push Not at hlt
              have habs := abs_le.mp hj_dist
              exact Set.disjoint_left.mp (h_disj_M j.1 hlt hj_act) hqn_in_ab
                ⟨by linarith, by linarith⟩
            exact ⟨j.1, hj_ge_M, hj_act, hj_dist⟩
      obtain ⟨m, hm_ge, hm_act, hm_dist⟩ := hn_lt_or_ge
      obtain ⟨z, hz_seq⟩ := (hseq m hm_act).2.2
      have hz_in_ball : z ∈ Ioo (enumRatIoo m - (fatSplitDataAux m).radius)
          (enumRatIoo m + (fatSplitDataAux m).radius) := (hseq m hm_act).1 hz_seq
      have hm_r : (fatSplitDataAux m).radius < δ / 4 := hr_small m hm_ge
      have h_dist_zx : dist x z < ε := by
        rw [Real.dist_eq]
        have h1 := abs_le.mp hm_dist
        have h2 : |z - enumRatIoo m| < (fatSplitDataAux m).radius :=
          abs_lt.mpr ⟨by linarith [hz_in_ball.1], by linarith [hz_in_ball.2]⟩
        have h_dxn : |enumRatIoo n - x| ≤ δ / 2 :=
          abs_le.mpr ⟨by linarith [hqn_in_ab.1, ha_lo], by linarith [hqn_in_ab.2, hb_hi]⟩
        have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
        rw [abs_lt] at h2; rw [abs_le] at h_dxn; rw [abs_lt]
        constructor <;> linarith
      exact ⟨z, hT ▸ mem_iUnion.mpr ⟨m, hz_seq⟩, h_dist_zx⟩
  intro x hx
  refine ⟨h_side fatSplitA fatSplitLeft rfl (fun m hm ↦ ?_) hx,
    h_side fatSplitB fatSplitRight rfl (fun m hm ↦ ?_) hx⟩
  · have hr_pos := ((fatSplitDataAux_active_iff m).1 hm).1
    refine ⟨fun z hz ↦ ?_, ?_, ⟨enumRatIoo m - (fatSplitDataAux m).radius / 2, ?_⟩⟩
    · simp only [fatSplitLeft, hm, ↓reduceIte, mem_Ioo] at hz ⊢; exact ⟨hz.1, by linarith [hz.2]⟩
    · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set d := min (ε / 2) ((fatSplitDataAux m).radius / 2)
      have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hr_pos)
      refine ⟨enumRatIoo m - d, ?_, ?_⟩
      · simp only [fatSplitLeft, hm, ↓reduceIte, mem_Ioo]
        exact ⟨by linarith [min_le_right (ε / 2) ((fatSplitDataAux m).radius / 2)], by linarith⟩
      · rw [Real.dist_eq, show enumRatIoo m - (enumRatIoo m - d) = d from by ring,
          abs_of_pos hd_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [fatSplitLeft, hm, ↓reduceIte, mem_Ioo]; exact ⟨by linarith, by linarith⟩
  · have hr_pos := ((fatSplitDataAux_active_iff m).1 hm).1
    refine ⟨fun z hz ↦ ?_, ?_, ⟨enumRatIoo m + (fatSplitDataAux m).radius / 2, ?_⟩⟩
    · simp only [fatSplitRight, hm, ↓reduceIte, mem_Ioo] at hz ⊢; exact ⟨by linarith [hz.1], hz.2⟩
    · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set d := min (ε / 2) ((fatSplitDataAux m).radius / 2)
      have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hr_pos)
      refine ⟨enumRatIoo m + d, ?_, ?_⟩
      · simp only [fatSplitRight, hm, ↓reduceIte, mem_Ioo]
        exact ⟨by linarith, by linarith [min_le_right (ε / 2) ((fatSplitDataAux m).radius / 2)]⟩
      · rw [Real.dist_eq, show enumRatIoo m - (enumRatIoo m + d) = -d from by ring, abs_neg,
          abs_of_pos hd_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [fatSplitRight, hm, ↓reduceIte, mem_Ioo]; exact ⟨by linarith, by linarith⟩

private noncomputable def erratumCell (u : twoIntNZ) : Set ℝ :=
  if u.1 = -2 then Ioo (-3 : ℝ) (-1 / 3) ∪ fatSplitA
  else if u.1 = 2 then fatSplitB ∪ Ioo (1 / 3 : ℝ) 3
  else Metric.ball u.1 1

/-- **Line 472 counterexample on `(ℝ, volume)`**: for the Delone set `D = 2ℤ \ {0}`, there exists a
Manuilov partition `V` satisfying all hypotheses of `IsManuilovPartition` such that two distinct
cells share a boundary intersection of Lebesgue measure at least `7 / 15`, and there is a nonzero
`f ∈ Lp ℂ 2 volume` orthogonal to `L²(V u)` for every `u ∈ D`. -/
theorem exists_isManuilovPartition_pos_boundary_measure_real :
    ∃ (D : Set ℝ) (V : D → Set ℝ) (hV : IsManuilovPartition volume D V),
      IsDeloneSet D ∧
      (∃ u v : D, u ≠ v ∧ ENNReal.ofReal (7 / 15) ≤ volume (closure (V u) ∩ closure (V v))) ∧
      (∃ f : Lp ℂ 2 (volume : Measure ℝ), f ≠ 0 ∧
        ∀ u : D, ∀ g : Lp ℂ 2 ((volume : Measure ℝ).restrict (V u)),
          ⟪f, CellL2.zeroExtendLI ℂ volume (hV.isOpen u).measurableSet g⟫_ℂ = 0) := by
  have hV_open : ∀ u : twoIntNZ, IsOpen (erratumCell u) := fun u ↦ by
    dsimp only [erratumCell]; split_ifs
    · exact isOpen_Ioo.union isOpen_fatSplitA
    · exact isOpen_fatSplitB.union isOpen_Ioo
    · exact Metric.isOpen_ball
  have h_sub_Ioo : ∀ w : twoIntNZ, erratumCell w ⊆
      if w.1 = -2 then Ioo (-3 : ℝ) (1 / 3)
      else if w.1 = 2 then Ioo (-1 / 3 : ℝ) 3
      else Ioo (w.1 - 1) (w.1 + 1) := fun w ↦ by
    dsimp only [erratumCell]; split_ifs
    · exact union_subset (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
        (fatSplitA_subset.trans fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
    · exact union_subset (fatSplitB_subset.trans fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
        (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
    · exact fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; exact ⟨by linarith, by linarith⟩
  have hV_bounds : ∀ u : twoIntNZ,
      {x : ℝ | edist x u.1 < deloneSep twoIntNZ / 2} ⊆ erratumCell u ∧
      erratumCell u ⊆ Metric.ball u.1 (2 * deloneCovRad twoIntNZ) := fun u ↦ by
    rw [setOf_edist_lt_deloneSep_div_two_eq_ball twoIntNZ_nontrivial u.1,
      deloneSep_twoIntNZ, deloneCovRad_twoIntNZ]
    norm_num
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      dsimp only [erratumCell]; split_ifs with hu1 hu2
      · rw [hu1] at hx; exact Or.inl ⟨by linarith, by linarith⟩
      · rw [hu2] at hx; exact Or.inr ⟨by linarith, by linarith⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact hx
    · have hx' := h_sub_Ioo u hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      split_ifs at hx' with hu1 hu2
      · rw [hu1]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      · rw [hu2]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      · exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have h_loc_ge2 : ∀ u : twoIntNZ, u.1 ≠ -2 → u.1 ≠ 2 →
      ∃ k : ℤ, (k ≤ -2 ∨ 2 ≤ k) ∧ u.1 = 2 * (k : ℝ) := fun u h1 h2 ↦ by
    obtain ⟨k, hk0, hku⟩ := u.2
    refine ⟨k, ?_, hku⟩
    by_contra hlt; push Not at hlt
    have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact h1 (by rw [hku]; norm_num)
    · exact hk0 rfl
    · exact h2 (by rw [hku]; norm_num)
  have hV_disj : Pairwise (fun u v : twoIntNZ ↦ Disjoint (erratumCell u) (erratumCell v)) := by
    intro u v huv
    have huv_val : (u : ℝ) ≠ v := Subtype.val_injective.ne huv
    refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
    have h_cell_neg2 : ∀ {w : twoIntNZ}, w.1 = -2 →
        erratumCell w = Ioo (-3 : ℝ) (-1 / 3) ∪ fatSplitA := fun {w} hw ↦ by
      simp [erratumCell, hw]
    have h_cell_pos2 : ∀ {w : twoIntNZ}, w.1 = 2 →
        erratumCell w = fatSplitB ∪ Ioo (1 / 3 : ℝ) 3 := fun {w} hw ↦ by
      simp [erratumCell, hw]; norm_num
    have h_cell_other : ∀ {w : twoIntNZ}, w.1 ≠ -2 → w.1 ≠ 2 →
        erratumCell w = Metric.ball w.1 1 := fun {w} h1 h2 ↦ by
      simp [erratumCell, h1, h2]
    have h_sep_other : ∀ (a b : twoIntNZ), a.1 ≠ -2 → a.1 ≠ 2 →
        (b.1 = -2 ∨ b.1 = 2) → x ∈ erratumCell a → x ∈ erratumCell b → False := by
      intro a b ha1 ha2 hb hxa hxb
      obtain ⟨k, hk, hak⟩ := h_loc_ge2 a ha1 ha2
      rw [h_cell_other ha1 ha2, Metric.mem_ball, Real.dist_eq, abs_lt, hak] at hxa
      have ha_lo : 2 * (k : ℝ) - 1 < x := by linarith [hxa.1]
      have ha_hi : x < 2 * (k : ℝ) + 1 := by linarith [hxa.2]
      rcases hb with hb | hb
      · rw [h_cell_neg2 hb] at hxb
        have hb_sub : x ∈ Ioo (-3 : ℝ) (1 / 3) := by
          rcases hxb with hxb | hxb
          · exact ⟨hxb.1, by linarith [hxb.2]⟩
          · have h := fatSplitA_subset hxb; exact ⟨by linarith [h.1], h.2⟩
        rcases hk with hle | hge
        · have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
          linarith [hb_sub.1]
        · have : (2 : ℝ) ≤ k := by exact_mod_cast hge
          linarith [hb_sub.2]
      · rw [h_cell_pos2 hb] at hxb
        have hb_sub : x ∈ Ioo (-1 / 3 : ℝ) 3 := by
          rcases hxb with hxb | hxb
          · have h := fatSplitB_subset hxb; exact ⟨h.1, by linarith [h.2]⟩
          · exact ⟨by linarith [hxb.1], hxb.2⟩
        rcases hk with hle | hge
        · have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
          linarith [hb_sub.1]
        · have : (2 : ℝ) ≤ k := by exact_mod_cast hge
          linarith [hb_sub.2]
    by_cases hu1 : u.1 = -2 <;> by_cases hv1 : v.1 = -2
    · exact huv_val (hu1.trans hv1.symm)
    · by_cases hv2 : v.1 = 2
      · rw [h_cell_neg2 hu1] at hxu; rw [h_cell_pos2 hv2] at hxv
        rcases hxu with hxu | hxu <;> rcases hxv with hxv | hxv
        · linarith [hxu.2, (fatSplitB_subset hxv).1]
        · linarith [hxu.2, hxv.1]
        · exact Set.disjoint_left.mp disjoint_fatSplitA_fatSplitB hxu hxv
        · linarith [(fatSplitA_subset hxu).2, hxv.1]
      · exact h_sep_other v u hv1 hv2 (Or.inl hu1) hxv hxu
    · by_cases hu2 : u.1 = 2
      · rw [h_cell_pos2 hu2] at hxu; rw [h_cell_neg2 hv1] at hxv
        rcases hxu with hxu | hxu <;> rcases hxv with hxv | hxv
        · linarith [(fatSplitB_subset hxu).1, hxv.2]
        · exact Set.disjoint_left.mp disjoint_fatSplitA_fatSplitB hxv hxu
        · linarith [hxu.1, hxv.2]
        · linarith [hxu.1, (fatSplitA_subset hxv).2]
      · exact h_sep_other u v hu1 hu2 (Or.inl hv1) hxu hxv
    · by_cases hu2 : u.1 = 2 <;> by_cases hv2 : v.1 = 2
      · exact huv_val (hu2.trans hv2.symm)
      · exact h_sep_other v u hv1 hv2 (Or.inr hu2) hxv hxu
      · exact h_sep_other u v hu1 hu2 (Or.inr hv2) hxu hxv
      · have hx_u := h_sub_Ioo u hxu; have hx_v := h_sub_Ioo v hxv
        simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hx_u hx_v
        obtain ⟨ku, _, hku⟩ := u.2; obtain ⟨kv, _, hkv⟩ := v.2
        have hkne : ku ≠ kv := fun h ↦ huv_val (by rw [hku, hkv, h])
        rcases (by omega : ku + 1 ≤ kv ∨ kv + 1 ≤ ku) with hlt | hgt
        · have : (ku : ℝ) + 1 ≤ kv := by exact_mod_cast hlt
          linarith [hx_u.2, hx_v.1, hku, hkv]
        · have : (kv : ℝ) + 1 ≤ ku := by exact_mod_cast hgt
          linarith [hx_u.1, hx_v.2, hku, hkv]
  have hV_cov : (⋃ u : twoIntNZ, closure (erratumCell u)) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hu_neg2 : (-2 : ℝ) ∈ twoIntNZ := ⟨-1, by decide, by norm_num⟩
    have hu_pos2 : (2 : ℝ) ∈ twoIntNZ := ⟨1, one_ne_zero, by norm_num⟩
    have h_far_ball : ∀ y : ℝ, ∀ k : ℤ, 2 * (k : ℝ) ≠ -2 → 2 * (k : ℝ) ≠ 2 →
        k ≠ 0 → (k : ℝ) ≤ (y + 1) / 2 → (y + 1) / 2 < (k : ℝ) + 1 →
        y ∈ ⋃ u : twoIntNZ, closure (erratumCell u) := fun y k hk1 hk2 hk0 hlo hhi ↦ by
      refine mem_iUnion.mpr ⟨⟨2 * (k : ℝ), k, hk0, rfl⟩, ?_⟩
      dsimp only [erratumCell]; simp only [hk1, hk2, ↓reduceIte]
      rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    by_cases hx_lo : x ≤ -3
    · let k : ℤ := ⌊(x + 1) / 2⌋
      have hk_le : k ≤ -1 := by
        have hk_real : (k : ℝ) ≤ (x + 1) / 2 := Int.floor_le _
        have hk_int : (k : ℝ) < ((0 : ℤ) : ℝ) := by simpa using (by linarith : (k : ℝ) < 0)
        have : k < 0 := by exact_mod_cast hk_int
        omega
      rcases le_or_gt k (-2) with hk2 | hk_gt
      · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
        exact h_far_ball x k (by linarith) (by linarith) (by omega)
          (Int.floor_le _) (Int.lt_floor_add_one _)
      · have hk_eq : k = -1 := by omega
        have hk_real_le : (k : ℝ) ≤ (x + 1) / 2 := Int.floor_le _
        rw [hk_eq] at hk_real_le
        have hx_eq : x = -3 := by norm_num at hk_real_le; linarith
        refine mem_iUnion.mpr ⟨⟨-2, hu_neg2⟩, ?_⟩
        dsimp only [erratumCell]; simp only [↓reduceIte]
        have hsub : Icc (-3 : ℝ) (-1 / 3) ⊆ closure (Ioo (-3 : ℝ) (-1 / 3) ∪ fatSplitA) := by
          rw [← closure_Ioo (by norm_num : (-3 : ℝ) ≠ -1 / 3)]; exact closure_mono subset_union_left
        exact hsub ⟨hx_eq.ge, by norm_num [hx_eq]⟩
    · push Not at hx_lo
      by_cases hx_mid1 : x ≤ -1 / 3
      · refine mem_iUnion.mpr ⟨⟨-2, hu_neg2⟩, ?_⟩
        dsimp only [erratumCell]; simp only [↓reduceIte]
        have hsub : Icc (-3 : ℝ) (-1 / 3) ⊆ closure (Ioo (-3 : ℝ) (-1 / 3) ∪ fatSplitA) := by
          rw [← closure_Ioo (by norm_num : (-3 : ℝ) ≠ -1 / 3)]; exact closure_mono subset_union_left
        exact hsub ⟨hx_lo.le, hx_mid1⟩
      · push Not at hx_mid1
        by_cases hx_mid2 : x ≤ 1 / 3
        · rcases Icc_subset_closure_fatSplitA_union_B ⟨hx_mid1.le, hx_mid2⟩ with ha | hb
          · exact mem_iUnion.mpr ⟨⟨-2, hu_neg2⟩, by
              dsimp only [erratumCell]; simp only [↓reduceIte]
              exact closure_mono subset_union_right ha⟩
          · exact mem_iUnion.mpr ⟨⟨2, hu_pos2⟩, by
              dsimp only [erratumCell]; simp only [show (2 : ℝ) ≠ -2 by norm_num, ↓reduceIte]
              exact closure_mono subset_union_left hb⟩
        · push Not at hx_mid2
          by_cases hx_hi : x ≤ 3
          · refine mem_iUnion.mpr ⟨⟨2, hu_pos2⟩, ?_⟩
            dsimp only [erratumCell]; simp only [show (2 : ℝ) ≠ -2 by norm_num, ↓reduceIte]
            have hsub : Icc (1 / 3 : ℝ) 3 ⊆ closure (fatSplitB ∪ Ioo (1 / 3 : ℝ) 3) := by
              rw [← closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 3)]
              exact closure_mono subset_union_right
            exact hsub ⟨hx_mid2.le, hx_hi⟩
          · push Not at hx_hi
            let k : ℤ := ⌊(x + 1) / 2⌋
            have hk_ge2 : 2 ≤ k := by
              have h2 := Int.lt_floor_add_one ((x + 1) / 2); change _ < (k : ℝ) + 1 at h2
              have : (1 : ℤ) < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
              omega
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
            exact h_far_ball x k (by linarith) (by linarith) (by omega)
              (Int.floor_le _) (Int.lt_floor_add_one _)
  have hV_fin : ∀ u : twoIntNZ, volume (erratumCell u) ≠ ⊤ := fun u ↦ by
    have hsub := ((hV_bounds u).2).trans Metric.ball_subset_closedBall
    exact ((measure_mono hsub).trans_lt
      (isCompact_closedBall u.1 (2 * deloneCovRad twoIntNZ)).measure_lt_top).ne
  have hV_ne : ∀ u : twoIntNZ, (erratumCell u).Nonempty := fun u ↦
    ⟨u.1, (hV_bounds u).1 (by
      rw [mem_ofPred_eq, edist_self]
      exact ENNReal.div_pos isDeloneWith_twoIntNZ.deloneSep_pos.ne' ENNReal.ofNat_ne_top)⟩
  have hV : IsManuilovPartition volume twoIntNZ erratumCell :=
    ⟨hV_open, hV_bounds, hV_disj, hV_cov,
      fun u ε hε ↦ exists_measure_sdiff_innerErosion_lt (hV_open u) (hV_fin u) hε,
      fun u ↦ CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace volume
        (hV_open u) (hV_ne u) (hV_fin u)⟩
  let K : Set ℝ := Ioo (-1 / 3 : ℝ) (1 / 3) \ (fatSplitA ∪ fatSplitB)
  have hK_ge : ENNReal.ofReal (7 / 15) ≤ volume K := by
    have h_eq : volume (Ioo (-1 / 3 : ℝ) (1 / 3)) = volume (K ∪ (fatSplitA ∪ fatSplitB)) := by
      rw [Set.sdiff_union_self,
        union_eq_self_of_subset_right (union_subset fatSplitA_subset fatSplitB_subset)]
    have h_le : ENNReal.ofReal (2 / 3) ≤ volume K + ENNReal.ofReal (1 / 5) := by
      calc ENNReal.ofReal (2 / 3)
        _ = volume (Ioo (-1 / 3 : ℝ) (1 / 3)) := by rw [Real.volume_Ioo]; norm_num
        _ = volume (K ∪ (fatSplitA ∪ fatSplitB)) := h_eq
        _ ≤ volume K + volume (fatSplitA ∪ fatSplitB) := measure_union_le _ _
        _ ≤ volume K + ENNReal.ofReal (1 / 5) :=
            add_le_add le_rfl volume_fatSplitA_union_fatSplitB_le
    rw [show ENNReal.ofReal (2 / 3) = ENNReal.ofReal (7 / 15) + ENNReal.ofReal (1 / 5) from by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at h_le
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h_le
  refine ⟨twoIntNZ, erratumCell, hV, isDeloneWith_twoIntNZ.isDeloneSet, ?_, ?_⟩
  · have hu_neg2 : (-2 : ℝ) ∈ twoIntNZ := ⟨-1, by decide, by norm_num⟩
    have hu_pos2 : (2 : ℝ) ∈ twoIntNZ := ⟨1, one_ne_zero, by norm_num⟩
    refine ⟨⟨-2, hu_neg2⟩, ⟨2, hu_pos2⟩, by simp [Subtype.ext_iff]; norm_num, ?_⟩
    refine hK_ge.trans (measure_mono fun x hx ↦ ?_)
    have hAB := sdiff_fatSplit_subset_closure_inter hx
    refine ⟨?_, ?_⟩
    · dsimp only [erratumCell]; simp only [↓reduceIte]; exact closure_mono subset_union_right hAB.1
    · dsimp only [erratumCell]; simp only [show (2 : ℝ) ≠ -2 by norm_num, ↓reduceIte]
      exact closure_mono subset_union_left hAB.2
  · have hK_meas : MeasurableSet K :=
      measurableSet_Ioo.diff (isOpen_fatSplitA.union isOpen_fatSplitB).measurableSet
    have hK_fin : volume K ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    have hK_pos : volume K ≠ 0 :=
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hK_ge).ne'
    let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hK_meas hK_fin (1 : ℂ)
    refine ⟨f, ?_, fun u g ↦ ?_⟩
    · intro hf0
      have h_inner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
        hK_meas hK_meas hK_fin hK_fin
      change ⟪f, f⟫_ℂ = _ at h_inner
      rw [hf0, inner_zero_left, inter_self] at h_inner
      have h_zero : (volume.real K : ℂ) = 0 := h_inner.symm
      rw [Complex.ofReal_eq_zero, Measure.real, ENNReal.toReal_eq_zero_iff] at h_zero
      rcases h_zero with h0 | htop
      · exact hK_pos h0
      · exact hK_fin htop
    · have hK_disj : Disjoint K (erratumCell u) := by
        refine Set.disjoint_left.mpr fun x hxK hxu ↦ ?_
        dsimp only [erratumCell] at hxu
        split_ifs at hxu with hu1 hu2
        · rcases hxu with hxu | hxu
          · exact hxK.1.1.not_ge hxu.2.le
          · exact hxK.2 (Or.inl hxu)
        · rcases hxu with hxu | hxu
          · exact hxK.2 (Or.inr hxu)
          · exact hxK.1.2.not_ge hxu.1.le
        · obtain ⟨k, hk, hku⟩ := h_loc_ge2 u hu1 hu2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt, hku] at hxu
          rcases hk with hle | hge
          · have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
            linarith [hxK.1.1, hxu.2]
          · have : (2 : ℝ) ≤ k := by exact_mod_cast hge
            linarith [hxK.1.2, hxu.1]
      rw [L2.inner_def]
      refine (integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℂ)) ?_).trans (integral_zero ℝ ℂ)
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hK_meas)
          (hμs := hK_fin) (c := (1 : ℂ)),
        CellL2.coeFn_zeroExtendLI ℂ volume (hV_open u).measurableSet g] with x hfx hgx
      rw [hfx, hgx]
      by_cases hxK : x ∈ K
      · rw [indicator_of_notMem (Set.disjoint_left.mp hK_disj hxK), inner_zero_right]
      · rw [indicator_of_notMem hxK, inner_zero_left]

end RealErratumCounterexample

end Papers.arxiv_2312_09363
