module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2309_11990.Defs

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.PiLex
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.LocallyConstant.Basic
import Papers.arxiv_2309_11990.IrrationalBaire

/-!
# Cantor Interval Families and Endpoint Subspaces of the Ternary Cantor Set

This module formalizes the ternary Cantor interval construction, endpoint sets $B_1$ and $B_2$,
and their Euclidean and zero-dimensional topological properties from Section 2 of Vitalij A.
Chatyrko, *On $\sigma$-compact Hattori spaces* (`arXiv:2309.11990v1`):

1. **Cantor interval families, endpoint sets, and middle-third gaps**: `cantorIntervalStep`,
   `cantorIntervalFamily`, word parameterization, agreement with `preCantorSet` and `cantorSet`,
   endpoint sets `cantorLeftEndpoints` and `cantorRightEndpoints` ($B_1$ and $B_2$), disjointness,
   countability, middle-third gap disjointness, one-sided isolated gaps at endpoints, and strictly
   increasing right-endpoint approximations converging from the left.
2. **Topological identification and non-$G_\delta$ category properties (Remark 2.6, Corollary 2.10,
   Proposition 2.11)**: homeomorphisms `↥cantorLeftEndpoints ≃ₜ ℚ` and
   `↥cantorRightEndpoints ≃ₜ ℚ` (hence infinitude), homeomorphisms
   `↥(cantorSet \ cantorLeftEndpoints) ≃ₜ {x : ℝ // Irrational x}` and
   `↥(cantorSet \ cantorRightEndpoints) ≃ₜ {x : ℝ // Irrational x}` via run-length encoding,
   nowhere density in `ℝ`, density and closure in `cantorSet`, and failure of `IsGδ`.

## Main declarations

- `Papers.arxiv_2309_11990.cantorIntervalStep`,
  `Papers.arxiv_2309_11990.cantorIntervalStep_def`,
  `Papers.arxiv_2309_11990.mem_cantorIntervalStep_iff`,
  `Papers.arxiv_2309_11990.cantorIntervalFamily`,
  `Papers.arxiv_2309_11990.cantorIntervalFamily_zero`,
  `Papers.arxiv_2309_11990.cantorIntervalFamily_succ`,
  `Papers.arxiv_2309_11990.mem_cantorIntervalFamily_iff_exists_word`,
  `Papers.arxiv_2309_11990.sUnion_cantorIntervalFamily`,
  `Papers.arxiv_2309_11990.iInter_sUnion_cantorIntervalFamily`.
- `Papers.arxiv_2309_11990.cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.cantorLeftEndpoints_def`,
  `Papers.arxiv_2309_11990.mem_cantorLeftEndpoints_iff`,
  `Papers.arxiv_2309_11990.cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.cantorRightEndpoints_def`,
  `Papers.arxiv_2309_11990.mem_cantorRightEndpoints_iff`,
  `Papers.arxiv_2309_11990.cantorLeftEndpoints_eq_range`,
  `Papers.arxiv_2309_11990.cantorRightEndpoints_eq_range`,
  `Papers.arxiv_2309_11990.cantorLeftEndpoints_subset_cantorSet`,
  `Papers.arxiv_2309_11990.cantorRightEndpoints_subset_cantorSet`,
  `Papers.arxiv_2309_11990.disjoint_cantorLeftEndpoints_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.countable_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.countable_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.cantorLeftEndpoints_infinite`,
  `Papers.arxiv_2309_11990.cantorRightEndpoints_infinite`.
- `Papers.arxiv_2309_11990.cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true`,
  `Papers.arxiv_2309_11990.disjoint_Ioo_middle_third_cantorSet`,
  `Papers.arxiv_2309_11990.image_coe_cantorWordCylinder_eq_inter_Icc`,
  `Papers.arxiv_2309_11990.exists_left_gap_of_mem_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.exists_right_gap_of_mem_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.cantorWordRightEndpoint_append_replicate_true_false_lt`,
  `Papers.arxiv_2309_11990.strictMono_cantorWordRightEndpoint_append_replicate_true_false`,
  `Papers.arxiv_2309_11990.tendsto_cantorWordRightEndpoint_append_replicate_true_false`.
- `Papers.arxiv_2309_11990.nonempty_homeomorph_cantorLeftEndpoints_rat`,
  `Papers.arxiv_2309_11990.nonempty_homeomorph_cantorRightEndpoints_rat`,
  `Papers.arxiv_2309_11990.nonempty_homeomorph_cantorSet_diff_leftEndpoints_irrational`,
  `Papers.arxiv_2309_11990.nonempty_homeomorph_cantorSet_diff_rightEndpoints_irrational`,
  `Papers.arxiv_2309_11990.isNowhereDense_cantorSet`,
  `Papers.arxiv_2309_11990.isNowhereDense_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.isNowhereDense_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.dense_preimage_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.dense_preimage_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.closure_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.closure_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.not_isGδ_preimage_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.not_isGδ_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.not_isGδ_preimage_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.not_isGδ_cantorRightEndpoints`.

## Source correspondence

- `main.tex` (`arXiv:2309.11990v1`):
  - Section 2 (lines 197–204, definitions of $F([a, b])$, $\mathcal{C}_n$, $\mathbb{C}$, $B_1$,
    $B_2$): `cantorIntervalStep`, `cantorIntervalFamily`, `sUnion_cantorIntervalFamily`,
    `iInter_sUnion_cantorIntervalFamily`, `cantorLeftEndpoints`, `cantorRightEndpoints`,
    `disjoint_cantorLeftEndpoints_cantorRightEndpoints`, `disjoint_Ioo_middle_third_cantorSet`,
    `exists_left_gap_of_mem_cantorLeftEndpoints`, `exists_right_gap_of_mem_cantorRightEndpoints`.
  - Section 2, Remark 2.6 (lines 206–208): `nonempty_homeomorph_cantorLeftEndpoints_rat`,
    `nonempty_homeomorph_cantorRightEndpoints_rat`,
    `nonempty_homeomorph_cantorSet_diff_leftEndpoints_irrational`,
    `nonempty_homeomorph_cantorSet_diff_rightEndpoints_irrational`,
    `isNowhereDense_cantorLeftEndpoints`, `isNowhereDense_cantorRightEndpoints`.
  - Section 2, Corollary 2.10 & Proposition 2.11 (`\label{my_prop_2}`, lines 229–246):
    `not_isGδ_preimage_cantorLeftEndpoints`, `not_isGδ_cantorLeftEndpoints`,
    `not_isGδ_preimage_cantorRightEndpoints`, `not_isGδ_cantorRightEndpoints`,
    `strictMono_cantorWordRightEndpoint_append_replicate_true_false`,
    `tendsto_cantorWordRightEndpoint_append_replicate_true_false`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function Set Topology

/-! ### Cantor interval families, endpoint sets `B_1, B_2`, and middle-third gaps -/

section CantorIntervals

/-- The middle-third interval-splitting operator sending `[a, b]` to the two closed subintervals
`{[a, 2/3 * a + 1/3 * b], [1/3 * a + 2/3 * b, b]}`. -/
noncomputable def cantorIntervalStep (a b : ℝ) : Set (Set ℝ) :=
  {Icc a (2 / 3 * a + 1 / 3 * b), Icc (1 / 3 * a + 2 / 3 * b) b}

/-- Definitional expansion of `cantorIntervalStep`. -/
theorem cantorIntervalStep_def (a b : ℝ) :
    cantorIntervalStep a b =
      {Icc a (2 / 3 * a + 1 / 3 * b), Icc (1 / 3 * a + 2 / 3 * b) b} := rfl

@[simp, grind =]
theorem mem_cantorIntervalStep_iff {a b : ℝ} {J : Set ℝ} :
    J ∈ cantorIntervalStep a b ↔
      J = Icc a (2 / 3 * a + 1 / 3 * b) ∨ J = Icc (1 / 3 * a + 2 / 3 * b) b := by
  simp [cantorIntervalStep_def]

/-- The inductive family of level-`n` closed intervals forming the ternary Cantor set, starting
from `{[0, 1]}` at level `0` and applying `cantorIntervalStep` to each interval at level `n`. -/
noncomputable def cantorIntervalFamily : ℕ → Set (Set ℝ)
  | 0 => {Icc 0 1}
  | n + 1 =>
    ⋃ I ∈ cantorIntervalFamily n, {J | ∃ a b : ℝ, I = Icc a b ∧ J ∈ cantorIntervalStep a b}

@[simp, grind =]
theorem cantorIntervalFamily_zero : cantorIntervalFamily 0 = {Icc 0 1} := rfl

@[simp, grind =]
theorem cantorIntervalFamily_succ (n : ℕ) :
    cantorIntervalFamily (n + 1) =
      ⋃ I ∈ cantorIntervalFamily n, {J | ∃ a b : ℝ, I = Icc a b ∧ J ∈ cantorIntervalStep a b} :=
  rfl

private lemma Icc_eq_Icc_imp {a₀ b₀ a b : ℝ} (h₀ : a₀ ≤ b₀) (h : Icc a₀ b₀ = Icc a b) :
    a = a₀ ∧ b = b₀ := by
  have ha₀ : a₀ ∈ Icc a b := h ▸ left_mem_Icc.mpr h₀
  have hb₀ : b₀ ∈ Icc a b := h ▸ right_mem_Icc.mpr h₀
  have hab : a ≤ b := ha₀.1.trans ha₀.2
  exact ⟨le_antisymm ha₀.1 (h.symm ▸ left_mem_Icc.mpr hab).1,
    le_antisymm (h.symm ▸ right_mem_Icc.mpr hab).2 hb₀.2⟩

private lemma cantorWordLeftEndpoint_le_rightEndpoint (w : List Bool) :
    (cantorWordLeftEndpoint w : ℝ) ≤ (cantorWordRightEndpoint w : ℝ) := by
  linarith [coe_cantorWordRightEndpoint_sub_leftEndpoint w,
    show (0 : ℝ) ≤ ((3 : ℝ) ^ w.length)⁻¹ by positivity]

@[simp]
private lemma coe_cantorWordEndpoints_nil :
    (cantorWordLeftEndpoint [] : ℝ) = 0 ∧ (cantorWordRightEndpoint [] : ℝ) = 1 := by
  have ha := cantorSet_subset_unitInterval (cantorWordLeftEndpoint []).2
  have hb := cantorSet_subset_unitInterval (cantorWordRightEndpoint []).2
  have hsub := coe_cantorWordRightEndpoint_sub_leftEndpoint []
  simp only [List.length_nil, pow_zero, inv_one] at hsub
  simp only [mem_Icc] at ha hb
  exact ⟨by linarith, by linarith⟩

@[simp]
private lemma cantorWordLeftEndpoint_append_false (w : List Bool) :
    cantorWordLeftEndpoint (w ++ [false]) = cantorWordLeftEndpoint w := by
  apply cantorSetHomeomorphNatToBool.injective
  rw [cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint,
    cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint, PiNat.prependWord_append]
  congr 1; ext (_ | n)
  · simpa using PiNat.prependWord_apply_of_lt (w := [false]) (x := fun _ ↦ false) (n := 0) (by simp)
  · rw [PiNat.prependWord_apply_of_le (by simp)]

@[simp]
private lemma cantorWordRightEndpoint_append_true (w : List Bool) :
    cantorWordRightEndpoint (w ++ [true]) = cantorWordRightEndpoint w := by
  apply cantorSetHomeomorphNatToBool.injective
  rw [cantorSetHomeomorphNatToBool_cantorWordRightEndpoint,
    cantorSetHomeomorphNatToBool_cantorWordRightEndpoint, PiNat.prependWord_append]
  congr 1; ext (_ | n)
  · simpa using PiNat.prependWord_apply_of_lt (w := [true]) (x := fun _ ↦ true) (n := 0) (by simp)
  · rw [PiNat.prependWord_apply_of_le (by simp)]

private lemma coe_cantorWordRightEndpoint_append_false (w : List Bool) :
    (cantorWordRightEndpoint (w ++ [false]) : ℝ) =
      2 / 3 * (cantorWordLeftEndpoint w : ℝ) + 1 / 3 * (cantorWordRightEndpoint w : ℝ) := by
  have hsub := coe_cantorWordRightEndpoint_sub_leftEndpoint (w ++ [false])
  rw [cantorWordLeftEndpoint_append_false, List.length_append, List.length_singleton, pow_succ,
    mul_inv, ← coe_cantorWordRightEndpoint_sub_leftEndpoint w] at hsub
  linarith

private lemma coe_cantorWordLeftEndpoint_append_true (w : List Bool) :
    (cantorWordLeftEndpoint (w ++ [true]) : ℝ) =
      1 / 3 * (cantorWordLeftEndpoint w : ℝ) + 2 / 3 * (cantorWordRightEndpoint w : ℝ) := by
  have hsub := coe_cantorWordRightEndpoint_sub_leftEndpoint (w ++ [true])
  rw [cantorWordRightEndpoint_append_true, List.length_append, List.length_singleton, pow_succ,
    mul_inv, ← coe_cantorWordRightEndpoint_sub_leftEndpoint w] at hsub
  linarith

private lemma coe_cantorWordEndpoints_cons (b : Bool) (w : List Bool) :
    (cantorWordLeftEndpoint (b :: w) : ℝ) =
        (cond b (2 : ℝ) 0 + (cantorWordLeftEndpoint w : ℝ)) / 3 ∧
      (cantorWordRightEndpoint (b :: w) : ℝ) =
        (cond b (2 : ℝ) 0 + (cantorWordRightEndpoint w : ℝ)) / 3 := by
  induction w using List.reverseRecOn with
  | nil =>
    change (cantorWordLeftEndpoint ([] ++ [b]) : ℝ) = _ ∧
      (cantorWordRightEndpoint ([] ++ [b]) : ℝ) = _
    cases b
    · rw [cantorWordLeftEndpoint_append_false, coe_cantorWordRightEndpoint_append_false,
        coe_cantorWordEndpoints_nil.1, coe_cantorWordEndpoints_nil.2]; norm_num
    · rw [coe_cantorWordLeftEndpoint_append_true, cantorWordRightEndpoint_append_true,
        coe_cantorWordEndpoints_nil.1, coe_cantorWordEndpoints_nil.2]; norm_num
  | append_singleton u c ih =>
    change (cantorWordLeftEndpoint ((b :: u) ++ [c]) : ℝ) = _ ∧
      (cantorWordRightEndpoint ((b :: u) ++ [c]) : ℝ) = _
    cases c
    · rw [cantorWordLeftEndpoint_append_false, cantorWordLeftEndpoint_append_false,
        coe_cantorWordRightEndpoint_append_false, coe_cantorWordRightEndpoint_append_false,
        ih.1, ih.2]; exact ⟨rfl, by ring⟩
    · rw [coe_cantorWordLeftEndpoint_append_true, coe_cantorWordLeftEndpoint_append_true,
        cantorWordRightEndpoint_append_true, cantorWordRightEndpoint_append_true, ih.1, ih.2]
      exact ⟨by ring, rfl⟩

/-- Every interval in `cantorIntervalFamily n` is the closed interval between
`cantorWordLeftEndpoint w` and `cantorWordRightEndpoint w` for a binary word `w` of length `n`,
and conversely. -/
theorem mem_cantorIntervalFamily_iff_exists_word {n : ℕ} {I : Set ℝ} :
    I ∈ cantorIntervalFamily n ↔
      ∃ w : List Bool, w.length = n ∧
        I = Icc (cantorWordLeftEndpoint w : ℝ) (cantorWordRightEndpoint w : ℝ) := by
  induction n generalizing I with
  | zero =>
    simp only [cantorIntervalFamily_zero, mem_singleton_iff, List.length_eq_zero_iff,
      exists_eq_left, coe_cantorWordEndpoints_nil.1, coe_cantorWordEndpoints_nil.2]
  | succ n ih =>
    simp only [cantorIntervalFamily_succ, mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨I₀, hI₀, a, b, hI₀_eq, hJ⟩
      obtain ⟨u, rfl, rfl⟩ := ih.mp hI₀
      obtain ⟨rfl, rfl⟩ := Icc_eq_Icc_imp (cantorWordLeftEndpoint_le_rightEndpoint u) hI₀_eq
      rcases mem_cantorIntervalStep_iff.mp hJ with rfl | rfl
      · exact ⟨u ++ [false], by simp,
          by rw [cantorWordLeftEndpoint_append_false, coe_cantorWordRightEndpoint_append_false]⟩
      · exact ⟨u ++ [true], by simp,
          by rw [coe_cantorWordLeftEndpoint_append_true, cantorWordRightEndpoint_append_true]⟩
    · rintro ⟨w, hw, rfl⟩
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton u b _ =>
        refine ⟨Icc (cantorWordLeftEndpoint u : ℝ) (cantorWordRightEndpoint u : ℝ),
          ih.mpr ⟨u, by simpa using hw, rfl⟩, _, _, rfl, ?_⟩
        cases b
        · rw [mem_cantorIntervalStep_iff, cantorWordLeftEndpoint_append_false,
            coe_cantorWordRightEndpoint_append_false]; exact Or.inl rfl
        · rw [mem_cantorIntervalStep_iff, coe_cantorWordLeftEndpoint_append_true,
            cantorWordRightEndpoint_append_true]; exact Or.inr rfl

/-- The union of all closed intervals in `cantorIntervalFamily n` equals `preCantorSet n`. -/
theorem sUnion_cantorIntervalFamily (n : ℕ) :
    ⋃₀ cantorIntervalFamily n = preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ, ← ih]
    ext x
    simp only [mem_sUnion, mem_cantorIntervalFamily_iff_exists_word, mem_union, mem_image]
    constructor
    · rintro ⟨_, ⟨_ | ⟨b, u⟩, hw, rfl⟩, hx⟩
      · simp at hw
      · rw [(coe_cantorWordEndpoints_cons b u).1, (coe_cantorWordEndpoints_cons b u).2] at hx
        cases b
        · simp only [Bool.cond_false, zero_add, mem_Icc] at hx
          exact Or.inl ⟨3 * x, ⟨_, ⟨u, by simpa using hw, rfl⟩,
            by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
        · simp only [Bool.cond_true, mem_Icc] at hx
          exact Or.inr ⟨3 * x - 2, ⟨_, ⟨u, by simpa using hw, rfl⟩,
            by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    · rintro (⟨y, ⟨_, ⟨u, rfl, rfl⟩, hy⟩, rfl⟩ | ⟨y, ⟨_, ⟨u, rfl, rfl⟩, hy⟩, rfl⟩)
      · refine ⟨_, ⟨false :: u, rfl, rfl⟩, ?_⟩
        rw [(coe_cantorWordEndpoints_cons false u).1, (coe_cantorWordEndpoints_cons false u).2]
        simp only [Bool.cond_false, zero_add, mem_Icc] at hy ⊢
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · refine ⟨_, ⟨true :: u, rfl, rfl⟩, ?_⟩
        rw [(coe_cantorWordEndpoints_cons true u).1, (coe_cantorWordEndpoints_cons true u).2]
        simp only [Bool.cond_true, mem_Icc] at hy ⊢
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The intersection over all levels `n : ℕ` of `⋃₀ cantorIntervalFamily n` equals `cantorSet`. -/
theorem iInter_sUnion_cantorIntervalFamily :
    (⋂ n : ℕ, ⋃₀ cantorIntervalFamily n) = cantorSet := by
  simp_rw [sUnion_cantorIntervalFamily]; rfl

/-- The set $B_1$ of left endpoints of all intervals in `cantorIntervalFamily n` ($n \ge 0$). -/
noncomputable def cantorLeftEndpoints : Set ℝ :=
  {a : ℝ | ∃ (n : ℕ) (b : ℝ), Icc a b ∈ cantorIntervalFamily n}

/-- Definitional expansion of `cantorLeftEndpoints`. -/
theorem cantorLeftEndpoints_def :
    cantorLeftEndpoints = {a : ℝ | ∃ (n : ℕ) (b : ℝ), Icc a b ∈ cantorIntervalFamily n} := rfl

@[simp, grind =]
theorem mem_cantorLeftEndpoints_iff {a : ℝ} :
    a ∈ cantorLeftEndpoints ↔ ∃ (n : ℕ) (b : ℝ), Icc a b ∈ cantorIntervalFamily n := Iff.rfl

/-- The set $B_2$ of right endpoints of all intervals in `cantorIntervalFamily n` ($n \ge 0$). -/
noncomputable def cantorRightEndpoints : Set ℝ :=
  {b : ℝ | ∃ (n : ℕ) (a : ℝ), Icc a b ∈ cantorIntervalFamily n}

/-- Definitional expansion of `cantorRightEndpoints`. -/
theorem cantorRightEndpoints_def :
    cantorRightEndpoints = {b : ℝ | ∃ (n : ℕ) (a : ℝ), Icc a b ∈ cantorIntervalFamily n} := rfl

@[simp, grind =]
theorem mem_cantorRightEndpoints_iff {b : ℝ} :
    b ∈ cantorRightEndpoints ↔ ∃ (n : ℕ) (a : ℝ), Icc a b ∈ cantorIntervalFamily n := Iff.rfl

/-- `cantorLeftEndpoints` is the range of `w ↦ (cantorWordLeftEndpoint w : ℝ)` over `List Bool`. -/
theorem cantorLeftEndpoints_eq_range :
    cantorLeftEndpoints = range (fun w : List Bool ↦ (cantorWordLeftEndpoint w : ℝ)) := by
  ext a
  simp only [mem_cantorLeftEndpoints_iff, mem_cantorIntervalFamily_iff_exists_word, mem_range]
  refine ⟨fun ⟨_, _, w, _, h⟩ ↦
      ⟨w, (Icc_eq_Icc_imp (cantorWordLeftEndpoint_le_rightEndpoint w) h.symm).1.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩; exact ⟨w.length, _, w, rfl, rfl⟩

/-- `cantorRightEndpoints` is the range of `w ↦ (cantorWordRightEndpoint w : ℝ)` over
`List Bool`. -/
theorem cantorRightEndpoints_eq_range :
    cantorRightEndpoints = range (fun w : List Bool ↦ (cantorWordRightEndpoint w : ℝ)) := by
  ext b
  simp only [mem_cantorRightEndpoints_iff, mem_cantorIntervalFamily_iff_exists_word, mem_range]
  refine ⟨fun ⟨_, _, w, _, h⟩ ↦
      ⟨w, (Icc_eq_Icc_imp (cantorWordLeftEndpoint_le_rightEndpoint w) h.symm).2.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩; exact ⟨w.length, _, w, rfl, rfl⟩

/-- Every left endpoint in `cantorLeftEndpoints` belongs to `cantorSet`. -/
theorem cantorLeftEndpoints_subset_cantorSet : cantorLeftEndpoints ⊆ cantorSet := by
  rw [cantorLeftEndpoints_eq_range]; rintro _ ⟨w, rfl⟩; exact (cantorWordLeftEndpoint w).2

/-- Every right endpoint in `cantorRightEndpoints` belongs to `cantorSet`. -/
theorem cantorRightEndpoints_subset_cantorSet : cantorRightEndpoints ⊆ cantorSet := by
  rw [cantorRightEndpoints_eq_range]; rintro _ ⟨w, rfl⟩; exact (cantorWordRightEndpoint w).2

/-- The sets `cantorLeftEndpoints` and `cantorRightEndpoints` are disjoint. -/
theorem disjoint_cantorLeftEndpoints_cantorRightEndpoints :
    Disjoint cantorLeftEndpoints cantorRightEndpoints := by
  rw [disjoint_left, cantorLeftEndpoints_eq_range, cantorRightEndpoints_eq_range]
  rintro _ ⟨w, rfl⟩ ⟨v, hv⟩
  have hseq := congrArg cantorSetHomeomorphNatToBool (Subtype.ext hv.symm)
  rw [cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint,
    cantorSetHomeomorphNatToBool_cantorWordRightEndpoint] at hseq
  have hm := congrFun hseq (max w.length v.length)
  rw [PiNat.prependWord_apply_of_le (le_max_left _ _),
    PiNat.prependWord_apply_of_le (le_max_right _ _)] at hm
  exact Bool.false_ne_true hm

/-- The set `cantorLeftEndpoints` is countable. -/
theorem countable_cantorLeftEndpoints : cantorLeftEndpoints.Countable :=
  cantorLeftEndpoints_eq_range ▸ countable_range _

/-- The set `cantorRightEndpoints` is countable. -/
theorem countable_cantorRightEndpoints : cantorRightEndpoints.Countable :=
  cantorRightEndpoints_eq_range ▸ countable_range _

/-- For every binary word `w`, the right endpoint of the `w ++ [false]` cylinder is strictly less
than the left endpoint of the `w ++ [true]` cylinder. -/
theorem cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true (w : List Bool) :
    (cantorWordRightEndpoint (w ++ [false]) : ℝ) <
      (cantorWordLeftEndpoint (w ++ [true]) : ℝ) := by
  rw [coe_cantorWordRightEndpoint_append_false, coe_cantorWordLeftEndpoint_append_true]
  linarith [coe_cantorWordRightEndpoint_sub_leftEndpoint w,
    show (0 : ℝ) < ((3 : ℝ) ^ w.length)⁻¹ by positivity]

private lemma endpoints_mono_of_prefix {u v : List Bool} (h : u <+: v) :
    (cantorWordLeftEndpoint u : ℝ) ≤ (cantorWordLeftEndpoint v : ℝ) ∧
      (cantorWordRightEndpoint v : ℝ) ≤ (cantorWordRightEndpoint u : ℝ) :=
  have hsub : cantorWordCylinder v ⊆ cantorWordCylinder u := preimage_mono h.wordCylinder_subset
  ⟨(coe_mem_Icc_endpoints_of_mem_cantorWordCylinder
      (hsub (cantorWordLeftEndpoint_mem_cantorWordCylinder v))).1,
    (coe_mem_Icc_endpoints_of_mem_cantorWordCylinder
      (hsub (cantorWordRightEndpoint_mem_cantorWordCylinder v))).2⟩

private lemma rightEndpoint_lt_leftEndpoint_of_length_eq_of_ne {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    (cantorWordRightEndpoint u : ℝ) < (cantorWordLeftEndpoint v : ℝ) ∨
      (cantorWordRightEndpoint v : ℝ) < (cantorWordLeftEndpoint u : ℝ) := by
  induction u generalizing v with
  | nil => cases v with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      rcases eq_or_ne a b with rfl | hab
      · rcases ih (by simpa using hlen) (fun huv ↦ hne (congrArg (a :: ·) huv)) with hlt | hlt
        · left; rw [(coe_cantorWordEndpoints_cons a u).2, (coe_cantorWordEndpoints_cons a v).1]
          linarith
        · right; rw [(coe_cantorWordEndpoints_cons a v).2, (coe_cantorWordEndpoints_cons a u).1]
          linarith
      · have hgap := cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true []
        cases a <;> cases b
        · exact (hab rfl).elim
        · exact Or.inl (((endpoints_mono_of_prefix ⟨u, rfl⟩).2.trans_lt hgap).trans_le
            (endpoints_mono_of_prefix ⟨v, rfl⟩).1)
        · exact Or.inr (((endpoints_mono_of_prefix ⟨v, rfl⟩).2.trans_lt hgap).trans_le
            (endpoints_mono_of_prefix ⟨u, rfl⟩).1)
        · exact (hab rfl).elim

/-- The Euclidean image of `cantorWordCylinder w` equals the intersection of `cantorSet` with the
closed interval `[cantorWordLeftEndpoint w, cantorWordRightEndpoint w]`. -/
theorem image_coe_cantorWordCylinder_eq_inter_Icc (w : List Bool) :
    Subtype.val '' cantorWordCylinder w =
      cantorSet ∩ Icc (cantorWordLeftEndpoint w : ℝ) (cantorWordRightEndpoint w : ℝ) := by
  ext x
  simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff, mem_Icc]
  refine ⟨fun ⟨hx, ht⟩ ↦ ⟨hx, coe_mem_Icc_endpoints_of_mem_cantorWordCylinder ht⟩, ?_⟩
  rintro ⟨hx, hlo, hhi⟩
  refine ⟨hx, ?_⟩
  let t : cantorSet := ⟨x, hx⟩
  let u : List Bool := List.ofFn fun i : Fin w.length ↦ cantorSetHomeomorphNatToBool t i
  have ht_u : t ∈ cantorWordCylinder u := by
    rw [mem_cantorWordCylinder_iff, PiNat.mem_wordCylinder_iff]; intro i hi; simp [u]
  obtain ⟨hu_lo, hu_hi⟩ := coe_mem_Icc_endpoints_of_mem_cantorWordCylinder ht_u
  have hu_eq : u = w := by
    by_contra hne
    rcases rightEndpoint_lt_leftEndpoint_of_length_eq_of_ne List.length_ofFn hne with hlt | hlt <;>
      · change (cantorWordLeftEndpoint u : ℝ) ≤ x at hu_lo
        change x ≤ (cantorWordRightEndpoint u : ℝ) at hu_hi
        linarith
  exact hu_eq ▸ ht_u

/-- For every binary word `w`, the open middle-third gap between
`cantorWordRightEndpoint (w ++ [false])` and `cantorWordLeftEndpoint (w ++ [true])` is disjoint
from `cantorSet`. -/
theorem disjoint_Ioo_middle_third_cantorSet (w : List Bool) :
    Disjoint
      (Ioo (cantorWordRightEndpoint (w ++ [false]) : ℝ)
        (cantorWordLeftEndpoint (w ++ [true]) : ℝ))
      cantorSet := by
  rw [disjoint_left]
  intro x hx hcantor
  have ha : (cantorWordLeftEndpoint w : ℝ) ≤ x := by
    have := cantorWordLeftEndpoint_le_rightEndpoint (w ++ [false])
    rw [cantorWordLeftEndpoint_append_false] at this; exact this.trans hx.1.le
  have hb : x ≤ (cantorWordRightEndpoint w : ℝ) := by
    have := cantorWordLeftEndpoint_le_rightEndpoint (w ++ [true])
    rw [cantorWordRightEndpoint_append_true] at this; exact hx.2.le.trans this
  obtain ⟨t, ht, rfl⟩ : x ∈ Subtype.val '' cantorWordCylinder w := by
    rw [image_coe_cantorWordCylinder_eq_inter_Icc]; exact ⟨hcantor, ha, hb⟩
  rcases cantorWordCylinder_append_false_union_true w ▸ ht with htf | htt
  · exact lt_irrefl _ (hx.1.trans_le (coe_mem_Icc_endpoints_of_mem_cantorWordCylinder htf).2)
  · exact lt_irrefl _ ((coe_mem_Icc_endpoints_of_mem_cantorWordCylinder htt).1.trans_lt hx.2)

/-- Every left endpoint `x ∈ cantorLeftEndpoints` admits a nonempty open interval `(a, x)`
immediately to its left that is disjoint from `cantorSet`. -/
theorem exists_left_gap_of_mem_cantorLeftEndpoints {x : ℝ} (hx : x ∈ cantorLeftEndpoints) :
    ∃ a < x, Disjoint (Ioo a x) cantorSet := by
  simp only [cantorLeftEndpoints_eq_range, mem_range] at hx
  obtain ⟨w, rfl⟩ := hx
  induction w using List.reverseRecOn with
  | nil =>
    rw [coe_cantorWordEndpoints_nil.1]
    exact ⟨-1, by norm_num, disjoint_left.mpr fun y hy hc ↦
      by linarith [(cantorSet_subset_unitInterval hc).1, hy.2]⟩
  | append_singleton u b ih =>
    cases b
    · rwa [cantorWordLeftEndpoint_append_false]
    · exact ⟨_, cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true u,
        disjoint_Ioo_middle_third_cantorSet u⟩

/-- Every right endpoint `x ∈ cantorRightEndpoints` admits a nonempty open interval `(x, b)`
immediately to its right that is disjoint from `cantorSet`. -/
theorem exists_right_gap_of_mem_cantorRightEndpoints {x : ℝ} (hx : x ∈ cantorRightEndpoints) :
    ∃ b > x, Disjoint (Ioo x b) cantorSet := by
  simp only [cantorRightEndpoints_eq_range, mem_range] at hx
  obtain ⟨w, rfl⟩ := hx
  induction w using List.reverseRecOn with
  | nil =>
    rw [coe_cantorWordEndpoints_nil.2]
    exact ⟨2, by norm_num, disjoint_left.mpr fun y hy hc ↦
      by linarith [(cantorSet_subset_unitInterval hc).2, hy.1]⟩
  | append_singleton u b ih =>
    cases b
    · exact ⟨_, cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true u,
        disjoint_Ioo_middle_third_cantorSet u⟩
    · rwa [cantorWordRightEndpoint_append_true]

private lemma cantorWordRightEndpoint_append_replicate_true (w : List Bool) (k : ℕ) :
    cantorWordRightEndpoint (w ++ List.replicate k true) = cantorWordRightEndpoint w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, cantorWordRightEndpoint_append_true, ih]

private lemma coe_cantorWordRightEndpoint_append_replicate_true_false (w : List Bool) (k : ℕ) :
    (cantorWordRightEndpoint (w ++ List.replicate k true ++ [false]) : ℝ) =
      (cantorWordRightEndpoint w : ℝ) - 2 * ((3 : ℝ) ^ (w.length + k + 1))⁻¹ := by
  set u := w ++ List.replicate k true
  have hu_len : u.length = w.length + k := by simp [u]
  have hu_right : (cantorWordRightEndpoint u : ℝ) = (cantorWordRightEndpoint w : ℝ) :=
    congrArg Subtype.val (cantorWordRightEndpoint_append_replicate_true w k)
  have hsub := coe_cantorWordRightEndpoint_sub_leftEndpoint u
  rw [coe_cantorWordRightEndpoint_append_false u]
  rw [hu_right] at hsub ⊢
  rw [hu_len] at hsub
  have hpow : ((3 : ℝ) ^ (w.length + k))⁻¹ = 3 * ((3 : ℝ) ^ (w.length + k + 1))⁻¹ := by
    rw [pow_succ, mul_inv]; ring
  linarith

/-- For every word `w` and `k : ℕ`, the right endpoint of `w ++ List.replicate k true ++ [false]`
lies strictly below `cantorWordRightEndpoint w`. -/
theorem cantorWordRightEndpoint_append_replicate_true_false_lt (w : List Bool) (k : ℕ) :
    (cantorWordRightEndpoint (w ++ List.replicate k true ++ [false]) : ℝ) <
      (cantorWordRightEndpoint w : ℝ) := by
  rw [coe_cantorWordRightEndpoint_append_replicate_true_false]
  linarith [show (0 : ℝ) < 2 * ((3 : ℝ) ^ (w.length + k + 1))⁻¹ by positivity]

/-- For every word `w`, `k ↦ (cantorWordRightEndpoint (w ++ 1^k ++ [false]) : ℝ)` is strictly
increasing. -/
theorem strictMono_cantorWordRightEndpoint_append_replicate_true_false (w : List Bool) :
    StrictMono
      (fun k : ℕ ↦ (cantorWordRightEndpoint (w ++ List.replicate k true ++ [false]) : ℝ)) := by
  intro k₁ k₂ hlt
  dsimp only
  rw [coe_cantorWordRightEndpoint_append_replicate_true_false,
    coe_cantorWordRightEndpoint_append_replicate_true_false]
  have hpow : (3 : ℝ) ^ (w.length + k₁ + 1) < (3 : ℝ) ^ (w.length + k₂ + 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith [inv_strictAnti₀ (by positivity) hpow]

/-- For every word `w`, `k ↦ (cantorWordRightEndpoint (w ++ 1^k ++ [false]) : ℝ)` converges to
`(cantorWordRightEndpoint w : ℝ)` as `k → ∞`. -/
theorem tendsto_cantorWordRightEndpoint_append_replicate_true_false (w : List Bool) :
    Tendsto
      (fun k : ℕ ↦ (cantorWordRightEndpoint (w ++ List.replicate k true ++ [false]) : ℝ))
      atTop (𝓝 (cantorWordRightEndpoint w : ℝ)) := by
  have hfn : (fun k : ℕ ↦ (cantorWordRightEndpoint (w ++ List.replicate k true ++ [false]) : ℝ)) =
      fun k : ℕ ↦ (cantorWordRightEndpoint w : ℝ) -
        (2 * ((3 : ℝ) ^ (w.length + 1))⁻¹) * (3⁻¹ : ℝ) ^ k := by
    ext k
    rw [coe_cantorWordRightEndpoint_append_replicate_true_false,
      show w.length + k + 1 = (w.length + 1) + k by omega, pow_add, mul_inv, inv_pow]
    ring
  rw [hfn]
  simpa using tendsto_const_nhds.sub
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(3⁻¹ : ℝ)| < 1)).const_mul
      (2 * ((3 : ℝ) ^ (w.length + 1))⁻¹))

end CantorIntervals

/-! ### Homeomorphisms with `ℚ` and `{x : ℝ // Irrational x}`, density, and non-`Gδ` -/

section EndpointHomeomorphsAndCategory

private def restrictHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} {t : Set Y} (h : ∀ x, x ∈ s ↔ e x ∈ t) : ↥s ≃ₜ ↥t where
  toFun x := ⟨e x.1, (h x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (h (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def subtypeCantorHomeomorph {s : Set ℝ} (hs : s ⊆ cantorSet) :
    ↥s ≃ₜ ↥(Subtype.val ⁻¹' s : Set cantorSet) where
  toFun x := ⟨⟨x.1, hs x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private lemma exists_prependWord_const_iff (b : Bool) (x : ℕ → Bool) :
    (∃ w : List Bool, x = PiNat.prependWord w (fun _ ↦ b)) ↔ ∃ N : ℕ, ∀ k ≥ N, x k = b := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.length, fun k hk ↦ by rw [hw, PiNat.prependWord_apply_of_le hk]⟩, ?_⟩
  rintro ⟨N, hN⟩
  refine ⟨List.ofFn fun i : Fin N ↦ x i, funext fun k ↦ ?_⟩
  rcases lt_or_ge k N with hk | hk
  · rw [PiNat.prependWord_apply_of_lt (by simpa using hk)]; simp
  · rw [PiNat.prependWord_apply_of_le (by simpa using hk), hN k hk]

private lemma mem_preimage_cantorLeftEndpoints_iff {t : cantorSet} :
    t ∈ (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet) ↔
      ∃ N : ℕ, ∀ k ≥ N, cantorSetHomeomorphNatToBool t k = false := by
  rw [mem_preimage, cantorLeftEndpoints_eq_range, ← exists_prependWord_const_iff false]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, by
      rw [show t = cantorWordLeftEndpoint w from Subtype.ext hw.symm,
        cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val (cantorSetHomeomorphNatToBool.injective
      (cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint w ▸ hw.symm))⟩⟩

private lemma mem_preimage_cantorRightEndpoints_iff {t : cantorSet} :
    t ∈ (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet) ↔
      ∃ N : ℕ, ∀ k ≥ N, cantorSetHomeomorphNatToBool t k = true := by
  rw [mem_preimage, cantorRightEndpoints_eq_range, ← exists_prependWord_const_iff true]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, by
      rw [show t = cantorWordRightEndpoint w from Subtype.ext hw.symm,
        cantorSetHomeomorphNatToBool_cantorWordRightEndpoint]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val (cantorSetHomeomorphNatToBool.injective
      (cantorSetHomeomorphNatToBool_cantorWordRightEndpoint w ▸ hw.symm))⟩⟩

private def negSeqHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := !x n
  invFun x n := !x n
  left_inv x := by ext n; simp
  right_inv x := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)
  continuous_invFun :=
    continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

private noncomputable def cantorFlipHomeomorph : cantorSet ≃ₜ cantorSet :=
  (cantorSetHomeomorphNatToBool.trans negSeqHomeomorph).trans cantorSetHomeomorphNatToBool.symm

private lemma cantorFlipHomeomorph_mem_left_iff {t : cantorSet} :
    cantorFlipHomeomorph t ∈ (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet) ↔
      t ∈ (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet) := by
  rw [mem_preimage_cantorLeftEndpoints_iff, mem_preimage_cantorRightEndpoints_iff]
  unfold cantorFlipHomeomorph
  simp [negSeqHomeomorph]

private def pairBoolEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun p := match p with
    | (false, true) => 0 | (false, false) => 1 | (true, false) => 2 | (true, true) => 3
  invFun i := match i with
    | 0 => (false, true) | 1 => (false, false) | 2 => (true, false) | 3 => (true, true)
  left_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma pairBoolEquivFin4_eq_one_iff {p : Bool × Bool} :
    pairBoolEquivFin4 p = 1 ↔ p = (false, false) := by rcases p with ⟨_ | _, _ | _⟩ <;> decide

private def pairSeqHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Fin 4) where
  toFun x n := pairBoolEquivFin4 (x (2 * n), x (2 * n + 1))
  invFun f m :=
    if m % 2 = 0 then (pairBoolEquivFin4.symm (f (m / 2))).1
    else (pairBoolEquivFin4.symm (f (m / 2))).2
  left_inv x := by
    ext m; dsimp only; rw [pairBoolEquivFin4.symm_apply_apply]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [ite_eq_left hm]; exact congrArg x (by omega)
    · rw [ite_eq_right (by omega : ¬ m % 2 = 0)]; exact congrArg x (by omega)
  right_inv f := funext fun n ↦ by
    simp only [show (2 * n) % 2 = 0 by omega, ite_true, show (2 * n) / 2 = n by omega,
      show ¬ (2 * n + 1) % 2 = 0 by omega, ite_false, show (2 * n + 1) / 2 = n by omega,
      Prod.mk.eta, pairBoolEquivFin4.apply_symm_apply]
  continuous_toFun := continuous_pi fun n ↦ continuous_of_discreteTopology.comp
    ((continuous_apply (2 * n)).prodMk (continuous_apply (2 * n + 1)))
  continuous_invFun := continuous_pi fun m ↦
    (continuous_of_discreteTopology (f := fun b : Fin 4 ↦
      if m % 2 = 0 then (pairBoolEquivFin4.symm b).1
      else (pairBoolEquivFin4.symm b).2)).comp (continuous_apply (m / 2))

private def LexFin4Seq := {f : ℕ → Fin 4 // ∃ M : ℕ, ∀ n ≥ M, f n = 1}

private noncomputable instance instLinearOrderLexFin4Seq : LinearOrder LexFin4Seq :=
  LinearOrder.lift' (fun a : LexFin4Seq ↦ toLex a.1) fun _ _ h ↦
    Subtype.ext (toLex.injective h)

private noncomputable instance instTopologicalSpaceLexFin4Seq : TopologicalSpace LexFin4Seq :=
  Preorder.topology LexFin4Seq

private instance instOrderTopologyLexFin4Seq : OrderTopology LexFin4Seq := ⟨rfl⟩
private instance instNonemptyLexFin4Seq : Nonempty LexFin4Seq := ⟨⟨fun _ ↦ 1, 0, fun _ _ ↦ rfl⟩⟩

private instance instCountableLexFin4Seq : Countable LexFin4Seq := by
  classical
  let encode : LexFin4Seq → List (Fin 4) :=
    fun a ↦ List.ofFn fun i : Fin (Nat.find a.2) ↦ a.1 i
  refine Injective.countable (f := encode) fun a b hab ↦ Subtype.ext (funext fun n ↦ ?_)
  have hM : Nat.find a.2 = Nat.find b.2 := by
    simpa [encode] using congrArg List.length hab
  rcases lt_or_ge n (Nat.find a.2) with hn | hn
  · have hget := congrArg (fun l : List (Fin 4) ↦ l[n]?) hab
    simpa only [encode, List.getElem?_ofFn, hn, hM ▸ hn, dite_true, Option.some.injEq] using hget
  · rw [Nat.find_spec a.2 n hn, Nat.find_spec b.2 n (hM ▸ hn)]

private lemma lexFin4Seq_lt_iff {a b : LexFin4Seq} :
    a < b ↔ ∃ k, (∀ j < k, a.1 j = b.1 j) ∧ a.1 k < b.1 k := Iff.rfl

private instance instNoMinOrderLexFin4Seq : NoMinOrder LexFin4Seq where
  exists_lt a := by
    obtain ⟨M, hM⟩ := a.2
    refine ⟨⟨update a.1 M 0, M + 1, fun n hn ↦ ?_⟩, ?_⟩
    · rw [update_of_ne (by omega)]; exact hM n (by omega)
    · change toLex (update a.1 M 0) < toLex a.1
      rw [Pi.toLex_update_lt_self_iff, hM M le_rfl]; decide

private instance instNoMaxOrderLexFin4Seq : NoMaxOrder LexFin4Seq where
  exists_gt a := by
    obtain ⟨M, hM⟩ := a.2
    refine ⟨⟨update a.1 M 2, M + 1, fun n hn ↦ ?_⟩, ?_⟩
    · rw [update_of_ne (by omega)]; exact hM n (by omega)
    · change toLex a.1 < toLex (update a.1 M 2)
      rw [Pi.lt_toLex_update_self_iff, hM M le_rfl]; decide

private instance instDenselyOrderedLexFin4Seq : DenselyOrdered LexFin4Seq where
  dense a b hab := by
    obtain ⟨k, hjk, hkab⟩ := lexFin4Seq_lt_iff.mp hab
    obtain ⟨M₁, hM₁⟩ := a.2
    set M := max (k + 1) M₁
    have hkM : k < M := Nat.lt_of_succ_le (le_max_left _ _)
    have hM₁_le : M₁ ≤ M := le_max_right _ _
    refine ⟨⟨update a.1 M 2, M + 1, fun n hn ↦ ?_⟩, ?_, lexFin4Seq_lt_iff.mpr ⟨k, ?_, ?_⟩⟩
    · rw [update_of_ne (by omega)]; exact hM₁ n (by omega)
    · change toLex a.1 < toLex (update a.1 M 2)
      rw [Pi.lt_toLex_update_self_iff, hM₁ M hM₁_le]; decide
    · intro j hj; dsimp only; rw [update_of_ne (hj.trans hkM).ne]; exact hjk j hj
    · dsimp only; rw [update_of_ne hkM.ne]; exact hkab

private lemma isOpen_lexRay (a : ℕ → Fin 4) (S : ℕ → Set (Fin 4)) :
    IsOpen {x : ↥{f : ℕ → Fin 4 | ∃ M : ℕ, ∀ n ≥ M, f n = 1} |
      ∃ k : ℕ, (∀ j < k, x.1 j = a j) ∧ x.1 k ∈ S k} := by
  have heq : {x : ↥{f : ℕ → Fin 4 | ∃ M : ℕ, ∀ n ≥ M, f n = 1} |
      ∃ k : ℕ, (∀ j < k, x.1 j = a j) ∧ x.1 k ∈ S k} =
      ⋃ k : ℕ, (⋂ j ∈ Finset.range k, {x | x.1 j = a j}) ∩ {x | x.1 k ∈ S k} := by
    ext x; simp [Finset.mem_range]
  rw [heq]
  exact isOpen_iUnion fun k ↦ (isOpen_biInter_finset fun j _ ↦
    (isOpen_discrete {a j}).preimage ((continuous_apply j).comp continuous_subtype_val)).inter
    ((isOpen_discrete (S k)).preimage ((continuous_apply k).comp continuous_subtype_val))

private noncomputable def fin4EventuallyOneHomeomorphLex :
    ↥{f : ℕ → Fin 4 | ∃ M : ℕ, ∀ n ≥ M, f n = 1} ≃ₜ LexFin4Seq where
  toFun x := ⟨x.1, x.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ↦ by
    rintro ⟨a, rfl | rfl⟩
    · convert isOpen_lexRay a.1 fun k ↦ Ioi (a.1 k) using 1
      ext x
      exact lexFin4Seq_lt_iff.trans (exists_congr fun k ↦ and_congr_left fun _ ↦
        forall_congr' fun j ↦ imp_congr_right fun _ ↦ eq_comm)
    · convert isOpen_lexRay a.1 fun k ↦ Iio (a.1 k) using 1
      ext x
      exact lexFin4Seq_lt_iff
  continuous_invFun := by
    classical
    refine Continuous.subtype_mk (continuous_pi fun i ↦ IsLocallyConstant.continuous ?_) _
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    obtain ⟨M₁, hM₁⟩ := a.2
    set M := max (i + 1) M₁
    have hiM : i < M := Nat.lt_of_succ_le (le_max_left _ _)
    have hM₁_le : M₁ ≤ M := le_max_right _ _
    have hM_val : a.1 M = 1 := hM₁ M hM₁_le
    let lo : LexFin4Seq := ⟨update a.1 M 0, M + 1, fun n hn ↦ by
      rw [update_of_ne (by omega)]; exact hM₁ n (by omega)⟩
    let hi : LexFin4Seq := ⟨update a.1 M 2, M + 1, fun n hn ↦ by
      rw [update_of_ne (by omega)]; exact hM₁ n (by omega)⟩
    have hlo : lo < a := by
      change toLex (update a.1 M 0) < toLex a.1
      rw [Pi.toLex_update_lt_self_iff, hM_val]; decide
    have hhi : a < hi := by
      change toLex a.1 < toLex (update a.1 M 2)
      rw [Pi.lt_toLex_update_self_iff, hM_val]; decide
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with b ⟨hblo, hbhi⟩
    suffices hall : ∀ j < M, b.1 j = a.1 j from hall i hiM
    by_contra hnot
    push Not at hnot
    let j₀ := Nat.find hnot
    obtain ⟨hj₀M, hj₀_ne⟩ := Nat.find_spec hnot
    have hj₀_eq : ∀ r < j₀, b.1 r = a.1 r := fun r hr ↦ by
      have := Nat.find_min hnot hr; push Not at this; exact this (hr.trans hj₀M)
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact lt_asymm hblo (lexFin4Seq_lt_iff.mpr ⟨j₀, fun r hr ↦ (hj₀_eq r hr).trans
        (update_of_ne (hr.trans hj₀M).ne _ _).symm, by dsimp [lo]; rwa [update_of_ne hj₀M.ne]⟩)
    · exact lt_asymm hbhi (lexFin4Seq_lt_iff.mpr ⟨j₀, fun r hr ↦
        (update_of_ne (hr.trans hj₀M).ne _ _).trans (hj₀_eq r hr).symm,
        by dsimp [hi]; rwa [update_of_ne hj₀M.ne]⟩)

/-- The subspace `↥cantorLeftEndpoints` ($B_1$) of left Cantor-interval endpoints is homeomorphic
to the rational numbers `ℚ`. -/
theorem nonempty_homeomorph_cantorLeftEndpoints_rat : Nonempty (↥cantorLeftEndpoints ≃ₜ ℚ) := by
  obtain ⟨iso⟩ := Order.iso_of_countable_dense (α := LexFin4Seq) (β := ℚ)
  let e₁ := restrictHomeomorph cantorSetHomeomorphNatToBool
    (s := (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet))
    (t := {x : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, x k = false})
    fun _ ↦ mem_preimage_cantorLeftEndpoints_iff
  let e₂ := restrictHomeomorph pairSeqHomeomorph
    (s := {x : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, x k = false})
    (t := {f : ℕ → Fin 4 | ∃ M : ℕ, ∀ n ≥ M, f n = 1}) fun x ↦ by
      simp only [mem_ofPred_eq]
      refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨2 * M, fun k hk ↦ ?_⟩⟩
      · exact pairBoolEquivFin4_eq_one_iff.mpr
          (Prod.ext (hN (2 * n) (by omega)) (hN (2 * n + 1) (by omega)))
      · have hp : (x (2 * (k / 2)), x (2 * (k / 2) + 1)) = (false, false) :=
          pairBoolEquivFin4_eq_one_iff.mp (hM (k / 2) (by omega))
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have := congrArg Prod.fst hp; simpa [show 2 * (k / 2) = k by omega] using this
        · have := congrArg Prod.snd hp; simpa [show 2 * (k / 2) + 1 = k by omega] using this
  exact ⟨(((subtypeCantorHomeomorph cantorLeftEndpoints_subset_cantorSet).trans e₁).trans e₂).trans
    (fin4EventuallyOneHomeomorphLex.trans iso.toHomeomorph)⟩

/-- The subspace `↥cantorRightEndpoints` ($B_2$) of right Cantor-interval endpoints is
homeomorphic to the rational numbers `ℚ`. -/
theorem nonempty_homeomorph_cantorRightEndpoints_rat : Nonempty (↥cantorRightEndpoints ≃ₜ ℚ) := by
  obtain ⟨eRat⟩ := nonempty_homeomorph_cantorLeftEndpoints_rat
  let eFlip := restrictHomeomorph cantorFlipHomeomorph
    (s := (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet))
    (t := (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet))
    fun _ ↦ cantorFlipHomeomorph_mem_left_iff.symm
  exact ⟨(((subtypeCantorHomeomorph cantorRightEndpoints_subset_cantorSet).trans eFlip).trans
    (subtypeCantorHomeomorph cantorLeftEndpoints_subset_cantorSet).symm).trans eRat⟩

/-- The set `cantorLeftEndpoints` is infinite. -/
theorem cantorLeftEndpoints_infinite : cantorLeftEndpoints.Infinite := by
  obtain ⟨e⟩ := nonempty_homeomorph_cantorLeftEndpoints_rat
  have hinf : Infinite ↥cantorLeftEndpoints := Infinite.of_injective e.symm e.symm.injective
  exact infinite_coe_iff.mp hinf

/-- The set `cantorRightEndpoints` is infinite. -/
theorem cantorRightEndpoints_infinite : cantorRightEndpoints.Infinite := by
  obtain ⟨e⟩ := nonempty_homeomorph_cantorRightEndpoints_rat
  have hinf : Infinite ↥cantorRightEndpoints := Infinite.of_injective e.symm e.symm.injective
  exact infinite_coe_iff.mp hinf

section RunLengthEncoding

private def truePos (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | k + 1 => truePos a k + a (k + 1) + 1

private lemma strictMono_truePos (a : ℕ → ℕ) : StrictMono (truePos a) :=
  strictMono_nat_of_lt_succ fun k ↦ by simp [truePos]

private lemma truePos_eq_of_eq_upto {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i ≤ k, a i = b i) :
    truePos a k = truePos b k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => simp [truePos, ih fun i hi ↦ h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl]

private noncomputable def rleEncode (a : ℕ → ℕ) (n : ℕ) : Bool := by
  classical exact decide (∃ k ≤ n, truePos a k = n)

private lemma rleEncode_eq_true_iff {a : ℕ → ℕ} {n : ℕ} :
    rleEncode a n = true ↔ ∃ k : ℕ, truePos a k = n := by
  unfold rleEncode
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ (strictMono_truePos a).id_le k, hk⟩⟩

private lemma rleEncode_infinitely_often (a : ℕ → ℕ) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ rleEncode a n = true :=
  fun N ↦ ⟨truePos a N, (strictMono_truePos a).id_le N, rleEncode_eq_true_iff.mpr ⟨N, rfl⟩⟩

private noncomputable def nthTrue
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) : ℕ → ℕ
  | 0 => by classical exact Nat.find (x.2 0)
  | k + 1 => by classical exact Nat.find (x.2 (nthTrue x k + 1))

private lemma nthTrue_zero_spec
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) :
    x.1 (nthTrue x 0) = true ∧ ∀ m < nthTrue x 0, x.1 m = false := by
  classical
  refine ⟨(Nat.find_spec (x.2 0)).2, fun m hm ↦ ?_⟩
  cases hxm : x.1 m with
  | false => rfl
  | true => exact (Nat.find_min (x.2 0) hm ⟨Nat.zero_le m, hxm⟩).elim

private lemma nthTrue_succ_spec
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) (k : ℕ) :
    nthTrue x k + 1 ≤ nthTrue x (k + 1) ∧
      x.1 (nthTrue x (k + 1)) = true ∧
      ∀ m, nthTrue x k < m → m < nthTrue x (k + 1) → x.1 m = false := by
  classical
  change nthTrue x k + 1 ≤ Nat.find (x.2 (nthTrue x k + 1)) ∧
    x.1 (Nat.find (x.2 (nthTrue x k + 1))) = true ∧
    ∀ m, nthTrue x k < m → m < Nat.find (x.2 (nthTrue x k + 1)) → x.1 m = false
  obtain ⟨hle, htrue⟩ := Nat.find_spec (x.2 (nthTrue x k + 1))
  refine ⟨hle, htrue, fun m hlo hhi ↦ ?_⟩
  cases hxm : x.1 m with
  | false => rfl
  | true => exact (Nat.find_min (x.2 (nthTrue x k + 1)) hhi ⟨by omega, hxm⟩).elim

private lemma strictMono_nthTrue
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) : StrictMono (nthTrue x) :=
  strictMono_nat_of_lt_succ fun k ↦ (nthTrue_succ_spec x k).1

private noncomputable def rleDecode
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) : ℕ → ℕ
  | 0 => nthTrue x 0
  | k + 1 => nthTrue x (k + 1) - nthTrue x k - 1

private lemma truePos_rleDecode
    (x : ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) (k : ℕ) :
    truePos (rleDecode x) k = nthTrue x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle := (nthTrue_succ_spec x k).1
    simp only [truePos, rleDecode, ih]; omega

private lemma nthTrue_rleEncode (a : ℕ → ℕ) (k : ℕ) :
    nthTrue ⟨rleEncode a, rleEncode_infinitely_often a⟩ k = truePos a k := by
  classical
  induction k with
  | zero =>
    change Nat.find (rleEncode_infinitely_often a 0) = truePos a 0; rw [Nat.find_eq_iff]
    refine ⟨⟨Nat.zero_le _, rleEncode_eq_true_iff.mpr ⟨0, rfl⟩⟩, fun m hm ⟨_, hmt⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := rleEncode_eq_true_iff.mp hmt
    exact lt_irrefl _ (hm.trans_le ((strictMono_truePos a).monotone (Nat.zero_le j)))
  | succ k ih =>
    change Nat.find (rleEncode_infinitely_often a (nthTrue _ k + 1)) = truePos a (k + 1)
    rw [Nat.find_eq_iff]
    refine ⟨⟨ih ▸ strictMono_truePos a (Nat.lt_succ_self k),
      rleEncode_eq_true_iff.mpr ⟨k + 1, rfl⟩⟩, fun m hm ⟨hlo, hmt⟩ ↦ ?_⟩
    rw [ih] at hlo; obtain ⟨j, rfl⟩ := rleEncode_eq_true_iff.mp hmt
    rcases le_or_gt j k with hjk | hjk
    · linarith [(strictMono_truePos a).monotone hjk]
    · linarith [(strictMono_truePos a).monotone (Nat.succ_le_of_lt hjk)]

private lemma nthTrue_eq_of_eq_upto
    {x y : ↥{z : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ z n = true}} {k : ℕ}
    (h : ∀ m ≤ nthTrue x k, y.1 m = x.1 m) : nthTrue y k = nthTrue x k := by
  classical
  induction k with
  | zero =>
    obtain ⟨htrue, hfalse⟩ := nthTrue_zero_spec x
    change Nat.find (y.2 0) = nthTrue x 0; rw [Nat.find_eq_iff]
    refine ⟨⟨Nat.zero_le _, (h _ le_rfl).trans htrue⟩, fun m hm ⟨_, hym⟩ ↦ ?_⟩
    rw [h m hm.le, hfalse m hm] at hym; exact Bool.noConfusion hym
  | succ k ih =>
    obtain ⟨hle, htrue, hfalse⟩ := nthTrue_succ_spec x k
    change Nat.find (y.2 (nthTrue y k + 1)) = nthTrue x (k + 1)
    rw [Nat.find_eq_iff, ih fun m hm ↦ h m (hm.trans (by omega))]
    refine ⟨⟨hle, (h _ le_rfl).trans htrue⟩, fun m hm ⟨hlo, hym⟩ ↦ ?_⟩
    rw [h m hm.le, hfalse m (by omega) hm] at hym; exact Bool.noConfusion hym

private noncomputable def natNatHomeomorphInfinitelyManyTrue :
    (ℕ → ℕ) ≃ₜ ↥{y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true} where
  toFun a := ⟨rleEncode a, rleEncode_infinitely_often a⟩
  invFun := rleDecode
  left_inv a := by
    ext (_ | k) <;> simp only [rleDecode, nthTrue_rleEncode, truePos]; omega
  right_inv x := by
    classical
    apply Subtype.ext; ext n; dsimp only
    cases hxn : x.1 n
    · rw [Bool.eq_false_iff]; intro htrue
      obtain ⟨k, hk⟩ := rleEncode_eq_true_iff.mp htrue
      rw [truePos_rleDecode] at hk; rw [← hk] at hxn
      rcases k with _ | k
      · exact Bool.noConfusion (hxn.symm.trans (nthTrue_zero_spec x).1)
      · exact Bool.noConfusion (hxn.symm.trans (nthTrue_succ_spec x k).2.1)
    · refine rleEncode_eq_true_iff.mpr ?_
      have hex : ∃ k : ℕ, n ≤ nthTrue x k := ⟨n, (strictMono_nthTrue x).id_le n⟩
      let k₀ := Nat.find hex
      have hk₀ : n ≤ nthTrue x k₀ := Nat.find_spec hex
      refine ⟨k₀, (truePos_rleDecode x k₀).trans ?_⟩
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hk0
      · rw [hk0] at hk₀ ⊢
        exact (hk₀.eq_or_lt.resolve_right fun hlt ↦
          Bool.noConfusion (hxn.symm.trans ((nthTrue_zero_spec x).2 n hlt))).symm
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        have hj_lt : j < Nat.find hex := by change j < k₀; omega
        have hgt : nthTrue x j < n := not_le.mp (Nat.find_min hex hj_lt)
        rw [hj] at hk₀ ⊢
        exact (hk₀.eq_or_lt.resolve_right fun hlt ↦
          Bool.noConfusion (hxn.symm.trans ((nthTrue_succ_spec x j).2.2 n hgt hlt))).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ IsLocallyConstant.continuous ?_) _
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(PiNat.isOpen_cylinder _ a (n + 1)).mem_nhds
      (PiNat.self_mem_cylinder a (n + 1))] with b hb
    have hba : ∀ i ≤ n, b i = a i := fun i hi ↦
      PiNat.mem_cylinder_iff.mp hb i (Nat.lt_succ_of_le hi)
    unfold rleEncode
    congr 1
    exact propext (exists_congr fun k ↦ and_congr_right fun hk ↦
      by rw [truePos_eq_of_eq_upto fun i hi ↦ hba i (hi.trans hk)])
  continuous_invFun := by
    have hcont_nth : ∀ k : ℕ, Continuous (fun x ↦ nthTrue x k) := fun k ↦
      IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ by
        filter_upwards [((PiNat.isOpen_cylinder _ x.1 (nthTrue x k + 1)).preimage
          continuous_subtype_val).mem_nhds (PiNat.self_mem_cylinder x.1 _)] with y hy
        exact nthTrue_eq_of_eq_upto fun m hm ↦ PiNat.mem_cylinder_iff.mp hy m (by omega))
    exact continuous_pi fun
      | 0 => hcont_nth 0
      | k + 1 => (continuous_of_discreteTopology (f := fun p : ℕ × ℕ ↦ p.1 - p.2 - 1)).comp
          ((hcont_nth (k + 1)).prodMk (hcont_nth k))

end RunLengthEncoding

/-- The complement `↥(cantorSet \ cantorLeftEndpoints)` ($\mathbb{C} \setminus B_1$) is
homeomorphic to the space `{x : ℝ // Irrational x}` of irrational real numbers. -/
theorem nonempty_homeomorph_cantorSet_diff_leftEndpoints_irrational :
    Nonempty (↥(cantorSet \ cantorLeftEndpoints) ≃ₜ {x : ℝ // Irrational x}) := by
  obtain ⟨eIrr⟩ := nonempty_homeomorph_nat_nat_irrational
  let e₁ := restrictHomeomorph cantorSetHomeomorphNatToBool
    (s := (Subtype.val ⁻¹' (cantorSet \ cantorLeftEndpoints) : Set cantorSet))
    (t := {y : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ n ∧ y n = true}) fun t ↦ by
      change (t.1 ∈ cantorSet ∧ t ∉ (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet)) ↔ _
      simp only [t.2, true_and, mem_preimage_cantorLeftEndpoints_iff]
      push Not; simp
  exact ⟨(((subtypeCantorHomeomorph sdiff_subset).trans e₁).trans
    natNatHomeomorphInfinitelyManyTrue.symm).trans eIrr⟩

/-- The complement `↥(cantorSet \ cantorRightEndpoints)` ($\mathbb{C} \setminus B_2$) is
homeomorphic to the space `{x : ℝ // Irrational x}` of irrational real numbers. -/
theorem nonempty_homeomorph_cantorSet_diff_rightEndpoints_irrational :
    Nonempty (↥(cantorSet \ cantorRightEndpoints) ≃ₜ {x : ℝ // Irrational x}) := by
  obtain ⟨eLeft⟩ := nonempty_homeomorph_cantorSet_diff_leftEndpoints_irrational
  let eFlip := restrictHomeomorph cantorFlipHomeomorph
    (s := (Subtype.val ⁻¹' (cantorSet \ cantorRightEndpoints) : Set cantorSet))
    (t := (Subtype.val ⁻¹' (cantorSet \ cantorLeftEndpoints) : Set cantorSet)) fun t ↦ by
      change (t.1 ∈ cantorSet ∧ t ∉ (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet)) ↔
        ((cantorFlipHomeomorph t).1 ∈ cantorSet ∧
          cantorFlipHomeomorph t ∉ (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet))
      simp only [t.2, (cantorFlipHomeomorph t).2, true_and, cantorFlipHomeomorph_mem_left_iff]
  exact ⟨(((subtypeCantorHomeomorph sdiff_subset).trans eFlip).trans
    (subtypeCantorHomeomorph sdiff_subset).symm).trans eLeft⟩

/-- The ternary Cantor set `cantorSet` is nowhere dense in `ℝ`. -/
theorem isNowhereDense_cantorSet : IsNowhereDense cantorSet := by
  rw [isClosed_cantorSet.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3⁻¹ : ℝ) < 1)
  let t : cantorSet := ⟨x, interior_subset hx⟩
  let w : List Bool := List.ofFn fun i : Fin n ↦ cantorSetHomeomorphNatToBool t i
  have ht_w : t ∈ cantorWordCylinder w := by
    rw [mem_cantorWordCylinder_iff, PiNat.mem_wordCylinder_iff]; intro i hi; simp [w]
  obtain ⟨hlo, hhi⟩ := coe_mem_Icc_endpoints_of_mem_cantorWordCylinder ht_w
  change (cantorWordLeftEndpoint w : ℝ) ≤ x at hlo
  change x ≤ (cantorWordRightEndpoint w : ℝ) at hhi
  have hspan := coe_cantorWordRightEndpoint_sub_leftEndpoint w
  rw [List.length_ofFn, ← inv_pow] at hspan
  set m : ℝ :=
    ((cantorWordRightEndpoint (w ++ [false]) : ℝ) + (cantorWordLeftEndpoint (w ++ [true]) : ℝ)) / 2
    with hm_def
  have hgap := cantorWordRightEndpoint_append_false_lt_leftEndpoint_append_true w
  have hm_gap : m ∈ Ioo (cantorWordRightEndpoint (w ++ [false]) : ℝ)
      (cantorWordLeftEndpoint (w ++ [true]) : ℝ) := ⟨by linarith [hm_def], by linarith [hm_def]⟩
  have hm_lo : (cantorWordLeftEndpoint w : ℝ) ≤ m := by
    have := cantorWordLeftEndpoint_le_rightEndpoint (w ++ [false])
    rw [cantorWordLeftEndpoint_append_false] at this; linarith [hm_gap.1]
  have hm_hi : m ≤ (cantorWordRightEndpoint w : ℝ) := by
    have := cantorWordLeftEndpoint_le_rightEndpoint (w ++ [true])
    rw [cantorWordRightEndpoint_append_true] at this; linarith [hm_gap.2]
  exact (disjoint_Ioo_middle_third_cantorSet w).notMem_of_mem_left hm_gap
    (hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)))

/-- The set `cantorLeftEndpoints` ($B_1$) is nowhere dense in `ℝ`. -/
theorem isNowhereDense_cantorLeftEndpoints : IsNowhereDense cantorLeftEndpoints :=
  isNowhereDense_cantorSet.mono cantorLeftEndpoints_subset_cantorSet

/-- The set `cantorRightEndpoints` ($B_2$) is nowhere dense in `ℝ`. -/
theorem isNowhereDense_cantorRightEndpoints : IsNowhereDense cantorRightEndpoints :=
  isNowhereDense_cantorSet.mono cantorRightEndpoints_subset_cantorSet

/-- The preimage of `cantorLeftEndpoints` in `cantorSet` is dense in `cantorSet`. -/
theorem dense_preimage_cantorLeftEndpoints :
    Dense (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet) := by
  convert (PiNat.dense_tailEquivClass (fun _ : ℕ ↦ false)).preimage
    cantorSetHomeomorphNatToBool.isOpenMap using 1
  ext t; rw [mem_preimage_cantorLeftEndpoints_iff, mem_preimage, mem_ofPred_eq, PiNat.tailEquiv_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm

/-- The preimage of `cantorRightEndpoints` in `cantorSet` is dense in `cantorSet`. -/
theorem dense_preimage_cantorRightEndpoints :
    Dense (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet) := by
  convert (PiNat.dense_tailEquivClass (fun _ : ℕ ↦ true)).preimage
    cantorSetHomeomorphNatToBool.isOpenMap using 1
  ext t
  rw [mem_preimage_cantorRightEndpoints_iff, mem_preimage, mem_ofPred_eq, PiNat.tailEquiv_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm

private lemma closure_eq_cantorSet_of_dense_preimage {s : Set ℝ} (hs : s ⊆ cantorSet)
    (hd : Dense (Subtype.val ⁻¹' s : Set cantorSet)) : closure s = cantorSet := by
  refine subset_antisymm (isClosed_cantorSet.closure_subset_iff.mpr hs) fun x hx ↦ ?_
  have hmem := hd ⟨x, hx⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
    image_preimage_eq_of_subset (by simpa using hs)] at hmem
  exact hmem

/-- The Euclidean closure of `cantorLeftEndpoints` equals `cantorSet`. -/
@[simp]
theorem closure_cantorLeftEndpoints : closure cantorLeftEndpoints = cantorSet :=
  closure_eq_cantorSet_of_dense_preimage cantorLeftEndpoints_subset_cantorSet
    dense_preimage_cantorLeftEndpoints

/-- The Euclidean closure of `cantorRightEndpoints` equals `cantorSet`. -/
@[simp]
theorem closure_cantorRightEndpoints : closure cantorRightEndpoints = cantorSet :=
  closure_eq_cantorSet_of_dense_preimage cantorRightEndpoints_subset_cantorSet
    dense_preimage_cantorRightEndpoints

private lemma not_isGδ_of_countable_dense_dense_compl {S : Set cantorSet}
    (hcnt : S.Countable) (hd : Dense S) (hdc : Dense Sᶜ) : ¬ IsGδ S := fun hG ↦ by
  have _ : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have _ : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  obtain ⟨x, hx₁, hx₂⟩ := (hd.inter_of_Gδ hG hcnt.isGδ_compl hdc).nonempty
  exact hx₂ hx₁

/-- The preimage of `cantorLeftEndpoints` ($B_1$) is not a $G_\delta$ subset of `cantorSet`. -/
theorem not_isGδ_preimage_cantorLeftEndpoints :
    ¬ IsGδ (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet) :=
  not_isGδ_of_countable_dense_dense_compl
    (countable_cantorLeftEndpoints.preimage Subtype.val_injective)
    dense_preimage_cantorLeftEndpoints (dense_preimage_cantorRightEndpoints.mono fun _ ht htl ↦
      disjoint_cantorLeftEndpoints_cantorRightEndpoints.notMem_of_mem_left htl ht)

/-- The set `cantorLeftEndpoints` ($B_1$) is not a $G_\delta$ subset of `ℝ`. -/
theorem not_isGδ_cantorLeftEndpoints : ¬ IsGδ cantorLeftEndpoints :=
  fun hG ↦ not_isGδ_preimage_cantorLeftEndpoints (hG.preimage continuous_subtype_val)

/-- The preimage of `cantorRightEndpoints` ($B_2$) is not a $G_\delta$ subset of `cantorSet`. -/
theorem not_isGδ_preimage_cantorRightEndpoints :
    ¬ IsGδ (Subtype.val ⁻¹' cantorRightEndpoints : Set cantorSet) :=
  not_isGδ_of_countable_dense_dense_compl
    (countable_cantorRightEndpoints.preimage Subtype.val_injective)
    dense_preimage_cantorRightEndpoints (dense_preimage_cantorLeftEndpoints.mono fun _ ht htr ↦
      disjoint_cantorLeftEndpoints_cantorRightEndpoints.notMem_of_mem_left ht htr)

/-- The set `cantorRightEndpoints` ($B_2$) is not a $G_\delta$ subset of `ℝ`. -/
theorem not_isGδ_cantorRightEndpoints : ¬ IsGδ cantorRightEndpoints :=
  fun hG ↦ not_isGδ_preimage_cantorRightEndpoints (hG.preimage continuous_subtype_val)

end EndpointHomeomorphsAndCategory

end Papers.arxiv_2309_11990
