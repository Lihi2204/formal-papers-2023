module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shahram Mohsenipour, "An Infinitary Generalization of the Brauer-Schur Theorem",
arXiv:2305.08403, https://arxiv.org/abs/2305.08403. Original paper copyright (c) 2023
Shahram Mohsenipour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2305_08403.InfinitaryVanDerWaerden

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Infinitary Brauer--Schur Theorem

This module proves the repaired inductive dichotomy for cube-union pairs and derives the Section 1
infinitary Brauer--Schur theorem on `ℕ+` and `1`-indexed `ℕ`:

1. **Repaired inductive dichotomy (`exists_mono_cube_or_avoid_color`)**: For `c ≥ 1`, `a ≥ 1`, an
   unbounded monotone sequence `2 ≤ k 1 ≤ k 2 ≤ ⋯`, a sparse step sequence `l` for
   `vdwTower (fun t ↦ k t ^ 2) c`, and any `c`-coloring `χ` of `A ∪ (B \ {0})` (where `A` has
   base `a` and `B` has base `0`), there exists a color `γ : Fin c` such that either:
   - `A` contains a monochromatic sub-union `cubeUnion a' d k` with `d i ∈ B \ {0}` also of
     color `γ` for all `i ≥ 1`; or
   - `B \ {0}` contains a pair `D ∪ (E \ {0})` of the same tower shape (with base `b ≥ 1` and
     sparse step sequence `l'`) on which `χ` avoids color `γ`.
   We also package the full-union restriction (`exists_mono_cube_or_avoid_color_of_union`) and,
   for `c ≥ 2`, the `(c - 1)`-color recoloring (`exists_mono_cube_or_recolor_fin_pred`) via
   `finSuccAboveEquiv`.
2. **Infinitary Brauer--Schur theorem (`infinitary_brauer_schur`, `infinitary_brauer_schur_nat`)**:
   Replacing `k` with `k' i := max (k i) (i + 1)` to ensure unboundedness and inducting downward
   on the color count `c ≥ 1` yields monochromatic cubes together with their step sequence
   `d` for arbitrary finite colorings of `ℕ+`.
3. **Intended-domain non-vacuity (`exists_joint_thm_inductive_instance`)**: Explicit non-degenerate
   witness (`c = 2`, `a = 1`, `k i = i + 1`, even sparse `l`, surjective `χ`) jointly satisfying
   every hypothesis of `exists_mono_cube_or_avoid_color`.

## Main declarations

- `Papers.arxiv_2305_08403.exists_mono_cube_or_avoid_color`: repaired inductive dichotomy on
  `A ∪ (B \ {0})`.
- `Papers.arxiv_2305_08403.exists_mono_cube_or_avoid_color_of_union`: restriction from
  colorings of `A ∪ B`.
- `Papers.arxiv_2305_08403.exists_mono_cube_or_recolor_fin_pred`: `(c - 1)`-recoloring in
  Option 2 for `2 ≤ c` via `finSuccAboveEquiv`.
- `Papers.arxiv_2305_08403.infinitary_brauer_schur`: Section 1 infinitary Brauer--Schur
  theorem on `ℕ+`.
- `Papers.arxiv_2305_08403.infinitary_brauer_schur_nat`: `1`-indexed `ℕ → ℕ` formulation of
  the infinitary Brauer--Schur theorem.
- `Papers.arxiv_2305_08403.exists_joint_thm_inductive_instance`: joint intended-domain
  non-vacuity witness.

## Source correspondence

Corresponds to Sections 1 and 3 of `Infinitary_Brauer-Schur.tex`
(`arXiv:2305.08403`):
- Section 1 (`\section{Introduction}`, Main Theorem, lines 76--84):
  `Papers.arxiv_2305_08403.infinitary_brauer_schur` and
  `Papers.arxiv_2305_08403.infinitary_brauer_schur_nat`.
- Section 3 (`\section{Infinitary Brauer-Schur Theorem}`, lines 243--283):
  `Papers.arxiv_2305_08403.exists_mono_cube_or_avoid_color`,
  `Papers.arxiv_2305_08403.exists_mono_cube_or_avoid_color_of_union`, and
  `Papers.arxiv_2305_08403.exists_mono_cube_or_recolor_fin_pred`.

## Formalization Notes

Two literal statement discrepancies in `\label{inductive}` (lines 243--283 of `arXiv:2305.08403`)
are repaired in `exists_mono_cube_or_avoid_color`:
1. Excluding `0` from the zero-base cube unions `B` and `E` (since `0 ∈ B ∩ E` prevents avoiding a
   color on `D ∪ E` when `0` is colored separately from positive elements of `B`).
2. Existentially quantifying the eliminated color `γ : Fin c` so Option 1 and Option 2 share the
   same color `γ` rather than fixing the range `[c - 1]` in Option 2.
-/

public section

namespace Papers.arxiv_2305_08403

/-! ### 1. Tower bounds and sparse step sequence helpers -/

section TowerHelpers

private lemma two_le_of_mono {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) {i : ℕ} (hi : 1 ≤ i) : 2 ≤ k i := by
  induction i, hi using Nat.le_induction with
  | base => exact hk₁
  | succ m hm ih => exact le_trans ih (hk_mono m hm)

private lemma le_of_mono_le {k : ℕ → ℕ} (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : k i ≤ k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans ih (hk_mono m (le_trans hi hm))

private lemma sq_two_le_one {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1) : 2 ≤ k 1 ^ 2 := by
  rw [pow_two]; exact le_trans (by omega) (Nat.mul_le_mul hk₁ hk₁)

private lemma sq_mono {k : ℕ → ℕ} (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) :
    ∀ i, 1 ≤ i → k i ^ 2 ≤ k (i + 1) ^ 2 := fun i hi ↦ by
  rw [pow_two, pow_two]; exact Nat.mul_le_mul (hk_mono i hi) (hk_mono i hi)

private lemma two_le_vdwTower_sq {c : ℕ} (hc : 1 ≤ c) {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) {i : ℕ} (hi : 1 ≤ i) :
    2 ≤ vdwTower (fun t ↦ k t ^ 2) c i :=
  two_le_vdwTower hc (sq_two_le_one hk₁) (sq_mono hk_mono) hi

private lemma isSparseStepSeq_of_cond {w l : ℕ → ℕ} (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i) :
    IsSparseStepSeq w l :=
  isSparseStepSeq_iff.mpr fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simpa using hl₁
    · exact hl_gap i hi2

private lemma singleton_step_mem_cubeUnion_zero_diff {d w : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hd : 1 ≤ d i) (hw : ∀ j, 1 ≤ j → 2 ≤ w j) :
    d i ∈ cubeUnion (fun _ ↦ 0) d w \ {0} := by
  refine ⟨cubeLevel_subset_cubeUnion hi ?_, ?_⟩
  · refine mem_cubeLevel_iff.mpr ⟨fun j ↦ if j = i then 1 else 0, fun j hj ↦ ?_, ?_⟩
    · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      by_cases hji : j = i <;> simp only [hji, ↓reduceIte]
      · exact lt_of_lt_of_le (by omega) (hw i hi)
      · exact lt_of_lt_of_le (by omega) (hw j hj1)
    · have hi_mem : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hi, le_rfl⟩
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hnot ↦ absurd hi_mem hnot)]
      simp
  · simp only [Set.mem_singleton_iff]
    omega

private lemma cubeUnion_zero_mul_subset {c : ℕ} (hc : 1 ≤ c) {k l dStar α : ℕ → ℕ}
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hα : ∀ i, 1 ≤ i →
      1 ≤ α i ∧ α i ≤ (vdwTower (fun t ↦ k t ^ 2) c i - 1) / (k i ^ 2 - 1) ∧
        dStar i = α i * l i) :
    cubeUnion (fun _ ↦ 0) dStar (fun t ↦ k t ^ 2) ⊆
      cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) := by
  let W := vdwTower (fun t ↦ k t ^ 2) c
  intro m hm
  obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
  obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hmi
  refine cubeLevel_subset_cubeUnion hi (mem_cubeLevel_iff.mpr ⟨fun j ↦ x j * α j, ?_, ?_⟩)
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hkj : 2 ≤ k j := two_le_of_mono hk₁ hk_mono hj1
    have hkj2 : 4 ≤ k j ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hkj hkj
    have hWj : 2 ≤ W j := two_le_vdwTower_sq hc hk₁ hk_mono hj1
    have hmul_le : α j * (k j ^ 2 - 1) ≤ W j - 1 :=
      (Nat.le_div_iff_mul_le (by omega)).mp (hα j hj1).2.1
    have hprod_le : x j * α j ≤ W j - 1 :=
      le_trans (Nat.mul_le_mul_right (α j) (Nat.le_sub_one_of_lt (hx j hj)))
        (by rw [Nat.mul_comm]; exact hmul_le)
    exact lt_of_le_of_lt hprod_le (Nat.sub_lt (le_trans (by omega) hWj) Nat.zero_lt_one)
  · simp only [Nat.zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [(hα j (Finset.mem_Icc.mp hj).1).2.2, Nat.mul_assoc]

end TowerHelpers

/-! ### 2. Repaired inductive dichotomy -/

section InductiveTheorem

private lemma exists_strict_chain_of_forall {k dStar : ℕ → ℕ} {B : Set ℕ} {c : ℕ}
    {χB : ↥(B \ {0}) → Fin c} {γ : Fin c}
    (hgood : ∀ p, 1 ≤ p → ∃ (I : Finset ℕ) (x : ℕ → ℕ),
      I.Nonempty ∧ (∀ i ∈ I, p ≤ i) ∧ (∀ i ∈ I, 1 ≤ x i ∧ x i < k i) ∧
      ∃ hm : ∑ i ∈ I, x i * dStar i ∈ B \ {0}, χB ⟨_, hm⟩ = γ) :
    ∃ (I : ℕ → Finset ℕ) (xStar : ℕ → ℕ),
      (∀ j, 1 ≤ j → (I j).Nonempty) ∧
      (∀ j, 1 ≤ j → ∀ i ∈ I j, j ≤ i) ∧
      (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → ∀ a ∈ I j₁, ∀ b ∈ I j₂, a < b) ∧
      (∀ j, 1 ≤ j → ∀ i ∈ I j, 1 ≤ xStar i ∧ xStar i < k i) ∧
      (∀ j, 1 ≤ j →
        ∃ hm : ∑ i ∈ I j, xStar i * dStar i ∈ B \ {0}, χB ⟨_, hm⟩ = γ) := by
  classical
  let nextThresh : Finset ℕ → ℕ := fun S ↦ if hne : S.Nonempty then S.max' hne + 1 else 1
  have hnextThresh_pos : ∀ S : Finset ℕ, 1 ≤ nextThresh S := fun S ↦ by
    by_cases hne : S.Nonempty <;> simp only [nextThresh, hne, ↓reduceDIte] <;> omega
  let stepPair : ℕ → Finset ℕ × (ℕ → ℕ) := fun j ↦
    Nat.recOn j (∅, fun _ ↦ 0) fun _ prev ↦
      let h := hgood (nextThresh prev.1) (hnextThresh_pos prev.1)
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let I : ℕ → Finset ℕ := fun j ↦ (stepPair j).1
  let xSeq : ℕ → ℕ → ℕ := fun j ↦ (stepPair j).2
  have hspec_succ : ∀ j,
      (I (j + 1)).Nonempty ∧ (∀ i ∈ I (j + 1), nextThresh (I j) ≤ i) ∧
        (∀ i ∈ I (j + 1), 1 ≤ xSeq (j + 1) i ∧ xSeq (j + 1) i < k i) ∧
        ∃ hm : ∑ i ∈ I (j + 1), xSeq (j + 1) i * dStar i ∈ B \ {0}, χB ⟨_, hm⟩ = γ := fun j ↦
    Classical.choose_spec
      (Classical.choose_spec (hgood (nextThresh (I j)) (hnextThresh_pos (I j))))
  have hI_ne : ∀ j, 1 ≤ j → (I j).Nonempty := fun j hj ↦ by
    rcases j with _ | n
    · omega
    · exact (hspec_succ n).1
  have hI_succ_gt : ∀ j, 1 ≤ j → ∀ a ∈ I j, ∀ b ∈ I (j + 1), a < b := by
    intro j hj a ha b hb
    have hne := hI_ne j hj
    have hpb : nextThresh (I j) ≤ b := (hspec_succ j).2.1 b hb
    have hp_eq : nextThresh (I j) = (I j).max' hne + 1 := by
      simp only [nextThresh, hne, ↓reduceDIte]
    have ha_le := Finset.le_max' (I j) a ha
    omega
  have hI_lt : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → ∀ a ∈ I j₁, ∀ b ∈ I j₂, a < b := by
    intro j₁ j₂ hj₁ hlt
    induction j₂ with
    | zero => omega
    | succ m ih =>
      intro a ha b hb
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · exact hI_succ_gt j₁ hj₁ a ha b hb
      · obtain ⟨c, hc⟩ := hI_ne m (by omega)
        exact lt_trans (ih hlt' a ha c hc) (hI_succ_gt m (by omega) c hc b hb)
  have hI_ge : ∀ j, 1 ≤ j → ∀ i ∈ I j, j ≤ i := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => intro i hi; exact le_trans (hnextThresh_pos (I 0)) ((hspec_succ 0).2.1 i hi)
    | succ m hm ih =>
      intro i hi
      obtain ⟨a, ha⟩ := hI_ne m hm
      have := ih a ha; have := hI_succ_gt m hm a ha i hi; omega
  have hxSeq_prop : ∀ j, 1 ≤ j →
      (∀ i ∈ I j, 1 ≤ xSeq j i ∧ xSeq j i < k i) ∧
      ∃ hm : ∑ i ∈ I j, xSeq j i * dStar i ∈ B \ {0}, χB ⟨_, hm⟩ = γ := fun j hj ↦ by
    rcases j with _ | n
    · omega
    · exact (hspec_succ n).2.2
  have hI_uniq : ∀ {j₁ j₂ i}, 1 ≤ j₁ → 1 ≤ j₂ → i ∈ I j₁ → i ∈ I j₂ → j₁ = j₂ := by
    intro j₁ j₂ i hj₁ hj₂ hi₁ hi₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd (hI_lt j₁ j₂ hj₁ hlt i hi₁ i hi₂) (lt_irrefl i)
    · rfl
    · exact absurd (hI_lt j₂ j₁ hj₂ hgt i hi₂ i hi₁) (lt_irrefl i)
  let xStar : ℕ → ℕ := fun i ↦
    if h : ∃ j, 1 ≤ j ∧ i ∈ I j then xSeq (Classical.choose h) i else 0
  have hxStar_eq : ∀ {j i}, 1 ≤ j → i ∈ I j → xStar i = xSeq j i := fun {j i} hj hi ↦ by
    have hex : ∃ r, 1 ≤ r ∧ i ∈ I r := ⟨j, hj, hi⟩
    have heq := hI_uniq (Classical.choose_spec hex).1 hj (Classical.choose_spec hex).2 hi
    simp only [xStar, hex, ↓reduceDIte, heq]
  refine ⟨I, xStar, hI_ne, hI_ge, hI_lt,
    fun j hj i hi ↦ by rw [hxStar_eq hj hi]; exact (hxSeq_prop j hj).1 i hi, fun j hj ↦ ?_⟩
  have hsum : ∑ i ∈ I j, xStar i * dStar i = ∑ i ∈ I j, xSeq j i * dStar i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hxStar_eq hj hi]
  obtain ⟨hm, hcol⟩ := (hxSeq_prop j hj).2
  have hpt : (⟨∑ i ∈ I j, xStar i * dStar i, hsum ▸ hm⟩ : ↥(B \ {0})) =
      ⟨∑ i ∈ I j, xSeq j i * dStar i, hm⟩ := Subtype.ext hsum
  exact ⟨hsum ▸ hm, hpt ▸ hcol⟩

private lemma case1_cubeUnion_subset {k bSeq dStar a' d xStar : ℕ → ℕ} {I : ℕ → Finset ℕ}
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hI_ge : ∀ j, 1 ≤ j → ∀ i ∈ I j, j ≤ i)
    (hI_lt : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → ∀ a ∈ I j₁, ∀ b ∈ I j₂, a < b)
    (hxStar : ∀ j, 1 ≤ j → ∀ i ∈ I j, 1 ≤ xStar i ∧ xStar i < k i)
    (ha' : ∀ t, 1 ≤ t → ∃ m ≥ t, a' t = bSeq m ∧ ∀ s ∈ Finset.Icc 1 t, I s ⊆ Finset.Icc 1 m)
    (hd : ∀ s, 1 ≤ s → d s = ∑ i ∈ I s, xStar i * dStar i) :
    cubeUnion a' d k ⊆ cubeUnion bSeq dStar (fun t ↦ k t ^ 2) := by
  classical
  intro m hm
  obtain ⟨t, ht, hmt⟩ := mem_cubeUnion_iff.mp hm
  obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hmt
  obtain ⟨mIdx, hmIdx_ge, ha't, hI_sub⟩ := ha' t ht
  refine cubeLevel_subset_cubeUnion (le_trans ht hmIdx_ge) ?_
  let y : ℕ → ℕ := fun i ↦ ∑ s ∈ Finset.Icc 1 t, if i ∈ I s then x s * xStar i else 0
  refine mem_cubeLevel_iff.mpr ⟨y, fun i hi ↦ ?_, ?_⟩
  · have hki : 2 ≤ k i := two_le_of_mono hk₁ hk_mono (Finset.mem_Icc.mp hi).1
    by_cases hex : ∃ s ∈ Finset.Icc 1 t, i ∈ I s
    · obtain ⟨s, hs, his⟩ := hex
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hyi : y i = x s * xStar i := by
        simp only [y]
        rw [Finset.sum_eq_single s (fun r hr hrs ↦ ?_) (fun hnot ↦ absurd hs hnot)]
        · simp [his]
        · have hir : i ∉ I r := fun hmem ↦ by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            rcases lt_trichotomy r s with hlt | rfl | hgt
            · exact absurd (hI_lt r s hr1 hlt i hmem i his) (lt_irrefl i)
            · exact hrs rfl
            · exact absurd (hI_lt s r hs1 hgt i his i hmem) (lt_irrefl i)
          simp [hir]
      rw [hyi, pow_two]
      have hxs := lt_of_lt_of_le (hx s hs) (le_of_mono_le hk_mono hs1 (hI_ge s hs1 i his))
      have hxSi := (hxStar s hs1 i his).2
      exact lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.le_sub_one_of_lt hxs) (Nat.le_sub_one_of_lt hxSi))
        (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
    · push Not at hex
      have hy0 : y i = 0 := Finset.sum_eq_zero fun s hs ↦ by simp [hex s hs]
      rw [hy0, pow_two]
      exact Nat.mul_pos (by omega) (by omega)
  · rw [ha't]
    congr 1
    have hswap : ∑ i ∈ Finset.Icc 1 mIdx, y i * dStar i =
        ∑ s ∈ Finset.Icc 1 t,
          ∑ i ∈ Finset.Icc 1 mIdx, (if i ∈ I s then x s * xStar i else 0) * dStar i := by
      simp only [y, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hite : ∑ i ∈ Finset.Icc 1 mIdx, (if i ∈ I s then x s * xStar i else 0) * dStar i =
        ∑ i ∈ I s, x s * (xStar i * dStar i) := by
      have h1 : ∑ i ∈ Finset.Icc 1 mIdx, (if i ∈ I s then x s * xStar i else 0) * dStar i =
          ∑ i ∈ Finset.Icc 1 mIdx, if i ∈ I s then x s * (xStar i * dStar i) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ I s <;> simp [hi, Nat.mul_assoc]
      rw [h1, ← Finset.sum_filter]
      congr 1; ext i
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi ↦ hI_sub s hs hi
    rw [hite, ← Finset.mul_sum, hd s hs1]

private lemma case1_option1 {a c : ℕ} {k l bSeq dStar α : ℕ → ℕ}
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hbSeq : ∀ i, 1 ≤ i → 1 ≤ bSeq i)
    (hα : ∀ i, 1 ≤ i →
      1 ≤ α i ∧ α i ≤ (vdwTower (fun t ↦ k t ^ 2) c i - 1) / (k i ^ 2 - 1) ∧
        dStar i = α i * l i)
    (hl_pos : ∀ i, 1 ≤ i → 0 < l i)
    (hC1_sub : cubeUnion bSeq dStar (fun t ↦ k t ^ 2) ⊆
      cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
    {χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
      (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c}
    {γ : Fin c}
    (hC1_mono : ∀ m (hm : m ∈ cubeUnion bSeq dStar (fun t ↦ k t ^ 2)),
      χ ⟨m, Or.inl (hC1_sub hm)⟩ = γ)
    {I : ℕ → Finset ℕ} {xStar : ℕ → ℕ}
    (hI_ne : ∀ j, 1 ≤ j → (I j).Nonempty)
    (hI_ge : ∀ j, 1 ≤ j → ∀ i ∈ I j, j ≤ i)
    (hI_lt : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → ∀ a ∈ I j₁, ∀ b ∈ I j₂, a < b)
    (hxStar : ∀ j, 1 ≤ j → ∀ i ∈ I j, 1 ≤ xStar i ∧ xStar i < k i)
    (hI_col : ∀ j, 1 ≤ j →
      ∃ hm : ∑ i ∈ I j, xStar i * dStar i ∈
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0},
        χ ⟨_, Or.inr hm⟩ = γ) :
    ∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
      ∃ (hC : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
        (hd : ∀ i, 1 ≤ i →
          d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
        (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
        (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ) := by
  classical
  let d : ℕ → ℕ := fun j ↦ ∑ i ∈ I j, xStar i * dStar i
  let mIdx : ℕ → ℕ := fun j ↦ if hne : (I j).Nonempty then (I j).max' hne else 1
  let a' : ℕ → ℕ := fun j ↦ bSeq (mIdx j)
  have hmIdx_eq : ∀ {j}, (hne : (I j).Nonempty) → mIdx j = (I j).max' hne := fun hne ↦ by
    simp only [mIdx, hne, ↓reduceDIte]
  have hmIdx_ge : ∀ j, 1 ≤ j → j ≤ mIdx j := fun j hj ↦ by
    rw [hmIdx_eq (hI_ne j hj)]
    exact hI_ge j hj _ (Finset.max'_mem (I j) (hI_ne j hj))
  have had : ∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i := by
    intro j hj
    refine ⟨hbSeq (mIdx j) (le_trans hj (hmIdx_ge j hj)), ?_⟩
    obtain ⟨i₀, hi₀⟩ := hI_ne j hj
    have hi₀_ge := le_trans hj (hI_ge j hj i₀ hi₀)
    have hdStar_pos : 1 ≤ dStar i₀ := by
      obtain ⟨hαi, _, hdi⟩ := hα i₀ hi₀_ge
      rw [hdi]
      exact Nat.mul_pos hαi (hl_pos i₀ hi₀_ge)
    exact le_trans (Nat.mul_pos (hxStar j hj i₀ hi₀).1 hdStar_pos)
      (Finset.single_le_sum (f := fun i ↦ xStar i * dStar i) (fun _ _ ↦ Nat.zero_le _) hi₀)
  have ha'_spec : ∀ t, 1 ≤ t →
      ∃ m ≥ t, a' t = bSeq m ∧ ∀ s ∈ Finset.Icc 1 t, I s ⊆ Finset.Icc 1 m := by
    intro t ht
    refine ⟨mIdx t, hmIdx_ge t ht, rfl, fun s hs i hi ↦ ?_⟩
    have hs' := Finset.mem_Icc.mp hs
    have hne_t := hI_ne t ht
    rw [hmIdx_eq hne_t]
    refine Finset.mem_Icc.mpr ⟨le_trans hs'.1 (hI_ge s hs'.1 i hi), ?_⟩
    rcases eq_or_lt_of_le hs'.2 with rfl | hlt
    · exact Finset.le_max' (I s) i hi
    · exact le_of_lt (hI_lt s t hs'.1 hlt i hi _ (Finset.max'_mem (I t) hne_t))
  have hC_sub_C1 : cubeUnion a' d k ⊆ cubeUnion bSeq dStar (fun t ↦ k t ^ 2) :=
    case1_cubeUnion_subset hk₁ hk_mono hI_ge hI_lt hxStar ha'_spec (fun _ _ ↦ rfl)
  exact ⟨a', d, had, fun _ hm ↦ hC1_sub (hC_sub_C1 hm), fun i hi ↦ (hI_col i hi).1,
    fun m hm ↦ hC1_mono m (hC_sub_C1 hm), fun i hi ↦ (hI_col i hi).2⟩

private lemma exists_case2_sparse_blocks {k dStar W : ℕ → ℕ}
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hk_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i)
    (hdStar_pos : ∀ i, 1 ≤ i → 1 ≤ dStar i) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (mSeq tSeq l' : ℕ → ℕ),
      (∀ r, 1 ≤ r → p < mSeq r) ∧
      (∀ {r s}, 1 ≤ r → r < s → mSeq r + tSeq r < mSeq s) ∧
      (∀ r, 1 ≤ r → W r ≤ k (mSeq r)) ∧
      (∀ r, 1 ≤ r → l' r = ∑ j ∈ Finset.Icc (mSeq r) (mSeq r + tSeq r), dStar j) ∧
      0 < l' 1 ∧ ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (W j - 1) * l' j < l' i := by
  classical
  have hex_next : ∀ (n thresh : ℕ), 1 ≤ thresh →
      ∃ mNext : ℕ, thresh < mNext ∧ W (n + 1) ≤ k mNext := by
    intro n thresh hth
    obtain ⟨mNext, hm1, hm_le⟩ := hk_unbdd (max (W (n + 1)) (k thresh + 1))
    refine ⟨mNext, ?_, le_trans (le_max_left _ _) hm_le⟩
    by_contra hle
    push Not at hle
    have hkm := le_of_mono_le hk_mono hm1 hle
    have hkth := le_trans (le_max_right _ _) hm_le
    omega
  let step : ℕ → {q : ℕ × ℕ × ℕ × ℕ // 1 ≤ q.1} := fun n ↦
    Nat.recOn n ⟨(p, 0, 0, 0), hp⟩ fun m prev ↦
      let hnext := hex_next m (prev.1.1 + prev.1.2.1) (by omega)
      let mNext := Classical.choose hnext
      let lNext := ∑ j ∈ Finset.Icc mNext (mNext + prev.1.2.2.2), dStar j
      ⟨(mNext, prev.1.2.2.2, lNext, prev.1.2.2.2 + (W (m + 1) - 1) * lNext), by
        have := (Classical.choose_spec hnext).1; omega⟩
  let mSeq : ℕ → ℕ := fun n ↦ (step n).1.1
  let tSeq : ℕ → ℕ := fun n ↦ (step n).1.2.1
  let l' : ℕ → ℕ := fun n ↦ (step n).1.2.2.1
  let sSeq : ℕ → ℕ := fun n ↦ (step n).1.2.2.2
  have hmSeq_pos : ∀ n, 1 ≤ mSeq n := fun n ↦ (step n).2
  have hmSeq_succ_gt : ∀ n, mSeq n + tSeq n < mSeq (n + 1) := fun n ↦
    (Classical.choose_spec (hex_next n (mSeq n + tSeq n)
      (le_trans (hmSeq_pos n) (Nat.le_add_right _ _)))).1
  have hmSeq_W_le : ∀ n, W (n + 1) ≤ k (mSeq (n + 1)) := fun n ↦
    (Classical.choose_spec (hex_next n (mSeq n + tSeq n)
      (le_trans (hmSeq_pos n) (Nat.le_add_right _ _)))).2
  have hsSeq_eq : ∀ n, sSeq n = ∑ r ∈ Finset.Ico 1 (n + 1), (W r - 1) * l' r := by
    intro n
    induction n with
    | zero => simp [sSeq, step]
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      exact congrArg (· + (W (n + 1) - 1) * l' (n + 1)) ih
  have hs_lt_l' : ∀ n, sSeq n < l' (n + 1) := by
    intro n
    have hcard : ∑ j ∈ Finset.Icc (mSeq (n + 1)) (mSeq (n + 1) + sSeq n), 1 = sSeq n + 1 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id, mul_one,
        Nat.add_assoc, Nat.add_sub_cancel_left]
    have hsum_ge :
        sSeq n + 1 ≤ ∑ j ∈ Finset.Icc (mSeq (n + 1)) (mSeq (n + 1) + sSeq n), dStar j := by
      rw [← hcard]
      exact Finset.sum_le_sum fun j hj ↦
        hdStar_pos j (le_trans (step (n + 1)).2 (Finset.mem_Icc.mp hj).1)
    exact lt_of_lt_of_le (by omega) hsum_ge
  have hmSeq_gt_p : ∀ r, 1 ≤ r → p < mSeq r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => simpa [mSeq, tSeq, step] using hmSeq_succ_gt 0
    | succ n _ ih => have := hmSeq_succ_gt n; omega
  have hmSeq_lt_of_lt : ∀ {r s}, 1 ≤ r → r < s → mSeq r + tSeq r < mSeq s := by
    intro r s hr hrs
    induction s with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrs) with rfl | hlt
      · exact hmSeq_succ_gt r
      · exact lt_trans (ih hlt) (lt_of_le_of_lt (Nat.le_add_right _ _) (hmSeq_succ_gt n))
  refine ⟨mSeq, tSeq, l', hmSeq_gt_p, hmSeq_lt_of_lt,
    fun | 0, hr => absurd hr (by omega) | u + 1, _ => hmSeq_W_le u,
    fun | 0, hr => absurd hr (by omega) | _ + 1, _ => rfl,
    lt_of_le_of_lt (Nat.zero_le _) (hs_lt_l' 0),
    fun | 0, hi => absurd hi (by omega) | n + 1, _ => by rw [← hsSeq_eq n]; exact hs_lt_l' n⟩

private lemma case2_repr_sum {k dStar W mSeq tSeq l' y : ℕ → ℕ} {c₀ p i : ℕ}
    (hc₀ : c₀ ≤ 1) (hp : 1 ≤ p) (hi : 1 ≤ i)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ r, 1 ≤ r → k r ≤ k (r + 1))
    (hy : ∀ r ∈ Finset.Icc 1 i, y r < W r)
    (hm_gt : ∀ r, 1 ≤ r → p < mSeq r)
    (hm_lt : ∀ {r s}, 1 ≤ r → r < s → mSeq r + tSeq r < mSeq s)
    (hW_le : ∀ r, 1 ≤ r → W r ≤ k (mSeq r))
    (hl'_eq : ∀ r, 1 ≤ r → l' r = ∑ j ∈ Finset.Icc (mSeq r) (mSeq r + tSeq r), dStar j) :
    ∃ x : ℕ → ℕ, (∀ j ∈ Finset.Icc p (mSeq i + tSeq i), x j < k j) ∧
      ∑ j ∈ Finset.Icc p (mSeq i + tSeq i), x j * dStar j =
        c₀ * dStar p + ∑ r ∈ Finset.Icc 1 i, y r * l' r := by
  classical
  let T := mSeq i + tSeq i
  have hp_lt_T : p < T := lt_of_lt_of_le (hm_gt i hi) (Nat.le_add_right _ _)
  let J : ℕ → Finset ℕ := fun r ↦ Finset.Icc (mSeq r) (mSeq r + tSeq r)
  let x : ℕ → ℕ := fun j ↦
    if j = p then c₀ else ∑ r ∈ Finset.Icc 1 i, if j ∈ J r then y r else 0
  have hJ_end : ∀ {r s}, 1 ≤ r → r ≤ s → mSeq r + tSeq r ≤ mSeq s + tSeq s := fun {r s} hr hrs ↦
    hrs.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      (fun hlt ↦ le_trans (le_of_lt (hm_lt hr hlt)) (Nat.le_add_right _ _))
  have hJ_sub : ∀ r ∈ Finset.Icc 1 i, J r ⊆ Finset.Icc p T := fun r hr j hj ↦ by
    have hr' := Finset.mem_Icc.mp hr; have hj' := Finset.mem_Icc.mp hj
    have := hm_gt r hr'.1; have := hJ_end hr'.1 hr'.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_lt : ∀ j ∈ Finset.Icc p T, x j < k j := by
    intro j hj
    have hkj : 2 ≤ k j := two_le_of_mono hk₁ hk_mono (le_trans hp (Finset.mem_Icc.mp hj).1)
    by_cases hjp : j = p
    · subst hjp; simp only [x, ↓reduceIte]; omega
    · by_cases hex : ∃ r ∈ Finset.Icc 1 i, j ∈ J r
      · obtain ⟨r, hr, hjr⟩ := hex
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hxr : x j = y r := by
          simp only [x, hjp, ↓reduceIte]
          rw [Finset.sum_eq_single r (fun s hs hsr ↦ ?_) (fun hnot ↦ absurd hr hnot)]
          · simp [hjr]
          · have hnot : j ∉ J s := fun hjs ↦ by
              have hs1 := (Finset.mem_Icc.mp hs).1
              have := Finset.mem_Icc.mp hjr; have := Finset.mem_Icc.mp hjs
              rcases lt_trichotomy r s with hlt | rfl | hgt
              · have := hm_lt hr1 hlt; omega
              · exact hsr rfl
              · have := hm_lt hs1 hgt; omega
            simp [hnot]
        rw [hxr]
        have hm_pos := le_trans hp (le_of_lt (hm_gt r hr1))
        exact lt_of_lt_of_le (hy r hr) (le_trans (hW_le r hr1)
          (le_of_mono_le hk_mono hm_pos (Finset.mem_Icc.mp hjr).1))
      · push Not at hex
        have hx0 : x j = 0 := by
          simp only [x, hjp, ↓reduceIte]
          exact Finset.sum_eq_zero fun r hr ↦ by simp [hex r hr]
        rw [hx0]; omega
  refine ⟨x, hx_lt, ?_⟩
  have hp_mem : p ∈ Finset.Icc p T := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hp_lt_T⟩
  rw [← Finset.add_sum_erase (Finset.Icc p T) (fun j ↦ x j * dStar j) hp_mem]
  have hhead : x p * dStar p = c₀ * dStar p := by simp [x]
  rw [hhead]
  congr 1
  have htail_eq : ∑ j ∈ (Finset.Icc p T).erase p, x j * dStar j =
      ∑ j ∈ (Finset.Icc p T).erase p,
        ∑ r ∈ Finset.Icc 1 i, (if j ∈ J r then y r * dStar j else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [x, (Finset.mem_erase.mp hj).1, ↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hjr : j ∈ J r <;> simp [hjr]
  rw [htail_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hsub := hJ_sub r hr
  have hp_not_J : p ∉ J r := fun hpJ ↦ by
    have := hm_gt r hr1
    have := (Finset.mem_Icc.mp hpJ).1
    omega
  have hterm_eq : ∑ j ∈ (Finset.Icc p T).erase p, (if j ∈ J r then y r * dStar j else 0) =
      ∑ j ∈ J r, y r * dStar j := by
    rw [← Finset.sum_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨_, hjr⟩ ↦ hjr, fun hjr ↦ ⟨⟨fun h ↦ hp_not_J (h ▸ hjr), hsub hjr⟩, hjr⟩⟩
  rw [hterm_eq, ← Finset.mul_sum, ← hl'_eq r hr1]

private lemma case2_avoid_of_cubeLevel {a c : ℕ} {k l dStar mSeq tSeq l' : ℕ → ℕ}
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hC2_sub : cubeUnion (fun _ ↦ 0) dStar (fun t ↦ k t ^ 2) ⊆
      cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
    {χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
      (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c}
    {γ : Fin c} {p : ℕ} (hp : 1 ≤ p)
    (hbad : ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      I.Nonempty → (∀ i ∈ I, p ≤ i) → (∀ i ∈ I, 1 ≤ x i ∧ x i < k i) →
      ∀ hm : ∑ i ∈ I, x i * dStar i ∈
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0},
        χ ⟨_, Or.inr hm⟩ ≠ γ)
    (hm_gt : ∀ r, 1 ≤ r → p < mSeq r)
    (hm_lt : ∀ {r s}, 1 ≤ r → r < s → mSeq r + tSeq r < mSeq s)
    (hW_le : ∀ r, 1 ≤ r → vdwTower (fun t ↦ k t ^ 2) c r ≤ k (mSeq r))
    (hl'_eq : ∀ r, 1 ≤ r → l' r = ∑ j ∈ Finset.Icc (mSeq r) (mSeq r + tSeq r), dStar j)
    {c₀ i m : ℕ} (hc₀ : c₀ ≤ 1) (hi : 1 ≤ i)
    (hm_mem : m ∈ cubeLevel (fun _ ↦ c₀ * dStar p) l' (vdwTower (fun t ↦ k t ^ 2) c) i)
    (hm_pos : 1 ≤ m) :
    ∃ hmB : m ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0},
      χ ⟨m, Or.inr hmB⟩ ≠ γ := by
  classical
  let W := vdwTower (fun t ↦ k t ^ 2) c
  obtain ⟨y, hy, rfl⟩ := mem_cubeLevel_iff.mp hm_mem
  obtain ⟨x, hx_lt, hsum_eq⟩ :=
    case2_repr_sum hc₀ hp hi hk₁ hk_mono hy hm_gt hm_lt hW_le hl'_eq
  let T := mSeq i + tSeq i
  have hp_lt_T : p < T := lt_of_lt_of_le (hm_gt i hi) (Nat.le_add_right _ _)
  let Iset : Finset ℕ := (Finset.Icc p T).filter (fun j ↦ 0 < x j)
  have hIset_sum : ∑ j ∈ Iset, x j * dStar j = c₀ * dStar p + ∑ r ∈ Finset.Icc 1 i, y r * l' r := by
    rw [← hsum_eq]
    refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
    by_contra hx0
    push Not at hx0
    simp [show x j = 0 by omega] at hne
  have hIset_ne : Iset.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    rw [hnot, Finset.sum_empty] at hIset_sum
    omega
  have hm_in_C2 : c₀ * dStar p + ∑ r ∈ Finset.Icc 1 i, y r * l' r ∈
      cubeUnion (fun _ ↦ 0) dStar (fun t ↦ k t ^ 2) := by
    rw [← hsum_eq]
    refine cubeLevel_subset_cubeUnion (i := T) (by omega) ?_
    let z : ℕ → ℕ := fun j ↦ if p ≤ j then x j else 0
    refine mem_cubeLevel_iff.mpr ⟨z, fun j hj ↦ ?_, ?_⟩
    · have hj' := Finset.mem_Icc.mp hj
      have hkj : 2 ≤ k j := two_le_of_mono hk₁ hk_mono hj'.1
      by_cases hjp : p ≤ j
      · have hle_sq : k j ≤ k j ^ 2 := by
          rw [pow_two]; exact Nat.le_mul_of_pos_right (k j) (by omega)
        simpa [z, hjp] using lt_of_lt_of_le (hx_lt j (Finset.mem_Icc.mpr ⟨hjp, hj'.2⟩)) hle_sq
      · simp only [z, hjp, ↓reduceIte]; rw [pow_two]; exact Nat.mul_pos (by omega) (by omega)
    · have hset : Finset.Icc p T = (Finset.Icc 1 T).filter (p ≤ ·) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      have hcongr : ∑ j ∈ (Finset.Icc 1 T).filter (p ≤ ·), x j * dStar j =
          ∑ j ∈ (Finset.Icc 1 T).filter (p ≤ ·), z j * dStar j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [z, (Finset.mem_filter.mp hj).2]
      rw [Nat.zero_add, hset, hcongr]
      exact Finset.sum_filter_of_ne fun j _ hne ↦ by by_contra hnot; simp [z, hnot] at hne
  have hmB : c₀ * dStar p + ∑ r ∈ Finset.Icc 1 i, y r * l' r ∈ cubeUnion (fun _ ↦ 0) l W \ {0} :=
    ⟨hC2_sub hm_in_C2, by simp only [Set.mem_singleton_iff]; omega⟩
  refine ⟨hmB, fun heq ↦ hbad Iset x hIset_ne
    (fun j hj ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1)
    (fun j hj ↦ ⟨(Finset.mem_filter.mp hj).2, hx_lt j (Finset.mem_filter.mp hj).1⟩)
    (hIset_sum.symm ▸ hmB) ?_⟩
  have hpt : (⟨∑ j ∈ Iset, x j * dStar j, Or.inr (hIset_sum.symm ▸ hmB)⟩ :
        ↥(cubeUnion (fun _ ↦ a) l W ∪ (cubeUnion (fun _ ↦ 0) l W \ {0}))) =
      ⟨c₀ * dStar p + ∑ r ∈ Finset.Icc 1 i, y r * l' r, Or.inr hmB⟩ := Subtype.ext hIset_sum
  exact hpt ▸ heq

private lemma case2_construction {a c : ℕ} {k l dStar α : ℕ → ℕ}
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hk_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i)
    (hα : ∀ i, 1 ≤ i →
      1 ≤ α i ∧ α i ≤ (vdwTower (fun t ↦ k t ^ 2) c i - 1) / (k i ^ 2 - 1) ∧
        dStar i = α i * l i)
    (hl_pos : ∀ i, 1 ≤ i → 0 < l i)
    (hC2_sub : cubeUnion (fun _ ↦ 0) dStar (fun t ↦ k t ^ 2) ⊆
      cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c))
    {χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
      (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c}
    {γ : Fin c} {p : ℕ} (hp : 1 ≤ p)
    (hbad : ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      I.Nonempty → (∀ i ∈ I, p ≤ i) → (∀ i ∈ I, 1 ≤ x i ∧ x i < k i) →
      ∀ hm : ∑ i ∈ I, x i * dStar i ∈
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0},
        χ ⟨_, Or.inr hm⟩ ≠ γ) :
    ∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
      ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})
        (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0} ⊆
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
        ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
            (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})),
          χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ := by
  let W := vdwTower (fun t ↦ k t ^ 2) c
  have hdStar_pos : ∀ i, 1 ≤ i → 1 ≤ dStar i := fun i hi ↦ by
    obtain ⟨hαi, _, hdi⟩ := hα i hi
    rw [hdi]; exact Nat.mul_pos hαi (hl_pos i hi)
  obtain ⟨mSeq, tSeq, l', hm_gt, hm_lt, hW_le, hl'_eq, hl'_1, hl'_gap⟩ :=
    exists_case2_sparse_blocks (W := W) hk_mono hk_unbdd hdStar_pos hp
  have hb_pos : 1 ≤ dStar p := hdStar_pos p hp
  have hmem_D : ∀ {m}, m ∈ cubeUnion (fun _ ↦ dStar p) l' W →
      ∃ hmB : m ∈ cubeUnion (fun _ ↦ 0) l W \ {0}, χ ⟨m, Or.inr hmB⟩ ≠ γ := fun hm ↦ by
    obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
    exact case2_avoid_of_cubeLevel hk₁ hk_mono hC2_sub hp hbad hm_gt hm_lt hW_le hl'_eq le_rfl hi
      (by simpa only [Nat.one_mul] using hmi)
      (pos_of_mem_cubeLevel (a := fun _ ↦ dStar p) hb_pos hmi)
  have hmem_E : ∀ {m}, m ∈ cubeUnion (fun _ ↦ 0) l' W \ {0} →
      ∃ hmB : m ∈ cubeUnion (fun _ ↦ 0) l W \ {0}, χ ⟨m, Or.inr hmB⟩ ≠ γ := fun hm ↦ by
    obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm.1
    exact case2_avoid_of_cubeLevel hk₁ hk_mono hC2_sub hp hbad hm_gt hm_lt hW_le hl'_eq
      (Nat.zero_le _) hi (by simpa only [Nat.zero_mul] using hmi) (Nat.pos_of_ne_zero hm.2)
  exact ⟨dStar p, l', hb_pos, hl'_1, hl'_gap, fun _ hm ↦ (hmem_D hm).1,
    fun _ hm ↦ (hmem_E hm).1,
    fun _ hm ↦ hm.elim (fun h ↦ (hmem_D h).2) (fun h ↦ (hmem_E h).2)⟩

/-- Repaired inductive dichotomy: for any `c ≥ 1`, `a ≥ 1`, unbounded
monotone sequence `2 ≤ k 1 ≤ k 2 ≤ ⋯`, sparse step sequence `l` for
`vdwTower (fun t ↦ k t ^ 2) c`, and `c`-coloring `χ` of `A ∪ (B \ {0})`, there exists a color
`γ : Fin c` such that either `A` contains a monochromatic sub-union `cubeUnion a' d k` with
`d i ∈ B \ {0}` also of color `γ` for all `1 ≤ i`, or `B \ {0}` contains a pair `D ∪ (E \ {0})`
of the same tower shape on which `χ` avoids `γ`. -/
theorem exists_mono_cube_or_avoid_color
    (c a : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) (k : ℕ → ℕ)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hk_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i)
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i)
    (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
        (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c) :
    ∃ γ : Fin c,
      (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ))
      ∨
      (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
        ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})
          (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0} ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
          ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})),
            χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ ≠ γ) := by
  classical
  let W := vdwTower (fun t ↦ k t ^ 2) c
  have hl_pos : ∀ i, 1 ≤ i → 0 < l i := fun i hi ↦ (isSparseStepSeq_of_cond hl₁ hl_gap).pos hi
  obtain ⟨bSeq, dStar, α, γ, hbSeq, hα, hC1_sub, hC1_mono⟩ :=
    exists_mono_cubeUnion_of_fin_coloring a c ha hc (fun t ↦ k t ^ 2)
      (sq_two_le_one hk₁) (sq_mono hk_mono) l hl₁ hl_gap (fun m ↦ χ ⟨m.1, Or.inl m.2⟩)
  have hC2_sub : cubeUnion (fun _ ↦ 0) dStar (fun t ↦ k t ^ 2) ⊆ cubeUnion (fun _ ↦ 0) l W :=
    cubeUnion_zero_mul_subset hc hk₁ hk_mono hα
  refine ⟨γ, ?_⟩
  by_cases hgood : ∀ p, 1 ≤ p → ∃ (I : Finset ℕ) (x : ℕ → ℕ),
      I.Nonempty ∧ (∀ i ∈ I, p ≤ i) ∧ (∀ i ∈ I, 1 ≤ x i ∧ x i < k i) ∧
      ∃ hm : ∑ i ∈ I, x i * dStar i ∈
          cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0},
        χ ⟨_, Or.inr hm⟩ = γ
  · obtain ⟨I, xStar, hI_ne, hI_ge, hI_lt, hxStar, hI_col⟩ :=
      exists_strict_chain_of_forall (χB := fun m ↦ χ ⟨m.1, Or.inr m.2⟩) hgood
    exact Or.inl (case1_option1 hk₁ hk_mono hbSeq hα hl_pos hC1_sub
      hC1_mono hI_ne hI_ge hI_lt hxStar hI_col)
  · push Not at hgood
    obtain ⟨p, hp, hbad⟩ := hgood
    exact Or.inr (case2_construction hk₁ hk_mono hk_unbdd hα hl_pos hC2_sub hp hbad)

/-- Full-union restriction of `exists_mono_cube_or_avoid_color`: any `c`-coloring of `A ∪ B`
restricts to `A ∪ (B \ {0})` to yield the same dichotomy. -/
theorem exists_mono_cube_or_avoid_color_of_union
    (c a : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) (k : ℕ → ℕ)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hk_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i)
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i)
    (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
        cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c)) → Fin c) :
    ∃ γ : Fin c,
      (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi).1⟩ = γ))
      ∨
      (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
        ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})
          (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0} ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
          ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})),
            χ ⟨m, Or.inr (Set.union_subset hD hE hm).1⟩ ≠ γ) :=
  exists_mono_cube_or_avoid_color c a hc ha k hk₁ hk_mono hk_unbdd l hl₁ hl_gap
    fun m ↦ χ ⟨m.1, Or.elim m.2 Or.inl (fun h ↦ Or.inr h.1)⟩

/-- For `2 ≤ c`, Option 2 of `exists_mono_cube_or_avoid_color` produces a recoloring
`χ' : ↥(D ∪ (E \ {0})) → Fin (c - 1)` via `(finSuccAboveEquiv γ).symm` together with an injective
color-embedding `ι : Fin (c - 1) → Fin c` avoiding `γ` whose composition recovers `χ`. -/
theorem exists_mono_cube_or_recolor_fin_pred
    (c a : ℕ) (hc : 2 ≤ c) (ha : 1 ≤ a) (k : ℕ → ℕ)
    (hk₁ : 2 ≤ k 1) (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (hk_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i)
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i)
    (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
        (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c) :
    ∃ γ : Fin c,
      (∃ (a' d : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0}),
          (∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, Or.inl (hC hm)⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, Or.inr (hd i hi)⟩ = γ))
      ∨
      (∃ (b : ℕ) (l' : ℕ → ℕ), 1 ≤ b ∧ 0 < l' 1 ∧
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l' j < l' i) ∧
        ∃ (hD : cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})
          (hE : cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0} ⊆
            cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})
          (χ' : ↥(cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin (c - 1))
          (ι : Fin (c - 1) → Fin c),
          Function.Injective ι ∧ (∀ δ, ι δ ≠ γ) ∧
          ∀ m (hm : m ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
              (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})),
            χ ⟨m, Or.inr (Set.union_subset hD hE hm)⟩ = ι (χ' ⟨m, hm⟩)) := by
  obtain ⟨γ, hopt1 | ⟨b, l', hb, hl'₁, hl'_gap, hD, hE, havoid⟩⟩ :=
    exists_mono_cube_or_avoid_color c a (by omega) ha k hk₁ hk_mono hk_unbdd l hl₁ hl_gap χ
  · exact ⟨γ, Or.inl hopt1⟩
  · have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel (by omega)
    let γ' : Fin (c - 1 + 1) := Fin.cast hc1.symm γ
    let eSub : {x : Fin (c - 1 + 1) // x ≠ γ'} ≃ Fin (c - 1) := (finSuccAboveEquiv γ').symm
    let χ' : ↥(cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k t ^ 2) c) ∪
        (cubeUnion (fun _ ↦ 0) l' (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin (c - 1) :=
      fun m ↦ eSub ⟨Fin.cast hc1.symm (χ ⟨m.1, Or.inr (Set.union_subset hD hE m.2)⟩),
        fun heq ↦ havoid m.1 m.2 (Fin.cast_injective hc1.symm heq)⟩
    let ι : Fin (c - 1) → Fin c := fun δ ↦ Fin.cast hc1 (eSub.symm δ).1
    refine ⟨γ, Or.inr ⟨b, l', hb, hl'₁, hl'_gap, hD, hE, χ', ι,
      fun δ₁ δ₂ hδ ↦ eSub.symm.injective (Subtype.ext (Fin.cast_injective hc1 hδ)),
      fun δ hδ ↦ (eSub.symm δ).2 (Fin.cast_injective hc1 hδ), fun m hm ↦ by simp [ι, χ']⟩⟩

end InductiveTheorem

/-! ### 3. Infinitary Brauer--Schur theorem -/

section MainTheorem

private lemma infinitary_brauer_schur_ind {k' : ℕ → ℕ}
    (hk'₁ : 2 ≤ k' 1) (hk'_mono : ∀ i, 1 ≤ i → k' i ≤ k' (i + 1))
    (hk'_unbdd : ∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k' i) :
    ∀ c : ℕ, 1 ≤ c →
      ∀ (a : ℕ), 1 ≤ a → ∀ (l : ℕ → ℕ), 0 < l 1 →
        (∀ i, 2 ≤ i →
          ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k' t ^ 2) c j - 1) * l j < l i) →
        ∀ (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k' t ^ 2) c) ∪
          (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k' t ^ 2) c) \ {0})) → Fin c),
      ∃ (a' d : ℕ → ℕ) (γ : Fin c), (∀ i, 1 ≤ i → 1 ≤ a' i ∧ 1 ≤ d i) ∧
        ∃ (hC : cubeUnion a' d k' ⊆
            cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k' t ^ 2) c) ∪
            (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k' t ^ 2) c) \ {0}))
          (hd : ∀ i, 1 ≤ i →
            d i ∈ cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k' t ^ 2) c) ∪
            (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k' t ^ 2) c) \ {0})),
          (∀ m (hm : m ∈ cubeUnion a' d k'), χ ⟨m, hC hm⟩ = γ) ∧
          (∀ i (hi : 1 ≤ i), χ ⟨d i, hd i hi⟩ = γ) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro a ha l hl₁ hl_gap χ
    obtain ⟨γ, hopt1 | ⟨b, l', _, _, _, hD, hE, havoid⟩⟩ :=
      exists_mono_cube_or_avoid_color 1 a le_rfl ha k' hk'₁ hk'_mono hk'_unbdd l hl₁ hl_gap χ
    · obtain ⟨a', d, had, hC, hd, hmonoC, hmonod⟩ := hopt1
      exact ⟨a', d, γ, had, fun m hm ↦ Or.inl (hC hm), fun i hi ↦ Or.inr (hd i hi),
        hmonoC, hmonod⟩
    · have hb_mem : b ∈ cubeUnion (fun _ ↦ b) l' (vdwTower (fun t ↦ k' t ^ 2) 1) :=
        cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel fun j hj ↦ by
          obtain rfl : j = 1 := by have := Finset.mem_Icc.mp hj; omega
          exact le_trans (by omega) (two_le_vdwTower_sq le_rfl hk'₁ hk'_mono le_rfl))
      exact absurd (Subsingleton.elim _ γ) (havoid b (Or.inl hb_mem))
  | succ c hc ih =>
    intro a ha l hl₁ hl_gap χ
    obtain ⟨γ, hopt1 | ⟨b, l', hb, hl'₁, hl'_gap, hD, hE, χ', ι, _, _, hχ'⟩⟩ :=
      exists_mono_cube_or_recolor_fin_pred (c + 1) a (by omega) ha k'
        hk'₁ hk'_mono hk'_unbdd l hl₁ hl_gap χ
    · obtain ⟨a', d, had, hC, hd, hmonoC, hmonod⟩ := hopt1
      exact ⟨a', d, γ, had, fun m hm ↦ Or.inl (hC hm), fun i hi ↦ Or.inr (hd i hi),
        hmonoC, hmonod⟩
    · let Wc := vdwTower (fun t ↦ k' t ^ 2) c
      let Wc1 := vdwTower (fun t ↦ k' t ^ 2) (c + 1)
      have hW_le : ∀ i, 1 ≤ i → Wc i ≤ Wc1 i := fun i _ ↦
        vdwTower_mono_colors hc (Nat.le_succ c) (fun r hr ↦
          Nat.one_le_pow 2 (k' r) (le_trans (by omega) (two_le_of_mono hk'₁ hk'_mono hr))) i
      have hDc : cubeUnion (fun _ ↦ b) l' Wc ⊆ cubeUnion (fun _ ↦ b) l' Wc1 :=
        cubeUnion_mono_length hW_le
      have hEc : cubeUnion (fun _ ↦ 0) l' Wc \ {0} ⊆ cubeUnion (fun _ ↦ 0) l' Wc1 \ {0} :=
        Set.sdiff_subset_sdiff_left (cubeUnion_mono_length hW_le)
      let χc : ↥(cubeUnion (fun _ ↦ b) l' Wc ∪ (cubeUnion (fun _ ↦ 0) l' Wc \ {0})) → Fin c :=
        fun m ↦ χ' ⟨m.1, Or.elim m.2 (fun hm ↦ Or.inl (hDc hm)) (fun hm ↦ Or.inr (hEc hm))⟩
      obtain ⟨a', d, δ, had, hCc, hdc, hmonoCc, hmonodc⟩ :=
        ih b hb l' hl'₁ (fun i hi ↦ isSparseStepSeq_iff.mp
          ((isSparseStepSeq_of_cond hl'₁ hl'_gap).mono_weights hW_le) i (by omega)) χc
      have hsub_union :
          cubeUnion (fun _ ↦ b) l' Wc ∪ (cubeUnion (fun _ ↦ 0) l' Wc \ {0}) ⊆
            cubeUnion (fun _ ↦ a) l Wc1 ∪ (cubeUnion (fun _ ↦ 0) l Wc1 \ {0}) := fun m hm ↦
        hm.elim (fun h ↦ Or.inr (hD (hDc h))) (fun h ↦ Or.inr (hE (hEc h)))
      have hlift : ∀ {m} (hm : m ∈ cubeUnion (fun _ ↦ b) l' Wc ∪
            (cubeUnion (fun _ ↦ 0) l' Wc \ {0})),
          χ ⟨m, hsub_union hm⟩ = ι (χc ⟨m, hm⟩) := fun {m} hm ↦ by
        have hDE := Or.elim hm (fun h ↦ Or.inl (hDc h)) (fun h ↦ Or.inr (hEc h))
        have hpt : (⟨m, Or.inr (Set.union_subset hD hE hDE)⟩ :
              ↥(cubeUnion (fun _ ↦ a) l Wc1 ∪ (cubeUnion (fun _ ↦ 0) l Wc1 \ {0}))) =
            ⟨m, hsub_union hm⟩ := rfl
        exact hpt ▸ hχ' m hDE
      exact ⟨a', d, ι δ, had, fun m hm ↦ hsub_union (hCc hm), fun i hi ↦ hsub_union (hdc i hi),
        fun m hm ↦ (hlift (hCc hm)).trans (congrArg ι (hmonoCc m hm)),
        fun i hi ↦ (hlift (hdc i hi)).trans (congrArg ι (hmonodc i hi))⟩

/-- **Infinitary Brauer--Schur theorem** (`1`-indexed `ℕ → ℕ` version): for every finite color type
`κ`, every monotone sequence `2 ≤ k 1 ≤ k 2 ≤ ⋯`, and every coloring `χ : ℕ+ → κ`, there exist
a step sequence `d : ℕ → ℕ+` and a color `γ : κ` such that `χ (d i) = γ` for all `1 ≤ i` and, for
every `n ≥ 1`, some shift `aₙ : ℕ+` makes
`{aₙ + ∑ i ∈ Finset.Icc 1 n, x i * d i | x i < k i}` monochromatic with color `γ`. -/
theorem infinitary_brauer_schur_nat {κ : Type*} [Finite κ] (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) (χ : ℕ+ → κ) :
    ∃ (d : ℕ → ℕ+) (γ : κ), (∀ i : ℕ, 1 ≤ i → χ (d i) = γ) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ aₙ : ℕ+, ∀ x : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 n, x i < k i) →
        χ ⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc 1 n, x i * (d i : ℕ), Nat.add_pos_left aₙ.2 _⟩ = γ := by
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hc : 1 ≤ c := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (e (χ 1)).isLt)
  let k' : ℕ → ℕ := fun i ↦ max (k i) (i + 1)
  let W := vdwTower (fun t ↦ k' t ^ 2) c
  obtain ⟨l, hl⟩ := exists_isSparseStepSeq W
  have hmem_pos : ∀ {m : ℕ},
      m ∈ cubeUnion (fun _ ↦ 1) l W ∪ (cubeUnion (fun _ ↦ 0) l W \ {0}) → 1 ≤ m := fun hm ↦
    hm.elim (pos_of_mem_cubeUnion fun _ _ ↦ le_rfl) (fun h ↦ Nat.pos_of_ne_zero h.2)
  obtain ⟨a', d, γ', had, hC, hd, hmonoC, hmonod⟩ :=
    infinitary_brauer_schur_ind (k' := k') (le_trans hk₁ (le_max_left (k 1) (1 + 1)))
      (fun i hi ↦ max_le_max (hk_mono i hi) (by omega))
      (fun M ↦ ⟨M + 1, by omega, le_trans (by omega) (le_max_right (k (M + 1)) _)⟩)
      c hc 1 le_rfl l (hl.pos le_rfl) (fun i hi ↦ isSparseStepSeq_iff.mp hl i (by omega))
      (fun m ↦ e (χ ⟨m.1, hmem_pos m.2⟩))
  let dPlus : ℕ → ℕ+ := fun i ↦ if hi : 1 ≤ i then ⟨d i, (had i hi).2⟩ else 1
  refine ⟨dPlus, e.symm γ', fun i hi ↦ ?_, fun n hn ↦ ?_⟩
  · have hd_eq : dPlus i = ⟨d i, hmem_pos (hd i hi)⟩ := Subtype.ext (by simp [dPlus, hi])
    exact hd_eq ▸ (e.symm_apply_eq.mpr (hmonod i hi).symm).symm
  · let aₙ : ℕ+ := ⟨a' n, (had n hn).1⟩
    refine ⟨aₙ, fun x hx ↦ ?_⟩
    have hx' : ∀ i ∈ Finset.Icc 1 n, x i < k' i := fun i hi ↦
      lt_of_lt_of_le (hx i hi) (le_max_left (k i) (i + 1))
    have hsum : ∑ i ∈ Finset.Icc 1 n, x i * (dPlus i : ℕ) = ∑ i ∈ Finset.Icc 1 n, x i * d i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [dPlus, (Finset.mem_Icc.mp hi).1]
    let m : ℕ := a' n + ∑ i ∈ Finset.Icc 1 n, x i * d i
    have hm : m ∈ cubeUnion a' d k' :=
      cubeLevel_subset_cubeUnion hn (mem_cubeLevel_iff.mpr ⟨x, hx', rfl⟩)
    have hpt : (⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc 1 n, x i * (dPlus i : ℕ),
        Nat.add_pos_left aₙ.2 _⟩ : ℕ+) = ⟨m, hmem_pos (hC hm)⟩ :=
      Subtype.ext (by simp [aₙ, m, hsum])
    exact hpt ▸ (e.symm_apply_eq.mpr (hmonoC m hm).symm).symm

/-- **Infinitary Brauer--Schur theorem** on `ℕ+`: for every finite color type `κ`, every monotone
sequence `k : ℕ+ → ℕ` with `2 ≤ k 1`, and every coloring `χ : ℕ+ → κ`, there exist `d : ℕ+ → ℕ+`
and a color `γ : κ` such that `{d i | i : ℕ+}` and, for every `n : ℕ+`, some cube
`{aₙ + ∑ i ∈ Finset.Icc 1 n, x i * d i | x i < k i}` are all monochromatic with color `γ`. -/
theorem infinitary_brauer_schur {κ : Type*} [Finite κ] (k : ℕ+ → ℕ)
    (hk₁ : 2 ≤ k 1) (hk_mono : Monotone k) (χ : ℕ+ → κ) :
    ∃ (d : ℕ+ → ℕ+) (γ : κ), (∀ i : ℕ+, χ (d i) = γ) ∧
      ∀ n : ℕ+, ∃ aₙ : ℕ+, ∀ x : ℕ+ → ℕ, (∀ i ≤ n, x i < k i) →
        χ ⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc (1 : ℕ+) n, x i * (d i : ℕ),
          Nat.add_pos_left aₙ.2 _⟩ = γ := by
  let kNat : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i then k ⟨i, hi⟩ else 2
  have hkNat_1 : 2 ≤ kNat 1 := by simpa [kNat] using hk₁
  have hkNat_mono : ∀ i, 1 ≤ i → kNat i ≤ kNat (i + 1) := fun i hi ↦ by
    simp only [kNat, hi, ↓reduceDIte, show 1 ≤ i + 1 by omega]
    exact hk_mono (Subtype.mk_le_mk.mpr (by omega))
  obtain ⟨dNat, γ, hmono_d, hmono_cube⟩ :=
    infinitary_brauer_schur_nat kNat hkNat_1 hkNat_mono χ
  let d : ℕ+ → ℕ+ := fun i ↦ dNat (i : ℕ)
  refine ⟨d, γ, fun i ↦ hmono_d (i : ℕ) i.2, fun n ↦ ?_⟩
  obtain ⟨aₙ, haₙ⟩ := hmono_cube (n : ℕ) n.2
  refine ⟨aₙ, fun x hx ↦ ?_⟩
  let xNat : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i then x ⟨i, hi⟩ else 0
  have hxNat : ∀ i ∈ Finset.Icc 1 (n : ℕ), xNat i < kNat i := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    simp only [xNat, kNat, hi'.1, ↓reduceDIte]
    exact hx ⟨i, hi'.1⟩ (Subtype.mk_le_mk.mpr hi'.2)
  have hsum :
      ∑ i ∈ Finset.Icc (1 : ℕ+) n, x i * (d i : ℕ) =
        ∑ i ∈ Finset.Icc 1 (n : ℕ), xNat i * (dNat i : ℕ) :=
    Finset.sum_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨i.2, Subtype.mk_le_mk.mp (Finset.mem_Icc.mp hi).2⟩)
      (fun _ _ _ _ heq ↦ PNat.coe_injective heq)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_Icc.mp hj).1⟩,
        Finset.mem_Icc.mpr ⟨Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hj).1,
          Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hj).2⟩, rfl⟩)
      (fun i _ ↦ by simp only [xNat, d, show 1 ≤ (i : ℕ) from i.2, ↓reduceDIte]; rfl)
  have hpt :
      (⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc (1 : ℕ+) n, x i * (d i : ℕ),
        Nat.add_pos_left aₙ.2 _⟩ : ℕ+) =
        ⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc 1 (n : ℕ), xNat i * (dNat i : ℕ),
          Nat.add_pos_left aₙ.2 _⟩ := Subtype.ext (by simp [hsum])
  exact hpt ▸ haₙ xNat hxNat

end MainTheorem

/-! ### 4. Intended-domain joint non-vacuity check -/

section NonVacuity

/-- Concrete intended-domain joint non-vacuity witness for `exists_mono_cube_or_avoid_color`:
`c = 2`, `a = 1`, `k i = i + 1`, an even sparse step sequence `l`, and a surjective `2`-coloring
`χ` of `A ∪ (B \ {0})` jointly satisfy every hypothesis of `exists_mono_cube_or_avoid_color`. -/
theorem exists_joint_thm_inductive_instance :
    ∃ (c a : ℕ) (k l : ℕ → ℕ)
      (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower (fun t ↦ k t ^ 2) c) ∪
          (cubeUnion (fun _ ↦ 0) l (vdwTower (fun t ↦ k t ^ 2) c) \ {0})) → Fin c),
      c = 2 ∧ a = 1 ∧ k = (fun i ↦ i + 1) ∧
      1 ≤ c ∧ 1 ≤ a ∧ 2 ≤ k 1 ∧
      (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      (∀ M : ℕ, ∃ i : ℕ, 1 ≤ i ∧ M ≤ k i) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i →
        ∑ j ∈ Finset.Ico 1 i, (vdwTower (fun t ↦ k t ^ 2) c j - 1) * l j < l i) ∧
      Function.Surjective χ := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let W := vdwTower (fun t ↦ k t ^ 2) 2
  obtain ⟨l, hl, hl_even⟩ := exists_even_isSparseStepSeq W
  have hk₁ : 2 ≤ k 1 := by dsimp [k]; omega
  have hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1) := fun i _ ↦ by dsimp [k]; omega
  have hm1_A : 1 ∈ cubeUnion (fun _ ↦ 1) l W :=
    cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel fun j hj ↦ by
      obtain rfl : j = 1 := by have := Finset.mem_Icc.mp hj; omega
      exact le_trans (by omega) (two_le_vdwTower_sq (by omega) hk₁ hk_mono le_rfl))
  have hl1_B : l 1 ∈ cubeUnion (fun _ ↦ 0) l W \ {0} :=
    singleton_step_mem_cubeUnion_zero_diff le_rfl (hl.pos le_rfl)
      (fun _ hj ↦ two_le_vdwTower_sq (by omega) hk₁ hk_mono hj)
  have hl1_ne1 : l 1 ≠ 1 := by obtain ⟨r, hr⟩ := hl_even 1 le_rfl; omega
  let χ : ↥(cubeUnion (fun _ ↦ 1) l W ∪ (cubeUnion (fun _ ↦ 0) l W \ {0})) → Fin 2 :=
    fun m ↦ if m.1 = 1 then 0 else 1
  refine ⟨2, 1, k, l, χ, rfl, rfl, rfl, by omega, le_rfl, hk₁, hk_mono,
    fun M ↦ ⟨M + 1, by omega, by dsimp [k]; omega⟩, hl.pos le_rfl,
    fun i hi ↦ isSparseStepSeq_iff.mp hl i (by omega), ?_⟩
  rintro ⟨_ | _ | n, hn⟩
  · exact ⟨⟨1, Or.inl hm1_A⟩, by simp [χ]⟩
  · exact ⟨⟨l 1, Or.inr hl1_B⟩, by simp [χ, hl1_ne1]⟩
  · omega

end NonVacuity

end Papers.arxiv_2305_08403
