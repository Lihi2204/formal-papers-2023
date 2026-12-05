module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.LCantorvalCriterion

import TauCeti.Topology.ConnectedComponents

/-!
# Right-Half Cantorval Building Blocks (`arXiv:2312.13047`, Section 4)

This module constructs the compact real building block `rightHalfCantorval ⊆ [0, 1]`, obtained by
removing only the left open halves of the ternary Cantor middle-third gaps:

- `leftHalfGapStage`, `rightHalfIntervalStage`, `rightHalfCantorval`: recursive stages and the
  compact subset of `[0, 1]` whose trivial components include `{0}` and `{1}`, whose nontrivial
  components are all `[m, v]` with unique left free endpoint `m`, and every nonempty clopen subset
  of which contains a nontrivial component with a unique free endpoint.
- `rightHalfCantorval_noFreeEndpointComponents`: `rightHalfCantorval` has zero nontrivial
  components without free endpoints (`noFreeEndpointComponents ↥rightHalfCantorval = ∅`).

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 4, Lemma 16 (lines 480--495): right-half Cantorval building blocks and gap packings.

## Formalization notes

See `Papers/arxiv-2312.13047/OrdinalRealization.lean` and `README.md#formalization-notes` for
the Section 4 line 494 remark that an `L`-Cantorval cannot have a trivial minimum component,
whereas a compact real set like `rightHalfCantorval` (satisfying Theorem 9 (`\label{thm11}`) with
trivial endpoints `0` and `1`) supplies the exact intended building block.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Left-half gap stages and `rightHalfCantorval` -/

section RightHalfCantorvalDefs

/-- Stage-$n$ left-half open intervals removed from $[0, 1]$: `leftHalfGapStage 0 = ∅`,
`leftHalfGapStage 1 = (1/3, 1/2)`, and `leftHalfGapStage (n + 2)` is the union of its left and
right ternary rescalings. -/
noncomputable def leftHalfGapStage : ℕ → Set ℝ
  | 0 => ∅
  | 1 => Ioo (1 / 3 : ℝ) (1 / 2)
  | n + 2 =>
      (fun x : ℝ ↦ x / 3) '' leftHalfGapStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' leftHalfGapStage (n + 1)

@[simp, grind =]
lemma leftHalfGapStage_zero : leftHalfGapStage 0 = ∅ := rfl

@[simp, grind =]
lemma leftHalfGapStage_one : leftHalfGapStage 1 = Ioo (1 / 3 : ℝ) (1 / 2) := rfl

@[simp, grind =]
lemma leftHalfGapStage_add_two (n : ℕ) :
    leftHalfGapStage (n + 2) =
      (fun x : ℝ ↦ x / 3) '' leftHalfGapStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' leftHalfGapStage (n + 1) := rfl

/-- Stage-$n$ closed right-half intervals kept inside `[0, 1]`: `rightHalfIntervalStage 0 = ∅`,
`rightHalfIntervalStage 1 = [1/2, 2/3]`, and `rightHalfIntervalStage (n + 2)` is the union of its
ternary rescalings. -/
noncomputable def rightHalfIntervalStage : ℕ → Set ℝ
  | 0 => ∅
  | 1 => Icc (1 / 2 : ℝ) (2 / 3)
  | n + 2 =>
      (fun x : ℝ ↦ x / 3) '' rightHalfIntervalStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' rightHalfIntervalStage (n + 1)

@[simp, grind =]
lemma rightHalfIntervalStage_zero : rightHalfIntervalStage 0 = ∅ := rfl

@[simp, grind =]
lemma rightHalfIntervalStage_one : rightHalfIntervalStage 1 = Icc (1 / 2 : ℝ) (2 / 3) := rfl

@[simp, grind =]
lemma rightHalfIntervalStage_add_two (n : ℕ) :
    rightHalfIntervalStage (n + 2) =
      (fun x : ℝ ↦ x / 3) '' rightHalfIntervalStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' rightHalfIntervalStage (n + 1) := rfl

/-- Compact subset of `[0, 1]` obtained by removing only the left open halves `leftHalfGapStage n`
of the ternary Cantor middle-third gaps. -/
noncomputable def rightHalfCantorval : Set ℝ :=
  Icc (0 : ℝ) 1 \ ⋃ n : ℕ, leftHalfGapStage n

lemma rightHalfCantorval_def :
    rightHalfCantorval = Icc (0 : ℝ) 1 \ ⋃ n : ℕ, leftHalfGapStage n := rfl

@[simp, grind =]
lemma mem_rightHalfCantorval_iff {x : ℝ} :
    x ∈ rightHalfCantorval ↔ x ∈ Icc (0 : ℝ) 1 ∧ ∀ n : ℕ, x ∉ leftHalfGapStage n := by
  simp [rightHalfCantorval]

end RightHalfCantorvalDefs

end Papers.arxiv_2312_13047

public section

namespace Papers.arxiv_2312_13047

section RightHalfCantorvalProps

lemma leftHalfGapStage_subset_cantorGapStage :
    ∀ n : ℕ, leftHalfGapStage n ⊆ cantorGapStage n
  | 0 => Subset.rfl
  | 1 => fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  | n + 2 => by
    rw [leftHalfGapStage_add_two, cantorGapStage_add_two]
    exact union_subset
      ((image_mono (leftHalfGapStage_subset_cantorGapStage (n + 1))).trans subset_union_left)
      ((image_mono (leftHalfGapStage_subset_cantorGapStage (n + 1))).trans subset_union_right)

lemma leftHalfGapStage_subset_Ioo : ∀ n : ℕ, leftHalfGapStage n ⊆ Ioo (0 : ℝ) 1
  | 0 => empty_subset _
  | 1 => fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | n + 2 => by
    rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hy01 := leftHalfGapStage_subset_Ioo (n + 1) hy
      exact ⟨by linarith [hy01.1], by linarith [hy01.2]⟩
    · have hy01 := leftHalfGapStage_subset_Ioo (n + 1) hy
      exact ⟨by linarith [hy01.1], by linarith [hy01.2]⟩

lemma rightHalfIntervalStage_subset_Ioo : ∀ n : ℕ, rightHalfIntervalStage n ⊆ Ioo (0 : ℝ) 1
  | 0 => empty_subset _
  | 1 => fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  | n + 2 => by
    rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hy01 := rightHalfIntervalStage_subset_Ioo (n + 1) hy
      exact ⟨by linarith [hy01.1], by linarith [hy01.2]⟩
    · have hy01 := rightHalfIntervalStage_subset_Ioo (n + 1) hy
      exact ⟨by linarith [hy01.1], by linarith [hy01.2]⟩

lemma isOpen_leftHalfGapStage : ∀ n : ℕ, IsOpen (leftHalfGapStage n)
  | 0 => isOpen_empty
  | 1 => isOpen_Ioo
  | n + 2 => by
    rw [leftHalfGapStage_add_two]
    let f := Homeomorph.mulLeft₀ (1 / 3 : ℝ) (by norm_num)
    let g := (Homeomorph.addLeft (2 : ℝ)).trans f
    have hf : (fun x : ℝ ↦ x / 3) '' leftHalfGapStage (n + 1) =
        f '' leftHalfGapStage (n + 1) := by ext y; simp [f, div_eq_inv_mul]
    have hg : (fun x : ℝ ↦ (2 + x) / 3) '' leftHalfGapStage (n + 1) =
        g '' leftHalfGapStage (n + 1) := by ext y; simp [g, f, div_eq_inv_mul]
    rw [hf, hg]
    exact (f.isOpenMap _ (isOpen_leftHalfGapStage (n + 1))).union
      (g.isOpenMap _ (isOpen_leftHalfGapStage (n + 1)))

/-- `rightHalfCantorval` is a compact subset of $\mathbb{R}$. -/
theorem isCompact_rightHalfCantorval : IsCompact rightHalfCantorval :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.sdiff (isOpen_iUnion isOpen_leftHalfGapStage))
    fun _ hx ↦ (mem_rightHalfCantorval_iff.mp hx).1

lemma cantorSet_subset_rightHalfCantorval : cantorSet ⊆ rightHalfCantorval := fun x hx ↦
  mem_rightHalfCantorval_iff.mpr ⟨cantorSet_subset_unitInterval hx, fun n hmem ↦ by
    rcases n with _ | n
    · exact hmem
    · have hgap := leftHalfGapStage_subset_cantorGapStage (n + 1) hmem
      rw [cantorGapStage_eq_sdiff] at hgap
      exact hgap.2 (mem_iInter.mp hx (n + 1))⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

lemma zero_mem_rightHalfCantorval : (0 : ℝ) ∈ rightHalfCantorval :=
  cantorSet_subset_rightHalfCantorval zero_mem_cantorSet

lemma one_mem_rightHalfCantorval : (1 : ℝ) ∈ rightHalfCantorval :=
  cantorSet_subset_rightHalfCantorval one_mem_cantorSet

lemma disjoint_leftHalfGapStage_rightHalfIntervalStage :
    ∀ m n : ℕ, Disjoint (leftHalfGapStage m) (rightHalfIntervalStage n)
  | _, 0 => disjoint_empty _
  | 0, _ + 1 => empty_disjoint _
  | 1, 1 => disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2.1
  | 1, n + 2 => disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx2 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have hy01 := rightHalfIntervalStage_subset_Ioo (n + 1) hy
        linarith [hx1.1, hy01.2]
      · have hy01 := rightHalfIntervalStage_subset_Ioo (n + 1) hy
        linarith [hx1.2, hy01.1]
  | m + 2, 1 => disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have hy01 := leftHalfGapStage_subset_Ioo (m + 1) hy
        linarith [hx2.1, hy01.2]
      · have hy01 := leftHalfGapStage_subset_Ioo (m + 1) hy
        linarith [hx2.2, hy01.1]
  | m + 2, n + 2 => disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx1 with ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ <;>
        rcases hx2 with ⟨y₂, hy₂, hxy⟩ | ⟨y₂, hy₂, hxy⟩
      · exact (disjoint_leftHalfGapStage_rightHalfIntervalStage (m + 1) (n + 1)).notMem_of_mem_left
          hy₁ ((show y₁ = y₂ by linarith) ▸ hy₂)
      · have h1 := leftHalfGapStage_subset_Ioo (m + 1) hy₁
        have h2 := rightHalfIntervalStage_subset_Ioo (n + 1) hy₂
        linarith [h1.2, h2.1]
      · have h1 := leftHalfGapStage_subset_Ioo (m + 1) hy₁
        have h2 := rightHalfIntervalStage_subset_Ioo (n + 1) hy₂
        linarith [h1.1, h2.2]
      · exact (disjoint_leftHalfGapStage_rightHalfIntervalStage (m + 1) (n + 1)).notMem_of_mem_left
          hy₁ ((show y₁ = y₂ by linarith) ▸ hy₂)

lemma rightHalfIntervalStage_subset_rightHalfCantorval (n : ℕ) :
    rightHalfIntervalStage n ⊆ rightHalfCantorval := fun x hx ↦ by
  refine mem_rightHalfCantorval_iff.mpr ⟨?_, fun m hm ↦ ?_⟩
  · rcases n with _ | n
    · cases hx
    · have h01 := rightHalfIntervalStage_subset_Ioo (n + 1) hx
      exact ⟨h01.1.le, h01.2.le⟩
  · exact (disjoint_leftHalfGapStage_rightHalfIntervalStage m n).notMem_of_mem_left hm hx

lemma cantorGapStage_subset_leftHalf_union_rightHalf :
    ∀ n : ℕ, cantorGapStage (n + 1) ⊆ leftHalfGapStage (n + 1) ∪ rightHalfIntervalStage (n + 1)
  | 0 => fun x hx ↦ by
      rw [cantorGapStage_one] at hx
      by_cases hx_lt : x < 1 / 2
      · exact Or.inl ⟨hx.1, hx_lt⟩
      · exact Or.inr ⟨not_lt.mp hx_lt, hx.2.le⟩
  | n + 1 => fun x hx ↦ by
      rw [cantorGapStage_add_two] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rcases cantorGapStage_subset_leftHalf_union_rightHalf n hy with hyL | hyR
        · exact Or.inl (Or.inl ⟨y, hyL, rfl⟩)
        · exact Or.inr (Or.inl ⟨y, hyR, rfl⟩)
      · rcases cantorGapStage_subset_leftHalf_union_rightHalf n hy with hyL | hyR
        · exact Or.inl (Or.inr ⟨y, hyL, rfl⟩)
        · exact Or.inr (Or.inr ⟨y, hyR, rfl⟩)

lemma rightHalfCantorval_mem_sdiff_cantorSet {x : ℝ} (hx : x ∈ rightHalfCantorval)
    (hxC : x ∉ cantorSet) : ∃ n : ℕ, x ∈ rightHalfIntervalStage (n + 1) := by
  have hex : ∃ n : ℕ, x ∉ preCantorSet n := by simpa [cantorSet] using hxC
  classical
  have h0 : x ∈ preCantorSet 0 := preCantorSet_zero ▸ (mem_rightHalfCantorval_iff.mp hx).1
  have hne0 : Nat.find hex ≠ 0 := fun h ↦ by
    have hsp := Nat.find_spec hex; rw [h] at hsp; exact hsp h0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hmem : x ∈ cantorGapStage (m + 1) := by
    rw [cantorGapStage_eq_sdiff]
    refine ⟨not_not.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m)), ?_⟩
    have hsp := Nat.find_spec hex; rwa [hm] at hsp
  rcases cantorGapStage_subset_leftHalf_union_rightHalf m hmem with hL | hR
  · exact absurd hL ((mem_rightHalfCantorval_iff.mp hx).2 (m + 1))
  · exact ⟨m, hR⟩

private lemma cantorSet_thirds {x : ℝ} (hx : x ∈ cantorSet) :
    x / 3 ∈ cantorSet ∧ (2 + x) / 3 ∈ cantorSet := by
  refine ⟨?_, ?_⟩
  · rw [cantorSet_eq_union_halves]
    exact Or.inl ⟨x, hx, rfl⟩
  · rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨x, hx, rfl⟩

private lemma leftHalfGapStage_pow_scale {k : ℕ} {x : ℝ} (hx : x ∈ leftHalfGapStage 1) :
    x / (3 : ℝ) ^ k ∈ leftHalfGapStage (k + 1) ∧
      1 - (1 - x) / (3 : ℝ) ^ k ∈ leftHalfGapStage (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [leftHalfGapStage_add_two]
      refine Or.inl ⟨x / (3 : ℝ) ^ k, ih.1, by rw [pow_succ]; ring⟩
    · rw [leftHalfGapStage_add_two]
      refine Or.inr ⟨1 - (1 - x) / (3 : ℝ) ^ k, ih.2, by rw [pow_succ]; ring⟩

private lemma cantorSet_pow_scale (k : ℕ) : (1 : ℝ) / (3 : ℝ) ^ k ∈ cantorSet := by
  induction k with
  | zero => simpa using one_mem_cantorSet
  | succ k ih =>
    have h := (cantorSet_thirds ih).1
    rwa [div_div, ← pow_succ] at h

private lemma exists_affine_block_of_rightHalfIntervalStage :
    ∀ (n : ℕ) {x : ℝ}, x ∈ rightHalfIntervalStage (n + 1) →
      ∃ a b : ℝ, a < b ∧ b ≤ 1 ∧ b - a = (1 / 3 : ℝ) ^ n ∧
        x ∈ Icc (a + (b - a) * (1 / 2)) (a + (b - a) * (2 / 3)) ∧
        (∀ y ∈ Ioo (1 / 3 : ℝ) (1 / 2), a + (b - a) * y ∈ leftHalfGapStage (n + 1)) ∧
        (∀ y ∈ Icc (1 / 2 : ℝ) (2 / 3), a + (b - a) * y ∈ rightHalfIntervalStage (n + 1)) ∧
        (∀ k : ℕ, ∀ y ∈ leftHalfGapStage k, a + (b - a) * y ∈ leftHalfGapStage (n + k)) ∧
        (∀ y ∈ cantorSet, a + (b - a) * y ∈ cantorSet)
  | 0, x, hx => ⟨0, 1, zero_lt_one, le_rfl, by norm_num, by simpa using hx,
      fun y hy ↦ by simpa using hy, fun y hy ↦ by simpa using hy,
      fun k y hy ↦ by simpa using hy, fun y hy ↦ by simpa using hy⟩
  | n + 1, x, hx => by
      rw [rightHalfIntervalStage_add_two] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · obtain ⟨a, b, hab, hb1, hlen, hy_mem, hL, hR, hLk, hC⟩ :=
          exists_affine_block_of_rightHalfIntervalStage n hy
        refine ⟨a / 3, b / 3, by linarith, by linarith,
          by rw [pow_succ]; linarith, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> linarith [hy_mem.1, hy_mem.2]
        · intro z hz
          rw [leftHalfGapStage_add_two]
          refine Or.inl ⟨a + (b - a) * z, hL z hz, by ring⟩
        · intro z hz
          rw [rightHalfIntervalStage_add_two]
          refine Or.inl ⟨a + (b - a) * z, hR z hz, by ring⟩
        · intro k z hz
          rcases k with _ | k
          · cases hz
          · have hm : n + 1 + (k + 1) = (n + k) + 2 := by omega
            have hm1 : n + (k + 1) = (n + k) + 1 := by omega
            rw [hm, leftHalfGapStage_add_two]
            exact Or.inl ⟨a + (b - a) * z, hm1 ▸ hLk (k + 1) z hz, by ring⟩
        · intro z hz
          rw [show a / 3 + (b / 3 - a / 3) * z = (a + (b - a) * z) / 3 by ring]
          exact (cantorSet_thirds (hC z hz)).1
      · obtain ⟨a, b, hab, hb1, hlen, hy_mem, hL, hR, hLk, hC⟩ :=
          exists_affine_block_of_rightHalfIntervalStage n hy
        refine ⟨(2 + a) / 3, (2 + b) / 3, by linarith, by linarith,
          by rw [pow_succ]; linarith, ?_, ?_, ?_, ?_, ?_⟩
        · constructor <;> linarith [hy_mem.1, hy_mem.2]
        · intro z hz
          rw [leftHalfGapStage_add_two]
          refine Or.inr ⟨a + (b - a) * z, hL z hz, by ring⟩
        · intro z hz
          rw [rightHalfIntervalStage_add_two]
          refine Or.inr ⟨a + (b - a) * z, hR z hz, by ring⟩
        · intro k z hz
          rcases k with _ | k
          · cases hz
          · have hm : n + 1 + (k + 1) = (n + k) + 2 := by omega
            have hm1 : n + (k + 1) = (n + k) + 1 := by omega
            rw [hm, leftHalfGapStage_add_two]
            exact Or.inr ⟨a + (b - a) * z, hm1 ▸ hLk (k + 1) z hz, by ring⟩
        · intro z hz
          rw [show (2 + a) / 3 + ((2 + b) / 3 - (2 + a) / 3) * z =
            (2 + (a + (b - a) * z)) / 3 by ring]
          exact (cantorSet_thirds (hC z hz)).2

private lemma exists_affine_block_of_preCantorSet :
    ∀ (n : ℕ) {x : ℝ}, x ∈ preCantorSet n →
      ∃ a b : ℝ, x ∈ Icc a b ∧ b - a = (1 / 3 : ℝ) ^ n ∧
        ∀ y ∈ Icc (1 / 2 : ℝ) (2 / 3), a + (b - a) * y ∈ rightHalfIntervalStage (n + 1)
  | 0, x, hx => ⟨0, 1, preCantorSet_zero ▸ hx, by norm_num, fun y hy ↦ by simpa using hy⟩
  | n + 1, x, hx => by
      rw [preCantorSet_succ] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · obtain ⟨a, b, hy_mem, hlen, hR⟩ := exists_affine_block_of_preCantorSet n hy
        refine ⟨a / 3, b / 3, ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩,
          by rw [pow_succ]; linarith, fun z hz ↦ ?_⟩
        rw [rightHalfIntervalStage_add_two]
        exact Or.inl ⟨a + (b - a) * z, hR z hz, by ring⟩
      · obtain ⟨a, b, hy_mem, hlen, hR⟩ := exists_affine_block_of_preCantorSet n hy
        refine ⟨(2 + a) / 3, (2 + b) / 3, ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩,
          by rw [pow_succ]; linarith, fun z hz ↦ ?_⟩
        rw [rightHalfIntervalStage_add_two]
        exact Or.inr ⟨a + (b - a) * z, hR z hz, by ring⟩

lemma connectedComponentIn_rightHalfCantorval_zero :
    connectedComponentIn rightHalfCantorval 0 = {0} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr
    (mem_connectedComponentIn zero_mem_rightHalfCantorval))
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne
    ((mem_rightHalfCantorval_iff.mp (connectedComponentIn_subset _ _ hx)).1.1) (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 3 : ℝ) < 1 by norm_num)
  have hgap : (2 / 5 : ℝ) / (3 : ℝ) ^ k ∈ leftHalfGapStage (k + 1) :=
    (leftHalfGapStage_pow_scale (k := k) (x := 2 / 5) ⟨by norm_num, by norm_num⟩).1
  have hnot : (2 / 5 : ℝ) / (3 : ℝ) ^ k ∉ rightHalfCantorval := fun h ↦
    (mem_rightHalfCantorval_iff.mp h).2 (k + 1) hgap
  have hlt_pow : (2 / 5 : ℝ) / (3 : ℝ) ^ k < (1 / 3 : ℝ) ^ k := by
    have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, div_lt_iff₀ hpow]
    have : (3 : ℝ) ^ k * ((3 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ hpow.ne'
    linarith
  have hord : (2 / 5 : ℝ) / (3 : ℝ) ^ k ∈ Icc (0 : ℝ) x := ⟨by positivity, (hlt_pow.trans hk).le⟩
  exact hnot (connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.ordConnected.out
      (mem_connectedComponentIn zero_mem_rightHalfCantorval) hx hord))

lemma connectedComponentIn_rightHalfCantorval_one :
    connectedComponentIn rightHalfCantorval 1 = {1} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr
    (mem_connectedComponentIn one_mem_rightHalfCantorval))
  by_contra hne
  have hlt : x < 1 := lt_of_le_of_ne
    ((mem_rightHalfCantorval_iff.mp (connectedComponentIn_subset _ _ hx)).1.2) hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (show (1 / 3 : ℝ) < 1 by norm_num)
  have hgap : 1 - (1 - (2 / 5 : ℝ)) / (3 : ℝ) ^ k ∈ leftHalfGapStage (k + 1) :=
    (leftHalfGapStage_pow_scale (k := k) (x := 2 / 5) ⟨by norm_num, by norm_num⟩).2
  have hnot : 1 - (3 / 5 : ℝ) / (3 : ℝ) ^ k ∉ rightHalfCantorval := fun h ↦
    (mem_rightHalfCantorval_iff.mp h).2 (k + 1) (by convert hgap using 1; ring)
  have hlt_pow : (3 / 5 : ℝ) / (3 : ℝ) ^ k < (1 / 3 : ℝ) ^ k := by
    have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, div_lt_iff₀ hpow]
    have : (3 : ℝ) ^ k * ((3 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ hpow.ne'
    linarith
  have hord : 1 - (3 / 5 : ℝ) / (3 : ℝ) ^ k ∈ Icc x (1 : ℝ) :=
    ⟨by linarith [hlt_pow, hk], sub_le_self 1 (by positivity)⟩
  exact hnot (connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.ordConnected.out
      hx (mem_connectedComponentIn one_mem_rightHalfCantorval) hord))

private lemma exists_interval_unique_free_of_stage {n : ℕ} {x : ℝ}
    (hx : x ∈ rightHalfIntervalStage (n + 1)) :
    ∃ m v : ℝ, m < v ∧ connectedComponentIn rightHalfCantorval x = Icc m v ∧
      Icc m v ∈ intervalsOf rightHalfCantorval ∧
      IsRealFreeEndpoint rightHalfCantorval (Icc m v) m ∧
      ¬ IsRealFreeEndpoint rightHalfCantorval (Icc m v) v := by
  obtain ⟨a, b, hab, _, _, hx_mem, hL, hR, hLk, hC⟩ :=
    exists_affine_block_of_rightHalfIntervalStage n hx
  let m : ℝ := a + (b - a) * (1 / 2)
  let v : ℝ := a + (b - a) * (2 / 3)
  have hmv : m < v := by dsimp only [m, v]; linarith
  have hIcc_sub : Icc m v ⊆ rightHalfCantorval := fun y hy ↦ by
    have hpos : 0 < b - a := sub_pos.mpr hab
    let z := (y - a) / (b - a)
    have hz_cc : z ∈ Icc (1 / 2 : ℝ) (2 / 3) := ⟨by
      rw [le_div_iff₀ hpos]; dsimp only [m] at hy; linarith [hy.1], by
      rw [div_le_iff₀ hpos]; dsimp only [v] at hy; linarith [hy.2]⟩
    have hy_eq : a + (b - a) * z = y := by dsimp only [z]; field_simp [hpos.ne']; ring
    exact rightHalfIntervalStage_subset_rightHalfCantorval (n + 1) (hy_eq ▸ hR z hz_cc)
  have hleft_gap : Ioo (a + (b - a) * (1 / 3)) m ⊆ rightHalfCantorvalᶜ := fun y hy hmem ↦ by
    have hpos : 0 < b - a := sub_pos.mpr hab
    let z := (y - a) / (b - a)
    have hz_oo : z ∈ Ioo (1 / 3 : ℝ) (1 / 2) := ⟨by
      rw [lt_div_iff₀ hpos]; dsimp only [m] at hy; linarith [hy.1], by
      rw [div_lt_iff₀ hpos]; dsimp only [m] at hy; linarith [hy.2]⟩
    have hy_eq : a + (b - a) * z = y := by dsimp only [z]; field_simp [hpos.ne']; ring
    exact (mem_rightHalfCantorval_iff.mp hmem).2 (n + 1) (hy_eq ▸ hL z hz_oo)
  have hv_acc_compl : ∀ δ > 0, (Ioo v (v + δ) ∩ rightHalfCantorvalᶜ).Nonempty := fun δ hδ ↦ by
    have hpos : 0 < b - a := sub_pos.mpr hab
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hpos) (show (1 / 3 : ℝ) < 1 by norm_num)
    let t : ℝ := (2 + (2 / 5 : ℝ) / (3 : ℝ) ^ k) / 3
    have ht_gap : t ∈ leftHalfGapStage (k + 2) := by
      rw [leftHalfGapStage_add_two]
      exact Or.inr ⟨(2 / 5 : ℝ) / (3 : ℝ) ^ k,
        (leftHalfGapStage_pow_scale (k := k) (x := 2 / 5) ⟨by norm_num, by norm_num⟩).1, rfl⟩
    let w : ℝ := a + (b - a) * t
    have hw_gt : v < w := by
      dsimp only [v, w, t]
      have : (0 : ℝ) < (2 / 5 : ℝ) / (3 : ℝ) ^ k / 3 := by positivity
      nlinarith
    have hw_lt : w < v + δ := by
      dsimp only [v, w, t]
      have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
      have h1 : (2 / 5 : ℝ) / (3 : ℝ) ^ k / 3 < (1 / 3 : ℝ) ^ k := by
        rw [show (2 / 5 : ℝ) / (3 : ℝ) ^ k / 3 = (2 / 15) * (1 / 3 : ℝ) ^ k by
          rw [one_div, inv_pow]; ring]
        linarith
      rw [lt_div_iff₀ hpos] at hk
      nlinarith
    refine ⟨w, ⟨hw_gt, hw_lt⟩, fun hw ↦
      (mem_rightHalfCantorval_iff.mp hw).2 (n + (k + 2)) (hLk (k + 2) t ht_gap)⟩
  have hv_acc_cantor : ∀ δ > 0, (Ioo v (v + δ) ∩ rightHalfCantorval).Nonempty := fun δ hδ ↦ by
    have hpos : 0 < b - a := sub_pos.mpr hab
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hpos) (show (1 / 3 : ℝ) < 1 by norm_num)
    let t : ℝ := (2 + (1 : ℝ) / (3 : ℝ) ^ k) / 3
    have ht_C : t ∈ cantorSet := (cantorSet_thirds (cantorSet_pow_scale k)).2
    let w : ℝ := a + (b - a) * t
    have hw_gt : v < w := by
      dsimp only [v, w, t]
      have : (0 : ℝ) < (1 : ℝ) / (3 : ℝ) ^ k / 3 := by positivity
      nlinarith
    have hw_lt : w < v + δ := by
      dsimp only [v, w, t]
      have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
      have h1 : (1 : ℝ) / (3 : ℝ) ^ k / 3 < (1 / 3 : ℝ) ^ k := by
        rw [one_div ((3 : ℝ) ^ k), ← inv_pow, ← one_div]
        linarith
      rw [lt_div_iff₀ hpos] at hk
      nlinarith
    exact ⟨w, ⟨hw_gt, hw_lt⟩, cantorSet_subset_rightHalfCantorval (hC t ht_C)⟩
  have hcomp_eq : connectedComponentIn rightHalfCantorval x = Icc m v := by
    refine Subset.antisymm (fun y hy ↦ ⟨?_, ?_⟩)
      (isPreconnected_Icc.subset_connectedComponentIn hx_mem hIcc_sub)
    · by_contra hlt
      push Not at hlt
      let z := (max (a + (b - a) * (1 / 3)) y + m) / 2
      have hmax_lt : max (a + (b - a) * (1 / 3)) y < m :=
        max_lt (by dsimp only [m]; linarith) hlt
      have hz_oo : z ∈ Ioo (a + (b - a) * (1 / 3)) m := ⟨by
        dsimp only [z]; linarith [le_max_left (a + (b - a) * (1 / 3)) y, hmax_lt], by
        dsimp only [z]; linarith⟩
      have hz_ord : z ∈ Icc y x := ⟨by
        dsimp only [z]; linarith [le_max_right (a + (b - a) * (1 / 3)) y, hmax_lt], by
        have hmx : m ≤ x := hx_mem.1
        dsimp only [z]; linarith⟩
      exact hleft_gap hz_oo (connectedComponentIn_subset _ _
        (isPreconnected_connectedComponentIn.ordConnected.out
          hy (mem_connectedComponentIn (hIcc_sub hx_mem)) hz_ord))
    · by_contra hgt
      push Not at hgt
      obtain ⟨w, ⟨hw1, hw2⟩, hw_compl⟩ := hv_acc_compl (y - v) (sub_pos.mpr hgt)
      have hw_ord : w ∈ Icc x y := ⟨hx_mem.2.trans hw1.le, by linarith⟩
      exact hw_compl (connectedComponentIn_subset _ _
        (isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn (hIcc_sub hx_mem)) hy hw_ord))
  have hI_mem : Icc m v ∈ intervalsOf rightHalfCantorval :=
    mem_intervalsOf_iff.mpr ⟨⟨x, hIcc_sub hx_mem, hcomp_eq.symm⟩,
      ⟨m, left_mem_Icc.mpr hmv.le, v, right_mem_Icc.mpr hmv.le, hmv.ne⟩⟩
  have hm_free : IsRealFreeEndpoint rightHalfCantorval (Icc m v) m :=
    (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo isCompact_rightHalfCantorval hI_mem m).mpr
      (Or.inl ⟨(csInf_Icc hmv.le).symm, a + (b - a) * (1 / 3),
        by dsimp only [m]; linarith, hleft_gap⟩)
  have hv_not_free : ¬ IsRealFreeEndpoint rightHalfCantorval (Icc m v) v := by
    intro hv_free
    rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo isCompact_rightHalfCantorval hI_mem v).mp
      hv_free with ⟨heq, _⟩ | ⟨_, d, hd, hsub⟩
    · rw [csInf_Icc hmv.le] at heq; exact hmv.ne.symm heq
    · obtain ⟨w, hw_oo, hw_mem⟩ := hv_acc_cantor (d - v) (sub_pos.mpr hd)
      exact hsub ⟨hw_oo.1, by linarith [hw_oo.2]⟩ hw_mem
  exact ⟨m, v, hmv, hcomp_eq, hI_mem, hm_free, hv_not_free⟩

/-- Every nonempty clopen subset of `↥rightHalfCantorval` contains a nontrivial connected component
with a unique free endpoint. -/
theorem rightHalfCantorval_clopen_unique_free (W : Set ↥rightHalfCantorval)
    (hWne : W.Nonempty) (hW : IsClopen W) :
    ∃ x : ↥rightHalfCantorval, connectedComponent x ⊆ W ∧
      (connectedComponent x).Nontrivial ∧
      ∃! e : ↥rightHalfCantorval, IsFreeEndpoint (connectedComponent x) e := by
  obtain ⟨x, hxW⟩ := hWne
  obtain ⟨U, hUo, hUW⟩ := isOpen_induced_iff.mp hW.isOpen
  have hxU : x.1 ∈ U := by rw [← hUW] at hxW; exact hxW
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hUo x.1 hxU
  have hsub_W : ∀ z (hz : z ∈ rightHalfCantorval), z ∈ Ioo (x.1 - ε) (x.1 + ε) →
      (⟨z, hz⟩ : ↥rightHalfCantorval) ∈ W := fun z hz hzoo ↦ by
    rw [← hUW]
    exact hball (by rw [Real.ball_eq_Ioo]; exact hzoo)
  have hx_stage : ∃ n : ℕ, ∃ y ∈ rightHalfIntervalStage (n + 1),
      y ∈ Ioo (x.1 - ε) (x.1 + ε) := by
    by_cases hxC : x.1 ∈ cantorSet
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε0 (show (1 / 3 : ℝ) < 1 by norm_num)
      obtain ⟨a, b, hxab, hlen, hR⟩ :=
        exists_affine_block_of_preCantorSet n (mem_iInter.mp hxC n)
      refine ⟨n, a + (b - a) * (1 / 2), hR (1 / 2) ⟨le_rfl, by norm_num⟩, ?_⟩
      have hpos : 0 < b - a := hlen.symm ▸ by positivity
      have hlt : b - a < ε := hlen.symm ▸ hn
      exact ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.1, hxab.2]⟩
    · obtain ⟨n, hn⟩ := rightHalfCantorval_mem_sdiff_cantorSet x.2 hxC
      exact ⟨n, x.1, hn, ⟨by linarith, by linarith⟩⟩
  obtain ⟨n, y, hy_stage, hy_oo⟩ := hx_stage
  obtain ⟨m, v, hmv, hcomp_y, hI_mem, hm_free, hv_not⟩ :=
    exists_interval_unique_free_of_stage hy_stage
  have hy_mem : y ∈ rightHalfCantorval :=
    rightHalfIntervalStage_subset_rightHalfCantorval (n + 1) hy_stage
  have hyW : (⟨y, hy_mem⟩ : ↥rightHalfCantorval) ∈ W := hsub_W y hy_mem hy_oo
  have hcomp_pre : connectedComponent (⟨y, hy_mem⟩ : ↥rightHalfCantorval) =
      Subtype.val ⁻¹' Icc m v := by
    ext z
    simp only [mem_preimage]
    rw [← hcomp_y, connectedComponentIn_eq_image hy_mem]
    exact ⟨fun hz ↦ mem_image_of_mem _ hz, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩
  have hmX : m ∈ rightHalfCantorval :=
    (mem_intervalsOf_iff.mp hI_mem).subset (left_mem_Icc.mpr hmv.le)
  have hvX : v ∈ rightHalfCantorval :=
    (mem_intervalsOf_iff.mp hI_mem).subset (right_mem_Icc.mpr hmv.le)
  refine ⟨⟨y, hy_mem⟩, hW.connectedComponent_subset hyW, ?_, ⟨m, hmX⟩, ?_, ?_⟩
  · rw [hcomp_pre]
    exact ⟨⟨m, hmX⟩, left_mem_Icc.mpr hmv.le, ⟨v, hvX⟩, right_mem_Icc.mpr hmv.le,
      fun h ↦ hmv.ne (congrArg Subtype.val h)⟩
  · rw [hcomp_pre]
    exact (isRealFreeEndpoint_iff.mp hm_free).2
  · intro e he
    have he' : IsRealFreeEndpoint rightHalfCantorval (Icc m v) e.1 :=
      ⟨e.2, by simpa [hcomp_pre] using he⟩
    rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo isCompact_rightHalfCantorval hI_mem
      e.1).mp he' with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact Subtype.ext (heq.trans (csInf_Icc hmv.le))
    · rw [csSup_Icc hmv.le] at heq
      exact absurd (heq ▸ he') hv_not

/-- Every nontrivial connected component of `↥rightHalfCantorval` has a free endpoint, so
`noFreeEndpointComponents ↥rightHalfCantorval = ∅`. -/
theorem rightHalfCantorval_noFreeEndpointComponents :
    noFreeEndpointComponents ↥rightHalfCantorval = ∅ := by
  ext C
  simp only [mem_noFreeEndpointComponents_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro hnt
  obtain ⟨x, hx⟩ := C.exists_eq_connectedComponent
  let I : Set ℝ := Subtype.val '' C.toSet
  have hI_eq : I = connectedComponentIn rightHalfCantorval x.1 := by
    simp only [I]
    rw [hx, connectedComponentIn_eq_image x.2]
  have hI_nt : I.Nontrivial := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    exact ⟨u.1, mem_image_of_mem _ hu, v.1, mem_image_of_mem _ hv,
      fun h ↦ huv (Subtype.ext h)⟩
  have hI_mem : I ∈ intervalsOf rightHalfCantorval :=
    mem_intervalsOf_iff.mpr ⟨⟨x.1, x.2, hI_eq⟩, hI_nt⟩
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc isCompact_rightHalfCantorval hI_mem
  set a := sInf I
  set b := sSup I
  have hnot_sub_cantor : ¬ I ⊆ cantorSet := fun hsub ↦ by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hab) two_pos)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    have hmid_C : (a + b) / 2 ∈ cantorSet := hsub (hIcc.symm.subset ⟨by linarith, by linarith⟩)
    obtain ⟨c, d, hcd_mem, hlen, _, hgap⟩ :=
      preCantorSet_exists_block_width k (mem_iInter.mp hmid_C k)
    have hpos : 0 < d - c := hlen.symm ▸ by positivity
    have hlt : d - c < (b - a) / 2 := hlen.symm ▸ hk
    have hbad_mem : c + (d - c) / 2 ∈ Ioo a b :=
      ⟨by linarith [hcd_mem.1, hcd_mem.2], by linarith [hcd_mem.1, hcd_mem.2]⟩
    have hbad_C : c + (d - c) / 2 ∈ cantorSet :=
      hsub (hIcc.symm.subset ⟨hbad_mem.1.le, hbad_mem.2.le⟩)
    have hbad_gap : c + (d - c) / 2 ∈ cantorGapStage (k + 1) :=
      hgap ⟨by linarith, by linarith⟩
    rw [cantorGapStage_eq_sdiff] at hbad_gap
    exact hbad_gap.2 (mem_iInter.mp hbad_C (k + 1))
  obtain ⟨y, hyI, hyC⟩ := not_subset.mp hnot_sub_cantor
  obtain ⟨n, hn⟩ :=
    rightHalfCantorval_mem_sdiff_cantorSet ((mem_intervalsOf_iff.mp hI_mem).subset hyI) hyC
  obtain ⟨m, v, hmv, hcomp_y, _, hm_free, _⟩ := exists_interval_unique_free_of_stage hn
  have hI_comp : I = Icc m v := by
    have : connectedComponentIn rightHalfCantorval y = I :=
      (connectedComponentIn_eq (hI_eq ▸ hyI)).symm.trans hI_eq.symm
    exact this.symm.trans hcomp_y
  have hpre : C.toSet = Subtype.val ⁻¹' Icc m v := by
    ext z
    simp only [mem_preimage]
    rw [← hI_comp]
    exact ⟨fun hz ↦ mem_image_of_mem _ hz, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩
  rw [hpre]
  exact ⟨⟨m, (mem_intervalsOf_iff.mp hI_mem).subset (hI_comp ▸ left_mem_Icc.mpr hmv.le)⟩,
    (isRealFreeEndpoint_iff.mp hm_free).2⟩

end RightHalfCantorvalProps

end Papers.arxiv_2312_13047

end
