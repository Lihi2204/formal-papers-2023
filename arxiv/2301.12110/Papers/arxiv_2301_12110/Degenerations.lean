module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.SchurProperties
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hook Shapes, Horizontal Strips, and Degenerations

This module formalizes the hook shape `hookDiagram` and its single-variable evaluation
`ffSchur_one_hook` (Section 5.1, L1682), horizontal strips and telescoping products, and all six
degenerations of Theorem `thm:degenerations` (Section 5.1, L1711–1751) — including the exact
identification with canonical `TauCeti.skewSchurPoly` — from Slava Naprienko, *Free fermionic Schur
functions* (`arXiv:2301.12110`).

## Formalization Notes

- In Section 5.1 (line 1685), the hook formula writes $(y \mid a, b)^q$ instead of
  $(y \mid a', b')^q$; `ffSchur_one_hook` proves the corrected identity with
  `doubleShiftedPow y (dualSeq a) (dualSeq b) q`.
- In Section 5.1 (lines 1716, 1721), the factorial Schur specialization writes $s_{\lambda/\mu;a,0}
  (x/a)$ with $y_i = a_i$, whereas the dual-sequence specialization $y_i = a'_i = -a_{-i+1}$
  (as in Section 5.2, lines 1834–1836) is what annihilates shapes of height $> n$ and yields the
  factorial Schur polynomials.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Section 5.1: Hook diagram `(p | q) = (p + 1, 1^q)` (L1681–1687) -/

section HookDiagram

/-- The hook Young diagram $(p \mid q) = (p + 1, 1^q)$ with arm length $p$ and leg length $q$. -/
def hookDiagram (p q : ℕ) : YoungDiagram where
  cells := (Finset.range (p + 1)).image (fun j ↦ (0, j)) ∪
    (Finset.range (q + 1)).image (fun i ↦ (i, 0))
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    have hi : i₁ ≤ i₂ := hle.1
    have hj : j₁ ≤ j₂ := hle.2
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨j, hjlt, rfl, rfl⟩ | ⟨i, hilt, rfl, rfl⟩
    · exact Or.inl ⟨j₁, by omega, by omega, rfl⟩
    · exact Or.inr ⟨i₁, by omega, rfl, by omega⟩

theorem hookDiagram_def (p q : ℕ) :
    (hookDiagram p q).cells =
      (Finset.range (p + 1)).image (fun j ↦ (0, j)) ∪
        (Finset.range (q + 1)).image (fun i ↦ (i, 0)) := by rfl

@[simp]
theorem mem_hookDiagram_iff (p q : ℕ) {c : ℕ × ℕ} :
    c ∈ hookDiagram p q ↔ (c.1 = 0 ∧ c.2 ≤ p) ∨ (c.1 ≤ q ∧ c.2 = 0) := by
  change c ∈ (hookDiagram p q).cells ↔ _
  rw [hookDiagram_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  rcases c with ⟨i, j⟩
  constructor
  · rintro (⟨j', hj', h⟩ | ⟨i', hi', h⟩) <;> simp only [Prod.mk.injEq] at h
    · exact Or.inl ⟨h.1.symm, by omega⟩
    · exact Or.inr ⟨by omega, h.2.symm⟩
  · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl⟩

@[simp]
theorem hookDiagram_rowLen (p q i : ℕ) :
    (hookDiagram p q).rowLen i = if i = 0 then p + 1 else if i ≤ q then 1 else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; rw [ite_eq_left rfl]
    refine le_antisymm (not_lt.mp fun h ↦ ?_) (YoungDiagram.mem_iff_lt_rowLen.mp ?_)
    · have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
    · exact (mem_hookDiagram_iff p q).mpr (Or.inl ⟨rfl, le_rfl⟩)
  · rw [ite_eq_right hi0]
    by_cases hiq : i ≤ q
    · rw [ite_eq_left hiq]
      refine le_antisymm (not_lt.mp fun h ↦ ?_) (YoungDiagram.mem_iff_lt_rowLen.mp ?_)
      · have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
      · exact (mem_hookDiagram_iff p q).mpr (Or.inr ⟨hiq, rfl⟩)
    · rw [ite_eq_right hiq]
      exact Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ by
        have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega)

@[simp]
theorem hookDiagram_colLen (p q j : ℕ) :
    (hookDiagram p q).colLen j = if j = 0 then q + 1 else if j ≤ p then 1 else 0 := by
  by_cases hj0 : j = 0
  · subst hj0; rw [ite_eq_left rfl]
    refine le_antisymm (not_lt.mp fun h ↦ ?_) (YoungDiagram.mem_iff_lt_colLen.mp ?_)
    · have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
    · exact (mem_hookDiagram_iff p q).mpr (Or.inr ⟨le_rfl, rfl⟩)
  · rw [ite_eq_right hj0]
    by_cases hjp : j ≤ p
    · rw [ite_eq_left hjp]
      refine le_antisymm (not_lt.mp fun h ↦ ?_) (YoungDiagram.mem_iff_lt_colLen.mp ?_)
      · have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
      · exact (mem_hookDiagram_iff p q).mpr (Or.inl ⟨rfl, hjp⟩)
    · rw [ite_eq_right hjp]
      exact Nat.eq_zero_of_le_zero (not_lt.mp fun h ↦ by
        have := (mem_hookDiagram_iff p q).mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega)

@[simp]
theorem hookDiagram_transpose (p q : ℕ) : (hookDiagram p q).transpose = hookDiagram q p := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_hookDiagram_iff,
    Prod.swap_prod_mk]
  tauto

theorem hookDiagram_hasNoTwoByTwo (p q : ℕ) : HasNoTwoByTwo ⊥ (hookDiagram p q) := by
  refine hasNoTwoByTwo_iff_injOn_cellContent.mpr fun p₁ hp₁ p₂ hp₂ hc ↦ ?_
  simp only [Finset.mem_coe, mem_skewCells_iff, mem_hookDiagram_iff, YoungDiagram.notMem_bot,
    not_false_eq_true, and_true] at hp₁ hp₂
  simp only [cellContent_apply] at hc
  rcases hp₁ with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases hp₂ with ⟨h2, _⟩ | ⟨_, h2⟩ <;>
    exact Prod.ext (by omega) (by omega)

private lemma hookDiagram_cells_eq_insert_union (p q : ℕ) :
    (hookDiagram p q).cells =
      insert (q, 0) ((Finset.range p).image (fun j ↦ (0, j + 1)) ∪
        (Finset.range q).image (fun i ↦ (i, 0))) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_hookDiagram_iff]
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
    · rcases eq_or_ne j 0 with rfl | hj0
      · rcases eq_or_ne q 0 with rfl | hq0
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨0, by omega, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨j - 1, by omega, rfl, by omega⟩)
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨i, hlt, rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨j', hj', rfl, rfl⟩ | ⟨i', hi', rfl, rfl⟩)
    · exact Or.inr ⟨le_rfl, rfl⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨by omega, rfl⟩

@[simp]
theorem hookDiagram_card (p q : ℕ) : (hookDiagram p q).card = p + q + 1 := by
  change (hookDiagram p q).cells.card = p + q + 1
  rw [hookDiagram_cells_eq_insert_union]
  have hnot : (q, 0) ∉ (Finset.range p).image (fun j ↦ (0, j + 1)) ∪
      (Finset.range q).image (fun i ↦ (i, 0)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_or]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ by omega, fun ⟨_, hi, h, _⟩ ↦ by omega⟩
  have hdisj : Disjoint ((Finset.range p).image (fun j ↦ (0, j + 1)))
      ((Finset.range q).image (fun i ↦ (i, 0))) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
    simp only [Prod.mk.injEq] at h; omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simpa only [Prod.mk.injEq, true_and, Nat.add_right_cancel_iff] using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simpa only [Prod.mk.injEq, and_true] using h),
    Finset.card_range, Finset.card_range]

theorem ribbons_bot_hookDiagram (p q : ℕ) :
    ribbons ⊥ (hookDiagram p q) = {(hookDiagram p q).cells} := by
  have hsk : skewCells ⊥ (hookDiagram p q) = (hookDiagram p q).cells := by
    ext c; simp [mem_skewCells_iff]
  have hC : (skewCells ⊥ (hookDiagram p q)).image cellContent = Finset.Icc (-(q : ℤ)) p := by
    rw [hsk]; ext z
    simp only [Finset.mem_image, YoungDiagram.mem_cells, mem_hookDiagram_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨i, j⟩, (⟨rfl, hj⟩ | ⟨hi, rfl⟩), rfl⟩ <;> simp [cellContent_apply] <;> omega
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 z with hz | hz
      · exact ⟨(0, z.toNat), Or.inl ⟨rfl, by omega⟩, by simp [cellContent_apply]; omega⟩
      · exact ⟨((-z).toNat, 0), Or.inr ⟨by omega, rfl⟩, by simp [cellContent_apply]; omega⟩
  have hst : ((skewCells ⊥ (hookDiagram p q)).image cellContent).filter
      (fun k ↦ k - 1 ∉ (skewCells ⊥ (hookDiagram p q)).image cellContent) = {-(q : ℤ)} := by
    rw [hC]; ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  have hK : maxContigContent ((skewCells ⊥ (hookDiagram p q)).image cellContent) (-(q : ℤ)) =
      (p : ℤ) := by
    have hspec := maxContigContent_spec
      (C := (skewCells ⊥ (hookDiagram p q)).image cellContent) (k := -(q : ℤ))
      (by rw [hC, Finset.mem_Icc]; omega)
    rw [hC] at hspec
    have h1 : maxContigContent (Finset.Icc (-(q : ℤ)) p) (-(q : ℤ)) ≤ p := by
      have := hspec.2.1 (Finset.mem_Icc.mpr ⟨hspec.1, le_rfl⟩)
      rw [Finset.mem_Icc] at this; exact this.2
    have h2 : (p : ℤ) ≤ maxContigContent (Finset.Icc (-(q : ℤ)) p) (-(q : ℤ)) := by
      by_contra hlt
      exact hspec.2.2 (Finset.mem_Icc.mpr ⟨by have := hspec.1; omega, by omega⟩)
    rw [hC]; omega
  rw [ribbons_def]; dsimp only; rw [hst, Finset.image_singleton, hK, hsk]
  congr 1; ext c
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_hookDiagram_iff, and_iff_left_iff_imp]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [cellContent_apply, h1] <;> omega

/-- **Example (Section 5.1, L1682–1686)** (with L1685 typo $(y \mid a, b)^q \to (y \mid a', b')^q$
corrected): single-variable evaluation of the hook Schur function $s_{(p \mid q);a,b}(x/y)$. -/
theorem ffSchur_one_hook {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (p q : ℕ)
    (hy : ∀ k < q + 2, 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k < p + 2, 1 - b ((k : ℤ) + 1) * x ≠ 0) :
    ffSchur a b ![x] ![y] ⊥ (hookDiagram p q) =
      ((1 - dualSeq a ((q : ℤ) + 1) * dualSeq b ((q : ℤ) + 1)) /
        (1 - dualSeq b ((q : ℤ) + 1) * y)) *
      ((x + y) / (1 - b ((p : ℤ) + 1) * x)) *
      doubleShiftedPow x a b p *
      doubleShiftedPow y (dualSeq a) (dualSeq b) q := by
  have hneg : windowNegBound 0 ⊥ (hookDiagram p q) = q + 2 := by
    simp [windowNegBound_def]
  have hpos : windowPosBound 0 ⊥ (hookDiagram p q) = p + 2 := by
    simp [windowPosBound_def]
  have hbot : ffSchur a b ![x] ![y] ⊥ ⊥ = 1 :=
    ffSchur_bot_bot a b ![x] ![y]
      (fun _ ↦ by simpa using hy 0 (by omega)) (fun _ ↦ by simpa using hx 0 (by omega))
  rw [ffSchur_one_eq_self_mul_prod_ribbonWeight a b x y bot_le (hookDiagram_hasNoTwoByTwo p q)
      (hneg ▸ hy) (hpos ▸ hx) (by rw [hbot]; exact one_ne_zero),
    hbot, one_mul, ribbons_bot_hookDiagram, Finset.prod_singleton, ribbonWeight_def]
  set r := (hookDiagram p q).cells
  have hne : r.Nonempty := ⟨(0, 0), by simp [r]⟩
  rw [dite_eq_left hne]
  have hinf : r.inf' hne cellContent = -(q : ℤ) := by
    refine le_antisymm ?_ (Finset.le_inf' hne cellContent fun c hc ↦ ?_)
    · exact (Finset.inf'_le cellContent (by simp [r] : (q, 0) ∈ r)).trans
        (by simp [cellContent_apply])
    · rw [YoungDiagram.mem_cells, mem_hookDiagram_iff] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [cellContent_apply, h1, h2]
  have hsup : r.sup' hne cellContent = (p : ℤ) := by
    refine le_antisymm (Finset.sup'_le hne cellContent fun c hc ↦ ?_) ?_
    · rw [YoungDiagram.mem_cells, mem_hookDiagram_iff] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [cellContent_apply, h1, h2]
    · exact (by simp [cellContent_apply] : (p : ℤ) ≤ cellContent (0, p)).trans
        (Finset.le_sup' cellContent (by simp [r] : (0, p) ∈ r))
  dsimp only; rw [hinf, hsup]
  let A : Finset (ℕ × ℕ) := (Finset.range p).image (fun j ↦ (0, j + 1))
  let B : Finset (ℕ × ℕ) := (Finset.range q).image (fun i ↦ (i, 0))
  have hr_eq : r = insert (q, 0) (A ∪ B) := hookDiagram_cells_eq_insert_union p q
  have hnot : (q, 0) ∉ A ∪ B := by
    simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_or]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ by omega, fun ⟨_, hi, h, _⟩ ↦ by omega⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [A, B, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
    simp only [Prod.mk.injEq] at h; omega
  have hprod : (∏ c ∈ r, if hasLeftNeighbor r c then (x - a (cellContent c)) /
        (1 - b (cellContent c) * x)
      else if hasBottomNeighbor r c then (y + a (cellContent c)) /
        (1 + b (cellContent c) * y)
      else 1) =
      doubleShiftedPow x a b p * doubleShiftedPow y (dualSeq a) (dualSeq b) q := by
    rw [Finset.prod_congr hr_eq (fun _ _ ↦ rfl), Finset.prod_insert hnot, Finset.prod_union hdisj]
    have hq_notL : ¬ hasLeftNeighbor r (q, 0) := by simp [hasLeftNeighbor_iff]
    have hq_notB : ¬ hasBottomNeighbor r (q, 0) := by
      simp only [hasBottomNeighbor_iff, r, YoungDiagram.mem_cells, mem_hookDiagram_iff]; omega
    rw [ite_eq_right hq_notL, ite_eq_right hq_notB, one_mul]
    congr 1
    · rw [Finset.prod_image (fun _ _ _ _ h ↦ by
          simpa only [Prod.mk.injEq, true_and, Nat.add_right_cancel_iff] using h),
        doubleShiftedPow_def, shiftedPow_ofNat, dualShiftedPow_ofNat, shiftedPowNat_def,
        dualShiftedPowNat_def, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : j < p := Finset.mem_range.mp hj
      have hL : hasLeftNeighbor r (0, j + 1) := by
        simp only [hasLeftNeighbor_iff, r, YoungDiagram.mem_cells, mem_hookDiagram_iff]
        exact ⟨by omega, Or.inl ⟨trivial, by omega⟩⟩
      rw [ite_eq_left hL]
      simp [cellContent_apply]
    · rw [Finset.prod_image (fun _ _ _ _ h ↦ by simpa only [Prod.mk.injEq, and_true] using h),
        doubleShiftedPow_def, shiftedPow_ofNat, dualShiftedPow_ofNat, shiftedPowNat_dualSeq,
        dualShiftedPowNat_dualSeq, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hilt : i < q := Finset.mem_range.mp hi
      have hnotL : ¬ hasLeftNeighbor r (i, 0) := by simp [hasLeftNeighbor_iff]
      have hB : hasBottomNeighbor r (i, 0) := by
        simp only [hasBottomNeighbor_iff, r, YoungDiagram.mem_cells, mem_hookDiagram_iff]
        exact Or.inr ⟨by omega, trivial⟩
      rw [ite_eq_right hnotL, ite_eq_left hB]
      simp [cellContent_apply]
  rw [hprod]
  simp only [dualSeq_apply, show -((q : ℤ) + 1) + 1 = -(q : ℤ) by ring, neg_mul, mul_neg,
    neg_neg, sub_neg_eq_add]
  rw [div_mul_div_comm]
  ring

end HookDiagram

/-! ### Horizontal strips, ribbon decomposition, and telescoping (Section 5.1, L1742–1750) -/

section HorizontalStrips

/-- A skew diagram $\lambda / \mu$ is a **horizontal strip** if $\mu \le \lambda$ and no two
skew cells lie in the same column (equivalently, no skew cell has a skew cell directly below
it). -/
def IsHorizontalStrip (μ lam : YoungDiagram) : Prop :=
  μ ≤ lam ∧ ∀ i j : ℕ, (i, j) ∈ skewCells μ lam → (i + 1, j) ∉ skewCells μ lam

theorem isHorizontalStrip_def (μ lam : YoungDiagram) :
    IsHorizontalStrip μ lam ↔
      μ ≤ lam ∧ ∀ i j : ℕ, (i, j) ∈ skewCells μ lam → (i + 1, j) ∉ skewCells μ lam := Iff.rfl

@[simp]
theorem isHorizontalStrip_self (μ : YoungDiagram) : IsHorizontalStrip μ μ :=
  ⟨le_rfl, fun _ _ h ↦ by simp at h⟩

/-- Equivalent column-uniqueness characterization of horizontal strips: every column contains at
most one box of $\lambda / \mu$. -/
theorem isHorizontalStrip_iff_col_unique {μ lam : YoungDiagram} :
    IsHorizontalStrip μ lam ↔
      μ ≤ lam ∧ ∀ i₁ i₂ j : ℕ, (i₁, j) ∈ skewCells μ lam → (i₂, j) ∈ skewCells μ lam → i₁ = i₂ := by
  refine ⟨fun ⟨hle, hadj⟩ ↦ ⟨hle, fun i₁ i₂ j h1 h2 ↦ ?_⟩, fun ⟨hle, huniq⟩ ↦
    ⟨hle, fun i j h1 h2 ↦ by have := huniq i (i + 1) j h1 h2; omega⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [mem_skewCells_iff] at h1 h2
    exact hadj i₁ j (mem_skewCells_iff.mpr h1) (mem_skewCells_iff.mpr
      ⟨lam.up_left_mem (by omega) le_rfl h2.1, fun hm ↦ h1.2 (μ.up_left_mem (by omega) le_rfl hm)⟩)
  · rw [mem_skewCells_iff] at h1 h2
    exact hadj i₂ j (mem_skewCells_iff.mpr h2) (mem_skewCells_iff.mpr
      ⟨lam.up_left_mem (by omega) le_rfl h1.1, fun hm ↦ h2.2 (μ.up_left_mem (by omega) le_rfl hm)⟩)

/-- Equivalent column-length characterization: $\mu \le \lambda$ and $\lambda'_j \le \mu'_j + 1$
for every column $j$. -/
theorem isHorizontalStrip_iff_colLen {μ lam : YoungDiagram} :
    IsHorizontalStrip μ lam ↔ μ ≤ lam ∧ ∀ j : ℕ, lam.colLen j ≤ μ.colLen j + 1 := by
  refine ⟨fun ⟨hle, hadj⟩ ↦ ⟨hle, fun j ↦ not_lt.mp fun hlt ↦ ?_⟩,
    fun ⟨hle, hcol⟩ ↦ ⟨hle, fun i j h1 h2 ↦ ?_⟩⟩
  · have h1 : (μ.colLen j, j) ∈ skewCells μ lam := mem_skewCells_iff.mpr
      ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),
        fun hm ↦ (lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hm))⟩
    have h2 : (μ.colLen j + 1, j) ∈ skewCells μ lam := mem_skewCells_iff.mpr
      ⟨YoungDiagram.mem_iff_lt_colLen.mpr hlt,
        fun hm ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega⟩
    exact hadj _ _ h1 h2
  · rw [mem_skewCells_iff, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen] at h1 h2
    have := hcol j; omega

/-- Every horizontal strip has no $2 \times 2$ block. -/
theorem IsHorizontalStrip.hasNoTwoByTwo {μ lam : YoungDiagram} (h : IsHorizontalStrip μ lam) :
    HasNoTwoByTwo μ lam := by
  refine hasNoTwoByTwo_iff_injOn_cellContent.mpr fun p₁ hp₁ p₂ hp₂ hc ↦ ?_
  simp only [Finset.mem_coe] at hp₁ hp₂
  simp only [cellContent_apply] at hc
  have h1 := mem_skewCells_iff.mp hp₁
  have h2 := mem_skewCells_iff.mp hp₂
  by_contra hne
  have hi_ne : p₁.1 ≠ p₂.1 := fun hi ↦ hne (Prod.ext hi (by omega))
  rcases lt_or_gt_of_ne hi_ne with hlt | hlt
  · exact h.2 p₁.1 p₁.2 hp₁ (mem_skewCells_iff.mpr
      ⟨lam.up_left_mem (by omega) (by omega) h2.1,
       fun hm ↦ h1.2 (μ.up_left_mem (by omega) le_rfl hm)⟩)
  · exact h.2 p₂.1 p₂.2 hp₂ (mem_skewCells_iff.mpr
      ⟨lam.up_left_mem (by omega) (by omega) h1.1,
       fun hm ↦ h2.2 (μ.up_left_mem (by omega) le_rfl hm)⟩)

private lemma exists_ribbon_mem_vertical {μ lam : YoungDiagram} {i j : ℕ}
    (h1 : (i, j) ∈ skewCells μ lam) (h2 : (i + 1, j) ∈ skewCells μ lam) :
    ∃ r ∈ ribbons μ lam, (i, j) ∈ r ∧ (i + 1, j) ∈ r := by
  let C := (skewCells μ lam).image cellContent
  have h1C : cellContent (i, j) ∈ C := Finset.mem_image.mpr ⟨(i, j), h1, rfl⟩
  have h2C : cellContent (i + 1, j) ∈ C := Finset.mem_image.mpr ⟨(i + 1, j), h2, rfl⟩
  have hex : ∃ t : ℕ, cellContent (i + 1, j) - ((t : ℤ) + 1) ∉ C :=
    ⟨(cellContent (i + 1, j) + (lam.colLen 0 : ℤ)).toNat, fun hm ↦ by
      have := (skewCells_content_bounds hm).1; omega⟩
  let t₀ := Nat.find hex
  let k := cellContent (i + 1, j) - (t₀ : ℤ)
  have hIcc_w : Finset.Icc k (cellContent (i + 1, j)) ⊆ C := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | _
    · exact h2C
    · convert not_not.mp (Nat.find_min hex
        (by omega : (cellContent (i + 1, j) - x - 1).toNat < t₀)) using 1; omega
  have hk_st : k ∈ C.filter (fun u ↦ u - 1 ∉ C) := Finset.mem_filter.mpr
    ⟨hIcc_w (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      (by dsimp [k]; ring : k - 1 = cellContent (i + 1, j) - ((t₀ : ℤ) + 1)) ▸ Nat.find_spec hex⟩
  have hsp := maxContigContent_spec (Finset.mem_filter.mp hk_st).1
  have hIcc_1 : Finset.Icc k (cellContent (i, j)) ⊆ C := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    have hc_eq : cellContent (i, j) = cellContent (i + 1, j) + 1 := by
      simp [cellContent_apply]; omega
    rcases eq_or_lt_of_le hx.2 with rfl | _
    · exact h1C
    · exact hIcc_w (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
  have hle_K : cellContent (i, j) ≤ maxContigContent C k := by
    by_contra hgt
    exact hsp.2.2 (hIcc_1 (Finset.mem_Icc.mpr ⟨by have := hsp.1; omega, by omega⟩))
  refine ⟨(skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧
      cellContent p ≤ maxContigContent C k),
    by rw [ribbons_def]; exact Finset.mem_image.mpr ⟨k, hk_st, rfl⟩,
    Finset.mem_filter.mpr ⟨h1, by simp [cellContent_apply, k]; omega, hle_K⟩,
    Finset.mem_filter.mpr ⟨h2, by simp [k], by simp [cellContent_apply] at hle_K ⊢; omega⟩⟩

/-- Ribbon characterization of horizontal strips: $\mu \le \lambda$, no $2 \times 2$ block, and
no cell of any ribbon has a bottom neighbor. -/
theorem isHorizontalStrip_iff_noTwoByTwo_noBottom {μ lam : YoungDiagram} :
    IsHorizontalStrip μ lam ↔
      μ ≤ lam ∧ HasNoTwoByTwo μ lam ∧ ∀ r ∈ ribbons μ lam, ∀ p ∈ r, ¬ hasBottomNeighbor r p := by
  refine ⟨fun hhs ↦ ⟨hhs.1, hhs.hasNoTwoByTwo, fun r hr p hp hbot ↦ ?_⟩,
    fun ⟨hle, hno, hnb⟩ ↦ ⟨hle, fun i j h1 h2 ↦ ?_⟩⟩
  · rw [ribbons_def] at hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact hhs.2 p.1 p.2 (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp (hasBottomNeighbor_iff.mp hbot)).1
  · obtain ⟨r, hr, hp1, hp2⟩ := exists_ribbon_mem_vertical h1 h2
    exact hnb r hr (i, j) hp1 (hasBottomNeighbor_iff.mpr hp2)

private lemma prod_ribbons_eq_prod_skewCells {M : Type*} [CommMonoid M]
    (μ lam : YoungDiagram) (f : ℕ × ℕ → M) :
    (∏ r ∈ ribbons μ lam, ∏ p ∈ r, f p) = ∏ p ∈ skewCells μ lam, f p := by
  classical
  let C := (skewCells μ lam).image cellContent
  let starts := C.filter (fun k ↦ k - 1 ∉ C)
  let slice (k : ℤ) : Finset (ℕ × ℕ) :=
    (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧ cellContent p ≤ maxContigContent C k)
  have hsep : ∀ {k₁ k₂}, k₁ ∈ starts → k₂ ∈ starts → k₁ < k₂ →
      maxContigContent C k₁ + 1 < k₂ := fun hk₁ hk₂ hlt ↦ by
    obtain ⟨_, hIcc₁, hK₁⟩ := maxContigContent_spec (Finset.mem_filter.mp hk₁).1
    by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with _ | heq
    · exact (Finset.mem_filter.mp hk₂).2 (hIcc₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact hK₁ (heq ▸ (Finset.mem_filter.mp hk₂).1)
  have hinj : Set.InjOn slice (starts : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    obtain ⟨_, hi₁, _⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) (Finset.mem_filter.mp hk₁).1
    obtain ⟨_, hi₂, _⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) (Finset.mem_filter.mp hk₂).1
    exact hi₁.symm.trans ((by congr 1 : _ = _).trans hi₂)
  have hdisj : (starts : Set ℤ).PairwiseDisjoint slice := fun k₁ hk₁ k₂ hk₂ hne ↦
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsep hk₁ hk₂ h; omega
      · have := hsep hk₂ hk₁ h; omega
  have hbi : starts.biUnion slice = skewCells μ lam := by
    ext p; simp only [Finset.mem_biUnion, slice, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    have hwC : cellContent p ∈ C := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hex : ∃ t : ℕ, cellContent p - ((t : ℤ) + 1) ∉ C :=
      ⟨(cellContent p + (lam.colLen 0 : ℤ)).toNat, fun hm ↦ by
        have := (skewCells_content_bounds hm).1; omega⟩
    let t₀ := Nat.find hex; let k := cellContent p - (t₀ : ℤ)
    have hIcc_w : Finset.Icc k (cellContent p) ⊆ C := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      rcases eq_or_lt_of_le hx.2 with rfl | _; · exact hwC
      convert not_not.mp (Nat.find_min hex
        (by omega : (cellContent p - x - 1).toNat < t₀)) using 1; omega
    have hk_st : k ∈ starts := Finset.mem_filter.mpr
      ⟨hIcc_w (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
        (by dsimp [k]; ring : k - 1 = cellContent p - ((t₀ : ℤ) + 1)) ▸ Nat.find_spec hex⟩
    have hsp := maxContigContent_spec (Finset.mem_filter.mp hk_st).1
    exact ⟨k, hk_st, hp, by omega, by_contra fun hgt ↦ hsp.2.2
      (hIcc_w (Finset.mem_Icc.mpr ⟨by have := hsp.1; omega, by omega⟩))⟩
  rw [ribbons_def, Finset.prod_image hinj, ← Finset.prod_biUnion hdisj, hbi]

/-- **Telescoping product identity for a ribbon** (Section 5.1, L1748, matching Theorem 3.4 of
[Mol09]):
$\prod_{\alpha \in r} \frac{1 - b_{c(\alpha)} x}{1 - b_{c(\alpha)+1} x} =
\frac{1 - b_k x}{1 - b_{K+1} x}$ where $k = \min_{\alpha \in r} c(\alpha)$ and
$K = \max_{\alpha \in r} c(\alpha)$. -/
theorem prod_ribbon_telescope {K : Type*} [Field K] (b : ℤ → K) (x : K)
    {r : Finset (ℕ × ℕ)} (hr : IsRibbon r) (hne : r.Nonempty)
    (hden : ∀ u ∈ Finset.Icc (r.inf' hne cellContent + 1) (r.sup' hne cellContent),
      1 - b u * x ≠ 0) :
    ∏ α ∈ r, (1 - b (cellContent α) * x) / (1 - b (cellContent α + 1) * x) =
      (1 - b (r.inf' hne cellContent) * x) / (1 - b (r.sup' hne cellContent + 1) * x) := by
  obtain ⟨_, _, hinj, hsurj, _⟩ := isRibbon_iff.mp hr
  set k := r.inf' hne cellContent; set M := r.sup' hne cellContent
  have hkM : k ≤ M :=
    (Finset.inf'_le cellContent hne.choose_spec).trans (Finset.le_sup' cellContent hne.choose_spec)
  have hbij : (∏ α ∈ r, (1 - b (cellContent α) * x) / (1 - b (cellContent α + 1) * x)) =
      ∏ u ∈ Finset.Icc k M, (1 - b u * x) / (1 - b (u + 1) * x) :=
    Finset.prod_bij (fun α _ ↦ cellContent α)
      (fun α hα ↦ Finset.mem_Icc.mpr ⟨Finset.inf'_le _ hα, Finset.le_sup' _ hα⟩)
      (fun α₁ hα₁ α₂ hα₂ h ↦ hinj hα₁ hα₂ h)
      (fun u hu ↦ let ⟨α, hα, hc⟩ := hsurj u (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2
        ⟨α, hα, hc⟩)
      fun _ _ ↦ rfl
  rw [hbij]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, M = k + d := ⟨(M - k).toNat, by omega⟩
  rw [hd] at hden ⊢
  clear hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Icc k (k + ((d + 1 : ℕ) : ℤ)) =
        insert (k + ((d + 1 : ℕ) : ℤ)) (Finset.Icc k (k + (d : ℤ))) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_succ]; omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc, Nat.cast_succ]; omega),
      ih (fun u hu ↦ hden u (by
        rw [Finset.mem_Icc] at hu ⊢; simp only [Nat.cast_succ]; omega))]
    have hne_mid : 1 - b (k + (d : ℤ) + 1) * x ≠ 0 :=
      hden (k + (d : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcast : k + ((d + 1 : ℕ) : ℤ) = k + (d : ℤ) + 1 := by push_cast; ring
    rw [hcast, mul_comm, div_mul_div_cancel₀ hne_mid]

end HorizontalStrips

/-! ### Section 5.1: Theorem `thm:degenerations` (all six degenerations) -/

section Degenerations

variable {K : Type*} [Field K]

private lemma card_skewCells {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    (skewCells μ lam).card = lam.card - μ.card := by
  have heq : skewCells μ lam = lam.cells \ μ.cells := by
    ext c; simp [mem_skewCells_iff]
  rw [heq, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]

/-! #### Part (6): Dual Schur functions (`a = 0, y = 0`) -/

/-- Unconditional vanishing of `infOpA` at $a = 0, y = 0$ unless $\lambda / \mu$ is a horizontal
strip. -/
theorem infOpA_zero_a_zero_y_eq_zero_of_not_horizontalStrip (b : ℤ → K) (x : K)
    {μ lam : YoungDiagram} (h : ¬ IsHorizontalStrip μ lam) :
    infOpA (fun _ ↦ 0) b x 0 0 μ lam = 0 := by
  classical
  by_cases hcond : μ ≤ lam ∧ HasNoTwoByTwo μ lam
  · have hex : ∃ i j : ℕ, (i, j) ∈ skewCells μ lam ∧ (i + 1, j) ∈ skewCells μ lam := by
      by_contra hall; push Not at hall; exact h ⟨hcond.1, hall⟩
    obtain ⟨i, j, h1, h2⟩ := hex
    have hstep := skew_step_adj hcond.1 hcond.2 h2 h1 (by simp [cellContent_apply]; omega)
    rcases hstep with ⟨⟨heq, _⟩, _, _⟩ | ⟨_, hl, hm⟩
    · omega
    · set n := windowNegBound 0 μ lam; set m := windowPosBound 0 μ lam
      set q := cellContent (i, j)
      have hqC : q ∈ (skewCells μ lam).image cellContent := Finset.mem_image.mpr ⟨(i, j), h1, rfl⟩
      have hq1C : q - 1 ∈ (skewCells μ lam).image cellContent :=
        Finset.mem_image.mpr ⟨(i + 1, j), h2, by simp [q, cellContent_apply]; omega⟩
      have hqb := skewCells_content_bounds hqC
      have hwb := windowBounds_ineq 0 μ lam
      let k₀ : Fin (n + m) := ⟨(q + (n : ℤ) - 1).toNat, by omega⟩
      have hk₀_eq : ((k₀ : ℕ) : ℤ) - (n : ℤ) + 1 = q := by dsimp [k₀]; omega
      have hforc := forcedHoriz_windowState_eq (n := n) (m := m) 0 le_rfl hcond.1 hcond.2 k₀
      dsimp only at hforc
      rw [hk₀_eq, sub_zero] at hforc
      have hwt0 : vertexWeight x 0 (windowSeq n m (fun _ ↦ 0) k₀) (windowSeq n m b k₀)
          (forcedHoriz (windowState n m 0 μ) (windowState n m 0 lam) k₀.castSucc)
          (windowState n m 0 μ k₀) (windowState n m 0 lam k₀)
          (forcedHoriz (windowState n m 0 μ) (windowState n m 0 lam) k₀.succ) = 0 := by
        rw [hforc.1, hforc.2.1, hforc.2.2.1, hforc.2.2.2]
        simp [hqC, hq1C, hl, hm, vertexWeight_tttt]
      rw [infOpA_def, finNormOpA_def, opA_eq_ite_forcedHoriz,
        ite_eq_left ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr hcond),
        Finset.prod_eq_zero (Finset.mem_univ k₀) hwt0, zero_div]
  · exact infOpA_eq_zero_of_not_le_or_twoByTwo _ _ _ _ 0 hcond

/-- **Theorem `thm:degenerations` (6a)**: single-variable dual Schur vanishing unless
$\lambda / \mu$ is a horizontal strip. -/
theorem ffSchur_one_dualSchur_eq_zero_of_not_horizontalStrip (b : ℤ → K) (x : K)
    {μ lam : YoungDiagram} (h : ¬ IsHorizontalStrip μ lam) :
    ffSchur (fun _ ↦ 0) b ![x] ![0] μ lam = 0 := by
  classical
  rw [ffSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
  split_ifs
  · exact infOpA_zero_a_zero_y_eq_zero_of_not_horizontalStrip b x h
  · rfl

/-- On any ribbon $r \in R(\lambda/\mu)$ of a horizontal strip, the $(a = 0, y = 0)$ ribbon
weight simplifies to $\prod_{\alpha \in r} \frac{x}{1 - b_{c(\alpha)+1} x}$. -/
theorem ribbonWeight_zero_a_zero_y_of_horizontalStrip (b : ℤ → K) (x : K)
    {μ lam : YoungDiagram} (hhs : IsHorizontalStrip μ lam) {r : Finset (ℕ × ℕ)}
    (hr : r ∈ ribbons μ lam) :
    ribbonWeight (fun _ ↦ 0) b x 0 r =
      ∏ α ∈ r, x / (1 - b (cellContent α + 1) * x) := by
  obtain ⟨hne, hrib, _, _, _, _⟩ := ribbon_maya hhs.1 hhs.hasNoTwoByTwo hr
  obtain ⟨_, _, hinj, hsurj, hadj⟩ := isRibbon_iff.mp hrib
  set k := r.inf' hne cellContent; set M := r.sup' hne cellContent
  have hkM : k ≤ M :=
    (Finset.inf'_le cellContent hne.choose_spec).trans (Finset.le_sup' cellContent hne.choose_spec)
  have hnb : ∀ p ∈ r, ¬ hasBottomNeighbor r p :=
    (isHorizontalStrip_iff_noTwoByTwo_noBottom.mp hhs).2.2 r hr
  have hleft_iff : ∀ p ∈ r, hasLeftNeighbor r p ↔ cellContent p ≠ k := fun p hp ↦ by
    constructor
    · intro hL heq
      have hL' := hasLeftNeighbor_iff.mp hL
      have hlt : cellContent (p.1, p.2 - 1) < k := by
        have := hL'.1; simp [cellContent_apply] at heq ⊢; omega
      have := Finset.inf'_le cellContent hL'.2; omega
    · intro hne_k
      have hge : k ≤ cellContent p - 1 := by have := Finset.inf'_le cellContent hp; omega
      have hle : cellContent p - 1 ≤ M := by have := Finset.le_sup' cellContent hp; omega
      obtain ⟨p', hp', hc'⟩ := hsurj (cellContent p - 1) hge hle
      rcases hadj p' hp' p hp (by omega) with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · exact hasLeftNeighbor_iff.mpr ⟨by omega,
          (Prod.ext hr1.symm (by omega) : (p.1, p.2 - 1) = p') ▸ hp'⟩
      · exact absurd (hasBottomNeighbor_iff.mpr
          ((Prod.ext hr1 hr2.symm : (p.1 + 1, p.2) = p') ▸ hp')) (hnb p hp)
  rw [ribbonWeight_def, dite_eq_left hne]; dsimp only
  simp only [zero_mul, sub_zero, one_mul, add_zero, mul_zero, add_zero]
  have hprod_r : (∏ p ∈ r, if hasLeftNeighbor r p then x / (1 - b (cellContent p) * x)
        else if hasBottomNeighbor r p then (0 : K) / 1 else 1) =
      ∏ u ∈ Finset.Icc (k + 1) M, x / (1 - b u * x) := by
    have hfilt : (∏ p ∈ r, if hasLeftNeighbor r p then x / (1 - b (cellContent p) * x)
          else if hasBottomNeighbor r p then (0 : K) / 1 else 1) =
        ∏ p ∈ r.filter (fun p ↦ cellContent p ≠ k), x / (1 - b (cellContent p) * x) := by
      rw [← Finset.prod_subset (Finset.filter_subset (fun p ↦ cellContent p ≠ k) r)]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hmem := Finset.mem_filter.mp hp
        rw [ite_eq_left ((hleft_iff p hmem.1).mpr hmem.2)]
      · intro p hp hnot
        have hck : cellContent p = k := by
          by_contra hc; exact hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
        rw [ite_eq_right (fun hL ↦ ((hleft_iff p hp).mp hL) hck), ite_eq_right (hnb p hp)]
    rw [hfilt]
    exact Finset.prod_bij (fun p _ ↦ cellContent p)
      (fun p hp ↦ by
        have hmem := Finset.mem_filter.mp hp
        have := Finset.inf'_le cellContent hmem.1; have := Finset.le_sup' cellContent hmem.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ hinj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 h)
      (fun u hu ↦ by
        rw [Finset.mem_Icc] at hu
        obtain ⟨p, hp, hc⟩ := hsurj u (by omega) hu.2
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩, hc⟩)
      fun _ _ ↦ rfl
  rw [hprod_r]
  have hIcc_ins : Finset.Icc (k + 1) (M + 1) = insert (M + 1) (Finset.Icc (k + 1) M) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hstep : x / (1 - b (M + 1) * x) * ∏ u ∈ Finset.Icc (k + 1) M, x / (1 - b u * x) =
      ∏ u ∈ Finset.Icc (k + 1) (M + 1), x / (1 - b u * x) := by
    rw [hIcc_ins, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  change x / (1 - b (M + 1) * x) * _ = _
  rw [hstep]
  exact (Finset.prod_bij (fun p _ ↦ cellContent p + 1)
    (fun p hp ↦ Finset.mem_Icc.mpr
      ⟨by have := Finset.inf'_le cellContent hp; omega,
       by have := Finset.le_sup' cellContent hp; omega⟩)
    (fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ (by omega))
    (fun u hu ↦ by
      rw [Finset.mem_Icc] at hu
      obtain ⟨p, hp, hc⟩ := hsurj (u - 1) (by omega) (by omega)
      exact ⟨p, hp, by omega⟩)
    fun _ _ ↦ rfl).symm

/-- **Theorem `thm:degenerations` (6)** (dual Schur functions, L1744, matching Theorem 3.4 of
[Mol09]): when $\lambda / \mu$ is a horizontal strip,
$s_{\lambda/\mu;0,b}(x/0) = s_{\mu/\mu;0,b}(x/0) \prod_{\alpha \in \lambda/\mu}
\frac{x}{1 - b_{c(\alpha)+1} x}$. -/
theorem ffSchur_one_dualSchur (b : ℤ → K) (x : K) {μ lam : YoungDiagram}
    (hhs : IsHorizontalStrip μ lam)
    (hx : ∀ k < windowPosBound 0 μ lam, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hdiag : ffSchur (fun _ ↦ 0) b ![x] ![0] μ μ ≠ 0) :
    ffSchur (fun _ ↦ 0) b ![x] ![0] μ lam =
      ffSchur (fun _ ↦ 0) b ![x] ![0] μ μ *
        ∏ α ∈ skewCells μ lam, x / (1 - b (cellContent α + 1) * x) := by
  rw [ffSchur_one_eq_self_mul_prod_ribbonWeight (fun _ ↦ 0) b x 0 hhs.1 hhs.hasNoTwoByTwo
    (fun _ _ ↦ by simp) hx hdiag]
  congr 1
  rw [Finset.prod_congr rfl fun r hr ↦ ribbonWeight_zero_a_zero_y_of_horizontalStrip b x hhs hr,
    prod_ribbons_eq_prod_skewCells]

/-! #### Part (1): Classical skew Schur functions on `TauCeti.skewSchurPoly` -/

/-- Single-step operator evaluation at $a = 0, b = 0, y = 0$: equals $t^{|\lambda| - |\mu|}$ on
horizontal strips and $0$ otherwise. -/
theorem infOpA_zero_zero_zero (t : K) (μ lam : YoungDiagram) :
    infOpA (fun _ ↦ (0 : K)) (fun _ ↦ 0) t 0 0 μ lam =
      by classical exact if IsHorizontalStrip μ lam then t ^ (lam.card - μ.card) else 0 := by
  classical
  by_cases hhs : IsHorizontalStrip μ lam
  · rw [ite_eq_left hhs]
    have hdiag : ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) ![t] ![0] μ μ = 1 := by
      rw [ffSchur_self (fun _ ↦ (0 : K)) (fun _ ↦ 0) ![t] ![0] μ
        (N := max (μ.colLen 0) (μ.rowLen 0) + 1) le_rfl (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]
      simp
    have h1 := ffSchur_one_dualSchur (fun _ ↦ (0 : K)) t hhs (fun _ _ ↦ by simp)
      (by rw [hdiag]; exact one_ne_zero)
    rw [ffSchur_one, Matrix.cons_val_zero, Matrix.cons_val_zero, ite_eq_left hhs.1, hdiag,
      one_mul] at h1
    rw [h1]
    simp only [zero_mul, sub_zero, div_one, Finset.prod_const, card_skewCells hhs.1]
  · rw [ite_eq_right hhs]
    exact infOpA_zero_a_zero_y_eq_zero_of_not_horizontalStrip (fun _ ↦ 0) t hhs

private lemma eval_skewSchurPoly_succ {n : ℕ} (x : Fin (n + 1) → K) (μ lam : YoungDiagram) :
    MvPolynomial.eval x (TauCeti.skewSchurPoly (n + 1) K μ lam) =
      ∑ ν ∈ lam.subdiagrams,
        MvPolynomial.eval (x ∘ Fin.castSucc) (TauCeti.skewSchurPoly n K μ ν) *
          (by
            classical
            exact if IsHorizontalStrip ν lam then x (Fin.last n) ^ (lam.card - ν.card) else 0) := by
  classical
  rw [TauCeti.eval_skewSchurPoly]
  let validNu : Finset YoungDiagram := lam.subdiagrams.filter (fun ν ↦ IsHorizontalStrip ν lam)
  have hrhs : (∑ ν ∈ lam.subdiagrams,
        MvPolynomial.eval (x ∘ Fin.castSucc) (TauCeti.skewSchurPoly n K μ ν) *
          (if IsHorizontalStrip ν lam then x (Fin.last n) ^ (lam.card - ν.card) else 0)) =
      ∑ ν ∈ validNu, ∑ T' : TauCeti.BoundedSkewSSYT n μ ν,
        (∏ i : Fin n, x i.castSucc ^ T'.weight i) * x (Fin.last n) ^ (lam.card - ν.card) := by
    have hsub : validNu ⊆ lam.subdiagrams := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp hν).2, TauCeti.eval_skewSchurPoly, Finset.sum_mul]
      rfl
    · intro ν hν hnot
      rw [ite_eq_right fun hhs ↦ hnot (Finset.mem_filter.mpr ⟨hν, hhs⟩), mul_zero]
  rw [hrhs]
  -- Construct bijection between `BoundedSkewSSYT (n + 1) μ lam` and
  -- `Σ ν ∈ validNu, BoundedSkewSSYT n μ ν`
  let cutDiagram (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam) : YoungDiagram :=
    { cells := μ.cells ∪ (lam.cells \ μ.cells).filter (fun c ↦ T.1 c.1 c.2 < n)
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
        have hi : i₁ ≤ i₂ := hle.1; have hj : j₁ ≤ j₂ := hle.2
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          YoungDiagram.mem_cells] at hmem ⊢
        rcases hmem with hμ | ⟨⟨hlam, hnotμ⟩, hlt⟩
        · exact Or.inl (μ.up_left_mem hi hj hμ)
        · by_cases h1μ : (i₁, j₁) ∈ μ
          · exact Or.inl h1μ
          · refine Or.inr ⟨⟨lam.up_left_mem hi hj hlam, h1μ⟩, ?_⟩
            have h12_lam : (i₁, j₂) ∈ lam := lam.up_left_mem hi le_rfl hlam
            have hrow : T.1 i₁ j₁ ≤ T.1 i₁ j₂ := T.1.row_weak_of_le hj h12_lam
            rcases eq_or_lt_of_le hi with rfl | hilt
            · exact lt_of_le_of_lt hrow hlt
            · have h12_notμ : (i₁, j₂) ∉ μ := fun hm ↦ h1μ (μ.up_left_mem le_rfl hj hm)
              exact lt_of_le_of_lt hrow ((T.1.col_strict hilt h12_notμ hlam).trans hlt) }
  have hcut_mem : ∀ (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam) (c : ℕ × ℕ),
      c ∈ cutDiagram T ↔ c ∈ μ ∨ (c ∈ lam ∧ c ∉ μ ∧ T.1 c.1 c.2 < n) := fun T c ↦ by
    change c ∈ (cutDiagram T).cells ↔ _
    simp [cutDiagram, and_assoc]
  have hcut_le : ∀ (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam),
      μ ≤ cutDiagram T ∧ cutDiagram T ≤ lam := fun T ↦
    ⟨fun c hc ↦ (hcut_mem T c).mpr (Or.inl hc),
     fun c hc ↦ ((hcut_mem T c).mp hc).elim (fun hm ↦ T.1.le hm) (fun h ↦ h.1)⟩
  have hcut_hs : ∀ (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam),
      IsHorizontalStrip (cutDiagram T) lam := fun T ↦ by
    refine ⟨(hcut_le T).2, fun i j h1 h2 ↦ ?_⟩
    rw [mem_skewCells_iff] at h1 h2
    have h1_notμ : (i, j) ∉ μ := fun hm ↦ h1.2 ((hcut_le T).1 hm)
    have h2_notμ : (i + 1, j) ∉ μ := fun hm ↦ h2.2 ((hcut_le T).1 hm)
    have h1_ge : n ≤ T.1 i j := not_lt.mp fun hlt ↦
      h1.2 ((hcut_mem T (i, j)).mpr (Or.inr ⟨h1.1, h1_notμ, hlt⟩))
    have h2_lt : T.1 (i + 1) j < n + 1 :=
      T.entry_lt (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr h2.1,
        by simpa using h2_notμ⟩)
    have hcol := T.1.col_strict (Nat.lt_add_one i) h1_notμ h2.1
    omega
  let restrictTab (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam) :
      TauCeti.BoundedSkewSSYT n μ (cutDiagram T) :=
    ⟨{ entry := fun i j ↦ if (i, j) ∈ cutDiagram T then T.1 i j else 0
       le := (hcut_le T).1
       row_weak' := fun {i j₁ j₂} hj hnot hmem ↦ by
         have h1 : (i, j₁) ∈ cutDiagram T := (cutDiagram T).up_left_mem le_rfl hj.le hmem
         simp only [h1, hmem, ↓reduceIte]
         exact T.1.row_weak' hj hnot ((hcut_le T).2 hmem)
       col_strict' := fun {i₁ i₂ j} hi hnot hmem ↦ by
         have h1 : (i₁, j) ∈ cutDiagram T := (cutDiagram T).up_left_mem hi.le le_rfl hmem
         simp only [h1, hmem, ↓reduceIte]
         exact T.1.col_strict' hi hnot ((hcut_le T).2 hmem)
       zeros_inner' := fun hm ↦ by simp [T.1.zeros_of_mem_inner hm]
       zeros' := fun hnot ↦ by simp [hnot] },
     fun i j hc ↦ by
       rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
       change (if (i, j) ∈ cutDiagram T then T.1 i j else 0) < n
       simp only [hc.1, ↓reduceIte]
       rcases (hcut_mem T (i, j)).mp hc.1 with hm | ⟨_, _, hlt⟩
       · exact absurd hm hc.2
       · exact hlt⟩
  let extendTab {ν : YoungDiagram} (hhs : IsHorizontalStrip ν lam)
      (T' : TauCeti.BoundedSkewSSYT n μ ν) : TauCeti.BoundedSkewSSYT (n + 1) μ lam :=
    ⟨{ entry := fun i j ↦ if (i, j) ∈ ν then T'.1 i j else if (i, j) ∈ lam then n else 0
       le := T'.1.le.trans hhs.1
       row_weak' := fun {i j₁ j₂} hj hnot hmem ↦ by
         by_cases h2 : (i, j₂) ∈ ν
         · have h1 : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le h2
           simp only [h1, h2, ↓reduceIte]; exact T'.1.row_weak' hj hnot h2
         · simp only [h2, hmem, ↓reduceIte]
           by_cases h1 : (i, j₁) ∈ ν
           · simp only [h1, ↓reduceIte]
             exact (T'.entry_lt (Finset.mem_sdiff.mpr
               ⟨(YoungDiagram.mem_cells _).mpr h1, by simpa using hnot⟩)).le
           · simp only [h1, lam.up_left_mem le_rfl hj.le hmem, ↓reduceIte, le_rfl]
       col_strict' := fun {i₁ i₂ j} hi hnot hmem ↦ by
         by_cases h2 : (i₂, j) ∈ ν
         · have h1 : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl h2
           simp only [h1, h2, ↓reduceIte]; exact T'.1.col_strict' hi hnot h2
         · have h1 : (i₁, j) ∈ ν := by
             by_contra h1not
             have huniq := (isHorizontalStrip_iff_col_unique.mp hhs).2 i₁ i₂ j
               (mem_skewCells_iff.mpr ⟨lam.up_left_mem hi.le le_rfl hmem, h1not⟩)
               (mem_skewCells_iff.mpr ⟨hmem, h2⟩)
             omega
           simp only [h1, h2, hmem, ↓reduceIte]
           exact T'.entry_lt (Finset.mem_sdiff.mpr
             ⟨(YoungDiagram.mem_cells _).mpr h1, by simpa using hnot⟩)
       zeros_inner' := fun hm ↦ by simp [T'.1.le hm, T'.1.zeros_of_mem_inner hm]
       zeros' := fun {i j} hnot ↦ by
         have hnotν : (i, j) ∉ ν := fun hm ↦ hnot (hhs.1 hm)
         simp [hnotν, hnot] },
     fun i j hc ↦ by
       rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
       change (if (i, j) ∈ ν then T'.1 i j else if (i, j) ∈ lam then n else 0) < n + 1
       by_cases hν : (i, j) ∈ ν
       · simp only [hν, ↓reduceIte]
         exact (T'.entry_lt (Finset.mem_sdiff.mpr
           ⟨(YoungDiagram.mem_cells _).mpr hν, by simpa using hc.2⟩)).trans (Nat.lt_succ_self n)
       · simp only [hν, hc.1, ↓reduceIte, Nat.lt_succ_self]⟩
  have hsum_sigma : (∑ ν ∈ validNu, ∑ T' : TauCeti.BoundedSkewSSYT n μ ν,
        (∏ i : Fin n, x i.castSucc ^ T'.weight i) * x (Fin.last n) ^ (lam.card - ν.card)) =
      ∑ p ∈ validNu.sigma (fun ν ↦ (Finset.univ : Finset (TauCeti.BoundedSkewSSYT n μ ν))),
        (∏ i : Fin n, x i.castSucc ^ p.2.weight i) * x (Fin.last n) ^ (lam.card - p.1.card) := by
    rw [Finset.sum_sigma]
  rw [hsum_sigma]
  refine Finset.sum_bij
    (fun (T : TauCeti.BoundedSkewSSYT (n + 1) μ lam) _ ↦ ⟨cutDiagram T, restrictTab T⟩)
    (fun T _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨YoungDiagram.mem_subdiagrams.mpr (hcut_le T).2, hcut_hs T⟩, Finset.mem_univ _⟩)
    (fun T₁ _ T₂ _ heq ↦ by
      have hν : cutDiagram T₁ = cutDiagram T₂ := congrArg Sigma.fst heq
      refine TauCeti.BoundedSkewSSYT.ext fun i j hc ↦ ?_
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
      by_cases h1 : (i, j) ∈ cutDiagram T₁
      · have h2 : (i, j) ∈ cutDiagram T₂ := hν ▸ h1
        have hfeq := congrArg (fun p : Σ ν : YoungDiagram, TauCeti.BoundedSkewSSYT n μ ν ↦
          p.2.1 i j) heq
        change (if (i, j) ∈ cutDiagram T₁ then T₁.1 i j else 0) =
          (if (i, j) ∈ cutDiagram T₂ then T₂.1 i j else 0) at hfeq
        simpa only [h1, h2, ↓reduceIte] using hfeq
      · have h2 : (i, j) ∉ cutDiagram T₂ := hν ▸ h1
        have he1 : T₁.1 i j = n := by
          have hlt := T₁.entry_lt (Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hc.1, by simpa using hc.2⟩)
          have hge : n ≤ T₁.1 i j := not_lt.mp fun h ↦
            h1 ((hcut_mem T₁ (i, j)).mpr (Or.inr ⟨hc.1, hc.2, h⟩))
          omega
        have he2 : T₂.1 i j = n := by
          have hlt := T₂.entry_lt (Finset.mem_sdiff.mpr
            ⟨(YoungDiagram.mem_cells _).mpr hc.1, by simpa using hc.2⟩)
          have hge : n ≤ T₂.1 i j := not_lt.mp fun h ↦
            h2 ((hcut_mem T₂ (i, j)).mpr (Or.inr ⟨hc.1, hc.2, h⟩))
          omega
        exact he1.trans he2.symm)
    (fun ⟨ν, T'⟩ hp ↦ by
      have hhs := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
      refine ⟨extendTab hhs T', Finset.mem_univ _, ?_⟩
      have hcut_eq : cutDiagram (extendTab hhs T') = ν := by
        ext ⟨i, j⟩
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, hcut_mem]
        constructor
        · rintro (hm | ⟨hlam, hnotμ, hlt⟩)
          · exact T'.1.le hm
          · by_contra hnotν
            change (if (i, j) ∈ ν then T'.1 i j else if (i, j) ∈ lam then n else 0) < n at hlt
            simp only [hnotν, hlam, ↓reduceIte, lt_self_iff_false] at hlt
        · intro hν
          by_cases hμ : (i, j) ∈ μ
          · exact Or.inl hμ
          · refine Or.inr ⟨hhs.1 hν, hμ, ?_⟩
            change (if (i, j) ∈ ν then T'.1 i j else if (i, j) ∈ lam then n else 0) < n
            simp only [hν, ↓reduceIte]
            exact T'.entry_lt (Finset.mem_sdiff.mpr
              ⟨(YoungDiagram.mem_cells _).mpr hν, by simpa using hμ⟩)
      have hsigma : ∀ (ν₁ ν₂ : YoungDiagram) (h : ν₁ = ν₂)
          (A : TauCeti.BoundedSkewSSYT n μ ν₁) (B : TauCeti.BoundedSkewSSYT n μ ν₂),
          (∀ i j, A.1 i j = B.1 i j) →
          (⟨ν₁, A⟩ : Σ ν, TauCeti.BoundedSkewSSYT n μ ν) = ⟨ν₂, B⟩ := by
        rintro ν₁ _ rfl A B h; congr 1; exact TauCeti.BoundedSkewSSYT.ext fun i j _ ↦ h i j
      exact hsigma _ _ hcut_eq _ _ fun i j ↦ by
        change (if (i, j) ∈ cutDiagram (extendTab hhs T') then
          (if (i, j) ∈ ν then T'.1 i j else if (i, j) ∈ lam then n else 0) else 0) = T'.1 i j
        by_cases hν : (i, j) ∈ ν
        · have hc : (i, j) ∈ cutDiagram (extendTab hhs T') := hcut_eq.symm ▸ hν
          simp only [hc, hν, ↓reduceIte]
        · have hc : (i, j) ∉ cutDiagram (extendTab hhs T') := hcut_eq.symm ▸ hν
          simp only [hc, ↓reduceIte, T'.1.zeros hν])
    fun T _ ↦ by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [TauCeti.BoundedSkewSSYT.weight_apply,
          TauCeti.SkewSemistandardYoungTableau.content_apply]
        congr 1; ext ⟨r, c⟩
        simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]
        constructor
        · rintro ⟨⟨hlam, hnotμ⟩, heq⟩
          have hlt : T.1 r c < n := heq ▸ i.isLt
          have hcut : (r, c) ∈ cutDiagram T := (hcut_mem T (r, c)).mpr (Or.inr ⟨hlam, hnotμ, hlt⟩)
          refine ⟨⟨hcut, hnotμ⟩, ?_⟩
          change (if (r, c) ∈ cutDiagram T then T.1 r c else 0) = (i : ℕ)
          simp only [hcut, ↓reduceIte, heq, Fin.val_castSucc]
        · rintro ⟨⟨hcut, hnotμ⟩, heq⟩
          change (if (r, c) ∈ cutDiagram T then T.1 r c else 0) = (i : ℕ) at heq
          simp only [hcut, ↓reduceIte] at heq
          exact ⟨⟨(hcut_le T).2 hcut, hnotμ⟩, heq⟩
      · congr 1
        rw [TauCeti.BoundedSkewSSYT.weight_apply,
          TauCeti.SkewSemistandardYoungTableau.content_apply]
        have hfilt : (lam.cells \ μ.cells).filter (fun c ↦ T.1 c.1 c.2 = (Fin.last n : ℕ)) =
            lam.cells \ (cutDiagram T).cells := by
          ext ⟨r, c⟩
          simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, Fin.val_last]
          constructor
          · rintro ⟨⟨hlam, hnotμ⟩, heq⟩
            refine ⟨hlam, fun hcut ↦ ?_⟩
            rcases (hcut_mem T (r, c)).mp hcut with hμ | ⟨_, _, hlt⟩
            · exact hnotμ hμ
            · dsimp only at hlt; omega
          · rintro ⟨hlam, hnotcut⟩
            have hnotμ : (r, c) ∉ μ := fun hm ↦ hnotcut ((hcut_le T).1 hm)
            have hlt := T.entry_lt (Finset.mem_sdiff.mpr
              ⟨(YoungDiagram.mem_cells _).mpr hlam, by simpa using hnotμ⟩)
            have hge : n ≤ T.1 r c := not_lt.mp fun h ↦
              hnotcut ((hcut_mem T (r, c)).mpr (Or.inr ⟨hlam, hnotμ, h⟩))
            exact ⟨⟨hlam, hnotμ⟩, by omega⟩
        rw [hfilt, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (hcut_le T).2)]

/-- **Theorem `thm:degenerations` (1)** (classical skew Schur functions):
$s_{\lambda/\mu;0,0}(x/0) = s_{\lambda/\mu}(x)$, stated directly on `TauCeti.skewSchurPoly`. -/
theorem ffSchur_zero_zero_zero_eq_eval_skewSchurPoly {n : ℕ} (x : Fin n → K)
    (μ lam : YoungDiagram) :
    ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) x (fun _ ↦ 0) μ lam =
      MvPolynomial.eval x (TauCeti.skewSchurPoly n K μ lam) := by
  classical
  induction n generalizing lam with
  | zero =>
    rw [ffSchur_zero]
    by_cases h : μ = lam
    · subst h; rw [ite_eq_left rfl, TauCeti.skewSchurPoly_self, map_one]
    · rw [ite_eq_right h]
      by_cases hle : μ ≤ lam
      · have hne : (lam.cells \ μ.cells).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
            YoungDiagram.cells_subset_iff] at hemp
          exact h (le_antisymm hle hemp)
        obtain ⟨⟨i, j⟩, hc⟩ := hne
        have : IsEmpty (TauCeti.BoundedSkewSSYT 0 μ lam) :=
          ⟨fun T ↦ Nat.not_lt_zero _ (T.entry_lt hc)⟩
        rw [TauCeti.eval_skewSchurPoly, Fintype.sum_empty]
      · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hle, map_zero]
  | succ n ih =>
    rw [ffSchur_succ, eval_skewSchurPoly_succ]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) (x ∘ Fin.castSucc) (fun _ ↦ 0) μ ν * _ = _
    rw [ih (x ∘ Fin.castSucc) ν, infOpA_zero_zero_zero]

/-! #### Parts (4) & (5): Frobenius–Schur and factorial supersymmetric Schur functions (`b = 0`) -/

/-- For $b = 0$, the empty-skew evaluation is identically $1$: $s_{\mu/\mu;a,0}(x/y) = 1$. -/
theorem ffSchur_b_zero_self (a : ℤ → K) {n : ℕ} (x y : Fin n → K) (μ : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) x y μ μ = 1 := by
  rw [ffSchur_self a (fun _ ↦ 0) x y μ (N := max (μ.colLen 0) (μ.rowLen 0) + 1) le_rfl
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  simp

/-- **Theorem `thm:degenerations` (4) & (5)** (Frobenius–Schur / factorial supersymmetric Schur
functions, L1728–1733, matching Proposition 4.3 of [OlRV03]):
for $b = 0$, single-variable branching weights are given unconditionally by
$s_{\lambda/\mu;a,0}(x/y) = \prod_{r \in R(\lambda/\mu)} (x + y) \prod_{\alpha \in r} \dots$. -/
theorem ffSchur_one_b_zero (a : ℤ → K) (x y : K) {μ lam : YoungDiagram}
    (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam) :
    ffSchur a (fun _ ↦ 0) ![x] ![y] μ lam =
      ∏ r ∈ ribbons μ lam, (x + y) *
        ∏ α ∈ r, if hasLeftNeighbor r α then x - a (cellContent α)
          else if hasBottomNeighbor r α then y + a (cellContent α) else 1 := by
  have hdiag : ffSchur a (fun _ ↦ 0) ![x] ![y] μ μ = 1 := ffSchur_b_zero_self a ![x] ![y] μ
  rw [ffSchur_one_eq_self_mul_prod_ribbonWeight a (fun _ ↦ 0) x y hle hno
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (by rw [hdiag]; exact one_ne_zero), hdiag, one_mul]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  obtain ⟨hne, _, _, _, _, _⟩ := ribbon_maya hle hno hr
  rw [ribbonWeight_def, dite_eq_left hne]
  simp only [mul_zero, sub_zero, one_mul, zero_mul, add_zero, div_one]

/-- Unconditional $x$-symmetry when $b = 0$. -/
theorem ffSchur_b_zero_perm_x (a : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) (x ∘ σ) y μ lam = ffSchur a (fun _ ↦ 0) x y μ lam :=
  ffSchur_perm_x a (fun _ ↦ 0) x y σ μ lam (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Unconditional $y$-symmetry when $b = 0$. -/
theorem ffSchur_b_zero_perm_y (a : ℤ → K) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) x (y ∘ σ) μ lam = ffSchur a (fun _ ↦ 0) x y μ lam :=
  ffSchur_perm_y a (fun _ ↦ 0) x y σ μ lam (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Unconditional cancellation when $b = 0$. -/
theorem ffSchur_b_zero_snoc_cancel (a : ℤ → K) {n : ℕ} (x y : Fin n → K) (t : K)
    (μ lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) (Fin.snoc x t) (Fin.snoc y (-t)) μ lam =
      ffSchur a (fun _ ↦ 0) x y μ lam :=
  ffSchur_snoc_cancel a (fun _ ↦ 0) x y t μ lam (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Unconditional $t$-factorization when $b = 0$. -/
theorem ffSchur_b_zero_split_t (a : ℤ → K) {n : ℕ} (x y t : Fin n → K) (μ lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) x y μ lam =
      ∑ ν ∈ lam.subdiagrams,
        ffSchur a (fun _ ↦ 0) x (fun i ↦ -t i) μ ν * ffSchur a (fun _ ↦ 0) t y ν lam :=
  ffSchur_split_t a (fun _ ↦ 0) x y t μ lam (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-! #### Part (2): Supersymmetric Schur functions (`a = 0, b = 0`) -/

/-- **Theorem `thm:degenerations` (2a)** (supersymmetric Schur functions, single-variable ribbon
weight): $s_{\lambda/\mu;0,0}(x/y) = \prod_{r \in R(\lambda/\mu)} (x + y) \prod_{\alpha \in r}
\dots$. -/
theorem ffSchur_one_zero_zero (x y : K) {μ lam : YoungDiagram}
    (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam) :
    ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) ![x] ![y] μ lam =
      ∏ r ∈ ribbons μ lam, (x + y) *
        ∏ α ∈ r, if hasLeftNeighbor r α then x
          else if hasBottomNeighbor r α then y else 1 := by
  simpa only [sub_zero, add_zero] using ffSchur_one_b_zero (fun _ ↦ (0 : K)) x y hle hno

/-- Dual-variable classical skew Schur specialization:
$s_{\lambda/\mu;0,0}(0/y) = s_{\lambda'/\mu'}(y)$. -/
theorem ffSchur_zero_zero_zero_x_eq_eval_skewSchurPoly_transpose {n : ℕ} (y : Fin n → K)
    (μ lam : YoungDiagram) :
    ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) (fun _ ↦ 0) y μ lam =
      MvPolynomial.eval y (TauCeti.skewSchurPoly n K μ.transpose lam.transpose) := by
  have hdz : dualSeq (fun _ : ℤ ↦ (0 : K)) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp [dualSeq_apply]
  have hop : ∀ (t : K) (ν ρ : YoungDiagram),
      infOpA (fun _ ↦ (0 : K)) (fun _ ↦ 0) 0 t 0 ν ρ =
        infOpA (fun _ ↦ (0 : K)) (fun _ ↦ 0) t 0 0 ν.transpose ρ.transpose := fun t ν ρ ↦ by
    classical
    rw [infOpA_duality, hdz, infOpA_zero_zero_zero]
    set ν' := ν.transpose; set ρ' := ρ.transpose
    by_cases hcond : ν' ≤ ρ' ∧ HasNoTwoByTwo ν' ρ'
    · have hdiag : infOpAHat (fun _ ↦ (0 : K)) (fun _ ↦ 0) t 0 0 ρ' ρ' = 1 := by
        rw [infOpAHat_duality, hdz]
        simpa [ffSchur_one] using ffSchur_b_zero_self (fun _ ↦ (0 : K)) ![0] ![t] ρ'.transpose
      have hrib_prod := infOpAHat_div_diag_eq_prod_dualRibbonWeight (fun _ ↦ (0 : K)) (fun _ ↦ 0)
        t 0 0 hcond.1 hcond.2 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (by rw [hdiag]; exact one_ne_zero)
      rw [hdiag, div_one, shiftSeq_zero] at hrib_prod
      rw [hrib_prod]
      by_cases hhs : IsHorizontalStrip ν' ρ'
      · rw [ite_eq_left hhs]
        have heach : ∀ r ∈ ribbons ν' ρ', dualRibbonWeight (fun _ ↦ (0 : K)) (fun _ ↦ 0) t 0 r =
            ∏ _α ∈ r, t := fun r hr ↦ by
          obtain ⟨hne, hrib, _, _, _, _⟩ := ribbon_maya hcond.1 hcond.2 hr
          obtain ⟨_, _, hinj, hsurj, hadj⟩ := isRibbon_iff.mp hrib
          set k := r.inf' hne cellContent; set M := r.sup' hne cellContent
          have hkM : k ≤ M := (Finset.inf'_le cellContent hne.choose_spec).trans
            (Finset.le_sup' cellContent hne.choose_spec)
          have hntop : ∀ p ∈ r, ¬ hasTopNeighbor r p := fun p hp htop ↦ by
            have htop' := hasTopNeighbor_iff.mp htop
            have hp_sk : p ∈ skewCells ν' ρ' := by
              rw [ribbons_def] at hr; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr
              exact (Finset.mem_filter.mp hp).1
            have ht_sk : (p.1 - 1, p.2) ∈ skewCells ν' ρ' := by
              rw [ribbons_def] at hr; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr
              exact (Finset.mem_filter.mp htop'.2).1
            exact hhs.2 (p.1 - 1) p.2 ht_sk (by rwa [Nat.sub_add_cancel htop'.1])
          have hright_iff : ∀ p ∈ r, hasRightNeighbor r p ↔ cellContent p ≠ M := fun p hp ↦ by
            constructor
            · intro hR heq
              have hgt : M < cellContent (p.1, p.2 + 1) := by
                simp [cellContent_apply] at heq ⊢; omega
              have := Finset.le_sup' cellContent (hasRightNeighbor_iff.mp hR); omega
            · intro hneM
              have hge : k ≤ cellContent p + 1 := by have := Finset.inf'_le cellContent hp; omega
              have hle : cellContent p + 1 ≤ M := by have := Finset.le_sup' cellContent hp; omega
              obtain ⟨p', hp', hc'⟩ := hsurj (cellContent p + 1) hge hle
              rcases hadj p hp p' hp' hc'.symm with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
              · exact hasRightNeighbor_iff.mpr
                  ((Prod.ext hr1 hr2 : (p.1, p.2 + 1) = p') ▸ hp')
              · exact absurd (hasTopNeighbor_iff.mpr
                  ⟨by omega, (Prod.ext (by omega) hr2 : (p.1 - 1, p.2) = p') ▸ hp'⟩) (hntop p hp)
          rw [dualRibbonWeight_def, dite_eq_left hne]; dsimp only
          simp only [mul_zero, sub_zero, one_mul, add_zero, zero_mul, div_one]
          obtain ⟨pM, hpM, hcM⟩ := hsurj M hkM le_rfl
          have hfac : ∀ p ∈ r, (if hasRightNeighbor r p then t
              else if hasTopNeighbor r p then (0 : K) else 1) =
              if p = pM then 1 else t := fun p hp ↦ by
            by_cases hpeq : p = pM
            · subst hpeq
              rw [ite_eq_left rfl, ite_eq_right (fun hR ↦ (hright_iff p hp).mp hR hcM),
                ite_eq_right (hntop p hp)]
            · have hneM : cellContent p ≠ M := fun hc ↦ hpeq (hinj hp hpM (hc.trans hcM.symm))
              rw [ite_eq_right hpeq, ite_eq_left ((hright_iff p hp).mpr hneM)]
          rw [Finset.prod_congr rfl hfac]
          have hrm : (∏ _p ∈ r.erase pM, t) * t = ∏ _p ∈ r, t := by
            rw [mul_comm, Finset.mul_prod_erase r (fun _ ↦ t) hpM]
          have hrew : (∏ p ∈ r, if p = pM then (1 : K) else t) = ∏ _p ∈ r.erase pM, t := by
            rw [← Finset.prod_erase_mul r _ hpM, ite_eq_left rfl, mul_one]
            exact Finset.prod_congr rfl fun p hp ↦ ite_eq_right (Finset.mem_erase.mp hp).1
          rw [hrew, mul_comm, hrm]
        rw [Finset.prod_congr rfl heach, prod_ribbons_eq_prod_skewCells, Finset.prod_const,
          card_skewCells hcond.1]
      · rw [ite_eq_right hhs]
        have hex : ∃ r ∈ ribbons ν' ρ', ∃ p ∈ r, hasBottomNeighbor r p := by
          by_contra hall; push Not at hall
          exact hhs (isHorizontalStrip_iff_noTwoByTwo_noBottom.mpr ⟨hcond.1, hcond.2, hall⟩)
        obtain ⟨r, hr, p, hp, hbot⟩ := hex
        obtain ⟨hne, hrib, _, _, _, _⟩ := ribbon_maya hcond.1 hcond.2 hr
        have hinj := (isRibbon_iff.mp hrib).2.2.1
        refine Finset.prod_eq_zero hr ?_
        rw [dualRibbonWeight_def, dite_eq_left hne]; dsimp only
        have hq_mem : (p.1 + 1, p.2) ∈ r := hasBottomNeighbor_iff.mp hbot
        have hq_top : hasTopNeighbor r (p.1 + 1, p.2) := by
          rw [hasTopNeighbor_iff]; exact ⟨Nat.succ_pos _, by simpa using hp⟩
        have hq_notR : ¬ hasRightNeighbor r (p.1 + 1, p.2) := fun hR ↦ by
          have heq := hinj (hasRightNeighbor_iff.mp hR) hp (by simp [cellContent_apply])
          have h1 := congrArg Prod.fst heq; dsimp at h1; omega
        have hfac0 : (if hasRightNeighbor r (p.1 + 1, p.2) then
              (t - (0 : K)) / (1 - 0 * t)
            else if hasTopNeighbor r (p.1 + 1, p.2) then
              (0 + (0 : K)) / (1 + 0 * 0)
            else 1) = 0 := by
          rw [ite_eq_right hq_notR, ite_eq_left hq_top]; simp
        rw [Finset.prod_eq_zero hq_mem hfac0, mul_zero]
    · have hnot_hs : ¬ IsHorizontalStrip ν' ρ' := fun h ↦ hcond ⟨h.1, h.hasNoTwoByTwo⟩
      rw [ite_eq_right hnot_hs, infOpAHat_eq_zero_of_not_le_or_twoByTwo _ _ _ _ 0 hcond]
  rw [← ffSchur_zero_zero_zero_eq_eval_skewSchurPoly]
  induction n generalizing lam with
  | zero =>
    classical
    simp only [ffSchur_zero]
    by_cases h : μ = lam
    · subst h; simp
    · have h' : μ.transpose ≠ lam.transpose := fun heq ↦
        h (by simpa [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose heq)
      simp [h, h']
  | succ n ih =>
    rw [ffSchur_succ, ffSchur_succ]
    have htr : ∀ {a b : YoungDiagram}, a ≤ b → a.transpose ≤ b.transpose :=
      fun h _ hm ↦ YoungDiagram.mem_transpose.mpr (h (YoungDiagram.mem_transpose.mp hm))
    refine Finset.sum_bij (fun ν _ ↦ ν.transpose)
      (fun ν hν ↦ YoungDiagram.mem_subdiagrams.mpr (htr (YoungDiagram.mem_subdiagrams.mp hν)))
      (fun ν₁ _ ν₂ _ h ↦ by
        simpa [YoungDiagram.transpose_transpose] using congrArg YoungDiagram.transpose h)
      (fun ν' hν' ↦ ⟨ν'.transpose, YoungDiagram.mem_subdiagrams.mpr
        (by simpa [YoungDiagram.transpose_transpose] using
          htr (YoungDiagram.mem_subdiagrams.mp hν')), ν'.transpose_transpose⟩)
      fun ν _ ↦ by
        change ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) (fun _ ↦ 0) (y ∘ Fin.castSucc) μ ν * _ =
          ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) (y ∘ Fin.castSucc) (fun _ ↦ 0)
            μ.transpose ν.transpose * _
        rw [ih (y ∘ Fin.castSucc) ν, hop (y (Fin.last n)) ν lam]

/-- **Theorem `thm:degenerations` (2)** (Berele–Regev expansion of supersymmetric Schur functions
on canonical `TauCeti.skewSchurPoly`):
$s_{\lambda/\mu;0,0}(x/y) = \sum_{\nu \subseteq \lambda} s_{\nu/\mu}(x) s_{\lambda'/\nu'}(y)$. -/
theorem ffSchur_zero_zero_eq_sum_skewSchurPoly {n : ℕ} (x y : Fin n → K) (μ lam : YoungDiagram) :
    ffSchur (fun _ ↦ (0 : K)) (fun _ ↦ 0) x y μ lam =
      ∑ ν ∈ lam.subdiagrams,
        MvPolynomial.eval x (TauCeti.skewSchurPoly n K μ ν) *
          MvPolynomial.eval y (TauCeti.skewSchurPoly n K ν.transpose lam.transpose) := by
  have hsplit := ffSchur_b_zero_split_t (fun _ ↦ (0 : K)) x y (fun _ ↦ 0) μ lam
  simp only [neg_zero] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [ffSchur_zero_zero_zero_eq_eval_skewSchurPoly,
    ffSchur_zero_zero_zero_x_eq_eval_skewSchurPoly_transpose]

/-! #### Part (3): Factorial Schur functions (`b = 0`, `y_i = dualSeq a (i + 1)`) -/

/-- **Theorem `thm:degenerations` (3a)** (single-variable factorial Schur branching weight at
$b = 0, y = a'_1 = -a_0$). -/
theorem ffSchur_one_factorial (a : ℤ → K) (x : K) {μ lam : YoungDiagram}
    (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam) :
    ffSchur a (fun _ ↦ 0) ![x] ![dualSeq a 1] μ lam =
      ∏ r ∈ ribbons μ lam, (x - a 0) *
        ∏ α ∈ r, if hasLeftNeighbor r α then x - a (cellContent α)
          else if hasBottomNeighbor r α then a (cellContent α) - a 0 else 1 := by
  rw [ffSchur_one_b_zero a x (dualSeq a 1) hle hno]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [dualSeq_apply, show -(1 : ℤ) + 1 = 0 by ring, ← sub_eq_add_neg]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  split_ifs <;> ring

/-- Single-variable straight-shape factorial Schur function: vanishes if $\ell(\lambda) > 1$ and
equals $(x \mid \tau^{-1} a)^{\lambda_1} = \prod_{j=0}^{\lambda_1 - 1} (x - a_j)$ otherwise. -/
theorem ffSchur_one_factorial_bot (a : ℤ → K) (x : K) (lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) ![x] ![dualSeq a 1] ⊥ lam =
      if lam.colLen 0 ≤ 1 then shiftedPowNat x (shiftSeq (-1) a) (lam.rowLen 0) else 0 := by
  by_cases hcol : lam.colLen 0 ≤ 1
  · rw [ite_eq_left hcol]
    rcases Nat.eq_zero_or_pos (lam.rowLen 0) with hr0 | hrpos
    · have hbot : lam = ⊥ := by
        ext ⟨i, j⟩
        change (i, j) ∈ lam ↔ (i, j) ∈ (⊥ : YoungDiagram)
        rw [YoungDiagram.mem_iff_lt_rowLen]
        simp only [YoungDiagram.notMem_bot, iff_false]
        have := lam.rowLen_anti 0 i (Nat.zero_le i); omega
      subst hbot; simpa using ffSchur_b_zero_self a ![x] ![dualSeq a 1] ⊥
    · have hhook : lam = hookDiagram (lam.rowLen 0 - 1) 0 := by
        ext ⟨i, j⟩
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_hookDiagram_iff,
          YoungDiagram.mem_iff_lt_rowLen]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [true_and, Nat.zero_le]; omega
        · have hrow0 : lam.rowLen i = 0 := lam.rowLen_eq_zero_of_colLen_le (by omega)
          simp only [hrow0, hi0, Nat.le_zero, false_and, or_self, Nat.not_lt_zero]
      conv_lhs => rw [hhook]
      rw [ffSchur_one_hook a (fun _ ↦ 0) x (dualSeq a 1) (lam.rowLen 0 - 1) 0
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)]
      have hdz : dualSeq (fun _ : ℤ ↦ (0 : K)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [dualSeq_apply]
      rw [hdz]
      simp only [dualSeq_apply, mul_zero, zero_mul, sub_zero, doubleShiftedPow_def,
        shiftedPow_ofNat, dualShiftedPow_ofNat, dualShiftedPowNat_def, Finset.prod_const_one,
        div_one, one_mul, shiftedPowNat_zero, mul_one, show -(1 : ℤ) + 1 = 0 by ring,
        ← sub_eq_add_neg]
      conv_rhs => rw [show lam.rowLen 0 = (lam.rowLen 0 - 1) + 1 by omega]
      rw [shiftedPowNat_shiftSeq_neg_one]
  · rw [ite_eq_right hcol]
    by_cases hno : HasNoTwoByTwo ⊥ lam
    · rw [ffSchur_one_factorial a x bot_le hno]
      have h00 : (0, 0) ∈ skewCells ⊥ lam := mem_skewCells_iff.mpr
        ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), YoungDiagram.notMem_bot _⟩
      have h10 : (1, 0) ∈ skewCells ⊥ lam := mem_skewCells_iff.mpr
        ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), YoungDiagram.notMem_bot _⟩
      obtain ⟨r, hr, hp0, hp1⟩ := exists_ribbon_mem_vertical h00 h10
      refine Finset.prod_eq_zero hr ?_
      have hfac0 : (if hasLeftNeighbor r (0, 0) then x - a (cellContent (0, 0))
          else if hasBottomNeighbor r (0, 0) then a (cellContent (0, 0)) - a 0 else 1) = 0 := by
        have hnotL : ¬ hasLeftNeighbor r (0, 0) := by simp [hasLeftNeighbor_iff]
        rw [ite_eq_right hnotL, ite_eq_left (hasBottomNeighbor_iff.mpr hp1)]
        simp [cellContent_apply]
      rw [Finset.prod_eq_zero hp0 hfac0, mul_zero]
    · exact ffSchur_one_eq_zero_of_not_noTwoByTwo a (fun _ ↦ 0) x (dualSeq a 1) hno

/-- **Theorem `thm:degenerations` (3b)** (multi-variable factorial Schur vanishing):
at $b = 0$ and $y_i = a'_{i+1} = -a_{-i}$ for $i \in \mathrm{Fin}\, n$,
$s_{\lambda;a,0}(x/a') = 0$ whenever $\ell(\lambda) > n$. -/
theorem ffSchur_factorial_eq_zero_of_lt_colLen (a : ℤ → K) {n : ℕ} (x : Fin n → K)
    {lam : YoungDiagram} (h : n < lam.colLen 0) :
    ffSchur a (fun _ ↦ 0) x (fun i : Fin n ↦ dualSeq a ((i : ℤ) + 1)) ⊥ lam = 0 := by
  induction n generalizing lam with
  | zero =>
    classical
    rw [ffSchur_zero]
    have hne : ⊥ ≠ lam := fun heq ↦ by subst heq; simp at h
    exact ite_eq_right hne
  | succ n ih =>
    rw [ffSchur_succ]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    by_cases hν_col : n < ν.colLen 0
    · have h0 := ih (x ∘ Fin.castSucc) hν_col
      change ffSchur a (fun _ ↦ 0) (x ∘ Fin.castSucc)
        (fun i : Fin n ↦ dualSeq a ((i : ℤ) + 1)) ⊥ ν * _ = 0
      rw [h0, zero_mul]
    · have hle : ν ≤ lam := YoungDiagram.mem_subdiagrams.mp hν
      by_cases hno : HasNoTwoByTwo ν lam
      · have h1 : (n, 0) ∈ skewCells ν lam := mem_skewCells_iff.mpr
          ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega),
            fun hm ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega⟩
        have h2 : (n + 1, 0) ∈ skewCells ν lam := mem_skewCells_iff.mpr
          ⟨YoungDiagram.mem_iff_lt_colLen.mpr h,
            fun hm ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega⟩
        have hstep := skew_step_adj hle hno h2 h1 (by simp [cellContent_apply])
        rcases hstep with ⟨⟨heq, _⟩, _, _⟩ | ⟨_, hl, hm⟩
        · omega
        · classical
          set N := windowNegBound 0 ν lam; set M := windowPosBound 0 ν lam
          set q := cellContent (n, 0)
          have hq_val : q = -(n : ℤ) := by simp [q, cellContent_apply]
          have hqC : q ∈ (skewCells ν lam).image cellContent :=
            Finset.mem_image.mpr ⟨(n, 0), h1, rfl⟩
          have hq1C : q - 1 ∈ (skewCells ν lam).image cellContent :=
            Finset.mem_image.mpr ⟨(n + 1, 0), h2, by simp [q, cellContent_apply]; omega⟩
          have hqb := skewCells_content_bounds hqC
          have hwb := windowBounds_ineq 0 ν lam
          let k₀ : Fin (N + M) := ⟨(q + (N : ℤ) - 1).toNat, by omega⟩
          have hk₀_eq : ((k₀ : ℕ) : ℤ) - (N : ℤ) + 1 = q := by dsimp [k₀]; omega
          have hforc := forcedHoriz_windowState_eq (n := N) (m := M) 0 le_rfl hle hno k₀
          dsimp only at hforc
          simp only [hk₀_eq, sub_zero] at hforc
          have hwt0 : vertexWeight (x (Fin.last n)) (dualSeq a ((Fin.last n : ℕ) + 1))
              (windowSeq N M a k₀) (windowSeq N M (fun _ ↦ 0) k₀)
              (forcedHoriz (windowState N M 0 ν) (windowState N M 0 lam) k₀.castSucc)
              (windowState N M 0 ν k₀) (windowState N M 0 lam k₀)
              (forcedHoriz (windowState N M 0 ν) (windowState N M 0 lam) k₀.succ) = 0 := by
            rw [hforc.1, hforc.2.1, hforc.2.2.1, hforc.2.2.2,
              decide_eq_true hq1C, decide_eq_true hm, decide_eq_true hl, decide_eq_true hqC,
              vertexWeight_tttt]
            simp only [windowSeq_apply, hk₀_eq, hq_val, Fin.val_last, dualSeq_apply]
            rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring]
            ring
          have hop0 : infOpA a (fun _ ↦ 0) (x (Fin.last n))
              (dualSeq a ((Fin.last n : ℕ) + 1)) 0 ν lam = 0 := by
            rw [infOpA_def, finNormOpA_def, opA_eq_ite_forcedHoriz,
              ite_eq_left ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr ⟨hle, hno⟩),
              Finset.prod_eq_zero (Finset.mem_univ k₀) hwt0, zero_div]
          rw [hop0, mul_zero]
      · rw [infOpA_eq_zero_of_not_le_or_twoByTwo a (fun _ ↦ 0) _ _ 0 (fun h' ↦ hno h'.2), mul_zero]

/-- **Theorem `thm:degenerations` (3c)** (symmetry of factorial Schur specialization in $x$). -/
theorem ffSchur_factorial_perm (a : ℤ → K) {n : ℕ} (x : Fin n → K) (σ : Equiv.Perm (Fin n))
    (μ lam : YoungDiagram) :
    ffSchur a (fun _ ↦ 0) (x ∘ σ) (fun i : Fin n ↦ dualSeq a ((i : ℤ) + 1)) μ lam =
      ffSchur a (fun _ ↦ 0) x (fun i : Fin n ↦ dualSeq a ((i : ℤ) + 1)) μ lam :=
  ffSchur_b_zero_perm_x a x (fun i : Fin n ↦ dualSeq a ((i : ℤ) + 1)) σ μ lam

end Degenerations

end Papers.arxiv_2301_12110
