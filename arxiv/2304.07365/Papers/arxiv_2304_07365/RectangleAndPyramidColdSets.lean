module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer,
"Freezing and Cold Sets for Digital Cones and Suspensions", arXiv:2304.07365 (v4),
https://arxiv.org/abs/2304.07365v4 (arXiv math.GT, 2026-07-20).
Original paper copyright (c) 2023-2026 Laurence Boxer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2304_07365.ConesAndSuspensions
public import Papers.arxiv_2304_07365.Pyramids

import Mathlib.Tactic.FinCases

/-!
# Centered Squares, Integer Rectangles, and Cold Sets for Digital Pyramids

Formalization of Section 4 (`963–1289`) of Laurence Boxer, *"Freezing and Cold Sets for Digital
Cones and Suspensions"* (`mainJuly20.tex`, `arXiv:2304.07365v4`),
under standard Lean axioms.

## Main declarations

* `centeredSquare`, `centeredSquareCorners`, `digitalPyramidIsoCenteredSquare`,
  `image_pyramidSlice_digitalPyramidIsoCenteredSquare`,
  `image_pyramidSliceCorners_digitalPyramidIsoCenteredSquare`.
* `intRectangle`, `latticeBoundary_subset_of_isFreezingSet_intRectangle`,
  `isMinimalFreezingSet_latticeBoundary_intRectangle`, `eq_of_isMinimalFreezingSet_intRectangle`,
  `not_isMinimalFreezingSet_latticeBoundary_intRectangle_zero`.
* `isSColdSet_latticeBoundary_sdiff_centeredSquare`, `centeredSquare_corner_mem_four_block_of_fix`,
  `not_remark4_7_two_values_centeredSquare`, `isSColdSet_pyramidSlice_sdiff_digitalPyramid`.
* `not_isSColdSet_solidPyramidSlice_sdiff_digitalSolidPyramid`, `not_remark4_10_cold_solidPyramid`,
  `isSColdSet_insert_apex_solidPyramidSlice_sdiff_digitalSolidPyramid`.

## Source correspondence

* `Lemma 4.1` (`\label{pyramidLikeSquare}`, 963–980): `digitalPyramidIsoCenteredSquare` and slices.
* `Theorem 4.2` (`\label{uniqueRectangleFreezer}`, 982–990): `intRectangle` freezing uniqueness.
* `Theorem 4.6` (`\label{ColdOrLimitedSquare}`, 1182–1228): `centeredSquare` `1`-cold sets.
* `Remark 4.7` (1230–1246): 4-value bound + 2-value counterexample.
* `Corollary 4.8` (`\label{P_nCold}`, 1248–1272): `isSColdSet_pyramidSlice_sdiff_digitalPyramid`.
* `Remark 4.10` (1281–1289): solid pyramid counterexample and apex-augmented repair.
-/

public section

namespace Papers.arxiv_2304_07365

open SimpleGraph Combinatorics.Grid

/-! ### 1. Centered Squares and Lemma 4.1 -/

section CenteredSquareAndIso

/-- The centered discrete square `[-n, n]_ℤ²` in `Fin 2 → ℤ`. -/
@[expose] def centeredSquare (n : ℕ) : Set (Fin 2 → ℤ) :=
  {p | |p 0| ≤ n ∧ |p 1| ≤ n}

lemma mem_centeredSquare {n : ℕ} {p : Fin 2 → ℤ} :
    p ∈ centeredSquare n ↔ |p 0| ≤ n ∧ |p 1| ≤ n := Iff.rfl

/-- The four extreme corners `{(-n, -n), (n, -n), (n, n), (-n, n)}` of `centeredSquare n`. -/
@[expose] def centeredSquareCorners (n : ℕ) : Set (Fin 2 → ℤ) :=
  {p | (p 0 = -(n : ℤ) ∨ p 0 = (n : ℤ)) ∧ (p 1 = -(n : ℤ) ∨ p 1 = (n : ℤ))}

lemma mem_centeredSquareCorners {n : ℕ} {p : Fin 2 → ℤ} :
    p ∈ centeredSquareCorners n ↔
      (p 0 = -(n : ℤ) ∨ p 0 = (n : ℤ)) ∧ (p 1 = -(n : ℤ) ∨ p 1 = (n : ℤ)) := Iff.rfl

private lemma mem_latticeBoundary_centeredSquare {n : ℕ} {p : Fin 2 → ℤ} :
    p ∈ latticeBoundary 2 (centeredSquare n) ↔
      p ∈ centeredSquare n ∧ (|p 0| = (n : ℤ) ∨ |p 1| = (n : ℤ)) := by
  rw [mem_latticeBoundary]; constructor
  · rintro ⟨hp, y, hy, hadj⟩
    obtain ⟨i, hrest, hi⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    rw [abs_eq zero_le_one] at hi
    have hp0 := abs_le.mp (mem_centeredSquare.mp hp).1
    have hp1 := abs_le.mp (mem_centeredSquare.mp hp).2
    have hy' : ¬ (-(n : ℤ) ≤ y 0 ∧ y 0 ≤ n ∧ -(n : ℤ) ≤ y 1 ∧ y 1 ≤ n) := fun h ↦
      hy ⟨abs_le.mpr ⟨h.1, h.2.1⟩, abs_le.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
    refine ⟨hp, ?_⟩; match i with
    | 0 => have := hrest 1 (by decide); left; rw [abs_eq (Int.natCast_nonneg n)]; omega
    | 1 => have := hrest 0 (by decide); right; rw [abs_eq (Int.natCast_nonneg n)]; omega
  · rintro ⟨hp, hbd⟩; refine ⟨hp, ?_⟩
    have hstep : ∀ i : Fin 2, |p i| = (n : ℤ) →
        ∃ y, y ∉ centeredSquare n ∧ (intLatticeGraph 2).Adj p y := fun i hi ↦ by
      rw [abs_eq (Int.natCast_nonneg n)] at hi
      let d : ℤ := if p i = (n : ℤ) then 1 else -1
      refine ⟨p + intAxisPoint 2 i d, fun hm ↦ ?_,
        intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i, fun j hj ↦ by simp [hj], by
          simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, d]
          rw [abs_eq zero_le_one]; split_ifs <;> omega⟩⟩
      have hmi : |p i + d| ≤ (n : ℤ) := by
        match i with | 0 => simpa [d] using hm.1 | 1 => simpa [d] using hm.2
      rw [abs_le] at hmi; dsimp [d] at hmi; split_ifs at hmi <;> omega
    rcases hbd with h0 | h1 <;> [exact hstep 0 h0; exact hstep 1 h1]

/-- Top-down projection isomorphism from `(P_n, c_3)` onto `(centeredSquare n, c_2)` sending
`(a, b, c) ↦ (a, b)` (Lemma 4.1). -/
@[expose] def digitalPyramidIsoCenteredSquare (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalPyramid n) ≃g
      (digitalGridGraph 2 2).induce (centeredSquare n) where
  toFun p := ⟨![p.1 0, p.1 1], by
    have hp := mem_digitalPyramid_iff_coords.mp p.2
    have hmax : max |p.1 0| |p.1 1| ≤ (n : ℤ) := by linarith [hp.1, hp.2.2]
    exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩⟩
  invFun q := ⟨gridPt (q.1 0) (q.1 1) ((n : ℤ) - max |q.1 0| |q.1 1|), by
    have hq := mem_centeredSquare.mp q.2
    have hmax_le : max |q.1 0| |q.1 1| ≤ (n : ℤ) := max_le hq.1 hq.2
    have hmax_nn : 0 ≤ max |q.1 0| |q.1 1| := le_max_of_le_left (abs_nonneg _)
    rw [mem_digitalPyramid_iff_coords]; simp only [gridPt_zero, gridPt_one, gridPt_two]
    exact ⟨by omega, by omega, by omega⟩⟩
  left_inv p := by
    apply Subtype.ext; have hp := mem_digitalPyramid_iff_coords.mp p.2
    rw [eq_gridPt p.1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; omega
  right_inv q := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  map_rel_iff' {p₁ p₂} := by
    change (digitalGridGraph 2 2).Adj ![p₁.1 0, p₁.1 1] ![p₂.1 0, p₂.1 1] ↔
      (digitalGridGraph 3 3).Adj p₁.1 p₂.1
    rw [digitalGridGraph_two_two_adj_iff, digitalGridGraph_three_three_adj_iff]
    have hp₁ := mem_digitalPyramid_iff_coords.mp p₁.2
    have hp₂ := mem_digitalPyramid_iff_coords.mp p₂.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; constructor
    · rintro ⟨hne, h0, h1⟩
      have ha : ∀ a b : ℤ, |a - b| ≤ 1 → |a| ≤ |b| + 1 := fun a b h ↦ by
        have := le_abs_self b; have := neg_le_abs b; rw [abs_le] at h ⊢; omega
      have hm : ∀ u v : Fin 3 → ℤ, |u 0 - v 0| ≤ 1 → |u 1 - v 1| ≤ 1 →
          max |u 0| |u 1| ≤ max |v 0| |v 1| + 1 := fun u v hu hv ↦
        max_le ((ha _ _ hu).trans (by linarith [le_max_left |v 0| |v 1|]))
          ((ha _ _ hv).trans (by linarith [le_max_right |v 0| |v 1|]))
      have h12 := hm p₁.1 p₂.1 h0 h1
      have h21 := hm p₂.1 p₁.1 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      exact ⟨fun heq ↦ hne (by funext i; match i with | 0 | 1 => simp [heq]), h0, h1,
        abs_le.mpr ⟨by linarith [hp₁.2.2, hp₂.2.2], by linarith [hp₁.2.2, hp₂.2.2]⟩⟩
    · rintro ⟨hne, h0, h1, _⟩; refine ⟨fun heq ↦ hne ?_, h0, h1⟩
      have h0' : p₁.1 0 = p₂.1 0 := congrFun heq 0; have h1' : p₁.1 1 = p₂.1 1 := congrFun heq 1
      have h2' : p₁.1 2 = p₂.1 2 := by
        linarith [hp₁.2.2, hp₂.2.2, show max |p₁.1 0| |p₁.1 1| = max |p₂.1 0| |p₂.1 1| by
          rw [h0', h1']]
      rw [eq_gridPt p₁.1, eq_gridPt p₂.1, h0', h1', h2']

@[simp] lemma digitalPyramidIsoCenteredSquare_apply (n : ℕ) (p : digitalPyramid n) :
    (digitalPyramidIsoCenteredSquare n p).1 = ![p.1 0, p.1 1] := rfl

@[simp] lemma digitalPyramidIsoCenteredSquare_symm_apply (n : ℕ) (q : centeredSquare n) :
    ((digitalPyramidIsoCenteredSquare n).symm q).1 =
      gridPt (q.1 0) (q.1 1) ((n : ℤ) - max |q.1 0| |q.1 1|) := rfl

/-- `digitalPyramidIsoCenteredSquare n` maps `pyramidSlice n n` onto `latticeBoundary 2
(centeredSquare n)`. -/
theorem image_pyramidSlice_digitalPyramidIsoCenteredSquare (n : ℕ) :
    (digitalPyramidIsoCenteredSquare n) '' (Subtype.val ⁻¹' pyramidSlice n n) =
      Subtype.val ⁻¹' latticeBoundary 2 (centeredSquare n) := by
  ext q; simp only [Set.mem_image, Set.mem_preimage,
    mem_latticeBoundary_centeredSquare]; constructor
  · rintro ⟨p, hp, rfl⟩; rw [mem_pyramidSlice_iff_max] at hp
    refine ⟨(digitalPyramidIsoCenteredSquare n p).2, ?_⟩
    simp only [digitalPyramidIsoCenteredSquare_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact max_eq_iff.mp hp.1 |>.imp And.left And.left
  · rintro ⟨hq, hbd⟩
    refine ⟨(digitalPyramidIsoCenteredSquare n).symm q, ?_,
      (digitalPyramidIsoCenteredSquare n).apply_symm_apply q⟩
    rw [mem_pyramidSlice_iff_max, digitalPyramidIsoCenteredSquare_symm_apply]
    simp only [gridPt_zero, gridPt_one, gridPt_two]
    have hmax : max |q.1 0| |q.1 1| = (n : ℤ) :=
      le_antisymm (max_le hq.1 hq.2) (by rcases hbd with h | h <;> simp [h])
    exact ⟨hmax, by omega⟩

/-- `digitalPyramidIsoCenteredSquare n` maps `pyramidSliceCorners n n` onto
`centeredSquareCorners n`. -/
theorem image_pyramidSliceCorners_digitalPyramidIsoCenteredSquare (n : ℕ) :
    (digitalPyramidIsoCenteredSquare n) '' (Subtype.val ⁻¹' pyramidSliceCorners n n) =
      Subtype.val ⁻¹' centeredSquareCorners n := by
  ext q; simp only [Set.mem_image, Set.mem_preimage, mem_centeredSquareCorners]; constructor
  · rintro ⟨p, hp, rfl⟩; rw [mem_pyramidSliceCorners] at hp; exact ⟨hp.1, hp.2.1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(digitalPyramidIsoCenteredSquare n).symm q, ?_,
      (digitalPyramidIsoCenteredSquare n).apply_symm_apply q⟩
    rw [mem_pyramidSliceCorners, digitalPyramidIsoCenteredSquare_symm_apply]
    simp only [gridPt_zero, gridPt_one, gridPt_two]
    have ha : ∀ t : ℤ, t = -(n : ℤ) ∨ t = (n : ℤ) → |t| = (n : ℤ) := fun t ht ↦ by
      rcases ht with rfl | rfl <;> simp [abs_of_nonneg (Int.natCast_nonneg n)]
    rw [ha _ h0, ha _ h1, max_self]; exact ⟨h0, h1, rfl⟩

end CenteredSquareAndIso

/-! ### 2. Theorem 4.2: Rectangular Freezing Uniqueness -/

section RectangleFreezing

/-- Discrete 2D rectangle `[a 0, b 0]_ℤ × [a 1, b 1]_ℤ` in `Fin 2 → ℤ`. -/
@[expose] def intRectangle (a b : Fin 2 → ℤ) : Set (Fin 2 → ℤ) :=
  {p | ∀ i, a i ≤ p i ∧ p i ≤ b i}

lemma mem_intRectangle {a b p : Fin 2 → ℤ} :
    p ∈ intRectangle a b ↔ ∀ i, a i ≤ p i ∧ p i ≤ b i := Iff.rfl

/-- Theorem 4.2 (necessity half): whenever `∀ i, a i + 1 < b i`,
every freezing set for `(intRectangle a b, c_2)` contains `latticeBoundary 2 (intRectangle a b)`.
-/
theorem latticeBoundary_subset_of_isFreezingSet_intRectangle {a b : Fin 2 → ℤ}
    (hab : ∀ i, a i + 1 < b i) {A : Set (intRectangle a b)}
    (hA : ((digitalGridGraph 2 2).induce (intRectangle a b)).IsFreezingSet A) :
    Subtype.val ⁻¹' latticeBoundary 2 (intRectangle a b) ⊆ A := by
  intro y hy; obtain ⟨hyR, z, hz, hadj⟩ := mem_latticeBoundary.mp hy
  obtain ⟨k, hrest, hk⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  rw [abs_eq zero_le_one] at hk
  have hzfail : ¬ (∀ i, a i ≤ z i ∧ z i ≤ b i) := hz; push Not at hzfail
  obtain ⟨k', hk'⟩ := hzfail
  have hkk' : k' = k := by
    by_contra hne; have hzk' := (hrest k' hne).symm; have hyk' := hyR k'; omega
  subst hkk'; have hbd_coord : y.1 k' = a k' ∨ y.1 k' = b k' := by have hyk := hyR k'; omega
  let d : Fin 2 → ℤ := fun i ↦
    if y.1 i = a i then a i + 1 else if y.1 i = b i then b i - 1 else y.1 i
  have hd_mem : d ∈ intRectangle a b := fun i ↦ by
    have hi := hab i; have hyi := hyR i; dsimp [d]; split_ifs <;> omega
  let y' : intRectangle a b := ⟨d, hd_mem⟩
  have hne : y' ≠ y := fun heq ↦ by
    have hki := congrArg (fun p : intRectangle a b ↦ p.1 k') heq
    have hk_lt := hab k'; dsimp [y', d] at hki
    rcases hbd_coord with h | h <;> split_ifs at hki <;> omega
  refine mem_of_digitalNeighborhood_one_subset_of_isFreezingSet hA hne fun w hw ↦ ?_
  rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hw ⊢
  have hdiff : ∀ i : Fin 2, |y.1 i - w.1 i| ≤ 1 := fun i ↦ by
    rcases hw with rfl | hw_adj
    · simp
    · match i with
      | 0 => exact (digitalGridGraph_two_two_adj_iff.mp hw_adj).2.1
      | 1 => exact (digitalGridGraph_two_two_adj_iff.mp hw_adj).2.2
  have hdiff' : ∀ i : Fin 2, |d i - w.1 i| ≤ 1 := fun i ↦ by
    have hyi := hyR i; have hwi := w.2 i; have hi := hab i
    have hdi := abs_le.mp (hdiff i); dsimp [d]; rw [abs_le]; split_ifs <;> omega
  by_cases hwy' : w = y'
  · exact Or.inl hwy'
  · exact Or.inr (digitalGridGraph_two_two_adj_iff.mpr
      ⟨fun heq ↦ hwy' (Subtype.ext heq.symm), hdiff' 0, hdiff' 1⟩)

private def intRectangleIsoBox {a b : Fin 2 → ℤ} (hab : ∀ i, a i ≤ b i) :
    (digitalGridGraph 2 2).induce (intRectangle a b) ≃g
      (digitalGridGraph 2 2).induce (boxSet 2 (fun i ↦ (b i - a i).toNat)) where
  toFun p := ⟨digitalGridTranslateIso 2 (-a) p.1, fun i ↦ by
    have := p.2 i; have := hab i
    simp only [digitalGridTranslateIso_apply, Pi.add_apply, Pi.neg_apply]; omega⟩
  invFun q := ⟨(digitalGridTranslateIso 2 (-a)).symm q.1, fun i ↦ by
    have hqi := mem_boxSet.mp q.2 i; change 0 ≤ q.1 i ∧ q.1 i ≤ ↑(b i - a i).toNat at hqi
    have := hab i; simp only [digitalGridTranslateIso_symm_apply, Pi.sub_apply,
      Pi.neg_apply]; omega⟩
  left_inv p := Subtype.ext ((digitalGridTranslateIso 2 (-a)).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((digitalGridTranslateIso 2 (-a)).apply_symm_apply q.1)
  map_rel_iff' := (digitalGridTranslateIso 2 (-a)).map_rel_iff

private lemma image_latticeBoundary_intRectangleIsoBox {a b : Fin 2 → ℤ} (hab : ∀ i, a i ≤ b i) :
    (intRectangleIsoBox hab) '' (Subtype.val ⁻¹' latticeBoundary 2 (intRectangle a b)) =
      Subtype.val ⁻¹' latticeBoundary 2 (boxSet 2 (fun i ↦ (b i - a i).toNat)) := by
  ext q; simp only [Set.mem_image, Set.mem_preimage, mem_latticeBoundary]; constructor
  · rintro ⟨p, ⟨_, y, hy, hadj⟩, rfl⟩
    refine ⟨(intRectangleIsoBox hab p).2, y + (-a), fun hbox ↦ hy fun i ↦ ?_,
      (intLatticeTranslateIso (-a)).map_rel_iff.mpr hadj⟩
    have hbi := mem_boxSet.mp hbox i; change 0 ≤ (y + -a) i ∧ (y + -a) i ≤ ↑(b i - a i).toNat at hbi
    have := hab i; simp only [Pi.add_apply, Pi.neg_apply] at hbi; omega
  · rintro ⟨_, y, hy, hadj⟩
    refine ⟨(intRectangleIsoBox hab).symm q, ⟨((intRectangleIsoBox hab).symm q).2, y - (-a),
      fun hrect ↦ hy (mem_boxSet.mpr fun i ↦ ?_),
      (intLatticeTranslateIso (-a)).symm.map_rel_iff.mpr hadj⟩,
      (intRectangleIsoBox hab).apply_symm_apply q⟩
    have hri := hrect i; change 0 ≤ y i ∧ y i ≤ ↑(b i - a i).toNat
    have := hab i; simp only [Pi.sub_apply, Pi.neg_apply] at hri; omega

/-- Theorem 4.2 (minimality half): whenever `∀ i, a i + 1 < b i`,
`latticeBoundary 2 (intRectangle a b)` is a minimal freezing set for
`(intRectangle a b, c_2)`. -/
theorem isMinimalFreezingSet_latticeBoundary_intRectangle {a b : Fin 2 → ℤ}
    (hab : ∀ i, a i + 1 < b i) :
    ((digitalGridGraph 2 2).induce (intRectangle a b)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' latticeBoundary 2 (intRectangle a b)) := by
  have hab_le : ∀ i, a i ≤ b i := fun i ↦ by have := hab i; omega
  have hmin := isMinimalFreezingSet_latticeBoundary_boxSet
    (fun i : Fin 2 ↦ by have := hab i; omega : ∀ i : Fin 2, 1 < (b i - a i).toNat)
  rwa [← image_latticeBoundary_intRectangleIsoBox hab_le,
    (intRectangleIsoBox hab_le).isMinimalFreezingSet_image_iff] at hmin

/-- Theorem 4.2 (uniqueness): whenever `∀ i, a i + 1 < b i`,
`latticeBoundary 2 (intRectangle a b)` is the unique minimal freezing set for
`(intRectangle a b, c_2)`. -/
theorem eq_of_isMinimalFreezingSet_intRectangle {a b : Fin 2 → ℤ} (hab : ∀ i, a i + 1 < b i)
    {A : Set (intRectangle a b)}
    (hA : ((digitalGridGraph 2 2).induce (intRectangle a b)).IsMinimalFreezingSet A) :
    A = Subtype.val ⁻¹' latticeBoundary 2 (intRectangle a b) := by
  by_contra hne
  exact hA.2 (Subtype.val ⁻¹' latticeBoundary 2 (intRectangle a b)) (ssubset_iff_subset_ne.mpr
    ⟨latticeBoundary_subset_of_isFreezingSet_intRectangle hab hA.1, fun h ↦ hne h.symm⟩)
    (isMinimalFreezingSet_latticeBoundary_intRectangle hab).1

/-- Sharpness of `∀ i, a i + 1 < b i` in Theorem 4.2: on `intRectangle 0 0 = {(0, 0)}`, `∅` is
a freezing set while `latticeBoundary 2 (intRectangle 0 0)` is nonempty and not minimal. -/
theorem not_isMinimalFreezingSet_latticeBoundary_intRectangle_zero :
    ((digitalGridGraph 2 2).induce (intRectangle 0 0)).IsFreezingSet ∅ ∧
      (Subtype.val ⁻¹' latticeBoundary 2 (intRectangle 0 0) : Set (intRectangle 0 0)).Nonempty ∧
      ¬ ((digitalGridGraph 2 2).induce (intRectangle 0 0)).IsMinimalFreezingSet
        (Subtype.val ⁻¹' latticeBoundary 2 (intRectangle 0 0)) := by
  have hsub : Subsingleton (intRectangle 0 0) := ⟨fun x y ↦ Subtype.ext (funext fun i ↦ by
    have hx := x.2 i; have hy := y.2 i; simp only [Pi.zero_apply] at hx hy; omega)⟩
  have h0_mem : (0 : Fin 2 → ℤ) ∈ intRectangle 0 0 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have h0_bd : (⟨0, h0_mem⟩ : intRectangle 0 0) ∈
      Subtype.val ⁻¹' latticeBoundary 2 (intRectangle 0 0) :=
    ⟨h0_mem, intAxisPoint 2 0 1, fun h ↦ by have h0 := (h 0).2; simp at h0,
      intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨0, fun j hj ↦ by simp [hj], by simp⟩⟩
  have hfreez : ((digitalGridGraph 2 2).induce (intRectangle 0 0)).IsFreezingSet ∅ :=
    fun _ _ _ ↦ funext fun x ↦ Subsingleton.elim _ x
  refine ⟨hfreez, ⟨⟨0, h0_mem⟩, h0_bd⟩, fun hmin ↦
    hmin.2 ∅ ⟨Set.empty_subset _, fun hs ↦ Set.notMem_empty _ (hs h0_bd)⟩ hfreez⟩

end RectangleFreezing

/-! ### 3. Theorem 4.6, Remark 4.7, and Corollary 4.8 -/

section ColdSquaresAndPyramids

private lemma pull_centeredSquare_coord {n : ℕ} {f : centeredSquare n → centeredSquare n}
    (hf : ((digitalGridGraph 2 2).induce (centeredSquare n)).DigitalContinuous
      ((digitalGridGraph 2 2).induce (centeredSquare n)) f)
    (hfix : ∀ p : centeredSquare n, |p.1 0| = (n : ℤ) ∧ |p.1 1| < n ∨
      |p.1 1| = (n : ℤ) ∧ |p.1 0| < n → f p = p)
    (i j : Fin 2) (hij : i ≠ j) {x : centeredSquare n}
    (hxi_lt : -(n : ℤ) < x.1 i ∧ x.1 i < (n : ℤ))
    (hxj_lt : -(n : ℤ) < x.1 j ∧ x.1 j < (n : ℤ)) : (f x).1 i = x.1 i := by
  have hx := mem_centeredSquare.mp x.2
  have hclamp : ∀ t : ℤ, |max (-(n : ℤ)) (min n t)| ≤ (n : ℤ) := fun t ↦ by
    rw [abs_le, max_def, min_def]; split_ifs <;> omega
  let g : ℤ → centeredSquare n := fun t ↦
    ⟨Function.update x.1 i (max (-(n : ℤ)) (min n t)),
      ⟨by by_cases h0 : (0 : Fin 2) = i <;> simp [h0, hclamp t, hx.1],
       by by_cases h1 : (1 : Fin 2) = i <;> simp [h1, hclamp t, hx.2]⟩⟩
  have hgi : ∀ t, -(n : ℤ) ≤ t → t ≤ n → (g t).1 i = t := fun t ht0 ht1 ↦ by
    simp [g, min_eq_right ht1, max_eq_right ht0]
  have hgadj : ∀ t, -(n : ℤ) ≤ t → t < n →
      (digitalGridGraph 2 2).Adj (g t).1 (g (t + 1)).1 := fun t ht0 ht1 ↦ by
    have h1 := hgi t ht0 ht1.le; have h2 := hgi (t + 1) (by omega) (by omega)
    have hd : ∀ k : Fin 2, |(g t).1 k - (g (t + 1)).1 k| ≤ 1 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; rw [h1, h2, abs_le]; omega
      · simp [g, hk]
    exact digitalGridGraph_two_two_adj_iff.mpr ⟨fun h ↦ by have := congrFun h i; omega, hd 0, hd 1⟩
  have hend : ∀ t, (t = -(n : ℤ) ∨ t = (n : ℤ)) → (f (g t)).1 i = t := fun t ht ↦ by
    have htl : -(n : ℤ) ≤ t := by rcases ht with rfl | rfl <;> omega
    have htr : t ≤ (n : ℤ) := by rcases ht with rfl | rfl <;> omega
    have hg_fix : f (g t) = g t := hfix (g t) (by
      have hat : |(g t).1 i| = (n : ℤ) := by
        rw [hgi t htl htr]; rcases ht with rfl | rfl <;> simp [abs_of_nonneg (Int.natCast_nonneg n)]
      have hltj : |(g t).1 j| < (n : ℤ) := by
        rw [show (g t).1 j = x.1 j by simp [g, hij.symm], abs_lt]; exact hxj_lt
      match i, j with
      | 0, 1 => exact Or.inl ⟨hat, hltj⟩ | 1, 0 => exact Or.inr ⟨hat, hltj⟩
      | 0, 0 | 1, 1 => exact False.elim (hij rfl))
    exact (congrArg (fun p : centeredSquare n ↦ p.1 i) hg_fix).trans (hgi t htl htr)
  have hle : ∀ d : ℕ, ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n → (m + n).toNat = d →
      (f (g m)).1 i ≤ m := fun d ↦ by
    induction d with
    | zero => intro m _ _ _; rcases (by omega : m = -(n : ℤ)) with rfl
              exact (hend (-(n : ℤ)) (Or.inl rfl)).le
    | succ d ih =>
      intro m hm0 hm1 _; have ihp := ih (m - 1) (by omega) (by omega) (by omega); by_contra! hgt
      have hpull := digitalGridGraph_induce_pulling_gt hf
        (by simpa [sub_add_cancel] using (hgadj (m - 1) (by omega) (by omega)).symm) i
        (by rw [hgi m hm0 hm1, hgi (m - 1) (by omega) (by omega)]; omega)
        (by rw [hgi m hm0 hm1]; exact hgt)
      rw [hgi (m - 1) (by omega) (by omega)] at hpull; omega
  have hge : ∀ d : ℕ, ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n → ((n : ℤ) - m).toNat = d →
      m ≤ (f (g m)).1 i := fun d ↦ by
    induction d with
    | zero => intro m _ _ _; rcases (by omega : m = n) with rfl; exact (hend n (Or.inr rfl)).ge
    | succ d ih =>
      intro m hm0 hm1 _; have ihn := ih (m + 1) (by omega) (by omega) (by omega); by_contra! hlt
      have hpull := digitalGridGraph_induce_pulling_lt hf (hgadj m hm0 (by omega)) i
        (by rw [hgi m hm0 hm1, hgi (m + 1) (by omega) (by omega)]; omega)
        (by rw [hgi m hm0 hm1]; exact hlt)
      rw [hgi (m + 1) (by omega) (by omega)] at hpull; omega
  have hgx : g (x.1 i) = x := Subtype.ext (by
    dsimp only [g]; rw [min_eq_right hxi_lt.2.le, max_eq_right hxi_lt.1.le,
      Function.update_eq_self])
  simpa [hgx] using le_antisymm (hle (x.1 i + n).toNat (x.1 i) hxi_lt.1.le hxi_lt.2.le rfl)
    (hge ((n : ℤ) - x.1 i).toNat (x.1 i) hxi_lt.1.le hxi_lt.2.le rfl)

private lemma centeredSquare_fix_noncorners_and_adj_corner {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin 2 → ℤ)} (hA : A ⊆ centeredSquareCorners n)
    {f : centeredSquare n → centeredSquare n}
    (hf : ((digitalGridGraph 2 2).induce (centeredSquare n)).DigitalContinuous
      ((digitalGridGraph 2 2).induce (centeredSquare n)) f)
    (hfix : ∀ p ∈ Subtype.val ⁻¹' (latticeBoundary 2 (centeredSquare n) \ A), f p = p) :
    (∀ x : centeredSquare n, x.1 ∉ centeredSquareCorners n → f x = x) ∧
      (∀ x : centeredSquare n, x.1 ∈ centeredSquareCorners n →
        |(f x).1 0 - x.1 0| ≤ 1 ∧ |(f x).1 1 - x.1 1| ≤ 1) := by
  have hfix_bd : ∀ p : centeredSquare n, |p.1 0| = (n : ℤ) ∧ |p.1 1| < n ∨
      |p.1 1| = (n : ℤ) ∧ |p.1 0| < n → f p = p := fun p hp ↦
    hfix p ⟨mem_latticeBoundary_centeredSquare.mpr
      ⟨p.2, hp.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)⟩, fun hpA ↦ by
        have hc := mem_centeredSquareCorners.mp (hA hpA)
        rcases hp with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> rw [abs_lt] at hlt <;>
          [rcases hc.2 with h | h; rcases hc.1 with h | h] <;> omega⟩
  have hfix_nc : ∀ x : centeredSquare n, x.1 ∉ centeredSquareCorners n → f x = x := by
    intro x hx_nc
    by_cases hbd : x.1 ∈ latticeBoundary 2 (centeredSquare n)
    · exact hfix x ⟨hbd, fun hxA ↦ hx_nc (hA hxA)⟩
    · rw [mem_latticeBoundary_centeredSquare] at hbd
      have hx := mem_centeredSquare.mp x.2; rw [abs_le, abs_le] at hx
      have hlt0 : -(n : ℤ) < x.1 0 ∧ x.1 0 < (n : ℤ) := by
        by_contra; exact hbd ⟨x.2, Or.inl (by rw [abs_eq (by omega)]; omega)⟩
      have hlt1 : -(n : ℤ) < x.1 1 ∧ x.1 1 < (n : ℤ) := by
        by_contra; exact hbd ⟨x.2, Or.inr (by rw [abs_eq (by omega)]; omega)⟩
      exact Subtype.ext (funext fun i ↦ match i with
        | 0 => pull_centeredSquare_coord hf hfix_bd 0 1 (by decide) hlt0 hlt1
        | 1 => pull_centeredSquare_coord hf hfix_bd 1 0 (by decide) hlt1 hlt0)
  refine ⟨hfix_nc, fun x hx ↦ ?_⟩
  have hcor_step : ∀ i j : Fin 2, i ≠ j → |(f x).1 j - x.1 j| ≤ 1 := fun i j hij ↦ by
    have hxi_cases : x.1 i = -(n : ℤ) ∨ x.1 i = (n : ℤ) := by
      have hx' := mem_centeredSquareCorners.mp hx
      match i with | 0 => exact hx'.1 | 1 => exact hx'.2
    let s : ℤ := if x.1 i = (n : ℤ) then 1 else -1
    have hxi : x.1 i = s * (n : ℤ) := by rcases hxi_cases with h | h <;> simp [s, h]
    have hym : ∀ k : Fin 2, |Function.update x.1 i (s * ((n : ℤ) - 1)) k| ≤ (n : ℤ) := fun k ↦ by
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; dsimp [s]; split_ifs <;> rw [abs_le] <;> omega
      · rw [Function.update_of_ne hk]; have := mem_centeredSquare.mp x.2
        match k with | 0 => exact this.1 | 1 => exact this.2
    let y : centeredSquare n := ⟨Function.update x.1 i (s * ((n : ℤ) - 1)), ⟨hym 0, hym 1⟩⟩
    have hy_nc : y.1 ∉ centeredSquareCorners n := fun hc ↦ by
      have hi_eq : y.1 i = -(n : ℤ) ∨ y.1 i = (n : ℤ) := by
        have hc' := mem_centeredSquareCorners.mp hc
        match i with | 0 => exact hc'.1 | 1 => exact hc'.2
      simp only [y, Function.update_self] at hi_eq; dsimp [s] at hi_eq
      rcases hi_eq with h | h <;> split_ifs at h <;> omega
    have hdiff : ∀ k : Fin 2, |x.1 k - y.1 k| ≤ 1 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [y, Function.update_self, hxi, abs_le]; dsimp [s]; split_ifs <;> omega
      · simp [y, hk]
    have hadj : ((digitalGridGraph 2 2).induce (centeredSquare n)).Adj x y := by
      change (digitalGridGraph 2 2).Adj x.1 y.1
      exact digitalGridGraph_two_two_adj_iff.mpr
        ⟨fun heq ↦ hy_nc (by rw [← heq]; exact hx), hdiff 0, hdiff 1⟩
    have hcont := hf hadj; rw [hfix_nc y hy_nc] at hcont
    have hyj : y.1 j = x.1 j := by simp [y, hij.symm]
    rcases hcont with heq | hadj'
    · rw [heq, hyj, sub_self, abs_zero]; exact zero_le_one
    · have h2 := (digitalGridGraph_two_two_adj_iff.mp hadj').2; rw [← hyj]
      match j with | 0 => exact h2.1 | 1 => exact h2.2
  exact ⟨hcor_step 1 0 (by decide), hcor_step 0 1 (by decide)⟩

/-- Theorem 4.6 (`\label{ColdOrLimitedSquare}`, `mainJuly20.tex:1182–1228`): for every `n : ℕ` and
every subset `A` of the four corners `centeredSquareCorners n`, `latticeBoundary 2
(centeredSquare n) \ A` is a `1`-cold set for `(centeredSquare n, c_2)`. -/
theorem isSColdSet_latticeBoundary_sdiff_centeredSquare (n : ℕ) {A : Set (Fin 2 → ℤ)}
    (hA : A ⊆ centeredSquareCorners n) :
    ((digitalGridGraph 2 2).induce (centeredSquare n)).IsSColdSet
      (Subtype.val ⁻¹' (latticeBoundary 2 (centeredSquare n) \ A)) 1 := by
  rw [isSColdSet_iff]; intro f hf hfix x; cases n with
  | zero =>
    have hsub : Subsingleton (centeredSquare 0) := ⟨fun u v ↦ Subtype.ext (funext fun i ↦ by
      have hu := mem_centeredSquare.mp u.2; have hv := mem_centeredSquare.mp v.2
      rw [abs_le, abs_le] at hu hv; match i with | 0 | 1 => omega)⟩
    rw [Subsingleton.elim (f x) x]; simp
  | succ m =>
    have ⟨hnc, hcor⟩ := centeredSquare_fix_noncorners_and_adj_corner (Nat.succ_pos m) hA hf hfix
    by_cases hx : x.1 ∈ centeredSquareCorners (m + 1)
    · obtain ⟨h0, h1⟩ := hcor x hx; rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
      by_cases heq : f x = x
      · exact Or.inr heq.symm
      · exact Or.inl (digitalGridGraph_two_two_adj_iff.mpr
          ⟨fun h ↦ heq (Subtype.ext h.symm), by simpa [abs_sub_comm] using h0,
            by simpa [abs_sub_comm] using h1⟩)
    · rw [hnc x hx]; simp

/-- Remark 4.7 (sharp four-value bound, `mainJuly20.tex:1230–1246`): when `1 ≤ n` and `f` is
`c_2`-continuous on `centeredSquare n` fixing `latticeBoundary 2 (centeredSquare n) \ A`, the
image `(f x).1` at any corner `x ∈ centeredSquareCorners n` lies in the `2 × 2` block
`{x.1, ![shrinkCoord n (x.1 0), x.1 1], ![x.1 0, shrinkCoord n (x.1 1)], ![shrinkCoord n
(x.1 0), shrinkCoord n (x.1 1)]}`. -/
theorem centeredSquare_corner_mem_four_block_of_fix {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin 2 → ℤ)} (hA : A ⊆ centeredSquareCorners n)
    {f : centeredSquare n → centeredSquare n}
    (hf : ((digitalGridGraph 2 2).induce (centeredSquare n)).DigitalContinuous
      ((digitalGridGraph 2 2).induce (centeredSquare n)) f)
    (hfix : ∀ p ∈ Subtype.val ⁻¹' (latticeBoundary 2 (centeredSquare n) \ A), f p = p)
    {x : centeredSquare n} (hx : x.1 ∈ centeredSquareCorners n) :
    (f x).1 ∈ ({x.1, ![shrinkCoord n (x.1 0), x.1 1], ![x.1 0, shrinkCoord n (x.1 1)],
      ![shrinkCoord n (x.1 0), shrinkCoord n (x.1 1)]} : Set (Fin 2 → ℤ)) := by
  have hcor := (centeredSquare_fix_noncorners_and_adj_corner hn hA hf hfix).2 x hx
  have hfx := mem_centeredSquare.mp (f x).2; rw [abs_le, abs_le] at hfx
  have h0_abs := abs_le.mp hcor.1; have h1_abs := abs_le.mp hcor.2
  rw [mem_centeredSquareCorners] at hx
  have h0v : (f x).1 0 = x.1 0 ∨ (f x).1 0 = shrinkCoord n (x.1 0) := by
    rw [shrinkCoord_def]; rcases hx.1 with h | h <;> split_ifs <;> omega
  have h1v : (f x).1 1 = x.1 1 ∨ (f x).1 1 = shrinkCoord n (x.1 1) := by
    rw [shrinkCoord_def]; rcases hx.2 with h | h <;> split_ifs <;> omega
  have hvec : ∀ a b : ℤ, (f x).1 0 = a → (f x).1 1 = b → (f x).1 = ![a, b] := fun a b ha hb ↦ by
    funext i; match i with | 0 => exact ha | 1 => exact hb
  have hxvec : x.1 = ![x.1 0, x.1 1] := by funext i; match i with | 0 | 1 => rfl
  rcases h0v with h0 | h0 <;> rcases h1v with h1 | h1
  · exact Or.inl (by rw [hvec _ _ h0 h1, ← hxvec])
  · exact Or.inr (Or.inr (Or.inl (hvec _ _ h0 h1)))
  · exact Or.inr (Or.inl (hvec _ _ h0 h1))
  · exact Or.inr (Or.inr (Or.inr (hvec _ _ h0 h1)))

/-- Counterexample refuting the literal two-value restriction of Remark 4.7
(`mainJuly20.tex:1230–1246`): for `n = 2` and `A = {![2, 2]}`, sending `![2, 2] ↦ ![1, 2]` and
fixing every other vertex of `centeredSquare 2` is `c_2`-continuous and fixes
`latticeBoundary 2 (centeredSquare 2) \ A`, yet `![1, 2] ∉ {![2, 2], ![1, 1]}`. -/
theorem not_remark4_7_two_values_centeredSquare :
    let A : Set (Fin 2 → ℤ) := {![2, 2]}
    A ⊆ centeredSquareCorners 2 ∧
      ∃ f : centeredSquare 2 → centeredSquare 2,
        ((digitalGridGraph 2 2).induce (centeredSquare 2)).DigitalContinuous
          ((digitalGridGraph 2 2).induce (centeredSquare 2)) f ∧
        (∀ p ∈ Subtype.val ⁻¹' (latticeBoundary 2 (centeredSquare 2) \ A), f p = p) ∧
        f ≠ id ∧
        ∃ x : centeredSquare 2, x.1 = ![2, 2] ∧
          (f x).1 = ![1, 2] ∧
          (f x).1 ∉ ({![2, 2], ![1, 1]} : Set (Fin 2 → ℤ)) := by
  classical
  dsimp only
  let x₀ : centeredSquare 2 := ⟨![2, 2], by rw [mem_centeredSquare]; decide⟩
  let y₀ : centeredSquare 2 := ⟨![1, 2], by rw [mem_centeredSquare]; decide⟩
  let f : centeredSquare 2 → centeredSquare 2 := fun p ↦ if p = x₀ then y₀ else p
  have hadj_x₀ : ∀ q : centeredSquare 2, (digitalGridGraph 2 2).Adj x₀.1 q.1 →
      y₀ = q ∨ ((digitalGridGraph 2 2).induce (centeredSquare 2)).Adj y₀ q := fun q hq ↦ by
    have hq_adj := digitalGridGraph_two_two_adj_iff.mp hq
    have hqm := mem_centeredSquare.mp q.2; rw [abs_le, abs_le] at hqm
    have h0 := abs_le.mp hq_adj.2.1; have h1 := abs_le.mp hq_adj.2.2
    by_cases hyq : y₀ = q
    · exact Or.inl hyq
    · right; refine digitalGridGraph_two_two_adj_iff.mpr ⟨fun heq ↦ hyq (Subtype.ext heq), ?_, ?_⟩
      · dsimp [y₀]; simp only [x₀, Matrix.cons_val_zero] at h0; rw [abs_le]; simp; omega
      · dsimp [y₀]; simp only [x₀, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        rw [abs_le]; simp; omega
  have hf_cont : ((digitalGridGraph 2 2).induce (centeredSquare 2)).DigitalContinuous
      ((digitalGridGraph 2 2).induce (centeredSquare 2)) f := fun u v huv ↦ by
    by_cases hu : u = x₀
    · subst hu; simp only [f, ↓reduceIte, huv.ne.symm]; exact hadj_x₀ v huv
    · by_cases hv : v = x₀
      · subst hv; simp only [f, hu, ↓reduceIte]; exact (hadj_x₀ u huv.symm).imp Eq.symm Adj.symm
      · simp only [f, hu, ↓reduceIte, hv]; exact Or.inr huv
  refine ⟨by rintro p rfl; simp [mem_centeredSquareCorners], f, hf_cont,
    fun p hp ↦ by have hne : p ≠ x₀ := fun h ↦ hp.2 (by simp [h, x₀]); simp [f, hne],
    fun h ↦ by
      have h0 := congrArg (fun g : centeredSquare 2 → centeredSquare 2 ↦ (g x₀).1 0) h
      simp [f, x₀, y₀] at h0,
    x₀, rfl, by simp [f, y₀], ?_⟩
  simp only [f, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun h ↦ by have := congrFun h 0; simp [y₀] at this,
    fun h ↦ by have := congrFun h 1; simp [y₀] at this⟩

/-- Corollary 4.8 (`\label{P_nCold}`, `mainJuly20.tex:1248–1272`): for every `n : ℕ` and every
subset `A' ⊆ pyramidSliceCorners n n`, `pyramidSlice n n \ A'` is a `1`-cold set for `(P_n, c_3)`.
-/
theorem isSColdSet_pyramidSlice_sdiff_digitalPyramid (n : ℕ) {A' : Set (Fin 3 → ℤ)}
    (hA' : A' ⊆ pyramidSliceCorners n n) :
    ((digitalGridGraph 3 3).induce (digitalPyramid n)).IsSColdSet
      (Subtype.val ⁻¹' (pyramidSlice n n \ A')) 1 := by
  let A : Set (Fin 2 → ℤ) := {q | gridPt (q 0) (q 1) 0 ∈ A'}
  have hA : A ⊆ centeredSquareCorners n := fun q hq ↦ by
    have hc := mem_pyramidSliceCorners.mp (hA' hq)
    simpa [mem_centeredSquareCorners] using ⟨hc.1, hc.2.1⟩
  have hpeq : ∀ p : digitalPyramid n, p.1 ∈ pyramidSlice n n →
      gridPt ((digitalPyramidIsoCenteredSquare n p).1 0)
        ((digitalPyramidIsoCenteredSquare n p).1 1) 0 = p.1 := fun p hpT ↦ by
    have hp2 := (mem_pyramidSlice.mp hpT).2
    rw [eq_gridPt p.1, digitalPyramidIsoCenteredSquare_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; omega
  have himg : (digitalPyramidIsoCenteredSquare n) '' (Subtype.val ⁻¹' (pyramidSlice n n \ A')) =
      Subtype.val ⁻¹' (latticeBoundary 2 (centeredSquare n) \ A) := by
    ext q; simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff]; constructor
    · rintro ⟨p, ⟨hpT, hpA⟩, rfl⟩
      have hbd : (digitalPyramidIsoCenteredSquare n p) ∈
          Subtype.val ⁻¹' latticeBoundary 2 (centeredSquare n) := by
        rw [← image_pyramidSlice_digitalPyramidIsoCenteredSquare n]; exact ⟨p, hpT, rfl⟩
      exact ⟨hbd, fun hqA ↦ hpA (by rwa [← hpeq p hpT])⟩
    · rintro ⟨hq_bd, hqA⟩
      have hbd : q ∈ Subtype.val ⁻¹' latticeBoundary 2 (centeredSquare n) := hq_bd
      rw [← image_pyramidSlice_digitalPyramidIsoCenteredSquare n] at hbd
      obtain ⟨p, hpT, rfl⟩ := hbd
      exact ⟨p, ⟨hpT, fun hpA' ↦ hqA (by change gridPt _ _ 0 ∈ A'; rwa [hpeq p hpT])⟩, rfl⟩
  have hcold := isSColdSet_latticeBoundary_sdiff_centeredSquare n hA
  rwa [← himg, (digitalPyramidIsoCenteredSquare n).isSColdSet_image_iff] at hcold

end ColdSquaresAndPyramids

/-! ### 4. Remark 4.10 (`mainJuly20.tex:1281–1289`): Solid Pyramids Counterexample and Repair -/

section SolidPyramidColdSets

/-- Counterexample refuting Remark 4.10 for `2 ≤ n` (`mainJuly20.tex:1281–1289`): the vertical
projection `(a, b, c) ↦ (a, b, 0)` fixes `W_n` pointwise and moves `pyramidApex n` to `(0, 0, 0)`
at `edist ≥ 2`, so even the full base `W_n` is not `1`-cold for `(Q_n, c_3)`. -/
theorem not_isSColdSet_solidPyramidSlice_sdiff_digitalSolidPyramid {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsSColdSet
      (Subtype.val ⁻¹' solidPyramidSlice n n) 1 := by
  intro hcold
  let f : digitalSolidPyramid n → digitalSolidPyramid n := fun p ↦
    ⟨gridPt (p.1 0) (p.1 1) 0, by
      have hp := mem_digitalSolidPyramid_iff_coords.mp p.2
      rw [mem_digitalSolidPyramid_iff_coords]; simp only [gridPt_zero, gridPt_one, gridPt_two]
      exact ⟨le_rfl, Int.natCast_nonneg n, by omega, by omega⟩⟩
  have hf_cont : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)) f := fun u v huv ↦ by
    have h3 := (digitalGridGraph_three_three_adj_iff.mp huv).2
    by_cases heq : f u = f v
    · exact Or.inl heq
    · exact Or.inr (digitalGridGraph_three_three_adj_iff.mpr ⟨fun h ↦ heq (Subtype.ext h),
        by simpa [f] using h3.1, by simpa [f] using h3.2.1, by simp [f]⟩)
  have hfix : ∀ p ∈ Subtype.val ⁻¹' solidPyramidSlice n n, f p = p := fun p hp ↦ by
    have hp2 := (mem_solidPyramidSlice.mp hp).2.2.2.2
    apply Subtype.ext; dsimp only [f]; rw [eq_gridPt p.1]; congr 1; omega
  let U : digitalSolidPyramid n := ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩
  have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce (d := 1)
    ((isSColdSet_iff.mp hcold) f hf_cont hfix U) 2)
  simp only [U, f, pyramidApex_two, gridPt_two, sub_zero, Nat.cast_one] at h2; omega

/-- Formal negation of the literal universal claim of Remark 4.10 (`mainJuly20.tex:1281–1289`).
-/
theorem not_remark4_10_cold_solidPyramid :
    ¬ ∀ (n : ℕ) (A : Set (Fin 3 → ℤ)),
      1 ≤ n → A ⊆ pyramidSliceCorners n n →
        ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsSColdSet
          (Subtype.val ⁻¹' (solidPyramidSlice n n \ A)) 1 := by
  intro H; have h2 := H 2 ∅ (by decide) (Set.empty_subset _); rw [Set.sdiff_empty] at h2
  exact not_isSColdSet_solidPyramidSlice_sdiff_digitalSolidPyramid (n := 2) (by decide) h2

private lemma coord2_eq_of_fix_apex_base_diff {n : ℕ}
    {A : Set (Fin 3 → ℤ)} (hA : A ⊆ pyramidSliceCorners n n)
    {f : digitalSolidPyramid n → digitalSolidPyramid n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)) f)
    (hfix : ∀ x ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n \ A), f x = x)
    {y : digitalSolidPyramid n} (hy_nc : y.1 ∉ pyramidSliceCorners n n) :
    (f y).1 2 = y.1 2 := by
  let U : digitalSolidPyramid n := ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩
  have hfy := mem_digitalSolidPyramid_iff_coords.mp (f y).2
  have hym := mem_digitalSolidPyramid_iff_coords.mp y.2; rw [abs_le, abs_le] at hym
  have hge : y.1 2 ≤ (f y).1 2 := by
    have hle_edist := calc
      ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist (f y) U
        = ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist (f y) (f U) := by
            rw [hfix U (Or.inl rfl)]
      _ ≤ ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist y U := hf.edist_le y U
      _ ≤ ((n : ℤ) - y.1 2).toNat := edist_digitalSolidPyramid_le_sub n y
    have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle_edist 2)
    simp only [U, pyramidApex_two] at h2; omega
  have hlt_xy : |y.1 0| < (n : ℤ) ∨ |y.1 1| < (n : ℤ) := by
    by_contra hnot; push Not at hnot; apply hy_nc; rw [mem_pyramidSliceCorners]
    have h0 := le_antisymm (abs_le.mpr ⟨by omega, by omega⟩) hnot.1
    have h1 := le_antisymm (abs_le.mpr ⟨by omega, by omega⟩) hnot.2
    rw [abs_eq (Int.natCast_nonneg n)] at h0 h1; exact ⟨h0.symm, h1.symm, by omega⟩
  have hle_aux : ∀ k : ℕ, (k : ℤ) ≤ y.1 2 → ∀ z : digitalSolidPyramid n,
      z.1 0 = y.1 0 → z.1 1 = y.1 1 → z.1 2 = k → (f z).1 2 ≤ k := fun k ↦ by
    induction k with
    | zero =>
      intro _ z hz0 hz1 hz2
      have hzw : z ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n \ A) :=
        Or.inr ⟨by rw [mem_solidPyramidSlice_iff_abs, abs_le, abs_le]; omega, fun hmemA ↦ by
          have hc := mem_pyramidSliceCorners.mp (hA hmemA)
          rcases hlt_xy with h | h <;> rcases hc.1 with h0 | h0 <;>
            rcases hc.2.1 with h1 | h1 <;> rw [abs_lt] at h <;> omega⟩
      rw [hfix z hzw, hz2]
    | succ k ih =>
      intro _ z hz0 hz1 hz2
      let z' : digitalSolidPyramid n := ⟨gridPt (y.1 0) (y.1 1) k, by
        rw [mem_digitalSolidPyramid_iff_coords]; simp only [gridPt_zero, gridPt_one, gridPt_two]
        rw [abs_le, abs_le]; exact ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
      have ih_prev := ih (by omega) z' rfl rfl rfl
      have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Adj z z' :=
        digitalGridGraph_three_three_adj_iff.mpr
          ⟨fun h ↦ by have h2 := congrFun h 2; simp [z'] at h2; omega,
            by simp [z', hz0], by simp [z', hz1], by simp [z', hz2]⟩
      have hcont2 : |(f z).1 2 - (f z').1 2| ≤ 1 := by
        rcases hf hadj with heq | hadj'
        · simp [heq]
        · exact (digitalGridGraph_three_three_adj_iff.mp hadj').2.2.2
      rw [abs_le] at hcont2; omega
  have hle := hle_aux (y.1 2).toNat (by omega) y rfl rfl (by omega)
  omega

/-- Sharp repair of Remark 4.10 (`mainJuly20.tex:1281–1289`): for every `n : ℕ` and every
subset `A ⊆ pyramidSliceCorners n n`, `{pyramidApex n} ∪ (solidPyramidSlice n n \ A)` is a
`1`-cold set for `(Q_n, c_3)`. -/
theorem isSColdSet_insert_apex_solidPyramidSlice_sdiff_digitalSolidPyramid (n : ℕ)
    {A : Set (Fin 3 → ℤ)} (hA : A ⊆ pyramidSliceCorners n n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).IsSColdSet
      (Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n \ A)) 1 := by
  rw [isSColdSet_iff]; intro f hf hfix x
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have hsub : Subsingleton (digitalSolidPyramid 0) := ⟨fun u v ↦ Subtype.ext (funext fun i ↦ by
      have hu := mem_digitalSolidPyramid_iff_coords.mp u.2
      have hv := mem_digitalSolidPyramid_iff_coords.mp v.2
      rw [abs_le, abs_le] at hu hv; match i with | 0 | 1 | 2 => omega)⟩
    rw [Subsingleton.elim (f x) x]; simp
  · have hnc_fix : ∀ (k : ℕ) (z : digitalSolidPyramid n), z.1 2 = k →
        z.1 ∉ pyramidSliceCorners n n → f z = z := fun k ↦ by
      induction k with
      | zero =>
        intro z hz2 hz_nc
        have hzm := mem_digitalSolidPyramid_iff_coords.mp z.2; rw [abs_le, abs_le] at hzm
        refine hfix z (Or.inr ⟨?_, fun hmemA ↦ hz_nc (hA hmemA)⟩)
        rw [mem_solidPyramidSlice_iff_abs, abs_le, abs_le]; exact ⟨by omega, by omega, by omega⟩
      | succ k ih =>
        intro z hz2 hz_nc
        have hzm := mem_digitalSolidPyramid_iff_coords.mp z.2; rw [abs_le, abs_le] at hzm
        have hfz2 := coord2_eq_of_fix_apex_base_diff hA hf hfix hz_nc
        have hcoord : ∀ (i : Fin 3) (hi2 : i ≠ 2) (δ : ℤ), (δ = 1 ∨ δ = -1) →
            |(f z).1 i - (z.1 i + δ)| ≤ 1 := fun i hi2 δ hδ ↦ by
          let p : Fin 3 → ℤ := Function.update (Function.update z.1 2 (k : ℤ)) i (z.1 i + δ)
          have hp0 : p 0 = if (0 : Fin 3) = i then z.1 0 + δ else z.1 0 := by
            by_cases h0 : (0 : Fin 3) = i <;> simp [p, h0]
          have hp1 : p 1 = if (1 : Fin 3) = i then z.1 1 + δ else z.1 1 := by
            by_cases h1 : (1 : Fin 3) = i <;> simp [p, h1]
          have hp2 : p 2 = (k : ℤ) := by simp [p, hi2.symm]
          have hp_mem : p ∈ digitalSolidPyramid n := by
            rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]
            rcases hδ with rfl | rfl <;> split_ifs at hp0 hp1 <;> omega
          have hp_nc : p ∉ pyramidSliceCorners n n := fun hpc ↦ by
            have hc := mem_pyramidSliceCorners.mp hpc
            rcases hδ with rfl | rfl <;> split_ifs at hp0 hp1 <;>
              rcases hc.1 with h | h <;> rcases hc.2.1 with h' | h' <;> omega
          have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Adj z
              ⟨p, hp_mem⟩ := by
            change (digitalGridGraph 3 3).Adj z.1 p
            exact digitalGridGraph_three_three_adj_iff.mpr
              ⟨fun h ↦ by have h2 := congrFun h 2; omega,
                by rcases hδ with rfl | rfl <;> split_ifs at hp0 <;> rw [abs_le] <;> omega,
                by rcases hδ with rfl | rfl <;> split_ifs at hp1 <;> rw [abs_le] <;> omega,
                by rw [abs_le]; omega⟩
          have hcont := hf hadj; rw [ih ⟨p, hp_mem⟩ hp2 hp_nc] at hcont
          have hpi : p i = z.1 i + δ := by simp [p]
          rcases hcont with heq | hadj'
          · rw [heq]; change |p i - (z.1 i + δ)| ≤ 1
            rw [hpi, sub_self, abs_zero]; exact zero_le_one
          · have h3 := (digitalGridGraph_three_three_adj_iff.mp hadj').2; rw [← hpi]
            match i with | 0 => exact h3.1 | 1 => exact h3.2.1 | 2 => exact False.elim (hi2 rfl)
        have h0p := abs_le.mp (hcoord 0 (by decide) 1 (Or.inl rfl))
        have h0m := abs_le.mp (hcoord 0 (by decide) (-1) (Or.inr rfl))
        have h1p := abs_le.mp (hcoord 1 (by decide) 1 (Or.inl rfl))
        have h1m := abs_le.mp (hcoord 1 (by decide) (-1) (Or.inr rfl))
        exact Subtype.ext (by rw [eq_gridPt (f z).1, eq_gridPt z.1]; congr 1 <;> omega)
    have hxm := mem_digitalSolidPyramid_iff_coords.mp x.2; rw [abs_le, abs_le] at hxm
    by_cases hxc : x.1 ∈ pyramidSliceCorners n n
    · have hxc' := mem_pyramidSliceCorners.mp hxc
      have hstep_cor : ∀ i j : Fin 3, (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
          |(f x).1 j - x.1 j| ≤ 1 ∧ |(f x).1 2 - x.1 2| ≤ 1 := fun i j hij ↦ by
        have hij' : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hi2 : i ≠ 2 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        let s : ℤ := if x.1 i = (n : ℤ) then 1 else -1
        have hxi : x.1 i = s * (n : ℤ) := by
          rcases (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hxc'.1; exact hxc'.2.1] : x.1 i = -n ∨ x.1 i = n) with h | h <;> simp [s, h]
        let y : digitalSolidPyramid n := ⟨Function.update x.1 i (s * ((n : ℤ) - 1)), by
          rw [mem_digitalSolidPyramid_iff_coords, abs_le, abs_le]; simp only [Function.update_apply]
          dsimp [s]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega⟩
        have hy_fix : f y = y := hfix y (Or.inr ⟨by
          rw [mem_solidPyramidSlice_iff_abs, abs_le, abs_le]; simp only [y, Function.update_apply]
          dsimp [s]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega, fun hA' ↦ by
          have hc := mem_pyramidSliceCorners.mp (hA hA')
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h0 := hc.1; simp only [y, Function.update_self] at h0; dsimp [s] at h0
            split_ifs at h0 <;> omega
          · have h1 := hc.2.1; simp only [y, Function.update_self] at h1; dsimp [s] at h1
            split_ifs at h1 <;> omega⟩)
        have hdiff : ∀ k : Fin 3, |x.1 k - y.1 k| ≤ 1 := fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp only [y, Function.update_self, hxi, abs_le]
            dsimp [s]; split_ifs <;> omega
          · simp [y, hk]
        have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).Adj x y := by
          change (digitalGridGraph 3 3).Adj x.1 y.1
          exact digitalGridGraph_three_three_adj_iff.mpr ⟨fun h ↦ by
            have hi := congrFun h i; simp only [y, Function.update_self, hxi] at hi
            dsimp [s] at hi; split_ifs at hi <;> omega, hdiff 0, hdiff 1, hdiff 2⟩
        have hcont := hf hadj; rw [hy_fix] at hcont
        have hyj : y.1 j = x.1 j := by simp [y, hij'.symm]
        have hy2 : y.1 2 = x.1 2 := by simp [y, hi2.symm]
        rcases hcont with heq | hadj'
        · simp [heq, hyj, hy2]
        · have h3 := (digitalGridGraph_three_three_adj_iff.mp hadj').2
          refine ⟨?_, by simpa [hy2] using h3.2.2⟩
          rw [← hyj]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h3.2.1; exact h3.1]
      have hb0 := (hstep_cor 1 0 (Or.inr ⟨rfl, rfl⟩)).1
      have hb12 := hstep_cor 0 1 (Or.inl ⟨rfl, rfl⟩)
      rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
      by_cases heq : f x = x
      · exact Or.inr heq.symm
      · exact Or.inl (digitalGridGraph_three_three_adj_iff.mpr
          ⟨fun h ↦ heq (Subtype.ext h.symm), by simpa [abs_sub_comm] using hb0,
            by simpa [abs_sub_comm] using hb12.1, by simpa [abs_sub_comm] using hb12.2⟩)
    · rw [hnc_fix (x.1 2).toNat x (by omega) hxc]; simp

end SolidPyramidColdSets

end Papers.arxiv_2304_07365
