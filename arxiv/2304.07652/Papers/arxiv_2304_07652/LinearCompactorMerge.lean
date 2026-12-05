module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07652.LinearCompactor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Merging Linear Compactors

This module formalizes adding new points to a linear compactor (`main.tex`, Section 3, lines
206–222) by constructing a uniform-weight linear compactor from a duplicate-free batch and merging
two disjoint linear compactors via rank-function addition and finite differences.

## Main definitions

* `Papers.arxiv_2304_07652.LinearCompactor.fromUniformPoints`: constructs a uniform-weight
  linear compactor from a duplicate-free list of real points.
* `Papers.arxiv_2304_07652.LinearCompactor.merge`: merges two linear compactors with disjoint
  endpoint sets by summing their piecewise-linear rank functions and taking finite differences.

## Main results

* `Papers.arxiv_2304_07652.LinearCompactor.merge_totalWeight`: merging conserves total weight.
* `Papers.arxiv_2304_07652.LinearCompactor.merge_weight_zero`: the leftmost weight invariant.
* `Papers.arxiv_2304_07652.LinearCompactor.merge_rankFn_sub_step_le`: uniform `2 * w₀` error
  bound between `(merge L₁ L₂).rankFn` and `L₁.rankFn + L₂.stepRank`.
-/

public section

namespace Papers.arxiv_2304_07652

namespace LinearCompactor

/-- Build a linear compactor of uniform weight `w₀ ≥ 0` from a duplicate-free list of real
points (`main.tex:208`). -/
noncomputable def fromUniformPoints (pts : List ℝ) (hnd : pts.Nodup) (w₀ : ℝ)
    (hw₀ : 0 ≤ w₀) : LinearCompactor pts.length := by
  classical
  let S : Finset ℝ := pts.toFinset
  have hcard : S.card = pts.length := List.toFinset_card_of_nodup hnd
  let e : Fin pts.length ↪o ℝ := S.orderEmbOfFin hcard
  exact
    { pos := e
      weight := fun _ => w₀
      pos_strictMono := e.strictMono
      weight_nonneg := fun _ => hw₀ }

/-- The endpoint set of `fromUniformPoints pts` is the set of elements of `pts`. -/
theorem fromUniformPoints_range (pts : List ℝ) (hnd : pts.Nodup) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) :
    Set.range (fromUniformPoints pts hnd w₀ hw₀).pos = {x : ℝ | x ∈ pts} := by
  classical
  ext x
  simp only [fromUniformPoints, Finset.range_orderEmbOfFin, Set.mem_ofPred_eq,
    Finset.mem_coe, List.mem_toFinset]

/-- Every endpoint of `fromUniformPoints pts hnd w₀ hw₀` has weight `w₀`. -/
theorem fromUniformPoints_weight (pts : List ℝ) (hnd : pts.Nodup) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (i : Fin pts.length) : (fromUniformPoints pts hnd w₀ hw₀).weight i = w₀ := by
  unfold fromUniformPoints
  rfl

/-- Total weight of `fromUniformPoints pts hnd w₀ hw₀` is `pts.length * w₀`. -/
theorem fromUniformPoints_totalWeight (pts : List ℝ) (hnd : pts.Nodup) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) :
    (fromUniformPoints pts hnd w₀ hw₀).totalWeight = pts.length * w₀ := by
  rw [totalWeight_eq_sum]
  simp [fromUniformPoints_weight]

/-- Step rank of `fromUniformPoints` equals `w₀` times the number of points `≤ q`. -/
theorem fromUniformPoints_stepRank (pts : List ℝ) (hnd : pts.Nodup) (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (q : ℝ) :
    (fromUniformPoints pts hnd w₀ hw₀).stepRank q =
      ((pts.filter (fun x => decide (x ≤ q))).length : ℝ) * w₀ := by
  classical
  rw [stepRank_eq_sum]
  simp only [fromUniformPoints_weight, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hinj := (fromUniformPoints pts hnd w₀ hw₀).pos_strictMono.injective
  have himg : (Finset.univ.filter (fun i : Fin pts.length =>
      (fromUniformPoints pts hnd w₀ hw₀).pos i ≤ q)).card =
      ((pts.filter (fun x => decide (x ≤ q))).toFinset).card := by
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem : (fromUniformPoints pts hnd w₀ hw₀).pos i ∈ {y : ℝ | y ∈ pts} := by
        rw [← fromUniformPoints_range pts hnd w₀ hw₀]
        exact ⟨i, rfl⟩
      exact ⟨hmem, hi⟩
    · rintro ⟨hx, hle⟩
      have hmem : x ∈ Set.range (fromUniformPoints pts hnd w₀ hw₀).pos := by
        rw [fromUniformPoints_range]
        exact hx
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, hle, rfl⟩
  rw [himg, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Merge two linear compactors with disjoint endpoint sets by sorting the union of endpoints,
summing their piecewise-linear rank functions, and taking finite differences
(`main.tex:213-221`). -/
noncomputable def merge {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos)) :
    LinearCompactor (m₁ + m₂) := by
  classical
  let S₁ : Finset ℝ := Finset.univ.image L₁.pos
  let S₂ : Finset ℝ := Finset.univ.image L₂.pos
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨i₁, _, rfl⟩ := hx1
    obtain ⟨i₂, _, heq⟩ := hx2
    exact Set.disjoint_left.1 hdisj ⟨i₁, rfl⟩ ⟨i₂, heq⟩
  have hcard : (S₁ ∪ S₂).card = m₁ + m₂ := by
    rw [Finset.card_union_of_disjoint hSdisj,
      Finset.card_image_of_injective _ L₁.pos_strictMono.injective,
      Finset.card_image_of_injective _ L₂.pos_strictMono.injective,
      Finset.card_fin, Finset.card_fin]
  let e : Fin (m₁ + m₂) ↪o ℝ := (S₁ ∪ S₂).orderEmbOfFin hcard
  refine
    { pos := e
      weight := fun i =>
        if h : i.val = 0 then L₁.rankFn (e i) + L₂.rankFn (e i)
        else (L₁.rankFn (e i) + L₂.rankFn (e i)) -
          (L₁.rankFn (e ⟨i.val - 1, by omega⟩) + L₂.rankFn (e ⟨i.val - 1, by omega⟩))
      pos_strictMono := e.strictMono
      weight_nonneg := fun i => ?_ }
  by_cases h : i.val = 0
  · simp only [h, ↓reduceDIte]
    exact add_nonneg (L₁.rankFn_nonneg _) (L₂.rankFn_nonneg _)
  · simp only [h, ↓reduceDIte, sub_nonneg]
    have hle : e ⟨i.val - 1, by omega⟩ ≤ e i := e.monotone (Fin.le_def.2 (by dsimp; omega))
    exact add_le_add (L₁.rankFn_mono hle) (L₂.rankFn_mono hle)

/-- The endpoints of `merge L₁ L₂` are the union of the endpoints of `L₁` and `L₂`. -/
theorem merge_range {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos)) :
    Set.range (merge L₁ L₂ hdisj).pos = Set.range L₁.pos ∪ Set.range L₂.pos := by
  classical
  ext x
  simp only [merge, Finset.range_orderEmbOfFin, Finset.coe_union, Finset.coe_image,
    Finset.coe_univ, Set.image_univ]

/-- Cumulative prefix weight of `merge L₁ L₂` equals the sum of the two rank functions at every
merged endpoint. -/
theorem merge_prefixWeight {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos)) (j : Fin (m₁ + m₂)) :
    (merge L₁ L₂ hdisj).prefixWeight j =
      L₁.rankFn ((merge L₁ L₂ hdisj).pos j) + L₂.rankFn ((merge L₁ L₂ hdisj).pos j) := by
  induction hj : j.val generalizing j with
  | zero =>
    have hm : 0 < m₁ + m₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjeq : j = ⟨0, hm⟩ := Fin.ext hj
    rw [hjeq, (merge L₁ L₂ hdisj).prefixWeight_zero hm]
    simp [merge]
  | succ k ih =>
    let jPrev : Fin (m₁ + m₂) := ⟨k, by omega⟩
    have hjPrev_lt : jPrev.val + 1 < m₁ + m₂ := by dsimp [jPrev]; omega
    have hjeq : j = ⟨jPrev.val + 1, hjPrev_lt⟩ := Fin.ext (by dsimp [jPrev]; omega)
    rw [hjeq, (merge L₁ L₂ hdisj).prefixWeight_succ jPrev hjPrev_lt, ih jPrev rfl]
    have hne : (⟨jPrev.val + 1, hjPrev_lt⟩ : Fin (m₁ + m₂)).val ≠ 0 := by dsimp [jPrev]; omega
    have hwt : (merge L₁ L₂ hdisj).weight ⟨jPrev.val + 1, hjPrev_lt⟩ =
        (L₁.rankFn ((merge L₁ L₂ hdisj).pos ⟨jPrev.val + 1, hjPrev_lt⟩) +
          L₂.rankFn ((merge L₁ L₂ hdisj).pos ⟨jPrev.val + 1, hjPrev_lt⟩)) -
        (L₁.rankFn ((merge L₁ L₂ hdisj).pos jPrev) +
          L₂.rankFn ((merge L₁ L₂ hdisj).pos jPrev)) := by
      simp only [merge, hne, ↓reduceDIte]
      have hidx : (⟨(⟨jPrev.val + 1, hjPrev_lt⟩ : Fin (m₁ + m₂)).val - 1, by omega⟩ :
          Fin (m₁ + m₂)) = jPrev := Fin.ext (by dsimp [jPrev])
      rw [hidx]
    rw [hwt]
    ring

/-- Merging two disjoint linear compactors conserves total weight. -/
theorem merge_totalWeight {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos)) :
    (merge L₁ L₂ hdisj).totalWeight = L₁.totalWeight + L₂.totalWeight := by
  by_cases hm : m₁ + m₂ = 0
  · have hm1 : m₁ = 0 := by omega
    have hm2 : m₂ = 0 := by omega
    subst hm1 hm2
    simp only [totalWeight_zero_size, add_zero]
  · have hm_pos : 0 < m₁ + m₂ := Nat.pos_of_ne_zero hm
    let last : Fin (m₁ + m₂) := ⟨m₁ + m₂ - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    rw [← (merge L₁ L₂ hdisj).prefixWeight_last hm_pos, merge_prefixWeight]
    have h1 : L₁.rankFn ((merge L₁ L₂ hdisj).pos last) = L₁.totalWeight := by
      by_cases hm1 : m₁ = 0
      · subst hm1
        rw [L₁.rankFn_zero_size, L₁.totalWeight_zero_size]
      · have hm1' : 0 < m₁ := Nat.pos_of_ne_zero hm1
        have hmem : L₁.pos ⟨m₁ - 1, Nat.sub_lt hm1' Nat.one_pos⟩ ∈
            Set.range (merge L₁ L₂ hdisj).pos := by
          rw [merge_range]
          exact Or.inl ⟨_, rfl⟩
        obtain ⟨k, hk⟩ := hmem
        have hklt := k.isLt
        have hle : L₁.pos ⟨m₁ - 1, Nat.sub_lt hm1' Nat.one_pos⟩ ≤
            (merge L₁ L₂ hdisj).pos last := by
          rw [← hk]
          exact (merge L₁ L₂ hdisj).pos_strictMono.monotone (Fin.le_def.2 (by dsimp [last]; omega))
        exact L₁.rankFn_of_last_le hm1' hle
    have h2 : L₂.rankFn ((merge L₁ L₂ hdisj).pos last) = L₂.totalWeight := by
      by_cases hm2 : m₂ = 0
      · subst hm2
        rw [L₂.rankFn_zero_size, L₂.totalWeight_zero_size]
      · have hm2' : 0 < m₂ := Nat.pos_of_ne_zero hm2
        have hmem : L₂.pos ⟨m₂ - 1, Nat.sub_lt hm2' Nat.one_pos⟩ ∈
            Set.range (merge L₁ L₂ hdisj).pos := by
          rw [merge_range]
          exact Or.inr ⟨_, rfl⟩
        obtain ⟨k, hk⟩ := hmem
        have hklt := k.isLt
        have hle : L₂.pos ⟨m₂ - 1, Nat.sub_lt hm2' Nat.one_pos⟩ ≤
            (merge L₁ L₂ hdisj).pos last := by
          rw [← hk]
          exact (merge L₁ L₂ hdisj).pos_strictMono.monotone (Fin.le_def.2 (by dsimp [last]; omega))
        exact L₂.rankFn_of_last_le hm2' hle
    rw [h1, h2]

/-- The leftmost weight invariant: if both nonempty inputs have leftmost weight `w₀`, their
disjoint merge also has leftmost weight `w₀`. -/
theorem merge_weight_zero {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos))
    {w₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hw₁ : L₁.weight ⟨0, hm₁⟩ = w₀) (hw₂ : L₂.weight ⟨0, hm₂⟩ = w₀) :
    (merge L₁ L₂ hdisj).weight ⟨0, by omega⟩ = w₀ := by
  have hm : 0 < m₁ + m₂ := by omega
  have hpw := merge_prefixWeight L₁ L₂ hdisj ⟨0, hm⟩
  rw [(merge L₁ L₂ hdisj).prefixWeight_zero hm] at hpw
  rw [hpw]
  have hmem : (merge L₁ L₂ hdisj).pos ⟨0, hm⟩ ∈ Set.range L₁.pos ∪ Set.range L₂.pos := by
    rw [← merge_range L₁ L₂ hdisj]
    exact ⟨⟨0, hm⟩, rfl⟩
  have hle1 : (merge L₁ L₂ hdisj).pos ⟨0, hm⟩ ≤ L₁.pos ⟨0, hm₁⟩ := by
    have h1mem : L₁.pos ⟨0, hm₁⟩ ∈ Set.range (merge L₁ L₂ hdisj).pos := by
      rw [merge_range]; exact Or.inl ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := h1mem
    rw [← hk]
    exact (merge L₁ L₂ hdisj).pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
  have hle2 : (merge L₁ L₂ hdisj).pos ⟨0, hm⟩ ≤ L₂.pos ⟨0, hm₂⟩ := by
    have h2mem : L₂.pos ⟨0, hm₂⟩ ∈ Set.range (merge L₁ L₂ hdisj).pos := by
      rw [merge_range]; exact Or.inr ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := h2mem
    rw [← hk]
    exact (merge L₁ L₂ hdisj).pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
  rcases hmem with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
  · have hi₁0 : i₁ = ⟨0, hm₁⟩ := by
      have : L₁.pos i₁ ≤ L₁.pos ⟨0, hm₁⟩ := hi₁.symm ▸ hle1
      exact Fin.ext (Nat.le_zero.mp (Fin.le_def.1 (L₁.pos_strictMono.le_iff_le.1 this)))
    have hlt2 : (merge L₁ L₂ hdisj).pos ⟨0, hm⟩ < L₂.pos ⟨0, hm₂⟩ := by
      rcases lt_or_eq_of_le hle2 with hlt | heq
      · exact hlt
      · exfalso
        exact Set.disjoint_left.1 hdisj ⟨i₁, hi₁⟩ ⟨⟨0, hm₂⟩, heq.symm⟩
    rw [L₂.rankFn_of_lt_first hm₂ hlt2, add_zero, ← hi₁, hi₁0, L₁.rankFn_pos,
      L₁.prefixWeight_zero hm₁, hw₁]
  · have hi₂0 : i₂ = ⟨0, hm₂⟩ := by
      have : L₂.pos i₂ ≤ L₂.pos ⟨0, hm₂⟩ := hi₂.symm ▸ hle2
      exact Fin.ext (Nat.le_zero.mp (Fin.le_def.1 (L₂.pos_strictMono.le_iff_le.1 this)))
    have hlt1 : (merge L₁ L₂ hdisj).pos ⟨0, hm⟩ < L₁.pos ⟨0, hm₁⟩ := by
      rcases lt_or_eq_of_le hle1 with hlt | heq
      · exact hlt
      · exfalso
        exact Set.disjoint_right.1 hdisj ⟨i₂, hi₂⟩ ⟨⟨0, hm₁⟩, heq.symm⟩
    rw [L₁.rankFn_of_lt_first hm₁ hlt1, zero_add, ← hi₂, hi₂0, L₂.rankFn_pos,
      L₂.prefixWeight_zero hm₂, hw₂]

/-- On any interval `[u, v]` containing no interior endpoint of `L`, the linear interpolant of
`L.rankFn` at `{u, v}` differs from `L.rankFn` by at most `L.weight 0` (nonzero only when
`u < y₀ = v`). -/
private theorem abs_convex_rankFn_sub_le {m : ℕ} (L : LinearCompactor m) {u v q w₀ : ℝ}
    (huv : u < v) (hq : q ∈ Set.Icc u v)
    (hno : ∀ i : Fin m, ¬ (u < L.pos i ∧ L.pos i < v))
    (hw0 : ∀ hm : 0 < m, L.weight ⟨0, hm⟩ ≤ w₀) (hw0_nn : 0 ≤ w₀) :
    |((1 - (q - u) / (v - u)) * L.rankFn u + ((q - u) / (v - u)) * L.rankFn v) - L.rankFn q| ≤
      w₀ := by
  set t := (q - u) / (v - u)
  have hden : 0 < v - u := sub_pos.mpr huv
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq.1) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one hden).2 (sub_le_sub_right hq.2 u)
  by_cases hm : m = 0
  · subst hm
    simp [rankFn_zero_size, hw0_nn]
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hv : v < L.pos ⟨0, hm'⟩
    · rw [L.rankFn_of_lt_first hm' (huv.trans hv), L.rankFn_of_lt_first hm' hv,
        L.rankFn_of_lt_first hm' (lt_of_le_of_lt hq.2 hv)]
      simpa using hw0_nn
    · by_cases hu_last : L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤ u
      · rw [L.rankFn_of_last_le hm' hu_last,
          L.rankFn_of_last_le hm' (hu_last.trans (le_of_lt huv)),
          L.rankFn_of_last_le hm' (hu_last.trans hq.1)]
        have hring : (1 - t) * L.totalWeight + t * L.totalWeight - L.totalWeight = 0 := by ring
        rw [hring, abs_zero]
        exact hw0_nn
      · by_cases hu_first : u < L.pos ⟨0, hm'⟩
        · have hv_eq : L.pos ⟨0, hm'⟩ = v := by
            rcases lt_or_eq_of_le (not_lt.mp hv) with hlt | heq
            · exact absurd ⟨hu_first, hlt⟩ (hno ⟨0, hm'⟩)
            · exact heq
          rcases lt_or_eq_of_le hq.2 with hqlt | hqeq
          · rw [L.rankFn_of_lt_first hm' hu_first, ← hv_eq, L.rankFn_pos,
              L.prefixWeight_zero hm', L.rankFn_of_lt_first hm' (hv_eq.symm ▸ hqlt)]
            have hsimp : (1 - t) * 0 + t * L.weight ⟨0, hm'⟩ - 0 = t * L.weight ⟨0, hm'⟩ := by ring
            rw [hsimp, abs_of_nonneg (mul_nonneg ht0 (L.weight_nonneg _))]
            calc t * L.weight ⟨0, hm'⟩ ≤ 1 * L.weight ⟨0, hm'⟩ :=
                  mul_le_mul_of_nonneg_right ht1 (L.weight_nonneg _)
              _ = L.weight ⟨0, hm'⟩ := one_mul _
              _ ≤ w₀ := hw0 hm'
          · have ht_eq : t = 1 := by simp only [t, hqeq, div_self (ne_of_gt hden)]
            rw [ht_eq, hqeq]
            have h0 : (1 - (1 : ℝ)) * L.rankFn u + 1 * L.rankFn v - L.rankFn v = 0 := by ring
            rw [h0, abs_zero]
            exact hw0_nn
        · have hu_ge : L.pos ⟨0, hm'⟩ ≤ u := not_lt.mp hu_first
          have hu_lt : u < L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ := not_le.mp hu_last
          obtain ⟨a, ha, ha_lo, ha_hi⟩ := L.exists_segment_of_mem_Ico hm' hu_ge hu_lt
          have hv_le : v ≤ L.pos ⟨a.val + 1, ha⟩ := by
            by_contra hgt
            exact hno ⟨a.val + 1, ha⟩ ⟨ha_hi, not_le.mp hgt⟩
          have hseg_u : u ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩) := ⟨ha_lo, le_of_lt ha_hi⟩
          have hseg_v : v ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩) :=
            ⟨ha_lo.trans (le_of_lt huv), hv_le⟩
          have hseg_q : q ∈ Set.Icc (L.pos a) (L.pos ⟨a.val + 1, ha⟩) :=
            ⟨ha_lo.trans hq.1, hq.2.trans hv_le⟩
          have hfu := L.rankFn_on_segment a ha hseg_u
          have hfv := L.rankFn_on_segment a ha hseg_v
          have hfq := L.rankFn_on_segment a ha hseg_q
          have hden_a : L.pos ⟨a.val + 1, ha⟩ - L.pos a ≠ 0 := by
            have hlt : L.pos a < L.pos ⟨a.val + 1, ha⟩ :=
              L.pos_strictMono (Fin.lt_def.2 (Nat.lt_succ_self a.val))
            linarith
          have hden_uv : v - u ≠ 0 := ne_of_gt hden
          have hzero : (1 - t) * L.rankFn u + t * L.rankFn v - L.rankFn q = 0 := by
            rw [hfu, hfv, hfq]
            simp only [t]
            field_simp [hden_a, hden_uv]
            ring
          rw [hzero, abs_zero]
          exact hw0_nn

/-- For any uniform-weight compactor `L` (all weights `= w₀`), `rankFn L q` lies in
`[stepRank L q, stepRank L q + w₀]` everywhere. -/
theorem rankFn_sub_stepRank_mem_Icc {m : ℕ} (L : LinearCompactor m) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ i : Fin m, L.weight i = w₀) (q : ℝ) :
    L.stepRank q ≤ L.rankFn q ∧ L.rankFn q ≤ L.stepRank q + w₀ := by
  by_cases hm : m = 0
  · subst hm
    rw [L.stepRank_zero_size, L.rankFn_zero_size]
    exact ⟨le_rfl, by linarith⟩
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hlt : q < L.pos ⟨0, hm'⟩
    · rw [L.stepRank_of_lt_first hm' hlt, L.rankFn_of_lt_first hm' hlt]
      exact ⟨le_rfl, by linarith⟩
    · by_cases hge : L.pos ⟨m - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤ q
      · rw [L.stepRank_of_last_le hm' hge, L.rankFn_of_last_le hm' hge]
        exact ⟨le_rfl, by linarith⟩
      · obtain ⟨a, ha, hlo, hhi⟩ :=
          L.exists_segment_of_mem_Ico hm' (not_lt.mp hlt) (not_le.mp hge)
        rw [L.stepRank_on_Ico a ha hlo hhi, L.rankFn_on_Ico a ha hlo hhi, hw]
        have hden : 0 < L.pos ⟨a.val + 1, ha⟩ - L.pos a := by linarith
        have hlam0 : 0 ≤ (q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a) :=
          div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hden)
        have hlam1 : (q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a) ≤ 1 :=
          (div_le_one hden).2 (by linarith)
        constructor
        · have := mul_nonneg hw₀ hlam0; linarith
        · have : w₀ * ((q - L.pos a) / (L.pos ⟨a.val + 1, ha⟩ - L.pos a)) ≤ w₀ * 1 :=
            mul_le_mul_of_nonneg_left hlam1 hw₀
          linarith

/-- Uniform approximation error of `merge L₁ L₂` against `L₁.rankFn + L₂.stepRank` when
`L₁.weight 0 ≤ w₀` and every entry of `L₂` has weight `w₀`: bounded by `2 * w₀` everywhere. -/
theorem merge_rankFn_sub_step_le {m₁ m₂ : ℕ} (L₁ : LinearCompactor m₁) (L₂ : LinearCompactor m₂)
    (hdisj : Disjoint (Set.range L₁.pos) (Set.range L₂.pos))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw₁ : ∀ hm₁ : 0 < m₁, L₁.weight ⟨0, hm₁⟩ ≤ w₀)
    (hw₂ : ∀ i : Fin m₂, L₂.weight i = w₀) (q : ℝ) :
    |(merge L₁ L₂ hdisj).rankFn q - (L₁.rankFn q + L₂.stepRank q)| ≤ 2 * w₀ := by
  set L := merge L₁ L₂ hdisj
  by_cases hm : m₁ + m₂ = 0
  · have hm1 : m₁ = 0 := by omega
    have hm2 : m₂ = 0 := by omega
    subst hm1 hm2
    rw [L.rankFn_zero_size, L₁.rankFn_zero_size, L₂.stepRank_zero_size]
    norm_num
    linarith
  · have hm_pos : 0 < m₁ + m₂ := Nat.pos_of_ne_zero hm
    by_cases hlt : q < L.pos ⟨0, hm_pos⟩
    · have hlt1 : ∀ hm₁ : 0 < m₁, q < L₁.pos ⟨0, hm₁⟩ := fun hm₁ => by
        have hmem : L₁.pos ⟨0, hm₁⟩ ∈ Set.range L.pos := by
          rw [merge_range]; exact Or.inl ⟨_, rfl⟩
        obtain ⟨k, hk⟩ := hmem
        have hle : L.pos ⟨0, hm_pos⟩ ≤ L.pos k :=
          L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
        linarith
      have hlt2 : ∀ hm₂ : 0 < m₂, q < L₂.pos ⟨0, hm₂⟩ := fun hm₂ => by
        have hmem : L₂.pos ⟨0, hm₂⟩ ∈ Set.range L.pos := by
          rw [merge_range]; exact Or.inr ⟨_, rfl⟩
        obtain ⟨k, hk⟩ := hmem
        have hle : L.pos ⟨0, hm_pos⟩ ≤ L.pos k :=
          L.pos_strictMono.monotone (Fin.le_def.2 (Nat.zero_le _))
        linarith
      have h1 : L₁.rankFn q = 0 := by
        by_cases h : m₁ = 0
        · subst h; exact L₁.rankFn_zero_size q
        · exact L₁.rankFn_of_lt_first (Nat.pos_of_ne_zero h) (hlt1 (Nat.pos_of_ne_zero h))
      have h2 : L₂.stepRank q = 0 := by
        by_cases h : m₂ = 0
        · subst h; exact L₂.stepRank_zero_size q
        · exact L₂.stepRank_of_lt_first (Nat.pos_of_ne_zero h) (hlt2 (Nat.pos_of_ne_zero h))
      rw [L.rankFn_of_lt_first hm_pos hlt, h1, h2]
      norm_num
      linarith
    · by_cases hge : L.pos ⟨m₁ + m₂ - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ ≤ q
      · have hge1 : ∀ hm₁ : 0 < m₁, L₁.pos ⟨m₁ - 1, Nat.sub_lt hm₁ Nat.one_pos⟩ ≤ q :=
          fun hm₁ => by
            have hmem : L₁.pos ⟨m₁ - 1, Nat.sub_lt hm₁ Nat.one_pos⟩ ∈ Set.range L.pos := by
              rw [merge_range]; exact Or.inl ⟨_, rfl⟩
            obtain ⟨k, hk⟩ := hmem
            have hklt := k.isLt
            have hle : L.pos k ≤ L.pos ⟨m₁ + m₂ - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
              L.pos_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
            linarith
        have hge2 : ∀ hm₂ : 0 < m₂, L₂.pos ⟨m₂ - 1, Nat.sub_lt hm₂ Nat.one_pos⟩ ≤ q :=
          fun hm₂ => by
            have hmem : L₂.pos ⟨m₂ - 1, Nat.sub_lt hm₂ Nat.one_pos⟩ ∈ Set.range L.pos := by
              rw [merge_range]; exact Or.inr ⟨_, rfl⟩
            obtain ⟨k, hk⟩ := hmem
            have hklt := k.isLt
            have hle : L.pos k ≤ L.pos ⟨m₁ + m₂ - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
              L.pos_strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
            linarith
        have h1 : L₁.rankFn q = L₁.totalWeight := by
          by_cases h : m₁ = 0
          · subst h; rw [L₁.rankFn_zero_size, L₁.totalWeight_zero_size]
          · exact L₁.rankFn_of_last_le (Nat.pos_of_ne_zero h) (hge1 (Nat.pos_of_ne_zero h))
        have h2 : L₂.stepRank q = L₂.totalWeight := by
          by_cases h : m₂ = 0
          · subst h; rw [L₂.stepRank_zero_size, L₂.totalWeight_zero_size]
          · exact L₂.stepRank_of_last_le (Nat.pos_of_ne_zero h) (hge2 (Nat.pos_of_ne_zero h))
        rw [L.rankFn_of_last_le hm_pos hge, merge_totalWeight, h1, h2, sub_self, abs_zero]
        linarith
      · obtain ⟨a, ha, hlo, hhi⟩ :=
          L.exists_segment_of_mem_Ico hm_pos (not_lt.mp hlt) (not_le.mp hge)
        set u := L.pos a
        set v := L.pos ⟨a.val + 1, ha⟩
        have huv : u < v := L.pos_strictMono (Fin.lt_def.2 (Nat.lt_succ_self a.val))
        have hno1 : ∀ i : Fin m₁, ¬ (u < L₁.pos i ∧ L₁.pos i < v) := by
          rintro i ⟨h1, h2⟩
          have hmem : L₁.pos i ∈ Set.range L.pos := by rw [merge_range]; exact Or.inl ⟨i, rfl⟩
          obtain ⟨k, hk⟩ := hmem
          have hka : a < k := L.pos_strictMono.lt_iff_lt.1 (hk.symm ▸ h1)
          have hkb : k < ⟨a.val + 1, ha⟩ := L.pos_strictMono.lt_iff_lt.1 (hk.symm ▸ h2)
          have : a.val < k.val := Fin.lt_def.1 hka
          have : k.val < a.val + 1 := Fin.lt_def.1 hkb
          omega
        have hno2 : ∀ i : Fin m₂, ¬ (u < L₂.pos i ∧ L₂.pos i < v) := by
          rintro i ⟨h1, h2⟩
          have hmem : L₂.pos i ∈ Set.range L.pos := by rw [merge_range]; exact Or.inr ⟨i, rfl⟩
          obtain ⟨k, hk⟩ := hmem
          have hka : a < k := L.pos_strictMono.lt_iff_lt.1 (hk.symm ▸ h1)
          have hkb : k < ⟨a.val + 1, ha⟩ := L.pos_strictMono.lt_iff_lt.1 (hk.symm ▸ h2)
          have : a.val < k.val := Fin.lt_def.1 hka
          have : k.val < a.val + 1 := Fin.lt_def.1 hkb
          omega
        have hconv := L.rankFn_eq_convex_on_segment a ha ⟨hlo, le_of_lt hhi⟩
        rw [L.rankFn_pos a, L.rankFn_pos ⟨a.val + 1, ha⟩, merge_prefixWeight, merge_prefixWeight]
          at hconv
        set t := (q - u) / (v - u)
        have hsplit : L.rankFn q - (L₁.rankFn q + L₂.stepRank q) =
            (((1 - t) * L₁.rankFn u + t * L₁.rankFn v) - L₁.rankFn q) +
            (((1 - t) * L₂.rankFn u + t * L₂.rankFn v) - L₂.stepRank q) := by
          rw [hconv]
          ring
        have hb1 : |((1 - t) * L₁.rankFn u + t * L₁.rankFn v) - L₁.rankFn q| ≤ w₀ :=
          abs_convex_rankFn_sub_le L₁ huv ⟨hlo, le_of_lt hhi⟩ hno1 hw₁ hw₀
        have hstep_eq : L₂.stepRank q = L₂.stepRank u := by
          refine L₂.stepRank_congr fun i => ?_
          constructor
          · intro hle
            by_contra hgt
            exact hno2 i ⟨not_le.mp hgt, lt_of_le_of_lt hle hhi⟩
          · intro hle
            exact hle.trans hlo
        have h2u := L₂.rankFn_sub_stepRank_mem_Icc hw₀ hw₂ u
        have h2v_lo : L₂.stepRank u ≤ L₂.rankFn v :=
          h2u.1.trans (L₂.rankFn_mono (le_of_lt huv))
        have h2v_hi : L₂.rankFn v ≤ L₂.stepRank u + w₀ := by
          by_cases hm2 : m₂ = 0
          · subst hm2; rw [L₂.rankFn_zero_size, L₂.stepRank_zero_size]; linarith
          · have hm2' : 0 < m₂ := Nat.pos_of_ne_zero hm2
            by_cases hv2 : v < L₂.pos ⟨0, hm2'⟩
            · rw [L₂.rankFn_of_lt_first hm2' hv2, L₂.stepRank_of_lt_first hm2' (huv.trans hv2)]
              linarith
            · by_cases hu2 : u < L₂.pos ⟨0, hm2'⟩
              · have hveq : L₂.pos ⟨0, hm2'⟩ = v := by
                  rcases lt_or_eq_of_le (not_lt.mp hv2) with hlt' | heq
                  · exact absurd ⟨hu2, hlt'⟩ (hno2 ⟨0, hm2'⟩)
                  · exact heq
                rw [L₂.stepRank_of_lt_first hm2' hu2, ← hveq, L₂.rankFn_pos,
                  L₂.prefixWeight_zero hm2', hw₂]
                linarith
              · by_cases hu_last : L₂.pos ⟨m₂ - 1, Nat.sub_lt hm2' Nat.one_pos⟩ ≤ u
                · rw [L₂.stepRank_of_last_le hm2' hu_last,
                    L₂.rankFn_of_last_le hm2' (hu_last.trans (le_of_lt huv))]
                  linarith
                · obtain ⟨b, hb, hblo, hbhi⟩ :=
                    L₂.exists_segment_of_mem_Ico hm2' (not_lt.mp hu2) (not_le.mp hu_last)
                  have hv_le : v ≤ L₂.pos ⟨b.val + 1, hb⟩ := by
                    by_contra hgt
                    exact hno2 ⟨b.val + 1, hb⟩ ⟨hbhi, not_le.mp hgt⟩
                  rw [L₂.stepRank_on_Ico b hb hblo hbhi]
                  calc L₂.rankFn v ≤ L₂.rankFn (L₂.pos ⟨b.val + 1, hb⟩) := L₂.rankFn_mono hv_le
                    _ = L₂.prefixWeight ⟨b.val + 1, hb⟩ := L₂.rankFn_pos _
                    _ = L₂.prefixWeight b + L₂.weight ⟨b.val + 1, hb⟩ := L₂.prefixWeight_succ b hb
                    _ = L₂.prefixWeight b + w₀ := by rw [hw₂]
        have hden : 0 < v - u := sub_pos.mpr huv
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hden)
        have ht1 : t ≤ 1 := (div_le_one hden).2 (sub_le_sub_right (le_of_lt hhi) u)
        have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hconv_lo : L₂.stepRank u ≤ (1 - t) * L₂.rankFn u + t * L₂.rankFn v := by
          have h1 : (1 - t) * L₂.stepRank u ≤ (1 - t) * L₂.rankFn u :=
            mul_le_mul_of_nonneg_left h2u.1 h1mt
          have h2 : t * L₂.stepRank u ≤ t * L₂.rankFn v :=
            mul_le_mul_of_nonneg_left h2v_lo ht0
          linarith
        have hconv_hi : (1 - t) * L₂.rankFn u + t * L₂.rankFn v ≤ L₂.stepRank u + w₀ := by
          have h1 : (1 - t) * L₂.rankFn u ≤ (1 - t) * (L₂.stepRank u + w₀) :=
            mul_le_mul_of_nonneg_left h2u.2 h1mt
          have h2 : t * L₂.rankFn v ≤ t * (L₂.stepRank u + w₀) :=
            mul_le_mul_of_nonneg_left h2v_hi ht0
          linarith
        have hb2 : |((1 - t) * L₂.rankFn u + t * L₂.rankFn v) - L₂.stepRank q| ≤ w₀ := by
          rw [hstep_eq, abs_le]
          constructor <;> linarith
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith)

end LinearCompactor

end Papers.arxiv_2304_07652
