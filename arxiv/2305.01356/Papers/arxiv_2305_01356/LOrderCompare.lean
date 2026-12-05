module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.LOrder

/-!
# `O(d)` Real-RAM Hyperbolic L-Order Comparator (`lem:lorder`)

This module implements the operation-counted `O(d)` Real-RAM L-order comparator `lOrderCompareOp`
for every 2-adic shifted infinite hyperbolic quadtree `Q_{ij}` (`i : Fin 3`,
`j : Fin (evenDim d + 1)`), together with its specialization `lOrderCompareStdOp` for the standard
infinite hyperbolic quadtree `Q^d_∞ = Q_{0, 0}`, proving Lemma `lem:lorder`
(`main.tex`, lines 710–738).

## Main definitions

* `lOrderCompareOp`: `O(d)` Real-RAM comparator for `Q_{ij}` using `Inv2PowTable (evenDim d + 1)`.
* `lOrderCompareStdOp`: `O(d)` Real-RAM comparator for `Q^d_∞ = Q_{0, 0}`.

## Main results

* `lOrderCompareOp_cost_le`, `lOrderCompareOp_eq_compare`: `≤ 64 * d + 100` Real-RAM operations
  and exact agreement with `LOrderedPoint d i j`.
* `lOrderCompareStdOp_cost_le`, `lOrderCompareStdOp_eq_compare`: **Lemma `lem:lorder`**
  (`main.tex:710-738`) for `Q^d_∞`.
-/

public section

namespace Papers.arxiv_2305_01356

section RealRAMComparator

variable {d : ℕ}

private noncomputable def rootClassXLoopOp (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (xScale : ℝ) (isNegZero : Bool) (p q : HypSpace d) :
    ∀ k : ℕ, k ≤ d - 1 → RealRAM Ordering
  | 0, _ => ⟨.eq, 0⟩
  | k + 1, hk =>
    RealRAM.bind (rootClassXLoopOp d i j xScale isNegZero p q k (by omega)) fun prev ↦
      if prev ≠ .eq then
        ⟨prev, 1⟩
      else
        let idx : Fin (d - 1) := ⟨k, by omega⟩
        let xpk : ℝ := xScale * p.coord idx
        let xqk : ℝ := xScale * q.coord idx
        if isNegZero then
          let sh : ℝ := (j.val : ℝ) / ((evenDim d + 1 : ℕ) : ℝ)
          let gp : ℤ := ⌊(xpk + sh) * 2⌋
          let gq : ℤ := ⌊(xqk + sh) * 2⌋
          ⟨if gp < gq then .lt else if gq < gp then .gt else .eq, 12⟩
        else
          ⟨if xpk < 0 ∧ ¬ xqk < 0 then .lt
            else if ¬ xpk < 0 ∧ xqk < 0 then .gt else .eq, 7⟩

private theorem rootClassXLoopOp_cost_le (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (xScale : ℝ) (isNegZero : Bool) (p q : HypSpace d) (k : ℕ) (hk : k ≤ d - 1) :
    (rootClassXLoopOp d i j xScale isNegZero p q k hk).cost ≤ 14 * k := by
  induction k with
  | zero => simp [rootClassXLoopOp]
  | succ k ih =>
    simp only [rootClassXLoopOp, RealRAM.bind_cost]
    have hprev := ih (by omega)
    split_ifs <;> dsimp only <;> omega

private theorem rootClassXLoopOp_spec (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (p q : HypSpace d) (isNegZero : Bool)
    (hmode : isNegZero = decide (i.val = 0 ∧ projZ p < 0))
    (hZ : rootClassZ i p = rootClassZ i q)
    (hrun : isNegZero = true ∨ j.val = 0) (k : ℕ) (hk : k ≤ d - 1) :
    let res := (rootClassXLoopOp d i j ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
      isNegZero p q k hk).val
    (res = .eq ↔ ∀ t : Fin (d - 1), t.val < k → rootClassX d i j p t = rootClassX d i j q t) ∧
    (res = .lt ↔ ∃ t : Fin (d - 1), t.val < k ∧
      (∀ t' : Fin (d - 1), t' < t → rootClassX d i j p t' = rootClassX d i j q t') ∧
      rootClassX d i j p t < rootClassX d i j q t) ∧
    (res = .gt ↔ ∃ t : Fin (d - 1), t.val < k ∧
      (∀ t' : Fin (d - 1), t' < t → rootClassX d i j p t' = rootClassX d i j q t') ∧
      rootClassX d i j q t < rootClassX d i j p t) := by
  have hneg_iff : (i.val = 0 ∧ projZ p < 0) ↔ (i.val = 0 ∧ projZ q < 0) := by
    constructor <;> rintro ⟨hi0, hlt⟩ <;> refine ⟨hi0, ?_⟩
    · have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by
        simpa [rootClassZ_of_zero hi0] using hZ
      have h1 : ¬ (0 ≤ projZ p) := not_le.mpr hlt
      simp only [h1, decide_false, Bool.false_eq, decide_eq_false_iff_not, not_le] at this
      exact this
    · have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by
        simpa [rootClassZ_of_zero hi0] using hZ
      have h1 : ¬ (0 ≤ projZ q) := not_le.mpr hlt
      simp only [h1, decide_false, Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_le] at this
      exact this
  induction k with
  | zero => simp [rootClassXLoopOp]
  | succ k ih =>
    obtain ⟨ih_eq, ih_lt, ih_gt⟩ := ih (by omega)
    simp only [rootClassXLoopOp, RealRAM.bind_val]
    set prev := (rootClassXLoopOp d i j ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
      isNegZero p q k (by omega)).val
    cases hprev : prev
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      obtain ⟨t, ht_lt, ht_min, ht_cmp⟩ := ih_lt.mp hprev
      refine ⟨⟨(fun h ↦ by cases h), fun hall ↦ absurd (hall t (by omega)) (ne_of_lt ht_cmp)⟩,
        ⟨fun _ ↦ ⟨t, by omega, ht_min, ht_cmp⟩, fun _ ↦ trivial⟩,
        ⟨(fun h ↦ by cases h), ?_⟩⟩
      rintro ⟨t2, _, ht2_min, ht2_cmp⟩
      rcases lt_trichotomy t t2 with h1 | rfl | h1
      · exact absurd (ht2_min t h1) (ne_of_lt ht_cmp)
      · exact absurd (ht_cmp.trans ht2_cmp) (lt_irrefl _)
      · exact absurd (ht_min t2 h1) (ne_of_gt ht2_cmp)
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hall_k : ∀ t : Fin (d - 1), t.val < k → rootClassX d i j p t = rootClassX d i j q t :=
        ih_eq.mp hprev
      set idx : Fin (d - 1) := ⟨k, by omega⟩
      have hstep : ∀ (a b : ℤ),
          a = rootClassX d i j p idx → b = rootClassX d i j q idx →
          let r : Ordering := if a < b then .lt else if b < a then .gt else .eq
          (r = .eq ↔ ∀ t : Fin (d - 1), t.val < k + 1 →
            rootClassX d i j p t = rootClassX d i j q t) ∧
          (r = .lt ↔ ∃ t : Fin (d - 1), t.val < k + 1 ∧
            (∀ t' : Fin (d - 1), t' < t → rootClassX d i j p t' = rootClassX d i j q t') ∧
            rootClassX d i j p t < rootClassX d i j q t) ∧
          (r = .gt ↔ ∃ t : Fin (d - 1), t.val < k + 1 ∧
            (∀ t' : Fin (d - 1), t' < t → rootClassX d i j p t' = rootClassX d i j q t') ∧
            rootClassX d i j q t < rootClassX d i j p t) := by
        intro a b ha hb; subst ha; subst hb
        rcases lt_trichotomy (rootClassX d i j p idx) (rootClassX d i j q idx) with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨(fun h ↦ by cases h),
              fun hall ↦ absurd (hall idx (by simp [idx])) (ne_of_lt hlt)⟩,
            ⟨fun _ ↦ ⟨idx, by simp [idx], fun t' ht' ↦ hall_k t' ht', hlt⟩, fun _ ↦ trivial⟩,
            ⟨(fun h ↦ by cases h), ?_⟩⟩
          rintro ⟨t, ht_lt, _, ht_cmp⟩
          have ht_eq : t = idx := by
            by_contra hne
            exact absurd (hall_k t (by have : t.val ≠ k := fun h ↦ hne (Fin.ext h); omega))
              (ne_of_gt ht_cmp)
          subst ht_eq; exact (lt_asymm hlt ht_cmp).elim
        · simp only [heq, lt_irrefl, ↓reduceIte]
          refine ⟨⟨fun _ t ht ↦ ?_, fun _ ↦ trivial⟩,
            ⟨(fun h ↦ by cases h), ?_⟩, ⟨(fun h ↦ by cases h), ?_⟩⟩
          · by_cases htk : t.val < k
            · exact hall_k t htk
            · have : t = idx := Fin.ext (by simp only [idx]; omega)
              rw [this, heq]
          · rintro ⟨t, ht_lt, _, ht_cmp⟩
            by_cases htk : t.val < k
            · exact absurd (hall_k t htk) (ne_of_lt ht_cmp)
            · have : t = idx := Fin.ext (by simp only [idx]; omega)
              rw [this, heq] at ht_cmp; exact (lt_irrefl _ ht_cmp).elim
          · rintro ⟨t, ht_lt, _, ht_cmp⟩
            by_cases htk : t.val < k
            · exact absurd (hall_k t htk) (ne_of_gt ht_cmp)
            · have : t = idx := Fin.ext (by simp only [idx]; omega)
              rw [this, heq] at ht_cmp; exact (lt_irrefl _ ht_cmp).elim
        · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte]
          refine ⟨⟨(fun h ↦ by cases h),
              fun hall ↦ absurd (hall idx (by simp [idx])) (ne_of_gt hgt)⟩,
            ⟨(fun h ↦ by cases h), ?_⟩,
            ⟨fun _ ↦ ⟨idx, by simp [idx], fun t' ht' ↦ hall_k t' ht', hgt⟩, fun _ ↦ trivial⟩⟩
          rintro ⟨t, ht_lt, _, ht_cmp⟩
          have ht_eq : t = idx := by
            by_contra hne
            exact absurd (hall_k t (by have : t.val ≠ k := fun h ↦ hne (Fin.ext h); omega))
              (ne_of_lt ht_cmp)
          subst ht_eq; exact (lt_asymm hgt ht_cmp).elim
      by_cases hnz : isNegZero = true
      · simp only [hnz, ↓reduceIte]
        have hp_neg : i.val = 0 ∧ projZ p < 0 := by rw [hmode] at hnz; exact of_decide_eq_true hnz
        have hq_neg : i.val = 0 ∧ projZ q < 0 := hneg_iff.mp hp_neg
        have hcalc : ∀ w : HypSpace d,
            ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * w.coord idx +
              (j.val : ℝ) / ((evenDim d + 1 : ℕ) : ℝ)) * 2⌋ =
            gridIdx (evenDim d + 1) j.val (-1) (projX d i w idx) := by
          intro w
          rw [projX_eq, gridIdx_of_neg (evenDim d + 1) j.val (by norm_num : (-1 : ℤ) < 0)]
          congr 1
          rw [show (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ by norm_num, div_inv_eq_mul]
        have hgp : ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord idx +
            (j.val : ℝ) / ((evenDim d + 1 : ℕ) : ℝ)) * 2⌋ = rootClassX d i j p idx := by
          rw [hcalc p, rootClassX_of_neg_zero j hp_neg idx]
        have hgq : ⌊((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * q.coord idx +
            (j.val : ℝ) / ((evenDim d + 1 : ℕ) : ℝ)) * 2⌋ = rootClassX d i j q idx := by
          rw [hcalc q, rootClassX_of_neg_zero j hq_neg idx]
        exact hstep _ _ hgp hgq
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        have hnotp : ¬ (i.val = 0 ∧ projZ p < 0) := by
          rw [hmode] at hnz; exact of_decide_eq_false (Bool.eq_false_iff.mpr hnz)
        have hnotq : ¬ (i.val = 0 ∧ projZ q < 0) := mt hneg_iff.mpr hnotp
        have hj0 : j.val = 0 := hrun.resolve_left hnz
        have hrp := rootClassX_of_j_zero hnotp hj0 idx
        have hrq := rootClassX_of_j_zero hnotq hj0 idx
        have h1 : (projX d i p idx < 0 ∧ ¬ projX d i q idx < 0) ↔
            rootClassX d i j p idx < rootClassX d i j q idx := by
          rw [hrp, hrq]; by_cases hp : projX d i p idx < 0 <;> by_cases hq : projX d i q idx < 0 <;>
            simp [hp, hq]
        have h2 : (¬ projX d i p idx < 0 ∧ projX d i q idx < 0) ↔
            rootClassX d i j q idx < rootClassX d i j p idx := by
          rw [hrp, hrq]; by_cases hp : projX d i p idx < 0 <;> by_cases hq : projX d i q idx < 0 <;>
            simp [hp, hq]
        have hpx : (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord ⟨k, by omega⟩ =
            projX d i p idx := (projX_eq d i p idx).symm
        have hqx : (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * q.coord ⟨k, by omega⟩ =
            projX d i q idx := (projX_eq d i q idx).symm
        rw [hpx, hqx]
        simp only [h1, h2]
        exact hstep (rootClassX d i j p idx) (rootClassX d i j q idx) rfl rfl
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      obtain ⟨t, ht_lt, ht_min, ht_cmp⟩ := ih_gt.mp hprev
      refine ⟨⟨(fun h ↦ by cases h), fun hall ↦ absurd (hall t (by omega)) (ne_of_gt ht_cmp)⟩,
        ⟨(fun h ↦ by cases h), ?_⟩,
        ⟨fun _ ↦ ⟨t, by omega, ht_min, ht_cmp⟩, fun _ ↦ trivial⟩⟩
      rintro ⟨t2, _, ht2_min, ht2_cmp⟩
      rcases lt_trichotomy t t2 with h1 | rfl | h1
      · exact absurd (ht2_min t h1) (ne_of_gt ht_cmp)
      · exact absurd (ht_cmp.trans ht2_cmp) (lt_irrefl _)
      · exact absurd (ht_min t2 h1) (ne_of_lt ht2_cmp)

private noncomputable def xDiffScanOp (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (xScale : ℝ) (p q : HypSpace d) :
    ∀ k : ℕ, k ≤ d - 1 → RealRAM (Option (ℤ × Ordering))
  | 0, _ => ⟨none, 0⟩
  | k + 1, hk =>
    RealRAM.bind (xDiffScanOp d i j tblX xScale p q k (by omega)) fun acc ↦
      let idx : Fin (d - 1) := ⟨k, by omega⟩
      let xpk : ℝ := xScale * p.coord idx
      let xqk : ℝ := xScale * q.coord idx
      if xpk = xqk then
        ⟨acc, 3⟩
      else
        RealRAM.bind (sepScale1DOp tblX j.val xpk xqk) fun mk ↦
          let ordk : Ordering := if xpk < xqk then .lt else .gt
          match acc with
          | none => ⟨some (mk, ordk), 4⟩
          | some (mbest, obest) =>
            ⟨if mbest < mk then some (mk, ordk) else some (mbest, obest), 5⟩

private theorem xDiffScanOp_cost_le (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (xScale : ℝ) (p q : HypSpace d) (k : ℕ) (hk : k ≤ d - 1) :
    (xDiffScanOp d i j tblX xScale p q k hk).cost ≤ 50 * k := by
  induction k with
  | zero => simp [xDiffScanOp]
  | succ k ih =>
    simp only [xDiffScanOp, RealRAM.bind_cost]
    have hprev := ih (by omega)
    by_cases heq : xScale * p.coord ⟨k, by omega⟩ = xScale * q.coord ⟨k, by omega⟩
    · simp only [heq, ↓reduceIte]; omega
    · simp only [heq, ↓reduceIte, RealRAM.bind_cost]
      have hsep := sepScale1DOp_cost_le tblX j.val (xScale * p.coord ⟨k, by omega⟩)
        (xScale * q.coord ⟨k, by omega⟩)
      cases (xDiffScanOp d i j tblX xScale p q k (by omega)).val <;> dsimp only <;> omega

private theorem xDiffScanOp_spec (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (p q : HypSpace d)
    (hsameRC : rootClassZ i p = rootClassZ i q ∧ rootClassX d i j p = rootClassX d i j q)
    (k : ℕ) (hk : k ≤ d - 1) :
    let res := (xDiffScanOp d i j tblX ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
      p q k hk).val
    match res with
    | none => ∀ t : Fin (d - 1), t.val < k → projX d i p t = projX d i q t
    | some (Mx, ordx) =>
      (ordx = .lt ∨ ordx = .gt) ∧
      (∀ t : Fin (d - 1), t.val < k →
        gridIdx (evenDim d + 1) j.val Mx (projX d i p t) =
        gridIdx (evenDim d + 1) j.val Mx (projX d i q t)) ∧
      ∃ kx : Fin (d - 1), kx.val < k ∧
        (∀ t : Fin (d - 1), t < kx →
          gridIdx (evenDim d + 1) j.val (Mx - 1) (projX d i p t) =
          gridIdx (evenDim d + 1) j.val (Mx - 1) (projX d i q t)) ∧
        gridIdx (evenDim d + 1) j.val (Mx - 1) (projX d i p kx) ≠
        gridIdx (evenDim d + 1) j.val (Mx - 1) (projX d i q kx) ∧
        (ordx = .lt ↔ projX d i p kx < projX d i q kx) ∧
        (ordx = .gt ↔ projX d i q kx < projX d i p kx) := by
  have hn_odd : Odd (evenDim d + 1) := odd_evenDim_add_one d
  have hsame_sign : ∀ t : Fin (d - 1),
      j.val ≠ 0 ∨ (0 ≤ projX d i p t ∧ 0 ≤ projX d i q t) ∨
        (projX d i p t < 0 ∧ projX d i q t < 0) := by
    intro t
    by_cases hj0 : j.val = 0
    · right
      obtain ⟨ℓ, hsame⟩ := (sameRootClass_iff_exists_sameCellAt i j p q).mp hsameRC
      rw [sameCellAt_iff] at hsame
      have hx := congrFun hsame.2 t
      rw [cellX_apply, cellX_apply, hsame.1] at hx
      set M := shiftedXExp i ℓ (cellZ i ℓ q)
      have hM_pos : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos (by norm_num) M
      have hfl : ⌊projX d i p t / (2 : ℝ) ^ M⌋ = ⌊projX d i q t / (2 : ℝ) ^ M⌋ := by
        simpa [hj0, gridIdx_zero_shift] using hx
      by_cases hp : projX d i p t < 0
      · right; refine ⟨hp, ?_⟩
        have hp_fl : ⌊projX d i p t / (2 : ℝ) ^ M⌋ < 0 :=
          Int.floor_lt.mpr (by simpa using div_neg_of_neg_of_pos hp hM_pos)
        rw [hfl] at hp_fl
        have hq_div := Int.floor_lt.mp hp_fl
        rw [Int.cast_zero, div_neg_iff] at hq_div
        rcases hq_div with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · exact h1
      · left; refine ⟨not_lt.mp hp, ?_⟩
        have hp_fl : 0 ≤ ⌊projX d i p t / (2 : ℝ) ^ M⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (not_lt.mp hp) hM_pos.le)
        rw [hfl] at hp_fl
        have hq_div := Int.floor_nonneg.mp hp_fl
        exact ((div_nonneg_iff.mp hq_div).resolve_right (fun h ↦ by linarith)).1
    · exact Or.inl hj0
  induction k with
  | zero => simp [xDiffScanOp]
  | succ k ih =>
    have hih := ih (by omega)
    set idx : Fin (d - 1) := ⟨k, by omega⟩
    simp only [xDiffScanOp, RealRAM.bind_val]
    set acc := (xDiffScanOp d i j tblX ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
      p q k (by omega)).val
    have hpx : (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord ⟨k, by omega⟩ =
        projX d i p idx := (projX_eq d i p idx).symm
    have hqx : (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * q.coord ⟨k, by omega⟩ =
        projX d i q idx := (projX_eq d i q idx).symm
    rw [hpx, hqx]
    by_cases heqk : projX d i p idx = projX d i q idx
    · simp only [heqk, ↓reduceIte]
      cases hacc : acc with
      | none =>
        rw [hacc] at hih
        intro t ht
        by_cases htk : t.val < k
        · exact hih t htk
        · have : t = idx := Fin.ext (by simp only [idx]; omega)
          rw [this]; exact heqk
      | some pair =>
        rcases pair with ⟨Mx, ordx⟩
        rw [hacc] at hih
        obtain ⟨hord, hallM, kx, hkx_lt, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩ := hih
        refine ⟨hord, fun t ht ↦ ?_, kx, by omega, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩
        by_cases htk : t.val < k
        · exact hallM t htk
        · have : t = idx := Fin.ext (by simp only [idx]; omega)
          rw [this]; exact congrArg _ heqk
    · simp only [heqk, ↓reduceIte, RealRAM.bind_val]
      set mk := (sepScale1DOp tblX j.val (projX d i p idx) (projX d i q idx)).val
      have hmk_spec : ∀ m : ℤ,
          gridIdx (evenDim d + 1) j.val m (projX d i p idx) =
          gridIdx (evenDim d + 1) j.val m (projX d i q idx) ↔ mk ≤ m :=
        sepScale1DOp_spec hn_odd tblX j.isLt heqk (hsame_sign idx)
      have hmk_eq : gridIdx (evenDim d + 1) j.val mk (projX d i p idx) =
          gridIdx (evenDim d + 1) j.val mk (projX d i q idx) := (hmk_spec mk).mpr le_rfl
      have hmk_ne : gridIdx (evenDim d + 1) j.val (mk - 1) (projX d i p idx) ≠
          gridIdx (evenDim d + 1) j.val (mk - 1) (projX d i q idx) := fun h ↦ by
        have := (hmk_spec (mk - 1)).mp h; omega
      have hordk_spec :
          let ordk : Ordering := if projX d i p idx < projX d i q idx then .lt else .gt
          (ordk = .lt ∨ ordk = .gt) ∧
          (ordk = .lt ↔ projX d i p idx < projX d i q idx) ∧
          (ordk = .gt ↔ projX d i q idx < projX d i p idx) := by
        rcases lt_or_gt_of_ne heqk with hlt | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hgt, not_lt.mpr hgt.le]
      cases hacc : acc with
      | none =>
        rw [hacc] at hih
        refine ⟨hordk_spec.1, fun t ht ↦ ?_, idx, by simp [idx], fun t ht ↦ ?_, hmk_ne,
          hordk_spec.2.1, hordk_spec.2.2⟩
        · by_cases htk : t.val < k
          · rw [hih t htk]
          · have : t = idx := Fin.ext (by simp only [idx]; omega)
            rw [this]; exact hmk_eq
        · rw [hih t ht]
      | some pair =>
        rcases pair with ⟨mbest, obest⟩
        rw [hacc] at hih
        obtain ⟨hord, hallM, kx, hkx_lt, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩ := hih
        by_cases hbetter : mbest < mk
        · simp only [hbetter, ↓reduceIte]
          refine ⟨hordk_spec.1, fun t ht ↦ ?_, idx, by simp [idx], fun t ht ↦ ?_, hmk_ne,
            hordk_spec.2.1, hordk_spec.2.2⟩
          · by_cases htk : t.val < k
            · exact gridIdx_eq_of_le hbetter.le (hallM t htk)
            · have : t = idx := Fin.ext (by simp only [idx]; omega)
              rw [this]; exact hmk_eq
          · exact gridIdx_eq_of_le (by omega) (hallM t ht)
        · simp only [hbetter, ↓reduceIte]
          have hmk_le : mk ≤ mbest := not_lt.mp hbetter
          refine ⟨hord, fun t ht ↦ ?_, kx, by omega, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩
          by_cases htk : t.val < k
          · exact hallM t htk
          · have : t = idx := Fin.ext (by simp only [idx]; omega)
            rw [this]; exact (hmk_spec mbest).mpr hmk_le

private noncomputable def cellZOp (i : Fin 3) (ℓ : ℤ) (zp : ℝ) : RealRAM ℤ :=
  if 0 ≤ ℓ then
    RealRAM.bind (fastShiftLiftOp inv2PowTable3 i.val ℓ.toNat) fun a ↦
      ⟨⌊(zp - ((a : ℝ) - (i.val : ℝ) / 3)) / (2 : ℝ) ^ ℓ⌋, 8⟩
  else
    ⟨⌊(zp + (i.val : ℝ) / 3) / (2 : ℝ) ^ ℓ⌋, 6⟩

private theorem cellZOp_cost_le (i : Fin 3) (ℓ : ℤ) (zp : ℝ) :
    (cellZOp i ℓ zp).cost ≤ 18 := by
  unfold cellZOp
  split_ifs
  · simp only [RealRAM.bind_cost, fastShiftLiftOp_cost]; omega
  · dsimp only; omega

private theorem cellZOp_val (i : Fin 3) (ℓ : ℤ) (p : HypSpace d) :
    (cellZOp i ℓ (projZ p)).val = cellZ i ℓ p := by
  rw [cellZ_eq]
  unfold cellZOp
  by_cases hℓ : 0 ≤ ℓ
  · simp only [hℓ, ↓reduceIte, RealRAM.bind_val, gridIdx_of_nonneg 3 i.val hℓ]
    rw [fastShiftLiftOp_eq_shiftLift (n := 3) ⟨1, rfl⟩ inv2PowTable3 i.isLt]
    norm_num
  · simp only [hℓ, ↓reduceIte, gridIdx_of_neg 3 i.val (not_le.mp hℓ)]
    norm_num

private noncomputable def shiftedXExpOp (i : Fin 3) (ℓ b : ℤ) : RealRAM ℤ :=
  if 0 ≤ ℓ then
    let k : ℕ := ℓ.toNat
    RealRAM.bind (fastShiftLiftOp inv2PowTable3 i.val k) fun a ↦
      ⟨(a : ℤ) + (b + 1) * (2 ^ k : ℤ) - 1, 7⟩
  else
    let k : ℕ := (-ℓ).toNat
    ⟨b / (2 ^ k : ℤ) + ℓ, 5⟩

private theorem shiftedXExpOp_cost_le (i : Fin 3) (ℓ b : ℤ) :
    (shiftedXExpOp i ℓ b).cost ≤ 17 := by
  unfold shiftedXExpOp
  split_ifs
  · simp only [RealRAM.bind_cost, fastShiftLiftOp_cost]; omega
  · dsimp only; omega

private theorem shiftedXExpOp_val (i : Fin 3) (ℓ b : ℤ) :
    (shiftedXExpOp i ℓ b).val = shiftedXExp i ℓ b := by
  unfold shiftedXExpOp
  by_cases hℓ : 0 ≤ ℓ
  · simp only [hℓ, ↓reduceIte, RealRAM.bind_val, shiftedXExp_of_nonneg i hℓ]
    rw [fastShiftLiftOp_eq_shiftLift (n := 3) ⟨1, rfl⟩ inv2PowTable3 i.isLt]
  · simp only [hℓ, ↓reduceIte, shiftedXExp_of_neg i (not_le.mp hℓ)]

/-- Operation-counted `O(d)` Real-RAM L-order comparator for any shifted infinite hyperbolic
quadtree `Q_{ij}` (`i : Fin 3`, `j : Fin (evenDim d + 1)`), using the `O(d)`-size precomputed
table `tblX : Inv2PowTable (evenDim d + 1)`. -/
noncomputable def lOrderCompareOp (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (p q : HypSpace d) : RealRAM Ordering :=
  let zp : ℝ := Real.logb 2 p.height
  let zq : ℝ := Real.logb 2 q.height
  let xScale : ℝ := (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1)
  let rcpZ : Bool := if i.val = 0 then decide (0 ≤ zp) else false
  let rcqZ : Bool := if i.val = 0 then decide (0 ≤ zq) else false
  if rcpZ = false ∧ rcqZ = true then
    ⟨.lt, 10⟩
  else if rcpZ = true ∧ rcqZ = false then
    ⟨.gt, 11⟩
  else
    let isNegZero : Bool := decide (i.val = 0 ∧ zp < 0)
    let xRCOp : RealRAM Ordering :=
      if isNegZero || decide (j.val = 0) then
        rootClassXLoopOp d i j xScale isNegZero p q (d - 1) le_rfl
      else ⟨.eq, 0⟩
    RealRAM.tick 15 <| RealRAM.bind xRCOp fun xRC ↦
      if xRC ≠ .eq then
        ⟨xRC, 0⟩
      else
        RealRAM.bind (xDiffScanOp d i j tblX xScale p q (d - 1) le_rfl) fun xRes ↦
          if zp = zq then
            match xRes with
            | none => ⟨.eq, 1⟩
            | some (_, ordx) => ⟨ordx, 1⟩
          else
            RealRAM.bind (sepScale1DOp inv2PowTable3 i.val zp zq) fun ℓz ↦
              RealRAM.bind (cellZOp i ℓz zp) fun bz ↦
                RealRAM.bind (shiftedXExpOp i ℓz bz) fun Mz ↦
                  let zWins : Bool := match xRes with
                    | none => true
                    | some (Mx, _) => decide (Mx ≤ Mz)
                  if zWins then
                    let ord : Ordering :=
                      if 0 < ℓz then (if zq < zp then .lt else .gt)
                      else (if zp < zq then .lt else .gt)
                    ⟨ord, 5⟩
                  else
                    match xRes with
                    | none => ⟨.eq, 2⟩
                    | some (_, ordx) => ⟨ordx, 2⟩

/-- `O(d)` Real-RAM cost bound for `lOrderCompareOp` on every shifted infinite quadtree `Q_{ij}`:
at most `64 * d + 100` primitive Real-RAM operations. -/
theorem lOrderCompareOp_cost_le (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (p q : HypSpace d) :
    (lOrderCompareOp d i j tblX p q).cost ≤ 64 * d + 100 := by
  unfold lOrderCompareOp
  dsimp only
  set rcpZ : Bool := if i.val = 0 then decide (0 ≤ Real.logb 2 p.height) else false
  set rcqZ : Bool := if i.val = 0 then decide (0 ≤ Real.logb 2 q.height) else false
  by_cases h1 : rcpZ = false ∧ rcqZ = true
  · simp only [h1, and_self, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : rcpZ = true ∧ rcqZ = false
    · simp only [h2, and_self, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte, RealRAM.tick_cost, RealRAM.bind_cost]
      set isNegZero := decide (i.val = 0 ∧ Real.logb 2 p.height < 0)
      set xRCOp : RealRAM Ordering :=
        if (isNegZero || decide (j.val = 0)) = true then
          rootClassXLoopOp d i j ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
            isNegZero p q (d - 1) le_rfl
        else ⟨.eq, 0⟩
      have hxrc : xRCOp.cost ≤ 14 * (d - 1) := by
        simp only [xRCOp]
        by_cases hneed : (isNegZero || decide (j.val = 0)) = true
        · simp only [hneed, ↓reduceIte]
          exact rootClassXLoopOp_cost_le d i j _ _ p q (d - 1) le_rfl
        · simp only [hneed, Bool.false_eq_true, ↓reduceIte]; omega
      by_cases hxne : xRCOp.val ≠ .eq
      · simp only [eq_true hxne, ↓reduceIte]; omega
      · simp only [hxne, ↓reduceIte, RealRAM.bind_cost]
        have hxscan := xDiffScanOp_cost_le d i j tblX
          ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1)) p q (d - 1) le_rfl
        by_cases heqZ : Real.logb 2 p.height = Real.logb 2 q.height
        · simp only [heqZ, ↓reduceIte]
          cases (xDiffScanOp d i j tblX ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
              p q (d - 1) le_rfl).val <;> dsimp only <;> omega
        · simp only [heqZ, ↓reduceIte, RealRAM.bind_cost]
          have hsepz := sepScale1DOp_cost_le inv2PowTable3 i.val (Real.logb 2 p.height)
            (Real.logb 2 q.height)
          have hcz := cellZOp_cost_le i
            (sepScale1DOp inv2PowTable3 i.val (Real.logb 2 p.height) (Real.logb 2 q.height)).val
            (Real.logb 2 p.height)
          have hmx := shiftedXExpOp_cost_le i
            (sepScale1DOp inv2PowTable3 i.val (Real.logb 2 p.height) (Real.logb 2 q.height)).val
            (cellZOp i (sepScale1DOp inv2PowTable3 i.val (Real.logb 2 p.height)
              (Real.logb 2 q.height)).val (Real.logb 2 p.height)).val
          cases (xDiffScanOp d i j tblX ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
              p q (d - 1) le_rfl).val <;>
            split_ifs <;> dsimp only <;> omega

/-- Exact correctness of `lOrderCompareOp`: its output equals `compare` in `LOrderedPoint d i j`. -/
theorem lOrderCompareOp_eq_compare (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (tblX : Inv2PowTable (evenDim d + 1)) (p q : HypSpace d) :
    (lOrderCompareOp d i j tblX p q).val =
      compare (LOrderedPoint.mk (i := i) (j := j) p) (LOrderedPoint.mk (i := i) (j := j) q) := by
  suffices hspec :
      ((lOrderCompareOp d i j tblX p q).val = .lt → lOrderLT d i j p q) ∧
      ((lOrderCompareOp d i j tblX p q).val = .eq → p = q) ∧
      ((lOrderCompareOp d i j tblX p q).val = .gt → lOrderLT d i j q p) by
    cases ho : (lOrderCompareOp d i j tblX p q).val with
    | lt => exact (compare_lt_iff_lt.mpr (hspec.1 ho)).symm
    | eq => exact (compare_eq_iff_eq.mpr (LOrderedPoint.ext (hspec.2.1 ho))).symm
    | gt => exact (compare_gt_iff_gt.mpr (hspec.2.2 ho)).symm
  unfold lOrderCompareOp
  dsimp only
  rw [← projZ_eq p, ← projZ_eq q]
  have hrcZ_eq : ∀ w : HypSpace d,
      (if i.val = 0 then decide (0 ≤ projZ w) else false) = rootClassZ i w := by
    intro w
    by_cases hi0 : i.val = 0
    · rw [rootClassZ_of_zero hi0]; simp [hi0]
    · rw [rootClassZ_of_ne_zero hi0]; simp [hi0]
  rw [hrcZ_eq p, hrcZ_eq q]
  by_cases hrcZ_lt : rootClassZ i p = false ∧ rootClassZ i q = true
  · simp only [hrcZ_lt, and_self, ↓reduceIte]
    exact ⟨fun _ ↦ lOrderLT_of_rootClassZ_lt hrcZ_lt.1 hrcZ_lt.2,
      (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  · simp only [hrcZ_lt, ↓reduceIte]
    by_cases hrcZ_gt : rootClassZ i p = true ∧ rootClassZ i q = false
    · simp only [hrcZ_gt, and_self, ↓reduceIte]
      exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
        fun _ ↦ lOrderLT_of_rootClassZ_lt hrcZ_gt.2 hrcZ_gt.1⟩
    · simp only [hrcZ_gt, ↓reduceIte, RealRAM.tick_val, RealRAM.bind_val]
      have hZ_eq : rootClassZ i p = rootClassZ i q := by
        cases hp : rootClassZ i p <;> cases hq : rootClassZ i q <;> simp_all
      set isNegZero := decide (i.val = 0 ∧ projZ p < 0)
      set xRC := (if (isNegZero || decide (j.val = 0)) = true then
        rootClassXLoopOp d i j ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
          isNegZero p q (d - 1) le_rfl
        else ⟨.eq, 0⟩).val
      have hxRC_spec :
          (xRC = .eq ↔ rootClassX d i j p = rootClassX d i j q) ∧
          (xRC = .lt ↔ lexIntLT (rootClassX d i j p) (rootClassX d i j q)) ∧
          (xRC = .gt ↔ lexIntLT (rootClassX d i j q) (rootClassX d i j p)) := by
        by_cases hneed : (isNegZero || decide (j.val = 0)) = true
        · have hrun : isNegZero = true ∨ j.val = 0 := by
            rw [Bool.or_eq_true] at hneed
            exact hneed.imp id of_decide_eq_true
          have hloop := rootClassXLoopOp_spec d i j p q isNegZero rfl hZ_eq hrun (d - 1) le_rfl
          simp only [xRC, hneed, ↓reduceIte]
          refine ⟨hloop.1.trans ⟨fun h ↦ funext fun t ↦ h t t.isLt, fun h t _ ↦ congrFun h t⟩,
            hloop.2.1.trans ⟨fun ⟨t, _, h1, h2⟩ ↦ (lexIntLT_iff _ _).mpr ⟨t, h1, h2⟩,
              fun h ↦ let ⟨t, h1, h2⟩ := (lexIntLT_iff _ _).mp h; ⟨t, t.isLt, h1, h2⟩⟩,
            hloop.2.2.trans ⟨fun ⟨t, _, h1, h2⟩ ↦ (lexIntLT_iff _ _).mpr
                ⟨t, fun k' hk' ↦ (h1 k' hk').symm, h2⟩,
              fun h ↦ let ⟨t, h1, h2⟩ := (lexIntLT_iff _ _).mp h;
                ⟨t, t.isLt, fun k' hk' ↦ (h1 k' hk').symm, h2⟩⟩⟩
        · simp only [xRC, hneed, Bool.false_eq_true, ↓reduceIte]
          have hnot1 : isNegZero ≠ true := fun h ↦ hneed (by simp [h])
          have hnotp : ¬ (i.val = 0 ∧ projZ p < 0) :=
            of_decide_eq_false (Bool.eq_false_iff.mpr hnot1)
          have hj_ne : j.val ≠ 0 := fun h ↦ hneed (by simp [h])
          have hnotq : ¬ (i.val = 0 ∧ projZ q < 0) := by
            rintro ⟨hi0, hqlt⟩; apply hnotp; refine ⟨hi0, ?_⟩
            have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by
              simpa [rootClassZ_of_zero hi0] using hZ_eq
            have h1 : ¬ (0 ≤ projZ q) := not_le.mpr hqlt
            simp only [h1, decide_false, Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
              not_le] at this
            exact this
          have hXeq : rootClassX d i j p = rootClassX d i j q := by
            ext t; rw [rootClassX_of_ne_zero hnotp hj_ne, rootClassX_of_ne_zero hnotq hj_ne]
          refine ⟨⟨fun _ ↦ hXeq, fun _ ↦ trivial⟩,
            ⟨(fun h ↦ by cases h), fun h ↦ absurd (hXeq ▸ h) (lexIntLT_irrefl _)⟩,
            ⟨(fun h ↦ by cases h), fun h ↦ absurd (hXeq ▸ h) (lexIntLT_irrefl _)⟩⟩
      by_cases hxRC_eq : xRC = .eq
      · simp only [hxRC_eq, ne_eq, not_true_eq_false, ↓reduceIte, RealRAM.bind_val]
        have hX_eq : rootClassX d i j p = rootClassX d i j q := hxRC_spec.1.mp hxRC_eq
        have hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q :=
          (sameRootClass_iff_exists_sameCellAt i j p q).mp ⟨hZ_eq, hX_eq⟩
        have hex' : ∃ ℓ : ℤ, sameCellAt d i j ℓ q p := by
          obtain ⟨ℓ, h⟩ := hex
          rw [sameCellAt_iff] at h
          exact ⟨ℓ, (sameCellAt_iff i j ℓ q p).mpr ⟨h.1.symm, h.2.symm⟩⟩
        have hscan := xDiffScanOp_spec d i j tblX p q ⟨hZ_eq, hX_eq⟩ (d - 1) le_rfl
        set xRes := (xDiffScanOp d i j tblX ((2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1))
          p q (d - 1) le_rfl).val
        have hsameZ_sign : i.val ≠ 0 ∨ (0 ≤ projZ p ∧ 0 ≤ projZ q) ∨
            (projZ p < 0 ∧ projZ q < 0) := by
          by_cases hi0 : i.val = 0
          · right
            have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by
              simpa [rootClassZ_of_zero hi0] using hZ_eq
            by_cases hp : 0 ≤ projZ p
            · left; refine ⟨hp, ?_⟩
              simp only [hp, decide_true, Bool.true_eq, decide_eq_true_eq] at this; exact this
            · right; refine ⟨not_le.mp hp, ?_⟩
              simp only [hp, decide_false, Bool.false_eq, decide_eq_false_iff_not, not_le] at this
              exact this
          · exact Or.inl hi0
        by_cases heqZ : projZ p = projZ q
        · simp only [heqZ, ↓reduceIte]
          cases hx : xRes with
          | none =>
            rw [hx] at hscan
            have hpq : p = q := (proj_eq_iff i p q).mpr ⟨heqZ, fun t ↦ hscan t t.isLt⟩
            exact ⟨(fun h ↦ by cases h), fun _ ↦ hpq, (fun h ↦ by cases h)⟩
          | some pair =>
            rcases pair with ⟨Mx, ordx⟩
            rw [hx] at hscan
            obtain ⟨hord_cases, hallMx, kx, _, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩ := hscan
            have hpq_ne : p ≠ q := fun h ↦ hkx_ne (by rw [h])
            have hcellZ_eq : ∀ ℓ : ℤ, cellZ i ℓ p = cellZ i ℓ q := fun ℓ ↦ by
              rw [cellZ_eq, cellZ_eq, heqZ]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
            · exact lOrderLT_of_sameCellAt_x hpq_ne hex (hcellZ_eq _) (Mx - 1) kx
                (fun t ↦ by simpa [sub_add_cancel] using hallMx t t.isLt) hkx_min
                ((gridIdx_lt_iff_of_ne hkx_ne).mpr (hlt_iff.mp h))
            · rcases hord_cases with h1 | h1 <;> rw [h1] at h <;> cases h
            · exact lOrderLT_of_sameCellAt_x (Ne.symm hpq_ne) hex' (hcellZ_eq _).symm (Mx - 1) kx
                (fun t ↦ by simpa [sub_add_cancel] using (hallMx t t.isLt).symm)
                (fun t ht ↦ (hkx_min t ht).symm)
                ((gridIdx_lt_iff_of_ne (Ne.symm hkx_ne)).mpr (hgt_iff.mp h))
        · simp only [heqZ, ↓reduceIte, RealRAM.bind_val]
          have hpq_ne : p ≠ q := fun h ↦ heqZ (congrArg projZ h)
          set ℓz := (sepScale1DOp inv2PowTable3 i.val (projZ p) (projZ q)).val
          have hℓz_spec : ∀ ℓ : ℤ, cellZ i ℓ p = cellZ i ℓ q ↔ ℓz ≤ ℓ := fun ℓ ↦ by
            rw [cellZ_eq, cellZ_eq]
            exact sepScale1DOp_spec (n := 3) ⟨1, rfl⟩ inv2PowTable3 i.isLt heqZ hsameZ_sign ℓ
          have hℓz_eq : cellZ i ℓz p = cellZ i ℓz q := (hℓz_spec ℓz).mpr le_rfl
          have hℓz_ne : cellZ i (ℓz - 1) p ≠ cellZ i (ℓz - 1) q := fun h ↦ by
            have := (hℓz_spec (ℓz - 1)).mp h; omega
          have hbz : (cellZOp i ℓz (projZ p)).val = cellZ i ℓz p := cellZOp_val i ℓz p
          have hMz : (shiftedXExpOp i ℓz (cellZOp i ℓz (projZ p)).val).val =
              shiftedXExp i ℓz (cellZ i ℓz p) := by rw [hbz]; exact shiftedXExpOp_val i ℓz _
          have hz_wins_proof : sameCellAt d i j ℓz p q →
              let res : Ordering :=
                if 0 < ℓz then (if projZ q < projZ p then .lt else .gt)
                else (if projZ p < projZ q then .lt else .gt)
              (res = .lt → lOrderLT d i j p q) ∧
              (res = .eq → p = q) ∧
              (res = .gt → lOrderLT d i j q p) := by
            intro hsame_ℓz
            have hℓ_eq : leastCommonLevel d i j p q = ℓz := by
              apply le_antisymm
              · exact (leastCommonLevel_spec hpq_ne hex ℓz).mp hsame_ℓz
              · by_contra hlt'
                have hs := (leastCommonLevel_spec hpq_ne hex (ℓz - 1)).mpr (by omega)
                exact hℓz_ne ((sameCellAt_iff i j (ℓz - 1) p q).mp hs).1
            have hℓ_sym : leastCommonLevel d i j q p = ℓz :=
              (leastCommonLevel_symm i j q p).trans hℓ_eq
            have hlt_z : cellZ i (ℓz - 1) p < cellZ i (ℓz - 1) q ↔ projZ p < projZ q := by
              rw [cellZ_eq, cellZ_eq]
              exact gridIdx_lt_iff_of_ne (by simpa only [cellZ_eq] using hℓz_ne)
            have hgt_z : cellZ i (ℓz - 1) q < cellZ i (ℓz - 1) p ↔ projZ q < projZ p := by
              rw [cellZ_eq, cellZ_eq]
              exact gridIdx_lt_iff_of_ne (by simpa only [cellZ_eq] using Ne.symm hℓz_ne)
            dsimp only
            by_cases hpos : 0 < ℓz
            · simp only [hpos, ↓reduceIte]
              by_cases hqp : projZ q < projZ p
              · simp only [hqp, ↓reduceIte]
                refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
                exact lOrderLT_of_sameCellAt_z_pos hpq_ne hex (hℓ_eq.symm ▸ hpos)
                  (hℓ_eq.symm ▸ hgt_z.mpr hqp)
              · simp only [hqp, ↓reduceIte]
                have hpq_lt : projZ p < projZ q := lt_of_le_of_ne (not_lt.mp hqp) heqZ
                refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
                exact lOrderLT_of_sameCellAt_z_pos (Ne.symm hpq_ne) hex' (hℓ_sym.symm ▸ hpos)
                  (hℓ_sym.symm ▸ hlt_z.mpr hpq_lt)
            · simp only [hpos, ↓reduceIte]
              by_cases hpq_lt : projZ p < projZ q
              · simp only [hpq_lt, ↓reduceIte]
                refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
                exact lOrderLT_of_sameCellAt_z_nonpos hpq_ne hex (hℓ_eq.symm ▸ hpos)
                  (hℓ_eq.symm ▸ hlt_z.mpr hpq_lt)
              · simp only [hpq_lt, ↓reduceIte]
                have hqp : projZ q < projZ p := lt_of_le_of_ne (not_lt.mp hpq_lt) (Ne.symm heqZ)
                refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
                exact lOrderLT_of_sameCellAt_z_nonpos (Ne.symm hpq_ne) hex' (hℓ_sym.symm ▸ hpos)
                  (hℓ_sym.symm ▸ hgt_z.mpr hqp)
          cases hx : xRes with
          | none =>
            rw [hx] at hscan
            simp only [↓reduceIte]
            have hsame_ℓz : sameCellAt d i j ℓz p q := by
              rw [sameCellAt_iff]
              refine ⟨hℓz_eq, funext fun t ↦ ?_⟩
              rw [cellX_apply, cellX_apply, hℓz_eq, hscan t t.isLt]
            exact hz_wins_proof hsame_ℓz
          | some pair =>
            rcases pair with ⟨Mx, ordx⟩
            rw [hx] at hscan
            obtain ⟨hord_cases, hallMx, kx, _, hkx_min, hkx_ne, hlt_iff, hgt_iff⟩ := hscan
            by_cases hMx_le : Mx ≤ shiftedXExp i ℓz (cellZ i ℓz p)
            · have hcond : decide (Mx ≤ (shiftedXExpOp i ℓz
                  (cellZOp i ℓz (projZ p)).val).val) = true := by
                rw [hMz]; exact decide_eq_true hMx_le
              simp only [hcond, ↓reduceIte]
              have hsame_ℓz : sameCellAt d i j ℓz p q := by
                rw [sameCellAt_iff]
                refine ⟨hℓz_eq, funext fun t ↦ ?_⟩
                rw [cellX_apply, cellX_apply, ← hℓz_eq]
                exact gridIdx_eq_of_le hMx_le (hallMx t t.isLt)
              exact hz_wins_proof hsame_ℓz
            · have hcond : decide (Mx ≤ (shiftedXExpOp i ℓz
                  (cellZOp i ℓz (projZ p)).val).val) = false := by
                rw [hMz]; exact decide_eq_false hMx_le
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hnot_ℓz : ¬ sameCellAt d i j ℓz p q := by
                intro hsame
                rw [sameCellAt_iff] at hsame
                have hxk := congrFun hsame.2 kx
                rw [cellX_apply, cellX_apply, ← hℓz_eq] at hxk
                exact hkx_ne (gridIdx_eq_of_le (by omega) hxk)
              have hℓ_gt : ℓz < leastCommonLevel d i j p q := by
                by_contra hle
                exact hnot_ℓz ((leastCommonLevel_spec hpq_ne hex ℓz).mpr (not_lt.mp hle))
              have hcellZ_prev : cellZ i (leastCommonLevel d i j p q - 1) p =
                  cellZ i (leastCommonLevel d i j p q - 1) q :=
                (hℓz_spec _).mpr (by omega)
              have hℓ_sym := leastCommonLevel_symm i j q p
              refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
              · exact lOrderLT_of_sameCellAt_x hpq_ne hex hcellZ_prev (Mx - 1) kx
                  (fun t ↦ by simpa [sub_add_cancel] using hallMx t t.isLt) hkx_min
                  ((gridIdx_lt_iff_of_ne hkx_ne).mpr (hlt_iff.mp h))
              · rcases hord_cases with h1 | h1 <;> rw [h1] at h <;> cases h
              · exact lOrderLT_of_sameCellAt_x (Ne.symm hpq_ne) hex'
                  (hℓ_sym.symm ▸ hcellZ_prev.symm) (Mx - 1) kx
                  (fun t ↦ by simpa [sub_add_cancel] using (hallMx t t.isLt).symm)
                  (fun t ht ↦ (hkx_min t ht).symm)
                  ((gridIdx_lt_iff_of_ne (Ne.symm hkx_ne)).mpr (hgt_iff.mp h))
      · simp only [hxRC_eq, ne_eq, not_false_eq_true, ↓reduceIte]
        exact ⟨fun h ↦ lOrderLT_of_rootClassX_lt hZ_eq (hxRC_spec.2.1.mp h),
          fun h ↦ False.elim h,
          fun h ↦ lOrderLT_of_rootClassX_lt hZ_eq.symm (hxRC_spec.2.2.mp h)⟩

/-- Specialized `O(d)` Real-RAM L-order comparator for the standard infinite hyperbolic quadtree
`Q^d_∞ = Q_{0, 0}` (`lem:lorder`, `main.tex:710-738`), using only floor, base-2 logarithm,
bitwise XOR, and standard arithmetic operations. -/
noncomputable def lOrderCompareStdOp (d : ℕ) (p q : HypSpace d) : RealRAM Ordering :=
  let tbl1 : Inv2PowTable (evenDim d + 1) :=
    (buildInv2PowTableOp (n := evenDim d + 1) (odd_evenDim_add_one d)).val
  lOrderCompareOp d ⟨0, by decide⟩ ⟨0, Nat.succ_pos _⟩ tbl1 p q

/-- **Lemma `lem:lorder` (`main.tex:710-738`) — Correctness**: `lOrderCompareStdOp` decides which of
two points `p, q ∈ HypSpace d` comes first in the L-order of `Q^d_∞`. -/
theorem lOrderCompareStdOp_eq_compare (d : ℕ) (p q : HypSpace d) :
    (lOrderCompareStdOp d p q).val =
      compare
        (LOrderedPoint.mk (i := ⟨0, by decide⟩) (j := ⟨0, Nat.succ_pos _⟩) p)
        (LOrderedPoint.mk (i := ⟨0, by decide⟩) (j := ⟨0, Nat.succ_pos _⟩) q) :=
  lOrderCompareOp_eq_compare d ⟨0, by decide⟩ ⟨0, Nat.succ_pos _⟩ _ p q

/-- **Lemma `lem:lorder` (`main.tex:710-738`) — Complexity**: `lOrderCompareStdOp` uses at most
`64 * d + 100` (`O(d)`) primitive floor, logarithm, bitwise logical, and standard arithmetic
operations. -/
theorem lOrderCompareStdOp_cost_le (d : ℕ) (p q : HypSpace d) :
    (lOrderCompareStdOp d p q).cost ≤ 64 * d + 100 :=
  lOrderCompareOp_cost_le d ⟨0, by decide⟩ ⟨0, Nat.succ_pos _⟩ _ p q

end RealRAMComparator

end Papers.arxiv_2305_01356
