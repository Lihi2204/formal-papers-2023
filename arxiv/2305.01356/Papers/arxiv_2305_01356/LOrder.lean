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

public import Papers.arxiv_2305_01356.RealRAM

import Mathlib.Order.Int.LeastGreatest

/-!
# Hyperbolic L-Order and Order-Convexity of Quadtree Cells

This module formalizes the depth-first hyperbolic quadtree traversal order (the **L-order**) for
the standard infinite hyperbolic quadtree `Q^d_∞` and for every 2-adic shifted infinite hyperbolic
quadtree `Q_{ij}` (`i : Fin 3`, `j : Fin (evenDim d + 1)`), equips `HypSpace d` with a
`LinearOrder` instance (`LOrderedPoint d i j`), and proves that every cell of `Q_{ij}` is an
order-convex interval (`shiftedCell_ordConnected`). The `O(d)` Real-RAM comparator proving
Lemma `lem:lorder` lives in `LOrderCompare`.

## Main definitions

* `projZ`, `projX`, `cellZ`, `cellX`, `sameCellAt`: projected coordinates and level-`ℓ` cell
  indices of a point in `Q_{ij}`.
* `rootClassZ`, `rootClassX`, `rootClassLT`: eventual root-class signatures at `ℓ → +∞`.
* `lOrderLT`, `LOrderedPoint`: strict DFS L-order on `HypSpace d` for each `Q_{ij}`, equipped
  with a `LinearOrder` instance on `LOrderedPoint d i j`.

## Main results

* `sameRootClass_iff_exists_sameCellAt`: root-class equality characterizes eventual cell sharing.
* `lOrderLT_irrefl`, `lOrderLT_trans`, `lOrderLT_trichotomous`: strict linear order axioms.
* `shiftedCell_ordConnected`: every cell of `Q_{ij}` is an order-convex interval in the L-order.
-/

public section

namespace Papers.arxiv_2305_01356

/-! ### Cell coordinates, root classes, and strict DFS L-order on `Q_{ij}` -/

section LOrderDefinition

variable {d : ℕ}

/-- Projected vertical coordinate `log₂ z` of a point in `HypSpace d`. -/
noncomputable def projZ (p : HypSpace d) : ℝ := Real.logb 2 p.height

/-- Scaled horizontal coordinate `2^{i/3} √(d - 1) x_k` of a point in `Q_{ij}`. -/
noncomputable def projX (d : ℕ) (i : Fin 3) (p : HypSpace d) (k : Fin (d - 1)) : ℝ :=
  (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k

/-- Vertical cell index of `p` at level `ℓ` in `Q_{ij}`. -/
noncomputable def cellZ (i : Fin 3) (ℓ : ℤ) (p : HypSpace d) : ℤ :=
  gridIdx 3 i.val ℓ (projZ p)

/-- Horizontal cell index vector of `p` at level `ℓ` in `Q_{ij}`. -/
noncomputable def cellX (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ : ℤ) (p : HypSpace d) :
    Fin (d - 1) → ℤ :=
  fun k ↦ gridIdx (evenDim d + 1) j.val (shiftedXExp i ℓ (cellZ i ℓ p)) (projX d i p k)

/-- Predicate stating that `p` and `q` lie in the same level-`ℓ` cell of `Q_{ij}`. -/
def sameCellAt (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ : ℤ) (p q : HypSpace d) : Prop :=
  cellZ i ℓ p = cellZ i ℓ q ∧ cellX d i j ℓ p = cellX d i j ℓ q

theorem mem_shiftedCell_iff_cellIndices (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ b : ℤ) (a : Fin (d - 1) → ℤ) (p : HypSpace d) :
    p ∈ (shiftedCell d i j ℓ b a).toSet ↔ cellZ i ℓ p = b ∧ cellX d i j ℓ p = a := by
  rw [mem_shiftedCell_iff hd i j ℓ b a p]
  constructor
  · rintro ⟨hb, ha⟩
    have hb' : cellZ i ℓ p = b := hb
    refine ⟨hb', funext fun k ↦ ?_⟩
    simpa only [cellX, gridIdx_eq_floor, projX, hb'] using ha k
  · rintro ⟨hb, ha⟩
    refine ⟨hb, fun k ↦ ?_⟩
    have := congrFun ha k
    simpa only [cellX, gridIdx_eq_floor, projX, hb] using this

theorem sameCellAt_iff_mem_shiftedCell (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ : ℤ) (p q : HypSpace d) :
    sameCellAt d i j ℓ p q ↔
      ∃ (b : ℤ) (a : Fin (d - 1) → ℤ),
        p ∈ (shiftedCell d i j ℓ b a).toSet ∧ q ∈ (shiftedCell d i j ℓ b a).toSet := by
  constructor
  · rintro ⟨hz, hx⟩
    exact ⟨cellZ i ℓ p, cellX d i j ℓ p,
      (mem_shiftedCell_iff_cellIndices hd i j ℓ _ _ p).mpr ⟨rfl, rfl⟩,
      (mem_shiftedCell_iff_cellIndices hd i j ℓ _ _ q).mpr ⟨hz.symm, hx.symm⟩⟩
  · rintro ⟨b, a, hp, hq⟩
    rw [mem_shiftedCell_iff_cellIndices hd] at hp hq
    exact ⟨hp.1.trans hq.1.symm, hp.2.trans hq.2.symm⟩

theorem proj_eq_iff (i : Fin 3) (p q : HypSpace d) :
    p = q ↔ projZ p = projZ q ∧ ∀ k : Fin (d - 1), projX d i p k = projX d i q k := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨hz, hx⟩
    have hheight : p.height = q.height := by
      have hp := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) p.height_pos
      have hq := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) q.height_pos
      simpa only [projZ] using hp.symm.trans ((congrArg ((2 : ℝ) ^ ·) hz).trans hq)
    apply HypSpace.ext _ hheight
    rw [HypSpace.coord_eq_iff]
    intro k
    have hd2 : 2 ≤ d := by have := k.isLt; omega
    have hfac : 0 < (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) := by
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr hd1)
    exact mul_left_cancel₀ hfac.ne' (hx k)

private theorem shiftedXExp_mono_step (i : Fin 3) (ℓ : ℤ) (p : HypSpace d) :
    shiftedXExp i ℓ (cellZ i ℓ p) ≤ shiftedXExp i (ℓ + 1) (cellZ i (ℓ + 1) p) := by
  by_cases hℓ : ℓ < 0
  · rw [shiftedXExp_of_neg i hℓ]
    have hstep : cellZ i (ℓ + 1) p = cellZ i ℓ p / 2 := by
      have hβ : dyadicShift 3 i.val (ℓ + 1) = dyadicShift 3 i.val ℓ := by
        by_cases h1 : ℓ + 1 = 0
        · rw [h1, dyadicShift_of_nonneg 3 i.val le_rfl, dyadicShift_of_neg 3 i.val hℓ]
          simp [shiftLift_zero_step]
        · rw [dyadicShift_of_neg 3 i.val (by omega), dyadicShift_of_neg 3 i.val hℓ]
      exact gridIdx_succ_of_shift_eq hβ (projZ p)
    by_cases h0 : ℓ + 1 = 0
    · have hstep' : cellZ i 0 p = cellZ i ℓ p / 2 := h0 ▸ hstep
      rw [h0, shiftedXExp_zero_level, hstep']
      have htoNat : (-ℓ).toNat = 1 := by omega
      rw [htoNat, pow_one]; omega
    · rw [shiftedXExp_of_neg i (by omega), hstep]
      have htoNat : (-ℓ).toNat = (-(ℓ + 1)).toNat + 1 := by omega
      rw [htoNat, pow_succ', show (2 : ℤ) * 2 ^ (-(ℓ + 1)).toNat =
          2 * (2 ^ (-(ℓ + 1)).toNat : ℤ) by ring,
        ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      omega
  · have hℓ0 : 0 ≤ ℓ := not_lt.mp hℓ
    set k := ℓ.toNat
    have htoNat1 : (ℓ + 1).toNat = k + 1 := by omega
    rw [shiftedXExp_of_nonneg i hℓ0, shiftedXExp_of_nonneg i (by omega), htoNat1]
    set a_k := shiftLift 3 i.val k
    set a_k1 := shiftLift 3 i.val (k + 1)
    have hstep_lift : a_k1 = a_k ∨ a_k1 = a_k + 2 ^ k := shiftLift_step 3 i.val k
    have h2l : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ k := by
      conv_lhs => rw [← Int.toNat_of_nonneg hℓ0]; rw [zpow_natCast]
    have h2l1 : (2 : ℝ) ^ (ℓ + 1) = 2 * (2 : ℝ) ^ ℓ := by rw [zpow_add_one₀ two_ne_zero]; ring
    rcases hstep_lift with h0 | h1
    · have hβ : dyadicShift 3 i.val (ℓ + 1) = dyadicShift 3 i.val ℓ := by
        rw [dyadicShift_of_nonneg 3 i.val (by omega), dyadicShift_of_nonneg 3 i.val hℓ0, htoNat1]
        simp only [a_k, a_k1] at h0; rw [h0]
      have hb : cellZ i (ℓ + 1) p = cellZ i ℓ p / 2 :=
        gridIdx_succ_of_shift_eq hβ (projZ p)
      rw [h0, hb, pow_succ]
      have hdm : cellZ i ℓ p ≤ 2 * (cellZ i ℓ p / 2) + 1 := by omega
      have hpow_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
      nlinarith
    · have hβ : dyadicShift 3 i.val (ℓ + 1) = dyadicShift 3 i.val ℓ + (2 : ℝ) ^ ℓ := by
        rw [dyadicShift_of_nonneg 3 i.val (by omega), dyadicShift_of_nonneg 3 i.val hℓ0, htoNat1,
          h2l]
        simp only [a_k, a_k1] at h1; rw [h1]; push_cast; ring
      have hb : cellZ i (ℓ + 1) p = (cellZ i ℓ p - 1) / 2 :=
        gridIdx_succ_of_shift_add hβ (projZ p)
      rw [h1, hb, pow_succ]
      have hdm : cellZ i ℓ p - 1 ≤ 2 * ((cellZ i ℓ p - 1) / 2) + 1 := by omega
      have hpow_pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
      push_cast; nlinarith

theorem sameCellAt_of_le (i : Fin 3) (j : Fin (evenDim d + 1)) {ℓ₁ ℓ₂ : ℤ} (hle : ℓ₁ ≤ ℓ₂)
    {p q : HypSpace d} (h : sameCellAt d i j ℓ₁ p q) :
    sameCellAt d i j ℓ₂ p q := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hℓ₂ : ℓ₂ = ℓ₁ + (k : ℤ) := by omega
  subst hℓ₂
  clear hle hk
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hadd : ℓ₁ + ((k + 1 : ℕ) : ℤ) = (ℓ₁ + (k : ℤ)) + 1 := by push_cast; ring
    rw [hadd]
    have hz1 : cellZ i (ℓ₁ + (k : ℤ) + 1) p = cellZ i (ℓ₁ + (k : ℤ) + 1) q :=
      gridIdx_eq_of_le (by omega) ih.1
    refine ⟨hz1, funext fun t ↦ ?_⟩
    have hM := shiftedXExp_mono_step i (ℓ₁ + (k : ℤ)) p
    have hx_t :
        gridIdx (evenDim d + 1) j.val (shiftedXExp i (ℓ₁ + (k : ℤ)) (cellZ i (ℓ₁ + (k : ℤ)) p))
          (projX d i p t) =
        gridIdx (evenDim d + 1) j.val (shiftedXExp i (ℓ₁ + (k : ℤ)) (cellZ i (ℓ₁ + (k : ℤ)) p))
          (projX d i q t) := by
      have := congrFun ih.2 t
      simpa only [cellX, ih.1] using this
    simpa only [cellX, hz1] using gridIdx_eq_of_le hM hx_t

private theorem exists_not_sameCellAt (i : Fin 3) (j : Fin (evenDim d + 1))
    {p q : HypSpace d} (hpq : p ≠ q) :
    ∃ ℓ : ℤ, ¬ sameCellAt d i j ℓ p q := by
  by_cases hz : projZ p = projZ q
  · have hx_ne : ∃ k : Fin (d - 1), projX d i p k ≠ projX d i q k := by
      by_contra hall; push Not at hall; exact hpq ((proj_eq_iff i p q).mpr ⟨hz, hall⟩)
    obtain ⟨k, hk⟩ := hx_ne
    obtain ⟨M0, hM0⟩ := exists_gridIdx_ne (n := evenDim d + 1) (r := j.val) hk
    set b0 : ℤ := cellZ i 0 p
    set ℓ : ℤ := min (-1) (M0 - b0)
    have hℓ_neg : ℓ < 0 := by omega
    have hdiv_eq : cellZ i ℓ p / (2 ^ (-ℓ).toNat : ℤ) = b0 :=
      gridIdx_neg_div_two_pow 3 i.val hℓ_neg (projZ p)
    have hM_le : shiftedXExp i ℓ (cellZ i ℓ p) ≤ M0 := by
      rw [shiftedXExp_of_neg i hℓ_neg, hdiv_eq]; omega
    refine ⟨ℓ, fun hsame ↦ ?_⟩
    have hx_eq := congrFun hsame.2 k
    simp only [cellX, ← hsame.1] at hx_eq
    exact hM0 (gridIdx_eq_of_le hM_le hx_eq)
  · obtain ⟨ℓ, hℓ⟩ := exists_gridIdx_ne (n := 3) (r := i.val) hz
    exact ⟨ℓ, fun hsame ↦ hℓ hsame.1⟩

/-- Vertical root-class signature of `p` in `Q_{ij}` (distinguishes `projZ < 0` from `projZ ≥ 0`
when `i = 0`, constant `false` otherwise). -/
noncomputable def rootClassZ (i : Fin 3) (p : HypSpace d) : Bool :=
  if i.val = 0 then decide (0 ≤ projZ p) else false

/-- Horizontal root-class signature of `p` in `Q_{ij}`: captures permanent horizontal boundaries
at `ℓ → +∞` when `i = 0` or `j = 0`, and is identically `0` when `i ≠ 0` and `j ≠ 0`. -/
noncomputable def rootClassX (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (p : HypSpace d) :
    Fin (d - 1) → ℤ :=
  if i.val = 0 ∧ projZ p < 0 then
    fun k ↦ gridIdx (evenDim d + 1) j.val (-1) (projX d i p k)
  else if j.val = 0 then
    fun k ↦ if projX d i p k < 0 then -1 else 0
  else
    fun _ ↦ 0

private theorem shiftLift_three_bounds {i : Fin 3} (hi : i.val ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k + 1 ≤ 3 * shiftLift 3 i.val k ∧ 3 * shiftLift 3 i.val k ≤ 2 * 2 ^ k + 2 := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hcong := shiftLift_congr hodd i.val k
  have hlt := shiftLift_lt 3 i.val k
  have hi_le : i.val ≤ 2 := by have := i.isLt; omega
  have hi_ge : 1 ≤ i.val := by omega
  have hi_lt : i.val < 2 ^ k := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hmod : (3 * shiftLift 3 i.val k) % 2 ^ k = i.val := by
    rw [hcong, Nat.mod_eq_of_lt hi_lt]
  set q := (3 * shiftLift 3 i.val k) / 2 ^ k
  have hdm : 3 * shiftLift 3 i.val k = 2 ^ k * q + i.val := by
    have hdiv := Nat.div_add_mod (3 * shiftLift 3 i.val k) (2 ^ k)
    rw [hmod] at hdiv
    exact hdiv.symm
  have hq_pos : 1 ≤ q := by
    cases hq : q with
    | zero => rw [hq, mul_zero, zero_add] at hdm; omega
    | succ _ => omega
  have hq_le : q ≤ 2 := by
    by_contra h3
    have h3' : 3 ≤ q := by omega
    have hpow_pos : 0 < 2 ^ k := by positivity
    nlinarith
  constructor <;> nlinarith

private theorem le_fold_max_int {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℤ)
    {x : ι} (hx : x ∈ s) : f x ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private theorem exists_gridIdx_eq_of_same_sign {n r : ℕ} (hn_odd : Odd n) (hr : r < n)
    {u v : ℝ} (hsame : r ≠ 0 ∨ (0 ≤ u ∧ 0 ≤ v) ∨ (u < 0 ∧ v < 0)) :
    ∃ M : ℤ, gridIdx n r M u = gridIdx n r M v := by
  by_cases huv : u = v
  · exact ⟨0, by rw [huv]⟩
  · rcases hsame with hr0 | hs
    · set tbl := (buildInv2PowTableOp hn_odd).val
      exact ⟨(sepScaleShiftedOp tbl r u v).val,
        (sepScaleShiftedOp_spec hn_odd tbl (Nat.pos_of_ne_zero hr0) hr huv _).mpr le_rfl⟩
    · by_cases hr0 : r = 0
      · subst hr0
        exact ⟨(sepScaleUnshiftedOp u v).val,
          (sepScaleUnshiftedOp_spec (n := n) huv hs _).mpr le_rfl⟩
      · set tbl := (buildInv2PowTableOp hn_odd).val
        exact ⟨(sepScaleShiftedOp tbl r u v).val,
          (sepScaleShiftedOp_spec hn_odd tbl (Nat.pos_of_ne_zero hr0) hr huv _).mpr le_rfl⟩

theorem sameRootClass_iff_exists_sameCellAt (i : Fin 3) (j : Fin (evenDim d + 1))
    (p q : HypSpace d) :
    (rootClassZ i p = rootClassZ i q ∧ rootClassX d i j p = rootClassX d i j q) ↔
      ∃ ℓ : ℤ, sameCellAt d i j ℓ p q := by
  have hn_odd : Odd (evenDim d + 1) := odd_evenDim_add_one d
  constructor
  · rintro ⟨hZ, hX⟩
    by_cases hi0 : i.val = 0
    · have hsignZ : 0 ≤ projZ p ↔ 0 ≤ projZ q := by simpa [rootClassZ, hi0] using hZ
      by_cases hneg : projZ p < 0
      · have hnegq : projZ q < 0 := not_le.mp (fun h ↦ not_le.mpr hneg (hsignZ.mpr h))
        obtain ⟨k, hk⟩ := exists_nat_gt (max (-projZ p) (-projZ q))
        have h2k : max (-projZ p) (-projZ q) < (2 : ℝ) ^ k :=
          hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
        have hcell : ∀ w : HypSpace d, projZ w < 0 → -projZ w < (2 : ℝ) ^ k →
            cellZ i (k : ℤ) w = -1 := by
          intro w hw1 hw2
          simp only [cellZ, hi0, gridIdx_zero_shift, zpow_natCast]
          rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [le_div_iff₀ h2k_pos, div_lt_iff₀ h2k_pos]
          exact ⟨by linarith, by linarith⟩
        have hcp := hcell p hneg (lt_of_le_of_lt (le_max_left _ _) h2k)
        have hcq := hcell q hnegq (lt_of_le_of_lt (le_max_right _ _) h2k)
        refine ⟨(k : ℤ), hcp.trans hcq.symm, ?_⟩
        ext t
        have hM : shiftedXExp i (k : ℤ) (-1) = -1 := by
          rw [shiftedXExp_of_nonneg i (Int.natCast_nonneg k), hi0, shiftLift_zero]; ring
        have hXt := congrFun hX t
        simp only [rootClassX, hi0, hneg, hnegq, and_self, ↓reduceIte] at hXt
        simp only [cellX, hcp, hcq, hM]
        exact hXt
      · have hposp : 0 ≤ projZ p := not_lt.mp hneg
        have hposq : 0 ≤ projZ q := hsignZ.mp hposp
        have hexM : ∀ t : Fin (d - 1), ∃ M : ℤ,
            gridIdx (evenDim d + 1) j.val M (projX d i p t) =
            gridIdx (evenDim d + 1) j.val M (projX d i q t) := by
          intro t
          apply exists_gridIdx_eq_of_same_sign hn_odd j.isLt
          by_cases hj0 : j.val = 0
          · right
            have hXt := congrFun hX t
            simp only [rootClassX, hi0, not_lt.mpr hposp, not_lt.mpr hposq, and_false,
              ↓reduceIte, hj0] at hXt
            by_cases hp : projX d i p t < 0
            · right; refine ⟨hp, ?_⟩
              by_contra hq; simp [hp, hq] at hXt
            · left; refine ⟨not_lt.mp hp, ?_⟩
              by_contra hq; simp [hp, not_le.mp hq] at hXt
          · exact Or.inl hj0
        choose Mf hMf using hexM
        set M0 : ℤ := Finset.univ.fold max 0 Mf
        have hM0_ge : ∀ t : Fin (d - 1), Mf t ≤ M0 := fun t ↦
          le_fold_max_int Finset.univ 0 Mf (Finset.mem_univ t)
        obtain ⟨k, hk⟩ := exists_nat_gt (max (max (projZ p) (projZ q)) ((M0 + 1 : ℤ) : ℝ))
        have h2k : max (max (projZ p) (projZ q)) ((M0 + 1 : ℤ) : ℝ) < (2 : ℝ) ^ k :=
          hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
        have hcell : ∀ w : HypSpace d, 0 ≤ projZ w → projZ w < (2 : ℝ) ^ k →
            cellZ i (k : ℤ) w = 0 := by
          intro w hw1 hw2
          simp only [cellZ, hi0, gridIdx_zero_shift, zpow_natCast]
          rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [le_div_iff₀ h2k_pos, div_lt_iff₀ h2k_pos]
          exact ⟨by linarith, by linarith⟩
        have hcp := hcell p hposp
          (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h2k)
        have hcq := hcell q hposq
          (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h2k)
        refine ⟨(k : ℤ), hcp.trans hcq.symm, ?_⟩
        ext t
        have hM_ge : Mf t ≤ shiftedXExp i (k : ℤ) 0 := by
          rw [shiftedXExp_of_nonneg i (Int.natCast_nonneg k), hi0, shiftLift_zero,
            Int.toNat_natCast]
          have h1 : ((M0 + 1 : ℤ) : ℝ) < ((2 ^ k : ℤ) : ℝ) := by
            have := le_max_right (max (projZ p) (projZ q)) ((M0 + 1 : ℤ) : ℝ)
            exact_mod_cast this.trans_lt h2k
          have h2 : M0 + 1 < (2 ^ k : ℤ) := by exact_mod_cast h1
          have := hM0_ge t
          omega
        simp only [cellX, hcp, hcq]
        exact gridIdx_eq_of_le hM_ge (hMf t)
    · have hexM : ∀ t : Fin (d - 1), ∃ M : ℤ,
          gridIdx (evenDim d + 1) j.val M (projX d i p t) =
          gridIdx (evenDim d + 1) j.val M (projX d i q t) := by
        intro t
        apply exists_gridIdx_eq_of_same_sign hn_odd j.isLt
        by_cases hj0 : j.val = 0
        · right
          have hXt := congrFun hX t
          simp only [rootClassX, hi0, false_and, ↓reduceIte, hj0] at hXt
          by_cases hp : projX d i p t < 0
          · right; refine ⟨hp, ?_⟩
            by_contra hq; simp [hp, hq] at hXt
          · left; refine ⟨not_lt.mp hp, ?_⟩
            by_contra hq; simp [hp, not_le.mp hq] at hXt
        · exact Or.inl hj0
      choose Mf hMf using hexM
      set M0 : ℤ := Finset.univ.fold max 0 Mf
      have hM0_ge : ∀ t : Fin (d - 1), Mf t ≤ M0 := fun t ↦
        le_fold_max_int Finset.univ 0 Mf (Finset.mem_univ t)
      obtain ⟨k0, hk0⟩ := exists_nat_gt (3 * max (max |projZ p| |projZ q|) ((M0 + 2 : ℤ) : ℝ) + 6)
      set k := k0 + 2
      have hk_pos : 2 ≤ k := by omega
      have h2k_gt : 3 * max (max |projZ p| |projZ q|) ((M0 + 2 : ℤ) : ℝ) + 6 < (2 : ℝ) ^ k := by
        have h1 : (k0 : ℝ) < (2 : ℝ) ^ k := by
          have : k0 < 2 ^ k := lt_trans (by omega : k0 < k) Nat.lt_two_pow_self
          exact_mod_cast this
        linarith
      obtain ⟨ha_lo, ha_hi⟩ := shiftLift_three_bounds hi0 hk_pos
      have hcell_neg1 : ∀ w : HypSpace d, |projZ w| ≤ max |projZ p| |projZ q| →
          cellZ i (k : ℤ) w = -1 := by
        intro w hw
        simp only [cellZ, gridIdx_of_nonneg 3 i.val (Int.natCast_nonneg k),
          Int.toNat_natCast, zpow_natCast]
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [le_div_iff₀ h2k_pos, div_lt_iff₀ h2k_pos]
        have ha_lo_r : (2 : ℝ) ^ k + 1 ≤ 3 * (shiftLift 3 i.val k : ℝ) := by exact_mod_cast ha_lo
        have ha_hi_r : 3 * (shiftLift 3 i.val k : ℝ) ≤ 2 * (2 : ℝ) ^ k + 2 := by
          exact_mod_cast ha_hi
        have hi_le : (i.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : i.val ≤ 2)
        have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
        have hbw : -max |projZ p| |projZ q| ≤ projZ w ∧ projZ w ≤ max |projZ p| |projZ q| :=
          abs_le.mp hw
        have hmax_le : max |projZ p| |projZ q| ≤
            max (max |projZ p| |projZ q|) ((M0 + 2 : ℤ) : ℝ) := le_max_left _ _
        constructor <;> linarith
      have hcp : cellZ i (k : ℤ) p = -1 := hcell_neg1 p (le_max_left _ _)
      have hcq : cellZ i (k : ℤ) q = -1 := hcell_neg1 q (le_max_right _ _)
      refine ⟨(k : ℤ), hcp.trans hcq.symm, ?_⟩
      ext t
      simp only [cellX, hcp, hcq]
      have hM_ge : Mf t ≤ shiftedXExp i (k : ℤ) (-1) := by
        rw [shiftedXExp_of_nonneg i (Int.natCast_nonneg k), Int.toNat_natCast]
        have h1 : 3 * ((M0 + 2 : ℤ) : ℝ) + 6 < (2 : ℝ) ^ k := by
          have := le_max_right (max |projZ p| |projZ q|) ((M0 + 2 : ℤ) : ℝ)
          linarith
        have h2 : 3 * (M0 + 2) + 6 < (2 ^ k : ℤ) := by exact_mod_cast h1
        have ha_lo_z : (2 ^ k : ℤ) + 1 ≤ 3 * (shiftLift 3 i.val k : ℤ) := by exact_mod_cast ha_lo
        have := hM0_ge t
        omega
      exact gridIdx_eq_of_le hM_ge (hMf t)
  · rintro ⟨ℓ, hsame⟩
    have hZ : rootClassZ i p = rootClassZ i q := by
      simp only [rootClassZ]
      split_ifs with hi0
      · have hz_eq : ⌊projZ p / (2 : ℝ) ^ ℓ⌋ = ⌊projZ q / (2 : ℝ) ^ ℓ⌋ := by
          simpa [cellZ, hi0, gridIdx_zero_shift] using hsame.1
        have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
        have hiff : 0 ≤ projZ p ↔ 0 ≤ projZ q := by
          have hp : 0 ≤ projZ p ↔ 0 ≤ ⌊projZ p / (2 : ℝ) ^ ℓ⌋ := by
            rw [Int.floor_nonneg, div_nonneg_iff]; simp [h2l.le, not_le.mpr h2l]
          have hq : 0 ≤ projZ q ↔ 0 ≤ ⌊projZ q / (2 : ℝ) ^ ℓ⌋ := by
            rw [Int.floor_nonneg, div_nonneg_iff]; simp [h2l.le, not_le.mpr h2l]
          rw [hp, hz_eq, ← hq]
        simp [hiff]
      · rfl
    refine ⟨hZ, ?_⟩
    by_cases hneg : i.val = 0 ∧ projZ p < 0
    · obtain ⟨hi0, hp_neg⟩ := hneg
      have hq_neg : projZ q < 0 := by
        have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by simpa [rootClassZ, hi0] using hZ
        have h1 : ¬ (0 ≤ projZ p) := not_le.mpr hp_neg
        simp only [h1, decide_false, Bool.false_eq, decide_eq_false_iff_not, not_le] at this
        exact this
      obtain ⟨k0, hk0⟩ := exists_nat_gt (max (-projZ p) (-projZ q))
      set k : ℕ := max k0 ℓ.toNat
      have hk_ge : ℓ ≤ (k : ℤ) := by omega
      have hsame' := sameCellAt_of_le i j hk_ge hsame
      have h2k : max (-projZ p) (-projZ q) < (2 : ℝ) ^ k := by
        calc max (-projZ p) (-projZ q) < (k0 : ℝ) := hk0
          _ ≤ (k : ℝ) := by exact_mod_cast le_max_left k0 ℓ.toNat
          _ < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have hcp : cellZ i (k : ℤ) p = -1 := by
        simp only [cellZ, hi0, gridIdx_zero_shift, zpow_natCast]
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [le_div_iff₀ h2k_pos, div_lt_iff₀ h2k_pos]
        exact ⟨by linarith [le_max_left (-projZ p) (-projZ q)], by linarith⟩
      have hM : shiftedXExp i (k : ℤ) (-1) = -1 := by
        rw [shiftedXExp_of_nonneg i (Int.natCast_nonneg k), hi0, shiftLift_zero]; ring
      ext t
      simp only [rootClassX, hi0, hp_neg, hq_neg, and_self, ↓reduceIte]
      have hx := congrFun hsame'.2 t
      simpa only [cellX, ← hsame'.1, hcp, hM] using hx
    · have hnotq : ¬ (i.val = 0 ∧ projZ q < 0) := by
        rintro ⟨hi0, hq_neg⟩
        apply hneg; refine ⟨hi0, ?_⟩
        have : decide (0 ≤ projZ p) = decide (0 ≤ projZ q) := by simpa [rootClassZ, hi0] using hZ
        have h1 : ¬ (0 ≤ projZ q) := not_le.mpr hq_neg
        simp only [h1, decide_false, Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_le] at this
        exact this
      ext t
      simp only [rootClassX, hneg, hnotq, ↓reduceIte]
      split_ifs with hj0
      · have hx := congrFun hsame.2 t
        set M := shiftedXExp i ℓ (cellZ i ℓ p)
        have hM_pos : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos (by norm_num) M
        have hfl : ⌊projX d i p t / (2 : ℝ) ^ M⌋ = ⌊projX d i q t / (2 : ℝ) ^ M⌋ := by
          simpa [cellX, hj0, gridIdx_zero_shift, hsame.1, M] using hx
        have hiff : projX d i p t < 0 ↔ projX d i q t < 0 := by
          have hp : projX d i p t < 0 ↔ ⌊projX d i p t / (2 : ℝ) ^ M⌋ < 0 := by
            rw [Int.floor_lt, Int.cast_zero, div_neg_iff]; simp [hM_pos, not_lt.mpr hM_pos.le]
          have hq : projX d i q t < 0 ↔ ⌊projX d i q t / (2 : ℝ) ^ M⌋ < 0 := by
            rw [Int.floor_lt, Int.cast_zero, div_neg_iff]; simp [hM_pos, not_lt.mpr hM_pos.le]
          rw [hp, hfl, ← hq]
        by_cases hp : projX d i p t < 0 <;> simp [hp, hiff.mp, mt hiff.mpr]
      · rfl

/-- Smallest level `ℓ : ℤ` at which `p` and `q` share a cell of `Q_{ij}`. -/
noncomputable def leastCommonLevel (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1))
    (p q : HypSpace d) : ℤ :=
  @dite _ ((∃ ℓ : ℤ, sameCellAt d i j ℓ p q) ∧ p ≠ q) (Classical.propDecidable _)
    (fun h ↦
      Classical.choose (Int.exists_least_of_bdd
        (P := fun ℓ : ℤ ↦ sameCellAt d i j ℓ p q)
        (by
          obtain ⟨ℓ0, hℓ0⟩ := exists_not_sameCellAt i j h.2
          exact ⟨ℓ0, fun ℓ hℓ ↦ by
            by_contra hlt; exact hℓ0 (sameCellAt_of_le i j (not_le.mp hlt).le hℓ)⟩)
        h.1))
    (fun _ ↦ 0)

theorem leastCommonLevel_spec {i : Fin 3} {j : Fin (evenDim d + 1)}
    {p q : HypSpace d} (hpq : p ≠ q) (hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q) (ℓ : ℤ) :
    sameCellAt d i j ℓ p q ↔ leastCommonLevel d i j p q ≤ ℓ := by
  have hcond : (∃ ℓ : ℤ, sameCellAt d i j ℓ p q) ∧ p ≠ q := ⟨hex, hpq⟩
  unfold leastCommonLevel
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hspec := Classical.choose_spec (Int.exists_least_of_bdd
    (P := fun ℓ : ℤ ↦ sameCellAt d i j ℓ p q)
    (by
      obtain ⟨ℓ0, hℓ0⟩ := exists_not_sameCellAt i j hcond.2
      exact ⟨ℓ0, fun ℓ hℓ ↦ by
        by_contra hlt; exact hℓ0 (sameCellAt_of_le i j (not_le.mp hlt).le hℓ)⟩)
    hcond.1)
  exact ⟨fun hℓ ↦ hspec.2 ℓ hℓ, fun hle ↦ sameCellAt_of_le i j hle hspec.1⟩

theorem leastCommonLevel_symm (i : Fin 3) (j : Fin (evenDim d + 1)) (p q : HypSpace d) :
    leastCommonLevel d i j p q = leastCommonLevel d i j q p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · by_cases hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q
    · have hex' : ∃ ℓ : ℤ, sameCellAt d i j ℓ q p := by
        obtain ⟨ℓ, hz, hx⟩ := hex; exact ⟨ℓ, hz.symm, hx.symm⟩
      apply le_antisymm
      · have h := (leastCommonLevel_spec (Ne.symm hpq) hex' _).mpr le_rfl
        exact (leastCommonLevel_spec hpq hex _).mp ⟨h.1.symm, h.2.symm⟩
      · have h := (leastCommonLevel_spec hpq hex _).mpr le_rfl
        exact (leastCommonLevel_spec (Ne.symm hpq) hex' _).mp ⟨h.1.symm, h.2.symm⟩
    · have hex' : ¬ ∃ ℓ : ℤ, sameCellAt d i j ℓ q p := by
        rintro ⟨ℓ, hz, hx⟩; exact hex ⟨ℓ, hz.symm, hx.symm⟩
      simp only [leastCommonLevel, hex, hex', false_and, ↓reduceDIte]

/-- Lexicographic strict order on `Fin m → ℤ`. -/
def lexIntLT {m : ℕ} (a b : Fin m → ℤ) : Prop :=
  ∃ k : Fin m, (∀ k' : Fin m, k' < k → a k' = b k') ∧ a k < b k

theorem lexIntLT_iff {m : ℕ} (a b : Fin m → ℤ) :
    lexIntLT a b ↔ ∃ k : Fin m, (∀ k' : Fin m, k' < k → a k' = b k') ∧ a k < b k := Iff.rfl

theorem lexIntLT_irrefl {m : ℕ} (a : Fin m → ℤ) : ¬ lexIntLT a a := by
  rintro ⟨_, _, hlt⟩; exact lt_irrefl _ hlt

private theorem lexIntLT_trans {m : ℕ} {a b c : Fin m → ℤ}
    (hab : lexIntLT a b) (hbc : lexIntLT b c) : lexIntLT a c := by
  obtain ⟨k₁, h1eq, h1lt⟩ := hab
  obtain ⟨k₂, h2eq, h2lt⟩ := hbc
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun k' hk' ↦ (h1eq k' hk').trans (h2eq k' (hk'.trans hlt)), (h2eq k₁ hlt) ▸ h1lt⟩
  · exact ⟨k₁, fun k' hk' ↦ (h1eq k' hk').trans (h2eq k' hk'), h1lt.trans h2lt⟩
  · exact ⟨k₂, fun k' hk' ↦ (h1eq k' (hk'.trans hgt)).trans (h2eq k' hk'),
      (h1eq k₂ hgt).symm ▸ h2lt⟩

private theorem lexIntLT_trichotomous {m : ℕ} (a b : Fin m → ℤ) :
    lexIntLT a b ∨ a = b ∨ lexIntLT b a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ k : Fin m, a k ≠ b k := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a k ≠ b k
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    set k := S.min' hS
    have hk_ne : a k ≠ b k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hk_min : ∀ k' : Fin m, k' < k → a k' = b k' := by
      intro k' hk'; by_contra hne
      exact not_le.mpr hk' (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hne⟩))
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hk_min, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun k' hk' ↦ (hk_min k' hk').symm, hgt⟩)

/-- 2-adic `(d - 1)`-dimensional Euclidean Z-order on vectors `x y : Fin m → ℝ`. -/
private def zOrderLT {m : ℕ} (n r : ℕ) (x y : Fin m → ℝ) : Prop :=
  ∃ (M : ℤ) (k : Fin m),
    (∀ t : Fin m, gridIdx n r (M + 1) (x t) = gridIdx n r (M + 1) (y t)) ∧
    (∀ t : Fin m, t < k → gridIdx n r M (x t) = gridIdx n r M (y t)) ∧
    gridIdx n r M (x k) < gridIdx n r M (y k)

private theorem zOrderLT_trans_and_scale {m : ℕ} {n r : ℕ} {x y z : Fin m → ℝ}
    {M₁ M₂ : ℤ} {k₁ k₂ : Fin m}
    (h1hi : ∀ t, gridIdx n r (M₁ + 1) (x t) = gridIdx n r (M₁ + 1) (y t))
    (h1eq : ∀ t < k₁, gridIdx n r M₁ (x t) = gridIdx n r M₁ (y t))
    (h1lt : gridIdx n r M₁ (x k₁) < gridIdx n r M₁ (y k₁))
    (h2hi : ∀ t, gridIdx n r (M₂ + 1) (y t) = gridIdx n r (M₂ + 1) (z t))
    (h2eq : ∀ t < k₂, gridIdx n r M₂ (y t) = gridIdx n r M₂ (z t))
    (h2lt : gridIdx n r M₂ (y k₂) < gridIdx n r M₂ (z k₂)) :
    ∃ k : Fin m,
      (∀ t, gridIdx n r (max M₁ M₂ + 1) (x t) = gridIdx n r (max M₁ M₂ + 1) (z t)) ∧
      (∀ t < k, gridIdx n r (max M₁ M₂) (x t) = gridIdx n r (max M₁ M₂) (z t)) ∧
      gridIdx n r (max M₁ M₂) (x k) < gridIdx n r (max M₁ M₂) (z k) := by
  rcases lt_trichotomy M₁ M₂ with hlt | rfl | hgt
  · rw [max_eq_right hlt.le]
    have hxyM₂ : ∀ t, gridIdx n r M₂ (x t) = gridIdx n r M₂ (y t) := fun t ↦
      gridIdx_eq_of_le (by omega) (h1hi t)
    refine ⟨k₂, fun t ↦ (gridIdx_eq_of_le (by omega) (h1hi t)).trans (h2hi t),
      fun t ht ↦ (hxyM₂ t).trans (h2eq t ht), (hxyM₂ k₂).symm ▸ h2lt⟩
  · rw [max_self]
    rcases lt_trichotomy k₁ k₂ with hkl | rfl | hkg
    · refine ⟨k₁, fun t ↦ (h1hi t).trans (h2hi t),
        fun t ht ↦ (h1eq t ht).trans (h2eq t (ht.trans hkl)), (h2eq k₁ hkl) ▸ h1lt⟩
    · refine ⟨k₁, fun t ↦ (h1hi t).trans (h2hi t),
        fun t ht ↦ (h1eq t ht).trans (h2eq t ht), h1lt.trans h2lt⟩
    · refine ⟨k₂, fun t ↦ (h1hi t).trans (h2hi t),
        fun t ht ↦ (h1eq t (ht.trans hkg)).trans (h2eq t ht), (h1eq k₂ hkg).symm ▸ h2lt⟩
  · rw [max_eq_left hgt.le]
    have hyzM₁ : ∀ t, gridIdx n r M₁ (y t) = gridIdx n r M₁ (z t) := fun t ↦
      gridIdx_eq_of_le (by omega) (h2hi t)
    refine ⟨k₁, fun t ↦ (h1hi t).trans (gridIdx_eq_of_le (by omega) (h2hi t)),
      fun t ht ↦ (h1eq t ht).trans (hyzM₁ t), (hyzM₁ k₁) ▸ h1lt⟩

private theorem zOrderLT_trichotomous {m : ℕ} {n r : ℕ} {x y : Fin m → ℝ}
    (hex : ∃ M : ℤ, ∀ t : Fin m, gridIdx n r M (x t) = gridIdx n r M (y t)) :
    zOrderLT n r x y ∨ x = y ∨ zOrderLT n r y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hdiff : ∃ k : Fin m, x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k0, hk0⟩ := hdiff
    obtain ⟨M_lo, hM_lo⟩ := exists_gridIdx_ne (n := n) (r := r) hk0
    obtain ⟨M1, hM1_eq, hM1_min⟩ := Int.exists_least_of_bdd
      (P := fun M : ℤ ↦ ∀ t : Fin m, gridIdx n r M (x t) = gridIdx n r M (y t))
      ⟨M_lo, fun M hM ↦ by
        by_contra hlt; exact hM_lo (gridIdx_eq_of_le (not_le.mp hlt).le (hM k0))⟩
      hex
    have hM1_prev : ¬ ∀ t : Fin m, gridIdx n r (M1 - 1) (x t) = gridIdx n r (M1 - 1) (y t) := by
      intro hall
      have hle := hM1_min (M1 - 1) hall
      omega
    push Not at hM1_prev
    let S : Finset (Fin m) := Finset.univ.filter fun t ↦
      gridIdx n r (M1 - 1) (x t) ≠ gridIdx n r (M1 - 1) (y t)
    have hS : S.Nonempty := by
      obtain ⟨t, ht⟩ := hM1_prev; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    set k := S.min' hS
    have hk_ne := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hk_min : ∀ t < k, gridIdx n r (M1 - 1) (x t) = gridIdx n r (M1 - 1) (y t) := by
      intro t ht; by_contra hne
      exact not_le.mpr ht (Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩))
    have hadd1 : (M1 - 1) + 1 = M1 := by ring
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨M1 - 1, k, hadd1.symm ▸ hM1_eq, hk_min, hlt⟩
    · exact Or.inr (Or.inr ⟨M1 - 1, k, fun t ↦ (hadd1.symm ▸ hM1_eq t).symm,
        fun t ht ↦ (hk_min t ht).symm, hgt⟩)

/-- Root-class strict linear order comparing `(rootClassZ, rootClassX)`. -/
def rootClassLT (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (p q : HypSpace d) : Prop :=
  (rootClassZ i p = false ∧ rootClassZ i q = true) ∨
  (rootClassZ i p = rootClassZ i q ∧ lexIntLT (rootClassX d i j p) (rootClassX d i j q))

private theorem rootClassLT_irrefl (i : Fin 3) (j : Fin (evenDim d + 1)) (p : HypSpace d) :
    ¬ rootClassLT d i j p p := by
  rintro (⟨h1, h2⟩ | ⟨_, hlex⟩)
  · rw [h1] at h2; cases h2
  · exact lexIntLT_irrefl _ hlex

private theorem rootClassLT_trans (i : Fin 3) (j : Fin (evenDim d + 1)) {p q r : HypSpace d}
    (hpq : rootClassLT d i j p q) (hqr : rootClassLT d i j q r) :
    rootClassLT d i j p r := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hpqZ, hpqX⟩
  · rcases hqr with ⟨hq', _⟩ | ⟨hqrZ, _⟩
    · rw [hq] at hq'; cases hq'
    · exact Or.inl ⟨hp, hqrZ ▸ hq⟩
  · rcases hqr with ⟨hq, hr⟩ | ⟨hqrZ, hqrX⟩
    · exact Or.inl ⟨hpqZ.trans hq, hr⟩
    · exact Or.inr ⟨hpqZ.trans hqrZ, lexIntLT_trans hpqX hqrX⟩

private theorem rootClassLT_trichotomous (i : Fin 3) (j : Fin (evenDim d + 1)) (p q : HypSpace d) :
    rootClassLT d i j p q ∨
    (rootClassZ i p = rootClassZ i q ∧ rootClassX d i j p = rootClassX d i j q) ∨
    rootClassLT d i j q p := by
  cases hp : rootClassZ i p <;> cases hq : rootClassZ i q
  · rcases lexIntLT_trichotomous (rootClassX d i j p) (rootClassX d i j q) with h | h | h
    · exact Or.inl (Or.inr ⟨hp.trans hq.symm, h⟩)
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hq.trans hp.symm, h⟩))
  · exact Or.inl (Or.inl ⟨hp, hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, hp⟩))
  · rcases lexIntLT_trichotomous (rootClassX d i j p) (rootClassX d i j q) with h | h | h
    · exact Or.inl (Or.inr ⟨hp.trans hq.symm, h⟩)
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hq.trans hp.symm, h⟩))

/-- The strict DFS **L-order** on `HypSpace d` induced by the infinite hyperbolic quadtree
`Q_{ij}` (`main.tex:705-708`). For `i = 0, j = 0`, this is the L-order of `Q^d_∞`. -/
def lOrderLT (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (p q : HypSpace d) : Prop :=
  rootClassLT d i j p q ∨
  (p ≠ q ∧ (∃ ℓ : ℤ, sameCellAt d i j ℓ p q) ∧
    let ℓ := leastCommonLevel d i j p q
    if cellZ i (ℓ - 1) p ≠ cellZ i (ℓ - 1) q then
      if 0 < ℓ then cellZ i (ℓ - 1) q < cellZ i (ℓ - 1) p
      else cellZ i (ℓ - 1) p < cellZ i (ℓ - 1) q
    else
      zOrderLT (evenDim d + 1) j.val (projX d i p) (projX d i q))

theorem lOrderLT_irrefl (i : Fin 3) (j : Fin (evenDim d + 1)) (p : HypSpace d) :
    ¬ lOrderLT d i j p p := by
  rintro (hrc | ⟨hne, _⟩)
  · exact rootClassLT_irrefl i j p hrc
  · exact hne rfl

theorem lOrderLT_trans (i : Fin 3) (j : Fin (evenDim d + 1)) {p q r : HypSpace d}
    (hpq : lOrderLT d i j p q) (hqr : lOrderLT d i j q r) :
    lOrderLT d i j p r := by
  rcases hpq with hrc1 | ⟨hpq_ne, hex1, h1⟩
  · rcases hqr with hrc2 | ⟨_, hex2, _⟩
    · exact Or.inl (rootClassLT_trans i j hrc1 hrc2)
    · have heqRC := (sameRootClass_iff_exists_sameCellAt i j q r).mpr hex2
      apply Or.inl
      rcases hrc1 with ⟨hp, hq⟩ | ⟨hpqZ, hpqX⟩
      · exact Or.inl ⟨hp, heqRC.1 ▸ hq⟩
      · exact Or.inr ⟨hpqZ.trans heqRC.1, heqRC.2 ▸ hpqX⟩
  · rcases hqr with hrc2 | ⟨hqr_ne, hex2, h2⟩
    · have heqRC := (sameRootClass_iff_exists_sameCellAt i j p q).mpr hex1
      apply Or.inl
      rcases hrc2 with ⟨hq, hr⟩ | ⟨hqrZ, hqrX⟩
      · exact Or.inl ⟨heqRC.1.trans hq, hr⟩
      · exact Or.inr ⟨heqRC.1.trans hqrZ, heqRC.2.symm ▸ hqrX⟩
    · right
      set ℓ₁ := leastCommonLevel d i j p q
      set ℓ₂ := leastCommonLevel d i j q r
      have hsame1 : sameCellAt d i j ℓ₁ p q := (leastCommonLevel_spec hpq_ne hex1 ℓ₁).mpr le_rfl
      have hsame2 : sameCellAt d i j ℓ₂ q r := (leastCommonLevel_spec hqr_ne hex2 ℓ₂).mpr le_rfl
      have hnot1 : ¬ sameCellAt d i j (ℓ₁ - 1) p q := fun h ↦ by
        have := (leastCommonLevel_spec hpq_ne hex1 (ℓ₁ - 1)).mp h; omega
      have hnot2 : ¬ sameCellAt d i j (ℓ₂ - 1) q r := fun h ↦ by
        have := (leastCommonLevel_spec hqr_ne hex2 (ℓ₂ - 1)).mp h; omega
      have hex_pr : ∃ ℓ : ℤ, sameCellAt d i j ℓ p r := by
        refine ⟨max ℓ₁ ℓ₂, ?_⟩
        have h1' := sameCellAt_of_le i j (le_max_left ℓ₁ ℓ₂) hsame1
        have h2' := sameCellAt_of_le i j (le_max_right ℓ₁ ℓ₂) hsame2
        exact ⟨h1'.1.trans h2'.1, h1'.2.trans h2'.2⟩
      rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heqℓ | hgt
      · have hpq_prev : sameCellAt d i j (ℓ₂ - 1) p q := sameCellAt_of_le i j (by omega) hsame1
        have hpr_not : ¬ sameCellAt d i j (ℓ₂ - 1) p r := fun h ↦
          hnot2 ⟨hpq_prev.1.symm.trans h.1, hpq_prev.2.symm.trans h.2⟩
        have hpr_ne : p ≠ r := fun heq ↦ hpr_not (heq ▸ ⟨rfl, rfl⟩)
        have hpr_same : sameCellAt d i j ℓ₂ p r := by
          have h1' := sameCellAt_of_le i j hlt.le hsame1
          exact ⟨h1'.1.trans hsame2.1, h1'.2.trans hsame2.2⟩
        have hℓ_pr : leastCommonLevel d i j p r = ℓ₂ := by
          apply le_antisymm
          · exact (leastCommonLevel_spec hpr_ne hex_pr ℓ₂).mp hpr_same
          · by_contra hlt'
            exact hpr_not ((leastCommonLevel_spec hpr_ne hex_pr (ℓ₂ - 1)).mpr (by omega))
        refine ⟨hpr_ne, hex_pr, ?_⟩
        dsimp only at h2 ⊢; rw [hℓ_pr]
        by_cases hz2 : cellZ i (ℓ₂ - 1) q ≠ cellZ i (ℓ₂ - 1) r
        · have hzpr : cellZ i (ℓ₂ - 1) p ≠ cellZ i (ℓ₂ - 1) r := by rwa [hpq_prev.1]
          simp only [eq_true hz2, ↓reduceIte] at h2
          simp only [eq_true hzpr, ↓reduceIte]; rwa [hpq_prev.1]
        · simp only [hz2, ↓reduceIte] at h2
          have hzpr : ¬ (cellZ i (ℓ₂ - 1) p ≠ cellZ i (ℓ₂ - 1) r) := by rwa [hpq_prev.1]
          simp only [hzpr, ↓reduceIte]
          obtain ⟨M₂, k₂, h2hi, h2eq, h2lt⟩ := h2
          set M' := shiftedXExp i (ℓ₂ - 1) (cellZ i (ℓ₂ - 1) q)
          have hM'_lt : M' ≤ M₂ := by
            by_contra hgtM
            have hx_eq : cellX d i j (ℓ₂ - 1) q = cellX d i j (ℓ₂ - 1) r := by
              ext t; simp only [cellX, ← not_ne_iff.mp hz2]
              exact gridIdx_eq_of_le (by omega) (h2hi t)
            exact hnot2 ⟨not_ne_iff.mp hz2, hx_eq⟩
          have hpq_x : ∀ t, gridIdx (evenDim d + 1) j.val M₂ (projX d i p t) =
              gridIdx (evenDim d + 1) j.val M₂ (projX d i q t) := by
            intro t; have hx := congrFun hpq_prev.2 t
            simp only [cellX, hpq_prev.1] at hx
            exact gridIdx_eq_of_le hM'_lt hx
          refine ⟨M₂, k₂, fun t ↦ (gridIdx_eq_of_le (by omega) (hpq_x t)).trans (h2hi t),
            fun t ht ↦ (hpq_x t).trans (h2eq t ht), (hpq_x k₂).symm ▸ h2lt⟩
      · have hsame2' : sameCellAt d i j ℓ₁ q r := heqℓ ▸ hsame2
        have hnot2' : ¬ sameCellAt d i j (ℓ₁ - 1) q r := heqℓ ▸ hnot2
        have hpr_same : sameCellAt d i j ℓ₁ p r :=
          ⟨hsame1.1.trans hsame2'.1, hsame1.2.trans hsame2'.2⟩
        dsimp only at h1 h2
        rw [← heqℓ] at h2
        by_cases hz1 : cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) q
        · simp only [eq_true hz1, ↓reduceIte] at h1
          by_cases hz2 : cellZ i (ℓ₁ - 1) q ≠ cellZ i (ℓ₁ - 1) r
          · exfalso
            simp only [eq_true hz2, ↓reduceIte] at h2
            obtain ⟨c0, _, hc0⟩ := gridIdx_step_eq 3 i.val (ℓ₁ - 1)
            have hadd : (ℓ₁ - 1) + 1 = ℓ₁ := by ring
            have hdp : (cellZ i (ℓ₁ - 1) p - c0) / 2 = cellZ i ℓ₁ p := by
              have := hc0 (projZ p); rw [hadd] at this; exact this.symm
            have hdq : (cellZ i (ℓ₁ - 1) q - c0) / 2 = cellZ i ℓ₁ p := by
              have := hc0 (projZ q); rw [hadd] at this; exact this.symm.trans hsame1.1.symm
            have hdr : (cellZ i (ℓ₁ - 1) r - c0) / 2 = cellZ i ℓ₁ p := by
              have := hc0 (projZ r); rw [hadd] at this
              exact this.symm.trans (hsame1.1.trans hsame2'.1).symm
            split_ifs at h1 h2 <;> omega
          · have hqr_z : cellZ i (ℓ₁ - 1) q = cellZ i (ℓ₁ - 1) r := not_ne_iff.mp hz2
            have hzpr : cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) r := hqr_z ▸ hz1
            have hpr_not : ¬ sameCellAt d i j (ℓ₁ - 1) p r := fun h ↦ hzpr h.1
            have hpr_ne : p ≠ r := fun heq ↦ hpr_not (heq ▸ ⟨rfl, rfl⟩)
            have hℓ_pr : leastCommonLevel d i j p r = ℓ₁ := by
              apply le_antisymm
              · exact (leastCommonLevel_spec hpr_ne hex_pr ℓ₁).mp hpr_same
              · by_contra hlt'
                exact hpr_not ((leastCommonLevel_spec hpr_ne hex_pr (ℓ₁ - 1)).mpr (by omega))
            refine ⟨hpr_ne, hex_pr, ?_⟩
            dsimp only; rw [hℓ_pr]; simp only [eq_true hzpr, ↓reduceIte]; rwa [← hqr_z]
        · have hpq_z : cellZ i (ℓ₁ - 1) p = cellZ i (ℓ₁ - 1) q := not_ne_iff.mp hz1
          simp only [hz1, ↓reduceIte] at h1
          by_cases hz2 : cellZ i (ℓ₁ - 1) q ≠ cellZ i (ℓ₁ - 1) r
          · simp only [eq_true hz2, ↓reduceIte] at h2
            have hzpr : cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) r := hpq_z.symm ▸ hz2
            have hpr_not : ¬ sameCellAt d i j (ℓ₁ - 1) p r := fun h ↦ hzpr h.1
            have hpr_ne : p ≠ r := fun heq ↦ hpr_not (heq ▸ ⟨rfl, rfl⟩)
            have hℓ_pr : leastCommonLevel d i j p r = ℓ₁ := by
              apply le_antisymm
              · exact (leastCommonLevel_spec hpr_ne hex_pr ℓ₁).mp hpr_same
              · by_contra hlt'
                exact hpr_not ((leastCommonLevel_spec hpr_ne hex_pr (ℓ₁ - 1)).mpr (by omega))
            refine ⟨hpr_ne, hex_pr, ?_⟩
            dsimp only; rw [hℓ_pr]; simp only [eq_true hzpr, ↓reduceIte]; rwa [hpq_z]
          · have hqr_z : cellZ i (ℓ₁ - 1) q = cellZ i (ℓ₁ - 1) r := not_ne_iff.mp hz2
            simp only [hz2, ↓reduceIte] at h2
            obtain ⟨M₁, k₁, h1hi, h1eq, h1lt⟩ := h1
            obtain ⟨M₂, k₂, h2hi, h2eq, h2lt⟩ := h2
            obtain ⟨k, hhi, heq, hlt_k⟩ :=
              zOrderLT_trans_and_scale h1hi h1eq h1lt h2hi h2eq h2lt
            set M' := shiftedXExp i (ℓ₁ - 1) (cellZ i (ℓ₁ - 1) p)
            have hM1_ge : M' ≤ M₁ := by
              by_contra hgtM
              have hx_eq : cellX d i j (ℓ₁ - 1) p = cellX d i j (ℓ₁ - 1) q := by
                ext t; simp only [cellX, ← hpq_z]
                exact gridIdx_eq_of_le (by omega) (h1hi t)
              exact hnot1 ⟨hpq_z, hx_eq⟩
            have hpr_not : ¬ sameCellAt d i j (ℓ₁ - 1) p r := by
              intro hsame_prev
              have hx := congrFun hsame_prev.2 k
              simp only [cellX, hpq_z.trans hqr_z] at hx
              have hM_ge : M' ≤ max M₁ M₂ := hM1_ge.trans (le_max_left M₁ M₂)
              have hEq := gridIdx_eq_of_le hM_ge (by simpa [M', hpq_z, hqr_z] using hx)
              exact lt_irrefl _ (hEq ▸ hlt_k)
            have hpr_ne : p ≠ r := fun heq ↦ hpr_not (heq ▸ ⟨rfl, rfl⟩)
            have hℓ_pr : leastCommonLevel d i j p r = ℓ₁ := by
              apply le_antisymm
              · exact (leastCommonLevel_spec hpr_ne hex_pr ℓ₁).mp hpr_same
              · by_contra hlt'
                exact hpr_not ((leastCommonLevel_spec hpr_ne hex_pr (ℓ₁ - 1)).mpr (by omega))
            refine ⟨hpr_ne, hex_pr, ?_⟩
            dsimp only; rw [hℓ_pr]
            have hzpr : ¬ (cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) r) :=
              not_not.mpr (hpq_z.trans hqr_z)
            simp only [hzpr, ↓reduceIte]
            exact ⟨max M₁ M₂, k, hhi, heq, hlt_k⟩
      · have hqr_prev : sameCellAt d i j (ℓ₁ - 1) q r := sameCellAt_of_le i j (by omega) hsame2
        have hpr_not : ¬ sameCellAt d i j (ℓ₁ - 1) p r := fun h ↦
          hnot1 ⟨h.1.trans hqr_prev.1.symm, h.2.trans hqr_prev.2.symm⟩
        have hpr_ne : p ≠ r := fun heq ↦ hpr_not (heq ▸ ⟨rfl, rfl⟩)
        have hpr_same : sameCellAt d i j ℓ₁ p r := by
          have h2' := sameCellAt_of_le i j hgt.le hsame2
          exact ⟨hsame1.1.trans h2'.1, hsame1.2.trans h2'.2⟩
        have hℓ_pr : leastCommonLevel d i j p r = ℓ₁ := by
          apply le_antisymm
          · exact (leastCommonLevel_spec hpr_ne hex_pr ℓ₁).mp hpr_same
          · by_contra hlt'
            exact hpr_not ((leastCommonLevel_spec hpr_ne hex_pr (ℓ₁ - 1)).mpr (by omega))
        refine ⟨hpr_ne, hex_pr, ?_⟩
        dsimp only at h1 ⊢; rw [hℓ_pr]
        by_cases hz1 : cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) q
        · have hzpr : cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) r := by rwa [← hqr_prev.1]
          simp only [eq_true hz1, ↓reduceIte] at h1
          simp only [eq_true hzpr, ↓reduceIte]; rwa [← hqr_prev.1]
        · simp only [hz1, ↓reduceIte] at h1
          have hzpr : ¬ (cellZ i (ℓ₁ - 1) p ≠ cellZ i (ℓ₁ - 1) r) := by rwa [← hqr_prev.1]
          simp only [hzpr, ↓reduceIte]
          obtain ⟨M₁, k₁, h1hi, h1eq, h1lt⟩ := h1
          set M' := shiftedXExp i (ℓ₁ - 1) (cellZ i (ℓ₁ - 1) p)
          have hM'_lt : M' ≤ M₁ := by
            by_contra hgtM
            have hx_eq : cellX d i j (ℓ₁ - 1) p = cellX d i j (ℓ₁ - 1) q := by
              ext t; simp only [cellX, ← not_ne_iff.mp hz1]
              exact gridIdx_eq_of_le (by omega) (h1hi t)
            exact hnot1 ⟨not_ne_iff.mp hz1, hx_eq⟩
          have hqr_x : ∀ t, gridIdx (evenDim d + 1) j.val M₁ (projX d i q t) =
              gridIdx (evenDim d + 1) j.val M₁ (projX d i r t) := by
            intro t; have hx := congrFun hqr_prev.2 t
            simp only [cellX, ← not_ne_iff.mp hz1] at hx
            exact gridIdx_eq_of_le hM'_lt
              (by simpa [M', not_ne_iff.mp hz1, hqr_prev.1] using hx)
          refine ⟨M₁, k₁, fun t ↦ (h1hi t).trans (gridIdx_eq_of_le (by omega) (hqr_x t)),
            fun t ht ↦ (h1eq t ht).trans (hqr_x t), (hqr_x k₁) ▸ h1lt⟩

theorem lOrderLT_trichotomous (i : Fin 3) (j : Fin (evenDim d + 1)) (p q : HypSpace d) :
    lOrderLT d i j p q ∨ p = q ∨ lOrderLT d i j q p := by
  rcases rootClassLT_trichotomous i j p q with hrc | heqRC | hrc
  · exact Or.inl (Or.inl hrc)
  · by_cases hpq : p = q
    · exact Or.inr (Or.inl hpq)
    · have hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q :=
        (sameRootClass_iff_exists_sameCellAt i j p q).mp heqRC
      have hex' : ∃ ℓ : ℤ, sameCellAt d i j ℓ q p := by
        obtain ⟨ℓ, hz, hx⟩ := hex; exact ⟨ℓ, hz.symm, hx.symm⟩
      set ℓ := leastCommonLevel d i j p q with hℓ_def
      have hℓ_sym : leastCommonLevel d i j q p = ℓ := leastCommonLevel_symm i j q p
      have hsame : sameCellAt d i j ℓ p q := (leastCommonLevel_spec hpq hex ℓ).mpr le_rfl
      have hnot : ¬ sameCellAt d i j (ℓ - 1) p q := fun h ↦ by
        have := (leastCommonLevel_spec hpq hex (ℓ - 1)).mp h; omega
      by_cases hz : cellZ i (ℓ - 1) p ≠ cellZ i (ℓ - 1) q
      · rcases lt_or_gt_of_ne hz with hlt | hgt
        · by_cases hpos : 0 < ℓ
          · right; right; right
            refine ⟨Ne.symm hpq, hex', ?_⟩
            dsimp only; rw [hℓ_sym]; simp [Ne.symm hz, hpos, hlt]
          · left; right
            refine ⟨hpq, hex, ?_⟩
            dsimp only; rw [← hℓ_def]; simp [hz, hpos, hlt]
        · by_cases hpos : 0 < ℓ
          · left; right
            refine ⟨hpq, hex, ?_⟩
            dsimp only; rw [← hℓ_def]; simp [hz, hpos, hgt]
          · right; right; right
            refine ⟨Ne.symm hpq, hex', ?_⟩
            dsimp only; rw [hℓ_sym]; simp [Ne.symm hz, hpos, hgt]
      · have hz_eq : cellZ i (ℓ - 1) p = cellZ i (ℓ - 1) q := not_ne_iff.mp hz
        have hexX : ∃ M : ℤ, ∀ t : Fin (d - 1),
            gridIdx (evenDim d + 1) j.val M (projX d i p t) =
            gridIdx (evenDim d + 1) j.val M (projX d i q t) := by
          refine ⟨shiftedXExp i ℓ (cellZ i ℓ p), fun t ↦ ?_⟩
          have := congrFun hsame.2 t
          simpa only [cellX, hsame.1] using this
        rcases zOrderLT_trichotomous hexX with hlt | heqX | hgt
        · left; right; refine ⟨hpq, hex, ?_⟩
          dsimp only; rw [← hℓ_def]; simp [hz, hlt]
        · exfalso; apply hnot
          refine ⟨hz_eq, funext fun t ↦ ?_⟩
          simp only [cellX, hz_eq, congrFun heqX t]
        · right; right; right; refine ⟨Ne.symm hpq, hex', ?_⟩
          dsimp only; rw [hℓ_sym]; simp [hz_eq, hgt]
  · exact Or.inr (Or.inr (Or.inl hrc))

/-- Wrapper equipping `HypSpace d` with the strict linear L-order of `Q_{ij}`. -/
@[ext]
structure LOrderedPoint (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) where
  /-- Underlying point of `HypSpace d`. -/
  point : HypSpace d

noncomputable instance (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) :
    LinearOrder (LOrderedPoint d i j) where
  le a b := lOrderLT d i j a.point b.point ∨ a.point = b.point
  lt a b := lOrderLT d i j a.point b.point
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | h1
    · rcases hbc with h2 | h2
      · exact Or.inl (lOrderLT_trans i j h1 h2)
      · exact Or.inl (h2 ▸ h1)
    · rcases hbc with h2 | h2
      · exact Or.inl (h1.symm ▸ h2)
      · exact Or.inr (h1.trans h2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hlt
      refine ⟨Or.inl hlt, ?_⟩
      rintro (hgt | heq)
      · exact lOrderLT_irrefl i j a.point (lOrderLT_trans i j hlt hgt)
      · exact lOrderLT_irrefl i j a.point (heq ▸ hlt)
    · rintro ⟨hlt | heq, hnot⟩
      · exact hlt
      · exact absurd (Or.inr heq.symm) hnot
  le_antisymm a b hab hba := by
    rcases hab with h1 | h1
    · rcases hba with h2 | h2
      · exact absurd (lOrderLT_trans i j h1 h2) (lOrderLT_irrefl i j a.point)
      · exact LOrderedPoint.ext h2.symm
    · exact LOrderedPoint.ext h1
  le_total a b := by
    rcases lOrderLT_trichotomous i j a.point b.point with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

theorem LOrderedPoint.lt_iff {i : Fin 3} {j : Fin (evenDim d + 1)}
    (a b : LOrderedPoint d i j) : a < b ↔ lOrderLT d i j a.point b.point := Iff.rfl

theorem LOrderedPoint.le_iff {i : Fin 3} {j : Fin (evenDim d + 1)}
    (a b : LOrderedPoint d i j) : a ≤ b ↔ lOrderLT d i j a.point b.point ∨ a.point = b.point :=
  Iff.rfl

/-- **Order-convexity of quadtree cells**: Every cell `C = shiftedCell d i j ℓ₀ b a` of `Q_{ij}` is
an interval in the L-order `LOrderedPoint d i j`: if `p, r ∈ C` and `p ≤ q ≤ r` in L-order, then
`q ∈ C`. -/
theorem shiftedCell_ordConnected (hd : 2 ≤ d) (i : Fin 3) (j : Fin (evenDim d + 1))
    (ℓ₀ b : ℤ) (a : Fin (d - 1) → ℤ) :
    Set.OrdConnected { x : LOrderedPoint d i j | x.point ∈ (shiftedCell d i j ℓ₀ b a).toSet } := by
  refine ⟨fun p hp r hr q hq ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp hr ⊢
  rcases eq_or_lt_of_le hq.1 with rfl | hpq_lt
  · exact hp
  rcases eq_or_lt_of_le hq.2 with rfl | hqr_lt
  · exact hr
  rw [LOrderedPoint.lt_iff] at hpq_lt hqr_lt
  have hpr_same : sameCellAt d i j ℓ₀ p.point r.point :=
    (sameCellAt_iff_mem_shiftedCell hd i j ℓ₀ p.point r.point).mpr ⟨b, a, hp, hr⟩
  have hpr_rc : rootClassZ i p.point = rootClassZ i r.point ∧
      rootClassX d i j p.point = rootClassX d i j r.point :=
    (sameRootClass_iff_exists_sameCellAt i j p.point r.point).mpr ⟨ℓ₀, hpr_same⟩
  have hpq_not_rc : ¬ rootClassLT d i j p.point q.point := by
    intro hrc1
    rcases hqr_lt with hrc2 | ⟨_, hex2, _⟩
    · have hrc := rootClassLT_trans i j hrc1 hrc2
      rcases hrc with ⟨h1, h2⟩ | ⟨_, hlex⟩
      · rw [hpr_rc.1] at h1; rw [h1] at h2; cases h2
      · rw [hpr_rc.2] at hlex; exact lexIntLT_irrefl _ hlex
    · have hqr_rc := (sameRootClass_iff_exists_sameCellAt i j q.point r.point).mpr hex2
      rcases hrc1 with ⟨h1, h2⟩ | ⟨_, hlex⟩
      · rw [hpr_rc.1, ← hqr_rc.1] at h1; rw [h1] at h2; cases h2
      · rw [hpr_rc.2, ← hqr_rc.2] at hlex; exact lexIntLT_irrefl _ hlex
  have hqr_not_rc : ¬ rootClassLT d i j q.point r.point := by
    intro hrc2
    rcases hpq_lt with hrc1 | ⟨_, hex1, _⟩
    · exact hpq_not_rc hrc1
    · have hpq_rc := (sameRootClass_iff_exists_sameCellAt i j p.point q.point).mpr hex1
      rcases hrc2 with ⟨h1, h2⟩ | ⟨_, hlex⟩
      · rw [← hpq_rc.1, hpr_rc.1] at h1; rw [h1] at h2; cases h2
      · rw [← hpq_rc.2, hpr_rc.2] at hlex; exact lexIntLT_irrefl _ hlex
  obtain ⟨hpq_ne, hex1, h1⟩ := hpq_lt.resolve_left hpq_not_rc
  obtain ⟨hqr_ne, hex2, h2⟩ := hqr_lt.resolve_left hqr_not_rc
  by_contra hq_not
  have hpq_not0 : ¬ sameCellAt d i j ℓ₀ p.point q.point := by
    intro hsame
    rw [mem_shiftedCell_iff_cellIndices hd] at hp hq_not
    exact hq_not ⟨hsame.1.symm.trans hp.1, hsame.2.symm.trans hp.2⟩
  set ℓ := leastCommonLevel d i j p.point q.point
  have hℓ_gt : ℓ₀ < ℓ := by
    by_contra hle
    exact hpq_not0 ((leastCommonLevel_spec hpq_ne hex1 ℓ₀).mpr (not_lt.mp hle))
  have hpr_prev : sameCellAt d i j (ℓ - 1) p.point r.point :=
    sameCellAt_of_le i j (by omega) hpr_same
  have hpr_ℓ : sameCellAt d i j ℓ p.point r.point :=
    sameCellAt_of_le i j hℓ_gt.le hpr_same
  have hpq_ℓ : sameCellAt d i j ℓ p.point q.point :=
    (leastCommonLevel_spec hpq_ne hex1 ℓ).mpr le_rfl
  have hpq_prev_not : ¬ sameCellAt d i j (ℓ - 1) p.point q.point := fun h ↦ by
    have := (leastCommonLevel_spec hpq_ne hex1 (ℓ - 1)).mp h; omega
  have hqr_ℓ : sameCellAt d i j ℓ q.point r.point :=
    ⟨hpq_ℓ.1.symm.trans hpr_ℓ.1, hpq_ℓ.2.symm.trans hpr_ℓ.2⟩
  have hqr_prev_not : ¬ sameCellAt d i j (ℓ - 1) q.point r.point := fun h ↦
    hpq_prev_not ⟨hpr_prev.1.trans h.1.symm, hpr_prev.2.trans h.2.symm⟩
  have hℓ_qr : leastCommonLevel d i j q.point r.point = ℓ := by
    apply le_antisymm
    · exact (leastCommonLevel_spec hqr_ne hex2 ℓ).mp hqr_ℓ
    · by_contra hlt'
      exact hqr_prev_not ((leastCommonLevel_spec hqr_ne hex2 (ℓ - 1)).mpr (by omega))
  dsimp only at h1 h2
  rw [hℓ_qr] at h2
  by_cases hz : cellZ i (ℓ - 1) p.point ≠ cellZ i (ℓ - 1) q.point
  · have hz2 : cellZ i (ℓ - 1) q.point ≠ cellZ i (ℓ - 1) r.point := by
      rw [← hpr_prev.1]; exact Ne.symm hz
    simp only [eq_true hz, ↓reduceIte] at h1
    simp only [eq_true hz2, ↓reduceIte] at h2
    rw [← hpr_prev.1] at h2
    split_ifs at h1 h2 <;> omega
  · have hz2 : ¬ (cellZ i (ℓ - 1) q.point ≠ cellZ i (ℓ - 1) r.point) := by
      rw [← hpr_prev.1]; exact not_not.mpr (not_ne_iff.mp hz).symm
    simp only [hz, ↓reduceIte] at h1
    simp only [hz2, ↓reduceIte] at h2
    obtain ⟨M₁, k₁, h1hi, h1eq, h1lt⟩ := h1
    obtain ⟨M₂, k₂, h2hi, h2eq, h2lt⟩ := h2
    obtain ⟨k, _, _, hlt_k⟩ := zOrderLT_trans_and_scale h1hi h1eq h1lt h2hi h2eq h2lt
    set M' := shiftedXExp i (ℓ - 1) (cellZ i (ℓ - 1) p.point)
    have hM1_ge : M' ≤ M₁ := by
      by_contra hgtM
      have hx_eq : cellX d i j (ℓ - 1) p.point = cellX d i j (ℓ - 1) q.point := by
        ext t; simp only [cellX, ← not_ne_iff.mp hz]
        exact gridIdx_eq_of_le (by omega) (h1hi t)
      exact hpq_prev_not ⟨not_ne_iff.mp hz, hx_eq⟩
    have hM_ge : M' ≤ max M₁ M₂ := hM1_ge.trans (le_max_left M₁ M₂)
    have hpr_x := congrFun hpr_prev.2 k
    simp only [cellX, hpr_prev.1] at hpr_x
    have hEq := gridIdx_eq_of_le hM_ge (by simpa [M', hpr_prev.1] using hpr_x)
    exact lt_irrefl _ (hEq ▸ hlt_k)


/-! ### Semantic API lemmas for downstream comparator verification -/

theorem projZ_eq (p : HypSpace d) : projZ p = Real.logb 2 p.height := by rfl

theorem projX_eq (d : ℕ) (i : Fin 3) (p : HypSpace d) (k : Fin (d - 1)) :
    projX d i p k = (2 : ℝ) ^ ((i.val : ℝ) / 3) * √((d : ℝ) - 1) * p.coord k := by rfl

theorem cellZ_eq (i : Fin 3) (ℓ : ℤ) (p : HypSpace d) :
    cellZ i ℓ p = gridIdx 3 i.val ℓ (projZ p) := by rfl

theorem cellX_apply (d : ℕ) (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ : ℤ) (p : HypSpace d)
    (k : Fin (d - 1)) :
    cellX d i j ℓ p k =
      gridIdx (evenDim d + 1) j.val (shiftedXExp i ℓ (cellZ i ℓ p)) (projX d i p k) := by rfl

theorem sameCellAt_iff (i : Fin 3) (j : Fin (evenDim d + 1)) (ℓ : ℤ) (p q : HypSpace d) :
    sameCellAt d i j ℓ p q ↔ cellZ i ℓ p = cellZ i ℓ q ∧ cellX d i j ℓ p = cellX d i j ℓ q := by
  rfl

theorem rootClassZ_of_zero {i : Fin 3} (hi : i.val = 0) (p : HypSpace d) :
    rootClassZ i p = decide (0 ≤ projZ p) := by
  simp [rootClassZ, hi]

theorem rootClassZ_of_ne_zero {i : Fin 3} (hi : i.val ≠ 0) (p : HypSpace d) :
    rootClassZ i p = false := by
  simp [rootClassZ, hi]

theorem rootClassX_of_neg_zero {i : Fin 3} (j : Fin (evenDim d + 1)) {p : HypSpace d}
    (h : i.val = 0 ∧ projZ p < 0) (k : Fin (d - 1)) :
    rootClassX d i j p k = gridIdx (evenDim d + 1) j.val (-1) (projX d i p k) := by
  simp [rootClassX, h]

theorem rootClassX_of_j_zero {i : Fin 3} {j : Fin (evenDim d + 1)} {p : HypSpace d}
    (hnot : ¬ (i.val = 0 ∧ projZ p < 0)) (hj : j.val = 0) (k : Fin (d - 1)) :
    rootClassX d i j p k = if projX d i p k < 0 then -1 else 0 := by
  simp only [rootClassX, hnot, hj, ↓reduceIte]

theorem rootClassX_of_ne_zero {i : Fin 3} {j : Fin (evenDim d + 1)} {p : HypSpace d}
    (hnot : ¬ (i.val = 0 ∧ projZ p < 0)) (hj : j.val ≠ 0) (k : Fin (d - 1)) :
    rootClassX d i j p k = 0 := by
  simp only [rootClassX, hnot, hj, ↓reduceIte]

theorem lOrderLT_of_rootClassZ_lt {i : Fin 3} {j : Fin (evenDim d + 1)} {p q : HypSpace d}
    (hp : rootClassZ i p = false) (hq : rootClassZ i q = true) :
    lOrderLT d i j p q :=
  Or.inl (Or.inl ⟨hp, hq⟩)

theorem lOrderLT_of_rootClassX_lt {i : Fin 3} {j : Fin (evenDim d + 1)} {p q : HypSpace d}
    (hZ : rootClassZ i p = rootClassZ i q)
    (hX : lexIntLT (rootClassX d i j p) (rootClassX d i j q)) :
    lOrderLT d i j p q :=
  Or.inl (Or.inr ⟨hZ, hX⟩)

theorem lOrderLT_of_sameCellAt_z_pos {i : Fin 3} {j : Fin (evenDim d + 1)} {p q : HypSpace d}
    (hpq : p ≠ q) (hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q)
    (hpos : 0 < leastCommonLevel d i j p q)
    (hlt : cellZ i (leastCommonLevel d i j p q - 1) q <
      cellZ i (leastCommonLevel d i j p q - 1) p) :
    lOrderLT d i j p q := by
  right; refine ⟨hpq, hex, ?_⟩
  dsimp only
  simp [ne_of_gt hlt, hpos, hlt]

theorem lOrderLT_of_sameCellAt_z_nonpos {i : Fin 3} {j : Fin (evenDim d + 1)} {p q : HypSpace d}
    (hpq : p ≠ q) (hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q)
    (hnonpos : ¬ 0 < leastCommonLevel d i j p q)
    (hlt : cellZ i (leastCommonLevel d i j p q - 1) p <
      cellZ i (leastCommonLevel d i j p q - 1) q) :
    lOrderLT d i j p q := by
  right; refine ⟨hpq, hex, ?_⟩
  dsimp only
  simp [ne_of_lt hlt, hnonpos, hlt]

theorem lOrderLT_of_sameCellAt_x {i : Fin 3} {j : Fin (evenDim d + 1)} {p q : HypSpace d}
    (hpq : p ≠ q) (hex : ∃ ℓ : ℤ, sameCellAt d i j ℓ p q)
    (hz : cellZ i (leastCommonLevel d i j p q - 1) p =
      cellZ i (leastCommonLevel d i j p q - 1) q)
    (M : ℤ) (kx : Fin (d - 1))
    (hall : ∀ t : Fin (d - 1),
      gridIdx (evenDim d + 1) j.val (M + 1) (projX d i p t) =
      gridIdx (evenDim d + 1) j.val (M + 1) (projX d i q t))
    (hmin : ∀ t : Fin (d - 1), t < kx →
      gridIdx (evenDim d + 1) j.val M (projX d i p t) =
      gridIdx (evenDim d + 1) j.val M (projX d i q t))
    (hlt : gridIdx (evenDim d + 1) j.val M (projX d i p kx) <
      gridIdx (evenDim d + 1) j.val M (projX d i q kx)) :
    lOrderLT d i j p q := by
  right; refine ⟨hpq, hex, ?_⟩
  dsimp only
  simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ⟨M, kx, hall, hmin, hlt⟩

end LOrderDefinition

end Papers.arxiv_2305_01356
