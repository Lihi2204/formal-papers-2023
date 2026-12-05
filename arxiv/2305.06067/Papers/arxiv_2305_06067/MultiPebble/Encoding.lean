module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adri Bhattacharya, Barun Gorain, Partha
   Sarathi Mandal, "Pebble guided Treasure Hunt in Plane", arXiv:2305.06067,
   https://arxiv.org/abs/2305.06067. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06067.MultiPebble.Geometry

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 1 Bit-Encoding and Termination Decoding (Lemmas 4 and 5)

Formalizes Lemma 4 (`NotBoxbit-cost`, `main.tex:732-758`) and Lemma 5 (`NotBox-binary`,
`main.tex:761-768`) of Adri Bhattacharya, Barun Gorain, and Partha Sarathi Mandal,
*Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`).

## Main definitions

- `OutsideEncodingStrip`: geometric separation condition satisfied by both the treasure `T ∉ B`
  and the sector pebble `p_T`, guaranteeing zero interference with the encoding strip.

## Main results

- `notBox_bit_iteration`: **Lemma 4 (`NotBoxbit-cost`, `main.tex:732-758`)**: each bit-decoding
  iteration `j ∈ {1, …, |μ|}` decodes the `j`-th bit of `μ`, returns to `P`, and incurs added
  cost at most `4 * j + 6` (which is `O(j)`).
- `notBox_binary_decode`: **Lemma 5 (`NotBox-binary`, `main.tex:761-768`)**: for any `k ≥ 9` and
  `T ∉ unitBox P`, starting from `initState P T`, `multiPebbleAlg` reaches `P` in phase
  `.sectorRay μ` (having recovered the exact binary string `μ`) with total cost at most `2 * k^2`.
-/

public section

namespace Papers.arxiv_2305_06067

/-- Geometric condition guaranteeing a point `q` relative to `P` cannot lie on any open or closed
segment of the encoding strip `{p | 0 ≤ s * x ∧ 0 ≤ s * y ≤ 1}` (where `s = sideSign negSide`). -/
def OutsideEncodingStrip (P : Plane) (negSide : Bool) (q : Plane) : Prop :=
  sideSign negSide * pointX (q - P) < 0 ∨
    sideSign negSide * pointY (q - P) < 0 ∨
    1 < sideSign negSide * pointY (q - P)

theorem outsideEncodingStrip_of_notMem_unitBox {k : ℕ} (hk : 9 ≤ k) {P T : Plane}
    (hB : T ∉ unitBox P) :
    let negSide := decide (0 ≤ pointX (T - P))
    OutsideEncodingStrip P negSide T ∧ OutsideEncodingStrip P negSide (targetFoot k P T) := by
  dsimp only
  set v := T - P
  have hnotB : 1 < |pointX v| ∨ 1 < |pointY v| := by
    by_contra h
    push Not at h
    exact hB (mem_unitBox.mpr h)
  obtain ⟨hinner, _, hxR, hxL⟩ := targetFoot_geometry hk hB
  have hfoot_norm : 1 < ‖targetFoot k P T - P‖ := by
    rw [targetFoot_eq, perpFoot_sub, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact hinner
  by_cases hx : 0 ≤ pointX v
  · have hns : decide (0 ≤ pointX v) = true := by simp [hx]
    rw [hns]
    constructor
    · unfold OutsideEncodingStrip
      simp only [sideSign_true, neg_one_mul]
      rcases eq_or_lt_of_le hx with hx0 | hxpos
      · have habsy : 1 < |pointY v| := hnotB.resolve_left (by simp [← hx0])
        rcases lt_or_ge (pointY v) 0 with hyneg | hynn
        · rw [abs_of_neg hyneg] at habsy
          exact Or.inr (Or.inr (by linarith))
        · rw [abs_of_nonneg hynn] at habsy
          exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
    · unfold OutsideEncodingStrip
      simp only [sideSign_true, neg_one_mul]
      have hfx : 0 ≤ pointX (targetFoot k P T - P) := hxR hx
      rcases eq_or_lt_of_le hfx with hfx0 | hfxpos
      · have hyabs : 1 < |pointY (targetFoot k P T - P)| := by
          rw [norm_eq_sqrt, ← hfx0] at hfoot_norm
          simpa [Real.sqrt_sq_eq_abs] using hfoot_norm
        rcases lt_or_ge (pointY (targetFoot k P T - P)) 0 with hyneg | hynn
        · rw [abs_of_neg hyneg] at hyabs
          exact Or.inr (Or.inr (by linarith))
        · rw [abs_of_nonneg hynn] at hyabs
          exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
  · push Not at hx
    have hns : decide (0 ≤ pointX v) = false := by simp [not_le.mpr hx]
    rw [hns]
    constructor
    · unfold OutsideEncodingStrip
      simp only [sideSign_false, one_mul]
      exact Or.inl hx
    · unfold OutsideEncodingStrip
      simp only [sideSign_false, one_mul]
      have hfx : pointX (targetFoot k P T - P) ≤ 0 := hxL hx
      rcases eq_or_lt_of_le hfx with hfx0 | hfxneg
      · have hyabs : 1 < |pointY (targetFoot k P T - P)| := by
          rw [norm_eq_sqrt, hfx0] at hfoot_norm
          simpa [Real.sqrt_sq_eq_abs] using hfoot_norm
        rcases lt_or_ge (pointY (targetFoot k P T - P)) 0 with hyneg | hynn
        · rw [abs_of_neg hyneg] at hyabs
          exact Or.inr (Or.inl hyneg)
        · rw [abs_of_nonneg hynn] at hyabs
          exact Or.inr (Or.inr (by linarith))
      · exact Or.inl hfxneg

private theorem not_outside_of_strip_zero {negSide : Bool} {q : Plane}
    (hx : 0 ≤ sideSign negSide * pointX q)
    (hy0 : 0 ≤ sideSign negSide * pointY q)
    (hy1 : sideSign negSide * pointY q ≤ 1) :
    ¬ OutsideEncodingStrip 0 negSide q := by
  unfold OutsideEncodingStrip
  simp only [sub_zero, not_or, not_lt]
  exact ⟨hx, hy0, hy1⟩

private theorem outside_ne_zero {negSide : Bool} {q : Plane}
    (h : OutsideEncodingStrip 0 negSide q) : q ≠ 0 := by
  intro h0
  rw [h0] at h
  exact not_outside_of_strip_zero (by simp) (by simp) (by simp) h

/-- The `r`-th encoding pebble's positive `s`-axis coordinate (`0 ≤ r ≤ μ.length + 1`):
`r = 0` gives `p₁` (`1`), `1 ≤ r ≤ μ.length` gives `p_{b_r}` (`2r + 1` or `2r + 2`), and
`r = μ.length + 1` gives `p_{t₂}` (`2|μ| + 6` or `2|μ| + 7`). -/
private def axisX (μ : List Bool) (r : ℕ) : ℝ :=
  if r = 0 then 1
  else if r ≤ μ.length then
    if μ.getD (r - 1) false then 2 * (r : ℝ) + 1 else 2 * (r : ℝ) + 2
  else
    if μ.headD false then 2 * (μ.length : ℝ) + 6 else 2 * (μ.length : ℝ) + 7

private theorem axisX_zero (μ : List Bool) : axisX μ 0 = 1 := by simp [axisX]

private theorem axisX_bit (μ : List Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ μ.length) :
    axisX μ j = if μ.getD (j - 1) false then 2 * (j : ℝ) + 1 else 2 * (j : ℝ) + 2 := by
  unfold axisX
  have hj0 : j ≠ 0 := by omega
  simp [hj0, hjm]

private theorem axisX_term (μ : List Bool) :
    axisX μ (μ.length + 1) =
      if μ.headD false then 2 * (μ.length : ℝ) + 6 else 2 * (μ.length : ℝ) + 7 := by
  unfold axisX
  have h2 : ¬ (μ.length + 1 ≤ μ.length) := by omega
  simp [h2]

private theorem axisX_strictMono (μ : List Bool) {r₁ r₂ : ℕ}
    (h12 : r₁ < r₂) (h2 : r₂ ≤ μ.length + 1) : axisX μ r₁ < axisX μ r₂ := by
  unfold axisX
  by_cases hr10 : r₁ = 0
  · subst hr10
    have hr20 : r₂ ≠ 0 := by omega
    simp only [↓reduceIte, hr20]
    split_ifs
    · have : (1 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ r₂)
      linarith
    · have : (1 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ r₂)
      linarith
    · have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      linarith
    · have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      linarith
  · have hr20 : r₂ ≠ 0 := by omega
    have hr1m : r₁ ≤ μ.length := by omega
    simp only [hr10, hr20, hr1m, ↓reduceIte]
    by_cases hr2m : r₂ ≤ μ.length
    · simp only [hr2m, ↓reduceIte]
      have hdiff : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (by omega : r₁ + 1 ≤ r₂)
      split_ifs <;> linarith
    · simp only [hr2m, ↓reduceIte]
      have hle : (r₁ : ℝ) ≤ (μ.length : ℝ) := by exact_mod_cast hr1m
      split_ifs <;> linarith

private theorem axisPoint_mem_encoding (negSide : Bool) (μ : List Bool) {r : ℕ}
    (hr : r ≤ μ.length + 1) :
    sidePoint 0 negSide (axisX μ r) 0 ∈ encodingPebbles 0 negSide μ := by
  rw [mem_encodingPebbles_iff]
  by_cases hr0 : r = 0
  · subst hr0
    rw [axisX_zero]
    exact Or.inr (Or.inl rfl)
  · by_cases hrm : r ≤ μ.length
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r - 1, by omega, ?_⟩)))))
      rw [axisX_bit μ (by omega) hrm]
      have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        have h1 : 1 ≤ r := by omega
        rw [Nat.cast_sub h1]; simp
      cases hb : μ.getD (r - 1) false
      · rw [bitPebble_of_false hb, hcast]; simp
      · rw [bitPebble_of_true hb, hcast]; simp
    · have hreq : r = μ.length + 1 := by omega
      subst hreq
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [axisX_term]
      cases hhd : μ.headD false
      · rw [termPebble2_of_false hhd]; simp
      · rw [termPebble2_of_true hhd]; simp

private theorem mem_encoding_y_zero_cases {negSide : Bool} {μ : List Bool} {q : Plane}
    (hq : q ∈ encodingPebbles 0 negSide μ) (hy : pointY q = 0) :
    q = 0 ∨ ∃ r ≤ μ.length + 1, q = sidePoint 0 negSide (axisX μ r) 0 := by
  have hs0 : sideSign negSide ≠ 0 := by cases negSide <;> simp
  rcases mem_encodingPebbles_iff.mp hq with
    ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨0, by omega, by rw [axisX_zero]⟩
  · simp only [pointY_sidePoint, pointY_zero, zero_add, mul_one] at hy; exact absurd hy hs0
  · simp only [pointY_sidePoint, pointY_zero, zero_add, mul_one] at hy; exact absurd hy hs0
  · cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd] at hy
      simp only [pointY_sidePoint, pointY_zero, zero_add, mul_one] at hy; exact absurd hy hs0
    · rw [termPebble1_of_true hhd] at hy
      simp only [pointY_sidePoint, pointY_zero, zero_add, mul_one] at hy; exact absurd hy hs0
  · refine Or.inr ⟨μ.length + 1, le_rfl, ?_⟩
    rw [axisX_term]
    cases hhd : μ.headD false
    · rw [termPebble2_of_false hhd]; simp
    · rw [termPebble2_of_true hhd]; simp
  · refine Or.inr ⟨i + 1, by omega, ?_⟩
    rw [axisX_bit μ (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    cases hb : μ.getD i false
    · rw [bitPebble_of_false hb]; simp
    · rw [bitPebble_of_true hb]; simp

private theorem mem_encoding_y_coords {negSide : Bool} {μ : List Bool} {q : Plane}
    (hq : q ∈ encodingPebbles 0 negSide μ) :
    sideSign negSide * pointY q = 0 ∨ sideSign negSide * pointY q = 1 := by
  have hs : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  rcases mem_encodingPebbles_iff.mp hq with
    ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩
  · simp
  · simp
  · simp [hs]
  · simp [hs]
  · cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd]; simp [hs]
    · rw [termPebble1_of_true hhd]; simp [hs]
  · cases hhd : μ.headD false
    · rw [termPebble2_of_false hhd]; simp
    · rw [termPebble2_of_true hhd]; simp
  · cases hb : μ.getD i false
    · rw [bitPebble_of_false hb]; simp
    · rw [bitPebble_of_true hb]; simp

private theorem mem_encoding_ne_zero_x_ge_one {negSide : Bool} {μ : List Bool} {q : Plane}
    (hq : q ∈ encodingPebbles 0 negSide μ) (hq0 : q ≠ 0) :
    1 ≤ sideSign negSide * pointX q := by
  have hs : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  rcases mem_encodingPebbles_iff.mp hq with
    ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact absurd rfl hq0
  · simp [hs]
  · simp [hs]
  · simp only [pointX_sidePoint, pointX_zero, zero_add]
    nlinarith [hs]
  · cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      nlinarith [hs]
    · rw [termPebble1_of_true hhd]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      nlinarith [hs]
  · cases hhd : μ.headD false
    · rw [termPebble2_of_false hhd]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
    · rw [termPebble2_of_true hhd]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
  · cases hb : μ.getD i false
    · rw [bitPebble_of_false hb]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
    · rw [bitPebble_of_true hb]; simp only [pointX_sidePoint, pointX_zero, zero_add]
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]

/-! ### Step-by-Step Ray-Hit Lemmas for Encoding Phase -/

private theorem dir_seek_eq (negSide : Bool) (j skipped : ℕ) (bits : List Bool) :
    unitDir (phaseAngle negSide (.seekBitPebble j skipped bits)) =
      mkPoint (sideSign negSide) 0 := by
  cases negSide <;> simp [unitDir_pi, unitDir_zero]

private theorem dir_return_eq (negSide : Bool) (j : ℕ) (bits : List Bool) (hitExtra : Bool) :
    unitDir (phaseAngle negSide (.returnToStart j bits hitExtra)) =
      mkPoint (-sideSign negSide) 0 := by
  cases negSide <;> simp [unitDir_pi, unitDir_zero]

private theorem dir_fromBit_eq (negSide : Bool) {j : ℕ} (hj : 1 ≤ j) (bits : List Bool) :
    unitDir (phaseAngle negSide (.fromBitPebble j bits)) =
      (1 / Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1)) •
        mkPoint (sideSign negSide * (-(2 * (j : ℝ)))) (sideSign negSide) := by
  have ha : 0 < 2 * (j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  cases negSide with
  | true =>
      simp only [phaseAngle_fromBitPebble, ↓reduceIte, sideSign_true]
      rw [unitDir_neg_arctan ha]
      ext <;> simp
  | false =>
      simp only [phaseAngle_fromBitPebble, Bool.false_eq_true, ↓reduceIte, sideSign_false]
      rw [unitDir_pi_sub_arctan ha]
      ext <;> simp

private theorem dir_fromControl_eq (negSide : Bool) (j : ℕ) (bits : List Bool) :
    unitDir (phaseAngle negSide (.fromControlPebble j bits)) =
      (1 / Real.sqrt 2) • mkPoint (-sideSign negSide) (-sideSign negSide) := by
  cases negSide with
  | true =>
      simp only [phaseAngle_fromControlPebble, ↓reduceIte, sideSign_true]
      rw [unitDir_pi_div_four_eq]
      ext <;> simp
  | false =>
      simp only [phaseAngle_fromControlPebble, Bool.false_eq_true, ↓reduceIte, sideSign_false]
      rw [unitDir_pi_add_pi_div_four_eq]

private theorem zero_mem_S_iff {negSide : Bool} {μ : List Bool} {F : Plane}
    (hF : OutsideEncodingStrip 0 negSide F) :
    ((0 : Plane) ∈ insert F (encodingPebbles 0 negSide μ)) ↔ negSide = true := by
  have hF0 : F ≠ 0 := outside_ne_zero hF
  simp only [Finset.mem_insert, hF0.symm, false_or]
  constructor
  · intro h0
    by_contra hns
    have hns' : negSide = false := Bool.eq_false_iff.mpr hns
    rcases mem_encodingPebbles_iff.mp h0 with ⟨ht, _⟩ | hrest
    · rw [hns'] at ht; cases ht
    · rcases hrest with h | h | h | h | h | ⟨i, _, h⟩
      · have := congrArg pointX h
        simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
        linarith
      · have := congrArg pointX h
        simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
        linarith
      · have := congrArg pointX h
        simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
        linarith
      · cases hhd : μ.headD false
        · rw [termPebble1_of_false hhd] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith
        · rw [termPebble1_of_true hhd] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith
      · cases hhd : μ.headD false
        · rw [termPebble2_of_false hhd] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith [Nat.cast_nonneg (α := ℝ) μ.length]
        · rw [termPebble2_of_true hhd] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith [Nat.cast_nonneg (α := ℝ) μ.length]
      · cases hb : μ.getD i false
        · rw [bitPebble_of_false hb] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith [Nat.cast_nonneg (α := ℝ) i]
        · rw [bitPebble_of_true hb] at h; have := congrArg pointX h
          simp only [pointX_zero, pointX_sidePoint, hns', sideSign_false, one_mul, zero_add] at this
          linarith [Nat.cast_nonneg (α := ℝ) i]
  · intro hns
    rw [mem_encodingPebbles_iff]
    exact Or.inl ⟨hns, rfl⟩

/-- Walk along the encoding `x`-axis from `P = 0` past the first `r` axis pebbles to `axisX μ r`. -/
private theorem seek_axis_steps {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    {j : ℕ} (hjm : j ≤ μ.length + 1)
    {c : ℝ} {hist : List Observation} {bits : List Bool}
    (hph : parseHist hist = .seekBitPebble j 0 bits) :
    ∃ hist' : List Observation, parseHist hist' = .fromBitPebble j bits ∧
      (execStep multiPebbleAlg 0 T (insert F (encodingPebbles 0 negSide μ)))^[j + 1]
        (.running 0 c hist) =
        .running (sidePoint 0 negSide (axisX μ j) 0) (c + axisX μ j) hist' := by
  classical
  set S := insert F (encodingPebbles 0 negSide μ)
  have hb0 : ((0 : Plane) ∈ S) ↔ negSide = true := zero_mem_S_iff hF
  have hs_sq : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  -- Helper: from `x_pos` (`0` or `axisX μ (r - 1)`) with `r ≤ j`, move East/West to `axisX μ r`.
  have hstep : ∀ (r : ℕ) (hr : r ≤ j) (x0 : ℝ)
      (hx0_lo : 0 ≤ x0) (hx0_lt : x0 < axisX μ r)
      (hno_between : ∀ r' ≤ μ.length + 1, x0 < axisX μ r' → axisX μ r ≤ axisX μ r')
      (c0 : ℝ) (h0 : List Observation) (hph0 : parseHist h0 = .seekBitPebble j r bits),
      ∃ h1 : List Observation,
        parseHist h1 = (if r < j then .seekBitPebble j (r + 1) bits else .fromBitPebble j bits) ∧
        execStep multiPebbleAlg 0 T S (.running (sidePoint 0 negSide x0 0) c0 h0) =
          .running (sidePoint 0 negSide (axisX μ r) 0) (c0 + (axisX μ r - x0)) h1 := by
    intro r hr x0 hx0_lo hx0_lt hno_between c0 h0 hph0
    set p_r := sidePoint 0 negSide (axisX μ r) 0
    have hrm : r ≤ μ.length + 1 := hr.trans hjm
    have hpr_memE : p_r ∈ encodingPebbles 0 negSide μ := axisPoint_mem_encoding negSide μ hrm
    have hpr_memS : p_r ∈ S := Finset.mem_insert_of_mem hpr_memE
    have hpr_ne0 : p_r ≠ 0 := by
      intro h
      have := congrArg (fun p ↦ sideSign negSide * pointX p) h
      simp only [p_r, pointX_sidePoint, pointX_zero, zero_add, mul_zero] at this
      nlinarith [hs_sq]
    have hpr_neT : p_r ≠ T := by
      intro h
      rw [← h] at hT
      exact not_outside_of_strip_zero
        (by simp only [p_r, pointX_sidePoint, pointX_zero, zero_add]; nlinarith [hs_sq])
        (by simp [p_r]) (by simp [p_r]) hT
    set θ := phaseAngle negSide (.seekBitPebble j r bits)
    have hhit : IsFirstHit 0 T S (sidePoint 0 negSide x0 0) θ p_r (axisX μ r - x0) := by
      refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr hpr_memS)), ⟨by linarith, ?_⟩, ?_⟩
      · rw [dir_seek_eq]
        ext
        · simp [p_r]; ring
        · simp [p_r]
      · intro q hq t ⟨ht, hqeq⟩
        rw [dir_seek_eq, smul_mkPoint] at hqeq
        have hqx : sideSign negSide * pointX q = x0 + t := by
          have := congrArg (fun p ↦ sideSign negSide * pointX p) hqeq
          simp only [pointX_add, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint] at this
          nlinarith [hs_sq]
        have hqy : pointY q = 0 := by
          have := congrArg pointY hqeq
          simpa using this
        simp only [mem_landmarks, S, Finset.mem_insert] at hq
        rcases hq with rfl | rfl | rfl | hqE
        · simp only [pointX_zero, mul_zero] at hqx; linarith
        · exfalso
          exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hT
        · exfalso
          exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hF
        · rcases mem_encoding_y_zero_cases hqE hqy with rfl | ⟨r', hr', rfl⟩
          · simp only [pointX_zero, mul_zero] at hqx; linarith
          · have hax : axisX μ r' = x0 + t := by
              simp only [pointX_sidePoint, pointX_zero, zero_add] at hqx
              nlinarith [hs_sq]
            have hle := hno_between r' hr' (by linarith)
            linarith
    have hdir : multiPebbleAlg.nextAngle negSide h0 = some θ := by
      rw [multiPebbleAlg_nextAngle, hph0]
    refine ⟨h0 ++ [⟨false, true⟩], ?_, ?_⟩
    · rw [parseHist_append_singleton, hph0, stepPhase_seekBitPebble]
    · exact execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
        hdir hhit hpr_neT (by simp [hpr_ne0]) (by simp [hpr_memS])
  -- Prove by induction on `m ≤ j` that after `m + 1` steps we reach `axisX μ m`.
  have hind : ∀ (m : ℕ) (hm : m ≤ j),
      ∃ h_m : List Observation,
        parseHist h_m = (if m < j then .seekBitPebble j (m + 1) bits else .fromBitPebble j bits) ∧
        (execStep multiPebbleAlg 0 T S)^[m + 1] (.running 0 c hist) =
          .running (sidePoint 0 negSide (axisX μ m) 0) (c + axisX μ m) h_m := by
    intro m
    induction m with
    | zero =>
        intro hm
        have h0eq : sidePoint 0 negSide 0 0 = 0 := by ext <;> simp
        obtain ⟨h1, hph1, hrun1⟩ := hstep 0 (Nat.zero_le j) 0 le_rfl (by rw [axisX_zero]; norm_num)
          (fun r' hr' _ ↦ by
            rw [axisX_zero]
            rcases Nat.eq_zero_or_pos r' with rfl | hpos
            · rw [axisX_zero]
            · exact le_of_lt (by rw [← axisX_zero μ]; exact axisX_strictMono μ hpos hr'))
          c hist hph
        refine ⟨h1, hph1, ?_⟩
        rw [h0eq, sub_zero] at hrun1
        rw [Function.iterate_one, hrun1]
    | succ m ih =>
        intro hm
        have hm_lt : m < j := by omega
        obtain ⟨h_m, hph_m, hrun_m⟩ := ih (by omega)
        simp only [hm_lt, ↓reduceIte] at hph_m
        have hax_pos : 0 ≤ axisX μ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · rw [axisX_zero]; norm_num
          · have := axisX_strictMono μ hpos (by omega : m ≤ μ.length + 1)
            rw [axisX_zero] at this; linarith
        have hax_lt : axisX μ m < axisX μ (m + 1) :=
          axisX_strictMono μ (Nat.lt_succ_self m) (by omega)
        have hno_btw : ∀ r' ≤ μ.length + 1, axisX μ m < axisX μ r' →
            axisX μ (m + 1) ≤ axisX μ r' := by
          intro r' hr' hlt
          by_cases hle : r' ≤ m
          · exfalso
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · linarith
            · linarith [axisX_strictMono μ hlt' (by omega)]
          · have hge : m + 1 ≤ r' := by omega
            rcases eq_or_lt_of_le hge with rfl | hlt'
            · exact le_rfl
            · exact le_of_lt (axisX_strictMono μ hlt' hr')
        obtain ⟨h_next, hph_next, hrun_next⟩ :=
          hstep (m + 1) hm (axisX μ m) hax_pos hax_lt hno_btw (c + axisX μ m) h_m hph_m
        refine ⟨h_next, hph_next, ?_⟩
        rw [Function.iterate_succ_apply', hrun_m, hrun_next]
        congr 1
        ring
  obtain ⟨hist', hph', hrun'⟩ := hind j le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hph'
  exact ⟨hist', hph', hrun'⟩

/-- Step from `p = sidePoint 0 negSide (2j + a) 0` along `(-2j, 1)` to `sidePoint 0 negSide a 1`
(covering `p_{b_j} → p₂`, `p_{b_j} → p₃`, and `p_{t₂} → p_{t₁}`). -/
private theorem diagonal_up_hit {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    {j : ℕ} (hj : 1 ≤ j) {a : ℝ} (ha : 1 ≤ a) (bits : List Bool)
    (hmem : sidePoint 0 negSide a 1 ∈ encodingPebbles 0 negSide μ) :
    IsFirstHit 0 T (insert F (encodingPebbles 0 negSide μ))
      (sidePoint 0 negSide (2 * (j : ℝ) + a) 0)
      (phaseAngle negSide (.fromBitPebble j bits))
      (sidePoint 0 negSide a 1)
      (Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1)) := by
  have hs_sq : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  set R := Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr (Finset.mem_insert_of_mem hmem))),
    ⟨hR_pos, ?_⟩, ?_⟩
  · rw [dir_fromBit_eq negSide hj bits, smul_smul, show R * (1 / R) = 1 by field_simp, one_smul]
    ext
    · simp; ring
    · simp
  · intro q hq t ⟨ht, hqeq⟩
    rw [dir_fromBit_eq negSide hj bits, smul_smul] at hqeq
    have hqx : sideSign negSide * pointX q = (2 * (j : ℝ) + a) - (t / R) * (2 * (j : ℝ)) := by
      have := congrArg (fun p ↦ sideSign negSide * pointX p) hqeq
      simp only [pointX_add, pointX_sidePoint, pointX_zero, zero_add, pointX_smul,
        pointX_mkPoint] at this
      have hmul : sideSign negSide * (sideSign negSide * (2 * (j : ℝ) + a) +
          t * (1 / R) * (sideSign negSide * -(2 * (j : ℝ)))) =
          (2 * (j : ℝ) + a) - (t / R) * (2 * (j : ℝ)) := by
        calc sideSign negSide * (sideSign negSide * (2 * (j : ℝ) + a) +
              t * (1 / R) * (sideSign negSide * -(2 * (j : ℝ))))
            = (sideSign negSide * sideSign negSide) *
                ((2 * (j : ℝ) + a) - (t / R) * (2 * (j : ℝ))) := by ring
          _ = (2 * (j : ℝ) + a) - (t / R) * (2 * (j : ℝ)) := by rw [hs_sq, one_mul]
      linarith
    have hqy : sideSign negSide * pointY q = t / R := by
      have := congrArg (fun p ↦ sideSign negSide * pointY p) hqeq
      simp only [pointY_add, pointY_sidePoint, pointY_zero, zero_add, mul_zero, pointY_smul,
        pointY_mkPoint] at this
      calc sideSign negSide * pointY q
          = (sideSign negSide * sideSign negSide) * (t / R) := by rw [this]; ring
        _ = t / R := by rw [hs_sq, one_mul]
    by_contra hlt
    push Not at hlt
    have htr_pos : 0 < t / R := div_pos ht hR_pos
    have htr_lt1 : t / R < 1 := (div_lt_one hR_pos).mpr hlt
    have hqx_pos : 0 ≤ sideSign negSide * pointX q := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith
    simp only [mem_landmarks, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hqE
    · simp only [pointY_zero, mul_zero] at hqy; linarith
    · exact not_outside_of_strip_zero hqx_pos (by linarith) (by linarith) hT
    · exact not_outside_of_strip_zero hqx_pos (by linarith) (by linarith) hF
    · rcases mem_encoding_y_coords hqE with hy0 | hy1 <;> linarith

/-- Step from `sidePoint 0 negSide a 1` along `(-1, -1)` to `sidePoint 0 negSide (a - 1) 0`
(covering `p₂ → 0`, `p₃ → p₁`, and `p_{t₁} → p_{b₁}`). -/
private theorem diagonal_down_hit {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    {j : ℕ} {a : ℝ} (ha : 1 ≤ a) (bits : List Bool)
    (hmem : sidePoint 0 negSide (a - 1) 0 ∈
      landmarks 0 T (insert F (encodingPebbles 0 negSide μ))) :
    IsFirstHit 0 T (insert F (encodingPebbles 0 negSide μ))
      (sidePoint 0 negSide a 1)
      (phaseAngle negSide (.fromControlPebble j bits))
      (sidePoint 0 negSide (a - 1) 0)
      (Real.sqrt 2) := by
  have hs_sq : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
  refine ⟨hmem, ⟨hsq2_pos, ?_⟩, ?_⟩
  · rw [dir_fromControl_eq, smul_smul, show Real.sqrt 2 * (1 / Real.sqrt 2) = 1 by field_simp,
      one_smul]
    ext
    · simp; ring
    · simp
  · intro q hq t ⟨ht, hqeq⟩
    rw [dir_fromControl_eq, smul_smul] at hqeq
    have hqx : sideSign negSide * pointX q = a - t / Real.sqrt 2 := by
      have := congrArg (fun p ↦ sideSign negSide * pointX p) hqeq
      simp only [pointX_add, pointX_sidePoint, pointX_zero, zero_add, pointX_smul,
        pointX_mkPoint] at this
      calc sideSign negSide * pointX q
          = (sideSign negSide * sideSign negSide) * (a - t / Real.sqrt 2) := by rw [this]; ring
        _ = a - t / Real.sqrt 2 := by rw [hs_sq, one_mul]
    have hqy : sideSign negSide * pointY q = 1 - t / Real.sqrt 2 := by
      have := congrArg (fun p ↦ sideSign negSide * pointY p) hqeq
      simp only [pointY_add, pointY_sidePoint, pointY_zero, zero_add, pointY_smul,
        pointY_mkPoint] at this
      calc sideSign negSide * pointY q
          = (sideSign negSide * sideSign negSide) * (1 - t / Real.sqrt 2) := by rw [this]; ring
        _ = 1 - t / Real.sqrt 2 := by rw [hs_sq, one_mul]
    by_contra hlt
    push Not at hlt
    have htr_pos : 0 < t / Real.sqrt 2 := div_pos ht hsq2_pos
    have htr_lt1 : t / Real.sqrt 2 < 1 := (div_lt_one hsq2_pos).mpr hlt
    simp only [mem_landmarks, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hqE
    · simp only [pointY_zero, mul_zero] at hqy; linarith
    · exact not_outside_of_strip_zero (by linarith) (by linarith) (by linarith) hT
    · exact not_outside_of_strip_zero (by linarith) (by linarith) (by linarith) hF
    · rcases mem_encoding_y_coords hqE with hy0 | hy1 <;> linarith

/-- Return step from `p₁ = sidePoint 0 negSide 1 0` along `-s • (1, 0)` directly to `0`. -/
private theorem return_from_p1_hit {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    (j : ℕ) (bits : List Bool) (hitExtra : Bool) :
    IsFirstHit 0 T (insert F (encodingPebbles 0 negSide μ))
      (sidePoint 0 negSide 1 0)
      (phaseAngle negSide (.returnToStart j bits hitExtra))
      0 1 := by
  have hs_sq : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  refine ⟨by simp, ⟨by norm_num, ?_⟩, ?_⟩
  · rw [dir_return_eq]; ext <;> simp
  · intro q hq t ⟨ht, hqeq⟩
    rw [dir_return_eq, smul_mkPoint] at hqeq
    have hqx : sideSign negSide * pointX q = 1 - t := by
      have := congrArg (fun p ↦ sideSign negSide * pointX p) hqeq
      simp only [pointX_add, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint] at this
      calc sideSign negSide * pointX q
          = (sideSign negSide * sideSign negSide) * (1 - t) := by rw [this]; ring
        _ = 1 - t := by rw [hs_sq, one_mul]
    have hqy : pointY q = 0 := by
      have := congrArg pointY hqeq
      simpa using this
    by_contra hlt
    push Not at hlt
    simp only [mem_landmarks, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hqE
    · simp only [pointX_zero, mul_zero] at hqx; linarith
    · exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hT
    · exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hF
    · by_cases hq0 : q = 0
      · subst hq0; simp only [pointX_zero, mul_zero] at hqx; linarith
      · linarith [mem_encoding_ne_zero_x_ge_one hqE hq0]

/-- Return step from `p_{b₁} = sidePoint 0 negSide (if μ₁ then 3 else 4) 0` along `-s • (1, 0)`
hits `p₁ = sidePoint 0 negSide 1 0` before `0`. -/
private theorem return_from_pb1_hit {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    (j : ℕ) (bits : List Bool) (hitExtra : Bool) :
    let x1 : ℝ := if μ.headD false then 3 else 4
    IsFirstHit 0 T (insert F (encodingPebbles 0 negSide μ))
      (sidePoint 0 negSide x1 0)
      (phaseAngle negSide (.returnToStart j bits hitExtra))
      (sidePoint 0 negSide 1 0) (x1 - 1) := by
  dsimp only
  set x1 : ℝ := if μ.headD false then 3 else 4
  have hx1_ge : 3 ≤ x1 := by unfold x1; split_ifs <;> norm_num
  have hs_sq : sideSign negSide * sideSign negSide = 1 := sideSign_mul_self negSide
  have hp1_mem : sidePoint 0 negSide 1 0 ∈ encodingPebbles 0 negSide μ :=
    mem_encodingPebbles_iff.mpr (Or.inr (Or.inl rfl))
  refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr (Finset.mem_insert_of_mem hp1_mem))),
    ⟨by linarith, ?_⟩, ?_⟩
  · rw [dir_return_eq]
    ext
    · simp; ring
    · simp
  · intro q hq t ⟨ht, hqeq⟩
    rw [dir_return_eq, smul_mkPoint] at hqeq
    have hqx : sideSign negSide * pointX q = x1 - t := by
      have := congrArg (fun p ↦ sideSign negSide * pointX p) hqeq
      simp only [pointX_add, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint] at this
      calc sideSign negSide * pointX q
          = (sideSign negSide * sideSign negSide) * (x1 - t) := by rw [this]; ring
        _ = x1 - t := by rw [hs_sq, one_mul]
    have hqy : pointY q = 0 := by
      have := congrArg pointY hqeq
      simpa using this
    by_contra hlt
    push Not at hlt
    simp only [mem_landmarks, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hqE
    · simp only [pointX_zero, mul_zero] at hqx; linarith
    · exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hT
    · exact not_outside_of_strip_zero (by linarith) (by simp [hqy]) (by simp [hqy]) hF
    · rcases mem_encoding_y_zero_cases hqE hqy with rfl | ⟨r', hr', rfl⟩
      · simp only [pointX_zero, mul_zero] at hqx; linarith
      · have hax : axisX μ r' = x1 - t := by
          simp only [pointX_sidePoint, pointX_zero, zero_add] at hqx
          calc axisX μ r' = (sideSign negSide * sideSign negSide) * axisX μ r' := by
                rw [hs_sq, one_mul]
            _ = sideSign negSide * (sideSign negSide * axisX μ r') := by ring
            _ = x1 - t := hqx
        rcases Nat.eq_zero_or_pos r' with rfl | hpos
        · rw [axisX_zero] at hax; linarith
        · by_cases hμ0 : μ.length = 0
          · have hr1 : r' = 1 := by omega
            subst hr1
            rw [show (1 : ℕ) = μ.length + 1 by omega, axisX_term] at hax
            have : x1 ≤ 4 := by unfold x1; split_ifs <;> norm_num
            split_ifs at hax <;> linarith
          · have h1le : axisX μ 1 ≤ axisX μ r' := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hgt
              · exact le_rfl
              · exact le_of_lt (axisX_strictMono μ hgt hr')
            have hax1 : axisX μ 1 = x1 := by
              rw [axisX_bit μ le_rfl (by omega)]
              have hget : μ.getD 0 false = μ.headD false := by cases μ <;> rfl
              rw [Nat.sub_self, hget]
              unfold x1
              split_ifs <;> norm_num
            linarith

/-! ### Lemma 4 (`NotBoxbit-cost`) and Termination Iteration -/

/-- **Lemma 4 (`NotBoxbit-cost`, `main.tex:732-758`)** at `P = 0`: the `j`-th iteration
(`1 ≤ j ≤ |μ|`) starting from `0` in phase `.seekBitPebble j 0 bits` decodes the `j`-th bit of `μ`,
returns to `0` in phase `.seekBitPebble (j + 1) 0 (bits ++ [μ.getD (j - 1) false])`, and incurs
added cost at most `4 * j + 6` (`O(j)`). -/
private theorem notBox_bit_iteration_zero {negSide : Bool} {μ : List Bool} {T F : Plane}
    (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ μ.length)
    {c : ℝ} {hist : List Observation} {bits : List Bool}
    (hph : parseHist hist = .seekBitPebble j 0 bits) :
    ∃ (steps : ℕ) (c' : ℝ) (hist' : List Observation),
      parseHist hist' = .seekBitPebble (j + 1) 0 (bits ++ [μ.getD (j - 1) false]) ∧
      (execStep multiPebbleAlg 0 T (insert F (encodingPebbles 0 negSide μ)))^[steps]
        (.running 0 c hist) = .running 0 c' hist' ∧
      c ≤ c' ∧ c' - c ≤ 4 * (j : ℝ) + 6 := by
  classical
  set S := insert F (encodingPebbles 0 negSide μ)
  have hb0 : ((0 : Plane) ∈ S) ↔ negSide = true := zero_mem_S_iff hF
  have hT0 : (0 : Plane) ≠ T := (outside_ne_zero hT).symm
  obtain ⟨h1, hph1, hrun1⟩ := seek_axis_steps (μ := μ) (c := c) hT hF (by omega) hph
  have hsqrt_le : Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) ≤ 2 * (j : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hax_eq := axisX_bit μ hj1 hjm
  cases hbit : μ.getD (j - 1) false with
  | true =>
      have hax : axisX μ j = 2 * (j : ℝ) + 1 := by rw [hax_eq, hbit]; rfl
      set p2 := sidePoint 0 negSide 1 1
      have hp2_mem : p2 ∈ encodingPebbles 0 negSide μ :=
        mem_encodingPebbles_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hp2_ne0 : p2 ≠ 0 := by
        intro h; have := congrArg (fun p ↦ sideSign negSide * pointX p) h
        simp [p2, sideSign_mul_self] at this
      have hp2_neT : p2 ≠ T := by
        intro h; rw [← h] at hT
        exact not_outside_of_strip_zero (by simp [p2, sideSign_mul_self])
          (by simp [p2, sideSign_mul_self]) (by simp [p2, sideSign_mul_self]) hT
      have hhit_up := diagonal_up_hit (j := j) (a := 1) hT hF hj1 le_rfl bits hp2_mem
      have hhit_dn := diagonal_down_hit (μ := μ) (j := j) (a := 1) hT hF le_rfl bits
        (by rw [show sidePoint 0 negSide (1 - 1) 0 = 0 by ext <;> simp]; simp)
      have h0eq : sidePoint 0 negSide (1 - 1) 0 = 0 := by ext <;> simp
      rw [h0eq] at hhit_dn
      have hstep2 : execStep multiPebbleAlg 0 T S
          (.running (sidePoint 0 negSide (axisX μ j) 0) (c + axisX μ j) h1) =
          .running p2 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
            (h1 ++ [⟨false, true⟩]) := by
        rw [hax]
        exact execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
          (by rw [multiPebbleAlg_nextAngle, hph1]) hhit_up hp2_neT
          (by simp [hp2_ne0]) (by simp [S, hp2_mem])
      have hph2 : parseHist (h1 ++ [⟨false, true⟩]) = .fromControlPebble j bits := by
        rw [parseHist_append_singleton, hph1, stepPhase_fromBitPebble]
      have hstep3 : execStep multiPebbleAlg 0 T S
          (.running p2 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
            (h1 ++ [⟨false, true⟩])) =
          .running 0 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2)
            ((h1 ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩]) :=
        execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := true) (bS := negSide)
          (by rw [multiPebbleAlg_nextAngle, hph2]) hhit_dn hT0 (by simp) hb0
      refine ⟨(j + 1) + 2, c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2,
        (h1 ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩], ?_, ?_, ?_, ?_⟩
      · rw [parseHist_append_singleton, hph2, stepPhase_fromControlPebble]
        rfl
      · rw [show (j + 1) + 2 = ((j + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply', hrun1, hstep2, hstep3]
      · rw [hax]; linarith [Real.sqrt_nonneg ((2 * (j : ℝ)) ^ 2 + 1), Real.sqrt_nonneg 2,
          Nat.cast_nonneg (α := ℝ) j]
      · rw [hax]; linarith
  | false =>
      have hax : axisX μ j = 2 * (j : ℝ) + 2 := by rw [hax_eq, hbit]; rfl
      set p3 := sidePoint 0 negSide 2 1
      set p1 := sidePoint 0 negSide 1 0
      have hp3_mem : p3 ∈ encodingPebbles 0 negSide μ :=
        mem_encodingPebbles_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hp1_mem : p1 ∈ encodingPebbles 0 negSide μ :=
        mem_encodingPebbles_iff.mpr (Or.inr (Or.inl rfl))
      have hp3_ne0 : p3 ≠ 0 := by
        intro h; have := congrArg (fun p ↦ sideSign negSide * pointX p) h
        simp only [p3, pointX_sidePoint, pointX_zero, zero_add, mul_zero] at this
        nlinarith [sideSign_mul_self negSide]
      have hp1_ne0 : p1 ≠ 0 := by
        intro h; have := congrArg (fun p ↦ sideSign negSide * pointX p) h
        simp [p1, sideSign_mul_self] at this
      have hp3_neT : p3 ≠ T := by
        intro h; rw [← h] at hT
        exact not_outside_of_strip_zero
          (by
            simp only [p3, pointX_sidePoint, pointX_zero, zero_add]
            nlinarith [sideSign_mul_self negSide])
          (by simp [p3, sideSign_mul_self]) (by simp [p3, sideSign_mul_self]) hT
      have hp1_neT : p1 ≠ T := by
        intro h; rw [← h] at hT
        exact not_outside_of_strip_zero (by simp [p1, sideSign_mul_self])
          (by simp [p1]) (by simp [p1]) hT
      have hhit_up := diagonal_up_hit (j := j) (a := 2) hT hF hj1 (by norm_num) bits hp3_mem
      have hhit_dn := diagonal_down_hit (j := j) (a := 2) hT hF (by norm_num) bits
        (by
          rw [show (2 - 1 : ℝ) = 1 by norm_num]
          exact (mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr (Finset.mem_insert_of_mem hp1_mem))))
      rw [show (2 - 1 : ℝ) = 1 by norm_num] at hhit_dn
      have hhit_ret := return_from_p1_hit (negSide := negSide) (μ := μ) hT hF j bits false
      have hstep2 : execStep multiPebbleAlg 0 T S
          (.running (sidePoint 0 negSide (axisX μ j) 0) (c + axisX μ j) h1) =
          .running p3 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
            (h1 ++ [⟨false, true⟩]) := by
        rw [hax]
        exact execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
          (by rw [multiPebbleAlg_nextAngle, hph1]) hhit_up hp3_neT
          (by simp [hp3_ne0]) (by simp [S, hp3_mem])
      have hph2 : parseHist (h1 ++ [⟨false, true⟩]) = .fromControlPebble j bits := by
        rw [parseHist_append_singleton, hph1, stepPhase_fromBitPebble]
      have hstep3 : execStep multiPebbleAlg 0 T S
          (.running p3 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
            (h1 ++ [⟨false, true⟩])) =
          .running p1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2)
            ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) :=
        execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
          (by rw [multiPebbleAlg_nextAngle, hph2]) hhit_dn hp1_neT
          (by simp [hp1_ne0]) (by simp [S, hp1_mem])
      have hph3 : parseHist ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) =
          .returnToStart j bits false := by
        rw [parseHist_append_singleton, hph2, stepPhase_fromControlPebble]
        rfl
      have hstep4 : execStep multiPebbleAlg 0 T S
          (.running p1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2)
            ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩])) =
          .running 0 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + 1)
            (((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩]) :=
        execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := true) (bS := negSide)
          (by rw [multiPebbleAlg_nextAngle, hph3]) hhit_ret hT0 (by simp) hb0
      refine ⟨(j + 1) + 3,
        c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + 1,
        ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩], ?_, ?_, ?_, ?_⟩
      · rw [parseHist_append_singleton, hph3, stepPhase_returnToStart]
        rfl
      · rw [show (j + 1) + 3 = (((j + 1) + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply', Function.iterate_succ_apply', hrun1, hstep2, hstep3, hstep4]
      · rw [hax]; linarith [Real.sqrt_nonneg ((2 * (j : ℝ)) ^ 2 + 1), Real.sqrt_nonneg 2,
          Nat.cast_nonneg (α := ℝ) j]
      · rw [hax]; linarith

/-- Termination iteration (`j = |μ| + 1`) at `P = 0`: traverses
`0 → p_{t₂} → p_{t₁} → p_{b₁} → p₁ → 0`, entering phase `.sectorRay μ` with added cost at most
`4 * (|μ| + 1) + 12`. -/
private theorem notBox_termination_zero {negSide : Bool} {μ : List Bool} (hμ : 1 ≤ μ.length)
    {T F : Plane} (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F)
    {c : ℝ} {hist : List Observation}
    (hph : parseHist hist = .seekBitPebble (μ.length + 1) 0 μ) :
    ∃ (steps : ℕ) (c' : ℝ) (hist' : List Observation),
      parseHist hist' = .sectorRay μ ∧
      (execStep multiPebbleAlg 0 T (insert F (encodingPebbles 0 negSide μ)))^[steps]
        (.running 0 c hist) = .running 0 c' hist' ∧
      c ≤ c' ∧ c' - c ≤ 4 * ((μ.length + 1 : ℕ) : ℝ) + 12 := by
  classical
  set m := μ.length
  set j := m + 1
  set S := insert F (encodingPebbles 0 negSide μ)
  have hb0 : ((0 : Plane) ∈ S) ↔ negSide = true := zero_mem_S_iff hF
  have hT0 : (0 : Plane) ≠ T := (outside_ne_zero hT).symm
  obtain ⟨h1, hph1, hrun1⟩ := seek_axis_steps (μ := μ) (c := c) hT hF (j := j) le_rfl hph
  have hsqrt_le : Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) ≤ 2 * (j : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set a : ℝ := if μ.headD false then 4 else 5
  have ha_ge : 4 ≤ a := by unfold a; split_ifs <;> norm_num
  have ha_le : a ≤ 5 := by unfold a; split_ifs <;> norm_num
  have hax : axisX μ j = 2 * (j : ℝ) + a := by
    rw [axisX_term]
    unfold a j m
    push_cast
    split_ifs <;> ring
  set pt1 := sidePoint 0 negSide a 1
  set pb1 := sidePoint 0 negSide (a - 1) 0
  set p1 := sidePoint 0 negSide 1 0
  have hpt1_mem : pt1 ∈ encodingPebbles 0 negSide μ := by
    rw [mem_encodingPebbles_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    unfold pt1 a
    cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd]; simp
    · rw [termPebble1_of_true hhd]; simp
  have hpb1_mem : pb1 ∈ encodingPebbles 0 negSide μ := by
    rw [mem_encodingPebbles_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩)))))
    have hget : μ.getD 0 false = μ.headD false := by cases μ <;> rfl
    unfold pb1 a
    cases hhd : μ.headD false
    · rw [bitPebble_of_false (by rw [hget, hhd])]; simp; norm_num
    · rw [bitPebble_of_true (by rw [hget, hhd])]; simp; norm_num
  have hp1_mem : p1 ∈ encodingPebbles 0 negSide μ :=
    mem_encodingPebbles_iff.mpr (Or.inr (Or.inl rfl))
  have hs_sq := sideSign_mul_self negSide
  have hpt1_ne0 : pt1 ≠ 0 := by
    intro h; have := congrArg (fun p ↦ sideSign negSide * pointY p) h; simp [pt1, hs_sq] at this
  have hpb1_ne0 : pb1 ≠ 0 := by
    intro h; have := congrArg (fun p ↦ sideSign negSide * pointX p) h
    simp only [pb1, pointX_sidePoint, pointX_zero, zero_add, mul_zero] at this; nlinarith [hs_sq]
  have hp1_ne0 : p1 ≠ 0 := by
    intro h; have := congrArg (fun p ↦ sideSign negSide * pointX p) h; simp [p1, hs_sq] at this
  have hpt1_neT : pt1 ≠ T := by
    intro h; rw [← h] at hT
    exact not_outside_of_strip_zero
      (by simp only [pt1, pointX_sidePoint, pointX_zero, zero_add]; nlinarith [hs_sq])
      (by simp [pt1, hs_sq]) (by simp [pt1, hs_sq]) hT
  have hpb1_neT : pb1 ≠ T := by
    intro h; rw [← h] at hT
    exact not_outside_of_strip_zero
      (by simp only [pb1, pointX_sidePoint, pointX_zero, zero_add]; nlinarith [hs_sq])
      (by simp [pb1]) (by simp [pb1]) hT
  have hp1_neT : p1 ≠ T := by
    intro h; rw [← h] at hT
    exact not_outside_of_strip_zero (by simp [p1, hs_sq]) (by simp [p1]) (by simp [p1]) hT
  have hhit_up := diagonal_up_hit (j := j) (a := a) hT hF (by omega) (by linarith) μ hpt1_mem
  have hhit_dn := diagonal_down_hit (j := j) (a := a) hT hF (by linarith) μ
    ((mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr (Finset.mem_insert_of_mem hpb1_mem))))
  have ha1_eq : a - 1 = if μ.headD false then 3 else 4 := by
    unfold a; split_ifs <;> norm_num
  have hhit_ret1 := return_from_pb1_hit (negSide := negSide) (μ := μ) hT hF j μ false
  rw [← ha1_eq] at hhit_ret1
  have hhit_ret2 := return_from_p1_hit (negSide := negSide) (μ := μ) hT hF j μ true
  have hstep2 : execStep multiPebbleAlg 0 T S
      (.running (sidePoint 0 negSide (axisX μ j) 0) (c + axisX μ j) h1) =
      .running pt1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
        (h1 ++ [⟨false, true⟩]) := by
    rw [hax]
    exact execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph1]) hhit_up hpt1_neT
      (by simp [hpt1_ne0]) (by simp [S, hpt1_mem])
  have hph2 : parseHist (h1 ++ [⟨false, true⟩]) = .fromControlPebble j μ := by
    rw [parseHist_append_singleton, hph1, stepPhase_fromBitPebble]
  have hstep3 : execStep multiPebbleAlg 0 T S
      (.running pt1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1))
        (h1 ++ [⟨false, true⟩])) =
      .running pb1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2)
        ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) :=
    execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph2]) hhit_dn hpb1_neT
      (by simp [hpb1_ne0]) (by simp [S, hpb1_mem])
  have hph3 : parseHist ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) =
      .returnToStart j μ false := by
    rw [parseHist_append_singleton, hph2, stepPhase_fromControlPebble]; rfl
  have hstep4 : execStep multiPebbleAlg 0 T S
      (.running pb1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2)
        ((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩])) =
      .running p1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + (a - 1 - 1))
        (((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) :=
    execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph3]) hhit_ret1 hp1_neT
      (by simp [hp1_ne0]) (by simp [S, hp1_mem])
  have hph4 : parseHist (((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) =
      .returnToStart j μ true := by
    rw [parseHist_append_singleton, hph3, stepPhase_returnToStart]; rfl
  have hstep5 : execStep multiPebbleAlg 0 T S
      (.running p1 (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + (a - 1 - 1))
        (((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨false, true⟩])) =
      .running 0
        (c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + (a - 1 - 1) + 1)
        ((((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩]) :=
    execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := true) (bS := negSide)
      (by rw [multiPebbleAlg_nextAngle, hph4]) hhit_ret2 hT0 (by simp) hb0
  refine ⟨(j + 1) + 4,
    c + axisX μ j + Real.sqrt ((2 * (j : ℝ)) ^ 2 + 1) + Real.sqrt 2 + (a - 1 - 1) + 1,
    (((h1 ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨false, true⟩]) ++ [⟨true, negSide⟩],
    ?_, ?_, ?_, ?_⟩
  · rw [parseHist_append_singleton, hph4, stepPhase_returnToStart]; rfl
  · rw [show (j + 1) + 4 = ((((j + 1) + 1) + 1) + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      hrun1, hstep2, hstep3, hstep4, hstep5]
  · rw [hax]; linarith [Real.sqrt_nonneg ((2 * (j : ℝ)) ^ 2 + 1), Real.sqrt_nonneg 2,
      Nat.cast_nonneg (α := ℝ) j]
  · rw [hax]; linarith

/-- **Lemma 4 (`NotBoxbit-cost`, `main.tex:732-758`)**: When `T ∉ unitBox P`, starting from `P`
at the beginning of the `j`-th bit iteration (`1 ≤ j ≤ |μ|`), `multiPebbleAlg` decodes the `j`-th
bit of `μ` and returns to `P` with added cost at most `4 * j + 6` (`≤ 10 * j`, i.e. `O(j)`). -/
theorem notBox_bit_iteration {negSide : Bool} {μ : List Bool} {P T F : Plane}
    (hT : OutsideEncodingStrip P negSide T) (hF : OutsideEncodingStrip P negSide F)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ μ.length)
    {c : ℝ} {hist : List Observation} {bits : List Bool}
    (hph : parseHist hist = .seekBitPebble j 0 bits) :
    ∃ (steps : ℕ) (c' : ℝ) (hist' : List Observation),
      parseHist hist' = .seekBitPebble (j + 1) 0 (bits ++ [μ.getD (j - 1) false]) ∧
      (execStep multiPebbleAlg P T (insert F (encodingPebbles P negSide μ)))^[steps]
        (.running P c hist) = .running P c' hist' ∧
      c' - c ≤ 4 * (j : ℝ) + 6 := by
  classical
  have hT0 : OutsideEncodingStrip 0 negSide (T - P) := by
    unfold OutsideEncodingStrip at hT ⊢; simpa using hT
  have hF0 : OutsideEncodingStrip 0 negSide (F - P) := by
    unfold OutsideEncodingStrip at hF ⊢; simpa using hF
  obtain ⟨steps, c', hist', hph', hrun0, _, hcost⟩ :=
    notBox_bit_iteration_zero hT0 hF0 hj1 hjm hph
  -- Lift the iterate from `(0, T - P, S₀)` to `(P, T, S)` via translation invariance.
  set S0 := insert (F - P) (encodingPebbles 0 negSide μ)
  have hS_img : S0.image (· + P) = insert F (encodingPebbles P negSide μ) := by
    simp only [S0, Finset.image_insert, sub_add_cancel, encodingPebbles_image_add, zero_add]
  have hstep_tr : ∀ st : ExecState,
      execStep multiPebbleAlg P T (S0.image (· + P)) (translateState P st) =
        translateState P (execStep multiPebbleAlg 0 (T - P) S0 st) := by
    intro st
    simpa [zero_add, sub_add_cancel] using execStep_translate multiPebbleAlg 0 (T - P) P S0 st
  have hiter_tr : ∀ (n : ℕ) (st : ExecState),
      (execStep multiPebbleAlg P T (S0.image (· + P)))^[n] (translateState P st) =
        translateState P ((execStep multiPebbleAlg 0 (T - P) S0)^[n] st) := by
    intro n
    induction n with
    | zero => intro st; rfl
    | succ n ih =>
        intro st
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep_tr]
  refine ⟨steps, c', hist', hph', ?_, hcost⟩
  rw [← hS_img]
  have h := hiter_tr steps (.running 0 c hist)
  rw [hrun0] at h
  simpa using h

/-! ### Lemma 5 (`NotBox-binary`): Decoding the Entire Binary String `μ` in `O(k²)` Cost -/

private theorem notBox_decode_all_zero {negSide : Bool} {μ : List Bool} (hμ : 1 ≤ μ.length)
    {T F : Plane} (hT : OutsideEncodingStrip 0 negSide T) (hF : OutsideEncodingStrip 0 negSide F) :
    ∃ (steps : ℕ) (c : ℝ) (hist : List Observation),
      parseHist hist = .sectorRay μ ∧
      execN multiPebbleAlg 0 T (insert F (encodingPebbles 0 negSide μ)) steps =
        .running 0 c hist ∧
      0 ≤ c ∧ c ≤ 2 * (μ.length : ℝ) ^ 2 + 12 * (μ.length : ℝ) + 16 := by
  have hT0 : (0 : Plane) ≠ T := (outside_ne_zero hT).symm
  have hpref : ∀ (r : ℕ) (hr : r ≤ μ.length),
      ∃ (steps : ℕ) (c : ℝ) (hist : List Observation),
        parseHist hist = .seekBitPebble (r + 1) 0 (μ.take r) ∧
        execN multiPebbleAlg 0 T (insert F (encodingPebbles 0 negSide μ)) steps =
          .running 0 c hist ∧
        0 ≤ c ∧ c ≤ 2 * (r : ℝ) ^ 2 + 8 * (r : ℝ) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨0, 0, [], by simp, ?_, le_rfl, by norm_num⟩
        rw [execN_zero, initState_of_ne hT0]
    | succ r ih =>
        intro hr
        obtain ⟨s1, c1, hist1, hph1, hrun1, hc1_nn, hc1⟩ := ih (by omega)
        obtain ⟨s2, c2, hist2, hph2, hrun2, hc12, hc2⟩ :=
          notBox_bit_iteration_zero hT hF (j := r + 1) (by omega) hr hph1
        have htake : μ.take r ++ [μ.getD r false] = μ.take (r + 1) := by
          have hget : μ.getD r false = μ[r] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < μ.length)]
          rw [hget, List.take_succ_eq_append_getElem (by omega : r < μ.length)]
        rw [Nat.add_sub_cancel, htake] at hph2
        refine ⟨s1 + s2, c2, hist2, hph2, ?_, hc1_nn.trans hc12, ?_⟩
        · rw [execN_add, hrun1, hrun2]
        · push_cast at hc2 ⊢
          nlinarith
  obtain ⟨s1, c1, hist1, hph1, hrun1, hc1_nn, hc1⟩ := hpref μ.length le_rfl
  rw [List.take_length] at hph1
  obtain ⟨s2, c2, hist2, hph2, hrun2, hc12, hc2⟩ := notBox_termination_zero hμ hT hF hph1
  refine ⟨s1 + s2, c2, hist2, hph2, ?_, hc1_nn.trans hc12, ?_⟩
  · rw [execN_add, hrun1, hrun2]
  · push_cast at hc2
    linarith

/-- **Lemma 5 (`NotBox-binary`, `main.tex:761-768`)**: For every `k ≥ 9` and every treasure
`T ∉ unitBox P`, executing `multiPebbleAlg` on `multiPebbleOracle k P T` reaches `P` in phase
`.sectorRay μ` (having recovered the exact binary string
`μ = encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T)`) at total cost
`0 ≤ c ≤ 2 * k^2` (i.e. `O(k^2)`). -/
theorem notBox_binary_decode {k : ℕ} (hk : 9 ≤ k) {P T : Plane} (hB : T ∉ unitBox P) :
    let μ := encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T)
    ∃ (steps : ℕ) (c : ℝ) (hist : List Observation),
      parseHist hist = .sectorRay μ ∧
      execN multiPebbleAlg P T (multiPebbleOracle k P T) steps = .running P c hist ∧
      0 ≤ c ∧ c ≤ 2 * (k : ℝ) ^ 2 := by
  classical
  dsimp only
  set negSide := decide (0 ≤ pointX (T - P))
  set μ := encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T)
  obtain ⟨hT, hF⟩ := outsideEncodingStrip_of_notMem_unitBox hk hB
  have hT0 : OutsideEncodingStrip 0 negSide (T - P) := by
    simp only [OutsideEncodingStrip, sub_zero] at hT ⊢; exact hT
  have hF0 : OutsideEncodingStrip 0 negSide (targetFoot k P T - P) := by
    simp only [OutsideEncodingStrip, sub_zero] at hF ⊢; exact hF
  have hμlen : μ.length = (k - 8) + 1 := encodeBits_length _ _ _
  obtain ⟨steps, c, hist, hph, hrun0, hc_nn, hc⟩ :=
    notBox_decode_all_zero (μ := μ) (by omega) hT0 hF0
  set S0 := insert (targetFoot k P T - P) (encodingPebbles 0 negSide μ)
  have hS_img : S0.image (· + P) = multiPebbleOracle k P T := by
    rw [multiPebbleOracle_of_notMem_unitBox hB]
    simp only [S0, Finset.image_insert, sub_add_cancel, encodingPebbles_image_add, zero_add]
    rfl
  have hrunP : execN multiPebbleAlg P T (multiPebbleOracle k P T) steps = .running P c hist := by
    have htr := execN_translate multiPebbleAlg 0 (T - P) P S0 steps
    rw [zero_add, sub_add_cancel, hS_img, hrun0] at htr
    simpa using htr
  refine ⟨steps, c, hist, hph, hrunP, hc_nn, ?_⟩
  rw [hμlen] at hc
  have hk_cast : ((k - 8 + 1 : ℕ) : ℝ) = (k : ℝ) - 7 := by
    have h1 : 8 ≤ k := by omega
    rw [Nat.cast_add, Nat.cast_sub h1]
    norm_num
    ring
  rw [hk_cast] at hc
  have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

end Papers.arxiv_2305_06067

end
