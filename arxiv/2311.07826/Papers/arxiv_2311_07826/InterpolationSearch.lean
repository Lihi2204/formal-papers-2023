module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07826.BinarySearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interpolation Search: Correctness, Arithmetic-Progression Optimality, and Irregular Degradation

This module formalizes the iterative interpolation search algorithm from Sections 2 and 3 of
Hakikat Singh, *Adaptive Search Optimization: Dynamic Algorithm Selection and Caching for Enhanced
Database Performance* (`arXiv:2311.07826`, `paper.md` lines 72–109, 125–135, 183–208, and
279–289).

## Main definitions

* `Papers.arxiv_2311_07826.interpolationProbe`: the linear interpolation probe formula
  `left + ((target - arr[left]) * (right - left)) / (arr[right] - arr[left])`.
* `Papers.arxiv_2311_07826.interpolationSearchLoop`, `interpolationSearchWithSteps`,
  `interpolationSearch`, `interpolationSearchSteps`: guarded step-instrumented interpolation
  search on `Array ℤ`.
* `Papers.arxiv_2311_07826.irregularArray`: strongly non-uniform sorted family
  `#[0, 1, ..., n - 2, n²]` witnessing linear `Θ(n)` degradation on irregular spreads.

## Main results

* `interpolationSearch_some_spec`, `interpolationSearch_none_iff`, `interpolationSearch_isSome_iff`:
  total correctness of guarded interpolation search on all sorted arrays.
* `interpolationSearchSteps_arithmetic_le_one`: exact `≤ 1` probe complexity (`O(1)`) on any
  strictly increasing arithmetic progression, for both present and absent targets.
* `interpolationSearchSteps_le_size`: worst-case upper bound `≤ arr.size`.
* `interpolationSearchSteps_irregularArray`: exact `n - 1` probe count (`Ω(n)` degradation) on
  `irregularArray n` (`n ≥ 2`), contrasted with binary search's `≤ ⌊log₂ n⌋ + 1` bound.
* `interpolationSearch_unguarded_denom_zero_singleton`,
  `interpolationSearch_unguarded_denom_zero_dup`,
  `section2_interpolationSearch_guard_order_empty`: compiling witnesses documenting the
  division-by-zero and bounds-check-order edge cases in the paper's Java listings.
-/

public section

namespace Papers.arxiv_2311_07826

/-! ### Interpolation probe formula and bounds -/

/-- Linear interpolation probe position (`paper.md:97, 191-192`) for endpoints `loVal < hiVal`
and `loVal ≤ target ≤ hiVal`:
`left + ⌊(target - loVal) * (right - left) / (hiVal - loVal)⌋`. -/
@[expose] def interpolationProbe (left right : ℕ) (loVal hiVal target : ℤ) : ℕ :=
  left + ((target - loVal).toNat * (right - left)) / (hiVal - loVal).toNat

/-- Whenever `target ≤ hiVal` and `loVal < hiVal`, `interpolationProbe` stays inside
`[left, right]`. -/
theorem interpolationProbe_bounds {left right : ℕ} {loVal hiVal target : ℤ}
    (hlr : left ≤ right) (hhi : target ≤ hiVal) (hlt : loVal < hiVal) :
    left ≤ interpolationProbe left right loVal hiVal target ∧
      interpolationProbe left right loVal hiVal target ≤ right := by
  unfold interpolationProbe
  have hv : 0 < (hiVal - loVal).toNat := by omega
  have hu : (target - loVal).toNat ≤ (hiVal - loVal).toNat := by omega
  have hmul : (target - loVal).toNat * (right - left) ≤
      (hiVal - loVal).toNat * (right - left) := Nat.mul_le_mul_right _ hu
  have hdiv : ((target - loVal).toNat * (right - left)) / (hiVal - loVal).toNat ≤ right - left := by
    rw [Nat.div_le_iff_le_mul_add_pred hv]
    nlinarith
  exact ⟨Nat.le_add_right _ _, by omega⟩

/-- Shifting both indices by `offset` and all values by `shift` shifts `interpolationProbe` by
`offset`. -/
theorem interpolationProbe_shift (left right offset : ℕ) (loVal hiVal target shift : ℤ) :
    interpolationProbe (left + offset) (right + offset) (loVal + shift) (hiVal + shift)
        (target + shift) =
      interpolationProbe left right loVal hiVal target + offset := by
  unfold interpolationProbe
  have h1 : target + shift - (loVal + shift) = target - loVal := by ring
  have h2 : hiVal + shift - (loVal + shift) = hiVal - loVal := by ring
  have h3 : right + offset - (left + offset) = right - left := by omega
  rw [h1, h2, h3]
  omega

/-- Offset of `interpolationProbe` above `left`. -/
theorem interpolationProbe_sub_left (left right : ℕ) (loVal hiVal target : ℤ) :
    interpolationProbe left right loVal hiVal target - left =
      ((target - loVal).toNat * (right - left)) / (hiVal - loVal).toNat := by
  unfold interpolationProbe
  exact Nat.add_sub_cancel_left _ _

/-- Distance from `interpolationProbe` to `right`. -/
theorem right_sub_interpolationProbe (left right : ℕ) (loVal hiVal target : ℤ) :
    right - interpolationProbe left right loVal hiVal target =
      (right - left) - ((target - loVal).toNat * (right - left)) / (hiVal - loVal).toNat := by
  unfold interpolationProbe
  omega

/-- Closed form of `interpolationProbe` from origin `0` with `loVal = 0` and natural values. -/
theorem interpolationProbe_zero_nat (right m x : ℕ) :
    interpolationProbe 0 right 0 (m : ℤ) (x : ℤ) = (x * right) / m := by
  unfold interpolationProbe
  simp

/-- Probing at the left endpoint value `target = loVal` yields `left`. -/
theorem interpolationProbe_eq_left (left right : ℕ) (loVal hiVal : ℤ) :
    interpolationProbe left right loVal hiVal loVal = left := by
  unfold interpolationProbe
  simp

/-- Probing at the right endpoint value `target = hiVal` (when `loVal < hiVal` and `left ≤ right`)
yields `right`. -/
theorem interpolationProbe_eq_right {left right : ℕ} (hlr : left ≤ right) {loVal hiVal : ℤ}
    (hlt : loVal < hiVal) :
    interpolationProbe left right loVal hiVal hiVal = right := by
  unfold interpolationProbe
  have hpos : 0 < (hiVal - loVal).toNat := by omega
  rw [Nat.mul_div_cancel_left (right - left) hpos]
  omega

/-! ### Guarded step-instrumented interpolation search (Sections 2 & 3) -/

/-- Iterative interpolation search loop over `[left, right]` inside `arr`, returning
`(resultIndex, probeCount)`. Matches Section 3 (`paper.md:190-205`) with a zero-denominator guard
when `arr[left] = arr[right]` and an underflow guard when `pos ≤ left` in the `target < arr[pos]`
branch (which is vacuous on sorted arrays). -/
@[expose] def interpolationSearchLoop (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) : Option ℕ × ℕ :=
  if hlr : left ≤ right then
    if hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright then
      if hlt : arr[left]'(by omega) < arr[right]'hright then
        let pos := interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright) target
        have hpos_bounds := interpolationProbe_bounds hlr hrange.2 hlt
        let v := arr[pos]'(by omega)
        if v = target then
          (some pos, 1)
        else if v < target then
          let res := interpolationSearchLoop arr target (pos + 1) right hright
          (res.1, res.2 + 1)
        else if hpl : left < pos then
          let res := interpolationSearchLoop arr target left (pos - 1) (by omega)
          (res.1, res.2 + 1)
        else
          (none, 1)
      else
        (some left, 1)
    else
      (none, 0)
  else
    (none, 0)
termination_by right + 1 - left
decreasing_by
  all_goals
    have := interpolationProbe_bounds hlr hrange.2 hlt
    omega

/-- Guarded step-instrumented interpolation search on `arr` for `target` (`paper.md:183-208`). -/
@[expose] def interpolationSearchWithSteps (arr : Array ℤ) (target : ℤ) : Option ℕ × ℕ :=
  if h : arr.size = 0 then
    (none, 0)
  else
    interpolationSearchLoop arr target 0 (arr.size - 1) (by omega)

/-- Index returned by interpolation search (`none` corresponds to `-1` in `paper.md:206-207`). -/
@[expose] def interpolationSearch (arr : Array ℤ) (target : ℤ) : Option ℕ :=
  (interpolationSearchWithSteps arr target).1

/-- Number of probes performed by interpolation search. -/
@[expose] def interpolationSearchSteps (arr : Array ℤ) (target : ℤ) : ℕ :=
  (interpolationSearchWithSteps arr target).2

@[simp] theorem interpolationSearchWithSteps_empty (target : ℤ) :
    interpolationSearchWithSteps #[] target = (none, 0) := rfl

@[simp] theorem interpolationSearch_empty (target : ℤ) :
    interpolationSearch #[] target = none := rfl

@[simp] theorem interpolationSearchSteps_empty (target : ℤ) :
    interpolationSearchSteps #[] target = 0 := rfl

/-- On any nonempty array, `interpolationSearchSteps` equals the loop step count on
`[0, arr.size - 1]`. -/
theorem interpolationSearchSteps_eq_loop {arr : Array ℤ} (hne : arr.size ≠ 0) (target : ℤ) :
    interpolationSearchSteps arr target =
      (interpolationSearchLoop arr target 0 (arr.size - 1) (by omega)).2 := by
  unfold interpolationSearchSteps interpolationSearchWithSteps
  rw [dite_eq_right hne]

/-! ### Clean single-step equation lemmas for `interpolationSearchLoop` -/

/-- When `right < left`, `interpolationSearchLoop` exits immediately with `(none, 0)`. -/
theorem interpolationSearchLoop_of_gt {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hgt : ¬ left ≤ right) :
    interpolationSearchLoop arr target left right hright = (none, 0) := by
  rw [interpolationSearchLoop, dite_eq_right hgt]

/-- When `target` lies outside `[arr[left], arr[right]]`, the loop exits with `(none, 0)`. -/
theorem interpolationSearchLoop_of_not_range {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : ¬ (arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)) :
    interpolationSearchLoop arr target left right hright = (none, 0) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_right hrange]

/-- When `arr[left] = arr[right]` and `target` lies in range, the guard returns `(some left, 1)`. -/
theorem interpolationSearchLoop_of_eq_ends {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)
    (heq : ¬ arr[left]'(by omega) < arr[right]'hright) :
    interpolationSearchLoop arr target left right hright = (some left, 1) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_left hrange, dite_eq_right heq]

/-- Single-step hit equation for `interpolationSearchLoop`. -/
theorem interpolationSearchLoop_of_hit {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)
    (hlt : arr[left]'(by omega) < arr[right]'hright)
    (hpos : arr[interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright)
      target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) = target) :
    interpolationSearchLoop arr target left right hright =
      (some (interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright) target),
        1) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_left hrange, dite_eq_left hlt]
  simp only [hpos, ↓reduceIte]

/-- Single-step undershoot (`arr[pos] < target`) equation for `interpolationSearchLoop`. -/
theorem interpolationSearchLoop_of_lt {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)
    (hlt : arr[left]'(by omega) < arr[right]'hright)
    (hpos : arr[interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright)
      target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) < target) :
    let pos := interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright) target
    let res := interpolationSearchLoop arr target (pos + 1) right hright
    interpolationSearchLoop arr target left right hright = (res.1, res.2 + 1) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_left hrange, dite_eq_left hlt]
  have hne : arr[interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright)
      target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) ≠ target :=
    ne_of_lt hpos
  simp only [hne, ↓reduceIte, hpos]

/-- Single-step overshoot (`target < arr[pos]` with `left < pos`) equation. -/
theorem interpolationSearchLoop_of_gt_pos {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)
    (hlt : arr[left]'(by omega) < arr[right]'hright)
    (hpos : target < arr[interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega))
    (hpl : left < interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target) :
    let pos := interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright) target
    let res := interpolationSearchLoop arr target left (pos - 1)
      (by have := interpolationProbe_bounds hlr hrange.2 hlt; omega)
    interpolationSearchLoop arr target left right hright = (res.1, res.2 + 1) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_left hrange, dite_eq_left hlt]
  have hne : arr[interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright)
      target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) ≠ target :=
    ne_of_gt hpos
  have hnotlt : ¬ arr[interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) <
      target := not_lt_of_gt hpos
  simp only [hne, ↓reduceIte, hnotlt, hpl, ↓reduceDIte]

/-- Single-step overshoot when `pos ≤ left` (unreachable on sorted arrays). -/
theorem interpolationSearchLoop_of_gt_le {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hright : right < arr.size) (hlr : left ≤ right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hright)
    (hlt : arr[left]'(by omega) < arr[right]'hright)
    (hpos : target < arr[interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega))
    (hpl : ¬ left < interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target) :
    interpolationSearchLoop arr target left right hright = (none, 1) := by
  rw [interpolationSearchLoop, dite_eq_left hlr, dite_eq_left hrange, dite_eq_left hlt]
  have hne : arr[interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hright)
      target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) ≠ target :=
    ne_of_gt hpos
  have hnotlt : ¬ arr[interpolationProbe left right (arr[left]'(by omega))
      (arr[right]'hright) target]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) <
      target := not_lt_of_gt hpos
  simp only [hne, ↓reduceIte, hnotlt, hpl, ↓reduceDIte]

/-! ### Total correctness of guarded interpolation search -/

private theorem interpolationSearchLoop_some_spec (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) {idx : ℕ}
    (hres : (interpolationSearchLoop arr target left right hright).1 = some idx) :
    left ≤ idx ∧ idx ≤ right ∧ ∃ hi : idx < arr.size, arr[idx] = target := by
  fun_induction interpolationSearchLoop arr target left right hright with
  | case1 left right hright hlr hrange hlt pos hpos_bounds v heq =>
    simp only [Option.some.injEq] at hres
    subst hres
    exact ⟨hpos_bounds.1, hpos_bounds.2, by omega, heq⟩
  | case2 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt res ih =>
    have h := ih hres
    exact ⟨by omega, h.2.1, h.2.2⟩
  | case3 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt hpl res ih =>
    have h := ih hres
    exact ⟨h.1, by omega, h.2.2⟩
  | case4 => simp at hres
  | case5 left right hright hlr hrange hlt =>
    simp only [Option.some.injEq] at hres
    subst hres
    exact ⟨le_rfl, hlr, by omega, by omega⟩
  | case6 => simp at hres
  | case7 => simp at hres

private theorem interpolationSearchLoop_none_spec (arr : Array ℤ) (hsort : IsSorted arr)
    (target : ℤ) (left right : ℕ) (hright : right < arr.size)
    (hres : (interpolationSearchLoop arr target left right hright).1 = none) :
    ∀ (i : ℕ) (hi : i < arr.size), left ≤ i → i ≤ right → arr[i] ≠ target := by
  have hmono := (isSorted_iff arr).mp hsort
  fun_induction interpolationSearchLoop arr target left right hright with
  | case1 => simp at hres
  | case2 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt res ih =>
    intro i hi hli hir hEq
    by_cases hip : i ≤ pos
    · have hle : arr[i] ≤ v := hmono i pos hi (by omega) hip
      omega
    · exact ih hres i hi (by omega) hir hEq
  | case3 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt hpl res ih =>
    intro i hi hli hir hEq
    by_cases hip : pos ≤ i
    · have hle : v ≤ arr[i] := hmono pos i (by omega) hi hip
      omega
    · exact ih hres i hi hli (by omega) hEq
  | case4 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt hpl =>
    have hpos_eq : pos = left := by omega
    have hv_eq : v = arr[left]'(by omega) := by simp [v, hpos_eq]
    omega
  | case5 => simp at hres
  | case6 left right hright hlr hrange =>
    intro i hi hli hir hEq
    have h1 : arr[left]'(by omega) ≤ arr[i] := hmono left i (by omega) hi hli
    have h2 : arr[i] ≤ arr[right]'hright := hmono i right hi hright hir
    omega
  | case7 left right hright hlr =>
    intro i _ hli hir
    omega

/-- Soundness of interpolation search: whenever `interpolationSearch arr target = some idx`,
`idx` is a valid index with `arr[idx] = target`. -/
theorem interpolationSearch_some_spec (arr : Array ℤ) (target : ℤ) {idx : ℕ}
    (hres : interpolationSearch arr target = some idx) :
    ∃ hi : idx < arr.size, arr[idx] = target := by
  unfold interpolationSearch interpolationSearchWithSteps at hres
  by_cases h0 : arr.size = 0
  · simp [h0] at hres
  · simp only [h0, ↓reduceDIte] at hres
    exact (interpolationSearchLoop_some_spec arr target 0 (arr.size - 1) (by omega) hres).2.2

/-- Completeness of interpolation search on sorted arrays: `interpolationSearch arr target = none`
iff `target` does not occur in `arr`. -/
theorem interpolationSearch_none_iff (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ) :
    interpolationSearch arr target = none ↔ ∀ (i : ℕ) (hi : i < arr.size), arr[i] ≠ target := by
  constructor
  · intro hnone i hi
    unfold interpolationSearch interpolationSearchWithSteps at hnone
    by_cases h0 : arr.size = 0
    · omega
    · simp only [h0, ↓reduceDIte] at hnone
      exact interpolationSearchLoop_none_spec arr hsort target 0 (arr.size - 1) (by omega) hnone
        i hi (Nat.zero_le i) (by omega)
  · intro hall
    cases h : interpolationSearch arr target with
    | none => rfl
    | some idx =>
      obtain ⟨hi, hEq⟩ := interpolationSearch_some_spec arr target h
      exact absurd hEq (hall idx hi)

/-- Decision correctness of interpolation search on sorted arrays: it succeeds iff `target`
occurs in `arr`. -/
theorem interpolationSearch_isSome_iff (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ) :
    (interpolationSearch arr target).isSome ↔ ∃ (i : ℕ) (hi : i < arr.size), arr[i] = target := by
  cases h : interpolationSearch arr target with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro i hi
    exact (interpolationSearch_none_iff arr hsort target).mp h i hi
  | some idx =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨idx, interpolationSearch_some_spec arr target h⟩

/-- On any sorted array, interpolation search and binary search agree on membership. -/
theorem interpolationSearch_eq_binarySearch_isSome (arr : Array ℤ) (hsort : IsSorted arr)
    (target : ℤ) :
    (interpolationSearch arr target).isSome = (binarySearch arr target).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [interpolationSearch_isSome_iff arr hsort target, binarySearch_isSome_iff arr hsort target]

/-! ### Worst-case upper bound, arithmetic-progression `O(1)` bound, and `Ω(n)` degradation -/

/-- The loop step count never exceeds the subinterval width `right + 1 - left`. -/
theorem interpolationSearchLoop_steps_le (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) :
    (interpolationSearchLoop arr target left right hright).2 ≤ right + 1 - left := by
  fun_induction interpolationSearchLoop arr target left right hright with
  | case1 => omega
  | case2 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt res ih =>
    dsimp only [res]
    omega
  | case3 left right hright hlr hrange hlt pos hpos_bounds v hne hvlt hpl res ih =>
    dsimp only [res]
    omega
  | case4 => omega
  | case5 => omega
  | case6 => omega
  | case7 => omega

/-- **Worst-case linear upper bound**: interpolation search performs at most `arr.size` probes on
any input array. -/
theorem interpolationSearchSteps_le_size (arr : Array ℤ) (target : ℤ) :
    interpolationSearchSteps arr target ≤ arr.size := by
  unfold interpolationSearchSteps interpolationSearchWithSteps
  split_ifs with h0
  · exact Nat.zero_le _
  · have h := interpolationSearchLoop_steps_le arr target 0 (arr.size - 1) (by omega)
    omega

/-- **Exact `O(1)` (`≤ 1` probe) complexity on uniformly spaced arithmetic progressions**: if
`arr[i] = a + d * i` with `d > 0`, interpolation search terminates in at most `1` probe for every
target (whether present or absent). -/
theorem interpolationSearchSteps_arithmetic_le_one (arr : Array ℤ) {a d : ℤ} (hd : 0 < d)
    (harith : ∀ (i : ℕ) (hi : i < arr.size), arr[i] = a + d * (i : ℤ)) (target : ℤ) :
    interpolationSearchSteps arr target ≤ 1 := by
  unfold interpolationSearchSteps interpolationSearchWithSteps
  split_ifs with h0
  · exact Nat.zero_le 1
  · have hr : arr.size - 1 < arr.size := by omega
    have hlr : 0 ≤ arr.size - 1 := Nat.zero_le _
    by_cases hrange : arr[0]'(by omega) ≤ target ∧ target ≤ arr[arr.size - 1]'hr
    · by_cases hlt : arr[0]'(by omega) < arr[arr.size - 1]'hr
      · have hlo_eq : arr[0]'(by omega) = a := by simpa using harith 0 (by omega)
        have hhi_eq : arr[arr.size - 1]'hr = a + d * ((arr.size - 1 : ℕ) : ℤ) :=
          harith (arr.size - 1) hr
        have hn1_pos : 0 < arr.size - 1 := by
          by_contra hle
          have h1 : arr.size - 1 = 0 := by omega
          rw [hlo_eq, hhi_eq, h1] at hlt
          simp at hlt
        set pos := interpolationProbe 0 (arr.size - 1) (arr[0]'(by omega))
          (arr[arr.size - 1]'hr) target
        have hpos_bounds := interpolationProbe_bounds hlr hrange.2 hlt
        have hpos_eq : pos = (target - a).toNat / d.toNat := by
          simp only [pos, interpolationProbe, Nat.zero_add, Nat.sub_zero, hlo_eq, hhi_eq]
          have hdiff : (a + d * ((arr.size - 1 : ℕ) : ℤ) - a).toNat = d.toNat * (arr.size - 1) := by
            have hsub : a + d * ((arr.size - 1 : ℕ) : ℤ) - a = d * ((arr.size - 1 : ℕ) : ℤ) := by
              ring
            rw [hsub]
            simpa using Int.toNat_mul (le_of_lt hd) (Int.natCast_nonneg (arr.size - 1))
          rw [hdiff, Nat.mul_div_mul_right _ _ hn1_pos]
        have hv_eq : arr[pos]'(by omega) = a + d * (pos : ℤ) := harith pos (by omega)
        have hd_cast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hd)
        have hta_nn : 0 ≤ target - a := by rw [hlo_eq] at hrange; omega
        have hmod_le : arr[pos]'(by omega) ≤ target := by
          rw [hv_eq, hpos_eq]
          have h1 : ((d.toNat * ((target - a).toNat / d.toNat) : ℕ) : ℤ) ≤
              ((target - a).toNat : ℤ) := Int.ofNat_le.mpr (Nat.mul_div_le _ _)
          rw [Nat.cast_mul, hd_cast, Int.toNat_of_nonneg hta_nn] at h1
          linarith
        rcases eq_or_lt_of_le hmod_le with heq | hvlt
        · rw [interpolationSearchLoop_of_hit hr hlr hrange hlt heq]
        · rw [interpolationSearchLoop_of_lt hr hlr hrange hlt hvlt]
          dsimp only
          have hlt_next : target < a + d * ((pos + 1 : ℕ) : ℤ) := by
            rw [hpos_eq]
            have hd_pos : 0 < d.toNat := by omega
            have hdiv_lt : (target - a).toNat < d.toNat * ((target - a).toNat / d.toNat + 1) := by
              simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (target - a).toNat hd_pos
            have h1 : ((target - a).toNat : ℤ) <
                ((d.toNat * ((target - a).toNat / d.toNat + 1) : ℕ) : ℤ) :=
              Int.ofNat_lt.mpr hdiv_lt
            rw [Nat.cast_mul, hd_cast, Int.toNat_of_nonneg hta_nn] at h1
            linarith
          by_cases hlr' : pos + 1 ≤ arr.size - 1
          · have hnotr : ¬ (arr[pos + 1]'(by omega) ≤ target ∧ target ≤ arr[arr.size - 1]'hr) := by
              intro h'
              have hnext := harith (pos + 1) (by omega)
              linarith [h'.1]
            rw [interpolationSearchLoop_of_not_range hr hlr' hnotr]
          · rw [interpolationSearchLoop_of_gt hr hlr']
      · rw [interpolationSearchLoop_of_eq_ends hr hlr hrange hlt]
    · rw [interpolationSearchLoop_of_not_range hr hlr hrange]
      exact Nat.zero_le 1

/-- Strongly non-uniform sorted array of length `n`: `#[0, 1, ..., n - 2, n²]`. Used to witness
linear `Ω(n)` degradation of interpolation search on irregular data spreads (`paper.md:76, 134,
424`). -/
@[expose] def irregularArray (n : ℕ) : Array ℤ :=
  Array.ofFn (fun i : Fin n ↦ if i.1 + 1 < n then (i.1 : ℤ) else ((n : ℤ) ^ 2))

@[simp] theorem irregularArray_size (n : ℕ) : (irregularArray n).size = n := by
  simp [irregularArray]

/-- `irregularArray n` is sorted in non-decreasing order for every `n`. -/
theorem irregularArray_isSorted (n : ℕ) : IsSorted (irregularArray n) := by
  rw [isSorted_iff]
  intro i j hi hj hij
  simp only [irregularArray, Array.size_ofFn] at hi hj
  simp only [irregularArray, Array.getElem_ofFn]
  split_ifs with hi' hj' hj'
  · exact Int.ofNat_le.mpr hij
  · nlinarith
  · omega
  · exact le_rfl

private theorem irregularArray_get_lt {n k : ℕ} (hk : k + 1 < n) :
    (irregularArray n)[k]'(by simp; omega) = (k : ℤ) := by
  simp [irregularArray, hk]

private theorem irregularArray_get_last {n : ℕ} (hn : 1 ≤ n) :
    (irregularArray n)[n - 1]'(by simp; omega) = (n : ℤ) ^ 2 := by
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  simp [irregularArray, hnot]

private theorem interpolationSearchLoop_irregular (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d k : ℕ), k ≤ n - 2 → d = n - 2 - k →
      interpolationSearchLoop (irregularArray n) ((n - 2 : ℕ) : ℤ) k (n - 1) (by simp; omega) =
        (some (n - 2), n - 1 - k) := by
  intro d
  induction d with
  | zero =>
    intro k _ hd
    have hkeq : k = n - 2 := by omega
    subst hkeq
    have hr : n - 1 < (irregularArray n).size := by simp; omega
    have hlr : n - 2 ≤ n - 1 := by omega
    have hlo : (irregularArray n)[n - 2]'(by omega) = ((n - 2 : ℕ) : ℤ) :=
      irregularArray_get_lt (by omega)
    have hhi : (irregularArray n)[n - 1]'hr = (n : ℤ) ^ 2 :=
      irregularArray_get_last (by omega)
    have hsq : ((n - 2 : ℕ) : ℤ) < (n : ℤ) ^ 2 := by
      have h1 : ((n - 2 : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (by omega)
      have h2 : (2 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
      nlinarith
    have hrange : (irregularArray n)[n - 2]'(by omega) ≤ ((n - 2 : ℕ) : ℤ) ∧
        ((n - 2 : ℕ) : ℤ) ≤ (irregularArray n)[n - 1]'hr := by
      rw [hlo, hhi]; exact ⟨le_rfl, le_of_lt hsq⟩
    have hlt : (irregularArray n)[n - 2]'(by omega) < (irregularArray n)[n - 1]'hr := by
      rw [hlo, hhi]; exact hsq
    have hpos : interpolationProbe (n - 2) (n - 1) ((irregularArray n)[n - 2]'(by omega))
        ((irregularArray n)[n - 1]'hr) ((n - 2 : ℕ) : ℤ) = n - 2 := by
      simp [interpolationProbe, hlo]
    have hhit : (irregularArray n)[interpolationProbe (n - 2) (n - 1)
        ((irregularArray n)[n - 2]'(by omega)) ((irregularArray n)[n - 1]'hr)
        ((n - 2 : ℕ) : ℤ)]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) =
        ((n - 2 : ℕ) : ℤ) := by
      simpa [hpos] using hlo
    rw [interpolationSearchLoop_of_hit hr hlr hrange hlt hhit, hpos]
    congr 1
    omega
  | succ d ih =>
    intro k hk hd
    have hr : n - 1 < (irregularArray n).size := by simp; omega
    have hlr : k ≤ n - 1 := by omega
    have hlo : (irregularArray n)[k]'(by omega) = (k : ℤ) := irregularArray_get_lt (by omega)
    have hhi : (irregularArray n)[n - 1]'hr = (n : ℤ) ^ 2 := irregularArray_get_last (by omega)
    have hsq : ((n - 2 : ℕ) : ℤ) < (n : ℤ) ^ 2 := by
      have h1 : ((n - 2 : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (by omega)
      have h2 : (2 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
      nlinarith
    have hrange : (irregularArray n)[k]'(by omega) ≤ ((n - 2 : ℕ) : ℤ) ∧
        ((n - 2 : ℕ) : ℤ) ≤ (irregularArray n)[n - 1]'hr := by
      rw [hlo, hhi]; exact ⟨Int.ofNat_le.mpr hk, le_of_lt hsq⟩
    have hlt : (irregularArray n)[k]'(by omega) < (irregularArray n)[n - 1]'hr := by
      rw [hlo, hhi]
      have hkl : (k : ℤ) ≤ ((n - 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hk
      linarith
    have hpos : interpolationProbe k (n - 1) ((irregularArray n)[k]'(by omega))
        ((irregularArray n)[n - 1]'hr) ((n - 2 : ℕ) : ℤ) = k := by
      unfold interpolationProbe
      rw [hlo, hhi]
      have h1 : (((n - 2 : ℕ) : ℤ) - (k : ℤ)).toNat = n - 2 - k := by omega
      have h2 : ((n : ℤ) ^ 2 - (k : ℤ)).toNat = n * n - k := by
        have hk_le : k ≤ n * n := by nlinarith
        have hcast : ((n * n - k : ℕ) : ℤ) = (n : ℤ) ^ 2 - (k : ℤ) := by
          rw [Nat.cast_sub hk_le, Nat.cast_mul, sq]
        rw [← hcast, Int.toNat_natCast]
      rw [h1, h2]
      have hprod : (n - 2 - k) * (n - 1 - k) < n * n - k := by
        have hle1 : n - 2 - k ≤ n - 2 := by omega
        have hle2 : n - 1 - k ≤ n - 1 := by omega
        have hmul : (n - 2 - k) * (n - 1 - k) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul hle1 hle2
        have hsub : (n - 2) * (n - 1) + k < n * n := by
          have hn2 : n = (n - 2) + 2 := by omega
          have hn1 : n - 1 = (n - 2) + 1 := by omega
          have hkn : k < n := by omega
          nlinarith
        omega
      rw [Nat.div_eq_of_lt hprod, Nat.add_zero]
    have hvlt : (irregularArray n)[interpolationProbe k (n - 1)
        ((irregularArray n)[k]'(by omega)) ((irregularArray n)[n - 1]'hr)
        ((n - 2 : ℕ) : ℤ)]'(by have := interpolationProbe_bounds hlr hrange.2 hlt; omega) <
        ((n - 2 : ℕ) : ℤ) := by
      simp only [hpos]
      rw [hlo]
      exact Int.ofNat_lt.mpr (by omega)
    rw [interpolationSearchLoop_of_lt hr hlr hrange hlt hvlt]
    rw [hpos, ih (k + 1) (by omega) (by omega)]
    congr 1
    omega

/-- **Linear `Θ(n)` degradation of interpolation search on irregular data spreads**
(`paper.md:76, 134, 424`): on `irregularArray n` (`n ≥ 2`), searching for `n - 2` succeeds at
index `n - 2` but requires exactly `n - 1` probes. -/
theorem interpolationSearchSteps_irregularArray {n : ℕ} (hn : 2 ≤ n) :
    interpolationSearchWithSteps (irregularArray n) ((n - 2 : ℕ) : ℤ) = (some (n - 2), n - 1) := by
  unfold interpolationSearchWithSteps
  simp only [irregularArray_size, show n ≠ 0 by omega, ↓reduceDIte]
  simpa using interpolationSearchLoop_irregular n hn (n - 2) 0 (by omega) (by omega)

/-! ### Structural invariance lemmas (used by the uniform `O(log log n)` analysis) -/

/-- `interpolationSearchLoop` depends only on array entries within `[left, right]`. -/
theorem interpolationSearchLoop_congr {arr₁ arr₂ : Array ℤ} {target : ℤ} {left right : ℕ}
    (hr₁ : right < arr₁.size) (hr₂ : right < arr₂.size)
    (heq : ∀ (i : ℕ) (hi₁ : i < arr₁.size) (hi₂ : i < arr₂.size),
      left ≤ i → i ≤ right → arr₁[i] = arr₂[i]) :
    interpolationSearchLoop arr₁ target left right hr₁ =
      interpolationSearchLoop arr₂ target left right hr₂ := by
  fun_induction interpolationSearchLoop arr₁ target left right hr₁ with
  | case1 left right hr₁ hlr hrange hlt pos hpos_bounds v hveq =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    have hrange₂ : arr₂[left]'(by omega) ≤ target ∧ target ≤ arr₂[right]'hr₂ := by
      rwa [← hlo, ← hhi]
    have hlt₂ : arr₂[left]'(by omega) < arr₂[right]'hr₂ := by rwa [← hlo, ← hhi]
    have hpos_eq : interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂) target =
        pos := by simp [pos, ← hlo, ← hhi]
    have hhit₂ : arr₂[interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂)
        target]'(by have := interpolationProbe_bounds hlr hrange₂.2 hlt₂; omega) = target := by
      simpa [hpos_eq, ← heq pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2] using hveq
    rw [interpolationSearchLoop_of_hit hr₂ hlr hrange₂ hlt₂ hhit₂, hpos_eq]
  | case2 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt res ih =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    have hrange₂ : arr₂[left]'(by omega) ≤ target ∧ target ≤ arr₂[right]'hr₂ := by
      rwa [← hlo, ← hhi]
    have hlt₂ : arr₂[left]'(by omega) < arr₂[right]'hr₂ := by rwa [← hlo, ← hhi]
    have hpos_eq : interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂) target =
        pos := by simp [pos, ← hlo, ← hhi]
    have hvlt₂ : arr₂[interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂)
        target]'(by have := interpolationProbe_bounds hlr hrange₂.2 hlt₂; omega) < target := by
      simpa [hpos_eq, ← heq pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2] using hvlt
    rw [interpolationSearchLoop_of_lt hr₂ hlr hrange₂ hlt₂ hvlt₂]
    rw [hpos_eq, ← ih hr₂ fun i hi₁ hi₂ hli hir ↦ heq i hi₁ hi₂ (by omega) hir]
  | case3 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt hpl res ih =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    have hrange₂ : arr₂[left]'(by omega) ≤ target ∧ target ≤ arr₂[right]'hr₂ := by
      rwa [← hlo, ← hhi]
    have hlt₂ : arr₂[left]'(by omega) < arr₂[right]'hr₂ := by rwa [← hlo, ← hhi]
    have hpos_eq : interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂) target =
        pos := by simp [pos, ← hlo, ← hhi]
    have hvgt₂ : target < arr₂[interpolationProbe left right (arr₂[left]'(by omega))
        (arr₂[right]'hr₂) target]'(by
          have := interpolationProbe_bounds hlr hrange₂.2 hlt₂; omega) := by
      have hgt : target < v := by omega
      simpa [hpos_eq, ← heq pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2] using hgt
    have hpl₂ : left < interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂)
        target := by rwa [hpos_eq]
    rw [interpolationSearchLoop_of_gt_pos hr₂ hlr hrange₂ hlt₂ hvgt₂ hpl₂]
    have hrec := ih (by omega) fun i hi₁ hi₂ hli hir ↦ heq i hi₁ hi₂ hli (by omega)
    simp only [hpos_eq, ← hrec]
    rfl
  | case4 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt hpl =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    have hrange₂ : arr₂[left]'(by omega) ≤ target ∧ target ≤ arr₂[right]'hr₂ := by
      rwa [← hlo, ← hhi]
    have hlt₂ : arr₂[left]'(by omega) < arr₂[right]'hr₂ := by rwa [← hlo, ← hhi]
    have hpos_eq : interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂) target =
        pos := by simp [pos, ← hlo, ← hhi]
    have hvgt₂ : target < arr₂[interpolationProbe left right (arr₂[left]'(by omega))
        (arr₂[right]'hr₂) target]'(by
          have := interpolationProbe_bounds hlr hrange₂.2 hlt₂; omega) := by
      have hgt : target < v := by omega
      simpa [hpos_eq, ← heq pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2] using hgt
    have hpl₂ : ¬ left < interpolationProbe left right (arr₂[left]'(by omega)) (arr₂[right]'hr₂)
        target := by rwa [hpos_eq]
    rw [interpolationSearchLoop_of_gt_le hr₂ hlr hrange₂ hlt₂ hvgt₂ hpl₂]
  | case5 left right hr₁ hlr hrange hlt =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    rw [interpolationSearchLoop_of_eq_ends hr₂ hlr (by rwa [← hlo, ← hhi]) (by rwa [← hlo, ← hhi])]
  | case6 left right hr₁ hlr hrange =>
    have hlo : arr₁[left]'(by omega) = arr₂[left]'(by omega) :=
      heq left (by omega) (by omega) le_rfl hlr
    have hhi : arr₁[right]'hr₁ = arr₂[right]'hr₂ := heq right hr₁ hr₂ hlr le_rfl
    rw [interpolationSearchLoop_of_not_range hr₂ hlr (by rwa [← hlo, ← hhi])]
  | case7 left right hr₁ hlr =>
    rw [interpolationSearchLoop_of_gt hr₂ hlr]

/-- Shifting array indices by `offset` and values by `shift` leaves the interpolation search step
count invariant. -/
theorem interpolationSearchLoop_steps_reindex {arr₁ arr₂ : Array ℤ} {target : ℤ}
    {left right offset : ℕ} {shift : ℤ}
    (hr₁ : right < arr₁.size) (hr₂ : right + offset < arr₂.size)
    (hmatch : ∀ (i : ℕ) (hi₁ : i < arr₁.size) (hi₂ : i + offset < arr₂.size),
      left ≤ i → i ≤ right → arr₂[i + offset] = arr₁[i] + shift) :
    (interpolationSearchLoop arr₂ (target + shift) (left + offset) (right + offset) hr₂).2 =
      (interpolationSearchLoop arr₁ target left right hr₁).2 := by
  fun_induction interpolationSearchLoop arr₁ target left right hr₁ with
  | case1 left right hr₁ hlr hrange hlt pos hpos_bounds v hveq =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂ := by rw [hlo, hhi]; omega
    have hlt' : arr₂[left + offset]'(by omega) < arr₂[right + offset]'hr₂ := by
      rw [hlo, hhi]; omega
    have hpos' : interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) =
        pos + offset := by
      rw [hlo, hhi, interpolationProbe_shift]
    have hhit' : arr₂[interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂)
        (target + shift)]'(by have := interpolationProbe_bounds hlr' hrange'.2 hlt'; omega) =
        target + shift := by
      simpa [hpos', hmatch pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2, v] using
        congrArg (· + shift) hveq
    rw [interpolationSearchLoop_of_hit hr₂ hlr' hrange' hlt' hhit']
  | case2 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt res ih =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂ := by rw [hlo, hhi]; omega
    have hlt' : arr₂[left + offset]'(by omega) < arr₂[right + offset]'hr₂ := by
      rw [hlo, hhi]; omega
    have hpos' : interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) =
        pos + offset := by
      rw [hlo, hhi, interpolationProbe_shift]
    have hvlt' : arr₂[interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂)
        (target + shift)]'(by have := interpolationProbe_bounds hlr' hrange'.2 hlt'; omega) <
        target + shift := by
      have hv_eq := hmatch pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2
      simpa [hpos', hv_eq, v] using add_lt_add_right hvlt shift
    rw [interpolationSearchLoop_of_lt hr₂ hlr' hrange' hlt' hvlt']
    rw [hpos', show pos + offset + 1 = pos + 1 + offset by omega]
    exact congrArg (· + 1) (ih hr₂ fun i hi₁ hi₂ hli hir ↦ hmatch i hi₁ hi₂ (by omega) hir)
  | case3 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt hpl res ih =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂ := by rw [hlo, hhi]; omega
    have hlt' : arr₂[left + offset]'(by omega) < arr₂[right + offset]'hr₂ := by
      rw [hlo, hhi]; omega
    have hpos' : interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) =
        pos + offset := by
      rw [hlo, hhi, interpolationProbe_shift]
    have hvgt' : target + shift < arr₂[interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂)
        (target + shift)]'(by have := interpolationProbe_bounds hlr' hrange'.2 hlt'; omega) := by
      have hv_eq := hmatch pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2
      have hgt : target < v := by omega
      simpa [hpos', hv_eq, v] using add_lt_add_right hgt shift
    have hpl' : left + offset < interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) := by
      rw [hpos']; omega
    rw [interpolationSearchLoop_of_gt_pos hr₂ hlr' hrange' hlt' hvgt' hpl']
    have hrec := ih (by omega) fun i hi₁ hi₂ hli hir ↦ hmatch i hi₁ hi₂ hli (by omega)
    have hsub : pos + offset - 1 = pos - 1 + offset := by omega
    simp only [hpos', hsub]
    exact congrArg (· + 1) hrec
  | case4 left right hr₁ hlr hrange hlt pos hpos_bounds v hne hvlt hpl =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂ := by rw [hlo, hhi]; omega
    have hlt' : arr₂[left + offset]'(by omega) < arr₂[right + offset]'hr₂ := by
      rw [hlo, hhi]; omega
    have hpos' : interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) =
        pos + offset := by
      rw [hlo, hhi, interpolationProbe_shift]
    have hvgt' : target + shift < arr₂[interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂)
        (target + shift)]'(by have := interpolationProbe_bounds hlr' hrange'.2 hlt'; omega) := by
      have hv_eq := hmatch pos (by omega) (by omega) hpos_bounds.1 hpos_bounds.2
      have hgt : target < v := by omega
      simpa [hpos', hv_eq, v] using add_lt_add_right hgt shift
    have hpl' : ¬ left + offset < interpolationProbe (left + offset) (right + offset)
        (arr₂[left + offset]'(by omega)) (arr₂[right + offset]'hr₂) (target + shift) := by
      rw [hpos']; omega
    rw [interpolationSearchLoop_of_gt_le hr₂ hlr' hrange' hlt' hvgt' hpl']
  | case5 left right hr₁ hlr hrange hlt =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂ := by rw [hlo, hhi]; omega
    have hlt' : ¬ arr₂[left + offset]'(by omega) < arr₂[right + offset]'hr₂ := by
      rw [hlo, hhi]; omega
    rw [interpolationSearchLoop_of_eq_ends hr₂ hlr' hrange' hlt']
  | case6 left right hr₁ hlr hrange =>
    have hlr' : left + offset ≤ right + offset := by omega
    have hlo : arr₂[left + offset]'(by omega) = arr₁[left]'(by omega) + shift :=
      hmatch left (by omega) (by omega) le_rfl hlr
    have hhi : arr₂[right + offset]'hr₂ = arr₁[right]'hr₁ + shift :=
      hmatch right hr₁ hr₂ hlr le_rfl
    have hrange' : ¬ (arr₂[left + offset]'(by omega) ≤ target + shift ∧
        target + shift ≤ arr₂[right + offset]'hr₂) := by rw [hlo, hhi]; omega
    rw [interpolationSearchLoop_of_not_range hr₂ hlr' hrange']
  | case7 left right hr₁ hlr =>
    rw [interpolationSearchLoop_of_gt hr₂ (by omega)]

/-! ### Formalization Notes witnesses & Section 2–3 examples -/

/-- Formalization Note witness (`paper.md:96-97, 190-192`): on the sorted singleton array `#[5]`
with `target = 5`, the Java `while` condition holds at `left = 0, right = 0` while the unguarded
denominator `arr[right] - arr[left]` equals `0`; guarded `interpolationSearch` succeeds in `1`
probe. -/
theorem interpolationSearch_unguarded_denom_zero_singleton :
    let arr : Array ℤ := #[5]
    IsSorted arr ∧
      arr[0] ≤ (5 : ℤ) ∧ (5 : ℤ) ≤ arr[0] ∧ arr[0] - arr[0] = 0 ∧
      interpolationSearchWithSteps arr 5 = (some 0, 1) := by
  refine ⟨isSorted_of_list_pairwise [5] (by decide), le_rfl, le_rfl, sub_self 5, ?_⟩
  unfold interpolationSearchWithSteps
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self]
  exact interpolationSearchLoop_of_eq_ends (by decide) le_rfl ⟨le_rfl, le_rfl⟩ (lt_irrefl _)

/-- Formalization Note witness (`paper.md:96-97, 190-192`): on the sorted non-singleton duplicate
array `#[5, 5]` with `target = 5`, the Java `while` condition holds with `left < right` while the
unguarded denominator `arr[right] - arr[left]` equals `0`; guarded `interpolationSearch` succeeds
in `1` probe. -/
theorem interpolationSearch_unguarded_denom_zero_dup :
    let arr : Array ℤ := #[5, 5]
    IsSorted arr ∧
      (0 : ℕ) < 1 ∧ arr[0] ≤ (5 : ℤ) ∧ (5 : ℤ) ≤ arr[1] ∧ arr[1] - arr[0] = 0 ∧
      interpolationSearchWithSteps arr 5 = (some 0, 1) := by
  refine ⟨isSorted_of_list_pairwise [5, 5] (by decide), Nat.zero_lt_one, le_rfl, le_rfl,
    sub_self 5, ?_⟩
  unfold interpolationSearchWithSteps
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceDIte, Nat.add_one_sub_one]
  exact interpolationSearchLoop_of_eq_ends (by decide) (by decide) ⟨le_rfl, le_rfl⟩ (lt_irrefl _)

/-- Formalization Note witness (`paper.md:94-96`): in Section 2's Java listing, `high = arr.length
- 1` evaluates to `-1` on an empty array, so checking `value >= array[low] && value <= array[high]`
before `low <= high` indexes out of bounds (`high < 0`). -/
theorem section2_interpolationSearch_guard_order_empty :
    let arr : Array ℤ := #[]
    ((arr.size : ℤ) - 1 < 0) ∧ interpolationSearchWithSteps arr 0 = (none, 0) :=
  ⟨by decide, rfl⟩

/-- Section 2 Java example (`paper.md:82-83`): searching `{1, 2, 3, 4, 5, 6, 7, 8, 9}` for `8`
returns index `7` in `1` probe. -/
theorem section2_interpolationSearch_example :
    let arr : Array ℤ := #[1, 2, 3, 4, 5, 6, 7, 8, 9]
    IsSorted arr ∧ interpolationSearchWithSteps arr 8 = (some 7, 1) := by
  refine ⟨isSorted_of_list_pairwise [1, 2, 3, 4, 5, 6, 7, 8, 9] (by decide), ?_⟩
  unfold interpolationSearchWithSteps
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceDIte, Nat.add_one_sub_one]
  rw [interpolationSearchLoop_of_hit (by decide) (by decide) ⟨by decide, by decide⟩
    (by decide) (by decide)]
  decide

/-- Section 3 Java example (`paper.md:220-223`): searching `{1, 3, 5, 7, 9, 11, 13, 15, 17, 19,
21}` for `13` returns index `6` in `1` probe. -/
theorem section3_interpolationSearch_example :
    let arr : Array ℤ := #[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]
    IsSorted arr ∧ interpolationSearchWithSteps arr 13 = (some 6, 1) := by
  refine ⟨isSorted_of_list_pairwise [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] (by decide), ?_⟩
  unfold interpolationSearchWithSteps
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceDIte, Nat.add_one_sub_one]
  rw [interpolationSearchLoop_of_hit (by decide) (by decide) ⟨by decide, by decide⟩
    (by decide) (by decide)]
  decide

end Papers.arxiv_2311_07826
