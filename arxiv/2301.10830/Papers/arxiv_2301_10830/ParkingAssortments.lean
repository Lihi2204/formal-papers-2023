module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer J. Franks, Pamela E. Harris,
   Kimberly Harry, Jan Kretschmann, Megan Vance, "Counting Parking Sequences and Parking
   Assortments Through Permutations", arXiv:2301.10830, https://arxiv.org/abs/2301.10830.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10830.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Enumeration of Parking Assortments by Outcome Permutation

Formalization of Sections 1 and 3 (parking assortment results) of *Counting Parking Sequences and
Parking Assortments Through Permutations* (`arXiv:2301.10830`), proved under standard Lean axioms:
Figure 2, Lemma 2 (`PS_2(y) = PA_2(y)`), the right-to-left alternating run partition of
`T(σ_i)` (Definition 4), single-car preference-set intervals and counts (Theorem 2), fiber and
total enumeration (Theorem 3, Corollary 2), Examples 3 and 4, and Table 1.

## Source correspondence

* Section 1 (`\label{fig:pa not ps}`, `main.tex` lines 235–270).
* Section 3 (`\label{lemma:equal}`, `main.tex` lines 433–653).
-/

public section

namespace Papers.arxiv_2301_10830

open Combinatorics

/-! ### Figure 2 and Lemma 2 (`n = 2`) -/

section Figure2AndLemma2

/-- Figure 2: for `y = ![1, 2, 1]`, `(1, 0, 0)` is not a parking sequence. -/
theorem figure2_notMem_parkingSequences :
    (![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∉
      parkingSequences (![1, 2, 1] : Fin 3 → ℕ) :=
  notMem_parkingSequences_collision_fin3

/-- Figure 2: for `y = ![1, 2, 1]`, `(1, 0, 0)` is a parking assortment. -/
theorem figure2_mem_parkingAssortments :
    (![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∈
      parkingAssortments (![1, 2, 1] : Fin 3 → ℕ) :=
  mem_parkingAssortments_witness_fin3

/-- Figure 2: under the parking assortment rule for `y = ![1, 2, 1]` and `(1, 0, 0)`, cars park
at spots `![some 1, some 2, some 0]`. -/
theorem figure2_parkingAssortOutcome :
    parkingAssortOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] =
      ![some ⟨1, by decide⟩, some ⟨2, by decide⟩, some ⟨0, by decide⟩] :=
  parkingAssortOutcome_witness_fin3

/-- Figure 2: the spatial order permutation for `y = ![1, 2, 1]` and `(1, 0, 0)` is
`![2, 0, 1]`. -/
theorem figure2_parkingAssortOrderPerm :
    (fun j : Fin 3 ↦ parkingAssortOrderPerm isParkingAssortment_witness_fin3 j) = ![2, 0, 1] :=
  parkingAssortOrderPerm_witness_fin3

private lemma parkingAssortOccupiedBefore_fin2_one (y : Fin 2 → ℕ)
    (x : Fin 2 → Fin (∑ i, y i)) {p : Fin (∑ i, y i)}
    (h0 : parkingAssortOutcome y x 0 = some p) :
    parkingAssortOccupiedBefore y x 1 = carSpots p (y 0) := by
  ext s; simp only [mem_parkingAssortOccupiedBefore]
  refine ⟨fun ⟨k, hkt, q, hkq, hsq⟩ ↦ ?_, fun hs ↦ ⟨0, by decide, p, h0, hs⟩⟩
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hkt))
  rw [h0, Option.some.injEq] at hkq; exact hkq ▸ hsq

private lemma parkingSeqOccupiedBefore_fin2_one (y : Fin 2 → ℕ)
    (x : Fin 2 → Fin (∑ i, y i)) {p : Fin (∑ i, y i)}
    (h0 : parkingSeqOutcome y x 0 = some p) :
    parkingSeqOccupiedBefore y x 1 = carSpots p (y 0) := by
  ext s; simp only [mem_parkingSeqOccupiedBefore]
  refine ⟨fun ⟨k, hkt, q, hkq, hsq⟩ ↦ ?_, fun hs ↦ ⟨0, by decide, p, h0, hs⟩⟩
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hkt))
  rw [h0, Option.some.injEq] at hkq; exact hkq ▸ hsq

private lemma parkingAssortOutcome_fin2_zero (y : Fin 2 → ℕ) {x : Fin 2 → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) :
    parkingAssortOutcome y x 0 = some (x 0) ∧ (x 0).1 + y 0 ≤ y 0 + y 1 := by
  have hsum : ∑ i : Fin 2, y i = y 0 + y 1 := Fin.sum_univ_two y
  have h0_occ : parkingAssortOccupiedBefore y x 0 = ∅ := by
    rw [parkingAssortOccupiedBefore_def, Fin.val_zero, parkingAssortOccupiedPrefix_zero]
  have h0 := parkingAssortOutcome_eq_some_iff.mp (Option.some_get (hx.isSome 0)).symm
  rw [h0_occ] at h0
  have hle : (x 0).1 + y 0 ≤ y 0 + y 1 := by
    have : (x 0).1 ≤ ((parkingAssortOutcome y x 0).get (hx.isSome 0)).1 := h0.1; omega
  rw [parkingAssortOutcome_def, h0_occ]
  exact ⟨firstFittingSpot_of_disjoint (by omega) disjoint_bot_right, hle⟩

/-- Two-car case split from Lemma 2: any `Fin 2` parking assortment `x` satisfies either
`(x 0).1 = 0 ∧ (x 1).1 ≤ y 0` (Case 1) or `(x 0).1 = y 1 ∧ (x 1).1 = 0` (Case 2). -/
theorem isParkingAssortment_fin2_cases {y : Fin 2 → ℕ} {x : Fin 2 → Fin (∑ i, y i)}
    (hx : IsParkingAssortment y x) :
    ((x 0).1 = 0 ∧ (x 1).1 ≤ y 0) ∨ ((x 0).1 = y 1 ∧ (x 1).1 = 0) := by
  have hy0 := hx.pos 0; have hy1 := hx.pos 1
  have hsum : ∑ i : Fin 2, y i = y 0 + y 1 := Fin.sum_univ_two y
  obtain ⟨h0_out, _⟩ := parkingAssortOutcome_fin2_zero y hx
  let p₁ := (parkingAssortOutcome y x 1).get (hx.isSome 1)
  obtain ⟨hx1p1, _, hp1_disj, _⟩ :=
    parkingAssortOutcome_eq_some_iff.mp (Option.some_get (hx.isSome 1)).symm
  rw [parkingAssortOccupiedBefore_fin2_one y x h0_out] at hp1_disj
  have hnot : ¬ ((x 0).1 < p₁.1 + y 1 ∧ p₁.1 < (x 0).1 + y 0) := fun ⟨_, _⟩ ↦ by
    let s : Fin (∑ i, y i) := ⟨max (x 0).1 p₁.1, by omega⟩
    have hs1 : s ∈ carSpots p₁ (y 1) := mem_carSpots.mpr
      (by change p₁.1 ≤ max (x 0).1 p₁.1 ∧ max (x 0).1 p₁.1 < p₁.1 + y 1; omega)
    have hs0 : s ∈ carSpots (x 0) (y 0) := mem_carSpots.mpr
      (by change (x 0).1 ≤ max (x 0).1 p₁.1 ∧ max (x 0).1 p₁.1 < (x 0).1 + y 0; omega)
    exact Finset.disjoint_left.mp hp1_disj hs1 hs0
  have h1 := hx1p1
  rcases Nat.eq_zero_or_pos (x 0).1 with hzero | hpos
  · exact Or.inl ⟨hzero, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Lemma 2: for `n = 2`, a preference tuple is a parking sequence if and only if it is a
parking assortment. -/
theorem isParkingSequence_iff_isParkingAssortment_fin2 {y : Fin 2 → ℕ}
    {x : Fin 2 → Fin (∑ i, y i)} :
    IsParkingSequence y x ↔ IsParkingAssortment y x := by
  refine ⟨IsParkingSequence.isParkingAssortment, fun hx ↦ ?_⟩
  have hy0 := hx.pos 0; have hy1 := hx.pos 1
  have hsum : ∑ i : Fin 2, y i = y 0 + y 1 := Fin.sum_univ_two y
  have h0_occ : parkingSeqOccupiedBefore y x 0 = ∅ := by
    rw [parkingSeqOccupiedBefore_def, Fin.val_zero, parkingSeqOccupiedPrefix_zero]
  have h0_out : parkingSeqOutcome y x 0 = some (x 0) := by
    have hle := (parkingAssortOutcome_fin2_zero y hx).2
    rw [parkingSeqOutcome_def, h0_occ, parkingSeqSpot?_eq_some_iff]
    exact ⟨firstAvailableSpot_of_notMem (by simp), by omega, disjoint_bot_right⟩
  refine isParkingSequence_iff.mpr ⟨hx.pos, fun i ↦ ?_⟩
  rcases isParkingAssortment_fin2_cases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · have h1_out : parkingSeqOutcome y x 1 = some ⟨y 0, by omega⟩ := by
      rw [parkingSeqOutcome_def, parkingSeqOccupiedBefore_fin2_one y x h0_out,
        parkingSeqSpot?_eq_some_iff_full]
      refine ⟨Fin.le_def.mpr hx1, ?_, fun s _ hslt ↦ ?_, by change y 0 + y 1 ≤ ∑ k, y k; omega,
        (disjoint_carSpots_of_le (by change (x 0).1 + y 0 ≤ y 0; omega)).symm⟩
      · rw [mem_carSpots]; change ¬ ((x 0).1 ≤ y 0 ∧ y 0 < (x 0).1 + y 0); omega
      · rw [mem_carSpots]; have hslt' : s.1 < y 0 := hslt; omega
    fin_cases i <;> simp [h0_out, h1_out]
  · have h1_out : parkingSeqOutcome y x 1 = some ⟨0, by omega⟩ := by
      rw [parkingSeqOutcome_def, parkingSeqOccupiedBefore_fin2_one y x h0_out,
        parkingSeqSpot?_eq_some_iff_full]
      refine ⟨Fin.le_def.mpr (by change (x 1).1 ≤ 0; omega), ?_, fun s _ hslt ↦ ?_,
        by change 0 + y 1 ≤ ∑ k, y k; omega,
        disjoint_carSpots_of_le (by change 0 + y 1 ≤ (x 0).1; omega)⟩
      · rw [mem_carSpots]; change ¬ ((x 0).1 ≤ 0 ∧ 0 < (x 0).1 + y 0); omega
      · have : s.1 < 0 := hslt; omega
    fin_cases i <;> simp [h0_out, h1_out]

/-- Lemma 2: for two cars `y : Fin 2 → ℕ`, `parkingSequences y = parkingAssortments y`. -/
theorem parkingSequences_eq_parkingAssortments_fin2 (y : Fin 2 → ℕ) :
    parkingSequences y = parkingAssortments y := by
  ext x; simp only [mem_parkingSequences, mem_parkingAssortments,
    isParkingSequence_iff_isParkingAssortment_fin2]

end Figure2AndLemma2

/-! ### Alternating run partition of `T(σ_i)` (Definition 4) -/

section AltRuns

private lemma partialSpotSum_add_sum_Ico {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    {l r : Fin n} (hlr : l ≤ r) :
    partialSpotSum y σ l + ∑ k ∈ Finset.Ico l r, y (σ k) = partialSpotSum y σ r := by
  rw [partialSpotSum_def, partialSpotSum_def, ← Finset.sum_union]
  · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico, Fin.lt_def,
      Fin.le_def]; omega
  · exact Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Iio, Finset.mem_Ico, Fin.lt_def, Fin.le_def] at hk1 hk2; omega

private lemma partialSpotSum_le_and_lt_of_mem_carSpots {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n)) {l k r : Fin n} (hlk : l ≤ k) (hkr : k < r)
    {s : Fin (∑ t, y t)} (hs : s ∈ carSpots (partialSpotFin hy σ k) (y (σ k))) :
    partialSpotSum y σ l ≤ s.1 ∧ s.1 < partialSpotSum y σ r := by
  obtain ⟨hs1, hs2⟩ := mem_carSpots.mp hs; rw [val_partialSpotFin] at hs1 hs2
  have := (partialSpotSum_strictMono hy σ).monotone hlk
  have := partialSpotSum_add_sum_Ico y σ (le_of_lt hkr)
  have : y (σ k) ≤ ∑ t ∈ Finset.Ico k r, y (σ t) :=
    Finset.single_le_sum (f := fun t ↦ y (σ t)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨le_rfl, hkr⟩)
  omega

private lemma le_and_lt_of_mem_carSpots_bounds {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {l k r : Fin n} {s : Fin (∑ t, y t)}
    (hs : s ∈ carSpots (partialSpotFin hy σ k) (y (σ k)))
    (hsl : partialSpotSum y σ l ≤ s.1) (hsr : s.1 < partialSpotSum y σ r) :
    l ≤ k ∧ k < r := by
  obtain ⟨hs1, hs2⟩ := mem_carSpots.mp hs; rw [val_partialSpotFin] at hs1 hs2
  refine ⟨by_contra fun hnot ↦ ?_, by_contra fun hnot ↦ ?_⟩
  · have hkl : k < l := lt_of_not_ge hnot
    have := partialSpotSum_add_sum_Ico y σ (le_of_lt hkl)
    have : y (σ k) ≤ ∑ t ∈ Finset.Ico k l, y (σ t) :=
      Finset.single_le_sum (f := fun t ↦ y (σ t)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨le_rfl, hkl⟩)
    omega
  · have := (partialSpotSum_strictMono hy σ).monotone (le_of_not_gt hnot); omega

private def runBounds (p : ℕ → Bool) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | t + 1 => match runBounds p t with
    | (l, r) :: bs =>
      if p t = p (r - 1) then (l, t + 1) :: bs else (t, t + 1) :: (l, r) :: bs
    | [] => [(0, 1)]

private lemma runBounds_head (p : ℕ → Bool) {t : ℕ} (ht : 0 < t) :
    ∃ l bs, runBounds p t = (l, t) :: bs := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · exact ⟨0, [], rfl⟩
    · obtain ⟨l, bs, hrb⟩ := ih ht'; rw [runBounds, hrb]; dsimp only
      split_ifs <;> exact ⟨_, _, rfl⟩

private lemma runBounds_spec (p : ℕ → Bool) (t : ℕ) :
    (∀ b ∈ runBounds p t, b.1 < b.2 ∧ b.2 ≤ t ∧ ∀ u, b.1 ≤ u → u < b.2 → p u = p (b.2 - 1)) ∧
      (∀ b, (runBounds p t).getLast? = some b → b.1 = 0) ∧
      (∀ idx b c, (runBounds p t)[idx]? = some b → (runBounds p t)[idx + 1]? = some c →
        c.2 = b.1 ∧ p (b.2 - 1) ≠ p (c.2 - 1)) := by
  induction t with
  | zero => simp [runBounds]
  | succ t ih =>
    obtain ⟨ih_mem, ih_last, ih_adj⟩ := ih
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun idx b c _ hc ↦ by simp [runBounds] at hc⟩
      · obtain rfl : b = (0, 1) := by simpa [runBounds] using hb
        exact ⟨Nat.zero_lt_one, le_rfl, fun u hu1 hu2 ↦ by simp [show u = 0 by omega]⟩
      · simp only [runBounds, List.getLast?_singleton, Option.some.injEq] at hb; rw [← hb]
    · obtain ⟨l, bs, hrb⟩ := runBounds_head p ht'
      have hstep : runBounds p (t + 1) =
          if p t = p (t - 1) then (l, t + 1) :: bs else (t, t + 1) :: (l, t) :: bs := by
        rw [runBounds, hrb]
      have hhl := ih_mem (l, t) (by rw [hrb]; simp)
      rw [hstep]; split_ifs with heq
      · refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_, fun idx b c hb hc ↦ ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc_bs
          · refine ⟨by omega, le_rfl, fun u hu1 hu2 ↦ ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu2) with hlt | rfl
            · exact (hhl.2.2 u hu1 hlt).trans heq.symm
            · rfl
          · have hc' := ih_mem c (hrb ▸ List.mem_cons_of_mem _ hc_bs)
            exact ⟨hc'.1, hc'.2.1.trans (Nat.le_succ _), hc'.2.2⟩
        · cases bs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hb
            exact hb ▸ ih_last (l, t) (by rw [hrb]; rfl)
          | cons b₁ bs₁ =>
            simp only [List.getLast?_cons_cons] at hb
            exact ih_last b (by rw [hrb]; simpa using hb)
        · cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hb hc
            subst hb; simpa [heq] using ih_adj 0 (l, t) c (by rw [hrb]; rfl) (hrb ▸ hc)
          | succ m =>
            simp only [List.getElem?_cons_succ] at hb hc
            exact ih_adj (m + 1) b c (hrb ▸ hb) (hrb ▸ hc)
      · refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_, fun idx b c hb hc ↦ ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc_rest
          · exact ⟨by omega, le_rfl, fun u hu1 hu2 ↦ by
              have : u = t := by omega
              subst this; rfl⟩
          · have hc' := ih_mem c (hrb ▸ hc_rest)
            exact ⟨hc'.1, hc'.2.1.trans (Nat.le_succ _), hc'.2.2⟩
        · simp only [List.getLast?_cons_cons] at hb; exact ih_last b (hrb ▸ hb)
        · cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hb hc
            subst hb; subst hc; exact ⟨rfl, heq⟩
          | succ m =>
            simp only [List.getElem?_cons_succ] at hb hc
            exact ih_adj m b c (hrb ▸ hb) (hrb ▸ hc)

private lemma runBounds_mem {p : ℕ → Bool} {t : ℕ} {b : ℕ × ℕ} (hb : b ∈ runBounds p t) :
    b.1 < b.2 ∧ b.2 ≤ t ∧ ∀ u, b.1 ≤ u → u < b.2 → p u = p (b.2 - 1) := (runBounds_spec p t).1 b hb

private lemma runBounds_ne_nil_of_pos (p : ℕ → Bool) {t : ℕ} (ht : 0 < t) : runBounds p t ≠ [] := by
  obtain ⟨l, bs, h⟩ := runBounds_head p ht; rw [h]; simp

private lemma runBounds_head_snd {p : ℕ → Bool} {t : ℕ} (ht : 0 < t)
    (hidx : 0 < (runBounds p t).length) : (runBounds p t)[0].2 = t := by
  obtain ⟨l, bs, h⟩ := runBounds_head p ht; simp [h]

private lemma runBounds_getLast_fst {p : ℕ → Bool} {t : ℕ} (hidx : 0 < (runBounds p t).length) :
    (runBounds p t)[(runBounds p t).length - 1].1 = 0 := by
  refine (runBounds_spec p t).2.1 _ ?_
  rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos hidx), List.getLast_eq_getElem]

private lemma runBounds_adj {p : ℕ → Bool} {t idx : ℕ} (h : idx + 1 < (runBounds p t).length) :
    (runBounds p t)[idx + 1].2 = (runBounds p t)[idx].1 ∧
      p ((runBounds p t)[idx].2 - 1) ≠ p ((runBounds p t)[idx + 1].2 - 1) :=
  (runBounds_spec p t).2.2 idx _ _
    (List.getElem?_eq_getElem (Nat.lt_of_succ_lt h)) (List.getElem?_eq_getElem h)

private lemma runBounds_getElem_snd_le_fst {p : ℕ → Bool} {t a b : ℕ} (hab : a < b)
    (hb : b < (runBounds p t).length) : (runBounds p t)[b].2 ≤ (runBounds p t)[a].1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hadj := (runBounds_adj hb).1
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · have := ih hlt (Nat.lt_of_succ_lt hb)
      have := (runBounds_mem (List.getElem_mem (Nat.lt_of_succ_lt hb))).1; omega
    · exact hadj.le

private lemma runBounds_mem_alt_bool (p : ℕ → Bool) {t : ℕ} (ht : 0 < t) {idx x : ℕ}
    (hidx : idx < (runBounds p t).length) (hx1 : (runBounds p t)[idx].1 ≤ x)
    (hx2 : x < (runBounds p t)[idx].2) :
    p x = if idx % 2 = 0 then p (t - 1) else !(p (t - 1)) := by
  have halt : ∀ idx (h : idx < (runBounds p t).length),
      p ((runBounds p t)[idx].2 - 1) = if idx % 2 = 0 then p (t - 1) else !(p (t - 1)) := by
    intro idx h; induction idx with
    | zero => rw [runBounds_head_snd ht h]; simp
    | succ idx ih =>
      have ih' := ih (Nat.lt_of_succ_lt h); have hne := (runBounds_adj h).2; rw [ih'] at hne
      cases hp : p (t - 1) <;> cases hq : p ((runBounds p t)[idx + 1].2 - 1) <;>
        simp_all [Nat.add_mod]
  exact ((runBounds_mem (List.getElem_mem hidx)).2.2 x hx1 hx2).trans (halt idx hidx)

private lemma runBounds_prefix_cover (p : ℕ → Bool) {t : ℕ} (ht : 0 < t) {m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ (runBounds p t).length) (x : ℕ) :
    ((runBounds p t)[m - 1].1 ≤ x ∧ x < t) ↔
      ∃ idx, ∃ (_ : idx < m), (runBounds p t)[idx].1 ≤ x ∧ x < (runBounds p t)[idx].2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hsnd := runBounds_head_snd ht hm
      exact ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, hx.1, by omega⟩, fun ⟨idx, hidx, hx1, hx2⟩ ↦ by
        obtain rfl : idx = 0 := by omega
        exact ⟨hx1, by omega⟩⟩
    | succ m =>
      have ih' := ih (Nat.succ_pos m) (Nat.le_of_succ_le hm)
      have hm1 : m + 1 < (runBounds p t).length := hm
      have hadj := (runBounds_adj hm1).1
      obtain ⟨hlt_b, _, _⟩ := runBounds_mem (List.getElem_mem hm1)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
      · by_cases hsplit : x < (runBounds p t)[m + 1].2
        · exact ⟨m + 1, Nat.lt_succ_self _, hx1, hsplit⟩
        · obtain ⟨idx, hidx, h1, h2⟩ := ih'.mp ⟨by omega, hx2⟩
          exact ⟨idx, Nat.lt_succ_of_lt hidx, h1, h2⟩
      · rintro ⟨idx, hidx, hx1, hx2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
        · obtain ⟨h1, h2⟩ := ih'.mpr ⟨idx, hlt, hx1, hx2⟩; exact ⟨by omega, h2⟩
        · exact ⟨hx1, by omega⟩

private lemma runBounds_exists_idx (p : ℕ → Bool) {t x : ℕ} (hx : x < t) :
    ∃ idx, ∃ (_ : idx < (runBounds p t).length),
      (runBounds p t)[idx].1 ≤ x ∧ x < (runBounds p t)[idx].2 := by
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  have hlen : 0 < (runBounds p t).length := List.length_pos_of_ne_nil (runBounds_ne_nil_of_pos p ht)
  refine (runBounds_prefix_cover p ht hlen le_rfl x).mp ⟨?_, hx⟩
  rw [runBounds_getLast_fst hlen]; exact Nat.zero_le x

private def isBetaNat {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) : Bool :=
  if hk : k < n then decide (σ ⟨k, hk⟩ < σ i) else false

private def isRightBeta {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  if hi : i.1 = 0 then false else decide (σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi) i.2⟩ < σ i)

private lemma isRightBeta_eq_isBetaNat {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : i.1 ≠ 0) : isRightBeta σ i = isBetaNat σ i (i.1 - 1) := by
  have hlt : i.1 - 1 < n := Nat.lt_trans (Nat.pred_lt hi) i.2
  simp [isRightBeta, isBetaNat, hi, hlt]

private def boundsFinList (n : ℕ) (b : ℕ × ℕ) : List (Fin n) :=
  (List.finRange n).reverse.filter fun k ↦ b.1 ≤ k.1 ∧ k.1 < b.2

private lemma mem_boundsFinList {n : ℕ} {b : ℕ × ℕ} {k : Fin n} :
    k ∈ boundsFinList n b ↔ b.1 ≤ k.1 ∧ k.1 < b.2 := by simp [boundsFinList]

/-- Right-to-left partition of `T(σ_i) = σ_0 ... σ_{i-1}` into maximal contiguous alternating runs
of `< σ i` (`β`-runs) and `> σ i` (`α`-runs) (Definition 4). -/
def prefixAltRuns {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : List (List (Fin n)) :=
  (runBounds (isBetaNat σ i) i.1).map (boundsFinList n)

/-- At `i.1 = 0`, `T(σ_0)` is empty so `prefixAltRuns σ i = []`. -/
theorem prefixAltRuns_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0) :
    prefixAltRuns σ i = [] := by simp [prefixAltRuns, hi, runBounds]

private def runAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (idx : ℕ) : Finset (Fin n) :=
  ((runBounds (isBetaNat σ i) i.1)[idx]?).elim ∅
    fun b ↦ Finset.univ.filter fun k : Fin n ↦ b.1 ≤ k.1 ∧ k.1 < b.2

private lemma mem_runAt_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {idx : ℕ} {k : Fin n} :
    k ∈ runAt σ i idx ↔
      ∃ (hidx : idx < (runBounds (isBetaNat σ i) i.1).length),
        (runBounds (isBetaNat σ i) i.1)[idx].1 ≤ k.1 ∧
          k.1 < (runBounds (isBetaNat σ i) i.1)[idx].2 := by
  simp only [runAt]; cases h : (runBounds (isBetaNat σ i) i.1)[idx]? with
  | none =>
    simp only [Option.elim_none, Finset.notMem_empty, false_iff]
    rintro ⟨hidx, _⟩; rw [List.getElem?_eq_getElem hidx] at h; cases h
  | some b =>
    obtain ⟨hidx, hbeq⟩ := List.getElem?_eq_some_iff.mp h
    simp only [Option.elim_some, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨hidx, hbeq ▸ hk⟩, fun ⟨_, hk⟩ ↦ hbeq ▸ hk⟩

private lemma runAt_eq_Ico {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) {idx : ℕ}
    (hidx : idx < (runBounds (isBetaNat σ i) i.1).length) :
    ∃ l r : Fin n, l < r ∧ r ≤ i ∧ l.1 = (runBounds (isBetaNat σ i) i.1)[idx].1 ∧
      r.1 = (runBounds (isBetaNat σ i) i.1)[idx].2 ∧ runAt σ i idx = Finset.Ico l r := by
  have hb := runBounds_mem (List.getElem_mem hidx)
  let l : Fin n :=
    ⟨(runBounds (isBetaNat σ i) i.1)[idx].1, lt_trans (lt_of_lt_of_le hb.1 hb.2.1) i.2⟩
  let r : Fin n := ⟨(runBounds (isBetaNat σ i) i.1)[idx].2, lt_of_le_of_lt hb.2.1 i.2⟩
  refine ⟨l, r, Fin.lt_def.mpr hb.1, Fin.le_def.mpr hb.2.1, rfl, rfl, ?_⟩
  ext k; rw [mem_runAt_iff, Finset.mem_Ico]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨Fin.le_def.mpr h1, Fin.lt_def.mpr h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hidx, Fin.le_def.mp h1, Fin.lt_def.mp h2⟩⟩

private def signedBlock {n : ℕ} (wantBeta : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (j : ℕ) : Finset (Fin n) :=
  if i.1 = 0 ∨ j = 0 then ∅
  else if isRightBeta σ i = wantBeta then runAt σ i (2 * (j - 1)) else runAt σ i (2 * j - 1)

private def signedBlockCount {n : ℕ} (wantBeta : Bool) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : ℕ :=
  if i.1 = 0 then 0
  else if isRightBeta σ i = wantBeta then ((runBounds (isBetaNat σ i) i.1).length + 1) / 2
  else (runBounds (isBetaNat σ i) i.1).length / 2

/-- The `j`-th `α`-run (`1 ≤ j`, values `> σ i`) in `T(σ_i)` (Definition 4), empty if `j = 0` or
`j > alphaBlockCount σ i`. -/
def alphaBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : ℕ) : Finset (Fin n) :=
  signedBlock false σ i j

/-- The `j`-th `β`-run (`1 ≤ j`, values `< σ i`) in `T(σ_i)` (Definition 4), empty if `j = 0` or
`j > betaBlockCount σ i`. -/
def betaBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : ℕ) : Finset (Fin n) :=
  signedBlock true σ i j

/-- Number of `α`-blocks (`> σ i` runs) in `T(σ_i)` (Definition 4). -/
def alphaBlockCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := signedBlockCount false σ i

/-- Number of `β`-blocks (`< σ i` runs) in `T(σ_i)` (Definition 4). -/
def betaBlockCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := signedBlockCount true σ i

private lemma signedBlock_eq_runAt_of_eq {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i.1 ≠ 0) {j : ℕ} (hj : j ≠ 0) (hb : isRightBeta σ i = b) :
    signedBlock b σ i j = runAt σ i (2 * (j - 1)) := by simp [signedBlock, hi, hj, hb]

private lemma signedBlock_eq_runAt_of_ne {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i.1 ≠ 0) {j : ℕ} (hj : j ≠ 0) (hb : isRightBeta σ i ≠ b) :
    signedBlock b σ i j = runAt σ i (2 * j - 1) := by simp [signedBlock, hi, hj, hb]

private lemma signedBlockCount_eq_of_eq {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i.1 ≠ 0) (hb : isRightBeta σ i = b) :
    signedBlockCount b σ i = ((runBounds (isBetaNat σ i) i.1).length + 1) / 2 := by
  simp [signedBlockCount, hi, hb]

private lemma signedBlockCount_eq_of_ne {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i.1 ≠ 0) (hb : isRightBeta σ i ≠ b) :
    signedBlockCount b σ i = (runBounds (isBetaNat σ i) i.1).length / 2 := by
  simp [signedBlockCount, hi, hb]

/-- When `i.1 = 0`, every `alphaBlock` is empty. -/
theorem alphaBlock_zero_left {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0)
    (j : ℕ) : alphaBlock σ i j = ∅ := by simp [alphaBlock, signedBlock, hi]

/-- When `i.1 = 0`, every `betaBlock` is empty. -/
theorem betaBlock_zero_left {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0)
    (j : ℕ) : betaBlock σ i j = ∅ := by simp [betaBlock, signedBlock, hi]

/-- The degenerate index `j = 0` gives an empty `alphaBlock`. -/
@[simp, grind =] theorem alphaBlock_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    alphaBlock σ i 0 = ∅ := by simp [alphaBlock, signedBlock]

/-- The degenerate index `j = 0` gives an empty `betaBlock`. -/
@[simp, grind =] theorem betaBlock_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    betaBlock σ i 0 = ∅ := by simp [betaBlock, signedBlock]

/-- At `i.1 = 0`, `alphaBlockCount σ i = 0`. -/
theorem alphaBlockCount_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0) :
    alphaBlockCount σ i = 0 := by simp [alphaBlockCount, signedBlockCount, hi]

/-- At `i.1 = 0`, `betaBlockCount σ i = 0`. -/
theorem betaBlockCount_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0) :
    betaBlockCount σ i = 0 := by simp [betaBlockCount, signedBlockCount, hi]

/-- Total number of blocks in `prefixAltRuns σ i` equals
`alphaBlockCount σ i + betaBlockCount σ i`. -/
theorem length_prefixAltRuns {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefixAltRuns σ i).length = alphaBlockCount σ i + betaBlockCount σ i := by
  rw [prefixAltRuns, List.length_map, alphaBlockCount, betaBlockCount]
  by_cases hi : i.1 = 0
  · simp [hi, signedBlockCount, runBounds]
  · by_cases hrb : isRightBeta σ i = true
    · rw [signedBlockCount_eq_of_ne hi (by simp [hrb]), signedBlockCount_eq_of_eq hi hrb]; omega
    · have hrf := Bool.eq_false_iff.mpr hrb
      rw [signedBlockCount_eq_of_eq hi hrf, signedBlockCount_eq_of_ne hi hrb]; omega

/-- Every run in `prefixAltRuns σ i` is nonempty and every position in it is `< i`. -/
theorem prefixAltRuns_nonempty_and_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ b ∈ prefixAltRuns σ i, b ≠ [] ∧ ∀ k ∈ b, k < i := by
  intro b hb; rw [prefixAltRuns, List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb; obtain ⟨hr1, hr2, _⟩ := runBounds_mem hr
  refine ⟨fun hemp ↦ ?_, fun k hk ↦ Fin.lt_def.mpr ((mem_boundsFinList.mp hk).2.trans_le hr2)⟩
  have hmem : (⟨r.1, lt_trans (lt_of_lt_of_le hr1 hr2) i.2⟩ : Fin n) ∈ boundsFinList n r :=
    mem_boundsFinList.mpr ⟨le_rfl, hr1⟩
  rw [hemp] at hmem; simp at hmem

private lemma runAt_nonempty_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {idx : ℕ} :
    (runAt σ i idx).Nonempty ↔ idx < (runBounds (isBetaNat σ i) i.1).length := by
  refine ⟨fun ⟨k, hk⟩ ↦ (mem_runAt_iff.mp hk).1, fun hidx ↦ ?_⟩
  obtain ⟨l, r, hlr, _, _, _, hrun⟩ := runAt_eq_Ico σ i hidx
  exact ⟨l, hrun ▸ Finset.mem_Ico.mpr ⟨le_rfl, hlr⟩⟩

private lemma signedBlock_idx_lt_iff {n : ℕ} (wantBeta : Bool) (σ : Equiv.Perm (Fin n))
    (i : Fin n) {j : ℕ} (hj : 0 < j) (hi : i.1 ≠ 0) :
    (if isRightBeta σ i = wantBeta then 2 * (j - 1) else 2 * j - 1) <
        (runBounds (isBetaNat σ i) i.1).length ↔
      j ≤ signedBlockCount wantBeta σ i := by
  by_cases hrb : isRightBeta σ i = wantBeta <;>
    · simp only [signedBlockCount, hi, hrb, ↓reduceIte]; constructor <;> intro <;> omega

private lemma signedBlock_nonempty_iff {n : ℕ} (wantBeta : Bool) {σ : Equiv.Perm (Fin n)}
    {i : Fin n} {j : ℕ} (hj : 0 < j) :
    (signedBlock wantBeta σ i j).Nonempty ↔ j ≤ signedBlockCount wantBeta σ i := by
  by_cases hi : i.1 = 0
  · simp [signedBlock, signedBlockCount, hi, hj.ne']
  · have h := signedBlock_idx_lt_iff wantBeta σ i hj hi
    by_cases hrb : isRightBeta σ i = wantBeta <;>
      simpa [signedBlock, hi, hj.ne', hrb, runAt_nonempty_iff] using h

/-- For `0 < j`, `alphaBlock σ i j` is nonempty iff `j ≤ alphaBlockCount σ i`. -/
theorem alphaBlock_nonempty_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ}
    (hj : 0 < j) : (alphaBlock σ i j).Nonempty ↔ j ≤ alphaBlockCount σ i :=
  signedBlock_nonempty_iff false hj

/-- For `0 < j`, `betaBlock σ i j` is nonempty iff `j ≤ betaBlockCount σ i`. -/
theorem betaBlock_nonempty_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ}
    (hj : 0 < j) : (betaBlock σ i j).Nonempty ↔ j ≤ betaBlockCount σ i :=
  signedBlock_nonempty_iff true hj

private lemma lt_of_mem_signedBlock {n : ℕ} {wantBeta : Bool} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    {j : ℕ} {k : Fin n} (hk : k ∈ signedBlock wantBeta σ i j) : k < i := by
  simp only [signedBlock] at hk; split_ifs at hk
  · exact absurd hk (Finset.notMem_empty k)
  all_goals
    obtain ⟨hidx, _, hk2⟩ := mem_runAt_iff.mp hk
    exact Fin.lt_def.mpr (lt_of_lt_of_le hk2 (runBounds_mem (List.getElem_mem hidx)).2.1)

/-- Every position in `alphaBlock σ i j` is strictly less than `i`. -/
theorem lt_of_mem_alphaBlock {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ} {k : Fin n}
    (hk : k ∈ alphaBlock σ i j) : k < i := lt_of_mem_signedBlock hk

/-- Every position in `betaBlock σ i j` is strictly less than `i`. -/
theorem lt_of_mem_betaBlock {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ} {k : Fin n}
    (hk : k ∈ betaBlock σ i j) : k < i := lt_of_mem_signedBlock hk

private lemma isBetaNat_of_mem_signedBlock {n : ℕ} {wantBeta : Bool} {σ : Equiv.Perm (Fin n)}
    {i : Fin n} {j : ℕ} {k : Fin n} (hk : k ∈ signedBlock wantBeta σ i j) :
    decide (σ k < σ i) = wantBeta := by
  by_cases hi : i.1 = 0; · simp [signedBlock, hi] at hk
  by_cases hj : j = 0; · simp [signedBlock, hj] at hk
  by_cases hcond : isRightBeta σ i = wantBeta
  · rw [signedBlock_eq_runAt_of_eq hi hj hcond] at hk
    obtain ⟨hidx, hk1, hk2⟩ := mem_runAt_iff.mp hk
    have hbool := runBounds_mem_alt_bool _ (Nat.pos_of_ne_zero hi) hidx hk1 hk2
    have hpe : isBetaNat σ i (i.1 - 1) = wantBeta :=
      (isRightBeta_eq_isBetaNat σ hi).symm.trans hcond
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 * (j - 1)) % 2 = 0) h), hpe] at hbool
    simpa [isBetaNat, k.isLt] using hbool
  · rw [signedBlock_eq_runAt_of_ne hi hj hcond] at hk
    obtain ⟨hidx, hk1, hk2⟩ := mem_runAt_iff.mp hk
    have hbool := runBounds_mem_alt_bool _ (Nat.pos_of_ne_zero hi) hidx hk1 hk2
    have hne : isBetaNat σ i (i.1 - 1) ≠ wantBeta :=
      fun h ↦ hcond ((isRightBeta_eq_isBetaNat σ hi).trans h)
    have hpe : isBetaNat σ i (i.1 - 1) = !wantBeta := by cases wantBeta <;> simp_all
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (2 * j - 1) % 2 ≠ 0)), hpe,
      Bool.not_not] at hbool
    simpa [isBetaNat, k.isLt] using hbool

/-- Every car indexed by `alphaBlock σ i j` satisfies `σ i < σ k`. -/
theorem gt_of_mem_alphaBlock {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ} {k : Fin n}
    (hk : k ∈ alphaBlock σ i j) : σ i < σ k :=
  lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (isBetaNat_of_mem_signedBlock hk)))
    (fun h ↦ absurd (σ.injective h.symm) (ne_of_lt (lt_of_mem_alphaBlock hk)))

/-- Every car indexed by `betaBlock σ i j` satisfies `σ k < σ i`. -/
theorem lt_perm_of_mem_betaBlock {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {j : ℕ}
    {k : Fin n} (hk : k ∈ betaBlock σ i j) : σ k < σ i :=
  of_decide_eq_true (isBetaNat_of_mem_signedBlock hk)

private lemma runBounds_len_mod_of_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) :
    ((runBounds (isBetaNat σ i) i.1).length - 1) % 2 = 0 ↔
      (isBetaNat σ i 0 = isBetaNat σ i (i.1 - 1)) := by
  have hlen : 0 < (runBounds (isBetaNat σ i) i.1).length :=
    List.length_pos_of_ne_nil (runBounds_ne_nil_of_pos _ hi)
  have hlast_idx := Nat.sub_lt hlen Nat.zero_lt_one
  have hlast_fst := runBounds_getLast_fst (p := isBetaNat σ i) hlen
  have hlast_snd := (runBounds_mem (List.getElem_mem hlast_idx)).1
  have hbool := runBounds_mem_alt_bool (isBetaNat σ i) hi hlast_idx (by omega) (by omega)
  rw [hlast_fst] at hbool; rw [hbool]
  split_ifs with hmod
  · simp [hmod]
  · cases isBetaNat σ i (i.1 - 1) <;> simp [hmod]

private lemma signedBlockCount_parity {n : ℕ} (b : Bool) (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) (hright : isRightBeta σ i = b) :
    (isBetaNat σ i 0 ≠ b → signedBlockCount b σ i = signedBlockCount (!b) σ i) ∧
      (isBetaNat σ i 0 = b → signedBlockCount b σ i = signedBlockCount (!b) σ i + 1) := by
  have hlen : 0 < (runBounds (isBetaNat σ i) i.1).length :=
    List.length_pos_of_ne_nil (runBounds_ne_nil_of_pos _ hi)
  have hne : isRightBeta σ i ≠ !b := by rw [hright]; cases b <;> decide
  rw [signedBlockCount_eq_of_eq hi.ne' hright, signedBlockCount_eq_of_ne hi.ne' hne]
  have hmod := runBounds_len_mod_of_pos σ hi
  rw [← isRightBeta_eq_isBetaNat σ hi.ne', hright] at hmod
  exact ⟨fun h0 ↦ by have := hmod.not.mpr h0; omega, fun h0 ↦ by have := hmod.mpr h0; omega⟩

/-- Parity relation (`σ_{i-1} > σ_i`, `σ_0 < σ_i`): `alphaBlockCount σ i = betaBlockCount σ i`. -/
theorem alphaBlockCount_eq_betaBlockCount_of_gt_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) (hright : σ i < σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩)
    (hleft : σ ⟨0, lt_trans hi i.2⟩ < σ i) : alphaBlockCount σ i = betaBlockCount σ i :=
  (signedBlockCount_parity false σ hi (by simp [isRightBeta, hi.ne', not_lt_of_gt hright])).1
    (by simp [isBetaNat, lt_trans hi i.2, hleft])

/-- Parity relation (`σ_{i-1} > σ_i`, `σ_0 > σ_i`):
`alphaBlockCount σ i = betaBlockCount σ i + 1`. -/
theorem alphaBlockCount_eq_betaBlockCount_succ_of_gt_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : 0 < i.1)
    (hright : σ i < σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩)
    (hleft : σ i < σ ⟨0, lt_trans hi i.2⟩) : alphaBlockCount σ i = betaBlockCount σ i + 1 :=
  (signedBlockCount_parity false σ hi (by simp [isRightBeta, hi.ne', not_lt_of_gt hright])).2
    (by simp [isBetaNat, lt_trans hi i.2, not_lt_of_gt hleft])

/-- Parity relation (`σ_{i-1} < σ_i`, `σ_0 > σ_i`): `betaBlockCount σ i = alphaBlockCount σ i`. -/
theorem betaBlockCount_eq_alphaBlockCount_of_lt_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    (hleft : σ i < σ ⟨0, lt_trans hi i.2⟩) : betaBlockCount σ i = alphaBlockCount σ i :=
  (signedBlockCount_parity true σ hi (by simp [isRightBeta, hi.ne', hright])).1
    (by simp [isBetaNat, lt_trans hi i.2, not_lt_of_gt hleft])

/-- Parity relation (`σ_{i-1} < σ_i`, `σ_0 < σ_i`):
`betaBlockCount σ i = alphaBlockCount σ i + 1`. -/
theorem betaBlockCount_eq_alphaBlockCount_succ_of_lt_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : 0 < i.1)
    (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    (hleft : σ ⟨0, lt_trans hi i.2⟩ < σ i) : betaBlockCount σ i = alphaBlockCount σ i + 1 :=
  (signedBlockCount_parity true σ hi (by simp [isRightBeta, hi.ne', hright])).2
    (by simp [isBetaNat, lt_trans hi i.2, hleft])

private lemma disjoint_runAt {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    {a b : ℕ} (hab : a ≠ b) : Disjoint (runAt σ i a) (runAt σ i b) := by
  refine Finset.disjoint_left.mpr fun k hka hkb ↦ ?_
  obtain ⟨ha, _, _⟩ := mem_runAt_iff.mp hka; obtain ⟨hb, _, _⟩ := mem_runAt_iff.mp hkb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := runBounds_getElem_snd_le_fst hlt hb; omega
  · have := runBounds_getElem_snd_le_fst hgt ha; omega

private lemma disjoint_signedBlock {n : ℕ} (wantBeta : Bool) (σ : Equiv.Perm (Fin n))
    (i : Fin n) {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (signedBlock wantBeta σ i j₁) (signedBlock wantBeta σ i j₂) := by
  by_cases hi : i.1 = 0; · simp [signedBlock, hi]
  by_cases hj1 : j₁ = 0; · simp [signedBlock, hj1]
  by_cases hj2 : j₂ = 0; · simp [signedBlock, hj2]
  by_cases hrb : isRightBeta σ i = wantBeta
  · rw [signedBlock_eq_runAt_of_eq hi hj1 hrb, signedBlock_eq_runAt_of_eq hi hj2 hrb]
    exact disjoint_runAt (by omega)
  · rw [signedBlock_eq_runAt_of_ne hi hj1 hrb, signedBlock_eq_runAt_of_ne hi hj2 hrb]
    exact disjoint_runAt (by omega)

/-- Distinct `α`-blocks are pairwise disjoint. -/
theorem disjoint_alphaBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) {j₁ j₂ : ℕ}
    (hj : j₁ ≠ j₂) : Disjoint (alphaBlock σ i j₁) (alphaBlock σ i j₂) :=
  disjoint_signedBlock false σ i hj

/-- Distinct `β`-blocks are pairwise disjoint. -/
theorem disjoint_betaBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) {j₁ j₂ : ℕ}
    (hj : j₁ ≠ j₂) : Disjoint (betaBlock σ i j₁) (betaBlock σ i j₂) :=
  disjoint_signedBlock true σ i hj

/-- Every `α`-block is disjoint from every `β`-block. -/
theorem disjoint_alphaBlock_betaBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (j₁ j₂ : ℕ) : Disjoint (alphaBlock σ i j₁) (betaBlock σ i j₂) :=
  Finset.disjoint_left.mpr fun _ hkα hkβ ↦
    absurd (gt_of_mem_alphaBlock hkα) (not_lt_of_gt (lt_perm_of_mem_betaBlock hkβ))

private lemma mem_alpha_or_beta_of_runAt {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i.1 ≠ 0) {idx : ℕ} (hidx : idx < (runBounds (isBetaNat σ i) i.1).length)
    {k : Fin n} (hk : k ∈ runAt σ i idx) :
    (∃ j, (1 ≤ j ∧ j ≤ alphaBlockCount σ i) ∧ k ∈ alphaBlock σ i j) ∨
      (∃ j, (1 ≤ j ∧ j ≤ betaBlockCount σ i) ∧ k ∈ betaBlock σ i j) := by
  rcases Nat.even_or_odd' idx with ⟨c, rfl | rfl⟩ <;> by_cases hrb : isRightBeta σ i = true
  · refine Or.inr ⟨c + 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [betaBlockCount, signedBlockCount_eq_of_eq hi hrb]; omega
    · rw [betaBlock, signedBlock_eq_runAt_of_eq hi (by omega) hrb]; simpa using hk
  · have hrf := Bool.eq_false_iff.mpr hrb
    refine Or.inl ⟨c + 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [alphaBlockCount, signedBlockCount_eq_of_eq hi hrf]; omega
    · rw [alphaBlock, signedBlock_eq_runAt_of_eq hi (by omega) hrf]; simpa using hk
  · have hne : isRightBeta σ i ≠ false := by simp [hrb]
    refine Or.inl ⟨c + 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [alphaBlockCount, signedBlockCount_eq_of_ne hi hne]; omega
    · rw [alphaBlock, signedBlock_eq_runAt_of_ne hi (by omega) hne,
        show 2 * (c + 1) - 1 = 2 * c + 1 by omega]; exact hk
  · refine Or.inr ⟨c + 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [betaBlockCount, signedBlockCount_eq_of_ne hi hrb]; omega
    · rw [betaBlock, signedBlock_eq_runAt_of_ne hi (by omega) hrb,
        show 2 * (c + 1) - 1 = 2 * c + 1 by omega]; exact hk

/-- The `α`-blocks and `β`-blocks partition `Finset.Iio i`. -/
theorem biUnion_alphaBlock_union_betaBlock_eq_Iio {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.Icc 1 (alphaBlockCount σ i)).biUnion (alphaBlock σ i) ∪
        (Finset.Icc 1 (betaBlockCount σ i)).biUnion (betaBlock σ i) =
      Finset.Iio i := by
  ext k; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Iio]
  refine ⟨fun h ↦ h.elim (fun ⟨_, _, hk⟩ ↦ lt_of_mem_alphaBlock hk)
    (fun ⟨_, _, hk⟩ ↦ lt_of_mem_betaBlock hk), fun hki ↦ ?_⟩
  obtain ⟨idx, hidx, hk1, hk2⟩ := runBounds_exists_idx (isBetaNat σ i) (Fin.lt_def.mp hki)
  exact mem_alpha_or_beta_of_runAt (by omega) hidx (mem_runAt_iff.mpr ⟨hidx, hk1, hk2⟩)

/-- When `0 < i.1` and `σ ⟨i.1 - 1, _⟩ < σ i`, `alphaBlockCount σ i = 0` holds iff
`betaBlock σ i 1 = Finset.Iio i` (case `T(σ_i) = β_1`). -/
theorem alphaBlockCount_eq_zero_iff_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i) :
    alphaBlockCount σ i = 0 ↔ betaBlock σ i 1 = Finset.Iio i := by
  have hrb : isRightBeta σ i = true := by simp [isRightBeta, hi.ne', hright]
  have hlen : 0 < (runBounds (isBetaNat σ i) i.1).length :=
    List.length_pos_of_ne_nil (runBounds_ne_nil_of_pos _ hi)
  refine ⟨fun hα ↦ ?_, fun hβ ↦ by_contra fun hpos ↦ ?_⟩
  · have hbc : betaBlockCount σ i = 1 := by
      have ha' : alphaBlockCount σ i = (runBounds (isBetaNat σ i) i.1).length / 2 :=
        signedBlockCount_eq_of_ne hi.ne' (by simp [hrb])
      have hb' : betaBlockCount σ i = ((runBounds (isBetaNat σ i) i.1).length + 1) / 2 :=
        signedBlockCount_eq_of_eq hi.ne' hrb
      omega
    have hpart := biUnion_alphaBlock_union_betaBlock_eq_Iio σ i
    rw [hα, hbc] at hpart; simpa using hpart
  · obtain ⟨k, hk⟩ := (alphaBlock_nonempty_iff (σ := σ) (i := i) Nat.zero_lt_one).mpr
      (Nat.pos_of_ne_zero hpos)
    have hki : k ∈ Finset.Iio i := Finset.mem_Iio.mpr (lt_of_mem_alphaBlock hk)
    rw [← hβ] at hki
    exact Finset.disjoint_left.mp (disjoint_alphaBlock_betaBlock σ i 1 1) hk hki

private lemma exists_alphaBlock_bounds_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < i.1) (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ alphaBlockCount σ i) :
    ∃ l r : Fin n, l < r ∧ r < i ∧ σ r < σ i ∧ alphaBlock σ i m = Finset.Ico l r ∧
      (Finset.Icc 1 m).biUnion (betaBlock σ i) ∪
        (Finset.Ico 1 m).biUnion (alphaBlock σ i) = Finset.Ico r i := by
  have hrb : isRightBeta σ i = true := by simp [isRightBeta, hi.ne', hright]
  have hne : isRightBeta σ i ≠ false := by simp [hrb]
  have hidx_lt : 2 * m - 2 + 1 < (runBounds (isBetaNat σ i) i.1).length := by
    have h := (signedBlock_idx_lt_iff false σ i hm1 hi.ne').mpr hm2
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at h
    rwa [show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  obtain ⟨l, r, hlr, _, _, hr2, hrunα⟩ := runAt_eq_Ico σ i hidx_lt
  obtain ⟨lβ, rβ, hlβ_lt, hrβ_le, hlβ1, _, hrunβ⟩ := runAt_eq_Ico σ i (by omega : 2 * m - 2 < _)
  have hr_eq_lβ : r.1 = lβ.1 := by rw [hr2, hlβ1]; exact (runBounds_adj hidx_lt).1
  have hr_lt_i : r < i := Fin.lt_def.mpr
    (hr_eq_lβ ▸ lt_of_lt_of_le (Fin.lt_def.mp hlβ_lt) (Fin.le_def.mp hrβ_le))
  have hr_mem_β : r ∈ betaBlock σ i m := by
    rw [betaBlock, signedBlock_eq_runAt_of_eq hi.ne' (by omega) hrb,
      show 2 * (m - 1) = 2 * m - 2 by omega, hrunβ, Finset.mem_Ico]
    exact ⟨Fin.le_def.mpr hr_eq_lβ.ge, Fin.lt_def.mpr (hr_eq_lβ ▸ Fin.lt_def.mp hlβ_lt)⟩
  have hαeq : alphaBlock σ i m = Finset.Ico l r := by
    rw [alphaBlock, signedBlock_eq_runAt_of_ne hi.ne' (by omega) hne,
      show 2 * m - 1 = 2 * m - 2 + 1 by omega, hrunα]
  refine ⟨l, r, hlr, hr_lt_i, lt_perm_of_mem_betaBlock hr_mem_β, hαeq, ?_⟩
  ext k; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
  have hcover := runBounds_prefix_cover (isBetaNat σ i) hi (by omega : 0 < 2 * m - 2 + 1)
    (by omega) k.1
  have hfst_eq : (runBounds (isBetaNat σ i) i.1)[(2 * m - 2 + 1) - 1].1 = r.1 := by
    simpa [show (2 * m - 2 + 1) - 1 = 2 * m - 2 by omega, hr_eq_lβ] using hlβ1.symm
  rw [hfst_eq] at hcover
  refine ⟨?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  · rintro (⟨j, ⟨hj1, hj2⟩, hkj⟩ | ⟨j, ⟨hj1, hj2⟩, hkj⟩)
    · rw [betaBlock, signedBlock_eq_runAt_of_eq hi.ne' (by omega) hrb] at hkj
      obtain ⟨_, hk1, hk2⟩ := mem_runAt_iff.mp hkj
      have hc := hcover.mpr ⟨2 * (j - 1), by omega, hk1, hk2⟩
      exact ⟨Fin.le_def.mpr hc.1, Fin.lt_def.mpr hc.2⟩
    · rw [alphaBlock, signedBlock_eq_runAt_of_ne hi.ne' (by omega) hne] at hkj
      obtain ⟨_, hk1, hk2⟩ := mem_runAt_iff.mp hkj
      have hc := hcover.mpr ⟨2 * j - 1, by omega, hk1, hk2⟩
      exact ⟨Fin.le_def.mpr hc.1, Fin.lt_def.mpr hc.2⟩
  · obtain ⟨idx, hidx, hkx1, hkx2⟩ := hcover.mp ⟨Fin.le_def.mp hk1, Fin.lt_def.mp hk2⟩
    have hidx_len : idx < (runBounds (isBetaNat σ i) i.1).length := by omega
    rcases Nat.even_or_odd' idx with ⟨c, rfl | rfl⟩
    · refine Or.inl ⟨c + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [betaBlock, signedBlock_eq_runAt_of_eq hi.ne' (by omega) hrb]
      exact mem_runAt_iff.mpr ⟨hidx_len, hkx1, hkx2⟩
    · refine Or.inr ⟨c + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [alphaBlock, signedBlock_eq_runAt_of_ne hi.ne' (by omega) hne,
        show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
      exact mem_runAt_iff.mpr ⟨hidx_len, hkx1, hkx2⟩

/-- Contiguous index and street-spot interval bounds for every nonempty `alphaBlock σ i j`
(`1 ≤ j ≤ alphaBlockCount σ i`). -/
theorem alphaBlock_street_interval {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ alphaBlockCount σ i) :
    ∃ l r : Fin n, l < r ∧ r ≤ i ∧ alphaBlock σ i j = Finset.Ico l r ∧
      (∀ s : Fin (∑ k, y k),
        (partialSpotSum y σ l ≤ s.1 ∧ s.1 < partialSpotSum y σ r) ↔
          ∃ k ∈ alphaBlock σ i j, s ∈ carSpots (partialSpotFin hy σ k) (y (σ k))) ∧
      partialSpotSum y σ r - partialSpotSum y σ l = ∑ k ∈ alphaBlock σ i j, y (σ k) := by
  have hi0 : i.1 ≠ 0 := by intro h; rw [alphaBlockCount_zero σ h] at hj2; omega
  have hidx_lt := (signedBlock_idx_lt_iff false σ i hj1 hi0).mpr hj2
  obtain ⟨l, r, hlr, hri, _, _, hrun⟩ := runAt_eq_Ico σ i hidx_lt
  have hαeq : alphaBlock σ i j = Finset.Ico l r := by
    by_cases hrb : isRightBeta σ i = false
    · rw [alphaBlock, signedBlock_eq_runAt_of_eq hi0 (by omega) hrb]; simpa [hrb] using hrun
    · rw [alphaBlock, signedBlock_eq_runAt_of_ne hi0 (by omega) hrb]; simpa [hrb] using hrun
  have hsum := partialSpotSum_add_sum_Ico y σ (le_of_lt hlr)
  refine ⟨l, r, hlr, hri, hαeq, fun s ↦ ⟨?_, ?_⟩, by rw [hαeq]; omega⟩
  · rintro ⟨hsl, hsr⟩
    have hsi := lt_of_lt_of_le hsr ((partialSpotSum_strictMono hy σ).monotone hri)
    obtain ⟨k, _, hsk⟩ := exists_carSpots_of_lt_partialSpotSum hy σ hsi
    exact ⟨k, hαeq ▸ Finset.mem_Ico.mpr (le_and_lt_of_mem_carSpots_bounds hy σ hsk hsl hsr), hsk⟩
  · rintro ⟨k, hk, hsk⟩; rw [hαeq, Finset.mem_Ico] at hk
    exact partialSpotSum_le_and_lt_of_mem_carSpots hy σ hk.1 hk.2 hsk

end AltRuns

/-! ### Preference count formula, Theorems 2 & 3, and Corollary 2 -/

section PreferenceFormula

private def findFirstGe (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => match findFirstGe p k with
    | some m => some m
    | none => if p (k + 1) then some (k + 1) else none

private lemma findFirstGe_eq_none_iff {p : ℕ → Bool} {k : ℕ} :
    findFirstGe p k = none ↔ ∀ j, 1 ≤ j → j ≤ k → p j = false := by
  induction k with
  | zero => simp [findFirstGe]; omega
  | succ k ih =>
    rw [findFirstGe]; cases h : findFirstGe p k with
    | some m =>
      simp only [reduceCtorEq, false_iff]; intro hall
      have := ih.mpr fun j hj1 hj2 ↦ hall j hj1 (by omega); rw [h] at this; cases this
    | none =>
      have hnone := ih.mp h; split_ifs with hp
      · simp only [false_iff]; intro hall
        exact absurd (hall (k + 1) (Nat.le_add_left 1 k) le_rfl) (by simp [hp])
      · simp only [true_iff]; intro j hj1 hj2
        rcases Nat.lt_or_eq_of_le hj2 with hlt | rfl
        · exact hnone j hj1 (Nat.lt_succ_iff.mp hlt)
        · exact Bool.eq_false_iff.mpr hp

private lemma findFirstGe_eq_some_iff {p : ℕ → Bool} {k m : ℕ} :
    findFirstGe p k = some m ↔
      1 ≤ m ∧ m ≤ k ∧ p m = true ∧ ∀ j, 1 ≤ j → j < m → p j = false := by
  induction k generalizing m with
  | zero => simp [findFirstGe]; omega
  | succ k ih =>
    rw [findFirstGe]; cases h : findFirstGe p k with
    | some r =>
      obtain ⟨hr1, hr2, hrp, hrmin⟩ := ih.mp h; simp only [Option.some.injEq]
      refine ⟨fun heq ↦ heq ▸ ⟨hr1, hr2.trans (Nat.le_succ _), hrp, hrmin⟩,
        fun ⟨hm1, _, hmp, hmin⟩ ↦ by_contra fun hne ↦ ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hmin r hr1 hlt) (by simp [hrp])
      · exact absurd (hrmin m hm1 hgt) (by simp [hmp])
    | none =>
      have hnone := findFirstGe_eq_none_iff.mp h; split_ifs with hp
      · simp only [Option.some.injEq]
        refine ⟨fun heq ↦ heq ▸ ⟨by omega, le_rfl, hp, fun j hj1 hjm ↦ hnone j hj1 (by omega)⟩,
          fun ⟨hm1, hm2, hmp, _⟩ ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hm2 with hlt | rfl
        · exact absurd (hnone m hm1 (Nat.lt_succ_iff.mp hlt)) (by simp [hmp])
        · rfl
      · simp only [false_iff, not_and]; intro hm1 hm2 hmp _
        rcases Nat.lt_or_eq_of_le hm2 with hlt | rfl
        · exact absurd (hnone m hm1 (Nat.lt_succ_iff.mp hlt)) (by simp [hmp])
        · exact hp hmp

/-- Smallest `1 ≤ j ≤ alphaBlockCount σ i` such that `∑ k ∈ alphaBlock σ i j, y (σ k) ≥ y (σ i)`,
or `none` if no such `α`-block exists (Theorem 2). -/
def mIndex {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Option ℕ :=
  findFirstGe (fun j ↦ decide (y (σ i) ≤ ∑ k ∈ alphaBlock σ i j, y (σ k)))
    (alphaBlockCount σ i)

/-- Characterization of `mIndex y σ i = none`. -/
theorem mIndex_eq_none_iff {n : ℕ} {y : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    mIndex y σ i = none ↔
      ∀ j, 1 ≤ j → j ≤ alphaBlockCount σ i → ∑ k ∈ alphaBlock σ i j, y (σ k) < y (σ i) := by
  rw [mIndex, findFirstGe_eq_none_iff]; simp only [decide_eq_false_iff_not, not_le]

/-- Characterization of `mIndex y σ i = some m`. -/
theorem mIndex_eq_some_iff {n : ℕ} {y : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    {m : ℕ} :
    mIndex y σ i = some m ↔
      1 ≤ m ∧ m ≤ alphaBlockCount σ i ∧ y (σ i) ≤ ∑ k ∈ alphaBlock σ i m, y (σ k) ∧
        ∀ j, 1 ≤ j → j < m → ∑ k ∈ alphaBlock σ i j, y (σ k) < y (σ i) := by
  rw [mIndex, findFirstGe_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]

/-- The 4-case preference count formula of Theorems 2 and 3 for car `σ i` under the parking
assortment rule. -/
def paPrefCount {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if hi : i.1 = 0 then 1
  else if σ i < σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi) i.2⟩ then 1
  else if alphaBlockCount σ i = 0 then 1 + ∑ k ∈ betaBlock σ i 1, y (σ k)
  else match mIndex y σ i with
    | none => 1 + ∑ k ∈ Finset.Iio i, y (σ k)
    | some m =>
        y (σ i) + ∑ k ∈ (Finset.Icc 1 m).biUnion (betaBlock σ i) ∪
            (Finset.Ico 1 m).biUnion (alphaBlock σ i), y (σ k)

/-- Definitional unfolding of `paPrefCount`. -/
theorem paPrefCount_def {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    paPrefCount y σ i =
      if hi : i.1 = 0 then 1
      else if σ i < σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi) i.2⟩ then 1
      else if alphaBlockCount σ i = 0 then 1 + ∑ k ∈ betaBlock σ i 1, y (σ k)
      else match mIndex y σ i with
        | none => 1 + ∑ k ∈ Finset.Iio i, y (σ k)
        | some m =>
            y (σ i) + ∑ k ∈ (Finset.Icc 1 m).biUnion (betaBlock σ i) ∪
                (Finset.Ico 1 m).biUnion (alphaBlock σ i), y (σ k) := by rfl

private lemma notMem_occupiedBeforeOrder_of_gt {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    {σ : Equiv.Perm (Fin n)} {i j : Fin n} {s : Fin (∑ k, y k)}
    (hs : s ∈ carSpots (partialSpotFin hy σ j) (y (σ j))) (hgt : σ i < σ j) :
    s ∉ occupiedBeforeOrder hy σ i := by
  intro hocc; obtain ⟨r, hrlt, hsr⟩ := mem_occupiedBeforeOrder_iff.mp hocc
  by_cases hrj : r = j
  · exact absurd hgt (not_lt_of_gt (hrj ▸ hrlt))
  · exact Finset.disjoint_left.mp (disjoint_carSpots_partialSpotFin hy σ hrj) hsr hs

private lemma exists_occupied_in_small_alpha_gap {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ alphaBlockCount σ i)
    (hsmall : ∑ t ∈ alphaBlock σ i j, y (σ t) < y (σ i))
    {q : Fin (∑ k, y k)} {k : Fin n} (hk : k ∈ alphaBlock σ i j)
    (hqk : q ∈ carSpots (partialSpotFin hy σ k) (y (σ k))) :
    ∃ s ∈ carSpots q (y (σ i)), s ∈ occupiedBeforeOrder hy σ i := by
  obtain ⟨l, r, hlr, _, hrperm, hαeq, _⟩ := exists_alphaBlock_bounds_of_lt σ hi hright hj1 hj2
  rw [hαeq, Finset.mem_Ico] at hk
  obtain ⟨_, hqr⟩ := partialSpotSum_le_and_lt_of_mem_carSpots hy σ hk.1 hk.2 hqk
  have := partialSpotSum_add_sum_Ico y σ (le_of_lt hlr)
  have hsum_α : partialSpotSum y σ r - partialSpotSum y σ l =
      ∑ t ∈ alphaBlock σ i j, y (σ t) := by rw [hαeq]; omega
  refine ⟨partialSpotFin hy σ r, mem_carSpots.mpr ?_,
    (mem_occupiedBeforeOrder_iff_of_carSpots (mem_carSpots_self (hy (σ r)))).mpr hrperm⟩
  rw [val_partialSpotFin]; exact ⟨le_of_lt hqr, by omega⟩

private lemma exists_carSpots_gt_of_notMem_occ {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {q : Fin (∑ k, y k)}
    (hqlt : q < partialSpotFin hy σ i) (hocc : q ∉ occupiedBeforeOrder hy σ i) :
    ∃ k < i, q ∈ carSpots (partialSpotFin hy σ k) (y (σ k)) ∧ σ i < σ k := by
  have hq_sum : q.1 < partialSpotSum y σ i := by simpa [val_partialSpotFin] using Fin.lt_def.mp hqlt
  obtain ⟨k, hki, hqk⟩ := exists_carSpots_of_lt_partialSpotSum hy σ hq_sum
  have hnot : ¬ σ k < σ i := fun h ↦ hocc ((mem_occupiedBeforeOrder_iff_of_carSpots hqk).mpr h)
  exact ⟨k, hki, hqk,
    lt_of_le_of_ne (le_of_not_gt hnot) (fun h ↦ absurd (σ.injective h.symm) (ne_of_lt hki))⟩

/-- Theorem 2, Case 1a: when `i.1 = 0`, `prefSetPA y hy σ i` is `{partialSpotFin hy σ i}`. -/
theorem prefSetPA_eq_singleton_of_zero {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.1 = 0) :
    prefSetPA y hy σ i = {partialSpotFin hy σ i} := by
  ext a; rw [Finset.mem_singleton]
  refine ⟨fun ha ↦ Fin.ext ?_, fun h ↦ h ▸ partialSpotFin_mem_prefSetPA y hy σ i⟩
  have hle := le_partialSpotFin_of_mem_prefSetPA ha
  have hempty : Finset.Iio i = ∅ := by
    ext k; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
  rw [Fin.le_def, val_partialSpotFin, partialSpotSum_def, hempty, Finset.sum_empty] at hle
  rw [val_partialSpotFin, partialSpotSum_def, hempty, Finset.sum_empty]; omega

/-- Theorem 2, Case 1b: when `0 < i.1` and `σ i < σ ⟨i.1 - 1, _⟩`, `prefSetPA y hy σ i` is
`{partialSpotFin hy σ i}`. -/
theorem prefSetPA_eq_singleton_of_gt {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hgt : σ i < σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩) :
    prefSetPA y hy σ i = {partialSpotFin hy σ i} := by
  ext a; rw [Finset.mem_singleton]
  refine ⟨fun ha ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ partialSpotFin_mem_prefSetPA y hy σ i⟩
  obtain ⟨hale, hprev⟩ := mem_prefSetPA_iff_forall_exists_mem.mp ha
  have halt : a.1 < (partialSpotFin hy σ i).1 := lt_of_le_of_ne hale (Fin.val_ne_of_ne hne)
  rw [val_partialSpotFin] at halt
  let q : Fin (∑ k, y k) := ⟨partialSpotSum y σ i - 1,
    lt_of_le_of_lt (Nat.sub_le _ _) (partialSpotSum_lt_sum hy σ i)⟩
  obtain ⟨s, hsq, hsocc⟩ := hprev q
    (Fin.le_def.mpr (by change a.1 ≤ partialSpotSum y σ i - 1; omega))
    (Fin.lt_def.mpr (by rw [val_partialSpotFin]; change partialSpotSum y σ i - 1 < _; omega))
  obtain ⟨hs1, hs2⟩ := mem_carSpots.mp hsq
  have hq_val : q.1 = partialSpotSum y σ i - 1 := rfl
  by_cases hs_ge : partialSpotSum y σ i ≤ s.1
  · exact notMem_occupiedBeforeOrder_of_partialSpotSum_le_of_lt hy σ hs_ge (by omega) hsocc
  · let j₀ : Fin n := ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩
    have hj₀_lt : j₀ < i := Fin.lt_def.mpr (Nat.pred_lt hi.ne')
    have hsum_j₀ : partialSpotSum y σ j₀ + y (σ j₀) = partialSpotSum y σ i := by
      have h1 := partialSpotSum_add_sum_Ico y σ (le_of_lt hj₀_lt)
      have hico : Finset.Ico j₀ i = {j₀} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.lt_def]
        change (i.1 - 1 ≤ k.1 ∧ k.1 < i.1) ↔ k.1 = i.1 - 1; omega
      rwa [hico, Finset.sum_singleton] at h1
    have hsj₀ : s ∈ carSpots (partialSpotFin hy σ j₀) (y (σ j₀)) := by
      rw [mem_carSpots, val_partialSpotFin]; have := hy (σ j₀); omega
    exact notMem_occupiedBeforeOrder_of_gt hy hsj₀ hgt hsocc

/-- Theorem 2, Cases 2 & 3 (`m(i)` absent): when every `α`-block has length `< y (σ i)`,
`prefSetPA y hy σ i = Finset.Iic (partialSpotFin hy σ i)`. -/
theorem prefSetPA_eq_Iic_of_small {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    (hsmall : ∀ j, 1 ≤ j → j ≤ alphaBlockCount σ i →
      ∑ k ∈ alphaBlock σ i j, y (σ k) < y (σ i)) :
    prefSetPA y hy σ i = Finset.Iic (partialSpotFin hy σ i) := by
  ext a; rw [Finset.mem_Iic, mem_prefSetPA_iff_forall_exists_mem]
  refine ⟨fun h ↦ h.1, fun hale ↦ ⟨hale, fun q _ hqlt ↦ ?_⟩⟩
  by_cases hqocc : q ∈ occupiedBeforeOrder hy σ i
  · exact ⟨q, mem_carSpots_self (hy (σ i)), hqocc⟩
  · obtain ⟨k, hki, hqk, hgt⟩ := exists_carSpots_gt_of_notMem_occ hy hqlt hqocc
    have hk_in : k ∈ (Finset.Icc 1 (alphaBlockCount σ i)).biUnion (alphaBlock σ i) ∪
        (Finset.Icc 1 (betaBlockCount σ i)).biUnion (betaBlock σ i) := by
      rw [biUnion_alphaBlock_union_betaBlock_eq_Iio]; exact Finset.mem_Iio.mpr hki
    rcases Finset.mem_union.mp hk_in with hkα | hkβ
    · obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hkα; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact exists_occupied_in_small_alpha_gap hy σ hi hright hj1 hj2 (hsmall j hj1 hj2) hkj hqk
    · obtain ⟨j, _, hkj⟩ := Finset.mem_biUnion.mp hkβ
      exact absurd hgt (not_lt_of_gt (lt_perm_of_mem_betaBlock hkj))

/-- Theorem 2, Case 3 (`m(i) = some m`): `prefSetPA y hy σ i` is `Finset.Icc a₀ (partialSpotFin hy
σ i)` starting at `partialSpotSum y σ r - y (σ i) + 1`, where `[l, r)` is `alphaBlock σ i m`. -/
theorem prefSetPA_eq_Icc_of_mIndex_eq_some {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hright : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi.ne') i.2⟩ < σ i)
    {m : ℕ} (hsome : mIndex y σ i = some m) :
    ∃ (l r : Fin n) (a₀ : Fin (∑ k, y k)), l < r ∧ r < i ∧
      (Finset.Icc 1 m).biUnion (betaBlock σ i) ∪
        (Finset.Ico 1 m).biUnion (alphaBlock σ i) = Finset.Ico r i ∧
      a₀.1 = partialSpotSum y σ r - y (σ i) + 1 ∧
      y (σ i) ≤ partialSpotSum y σ r - partialSpotSum y σ l ∧
      prefSetPA y hy σ i = Finset.Icc a₀ (partialSpotFin hy σ i) := by
  obtain ⟨hm1, hm2, hm_ge, hm_min⟩ := mIndex_eq_some_iff.mp hsome
  obtain ⟨l, r, hlr, hri, hrperm, hαeq, hunion⟩ :=
    exists_alphaBlock_bounds_of_lt σ hi hright hm1 hm2
  have := partialSpotSum_add_sum_Ico y σ (le_of_lt hlr)
  have hsum_α : partialSpotSum y σ r - partialSpotSum y σ l =
      ∑ t ∈ alphaBlock σ i m, y (σ t) := by rw [hαeq]; omega
  have hgap : y (σ i) ≤ partialSpotSum y σ r - partialSpotSum y σ l := by omega
  have hr_lt_i := partialSpotSum_strictMono hy σ hri
  let a₀ : Fin (∑ k, y k) :=
    ⟨partialSpotSum y σ r - y (σ i) + 1, by have := partialSpotSum_lt_sum hy σ i; omega⟩
  refine ⟨l, r, a₀, hlr, hri, hunion, rfl, hgap, ?_⟩
  ext a; rw [Finset.mem_Icc, mem_prefSetPA_iff_forall_exists_mem]
  refine ⟨fun ⟨hale, hprev⟩ ↦ ⟨by_contra fun hnot ↦ ?_, hale⟩,
    fun ⟨ha0_a, hale⟩ ↦ ⟨hale, fun q haq hqlt ↦ ?_⟩⟩
  · have ha_lt : a.1 ≤ partialSpotSum y σ r - y (σ i) := by
      have : a.1 < a₀.1 := Fin.lt_def.mp (lt_of_not_ge hnot)
      change a.1 < partialSpotSum y σ r - y (σ i) + 1 at this; omega
    let q : Fin (∑ k, y k) := ⟨partialSpotSum y σ r - y (σ i),
      lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans hr_lt_i (partialSpotSum_lt_sum hy σ i))⟩
    obtain ⟨s, hsq, hsocc⟩ := hprev q (Fin.le_def.mpr ha_lt)
      (Fin.lt_def.mpr (by rw [val_partialSpotFin]; exact lt_of_le_of_lt (Nat.sub_le _ _) hr_lt_i))
    obtain ⟨hs1, hs2⟩ := mem_carSpots.mp hsq
    have hq_val : q.1 = partialSpotSum y σ r - y (σ i) := rfl
    obtain ⟨k, _, hsk⟩ := exists_carSpots_of_lt_partialSpotSum hy σ
      (by omega : s.1 < partialSpotSum y σ i)
    obtain ⟨hlk, hkr⟩ := le_and_lt_of_mem_carSpots_bounds hy σ hsk
      (show partialSpotSum y σ l ≤ s.1 by omega) (show s.1 < partialSpotSum y σ r by omega)
    exact notMem_occupiedBeforeOrder_of_gt hy hsk
      (gt_of_mem_alphaBlock (hαeq ▸ Finset.mem_Ico.mpr ⟨hlk, hkr⟩)) hsocc
  · have hqa0 : a₀.1 ≤ q.1 := le_trans ha0_a haq
    change partialSpotSum y σ r - y (σ i) + 1 ≤ q.1 at hqa0
    by_cases hq_lt_r : q.1 < partialSpotSum y σ r
    · refine ⟨partialSpotFin hy σ r, mem_carSpots.mpr ?_,
        (mem_occupiedBeforeOrder_iff_of_carSpots (mem_carSpots_self (hy (σ r)))).mpr hrperm⟩
      rw [val_partialSpotFin]; exact ⟨le_of_lt hq_lt_r, by omega⟩
    · by_cases hqocc : q ∈ occupiedBeforeOrder hy σ i
      · exact ⟨q, mem_carSpots_self (hy (σ i)), hqocc⟩
      · obtain ⟨k, hki, hqk, hgt⟩ := exists_carSpots_gt_of_notMem_occ hy hqlt hqocc
        have hq_sum : q.1 < partialSpotSum y σ i := by
          simpa [val_partialSpotFin] using Fin.lt_def.mp hqlt
        have hk_union : k ∈ (Finset.Icc 1 m).biUnion (betaBlock σ i) ∪
            (Finset.Ico 1 m).biUnion (alphaBlock σ i) := by
          rw [hunion, Finset.mem_Ico]
          exact ⟨(le_and_lt_of_mem_carSpots_bounds hy σ hqk (le_of_not_gt hq_lt_r) hq_sum).1, hki⟩
        rcases Finset.mem_union.mp hk_union with hkβ | hkα
        · obtain ⟨j, _, hkj⟩ := Finset.mem_biUnion.mp hkβ
          exact absurd hgt (not_lt_of_gt (lt_perm_of_mem_betaBlock hkj))
        · obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hkα
          obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
          exact exists_occupied_in_small_alpha_gap hy σ hi hright hj1 ((le_of_lt hjm).trans hm2)
            (hm_min j hj1 hjm) hkj hqk

private lemma card_finset_Icc_fin {m : ℕ} {a b : Fin m} :
    (Finset.Icc a b).card = b.1 + 1 - a.1 := by
  rw [← Finset.card_image_of_injective (Finset.Icc a b) Fin.val_injective]
  have him : (Finset.Icc a b).image Fin.val = Finset.Icc a.1 b.1 := by
    ext k; simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def]
    exact ⟨fun ⟨s, hs, hsk⟩ ↦ hsk ▸ hs, fun hk ↦ ⟨⟨k, lt_of_le_of_lt hk.2 b.isLt⟩, hk, rfl⟩⟩
  rw [him, Nat.card_Icc]

private lemma card_finset_Iic_fin {m : ℕ} (p : Fin m) : (Finset.Iic p).card = p.1 + 1 := by
  have h0 : Finset.Iic p = Finset.Icc ⟨0, Nat.pos_of_ne_zero (by rintro rfl; exact p.elim0)⟩ p := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_Icc, Fin.le_def]
    exact ⟨fun h ↦ ⟨Nat.zero_le _, h⟩, fun h ↦ h.2⟩
  rw [h0, card_finset_Icc_fin]; simp

/-- Theorem 2: for positive car lengths `y : Fin n → ℕ`, `(prefSetPA y hy σ i).card =
paPrefCount y σ i`. -/
theorem card_prefSetPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefSetPA y hy σ i).card = paPrefCount y σ i := by
  rw [paPrefCount_def]
  split_ifs with hi0 hgt hα0
  · rw [prefSetPA_eq_singleton_of_zero y hy σ hi0, Finset.card_singleton]
  · rw [prefSetPA_eq_singleton_of_gt y hy σ (Nat.pos_of_ne_zero hi0) hgt, Finset.card_singleton]
  · have hipos := Nat.pos_of_ne_zero hi0
    have hlt : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi0) i.2⟩ < σ i :=
      lt_of_le_of_ne (le_of_not_gt hgt) fun h ↦ by
        have hval : i.1 - 1 = i.1 := congrArg Fin.val (σ.injective h); omega
    rw [prefSetPA_eq_Iic_of_small y hy σ hipos hlt (fun j hj1 hj2 ↦ by omega),
      card_finset_Iic_fin, val_partialSpotFin, partialSpotSum_def,
      (alphaBlockCount_eq_zero_iff_of_lt σ hipos hlt).mp hα0, add_comm]
  · have hipos := Nat.pos_of_ne_zero hi0
    have hlt : σ ⟨i.1 - 1, Nat.lt_trans (Nat.pred_lt hi0) i.2⟩ < σ i :=
      lt_of_le_of_ne (le_of_not_gt hgt) fun h ↦ by
        have hval : i.1 - 1 = i.1 := congrArg Fin.val (σ.injective h); omega
    cases hm : mIndex y σ i with
    | none =>
      rw [prefSetPA_eq_Iic_of_small y hy σ hipos hlt (mIndex_eq_none_iff.mp hm),
        card_finset_Iic_fin, val_partialSpotFin, partialSpotSum_def, add_comm]
    | some m =>
      obtain ⟨l, r, a₀, hlr, hri, hunion, ha0, hgap, hset⟩ :=
        prefSetPA_eq_Icc_of_mIndex_eq_some y hy σ hipos hlt hm
      dsimp only; rw [hset, card_finset_Icc_fin, val_partialSpotFin, ha0, hunion]
      have := partialSpotSum_add_sum_Ico y σ (le_of_lt hri)
      have := partialSpotSum_strictMono hy σ hlr; omega

/-- Theorem 3: `(fiberPA y σ).card = ∏ i : Fin n, paPrefCount y σ i` for positive `y`. -/
theorem card_fiberPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) :
    (fiberPA y σ).card = ∏ i : Fin n, paPrefCount y σ i := by
  rw [card_fiberPA_eq_prod_card_prefSetPA y hy σ]
  exact Finset.prod_congr rfl fun i _ ↦ card_prefSetPA y hy σ i

/-- Corollary 2: `(parkingAssortments y).card = ∑ σ, ∏ i, paPrefCount y σ i` for positive `y`. -/
theorem card_parkingAssortments_eq_sum_prod {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) :
    (parkingAssortments y).card =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, paPrefCount y σ i := by
  rw [← sum_card_fiberPA_eq_card_parkingAssortments y]
  exact Finset.sum_congr rfl fun σ _ ↦ card_fiberPA y hy σ

end PreferenceFormula

/-! ### Examples 3 & 4 and Table 1 (`y = ![1, 2, 1, 2]`, `S_4`) -/

section ExamplesAndTable1

private lemma perm4_left_inv {a b c d : Fin 4} (hinj : Function.Injective ![a, b, c, d])
    (i : Fin 4) :
    (fun y ↦ if a = y then (0 : Fin 4) else if b = y then 1 else if c = y then 2 else 3)
      (![a, b, c, d] i) = i := by
  have hne : ∀ x y : Fin 4, x ≠ y → ![a, b, c, d] x ≠ ![a, b, c, d] y :=
    fun _ _ hxy heq ↦ hxy (hinj heq)
  fin_cases i
  · simp
  · simp [show a ≠ b from hne 0 1 (by decide)]
  · simp [show a ≠ c from hne 0 2 (by decide), show b ≠ c from hne 1 2 (by decide)]
  · simp [show a ≠ d from hne 0 3 (by decide), show b ≠ d from hne 1 3 (by decide),
      show c ≠ d from hne 2 3 (by decide)]

/-- Construct a permutation in `Equiv.Perm (Fin 4)` from four distinct values. -/
def perm4 (a b c d : Fin 4) (hinj : Function.Injective ![a, b, c, d] := by decide) :
    Equiv.Perm (Fin 4) where
  toFun := ![a, b, c, d]
  invFun y := if a = y then 0 else if b = y then 1 else if c = y then 2 else 3
  left_inv := perm4_left_inv hinj
  right_inv y := by
    obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hinj y
    exact congrArg ![a, b, c, d] (perm4_left_inv hinj i)

/-- Pointwise evaluation of `perm4`. -/
@[simp, grind =] theorem perm4_apply (a b c d : Fin 4) (hinj : Function.Injective ![a, b, c, d])
    (i : Fin 4) : perm4 a b c d hinj i = ![a, b, c, d] i := by rfl

/-- The permutation `4123` (`![3, 0, 1, 2]` in zero-indexed `Fin 4`) from Examples 3 and 4. -/
def perm4123 : Equiv.Perm (Fin 4) := perm4 3 0 1 2

/-- Pointwise evaluation of `perm4123`. -/
@[simp, grind =] theorem perm4123_apply (i : Fin 4) : perm4123 i = ![3, 0, 1, 2] i := by rfl

/-- Example 3: `prefixAltRuns perm4123 0 = []`. -/
theorem example3_prefixAltRuns_0 : prefixAltRuns perm4123 0 = [] := by decide

/-- Example 3: `prefixAltRuns perm4123 1 = [[0]]` and `alphaBlock perm4123 1 1 = {0}`. -/
theorem example3_prefixAltRuns_1 :
    prefixAltRuns perm4123 1 = [[0]] ∧ alphaBlock perm4123 1 1 = {0} := by decide

/-- Example 3: `prefixAltRuns perm4123 2 = [[1], [0]]`, `betaBlock perm4123 2 1 = {1}`, and
`alphaBlock perm4123 2 1 = {0}`. -/
theorem example3_prefixAltRuns_2 :
    prefixAltRuns perm4123 2 = [[1], [0]] ∧
      betaBlock perm4123 2 1 = {1} ∧ alphaBlock perm4123 2 1 = {0} := by decide

/-- Example 3: `prefixAltRuns perm4123 3 = [[2, 1], [0]]`, `betaBlock perm4123 3 1 = {1, 2}`,
and `alphaBlock perm4123 3 1 = {0}`. -/
theorem example3_prefixAltRuns_3 :
    prefixAltRuns perm4123 3 = [[2, 1], [0]] ∧
      betaBlock perm4123 3 1 = {1, 2} ∧ alphaBlock perm4123 3 1 = {0} := by decide

/-- Example 4: for `y = ![1, 2, 1, 2]` and `σ = 4123`, the preference counts are
`1, 1, 3, 4`. -/
theorem example4_paPrefCounts :
    paPrefCount ![1, 2, 1, 2] perm4123 0 = 1 ∧ paPrefCount ![1, 2, 1, 2] perm4123 1 = 1 ∧
      paPrefCount ![1, 2, 1, 2] perm4123 2 = 3 ∧ paPrefCount ![1, 2, 1, 2] perm4123 3 = 4 := by
  decide

/-- Example 4: for `y = ![1, 2, 1, 2]` and `σ = 4123`, `(fiberPA y perm4123).card = 12`. -/
theorem example4_card_fiberPA :
    (fiberPA ![1, 2, 1, 2] perm4123).card = 12 := by
  rw [card_fiberPA ![1, 2, 1, 2] (by decide) perm4123]; decide

private def perm4Key (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma perm4Key_injective : Function.Injective perm4Key := fun a b hab ↦ by
  simp only [perm4Key, Prod.mk.injEq] at hab
  exact Equiv.ext fun i ↦ by fin_cases i <;> simp [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2]

private def table1Entries : List (Equiv.Perm (Fin 4) × ℕ) :=
  [ (perm4 0 1 2 3, 40), (perm4 1 0 2 3, 20), (perm4 2 0 1 3, 15), (perm4 3 0 1 2, 12),
    (perm4 0 1 3 2, 8),  (perm4 1 0 3 2, 4),  (perm4 2 0 3 1, 3),  (perm4 3 0 2 1, 2),
    (perm4 0 2 1 3, 10), (perm4 1 2 0 3, 15), (perm4 2 1 0 3, 5),  (perm4 3 1 0 2, 4),
    (perm4 0 2 3 1, 6),  (perm4 1 2 3 0, 12), (perm4 2 1 3 0, 4),  (perm4 3 1 2 0, 3),
    (perm4 0 3 1 2, 6),  (perm4 1 3 0 2, 6),  (perm4 2 3 0 1, 6),  (perm4 3 2 0 1, 3),
    (perm4 0 3 2 1, 2),  (perm4 1 3 2 0, 3),  (perm4 2 3 1 0, 2),  (perm4 3 2 1 0, 1) ]

private lemma table1Entries_nodup : (table1Entries.map Prod.fst).Nodup :=
  (by decide : ((table1Entries.map Prod.fst).map perm4Key).Nodup).of_map perm4Key

private lemma table1Entries_toFinset_eq_univ :
    (table1Entries.map Prod.fst).toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup table1Entries_nodup, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Table 1: explicit fiber cardinalities for all 24 permutations in `S_4` for
`y = ![1, 2, 1, 2]`. -/
theorem table1_fiberPA_cards :
    (fiberPA ![1, 2, 1, 2] (perm4 0 1 2 3)).card = 40 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 0 2 3)).card = 20 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 0 1 3)).card = 15 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 0 1 2)).card = 12 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 0 1 3 2)).card = 8 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 0 3 2)).card = 4 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 0 3 1)).card = 3 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 0 2 1)).card = 2 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 0 2 1 3)).card = 10 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 2 0 3)).card = 15 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 1 0 3)).card = 5 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 1 0 2)).card = 4 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 0 2 3 1)).card = 6 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 2 3 0)).card = 12 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 1 3 0)).card = 4 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 1 2 0)).card = 3 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 0 3 1 2)).card = 6 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 3 0 2)).card = 6 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 3 0 1)).card = 6 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 2 0 1)).card = 3 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 0 3 2 1)).card = 2 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 1 3 2 0)).card = 3 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 2 3 1 0)).card = 2 ∧
    (fiberPA ![1, 2, 1, 2] (perm4 3 2 1 0)).card = 1 := by
  simp only [card_fiberPA ![1, 2, 1, 2] (by decide)]; decide

/-- Table 1 and Corollary 2: `(parkingAssortments ![1, 2, 1, 2]).card = 192`. -/
theorem table1_card_parkingAssortments :
    (parkingAssortments (![1, 2, 1, 2] : Fin 4 → ℕ)).card = 192 := by
  rw [card_parkingAssortments_eq_sum_prod ![1, 2, 1, 2] (by decide),
    ← table1Entries_toFinset_eq_univ, List.sum_toFinset _ table1Entries_nodup]
  decide

end ExamplesAndTable1

end Papers.arxiv_2301_10830
