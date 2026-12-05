module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.UParking
public import Papers.arxiv_2311_15699.AlmostConstant

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2311_15699.InvariantSolutions

/-!
# Three-Car Minimal Invariance and Enumeration of Almost-Constant Invariant Parking

This module formalizes the three-car minimal-invariance characterization and the enumerative
theorems from Section 2 of Douglas M. Chen, *"On the Structure of Permutation Invariant Parking"*
(`arXiv:2311.15699`).

We prove the necessary and sufficient condition for a positive car-length vector `y : Fin 3 → ℕ`
to be minimally invariant (`y 0 < min (y 1) (y 2) ∧ y 1 ≠ y 0 + y 2`), construct explicit
affine-scaling bijections between permutation-invariant (and nondecreasing permutation-invariant)
parking assortments and generalized `u`-parking functions for constant and irregular
almost-constant car-length vectors, establish the Konheim–Weiss, Catalan, Pitman–Stanley, and
Bailey Catalan-triangle enumeration formulas across both the regular (`a ∣ b` or `(n - 1) * a < b`)
and irregular (`¬ a ∣ b` and `b < (n - 1) * a`) regimes, prove the closed-form specializations for
`b / a ∈ {0, 1, 2}`, and verify concrete irregular examples together with a counterexample to the
typographical discrepancy between the introductory summary formula and Corollary 2.16.

## Main declarations

* `Papers.arxiv_2311_15699.isMinimallyInvariant_three_iff`: exact characterization of minimally
  invariant positive car-length vectors of length `3`.
* `Papers.arxiv_2311_15699.constInvariantEquivUParking`,
  `Papers.arxiv_2311_15699.constInvariantEquivUParking_def`,
  `Papers.arxiv_2311_15699.constInvariantEquivUParking_apply_coe`,
  `Papers.arxiv_2311_15699.constInvariantEquivUParking_symm_apply_coe`,
  `Papers.arxiv_2311_15699.constNondecInvariantEquivUParking`,
  `Papers.arxiv_2311_15699.constNondecInvariantEquivUParking_def`,
  `Papers.arxiv_2311_15699.constNondecInvariantEquivUParking_apply_coe`,
  `Papers.arxiv_2311_15699.constNondecInvariantEquivUParking_symm_apply_coe`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_const`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_const`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_const_eq_choose_div`:
  affine-scaling bijections and `(n + 1) ^ (n - 1)` / Catalan counts for constant car lengths.
* `Papers.arxiv_2311_15699.card_invariantParkingAssortments_almostConstant_of_dvd_or_gt`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_almostConstant_of_dvd_or_gt`,
  `card_nondecInvariantParkingAssortments_almostConstant_of_dvd_or_gt_eq_choose_div`,
  `Papers.arxiv_2311_15699.almostConstant_regular_characterization_and_card`:
  regular almost-constant enumeration and combined characterization and count theorem.
* `Papers.arxiv_2311_15699.almostConstantSmallEquivUParking`,
  `Papers.arxiv_2311_15699.almostConstantSmallEquivUParking_def`,
  `Papers.arxiv_2311_15699.almostConstantSmallEquivUParking_apply_coe`,
  `Papers.arxiv_2311_15699.almostConstantSmallEquivUParking_symm_apply_coe`,
  `Papers.arxiv_2311_15699.almostConstantSmallNondecEquivUParking`,
  `Papers.arxiv_2311_15699.almostConstantSmallNondecEquivUParking_def`,
  `Papers.arxiv_2311_15699.almostConstantSmallNondecEquivUParking_apply_coe`,
  `Papers.arxiv_2311_15699.almostConstantSmallNondecEquivUParking_symm_apply_coe`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_almostConstant_of_not_dvd_of_lt`,
  `mul_card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt`,
  `Papers.arxiv_2311_15699.almostConstant_irregular_characterization_and_card`:
  truncated-staircase bijections, Pitman–Stanley and Catalan-triangle enumerations, and combined
  irregular almost-constant theorem.
* `Papers.arxiv_2311_15699.card_invariantParkingAssortments_almostConstant_div_eq_zero`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_almostConstant_div_eq_one`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_almostConstant_div_eq_two`,
  `Papers.arxiv_2311_15699.almostConstant_irreg_intro_formula_counterexample`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_example_322`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_example_5222`:
  closed-form specializations `1`, `2 ^ n - 1`, and `3 ^ n - 2 ^ n - n` for `b / a = 0, 1, 2`,
  typographical-discrepancy witness `(1, 2, 2)`, and concrete checks `(3, 2, 2)` and `(5, 2, 2, 2)`.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{mainthm: almostconstant}` parts
  `\label{mainthm: almostconstantreg}` and `\label{mainthm: almostconstantirreg}`.
* Section 2 (`\label{section: almostconstant}`): `\label{theorem: mi3}`,
  `\label{theorem: constantcounting}`, `\label{corollary: easycounting}`,
  `\label{lemma: pitmanstanley}` (via `Combinatorics.card_uParkingFunctions_pitmanStanley`),
  `\label{corollary: weirdcounting}`, `\label{claim: simplifycount}`, `\label{claim: CTrec}`
  (via `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase`), and Remark 2.17.
-/

public section

namespace Papers.arxiv_2311_15699

open Combinatorics

/-! ### Minimally invariant car-length vectors of length `3` -/

private lemma not_isParkingAssortment_one_pref_one {y : Fin 3 → ℕ} (hy : ∀ i, 0 < y i)
    {w : ℕ} (hw_gt : y 0 + 1 < w) (hw_ne : w + y 1 - 1 ≠ y 0 + y 1 + y 2) :
    ¬ IsParkingAssortment y ![1, w, 1] := by
  intro hpa
  have hm_eq : ∑ j : Fin 3, y j = y 0 + y 1 + y 2 := Fin.sum_univ_three y
  obtain ⟨pos, _, hle, hub, _, hunion, hmin⟩ :=
    exists_parkedPositions_of_isParkingAssortment hy hpa
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  have hpos0 : pos 0 = 1 := by
    have h1 : 1 ≤ pos 0 := by simpa using hle 0
    refine le_antisymm ?_ h1
    by_contra hgt
    refine hmin 0 1 (by simp) (not_le.mp hgt) ⟨by omega, ?_⟩
    have hempty : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
    rw [hempty]; simp
  have hw_le_pos1 : w ≤ pos 1 := by simpa using hle 1
  have hub1 := hub 1
  have hpos1 : pos 1 = w := by
    refine le_antisymm ?_ hw_le_pos1
    by_contra hgt
    refine hmin 1 w (by simp) (not_le.mp hgt) ⟨by omega, ?_⟩
    have hfilt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [hfilt1, Finset.singleton_biUnion, hpos0, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc] at hq1 hq2
    omega
  have hw_end_lt : w + y 1 - 1 < y 0 + y 1 + y 2 := by omega
  have hq1_mem : y 0 + 1 ∈ Finset.Icc 1 (∑ j : Fin 3, y j) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← hunion, Finset.mem_biUnion] at hq1_mem
  obtain ⟨i₁, _, hi₁⟩ := hq1_mem
  have hpos2_le : pos 2 ≤ y 0 + 1 := by
    rw [Finset.mem_Icc] at hi₁
    fin_cases i₁ <;> dsimp at hi₁
    · rw [hpos0] at hi₁; omega
    · rw [hpos1] at hi₁; omega
    · exact hi₁.1
  have hq2_mem : y 0 + y 1 + y 2 ∈ Finset.Icc 1 (∑ j : Fin 3, y j) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← hunion, Finset.mem_biUnion] at hq2_mem
  obtain ⟨i₂, _, hi₂⟩ := hq2_mem
  have hpos2_ge : y 0 + y 1 + y 2 ≤ pos 2 + y 2 - 1 := by
    rw [Finset.mem_Icc] at hi₂
    fin_cases i₂ <;> dsimp at hi₂
    · rw [hpos0] at hi₂; omega
    · rw [hpos1] at hi₂; omega
    · exact hi₂.2
  omega

/-- A positive car-length vector `y : Fin 3 → ℕ` is minimally invariant if and only if
`y 0 < min (y 1) (y 2)` and `y 1 ≠ y 0 + y 2`. -/
theorem isMinimallyInvariant_three_iff {y : Fin 3 → ℕ} (hy : ∀ i, 0 < y i) :
    IsMinimallyInvariant y ↔ y 0 < min (y 1) (y 2) ∧ y 1 ≠ y 0 + y 2 := by
  have herase1 : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
  constructor
  · intro hmin
    obtain ⟨h1, h2⟩ := necc_of_isMinimallyInvariant_forall (by decide : 0 < 3) hy hmin
    have hy01 : y 0 < y 1 := h1 1 (by decide)
    have hy02 : y 0 < y 2 := h1 2 (by decide)
    have h2' : y 1 ≠ ∑ j ∈ Finset.univ.erase (1 : Fin 3), y j := h2 1 rfl
    rw [herase1, Finset.sum_pair (by decide)] at h2'
    exact ⟨lt_min hy01 hy02, h2'⟩
  · rintro ⟨hmin_lt, hne_sum⟩
    obtain ⟨hy01, hy02⟩ := lt_min_iff.mp hmin_lt
    by_contra hnot
    have hchar_ne : parkingChar y ≠ 0 := fun h0 ↦
      hnot ((parkingChar_eq_zero_iff_isMinimallyInvariant hy).mp h0)
    obtain ⟨x, hx_mem, hx_deg⟩ :=
      exists_mem_invariantParkingAssortments_parkingDegree_eq_of_le hy (d := 1) (by omega)
    have hx : IsInvariantParkingAssortment y x := mem_invariantParkingAssortments.mp hx_mem
    rw [parkingDegree_def, Finset.card_eq_one] at hx_deg
    obtain ⟨i₀, hi₀⟩ := hx_deg
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin 3 ↦ x i ≠ 1) := by rw [hi₀]; simp
    have hxi₀_ne : x i₀ ≠ 1 := (Finset.mem_filter.mp hi₀_mem).2
    have hxi₀_ge : 1 ≤ x i₀ := hx.isParkingAssortment.one_le i₀
    set w := x i₀
    have hw_gt1 : 1 < w := by omega
    have hw_sol : w ∈ invariantSolutions y :=
      mem_invariantSolutions_of_isInvariantParkingAssortment hy hx i₀
    obtain ⟨b, hb0, hb01, hw_eq⟩ :=
      exists_binary_comb_of_mem_invariantSolutions (by decide : 0 < 3) hy hw_sol
    change b 0 = 0 at hb0
    rw [Fin.sum_univ_three, hb0, zero_mul, zero_add] at hw_eq
    have hinv_w : IsInvariantParkingAssortment y (singleNonOnePref 3 w) :=
      (mem_invariantSolutions (by decide)).mp hw_sol
    have hpa_swap : IsParkingAssortment y ![1, w, 1] := by
      have h := isInvariantParkingAssortment_iff.mp hinv_w (Equiv.swap (1 : Fin 3) 2)
      have heq : (singleNonOnePref 3 w ∘ Equiv.swap (1 : Fin 3) 2) = ![1, w, 1] := by
        ext i; fin_cases i <;> simp [singleNonOnePref_apply, Equiv.swap_apply_def]
      rwa [heq] at h
    rcases hb01 1 with hb1 | hb1 <;> rcases hb01 2 with hb2 | hb2
    · rw [hb1, hb2] at hw_eq; omega
    · rw [hb1, hb2, zero_mul, zero_add, one_mul] at hw_eq; rw [hw_eq] at hpa_swap
      have hy0 := hy 0
      exact not_isParkingAssortment_one_pref_one hy (by omega) (by omega) hpa_swap
    · rw [hb1, hb2, one_mul, zero_mul, add_zero] at hw_eq; rw [hw_eq] at hpa_swap
      exact not_isParkingAssortment_one_pref_one hy (by omega) (by omega) hpa_swap
    · rw [hb1, hb2, one_mul, one_mul] at hw_eq
      have htail : (Finset.univ.filter fun j : Fin 3 ↦ 0 < j.1) = {1, 2} := by decide
      have htail_sum : 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 0 < j.1), y j = w := by
        rw [htail, Finset.sum_pair (by decide), hw_eq]
      have hge := first_ge_of_one_add_tail_sum_mem_invariantSolutions (by decide : 0 < 3) hy
        (htail_sum.symm ▸ hw_sol) 1
      change y 1 ≤ y 0 at hge
      omega

/-! ### Affine-scaling equivalence engine between invariant parking assortments and `u`-parking -/

private lemma scaleDown_scaleUp {a k : ℕ} (ha : 0 < a) (hk : 1 ≤ k) :
    1 + (1 + (k - 1) * a - 1) / a = k := by
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ ha]
  omega

private lemma scaleUp_scaleDown_of_mem_image {a v M : ℕ} (ha : 0 < a)
    (hv : v ∈ (Finset.Icc 1 M).image (fun k ↦ 1 + (k - 1) * a)) :
    1 + (v - 1) / a ∈ Finset.Icc 1 M ∧ 1 + (1 + (v - 1) / a - 1) * a = v := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hd : 1 + (1 + (k - 1) * a - 1) / a = k := scaleDown_scaleUp ha hk1
  exact ⟨hd.symm ▸ hk, by rw [hd]⟩

private lemma isUParkingFunction_scaleDown {n a : ℕ} {y u x : Fin n → ℕ} (ha : 0 < a)
    (hchar : ∀ z : Fin n → ℕ,
      IsInvariantParkingAssortment y z ↔
        ∀ i : Fin n, (z ∘ Tuple.sort z) i ∈ (Finset.Icc 1 (u i)).image (fun k ↦ 1 + (k - 1) * a))
    (hx : IsInvariantParkingAssortment y x) :
    IsUParkingFunction u (fun i ↦ 1 + (x i - 1) / a) := by
  have hx' := (hchar x).mp hx
  let φ : Fin n → ℕ := fun i ↦ 1 + (x i - 1) / a
  have hmono : Monotone (φ ∘ Tuple.sort x) := fun i j hij ↦
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Tuple.monotone_sort x hij) 1)) 1
  have hsort : φ ∘ Tuple.sort φ = φ ∘ Tuple.sort x :=
    Tuple.unique_monotone (Tuple.monotone_sort φ) hmono
  rw [isUParkingFunction_iff, hsort]
  exact ⟨fun _ ↦ Nat.le_add_right 1 _, fun i ↦
    (Finset.mem_Icc.mp (scaleUp_scaleDown_of_mem_image ha (hx' i)).1).2⟩

private lemma isInvariantParkingAssortment_scaleUp {n a : ℕ} {y u p : Fin n → ℕ}
    (hchar : ∀ z : Fin n → ℕ,
      IsInvariantParkingAssortment y z ↔
        ∀ i : Fin n, (z ∘ Tuple.sort z) i ∈ (Finset.Icc 1 (u i)).image (fun k ↦ 1 + (k - 1) * a))
    (hp : IsUParkingFunction u p) :
    IsInvariantParkingAssortment y (fun i ↦ 1 + (p i - 1) * a) := by
  have hp' := isUParkingFunction_iff.mp hp
  let ψ : Fin n → ℕ := fun i ↦ 1 + (p i - 1) * a
  have hmono : Monotone (ψ ∘ Tuple.sort p) := fun i j hij ↦
    Nat.add_le_add_left (Nat.mul_le_mul_right a
      (Nat.sub_le_sub_right (Tuple.monotone_sort p hij) 1)) 1
  rw [hchar, Tuple.unique_monotone (Tuple.monotone_sort ψ) hmono]
  exact fun i ↦ Finset.mem_image.mpr
    ⟨(p ∘ Tuple.sort p) i, Finset.mem_Icc.mpr ⟨hp'.1 (Tuple.sort p i), hp'.2 i⟩, rfl⟩

private def scaleInvariantEquivUParking {n a : ℕ} {y u : Fin n → ℕ} (ha : 0 < a)
    (hchar : ∀ x : Fin n → ℕ,
      IsInvariantParkingAssortment y x ↔
        ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈ (Finset.Icc 1 (u i)).image (fun k ↦ 1 + (k - 1) * a)) :
    invariantParkingAssortments y ≃ uParkingFunctions u where
  toFun x := ⟨fun i ↦ 1 + (x.1 i - 1) / a,
    mem_uParkingFunctions.mpr
      (isUParkingFunction_scaleDown ha hchar (mem_invariantParkingAssortments.mp x.2))⟩
  invFun p := ⟨fun i ↦ 1 + (p.1 i - 1) * a,
    mem_invariantParkingAssortments.mpr
      (isInvariantParkingAssortment_scaleUp hchar (mem_uParkingFunctions.mp p.2))⟩
  left_inv x := by
    have hx := (hchar x.1).mp (mem_invariantParkingAssortments.mp x.2)
    ext j; have hj := hx ((Tuple.sort x.1).symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hj
    exact (scaleUp_scaleDown_of_mem_image ha hj).2
  right_inv p := by
    have hp := isUParkingFunction_iff.mp (mem_uParkingFunctions.mp p.2)
    ext j; exact scaleDown_scaleUp ha (hp.1 j)

private def scaleNondecInvariantEquivUParking {n a : ℕ} {y u : Fin n → ℕ} (ha : 0 < a)
    (hchar : ∀ x : Fin n → ℕ,
      IsInvariantParkingAssortment y x ↔
        ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈ (Finset.Icc 1 (u i)).image (fun k ↦ 1 + (k - 1) * a)) :
    nondecInvariantParkingAssortments y ≃ nondecUParkingFunctions u where
  toFun x := ⟨fun i ↦ 1 + (x.1 i - 1) / a, by
    obtain ⟨hx_inv, hx_mono⟩ := mem_nondecInvariantParkingAssortments.mp x.2
    exact mem_nondecUParkingFunctions.mpr
      ⟨isUParkingFunction_scaleDown ha hchar hx_inv, fun i j hij ↦
        Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right (hx_mono hij) 1)) 1⟩⟩
  invFun p := ⟨fun i ↦ 1 + (p.1 i - 1) * a, by
    obtain ⟨hp_upf, hp_mono⟩ := mem_nondecUParkingFunctions.mp p.2
    exact mem_nondecInvariantParkingAssortments.mpr
      ⟨isInvariantParkingAssortment_scaleUp hchar hp_upf, fun i j hij ↦
        Nat.add_le_add_left (Nat.mul_le_mul_right a (Nat.sub_le_sub_right (hp_mono hij) 1)) 1⟩⟩
  left_inv x := by
    have hx := (hchar x.1).mp (mem_nondecInvariantParkingAssortments.mp x.2).1
    ext j; have hj := hx ((Tuple.sort x.1).symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hj
    exact (scaleUp_scaleDown_of_mem_image ha hj).2
  right_inv p := by
    have hp := isUParkingFunction_iff.mp (mem_nondecUParkingFunctions.mp p.2).1
    ext j; exact scaleDown_scaleUp ha (hp.1 j)

/-! ### Constant car-length enumeration -/

/-- Affine-scaling equivalence `x_i ↦ 1 + (x_i - 1) / a` between permutation-invariant parking
assortments for the constant length vector `(a, …, a)` and classical `1`-indexed staircase
`u`-parking functions (`0 < n`, `0 < a`). -/
def constInvariantEquivUParking {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    invariantParkingAssortments (fun _ : Fin n ↦ a) ≃
      uParkingFunctions (fun i : Fin n ↦ i.1 + 1) :=
  scaleInvariantEquivUParking ha fun _ ↦ isInvariantParkingAssortment_const_iff hn ha

/-- Definitional action of `Combinatorics.constInvariantEquivUParking` on underlying tuples. -/
theorem constInvariantEquivUParking_def {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (x : invariantParkingAssortments (fun _ : Fin n ↦ a)) :
    (constInvariantEquivUParking hn ha x : Fin n → ℕ) = fun i ↦ 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem constInvariantEquivUParking_apply_coe {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (x : invariantParkingAssortments (fun _ : Fin n ↦ a)) (i : Fin n) :
    (constInvariantEquivUParking hn ha x : Fin n → ℕ) i = 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem constInvariantEquivUParking_symm_apply_coe {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (p : uParkingFunctions (fun i : Fin n ↦ i.1 + 1)) (i : Fin n) :
    ((constInvariantEquivUParking hn ha).symm p : Fin n → ℕ) i = 1 + (p.1 i - 1) * a := by rfl

/-- Affine-scaling equivalence `x_i ↦ 1 + (x_i - 1) / a` between nondecreasing
permutation-invariant parking assortments for `(a, …, a)` and nondecreasing staircase `u`-parking
functions (`0 < n`, `0 < a`). -/
def constNondecInvariantEquivUParking {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    nondecInvariantParkingAssortments (fun _ : Fin n ↦ a) ≃
      nondecUParkingFunctions (fun i : Fin n ↦ i.1 + 1) :=
  scaleNondecInvariantEquivUParking ha fun _ ↦ isInvariantParkingAssortment_const_iff hn ha

/-- Definitional action of `Combinatorics.constNondecInvariantEquivUParking` on underlying tuples.
-/
theorem constNondecInvariantEquivUParking_def {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (x : nondecInvariantParkingAssortments (fun _ : Fin n ↦ a)) :
    (constNondecInvariantEquivUParking hn ha x : Fin n → ℕ) = fun i ↦ 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem constNondecInvariantEquivUParking_apply_coe {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (x : nondecInvariantParkingAssortments (fun _ : Fin n ↦ a)) (i : Fin n) :
    (constNondecInvariantEquivUParking hn ha x : Fin n → ℕ) i = 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem constNondecInvariantEquivUParking_symm_apply_coe {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (p : nondecUParkingFunctions (fun i : Fin n ↦ i.1 + 1)) (i : Fin n) :
    ((constNondecInvariantEquivUParking hn ha).symm p : Fin n → ℕ) i = 1 + (p.1 i - 1) * a := by
  rfl

/-- For constant car lengths `(a, …, a)` (`0 < n`, `0 < a`),
`#(invariantParkingAssortments (fun _ ↦ a)) = (n + 1) ^ (n - 1)`. -/
theorem card_invariantParkingAssortments_const {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    (invariantParkingAssortments (fun _ : Fin n ↦ a)).card = (n + 1) ^ (n - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (constInvariantEquivUParking hn ha),
    Fintype.card_coe, card_uParkingFunctions_staircase]

/-- For constant car lengths `(a, …, a)` (`0 < n`, `0 < a`),
`#(nondecInvariantParkingAssortments (fun _ ↦ a)) = catalan n`. -/
theorem card_nondecInvariantParkingAssortments_const {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    (nondecInvariantParkingAssortments (fun _ : Fin n ↦ a)).card = catalan n := by
  rw [← Fintype.card_coe, Fintype.card_congr (constNondecInvariantEquivUParking hn ha),
    Fintype.card_coe, card_nondecUParkingFunctions_staircase]

/-- Binomial-quotient form of the nondecreasing constant car-length count:
`#(nondecInvariantParkingAssortments (fun _ ↦ a)) = (2 * n).choose n / (n + 1)`
(`0 < n`, `0 < a`). -/
theorem card_nondecInvariantParkingAssortments_const_eq_choose_div {n a : ℕ}
    (hn : 0 < n) (ha : 0 < a) :
    (nondecInvariantParkingAssortments (fun _ : Fin n ↦ a)).card =
      (2 * n).choose n / (n + 1) := by
  rw [card_nondecInvariantParkingAssortments_const hn ha]
  have hcat := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom] at hcat
  rw [← hcat, Nat.mul_div_right _ (Nat.succ_pos n)]

/-! ### Regular almost-constant enumeration -/

/-- When `a ∣ b` or `(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`),
`#(invariantParkingAssortments (almostConstant n b a)) = (n + 1) ^ (n - 1)`. -/
theorem card_invariantParkingAssortments_almostConstant_of_dvd_or_gt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (h : a ∣ b ∨ (n - 1) * a < b) :
    (invariantParkingAssortments (almostConstant n b a)).card = (n + 1) ^ (n - 1) := by
  rw [invariantParkingAssortments_almostConstant_eq_const hn hb ha h]
  exact card_invariantParkingAssortments_const (by omega) ha

/-- When `a ∣ b` or `(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`),
`#(nondecInvariantParkingAssortments (almostConstant n b a)) = catalan n`. -/
theorem card_nondecInvariantParkingAssortments_almostConstant_of_dvd_or_gt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (h : a ∣ b ∨ (n - 1) * a < b) :
    (nondecInvariantParkingAssortments (almostConstant n b a)).card = catalan n := by
  rw [nondecInvariantParkingAssortments_def,
    invariantParkingAssortments_almostConstant_eq_const hn hb ha h,
    ← nondecInvariantParkingAssortments_def]
  exact card_nondecInvariantParkingAssortments_const (by omega) ha

/-- Binomial-quotient form of the regular almost-constant nondecreasing count: when `a ∣ b` or
`(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`),
`#(nondecInvariantParkingAssortments (almostConstant n b a)) = (2 * n).choose n / (n + 1)`. -/
theorem card_nondecInvariantParkingAssortments_almostConstant_of_dvd_or_gt_eq_choose_div
    {n b a : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (h : a ∣ b ∨ (n - 1) * a < b) :
    (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (2 * n).choose n / (n + 1) := by
  rw [nondecInvariantParkingAssortments_def,
    invariantParkingAssortments_almostConstant_eq_const hn hb ha h,
    ← nondecInvariantParkingAssortments_def]
  exact card_nondecInvariantParkingAssortments_const_eq_choose_div (by omega) ha

/-- Combined regular almost-constant characterization and enumeration: when `a ∣ b` or
`(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`), `x` is a permutation-invariant parking assortment
for `almostConstant n b a` iff `(x ∘ Tuple.sort x) i ∈ {1 + (k - 1) * a | k ∈ [1, i + 1]}` for all
`i`, `#PA^{inv}_n(y) = (n + 1) ^ (n - 1)`, and `#PA^{inv,↑}_n(y) = (2 * n).choose n / (n + 1)`. -/
theorem almostConstant_regular_characterization_and_card {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (h : a ∣ b ∨ (n - 1) * a < b) :
    (∀ x : Fin n → ℕ,
      IsInvariantParkingAssortment (almostConstant n b a) x ↔
        ∀ i : Fin n,
          (x ∘ Tuple.sort x) i ∈ (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a)) ∧
    (invariantParkingAssortments (almostConstant n b a)).card = (n + 1) ^ (n - 1) ∧
    (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (2 * n).choose n / (n + 1) := by
  refine ⟨fun x ↦ ?_,
    card_invariantParkingAssortments_almostConstant_of_dvd_or_gt hn hb ha h,
    card_nondecInvariantParkingAssortments_almostConstant_of_dvd_or_gt_eq_choose_div hn hb ha h⟩
  rcases h with hdvd | hgt
  · exact isInvariantParkingAssortment_almostConstant_iff_of_dvd hn hb ha hdvd
  · exact isInvariantParkingAssortment_almostConstant_iff_of_gt hn hb ha hgt

/-! ### Irregular almost-constant enumeration -/

/-- Affine-scaling equivalence `x_i ↦ 1 + (x_i - 1) / a` between permutation-invariant parking
assortments for `almostConstant n b a` (`¬ a ∣ b`) and `u`-parking functions for
`truncatedStaircase n (b / a)`. -/
def almostConstantSmallEquivUParking {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) :
    invariantParkingAssortments (almostConstant n b a) ≃
      uParkingFunctions (truncatedStaircase n (b / a)) :=
  scaleInvariantEquivUParking ha fun x ↦ by
    simpa only [truncatedStaircase_apply] using
      isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min
        (x := x) hn hb ha hndvd

/-- Definitional action of `Combinatorics.almostConstantSmallEquivUParking` on underlying tuples.
-/
theorem almostConstantSmallEquivUParking_def {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (x : invariantParkingAssortments (almostConstant n b a)) :
    (almostConstantSmallEquivUParking hn hb ha hndvd x : Fin n → ℕ) =
      fun i ↦ 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem almostConstantSmallEquivUParking_apply_coe {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (x : invariantParkingAssortments (almostConstant n b a)) (i : Fin n) :
    (almostConstantSmallEquivUParking hn hb ha hndvd x : Fin n → ℕ) i =
      1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem almostConstantSmallEquivUParking_symm_apply_coe {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (p : uParkingFunctions (truncatedStaircase n (b / a))) (i : Fin n) :
    ((almostConstantSmallEquivUParking hn hb ha hndvd).symm p : Fin n → ℕ) i =
      1 + (p.1 i - 1) * a := by rfl

/-- Affine-scaling equivalence `x_i ↦ 1 + (x_i - 1) / a` between nondecreasing
permutation-invariant parking assortments for `almostConstant n b a` (`¬ a ∣ b`) and nondecreasing
`u`-parking functions for `truncatedStaircase n (b / a)`. -/
def almostConstantSmallNondecEquivUParking {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) :
    nondecInvariantParkingAssortments (almostConstant n b a) ≃
      nondecUParkingFunctions (truncatedStaircase n (b / a)) :=
  scaleNondecInvariantEquivUParking ha fun x ↦ by
    simpa only [truncatedStaircase_apply] using
      isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min
        (x := x) hn hb ha hndvd

/-- Definitional action of `Combinatorics.almostConstantSmallNondecEquivUParking` on underlying
tuples. -/
theorem almostConstantSmallNondecEquivUParking_def {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (x : nondecInvariantParkingAssortments (almostConstant n b a)) :
    (almostConstantSmallNondecEquivUParking hn hb ha hndvd x : Fin n → ℕ) =
      fun i ↦ 1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem almostConstantSmallNondecEquivUParking_apply_coe {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (x : nondecInvariantParkingAssortments (almostConstant n b a)) (i : Fin n) :
    (almostConstantSmallNondecEquivUParking hn hb ha hndvd x : Fin n → ℕ) i =
      1 + (x.1 i - 1) / a := by rfl

@[simp, grind =]
theorem almostConstantSmallNondecEquivUParking_symm_apply_coe {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (p : nondecUParkingFunctions (truncatedStaircase n (b / a))) (i : Fin n) :
    ((almostConstantSmallNondecEquivUParking hn hb ha hndvd).symm p : Fin n → ℕ) i =
      1 + (p.1 i - 1) * a := by rfl

private lemma div_add_one_lt_of_lt_pred_mul {n b a : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlt : b < (n - 1) * a) : b / a + 1 < n := by
  have hdiv : b / a < n - 1 := (Nat.div_lt_iff_lt_mul ha).mpr hlt
  omega

/-- Pitman–Stanley enumeration of permutation-invariant parking assortments for
`almostConstant n b a` in the irregular regime `¬ a ∣ b` and `b < (n - 1) * a`. -/
theorem card_invariantParkingAssortments_almostConstant_of_not_dvd_of_lt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) (hlt : b < (n - 1) * a) :
    ((invariantParkingAssortments (almostConstant n b a)).card : ℤ) =
      ∑ j ∈ Finset.range (n - b / a),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - b / a - j : ℕ) : ℤ) ^ j *
          ((n - j + 1 : ℕ) : ℤ) ^ (n - j - 1) := by
  have hcard : (invariantParkingAssortments (almostConstant n b a)).card =
      (uParkingFunctions (truncatedStaircase n (b / a))).card := by
    rw [← Fintype.card_coe,
      Fintype.card_congr (almostConstantSmallEquivUParking hn hb ha hndvd), Fintype.card_coe]
  rw [hcard]
  exact card_uParkingFunctions_truncatedStaircase (div_add_one_lt_of_lt_pred_mul hn ha hlt)

/-- Clearing-denominators Catalan-triangle identity for nondecreasing invariant parking assortments
of `almostConstant n b a` when `¬ a ∣ b` and `b < (n - 1) * a`. -/
theorem mul_card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) (hlt : b < (n - 1) * a) :
    (n + 1) * (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (n - b / a + 1) * (n + b / a).choose (b / a) := by
  have hcard : (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (nondecUParkingFunctions (truncatedStaircase n (b / a))).card := by
    rw [← Fintype.card_coe,
      Fintype.card_congr (almostConstantSmallNondecEquivUParking hn hb ha hndvd),
      Fintype.card_coe]
  have hlt_n := div_add_one_lt_of_lt_pred_mul hn ha hlt
  rw [hcard]
  exact mul_card_nondecUParkingFunctions_truncatedStaircase (by omega)

/-- Bailey Catalan-triangle enumeration of nondecreasing permutation-invariant parking assortments
for `almostConstant n b a` when `¬ a ∣ b` and `b < (n - 1) * a`. -/
theorem card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) (hlt : b < (n - 1) * a) :
    (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (n - b / a + 1) * (n + b / a).choose (b / a) / (n + 1) := by
  rw [← mul_card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt
    hn hb ha hndvd hlt, Nat.mul_div_right _ (Nat.succ_pos n)]

/-- Combined irregular almost-constant characterization and enumeration: when `¬ a ∣ b` and
`b < (n - 1) * a` (`2 ≤ n`, `0 < b`, `0 < a`), `x` is permutation-invariant iff its order
statistics lie in the `b / a + 1`-truncated arithmetic progression, together with the
Pitman–Stanley and Bailey Catalan-triangle cardinality formulas. -/
theorem almostConstant_irregular_characterization_and_card {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b) (hlt : b < (n - 1) * a) :
    (∀ x : Fin n → ℕ,
      IsInvariantParkingAssortment (almostConstant n b a) x ↔
        ∀ i : Fin n,
          (x ∘ Tuple.sort x) i ∈
            if i.1 + 1 ≤ b / a + 1 then
              (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a)
            else
              (Finset.Icc 1 (b / a + 1)).image (fun k ↦ 1 + (k - 1) * a)) ∧
    ((invariantParkingAssortments (almostConstant n b a)).card : ℤ) =
      ∑ j ∈ Finset.range (n - b / a),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - b / a - j : ℕ) : ℤ) ^ j *
          ((n - j + 1 : ℕ) : ℤ) ^ (n - j - 1) ∧
    (nondecInvariantParkingAssortments (almostConstant n b a)).card =
      (n - b / a + 1) * (n + b / a).choose (b / a) / (n + 1) :=
  ⟨fun _ ↦ isInvariantParkingAssortment_almostConstant_iff_of_not_dvd hn hb ha hndvd,
    card_invariantParkingAssortments_almostConstant_of_not_dvd_of_lt hn hb ha hndvd hlt,
    card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt hn hb ha hndvd hlt⟩

/-! ### Closed-form specializations for small `b / a`, discrepancy witness, and concrete checks -/

private lemma card_uParkingFunctions_truncatedStaircase_zero (n : ℕ) :
    (uParkingFunctions (truncatedStaircase n 0)).card = 1 := by
  have hset : uParkingFunctions (truncatedStaircase n 0) = {fun _ : Fin n ↦ 1} := by
    ext p; simp only [mem_uParkingFunctions, isUParkingFunction_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hp1, hle⟩ ↦ funext fun j ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩
    have hj : p j = (p ∘ Tuple.sort p) ((Tuple.sort p).symm j) := by simp
    have hb := hle ((Tuple.sort p).symm j)
    simp only [truncatedStaircase_apply, zero_add, Nat.min_eq_right (Nat.succ_pos _)] at hb
    have h1 := hp1 j; omega
  rw [hset, Finset.card_singleton]

private lemma card_uParkingFunctions_truncatedStaircase_one {n : ℕ} (hn : 1 ≤ n) :
    (uParkingFunctions (truncatedStaircase n 1)).card = 2 ^ n - 1 := by
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 2
  let i₀ : Fin n := ⟨0, hn⟩
  have ht0 : truncatedStaircase n 1 i₀ = 1 := by simp [truncatedStaircase_apply, i₀]
  have hset : uParkingFunctions (truncatedStaircase n 1) = B.erase (fun _ : Fin n ↦ 2) := by
    ext p
    simp only [mem_uParkingFunctions, isUParkingFunction_iff, Finset.mem_erase, B,
      Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun ⟨hp1, hle⟩ ↦ ⟨fun htwo ↦ ?_, fun j ↦ ⟨hp1 j, ?_⟩⟩, fun ⟨hne, hbnd⟩ ↦
      ⟨fun j ↦ (hbnd j).1, fun i ↦ ?_⟩⟩
    · have hb0 := hle i₀; rw [ht0, htwo] at hb0; simp at hb0
    · have hj : p j = (p ∘ Tuple.sort p) ((Tuple.sort p).symm j) := by simp
      have hb := hle ((Tuple.sort p).symm j); simp only [truncatedStaircase_apply] at hb; omega
    · by_cases hi0 : i.1 = 0
      · obtain ⟨k, hk⟩ : ∃ k : Fin n, p k = 1 := by
          by_contra hall; push Not at hall
          exact hne (funext fun k ↦ by have := hbnd k; have := hall k; omega)
        let r₀ := (Tuple.sort p).symm k
        have hle0 : (p ∘ Tuple.sort p) i₀ ≤ (p ∘ Tuple.sort p) r₀ :=
          Tuple.monotone_sort p (Fin.le_def.mpr (Nat.zero_le r₀.1))
        have hr₀ : (p ∘ Tuple.sort p) r₀ = 1 := by simp [r₀, hk]
        rw [show i = i₀ from Fin.ext hi0, ht0]; omega
      · have hp2 := (hbnd (Tuple.sort p i)).2
        simp only [Function.comp_apply, truncatedStaircase_apply]; omega
  have htwo_mem : (fun _ : Fin n ↦ 2) ∈ B :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [hset, Finset.card_erase_of_mem htwo_mem, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.card_Icc]

private lemma card_uParkingFunctions_truncatedStaircase_two {n : ℕ} (hn : 2 ≤ n) :
    (uParkingFunctions (truncatedStaircase n 2)).card = 3 ^ n - 2 ^ n - n := by
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 3
  let B₁ : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 2 3
  let φ : Fin n → (Fin n → ℕ) := fun k ↦ Function.update (fun _ : Fin n ↦ 3) k 1
  let B₂ : Finset (Fin n → ℕ) := Finset.univ.image φ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have ht0 : truncatedStaircase n 2 i₀ = 1 := by simp [truncatedStaircase_apply, i₀]
  have ht1 : truncatedStaircase n 2 i₁ = 2 := by simp [truncatedStaircase_apply, i₁]
  have hset : uParkingFunctions (truncatedStaircase n 2) = B \ (B₁ ∪ B₂) := by
    ext p
    simp only [mem_uParkingFunctions, isUParkingFunction_iff, Finset.mem_sdiff, Finset.mem_union,
      B, B₁, B₂, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_forall, not_exists]
    constructor
    · rintro ⟨hp1, hle⟩
      refine ⟨fun j ↦ ⟨hp1 j, ?_⟩, ⟨Tuple.sort p i₀, fun hge2 ↦ ?_⟩, ?_⟩
      · have hj : p j = (p ∘ Tuple.sort p) ((Tuple.sort p).symm j) := by simp
        have hb := hle ((Tuple.sort p).symm j); simp only [truncatedStaircase_apply] at hb; omega
      · have hb0 := hle i₀; rw [ht0, Function.comp_apply] at hb0; omega
      · rintro k rfl
        by_cases hs0 : Tuple.sort (φ k) i₀ = k
        · have hs1 : Tuple.sort (φ k) i₁ ≠ k := fun hs1 ↦
            hi₀_ne_i₁ ((Tuple.sort (φ k)).injective (hs0.trans hs1.symm))
          have hb1 := hle i₁; rw [ht1, Function.comp_apply] at hb1
          have hv1 : φ k (Tuple.sort (φ k) i₁) = 3 := Function.update_of_ne hs1 1 _; omega
        · have hb0 := hle i₀; rw [ht0, Function.comp_apply] at hb0
          have hv0 : φ k (Tuple.sort (φ k) i₀) = 3 := Function.update_of_ne hs0 1 _; omega
    · rintro ⟨hbnd, ⟨k, hk_not⟩, hnot_φ⟩
      have hpk : p k = 1 := by have hk := hbnd k; omega
      obtain ⟨l, hlk, hpl⟩ : ∃ l : Fin n, l ≠ k ∧ p l ≤ 2 := by
        by_contra hall; push Not at hall
        refine hnot_φ k (funext fun l ↦ ?_)
        by_cases hlk : l = k
        · subst hlk; simp [φ, hpk]
        · have hl3 := hall l hlk; have hlb := (hbnd l).2
          simp only [φ, Function.update_of_ne hlk]; omega
      refine ⟨fun j ↦ (hbnd j).1, fun i ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · let r₀ := (Tuple.sort p).symm k
        have hle0 : (p ∘ Tuple.sort p) i₀ ≤ (p ∘ Tuple.sort p) r₀ :=
          Tuple.monotone_sort p (Fin.le_def.mpr (Nat.zero_le r₀.1))
        have hr₀ : (p ∘ Tuple.sort p) r₀ = 1 := by simp [r₀, hpk]
        rw [show i = i₀ from Fin.ext hi0, ht0]; omega
      · by_cases hi1 : i.1 = 1
        · let r₀ := (Tuple.sort p).symm k
          let r₁ := (Tuple.sort p).symm l
          have hr_ne : r₀ ≠ r₁ := fun h ↦ hlk (((Tuple.sort p).symm.injective h).symm)
          have hi₁_le_max : i₁ ≤ max r₀ r₁ := by
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · rw [max_eq_right hlt.le]
              exact Fin.le_def.mpr (by have : r₀.1 < r₁.1 := hlt; dsimp [i₁]; omega)
            · rw [max_eq_left hgt.le]
              exact Fin.le_def.mpr (by have : r₁.1 < r₀.1 := hgt; dsimp [i₁]; omega)
          have hmax_le2 : (p ∘ Tuple.sort p) (max r₀ r₁) ≤ 2 := by
            rcases max_choice r₀ r₁ with hmax | hmax <;> rw [hmax]
            · simp [r₀, hpk]
            · simpa [r₁] using hpl
          rw [show i = i₁ from Fin.ext hi1, ht1]
          exact (Tuple.monotone_sort p hi₁_le_max).trans hmax_le2
        · have hp3 := (hbnd (Tuple.sort p i)).2
          simp only [Function.comp_apply, truncatedStaircase_apply]; omega
  have hsub : B₁ ∪ B₂ ⊆ B := by
    refine Finset.union_subset (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ ?_) (fun p hp ↦ ?_)
    · have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
      exact Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      refine Fintype.mem_piFinset.mpr fun j ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [φ]
      · simp [φ, Function.update_of_ne hjk]
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_right.mpr fun p hp₂ hp₁ ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp₂
    have hk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp₁ k)
    simp only [φ, Function.update_self] at hk; omega
  have hinj_φ : Function.Injective φ := fun k₁ k₂ heq ↦ by
    by_contra hne; have hv := congrFun heq k₁
    simp only [φ, Function.update_self, Function.update_of_ne hne] at hv; omega
  have hB_card : B.card = 3 ^ n := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
  have hB₁_card : B₁.card = 2 ^ n := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
  have hB₂_card : B₂.card = n := by
    rw [Finset.card_image_of_injective _ hinj_φ, Finset.card_univ, Fintype.card_fin]
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hB_card, hB₁_card, hB₂_card] at hadd
  rw [hset]; omega

/-- Closed-form specialization (`b / a = 0`): for `2 ≤ n`, `0 < b`, `0 < a`, `¬ a ∣ b`, and
`b / a = 0`, `#(invariantParkingAssortments (almostConstant n b a)) = 1`. -/
theorem card_invariantParkingAssortments_almostConstant_div_eq_zero {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (hdiv : b / a = 0) :
    (invariantParkingAssortments (almostConstant n b a)).card = 1 := by
  rw [← Fintype.card_coe,
    Fintype.card_congr (almostConstantSmallEquivUParking hn hb ha hndvd),
    Fintype.card_coe, hdiv, card_uParkingFunctions_truncatedStaircase_zero]

/-- Closed-form specialization (`b / a = 1`): for `2 ≤ n`, `0 < b`, `0 < a`, `¬ a ∣ b`, and
`b / a = 1`, `#(invariantParkingAssortments (almostConstant n b a)) = 2 ^ n - 1`. -/
theorem card_invariantParkingAssortments_almostConstant_div_eq_one {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (hdiv : b / a = 1) :
    (invariantParkingAssortments (almostConstant n b a)).card = 2 ^ n - 1 := by
  rw [← Fintype.card_coe,
    Fintype.card_congr (almostConstantSmallEquivUParking hn hb ha hndvd),
    Fintype.card_coe, hdiv, card_uParkingFunctions_truncatedStaircase_one (by omega)]

/-- Closed-form specialization (`b / a = 2`): for `2 ≤ n`, `0 < b`, `0 < a`, `¬ a ∣ b`, and
`b / a = 2`, `#(invariantParkingAssortments (almostConstant n b a)) = 3 ^ n - 2 ^ n - n`. -/
theorem card_invariantParkingAssortments_almostConstant_div_eq_two {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (hdiv : b / a = 2) :
    (invariantParkingAssortments (almostConstant n b a)).card = 3 ^ n - 2 ^ n - n := by
  rw [← Fintype.card_coe,
    Fintype.card_congr (almostConstantSmallEquivUParking hn hb ha hndvd),
    Fintype.card_coe, hdiv, card_uParkingFunctions_truncatedStaircase_two hn]

/-- Counterexample on `y = (1, 2, 2)` (`n = 3`, `b = 1`, `a = 2`): `#PA^{inv}_3(y) = 1`, whereas
replacing the factor `(n - b / a - j) ^ j` in the alternating sum by `(n - b / a - 1) ^ j`
evaluates to `10 ≠ 1`. -/
theorem almostConstant_irreg_intro_formula_counterexample :
    2 ≤ 3 ∧ 0 < 1 ∧ 0 < 2 ∧ ¬ 2 ∣ 1 ∧ 1 < (3 - 1) * 2 ∧
      (invariantParkingAssortments (almostConstant 3 1 2)).card = 1 ∧
      (∑ j ∈ Finset.range (3 - 1 / 2),
        (-1 : ℤ) ^ j * (Nat.choose 3 j : ℤ) * ((3 - 1 / 2 - 1 : ℕ) : ℤ) ^ j *
          ((3 - j + 1 : ℕ) : ℤ) ^ (3 - j - 1)) = 10 ∧
      ((invariantParkingAssortments (almostConstant 3 1 2)).card : ℤ) ≠
        ∑ j ∈ Finset.range (3 - 1 / 2),
          (-1 : ℤ) ^ j * (Nat.choose 3 j : ℤ) * ((3 - 1 / 2 - 1 : ℕ) : ℤ) ^ j *
            ((3 - j + 1 : ℕ) : ℤ) ^ (3 - j - 1) := by
  have hcard : (invariantParkingAssortments (almostConstant 3 1 2)).card = 1 :=
    card_invariantParkingAssortments_almostConstant_div_eq_zero
      (by decide) (by decide) (by decide) (by decide) rfl
  have hsum : (∑ j ∈ Finset.range (3 - 1 / 2),
      (-1 : ℤ) ^ j * (Nat.choose 3 j : ℤ) * ((3 - 1 / 2 - 1 : ℕ) : ℤ) ^ j *
        ((3 - j + 1 : ℕ) : ℤ) ^ (3 - j - 1)) = 10 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, hcard, hsum, ?_⟩
  rw [hcard, hsum]
  decide

/-- Concrete intended-domain check for `y = (3, 2, 2)` (`n = 3`, `b = 3`, `a = 2`, `b / a = 1`):
`#PA^{inv}_3((3, 2, 2)) = 7` and `#PA^{inv,↑}_3((3, 2, 2)) = 3`. -/
theorem card_invariantParkingAssortments_example_322 :
    (invariantParkingAssortments ![3, 2, 2]).card = 7 ∧
      (nondecInvariantParkingAssortments ![3, 2, 2]).card = 3 := by
  have heq : (![3, 2, 2] : Fin 3 → ℕ) = almostConstant 3 3 2 := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact ⟨card_invariantParkingAssortments_almostConstant_div_eq_one
      (by decide) (by decide) (by decide) (by decide) rfl,
    card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete intended-domain check for `y = (5, 2, 2, 2)` (`n = 4`, `b = 5`, `a = 2`, `b / a = 2`):
`#PA^{inv}_4((5, 2, 2, 2)) = 61` and `#PA^{inv,↑}_4((5, 2, 2, 2)) = 9`. -/
theorem card_invariantParkingAssortments_example_5222 :
    (invariantParkingAssortments ![5, 2, 2, 2]).card = 61 ∧
      (nondecInvariantParkingAssortments ![5, 2, 2, 2]).card = 9 := by
  have heq : (![5, 2, 2, 2] : Fin 4 → ℕ) = almostConstant 4 5 2 := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact ⟨card_invariantParkingAssortments_almostConstant_div_eq_two
      (by decide) (by decide) (by decide) (by decide) rfl,
    card_nondecInvariantParkingAssortments_almostConstant_of_not_dvd_of_lt
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2311_15699
