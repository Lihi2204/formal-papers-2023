module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The third positive
   element in the greedy $B_h$-set", arXiv:2310.14426v2 (submitted 2023-11-18; manuscript dated
   November 19, 2023), https://arxiv.org/abs/2310.14426v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2310_14426.GreedyBh

/-!
# The Third Positive Element in the Greedy $B_h$-Set

This module formalizes the exact determination $a_3(h) = h^2 + h + 1$ ($h \ge 1$) of the third
positive element of the greedy $B_h$-set and the resulting upper bound
$a_4(h) \le h^3 + h^2 + h + 1$ from Section 2 of Melvyn B. Nathanson, *The third positive element
in the greedy $B_h$-set* (`arXiv:2310.14426v2`), together with concrete evaluations for small orders
$h$ and an explicit infinite $B_3$-set witness. All declarations are scoped inside
`namespace Papers.arxiv_2310_14426`.

## Main declarations

* `Nat.greedyBhPrefix_two_eq`: explicit initial prefix `greedyBhPrefix h 2 = {0, 1, h + 1}` for
  `1 ≤ h`.
* `Nat.not_isAddSidonOfOrder_insert_greedyBhPrefix_two_of_coeff`,
  `Nat.greedyBhSeq_three_ne_of_coeff`: coefficient-collision non-admissibility criterion on
  `{0, 1, h + 1, n}` and exclusion `greedyBhSeq h 3 ≠ n` for `2 ≤ h` and `h + 1 < n`.
* `Nat.greedyBhSeq_three_ne_sq_add`, `Nat.greedyBhSeq_three_ne_of_lt_sq_add`,
  `Nat.sq_add_add_one_le_greedyBhSeq_three`: elimination of `n = h ^ 2 + h` and all
  `h + 1 < n < h ^ 2 + h` via Euclidean division by `h + 1`, yielding
  `h ^ 2 + h + 1 ≤ greedyBhSeq h 3` for `2 ≤ h`.
* `Nat.greedyBhSeq_three`, `Nat.greedyBhSeq_initial_chain`, `Nat.greedyBhPrefix_three_eq`: exact
  formula `greedyBhSeq h 3 = h ^ 2 + h + 1`, strict initial chain
  `0 < 1 < h + 1 < h ^ 2 + h + 1`, and `greedyBhPrefix h 3 = {0, 1, h + 1, h ^ 2 + h + 1}` for
  `1 ≤ h`.
* `Nat.greedyBhSeq_four_le`: upper bound `greedyBhSeq h 4 ≤ h ^ 3 + h ^ 2 + h + 1` for `1 ≤ h`.
* `Nat.greedyBhSeq_three_two`, `Nat.greedyBhSeq_three_three`, `Nat.greedyBhSeq_three_four`,
  `Nat.greedyBhSeq_four_two`, `Nat.greedyBhSeq_four_three`, `Nat.greedyBhSeq_mem_greedyBhSet`,
  `Nat.exists_infinite_B3_greedy_witness`: concrete evaluations `a_3(2) = 7`, `a_3(3) = 13`,
  `a_3(4) = 21`, `a_4(2) = 12`, `a_4(3) = 32`, and inhabitation of an infinite $B_3$-set containing
  `0`, `1`, `4`, and `13`.

## Source correspondence

Section 2 (`lines 362–451`) of `main.tex`:
* `\label{Bh-third:theorem}` (`lines 362–371`): `Nat.greedyBhSeq_three`,
  `Nat.greedyBhSeq_initial_chain`, `Nat.greedyBhPrefix_three_eq`.
* Lines `381–397`: `Nat.greedyBhPrefix_two_eq`,
  `Nat.not_isAddSidonOfOrder_insert_greedyBhPrefix_two_of_coeff`,
  `Nat.greedyBhSeq_three_ne_of_coeff`.
* Lines `399–448`: `Nat.greedyBhSeq_three_ne_sq_add`, `Nat.greedyBhSeq_three_ne_of_lt_sq_add`,
  `Nat.sq_add_add_one_le_greedyBhSeq_three`.
* Line `451`: `Nat.greedyBhSeq_four_le`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2310_14426.Nat

/-! ### Prefix of Index `2` and Coefficient-Collision Criterion -/

/-- For every `1 ≤ h`, the initial prefix of index `2` of the greedy $B_h$-set is
`{0, 1, h + 1}`. -/
theorem greedyBhPrefix_two_eq {h : ℕ} (hh : 1 ≤ h) :
    greedyBhPrefix h 2 = {0, 1, h + 1} := by
  rw [greedyBhPrefix_succ, greedyBhPrefix_succ, greedyBhPrefix_zero,
    greedyBhSeq_two_value hh, greedyBhSeq_one_value hh]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Non-admissibility criterion for `greedyBhPrefix h 2`: for `2 ≤ h` and `h + 1 < n`, if there
exist nonnegative integers `x₀, x₁, x₂, y₀, y₁, y₂` with `x₀ + x₁ + x₂ = h - 1`,
`y₀ + y₁ + y₂ = h`, and `n + x₁ + (h + 1) * x₂ = y₁ + (h + 1) * y₂`, then adjoining `n` to
`greedyBhPrefix h 2` does not yield a $B_h$-set. -/
theorem not_isAddSidonOfOrder_insert_greedyBhPrefix_two_of_coeff {h n : ℕ}
    (hh : 2 ≤ h) (hn : h + 1 < n)
    (hcoeff : ∃ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ,
      x₀ + x₁ + x₂ = h - 1 ∧ y₀ + y₁ + y₂ = h ∧
        n + x₁ + (h + 1) * x₂ = y₁ + (h + 1) * y₂) :
    ¬ Set.IsAddSidonOfOrder (insert n (greedyBhPrefix h 2 : Set ℕ)) h 1 := by
  obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, hx, hy, hsum⟩ := hcoeff
  intro hB
  rw [greedyBhPrefix_two_eq (Nat.one_le_of_lt hh), ← Finset.coe_insert,
    Finset.isAddSidonOfOrder_one_iff_coeff] at hB
  let B : Finset ℕ := insert n {0, 1, h + 1}
  let c : ℕ → ℕ := fun a ↦
    if a = n then 1 else if a = 0 then x₀ else if a = 1 then x₁ else if a = h + 1 then x₂ else 0
  let d : ℕ → ℕ := fun a ↦
    if a = 0 then y₀ else if a = 1 then y₁ else if a = h + 1 then y₂ else 0
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnh : n ≠ h + 1 := by omega
  have h01 : (0 : ℕ) ≠ 1 := by omega
  have h1h : (1 : ℕ) ≠ h + 1 := by omega
  have hn_not : n ∉ ({0, 1, h + 1} : Finset ℕ) := by simp [hn0, hn1, hnh]
  have h0_not : (0 : ℕ) ∉ ({1, h + 1} : Finset ℕ) := by simp [h01]
  have hB_sum : ∀ f : ℕ → ℕ, ∑ a ∈ B, f a = f n + f 0 + f 1 + f (h + 1) := by
    intro f
    rw [Finset.sum_insert hn_not, Finset.sum_insert h0_not, Finset.sum_pair h1h]
    omega
  have hc0 : ∀ a ∉ B, c a = 0 := by
    intro a ha
    have han : a ≠ n := fun hEq ↦ ha (by simp [B, hEq])
    have ha0 : a ≠ 0 := fun hEq ↦ ha (by simp [B, hEq])
    have ha1 : a ≠ 1 := fun hEq ↦ ha (by simp [B, hEq])
    have hah : a ≠ h + 1 := fun hEq ↦ ha (by simp [B, hEq])
    simp [c, han, ha0, ha1, hah]
  have hd0 : ∀ a ∉ B, d a = 0 := by
    intro a ha
    have ha0 : a ≠ 0 := fun hEq ↦ ha (by simp [B, hEq])
    have ha1 : a ≠ 1 := fun hEq ↦ ha (by simp [B, hEq])
    have hah : a ≠ h + 1 := fun hEq ↦ ha (by simp [B, hEq])
    simp [d, ha0, ha1, hah]
  have hcn : c n = 1 := by simp [c]
  have hc_zero : c 0 = x₀ := by simp [c, hn0.symm]
  have hc_one : c 1 = x₁ := by simp [c, hn1.symm]
  have hc_h : c (h + 1) = x₂ := by
    dsimp only [c]
    rw [ite_eq_right hnh.symm, ite_eq_right (by omega), ite_eq_right h1h.symm, ite_eq_left rfl]
  have hdn : d n = 0 := by simp [d, hn0, hn1, hnh]
  have hd_zero : d 0 = y₀ := by simp [d]
  have hd_one : d 1 = y₁ := by simp [d]
  have hd_h : d (h + 1) = y₂ := by
    dsimp only [d]
    rw [ite_eq_right (by omega), ite_eq_right h1h.symm, ite_eq_left rfl]
  have hcsum : ∑ a ∈ B, c a = h := by
    rw [hB_sum, hcn, hc_zero, hc_one, hc_h]
    omega
  have hdsum : ∑ a ∈ B, d a = h := by
    rw [hB_sum, hdn, hd_zero, hd_one, hd_h]
    omega
  have hcdw : ∑ a ∈ B, c a • a = ∑ a ∈ B, d a • a := by
    rw [hB_sum (fun a ↦ c a • a), hB_sum (fun a ↦ d a • a)]
    simp only [smul_eq_mul, hcn, hc_zero, hc_one, hc_h, hdn, hd_zero, hd_one, hd_h]
    linarith
  have heq := hB c d hc0 hd0 hcsum hdsum hcdw n (Finset.mem_insert_self n _)
  omega

/-- Coefficient-collision exclusion for `greedyBhSeq h 3`: for `2 ≤ h` and `h + 1 < n`, if there
exist nonnegative integers `x₀, x₁, x₂, y₀, y₁, y₂` with `x₀ + x₁ + x₂ = h - 1`,
`y₀ + y₁ + y₂ = h`, and `n + x₁ + (h + 1) * x₂ = y₁ + (h + 1) * y₂`, then
`greedyBhSeq h 3 ≠ n`. -/
theorem greedyBhSeq_three_ne_of_coeff {h n : ℕ}
    (hh : 2 ≤ h) (hn : h + 1 < n)
    (hcoeff : ∃ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ,
      x₀ + x₁ + x₂ = h - 1 ∧ y₀ + y₁ + y₂ = h ∧
        n + x₁ + (h + 1) * x₂ = y₁ + (h + 1) * y₂) :
    greedyBhSeq h 3 ≠ n := by
  intro heq
  apply not_isAddSidonOfOrder_insert_greedyBhPrefix_two_of_coeff hh hn hcoeff
  rw [← heq, ← Finset.coe_insert, ← greedyBhPrefix_succ]
  exact isAddSidonOfOrder_greedyBhPrefix h 3

/-! ### Elimination of `h + 1 < n ≤ h ^ 2 + h` -/

/-- For every `2 ≤ h`, the third positive element of the greedy $B_h$-set satisfies
`greedyBhSeq h 3 ≠ h ^ 2 + h`. -/
theorem greedyBhSeq_three_ne_sq_add {h : ℕ} (hh : 2 ≤ h) :
    greedyBhSeq h 3 ≠ h ^ 2 + h := by
  refine greedyBhSeq_three_ne_of_coeff hh (by nlinarith) ?_
  exact ⟨h - 1, 0, 0, 0, 0, h, by omega, by omega, by ring⟩

/-- For every `2 ≤ h` and `n : ℕ` with `h + 1 < n` and `n < h ^ 2 + h`, the third positive element
of the greedy $B_h$-set satisfies `greedyBhSeq h 3 ≠ n`. -/
theorem greedyBhSeq_three_ne_of_lt_sq_add {h n : ℕ}
    (hh : 2 ≤ h) (hlo : h + 1 < n) (hhi : n < h ^ 2 + h) :
    greedyBhSeq h 3 ≠ n := by
  let q : ℕ := n / (h + 1)
  let r : ℕ := n % (h + 1)
  have hn_div : (h + 1) * q + r = n := Nat.div_add_mod n (h + 1)
  have hn_eq : n = q * (h + 1) + r := by linarith
  have hr_lt : r < h + 1 := Nat.mod_lt n (by omega)
  have hq_lo : 1 ≤ q := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · nlinarith
    · exact Nat.pos_iff_ne_zero.mpr hq0
  have hq_lt : q < h := by
    by_contra! hle
    have hmul : h * (h + 1) ≤ q * (h + 1) := Nat.mul_le_mul_right (h + 1) hle
    nlinarith
  refine greedyBhSeq_three_ne_of_coeff hh hlo ?_
  rcases eq_or_ne r 0 with hr0 | hr0
  · refine ⟨h - 1, 0, 0, h - q, 0, q, by omega, by omega, ?_⟩
    rw [hn_eq, hr0]
    ring
  · rcases eq_or_ne r 1 with hr1 | hr1
    · refine ⟨h - 1, 0, 0, h - q - 1, 1, q, by omega, by omega, ?_⟩
      rw [hn_eq, hr1]
      ring
    · have hr2 : 2 ≤ r := by omega
      have hr_sub : r + (h + 1 - r) = h + 1 := by omega
      refine ⟨r - 2, h + 1 - r, 0, h - q - 1, 0, q + 1, by omega, by omega, ?_⟩
      calc n + (h + 1 - r) + (h + 1) * 0
          = q * (h + 1) + (r + (h + 1 - r)) := by rw [hn_eq]; ring
        _ = q * (h + 1) + (h + 1) := by rw [hr_sub]
        _ = 0 + (h + 1) * (q + 1) := by ring

/-- For every `2 ≤ h`, the third positive element of the greedy $B_h$-set satisfies
`h ^ 2 + h + 1 ≤ greedyBhSeq h 3`. -/
theorem sq_add_add_one_le_greedyBhSeq_three {h : ℕ} (hh : 2 ≤ h) :
    h ^ 2 + h + 1 ≤ greedyBhSeq h 3 := by
  by_contra! hlt
  have hlo : h + 1 < greedyBhSeq h 3 := by
    rw [← greedyBhSeq_two_value (Nat.one_le_of_lt hh)]
    exact strictMono_greedyBhSeq h (by decide)
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
  · exact greedyBhSeq_three_ne_sq_add hh heq
  · exact greedyBhSeq_three_ne_of_lt_sq_add hh hlo hlt' rfl

/-! ### Exact Formula for $a_3(h)$ and Upper Bound for $a_4(h)$ -/

/-- For every `1 ≤ h`, the third positive element of the greedy $B_h$-set equals
`h ^ 2 + h + 1`. -/
theorem greedyBhSeq_three {h : ℕ} (hh : 1 ≤ h) :
    greedyBhSeq h 3 = h ^ 2 + h + 1 := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · rw [greedyBhSeq_one_eq]
    rfl
  · have hle : greedyBhSeq h 3 ≤ h ^ 2 + h + 1 :=
      calc greedyBhSeq h 3
          ≤ h * greedyBhSeq h 2 + 1 := greedyBhSeq_succ_le_mul_add_one hh 2
        _ = h * (h + 1) + 1 := by rw [greedyBhSeq_two_value hh]
        _ = h ^ 2 + h + 1 := by ring
    exact le_antisymm hle (sq_add_add_one_le_greedyBhSeq_three hh2)

/-- Initial segment of the greedy $B_h$-set for `1 ≤ h`:
`a₀(h) = 0 < a₁(h) = 1 < a₂(h) = h + 1 < a₃(h) = h ^ 2 + h + 1`. -/
theorem greedyBhSeq_initial_chain {h : ℕ} (hh : 1 ≤ h) :
    greedyBhSeq h 0 = 0 ∧
      greedyBhSeq h 1 = 1 ∧
      greedyBhSeq h 2 = h + 1 ∧
      greedyBhSeq h 3 = h ^ 2 + h + 1 ∧
      greedyBhSeq h 0 < greedyBhSeq h 1 ∧
      greedyBhSeq h 1 < greedyBhSeq h 2 ∧
      greedyBhSeq h 2 < greedyBhSeq h 3 :=
  ⟨greedyBhSeq_zero h,
    greedyBhSeq_one_value hh,
    greedyBhSeq_two_value hh,
    greedyBhSeq_three hh,
    strictMono_greedyBhSeq h (by decide),
    strictMono_greedyBhSeq h (by decide),
    strictMono_greedyBhSeq h (by decide)⟩

/-- For every `1 ≤ h`, the initial prefix of index `3` of the greedy $B_h$-set is
`{0, 1, h + 1, h ^ 2 + h + 1}`. -/
theorem greedyBhPrefix_three_eq {h : ℕ} (hh : 1 ≤ h) :
    greedyBhPrefix h 3 = {0, 1, h + 1, h ^ 2 + h + 1} := by
  rw [greedyBhPrefix_succ, greedyBhPrefix_two_eq hh, greedyBhSeq_three hh]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- For every `1 ≤ h`, the fourth positive element of the greedy $B_h$-set satisfies
`greedyBhSeq h 4 ≤ h ^ 3 + h ^ 2 + h + 1`. -/
theorem greedyBhSeq_four_le {h : ℕ} (hh : 1 ≤ h) :
    greedyBhSeq h 4 ≤ h ^ 3 + h ^ 2 + h + 1 :=
  calc greedyBhSeq h 4
      ≤ ∑ i ∈ Finset.range 4, h ^ i := greedyBhSeq_le_sum_range_pow hh (by decide)
    _ = h ^ 3 + h ^ 2 + h + 1 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        ring

/-! ### Concrete Evaluations and Intended-Domain Infinite $B_3$-Set Witness -/

/-- The third positive element of the greedy $B_2$-set (Sidon set) is `7`. -/
theorem greedyBhSeq_three_two : greedyBhSeq 2 3 = 7 := by
  rw [greedyBhSeq_three (by decide)]
  rfl

/-- The third positive element of the greedy $B_3$-set is `13`. -/
theorem greedyBhSeq_three_three : greedyBhSeq 3 3 = 13 := by
  rw [greedyBhSeq_three (by decide)]
  rfl

/-- The third positive element of the greedy $B_4$-set is `21`. -/
theorem greedyBhSeq_three_four : greedyBhSeq 4 3 = 21 := by
  rw [greedyBhSeq_three (by decide)]
  rfl

/-- The fourth positive element of the greedy $B_2$-set is `12`. -/
theorem greedyBhSeq_four_two : greedyBhSeq 2 4 = 12 := by
  have hpref : greedyBhPrefix 2 3 = {0, 1, 3, 7} := greedyBhPrefix_three_eq (by decide)
  have hmin_dec : ∀ y ∈ Finset.Ioo 7 12,
      ¬ (#((2 : ℕ) • (insert y {0, 1, 3, 7} : Finset ℕ)) =
          Nat.choose (#(insert y {0, 1, 3, 7} : Finset ℕ) + 2 - 1) 2) := by
    decide
  refine greedyBhSeq_succ_eq_of_min ?_ ?_ ?_
  · rw [greedyBhSeq_three_two]
    decide
  · rw [hpref, ← Finset.coe_insert,
      ← Finset.card_nsmul_eq_choose_iff_isAddSidonOfOrder (by decide)]
    decide
  · intro y hy1 hy2
    rw [greedyBhSeq_three_two] at hy1
    rw [hpref, ← Finset.coe_insert,
      ← Finset.card_nsmul_eq_choose_iff_isAddSidonOfOrder (by decide)]
    exact hmin_dec y (Finset.mem_Ioo.mpr ⟨hy1, hy2⟩)

private lemma isAddSidonOfOrder_three_insert_32 :
    Set.IsAddSidonOfOrder (insert 32 (({0, 1, 4, 13} : Finset ℕ) : Set ℕ)) 3 1 := by
  let P : Set ℕ := (({0, 1, 4, 13} : Finset ℕ) : Set ℕ)
  let S : Set ℕ := insert 32 P
  have hB3 : Set.IsAddSidonOfOrder P 3 1 := by
    simpa [P, greedyBhPrefix_three_eq (h := 3) (by decide)] using
      isAddSidonOfOrder_greedyBhPrefix 3 3
  have hmem_split : ∀ x ∈ S, x = 32 ∨ (x ∈ P ∧ x ≤ 13) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxP
    · exact Or.inl rfl
    · refine Or.inr ⟨hxP, ?_⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hxP
      omega
  have hno_cross : ∀ u v : Fin 3 → ℕ, (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
      u 2 = 32 → v 0 ≤ v 1 → v 1 ≤ v 2 → v 2 ≤ 13 →
      u 0 + u 1 + u 2 = v 0 + v 1 + v 2 → False := by
    intro u v hu hv hu2 hv01 hv12 hv2 huv
    have hv0P : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 4 ∨ v 0 = 13 := by
      have hv0 := (hmem_split (v 0) (hv 0)).resolve_left (by omega)
      simpa [P] using hv0.1
    have hv0_eq : v 0 = 13 := by
      rcases hv0P with hv0 | hv0 | hv0 | hv0 <;> omega
    have hu0_cases : u 0 = 32 ∨ u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 4 ∨ u 0 = 13 := by
      simpa [S, P] using hu 0
    have hu1_cases : u 1 = 32 ∨ u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 4 ∨ u 1 = 13 := by
      simpa [S, P] using hu 1
    rcases hu0_cases with h0 | h0 | h0 | h0 | h0 <;>
      rcases hu1_cases with h1 | h1 | h1 | h1 | h1 <;> omega
  rw [Set.isAddSidonOfOrder_one_iff_monotone]
  intro f g hf_mono hg_mono hf hg hsum
  have hf01 : f 0 ≤ f 1 := hf_mono (by decide)
  have hf12 : f 1 ≤ f 2 := hf_mono (by decide)
  have hg01 : g 0 ≤ g 1 := hg_mono (by decide)
  have hg12 : g 1 ≤ g 2 := hg_mono (by decide)
  have hsum' : f 0 + f 1 + f 2 = g 0 + g 1 + g 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  rcases hmem_split (f 2) (hf 2) with hf2 | ⟨_, hf2⟩ <;>
    rcases hmem_split (g 2) (hg 2) with hg2 | ⟨_, hg2⟩
  · rcases hmem_split (f 1) (hf 1) with hf1 | ⟨hf1P, hf1⟩ <;>
      rcases hmem_split (g 1) (hg 1) with hg1 | ⟨hg1P, hg1⟩
    · funext i
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · change f 0 = g 0; omega
      · change f 1 = g 1; omega
      · change f 2 = g 2; omega
      · omega
    · omega
    · omega
    · have hf0P : f 0 ∈ P := ((hmem_split (f 0) (hf 0)).resolve_left (by omega)).1
      have hg0P : g 0 ∈ P := ((hmem_split (g 0) (hg 0)).resolve_left (by omega)).1
      let f' : Fin 3 → ℕ := fun i ↦ if i.val = 0 then 0 else if i.val = 1 then f 0 else f 1
      let g' : Fin 3 → ℕ := fun i ↦ if i.val = 0 then 0 else if i.val = 1 then g 0 else g 1
      have hf'_mono : Monotone f' := fun i j hij ↦ by dsimp only [f']; split_ifs <;> omega
      have hg'_mono : Monotone g' := fun i j hij ↦ by dsimp only [g']; split_ifs <;> omega
      have h0P : (0 : ℕ) ∈ P := by simp [P]
      have hf'_mem : ∀ i, f' i ∈ P := fun i ↦ by
        dsimp only [f']
        split_ifs
        · exact h0P
        · exact hf0P
        · exact hf1P
      have hg'_mem : ∀ i, g' i ∈ P := fun i ↦ by
        dsimp only [g']
        split_ifs
        · exact h0P
        · exact hg0P
        · exact hg1P
      have hsum_fg' : ∑ i, f' i = ∑ i, g' i := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [f', g', Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        omega
      have heq' := (Set.isAddSidonOfOrder_one_iff_monotone.mp hB3)
        f' g' hf'_mono hg'_mono hf'_mem hg'_mem hsum_fg'
      have heq0 : f 0 = g 0 := by simpa [f', g'] using congrFun heq' 1
      have heq1 : f 1 = g 1 := by simpa [f', g'] using congrFun heq' 2
      funext i
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact heq0
      · exact heq1
      · change f 2 = g 2; omega
      · omega
  · exact (hno_cross f g hf hg hf2 hg01 hg12 hg2 hsum').elim
  · exact (hno_cross g f hg hf hg2 hf01 hf12 hf2 hsum'.symm).elim
  · refine (Set.isAddSidonOfOrder_one_iff_monotone.mp hB3) f g hf_mono hg_mono
      (fun i ↦ ?_) (fun i ↦ ?_) hsum
    · have hle : f i ≤ f 2 := hf_mono (Fin.le_last i)
      exact ((hmem_split (f i) (hf i)).resolve_left (by omega)).1
    · have hle : g i ≤ g 2 := hg_mono (Fin.le_last i)
      exact ((hmem_split (g i) (hg i)).resolve_left (by omega)).1

private lemma not_isAddSidonOfOrder_three_insert_01413 (y a₀ a₁ b₀ b₁ b₂ : ℕ)
    (h : a₀ ∈ ({0, 1, 4, 13} : Finset ℕ) ∧ a₁ ∈ ({0, 1, 4, 13} : Finset ℕ) ∧
      b₀ ∈ ({0, 1, 4, 13} : Finset ℕ) ∧ b₁ ∈ ({0, 1, 4, 13} : Finset ℕ) ∧
      b₂ ∈ ({0, 1, 4, 13} : Finset ℕ) ∧
      a₀ ≤ a₁ ∧ a₁ ≤ y ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₂ ∧ b₂ < y ∧ a₀ + a₁ + y = b₀ + b₁ + b₂) :
    ¬ Set.IsAddSidonOfOrder (insert y (({0, 1, 4, 13} : Finset ℕ) : Set ℕ)) 3 1 := by
  obtain ⟨ha₀, ha₁, hb₀, hb₁, hb₂, ha01, ha1y, hb01, hb12, hby, hsum⟩ := h
  rw [Set.isAddSidonOfOrder_one_iff_monotone]
  intro hmon
  let f : Fin 3 → ℕ := fun i ↦ if i.val = 0 then a₀ else if i.val = 1 then a₁ else y
  let g : Fin 3 → ℕ := fun i ↦ if i.val = 0 then b₀ else if i.val = 1 then b₁ else b₂
  have hf_mono : Monotone f := fun i j hij ↦ by dsimp only [f]; split_ifs <;> omega
  have hg_mono : Monotone g := fun i j hij ↦ by dsimp only [g]; split_ifs <;> omega
  have hf_mem : ∀ i, f i ∈ insert y (({0, 1, 4, 13} : Finset ℕ) : Set ℕ) := fun i ↦ by
    dsimp only [f]
    split_ifs
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr ha₀)
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr ha₁)
    · exact Set.mem_insert _ _
  have hg_mem : ∀ i, g i ∈ insert y (({0, 1, 4, 13} : Finset ℕ) : Set ℕ) := fun i ↦ by
    dsimp only [g]
    split_ifs
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hb₀)
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hb₁)
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hb₂)
  have hfg_sum : ∑ i, f i = ∑ i, g i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [f, g, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    omega
  have hfg := hmon f g hf_mono hg_mono hf_mem hg_mem hfg_sum
  have h2 : y = b₂ := by simpa [f, g] using congrFun hfg 2
  omega

/-- The fourth positive element of the greedy $B_3$-set is `32`. -/
theorem greedyBhSeq_four_three : greedyBhSeq 3 4 = 32 := by
  have hpref : greedyBhPrefix 3 3 = {0, 1, 4, 13} := greedyBhPrefix_three_eq (by decide)
  refine greedyBhSeq_succ_eq_of_min ?_ ?_ ?_
  · rw [greedyBhSeq_three_three]
    decide
  · rw [hpref]
    exact isAddSidonOfOrder_three_insert_32
  · intro y hy1 hy2
    rw [greedyBhSeq_three_three] at hy1
    rw [hpref]
    have hy :
        y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 ∨
          y = 20 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ y = 25 ∨
          y = 26 ∨ y = 27 ∨ y = 28 ∨ y = 29 ∨ y = 30 ∨ y = 31 := by
      omega
    rcases hy with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_isAddSidonOfOrder_three_insert_01413 14 0 1 1 1 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 15 0 0 1 1 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 16 0 1 0 4 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 17 0 0 0 4 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 18 0 0 1 4 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 19 4 4 1 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 20 0 1 4 4 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 21 0 0 4 4 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 22 0 4 0 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 23 0 4 1 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 24 1 1 0 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 25 0 1 0 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 26 0 0 0 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 27 0 0 1 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 28 1 1 4 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 29 0 1 4 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 30 0 0 4 13 13 (by decide)
    · exact not_isAddSidonOfOrder_three_insert_01413 31 4 4 13 13 13 (by decide)

/-- Every sequence term `greedyBhSeq h k` belongs to `greedyBhSet h`. -/
theorem greedyBhSeq_mem_greedyBhSet (h k : ℕ) : greedyBhSeq h k ∈ greedyBhSet h := by
  rw [greedyBhSet_def]
  exact Set.mem_range_self k

/-- Intended-domain witness: there exists an infinite additive $B_3$-set of natural numbers
containing `0`, `1`, `4`, and `13` (namely `greedyBhSet 3`). -/
theorem exists_infinite_B3_greedy_witness :
    ∃ S : Set ℕ, S.Infinite ∧ Set.IsAddSidonOfOrder S 3 1 ∧
      (0 : ℕ) ∈ S ∧ (1 : ℕ) ∈ S ∧ (4 : ℕ) ∈ S ∧ (13 : ℕ) ∈ S := by
  refine ⟨greedyBhSet 3, infinite_greedyBhSet 3, isAddSidonOfOrder_greedyBhSet 3, ?_, ?_, ?_, ?_⟩
  · simpa using greedyBhSeq_mem_greedyBhSet 3 0
  · simpa [greedyBhSeq_one_value (by decide : 1 ≤ 3)] using greedyBhSeq_mem_greedyBhSet 3 1
  · simpa [greedyBhSeq_two_value (by decide : 1 ≤ 3)] using greedyBhSeq_mem_greedyBhSet 3 2
  · simpa [greedyBhSeq_three_three] using greedyBhSeq_mem_greedyBhSet 3 3

end Papers.arxiv_2310_14426.Nat

end
