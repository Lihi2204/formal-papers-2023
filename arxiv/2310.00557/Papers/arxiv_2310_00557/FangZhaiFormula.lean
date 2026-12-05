module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fang–Zhai Formula, Edge Deficiency, Periodicity, and Subadditivity

This module formalizes the exact piecewise Fang–Zhai formula (`fangZhaiFormula`,
`fangZhaiFormulaInt`) and the edge-deficiency identities (`fangZhaiDeficiency`) for
Ervin Győri, Guilherme Zeus Dantas e Moura, and Runtian Zhou,
*"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard Lean axioms:

1. **Formula and deficiency complementarity**: `fangZhaiFormula n k + fangZhaiDeficiency n k =
   2 * n - 3`, `ℤ`-coercion compatibility, and explicit reduction modulo `k ^ 2 - 2 * k - 1`.
2. **Periodicity and sharp-bound agreement**: periodicity under `n ↦ n + (k ^ 2 - 2 * k - 1)` and
   exact divisibility and equality with `(2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1)`
   whenever `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`.
3. **Subadditivity inequalities**: `fangZhaiFormula_subadd_cut` across vertex cuts and
   `fangZhaiFormula_subadd_large_face` around innerfaces of length `ℓ ≥ k + 1`.

## Source correspondence

- `outerplanarck.tex`, lines 74–76 and
  lines 86–90 (`\label{t2}` and agreement).

## Formalization Notes

None in this module (concrete outerplanar graph counterexamples to the printed `- 2 ⌊λ / k⌋` sign
typo in line 75 are proved in `Papers.arxiv_2310_00557.ExtremalGraphs`).
-/

public section

namespace Papers.arxiv_2310_00557

/-! ### 1. Piecewise Fang–Zhai formula and edge deficiency -/

/-- Exact piecewise Fang–Zhai formula on `ℕ` for the maximum number of edges in an `n`-vertex
`C_k`-free outerplanar graph (`2 ≤ n`, `3 ≤ k`). -/
def fangZhaiFormula (n k : ℕ) : ℕ :=
  if n ≤ k - 1 then
    2 * n - 3
  else
    let lam := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) + 1
    if k ∣ lam then
      2 * n + 2 * (lam / k) - lam - 3
    else
      2 * n + 2 * (lam / k) - lam - 2

/-- Unapplied unfolding of `fangZhaiFormula`. -/
theorem fangZhaiFormula_def :
    fangZhaiFormula = fun n k ↦
      if n ≤ k - 1 then
        2 * n - 3
      else
        let lam := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) + 1
        if k ∣ lam then
          2 * n + 2 * (lam / k) - lam - 3
        else
          2 * n + 2 * (lam / k) - lam - 2 := by rfl

/-- Pointwise evaluation of `fangZhaiFormula` in the small-order regime `n ≤ k - 1`. -/
@[simp]
theorem fangZhaiFormula_of_le {n k : ℕ} (h : n ≤ k - 1) :
    fangZhaiFormula n k = 2 * n - 3 := by
  dsimp only [fangZhaiFormula]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- Exact piecewise Fang–Zhai formula on `ℤ` with `+ 2 * (lam / k)`. -/
def fangZhaiFormulaInt (n k : ℤ) : ℤ :=
  if n ≤ k - 1 then
    2 * n - 3
  else
    let lam := (k * n - 2 * k - 1) / (k ^ 2 - 2 * k - 1) + 1
    if k ∣ lam then
      2 * n - lam + 2 * (lam / k) - 3
    else
      2 * n - lam + 2 * (lam / k) - 2

/-- Unapplied unfolding of `fangZhaiFormulaInt`. -/
theorem fangZhaiFormulaInt_def :
    fangZhaiFormulaInt = fun n k ↦
      if n ≤ k - 1 then
        2 * n - 3
      else
        let lam := (k * n - 2 * k - 1) / (k ^ 2 - 2 * k - 1) + 1
        if k ∣ lam then
          2 * n - lam + 2 * (lam / k) - 3
        else
          2 * n - lam + 2 * (lam / k) - 2 := by rfl

/-- Edge deficiency `(2 * n - 3) - fangZhaiFormula n k` measuring how many edges below an
edge-maximal `n`-vertex outerplanar triangulation a `C_k`-free outerplanar graph must lose. -/
def fangZhaiDeficiency (n k : ℕ) : ℕ :=
  let mu := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1)
  (mu / k) * (k - 2) + min (mu % k) (k - 2)

/-- Unapplied unfolding of `fangZhaiDeficiency`. -/
theorem fangZhaiDeficiency_def :
    fangZhaiDeficiency = fun n k ↦
      let mu := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1)
      (mu / k) * (k - 2) + min (mu % k) (k - 2) := by rfl

/-- Pointwise evaluation of `fangZhaiDeficiency`. -/
@[simp, grind =]
theorem fangZhaiDeficiency_apply (n k : ℕ) :
    fangZhaiDeficiency n k =
      ((k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) / k) * (k - 2) +
        min ((k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) % k) (k - 2) := by rfl

/-! ### 2. Remainder representation, complementarity, and periodicity -/

private lemma period_add_three (d : ℕ) :
    (d + 3) ^ 2 - 2 * (d + 3) - 1 = d ^ 2 + 4 * d + 2 := by
  have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
  omega

private lemma period_pos {k : ℕ} (hk : 3 ≤ k) : 0 < k ^ 2 - 2 * k - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [period_add_three]; positivity

private lemma period_eq_mul_sub {k : ℕ} (hk : 3 ≤ k) :
    k ^ 2 - 2 * k - 1 = k * (k - 2) - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [period_add_three, show d + 3 - 2 = d + 1 by omega]
  have : (d + 3) * (d + 1) = (d ^ 2 + 4 * d + 2) + 1 := by ring
  omega

private def altDefic (k y : ℕ) : ℕ :=
  let M := k ^ 2 - 2 * k - 1
  (y / M) * (k - 2) + min ((y % M) / (k - 2)) (k - 2)

private lemma altDefic_add_mul_period {k : ℕ} (hk : 3 ≤ k) (q y : ℕ) :
    altDefic k (y + q * (k ^ 2 - 2 * k - 1)) = altDefic k y + q * (k - 2) := by
  dsimp only [altDefic]
  rw [Nat.add_mul_div_right _ _ (period_pos hk), Nat.add_mul_mod_self_right]
  ring

private lemma altDefic_period_pred {k : ℕ} (hk : 3 ≤ k) :
    altDefic k (k ^ 2 - 2 * k - 2) = k - 2 := by
  dsimp only [altDefic]
  have hM : k ^ 2 - 2 * k - 2 < k ^ 2 - 2 * k - 1 := by have := period_pos hk; omega
  rw [Nat.div_eq_of_lt hM, Nat.mod_eq_of_lt hM, zero_mul, zero_add]
  refine min_eq_right ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [show d + 3 - 2 = d + 1 by omega]
  have : (d + 3) ^ 2 = (d + 1) * (d + 1) + 2 * d + 2 * (d + 3) + 2 := by ring
  omega

private lemma altDefic_mono_step {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    altDefic k y ≤ altDefic k (y + 1) ∧ altDefic k (y + 1) ≤ altDefic k y + 1 := by
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := period_pos hk
  set r := y % M
  have hr : r < M := Nat.mod_lt y hM
  have hy : y = r + (y / M) * M := by
    have := (Nat.mod_add_div y M).symm; rwa [mul_comm M (y / M)] at this
  rw [hy]
  by_cases hlast : r + 1 = M
  · have h1 : r + (y / M) * M + 1 = 0 + (y / M + 1) * M := by
      calc r + (y / M) * M + 1 = (r + 1) + (y / M) * M := by ring
        _ = 0 + (y / M + 1) * M := by rw [hlast]; ring
    rw [h1, altDefic_add_mul_period hk, altDefic_add_mul_period hk]
    have hr_eq : r = k ^ 2 - 2 * k - 2 := by omega
    have h0 : altDefic k 0 = 0 := by simp [altDefic]
    have hmul1 : (y / M + 1) * (k - 2) = (y / M) * (k - 2) + (k - 2) := by ring
    rw [hr_eq, altDefic_period_pred hk, h0, hmul1]; omega
  · have hr1 : r + 1 < M := by omega
    have h1 : r + (y / M) * M + 1 = (r + 1) + (y / M) * M := by ring
    rw [h1, altDefic_add_mul_period hk, altDefic_add_mul_period hk]
    dsimp only [altDefic]
    rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1]
    have hdiv_le : r / (k - 2) ≤ (r + 1) / (k - 2) := Nat.div_le_div_right (Nat.le_succ r)
    have hdiv_step : (r + 1) / (k - 2) ≤ r / (k - 2) + 1 := by
      refine Nat.div_le_of_le_mul ?_
      have := Nat.div_add_mod r (k - 2)
      have : r % (k - 2) < k - 2 := Nat.mod_lt r (by omega)
      have : (k - 2) * (r / (k - 2) + 1) = (k - 2) * (r / (k - 2)) + (k - 2) := by ring
      omega
    omega

private lemma altDefic_mono {k : ℕ} (hk : 3 ≤ k) {a b : ℕ} (hab : a ≤ b) :
    altDefic k a ≤ altDefic k b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (altDefic_mono_step hk _).1

private lemma altDefic_le_div {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    altDefic k y ≤ y / (k - 2) := by
  dsimp only [altDefic]
  set M := k ^ 2 - 2 * k - 1
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have hM_ge : (k - 2) * (k - 2) ≤ M := by
    dsimp only [M]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [period_add_three, show d + 3 - 2 = d + 1 by omega]
    have : (d + 1) * (d + 1) = d ^ 2 + 2 * d + 1 := by ring
    omega
  have h1 : (y / M) * (k - 2) * (k - 2) ≤ (y / M) * M := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hM_ge
  have h2 : min ((y % M) / (k - 2)) (k - 2) * (k - 2) ≤ y % M :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hdiv := Nat.div_add_mod y M
  have hmul : ((y / M) * (k - 2) + min ((y % M) / (k - 2)) (k - 2)) * (k - 2) =
      (y / M) * (k - 2) * (k - 2) + min ((y % M) / (k - 2)) (k - 2) * (k - 2) := by ring
  have hcomm : M * (y / M) = (y / M) * M := mul_comm _ _
  omega

/-- Explicit remainder formula for `fangZhaiDeficiency` modulo the period `k ^ 2 - 2 * k - 1`. -/
theorem fangZhaiDeficiency_eq_mod_period {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiDeficiency n k =
      ((n - 2) / (k ^ 2 - 2 * k - 1)) * (k - 2) +
        min (((n - 2) % (k ^ 2 - 2 * k - 1)) / (k - 2)) (k - 2) := by
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := period_pos hk
  have hMk : k * (k - 2) = M + 1 := by have := period_eq_mul_sub hk; omega
  set y := n - 2
  have hn_eq : n = y + 2 := by omega
  set q := y / M
  set w := y % M
  have hw : w < M := Nat.mod_lt y hM
  have hy_eq : y = w + q * M := by
    have := (Nat.mod_add_div y M).symm; rwa [mul_comm M q] at this
  change fangZhaiDeficiency n k = q * (k - 2) + min (w / (k - 2)) (k - 2)
  rw [fangZhaiDeficiency_apply, hn_eq, hy_eq]
  by_cases hw0 : w = 0
  · rw [hw0]
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, add_zero, zero_add, show k * 2 - (2 * k + 1) = 0 by omega]; simp
    · obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 :=
        ⟨q - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)).symm⟩
      have hqk_eq : q * k - 1 = (k - 1) + q' * k := by
        rw [hq']; have : (q' + 1) * k = k + q' * k := by ring
        omega
      have hnum : k * (0 + q * M + 2) - (2 * k + 1) = (M - 1) + (q * k - 1) * M := by
        rw [hqk_eq, hq']
        obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 3 := ⟨k - 3, by omega⟩
        rw [show k₀ + 3 - 1 = k₀ + 2 by omega]
        have : (k₀ + 3) * (0 + (q' + 1) * M + 2) =
            M + ((k₀ + 2) + q' * (k₀ + 3)) * M + 2 * (k₀ + 3) := by ring
        omega
      rw [hnum, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega : M - 1 < M), zero_add,
        hqk_eq, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega : k - 1 < k), zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : k - 1 < k),
        Nat.zero_div, min_eq_left (Nat.zero_le _), add_zero,
        min_eq_right (by omega : k - 2 ≤ k - 1), hq']
      ring
  · have hkw_pos : 1 ≤ k * w := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hw0)
    have hnum : k * (w + q * M + 2) - (2 * k + 1) = (k * w - 1) + (q * k) * M := by
      have : k * (w + q * M + 2) = k * w + (q * k) * M + 2 * k := by ring
      omega
    have hkw_lt : k * w - 1 < k * M := by
      obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h1 : k * w ≤ k * M' := Nat.mul_le_mul_left k (by omega)
      have h2 : k * M' + k = k * M := by rw [hM']; ring
      omega
    have hmu_lt : (k * w - 1) / M < k := (Nat.div_lt_iff_lt_mul hM).mpr hkw_lt
    rw [hnum, Nat.add_mul_div_right _ _ hM,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hmu_lt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmu_lt]
    congr 1
    set d := w / (k - 2)
    set r := w % (k - 2)
    have hr : r < k - 2 := Nat.mod_lt w (by omega)
    have hw_decomp : w = r + d * (k - 2) := by
      have := (Nat.mod_add_div w (k - 2)).symm; rwa [mul_comm (k - 2) d] at this
    by_cases hd : d ≤ k - 2
    · have hdr_pos : 1 ≤ d + k * r := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
          · exact absurd (by rw [hw_decomp, hd0, hr0]; simp) hw0
          · exact le_add_of_le_right (Nat.mul_pos (by omega) hrpos)
        · exact le_add_of_le_left hdpos
      have hrem_lt : d + k * r - 1 < M := by
        have hkr : k * r ≤ k * (k - 3) := Nat.mul_le_mul_left k (by omega)
        have hmul_sub : k * (k - 3) + k = k * (k - 2) := by
          obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 3 := ⟨k - 3, by omega⟩
          rw [show k₀ + 3 - 3 = k₀ by omega, show k₀ + 3 - 2 = k₀ + 1 by omega]; ring
        omega
      have hkw_eq : k * w - 1 = (d + k * r - 1) + d * M := by
        have h1 : k * w = k * r + d * (k * (k - 2)) := by rw [hw_decomp]; ring
        rw [h1, hMk]
        have h2 : k * r + d * (M + 1) = (d + k * r) + d * M := by ring
        omega
      rw [hkw_eq, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hrem_lt, zero_add]
    · have hw_ge : (k - 1) * (k - 2) ≤ w :=
        (Nat.mul_le_mul_right _ (by omega : k - 1 ≤ d)).trans (by omega)
      have hkw_ge : (k - 2) * M ≤ k * w - 1 := by
        have h1 : (k - 1) * (M + 1) ≤ k * w := by
          calc (k - 1) * (M + 1) = k * ((k - 1) * (k - 2)) := by rw [← hMk]; ring
            _ ≤ k * w := Nat.mul_le_mul_left k hw_ge
        have h2 : (k - 2) * M + 1 ≤ (k - 1) * (M + 1) := by
          obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 3 := ⟨k - 3, by omega⟩
          rw [show k₀ + 3 - 2 = k₀ + 1 by omega, show k₀ + 3 - 1 = k₀ + 2 by omega]
          have : (k₀ + 2) * (M + 1) = (k₀ + 1) * M + M + k₀ + 2 := by ring
          omega
        omega
      rw [min_eq_right ((Nat.le_div_iff_mul_le hM).mpr hkw_ge), min_eq_right (by omega)]

/-- Upper bound `fangZhaiDeficiency n k ≤ 2 * n - 3` for `2 ≤ n` and `3 ≤ k`. -/
theorem fangZhaiDeficiency_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiDeficiency n k ≤ 2 * n - 3 := by
  have heq : fangZhaiDeficiency n k = altDefic k (n - 2) :=
    fangZhaiDeficiency_eq_mod_period hn hk
  have hle : altDefic k (n - 2) ≤ (n - 2) / (k - 2) := altDefic_le_div hk (n - 2)
  have hdiv : (n - 2) / (k - 2) ≤ n - 2 := Nat.div_le_self _ _
  omega

private lemma lam_decomp_deficiency (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    let lam := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) + 1
    (k ∣ lam → lam = 2 * (lam / k) + fangZhaiDeficiency n k) ∧
      (¬ k ∣ lam → lam = 2 * (lam / k) + fangZhaiDeficiency n k + 1) := by
  set mu := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1)
  set q := mu / k
  set r := mu % k
  have hr : r < k := Nat.mod_lt mu (by omega)
  have hmu_eq : mu = r + q * k := by
    have := (Nat.mod_add_div mu k).symm; rwa [mul_comm k q] at this
  have hdef : fangZhaiDeficiency n k = q * (k - 2) + min r (k - 2) := rfl
  by_cases hr_last : r = k - 1
  · have hlam : mu + 1 = (q + 1) * k := by
      have : (q + 1) * k = k + q * k := by ring
      omega
    have hdvd : k ∣ mu + 1 := ⟨q + 1, by rw [hlam, mul_comm]⟩
    refine ⟨fun _ ↦ ?_, fun hnd ↦ absurd hdvd hnd⟩
    rw [hdef, hr_last, min_eq_right (by omega : k - 2 ≤ k - 1), hlam,
      Nat.mul_div_cancel _ (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [show d + 3 - 2 = d + 1 by omega]; ring
  · have hr_le : r ≤ k - 2 := by omega
    have hndvd : ¬ k ∣ mu + 1 := by
      intro hdvd
      have hmod0 : (mu + 1) % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hlam_eq : mu + 1 = (r + 1) + q * k := by omega
      rw [hlam_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : r + 1 < k)] at hmod0
      omega
    refine ⟨fun hd ↦ absurd hd hndvd, fun _ ↦ ?_⟩
    have hlam_eq : mu + 1 = (r + 1) + q * k := by omega
    rw [hlam_eq, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega : r + 1 < k), zero_add, hdef, min_eq_left hr_le]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [show d + 3 - 2 = d + 1 by omega]; ring

/-- Exact complementarity `fangZhaiFormula n k + fangZhaiDeficiency n k = 2 * n - 3` for all
`2 ≤ n` and `3 ≤ k`. -/
theorem fangZhaiFormula_add_fangZhaiDeficiency {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiFormula n k + fangZhaiDeficiency n k = 2 * n - 3 := by
  by_cases hnk : n ≤ k - 1
  · rw [fangZhaiFormula_of_le hnk, fangZhaiDeficiency_eq_mod_period hn hk]
    have hltM : n - 2 < k ^ 2 - 2 * k - 1 := by
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
      rw [period_add_three]; omega
    rw [Nat.div_eq_of_lt hltM, Nat.mod_eq_of_lt hltM,
      Nat.div_eq_of_lt (by omega : n - 2 < k - 2)]
    simp
  · have hdef_le := fangZhaiDeficiency_le hn hk
    obtain ⟨h_div, h_ndiv⟩ := lam_decomp_deficiency n hk
    dsimp only [fangZhaiFormula]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk]
    set lam := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) + 1
    by_cases hd : k ∣ lam
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hd hc]
      have := h_div hd; omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hd]
      have := h_ndiv hd; omega

/-- Coercion compatibility `(fangZhaiFormula n k : ℤ) = fangZhaiFormulaInt n k` for all `2 ≤ n`
and `3 ≤ k`. -/
theorem natCast_fangZhaiFormula_eq_fangZhaiFormulaInt {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (fangZhaiFormula n k : ℤ) = fangZhaiFormulaInt (n : ℤ) (k : ℤ) := by
  by_cases hnk : n ≤ k - 1
  · rw [fangZhaiFormula_of_le hnk]
    dsimp only [fangZhaiFormulaInt]
    have hnkZ : (n : ℤ) ≤ (k : ℤ) - 1 := by omega
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hnkZ hc]; omega
  · have hkn : k ≤ n := by omega
    have hnkZ : ¬ ((n : ℤ) ≤ (k : ℤ) - 1) := by omega
    have hdef_le := fangZhaiDeficiency_le hn hk
    obtain ⟨h_div, h_ndiv⟩ := lam_decomp_deficiency n hk
    dsimp only [fangZhaiFormula, fangZhaiFormulaInt]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, ite_eq_right_iff.mpr fun h ↦ absurd h hnkZ]
    set lam := (k * n - (2 * k + 1)) / (k ^ 2 - 2 * k - 1) + 1
    have hnumZ : ((k * n - (2 * k + 1) : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) - 2 * (k : ℤ) - 1 := by
      zify [show 2 * k + 1 ≤ k * n by nlinarith]; ring
    have hdenZ : ((k ^ 2 - 2 * k - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - 2 * (k : ℤ) - 1 := by
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
      rw [period_add_three]; push_cast; ring
    have hlamZ : ((k : ℤ) * (n : ℤ) - 2 * (k : ℤ) - 1) / ((k : ℤ) ^ 2 - 2 * (k : ℤ) - 1) + 1 =
        (lam : ℤ) := by rw [← hnumZ, ← hdenZ, ← Int.natCast_ediv]; rfl
    rw [hlamZ, ← Int.natCast_ediv]
    by_cases hd : k ∣ lam
    · have hdZ : (k : ℤ) ∣ (lam : ℤ) := Int.ofNat_dvd.mpr hd
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hd hc, ite_eq_left_iff.mpr fun hc ↦ absurd hdZ hc]
      have := h_div hd; omega
    · have hdZ : ¬ ((k : ℤ) ∣ (lam : ℤ)) := fun h ↦ hd (Int.ofNat_dvd.mp h)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hd, ite_eq_right_iff.mpr fun hc ↦ absurd hc hdZ]
      have := h_ndiv hd; omega

/-- Periodicity of `fangZhaiDeficiency` under `n ↦ n + (k ^ 2 - 2 * k - 1)`. -/
theorem fangZhaiDeficiency_add_period {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiDeficiency (n + (k ^ 2 - 2 * k - 1)) k = fangZhaiDeficiency n k + (k - 2) := by
  have hM := period_pos hk
  have heq1 : fangZhaiDeficiency (n + (k ^ 2 - 2 * k - 1)) k =
      altDefic k ((n - 2) + 1 * (k ^ 2 - 2 * k - 1)) := by
    have hsub : n + (k ^ 2 - 2 * k - 1) - 2 = (n - 2) + 1 * (k ^ 2 - 2 * k - 1) := by omega
    rw [fangZhaiDeficiency_eq_mod_period (by omega) hk, hsub]; rfl
  have heq2 : altDefic k (n - 2) = fangZhaiDeficiency n k :=
    (fangZhaiDeficiency_eq_mod_period hn hk).symm
  rw [heq1, altDefic_add_mul_period hk, one_mul, heq2]

/-- Periodicity of `fangZhaiFormula` under `n ↦ n + (k ^ 2 - 2 * k - 1)`. -/
theorem fangZhaiFormula_add_period {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiFormula (n + (k ^ 2 - 2 * k - 1)) k = fangZhaiFormula n k + (2 * k - 5) * k := by
  have hM := period_pos hk
  have h1 := fangZhaiFormula_add_fangZhaiDeficiency hn hk
  have h2 := fangZhaiFormula_add_fangZhaiDeficiency (n := n + (k ^ 2 - 2 * k - 1)) (by omega) hk
  rw [fangZhaiDeficiency_add_period hn hk] at h2
  have hId : 2 * (k ^ 2 - 2 * k - 1) = (2 * k - 5) * k + (k - 2) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [period_add_three, show 2 * (d + 3) - 5 = 2 * d + 1 by omega,
      show d + 3 - 2 = d + 1 by omega]
    ring
  omega

/-- Single-step monotonicity and unit-lipchitz bound for `fangZhaiDeficiency`. -/
theorem fangZhaiDeficiency_step_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiDeficiency n k ≤ fangZhaiDeficiency (n + 1) k ∧
      fangZhaiDeficiency (n + 1) k ≤ fangZhaiDeficiency n k + 1 := by
  have h1 : fangZhaiDeficiency n k = altDefic k (n - 2) :=
    fangZhaiDeficiency_eq_mod_period hn hk
  have h2 : fangZhaiDeficiency (n + 1) k = altDefic k (n - 2 + 1) := by
    rw [fangZhaiDeficiency_eq_mod_period (by omega) hk, show n + 1 - 2 = n - 2 + 1 by omega]; rfl
  rw [h1, h2]
  exact altDefic_mono_step hk (n - 2)

/-- Strict step growth `+1 ≤ Δ ≤ +2` of `fangZhaiFormula` when `n ↦ n + 1`. -/
theorem fangZhaiFormula_step_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiFormula n k + 1 ≤ fangZhaiFormula (n + 1) k ∧
      fangZhaiFormula (n + 1) k ≤ fangZhaiFormula n k + 2 := by
  have h1 := fangZhaiFormula_add_fangZhaiDeficiency hn hk
  have h2 := fangZhaiFormula_add_fangZhaiDeficiency (n := n + 1) (by omega) hk
  have hstep := fangZhaiDeficiency_step_bounds hn hk
  omega

/-- Monotonicity of `fangZhaiFormula` in `n` for `2 ≤ n₁ ≤ n₂` and `3 ≤ k`. -/
theorem fangZhaiFormula_mono {n₁ n₂ k : ℕ} (hn₁ : 2 ≤ n₁) (hle : n₁ ≤ n₂) (hk : 3 ≤ k) :
    fangZhaiFormula n₁ k ≤ fangZhaiFormula n₂ k := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
      exact ih.trans (Nat.le_of_succ_le (fangZhaiFormula_step_bounds (hn₁.trans hm) hk).1)

/-! ### 3. Congruence characterization and agreement with the sharp upper bound -/

/-- Equivalence of `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]` and `n = (k - 1) + m * (k ^ 2 - 2 * k - 1)`
for `2 ≤ n` and `3 ≤ k`. -/
theorem modEq_sub_one_iff_exists_mul_period {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1] ↔
      ∃ m : ℕ, n = (k - 1) + m * (k ^ 2 - 2 * k - 1) := by
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := period_pos hk
  constructor
  · intro hmod
    by_cases hk3 : k = 3
    · subst hk3; change n % 2 = 2 % 2 at hmod; exact ⟨(n - 2) / 2, by omega⟩
    · have hlt : k - 1 < M := by
        dsimp only [M]
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
        have hd1 : 1 ≤ d := by omega
        rw [period_add_three, show d + 3 - 1 = d + 2 by omega]; nlinarith
      change n % M = (k - 1) % M at hmod
      rw [Nat.mod_eq_of_lt hlt] at hmod
      refine ⟨n / M, ?_⟩
      have := Nat.div_add_mod n M
      have : M * (n / M) = (n / M) * M := mul_comm _ _
      omega
  · rintro ⟨m, rfl⟩
    exact Nat.add_mul_mod_self_right (k - 1) m M

/-- Exact divisibility and agreement of `fangZhaiFormula n k` with the linear-fractional bound
`(2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1)` when `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`. -/
theorem fangZhaiFormula_eq_sharp_bound_of_modEq {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    (k ^ 2 - 2 * k - 1) ∣ (2 * k - 5) * (k * n - k - 1) ∧
      fangZhaiFormula n k = (2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1) := by
  obtain ⟨m, rfl⟩ := (modEq_sub_one_iff_exists_mul_period hn hk).mp hmod
  clear hn hmod
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := period_pos hk
  have hf : ∀ j : ℕ, fangZhaiFormula ((k - 1) + j * M) k = (2 * k - 5) * (1 + j * k) := by
    intro j
    induction j with
    | zero =>
        simp only [zero_mul, add_zero, mul_one]
        rw [fangZhaiFormula_of_le le_rfl]; omega
    | succ j ih =>
        rw [show (k - 1) + (j + 1) * M = ((k - 1) + j * M) + M by ring,
          fangZhaiFormula_add_period (by omega) hk, ih]
        ring
  have hnum : k * ((k - 1) + m * M) - k - 1 = (1 + m * k) * M := by
    dsimp only [M]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [period_add_three, show d + 3 - 1 = d + 2 by omega]
    have : (d + 3) * ((d + 2) + m * (d ^ 2 + 4 * d + 2)) =
        (1 + m * (d + 3)) * (d ^ 2 + 4 * d + 2) + (d + 3) + 1 := by ring
    omega
  rw [hnum, hf m]
  refine ⟨⟨(2 * k - 5) * (1 + m * k), by ring⟩, ?_⟩
  rw [show (2 * k - 5) * ((1 + m * k) * M) = ((2 * k - 5) * (1 + m * k)) * M by ring,
    Nat.mul_div_cancel _ hM]

/-- Exact rational agreement of `fangZhaiFormulaInt` with the sharp upper-bound expression when
`n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`. -/
theorem fangZhaiFormulaInt_ratCast_eq_sharp_bound_of_modEq {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    (fangZhaiFormulaInt (n : ℤ) (k : ℤ) : ℚ) =
      ((2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1)) /
        ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) := by
  obtain ⟨hdvd, heq⟩ := fangZhaiFormula_eq_sharp_bound_of_modEq hn hk hmod
  rw [← natCast_fangZhaiFormula_eq_fangZhaiFormulaInt hn hk, Int.cast_natCast, heq]
  have hM : 0 < k ^ 2 - 2 * k - 1 := period_pos hk
  have hMQ : ((k ^ 2 - 2 * k - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.mul_div_cancel_left q hM]
  have hcastM : ((k ^ 2 - 2 * k - 1 : ℕ) : ℚ) = (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [period_add_three]; push_cast; ring
  have hcastNum : (((2 * k - 5) * (k * n - k - 1) : ℕ) : ℚ) =
      (2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 2 := ⟨n - 2, by omega⟩
    have h2 : (d + 3) * (n₀ + 2) - (d + 3) - 1 = (d + 3) * n₀ + d + 2 := by
      have : (d + 3) * (n₀ + 2) = (d + 3) * n₀ + d + 2 + (d + 3) + 1 := by ring
      omega
    rw [show 2 * (d + 3) - 5 = 2 * d + 1 by omega, h2]; push_cast; ring
  have hqQ := congrArg (Nat.cast (R := ℚ)) hq
  rw [hcastNum, Nat.cast_mul, hcastM] at hqQ
  rw [eq_div_iff (hcastM ▸ hMQ), hqQ]; ring

/-! ### 4. Vertex-cut and large-innerface subadditivity -/

private def deficQuot (k y : ℕ) : ℕ :=
  let M := k ^ 2 - 2 * k - 1
  y / M + if k - 2 ≤ (y % M) / (k - 2) then 1 else 0

private def deficRem (k y : ℕ) : ℕ :=
  let M := k ^ 2 - 2 * k - 1
  if k - 2 ≤ (y % M) / (k - 2) then 0 else (y % M) / (k - 2)

private lemma altDefic_decomp {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    altDefic k y = deficQuot k y * (k - 2) + deficRem k y ∧
      y + 1 ≤ deficQuot k y * (k ^ 2 - 2 * k - 1) + (deficRem k y + 1) * (k - 2) := by
  dsimp only [altDefic, deficQuot, deficRem]
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := period_pos hk
  have hw_lt : y % M < M := Nat.mod_lt y hM
  have hy_eq : y = M * (y / M) + y % M := (Nat.div_add_mod y M).symm
  split_ifs with hge
  · refine ⟨by rw [min_eq_right hge, add_zero]; ring, ?_⟩
    have : (y / M + 1) * M = M * (y / M) + M := by ring
    omega
  · refine ⟨by rw [min_eq_left (by omega), add_zero], ?_⟩
    rw [add_zero]
    have hmod := Nat.div_add_mod (y % M) (k - 2)
    have hlt : (y % M) % (k - 2) < k - 2 := Nat.mod_lt _ (by omega)
    have : ((y % M) / (k - 2) + 1) * (k - 2) = (k - 2) * ((y % M) / (k - 2)) + (k - 2) := by ring
    have : (y / M) * M = M * (y / M) := mul_comm _ _
    omega

/-- Deficiency subadditivity across a vertex cut:
`fangZhaiDeficiency (n₁ + n₂ - 1) k ≤ fangZhaiDeficiency n₁ k + fangZhaiDeficiency n₂ k + 1`. -/
theorem fangZhaiDeficiency_subadd_cut {n₁ n₂ k : ℕ} (hk : 3 ≤ k) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    fangZhaiDeficiency (n₁ + n₂ - 1) k ≤
      fangZhaiDeficiency n₁ k + fangZhaiDeficiency n₂ k + 1 := by
  rw [fangZhaiDeficiency_eq_mod_period (by omega) hk,
    fangZhaiDeficiency_eq_mod_period hn₁ hk, fangZhaiDeficiency_eq_mod_period hn₂ hk]
  change altDefic k (n₁ + n₂ - 1 - 2) ≤ altDefic k (n₁ - 2) + altDefic k (n₂ - 2) + 1
  obtain ⟨hd1, hb1⟩ := altDefic_decomp hk (n₁ - 2)
  obtain ⟨hd2, hb2⟩ := altDefic_decomp hk (n₂ - 2)
  set M := k ^ 2 - 2 * k - 1
  set Q := deficQuot k (n₁ - 2) + deficQuot k (n₂ - 2)
  set C := deficRem k (n₁ - 2) + deficRem k (n₂ - 2)
  have hpos : 1 ≤ (C + 2) * (k - 2) := Nat.mul_pos (by omega) (by omega)
  have hub : n₁ + n₂ - 1 - 2 ≤ ((C + 2) * (k - 2) - 1) + Q * M := by
    have hsum := Nat.add_le_add hb1 hb2
    have hring : (deficQuot k (n₁ - 2) * M + (deficRem k (n₁ - 2) + 1) * (k - 2)) +
        (deficQuot k (n₂ - 2) * M + (deficRem k (n₂ - 2) + 1) * (k - 2)) =
        Q * M + (C + 2) * (k - 2) := by dsimp only [Q, C]; ring
    omega
  calc altDefic k (n₁ + n₂ - 1 - 2)
      ≤ altDefic k (((C + 2) * (k - 2) - 1) + Q * M) := altDefic_mono hk hub
    _ = altDefic k ((C + 2) * (k - 2) - 1) + Q * (k - 2) := altDefic_add_mul_period hk Q _
    _ ≤ ((C + 2) * (k - 2) - 1) / (k - 2) + Q * (k - 2) :=
        Nat.add_le_add_right (altDefic_le_div hk _) _
    _ = (C + 1) + Q * (k - 2) := by
        have : (C + 2) * (k - 2) - 1 = (k - 3) + (C + 1) * (k - 2) := by
          have : (C + 2) * (k - 2) = (k - 2) + (C + 1) * (k - 2) := by ring
          omega
        rw [this, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega : k - 3 < k - 2), zero_add]
    _ = altDefic k (n₁ - 2) + altDefic k (n₂ - 2) + 1 := by
        rw [hd1, hd2]; dsimp only [Q, C]; ring

/-- Formula subadditivity across a vertex cut: whenever `2 ≤ n₁`, `2 ≤ n₂`, and `n₁ + n₂ ≤ n + 1`,
`fangZhaiFormula n₁ k + fangZhaiFormula n₂ k ≤ fangZhaiFormula n k`. -/
theorem fangZhaiFormula_subadd_cut {n n₁ n₂ k : ℕ} (hk : 3 ≤ k) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hn : n₁ + n₂ ≤ n + 1) :
    fangZhaiFormula n₁ k + fangZhaiFormula n₂ k ≤ fangZhaiFormula n k := by
  have hcut : fangZhaiFormula n₁ k + fangZhaiFormula n₂ k ≤ fangZhaiFormula (n₁ + n₂ - 1) k := by
    have h1 := fangZhaiFormula_add_fangZhaiDeficiency hn₁ hk
    have h2 := fangZhaiFormula_add_fangZhaiDeficiency hn₂ hk
    have h3 := fangZhaiFormula_add_fangZhaiDeficiency (n := n₁ + n₂ - 1) (by omega) hk
    have hd := fangZhaiDeficiency_subadd_cut hk hn₁ hn₂
    omega
  exact hcut.trans (fangZhaiFormula_mono (by omega) (by omega) hk)

/-- Deficiency subadditivity around an innerface of length `ℓ ≥ k + 1`:
`fangZhaiDeficiency n k ≤ (∑ i, fangZhaiDeficiency (m i) k) + (ℓ - 3)` whenever `∀ i, 2 ≤ m i`
and `∑ i, m i = n + ℓ`. -/
theorem fangZhaiDeficiency_subadd_large_face {n ℓ k : ℕ} {m : Fin ℓ → ℕ} (hk : 3 ≤ k)
    (hℓ : k + 1 ≤ ℓ) (hm : ∀ i, 2 ≤ m i) (hsum : ∑ i, m i = n + ℓ) :
    fangZhaiDeficiency n k ≤ (∑ i, fangZhaiDeficiency (m i) k) + (ℓ - 3) := by
  have hn_sum : ∑ i, (m i - 2 + 1) = n := by
    have h2 : ∑ i : Fin ℓ, ((m i - 2 + 1) + 1) = (∑ i, (m i - 2 + 1)) + ℓ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    have h3 : ∑ i, ((m i - 2 + 1) + 1) = ∑ i, m i :=
      Finset.sum_congr rfl fun i _ ↦ by have := hm i; omega
    omega
  have hn : 2 ≤ n := by
    have hge : ∑ _i : Fin ℓ, 1 ≤ ∑ i : Fin ℓ, (m i - 2 + 1) :=
      Finset.sum_le_sum fun i _ ↦ by omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hge
    omega
  rw [fangZhaiDeficiency_eq_mod_period hn hk]
  change altDefic k (n - 2) ≤ (∑ i, fangZhaiDeficiency (m i) k) + (ℓ - 3)
  have hdef_sum : ∑ i, fangZhaiDeficiency (m i) k =
      (∑ i, deficQuot k (m i - 2)) * (k - 2) + ∑ i, deficRem k (m i - 2) := by
    calc ∑ i, fangZhaiDeficiency (m i) k
        = ∑ i, (deficQuot k (m i - 2) * (k - 2) + deficRem k (m i - 2)) :=
          Finset.sum_congr rfl fun i _ ↦
            (fangZhaiDeficiency_eq_mod_period (hm i) hk).trans (altDefic_decomp hk (m i - 2)).1
      _ = (∑ i, deficQuot k (m i - 2)) * (k - 2) + ∑ i, deficRem k (m i - 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  set M := k ^ 2 - 2 * k - 1
  set Q := ∑ i, deficQuot k (m i - 2)
  set C := ∑ i, deficRem k (m i - 2)
  have hn_ub : n ≤ Q * M + (C + ℓ) * (k - 2) := by
    calc n = ∑ i, (m i - 2 + 1) := hn_sum.symm
      _ ≤ ∑ i, (deficQuot k (m i - 2) * M + (deficRem k (m i - 2) + 1) * (k - 2)) :=
          Finset.sum_le_sum fun i _ ↦ (altDefic_decomp hk (m i - 2)).2
      _ = Q * M + (C + ℓ) * (k - 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  set t := C + ℓ - k
  have ht_eq : C + ℓ = k + t := (Nat.add_sub_of_le (by omega : k ≤ C + ℓ)).symm
  have ht : 1 ≤ t := Nat.le_sub_of_add_le (by omega : 1 + k ≤ C + ℓ)
  have hM : 0 < M := period_pos hk
  have hMk : k * (k - 2) = M + 1 := by
    have := period_eq_mul_sub hk
    exact (Nat.sub_add_cancel (by omega : 1 ≤ k * (k - 2))).symm.trans (by dsimp only [M]; omega)
  have hCL : (C + ℓ) * (k - 2) = M + 1 + t * (k - 2) := by rw [ht_eq, add_mul, hMk]
  have hub : n - 2 ≤ (t * (k - 2) - 1) + (Q + 1) * M := by
    have : 1 ≤ t * (k - 2) := Nat.mul_pos ht (by omega)
    have : (Q + 1) * M = Q * M + M := by ring
    omega
  calc altDefic k (n - 2)
      ≤ altDefic k ((t * (k - 2) - 1) + (Q + 1) * M) := altDefic_mono hk hub
    _ = altDefic k (t * (k - 2) - 1) + (Q + 1) * (k - 2) := altDefic_add_mul_period hk (Q + 1) _
    _ ≤ (t * (k - 2) - 1) / (k - 2) + (Q + 1) * (k - 2) :=
        Nat.add_le_add_right (altDefic_le_div hk _) _
    _ = (t - 1) + (Q + 1) * (k - 2) := by
        obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hsub : t * (k - 2) - 1 = (k - 3) + t' * (k - 2) := by
          rw [ht']; have : (t' + 1) * (k - 2) = (k - 2) + t' * (k - 2) := by ring
          omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega : k - 3 < k - 2), zero_add, ht']
        omega
    _ = (∑ i, fangZhaiDeficiency (m i) k) + (ℓ - 3) := by
        rw [hdef_sum]
        have : (Q + 1) * (k - 2) = Q * (k - 2) + (k - 2) := by ring
        omega

/-- Formula subadditivity around an innerface of length `ℓ ≥ k + 1`: whenever `∀ i, 2 ≤ m i`
and `∑ i, m i = n + ℓ`, `(∑ i, fangZhaiFormula (m i) k) ≤ fangZhaiFormula n k`. -/
theorem fangZhaiFormula_subadd_large_face {n ℓ k : ℕ} {m : Fin ℓ → ℕ} (hk : 3 ≤ k)
    (hℓ : k + 1 ≤ ℓ) (hm : ∀ i, 2 ≤ m i) (hsum : ∑ i, m i = n + ℓ) :
    (∑ i, fangZhaiFormula (m i) k) ≤ fangZhaiFormula n k := by
  have hn : 2 ≤ n := by
    have hge : ∑ _i : Fin ℓ, 2 ≤ ∑ i : Fin ℓ, m i := Finset.sum_le_sum fun i _ ↦ hm i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
    omega
  have hsum_eq : (∑ i, fangZhaiFormula (m i) k) + (∑ i, fangZhaiDeficiency (m i) k) =
      2 * n - ℓ := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ i, (fangZhaiFormula (m i) k + fangZhaiDeficiency (m i) k) =
        ∑ i, (2 * m i - 3) :=
      Finset.sum_congr rfl fun i _ ↦ fangZhaiFormula_add_fangZhaiDeficiency (hm i) hk
    rw [h1]
    have h2 : (∑ i, (2 * m i - 3)) + 3 * ℓ = 2 * (n + ℓ) := by
      calc (∑ i, (2 * m i - 3)) + 3 * ℓ
          = (∑ i, (2 * m i - 3)) + ∑ _i : Fin ℓ, 3 := by simp [Finset.sum_const, mul_comm]
        _ = ∑ i, ((2 * m i - 3) + 3) := (Finset.sum_add_distrib).symm
        _ = ∑ i, (2 * m i) := Finset.sum_congr rfl fun i _ ↦ by have := hm i; omega
        _ = 2 * ∑ i, m i := (Finset.mul_sum ..).symm
        _ = 2 * (n + ℓ) := by rw [hsum]
    omega
  have hn_eq := fangZhaiFormula_add_fangZhaiDeficiency hn hk
  have hdef := fangZhaiDeficiency_subadd_large_face hk hℓ hm hsum
  omega

end Papers.arxiv_2310_00557
