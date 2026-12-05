module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "On the q-binomial
   identities involving the Legendre symbol modulo 3", arXiv:2302.06017,
   https://arxiv.org/abs/2302.06017, DOI: https://doi.org/10.1016/j.disc.2023.113824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06017.SeedIdentities
public import PaperLib.NumberTheory.QSeries.BilateralBailey

import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 2: Untwisted $q$-Hypergeometric Hierarchies

Formalization of the untwisted $q$-hypergeometric hierarchies from Section 2 of Alexander
Berkovich, *"On the $q$-binomial identities involving the Legendre symbol modulo 3"*
(`arXiv:2302.06017`), proved over $\mathbb{C}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2302_06017.untwisted_first_hierarchy_step`: single $a = 0$ bilateral Bailey step
  applied to `theorem_1_5`.
* `Papers.arxiv_2302_06017.untwisted_first_hierarchy_finite`: $v$-fold iterated $a = 0$ finite
  hierarchy from `theorem_1_5`.
* `Papers.arxiv_2302_06017.untwisted_first_hierarchy_series`: $L \to \infty$ infinite series
  and five-factor $q$-Pochhammer product evaluation for the first untwisted hierarchy.
* `Papers.arxiv_2302_06017.untwisted_second_hierarchy_finite`: $v$-fold iterated $a = 1$ finite
  hierarchy from `theorem_1_7`.
* `Papers.arxiv_2302_06017.untwisted_second_hierarchy_series`: $L \to \infty$ infinite series
  and quintuple-product evaluation for the second untwisted hierarchy.
* `Papers.arxiv_2302_06017.mclaughlin_sills_hierarchy`: $v$-fold McLaughlin--Sills hierarchy
  derived from `mclaughlin_sills_seed`.
* `Papers.arxiv_2302_06017.untwisted_coincidence_v_one`: coincidence of the $v = 1$ infinite
  products and series in `untwisted_second_hierarchy_series` and `mclaughlin_sills_hierarchy`.

## Source correspondence

* `main.tex` lines 231--236: `untwisted_first_hierarchy_step`.
* `main.tex` lines 237--250: `untwisted_first_hierarchy_finite`.
* `main.tex` lines 251--260: `untwisted_first_hierarchy_series`.
* `main.tex` lines 284--292: `untwisted_second_hierarchy_finite`.
* `main.tex` lines 293--298: `untwisted_second_hierarchy_series`.
* `main.tex` lines 299--305: `mclaughlin_sills_hierarchy`.
* `main.tex` line 306: `untwisted_coincidence_v_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06017

/-! ### Auxiliary bounding, shifting, and quintuple-product helpers -/

section Helpers

private lemma exists_norm_qPochhammer_le {a q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖TauCeti.qPochhammer a q n‖ ≤ C := by
  have hlim := (TauCeti.tendsto_qPochhammer hq a).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let C0 : ℝ := ‖TauCeti.qPochhammerInf a q‖ + 1
  let C : ℝ := max C0 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖TauCeti.qPochhammer a q n‖)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < C0) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖TauCeti.qPochhammer a q k‖)
      (Finset.mem_range.mpr hn)) (le_max_right _ _)
  · have hball := hN n (by omega)
    rw [Real.dist_eq] at hball
    exact le_trans (by linarith [(abs_lt.mp hball).2] : ‖TauCeti.qPochhammer a q n‖ ≤ C0)
      (le_max_left _ _)

private lemma exists_norm_qPoch_neg_one_div_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ‖TauCeti.qPochhammer (-1) (q ^ 3) r / TauCeti.qPochhammer (-1) q r‖ ≤ C := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_norm_qPochhammer_le (a := (-1 : ℂ)) hq3
  have hneg_ne : TauCeti.qPochhammerInf (-1) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq (by norm_num) (by norm_num)
  obtain ⟨C2, hC2_pos, hC2⟩ := QCalculus.exists_norm_inv_qPochhammer_le hq hneg_ne
  refine ⟨C1 * C2, mul_pos hC1_pos hC2_pos, fun r ↦ ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hC1 r) (hC2 r) (norm_nonneg _) hC1_pos.le

private lemma norm_zpow_le_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℤ} (hk : 0 ≤ k) :
    ‖q ^ k‖ ≤ 1 := by
  lift k to ℕ using hk
  rw [zpow_natCast, norm_pow]
  exact pow_le_one₀ (norm_nonneg q) hq.le

private lemma norm_legendreSym_three_le (j : ℤ) : ‖(legendreSym 3 j : ℂ)‖ ≤ 1 := by
  rw [ZMod.legendreSym_three_eq_ite]
  split_ifs <;> norm_num

private lemma norm_legendre_mul_zpow_le {q : ℂ} (hq : ‖q‖ < 1) (s : ℤ) {e : ℤ → ℤ}
    (he : ∀ j : ℤ, 0 ≤ e j) (j : ℤ) :
    ‖(legendreSym 3 (j + s) : ℂ) * q ^ e j‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (norm_legendreSym_three_le _) (norm_zpow_le_one hq (he j))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma nonneg_pred_mul_sub_two_div_two (j : ℤ) : 0 ≤ (j - 1) * (j - 2) / 2 := by
  have hmul : 0 ≤ (j - 1) * (j - 2) := by
    rcases le_or_gt j 1 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  omega

private lemma nonneg_mul_succ_div_two (j : ℤ) : 0 ≤ j * (j + 1) / 2 := by
  have hmul : 0 ≤ j * (j + 1) := by
    rcases le_or_gt j (-1) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  omega

private lemma zpow_nonneg_add {q : ℂ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ^ a * q ^ b = q ^ (a + b) := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  norm_cast
  exact (pow_add q a b).symm

private lemma two_dvd_pentagonal (k : ℤ) : 2 ∣ k * (3 * k - 1) := by
  rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private lemma exists_partialTailSum_pos_of_ne_zero {v : ℕ} {n : Fin v → ℕ}
    (hn : n ≠ fun _ ↦ 0) : ∃ i : Fin v, 0 < QCalculus.partialTailSum n i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨i, ?_⟩
  rw [QCalculus.partialTailSum_def]
  have hle : n i ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin v ↦ i ≤ k), n k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  omega

private lemma partialTailSum_const_zero {v : ℕ} (i : Fin v) :
    QCalculus.partialTailSum (fun _ : Fin v ↦ 0) i = 0 := by
  rw [QCalculus.partialTailSum_def]; simp

private lemma tsum_zero_base_single_zero {v : ℕ} {e : (Fin v → ℕ) → ℕ} {f : (Fin v → ℕ) → ℂ}
    (he0 : e (fun _ ↦ 0) = 0) (hf0 : f (fun _ ↦ 0) = 1)
    (hpos : ∀ n : Fin v → ℕ, (∃ i : Fin v, 0 < QCalculus.partialTailSum n i) → 0 < e n) :
    (∑' n : Fin v → ℕ, (0 : ℂ) ^ e n * f n) = 1 := by
  rw [tsum_eq_single (fun _ : Fin v ↦ 0)]
  · rw [he0, pow_zero, one_mul, hf0]
  · intro n hn0
    rw [zero_pow (hpos n (exists_partialTailSum_pos_of_ne_zero hn0)).ne', zero_mul]

private lemma invQPoch_zero_base_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    QSeries.A2Bailey.invQPoch (0 : ℂ) n = 1 := by
  rw [QSeries.A2Bailey.invQPoch_of_nonneg (0 : ℂ) hn, TauCeti.qPochhammer_zero_right]
  split_ifs <;> simp

private def shiftLast {v : ℕ} (n : Fin v → ℕ) : Fin v → ℕ :=
  fun i ↦ if i.1 = v - 1 then n i + 1 else n i

private def unshiftLast {v : ℕ} (n : Fin v → ℕ) : Fin v → ℕ :=
  fun i ↦ if i.1 = v - 1 then n i - 1 else n i

private lemma shiftLast_injective {v : ℕ} :
    Function.Injective (shiftLast (v := v)) := by
  intro n m h
  ext i
  have hi := congrFun h i
  simp only [shiftLast] at hi
  split_ifs at hi <;> omega

private lemma shiftLast_last {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    shiftLast n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
      n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 := by
  simp [shiftLast]

private lemma shiftLast_of_lt {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) (i : Fin (v - 1)) :
    shiftLast n ⟨i.1, by omega⟩ = n ⟨i.1, by omega⟩ := by
  have hne : i.1 ≠ v - 1 := by omega
  simp [shiftLast, hne]

private lemma eq_shiftLast_of_last_ne_zero {v : ℕ} (hv : 0 < v) {m : Fin v → ℕ}
    (hm : m ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ ≠ 0) :
    shiftLast (unshiftLast m) = m := by
  ext i
  simp only [shiftLast, unshiftLast]
  split_ifs with h
  · have hi : i = ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ := Fin.ext h
    subst hi
    omega
  · rfl

private lemma sum_shiftLast {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    ∑ i : Fin v, shiftLast n i = (∑ i : Fin v, n i) + 1 := by
  have hite : ∀ i : Fin v, shiftLast n i = n i + if i.1 = v - 1 then 1 else 0 := by
    intro i; simp only [shiftLast]; split_ifs <;> omega
  simp_rw [hite, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩]
  · simp
  · intro k _ hk; simp [show k.1 ≠ v - 1 from fun h ↦ hk (Fin.ext h)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma partialTailSum_shiftLast {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) (i : Fin v) :
    QCalculus.partialTailSum (shiftLast n) i = QCalculus.partialTailSum n i + 1 := by
  rw [QCalculus.partialTailSum_def, QCalculus.partialTailSum_def]
  have hlast : ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ ∈
      Finset.univ.filter (fun k : Fin v ↦ i ≤ k) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, show i.1 ≤ v - 1 by omega⟩
  have hite : ∀ k : Fin v, shiftLast n k = n k + if k.1 = v - 1 then 1 else 0 := by
    intro k; simp only [shiftLast]; split_ifs <;> omega
  simp_rw [hite, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩]
  · simp
  · intro k _ hk; simp [show k.1 ≠ v - 1 from fun h ↦ hk (Fin.ext h)]
  · intro habs; exact absurd hlast habs

private lemma sum_sq_partialTailSum_shiftLast {v : ℕ} (hv : 0 < v) (n : Fin v → ℕ) :
    ∑ i : Fin v, QCalculus.partialTailSum (shiftLast n) i ^ 2 =
      (∑ i : Fin v, (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) + v := by
  have hterm : ∀ i : Fin v,
      QCalculus.partialTailSum (shiftLast n) i ^ 2 =
        (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i + 1 := fun i ↦ by
    rw [partialTailSum_shiftLast hv n i]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma quintuple_one_add_neg_pow_eq {q : ℂ} (hq0 : q ≠ 0) (v d : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ k * (q ^ (6 * v + 3)) ^ (k * (3 * k - 1) / 2) * (-q ^ d) ^ (3 * k) *
        (1 + (-q ^ d) * (q ^ (6 * v + 3)) ^ k) =
      q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k)) -
        q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k + 1) +
          (6 * (v : ℤ) + 3) * k) := by
  have hneg : (-1 : ℂ) ^ k * (-q ^ d) ^ (3 * k) = q ^ ((d : ℤ) * (3 * k)) := by
    rw [show (-q ^ d : ℂ) = (-1 : ℂ) * q ^ d by ring, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + 3 * k = 2 * (2 * k) by ring, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, ← zpow_natCast q d,
      ← zpow_mul]
  have hQ : (q ^ (6 * v + 3)) ^ (k * (3 * k - 1) / 2) =
      q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2)) := by
    rw [← zpow_natCast q (6 * v + 3), ← zpow_mul]
    push_cast
    rfl
  have hQk : (q ^ (6 * v + 3)) ^ k = q ^ ((6 * (v : ℤ) + 3) * k) := by
    rw [← zpow_natCast q (6 * v + 3), ← zpow_mul]
    push_cast
    rfl
  calc
    (-1 : ℂ) ^ k * (q ^ (6 * v + 3)) ^ (k * (3 * k - 1) / 2) * (-q ^ d) ^ (3 * k) *
        (1 + (-q ^ d) * (q ^ (6 * v + 3)) ^ k)
      = ((-1 : ℂ) ^ k * (-q ^ d) ^ (3 * k)) * (q ^ (6 * v + 3)) ^ (k * (3 * k - 1) / 2) *
          (1 - q ^ d * (q ^ (6 * v + 3)) ^ k) := by ring
    _ = q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k)) *
          (1 - q ^ ((d : ℤ) + (6 * (v : ℤ) + 3) * k)) := by
        rw [hneg, hQ, mul_comm (q ^ ((d : ℤ) * (3 * k))), ← zpow_add₀ hq0, hQk,
          ← zpow_natCast q d, ← zpow_add₀ hq0]
    _ = q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k)) -
          q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k + 1) +
            (6 * (v : ℤ) + 3) * k) := by
        rw [mul_sub, mul_one, ← zpow_add₀ hq0]
        congr 2
        ring

private lemma tsum_legendreSym_quintuple {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {v : ℕ}
    (hv : 0 < v) (d : ℕ) (s : ℤ) {f : ℤ → ℂ} (hf : Summable f)
    (h1 : ∀ k : ℤ, f (3 * k + 1 - s) =
      q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k)))
    (h2 : ∀ k : ℤ, f (-3 * (-k - 1) - 1 - s) =
      q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (d : ℤ) * (3 * k + 1) +
        (6 * (v : ℤ) + 3) * k)) :
    (∑' j : ℤ, (legendreSym 3 (j + s) : ℂ) * f j) =
      QCalculus.quintupleProduct (-q ^ d) (q ^ (6 * v + 3)) := by
  have hq6v : ‖q ^ (6 * v + 3)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hxd : -q ^ d ≠ 0 := neg_ne_zero.mpr (pow_ne_zero d hq0)
  let e : ℤ ≃ ℤ :=
    ⟨fun k ↦ -k - 1, fun k ↦ -k - 1, fun _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega⟩
  have hs1 : Summable fun k : ℤ ↦ f (3 * k + 1 - s) := hf.comp_injective fun _ _ h ↦ by omega
  have hs2 : Summable fun k : ℤ ↦ f (-3 * (-k - 1) - 1 - s) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have hshift : (∑' k : ℤ, f (-3 * k - 1 - s)) = ∑' k : ℤ, f (-3 * (-k - 1) - 1 - s) := by
    rw [← e.tsum_eq]; rfl
  rw [QCalculus.tsum_legendreSym_three_mul hf s, hshift, ← hs1.tsum_sub hs2,
    ← QCalculus.tsum_quintuple_product_one_add hq6v hxd]
  refine tsum_congr fun k ↦ ?_
  rw [h1 k, h2 k, quintuple_one_add_neg_pow_eq hq0 v d k]

end Helpers

/-! ### Exponent arithmetic helpers -/

section Exponents

private lemma first_step_exp (j : ℤ) :
    (j - 1) * (j - 2) / 2 + j ^ 2 = 3 * (j * (j - 1) / 2) + 1 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (j - 1)).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_pred_self j).two_dvd
  rw [show (j - 1) * (j - 2) = 2 * a by linear_combination ha,
    show j * (j - 1) = 2 * b by linear_combination hb,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (a + j ^ 2) = 2 * (3 * b + 1) := by linear_combination -ha + 3 * hb
  omega

private lemma two_dvd_first_num (v : ℕ) (j : ℤ) :
    2 ∣ (2 * (v : ℤ) + 1) * j ^ 2 - 3 * j := by
  rw [show (2 * (v : ℤ) + 1) * j ^ 2 - 3 * j =
      j * (j - 1) + 2 * ((v : ℤ) * j ^ 2 - j) by ring]
  exact dvd_add (Int.even_mul_pred_self j).two_dvd (dvd_mul_right 2 _)

private lemma first_iter_exp (v : ℕ) (j : ℤ) :
    (j - 1) * (j - 2) / 2 + (v : ℤ) * j ^ 2 =
      (v : ℤ) + (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1)) := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (j - 1)).two_dvd
  obtain ⟨c, hc⟩ := two_dvd_first_num v j
  rw [show (j - 1) * (j - 2) = 2 * a by linear_combination ha, hc,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (a + (v : ℤ) * j ^ 2) = 2 * ((v : ℤ) + (c - ((v : ℤ) - 1))) := by
    linear_combination -ha + hc
  omega

private lemma first_exp_pos_of_ne_zero_ne_one {v : ℕ} (hv : 0 < v) {j : ℤ}
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    0 < ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1) := by
  obtain ⟨c, hc⟩ := two_dvd_first_num v j
  rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hdiff : 2 * (c - ((v : ℤ) - 1)) =
      2 * (v : ℤ) * ((j - 1) * (j + 1)) + (j - 1) * (j - 2) := by
    linear_combination -hc
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
  have hpos : 0 < 2 * (v : ℤ) * ((j - 1) * (j + 1)) + (j - 1) * (j - 2) := by
    rcases lt_or_gt_of_ne hj0 with hjneg | hjpos
    · have h1 : 0 ≤ (j - 1) * (j + 1) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have h2 : 0 < (j - 1) * (j - 2) := mul_pos_of_neg_of_neg (by omega) (by omega)
      nlinarith
    · have hj2 : 2 ≤ j := by omega
      have h1 : 0 < (j - 1) * (j + 1) := mul_pos (by omega) (by omega)
      have h2 : 0 ≤ (j - 1) * (j - 2) := mul_nonneg (by omega) (by omega)
      nlinarith
  omega

private lemma first_quintuple_exp_one (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k + 1) ^ 2 - 3 * (3 * k + 1)) / 2 + 1 - v =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (3 * (v : ℤ)) * (3 * k) := by
  obtain ⟨c, hc⟩ := two_dvd_first_num v (3 * k + 1)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (c + 1 - (v : ℤ)) =
      2 * ((6 * (v : ℤ) + 3) * p + 3 * (v : ℤ) * (3 * k)) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

private lemma first_quintuple_exp_two (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k + 2) ^ 2 - 3 * (3 * k + 2)) / 2 + 1 - v =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (3 * (v : ℤ)) * (3 * k + 1) +
        (6 * (v : ℤ) + 3) * k := by
  obtain ⟨c, hc⟩ := two_dvd_first_num v (3 * k + 2)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (c + 1 - (v : ℤ)) =
      2 * ((6 * (v : ℤ) + 3) * p + 3 * (v : ℤ) * (3 * k + 1) + (6 * (v : ℤ) + 3) * k) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

private lemma two_dvd_second_num (v : ℕ) (j : ℤ) :
    2 ∣ (2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j := by
  rw [show (2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j =
      (2 * (v : ℤ) + 1) * (j * (j - 1)) - 2 * j by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.even_mul_pred_self j).two_dvd _) (dvd_mul_right 2 _)

private lemma second_iter_exp (v : ℕ) (j : ℤ) :
    (j - 1) * (j - 2) / 2 + (v : ℤ) * (j ^ 2 - j) =
      ((2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j) / 2 + 1 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (j - 1)).two_dvd
  obtain ⟨c, hc⟩ := two_dvd_second_num v j
  rw [show (j - 1) * (j - 2) = 2 * a by linear_combination ha, hc,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (a + (v : ℤ) * (j ^ 2 - j)) = 2 * (c + 1) := by
    linear_combination -ha + hc
  omega

private lemma second_quintuple_exp_one (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k + 1) ^ 2 - (2 * (v : ℤ) + 3) * (3 * k + 1)) / 2 + 1 =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (2 * (v : ℤ)) * (3 * k) := by
  obtain ⟨c, hc⟩ := two_dvd_second_num v (3 * k + 1)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (c + 1) = 2 * ((6 * (v : ℤ) + 3) * p + 2 * (v : ℤ) * (3 * k)) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

private lemma second_quintuple_exp_two (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k + 2) ^ 2 - (2 * (v : ℤ) + 3) * (3 * k + 2)) / 2 + 1 =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + (2 * (v : ℤ)) * (3 * k + 1) +
        (6 * (v : ℤ) + 3) * k := by
  obtain ⟨c, hc⟩ := two_dvd_second_num v (3 * k + 2)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (c + 1) =
      2 * ((6 * (v : ℤ) + 3) * p + 2 * (v : ℤ) * (3 * k + 1) + (6 * (v : ℤ) + 3) * k) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

private lemma two_dvd_ms_num (v : ℕ) (j : ℤ) :
    2 ∣ (2 * (v : ℤ) + 1) * j ^ 2 + j := by
  rw [show (2 * (v : ℤ) + 1) * j ^ 2 + j = j * (j - 1) + 2 * ((v : ℤ) * j ^ 2 + j) by ring]
  exact dvd_add (Int.even_mul_pred_self j).two_dvd (dvd_mul_right 2 _)

private lemma ms_iter_exp (v : ℕ) (j : ℤ) :
    j * (j + 1) / 2 + (v : ℤ) * j ^ 2 = ((2 * (v : ℤ) + 1) * j ^ 2 + j) / 2 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (j + 1)).two_dvd
  obtain ⟨c, hc⟩ := two_dvd_ms_num v j
  rw [show j * (j + 1) = 2 * a by linear_combination ha, hc,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * (a + (v : ℤ) * j ^ 2) = 2 * c := by linear_combination -ha + hc
  omega

private lemma ms_quintuple_exp_zero (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k) ^ 2 + 3 * k) / 2 =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + ((v : ℤ) + 1) * (3 * k) := by
  obtain ⟨c, hc⟩ := two_dvd_ms_num v (3 * k)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * c = 2 * ((6 * (v : ℤ) + 3) * p + ((v : ℤ) + 1) * (3 * k)) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

private lemma ms_quintuple_exp_one (v : ℕ) (k : ℤ) :
    ((2 * (v : ℤ) + 1) * (3 * k + 1) ^ 2 + (3 * k + 1)) / 2 =
      (6 * (v : ℤ) + 3) * (k * (3 * k - 1) / 2) + ((v : ℤ) + 1) * (3 * k + 1) +
        (6 * (v : ℤ) + 3) * k := by
  obtain ⟨c, hc⟩ := two_dvd_ms_num v (3 * k + 1)
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  rw [hc, hp, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : 2 * c =
      2 * ((6 * (v : ℤ) + 3) * p + ((v : ℤ) + 1) * (3 * k + 1) + (6 * (v : ℤ) + 3) * k) := by
    linear_combination -hc + (6 * (v : ℤ) + 3) * hp
  omega

end Exponents

/-! ### First untwisted hierarchy (from Theorem 2.1 / ) -/

section FirstHierarchy

private noncomputable def firstSeedF (q : ℂ) (L : ℕ) : ℂ :=
  if 0 < L then
    (TauCeti.qPochhammer (-1) (q ^ 3) (L - 1) / TauCeti.qPochhammer (-1) q (L - 1)) *
      q ^ (L - 1) * ((1 - q ^ 3) / (1 - q)) * (1 - q ^ L)
  else 0

private lemma firstSeedF_zero (q : ℂ) : firstSeedF q 0 = 0 := by simp [firstSeedF]

private lemma firstSeedF_succ (q : ℂ) (n : ℕ) :
    firstSeedF q (n + 1) =
      ((1 - q ^ 3) / (1 - q)) *
        (q ^ n * (TauCeti.qPochhammer (-1) (q ^ 3) n / TauCeti.qPochhammer (-1) q n) *
          (1 - q ^ (n + 1))) := by
  simp only [firstSeedF, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]; ring

private lemma exists_norm_firstSeedF_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, ∀ r : ℕ, ‖firstSeedF q r‖ ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_qPoch_neg_one_div_le hq
  refine ⟨C * ‖(1 - q ^ 3) / (1 - q)‖ * 2, fun r ↦ ?_⟩
  cases r with
  | zero => rw [firstSeedF_zero, norm_zero]; positivity
  | succ n =>
    rw [firstSeedF_succ, norm_mul, norm_mul, norm_mul, norm_pow]
    have hqn : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h1q : ‖1 - q ^ (n + 1)‖ ≤ 2 := by
      have hsub := norm_sub_le (1 : ℂ) (q ^ (n + 1))
      have hpow : ‖q ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      linarith [norm_one (α := ℂ)]
    calc
      ‖(1 - q ^ 3) / (1 - q)‖ * (‖q‖ ^ n *
          ‖TauCeti.qPochhammer (-1) (q ^ 3) n / TauCeti.qPochhammer (-1) q n‖ *
          ‖1 - q ^ (n + 1)‖)
        ≤ ‖(1 - q ^ 3) / (1 - q)‖ * (1 * C * 2) := by gcongr; exact hC n
      _ = C * ‖(1 - q ^ 3) / (1 - q)‖ * 2 := by ring

/-- Single $a = 0$ bilateral Bailey step applied to `theorem_1_5`. -/
theorem untwisted_first_hierarchy_step {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ((1 - q ^ 3) / (1 - q)) *
        ∑ n ∈ Finset.range L,
          q ^ (n ^ 2 + 3 * n) * TauCeti.qPochhammer q q (2 * L) *
            QSeries.A2Bailey.invQPoch q (2 * n + 2) *
            QSeries.A2Bailey.invQPoch q ((L : ℤ) - 1 - n) *
            (TauCeti.qPochhammer (-1) (q ^ 3) n / TauCeti.qPochhammer (-1) q n) *
            (1 - q ^ (n + 1)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 j : ℂ) * q ^ (3 * (j * (j - 1) / 2)) *
          QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j) := by
  by_cases hq0 : q = 0
  · subst hq0
    cases L with
    | zero => simp
    | succ k =>
      have hlhs :
          ((1 - (0 : ℂ) ^ 3) / (1 - 0)) *
              ∑ n ∈ Finset.range (k + 1),
                (0 : ℂ) ^ (n ^ 2 + 3 * n) * TauCeti.qPochhammer (0 : ℂ) 0 (2 * (k + 1)) *
                  QSeries.A2Bailey.invQPoch (0 : ℂ) (2 * n + 2) *
                  QSeries.A2Bailey.invQPoch (0 : ℂ) (((k + 1 : ℕ) : ℤ) - 1 - n) *
                  (TauCeti.qPochhammer (-1) ((0 : ℂ) ^ 3) n /
                    TauCeti.qPochhammer (-1) (0 : ℂ) n) *
                  (1 - (0 : ℂ) ^ (n + 1)) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero,
            TauCeti.qPochhammer_zero, div_one, TauCeti.qPochhammer_zero_right]
          rw [invQPoch_zero_base_of_nonneg (by norm_num),
            invQPoch_zero_base_of_nonneg (by omega)]
          simp
        · intro n _ hn0
          have hpos : n ^ 2 + 3 * n ≠ 0 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · exact absurd rfl hn0
            · positivity
          rw [zero_pow hpos, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
        · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) habs
      have hrhs :
          (∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
            (legendreSym 3 j : ℂ) * (0 : ℂ) ^ (3 * (j * (j - 1) / 2)) *
              QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) + j)) = 1 := by
        rw [Finset.sum_eq_single (1 : ℤ)]
        · have h1 : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
          have hz1 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ))
              (((k + 1 : ℕ) : ℤ) + 1) = 1 := by
            rw [QAnalogue.zBinom_zero_base,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
          rw [h1, hz1]; simp
        · intro j _ hj1
          rcases eq_or_ne j 0 with rfl | hj0
          · simp
          · have hne : 3 * (j * (j - 1) / 2) ≠ 0 := by
              obtain ⟨b, hb⟩ := (Int.even_mul_pred_self j).two_dvd
              have hb0 : b ≠ 0 := by
                intro h; rw [h, mul_zero] at hb
                rcases mul_eq_zero.mp hb with h0 | h1 <;> [exact hj0 h0; exact hj1 (by omega)]
              rw [show j * (j - 1) = 2 * b by linear_combination hb,
                Int.mul_ediv_cancel_left _ (by norm_num)]
              omega
            rw [zero_zpow _ hne, mul_zero, zero_mul]
        · intro habs; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) habs
      rw [hlhs, hrhs]
  · have hpair : ∀ r : ℕ, firstSeedF q r = ∑ j ∈ Finset.Icc (-(r : ℤ)) (r + (0 : ℕ)),
        ((legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2)) *
          QAnalogue.zBinom q (2 * (r : ℤ) + (0 : ℕ)) ((r : ℤ) + j) := fun r ↦ by
      dsimp only [firstSeedF]
      simpa only [Nat.cast_zero, add_zero] using (theorem_1_5 hq r).symm
    have hstep := QCalculus.bilateral_bailey_step_add hq (by decide : 0 ≤ 1) hpair L
    rw [QCalculus.bilateralBaileyBetaStep_apply, Finset.sum_range_succ', firstSeedF_zero,
      mul_zero, add_zero] at hstep
    have hlhs :
        (∑ n ∈ Finset.range L,
          q ^ ((n + 1) ^ 2 + 0 * (n + 1)) * TauCeti.qPochhammer q q (2 * L + 0) *
            QSeries.A2Bailey.invQPoch q ((L : ℤ) - (n + 1 : ℕ)) *
            QSeries.A2Bailey.invQPoch q (2 * (n + 1 : ℕ) + (0 : ℕ)) * firstSeedF q (n + 1)) =
        q * (((1 - q ^ 3) / (1 - q)) *
          ∑ n ∈ Finset.range L,
            q ^ (n ^ 2 + 3 * n) * TauCeti.qPochhammer q q (2 * L) *
              QSeries.A2Bailey.invQPoch q (2 * n + 2) *
              QSeries.A2Bailey.invQPoch q ((L : ℤ) - 1 - n) *
              (TauCeti.qPochhammer (-1) (q ^ 3) n / TauCeti.qPochhammer (-1) q n) *
              (1 - q ^ (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [firstSeedF_succ, add_zero, zero_mul, add_zero, Nat.cast_zero, add_zero,
        show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = (2 * n + 2 : ℤ) by push_cast; ring,
        show (L : ℤ) - ((n + 1 : ℕ) : ℤ) = (L : ℤ) - 1 - n by push_cast; ring]
      have hqpow : q ^ ((n + 1) ^ 2) * q ^ n = q * q ^ (n ^ 2 + 3 * n) := by
        rw [← pow_add, ← pow_succ']; congr 1; ring
      linear_combination
        (TauCeti.qPochhammer q q (2 * L) * QSeries.A2Bailey.invQPoch q (2 * n + 2) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - 1 - n) * ((1 - q ^ 3) / (1 - q)) *
          (TauCeti.qPochhammer (-1) (q ^ 3) n / TauCeti.qPochhammer (-1) q n) *
          (1 - q ^ (n + 1))) * hqpow
    have hrhs :
        (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (0 : ℕ)),
          (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2) *
            q ^ (j ^ 2 - ((0 : ℕ) : ℤ) * j) *
            QAnalogue.zBinom q (2 * (L : ℤ) + (0 : ℕ)) ((L : ℤ) + j)) =
        q * ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
          (legendreSym 3 j : ℂ) * q ^ (3 * (j * (j - 1) / 2)) *
            QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j) := by
      rw [Finset.mul_sum, Nat.cast_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zero_mul, sub_zero, add_zero]
      have hqpow : q ^ ((j - 1) * (j - 2) / 2) * q ^ (j ^ 2) =
          q * q ^ (3 * (j * (j - 1) / 2)) := by
        rw [← zpow_add₀ hq0, first_step_exp, zpow_add_one₀ hq0]; ring
      linear_combination
        ((legendreSym 3 j : ℂ) * QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j)) * hqpow
    rw [hlhs, hrhs] at hstep
    exact mul_left_cancel₀ hq0 hstep

/-- $v$-fold iterated $a = 0$ finite hierarchy derived from `theorem_1_5`. -/
theorem untwisted_first_hierarchy_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ((1 - q ^ 3) / (1 - q)) *
        ∑ n ∈ QCalculus.simplexFinset v L,
          q ^ ((∑ i : Fin v,
              (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
            (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            TauCeti.qPochhammer q q (2 * L) *
            QSeries.A2Bailey.invQPoch q ((L : ℤ) - 1 - ∑ i : Fin v, n i) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 j : ℂ) *
          q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1)) *
          QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j) := by
  cases L with
  | zero =>
    have hlhs :
        (∑ n ∈ QCalculus.simplexFinset v 0,
          q ^ ((∑ i : Fin v,
              (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
            (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            TauCeti.qPochhammer q q (2 * 0) *
            QSeries.A2Bailey.invQPoch q (((0 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rw [QSeries.A2Bailey.invQPoch_of_neg q (n := ((0 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i)
          (by omega), mul_zero]
    rw [hlhs, mul_zero]; simp [ZMod.legendreSym_three_eq_ite]
  | succ K =>
    by_cases hq0 : q = 0
    · subst hq0
      have hzero_mem : (fun _ : Fin v ↦ 0) ∈ QCalculus.simplexFinset v (K + 1) := by
        rw [QCalculus.mem_simplexFinset]; simp
      have hlhs :
          ((1 - (0 : ℂ) ^ 3) / (1 - 0)) *
              ∑ n ∈ QCalculus.simplexFinset v (K + 1),
                (0 : ℂ) ^ ((∑ i : Fin v,
                    (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                      n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
                  (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (0 : ℂ) (n ⟨i.1, by omega⟩)) *
                  QSeries.A2Bailey.invQPoch (0 : ℂ)
                    (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
                  (TauCeti.qPochhammer (-1) ((0 : ℂ) ^ 3)
                      (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                    TauCeti.qPochhammer (-1) (0 : ℂ) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
                  (1 - (0 : ℂ) ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
                  TauCeti.qPochhammer (0 : ℂ) 0 (2 * (K + 1)) *
                  QSeries.A2Bailey.invQPoch (0 : ℂ) (((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i) =
            1 := by
        rw [Finset.sum_eq_single (fun _ : Fin v ↦ 0)]
        · simp only [partialTailSum_const_zero, zero_add, mul_zero, Finset.sum_const_zero,
            add_zero, pow_zero, Nat.cast_zero, QSeries.A2Bailey.invQPoch_zero,
            Finset.prod_const_one, mul_one, TauCeti.qPochhammer_zero, div_one, one_mul, sub_zero,
            TauCeti.qPochhammer_zero_right]
          rw [invQPoch_zero_base_of_nonneg (by norm_num),
            invQPoch_zero_base_of_nonneg (by omega)]
          simp
        · intro n _ hn0
          obtain ⟨i, hi⟩ := exists_partialTailSum_pos_of_ne_zero hn0
          have hsum_pos : 0 < ∑ j : Fin v,
              (QCalculus.partialTailSum n j + 2) * QCalculus.partialTailSum n j := by
            have hle := Finset.single_le_sum (f := fun j : Fin v ↦
                (QCalculus.partialTailSum n j + 2) * QCalculus.partialTailSum n j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            nlinarith
          rw [zero_pow (by omega), zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
        · intro habs; exact absurd hzero_mem habs
      have hrhs :
          (∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
            (legendreSym 3 j : ℂ) *
              (0 : ℂ) ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1)) *
              QAnalogue.zBinom (0 : ℂ) (2 * ((K + 1 : ℕ) : ℤ)) (((K + 1 : ℕ) : ℤ) + j)) =
            1 := by
        rw [Finset.sum_eq_single (1 : ℤ)]
        · have h1 : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
          have hexp : ((2 * (v : ℤ) + 1) * (1 : ℤ) ^ 2 - 3 * 1) / 2 - ((v : ℤ) - 1) = 0 := by
            rw [one_pow, mul_one, mul_one, show 2 * (v : ℤ) + 1 - 3 = 2 * ((v : ℤ) - 1) by ring,
              Int.mul_ediv_cancel_left _ (by norm_num), sub_self]
          have hz1 : QAnalogue.zBinom (0 : ℂ) (2 * ((K + 1 : ℕ) : ℤ))
              (((K + 1 : ℕ) : ℤ) + 1) = 1 := by
            rw [QAnalogue.zBinom_zero_base,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
          rw [h1, hexp, hz1, zpow_zero]; norm_num
        · intro j _ hj1
          rcases eq_or_ne j 0 with rfl | hj0
          · simp
          · rw [zero_zpow _ (first_exp_pos_of_ne_zero_ne_one hv hj0 hj1).ne', mul_zero, zero_mul]
        · intro habs; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) habs
      rw [hlhs, hrhs]
    · have hpair : ∀ r : ℕ, firstSeedF q r = ∑ j ∈ Finset.Icc (-(r : ℤ)) (r + (0 : ℕ)),
          ((legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2)) *
            QAnalogue.zBinom q (2 * (r : ℤ) + (0 : ℕ)) ((r : ℤ) + j) := fun r ↦ by
        dsimp only [firstSeedF]
        simpa only [Nat.cast_zero, add_zero] using (theorem_1_5 hq r).symm
      have hiter := QCalculus.bilateral_bailey_iter_add hq (by decide : 0 ≤ 1) hpair hv (K + 1)
      rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
      have hfilter :
          (∑ m ∈ QCalculus.simplexFinset v (K + 1),
            QCalculus.bilateralBaileyIterTerm q 0 (firstSeedF q) hv (K + 1) m) =
          ∑ m ∈ (QCalculus.simplexFinset v (K + 1)).filter
              (fun m : Fin v → ℕ ↦ m ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ ≠ 0),
            QCalculus.bilateralBaileyIterTerm q 0 (firstSeedF q) hv (K + 1) m := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnf ↦ ?_
        simp only [Finset.mem_filter, hm, true_and, not_not] at hnf
        rw [QCalculus.bilateralBaileyIterTerm_apply, hnf, firstSeedF_zero, mul_zero]
      have hshrink :
          (∑ n ∈ QCalculus.simplexFinset v (K + 1),
            q ^ ((∑ i : Fin v,
                (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                  n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
              (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
              QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
              (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              TauCeti.qPochhammer q q (2 * (K + 1)) *
              QSeries.A2Bailey.invQPoch q (((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i)) =
          ∑ n ∈ QCalculus.simplexFinset v K,
            q ^ ((∑ i : Fin v,
                (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                  n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
              (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
              QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
              (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              TauCeti.qPochhammer q q (2 * (K + 1)) *
              QSeries.A2Bailey.invQPoch q (((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i) := by
        symm
        refine Finset.sum_subset (fun n hn ↦ by
          rw [QCalculus.mem_simplexFinset] at hn ⊢; omega) fun n hn hnk ↦ ?_
        rw [QCalculus.mem_simplexFinset] at hn hnk
        rw [QSeries.A2Bailey.invQPoch_of_neg q
          (n := ((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i) (by omega), mul_zero]
      have hbij :
          (∑ m ∈ (QCalculus.simplexFinset v (K + 1)).filter
              (fun m : Fin v → ℕ ↦ m ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ ≠ 0),
            QCalculus.bilateralBaileyIterTerm q 0 (firstSeedF q) hv (K + 1) m) =
          q ^ v * (((1 - q ^ 3) / (1 - q)) *
            ∑ n ∈ QCalculus.simplexFinset v K,
              q ^ ((∑ i : Fin v,
                  (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                    n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
                (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
                QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
                (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                  TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
                (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
                TauCeti.qPochhammer q q (2 * (K + 1)) *
                QSeries.A2Bailey.invQPoch q (((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        symm
        refine Finset.sum_nbij' (shiftLast (v := v)) (unshiftLast (v := v)) ?_ ?_ ?_ ?_ ?_
        · intro n hn
          rw [QCalculus.mem_simplexFinset] at hn
          rw [Finset.mem_filter, QCalculus.mem_simplexFinset, sum_shiftLast hv n,
            shiftLast_last hv n]
          exact ⟨by omega, Nat.succ_ne_zero _⟩
        · intro m hm
          rw [Finset.mem_filter, QCalculus.mem_simplexFinset] at hm
          rw [QCalculus.mem_simplexFinset]
          have hsum_un := sum_shiftLast hv (unshiftLast m)
          rw [eq_shiftLast_of_last_ne_zero hv hm.2] at hsum_un
          omega
        · intro n _
          ext i
          simp only [shiftLast, unshiftLast]
          split_ifs <;> omega
        · intro m hm
          rw [Finset.mem_filter] at hm
          exact eq_shiftLast_of_last_ne_zero hv hm.2
        · intro n _
          rw [QCalculus.bilateralBaileyIterTerm_apply, shiftLast_last hv n,
            sum_shiftLast hv n, firstSeedF_succ, Nat.cast_zero, add_zero]
          have hqpow :
              q ^ (∑ i : Fin v, (QCalculus.partialTailSum (shiftLast n) i ^ 2 +
                  0 * QCalculus.partialTailSum (shiftLast n) i)) *
                q ^ n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
              q ^ v * q ^ ((∑ i : Fin v,
                  (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                    n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
            simp_rw [zero_mul, add_zero]
            rw [sum_sq_partialTailSum_shiftLast hv n, ← pow_add, ← pow_add]
            congr 1; omega
          have hprod :
              (∏ i : Fin (v - 1),
                  QSeries.A2Bailey.invQPoch q (shiftLast n ⟨i.1, by omega⟩)) =
                ∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [shiftLast_of_lt hv n i]
          rw [hprod, show (2 : ℤ) * ((n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 : ℕ) : ℤ) + 0 =
              2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2 by push_cast; ring,
            show ((K + 1 : ℕ) : ℤ) - ((∑ i : Fin v, n i + 1 : ℕ) : ℤ) =
              ((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i by push_cast; ring,
            show 1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 by omega]
          linear_combination
            (TauCeti.qPochhammer q q (2 * (K + 1)) *
              QSeries.A2Bailey.invQPoch q (((K + 1 : ℕ) : ℤ) - 1 - ∑ i : Fin v, n i) *
              (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
              QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
              ((1 - q ^ 3) / (1 - q)) *
              (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              (1 - q ^ (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1))) * hqpow.symm
      have hrhs :
          (∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) + (0 : ℕ)),
            (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2) *
              q ^ ((v : ℤ) * (j ^ 2 - ((0 : ℕ) : ℤ) * j)) *
              QAnalogue.zBinom q (2 * ((K + 1 : ℕ) : ℤ) + (0 : ℕ)) (((K + 1 : ℕ) : ℤ) + j)) =
          q ^ v * ∑ j ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
            (legendreSym 3 j : ℂ) *
              q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1)) *
              QAnalogue.zBinom q (2 * ((K + 1 : ℕ) : ℤ)) (((K + 1 : ℕ) : ℤ) + j) := by
        rw [Finset.mul_sum, Nat.cast_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zero_mul, sub_zero, add_zero]
        have hqpow : q ^ ((j - 1) * (j - 2) / 2) * q ^ ((v : ℤ) * j ^ 2) =
            q ^ v * q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1)) := by
          rw [← zpow_add₀ hq0, first_iter_exp, zpow_add₀ hq0, zpow_natCast]
        linear_combination
          ((legendreSym 3 j : ℂ) *
            QAnalogue.zBinom q (2 * ((K + 1 : ℕ) : ℤ)) (((K + 1 : ℕ) : ℤ) + j)) * hqpow
      rw [hfilter, hbij, hrhs] at hiter
      rw [hshrink]
      exact mul_left_cancel₀ (pow_ne_zero v hq0) hiter

/-- $L \to \infty$ infinite series and five-factor product evaluation for the first untwisted
hierarchy. -/
theorem untwisted_first_hierarchy_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        q ^ ((∑ i : Fin v,
            (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      ((1 - q) / (1 - q ^ 3)) *
        ((∑' j : ℤ,
            (legendreSym 3 j : ℂ) *
              q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)) /
          TauCeti.qPochhammerInf q q) ∧
      (∑' n : Fin v → ℕ,
        q ^ ((∑ i : Fin v,
            (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      (TauCeti.qPochhammerInf (q ^ (6 * v + 3)) (q ^ (6 * v + 3)) *
          TauCeti.qPochhammerInf (q ^ (3 * v)) (q ^ (6 * v + 3)) *
          TauCeti.qPochhammerInf (q ^ (3 * v + 3)) (q ^ (6 * v + 3)) *
          TauCeti.qPochhammerInf (q ^ (12 * v + 3)) (q ^ (12 * v + 6)) *
          TauCeti.qPochhammerInf (q ^ (12 * v + 9)) (q ^ (12 * v + 6))) /
        TauCeti.qPochhammerInf (q ^ 2) q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs :
        (∑' n : Fin v → ℕ,
          (0 : ℂ) ^ ((∑ i : Fin v,
              (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (0 : ℂ) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (0 : ℂ)
              (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
            (TauCeti.qPochhammer (-1) ((0 : ℂ) ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) (0 : ℂ) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 - (0 : ℂ) ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) = 1 := by
      simp_rw [mul_assoc]
      exact tsum_zero_base_single_zero (by simp [partialTailSum_const_zero])
        (by
          simp only [Nat.cast_zero, mul_zero, zero_add, QSeries.A2Bailey.invQPoch_zero,
            Finset.prod_const_one, one_mul, TauCeti.qPochhammer_zero, div_one, add_zero, pow_one,
            sub_zero, mul_one]
          exact invQPoch_zero_base_of_nonneg (by norm_num))
        fun n ⟨i, hi⟩ ↦ by
          have hle := Finset.single_le_sum (f := fun j : Fin v ↦
              (QCalculus.partialTailSum n j + 2) * QCalculus.partialTailSum n j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          nlinarith
    have hj :
        (∑' j : ℤ,
          (legendreSym 3 j : ℂ) *
            (0 : ℂ) ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)) = 1 := by
      rw [tsum_eq_single (1 : ℤ)]
      · have h1 : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have hexp : ((2 * (v : ℤ) + 1) * (1 : ℤ) ^ 2 - 3 * 1) / 2 + 1 - v = 0 := by
          rw [one_pow, mul_one, mul_one, show 2 * (v : ℤ) + 1 - 3 = 2 * ((v : ℤ) - 1) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num)]; omega
        rw [h1, hexp, zpow_zero, mul_one]
      · intro j hj1
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · rw [show ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v =
              ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1) by omega,
            zero_zpow _ (first_exp_pos_of_ne_zero_ne_one hv hj0 hj1).ne', mul_zero]
    rw [hlhs, hj]
    refine ⟨by simp, ?_⟩
    simp [zero_pow (show 6 * v + 3 ≠ 0 by omega), zero_pow (show 3 * v ≠ 0 by omega),
      zero_pow (show 3 * v + 3 ≠ 0 by omega), zero_pow (show 12 * v + 3 ≠ 0 by omega),
      zero_pow (show 12 * v + 6 ≠ 0 by omega), zero_pow (show 12 * v + 9 ≠ 0 by omega),
      zero_pow two_ne_zero]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have h1q : 1 - q ≠ 0 := by simpa using hq_ne 0
    have h1q3 : 1 - q ^ 3 ≠ 0 := by simpa using hq_ne 2
    let β : ℤ → ℂ := fun j ↦ (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2)
    have hpair : ∀ L : ℕ, firstSeedF q L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (0 : ℕ)),
        β j * QAnalogue.zBinom q (2 * (L : ℤ) + (0 : ℕ)) ((L : ℤ) + j) := fun L ↦ by
      dsimp only [firstSeedF]
      simpa only [Nat.cast_zero, add_zero] using (theorem_1_5 hq_ne L).symm
    have hβ : ∃ B : ℝ, ∀ j : ℤ, ‖β j‖ ≤ B :=
      ⟨1, fun j ↦ by
        simpa [β] using norm_legendre_mul_zpow_le hq 0 nonneg_pred_mul_sub_two_div_two j⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_add_of_bounded hq (by decide : 0 ≤ 1) hv
      hpair (exists_norm_firstSeedF_le hq) hβ
    have hlhs_inj :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm q 0 (firstSeedF q) hv n) =
        q ^ v * ((1 - q ^ 3) / (1 - q)) *
          ∑' n : Fin v → ℕ,
            q ^ ((∑ i : Fin v,
                (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                  n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
              (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
              QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
              (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
              (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      have hsupp : ∀ m : Fin v → ℕ, m ∉ Set.range (shiftLast (v := v)) →
          QCalculus.bilateralBaileyIterInfTerm q 0 (firstSeedF q) hv m = 0 := by
        intro m hm
        have hm0 : m ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ = 0 := by
          by_contra hne; exact hm ⟨unshiftLast m, eq_shiftLast_of_last_ne_zero hv hne⟩
        rw [QCalculus.bilateralBaileyIterInfTerm_apply, hm0, firstSeedF_zero, mul_zero]
      rw [← Function.Injective.tsum_eq (shiftLast_injective)
          (Function.support_subset_iff'.mpr hsupp),
        ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply, shiftLast_last hv n, firstSeedF_succ,
        Nat.cast_zero, add_zero]
      have hqpow :
          q ^ (∑ i : Fin v, (QCalculus.partialTailSum (shiftLast n) i ^ 2 +
              0 * QCalculus.partialTailSum (shiftLast n) i)) *
            q ^ n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
          q ^ v * q ^ ((∑ i : Fin v,
              (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
        simp_rw [zero_mul, add_zero]
        rw [sum_sq_partialTailSum_shiftLast hv n, ← pow_add, ← pow_add]
        congr 1; omega
      have hprod :
          (∏ i : Fin (v - 1),
              QSeries.A2Bailey.invQPoch q (shiftLast n ⟨i.1, by omega⟩)) =
            ∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [shiftLast_of_lt hv n i]
      rw [hprod, show (2 : ℤ) * ((n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 : ℕ) : ℤ) =
          2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2 by push_cast; ring,
        show 1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ =
          n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 by omega]
      linear_combination
        ((∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
          ((1 - q ^ 3) / (1 - q)) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 - q ^ (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1))) * hqpow
    have hrhs_pow :
        (∑' j : ℤ, β j * q ^ ((v : ℤ) * (j ^ 2 - ((0 : ℕ) : ℤ) * j))) =
        q ^ v * ∑' j : ℤ, (legendreSym 3 j : ℂ) *
          q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp only [β]
      rw [Nat.cast_zero, zero_mul, sub_zero, mul_assoc, ← zpow_add₀ hq0, first_iter_exp,
        show ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1) =
          ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v by omega,
        zpow_add₀ hq0, zpow_natCast]
      ring
    rw [hlhs_inj, hrhs_pow] at htsum
    have hfac_ne : q ^ v * ((1 - q ^ 3) / (1 - q)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero v hq0) (div_ne_zero h1q3 h1q)
    have hfirst :
        (∑' n : Fin v → ℕ,
          q ^ ((∑ i : Fin v,
              (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
            (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
        ((1 - q) / (1 - q ^ 3)) *
          ((∑' j : ℤ,
              (legendreSym 3 j : ℂ) *
                q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)) /
            TauCeti.qPochhammerInf q q) := by
      have hmul := congrArg (· * (q ^ v * ((1 - q ^ 3) / (1 - q)))⁻¹) htsum
      have hcancel_l : q ^ v * ((1 - q ^ 3) / (1 - q)) *
          (q ^ v * ((1 - q ^ 3) / (1 - q)))⁻¹ = 1 := mul_inv_cancel₀ hfac_ne
      calc
        _ = (q ^ v * ((1 - q ^ 3) / (1 - q)) *
            ∑' n : Fin v → ℕ,
              q ^ ((∑ i : Fin v,
                  (QCalculus.partialTailSum n i + 2) * QCalculus.partialTailSum n i) +
                    n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
                (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
                QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 2) *
                (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
                  TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
                (1 - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) *
              (q ^ v * ((1 - q ^ 3) / (1 - q)))⁻¹ := by
          rw [mul_right_comm, hcancel_l, one_mul]
        _ = (TauCeti.qPochhammerInf q q)⁻¹ *
              (q ^ v * ∑' j : ℤ, (legendreSym 3 j : ℂ) *
                q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)) *
              (q ^ v * ((1 - q ^ 3) / (1 - q)))⁻¹ := hmul
        _ = ((1 - q) / (1 - q ^ 3)) *
              ((∑' j : ℤ, (legendreSym 3 j : ℂ) *
                  q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)) /
                TauCeti.qPochhammerInf q q) := by
          field_simp [hq0, h1q, h1q3]
    refine ⟨hfirst, ?_⟩
    rw [hfirst]
    let f : ℤ → ℂ := fun j ↦ q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v)
    have hf_sum : Summable f := by
      have hα_sum := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq (by decide : 0 ≤ 1) hv
        (α := fun j ↦ q ^ ((j - 1) * (j - 2) / 2))
        ⟨1, fun j ↦ norm_zpow_le_one hq (nonneg_pred_mul_sub_two_div_two j)⟩
      refine (hα_sum.of_norm.mul_left (q ^ (v : ℤ))⁻¹).congr fun j ↦ ?_
      dsimp only [f]
      rw [Nat.cast_zero, zero_mul, add_zero, ← zpow_add₀ hq0, first_iter_exp,
        show ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 - ((v : ℤ) - 1) =
          ((2 * (v : ℤ) + 1) * j ^ 2 - 3 * j) / 2 + 1 - v by omega,
        zpow_add₀ hq0, inv_mul_cancel_left₀ (zpow_ne_zero _ hq0)]
    have hq_prod := tsum_legendreSym_quintuple hq0 hq hv (3 * v) 0 hf_sum
      (fun k ↦ by
        dsimp only [f]; rw [sub_zero, first_quintuple_exp_one v k]; push_cast; rfl)
      (fun k ↦ by
        dsimp only [f]
        rw [sub_zero, show -3 * (-k - 1) - 1 = 3 * k + 2 by omega, first_quintuple_exp_two v k]
        push_cast; rfl)
    simp only [add_zero] at hq_prod
    have hfive := QCalculus.quintupleProduct_eq_prod_five (-q ^ (3 * v)) (q ^ (6 * v + 3))
    have hneg_x : -(-q ^ (3 * v)) = q ^ (3 * v) := neg_neg _
    have hdiv1 : -(q ^ (6 * v + 3)) / (-q ^ (3 * v)) = q ^ (3 * v + 3) := by
      have hpow : q ^ (6 * v + 3) = q ^ (3 * v + 3) * q ^ (3 * v) := by
        rw [← pow_add]; congr 1; omega
      rw [neg_div_neg_eq, hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hq0)]
    have hdiv2 : q ^ (6 * v + 3) / (-q ^ (3 * v)) ^ 2 = q ^ 3 := by
      have hpow : q ^ (6 * v + 3) = q ^ 3 * q ^ (6 * v) := by rw [← pow_add]; congr 1; omega
      have hsq : (-q ^ (3 * v)) ^ 2 = q ^ (6 * v) := by
        rw [neg_sq, ← pow_mul, show 3 * v * 2 = 6 * v by ring]
      rw [hsq, hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hq0)]
    have hmul2 : (-q ^ (3 * v)) ^ 2 * q ^ (6 * v + 3) = q ^ (12 * v + 3) := by
      have hsq : (-q ^ (3 * v)) ^ 2 = q ^ (6 * v) := by
        rw [neg_sq, ← pow_mul, show 3 * v * 2 = 6 * v by ring]
      rw [hsq, ← pow_add]; congr 1; omega
    have hQ2 : (q ^ (6 * v + 3)) ^ 2 = q ^ (12 * v + 6) := by
      rw [← pow_mul, show (6 * v + 3) * 2 = 12 * v + 6 by ring]
    rw [hneg_x, hdiv1, hdiv2, hmul2, hQ2] at hfive
    have hq12 : ‖q ^ (12 * v + 6)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hshift1 := TauCeti.qPochhammerInf_eq_mul_shift hq12 (q ^ 3)
    rw [← pow_add, show 3 + (12 * v + 6) = 12 * v + 9 by ring] at hshift1
    have hshift2 := TauCeti.qPochhammerInf_eq_mul_shift hq q
    rw [← pow_two] at hshift2
    have hq2_inf_ne : TauCeti.qPochhammerInf (q ^ 2) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
    rw [hq_prod, hfive, hshift1, hshift2]
    field_simp [h1q, h1q3, hq2_inf_ne]

end FirstHierarchy

/-! ### Second untwisted hierarchy (, Theorem 2.2) and McLaughlin--Sills hierarchy -/

section SecondAndMcLaughlinSills

private noncomputable def secondSeedF (q : ℂ) (L : ℕ) : ℂ :=
  q ^ L * (TauCeti.qPochhammer (-1) (q ^ 3) L / TauCeti.qPochhammer (-1) q L) *
    (1 + q - q ^ (L + 1))

private lemma exists_norm_secondSeedF_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, ∀ r : ℕ, ‖secondSeedF q r‖ ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_qPoch_neg_one_div_le hq
  refine ⟨C * 3, fun r ↦ ?_⟩
  dsimp only [secondSeedF]
  rw [norm_mul, norm_mul, norm_pow]
  have hqr : ‖q‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1q : ‖1 + q - q ^ (r + 1)‖ ≤ 3 := by
    have h1 := norm_sub_le (1 + q) (q ^ (r + 1))
    have h2 := norm_add_le (1 : ℂ) q
    have hpow : ‖q ^ (r + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    linarith [norm_one (α := ℂ), hq.le]
  calc
    ‖q‖ ^ r * ‖TauCeti.qPochhammer (-1) (q ^ 3) r / TauCeti.qPochhammer (-1) q r‖ *
        ‖1 + q - q ^ (r + 1)‖
      ≤ 1 * C * 3 := by gcongr; exact hC r
    _ = C * 3 := by ring

/-- $v$-fold iterated $a = 1$ finite hierarchy derived from `theorem_1_7`. -/
theorem untwisted_second_hierarchy_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ∑ n ∈ QCalculus.simplexFinset v L,
        q ^ ((∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          TauCeti.qPochhammer q q (2 * L + 1) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 + q - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        (legendreSym 3 j : ℂ) *
          q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j) / 2 + 1) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j) := by
  let β : ℤ → ℂ := fun j ↦ (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2)
  have hpair : ∀ r : ℕ, secondSeedF q r = ∑ j ∈ Finset.Icc (-(r : ℤ)) (r + (1 : ℕ)),
      β j * QAnalogue.zBinom q (2 * (r : ℤ) + (1 : ℕ)) ((r : ℤ) + j) := fun r ↦ by
    dsimp only [secondSeedF]
    rw [← theorem_1_7 hq r]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [β]; rw [Nat.cast_one]; ring
  have hiter := QCalculus.bilateral_bailey_iter_add hq (by decide : 1 ≤ 1) hpair hv L
  rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
  have hlhs :
      (∑ n ∈ QCalculus.simplexFinset v L,
        QCalculus.bilateralBaileyIterTerm q 1 (secondSeedF q) hv L n) =
      ∑ n ∈ QCalculus.simplexFinset v L,
        q ^ ((∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          TauCeti.qPochhammer q q (2 * L + 1) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 + q - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [QCalculus.bilateralBaileyIterTerm_apply]
    dsimp only [secondSeedF]
    have hexp :
        (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
          ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, Nat.cast_one,
      pow_add q (∑ i : Fin v,
          QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1))
        (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩),
      show n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 =
        1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ by omega]
    ring
  have hrhs :
      (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (1 : ℕ)),
        β j * q ^ ((v : ℤ) * (j ^ 2 - ((1 : ℕ) : ℤ) * j)) *
          QAnalogue.zBinom q (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) + j)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        (legendreSym 3 j : ℂ) *
          q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j) / 2 + 1) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [β]
    have hb : 0 ≤ (v : ℤ) * (j ^ 2 - j) := by
      have hmul : 0 ≤ j ^ 2 - j := by
        rw [show j ^ 2 - j = j * (j - 1) by ring]
        rcases le_or_gt j 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg h.le (by omega)
      exact mul_nonneg (Nat.cast_nonneg v) hmul
    rw [Nat.cast_one, one_mul, mul_assoc ((legendreSym 3 j : ℂ)),
      zpow_nonneg_add (nonneg_pred_mul_sub_two_div_two j) hb, second_iter_exp]
  rw [hlhs, hrhs] at hiter
  exact hiter

/-- $L \to \infty$ infinite series and quintuple-product evaluation for the second untwisted
hierarchy. -/
theorem untwisted_second_hierarchy_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        q ^ ((∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
          (1 + q - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct (-q ^ (2 * v)) (q ^ (6 * v + 3)) /
        TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs :
        (∑' n : Fin v → ℕ,
          (0 : ℂ) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (0 : ℂ) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (0 : ℂ)
              (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer (-1) ((0 : ℂ) ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) (0 : ℂ) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 + 0 - (0 : ℂ) ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) = 1 := by
      simp_rw [mul_assoc]
      exact tsum_zero_base_single_zero (by simp [partialTailSum_const_zero])
        (by
          simp only [Nat.cast_zero, mul_zero, zero_add,
            QSeries.A2Bailey.invQPoch_zero, Finset.prod_const_one, one_mul,
            TauCeti.qPochhammer_zero, div_one, add_zero, pow_one, sub_zero, mul_one]
          exact invQPoch_zero_base_of_nonneg (by norm_num))
        fun n ⟨i, hi⟩ ↦ by
          have hle := Finset.single_le_sum (f := fun j : Fin v ↦
              QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          nlinarith
    rw [hlhs]
    simp [zero_pow (show 2 * v ≠ 0 by omega), zero_pow (show 6 * v + 3 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    let β : ℤ → ℂ := fun j ↦ (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2)
    have hpair : ∀ L : ℕ, secondSeedF q L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (1 : ℕ)),
        β j * QAnalogue.zBinom q (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) + j) := fun L ↦ by
      dsimp only [secondSeedF]
      rw [← theorem_1_7 hq_ne L]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [β]; rw [Nat.cast_one]; ring
    have hβ : ∃ B : ℝ, ∀ j : ℤ, ‖β j‖ ≤ B :=
      ⟨1, fun j ↦ by
        simpa [β] using norm_legendre_mul_zpow_le hq 0 nonneg_pred_mul_sub_two_div_two j⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_add_of_bounded hq (by decide : 1 ≤ 1) hv
      hpair (exists_norm_secondSeedF_le hq) hβ
    have hlhs_eq :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm q 1 (secondSeedF q) hv n) =
        ∑' n : Fin v → ℕ,
          q ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) *
            (1 + q - q ^ (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      dsimp only [secondSeedF]
      have hexp :
          (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
            ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, Nat.cast_one,
        pow_add q (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1))
          (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩),
        show n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1 =
          1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ by omega]
      ring
    let f : ℤ → ℂ := fun j ↦
      q ^ (((2 * (v : ℤ) + 1) * j ^ 2 - (2 * (v : ℤ) + 3) * j) / 2 + 1)
    have hf_sum : Summable f := by
      have hα_sum := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq (by decide : 1 ≤ 1) hv
        (α := fun k ↦ q ^ (((-k) - 1) * ((-k) - 2) / 2))
        ⟨1, fun k ↦ norm_zpow_le_one hq (nonneg_pred_mul_sub_two_div_two (-k))⟩
      have hneg := (Equiv.neg ℤ).summable_iff.mpr hα_sum.of_norm
      refine hneg.congr fun j ↦ ?_
      simp only [Function.comp_apply, Equiv.neg_apply, f]
      rw [neg_neg, Nat.cast_one, neg_sq, one_mul, ← sub_eq_add_neg,
        ← zpow_add₀ hq0, second_iter_exp]
    have hrhs_eq :
        (∑' j : ℤ, β j * q ^ ((v : ℤ) * (j ^ 2 - ((1 : ℕ) : ℤ) * j))) =
        ∑' j : ℤ, (legendreSym 3 (j + 0) : ℂ) * f j := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [β, f]
      rw [add_zero, Nat.cast_one, one_mul, mul_assoc, ← zpow_add₀ hq0, second_iter_exp]
    have hq_prod := tsum_legendreSym_quintuple hq0 hq hv (2 * v) 0 hf_sum
      (fun k ↦ by
        dsimp only [f]; rw [sub_zero, second_quintuple_exp_one v k]; push_cast; rfl)
      (fun k ↦ by
        dsimp only [f]
        rw [sub_zero, show -3 * (-k - 1) - 1 = 3 * k + 2 by omega, second_quintuple_exp_two v k]
        push_cast; rfl)
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_comm, ← div_eq_mul_inv] at htsum
    exact htsum

/-- $v$-fold McLaughlin--Sills hierarchy derived from `mclaughlin_sills_seed`. -/
theorem mclaughlin_sills_hierarchy {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        q ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct (-q ^ (v + 1)) (q ^ (6 * v + 3)) /
        TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs :
        (∑' n : Fin v → ℕ,
          (0 : ℂ) ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (0 : ℂ) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (0 : ℂ) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (TauCeti.qPochhammer (-1) ((0 : ℂ) ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) (0 : ℂ) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) = 1 := by
      simp_rw [mul_assoc]
      exact tsum_zero_base_single_zero (by simp [partialTailSum_const_zero]) (by simp)
        fun n ⟨i, hi⟩ ↦ by
          have hle := Finset.single_le_sum (f := fun j : Fin v ↦ QCalculus.partialTailSum n j ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          nlinarith
    rw [hlhs]
    simp [zero_pow (show v + 1 ≠ 0 by omega), zero_pow (show 6 * v + 3 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    let α : ℤ → ℂ := fun j ↦ (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j + 1) / 2)
    let F : ℕ → ℂ := fun r ↦ TauCeti.qPochhammer (-1) (q ^ 3) r / TauCeti.qPochhammer (-1) q r
    have hpair : QCalculus.IsBilateralBaileyPair q 0 α F := by
      rw [QCalculus.isBilateralBaileyPair_iff]
      intro L
      simpa only [Nat.cast_zero, sub_zero, add_zero] using (mclaughlin_sills_seed hq_ne L).symm
    have hα_bd : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B :=
      ⟨1, fun j ↦ norm_legendre_mul_zpow_le hq 1 nonneg_mul_succ_div_two j⟩
    obtain ⟨C, _, hC⟩ := exists_norm_qPoch_neg_one_div_le hq
    have htsum := QCalculus.tsum_bilateral_bailey_iter_of_bounded hq (by decide : 0 ≤ 1) hv
      hpair ⟨C, hC⟩ hα_bd
    have hlhs_eq :
        (∑' n : Fin v → ℕ, QCalculus.bilateralBaileyIterInfTerm q 0 F hv n) =
        ∑' n : Fin v → ℕ,
          q ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch q (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (TauCeti.qPochhammer (-1) (q ^ 3) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (-1) q (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      simp [F]
    let f : ℤ → ℂ := fun j ↦ q ^ (((2 * (v : ℤ) + 1) * j ^ 2 + j) / 2)
    have hf_sum : Summable f := by
      have hα_sum := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq (by decide : 0 ≤ 1) hv
        (α := fun j ↦ q ^ (j * (j + 1) / 2))
        ⟨1, fun j ↦ norm_zpow_le_one hq (nonneg_mul_succ_div_two j)⟩
      refine hα_sum.of_norm.congr fun j ↦ ?_
      dsimp only [f]
      rw [Nat.cast_zero, zero_mul, add_zero, ← zpow_add₀ hq0, ms_iter_exp]
    have hrhs_eq :
        (∑' j : ℤ, α j * q ^ ((v : ℤ) * (j ^ 2 + ((0 : ℕ) : ℤ) * j))) =
        ∑' j : ℤ, (legendreSym 3 (j + 1) : ℂ) * f j := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [α, f]
      rw [Nat.cast_zero, zero_mul, add_zero, mul_assoc, ← zpow_add₀ hq0, ms_iter_exp]
    have hq_prod := tsum_legendreSym_quintuple hq0 hq hv (v + 1) 1 hf_sum
      (fun k ↦ by
        dsimp only [f]; rw [show 3 * k + 1 - 1 = 3 * k by omega, ms_quintuple_exp_zero v k]
        push_cast; rfl)
      (fun k ↦ by
        dsimp only [f]
        rw [show -3 * (-k - 1) - 1 - 1 = 3 * k + 1 by omega, ms_quintuple_exp_one v k]
        push_cast; rfl)
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_comm, ← div_eq_mul_inv] at htsum
    exact htsum

/-- At $v = 1$, the two infinite-product right-hand sides in `untwisted_second_hierarchy_series`
and `mclaughlin_sills_hierarchy` are identical, and hence the two $v = 1$ series coincide. -/
theorem untwisted_coincidence_v_one {q : ℂ} (hq : ‖q‖ < 1) :
    QCalculus.quintupleProduct (-q ^ (2 * 1)) (q ^ (6 * 1 + 3)) /
        TauCeti.qPochhammerInf q q =
      QCalculus.quintupleProduct (-q ^ (1 + 1)) (q ^ (6 * 1 + 3)) /
        TauCeti.qPochhammerInf q q ∧
    (∑' n : Fin 1 → ℕ,
        q ^ ((∑ i : Fin 1,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩) *
          (∏ i : Fin (1 - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q
            (2 * n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (-1) (q ^ 3)
              (n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q
              (n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩)) *
          (1 + q - q ^ (1 + n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩))) =
      (∑' n : Fin 1 → ℕ,
        q ^ (∑ i : Fin 1, QCalculus.partialTailSum n i ^ 2) *
          (∏ i : Fin (1 - 1), QSeries.A2Bailey.invQPoch q (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch q
            (2 * n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩) *
          (TauCeti.qPochhammer (-1) (q ^ 3)
              (n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩) /
            TauCeti.qPochhammer (-1) q
              (n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩))) := by
  have hprod :
      QCalculus.quintupleProduct (-q ^ (2 * 1)) (q ^ (6 * 1 + 3)) /
          TauCeti.qPochhammerInf q q =
        QCalculus.quintupleProduct (-q ^ (1 + 1)) (q ^ (6 * 1 + 3)) /
          TauCeti.qPochhammerInf q q := by
    norm_num
  refine ⟨hprod, ?_⟩
  rw [untwisted_second_hierarchy_series hq Nat.zero_lt_one,
    mclaughlin_sills_hierarchy hq Nat.zero_lt_one, hprod]

end SecondAndMcLaughlinSills

end Papers.arxiv_2302_06017
