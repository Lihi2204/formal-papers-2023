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
# Section 2: Squared-Base ($\tilde{q} = q^2$) $q$-Hypergeometric Hierarchies

Formalization of the four squared-base ($\tilde{q} = q^2$) $q$-hypergeometric hierarchies from
Section 2 of Alexander Berkovich, *"On the $q$-binomial identities involving the Legendre symbol
modulo 3"* (`arXiv:2302.06017`), proved over $\mathbb{C}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2302_06017.squared_hierarchy_one_finite`,
  `Papers.arxiv_2302_06017.squared_hierarchy_one_series`,
  `Papers.arxiv_2302_06017.mclaughlin_sills_ms2_v_one`: $v$-fold iterated $a = 1$ hierarchy
  from `theorem_1_8`, its $L \to \infty$ quintuple-product limit, and the $v = 1$
  McLaughlin--Sills specialization.
* `Papers.arxiv_2302_06017.squared_hierarchy_two_finite`,
  `Papers.arxiv_2302_06017.squared_hierarchy_two_series`,
  `Papers.arxiv_2302_06017.ramanujan_andrews_berndt_v_one`: $v$-fold iterated $a = 0$ hierarchy
  from `theorem_1_9`, its $L \to \infty$ quintuple-product limit, and the $v = 1$
  Ramanujan--Andrews--Berndt specialization.
* `Papers.arxiv_2302_06017.squared_hierarchy_three_finite`,
  `Papers.arxiv_2302_06017.squared_hierarchy_three_series`,
  `Papers.arxiv_2302_06017.slater_124_v_one`: $v$-fold iterated $a = 1$ hierarchy from
  `theorem_1_10`, its $L \to \infty$ quintuple-product limit, and the $v = 1$ Slater (124)
  specialization.
* `Papers.arxiv_2302_06017.squared_hierarchy_four_finite`,
  `Papers.arxiv_2302_06017.squared_hierarchy_four_series`,
  `Papers.arxiv_2302_06017.slater_125_v_one`: $v$-fold iterated $a = 1$ hierarchy from
  `theorem_1_11`, its $L \to \infty$ quintuple-product limit, and the $v = 1$ Slater (125)
  specialization.

## Source correspondence

* `main.tex` lines 331--345: `squared_hierarchy_one_finite`, `squared_hierarchy_one_series`,
  `mclaughlin_sills_ms2_v_one`.
* `main.tex` lines 365--385: `squared_hierarchy_two_finite`, `squared_hierarchy_two_series`,
  `ramanujan_andrews_berndt_v_one`.
* `main.tex` lines 421--439: `squared_hierarchy_three_finite`, `squared_hierarchy_three_series`,
  `slater_124_v_one`.
* `main.tex` lines 462--480: `squared_hierarchy_four_finite`, `squared_hierarchy_four_series`,
  `slater_125_v_one`.

## Formalization Notes

In `main.tex` line 425, `q^{2v+1)^{j^2}+2vj}` has a typographical brace typo for
$q^{(2v+1)j^2 + 2vj}$.
-/

public section

namespace Papers.arxiv_2302_06017

/-! ### Nonvanishing, disk bounds, and quintuple-product helpers -/

section Helpers

private lemma one_sub_sq_pow_succ_ne_zero {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (m : ℕ) : 1 - (q ^ 2) ^ (m + 1) ≠ 0 := by
  simpa [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring] using hq (2 * m + 1)

private lemma one_sub_odd_pow_ne_zero {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (m : ℕ) : 1 - q ^ (2 * m + 1) ≠ 0 :=
  hq (2 * m)

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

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

private lemma exists_norm_qPoch_cube_div_odd_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ r : ℕ,
        ‖TauCeti.qPochhammer (q ^ 3) (q ^ 6) r / TauCeti.qPochhammer q (q ^ 2) r‖ ≤ C) ∧
      (∀ r : ℕ,
        ‖TauCeti.qPochhammer (q ^ 3) (q ^ 6) r / TauCeti.qPochhammer q (q ^ 2) (1 + r)‖ ≤ C) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_norm_qPochhammer_le (a := q ^ 3) hq6
  have hinf_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  obtain ⟨C2, hC2_pos, hC2⟩ := QCalculus.exists_norm_inv_qPochhammer_le hq2 hinf_ne
  refine ⟨C1 * C2, mul_pos hC1_pos hC2_pos, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hC1 r) (hC2 r) (norm_nonneg _) hC1_pos.le
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hC1 r) (hC2 (1 + r)) (norm_nonneg _) hC1_pos.le

private lemma norm_zpow_le_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℤ} (hk : 0 ≤ k) :
    ‖q ^ k‖ ≤ 1 := by
  lift k to ℕ using hk
  rw [zpow_natCast, norm_pow]
  exact pow_le_one₀ (norm_nonneg q) hq.le

private lemma norm_legendreSym_three_le (j : ℤ) : ‖(legendreSym 3 j : ℂ)‖ ≤ 1 := by
  rw [ZMod.legendreSym_three_eq_ite]
  split_ifs <;> norm_num

private lemma norm_neg_one_legendre_mul_sq_le {q : ℂ} (hq : ‖q‖ < 1) (s j : ℤ) :
    ‖(-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + s) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  exact (mul_le_mul (norm_zpow_le_one hq (sq_nonneg j)) (norm_legendreSym_three_le _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma zpow_sq_mul_sq_zpow {q : ℂ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q ^ a * (q ^ 2) ^ b = q ^ (a + 2 * b) := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  norm_cast
  rw [← pow_mul, ← pow_add]

private lemma sq_sub_self_nonneg (j : ℤ) : 0 ≤ j ^ 2 - j := by
  rw [show j ^ 2 - j = j * (j - 1) by ring]
  rcases le_or_gt j 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

private lemma sq_add_self_nonneg (j : ℤ) : 0 ≤ j ^ 2 + j := by
  rw [show j ^ 2 + j = j * (j + 1) by ring]
  rcases le_or_gt j (-1) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma invQPoch_zero_one : QSeries.A2Bailey.invQPoch (0 : ℂ) 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, QSeries.A2Bailey.invQPoch_natCast,
    TauCeti.qPochhammer_one]
  norm_num

private lemma invQPoch_sq_two_mul_add_one_mul {q : ℂ}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (r : ℕ) :
    QSeries.A2Bailey.invQPoch (q ^ 2) (2 * r + 1) * (1 - q ^ (2 * (1 + 2 * r))) =
      QSeries.A2Bailey.invQPoch (q ^ 2) (2 * r) := by
  have hfac_ne : 1 - q ^ (2 * (1 + 2 * r)) ≠ 0 := by
    simpa [show 2 * (1 + 2 * r) = (4 * r + 1) + 1 by ring] using hq (4 * r + 1)
  have hqpow : q ^ 2 * (q ^ 2) ^ (2 * r) = q ^ (2 * (1 + 2 * r)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [show (2 : ℤ) * (r : ℤ) + 1 = ((2 * r + 1 : ℕ) : ℤ) by push_cast; rfl,
    show (2 : ℤ) * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl,
    QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast,
    TauCeti.qPochhammer_succ, hqpow, mul_inv, mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]

private def finOneEquiv : ℕ ≃ (Fin 1 → ℕ) where
  toFun k _ := k
  invFun n := n 0
  left_inv _ := rfl
  right_inv n := funext fun i ↦ congrArg n (Fin.eq_zero i).symm

private lemma tsum_fin_one_series {q : ℂ} {e1 : (Fin 1 → ℕ) → ℕ} {e2 : ℕ → ℂ} {a : ℕ}
    {F : ℕ → ℂ} {R : ℂ}
    (hg : (∑' n : Fin 1 → ℕ,
        (q ^ 2) ^ e1 n *
          (∏ i : Fin (1 - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2)
            (2 * n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ + a) *
          F (n ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩)) = R)
    (he : ∀ k : ℕ, e2 k = (q ^ 2) ^ e1 (finOneEquiv k)) :
    (∑' k : ℕ, e2 k * QSeries.A2Bailey.invQPoch (q ^ 2) (2 * k + a) * F k) = R := by
  rw [← hg, ← finOneEquiv.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [he k]
  dsimp only [finOneEquiv, Equiv.coe_fn_mk]
  rw [Nat.sub_self, Fin.prod_univ_zero, mul_one]

private lemma partialTailSum_finOneEquiv (k : ℕ) (i : Fin 1) :
    QCalculus.partialTailSum (finOneEquiv k) i = k := by
  rw [Fin.eq_zero i, show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
    QCalculus.partialTailSum_zero Nat.zero_lt_one, Fin.sum_univ_one]
  rfl

private lemma partialTailSum_const_zero {v : ℕ} (i : Fin v) :
    QCalculus.partialTailSum (fun _ : Fin v ↦ 0) i = 0 := by
  rw [QCalculus.partialTailSum_def]; simp

private lemma exists_partialTailSum_pos_of_ne_zero {v : ℕ} {n : Fin v → ℕ}
    (hn : n ≠ fun _ ↦ 0) : ∃ i : Fin v, 0 < QCalculus.partialTailSum n i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨i, ?_⟩
  rw [QCalculus.partialTailSum_def]
  have hle : n i ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin v ↦ i ≤ k), n k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  omega

private lemma tsum_zero_base_squared_series_eq_one {v : ℕ} (hv : 0 < v)
    (e : (Fin v → ℕ) → ℕ) (a b : ℕ) (ha : a ≤ 1)
    (he0 : e (fun _ ↦ 0) = 0)
    (hpos : ∀ n : Fin v → ℕ, (∃ i : Fin v, 0 < QCalculus.partialTailSum n i) → 0 < e n) :
    (∑' n : Fin v → ℕ,
      ((0 : ℂ) ^ 2) ^ e n *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch ((0 : ℂ) ^ 2) (n ⟨i.1, by omega⟩)) *
        QSeries.A2Bailey.invQPoch ((0 : ℂ) ^ 2)
          (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + a) *
        (TauCeti.qPochhammer ((0 : ℂ) ^ 3) ((0 : ℂ) ^ 6)
            (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
          TauCeti.qPochhammer (0 : ℂ) ((0 : ℂ) ^ 2)
            (b + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) = 1 := by
  rw [tsum_eq_single (fun _ : Fin v ↦ 0)]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp [he0]
    · simp [he0, invQPoch_zero_one]
  · intro n hn0
    rw [zero_pow two_ne_zero, zero_pow (hpos n (exists_partialTailSum_pos_of_ne_zero hn0)).ne',
      zero_mul, zero_mul, zero_mul]

private lemma neg_one_zpow_three_mul (k : ℤ) : (-1 : ℂ) ^ (3 * k) = (-1 : ℂ) ^ k := by
  rw [zpow_mul]; norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul, zpow_two]
    norm_num

private lemma two_dvd_pentagonal (k : ℤ) : 2 ∣ k * (3 * k - 1) := by
  rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private def negSubOneEquiv : ℤ ≃ ℤ where
  toFun k := -k - 1
  invFun k := -k - 1
  left_inv _ := by dsimp only; omega
  right_inv _ := by dsimp only; omega

private lemma quintuple_one_add_pos_pow_eq {q : ℂ} (hq0 : q ≠ 0) (v d : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ k * (q ^ (12 * v + 6)) ^ (k * (3 * k - 1) / 2) * (q ^ d) ^ (3 * k) *
        (1 + q ^ d * (q ^ (12 * v + 6)) ^ k) =
      (-1 : ℂ) ^ k * q ^ ((18 * (v : ℤ) + 9) * k ^ 2 + (3 * (d : ℤ) - 6 * (v : ℤ) - 3) * k) +
        (-1 : ℂ) ^ k *
          q ^ ((18 * (v : ℤ) + 9) * k ^ 2 + (6 * (v : ℤ) + 3 + 3 * (d : ℤ)) * k + (d : ℤ)) := by
  obtain ⟨p, hp⟩ := two_dvd_pentagonal k
  have hp_div : k * (3 * k - 1) / 2 = p := by omega
  have hQ : (q ^ (12 * v + 6)) ^ (k * (3 * k - 1) / 2) =
      q ^ ((6 * (v : ℤ) + 3) * (k * (3 * k - 1))) := by
    rw [hp_div, ← zpow_natCast q (12 * v + 6), ← zpow_mul, hp]
    congr 1; push_cast; ring
  have hxd : (q ^ d) ^ (3 * k) = q ^ ((d : ℤ) * (3 * k)) := by
    rw [← zpow_natCast q d, ← zpow_mul]
  have hQk : (q ^ (12 * v + 6)) ^ k = q ^ ((12 * (v : ℤ) + 6) * k) := by
    rw [← zpow_natCast q (12 * v + 6), ← zpow_mul]; push_cast; rfl
  rw [hQ, hxd, hQk, mul_add, mul_one]
  congr 1
  · rw [mul_assoc ((-1 : ℂ) ^ k), ← zpow_add₀ hq0]
    congr 2; ring
  · rw [mul_assoc ((-1 : ℂ) ^ k), mul_assoc ((-1 : ℂ) ^ k), ← zpow_natCast q d,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 2; ring

private lemma summable_neg_one_zpow_quad {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {v : ℕ} (hv : 0 < v) (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1) (C : ℤ) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + b * (2 * (v : ℤ)) * j + C) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hpos : Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j + C) := by
    have hs1 := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq2 (by decide : 1 ≤ 1) hv
      (α := fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2))
      ⟨1, fun j ↦ by
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        exact norm_zpow_le_one hq (sq_nonneg j)⟩
    refine (hs1.of_norm.mul_right (q ^ C)).congr fun j ↦ ?_
    rw [Nat.cast_one, one_mul,
      show (-1 : ℂ) ^ j * q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + j)) * q ^ C =
          (-1 : ℂ) ^ j * ((q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + j))) * q ^ C) by ring,
      zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
        (mul_nonneg (Nat.cast_nonneg v) (sq_add_self_nonneg j)),
      ← zpow_add₀ hq0]
    congr 2; ring
  rcases hb with rfl | rfl | rfl
  · have hs0 := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq2 (by decide : 0 ≤ 1) hv
      (α := fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2))
      ⟨1, fun j ↦ by
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        exact norm_zpow_le_one hq (sq_nonneg j)⟩
    refine (hs0.of_norm.mul_right (q ^ C)).congr fun j ↦ ?_
    rw [Nat.cast_zero, zero_mul, add_zero,
      show (-1 : ℂ) ^ j * q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * j ^ 2) * q ^ C =
          (-1 : ℂ) ^ j * ((q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * j ^ 2)) * q ^ C) by ring,
      zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j) (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg j)),
      ← zpow_add₀ hq0]
    congr 2; ring
  · refine hpos.congr fun j ↦ ?_; congr 2; ring
  · refine ((Equiv.neg ℤ).summable_iff.mpr hpos).congr fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_one_zpow_neg, neg_sq]
    congr 2; ring

private lemma tsum_neg_one_legendre_quintuple {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {v : ℕ} (hv : 0 < v) (d : ℕ) (s b C : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hcase : (s = 1 ∧ C = 0 ∧ b * (2 * (v : ℤ)) = (d : ℤ) - 2 * v - 1) ∨
      (s = 0 ∧ b = 1 ∧ C = -1 ∧ d = 4 * v + 3)) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + s) : ℂ) *
        q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + b * (2 * (v : ℤ)) * j + C)) =
      QCalculus.quintupleProduct (q ^ d) (q ^ (12 * v + 6)) := by
  let f : ℤ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + b * (2 * (v : ℤ)) * j + C)
  have hf : Summable f := summable_neg_one_zpow_quad hq0 hq hv b hb C
  have hmul :
      (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + s) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + b * (2 * (v : ℤ)) * j + C)) =
        ∑' j : ℤ, (legendreSym 3 (j + s) : ℂ) * f j :=
    tsum_congr fun j ↦ by dsimp only [f]; ring
  have hq12 : ‖q ^ (12 * v + 6)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqd : q ^ d ≠ 0 := pow_ne_zero d hq0
  rw [hmul, QCalculus.tsum_legendreSym_three_mul hf s,
    ← QCalculus.tsum_quintuple_product_one_add hq12 hqd]
  rcases hcase with ⟨rfl, rfl, hB⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hs1 : Summable fun k : ℤ ↦ f (3 * k + 1 - 1) := hf.comp_injective fun _ _ h ↦ by omega
    have hs2 : Summable fun k : ℤ ↦ f (-3 * (-k - 1) - 1 - 1) :=
      hf.comp_injective fun _ _ h ↦ by omega
    have hshift : (∑' k : ℤ, f (-3 * k - 1 - 1)) = ∑' k : ℤ, f (-3 * (-k - 1) - 1 - 1) := by
      rw [← negSubOneEquiv.tsum_eq]; rfl
    rw [hshift, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    rw [quintuple_one_add_pos_pow_eq hq0 v d k]
    dsimp only [f]
    rw [show 3 * k + 1 - 1 = 3 * k by omega, show -3 * (-k - 1) - 1 - 1 = 3 * k + 1 by omega,
      neg_one_zpow_three_mul, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_three_mul,
      hB, add_zero, add_zero]
    have he1 : (2 * (v : ℤ) + 1) * (3 * k) ^ 2 + ((d : ℤ) - 2 * v - 1) * (3 * k) =
        (18 * (v : ℤ) + 9) * k ^ 2 + (3 * (d : ℤ) - 6 * (v : ℤ) - 3) * k := by ring
    have he2 : (2 * (v : ℤ) + 1) * (3 * k + 1) ^ 2 + ((d : ℤ) - 2 * v - 1) * (3 * k + 1) =
        (18 * (v : ℤ) + 9) * k ^ 2 + (6 * (v : ℤ) + 3 + 3 * (d : ℤ)) * k + (d : ℤ) := by ring
    rw [he1, he2]
    ring
  · have hs1 : Summable fun k : ℤ ↦ f (3 * (-k - 1) + 1 - 0) :=
      hf.comp_injective fun _ _ h ↦ by omega
    have hs2 : Summable fun k : ℤ ↦ f (-3 * k - 1 - 0) :=
      hf.comp_injective fun _ _ h ↦ by omega
    have hshift : (∑' k : ℤ, f (3 * k + 1 - 0)) = ∑' k : ℤ, f (3 * (-k - 1) + 1 - 0) := by
      rw [← negSubOneEquiv.tsum_eq]; rfl
    rw [hshift, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    rw [quintuple_one_add_pos_pow_eq hq0 v (4 * v + 3) k]
    dsimp only [f]
    rw [show 3 * (-k - 1) + 1 - 0 = -(3 * k + 1 + 1) by omega,
      show -3 * k - 1 - 0 = -(3 * k + 1) by omega,
      neg_one_zpow_neg, neg_one_zpow_neg,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_three_mul, one_mul]
    have he1 : (2 * (v : ℤ) + 1) * (-(3 * k + 1)) ^ 2 + 2 * (v : ℤ) * (-(3 * k + 1)) + -1 =
        (18 * (v : ℤ) + 9) * k ^ 2 + (3 * ((4 * v + 3 : ℕ) : ℤ) - 6 * (v : ℤ) - 3) * k := by
      push_cast; ring
    have he2 :
        (2 * (v : ℤ) + 1) * (-(3 * k + 1 + 1)) ^ 2 + 2 * (v : ℤ) * (-(3 * k + 1 + 1)) + -1 =
        (18 * (v : ℤ) + 9) * k ^ 2 + (6 * (v : ℤ) + 3 + 3 * ((4 * v + 3 : ℕ) : ℤ)) * k +
          ((4 * v + 3 : ℕ) : ℤ) := by
      push_cast; ring
    rw [he1, he2]
    ring

end Helpers

/-! ### First squared-base hierarchy (from Theorem 2.3 / ) -/

section FirstSquaredHierarchy

private noncomputable def firstSquaredF (q : ℂ) (L : ℕ) : ℂ :=
  (TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) (1 + L)) *
    (1 - q ^ (2 * (1 + 2 * L)))

private lemma exists_norm_firstSquaredF_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, ∀ r : ℕ, ‖firstSquaredF q r‖ ≤ B := by
  obtain ⟨C, hC_pos, _, hC⟩ := exists_norm_qPoch_cube_div_odd_le hq
  refine ⟨C * 2, fun r ↦ ?_⟩
  dsimp only [firstSquaredF]
  rw [norm_mul]
  have h1q : ‖1 - q ^ (2 * (1 + 2 * r))‖ ≤ 2 := by
    have hsub := norm_sub_le (1 : ℂ) (q ^ (2 * (1 + 2 * r)))
    have hpow : ‖q ^ (2 * (1 + 2 * r))‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    linarith [norm_one (α := ℂ)]
  exact mul_le_mul (hC r) h1q (norm_nonneg _) hC_pos.le

/-- $v$-fold iterated $a = 1$ squared-base finite hierarchy derived from `theorem_1_8`: for every
$q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$, $v > 0$, and
$L \in \mathbb{N}$,
$$\sum_{\substack{n_1, \ldots, n_v \ge 0 \\ N_1 \le L}}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1)}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{1 + n_v}}
  \frac{(\tilde{q})_{2L + 1}}{(\tilde{q})_{L - N_1}}
= \sum_{j = -L}^{L + 1} q^{(2v + 1)j^2 - 2vj} (-1)^j
  \binom{2L + 1}{L + j}_{\tilde{q}} \left(\frac{j + 1}{3}\right),$$
where $\tilde{q} = q^2$ and $N_i = \sum_{k \ge i} n_k$. -/
theorem squared_hierarchy_one_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        q ^ ((2 * (v : ℤ) + 1) * j ^ 2 - 2 * (v : ℤ) * j) * (-1 : ℂ) ^ j *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j) *
          (legendreSym 3 (j + 1) : ℂ) := by
  let β : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
  have hpair : ∀ r : ℕ, firstSquaredF q r = ∑ j ∈ Finset.Icc (-(r : ℤ)) (r + (1 : ℕ)),
      β j * QAnalogue.zBinom (q ^ 2) (2 * (r : ℤ) + (1 : ℕ)) ((r : ℤ) + j) := fun r ↦ by
    dsimp only [firstSquaredF, β]
    rw [add_comm 1 r, ← theorem_1_8 (one_sub_odd_pow_ne_zero hq) r]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_one]
  have hiter := QCalculus.bilateral_bailey_iter_add (one_sub_sq_pow_succ_ne_zero hq)
    (by decide : 1 ≤ 1) hpair hv L
  rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
  have hlhs :
      (∑ n ∈ QCalculus.simplexFinset v L,
        QCalculus.bilateralBaileyIterTerm (q ^ 2) 1 (firstSquaredF q) hv L n) =
      ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [QCalculus.bilateralBaileyIterTerm_apply]
    dsimp only [firstSquaredF]
    have hexp :
        (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
          ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hcan := invQPoch_sq_two_mul_add_one_mul hq (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)
    rw [hexp, Nat.cast_one]
    linear_combination
      ((q ^ 2) ^ (∑ i : Fin v,
          QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
        (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
        (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
          TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) * hcan
  have hrhs :
      (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (1 : ℕ)),
        β j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 - ((1 : ℕ) : ℤ) * j)) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) + j)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        q ^ ((2 * (v : ℤ) + 1) * j ^ 2 - 2 * (v : ℤ) * j) * (-1 : ℂ) ^ j *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j) *
          (legendreSym 3 (j + 1) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [β]
    rw [Nat.cast_one, one_mul]
    have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
      (mul_nonneg (Nat.cast_nonneg v) (sq_sub_self_nonneg j))
    rw [show j ^ 2 + 2 * ((v : ℤ) * (j ^ 2 - j)) =
        (2 * (v : ℤ) + 1) * j ^ 2 - 2 * (v : ℤ) * j by ring] at hqpow
    linear_combination
      ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j)) * hqpow
  rw [hlhs, hrhs] at hiter
  exact hiter

/-- Infinite-series limit of `squared_hierarchy_one_finite`: for all
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $v > 0$,
$$\sum_{n_1, \ldots, n_v \ge 0}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1)}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{1 + n_v}}
= \frac{Q(q^{12v + 6}, q)}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$ and $Q(Q, x) = \mathcal{Q}(x; Q)$. -/
theorem squared_hierarchy_one_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct q (q ^ (12 * v + 6)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs := tsum_zero_base_squared_series_eq_one hv
      (fun n ↦ ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1))
      0 1 (by decide) (by simp [partialTailSum_const_zero]) fun n ⟨i, hi⟩ ↦ by
        have hle := Finset.single_le_sum (f := fun j : Fin v ↦
            QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        nlinarith
    simp only [Nat.cast_zero, add_zero] at hlhs
    rw [hlhs]
    simp [zero_pow (show 12 * v + 6 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
    let β : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
    have hpair : ∀ L : ℕ, firstSquaredF q L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (1 : ℕ)),
        β j * QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) + j) := fun L ↦ by
      dsimp only [firstSquaredF, β]
      rw [add_comm 1 L, ← theorem_1_8 (one_sub_odd_pow_ne_zero hq_ne) L]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_one]
    have hβ : ∃ B : ℝ, ∀ j : ℤ, ‖β j‖ ≤ B :=
      ⟨1, fun j ↦ norm_neg_one_legendre_mul_sq_le hq 1 j⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_add_of_bounded hq2 (by decide : 1 ≤ 1) hv
      hpair (exists_norm_firstSquaredF_le hq) hβ
    have hlhs_eq :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm (q ^ 2) 1 (firstSquaredF q) hv n) =
        ∑' n : Fin v → ℕ,
          (q ^ 2) ^ (∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      dsimp only [firstSquaredF]
      have hexp :
          (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
            ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hcan := invQPoch_sq_two_mul_add_one_mul hq_ne (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)
      rw [hexp, Nat.cast_one]
      linear_combination
        ((q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (1 + n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) * hcan
    have hrhs_eq :
        (∑' j : ℤ, β j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 - ((1 : ℕ) : ℤ) * j))) =
        ∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + (-1 : ℤ) * (2 * (v : ℤ)) * j + 0) := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [β]
      rw [Nat.cast_one, one_mul]
      have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
        (mul_nonneg (Nat.cast_nonneg v) (sq_sub_self_nonneg j))
      rw [show j ^ 2 + 2 * ((v : ℤ) * (j ^ 2 - j)) =
          (2 * (v : ℤ) + 1) * j ^ 2 + (-1 : ℤ) * (2 * (v : ℤ)) * j + 0 by ring] at hqpow
      linear_combination ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ)) * hqpow
    have hq_prod := tsum_neg_one_legendre_quintuple hq0 hq hv 1 1 (-1) 0 (by decide)
      (Or.inl ⟨rfl, rfl, by ring⟩)
    rw [pow_one] at hq_prod
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_comm, ← div_eq_mul_inv] at htsum
    exact htsum

/-- $v = 1$ McLaughlin--Sills specialization of `squared_hierarchy_one_series`: for
$\lVert q \rVert < 1$,
$$\sum_{n \ge 0} \frac{\tilde{q}^{n(n+1)}}{(\tilde{q})_{2n}} \frac{(q^3; q^6)_n}{(q; q^2)_{1+n}}
= \frac{Q(q^{18}, q)}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$. -/
theorem mclaughlin_sills_ms2_v_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        (q ^ 2) ^ (n * (n + 1)) * QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n / TauCeti.qPochhammer q (q ^ 2) (1 + n))) =
      QCalculus.quintupleProduct q (q ^ 18) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  simpa only [Nat.cast_zero, add_zero] using
    tsum_fin_one_series (a := 0) (squared_hierarchy_one_series hq Nat.zero_lt_one) fun k ↦ by
      rw [Fin.sum_univ_one, partialTailSum_finOneEquiv]

end FirstSquaredHierarchy

/-! ### Second squared-base hierarchy (from Theorem 2.4 / ) -/

section SecondSquaredHierarchy

private noncomputable def secondSquaredF (q : ℂ) (L : ℕ) : ℂ :=
  TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L

private lemma exists_norm_secondSquaredF_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, ∀ r : ℕ, ‖secondSquaredF q r‖ ≤ B := by
  obtain ⟨C, _, hC, _⟩ := exists_norm_qPoch_cube_div_odd_le hq
  exact ⟨C, hC⟩

/-- $v$-fold iterated $a = 0$ squared-base finite hierarchy derived from `theorem_1_9`: for every
$q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$, $v > 0$, and
$L \in \mathbb{N}$,
$$\sum_{\substack{n_1, \ldots, n_v \ge 0 \\ N_1 \le L}}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i^2}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
  \frac{(\tilde{q})_{2L}}{(\tilde{q})_{L - N_1}}
= \sum_{j = -L}^L (-1)^j \left(\frac{j + 1}{3}\right)
  q^{(2v + 1)j^2} \binom{2L}{L + j}_{\tilde{q}},$$
where $\tilde{q} = q^2$ and $N_i = \sum_{k \ge i} n_k$. -/
theorem squared_hierarchy_two_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) := by
  let β : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
  have hpair : ∀ r : ℕ, secondSquaredF q r = ∑ j ∈ Finset.Icc (-(r : ℤ)) (r + (0 : ℕ)),
      β j * QAnalogue.zBinom (q ^ 2) (2 * (r : ℤ) + (0 : ℕ)) ((r : ℤ) + j) := fun r ↦ by
    dsimp only [secondSquaredF, β]
    simpa only [Nat.cast_zero, add_zero] using
      (theorem_1_9 (one_sub_odd_pow_ne_zero hq) r).symm
  have hiter := QCalculus.bilateral_bailey_iter_add (one_sub_sq_pow_succ_ne_zero hq)
    (by decide : 0 ≤ 1) hpair hv L
  rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
  have hlhs :
      (∑ n ∈ QCalculus.simplexFinset v L,
        QCalculus.bilateralBaileyIterTerm (q ^ 2) 0 (secondSquaredF q) hv L n) =
      ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [QCalculus.bilateralBaileyIterTerm_apply]
    simp [secondSquaredF]
  have hrhs :
      (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (0 : ℕ)),
        β j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 - ((0 : ℕ) : ℤ) * j)) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (0 : ℕ)) ((L : ℤ) + j)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) := by
    rw [Nat.cast_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [β]
    rw [zero_mul, sub_zero, add_zero]
    have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
      (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg j))
    rw [show j ^ 2 + 2 * ((v : ℤ) * j ^ 2) = (2 * (v : ℤ) + 1) * j ^ 2 by ring] at hqpow
    linear_combination
      ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j)) * hqpow
  rw [hlhs, hrhs] at hiter
  exact hiter

/-- Infinite-series limit of `squared_hierarchy_two_finite`: for all $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $v > 0$,
$$\sum_{n_1, \ldots, n_v \ge 0}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i^2}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
= \frac{Q(q^{12v + 6}, q^{2v + 1})}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$ and $Q(Q, x) = \mathcal{Q}(x; Q)$. -/
theorem squared_hierarchy_two_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        (q ^ 2) ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct (q ^ (2 * v + 1)) (q ^ (12 * v + 6)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs := tsum_zero_base_squared_series_eq_one hv
      (fun n ↦ ∑ i : Fin v, QCalculus.partialTailSum n i ^ 2)
      0 0 (by decide) (by simp [partialTailSum_const_zero]) fun n ⟨i, hi⟩ ↦ by
        have hle := Finset.single_le_sum (f := fun j : Fin v ↦ QCalculus.partialTailSum n j ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        nlinarith
    simp only [Nat.cast_zero, add_zero, zero_add] at hlhs
    rw [hlhs]
    simp [zero_pow (show 2 * v + 1 ≠ 0 by omega), zero_pow (show 12 * v + 6 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
    let β : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
    have hpair : ∀ L : ℕ, secondSquaredF q L = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + (0 : ℕ)),
        β j * QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (0 : ℕ)) ((L : ℤ) + j) := fun L ↦ by
      dsimp only [secondSquaredF, β]
      simpa only [Nat.cast_zero, add_zero] using
        (theorem_1_9 (one_sub_odd_pow_ne_zero hq_ne) L).symm
    have hβ : ∃ B : ℝ, ∀ j : ℤ, ‖β j‖ ≤ B :=
      ⟨1, fun j ↦ norm_neg_one_legendre_mul_sq_le hq 1 j⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_add_of_bounded hq2 (by decide : 0 ≤ 1) hv
      hpair (exists_norm_secondSquaredF_le hq) hβ
    have hlhs_eq :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm (q ^ 2) 0 (secondSquaredF q) hv n) =
        ∑' n : Fin v → ℕ,
          (q ^ 2) ^ (∑ i : Fin v, QCalculus.partialTailSum n i ^ 2) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      simp [secondSquaredF]
    have hrhs_eq :
        (∑' j : ℤ, β j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 - ((0 : ℕ) : ℤ) * j))) =
        ∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + (0 : ℤ) * (2 * (v : ℤ)) * j + 0) := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [β]
      rw [Nat.cast_zero, zero_mul, sub_zero]
      have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
        (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg j))
      rw [show j ^ 2 + 2 * ((v : ℤ) * j ^ 2) =
          (2 * (v : ℤ) + 1) * j ^ 2 + (0 : ℤ) * (2 * (v : ℤ)) * j + 0 by ring] at hqpow
      linear_combination ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ)) * hqpow
    have hq_prod := tsum_neg_one_legendre_quintuple hq0 hq hv (2 * v + 1) 1 0 0 (by decide)
      (Or.inl ⟨rfl, rfl, by push_cast; ring⟩)
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_comm, ← div_eq_mul_inv] at htsum
    exact htsum

/-- $v = 1$ Ramanujan--Andrews--Berndt specialization of `squared_hierarchy_two_series`: for
$\lVert q \rVert < 1$,
$$\sum_{n \ge 0} \frac{q^{2n^2}}{(\tilde{q})_{2n}} \frac{(q^3; q^6)_n}{(q; q^2)_n}
= \frac{Q(q^{18}, q^3)}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$. -/
theorem ramanujan_andrews_berndt_v_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (2 * n ^ 2) * QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n / TauCeti.qPochhammer q (q ^ 2) n)) =
      QCalculus.quintupleProduct (q ^ 3) (q ^ 18) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  simpa only [Nat.cast_zero, add_zero] using
    tsum_fin_one_series (a := 0) (squared_hierarchy_two_series hq Nat.zero_lt_one) fun k ↦ by
      rw [Fin.sum_univ_one, partialTailSum_finOneEquiv, ← pow_mul]

end SecondSquaredHierarchy

/-! ### Third squared-base hierarchy (from Theorem 2.5 / ) -/

section ThirdSquaredHierarchy

/-- $v$-fold iterated $a = 1$ squared-base finite hierarchy derived from `theorem_1_10`: for every
$q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$, $v > 0$, and
$L \in \mathbb{N}$,
$$\sum_{\substack{n_1, \ldots, n_v \ge 0 \\ N_1 \le L}}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1)}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v + 1}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
  \frac{(\tilde{q})_{2L + 1}}{(\tilde{q})_{L - N_1}}
= \sum_{j = -L - 1}^L (-1)^j q^{(2v + 1)j^2 + 2vj} \left(\frac{j + 1}{3}\right)
  \binom{2L + 1}{L - j}_{\tilde{q}},$$
where $\tilde{q} = q^2$ and $N_i = \sum_{k \ge i} n_k$. -/
theorem squared_hierarchy_three_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j) *
          (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
  let α : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
  have hpair : QCalculus.IsBilateralBaileyPair (q ^ 2) 1 α (secondSquaredF q) := by
    rw [QCalculus.isBilateralBaileyPair_iff]
    intro r
    dsimp only [secondSquaredF, α]
    simpa only [Nat.cast_one] using (theorem_1_10 (one_sub_odd_pow_ne_zero hq) r).symm
  have hiter := QCalculus.bilateral_bailey_iter (one_sub_sq_pow_succ_ne_zero hq)
    (by decide : 1 ≤ 1) hpair hv L
  rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
  have hlhs :
      (∑ n ∈ QCalculus.simplexFinset v L,
        QCalculus.bilateralBaileyIterTerm (q ^ 2) 1 (secondSquaredF q) hv L n) =
      ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [QCalculus.bilateralBaileyIterTerm_apply]
    have hexp :
        (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
          ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [secondSquaredF, hexp, Nat.cast_one]
  have hrhs :
      (∑ j ∈ Finset.Icc (-(L : ℤ) - (1 : ℕ)) L,
        α j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + ((1 : ℕ) : ℤ) * j)) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) - j)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j) *
          (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
    rw [Nat.cast_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [α]
    rw [one_mul]
    have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
      (mul_nonneg (Nat.cast_nonneg v) (sq_add_self_nonneg j))
    rw [show j ^ 2 + 2 * ((v : ℤ) * (j ^ 2 + j)) =
        (2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j by ring] at hqpow
    linear_combination
      ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) * hqpow
  rw [hlhs, hrhs] at hiter
  exact hiter

/-- Infinite-series limit of `squared_hierarchy_three_finite`: for all $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $v > 0$,
$$\sum_{n_1, \ldots, n_v \ge 0}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1)}}{(\tilde{q})_{n_1} \cdots (\tilde{q})_{n_{v-1}}
    (\tilde{q})_{2 n_v + 1}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
= \frac{Q(q^{12v + 6}, q^{4v + 1})}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$ and $Q(Q, x) = \mathcal{Q}(x; Q)$. -/
theorem squared_hierarchy_three_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        (q ^ 2) ^ (∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct (q ^ (4 * v + 1)) (q ^ (12 * v + 6)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs := tsum_zero_base_squared_series_eq_one hv
      (fun n ↦ ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1))
      1 0 (by decide) (by simp [partialTailSum_const_zero]) fun n ⟨i, hi⟩ ↦ by
        have hle := Finset.single_le_sum (f := fun j : Fin v ↦
            QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        nlinarith
    simp only [Nat.cast_one, zero_add] at hlhs
    rw [hlhs]
    simp [zero_pow (show 4 * v + 1 ≠ 0 by omega), zero_pow (show 12 * v + 6 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
    let α : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ)
    have hpair : QCalculus.IsBilateralBaileyPair (q ^ 2) 1 α (secondSquaredF q) := by
      rw [QCalculus.isBilateralBaileyPair_iff]
      intro L
      dsimp only [secondSquaredF, α]
      simpa only [Nat.cast_one] using (theorem_1_10 (one_sub_odd_pow_ne_zero hq_ne) L).symm
    have hα : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B :=
      ⟨1, fun j ↦ norm_neg_one_legendre_mul_sq_le hq 1 j⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_of_bounded hq2 (by decide : 1 ≤ 1) hv
      hpair (exists_norm_secondSquaredF_le hq) hα
    have hlhs_eq :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm (q ^ 2) 1 (secondSquaredF q) hv n) =
        ∑' n : Fin v → ℕ,
          (q ^ 2) ^ (∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      have hexp :
          (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
            ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [secondSquaredF, hexp, Nat.cast_one]
    have hrhs_eq :
        (∑' j : ℤ, α j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + ((1 : ℕ) : ℤ) * j))) =
        ∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + (1 : ℤ) * (2 * (v : ℤ)) * j + 0) := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [α]
      rw [Nat.cast_one, one_mul]
      have hqpow := zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
        (mul_nonneg (Nat.cast_nonneg v) (sq_add_self_nonneg j))
      rw [show j ^ 2 + 2 * ((v : ℤ) * (j ^ 2 + j)) =
          (2 * (v : ℤ) + 1) * j ^ 2 + (1 : ℤ) * (2 * (v : ℤ)) * j + 0 by ring] at hqpow
      linear_combination ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ)) * hqpow
    have hq_prod := tsum_neg_one_legendre_quintuple hq0 hq hv (4 * v + 1) 1 1 0 (by decide)
      (Or.inl ⟨rfl, rfl, by push_cast; ring⟩)
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_comm, ← div_eq_mul_inv] at htsum
    exact htsum

/-- $v = 1$ Slater (124) specialization of `squared_hierarchy_three_series`: for
$\lVert q \rVert < 1$,
$$\sum_{n \ge 0} \frac{q^{2n(n+1)}}{(\tilde{q})_{2n+1}} \frac{(q^3; q^6)_n}{(q; q^2)_n}
= \frac{Q(q^{18}, q^5)}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$. -/
theorem slater_124_v_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        q ^ (2 * n * (n + 1)) * QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n / TauCeti.qPochhammer q (q ^ 2) n)) =
      QCalculus.quintupleProduct (q ^ 5) (q ^ 18) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  simpa only [Nat.cast_one] using
    tsum_fin_one_series (a := 1) (squared_hierarchy_three_series hq Nat.zero_lt_one) fun k ↦ by
      rw [Fin.sum_univ_one, partialTailSum_finOneEquiv, ← pow_mul, mul_assoc]

end ThirdSquaredHierarchy

/-! ### Fourth squared-base hierarchy (from Theorem 2.6 / ) -/

section FourthSquaredHierarchy

private noncomputable def fourthSquaredF (q : ℂ) (L : ℕ) : ℂ :=
  q ^ (1 + 2 * L) * (TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L)

private lemma exists_norm_fourthSquaredF_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, ∀ r : ℕ, ‖fourthSquaredF q r‖ ≤ B := by
  obtain ⟨C, _, hC, _⟩ := exists_norm_qPoch_cube_div_odd_le hq
  refine ⟨C, fun r ↦ ?_⟩
  dsimp only [fourthSquaredF]
  rw [norm_mul, norm_pow]
  have hqr : ‖q‖ ^ (1 + 2 * r) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  exact (mul_le_mul hqr (hC r) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

/-- $v$-fold iterated $a = 1$ squared-base finite hierarchy derived from `theorem_1_11`: for every
$q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$, $v > 0$, and
$L \in \mathbb{N}$,
$$\sum_{\substack{n_1, \ldots, n_v \ge 0 \\ N_1 \le L}}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1) + n_v}}{(\tilde{q})_{n_1} \cdots
    (\tilde{q})_{n_{v-1}} (\tilde{q})_{2 n_v + 1}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
  \frac{(\tilde{q})_{2L + 1}}{(\tilde{q})_{L - N_1}}
= \sum_{j = -L - 1}^L (-1)^j q^{(2v + 1)j^2 + 2vj - 1} \left(\frac{j}{3}\right)
  \binom{2L + 1}{L - j}_{\tilde{q}},$$
where $\tilde{q} = q^2$ and $N_i = \sum_{k \ge i} n_k$. -/
theorem squared_hierarchy_four_finite {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {v : ℕ} (hv : 0 < v) (L : ℕ) :
    ∑ n ∈ QCalculus.simplexFinset v L,
        (q ^ 2) ^ ((∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j - 1) *
          (legendreSym 3 j : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero_mem : (fun _ : Fin v ↦ 0) ∈ QCalculus.simplexFinset v L := by
      rw [QCalculus.mem_simplexFinset]; simp
    have hlhs :
        (∑ n ∈ QCalculus.simplexFinset v L,
          ((0 : ℂ) ^ 2) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            TauCeti.qPochhammer ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) (2 * L + 1) *
            QSeries.A2Bailey.invQPoch ((0 : ℂ) ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch ((0 : ℂ) ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch ((0 : ℂ) ^ 2)
              (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer ((0 : ℂ) ^ 3) ((0 : ℂ) ^ 6)
                (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer (0 : ℂ) ((0 : ℂ) ^ 2)
                (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) = 1 := by
      rw [Finset.sum_eq_single (fun _ : Fin v ↦ 0)]
      · simp [partialTailSum_const_zero, invQPoch_zero_one]
      · intro n _ hn0
        obtain ⟨i, hi⟩ := exists_partialTailSum_pos_of_ne_zero hn0
        have hle := Finset.single_le_sum (f := fun j : Fin v ↦
            QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hpos : 0 < (∑ j : Fin v,
            QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1)) +
            n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ := by nlinarith
        rw [zero_pow two_ne_zero, zero_pow hpos.ne', zero_mul, zero_mul, zero_mul, zero_mul,
          zero_mul]
      · intro habs; exact absurd hzero_mem habs
    have hrhs :
        (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          (-1 : ℂ) ^ j * (0 : ℂ) ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j - 1) *
            (legendreSym 3 j : ℂ) *
            QAnalogue.zBinom ((0 : ℂ) ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) = 1 := by
      rw [Finset.sum_eq_single (-1 : ℤ)]
      · have hexp : (2 * (v : ℤ) + 1) * (-1 : ℤ) ^ 2 + 2 * (v : ℤ) * (-1) - 1 = 0 := by ring
        have hm1 : (legendreSym 3 (-1) : ℂ) = -1 := by
          rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have hzb : QAnalogue.zBinom ((0 : ℂ) ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - (-1)) = 1 := by
          rw [zero_pow two_ne_zero, QAnalogue.zBinom_zero_base,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
        rw [hexp, zpow_zero, hm1, hzb]
        norm_num
      · intro j _ hj1
        have hne : (2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j - 1 ≠ 0 := by
          intro h
          have hfac : (j + 1) * ((2 * (v : ℤ) + 1) * j - 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact hj1 (by omega)
          · have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
            rcases le_or_gt j 0 with hj0 | hj0 <;> nlinarith
        rw [zero_zpow _ hne, mul_zero, zero_mul, zero_mul]
      · intro habs; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) habs
    rw [hlhs, hrhs]
  · let α : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j ^ 2)
    have hpair : QCalculus.IsBilateralBaileyPair (q ^ 2) 1 α (fourthSquaredF q) := by
      rw [QCalculus.isBilateralBaileyPair_iff]
      intro r
      dsimp only [fourthSquaredF, α]
      rw [← theorem_1_11 (one_sub_odd_pow_ne_zero hq) r]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_one]; ring
    have hiter := QCalculus.bilateral_bailey_iter (one_sub_sq_pow_succ_ne_zero hq)
      (by decide : 1 ≤ 1) hpair hv L
    rw [QCalculus.bilateralBaileyIterSum_apply] at hiter
    have hlhs :
        (∑ n ∈ QCalculus.simplexFinset v L,
          QCalculus.bilateralBaileyIterTerm (q ^ 2) 1 (fourthSquaredF q) hv L n) =
        q * ∑ n ∈ QCalculus.simplexFinset v L,
          (q ^ 2) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
            QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [QCalculus.bilateralBaileyIterTerm_apply]
      dsimp only [fourthSquaredF]
      have hexp :
          (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
            ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hqpow :
          (q ^ 2) ^ (∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
            q ^ (1 + 2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) =
          q * (q ^ 2) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
        rw [pow_add (q ^ 2), pow_add q 1, pow_one, ← pow_mul, mul_comm 2]; ring
      rw [hexp, Nat.cast_one]
      linear_combination
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * L + 1) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((L : ℤ) - ∑ i : Fin v, n i) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) * hqpow
    have hrhs :
        (∑ j ∈ Finset.Icc (-(L : ℤ) - (1 : ℕ)) L,
          α j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + ((1 : ℕ) : ℤ) * j)) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + (1 : ℕ)) ((L : ℤ) - j)) =
        q * ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          (-1 : ℂ) ^ j * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j - 1) *
            (legendreSym 3 j : ℂ) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
      rw [Finset.mul_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [α]
      rw [one_mul]
      have hqpow : q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + j)) =
          q * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + 2 * (v : ℤ) * j - 1) := by
        rw [zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
            (mul_nonneg (Nat.cast_nonneg v) (sq_add_self_nonneg j)),
          ← zpow_one_add₀ hq0]
        congr 1; ring
      linear_combination
        ((-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) * hqpow
    rw [hlhs, hrhs] at hiter
    exact mul_left_cancel₀ hq0 hiter

/-- Infinite-series limit of `squared_hierarchy_four_finite`: for all $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $v > 0$,
$$\sum_{n_1, \ldots, n_v \ge 0}
  \frac{\tilde{q}^{\sum_{i=1}^v N_i (N_i + 1) + n_v}}{(\tilde{q})_{n_1} \cdots
    (\tilde{q})_{n_{v-1}} (\tilde{q})_{2 n_v + 1}}
  \frac{(q^3; q^6)_{n_v}}{(q; q^2)_{n_v}}
= \frac{Q(q^{12v + 6}, q^{4v + 3})}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$ and $Q(Q, x) = \mathcal{Q}(x; Q)$. -/
theorem squared_hierarchy_four_series {q : ℂ} (hq : ‖q‖ < 1) {v : ℕ} (hv : 0 < v) :
    (∑' n : Fin v → ℕ,
        (q ^ 2) ^ ((∑ i : Fin v,
            QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
              n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
          (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) =
      QCalculus.quintupleProduct (q ^ (4 * v + 3)) (q ^ (12 * v + 6)) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs := tsum_zero_base_squared_series_eq_one hv
      (fun n ↦ (∑ i : Fin v,
          QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
        n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)
      1 0 (by decide) (by simp [partialTailSum_const_zero]) fun n ⟨i, hi⟩ ↦ by
        have hle := Finset.single_le_sum (f := fun j : Fin v ↦
            QCalculus.partialTailSum n j * (QCalculus.partialTailSum n j + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        nlinarith
    simp only [Nat.cast_one, zero_add] at hlhs
    rw [hlhs]
    simp [zero_pow (show 4 * v + 3 ≠ 0 by omega), zero_pow (show 12 * v + 6 ≠ 0 by omega)]
  · have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
    let α : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j ^ 2)
    have hpair : QCalculus.IsBilateralBaileyPair (q ^ 2) 1 α (fourthSquaredF q) := by
      rw [QCalculus.isBilateralBaileyPair_iff]
      intro L
      dsimp only [fourthSquaredF, α]
      rw [← theorem_1_11 (one_sub_odd_pow_ne_zero hq_ne) L]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_one]; ring
    have hα : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B :=
      ⟨1, fun j ↦ by
        have hbd := norm_neg_one_legendre_mul_sq_le hq 0 j
        rwa [add_zero, mul_right_comm] at hbd⟩
    have htsum := QCalculus.tsum_bilateral_bailey_iter_of_bounded hq2 (by decide : 1 ≤ 1) hv
      hpair (exists_norm_fourthSquaredF_le hq) hα
    have hlhs_eq :
        (∑' n : Fin v → ℕ,
          QCalculus.bilateralBaileyIterInfTerm (q ^ 2) 1 (fourthSquaredF q) hv n) =
        q * ∑' n : Fin v → ℕ,
          (q ^ 2) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) *
            (∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
            QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
              TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.bilateralBaileyIterInfTerm_apply]
      dsimp only [fourthSquaredF]
      have hexp :
          (∑ i : Fin v, (QCalculus.partialTailSum n i ^ 2 + 1 * QCalculus.partialTailSum n i)) =
            ∑ i : Fin v, QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hqpow :
          (q ^ 2) ^ (∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) *
            q ^ (1 + 2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) =
          q * (q ^ 2) ^ ((∑ i : Fin v,
              QCalculus.partialTailSum n i * (QCalculus.partialTailSum n i + 1)) +
                n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) := by
        rw [pow_add (q ^ 2), pow_add q 1, pow_one, ← pow_mul, mul_comm 2]; ring
      rw [hexp, Nat.cast_one]
      linear_combination
        ((∏ i : Fin (v - 1), QSeries.A2Bailey.invQPoch (q ^ 2) (n ⟨i.1, by omega⟩)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩ + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩) /
            TauCeti.qPochhammer q (q ^ 2) (n ⟨v - 1, Nat.sub_lt hv zero_lt_one⟩))) * hqpow
    have hrhs_eq :
        (∑' j : ℤ, α j * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + ((1 : ℕ) : ℤ) * j))) =
        q * ∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 0) : ℂ) *
          q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + (1 : ℤ) * (2 * (v : ℤ)) * j + -1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp only [α]
      rw [Nat.cast_one, one_mul, add_zero]
      have hqpow : q ^ (j ^ 2) * (q ^ 2) ^ ((v : ℤ) * (j ^ 2 + j)) =
          q * q ^ ((2 * (v : ℤ) + 1) * j ^ 2 + (1 : ℤ) * (2 * (v : ℤ)) * j + -1) := by
        rw [zpow_sq_mul_sq_zpow (q := q) (sq_nonneg j)
            (mul_nonneg (Nat.cast_nonneg v) (sq_add_self_nonneg j)),
          ← zpow_one_add₀ hq0]
        congr 1; ring
      linear_combination ((-1 : ℂ) ^ j * (legendreSym 3 j : ℂ)) * hqpow
    have hq_prod := tsum_neg_one_legendre_quintuple hq0 hq hv (4 * v + 3) 0 1 (-1) (by decide)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    rw [hlhs_eq, hrhs_eq, hq_prod, mul_left_comm] at htsum
    have heq := mul_left_cancel₀ hq0 htsum
    rwa [mul_comm, ← div_eq_mul_inv] at heq

/-- $v = 1$ Slater (125) specialization of `squared_hierarchy_four_series`: for
$\lVert q \rVert < 1$,
$$\sum_{n \ge 0} \frac{\tilde{q}^{n(n+2)}}{(\tilde{q})_{2n+1}} \frac{(q^3; q^6)_n}{(q; q^2)_n}
= \frac{Q(q^{18}, q^7)}{(\tilde{q})_\infty},$$
where $\tilde{q} = q^2$. -/
theorem slater_125_v_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        (q ^ 2) ^ (n * (n + 2)) * QSeries.A2Bailey.invQPoch (q ^ 2) (2 * n + 1) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 6) n / TauCeti.qPochhammer q (q ^ 2) n)) =
      QCalculus.quintupleProduct (q ^ 7) (q ^ 18) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  simpa only [Nat.cast_one] using
    tsum_fin_one_series (a := 1) (squared_hierarchy_four_series hq Nat.zero_lt_one) fun k ↦ by
      rw [Fin.sum_univ_one, partialTailSum_finOneEquiv]
      dsimp only [finOneEquiv, Equiv.coe_fn_mk]
      rw [show k * (k + 2) = k * (k + 1) + k by ring]

end FourthSquaredHierarchy

end Papers.arxiv_2302_06017
