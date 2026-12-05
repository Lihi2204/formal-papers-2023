module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan ${}_1\psi_1$, Jordan--Kronecker Identity, and Andrews--Bressoud $p$-Dissection

This module establishes the analytic bilateral summation and $p$-dissection machinery used in
Section 3 of Shraddha Rajkhowa and Nipen Saikia, *"Some Identities of Ramanujan's q-Continued
Fractions of Order Fourteen and Twenty-Eight, and Vanishing Coefficients"* (`arXiv:2305.14988`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_14988.tsum_ramanujan_one_psi_one_cleared`: analytic Ramanujan
  ${}_1\psi_1$ bilateral summation over $\mathbb{C}$ (cleared of $(b; q)_\infty$ poles), proved
  via Ismail's analytic continuation from Cauchy's $q$-binomial theorem.
* `Papers.arxiv_2305_14988.tsum_jordanKronecker_split`: split-tail Jordan--Kronecker bilateral
  Lambert identity over $\mathbb{C}$.
* `Papers.arxiv_2305_14988.summable_norm_jordanKronecker`: absolute summability of the
  bilateral Jordan--Kronecker Lambert series on $0 < \lVert q \rVert < \lVert z \rVert < 1$.
* `Papers.arxiv_2305_14988.tsum_jordanKronecker`: bilateral $\mathbb{Z}$-sum Jordan--Kronecker
  identity over $\mathbb{C}$.
* `Papers.arxiv_2305_14988.tsum_andrewsBressoud_dissection`: Andrews--Bressoud $p$-dissection
  formula over $\mathbb{C}$ for $0 < \lVert q \rVert < 1$.

## Source correspondence

* `main.tex` (`arXiv:2305.14988`), Section 3 (lines 368--371):
  * Equation `(3.10)` (`\eqref{andw}`): `tsum_andrewsBressoud_dissection`.

## Formalization Notes

None in this analytic dissection module; see `README.md#formalization-notes` for errata across
the paper.
-/

public section

namespace Papers.arxiv_2305_14988

open scoped BigOperators Topology

section JordanKronecker

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammer_mul_inv_pow_eq' {q a : ℂ} (hq0 : q ≠ 0) (ha0 : a ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) =
      (-1 : ℂ) ^ (m + 1) * a ^ (m + 1) * (q ^ ((m + 2).choose 2))⁻¹ *
        TauCeti.qPochhammer (q / a) q (m + 1) :=
  QCalculus.qPochhammer_mul_inv_pow_eq hq0 ha0 (m + 1)

private lemma qPochhammerInf_shift_neg_mul {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (b : ℂ) (m : ℕ) :
    TauCeti.qPochhammer (b * (q ^ (m + 1))⁻¹) q (m + 1) * TauCeti.qPochhammerInf b q =
      TauCeti.qPochhammerInf (b * (q ^ (m + 1))⁻¹) q := by
  have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (b * (q ^ (m + 1))⁻¹) (m + 1)
  have hpow : b * (q ^ (m + 1))⁻¹ * q ^ (m + 1) = b := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m + 1) hq0), mul_one]
  rw [hpow] at h
  exact h.symm

private lemma div_mul_pow_ne_one_of_zpow {q a : ℂ} (ha0 : a ≠ 0)
    (ha : ∀ n : ℤ, a * q ^ n ≠ 1) (k : ℕ) : (q / a) * q ^ k ≠ 1 := by
  intro hk
  have hqak : q ^ (k + 1) = a := by
    rw [pow_succ']
    have h1 := congrArg (· * a) hk
    field_simp [ha0] at h1
    exact h1
  have h2 : a * q ^ (-((k + 1 : ℕ) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, hqak, mul_inv_cancel₀ ha0]
  exact ha (-((k + 1 : ℕ) : ℤ)) h2

private lemma norm_one_sub_div_ge {q a : ℂ} (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℤ, a * q ^ n ≠ 1) :
    ∃ δ > (0 : ℝ), ∀ n : ℕ, δ ≤ ‖1 - (q / a) * q ^ n‖ := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖1 - (q / a) * q ^ n‖) Filter.atTop (nhds 1) := by
    have hqpow : Filter.Tendsto (fun n : ℕ ↦ 1 - (q / a) * q ^ n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1))
    simpa using hqpow.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hpos : ∀ n : ℕ, 0 < ‖1 - (q / a) * q ^ n‖ := fun n ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (div_mul_pow_ne_one_of_zpow ha0 ha n).symm)
  let m : Fin (N + 1) → ℝ := fun k ↦ ‖1 - (q / a) * q ^ (k : ℕ)‖
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hpos k
  refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀, fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (min_le_left _ _).trans (hN n hn).le
  · exact (min_le_right _ _).trans (Finset.inf'_le m (Finset.mem_univ ⟨n, by omega⟩))

private lemma ramanujan_one_psi_one_pos_term_bound
    {q a z : ℂ} (hq1 : ‖q‖ < 1) (r : ℝ) :
    ∃ C > (0 : ℝ), ∀ b ∈ Metric.closedBall (0 : ℂ) r, ∀ n : ℕ,
      ‖TauCeti.qPochhammer a q n * z ^ n * TauCeti.qPochhammerInf (b * q ^ n) q‖ ≤
        C * ‖z‖ ^ n := by
  have hr0 : 0 ≤ max r 0 := le_max_right r 0
  let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) *
    ((1 + max r 0) * Real.exp (‖q‖ * max r 0 / (1 - ‖q‖)))
  refine ⟨C, by positivity, fun b hb n ↦ ?_⟩
  have hbn : ‖b‖ ≤ max r 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact hb.trans (le_max_left r 0)
  have h1 : ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
    QCalculus.norm_qPochhammer_le_exp a hq1 n
  have hbq : ‖b * q ^ n‖ ≤ max r 0 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right hbn (pow_nonneg (norm_nonneg q) n)).trans
      (mul_le_of_le_one_right hr0 (pow_le_one₀ (norm_nonneg q) hq1.le))
  have h2 : ‖TauCeti.qPochhammerInf (b * q ^ n) q‖ ≤
      (1 + max r 0) * Real.exp (‖q‖ * max r 0 / (1 - ‖q‖)) := by
    refine (TauCeti.norm_qPochhammerInf_le hq1 (b * q ^ n)).trans ?_
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    · exact (norm_sub_le 1 (b * q ^ n)).trans (by rw [norm_one]; linarith)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbq (norm_nonneg q)) (sub_pos.mpr hq1).le
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖TauCeti.qPochhammer a q n‖ * ‖z‖ ^ n * ‖TauCeti.qPochhammerInf (b * q ^ n) q‖
      ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * ‖z‖ ^ n *
          ((1 + max r 0) * Real.exp (‖q‖ * max r 0 / (1 - ‖q‖))) := by gcongr
    _ = C * ‖z‖ ^ n := by ring

private lemma qPochhammer_mul_inv_pow_eq_general {q b : ℂ} (hq0 : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (b * (q ^ (m + 1))⁻¹) q (m + 1) =
      (q ^ ((m + 2).choose 2))⁻¹ * ∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b) := by
  have h1 : ∀ j ∈ Finset.range (m + 1),
      1 - b * (q ^ (m + 1))⁻¹ * q ^ j = (q ^ (m + 1 - j))⁻¹ * (q ^ (m + 1 - j) - b) := by
    intro j hj
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hpow : (q ^ (m + 1))⁻¹ * q ^ j = (q ^ (m + 1 - j))⁻¹ := by
      have hm : m + 1 = (m + 1 - j) + j := by omega
      conv_lhs => rw [hm, pow_add, mul_inv, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero j hq0), mul_one]
    rw [mul_assoc, hpow, mul_sub, inv_mul_cancel₀ (pow_ne_zero (m + 1 - j) hq0), mul_comm b]
  rw [TauCeti.qPochhammer_def, Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  have hrev : ∏ j ∈ Finset.range (m + 1), (q ^ (m + 1 - j) - b) =
      ∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b) := by
    refine Finset.prod_nbij' (fun j ↦ m - j) (fun j ↦ m - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      rw [show m + 1 - j = (m - j) + 1 by omega]
  have hqpow : ∏ j ∈ Finset.range (m + 1), (q ^ (m + 1 - j))⁻¹ =
      (q ^ ((m + 2).choose 2))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (n + 1 - j) = (n + 2).choose 2 := by
      have htri : ∀ k : ℕ, 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := fun k ↦ by
        rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega, mul_comm (k + 2)]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ']
        have hstep : ∑ j ∈ Finset.range (n + 1), (n + 1 + 1 - (j + 1)) =
            ∑ j ∈ Finset.range (n + 1), (n + 1 - j) :=
          Finset.sum_congr rfl fun j _ ↦ by omega
        rw [hstep, ih, Nat.sub_zero]
        have h1 := htri n
        have h2 := htri (n + 1)
        nlinarith
    exact hsum m
  rw [hqpow, hrev]

private lemma prod_sub_norm_le {q b : ℂ} (r : ℝ) (hb : ‖b‖ ≤ r) (m : ℕ) :
    ‖∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)‖ ≤
      ∏ j ∈ Finset.range (m + 1), (r + ‖q‖ ^ (j + 1)) := by
  rw [norm_prod]
  gcongr with j _
  calc ‖q ^ (j + 1) - b‖ ≤ ‖q ^ (j + 1)‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ ‖q‖ ^ (j + 1) + r := by rw [norm_pow]; gcongr
    _ = r + ‖q‖ ^ (j + 1) := add_comm _ _

private lemma ramanujan_one_psi_one_neg_term_bound
    {q a z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) (ha0 : a ≠ 0)
    (ha : ∀ n : ℤ, a * q ^ n ≠ 1) {r : ℝ} (hr_pos : 0 < r) :
    ∃ C > (0 : ℝ), ∀ b ∈ Metric.closedBall (0 : ℂ) r, ∀ m : ℕ,
      ‖(TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ *
          (z ^ (m + 1))⁻¹ *
          (TauCeti.qPochhammer (b * (q ^ (m + 1))⁻¹) q (m + 1) *
            TauCeti.qPochhammerInf b q)‖ ≤
        C * (r / (‖a‖ * ‖z‖)) ^ (m + 1) := by
  have ha_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ div_mul_pow_ne_one_of_zpow ha0 ha k
  have hden_lb : ∃ δ > (0 : ℝ), ∀ m : ℕ, δ ≤ ‖TauCeti.qPochhammer (q / a) q (m + 1)‖ := by
    have htend : Filter.Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer (q / a) q (m + 1)‖)
        Filter.atTop (nhds ‖TauCeti.qPochhammerInf (q / a) q‖) :=
      ((TauCeti.tendsto_qPochhammer hq1 (q / a)).comp (Filter.tendsto_add_atTop_nat 1)).norm
    have hinf_pos : 0 < ‖TauCeti.qPochhammerInf (q / a) q‖ := norm_pos_iff.mpr ha_inf
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (lt_mem_nhds (half_lt_self hinf_pos)))
    have hm_pos : ∀ m : ℕ, 0 < ‖TauCeti.qPochhammer (q / a) q (m + 1)‖ := fun m ↦
      norm_pos_iff.mpr (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦
        div_mul_pow_ne_one_of_zpow ha0 ha k)
    let fN : Fin (N + 1) → ℝ := fun k ↦ ‖TauCeti.qPochhammer (q / a) q (k + 1)‖
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fN
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hm_pos k
    refine ⟨min (‖TauCeti.qPochhammerInf (q / a) q‖ / 2) δ₀,
      lt_min (half_pos hinf_pos) hδ₀, fun m ↦ ?_⟩
    rcases le_or_gt N m with hm | hm
    · exact (min_le_left _ _).trans (hN m hm).le
    · exact (min_le_right _ _).trans (Finset.inf'_le fN (Finset.mem_univ ⟨m, by omega⟩))
  obtain ⟨δ, hδ_pos, hδ⟩ := hden_lb
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq1
  let Kinf : ℝ := Real.exp (‖q‖ / (r * (1 - ‖q‖)))
  let Kb : ℝ := (1 + r) * Real.exp (‖q‖ * r / (1 - ‖q‖))
  let C : ℝ := Kinf * Kb / δ
  refine ⟨C, by positivity, fun b hb m ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hb_inf : ‖TauCeti.qPochhammerInf b q‖ ≤ Kb := by
    refine (TauCeti.norm_qPochhammerInf_le hq1 b).trans ?_
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    · exact (norm_sub_le 1 b).trans (by rw [norm_one]; linarith)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (norm_nonneg q)) h1q.le
  have hprod_bound : ‖∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)‖ ≤
      r ^ (m + 1) * Kinf := by
    refine (prod_sub_norm_le r hb m).trans ?_
    have hfac : ∀ j : ℕ, r + ‖q‖ ^ (j + 1) ≤ r * Real.exp (‖q‖ ^ (j + 1) / r) := fun j ↦ by
      calc r + ‖q‖ ^ (j + 1) = r * (1 + ‖q‖ ^ (j + 1) / r) := by field_simp [hr_pos.ne']
        _ ≤ r * Real.exp (‖q‖ ^ (j + 1) / r) := by
            gcongr; linarith [Real.add_one_le_exp (‖q‖ ^ (j + 1) / r)]
    calc ∏ j ∈ Finset.range (m + 1), (r + ‖q‖ ^ (j + 1))
        ≤ ∏ j ∈ Finset.range (m + 1), (r * Real.exp (‖q‖ ^ (j + 1) / r)) := by
          gcongr with j _; exact hfac j
      _ = r ^ (m + 1) * Real.exp (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ (j + 1) / r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
      _ ≤ r ^ (m + 1) * Kinf := by
          dsimp only [Kinf]
          gcongr
          rw [← Finset.sum_div, mul_comm r (1 - ‖q‖), ← div_div]
          refine div_le_div_of_nonneg_right ?_ hr_pos.le
          calc ∑ j ∈ Finset.range (m + 1), ‖q‖ ^ (j + 1)
              = ‖q‖ * ∑ j ∈ Finset.range (m + 1), ‖q‖ ^ j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
            _ ≤ ‖q‖ * ∑' j : ℕ, ‖q‖ ^ j := by
                gcongr
                exact (summable_geometric_of_lt_one (norm_nonneg q) hq1).sum_le_tsum _
                  fun j _ ↦ pow_nonneg (norm_nonneg q) j
            _ = ‖q‖ / (1 - ‖q‖) := by
                rw [tsum_geometric_of_lt_one (norm_nonneg q) hq1, div_eq_mul_inv]
  have halg : (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ *
        (z ^ (m + 1))⁻¹ *
        (TauCeti.qPochhammer (b * (q ^ (m + 1))⁻¹) q (m + 1) *
          TauCeti.qPochhammerInf b q) =
      ((-1 : ℂ) ^ (m + 1) * a ^ (m + 1) * z ^ (m + 1) *
        TauCeti.qPochhammer (q / a) q (m + 1))⁻¹ *
        ((∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)) *
          TauCeti.qPochhammerInf b q) := by
    rw [qPochhammer_mul_inv_pow_eq' hq0 ha0 m, qPochhammer_mul_inv_pow_eq_general hq0 m]
    have hqp : (q ^ ((m + 2).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
    field_simp [hqp, pow_ne_zero (m + 1) ha0, pow_ne_zero (m + 1) hz0]
  simp only [halg, norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hden_le : (‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) * δ) ≤
      ‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) * ‖TauCeti.qPochhammer (q / a) q (m + 1)‖ := by
    gcongr; exact hδ m
  have hden_inv : (‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) *
        ‖TauCeti.qPochhammer (q / a) q (m + 1)‖)⁻¹ ≤
      (‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) * δ)⁻¹ :=
    inv_anti₀ (by positivity) hden_le
  calc (‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) * ‖TauCeti.qPochhammer (q / a) q (m + 1)‖)⁻¹ *
        (‖∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)‖ * ‖TauCeti.qPochhammerInf b q‖)
      ≤ (‖a‖ ^ (m + 1) * ‖z‖ ^ (m + 1) * δ)⁻¹ * (r ^ (m + 1) * Kinf * Kb) := by
        gcongr
    _ = C * (r / (‖a‖ * ‖z‖)) ^ (m + 1) := by
        rw [div_pow, mul_pow]
        dsimp only [C]
        field_simp [norm_ne_zero_iff.mpr ha0, norm_ne_zero_iff.mpr hz0, hδ_pos.ne']

/-- Analytic Ramanujan ${}_1\psi_1$ bilateral summation (cleared of $(b; q)_\infty$ poles): for
`q, a, z, b : ℂ` with `0 < ‖q‖`, `‖q‖ < 1`, `‖z‖ < 1`, `‖b‖ < ‖a * z‖`, `a ≠ 0`, and
`∀ n : ℤ, a * q ^ n ≠ 1`,
$$\sum_{n = 0}^\infty (a; q)_n z^n (b q^n; q)_\infty
  + \sum_{m = 0}^\infty \frac{(b q^{-(m+1)}; q)_{m+1} (b; q)_\infty}{(a q^{-(m+1)}; q)_{m+1}
    z^{m+1}}
  = \frac{(q; q)_\infty (b/a; q)_\infty (a z; q)_\infty (q/(a z); q)_\infty}
    {(q/a; q)_\infty (z; q)_\infty (b/(a z); q)_\infty}.$$ -/
theorem tsum_ramanujan_one_psi_one_cleared {q a z b : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hz1 : ‖z‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n : ℤ, a * q ^ n ≠ 1) (hb : ‖b‖ < ‖a * z‖) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n * z ^ n * TauCeti.qPochhammerInf (b * q ^ n) q) +
        (∑' m : ℕ, (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ * (z ^ (m + 1))⁻¹ *
          TauCeti.qPochhammerInf (b * (q ^ (m + 1))⁻¹) q) =
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q) /
        (TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf z q *
          TauCeti.qPochhammerInf (b / (a * z)) q) := by
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have haz_pos : 0 < ‖a * z‖ := (norm_nonneg b).trans_lt hb
  have haz0 : a * z ≠ 0 := norm_pos_iff.mp haz_pos
  have hz0 : z ≠ 0 := right_ne_zero_of_mul haz0
  have hU_open : IsOpen (Metric.ball (0 : ℂ) ‖a * z‖) := Metric.isOpen_ball
  have hU_pre : IsPreconnected (Metric.ball (0 : ℂ) ‖a * z‖) :=
    (convex_ball (0 : ℂ) ‖a * z‖).isPreconnected
  let fPos : ℕ → ℂ → ℂ := fun n w ↦
    TauCeti.qPochhammer a q n * z ^ n * TauCeti.qPochhammerInf (w * q ^ n) q
  let fNeg : ℕ → ℂ → ℂ := fun m w ↦
    (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ * (z ^ (m + 1))⁻¹ *
      TauCeti.qPochhammerInf (w * (q ^ (m + 1))⁻¹) q
  let F : ℂ → ℂ := fun w ↦ (∑' n : ℕ, fPos n w) + (∑' m : ℕ, fNeg m w)
  let G : ℂ → ℂ := fun w ↦
    (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q *
        TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q) /
      (TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (w / (a * z)) q)
  have hfPos_diff : ∀ n : ℕ, Differentiable ℂ (fPos n) := fun n ↦
    ((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.mul_const (q ^ n))).const_mul _
  have hfNeg_diff : ∀ m : ℕ, Differentiable ℂ (fNeg m) := fun m ↦
    ((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.mul_const (q ^ (m + 1))⁻¹)).const_mul _
  have hfPos_loc : TendstoLocallyUniformlyOn (fun N w ↦ ∑ n ∈ Finset.range N, fPos n w)
      (fun w ↦ ∑' n : ℕ, fPos n w) Filter.atTop (Metric.ball (0 : ℂ) ‖a * z‖) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
    intro K _ hK
    obtain ⟨r, hKr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, _, hC⟩ := ramanujan_one_psi_one_pos_term_bound hq1 (max r 0)
    have hu : Summable fun n : ℕ ↦ C * ‖z‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left C
    exact tendstoUniformlyOn_tsum_nat hu fun n w hw ↦
      hC w (Metric.closedBall_subset_closedBall (le_max_left r 0) (hKr hw)) n
  have hfNeg_loc : TendstoLocallyUniformlyOn (fun M w ↦ ∑ m ∈ Finset.range M, fNeg m w)
      (fun w ↦ ∑' m : ℕ, fNeg m w) Filter.atTop (Metric.ball (0 : ℂ) ‖a * z‖) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    · obtain ⟨w₀, hw₀K, hw₀_max⟩ :=
        hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < ‖a * z‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hKU hw₀K
      let r : ℝ := max ‖w₀‖ (‖a * z‖ / 2)
      have hr_pos : 0 < r := lt_max_of_lt_right (half_pos haz_pos)
      have hr_lt : r < ‖a * z‖ := max_lt hw₀_lt (half_lt_self haz_pos)
      obtain ⟨C, _, hC⟩ :=
        ramanujan_one_psi_one_neg_term_bound hqne0 hq1 hz0 ha0 ha hr_pos
      have hratio : r / (‖a‖ * ‖z‖) < 1 := by
        rw [div_lt_one (by positivity), ← norm_mul]
        exact hr_lt
      have hu : Summable fun m : ℕ ↦ C * (r / (‖a‖ * ‖z‖)) ^ (m + 1) :=
        ((summable_geometric_of_lt_one (by positivity) hratio).comp_injective
          Nat.succ_injective).mul_left C
      refine tendstoUniformlyOn_tsum_nat hu fun m w hw ↦ ?_
      have hwb : w ∈ Metric.closedBall (0 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hw₀_max hw).trans (le_max_left _ _)
      dsimp only [fNeg]
      rw [← qPochhammerInf_shift_neg_mul hqne0 hq1 w m]
      exact hC w hwb m
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ‖a * z‖) := by
    have h1 : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, fPos n w) (Metric.ball (0 : ℂ) ‖a * z‖) :=
      hfPos_loc.differentiableOn
        (Filter.Eventually.of_forall fun N ↦
          (Differentiable.fun_sum fun n _ ↦ hfPos_diff n).differentiableOn)
        hU_open
    have h2 : DifferentiableOn ℂ (fun w ↦ ∑' m : ℕ, fNeg m w) (Metric.ball (0 : ℂ) ‖a * z‖) :=
      hfNeg_loc.differentiableOn
        (Filter.Eventually.of_forall fun M ↦
          (Differentiable.fun_sum fun m _ ↦ hfNeg_diff m).differentiableOn)
        hU_open
    exact h1.add h2
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) ‖a * z‖) := by
    have hnum : DifferentiableOn ℂ (fun w ↦
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q)
        (Metric.ball (0 : ℂ) ‖a * z‖) := by
      refine Differentiable.differentiableOn ?_
      exact ((((TauCeti.differentiable_qPochhammerInf_left hq1).comp
        (differentiable_id.div_const a)).const_mul _).mul_const _).mul_const _
    have hden : DifferentiableOn ℂ (fun w ↦
        TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf z q *
          TauCeti.qPochhammerInf (w / (a * z)) q)
        (Metric.ball (0 : ℂ) ‖a * z‖) := by
      refine Differentiable.differentiableOn ?_
      exact ((TauCeti.differentiable_qPochhammerInf_left hq1).comp
        (differentiable_id.div_const (a * z))).const_mul _
    refine hnum.div hden fun w hw ↦ ?_
    have hqa_ne : TauCeti.qPochhammerInf (q / a) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ div_mul_pow_ne_one_of_zpow ha0 ha k
    have hz_ne : TauCeti.qPochhammerInf z q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz1
    have hwaz : ‖w / (a * z)‖ < 1 := by
      rw [norm_div, div_lt_one haz_pos]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    exact mul_ne_zero (mul_ne_zero hqa_ne hz_ne)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hwaz)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) ‖a * z‖) :=
    hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ‖a * z‖) :=
    hG_diff.analyticOnNhd hU_open
  have heq_pow : ∀ k : ℕ, ‖q ^ (k + 1)‖ < ‖a * z‖ → F (q ^ (k + 1)) = G (q ^ (k + 1)) := by
    intro k hk_lt
    have hneg_zero : ∀ m : ℕ, k ≤ m → fNeg m (q ^ (k + 1)) = 0 := fun m hm ↦ by
      dsimp only [fNeg]
      have hsub : q ^ (k + 1) * (q ^ (m + 1))⁻¹ = (q ^ (m - k))⁻¹ := by
        have hmk : m + 1 = (m - k) + (k + 1) := by omega
        rw [hmk, pow_add q (m - k) (k + 1), mul_inv, mul_comm (q ^ (m - k))⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (k + 1) hqne0), one_mul]
      rw [hsub]
      have hzero : TauCeti.qPochhammerInf ((q ^ (m - k))⁻¹) q = 0 := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q ^ (m - k))⁻¹ (m - k)]
        rw [inv_mul_cancel₀ (pow_ne_zero _ hqne0), TauCeti.qPochhammerInf_one_left, mul_zero]
      rw [hzero, mul_zero]
    have hneg_sum : ∑' m : ℕ, fNeg m (q ^ (k + 1)) =
        ∑ m ∈ Finset.range k, fNeg m (q ^ (k + 1)) :=
      tsum_eq_sum fun m hm ↦ hneg_zero m (by rw [Finset.mem_range] at hm; omega)
    have hqinf_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 := fun r ↦
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 r
    have ha_fin_ne : ∀ r : ℕ, TauCeti.qPochhammer (a * (q ^ r)⁻¹) q r ≠ 0 := fun r ↦ by
      refine TauCeti.qPochhammer_ne_zero_iff.mpr fun s _ h0 ↦ ?_
      have : a * q ^ ((s : ℤ) - (r : ℤ)) = 1 := by
        rw [zpow_sub₀ hqne0, zpow_natCast, zpow_natCast]
        calc a * (q ^ s / q ^ r) = a * (q ^ r)⁻¹ * q ^ s := by ring
          _ = 1 := h0
      exact ha ((s : ℤ) - r) this
    have ha_fin_ne_div : ∀ r : ℕ, TauCeti.qPochhammer (a / q ^ r) q r ≠ 0 := fun r ↦ by
      rw [div_eq_mul_inv]; exact ha_fin_ne r
    let Ck : ℂ := TauCeti.qPochhammerInf q q * (TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k)⁻¹ *
      (z ^ k)⁻¹
    let term : ℕ → ℂ := fun j ↦
      TauCeti.qPochhammer (a * (q ^ k)⁻¹) q j / TauCeti.qPochhammer q q j * z ^ j
    have hpos_rew : ∀ n : ℕ, fPos n (q ^ (k + 1)) = Ck * term (n + k) := fun n ↦ by
      dsimp only [fPos, Ck, term]
      have hqpow : q ^ (k + 1) * q ^ n = q ^ (n + k + 1) := by ring
      rw [hqpow]
      have hqinf_split : TauCeti.qPochhammerInf q q =
          TauCeti.qPochhammer q q (n + k) * TauCeti.qPochhammerInf (q ^ (n + k + 1)) q := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 q (n + k)]
        congr 1; rw [pow_succ']
      have ha_add : TauCeti.qPochhammer (a * (q ^ k)⁻¹) q (n + k) =
          TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k * TauCeti.qPochhammer a q n := by
        rw [add_comm n k, TauCeti.qPochhammer_add]
        congr 1
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hqne0), mul_one]
      rw [hqinf_split, ha_add, pow_add z n k]
      field_simp [hqinf_ne (n + k), ha_fin_ne k, ha_fin_ne_div k, pow_ne_zero k hz0]
    have hneg_rew : ∀ m ∈ Finset.range k,
        fNeg m (q ^ (k + 1)) = Ck * term (k - (m + 1)) := fun m hm ↦ by
      rw [Finset.mem_range] at hm
      dsimp only [fNeg, Ck, term]
      set j : ℕ := k - (m + 1)
      have hjk : j + (m + 1) = k := by omega
      have hqpow : q ^ (k + 1) * (q ^ (m + 1))⁻¹ = q ^ (j + 1) := by
        have h1 : k + 1 = (j + 1) + (m + 1) := by omega
        rw [h1, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (m + 1) hqne0), mul_one]
      have hqinf_split : TauCeti.qPochhammerInf q q =
          TauCeti.qPochhammer q q j * TauCeti.qPochhammerInf (q ^ (j + 1)) q := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 q j]
        congr 1; rw [pow_succ']
      have ha_add : TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k =
          TauCeti.qPochhammer (a * (q ^ k)⁻¹) q j *
            TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) := by
        rw [← hjk, TauCeti.qPochhammer_add]
        congr 2
        rw [pow_add, mul_inv, mul_comm (q ^ j)⁻¹, mul_assoc, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero j hqne0), mul_one]
      have hzne : z ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hz0
      have ha_j_ne : TauCeti.qPochhammer (a * (q ^ k)⁻¹) q j ≠ 0 := by
        have := ha_fin_ne k
        rw [ha_add] at this
        exact left_ne_zero_of_mul this
      have ha_j_ne_div : TauCeti.qPochhammer (a / q ^ k) q j ≠ 0 := by
        rwa [div_eq_mul_inv]
      have ha_m_ne : TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) ≠ 0 := by
        have := ha_fin_ne k
        rw [ha_add] at this
        exact right_ne_zero_of_mul this
      have ha_m_ne_div : TauCeti.qPochhammer (a / q ^ (m + 1)) q (m + 1) ≠ 0 := by
        rwa [div_eq_mul_inv]
      have hz_split : z ^ k = z ^ j * z ^ (m + 1) := by rw [← pow_add, hjk]
      rw [hqpow, hqinf_split, ha_add, hz_split]
      field_simp [hqinf_ne j, ha_fin_ne k, ha_j_ne, ha_j_ne_div, ha_m_ne, ha_m_ne_div,
        hzne, pow_ne_zero j hz0]
    have hneg_sum_rew : ∑ m ∈ Finset.range k, fNeg m (q ^ (k + 1)) =
        ∑ j ∈ Finset.range k, Ck * term j := by
      rw [Finset.sum_congr rfl hneg_rew]
      refine Finset.sum_nbij' (fun m ↦ k - (m + 1)) (fun j ↦ k - (j + 1)) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro m hm; simp only [Finset.mem_range] at hm; omega
      · intro j hj; simp only [Finset.mem_range] at hj; omega
      · intro _ _; rfl
    have hsum_term : Summable term := QCalculus.summable_qBinomial_term (a * (q ^ k)⁻¹) hq1 hz1
    have hsum_pos : (∑' n : ℕ, fPos n (q ^ (k + 1))) = Ck * ∑' n : ℕ, term (n + k) := by
      simp_rw [hpos_rew]; exact tsum_mul_left
    have hF_eq : F (q ^ (k + 1)) = Ck * ∑' j : ℕ, term j := by
      dsimp only [F]
      rw [hsum_pos, hneg_sum, hneg_sum_rew, ← Finset.mul_sum, ← mul_add, add_comm,
        hsum_term.sum_add_tsum_nat_add k]
    have hqbin : ∑' j : ℕ, term j =
        TauCeti.qPochhammerInf (a * (q ^ k)⁻¹ * z) q / TauCeti.qPochhammerInf z q :=
      QCalculus.tsum_qBinomial (a * (q ^ k)⁻¹) hq1 hz1
    rw [hF_eq, hqbin]
    dsimp only [Ck, G]
    have haz_split : TauCeti.qPochhammerInf (a * z * (q ^ k)⁻¹) q =
        TauCeti.qPochhammer (a * z * (q ^ k)⁻¹) q k * TauCeti.qPochhammerInf (a * z) q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (a * z * (q ^ k)⁻¹) k
      rw [mul_assoc (a * z), inv_mul_cancel₀ (pow_ne_zero k hqne0), mul_one] at h
      exact h
    have ha_rev := QCalculus.qPochhammer_mul_inv_pow_eq hqne0 ha0 k
    have haz_rev := QCalculus.qPochhammer_mul_inv_pow_eq hqne0 haz0 k
    have hqa_split : TauCeti.qPochhammerInf (q / a) q =
        TauCeti.qPochhammer (q / a) q k * TauCeti.qPochhammerInf (q ^ (k + 1) / a) q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q / a) k
      rwa [show (q / a) * q ^ k = q ^ (k + 1) / a by rw [pow_succ']; ring] at h
    have hqaz_split : TauCeti.qPochhammerInf (q / (a * z)) q =
        TauCeti.qPochhammer (q / (a * z)) q k *
          TauCeti.qPochhammerInf (q ^ (k + 1) / (a * z)) q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q / (a * z)) k
      rwa [show (q / (a * z)) * q ^ k = q ^ (k + 1) / (a * z) by rw [pow_succ']; ring] at h
    have hqa_fin_ne : TauCeti.qPochhammer (q / a) q k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha_rev
      exact ha_fin_ne k ha_rev
    have hqa_inf_ne : TauCeti.qPochhammerInf (q / a) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq1 fun m ↦ div_mul_pow_ne_one_of_zpow ha0 ha m
    have hqaz_inf_ne : TauCeti.qPochhammerInf (q ^ (k + 1) / (a * z)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 <| by
        rw [norm_div, div_lt_one haz_pos]
        exact hk_lt
    have hz_inf_ne : TauCeti.qPochhammerInf z q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz1
    have hassoc : a * (q ^ k)⁻¹ * z = a * z * (q ^ k)⁻¹ := by ring
    rw [hassoc, haz_split, haz_rev, ha_rev, hqa_split, hqaz_split]
    have hqp_ne : (q ^ ((k + 1).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hqne0)
    have hm1_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hqinf_qa_ne : TauCeti.qPochhammerInf (q ^ (k + 1) / a) q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hqa_split
      exact hqa_inf_ne hqa_split
    rw [mul_pow a z k]
    field_simp [ha_fin_ne k, hqa_fin_ne, hqa_inf_ne, hqinf_qa_ne, hqaz_inf_ne, hz_inf_ne,
      pow_ne_zero k ha0, pow_ne_zero k hz0, hqp_ne, hm1_ne]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    have hpow_tend : Filter.Tendsto (fun k : ℕ ↦ q ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp (Filter.tendsto_add_atTop_nat 1)
    have hev_lt : ∀ᶠ k : ℕ in Filter.atTop, ‖q ^ (k + 1)‖ < ‖a * z‖ :=
      hpow_tend.norm.eventually (gt_mem_nhds (by simpa using haz_pos))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_lt
    have hseq : Filter.Tendsto (fun k : ℕ ↦ q ^ (k + N + 1)) Filter.atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp
        (Filter.tendsto_add_atTop_nat (N + 1)), ?_⟩
      exact Filter.Eventually.of_forall fun k ↦ pow_ne_zero _ hqne0
    rw [Filter.Frequently]
    intro hne
    obtain ⟨k, hk⟩ := (hseq.eventually hne).exists
    exact hk (heq_pow (k + N) (by simpa only [add_assoc] using hN (k + N) (Nat.le_add_left N k)))
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ‖a * z‖ :=
    Metric.mem_ball_self haz_pos
  have hb_mem : b ∈ Metric.ball (0 : ℂ) ‖a * z‖ := by
    simpa [Metric.mem_ball, dist_zero_right] using hb
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre h0_mem hfreq hb_mem

/-- Analytic **Jordan--Kronecker bilateral Lambert identity** (split positive and negative tails):
for `q, a, z : ℂ` with `0 < ‖q‖`, `‖q‖ < ‖z‖`, `‖z‖ < 1`, `a ≠ 0`, and `∀ n : ℤ, a * q ^ n ≠ 1`,
$$\sum_{n = 0}^\infty \frac{z^n}{1 - a q^n}
  - \sum_{m = 0}^\infty \frac{(q/z)^{m+1}}{a(1 - (q/a) q^m)}
  = \frac{(q; q)_\infty^2 (a z; q)_\infty (q/(a z); q)_\infty}
    {(a; q)_\infty (q/a; q)_\infty (z; q)_\infty (q/z; q)_\infty}.$$ -/
theorem tsum_jordanKronecker_split {q a z : ℂ} (hq0 : 0 < ‖q‖) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, a * q ^ n ≠ 1) :
    (∑' n : ℕ, z ^ n / (1 - a * q ^ n)) -
        (∑' m : ℕ, (q / z) ^ (m + 1) / (a * (1 - (q / a) * q ^ m))) =
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
          TauCeti.qPochhammerInf (q / (a * z)) q) /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hq0.trans hqz)
  have hb : ‖a * q‖ < ‖a * z‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hqz (norm_pos_iff.mpr ha0)
  have hpsi := tsum_ramanujan_one_psi_one_cleared hq0 hq1 hz1 ha0 ha hb
  have ha_inf_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k hk ↦ ha k (by simpa using hk)
  have ha_fin_ne : ∀ m : ℕ, TauCeti.qPochhammer (a * (q ^ m)⁻¹) q m ≠ 0 := fun m ↦ by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun s _ h0 ↦ ?_
    have : a * q ^ ((s : ℤ) - (m : ℤ)) = 1 := by
      rw [zpow_sub₀ hqne0, zpow_natCast, zpow_natCast]
      calc a * (q ^ s / q ^ m) = a * (q ^ m)⁻¹ * q ^ s := by ring
        _ = 1 := h0
    exact ha ((s : ℤ) - m) this
  have hpos_term : ∀ n : ℕ,
      TauCeti.qPochhammer a q n * z ^ n * TauCeti.qPochhammerInf (a * q * q ^ n) q =
        TauCeti.qPochhammerInf a q * (z ^ n / (1 - a * q ^ n)) := fun n ↦ by
    have hsplit : TauCeti.qPochhammerInf a q =
        TauCeti.qPochhammer a q n *
          ((1 - a * q ^ n) * TauCeti.qPochhammerInf (a * q * q ^ n) q) := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 a n,
        TauCeti.qPochhammerInf_eq_mul_shift hq1 (a * q ^ n)]
      ring_nf
    have h1n : 1 - a * q ^ n ≠ 0 := sub_ne_zero.mpr (by simpa using (ha (n : ℤ)).symm)
    rw [hsplit]
    field_simp [h1n]
  have hneg_term : ∀ m : ℕ,
      (TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1))⁻¹ * (z ^ (m + 1))⁻¹ *
          TauCeti.qPochhammerInf (a * q * (q ^ (m + 1))⁻¹) q =
        -(TauCeti.qPochhammerInf a q *
          ((q / z) ^ (m + 1) / (a * (1 - (q / a) * q ^ m)))) := fun m ↦ by
    have hq_cancel : a * q * (q ^ (m + 1))⁻¹ = a * (q ^ m)⁻¹ := by
      rw [pow_succ']; field_simp [hqne0, pow_ne_zero m hqne0]
    have hsplit_inf : TauCeti.qPochhammerInf (a * (q ^ m)⁻¹) q =
        TauCeti.qPochhammer (a * (q ^ m)⁻¹) q m * TauCeti.qPochhammerInf a q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (a * (q ^ m)⁻¹) m
      rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hqne0), mul_one] at h
    have hsplit_fin : TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) =
        (1 - a * (q ^ (m + 1))⁻¹) * TauCeti.qPochhammer (a * (q ^ m)⁻¹) q m := by
      rw [TauCeti.qPochhammer_succ_left]
      congr 2
      rw [pow_succ']
      field_simp [hqne0, pow_ne_zero m hqne0]
    have h1m : 1 - (q / a) * q ^ m ≠ 0 :=
      sub_ne_zero.mpr (div_mul_pow_ne_one_of_zpow ha0 ha m).symm
    have hfac : 1 - a * (q ^ (m + 1))⁻¹ = -(a * (q ^ (m + 1))⁻¹) * (1 - (q / a) * q ^ m) := by
      rw [pow_succ']; field_simp [ha0, hqne0, pow_ne_zero m hqne0]; ring
    have ha_fin_ne' : TauCeti.qPochhammer (a / q ^ m) q m ≠ 0 := by
      rw [div_eq_mul_inv]; exact ha_fin_ne m
    have ha_sub_ne : a - q * q ^ m ≠ 0 := by
      intro h0
      apply h1m
      have h1 : q * q ^ m = a := by linear_combination -h0
      rw [div_mul_eq_mul_div, h1, div_self ha0, sub_self]
    rw [hq_cancel, hsplit_inf, hsplit_fin, hfac, div_pow]
    field_simp [ha_fin_ne m, ha_fin_ne', ha0, h1m, ha_sub_ne,
      pow_ne_zero (m + 1) hz0, pow_ne_zero (m + 1) hqne0]
  simp_rw [hpos_term, hneg_term] at hpsi
  rw [tsum_mul_left, tsum_neg, tsum_mul_left, ← sub_eq_add_neg, ← mul_sub] at hpsi
  have h1 : TauCeti.qPochhammerInf a q *
      ((∑' n : ℕ, z ^ n / (1 - a * q ^ n)) -
        ∑' m : ℕ, (q / z) ^ (m + 1) / (a * (1 - (q / a) * q ^ m))) =
      TauCeti.qPochhammerInf a q *
        ((TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
            TauCeti.qPochhammerInf (q / (a * z)) q) /
          (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
            TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q)) := by
    rw [hpsi]
    have ha_div : a * q / a = q := mul_div_cancel_left₀ q ha0
    have haz_div : a * q / (a * z) = q / z := by field_simp [ha0, hz0]
    rw [ha_div, haz_div]
    field_simp [ha_inf_ne]
  exact mul_left_cancel₀ ha_inf_ne h1

/-- Summability (and absolute summability) of the bilateral Jordan--Kronecker Lambert series
$\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}$ for $0 < \lVert q \rVert < \lVert z \rVert < 1$,
$a \ne 0$, and $a q^n \ne 1$ for all $n \in \mathbb{Z}$. -/
theorem summable_norm_jordanKronecker {q a z : ℂ} (hq0 : 0 < ‖q‖) (hqz : ‖q‖ < ‖z‖)
    (hz1 : ‖z‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n : ℤ, a * q ^ n ≠ 1) :
    Summable fun n : ℤ ↦ ‖z ^ n / (1 - a * q ^ n)‖ := by
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have hqz_lt : ‖q / z‖ < 1 := by
    rw [norm_div, div_lt_one (hq0.trans hqz)]; exact hqz
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hq0.trans hqz)
  obtain ⟨δpos, hδpos, hlb_pos⟩ : ∃ δ > (0 : ℝ), ∀ n : ℕ, δ ≤ ‖1 - a * q ^ n‖ := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖1 - a * q ^ n‖) Filter.atTop (nhds 1) := by
      have hqpow : Filter.Tendsto (fun n : ℕ ↦ 1 - a * q ^ n) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1))
      simpa using hqpow.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hpos : ∀ n : ℕ, 0 < ‖1 - a * q ^ n‖ := fun n ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using (ha (n : ℤ)).symm))
    let fN : Fin (N + 1) → ℝ := fun k ↦ ‖1 - a * q ^ (k : ℕ)‖
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fN
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hpos k
    refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀, fun n ↦ ?_⟩
    rcases le_or_gt N n with hn | hn
    · exact (min_le_left _ _).trans (hN n hn).le
    · exact (min_le_right _ _).trans (Finset.inf'_le fN (Finset.mem_univ ⟨n, by omega⟩))
  obtain ⟨δneg, hδneg, hlb_neg⟩ := norm_one_sub_div_ge hq1 ha0 ha
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left δpos⁻¹).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [zpow_natCast, norm_div, norm_pow, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδpos (hlb_pos n)) (pow_nonneg (norm_nonneg z) n)
  · rw [← summable_nat_add_iff 1]
    refine (((summable_geometric_of_lt_one (norm_nonneg _) hqz_lt).comp_injective
      Nat.succ_injective).mul_left (‖a‖⁻¹ * δneg⁻¹)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hrew : z ^ (-((m + 1 : ℕ) : ℤ)) / (1 - a * q ^ (-((m + 1 : ℕ) : ℤ))) =
        -((q / z) ^ (m + 1) / (a * (1 - (q / a) * q ^ m))) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, pow_succ']
      field_simp [ha0, hqne0, pow_ne_zero m hqne0, pow_ne_zero (m + 1) hz0]
      rw [pow_succ', show q * q ^ m - a = -(a - q * q ^ m) by ring, div_neg]
    rw [hrew, norm_neg, norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_inv,
      mul_comm (‖q / z‖ ^ (m + 1))]
    calc (‖a‖⁻¹ * ‖1 - (q / a) * q ^ m‖⁻¹) * ‖q / z‖ ^ (m + 1)
        ≤ (‖a‖⁻¹ * δneg⁻¹) * ‖q / z‖ ^ (m + 1) := by
          gcongr
          exact hlb_neg m
      _ = ‖a‖⁻¹ * δneg⁻¹ * ‖q / z‖ ^ (m + 1) := by ring

/-- Bilateral `ℤ`-sum form of the analytic **Jordan--Kronecker bilateral Lambert identity**:
for `q, a, z : ℂ` with `0 < ‖q‖ < ‖z‖ < 1`, `a ≠ 0`, and `∀ n : ℤ, a * q ^ n ≠ 1`,
$$\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}
  = \frac{(q; q)_\infty^2 (a z; q)_\infty (q/(a z); q)_\infty}
    {(a; q)_\infty (q/a; q)_\infty (z; q)_\infty (q/z; q)_\infty}.$$ -/
theorem tsum_jordanKronecker {q a z : ℂ} (hq0 : 0 < ‖q‖) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, a * q ^ n ≠ 1) :
    (∑' n : ℤ, z ^ n / (1 - a * q ^ n)) =
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
          TauCeti.qPochhammerInf (q / (a * z)) q) /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hq0.trans hqz)
  have hs := (summable_norm_jordanKronecker hq0 hqz hz1 ha0 ha).of_norm
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun | Sum.inl n => (n : ℤ) | Sum.inr m => -((m + 1 : ℕ) : ℤ)
      invFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc m => Sum.inr m
      left_inv := by rintro (n | m) <;> rfl
      right_inv := by rintro (n | m) <;> rfl }
  have hse : Summable (fun p : ℕ ⊕ ℕ ↦ z ^ (e p) / (1 - a * q ^ (e p))) :=
    e.summable_iff.mpr hs
  have hsl : Summable fun n : ℕ ↦ z ^ (e (Sum.inl n)) / (1 - a * q ^ (e (Sum.inl n))) :=
    hse.comp_injective Sum.inl_injective
  have hsr : Summable fun m : ℕ ↦ z ^ (e (Sum.inr m)) / (1 - a * q ^ (e (Sum.inr m))) :=
    hse.comp_injective Sum.inr_injective
  rw [← e.tsum_eq, hsl.tsum_sum hsr]
  have hl : (∑' n : ℕ, z ^ (e (Sum.inl n)) / (1 - a * q ^ (e (Sum.inl n)))) =
      ∑' n : ℕ, z ^ n / (1 - a * q ^ n) := tsum_congr fun n ↦ by simp [e]
  have hr : (∑' m : ℕ, z ^ (e (Sum.inr m)) / (1 - a * q ^ (e (Sum.inr m)))) =
      -(∑' m : ℕ, (q / z) ^ (m + 1) / (a * (1 - (q / a) * q ^ m))) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    change z ^ (-((m + 1 : ℕ) : ℤ)) / (1 - a * q ^ (-((m + 1 : ℕ) : ℤ))) = _
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, pow_succ']
    field_simp [ha0, hqne0, pow_ne_zero m hqne0, pow_ne_zero (m + 1) hz0]
    rw [pow_succ', show q * q ^ m - a = -(a - q * q ^ m) by ring, div_neg]
  rw [hl, hr, ← sub_eq_add_neg]
  exact tsum_jordanKronecker_split hq0 hqz hz1 ha0 ha

/-- **Andrews--Bressoud $p$-dissection identity**: for `q : ℂ` with
`0 < ‖q‖ < 1` and natural numbers `p, t, r, s` with `0 < p`, `0 < r`, `r < t`, `0 < s`, `s < t`,
$$\frac{(q^t, q^t, q^{r+s}, q^{t-r-s}; q^t)_\infty}
  {(q^s, q^{t-s}, q^r, q^{t-r}; q^t)_\infty}
  = \sum_{j = 0}^{p - 1} q^{j r}
    \frac{(q^{p t}, q^{p t}, q^{p r + s + j t}, q^{(p - j) t - p r - s}; q^{p t})_\infty}
      {(q^{j t + s}, q^{(p - j) t - s}, q^{p r}, q^{(t - r) p}; q^{p t})_\infty},$$
expressed with integer exponents `q ^ (... : ℤ)` so negative exponents (such as $q^{-14}$ in the
order-fourteen application) are captured without truncation. -/
theorem tsum_andrewsBressoud_dissection {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {p t r s : ℕ} (hp : 0 < p) (hr0 : 0 < r) (hrt : r < t) (hs0 : 0 < s) (hst : s < t) :
    (TauCeti.qPochhammerInf (q ^ t) (q ^ t) ^ 2 *
        TauCeti.qPochhammerInf (q ^ ((r : ℤ) + s)) (q ^ t) *
        TauCeti.qPochhammerInf (q ^ ((t : ℤ) - r - s)) (q ^ t)) /
      (TauCeti.qPochhammerInf (q ^ s) (q ^ t) *
        TauCeti.qPochhammerInf (q ^ (t - s)) (q ^ t) *
        TauCeti.qPochhammerInf (q ^ r) (q ^ t) *
        TauCeti.qPochhammerInf (q ^ (t - r)) (q ^ t)) =
      ∑ j ∈ Finset.range p, q ^ (j * r) *
        ((TauCeti.qPochhammerInf (q ^ (p * t)) (q ^ (p * t)) ^ 2 *
            TauCeti.qPochhammerInf (q ^ ((p * r + s + j * t : ℕ) : ℤ)) (q ^ (p * t)) *
            TauCeti.qPochhammerInf
              (q ^ (((p : ℤ) - j) * t - p * r - s)) (q ^ (p * t))) /
          (TauCeti.qPochhammerInf (q ^ (j * t + s)) (q ^ (p * t)) *
            TauCeti.qPochhammerInf (q ^ ((p - j) * t - s)) (q ^ (p * t)) *
            TauCeti.qPochhammerInf (q ^ (p * r)) (q ^ (p * t)) *
            TauCeti.qPochhammerInf (q ^ ((t - r) * p)) (q ^ (p * t)))) := by
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hQ0 : 0 < ‖q ^ t‖ := by rw [norm_pow]; exact pow_pos hq0 t
  have hQr : ‖q ^ t‖ < ‖q ^ r‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 hrt
  have hr1 : ‖q ^ r‖ < 1 := norm_pow_lt_one_pos hq1 hr0
  have ha0 : q ^ s ≠ 0 := pow_ne_zero s hqne0
  have ha_pow : ∀ n : ℤ, q ^ s * (q ^ t) ^ n ≠ 1 := fun n h ↦ by
    have hexp : q ^ ((s : ℤ) + t * n) = 1 := by
      rwa [← zpow_natCast q s, ← zpow_natCast q t, ← zpow_mul, ← zpow_add₀ hqne0] at h
    have hnorm := congrArg norm hexp
    rw [norm_zpow, norm_one] at hnorm
    have hne : (s : ℤ) + t * n ≠ 0 := by
      intro h0
      have hdvd : (t : ℤ) ∣ (s : ℤ) := ⟨-n, by linarith⟩
      have hs_dvd : t ∣ s := Int.natCast_dvd_natCast.mp hdvd
      exact absurd (Nat.le_of_dvd hs0 hs_dvd) (not_le_of_gt hst)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -((s : ℤ) + t * n) by omega)
      have hk0 : k ≠ 0 := by omega
      have h1 : 1 < ‖q‖ ^ ((s : ℤ) + t * n) := by
        rw [show (s : ℤ) + t * n = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
        exact (one_lt_inv₀ (pow_pos hq0 k)).mpr (pow_lt_one₀ (norm_nonneg q) hq1 hk0)
      linarith
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (s : ℤ) + t * n by omega)
      have hk0 : k ≠ 0 := by omega
      have h1 : ‖q‖ ^ ((s : ℤ) + t * n) < 1 := by
        rw [hk, zpow_natCast]
        exact pow_lt_one₀ (norm_nonneg q) hq1 hk0
      linarith
  have hJK := tsum_jordanKronecker hQ0 hQr hr1 ha0 ha_pow
  have hLHS_rew :
      (TauCeti.qPochhammerInf (q ^ t) (q ^ t) ^ 2 *
          TauCeti.qPochhammerInf (q ^ ((r : ℤ) + s)) (q ^ t) *
          TauCeti.qPochhammerInf (q ^ ((t : ℤ) - r - s)) (q ^ t)) /
        (TauCeti.qPochhammerInf (q ^ s) (q ^ t) *
          TauCeti.qPochhammerInf (q ^ (t - s)) (q ^ t) *
          TauCeti.qPochhammerInf (q ^ r) (q ^ t) *
          TauCeti.qPochhammerInf (q ^ (t - r)) (q ^ t)) =
      ∑' n : ℤ, (q ^ r) ^ n / (1 - q ^ s * (q ^ t) ^ n) := by
    rw [hJK, mul_comm (q ^ s) (q ^ r), ← pow_add,
      show ((r : ℤ) + s : ℤ) = ((r + s : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show q ^ t / q ^ (r + s) = q ^ ((t : ℤ) - r - s) by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hqne0]; congr 1; push_cast; omega,
      show q ^ t / q ^ s = q ^ (t - s) by
        rw [← pow_sub_mul_pow q hst.le, mul_div_cancel_right₀ _ (pow_ne_zero s hqne0)],
      show q ^ t / q ^ r = q ^ (t - r) by
        rw [← pow_sub_mul_pow q hrt.le, mul_div_cancel_right₀ _ (pow_ne_zero r hqne0)]]
  rw [hLHS_rew]
  have hs_all := (summable_norm_jordanKronecker hQ0 hQr hr1 ha0 ha_pow).of_norm
  have hp_nz : NeZero p := ⟨hp.ne'⟩
  rw [TauCeti.tsum_int_eq_sum_fin_tsum hs_all p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      ∑' m : ℤ, (q ^ r) ^ (m * (p : ℤ) + (j : ℤ)) /
        (1 - q ^ s * (q ^ t) ^ (m * (p : ℤ) + (j : ℤ))))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < p := Finset.mem_range.mp hj
  have hQ0' : 0 < ‖q ^ (p * t)‖ := by rw [norm_pow]; exact pow_pos hq0 (p * t)
  have hQr' : ‖q ^ (p * t)‖ < ‖q ^ (p * r)‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.mul_lt_mul_of_pos_left hrt hp)
  have hr1' : ‖q ^ (p * r)‖ < 1 := norm_pow_lt_one_pos hq1 (Nat.mul_pos hp hr0)
  have ha0' : q ^ (j * t + s) ≠ 0 := pow_ne_zero _ hqne0
  have ha_pow' : ∀ m : ℤ, q ^ (j * t + s) * (q ^ (p * t)) ^ m ≠ 1 := fun m h ↦ by
    have h1 : q ^ s * (q ^ t) ^ (m * p + j) = 1 := by
      have hexp : ((s : ℤ) + t * (m * p + j)) = (j * t + s : ℕ) + (p * t : ℕ) * m := by
        push_cast; ring
      rw [← zpow_natCast q s, ← zpow_natCast q t, ← zpow_mul, ← zpow_add₀ hqne0, hexp,
        zpow_add₀ hqne0, zpow_natCast, zpow_mul, zpow_natCast]
      exact h
    exact ha_pow (m * p + j) h1
  have hJK' := tsum_jordanKronecker hQ0' hQr' hr1' ha0' ha_pow'
  have hsplit_j : (∑' m : ℤ, (q ^ r) ^ (m * p + j) / (1 - q ^ s * (q ^ t) ^ (m * p + j))) =
      q ^ (j * r) * ∑' m : ℤ, (q ^ (p * r)) ^ m / (1 - q ^ (j * t + s) * (q ^ (p * t)) ^ m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hpow_z : (q ^ r) ^ (m * p + j) = q ^ (j * r) * (q ^ (p * r)) ^ m := by
      rw [← zpow_natCast q r, ← zpow_mul, ← zpow_natCast q (j * r), ← zpow_natCast q (p * r),
        ← zpow_mul, ← zpow_add₀ hqne0]
      congr 1; push_cast; ring
    have hpow_q : q ^ s * (q ^ t) ^ (m * p + j) = q ^ (j * t + s) * (q ^ (p * t)) ^ m := by
      rw [← zpow_natCast q s, ← zpow_natCast q t, ← zpow_mul, ← zpow_add₀ hqne0,
        ← zpow_natCast q (j * t + s), ← zpow_natCast q (p * t), ← zpow_mul, ← zpow_add₀ hqne0]
      congr 1; push_cast; ring
    rw [hpow_z, hpow_q, mul_div_assoc']
  rw [hsplit_j, hJK']
  congr 1
  have h_num1 : q ^ (j * t + s) * q ^ (p * r) = q ^ ((p * r + s + j * t : ℕ) : ℤ) := by
    rw [← pow_add, zpow_natCast]; congr 1; omega
  have h_num2 : q ^ (p * t) / (q ^ (j * t + s) * q ^ (p * r)) =
      q ^ (((p : ℤ) - j) * t - p * r - s) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hqne0, ← zpow_sub₀ hqne0]
    congr 1; push_cast; ring
  have h_den2 : q ^ (p * t) / q ^ (j * t + s) = q ^ ((p - j) * t - s) := by
    have hle : j * t + s ≤ p * t := by
      have : j + 1 ≤ p := hj_lt
      nlinarith
    rw [← pow_sub_mul_pow q hle, mul_div_cancel_right₀ _ ha0']
    congr 1
    rw [Nat.sub_mul]
    omega
  have h_den4 : q ^ (p * t) / q ^ (p * r) = q ^ ((t - r) * p) := by
    have hle : p * r ≤ p * t := Nat.mul_le_mul_left p hrt.le
    rw [← pow_sub_mul_pow q hle, mul_div_cancel_right₀ _ (pow_ne_zero _ hqne0)]
    congr 1
    rw [Nat.sub_mul, mul_comm p t, mul_comm p r]
  rw [h_num2, h_num1, h_den2, h_den4]

end JordanKronecker

end Papers.arxiv_2305_14988
