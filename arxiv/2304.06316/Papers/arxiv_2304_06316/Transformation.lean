module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.ModularTransform

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Transformation Formulas and Series Splits for the $k$-Crank Generating Function

This module establishes the Appell--Lerch, $\eta/\vartheta$, Farey-cusp transformation, and
geometric-series tail-bound results for $C_k(x; q)$ and $C_k(a, b, c; \tau_2)$ in Sections 2--4
of `main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».summable_norm_kCrankAppellTerm`,
  `Papers.«arxiv-2304.06316».summable_kCrankAppellTerm`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_eq_tsum`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_eq_tsum_of_norm_eq_one`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_eq_eta_div_jacobiOddTheta`
- `Papers.«arxiv-2304.06316».kCrankGenSeries_tauOne_aux`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_tauOne_eq_dvd`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_tauOne_eq_not_dvd`
- `Papers.«arxiv-2304.06316».inv_qPochhammerInf_pow_eq_tsum`,
  `Papers.«arxiv-2304.06316».norm_inv_qPochhammerInf_pow_sub_one_le`,
  `Papers.«arxiv-2304.06316».norm_inv_qPochhammerInf_pow_sub_one_le_exp`,
  `Papers.«arxiv-2304.06316».norm_inv_qPochhammerInf_pow_le_exp`,
  `Papers.«arxiv-2304.06316».kCrankGenSeries_sub_one_eq`,
  `Papers.«arxiv-2304.06316».norm_one_sub_div_add_inv_le`,
  `Papers.«arxiv-2304.06316».norm_kCrankGenSeries_exp_sub_one_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\eqref{C-k}` (`L350`), `\eqref{C-k-t}` (`L354`): Appell--Lerch and $\eta/\vartheta$ forms.
  - Proposition `\ref{trans}` (`L358--433`): Farey-cusp transformation for $c \mid p$ and
    $c \nmid p$.
  - `\eqref{S-2-2}`--`\eqref{S-2-3}` (`L975--990`) and `\eqref{C-k-v}` (`L671--678`, `L1009--1044`):
    series splits and geometric tail bounds.

## Formalization notes

In `main.tex` (`L967`), $\mathrm{Re}(1/z) < p$ fails on the Farey chord near $\Phi = 0$; the tail
bounds here use only $\mathrm{Re}(z) > 0$ and $\mathrm{Re}(z^{-1}) \ge p / 2$.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Filter
open scoped BigOperators ModularForm Real Topology

/-! ### 1. Appell--Lerch and $\eta / \vartheta$ Representations of $C_k(x; q)$ -/

private lemma int_tri_ofNat (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by norm_cast

private lemma int_tri_negSucc (k : ℕ) :
    (Int.negSucc k * (Int.negSucc k + 1) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.negSucc_eq, show (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) =
    ((k * (k + 1) : ℕ) : ℤ) by push_cast; ring]; norm_cast

private lemma int_triSub_ofNat (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rcases n with _ | m; · simp
  rw [Nat.cast_succ, show (m + 1 : ℤ) - 1 = (m : ℤ) by ring, show m + 1 - 1 = m by omega]
  norm_cast

private lemma two_mul_int_div_two {x : ℤ} (hx : (2 : ℤ) ∣ x) : 2 * (x / 2) = x := by
  obtain ⟨k, rfl⟩ := hx; rw [Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]

private lemma nat_le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 :=
  (Nat.le_div_iff_mul_le zero_lt_two).mpr (by rw [mul_add, mul_one]; nlinarith)

private lemma nat_tri_succ (k : ℕ) : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
  have h3 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
  omega

private lemma neg_one_zpow_negSucc (k : ℕ) : (-1 : ℂ) ^ Int.negSucc k = -((-1 : ℂ) ^ k) := by
  rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ, mul_inv,
    inv_neg_one, ← inv_pow, inv_neg_one]; ring

private lemma summable_norm_pos_appell {x q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : ℂ) ^ (n : ℤ) * q ^ ((n : ℤ) * ((n : ℤ) + 1) / 2) /
      (1 - x * q ^ (n : ℤ))‖ := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - x * q ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h1.norm.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
      (add_right_injective N)).mul_left 2)
  have hm : (1 / 2 : ℝ) < ‖1 - x * q ^ (m + N)‖ := by simpa using hN (m + N) (Nat.le_add_left N m)
  rw [int_tri_ofNat, zpow_natCast, zpow_natCast, zpow_natCast, norm_div, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, norm_pow]
  refine (div_le_div₀ (pow_nonneg (norm_nonneg q) _) (pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (nat_le_tri (m + N))) (by norm_num) hm.le).trans_eq ?_
  simp only [Function.comp_apply, add_comm m N]; ring

/-- Absolute summability of the bilateral Appell--Lerch series for `‖q‖ < 1`, `q ≠ 0`, and
`x ≠ 0`. -/
theorem summable_norm_kCrankAppellTerm {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n)‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_norm_pos_appell hq, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_pos_appell (x := x⁻¹ * q) hq).mul_left ‖x⁻¹‖)
  rw [show -((k + 1 : ℕ) : ℤ) = Int.negSucc k from rfl, int_tri_negSucc, neg_one_zpow_negSucc,
    zpow_natCast, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
  have hqk0 : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
  have hrew : -((-1 : ℂ) ^ k) * q ^ (k * (k + 1) / 2) / (1 - x * (q ^ (k + 1))⁻¹) =
      x⁻¹ * (q ^ (k + 1) * ((-1 : ℂ) ^ (k : ℤ) * q ^ ((k : ℤ) * ((k : ℤ) + 1) / 2) /
        (1 - (x⁻¹ * q) * q ^ (k : ℤ)))) := by
    have hden : 1 - x * (q ^ (k + 1))⁻¹ = -(x * (q ^ (k + 1))⁻¹) * (1 - (x⁻¹ * q) * q ^ k) := by
      rw [pow_succ']; field_simp [hx0, hqk0]; ring
    rw [int_tri_ofNat, zpow_natCast, zpow_natCast, zpow_natCast, hden]; field_simp [hx0, hqk0]
  rw [hrew, norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)) (norm_nonneg _)

/-- Summability of the bilateral Appell--Lerch series for `‖q‖ < 1`, `q ≠ 0`, and `x ≠ 0`. -/
theorem summable_kCrankAppellTerm {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n) :=
  (summable_norm_kCrankAppellTerm hq0 hq hx0).of_norm

private lemma exp_two_pi_I_mul_ne_one_of_notMem {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ}
    (hw : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (n : ℤ) :
    1 - Complex.exp (2 * Real.pi * Complex.I * w) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n ≠ 0 := fun heq ↦ by
  have heq1 := (sub_eq_zero.mp heq).symm; rw [← Complex.exp_int_mul, ← Complex.exp_add] at heq1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq1
  refine hw (PeriodPair.mem_lattice.mpr ⟨-n, m, mul_left_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0) ?_⟩)
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  push_cast; linear_combination -hm

private lemma summable_appell_tail_majorant (C : ℝ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ C * ‖q‖ ^ (n.natAbs * (n.natAbs - 1) / 2) := by
  have hhalf (m : ℕ) : ‖q‖ ^ ((m + 1) * m / 2) ≤ ‖q‖ ^ m := by
    rw [Nat.mul_comm (m + 1) m]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (nat_le_tri m)
  refine Summable.mul_left C (summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩) <;>
    rw [← summable_nat_add_iff 1] <;>
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  · rw [Int.natAbs_natCast, Nat.add_sub_cancel]; exact hhalf m
  · rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m from rfl, Int.natAbs_negSucc, Nat.succ_sub_one]
    exact hhalf m

private lemma summable_neg_one_pow_tri {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) := by
  refine Summable.of_norm ((summable_appell_tail_majorant 1 hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  rw [one_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
  rcases m with k | k
  · rw [Int.ofNat_eq_natCast, int_triSub_ofNat, Int.natAbs_natCast, zpow_natCast]
  · rw [show Int.negSucc k * (Int.negSucc k - 1) / 2 = (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) by
      rw [Int.negSucc_eq, show (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) - 1) =
        (((k + 1) * (k + 2) : ℕ) : ℤ) by push_cast; ring]; norm_cast,
      zpow_natCast, Int.natAbs_negSucc, Nat.succ_sub_one]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (Nat.div_le_div_right (Nat.mul_le_mul_left (k + 1) (by omega)))

private lemma appell_tsum_neg_one_pow_tri (q : ℂ) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)) = 0 := by
  have hsym : (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)) =
      -(∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)) := by
    conv_lhs => rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]
    rw [← tsum_neg]; refine tsum_congr fun m ↦ ?_
    change (-1 : ℂ) ^ (1 - m) * q ^ ((1 - m) * (1 - m - 1) / 2) =
      -((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2))
    rw [show (1 - m) * (1 - m - 1) = m * (m - 1) by ring,
      show (-1 : ℂ) ^ (1 - m) = -((-1 : ℂ) ^ m) by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg, ← inv_zpow, inv_neg_one]
        ring]; ring
  linear_combination hsym / 2

private noncomputable def appellTerm (τ ω : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n * (n + 1) / 2) /
    (1 - Complex.exp (2 * Real.pi * Complex.I * ω) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)

private lemma appellSum_add_tau {τ : ℂ} (hτ : 0 < τ.im) {ω : ℂ}
    (hω : ω ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    (∑' n : ℤ, appellTerm τ (ω + τ) n) =
      -Complex.exp (2 * Real.pi * Complex.I * ω) * ∑' n : ℤ, appellTerm τ ω n := by
  set q := Complex.exp (2 * Real.pi * Complex.I * τ)
  set x := Complex.exp (2 * Real.pi * Complex.I * ω)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hterm (m : ℤ) : appellTerm τ (ω + τ) (m + -1) =
      -((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)) - x * appellTerm τ ω m := by
    dsimp [appellTerm]
    rw [show Complex.exp (2 * Real.pi * Complex.I * (ω + τ)) = x * q by
        dsimp [x, q]; rw [mul_add, Complex.exp_add],
      show m + -1 = m - 1 by ring, show x * q * q ^ (m - 1) = x * q ^ m by
        rw [mul_assoc, ← zpow_one_add₀ hq0, show (1 : ℤ) + (m - 1) = m by ring]]
    have hden : 1 - x * q ^ m ≠ 0 := exp_two_pi_I_mul_ne_one_of_notMem hτ hω m
    have h2a := two_mul_int_div_two (Int.even_mul_pred_self m).two_dvd
    have h2b := two_mul_int_div_two (Int.even_mul_succ_self m).two_dvd
    have hqpow : q ^ (m * (m + 1) / 2) = q ^ (m * (m - 1) / 2) * q ^ m := by
      rw [← zpow_add₀ hq0, show m * (m - 1) / 2 + m = m * (m + 1) / 2 by linarith]
    rw [show (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) by
        rw [zpow_sub_one₀ (by norm_num), inv_neg_one]; ring,
      show (m - 1) * ((m - 1) + 1) / 2 = m * (m - 1) / 2 by ring_nf, hqpow]
    change -((-1 : ℂ) ^ m) * q ^ (m * (m - 1) / 2) / (1 - x * q ^ m) =
      -((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2)) -
        x * ((-1 : ℂ) ^ m * (q ^ (m * (m - 1) / 2) * q ^ m) / (1 - x * q ^ m))
    field_simp [hden]; ring
  have hs := summable_kCrankAppellTerm (x := x) hq0 hq (Complex.exp_ne_zero _)
  have hxapp : Summable (fun m : ℤ ↦ x * appellTerm τ ω m) := hs.mul_left x
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]; simp only [Equiv.coe_addRight, hterm]
  rw [(summable_neg_one_pow_tri hq).neg.tsum_sub hxapp, tsum_neg,
    appell_tsum_neg_one_pow_tri q, neg_zero, zero_sub, tsum_mul_left, neg_mul]

private lemma norm_exp_two_pi_I_mul_eq (w : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma norm_exp_two_pi_I_mul_zpow (τ : ℂ) (n : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ) ^ n‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * τ.im) := by
  rw [← Complex.exp_int_mul, Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma norm_appellTerm_le_of_im_pos {τ w : ℂ} (hτ : 0 < τ.im) (n : ℤ)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ‖(Complex.exp (2 * Real.pi * Complex.I * w))⁻¹‖ ≤ C)
    (h1C : 1 ≤ C) (hgap : δ ≤ |w.im + (n : ℝ) * τ.im|) :
    ‖appellTerm τ w n‖ ≤ C / (1 - Real.exp (-2 * Real.pi * δ)) *
      ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ ^ (n.natAbs * (n.natAbs - 1) / 2) := by
  set q := Complex.exp (2 * Real.pi * Complex.I * τ)
  set x := Complex.exp (2 * Real.pi * Complex.I * w)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _; have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  rcases le_or_gt 0 (w.im + (n : ℝ) * τ.im) with hpos | hneg
  · have hwn : δ ≤ w.im + (n : ℝ) * τ.im := by rwa [abs_of_nonneg hpos] at hgap
    have hxq : ‖x * q ^ n‖ ≤ Real.exp (-2 * Real.pi * δ) := by
      rw [norm_mul, norm_exp_two_pi_I_mul_eq, norm_exp_two_pi_I_mul_zpow, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hlb : 1 - Real.exp (-2 * Real.pi * δ) ≤ ‖1 - x * q ^ n‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) (x * q ^ n), (norm_one : ‖(1 : ℂ)‖ = 1)]
    have hqnorm : ‖q ^ (n * (n + 1) / 2)‖ ≤ ‖q‖ ^ (n.natAbs * (n.natAbs - 1) / 2) := by
      rcases n with m | k
      · rw [Int.ofNat_eq_natCast, int_tri_ofNat, Int.natAbs_natCast, zpow_natCast, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.div_le_div_right (Nat.mul_le_mul_left m (by omega)))
      · rw [int_tri_negSucc, Int.natAbs_negSucc, Nat.succ_sub_one, Nat.mul_comm (k + 1) k,
          zpow_natCast, norm_pow]
    dsimp [appellTerm]; rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    refine (div_le_div₀ (pow_nonneg (norm_nonneg q) _) hqnorm hden_pos hlb).trans ?_
    rw [← mul_div_right_comm, mul_comm C]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (pow_nonneg (norm_nonneg q) _) h1C) hden_pos.le
  · have hwn : δ ≤ -(w.im + (n : ℝ) * τ.im) := by rwa [abs_of_neg hneg] at hgap
    have hxq : ‖x⁻¹ * q ^ (-n)‖ ≤ Real.exp (-2 * Real.pi * δ) := by
      rw [norm_mul, norm_inv, norm_exp_two_pi_I_mul_eq, norm_exp_two_pi_I_mul_zpow,
        ← Real.exp_neg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        rw [show -(-2 * Real.pi * w.im) + -2 * Real.pi * ((-n : ℤ) : ℝ) * τ.im =
          -2 * Real.pi * (-(w.im + (n : ℝ) * τ.im)) by push_cast; ring]; nlinarith [Real.pi_pos])
    have hlb : 1 - Real.exp (-2 * Real.pi * δ) ≤ ‖1 - x⁻¹ * q ^ (-n)‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) (x⁻¹ * q ^ (-n)), (norm_one : ‖(1 : ℂ)‖ = 1)]
    have hqn0 : q ^ n ≠ 0 := zpow_ne_zero n hq0
    have hden' : 1 - x⁻¹ * (q ^ n)⁻¹ ≠ 0 := fun h0 ↦ by
      rw [zpow_neg] at hlb; rw [h0, norm_zero] at hlb; linarith
    have hrew : appellTerm τ w n =
        -((-1 : ℂ) ^ n * x⁻¹ * (q ^ (n * (n + 1) / 2) * q ^ (-n)) / (1 - x⁻¹ * q ^ (-n))) := by
      have hfac : 1 - x * q ^ n = -(x * q ^ n) * (1 - x⁻¹ * (q ^ n)⁻¹) := by
        field_simp [hx0, hqn0]; ring
      change (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n) = _
      rw [hfac, zpow_neg]; field_simp [hx0, hqn0, hden']
    have hqnorm : ‖q ^ (n * (n + 1) / 2) * q ^ (-n)‖ ≤
        ‖q‖ ^ (n.natAbs * (n.natAbs - 1) / 2) := by
      rcases n with m | k
      · have h2a := two_mul_int_div_two (Int.even_mul_succ_self (m : ℤ)).two_dvd
        have h2b := two_mul_int_div_two (Int.even_mul_pred_self (m : ℤ)).two_dvd
        have hd : (m : ℤ) * ((m : ℤ) + 1) / 2 + -(m : ℤ) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
          rw [← int_triSub_ofNat m]; linarith
        rw [Int.ofNat_eq_natCast, ← zpow_add₀ hq0, hd, zpow_natCast, Int.natAbs_natCast, norm_pow]
      · have hd : Int.negSucc k * (Int.negSucc k + 1) / 2 + -Int.negSucc k =
            (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) := by
          rw [int_tri_negSucc, Int.negSucc_eq, neg_neg, ← nat_tri_succ k]; norm_cast
        rw [← zpow_add₀ hq0, hd, zpow_natCast, norm_pow, Int.natAbs_negSucc, Nat.succ_sub_one]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.div_le_div_right (by nlinarith))
    rw [hrew, norm_neg, norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, ← mul_div_right_comm]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hC hqnorm (norm_nonneg _) (by positivity)) hden_pos hlb

private lemma differentiableAt_appellTerm {τ w : ℂ} {n : ℤ}
    (hden : 1 - Complex.exp (2 * Real.pi * Complex.I * w) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n ≠ 0) :
    DifferentiableAt ℂ (fun z ↦ appellTerm τ z n) w :=
  (differentiableAt_const _).div ((differentiableAt_const (1 : ℂ)).fun_sub
    (((differentiableAt_id.const_mul _).cexp).mul_const _)) hden

private lemma differentiableOn_appellTail {τ : ℂ} (hτ : 0 < τ.im) (U : Set ℂ) (hU : IsOpen U)
    (S : Finset ℤ) (R δ : ℝ) (hδ : 0 < δ) (hU_im : ∀ w ∈ U, |w.im| ≤ R)
    (hU_den : ∀ n ∉ S, ∀ w ∈ U,
      1 - Complex.exp (2 * Real.pi * Complex.I * w) *
        Complex.exp (2 * Real.pi * Complex.I * τ) ^ n ≠ 0)
    (hU_gap : ∀ n ∉ S, ∀ w ∈ U, δ ≤ |w.im + (n : ℝ) * τ.im|) :
    DifferentiableOn ℂ (fun w ↦ ∑' n : ℤ, if n ∈ S then 0 else appellTerm τ w n) U := by
  set M : ℝ := Real.exp (2 * Real.pi * R) / (1 - Real.exp (-2 * Real.pi * δ))
  have hM0 : 0 ≤ M := div_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_appell_tail_majorant M (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩))
    (fun n ↦ ?_) hU (fun n w hw ↦ ?_)
  · by_cases hn : n ∈ S
    · simp [hn]
    · exact fun w hw ↦ by
        simpa [hn] using (differentiableAt_appellTerm (hU_den n hn w hw)).differentiableWithinAt
  · by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte, norm_zero]; exact mul_nonneg hM0 (pow_nonneg (norm_nonneg _) _)
    · simp only [hn, ↓reduceIte]
      have hC : ‖(Complex.exp (2 * Real.pi * Complex.I * w))⁻¹‖ ≤ Real.exp (2 * Real.pi * R) := by
        rw [norm_inv, norm_exp_two_pi_I_mul_eq, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, (abs_le.mp (hU_im w hw)).2])
      exact norm_appellTerm_le_of_im_pos hτ n hδ hC
        (Real.one_le_exp (mul_nonneg (by positivity) (le_trans (abs_nonneg w.im) (hU_im w hw))))
        (hU_gap n hn w hw)

private lemma differentiableOn_appellSum_compl {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (fun ω ↦ ∑' n : ℤ, appellTerm τ ω n)
      (UpperHalfPlane.periodPair ⟨τ, hτ⟩).latticeᶜ := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set q := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  intro w₀ hw₀
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp L.isClosed_lattice.isOpen_compl w₀ hw₀
  set δ : ℝ := min r 1; set U : Set ℂ := Metric.ball w₀ δ
  have hU_sub : U ⊆ (L.lattice : Set ℂ)ᶜ := (Metric.ball_subset_ball (min_le_left r 1)).trans hrsub
  set R : ℝ := |w₀.im| + 1; set N : ℕ := Nat.ceil ((R + 1) / τ.im) + 1
  have hN_gt : R + 1 < (N : ℝ) * τ.im :=
    (div_lt_iff₀ hτ).mp (by dsimp [N]; push_cast; linarith [Nat.le_ceil ((R + 1) / τ.im)])
  have hU_im (w : ℂ) (hw : w ∈ U) : |w.im| ≤ R := by
    have h1 : ‖w - w₀‖ < 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).trans_le (min_le_right r 1)
    have h2 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsplit (w : ℂ) : (∑' n : ℤ, appellTerm τ w n) =
      (∑ n ∈ S, appellTerm τ w n) + ∑' n : ℤ, if n ∈ S then 0 else appellTerm τ w n := by
    have hs' : Summable (appellTerm τ w) :=
      summable_kCrankAppellTerm (x := Complex.exp (2 * Real.pi * Complex.I * w))
        hq0 hq (Complex.exp_ne_zero _)
    let fS : ℤ → ℂ := fun n ↦ if n ∈ S then appellTerm τ w n else 0
    have hsub : (∑' n : ℤ, (appellTerm τ w n - fS n)) =
        (∑' n : ℤ, appellTerm τ w n) - ∑ n ∈ S, appellTerm τ w n := by
      rw [hs'.tsum_sub (summable_of_ne_finset_zero (s := S) (f := fS) fun _ hn ↦ ite_eq_right hn),
        tsum_eq_sum (s := S) (fun _ hn ↦ ite_eq_right hn)]
      congr 1; exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
    rw [show (∑' n : ℤ, if n ∈ S then 0 else appellTerm τ w n) = ∑' n : ℤ, (appellTerm τ w n - fS n)
      from tsum_congr fun n ↦ by dsimp [fS]; split_ifs <;> simp, hsub]; ring
  have hfin_diff : DifferentiableOn ℂ (fun w ↦ ∑ n ∈ S, appellTerm τ w n) U :=
    DifferentiableOn.fun_sum fun n _ w hw ↦ (differentiableAt_appellTerm
      (exp_two_pi_I_mul_ne_one_of_notMem hτ (hU_sub hw) n)).differentiableWithinAt
  have htail_diff : DifferentiableOn ℂ
      (fun w ↦ ∑' n : ℤ, if n ∈ S then 0 else appellTerm τ w n) U := by
    refine differentiableOn_appellTail hτ U Metric.isOpen_ball S R 1 one_pos hU_im
      (fun n _ w hw ↦ exp_two_pi_I_mul_ne_one_of_notMem hτ (hU_sub hw) n) fun n hn w hw ↦ ?_
    have hnt : (N : ℝ) + 1 ≤ (n.natAbs : ℝ) := by
      have : ¬ (-(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) := by simpa [S, Finset.mem_Icc] using hn
      exact_mod_cast (by omega : (N : ℤ) + 1 ≤ n.natAbs)
    have h2 : R + 1 ≤ |(n : ℝ) * τ.im| := by
      rw [abs_mul, abs_of_pos hτ, show |(n : ℝ)| = (n.natAbs : ℝ) by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ (n.natAbs : ℝ)) hτ.le]
    have h3 := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-w.im)
    rw [abs_neg, sub_neg_eq_add, add_comm ((n : ℝ) * τ.im) w.im] at h3; linarith [hU_im w hw]
  exact (((hfin_diff.add htail_diff).congr fun w _ ↦ hsplit w) w₀
    (Metric.mem_ball_self (lt_min hr0 one_pos)) |>.differentiableAt
      (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (lt_min hr0 one_pos)))).differentiableWithinAt

private lemma qTheta_mul_appellSum_eq (τ : ℂ) (hτ : 0 < τ.im) (ω : ℂ)
    (hω : ω ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * τ))
        (Complex.exp (2 * Real.pi * Complex.I * ω)) *
      ∑' n : ℤ, appellTerm τ ω n =
      TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
        (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ 2 := by
  classical
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩; set q := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  let x : ℂ → ℂ := fun w ↦ Complex.exp (2 * Real.pi * Complex.I * w)
  let c : ℂ := TauCeti.qPochhammerInf q q ^ 2
  let H : ℂ → ℂ := fun w ↦
    if w ∈ L.lattice then c else TauCeti.qTheta q (x w) * ∑' n : ℤ, appellTerm τ w n
  have hper₁ : Function.Periodic H 1 := fun w ↦ by
    have hl : w + 1 ∈ L.lattice ↔ w ∈ L.lattice :=
      L.lattice.add_mem_iff_left (by simpa [L] using L.ω₂_mem_lattice)
    have hx1 : x (w + 1) = x w := by
      dsimp [x]; rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have ht1 : (fun n : ℤ ↦ appellTerm τ (w + 1) n) = fun n : ℤ ↦ appellTerm τ w n := by
      ext n; dsimp [appellTerm]; rw [show Complex.exp (2 * Real.pi * Complex.I * (w + 1)) = x w
        from hx1]
    simp only [H, hl, hx1, ht1]
  have hperτ : Function.Periodic H τ := fun w ↦ by
    have hl : w + τ ∈ L.lattice ↔ w ∈ L.lattice :=
      L.lattice.add_mem_iff_left (by simpa [L] using L.ω₁_mem_lattice)
    by_cases hw : w ∈ L.lattice
    · simp [H, hl.mpr hw, hw]
    · have hwτ : w + τ ∉ L.lattice := fun h ↦ hw (hl.mp h)
      have hxτ : x (w + τ) = q * x w := by dsimp [x, q]; rw [mul_add, Complex.exp_add]; ring
      have hqt := TauCeti.qTheta_mul_left hq hq0 (Complex.exp_ne_zero (2 * Real.pi * Complex.I * w))
      simp only [H, hwτ, hw, ↓reduceIte]; dsimp only [x] at hxτ ⊢
      rw [hxτ, hqt, appellSum_add_tau hτ hw, mul_mul_mul_comm, neg_mul_neg,
        inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have hperL (w : ℂ) (hw : w ∈ L.lattice) : Function.Periodic H w := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_mk, mul_one]
    intro z; simpa [zsmul_eq_mul, add_assoc, add_comm (n : ℂ) ((m : ℂ) * τ)] using
      ((hperτ.zsmul m) (z + n • (1 : ℂ))).trans ((hper₁.zsmul n) z)
  have hH₀ : DifferentiableAt ℂ H 0 := by
    let U₀ : Set ℂ := {w : ℂ | |w.im| < τ.im / 2 ∧ |w.re| < 1 / 2}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)
    have h0U₀ : (0 : ℂ) ∈ U₀ := by simp [U₀, hτ]
    have hgap_nz {n : ℤ} (hn0 : n ≠ 0) {w : ℂ} (hw : |w.im| < τ.im / 2) :
        τ.im / 2 ≤ |w.im + (n : ℝ) * τ.im| := by
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-w.im)
      rw [abs_neg, sub_neg_eq_add, add_comm ((n : ℝ) * τ.im) w.im, abs_mul, abs_of_pos hτ] at h2
      linarith [mul_le_mul_of_nonneg_right h1 hτ.le]
    have hU₀_lat : ∀ w ∈ U₀, w ∈ L.lattice → w = 0 := fun w hw hlat ↦ by
      simp only [U₀, Set.mem_ofPred_eq] at hw
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hlat
      rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_mk,
        mul_one] at hw ⊢
      have hm0 : m = 0 := by_contra fun hm ↦ by
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have him : ((m : ℂ) * τ + (n : ℂ)).im = (m : ℝ) * τ.im := by simp
        rw [him, abs_mul, abs_of_pos hτ] at hw; nlinarith [hw.1]
      subst hm0; simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hw ⊢
      have hn0 : n = 0 := by_contra fun hn ↦ by
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        linarith [hw.2]
      subst hn0; simp
    have hU₀_den : ∀ n ∉ ({0} : Finset ℤ), ∀ w ∈ U₀, 1 - x w * q ^ n ≠ 0 :=
        fun n hn w hw heq ↦ by
      have he1 := (sub_eq_zero.mp heq).symm
      rw [show x w * q ^ n = Complex.exp (2 * Real.pi * Complex.I * (w + (n : ℂ) * τ)) by
        dsimp [x, q]; rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring] at he1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he1
      have hlat : w + (n : ℂ) * τ = (m : ℂ) := mul_left_cancel₀
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
        (by linear_combination hm)
      have him := congrArg Complex.im hlat
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero] at him
      have hg := hgap_nz (by simpa using hn) hw.1; rw [him, abs_zero] at hg; linarith
    have hS₀_diff : DifferentiableOn ℂ
        (fun w ↦ ∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then 0 else appellTerm τ w n) U₀ :=
      differentiableOn_appellTail hτ U₀ hU₀_open {0} (τ.im / 2) (τ.im / 2) (half_pos hτ)
        (fun w hw ↦ hw.1.le) hU₀_den (fun n hn w hw ↦ hgap_nz (by simpa using hn) hw.1)
    let P : ℂ → ℂ := fun w ↦
      (∏' n : ℕ, (1 - q ^ (n + 1) * x w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * (x w)⁻¹)
    have hP_diff : Differentiable ℂ P := by
      have h1 : Differentiable ℂ x := by dsimp [x]; fun_prop
      have h2 : Differentiable ℂ (fun w ↦ (x w)⁻¹) := by
        dsimp [x]; simp_rw [← Complex.exp_neg]; fun_prop
      exact (differentiableOn_univ.mp <| TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ
        (differentiableOn_const q) (fun _ _ ↦ hq) h1.differentiableOn).mul
        (differentiableOn_univ.mp <| TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ
        (differentiableOn_const q) (fun _ _ ↦ hq) h2.differentiableOn)
    let S₀ : ℂ → ℂ := fun w ↦ ∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then 0 else appellTerm τ w n
    refine ((hP_diff 0).add ((TauCeti.differentiable_qTheta_exp hq 0).mul
      (hS₀_diff.differentiableAt (hU₀_open.mem_nhds h0U₀)))).congr_of_eventuallyEq ?_
    filter_upwards [hU₀_open.mem_nhds h0U₀] with w hw
    by_cases hw0 : w = 0
    · subst hw0; have hP0 : P 0 = c := by
        dsimp [P, x, c]; simp only [mul_zero, Complex.exp_zero, inv_one, mul_one]
        rw [← QSeries.qPochhammerInf_self_eq_tprod hq, sq]
      simp [H, L.lattice.zero_mem, x, hP0]
    · have hw_lat : w ∉ L.lattice := fun h ↦ hw0 (hU₀_lat w hw h)
      have hs' : Summable (appellTerm τ w) :=
        summable_kCrankAppellTerm (x := x w) hq0 hq (Complex.exp_ne_zero _)
      have h0split : (∑' n : ℤ, appellTerm τ w n) = (1 - x w)⁻¹ + S₀ w := by
        let f0 : ℤ → ℂ := fun n ↦ if n = 0 then appellTerm τ w 0 else 0
        have hsub : S₀ w = (∑' n : ℤ, appellTerm τ w n) - appellTerm τ w 0 := by
          have hf0_sum : ∑' n : ℤ, f0 n = appellTerm τ w 0 := by
            rw [tsum_eq_single (0 : ℤ) (fun n hn ↦ ite_eq_right hn)]; dsimp [f0]
          rw [← hf0_sum, ← hs'.tsum_sub (summable_of_ne_finset_zero (s := {0}) (f := f0)
            fun n hn ↦ by dsimp [f0]; exact ite_eq_right (Finset.mem_singleton.not.mp hn))]
          exact tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [f0, hn]
        have h00 : appellTerm τ w 0 = (1 - x w)⁻¹ := by simp [appellTerm, x]
        rw [h00] at hsub; linear_combination -hsub
      have h1x : 1 - x w ≠ 0 := by simpa [x] using exp_two_pi_I_mul_ne_one_of_notMem hτ hw_lat 0
      simp only [H, hw_lat, ↓reduceIte]
      change TauCeti.qTheta q (x w) * ∑' n : ℤ, appellTerm τ w n =
        P w + TauCeti.qTheta q (x w) * S₀ w
      rw [h0split, mul_add]; congr 1
      rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (x w)]; dsimp [P]
      rw [mul_right_comm (1 - x w) _ (1 - x w)⁻¹, mul_inv_cancel₀ h1x, one_mul]
  have hH_compl : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, DifferentiableAt ℂ H w := fun w hw ↦
    ((TauCeti.differentiable_qTheta_exp hq w).mul
      ((differentiableOn_appellSum_compl hτ).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw))).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with z hz
      simp [H, x, q, show z ∉ L.lattice from hz]
  have hH : Differentiable ℂ H := L.differentiable_of_periodic hperL hH₀ hH_compl
  simpa [H, hω, L.lattice.zero_mem] using hH.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice H hH.continuous
      fun z w hw ↦ hperL w hw z).isBounded ω 0

/-- Appell--Lerch series representation `\eqref{C-k}` of $C_k(x; q)$: for $q \ne 0$,
$\lVert q \rVert < 1$, $x \ne 0$, and $x q^n \ne 1$ for all $n \in \mathbb{Z}$,
$C_k(x; q) = \frac{1 - x}{(q; q)_\infty^k} \sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{n(n+1)/2}}{1 - x q^n}$. -/
theorem kCrankGenSeries_eq_tsum (k : ℕ) {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ n : ℤ, x * q ^ n ≠ 1) :
    kCrankGenSeries k x q =
      (1 - x) / TauCeti.qPochhammerInf q q ^ k *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n) := by
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set τ : ℂ := Complex.log q / (2 * Real.pi * Complex.I)
  set ω : ℂ := Complex.log x / (2 * Real.pi * Complex.I)
  have hq_exp : Complex.exp (2 * Real.pi * Complex.I * τ) = q := by
    dsimp [τ]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hq0]
  have hx_exp : Complex.exp (2 * Real.pi * Complex.I * ω) = x := by
    dsimp [ω]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hx0]
  have hτ_im : 0 < τ.im := by
    have hre : (2 * Real.pi * Complex.I * τ).re = -2 * Real.pi * τ.im := by simp [Complex.mul_re]
    have hlog : (2 * Real.pi * Complex.I * τ).re = Real.log ‖q‖ := by
      dsimp [τ]; rw [mul_div_cancel₀ _ h2pi, Complex.log_re]
    nlinarith [Real.pi_pos, Real.log_neg (norm_pos_iff.mpr hq0) hq]
  have hω_notMem : ω ∉ (UpperHalfPlane.periodPair ⟨τ, hτ_im⟩).lattice := fun hlat ↦ by
    obtain ⟨n, m, hnm⟩ := PeriodPair.mem_lattice.mp hlat
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_mk,
      mul_one] at hnm
    refine hx (-n) ?_
    rw [← hx_exp, ← hq_exp, ← Complex.exp_int_mul, ← Complex.exp_add,
      show 2 * Real.pi * Complex.I * ω + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I * τ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by rw [← hnm]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hkey := qTheta_mul_appellSum_eq τ hτ_im ω hω_notMem
  have happ : (∑' n : ℤ, appellTerm τ ω n) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n) :=
    tsum_congr fun n ↦ by dsimp [appellTerm]; rw [hq_exp, hx_exp]
  rw [hq_exp, hx_exp, happ] at hkey
  have hθ0 : TauCeti.qTheta q x ≠ 0 := TauCeti.qTheta_ne_zero hq fun n hn ↦ hx (-n) <| by
    rw [hn, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hqp0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [kCrankGenSeries_eq_div_qTheta k hq (by simpa using hx 0),
    show TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) =
      TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf q q ^ k by
    rw [zpow_sub₀ hqp0, zpow_ofNat, zpow_natCast], ← hkey]
  field_simp [hθ0, hqp0]

/-- Appell--Lerch series representation of $C_k(x; q)$ on the unit circle $\lVert x \rVert = 1$,
$x \ne 1$, for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem kCrankGenSeries_eq_tsum_of_norm_eq_one (k : ℕ) {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hxnorm : ‖x‖ = 1) (hx1 : x ≠ 1) :
    kCrankGenSeries k x q =
      (1 - x) / TauCeti.qPochhammerInf q q ^ k *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - x * q ^ n) := by
  refine kCrankGenSeries_eq_tsum k hq0 hq (fun h0 ↦ by simp [h0] at hxnorm) fun n heq ↦ ?_
  have hnorm : ‖x * q ^ n‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, hxnorm, one_mul, norm_zpow] at hnorm
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : 1 < ‖q‖ ^ n := by
      rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
      exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hq0) _)).mpr
        (pow_lt_one₀ (norm_nonneg q) hq (by omega : (-n).toNat ≠ 0))
    linarith
  · rw [zpow_zero, mul_one] at heq; exact hx1 heq
  · have : ‖q‖ ^ n < 1 := by
      rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega : n.toNat ≠ 0)
    linarith

/-- Modular representation `\eqref{C-k-t}` of $C_k(e^{2\pi i \omega}; e^{2\pi i \tau})$ in terms
of $\eta(\tau)$ and $\vartheta(\omega; \tau)$ for $\mathrm{Im}\,\tau > 0$ and
$\omega \notin \mathbb{Z} + \mathbb{Z}\tau$. -/
theorem kCrankGenSeries_eq_eta_div_jacobiOddTheta (k : ℕ) {ω τ : ℂ} (hτ : 0 < τ.im)
    (hω : ∀ m n : ℤ, ω ≠ (m : ℂ) + (n : ℂ) * τ) :
    kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ω))
        (Complex.exp (2 * Real.pi * Complex.I * τ)) =
      -2 * Complex.sin (Real.pi * ω) *
        Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ / 12) *
        ModularForm.eta τ ^ (3 - (k : ℤ)) / jacobiOddTheta ω τ := by
  set q := Complex.exp (2 * Real.pi * Complex.I * τ)
  set x := Complex.exp (2 * Real.pi * Complex.I * ω)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hqp0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hθ0 := jacobiOddTheta_ne_zero hτ hω
  rw [kCrankGenSeries_def, jacobiOddTheta_eq_prod ω hτ, eta_eq_qPochhammerInf hτ]
  have hηpow : (Complex.exp (2 * Real.pi * Complex.I * τ / 24) * TauCeti.qPochhammerInf q q) ^
        (3 - (k : ℤ)) =
      Complex.exp (Real.pi * Complex.I * τ / 4) *
        Complex.exp (-((k : ℂ) * Real.pi * Complex.I * τ / 12)) *
        TauCeti.qPochhammerInf q q ^ (3 - (k : ℤ)) := by
    rw [mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  change TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) /
      (TauCeti.qPochhammerInf (x * q) q * TauCeti.qPochhammerInf (x⁻¹ * q) q) =
    -2 * Complex.sin (Real.pi * ω) * Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ / 12) *
      (Complex.exp (2 * Real.pi * Complex.I * τ / 24) * TauCeti.qPochhammerInf q q) ^
        (3 - (k : ℤ)) /
      (-2 * Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (x * q) q *
        TauCeti.qPochhammerInf (x⁻¹ * q) q)
  rw [hηpow]
  set P₁ := TauCeti.qPochhammerInf (x * q) q
  set P₂ := TauCeti.qPochhammerInf (x⁻¹ * q) q
  have hP12 : -2 * Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
      TauCeti.qPochhammerInf q q * P₁ * P₂ ≠ 0 := by
    rw [← jacobiOddTheta_eq_prod ω hτ]; exact hθ0
  have hsin0 : Complex.sin (Real.pi * ω) ≠ 0 := fun h ↦ by simp [h] at hP12
  have hP1 : P₁ ≠ 0 := fun h ↦ by simp [h] at hP12
  have hP2 : P₂ ≠ 0 := fun h ↦ by simp [h] at hP12
  have hpow : TauCeti.qPochhammerInf q q ^ (3 - (k : ℤ)) =
      TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) * TauCeti.qPochhammerInf q q := by
    rw [show (3 - (k : ℤ)) = (2 - (k : ℤ)) + 1 by ring, zpow_add_one₀ hqp0]
  have hcan : Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ / 12) *
      Complex.exp (-((k : ℂ) * Real.pi * Complex.I * τ / 12)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hpow]
  change TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) / (P₁ * P₂) =
    -2 * Complex.sin (Real.pi * ω) * Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ / 12) *
      (Complex.exp (Real.pi * Complex.I * τ / 4) *
        Complex.exp (-((k : ℂ) * Real.pi * Complex.I * τ / 12)) *
        (TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) * TauCeti.qPochhammerInf q q)) /
      (-2 * Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf q q * P₁ * P₂)
  have hden1 : P₁ * P₂ ≠ 0 := mul_ne_zero hP1 hP2
  have hden2 : -2 * Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
      TauCeti.qPochhammerInf q q * P₁ * P₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsin0)
      (Complex.exp_ne_zero _)) hqp0) hP1) hP2
  rw [div_eq_div_iff hden1 hden2]
  linear_combination -(TauCeti.qPochhammerInf q q ^ (2 - (k : ℤ)) * (-2) *
    Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
    TauCeti.qPochhammerInf q q * P₁ * P₂) * hcan

/-! ### 2. Farey-Cusp Modular Transformation of $C_k(x; q)$ -/

private lemma rat_not_mem_lattice {a : ℤ} {c : ℕ} (hc : 0 < c) (ha : ¬ (c : ℤ) ∣ a) {τ : ℂ}
    (hτ : 0 < τ.im) : ∀ m n : ℤ, (a : ℂ) / (c : ℂ) ≠ (m : ℂ) + (n : ℂ) * τ := fun m n heq ↦ by
  have him := congrArg Complex.im heq
  have hlhs : ((a : ℂ) / (c : ℂ)).im = 0 := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
  rw [hlhs, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero, zero_add] at him
  have hn0 : n = 0 := (mul_eq_zero.mp him.symm).elim Int.cast_eq_zero.mp (absurd · hτ.ne')
  subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at heq
  have hmc : a = m * (c : ℤ) := by
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hc.ne' : (c : ℂ) ≠ 0)).mp heq
  exact ha ⟨m, by linarith⟩

/-- Intermediate $\eta / \vartheta$ transformation `\eqref{c-k}` at $\tau_1 = (h + iz)/p$. -/
theorem kCrankGenSeries_tauOne_aux (k : ℕ) {c p : ℕ} (hc : 0 < c) (hp : 0 < p) (a : ℤ)
    (ha : ¬ (c : ℤ) ∣ a) {h h' : ℤ} (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) :
    kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ))))
        (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)) =
      -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I *
        z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k *
        Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) * ((h' : ℂ) + Complex.I * z) +
          Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) *
        ModularForm.eta (tauTwo h' p z) ^ (3 - (k : ℤ)) /
        jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hτ1 : 0 < (tauOne h p z).im := im_tauOne_pos hz hp
  have hω1 := rat_not_mem_lattice hc ha hτ1
  rw [kCrankGenSeries_eq_eta_div_jacobiOddTheta k hτ1 hω1,
    eta_tauOne_eq hp hh' hz, jacobiOddTheta_tauOne_eq hp hh' hz ((a : ℂ) / (c : ℂ))]
  set u := (Complex.I / z) ^ ((1 : ℂ) / 2); set χ := chiFactor h h' p
  set η₂ := ModularForm.eta (tauTwo h' p z)
  set θ₂ := jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z)
  have hu0 : u ≠ 0 := by
    dsimp [u]; rw [Complex.cpow_def_of_ne_zero (div_ne_zero Complex.I_ne_zero hz0)]
    exact Complex.exp_ne_zero _
  have hχ0 : χ ≠ 0 := chiFactor_ne_zero h h' p
  have hθ20 : θ₂ ≠ 0 := fun h0 ↦ by
    have h1 := jacobiOddTheta_ne_zero hτ1 hω1
    rw [jacobiOddTheta_tauOne_eq hp hh' hz ((a : ℂ) / (c : ℂ))] at h1
    change _ * θ₂ ≠ 0 at h1; exact h1 (by rw [h0, mul_zero])
  have hu_pow : u ^ (3 - (k : ℤ)) =
      Complex.exp ((2 - (k : ℂ)) * (Real.pi * Complex.I / 4)) * z ^ ((k : ℂ) / 2 - 1) * u := by
    rw [show (3 - (k : ℤ)) = (2 - (k : ℤ)) + 1 by ring, zpow_add_one₀ hu0]
    congr 1; dsimp [u]
    rw [cpow_I_div_eq hz, mul_zpow, ← Complex.exp_int_mul, inv_zpow, ← zpow_neg,
      Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_int_mul]
    congr 2 <;> push_cast <;> ring
  have hχ_pow : χ ^ (3 - (k : ℤ)) = χ ^ 3 *
      (Complex.exp ((k : ℂ) * (Real.pi * Complex.I / 4)) * dedekindOmega h p ^ k *
        Complex.exp ((k : ℂ) * Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ)))) := by
    rw [show (3 - (k : ℤ)) = 3 + -(k : ℤ) by ring, zpow_add₀ hχ0, zpow_ofNat]; congr 1
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    dsimp [χ]; rw [chiFactor_def, dedekindOmega_def, mul_inv_rev, mul_inv_rev, inv_inv,
      ← Complex.exp_neg, ← Complex.exp_neg, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hexp_I : Complex.exp ((2 - (k : ℂ)) * (Real.pi * Complex.I / 4)) *
      Complex.exp ((k : ℂ) * (Real.pi * Complex.I / 4)) = Complex.I := by
    rw [← Complex.exp_add, show (2 - (k : ℂ)) * (Real.pi * Complex.I / 4) +
      (k : ℂ) * (Real.pi * Complex.I / 4) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hexp_main : Complex.exp ((k : ℂ) * Real.pi * Complex.I * tauOne h p z / 12) *
        Complex.exp ((k : ℂ) * Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) =
      Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) * ((h' : ℂ) + Complex.I * z) +
        Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) *
        Complex.exp (-Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, tauOne_def]; congr 1; field_simp [hp0]; ring
  rw [mul_zpow, mul_zpow, hu_pow, hχ_pow]
  have hden_lhs : χ ^ 3 * u * Complex.exp (-Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) *
      θ₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hχ0) hu0) (Complex.exp_ne_zero _)) hθ20
  rw [div_eq_div_iff hden_lhs hθ20]
  calc -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) *
        Complex.exp ((k : ℂ) * Real.pi * Complex.I * tauOne h p z / 12) *
        (Complex.exp ((2 - (k : ℂ)) * (Real.pi * Complex.I / 4)) * z ^ ((k : ℂ) / 2 - 1) * u *
          (χ ^ 3 * (Complex.exp ((k : ℂ) * (Real.pi * Complex.I / 4)) * dedekindOmega h p ^ k *
            Complex.exp ((k : ℂ) * Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))))) *
          η₂ ^ (3 - (k : ℤ))) * θ₂
      = -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) *
          (Complex.exp ((2 - (k : ℂ)) * (Real.pi * Complex.I / 4)) *
            Complex.exp ((k : ℂ) * (Real.pi * Complex.I / 4))) *
          z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k *
          (Complex.exp ((k : ℂ) * Real.pi * Complex.I * tauOne h p z / 12) *
            Complex.exp ((k : ℂ) * Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ)))) *
          η₂ ^ (3 - (k : ℤ)) * (χ ^ 3 * u * θ₂) := by ring
    _ = -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * z ^ ((k : ℂ) / 2 - 1) *
          dedekindOmega h p ^ k *
          Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) *
              ((h' : ℂ) + Complex.I * z) + Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) *
          η₂ ^ (3 - (k : ℤ)) *
          (χ ^ 3 * u * Complex.exp (-Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) * θ₂) := by
          rw [hexp_I, hexp_main]; ring

/-- Modular transformation formula (case $c \mid p$) for $C_k(e^{2\pi i a / c}; e^{2\pi i \tau_1})$
when $c$ is odd and $c \nmid a$. -/
theorem kCrankGenSeries_tauOne_eq_dvd (k : ℕ) {c p : ℕ} (hc : 0 < c) (hc_odd : Odd c) (hp : 0 < p)
    (hdvd : c ∣ p) {a h h' : ℤ} (ha : ¬ (c : ℤ) ∣ a) (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)])
    {z : ℂ} (hz : 0 < z.re) :
    kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ))))
        (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)) =
      Complex.I * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) /
        Complex.sin (Real.pi * ((a : ℂ) * (h' : ℂ) / (c : ℂ))) *
        (-1 : ℂ) ^ (a * (p : ℤ) + 1) * dedekindOmega h p ^ k *
        Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) -
          Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) /
            ((c : ℂ) * (reducedC1 p c : ℂ))) *
        kCrankGenSeries k
          (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ))))
          (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)) := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hah' : ¬ (c : ℤ) ∣ a * h' := fun ⟨s, hs⟩ ↦ by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hh'.of_dvd (Int.ofNat_dvd.mpr hdvd))
    exact ha ⟨a * (-t) - h * s, by linear_combination -a * ht - h * hs⟩
  have hτ2 : 0 < (tauTwo h' p z).im := im_tauTwo_pos hz hp
  have hω2 : ∀ m n : ℤ, (a : ℂ) * (h' : ℂ) / (c : ℂ) ≠ (m : ℂ) + (n : ℂ) * tauTwo h' p z := by
    simpa [Int.cast_mul, mul_div_assoc] using rat_not_mem_lattice hc hah' hτ2
  have hCk2 := kCrankGenSeries_eq_eta_div_jacobiOddTheta k hτ2 hω2
  set s₂ := Complex.sin (Real.pi * ((a : ℂ) * (h' : ℂ) / (c : ℂ)))
  have hsin2 : s₂ ≠ 0 := fun hs ↦ by
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs; refine hω2 m 0 ?_
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simp only [Int.cast_zero, zero_mul, add_zero]; linear_combination hm
  have hθ2 : jacobiOddTheta ((a : ℂ) * (h' : ℂ) / (c : ℂ)) (tauTwo h' p z) ≠ 0 :=
    jacobiOddTheta_ne_zero hτ2 hω2
  set θ₁₂ := jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z)
  have hθ12 : θ₁₂ ≠ 0 := fun h0 ↦ by
    have hrol := jacobiOddTheta_rolon_dvd a h' hc hp hc_odd hdvd hz
    change _ = _ * θ₁₂ at hrol; rw [h0, mul_zero] at hrol; exact hθ2 hrol
  set E₂ := Complex.exp ((k : ℂ) * Real.pi * Complex.I * tauTwo h' p z / 12)
  have he_tau2 : E₂ ≠ 0 := Complex.exp_ne_zero _
  set C₂ := kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) /
    (c : ℂ)))) (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
  have hη_pow : ModularForm.eta (tauTwo h' p z) ^ (3 - (k : ℤ)) =
      C₂ * jacobiOddTheta ((a : ℂ) * (h' : ℂ) / (c : ℂ)) (tauTwo h' p z) / (-2 * s₂ * E₂) := by
    change C₂ = -2 * s₂ * E₂ * ModularForm.eta (tauTwo h' p z) ^ (3 - (k : ℤ)) /
      jacobiOddTheta ((a : ℂ) * (h' : ℂ) / (c : ℂ)) (tauTwo h' p z) at hCk2
    rw [hCk2, div_mul_cancel₀ _ hθ2,
      eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hsin2) he_tau2)]
    ring
  have hgc : Nat.gcd p c = c := Nat.gcd_eq_right hdvd
  have hc1_eq : reducedC1 p c = 1 := by rw [reducedC1_def, hgc, Nat.div_self hc]
  have hp1_div : (reducedP1 p c : ℂ) = (p : ℂ) / (c : ℂ) :=
    (eq_div_iff hc0).mpr (by rw [reducedP1_def, hgc]; exact_mod_cast Nat.div_mul_cancel hdvd)
  have hexp_tot :
      Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) * ((h' : ℂ) + Complex.I * z) +
          Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p : ℂ) * (h' : ℂ) / (c : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (a : ℂ) ^ 2 * (p : ℂ) / (z * (c : ℂ) ^ 2)) =
      Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) -
        Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) /
          ((c : ℂ) * (reducedC1 p c : ℂ))) * E₂ := by
    dsimp [E₂]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, tauTwo_def, hc1_eq,
      Nat.cast_one, mul_one, hp1_div]
    congr 1; field_simp [hc0, hp0, hz0]; ring_nf; rw [Complex.I_sq]; ring
  rw [kCrankGenSeries_tauOne_aux k hc hp a ha hh' hz, hη_pow]
  have hrol := jacobiOddTheta_rolon_dvd a h' hc hp hc_odd hdvd hz
  change jacobiOddTheta ((a : ℂ) * (h' : ℂ) / (c : ℂ)) (tauTwo h' p z) = _ * θ₁₂ at hrol
  rw [hrol]
  change _ / θ₁₂ = _ * C₂
  have hden_eq : -2 * s₂ * E₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hsin2) he_tau2
  rw [div_eq_iff hθ12]
  set F1 := Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) * ((h' : ℂ) +
    Complex.I * z) + Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z)
  set F2 := Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p : ℂ) * (h' : ℂ) / (c : ℂ) ^ 2)
  set F3 := Complex.exp (-Real.pi * (a : ℂ) ^ 2 * (p : ℂ) / (z * (c : ℂ) ^ 2))
  calc -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * z ^ ((k : ℂ) / 2 - 1) *
        dedekindOmega h p ^ k * F1 * (C₂ * ((-1 : ℂ) ^ (a * (p : ℤ) + 1) * F2 * F3 * θ₁₂) /
          (-2 * s₂ * E₂))
      = (Complex.I * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) / s₂ *
          (-1 : ℂ) ^ (a * (p : ℤ) + 1) * dedekindOmega h p ^ k * (F1 * F2 * F3) *
          C₂ * θ₁₂) / E₂ := by
          field_simp [hden_eq, he_tau2, hsin2]
    _ = Complex.I * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) / s₂ *
          (-1 : ℂ) ^ (a * (p : ℤ) + 1) * dedekindOmega h p ^ k *
          Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) -
            Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) /
              ((c : ℂ) * (reducedC1 p c : ℂ))) * C₂ * θ₁₂ := by
          dsimp [F1, F2, F3]; rw [hexp_tot, div_eq_iff he_tau2]; ring

/-- Modular transformation formula (case $c \nmid p$) for $C_k(e^{2\pi i a / c};
e^{2\pi i \tau_1})$ when $c$ is odd and $\gcd(a, c) = 1$, expressed via the auxiliary
Appell--Lerch series `kCrankAuxSeries`. -/
theorem kCrankGenSeries_tauOne_eq_not_dvd (k : ℕ) {c p : ℕ} (hc : 0 < c) (hc_odd : Odd c)
    (hp : 0 < p) (hndvd : ¬ c ∣ p) {a h h' : ℤ} (hcop : Int.gcd a c = 1)
    (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) :
    kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ))))
        (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)) =
      4 * Complex.I * (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c + 1) *
        Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) *
        dedekindOmega h p ^ k *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) /
            ((c : ℂ) * (reducedC1 p c : ℂ)) +
          2 * Real.pi * Complex.I * (a : ℂ) * (paramL a p c : ℂ) * (h' : ℂ) /
            ((c : ℂ) * (reducedC1 p c : ℂ)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((paramL a p c : ℂ) ^ 2 / (2 * (reducedC1 p c : ℂ) ^ 2)) * tauTwo h' p z) *
        kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
          ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) (tauTwo h' p z) := by
  set p₁ := reducedP1 p c; set c₁ := reducedC1 p c; set l := paramL a p c; set τ₂ := tauTwo h' p z
  have hτ2 : 0 < τ₂.im := im_tauTwo_pos hz hp
  have hl_bounds : 0 < l ∧ l < (c₁ : ℤ) := paramL_pos_and_lt hc hndvd hcop
  have hc1_pos : 0 < c₁ := by exact_mod_cast lt_trans hl_bounds.1 hl_bounds.2
  have ha : ¬ (c : ℤ) ∣ a := fun hdvd ↦ by
    have hg := Int.dvd_gcd hdvd dvd_rfl; rw [hcop] at hg
    have hc_le : c ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp (by exact_mod_cast hg))
    have hc_ne1 : c ≠ 1 := fun h1 ↦ hndvd (h1 ▸ one_dvd p)
    omega
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hc10 : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_pos.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hratio : (p : ℂ) * (c₁ : ℂ) = (c : ℂ) * (p₁ : ℂ) := by
    have h1 : p = p₁ * Nat.gcd p c := by
      dsimp [p₁]; rw [reducedP1_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left p c)).symm
    have h2 : c = c₁ * Nat.gcd p c := by
      dsimp [c₁]; rw [reducedC1_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right p c)).symm
    exact_mod_cast (by
      have heq : p₁ * Nat.gcd p c * c₁ = c₁ * Nat.gcd p c * p₁ := by ring
      rwa [← h1, ← h2] at heq : p * c₁ = c * p₁)
  set ω₃ : ℂ := -(h' : ℂ) * ((a : ℂ) / (c : ℂ)) + ((l : ℂ) / (c₁ : ℂ)) * τ₂
  have hω3 : ∀ m n : ℤ, ω₃ ≠ (m : ℂ) + (n : ℂ) * τ₂ := fun m n heq ↦ by
    have him := congrArg Complex.im heq
    have h1 : (-(h' : ℂ) * ((a : ℂ) / (c : ℂ))).im = 0 := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_im]
    have h2 : (((l : ℂ) / (c₁ : ℂ)) * τ₂).im = ((l : ℝ) / (c₁ : ℝ)) * τ₂.im := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.im_ofReal_mul]
    rw [Complex.add_im, h1, zero_add, h2, Complex.add_im, Complex.intCast_im, zero_add,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
    have hrat : (l : ℝ) / (c₁ : ℝ) = (n : ℝ) := mul_right_cancel₀ hτ2.ne' him
    have h01 : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
      rw [← hrat]; exact ⟨div_pos (by exact_mod_cast hl_bounds.1) (by exact_mod_cast hc1_pos),
        (div_lt_one (by exact_mod_cast hc1_pos)).mpr (by exact_mod_cast hl_bounds.2)⟩
    have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast h01.1, by exact_mod_cast h01.2⟩; omega
  have hsin3 : Complex.sin (Real.pi * ω₃) ≠ 0 := fun hs ↦ by
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs; refine hω3 m 0 ?_
    rw [Int.cast_zero, zero_mul, add_zero]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hm.trans (mul_comm _ _))
  set θ₃ := jacobiOddTheta ω₃ τ₂
  have hθ3 : θ₃ ≠ 0 := jacobiOddTheta_ne_zero hτ2 hω3
  set q₁ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  set x₃ := Complex.exp (2 * Real.pi * Complex.I * ω₃)
  have hq1_0 : q₁ ≠ 0 := Complex.exp_ne_zero _
  have hq1_norm : ‖q₁‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ₂, hτ2⟩
  have hx3_0 : x₃ ≠ 0 := Complex.exp_ne_zero _
  have hx3_pow : ∀ m : ℤ, x₃ * q₁ ^ m ≠ 1 := fun m heq ↦ by
    rw [show x₃ * q₁ ^ m = Complex.exp (2 * Real.pi * Complex.I * (ω₃ + (m : ℂ) * τ₂)) by
      dsimp [x₃, q₁]; rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring] at heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
    exact hω3 n (-m) (mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (2 : ℂ) * Real.pi * Complex.I ≠ 0) (by push_cast; linear_combination hn))
  set E₂ := Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ₂ / 12)
  set s₃ := Complex.sin (Real.pi * ω₃)
  have he_tau2 : E₂ ≠ 0 := Complex.exp_ne_zero _
  have hη_pow : ModularForm.eta τ₂ ^ (3 - (k : ℤ)) =
      kCrankGenSeries k x₃ q₁ * θ₃ / (-2 * s₃ * E₂) := by
    have hCk3 := kCrankGenSeries_eq_eta_div_jacobiOddTheta k hτ2 hω3
    change kCrankGenSeries k x₃ q₁ =
      -2 * s₃ * E₂ * ModularForm.eta τ₂ ^ (3 - (k : ℤ)) / θ₃ at hCk3
    rw [hCk3, div_mul_cancel₀ _ hθ3,
      eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hsin3) he_tau2)]
    ring
  have hsin_div : (1 - x₃) / s₃ = -2 * Complex.I * Complex.exp (Real.pi * Complex.I * ω₃) := by
    set E := Complex.exp (Real.pi * Complex.I * ω₃)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have hE2 : x₃ = E ^ 2 := by dsimp [x₃, E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hs_eq : s₃ = (E⁻¹ - E) * Complex.I / 2 := by
      dsimp [s₃]; rw [Complex.sin, show Complex.exp (-(Real.pi * ω₃) * Complex.I) = E⁻¹ by
        dsimp [E]; rw [← Complex.exp_neg]; congr 1; ring,
        show Complex.exp (Real.pi * ω₃ * Complex.I) = E by dsimp [E]; congr 1; ring]
    have hEm : E⁻¹ - E ≠ 0 := fun h0 ↦ by apply hsin3; rw [show s₃ = 0 by rw [hs_eq, h0]; simp]
    have h1E2 : 1 - E ^ 2 ≠ 0 := by
      rw [← hE2]; exact sub_ne_zero.mpr (by simpa [x₃] using (hx3_pow 0).symm)
    rw [hE2, hs_eq]; field_simp [hE0, hEm, h1E2]; rw [Complex.I_sq]; ring
  have haux_series :
      (Complex.I / (2 * TauCeti.qPochhammerInf q₁ q₁ ^ k)) *
        Complex.exp (Real.pi * Complex.I * ω₃) *
          (∑' m : ℤ, (-1 : ℂ) ^ m * q₁ ^ (m * (m + 1) / 2) / (1 - x₃ * q₁ ^ m)) =
        kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
          ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) τ₂ := by
    rw [kCrankAuxSeries_def, mul_assoc, ← tsum_mul_left]; simp only [Complex.ofReal_natCast]
    congr 1; refine tsum_congr fun m ↦ ?_
    have hm2C : ((m * (m + 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
      have hC : (2 : ℂ) * ((m * (m + 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) := by
        exact_mod_cast two_mul_int_div_two (Int.even_mul_succ_self m).two_dvd
      linear_combination hC / 2
    have hexp1 : Complex.exp (Real.pi * Complex.I * ω₃) * q₁ ^ (m * (m + 1) / 2) =
        Complex.exp (-Real.pi * Complex.I * (((a * h' : ℤ) : ℝ) : ℂ) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℂ) * ((m : ℂ) + 1)) / 2 +
            (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (2 * (c : ℂ))) * τ₂) := by
      dsimp [q₁, ω₃]; rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; rw [hm2C]; field_simp [hc0, hc10]; ring
    have hexp2 : x₃ * q₁ ^ m =
        Complex.exp (-2 * Real.pi * Complex.I * (((a * h' : ℤ) : ℝ) : ℂ) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂) := by
      dsimp [x₃, q₁, ω₃]; rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hc0, hc10]; ring
    dsimp only [l, c₁] at hexp1 hexp2; rw [← hexp2, mul_assoc ((-1 : ℂ) ^ m), ← hexp1]; ring
  set E_r1 := Complex.exp (Real.pi * Complex.I *
    ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) ^ 2 / (c₁ : ℂ) ^ 2 * τ₂)
  set E_r2 := Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ) *
    (Complex.I * ((a : ℂ) / (c : ℂ)) / z))
  have hexp_all :
      Complex.exp ((k : ℂ) * Real.pi * Complex.I / (12 * (p : ℂ)) * ((h' : ℂ) + Complex.I * z) +
          Real.pi * (p : ℂ) * ((a : ℂ) / (c : ℂ)) ^ 2 / z) =
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
          2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * τ₂) *
        (E_r1 * E_r2 * E₂) := by
    have hp1_div : (p₁ : ℂ) = (p : ℂ) * (c₁ : ℂ) / (c : ℂ) :=
      (eq_div_iff hc0).mpr (by linear_combination hratio.symm)
    dsimp [E_r1, E_r2, E₂]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [τ₂]; rw [tauTwo_def, hp1_div]
    field_simp [hc0, hp0, hc10, hz0]; ring_nf; rw [Complex.I_sq]; ring
  have he_r1 : E_r1 ≠ 0 := Complex.exp_ne_zero _; have he_r2 : E_r2 ≠ 0 := Complex.exp_ne_zero _
  have hqp10 : TauCeti.qPochhammerInf q₁ q₁ ^ k ≠ 0 :=
    pow_ne_zero k (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1_norm hq1_norm)
  have hm1_ne : (-1 : ℂ) ^ (a * (p : ℤ) + l) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hm1_sq : ((-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c)) ^ 2 = 1 := by
    rw [sq, ← mul_zpow]; norm_num
  have hsign_pow : (-1 : ℂ) ^ (a * (p : ℤ) + l) * (-1 : ℂ) = (-1 : ℂ) ^ (a * (p : ℤ) + l + 1) :=
    (zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0) _).symm
  have hrol := jacobiOddTheta_rolon_not_dvd a h' hc hp hc_odd hz
  change jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) τ₂ =
    (-1 : ℂ) ^ (a * (p : ℤ) + l) * E_r1 * E_r2 * θ₃ at hrol
  rw [kCrankGenSeries_tauOne_aux k hc hp a ha hh' hz, hη_pow, hrol,
    kCrankGenSeries_eq_tsum k hq1_0 hq1_norm hx3_0 hx3_pow]
  set S := ∑' m : ℤ, (-1 : ℂ) ^ m * q₁ ^ (m * (m + 1) / 2) / (1 - x₃ * q₁ ^ m)
  dsimp only [l, c₁, p₁] at hsign_pow hexp_all hm1_ne E_r1 E_r2
  rw [hexp_all]
  have hden_lhs : (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c) * E_r1 * E_r2 * θ₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm1_ne he_r1) he_r2) hθ3
  have hden_s : -2 * s₃ * E₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hsin3) he_tau2
  have h1x_eq : 1 - x₃ = (-2 * Complex.I * Complex.exp (Real.pi * Complex.I * ω₃)) * s₃ := by
    rw [← hsin_div, div_mul_cancel₀ _ hsin3]
  rw [div_eq_iff hden_lhs, h1x_eq]
  have hnum_split :
      (-2 * Complex.I * Complex.exp (Real.pi * Complex.I * ω₃) * s₃ /
          TauCeti.qPochhammerInf q₁ q₁ ^ k * (S * θ₃) / (-2 * s₃ * E₂)) =
        (Complex.exp (Real.pi * Complex.I * ω₃) * S) / (TauCeti.qPochhammerInf q₁ q₁ ^ k * E₂) *
          Complex.I * θ₃ := by
    have hden_tot : TauCeti.qPochhammerInf q₁ q₁ ^ k * E₂ ≠ 0 := mul_ne_zero hqp10 he_tau2
    rw [div_eq_iff hden_s, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_eq_div_iff hqp10 hden_tot]
    ring
  rw [mul_assoc _ _ θ₃, hnum_split]
  have hS_eq : Complex.exp (Real.pi * Complex.I * ω₃) * S /
        TauCeti.qPochhammerInf q₁ q₁ ^ k =
      (-2 * Complex.I) * kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
        ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) τ₂ := by
    rw [← haux_series]
    set Q := TauCeti.qPochhammerInf q₁ q₁ ^ k
    set Eω := Complex.exp (Real.pi * Complex.I * ω₃)
    field_simp [hqp10]; rw [Complex.I_sq]; ring
  have hE2_ne : E₂ ≠ 0 := he_tau2
  set G₁ := Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) /
    ((c : ℂ) * (c₁ : ℂ)) + 2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) /
    ((c : ℂ) * (c₁ : ℂ)) + (k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z))
  set G₂ := Complex.exp (-2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * τ₂)
  have hdiv_e2 : Complex.exp (Real.pi * Complex.I * ω₃) * S /
        (TauCeti.qPochhammerInf q₁ q₁ ^ k * E₂) * E₂ =
      Complex.exp (Real.pi * Complex.I * ω₃) * S / TauCeti.qPochhammerInf q₁ q₁ ^ k := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hE2_ne]
  have hpre :
      (-2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * z ^ ((k : ℂ) / 2 - 1) *
          dedekindOmega h p ^ k * (G₁ * G₂ * (E_r1 * E_r2 * E₂)) *
          ((Complex.exp (Real.pi * Complex.I * ω₃) * S) /
            (TauCeti.qPochhammerInf q₁ q₁ ^ k * E₂) * Complex.I * θ₃)) =
        -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * Complex.I *
          z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k * G₁ * G₂ *
          (Complex.exp (Real.pi * Complex.I * ω₃) * S / TauCeti.qPochhammerInf q₁ q₁ ^ k) *
          (E_r1 * E_r2 * θ₃) := by
    calc _ = -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * Complex.I *
          z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k * G₁ * G₂ *
          ((Complex.exp (Real.pi * Complex.I * ω₃) * S) /
            (TauCeti.qPochhammerInf q₁ q₁ ^ k * E₂) * E₂) * (E_r1 * E_r2 * θ₃) := by ring
      _ = _ := by rw [hdiv_e2]
  rw [hpre, hS_eq]
  calc -2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * Complex.I * Complex.I *
        z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k * G₁ * G₂ *
        (-2 * Complex.I * kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
          ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) τ₂) *
        (E_r1 * E_r2 * θ₃)
      = 4 * Complex.I * Complex.I ^ 2 * Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) *
          z ^ ((k : ℂ) / 2 - 1) * dedekindOmega h p ^ k * G₁ * G₂ *
          kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
            ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) τ₂ *
          (E_r1 * E_r2 * θ₃) * ((-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c)) ^ 2 := by
          rw [hm1_sq]; ring
    _ = 4 * Complex.I * (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c + 1) *
          Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) *
          dedekindOmega h p ^ k * G₁ * G₂ *
          kCrankAuxSeries k ((a * h' : ℤ) : ℝ)
            ((paramL a p c : ℝ) * (c : ℝ) / (reducedC1 p c : ℝ)) (c : ℝ) τ₂ *
          ((-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c) * E_r1 * E_r2 * θ₃) := by
          rw [Complex.I_sq, ← hsign_pow]; ring

/-! ### 3. Geometric-Series Splitting and Tail Bounds -/

private lemma tsum_int_eq_zero_add_pos_add_neg {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) +
      (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  obtain ⟨hnat, hneg⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have hneg1 : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hneg
  rw [tsum_of_nat_of_neg_add_one hnat (by simpa only [Nat.cast_add, Nat.cast_one] using hneg1),
    hnat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

/-- Power-series expansion `(q; q)_∞^{-k} = ∑_{n=0}^∞ p_k(n) q^n` for `‖q‖ < 1`. -/
theorem inv_qPochhammerInf_pow_eq_tsum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (TauCeti.qPochhammerInf q q)⁻¹ ^ k = ∑' n : ℕ, (coloredPartitionCount k n : ℂ) * q ^ n := by
  have hm : Multipliable (fun j : ℕ ↦ 1 - q ^ (j + 1)) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have htp0 : (∏' j : ℕ, (1 - q ^ (j + 1))) ^ k ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact pow_ne_zero k (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have ht1 : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, ((1 - q ^ (j + 1)) ^ k)⁻¹) atTop
      (𝓝 ((TauCeti.qPochhammerInf q q)⁻¹ ^ k)) := by
    have ht := (hm.hasProd.tendsto_prod_nat.pow k).inv₀ htp0
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq, ← inv_pow] at ht
    exact ht.congr fun N ↦ by simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hp2 := Combinatorics.hasProd_complex_weightedPartitionCount
    (Combinatorics.hasPolyWeightGrowth_const k) hq
  simp_rw [← coloredPartitionCount_eq_weightedPartitionCount] at hp2
  exact tendsto_nhds_unique ht1 hp2.tendsto_prod_nat

/-- Remainder norm bound `‖(q; q)_∞^{-k} - 1‖ ≤ ∑' n, p_k(n + 1) * ‖q‖ ^ (n + 1)`
for `‖q‖ < 1`. -/
theorem norm_inv_qPochhammerInf_pow_sub_one_le (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1‖ ≤
      ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * ‖q‖ ^ (n + 1) := by
  have hs : Summable fun n : ℕ ↦ (coloredPartitionCount k n : ℂ) * q ^ n := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact Combinatorics.summable_complex_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const k) hq
  have hnorm : Summable fun n : ℕ ↦ ‖(coloredPartitionCount k (n + 1) : ℂ) * q ^ (n + 1)‖ := by
    have h0 := (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const k) hq).comp_injective Nat.succ_injective
    exact h0.congr fun n ↦ by simp [coloredPartitionCount_eq_weightedPartitionCount]
  rw [inv_qPochhammerInf_pow_eq_tsum k hq, hs.tsum_eq_zero_add]
  simp only [coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one,
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hnorm).trans_eq
    (tsum_congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast])

/-- Uniform remainder bound `‖(q; q)_∞^{-k} - 1‖ ≤ c₁(k)` on `‖q‖ ≤ exp(-π)`. -/
theorem norm_inv_qPochhammerInf_pow_sub_one_le_exp (k : ℕ) {q : ℂ}
    (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1‖ ≤
      ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + 1)) := by
  have hpi1 : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq_lt : ‖q‖ < 1 := lt_of_le_of_lt hq hpi1
  have hs_succ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Summable fun n : ℕ ↦ (coloredPartitionCount k (n + 1) : ℝ) * r ^ (n + 1) := by
    have h0 := (Combinatorics.summable_real_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const k) (by rwa [abs_of_nonneg hr0])).comp_injective
      Nat.succ_injective
    exact h0.congr fun n ↦ by simp [coloredPartitionCount_eq_weightedPartitionCount]
  refine (norm_inv_qPochhammerInf_pow_sub_one_le k hq_lt).trans (Summable.tsum_le_tsum (fun n ↦ ?_)
    (hs_succ ‖q‖ (norm_nonneg q) hq_lt)
    ((hs_succ _ (Real.exp_pos _).le hpi1).congr fun n ↦ by
      rw [← Real.exp_nat_mul]; congr 2; push_cast; ring))
  rw [show -Real.pi * ((n : ℝ) + 1) = ↑(n + 1) * (-Real.pi) by push_cast; ring, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq _) (Nat.cast_nonneg _)

/-- Uniform bound `‖(q; q)_∞^{-k}‖ ≤ 1 + c₁(k)` on `‖q‖ ≤ exp(-π)`. -/
theorem norm_inv_qPochhammerInf_pow_le_exp (k : ℕ) {q : ℂ} (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ ^ k‖ ≤
      1 + ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) *
        Real.exp (-Real.pi * ((n : ℝ) + 1)) := by
  have h := norm_add_le (1 : ℂ) ((TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1)
  rw [add_sub_cancel, norm_one] at h; linarith [norm_inv_qPochhammerInf_pow_sub_one_le_exp k hq]

private lemma one_sub_mul_ne_zero_of_norm_eq_one {x w : ℂ} (hx : ‖x‖ = 1) (hw : ‖w‖ < 1) :
    1 - x * w ≠ 0 := fun h0 ↦ by
  have hn : ‖x * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul, hx, one_mul] at hn; linarith

private lemma appell_neg_term_eq {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hxnorm : ‖x‖ = 1)
    (m : ℕ) :
    (1 - x) * ((-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) *
        q ^ ((-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) + 1) / 2) /
        (1 - x * q ^ (-((m + 1 : ℕ) : ℤ)))) =
      (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
        ((1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1))) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxnorm
  have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hden' : 1 - x⁻¹ * q ^ (m + 1) ≠ 0 := one_sub_mul_ne_zero_of_norm_eq_one
    (by rw [norm_inv, hxnorm, inv_one])
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
  have hfac : 1 - x * (q ^ (m + 1))⁻¹ = -(x * (q ^ (m + 1))⁻¹) * (1 - x⁻¹ * q ^ (m + 1)) := by
    field_simp [hx0, hqm]; ring
  rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m from rfl, int_tri_negSucc, neg_one_zpow_negSucc,
    zpow_natCast, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, hfac, ← nat_tri_succ m,
    pow_add, show (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) by rw [pow_succ]; ring]
  field_simp [hx0, hqm, hden']; ring

/-- Bilateral split of `kCrankGenSeries k x q - 1` (`\eqref{S-2-2}`) on `‖x‖ = 1`, `x ≠ 1`,
`q ≠ 0`, `‖q‖ < 1`. -/
theorem kCrankGenSeries_sub_one_eq (k : ℕ) {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hxnorm : ‖x‖ = 1) (hx1 : x ≠ 1) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
      ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1)))) ∧
    kCrankGenSeries k x q - 1 =
      ((TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1) +
      (TauCeti.qPochhammerInf q q)⁻¹ ^ k *
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
          ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1))) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxnorm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hs := summable_kCrankAppellTerm (x := x) hq0 hq hx0
  obtain ⟨hnat, hneg0⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  let fp : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ ((n + 1 : ℕ) : ℤ) *
    q ^ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) / 2) / (1 - x * q ^ ((n + 1 : ℕ) : ℤ))
  let fn : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) *
    q ^ ((-((n + 1 : ℕ) : ℤ)) * ((-((n + 1 : ℕ) : ℤ)) + 1) / 2) /
    (1 - x * q ^ (-((n + 1 : ℕ) : ℤ)))
  have hfp : Summable fp := (summable_nat_add_iff 1).mpr hnat
  have hfn : Summable fn := by simpa [fn, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr hneg0
  have hpos_eq (m : ℕ) : (1 - x) * fp m =
      (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) * ((1 - x) / (1 - x * q ^ (m + 1))) := by
    dsimp [fp]; rw [← Nat.cast_succ, int_tri_ofNat, zpow_natCast, zpow_natCast, zpow_natCast]
    change (1 - x) * ((-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) / (1 - x * q ^ (m + 1))) = _
    set pwr : ℕ := (m + 1) * (m + 2) / 2; ring
  have hpos := (hfp.mul_left (1 - x)).congr hpos_eq
  have hneg := (hfn.mul_left (1 - x)).congr (appell_neg_term_eq hq0 hq hxnorm)
  refine ⟨(hpos.add hneg).congr fun m ↦ by ring, ?_⟩
  have hsplit := tsum_int_eq_zero_add_pos_add_neg hs
  have h0 : (-1 : ℂ) ^ (0 : ℤ) * q ^ ((0 : ℤ) * ((0 : ℤ) + 1) / 2) / (1 - x * q ^ (0 : ℤ)) =
      (1 - x)⁻¹ := by simp
  rw [h0] at hsplit
  set P := (TauCeti.qPochhammerInf q q)⁻¹ ^ k
  rw [kCrankGenSeries_eq_tsum_of_norm_eq_one k hq0 hq hxnorm hx1, hsplit,
    div_eq_mul_inv _ (TauCeti.qPochhammerInf q q ^ k), ← inv_pow]
  have hsum_eq : (1 - x) * ((1 - x)⁻¹ + (∑' n : ℕ, fp n) + ∑' n : ℕ, fn n) = 1 +
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
        ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1))) := by
    rw [mul_add, mul_add, mul_inv_cancel₀ h1x, ← tsum_mul_left, ← tsum_mul_left,
      tsum_congr hpos_eq, tsum_congr (appell_neg_term_eq hq0 hq hxnorm), add_assoc,
      ← hpos.tsum_add hneg]
    congr 1; exact tsum_congr fun m ↦ by ring
  linear_combination P * hsum_eq

private lemma neg_cos_pi_div_le_cos_two_pi_mul_nat {d m : ℕ} (hm : m ≤ d) :
    -Real.cos (Real.pi / ((2 * d + 1 : ℕ) : ℝ)) ≤
      Real.cos (2 * Real.pi * (m : ℝ) / ((2 * d + 1 : ℕ) : ℝ)) := by
  have hc0 : ((2 * d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.cos_pi_sub]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [show (0 : ℝ) ≤ Real.pi / ((2 * d + 1 : ℕ) : ℝ) by positivity]) ?_
  have hm2 : 2 * (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ 2 * d)
  rw [show Real.pi - Real.pi / ((2 * d + 1 : ℕ) : ℝ) =
      Real.pi * (2 * (d : ℝ)) / ((2 * d + 1 : ℕ) : ℝ) by push_cast; field_simp [hc0]; ring,
    show 2 * Real.pi * (m : ℝ) / ((2 * d + 1 : ℕ) : ℝ) =
      Real.pi * (2 * (m : ℝ)) / ((2 * d + 1 : ℕ) : ℝ) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 Real.pi_pos.le) (by positivity)

private lemma neg_cos_pi_div_le_cos_two_pi_mul {c : ℕ} (hc : 0 < c) (hc_odd : Odd c) (h : ℤ) :
    -Real.cos (Real.pi / (c : ℝ)) ≤ Real.cos (2 * Real.pi * (h : ℝ) / (c : ℝ)) := by
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let q : ℤ := h / (c : ℤ); let m : ℕ := (h % (c : ℤ)).toNat
  have hm_eq : (m : ℤ) = h % (c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg h (by omega))
  have hm_lt : m < c := by have := Int.emod_lt_of_pos h (by omega : (0 : ℤ) < (c : ℤ)); omega
  have hsplit : h = (c : ℤ) * q + (m : ℤ) := by
    rw [hm_eq, add_comm]; exact (Int.emod_add_mul_ediv h (c : ℤ)).symm
  rcases hc_odd with ⟨d, rfl⟩
  by_cases hm_half : m ≤ d
  · have hθ : 2 * Real.pi * (h : ℝ) / ((2 * d + 1 : ℕ) : ℝ) =
        2 * Real.pi * (m : ℝ) / ((2 * d + 1 : ℕ) : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hR : (h : ℝ) = ((2 * d + 1 : ℕ) : ℝ) * (q : ℝ) + (m : ℝ) := by exact_mod_cast hsplit
      rw [hR]; field_simp [hc0]; ring
    rw [hθ, Real.cos_add_int_mul_two_pi]; exact neg_cos_pi_div_le_cos_two_pi_mul_nat hm_half
  · let m' : ℕ := (2 * d + 1) - m
    have hθ : 2 * Real.pi * (h : ℝ) / ((2 * d + 1 : ℕ) : ℝ) =
        -(2 * Real.pi * (m' : ℝ) / ((2 * d + 1 : ℕ) : ℝ)) + ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hm' : (m : ℤ) = ((2 * d + 1 : ℕ) : ℤ) - (m' : ℤ) := by omega
      have hR : (h : ℝ) = ((2 * d + 1 : ℕ) : ℝ) * ((q + 1 : ℤ) : ℝ) - (m' : ℝ) := by
        exact_mod_cast (by linarith [hsplit, hm'] : h = ((2 * d + 1 : ℕ) : ℤ) * (q + 1) - (m' : ℤ))
      rw [hR]; field_simp [hc0]; ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    exact neg_cos_pi_div_le_cos_two_pi_mul_nat (by omega : m' ≤ d)

private lemma one_sub_r_mul_one_add_le_of_neg {r a u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : -r ≤ a ∧ a ≤ r) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (1 - r) ^ 2 * (1 + 2 * a + r ^ 2) ≤
      (1 - r ^ 2) ^ 2 + 4 * (a ^ 2 + u * a * (1 + r ^ 2) + u ^ 2 * r ^ 2) := by
  suffices h : 0 ≤ 2 * (1 - r) ^ 2 * (r - a) + 4 * (1 - r ^ 2) * a * (u + a) +
      4 * r ^ 2 * (u + a) ^ 2 by linarith
  rcases le_or_gt 0 a with ha0 | ha0
  · exact add_nonneg (add_nonneg (by positivity [sub_nonneg.mpr ha.2])
      (mul_nonneg (mul_nonneg (by nlinarith) ha0) (by linarith))) (by positivity)
  · set m : ℝ := -a; have hm0 : 0 < m := neg_pos.mpr ha0
    have hmr : m ≤ r := by dsimp [m]; linarith [ha.1]
    by_cases hmid : m * (1 + r ^ 2) ≤ 2 * r ^ 2
    · set D : ℝ := 2 * r ^ 2 - m * (1 + r ^ 2)
      have hD0 : 0 ≤ D := sub_nonneg.mpr hmid
      have hD2 : D ≤ 2 * r ^ 2 := by dsimp [D]; nlinarith
      have hdisc_id : (1 + r ^ 2) ^ 2 * (2 * r ^ 3 + 2 * r ^ 2 * m - (1 + r) ^ 2 * m ^ 2) =
          2 * r ^ 3 * (1 - r ^ 2) ^ 2 +
            D * (2 * r ^ 2 * (1 + 4 * r + r ^ 2) - (1 + r) ^ 2 * D) := by
        have hm_eq : m * (1 + r ^ 2) = 2 * r ^ 2 - D := by dsimp [D]; ring
        linear_combination (2 * r ^ 2 * (1 + r ^ 2) - (1 + r) ^ 2 * (2 * r ^ 2 - D) -
          (1 + r) ^ 2 * m * (1 + r ^ 2)) * hm_eq
      have hlin : 0 ≤ 2 * r ^ 2 * (1 + 4 * r + r ^ 2) - (1 + r) ^ 2 * D := by
        have := mul_le_mul_of_nonneg_left hD2 (sq_nonneg (1 + r)); nlinarith [sq_nonneg r]
      have hdisc_nn : 0 ≤ 2 * r ^ 3 + 2 * r ^ 2 * m - (1 + r) ^ 2 * m ^ 2 :=
        nonneg_of_mul_nonneg_right
          (by rw [hdisc_id]; exact add_nonneg (by positivity) (mul_nonneg hD0 hlin)) (by positivity)
      have hmul_id : r ^ 2 * (2 * (1 - r) ^ 2 * (r - a) + 4 * (1 - r ^ 2) * a * (u + a) +
            4 * r ^ 2 * (u + a) ^ 2) =
          (2 * r ^ 2 * (u + a) + (1 - r ^ 2) * a) ^ 2 +
            (1 - r) ^ 2 * (2 * r ^ 3 + 2 * r ^ 2 * m - (1 + r) ^ 2 * m ^ 2) := by
        dsimp [m]; ring
      exact nonneg_of_mul_nonneg_right (by rw [hmul_id]; positivity)
        (sq_pos_of_pos (lt_of_lt_of_le hm0 hmr))
    · have hbig : 2 * r ^ 2 < m * (1 + r ^ 2) := lt_of_not_ge hmid
      have hat1_nn : 0 ≤ 2 * (r + a) * (1 + 2 * a + r ^ 2) :=
        mul_nonneg (by linarith [ha.1]) (by nlinarith [sq_nonneg (1 - r)])
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hu1))
        (by nlinarith [sq_nonneg r] : 0 ≤ m * (1 + r ^ 2) - r ^ 2 * (1 + u)),
        show 2 * (1 - r) ^ 2 * (r - a) + 4 * (1 - r ^ 2) * a * (u + a) +
            4 * r ^ 2 * (u + a) ^ 2 - 2 * (r + a) * (1 + 2 * a + r ^ 2) =
          4 * (1 - u) * (m * (1 + r ^ 2) - r ^ 2 * (1 + u)) by
          rw [show a = -m by dsimp [m]; ring]; ring]

/-- Root-of-unity paired-fraction norm bound (`\eqref{S-2-3}`) for odd $c > 0$ and
$\lVert w \rVert < 1$. -/
theorem norm_one_sub_div_add_inv_le {c : ℕ} (hc : 0 < c) (hc_odd : Odd c) (h : ℤ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    let x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (c : ℂ)))
    ‖(1 - x) / (1 - x * w) + (1 - x⁻¹) / (1 - x⁻¹ * w)‖ ≤
      2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) / (1 - ‖w‖) := by
  intro x; set θ : ℝ := 2 * Real.pi * (h : ℝ) / (c : ℝ); set t : ℝ := Real.cos θ
  set r : ℝ := ‖w‖; set a : ℝ := w.re; set b : ℝ := w.im
  have hx_arg : 2 * Real.pi * Complex.I * ((h : ℂ) / (c : ℂ)) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  have hx_eq : x = (t : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    dsimp [x, t]; rw [hx_arg, Complex.exp_ofReal_mul_I]; ring
  have hxinv_eq : x⁻¹ = (t : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    dsimp [x, t]; rw [← Complex.exp_neg, hx_arg, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hsum_x : x + x⁻¹ = 2 * (t : ℂ) := by rw [hxinv_eq, hx_eq]; ring
  have hmul_x : x * x⁻¹ = 1 := by
    rw [hxinv_eq, hx_eq, show ((t : ℂ) + Complex.I * (Real.sin θ : ℂ)) *
        ((t : ℂ) - Complex.I * (Real.sin θ : ℂ)) = (t : ℂ) ^ 2 - Complex.I ^ 2 *
        (Real.sin θ : ℂ) ^ 2 by ring, Complex.I_sq, neg_one_mul, sub_neg_eq_add]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hx_norm : ‖x‖ = 1 := by dsimp [x]; rw [hx_arg, Complex.norm_exp_ofReal_mul_I]
  have hxw : 1 - x * w ≠ 0 := one_sub_mul_ne_zero_of_norm_eq_one hx_norm hw
  have hxinvw : 1 - x⁻¹ * w ≠ 0 :=
    one_sub_mul_ne_zero_of_norm_eq_one (by rw [norm_inv, hx_norm, inv_one]) hw
  have hden_fac : (1 - x * w) * (1 - x⁻¹ * w) = 1 - 2 * (t : ℂ) * w + w ^ 2 := by
    linear_combination -w * hsum_x + w ^ 2 * hmul_x
  have hden0 : 1 - 2 * (t : ℂ) * w + w ^ 2 ≠ 0 := hden_fac ▸ mul_ne_zero hxw hxinvw
  have hcomb : (1 - x) / (1 - x * w) + (1 - x⁻¹) / (1 - x⁻¹ * w) =
      2 * ((1 - t : ℝ) : ℂ) * (1 + w) / (1 - 2 * (t : ℂ) * w + w ^ 2) := by
    rw [← hden_fac, div_add_div _ _ hxw hxinvw]; congr 1
    push_cast; linear_combination -(1 + w) * hsum_x + 2 * w * hmul_x
  have hr0 : 0 ≤ r := norm_nonneg w; have hr1 : 0 < 1 - r := sub_pos.mpr hw
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (Real.cos_le_one θ)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [a, b]; ring
  have ha_le : |a| ≤ r := Complex.abs_re_le_norm w
  have h1w_sq : ‖1 + w‖ ^ 2 = 1 + 2 * a + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 + w).re = 1 + a := by simp [a]
    have him : (1 + w).im = b := by simp [b]
    rw [hre, him]; linarith
  have hden_sq : ‖1 - 2 * (t : ℂ) * w + w ^ 2‖ ^ 2 =
      (1 - r ^ 2) ^ 2 + 4 * (a ^ 2 - t * a * (1 + r ^ 2) + t ^ 2 * r ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 - 2 * (t : ℂ) * w + w ^ 2).re = 1 - 2 * t * a + (a ^ 2 - b ^ 2) := by
      simp [a, b, sq, Complex.mul_re]
    have him : (1 - 2 * (t : ℂ) * w + w ^ 2).im = -2 * t * b + 2 * a * b := by
      simp [a, b, sq, Complex.mul_im]; ring
    rw [hre, him, ← sq, ← sq, show (-2 * t * b + 2 * a * b) ^ 2 = 4 * b ^ 2 * (a - t) ^ 2 by ring,
      show b ^ 2 = r ^ 2 - a ^ 2 by linarith]; ring
  rw [hcomb, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg h1t]
  rcases le_or_gt 0 t with ht0 | ht0
  · rcases eq_or_lt_of_le (Real.cos_le_one θ) with ht1 | ht1
    · rw [show t = 1 from ht1, sub_self, mul_zero, zero_mul, zero_div]; positivity
    · have hden_ge : (1 - t) * (1 - r ^ 2) ≤ ‖1 - 2 * (t : ℂ) * w + w ^ 2‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [hden_sq, show (1 - r ^ 2) ^ 2 + 4 * (a ^ 2 - t * a * (1 + r ^ 2) + t ^ 2 * r ^ 2) =
            (1 - t ^ 2) * (1 - r ^ 2) ^ 2 + (2 * a - t * (1 + r ^ 2)) ^ 2 by ring]
        nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (1 - t) ^ 2 ≤ 1 - t ^ 2)
          (sq_nonneg (1 - r ^ 2)), sq_nonneg (2 * a - t * (1 + r ^ 2))]
      have h1w_le : ‖1 + w‖ ≤ 1 + r := (norm_add_le 1 w).trans_eq (by rw [norm_one])
      calc _ ≤ 2 * (1 - t) * (1 + r) / ((1 - t) * (1 - r ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1w_le (by positivity))
              (mul_pos (sub_pos.mpr ht1) (by nlinarith)) hden_ge
        _ = 2 / (1 - r) := by
            have ht_ne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
            have h1r_ne : 1 + r ≠ 0 := by positivity
            rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
              div_eq_div_iff (mul_ne_zero ht_ne (mul_ne_zero hr1.ne' h1r_ne)) hr1.ne']
            ring
        _ ≤ _ := div_le_div_of_nonneg_right
            (by nlinarith [abs_nonneg (Real.cos (Real.pi / (c : ℝ)))]) hr1.le
  · set u : ℝ := -t; have ht_eq : t = -u := by dsimp [u]; ring
    have hu0 : 0 < u := neg_pos.mpr ht0
    have hu_le_cos : u ≤ Real.cos (Real.pi / (c : ℝ)) := by
      have := neg_cos_pi_div_le_cos_two_pi_mul hc hc_odd h; dsimp [u, t]; linarith
    have hdiff_nn := one_sub_r_mul_one_add_le_of_neg hr0 hw (abs_le.mp ha_le) hu0
      (hu_le_cos.trans (Real.cos_le_one _))
    rw [show (1 - r ^ 2) ^ 2 + 4 * (a ^ 2 + u * a * (1 + r ^ 2) + u ^ 2 * r ^ 2) =
        ‖1 - 2 * (t : ℂ) * w + w ^ 2‖ ^ 2 by rw [hden_sq, ht_eq]; ring, ← h1w_sq] at hdiff_nn
    have hden_ge : (1 - r) * ‖1 + w‖ ≤ ‖1 - 2 * (t : ℂ) * w + w ^ 2‖ :=
      le_of_sq_le_sq (by rw [mul_pow]; exact hdiff_nn) (norm_nonneg _)
    have hden_pos : 0 < ‖1 - 2 * (t : ℂ) * w + w ^ 2‖ := norm_pos_iff.mpr hden0
    calc _ = 2 * (1 + u) * ((1 - r) * ‖1 + w‖) / ((1 - r) * ‖1 - 2 * (t : ℂ) * w + w ^ 2‖) := by
          rw [div_eq_div_iff hden_pos.ne' (mul_ne_zero hr1.ne' hden_pos.ne'), ht_eq]; ring
      _ ≤ 2 * (1 + u) / (1 - r) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge (by positivity))
            (by positivity)).trans_eq (by
              rw [div_eq_div_iff (mul_ne_zero hr1.ne' hden_pos.ne') hr1.ne']; ring)
      _ ≤ _ := div_le_div_of_nonneg_right
          (by rw [abs_of_pos (lt_of_lt_of_le hu0 hu_le_cos)]; linarith) hr1.le

private lemma summable_exp_tri_div (d : ℕ) :
    Summable fun m : ℕ ↦
      Real.exp (-Real.pi * (((m : ℝ) + ((d + 1 : ℕ) : ℝ)) *
          ((m : ℝ) + ((d + 2 : ℕ) : ℝ)) / 2)) /
        (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by
  set R : ℝ := Real.exp (-Real.pi)
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  refine (((summable_geometric_of_lt_one (Real.exp_pos _).le hR1).comp_injective
    Nat.succ_injective).div_const (1 - R)).of_nonneg_of_le (fun m ↦ div_nonneg
      (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (by positivity)))))
      (fun m ↦ ?_)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htri : (m : ℝ) + 1 ≤
      ((m : ℝ) + ((d + 1 : ℕ) : ℝ)) * ((m : ℝ) + ((d + 2 : ℕ) : ℝ)) / 2 := by push_cast; nlinarith
  have hnum : Real.exp (-Real.pi * (((m : ℝ) + ((d + 1 : ℕ) : ℝ)) *
      ((m : ℝ) + ((d + 2 : ℕ) : ℝ)) / 2)) ≤ R ^ (m + 1) := by
    dsimp [R]; rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by
      rw [show ((m + 1 : ℕ) : ℝ) * (-Real.pi) = -Real.pi * ((m : ℝ) + 1) by push_cast; ring]
      nlinarith [Real.pi_pos])
  have hden : 1 - R ≤ 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
    have := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hm0] : -Real.pi * ((m : ℝ) + 1) ≤
      -Real.pi)
    linarith
  exact div_le_div₀ (pow_nonneg (Real.exp_pos _).le _) hnum (by linarith) hden

/-- Uniform error bound (`\eqref{S-2-2}`, `\eqref{S-2-3}`, `L993`) for
`kCrankGenSeries k (e^{2πi h/c}) q - 1` when `Odd c`, `c ∤ h`, `q ≠ 0`, and `‖q‖ ≤ exp(-π)`. -/
theorem norm_kCrankGenSeries_exp_sub_one_le (k : ℕ) {c : ℕ} (hc : 0 < c) (hc_odd : Odd c)
    (h : ℤ) (hh : ¬ (c : ℤ) ∣ h) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (c : ℂ)))) q - 1‖ ≤
      (∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + 1))) +
        2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) *
          (1 + ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) *
            Real.exp (-Real.pi * ((n : ℝ) + 1))) *
          ∑' m : ℕ, Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
            (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (c : ℂ)))
  have hxnorm : ‖x‖ = 1 := by
    dsimp [x]; rw [show 2 * Real.pi * Complex.I * ((h : ℂ) / (c : ℂ)) =
      ((2 * Real.pi * (h : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hx1 : x ≠ 1 := fun h1 ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have heq : (h : ℂ) / (c : ℂ) = (m : ℂ) := mul_left_cancel₀
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
      (by linear_combination hm)
    have hmc : h = m * (c : ℤ) := by
      exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hc.ne' : (c : ℂ) ≠ 0)).mp heq
    exact hh ⟨m, by linarith⟩
  have hq_lt : ‖q‖ < 1 := lt_of_le_of_lt hq (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  obtain ⟨_, heq⟩ := kCrankGenSeries_sub_one_eq k hq0 hq_lt hxnorm hx1
  set M : ℝ := 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|); have hM0 : 0 ≤ M := by positivity
  have hc2_sum : Summable fun m : ℕ ↦
      Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
        (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by simpa using summable_exp_tri_div 0
  have hterm_le (m : ℕ) :
      ‖(-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
          ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1)))‖ ≤
        M * (Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
          (1 - Real.exp (-Real.pi * ((m : ℝ) + 1)))) := by
    have hqm_lt : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_lt (Nat.succ_ne_zero m)
    have hpair : _ ≤ M / (1 - ‖q ^ (m + 1)‖) := norm_one_sub_div_add_inv_le hc hc_odd h hqm_lt
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h2R : (2 : ℝ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    have hq_tri : ‖q‖ ^ ((m + 1) * (m + 2) / 2) ≤
        Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) := by
      rw [show -Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) =
        (((m + 1) * (m + 2) / 2 : ℕ) : ℝ) * (-Real.pi) by linear_combination Real.pi * h2R / 2,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg q) hq _
    have hqm_le : ‖q ^ (m + 1)‖ ≤ Real.exp (-Real.pi * ((m : ℝ) + 1)) := by
      rw [norm_pow, show -Real.pi * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * (-Real.pi) by
        push_cast; ring, Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg q) hq _
    have hden_pos : 0 < 1 - Real.exp (-Real.pi * ((m : ℝ) + 1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos])
        (by positivity)))
    refine (mul_le_mul hq_tri (hpair.trans (div_le_div_of_nonneg_left hM0 hden_pos (by linarith)))
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hsum_norm : Summable fun m : ℕ ↦ ‖(-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
      ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1)))‖ :=
    (hc2_sum.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htsum_le : ‖∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) *
      ((1 - x) / (1 - x * q ^ (m + 1)) + (1 - x⁻¹) / (1 - x⁻¹ * q ^ (m + 1)))‖ ≤
      M * ∑' m : ℕ, Real.exp (-Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2)) /
        (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (by
      rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hterm_le hsum_norm (hc2_sum.mul_left M))
  have h1 := norm_inv_qPochhammerInf_pow_sub_one_le_exp k hq
  have h2 := norm_inv_qPochhammerInf_pow_le_exp k hq
  rw [heq]; refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))).trans ?_
  refine (add_le_add h1 (mul_le_mul h2 htsum_le (norm_nonneg _)
    (le_trans (norm_nonneg _) h2))).trans_eq ?_; dsimp [M]; ring
end Papers.arxiv_2304_06316
