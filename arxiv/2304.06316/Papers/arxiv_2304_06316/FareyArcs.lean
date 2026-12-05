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

public import PaperLib.NumberTheory.Farey.Dissection
public import PaperLib.NumberTheory.Farey.Neighbors
public import Papers.arxiv_2304_06316.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Farey Dissection of `[0, 1]` and Circle-Method Chord Parameter Bounds

This module bridges the paper's Farey-neighbor denominator parameters `fareyLeftDenom` and
`fareyRightDenom` (`Papers.«arxiv-2304.06316».Defs`) with `Rat.fareyPred` and `Rat.fareySucc`
(`PaperLib.NumberTheory.Farey.Dissection`), proves the periodic Farey-arc decomposition of
unit-interval integrals, provides telescoping interval-splitting identities for the Farey-tail error
terms, and establishes the modulus, power, and real-part bounds on the circle-method chord
variable `z = p / n - i * p * Φ` (`main.tex:532–542, 589–597, 627, 640–652, 966–967` of
`main.tex`, `arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».fareyLeftDenom_le`, `Papers.«arxiv-2304.06316».fareyRightDenom_le`,
  `Papers.«arxiv-2304.06316».lt_fareyLeftDenom_add`,
  `Papers.«arxiv-2304.06316».lt_fareyRightDenom_add`
- `Papers.«arxiv-2304.06316».fareyPred_den_eq_fareyLeftDenom`,
  `Papers.«arxiv-2304.06316».fareySucc_den_eq_fareyRightDenom`
- `Papers.«arxiv-2304.06316».fareyArc_length_le`,
  `Papers.«arxiv-2304.06316».intervalIntegral_zero_one_eq_sum_fareyArc`
- `Papers.«arxiv-2304.06316».integral_neg_inv_mul_eq_sum_Ico`,
  `Papers.«arxiv-2304.06316».integral_inv_mul_eq_sum_Ico`,
  `Papers.«arxiv-2304.06316».sub_inv_mul_tail_le_two_div_mul_sqrt`
- `Papers.«arxiv-2304.06316».chordZ`, `Papers.«arxiv-2304.06316».chordZ_def`,
  `Papers.«arxiv-2304.06316».div_le_norm_chordZ`, `Papers.«arxiv-2304.06316».norm_chordZ_le`,
  `Papers.«arxiv-2304.06316».norm_chordZ_cpow_one_le`,
  `Papers.«arxiv-2304.06316».norm_chordZ_cpow_le`,
  `Papers.«arxiv-2304.06316».re_inv_chordZ_eq`,
  `Papers.«arxiv-2304.06316».re_inv_chordZ_ge_half_mul`,
  `Papers.«arxiv-2304.06316».norm_exp_chord_main_mul_q1_pow_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Farey arc decomposition (`L532–541`, `L640–643`, `L967`):
    `Papers.«arxiv-2304.06316».fareyPred_den_eq_fareyLeftDenom`,
    `Papers.«arxiv-2304.06316».fareySucc_den_eq_fareyRightDenom`,
    `Papers.«arxiv-2304.06316».fareyArc_length_le`,
    `Papers.«arxiv-2304.06316».intervalIntegral_zero_one_eq_sum_fareyArc`.
  - Tail integral splitting (`L579–581`, `L627`, `L649–652`):
    `Papers.«arxiv-2304.06316».integral_neg_pos_split`,
    `Papers.«arxiv-2304.06316».integral_neg_pos_sub_split`,
    `Papers.«arxiv-2304.06316».integral_neg_inv_mul_eq_sum_Ico`,
    `Papers.«arxiv-2304.06316».integral_inv_mul_eq_sum_Ico`.
  - Chord estimates (`L589–597`, `L966–967`):
    `Papers.«arxiv-2304.06316».div_le_norm_chordZ`, `Papers.«arxiv-2304.06316».norm_chordZ_le`,
    `Papers.«arxiv-2304.06316».norm_chordZ_cpow_one_le`,
    `Papers.«arxiv-2304.06316».norm_chordZ_cpow_le`,
    `Papers.«arxiv-2304.06316».re_inv_chordZ_ge_half_mul`,
    `Papers.«arxiv-2304.06316».norm_exp_chord_main_mul_q1_pow_le`.

## Formalization notes

At `main.tex:597, 1086`, the source writes `Re(1 / z) < p` on the Farey chord `z = p/n - i p Φ`;
in fact `Re(1 / z)` equals `n / p` at `Φ = 0` (`> p` when `p < √n`). The circle-method
estimates only need `Re(1 / z) ≥ p / 2` combined with the `q₁^r` (`r ≥ 1`) decay, proved in
`Papers.«arxiv-2304.06316».re_inv_chordZ_ge_half_mul` and
`Papers.«arxiv-2304.06316».norm_exp_chord_main_mul_q1_pow_le`.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-! ### 1. Farey-Neighbor Denominators `fareyLeftDenom` and `fareyRightDenom` -/

@[simp]
theorem fareyLeftDenom_zero_one (N : ℕ) : fareyLeftDenom 0 1 N = N := by
  simp [fareyLeftDenom_def]

@[simp]
theorem fareyRightDenom_zero_one (N : ℕ) : fareyRightDenom 0 1 N = N := by
  simp [fareyRightDenom_def]

/-- Upper bound `fareyLeftDenom h p N ≤ N`. -/
theorem fareyLeftDenom_le (h : ℤ) (p N : ℕ) : fareyLeftDenom h p N ≤ N := by
  rw [fareyLeftDenom_def]
  exact Nat.sub_le _ _

/-- Upper bound `fareyRightDenom h p N ≤ N`. -/
theorem fareyRightDenom_le (h : ℤ) (p N : ℕ) : fareyRightDenom h p N ≤ N := by
  rw [fareyRightDenom_def]
  exact Nat.sub_le _ _

/-- Lower gap bound `N < fareyLeftDenom h p N + p` for `1 ≤ p`. -/
theorem lt_fareyLeftDenom_add (h : ℤ) {p N : ℕ} (hp : 1 ≤ p) :
    N < fareyLeftDenom h p N + p := by
  rw [fareyLeftDenom_def]
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have h0 : 0 ≤ ((N : ℤ) + modNegInv h p) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hlt : ((N : ℤ) + modNegInv h p) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  omega

/-- Lower gap bound `N < fareyRightDenom h p N + p` for `1 ≤ p`. -/
theorem lt_fareyRightDenom_add (h : ℤ) {p N : ℕ} (hp : 1 ≤ p) :
    N < fareyRightDenom h p N + p := by
  rw [fareyRightDenom_def]
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have h0 : 0 ≤ ((N : ℤ) - modNegInv h p) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hlt : ((N : ℤ) - modNegInv h p) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  omega

/-- Congruence `(fareyLeftDenom h p N : ℤ) ≡ -modNegInv h p [ZMOD p]` for `1 ≤ p ≤ N`. -/
theorem fareyLeftDenom_modEq (h : ℤ) {p N : ℕ} (hp : 1 ≤ p) (_hpN : p ≤ N) :
    (fareyLeftDenom h p N : ℤ) ≡ -modNegInv h p [ZMOD (p : ℤ)] := by
  rw [fareyLeftDenom_def]
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  set r : ℤ := ((N : ℤ) + modNegInv h p) % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpZ.ne'
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hle : r.toNat ≤ N := by omega
  rw [Nat.cast_sub hle, Int.toNat_of_nonneg hr0]
  have hr_mod : r ≡ (N : ℤ) + modNegInv h p [ZMOD (p : ℤ)] := Int.mod_modEq _ _
  simpa using Int.ModEq.sub (Int.ModEq.refl (N : ℤ)) hr_mod

/-- Congruence `(fareyRightDenom h p N : ℤ) ≡ modNegInv h p [ZMOD p]` for `1 ≤ p ≤ N`. -/
theorem fareyRightDenom_modEq (h : ℤ) {p N : ℕ} (hp : 1 ≤ p) (_hpN : p ≤ N) :
    (fareyRightDenom h p N : ℤ) ≡ modNegInv h p [ZMOD (p : ℤ)] := by
  rw [fareyRightDenom_def]
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  set r : ℤ := ((N : ℤ) - modNegInv h p) % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpZ.ne'
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hle : r.toNat ≤ N := by omega
  rw [Nat.cast_sub hle, Int.toNat_of_nonneg hr0]
  have hr_mod : r ≡ (N : ℤ) - modNegInv h p [ZMOD (p : ℤ)] := Int.mod_modEq _ _
  simpa using Int.ModEq.sub (Int.ModEq.refl (N : ℤ)) hr_mod

private lemma rat_num_den_of_coprime {p h : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime h p) :
    ((h : ℚ) / (p : ℚ)).num = (h : ℤ) ∧ ((h : ℚ) / (p : ℚ)).den = p := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have hcopZ : IsCoprime (h : ℤ) (p : ℤ) := by simpa using hcop.isCoprime
  have hnum : ((h : ℚ) / (p : ℚ)).num = (h : ℤ) := by
    simpa using Rat.num_div_eq_of_isCoprime hpZ hcopZ
  have hden : (((h : ℚ) / (p : ℚ)).den : ℤ) = (p : ℤ) := by
    simpa using Rat.den_div_eq_of_isCoprime hpZ hcopZ
  exact ⟨hnum, Int.ofNat.inj hden⟩

private lemma modEq_neg_modNegInv_of_mul_modEq_one {h : ℤ} {p : ℕ} (hp : 1 ≤ p)
    (hcop : Int.gcd h p = 1) {x : ℤ} (hx : h * x ≡ 1 [ZMOD (p : ℤ)]) :
    x ≡ -modNegInv h p [ZMOD (p : ℤ)] := by
  have : NeZero p := ⟨by omega⟩
  have hm := mul_modNegInv_modEq_neg_one hcop
  have hunit : IsUnit (h : ZMod p) := by
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    refine IsUnit.of_mul_eq_one (u : ZMod p) ?_
    have hZ := congrArg (Int.cast : ℤ → ZMod p) huv
    push_cast at hZ
    simpa [ZMod.natCast_self, mul_comm] using hZ
  rw [← ZMod.intCast_eq_intCast_iff] at hx hm ⊢
  push_cast at hx hm ⊢
  refine hunit.mul_left_cancel ?_
  calc (h : ZMod p) * (x : ZMod p) = 1 := hx
    _ = -(-1) := by ring
    _ = -((h : ZMod p) * (modNegInv h p : ZMod p)) := by rw [hm]
    _ = (h : ZMod p) * (-(modNegInv h p : ZMod p)) := by ring

private lemma modEq_modNegInv_of_mul_modEq_neg_one {h : ℤ} {p : ℕ} (hp : 1 ≤ p)
    (hcop : Int.gcd h p = 1) {x : ℤ} (hx : h * x ≡ -1 [ZMOD (p : ℤ)]) :
    x ≡ modNegInv h p [ZMOD (p : ℤ)] := by
  have hm := modEq_neg_modNegInv_of_mul_modEq_one hp hcop (x := -x) (by simpa using hx.neg)
  simpa using hm.neg

/-- Exact identification `(Rat.fareyPred N (h / p)).den = fareyLeftDenom h p N` for `2 ≤ p ≤ N`
and `h ∈ coprimeResidues p`. -/
theorem fareyPred_den_eq_fareyLeftDenom {N p h : ℕ} (hp : 2 ≤ p) (hpN : p ≤ N)
    (hh : h ∈ coprimeResidues p) :
    (Rat.fareyPred N ((h : ℚ) / (p : ℚ))).den = fareyLeftDenom h p N := by
  rw [coprimeResidues_def, mem_filter, mem_range] at hh
  rcases hh with ⟨hhp, hcop⟩
  have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop; omega
  set r : ℚ := (h : ℚ) / (p : ℚ)
  have ⟨hr_num, hr_den⟩ := rat_num_den_of_coprime (by omega : 1 ≤ p) hcop
  have hr0 : 0 < r := div_pos (by positivity) (by positivity)
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hhp.le)
  have hr_mem : r ∈ Rat.fareyFinset N :=
    Rat.mem_fareyFinset.mpr ⟨⟨hr0.le, hr1⟩, hr_den ▸ hpN⟩
  have hcon := Rat.isConsecutiveFarey_fareyPred hr_mem hr0
  set q := Rat.fareyPred N r
  have hq_le : q.den ≤ N := (Rat.mem_fareyFinset.mp hcon.left_mem).2
  have hq_add : N < q.den + p := hr_den ▸ hcon.lt_add_den
  have hdet : r.num * (q.den : ℤ) - q.num * (r.den : ℤ) = 1 := by
    simpa [Int.areFareyNeighbors_iff, Rat.reducedPair_fst, Rat.reducedPair_snd] using
      hcon.areFareyNeighbors_reducedPair
  rw [hr_num, hr_den] at hdet
  have hmul : (h : ℤ) * (q.den : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-q.num, by linarith⟩
  have hq_mod := modEq_neg_modNegInv_of_mul_modEq_one (by omega)
    (by simpa [Int.gcd_def] using hcop.gcd_eq_one) hmul
  have hNq_mod : (N : ℤ) - (q.den : ℤ) ≡ (N : ℤ) + modNegInv h p [ZMOD (p : ℤ)] := by
    simpa [sub_neg_eq_add] using Int.ModEq.sub (Int.ModEq.refl (N : ℤ)) hq_mod
  have hNq_eq : (N : ℤ) - (q.den : ℤ) = ((N : ℤ) + modNegInv h p) % (p : ℤ) :=
    (Int.emod_eq_of_lt (by omega) (by omega)).symm.trans hNq_mod
  have hsub_eq : N - q.den = (((N : ℤ) + modNegInv h p) % (p : ℤ)).toNat := by omega
  rw [fareyLeftDenom_def, ← hsub_eq]
  omega

/-- Boundary identification `(Rat.fareyPred N 1).den = fareyLeftDenom 0 1 N` for `1 ≤ N`. -/
theorem fareyPred_one_den_eq_fareyLeftDenom {N : ℕ} (hN : 1 ≤ N) :
    (Rat.fareyPred N 1).den = fareyLeftDenom 0 1 N := by
  rw [Rat.fareyPred_one_right hN, fareyLeftDenom_zero_one]
  have hN1 : (N : ℚ) - 1 = ((N - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hN1]
  have hcop : Nat.Coprime (N - 1) N := by
    rw [show N = (N - 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact (rat_num_den_of_coprime hN hcop).2

/-- Exact identification `(Rat.fareySucc N (h / p)).den = fareyRightDenom h p N` for `1 ≤ p ≤ N`
and `h ∈ coprimeResidues p`. -/
theorem fareySucc_den_eq_fareyRightDenom {N p h : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    (hh : h ∈ coprimeResidues p) :
    (Rat.fareySucc N ((h : ℚ) / (p : ℚ))).den = fareyRightDenom h p N := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [coprimeResidues_one, mem_singleton] at hh
    subst hh
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, Rat.fareySucc_zero hpN, one_div,
      fareyRightDenom_zero_one]
    have hcop : Nat.Coprime 1 N := Nat.coprime_one_left N
    simpa using (rat_num_den_of_coprime hpN hcop).2
  · rw [coprimeResidues_def, mem_filter, mem_range] at hh
    rcases hh with ⟨hhp, hcop⟩
    set r : ℚ := (h : ℚ) / (p : ℚ)
    have ⟨hr_num, hr_den⟩ := rat_num_den_of_coprime hp hcop
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hhp)
    have hr_mem : r ∈ Rat.fareyHalfOpenFinset N :=
      Rat.mem_fareyHalfOpenFinset.mpr ⟨⟨hr0, hr1⟩, hr_den ▸ hpN⟩
    have hcon := Rat.isConsecutiveFarey_fareySucc hr_mem
    set s := Rat.fareySucc N r
    have hs_le : s.den ≤ N := (Rat.mem_fareyFinset.mp hcon.right_mem).2
    have hs_add : N < p + s.den := hr_den ▸ hcon.lt_add_den
    have hmul : (h : ℤ) * (s.den : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      have hm := hcon.den_mul_num_modEq
      rw [hr_num, hr_den] at hm
      simpa only [mul_comm] using hm
    have hs_mod := modEq_modNegInv_of_mul_modEq_neg_one hp
      (by simpa [Int.gcd_def] using hcop.gcd_eq_one) hmul
    have hNs_mod : (N : ℤ) - (s.den : ℤ) ≡ (N : ℤ) - modNegInv h p [ZMOD (p : ℤ)] :=
      Int.ModEq.sub (Int.ModEq.refl (N : ℤ)) hs_mod
    have hNs_eq : (N : ℤ) - (s.den : ℤ) = ((N : ℤ) - modNegInv h p) % (p : ℤ) :=
      (Int.emod_eq_of_lt (by omega) (by omega)).symm.trans hNs_mod
    have hsub_eq : N - s.den = (((N : ℤ) - modNegInv h p) % (p : ℤ)).toNat := by omega
    rw [fareyRightDenom_def, ← hsub_eq]
    omega

/-! ### 2. Farey Integral Dissection and Tail Interval Splitting -/

/-- Upper bound `1 / (p * (N + 1)) ≤ 1 / (p * √n)` for `n ≥ 1`, `N = Nat.sqrt n`, and `p ≥ 1`. -/
theorem inv_mul_sqrt_add_one_le {n p : ℕ} (_hn : 1 ≤ n) (hp : 1 ≤ p) :
    1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) ≤ 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
  have hlt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
    have hnat : n < (Nat.sqrt n + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n
    have hreal : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by exact_mod_cast hnat
    exact (Real.sqrt_lt' (by positivity)).mpr hreal
  have hden_pos : 0 < (p : ℝ) * Real.sqrt (n : ℝ) := by
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))
  refine one_div_le_one_div_of_le hden_pos ?_
  exact mul_le_mul_of_nonneg_left hlt.le (by positivity)

/-- Combined Farey arc length bound `ϑ'_{h,p} + ϑ''_{h,p} ≤ 2 / (p * √n)` (`main.tex:967`). -/
theorem fareyArc_length_le {n p : ℕ} (h : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    1 / ((p : ℝ) * ((fareyLeftDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ))) +
        1 / ((p : ℝ) * ((fareyRightDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ))) ≤
      2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
  have hL : (Nat.sqrt n : ℝ) + 1 ≤ (fareyLeftDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ) := by
    exact_mod_cast lt_fareyLeftDenom_add h hp
  have hR : (Nat.sqrt n : ℝ) + 1 ≤ (fareyRightDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ) := by
    exact_mod_cast lt_fareyRightDenom_add h hp
  have hN1_pos : 0 < (p : ℝ) * ((Nat.sqrt n : ℝ) + 1) := by positivity
  have h1 : 1 / ((p : ℝ) * ((fareyLeftDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ))) ≤
      1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) :=
    one_div_le_one_div_of_le hN1_pos (mul_le_mul_of_nonneg_left hL (by positivity))
  have h2 : 1 / ((p : ℝ) * ((fareyRightDenom h p (Nat.sqrt n) : ℝ) + (p : ℝ))) ≤
      1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) :=
    one_div_le_one_div_of_le hN1_pos (mul_le_mul_of_nonneg_left hR (by positivity))
  have h3 := inv_mul_sqrt_add_one_le hn hp
  have htwo : 2 / ((p : ℝ) * Real.sqrt (n : ℝ)) =
      1 / ((p : ℝ) * Real.sqrt (n : ℝ)) + 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by ring
  rw [htwo]
  linarith

/-- **Farey dissection of `[0, 1]` for 1-periodic functions** (`main.tex:538–541`): for `1 ≤ N` and
any continuous `1`-periodic function `f : ℝ → E`, the integral over `[0, 1]` equals the sum over
`1 ≤ p ≤ N` and `h ∈ coprimeResidues p` of the integrals over `[-ϑ'_{h,p}, ϑ''_{h,p}]`. -/
theorem intervalIntegral_zero_one_eq_sum_fareyArc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ p ∈ Finset.Icc 1 N, ∑ h ∈ coprimeResidues p,
        ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
          f ((h : ℝ) / (p : ℝ) + Φ) := by
  rw [Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut hN (hf_cont.intervalIntegrable 0 1)]
  rw [Rat.fareyFinset_eq_insert_one hN, Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenFinset N)]
  rw [← Finset.insert_erase (Rat.zero_mem_fareyHalfOpenFinset hN),
    Finset.sum_insert (Finset.notMem_erase _ _)]
  have h1 :
      ∫ x in (Rat.fareyLeftCut N 1 : ℝ)..(Rat.fareyRightCut N 1 : ℝ), f x =
        ∫ Φ in (-(1 / (((1 : ℕ) : ℝ) * ((fareyLeftDenom 0 1 N : ℝ) + ((1 : ℕ) : ℝ)))))..0,
          f (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + Φ) := by
    rw [Rat.fareyLeftCut_one_right hN, Rat.fareyRightCut_one]
    push_cast
    rw [fareyLeftDenom_zero_one]
    have hcomp := intervalIntegral.integral_comp_add_left f (1 : ℝ)
      (a := -(1 / (1 * ((N : ℝ) + 1)))) (b := 0)
    have hb1 : 1 + -(1 / (1 * ((N : ℝ) + 1))) = (N : ℝ) / ((N : ℝ) + 1) := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN1]; ring
    have hb2 : (1 : ℝ) + 0 = 1 := add_zero 1
    rw [hb1, hb2] at hcomp
    rw [← hcomp]
    congr 1
    ext Φ
    rw [zero_div, zero_add, add_comm (1 : ℝ) Φ, hf_per Φ]
  have h0 :
      ∫ x in (Rat.fareyLeftCut N 0 : ℝ)..(Rat.fareyRightCut N 0 : ℝ), f x =
        ∫ Φ in (0 : ℝ)..(1 / (((1 : ℕ) : ℝ) * ((fareyRightDenom 0 1 N : ℝ) + ((1 : ℕ) : ℝ)))),
          f (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + Φ) := by
    rw [Rat.fareyLeftCut_zero, Rat.fareyRightCut_zero_right hN]
    push_cast
    rw [fareyRightDenom_zero_one]
    simp only [one_mul, zero_div, zero_add]
  have h01 :
      (∫ x in (Rat.fareyLeftCut N 1 : ℝ)..(Rat.fareyRightCut N 1 : ℝ), f x) +
          (∫ x in (Rat.fareyLeftCut N 0 : ℝ)..(Rat.fareyRightCut N 0 : ℝ), f x) =
        ∑ h ∈ coprimeResidues 1,
          ∫ Φ in (-(1 / (((1 : ℕ) : ℝ) * ((fareyLeftDenom h 1 N : ℝ) + ((1 : ℕ) : ℝ)))))..
              (1 / (((1 : ℕ) : ℝ) * ((fareyRightDenom h 1 N : ℝ) + ((1 : ℕ) : ℝ)))),
            f ((h : ℝ) / ((1 : ℕ) : ℝ) + Φ) := by
    rw [coprimeResidues_one, Finset.sum_singleton, h1, h0]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  have hrest :
      ∑ r ∈ (Rat.fareyHalfOpenFinset N).erase 0,
          ∫ x in (Rat.fareyLeftCut N r : ℝ)..(Rat.fareyRightCut N r : ℝ), f x =
        ∑ p ∈ Finset.Icc 2 N, ∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
            f ((h : ℝ) / (p : ℝ) + Φ) := by
    have hsigma :
        (∑ p ∈ Finset.Icc 2 N, ∑ h ∈ coprimeResidues p,
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ)))),
              f ((h : ℝ) / (p : ℝ) + Φ)) =
          ∑ x ∈ (Finset.Icc 2 N).sigma (fun p ↦ coprimeResidues p),
            ∫ Φ in (-(1 / ((x.1 : ℝ) * ((fareyLeftDenom x.2 x.1 N : ℝ) + (x.1 : ℝ)))))..
                (1 / ((x.1 : ℝ) * ((fareyRightDenom x.2 x.1 N : ℝ) + (x.1 : ℝ)))),
              f ((x.2 : ℝ) / (x.1 : ℝ) + Φ) :=
      (Finset.sum_sigma (Finset.Icc 2 N) (fun p ↦ coprimeResidues p)
        (fun x ↦ ∫ Φ in (-(1 / ((x.1 : ℝ) * ((fareyLeftDenom x.2 x.1 N : ℝ) + (x.1 : ℝ)))))..
            (1 / ((x.1 : ℝ) * ((fareyRightDenom x.2 x.1 N : ℝ) + (x.1 : ℝ)))),
          f ((x.2 : ℝ) / (x.1 : ℝ) + Φ))).symm
    rw [hsigma]
    symm
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ ↦ (x.snd : ℚ) / (x.fst : ℚ)) ?_ ?_ ?_ ?_
    · rintro ⟨p, h⟩ hx
      rw [mem_sigma, mem_Icc, coprimeResidues_def, mem_filter, mem_range] at hx
      dsimp only at hx ⊢
      rcases hx with ⟨⟨hp2, hpN⟩, ⟨hhp, hcop⟩⟩
      have hp1 : 1 ≤ p := by omega
      have ⟨_, hden⟩ := rat_num_den_of_coprime hp1 hcop
      have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      have hr0 : (0 : ℚ) < (h : ℚ) / (p : ℚ) := div_pos (by positivity) (by positivity)
      have hr1 : (h : ℚ) / (p : ℚ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast hhp)
      have hden_le : ((h : ℚ) / (p : ℚ)).den ≤ N := by rw [hden]; exact hpN
      exact Finset.mem_erase.mpr ⟨hr0.ne',
        Rat.mem_fareyHalfOpenFinset.mpr ⟨⟨hr0.le, hr1⟩, hden_le⟩⟩
    · rintro ⟨p₁, h₁⟩ hx₁ ⟨p₂, h₂⟩ hx₂ heq
      rw [mem_sigma, mem_Icc, coprimeResidues_def, mem_filter, mem_range] at hx₁ hx₂
      dsimp only at hx₁ hx₂ heq
      have hp1_pos : 1 ≤ p₁ := by omega
      have hp2_pos : 1 ≤ p₂ := by omega
      have hd1 := (rat_num_den_of_coprime hp1_pos hx₁.2.2).2
      have hd2 := (rat_num_den_of_coprime hp2_pos hx₂.2.2).2
      have hp_eq : p₁ = p₂ := by rw [← hd1, ← hd2, heq]
      subst hp_eq
      have hp_ne : (p₁ : ℚ) ≠ 0 := by positivity
      have hh_eq : (h₁ : ℚ) = (h₂ : ℚ) := (div_left_inj₀ hp_ne).mp heq
      have hh_nat : h₁ = h₂ := by exact_mod_cast hh_eq
      subst hh_nat
      rfl
    · intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hr0, hr_mem⟩
      rcases Rat.mem_fareyHalfOpenFinset.mp hr_mem with ⟨⟨hr_nn, hr1⟩, hr_den⟩
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nn hr0.symm
      have hp2 : 2 ≤ r.den := by
        by_contra hlt
        have hd1 : r.den = 1 := by have := r.den_pos; omega
        have hr_int : r = (r.num : ℚ) := by rw [← Rat.num_div_den r, hd1]; simp
        have h1 : (0 : ℤ) < r.num := by exact_mod_cast hr_int ▸ hr_pos
        have h2 : r.num < 1 := by exact_mod_cast hr_int ▸ hr1
        omega
      have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nn
      have hnum_lt : r.num.toNat < r.den := by
        have hlt : r.num < (r.den : ℤ) := by simpa using (Rat.lt_iff r 1).mp hr1
        omega
      have hcop : Nat.Coprime r.num.toNat r.den := by
        have hr_red := r.reduced
        rwa [← Int.natAbs_of_nonneg hnum_nn]
      refine ⟨⟨r.den, r.num.toNat⟩, ?_, ?_⟩
      · rw [mem_sigma, mem_Icc, coprimeResidues_def, mem_filter, mem_range]
        exact ⟨⟨hp2, hr_den⟩, ⟨hnum_lt, hcop⟩⟩
      · dsimp only
        rw [← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hnum_nn, Rat.num_div_den]
    · rintro ⟨p, h⟩ hx
      rw [mem_sigma, mem_Icc] at hx
      dsimp only at hx ⊢
      rcases hx with ⟨⟨hp2, hpN⟩, hh⟩
      have hh' := hh
      rw [coprimeResidues_def, mem_filter, mem_range] at hh'
      rcases hh' with ⟨hhp, hcop⟩
      have hp1 : 1 ≤ p := by omega
      have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      have ⟨_, hr_den⟩ := rat_num_den_of_coprime hp1 hcop
      set r : ℚ := (h : ℚ) / (p : ℚ)
      have hrR : (r : ℝ) = (h : ℝ) / (p : ℝ) := by dsimp only [r]; push_cast; rfl
      have hr0 : 0 < r := div_pos (by positivity) (by positivity)
      have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hhp)
      have hr_fin : r ∈ Rat.fareyFinset N :=
        Rat.mem_fareyFinset.mpr ⟨⟨hr0.le, hr1.le⟩, hr_den ▸ hpN⟩
      have hleft : (Rat.fareyLeftCut N r : ℝ) =
          (h : ℝ) / (p : ℝ) - 1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ))) := by
        have hsub := Rat.sub_fareyLeftCut_eq hr_fin hr0
        rw [hr_den, fareyPred_den_eq_fareyLeftDenom hp2 hpN hh] at hsub
        have hR := congrArg (Rat.cast : ℚ → ℝ) hsub
        push_cast at hR
        rw [hrR] at hR
        linarith
      have hright : (Rat.fareyRightCut N r : ℝ) =
          (h : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ))) := by
        have hsub := Rat.fareyRightCut_sub_eq hr_fin hr1
        rw [hr_den, fareySucc_den_eq_fareyRightDenom hp1 hpN hh] at hsub
        have hR := congrArg (Rat.cast : ℚ → ℝ) hsub
        push_cast at hR
        rw [hrR, add_comm (p : ℝ)] at hR
        linarith
      rw [hleft, hright]
      have hcomp := intervalIntegral.integral_comp_add_left f ((h : ℝ) / (p : ℝ))
        (a := -(1 / ((p : ℝ) * ((fareyLeftDenom h p N : ℝ) + (p : ℝ)))))
        (b := 1 / ((p : ℝ) * ((fareyRightDenom h p N : ℝ) + (p : ℝ))))
      simp [sub_eq_add_neg] at hcomp ⊢
  have hIcc_split : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext p; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp), ← h01, ← hrest]
  abel

/-- Three-piece symmetric interval splitting (`main.tex:580`):
`∫ Φ in (-a)..b, g Φ = ∫ Φ in (-c)..c, g Φ + ∫ Φ in (-a)..(-c), g Φ + ∫ Φ in c..b, g Φ`. -/
theorem integral_neg_pos_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : Continuous g) (a b c : ℝ) :
    ∫ Φ in (-a)..b, g Φ =
      (∫ Φ in (-c)..c, g Φ) + (∫ Φ in (-a)..(-c), g Φ) + (∫ Φ in c..b, g Φ) := by
  have h1 :
      (∫ Φ in (-a)..c, g Φ) = (∫ Φ in (-a)..(-c), g Φ) + (∫ Φ in (-c)..c, g Φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-a) (-c)) (hg.intervalIntegrable (-c) c)).symm
  have h2 :
      (∫ Φ in (-a)..b, g Φ) = (∫ Φ in (-a)..c, g Φ) + (∫ Φ in c..b, g Φ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-a) c) (hg.intervalIntegrable c b)).symm
  rw [h2, h1]
  abel

/-- Subtraction-form interval splitting (`main.tex:649`):
`∫ Φ in (-a)..b, g Φ = ∫ Φ in (-d)..d, g Φ - ∫ Φ in (-d)..(-a), g Φ - ∫ Φ in b..d, g Φ`. -/
theorem integral_neg_pos_sub_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : Continuous g) (a b d : ℝ) :
    ∫ Φ in (-a)..b, g Φ =
      (∫ Φ in (-d)..d, g Φ) - (∫ Φ in (-d)..(-a), g Φ) - (∫ Φ in b..d, g Φ) := by
  have h1 :
      (∫ Φ in (-d)..(-a), g Φ) + (∫ Φ in (-a)..b, g Φ) = ∫ Φ in (-d)..b, g Φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-d) (-a)) (hg.intervalIntegrable (-a) b)
  have h2 :
      (∫ Φ in (-d)..b, g Φ) + (∫ Φ in b..d, g Φ) = ∫ Φ in (-d)..d, g Φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-d) b) (hg.intervalIntegrable b d)
  rw [← h1] at h2
  exact eq_sub_of_add_eq (eq_sub_of_add_eq (by rw [← h2]; abel))

/-- Left-tail telescoping split over integer denominators (`main.tex:627, 652`). -/
theorem integral_neg_inv_mul_eq_sum_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {p a b : ℕ} (_hp : 1 ≤ p) (ha : 1 ≤ a) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume (-(1 / ((p : ℝ) * (a : ℝ))))
      (-(1 / ((p : ℝ) * (b : ℝ))))) :
    ∫ Φ in (-(1 / ((p : ℝ) * (a : ℝ))))..(-(1 / ((p : ℝ) * (b : ℝ)))), g Φ =
      ∑ ℓ ∈ Finset.Ico a b,
        ∫ Φ in (-(1 / ((p : ℝ) * (ℓ : ℝ))))..(-(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))), g Φ := by
  let pt : ℕ → ℝ := fun k ↦ -(1 / ((p : ℝ) * (k : ℝ)))
  change ∫ Φ in pt a..pt b, g Φ = ∑ ℓ ∈ Finset.Ico a b, ∫ Φ in pt ℓ..pt (ℓ + 1), g Φ
  have hmono : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → pt u ≤ pt v := fun u v hu huv ↦ by
    dsimp only [pt]
    have hu_pos : (0 : ℝ) < (p : ℝ) * (u : ℝ) := by positivity
    rw [neg_le_neg_iff]
    exact one_div_le_one_div_of_le hu_pos (mul_le_mul_of_nonneg_left (by exact_mod_cast huv)
      (by positivity))
  have hint : ∀ ℓ ∈ Set.Ico a b, IntervalIntegrable g volume (pt ℓ) (pt (ℓ + 1)) := by
    intro ℓ hℓ
    rcases Set.mem_Ico.mp hℓ with ⟨haℓ, hℓb⟩
    refine hg.mono ?_ le_rfl
    rw [Set.uIcc_of_le (hmono (by omega) (by omega)), Set.uIcc_of_le (hmono ha hab)]
    exact Set.Icc_subset_Icc (hmono ha haℓ) (hmono (by omega) hℓb)
  exact (intervalIntegral.sum_integral_adjacent_intervals_Ico hab hint).symm

/-- Right-tail telescoping split over integer denominators (`main.tex:627, 652`). -/
theorem integral_inv_mul_eq_sum_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {p a b : ℕ} (_hp : 1 ≤ p) (ha : 1 ≤ a) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume (1 / ((p : ℝ) * (b : ℝ)))
      (1 / ((p : ℝ) * (a : ℝ)))) :
    ∫ Φ in (1 / ((p : ℝ) * (b : ℝ)))..(1 / ((p : ℝ) * (a : ℝ))), g Φ =
      ∑ ℓ ∈ Finset.Ico a b,
        ∫ Φ in (1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))..(1 / ((p : ℝ) * (ℓ : ℝ))), g Φ := by
  let pt : ℕ → ℝ := fun k ↦ 1 / ((p : ℝ) * (k : ℝ))
  have hanti : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → pt v ≤ pt u := fun u v hu huv ↦ by
    dsimp only [pt]
    have hu_pos : (0 : ℝ) < (p : ℝ) * (u : ℝ) := by positivity
    exact one_div_le_one_div_of_le hu_pos (mul_le_mul_of_nonneg_left (by exact_mod_cast huv)
      (by positivity))
  have hint : ∀ ℓ ∈ Set.Ico a b, IntervalIntegrable g volume (pt ℓ) (pt (ℓ + 1)) := by
    intro ℓ hℓ
    rcases Set.mem_Ico.mp hℓ with ⟨haℓ, hℓb⟩
    refine hg.mono ?_ le_rfl
    rw [Set.uIcc_comm, Set.uIcc_of_le (hanti (by omega) (by omega)),
      Set.uIcc_of_le (hanti ha hab)]
    exact Set.Icc_subset_Icc (hanti (by omega) hℓb) (hanti ha haℓ)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico hab hint
  have hneg :
      (∫ Φ in pt b..pt a, g Φ) = -(∫ Φ in pt a..pt b, g Φ) :=
    intervalIntegral.integral_symm (pt a) (pt b)
  change ∫ Φ in pt b..pt a, g Φ = ∑ ℓ ∈ Finset.Ico a b, ∫ Φ in pt (ℓ + 1)..pt ℓ, g Φ
  rw [hneg, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [intervalIntegral.integral_symm (pt ℓ) (pt (ℓ + 1))]

/-- Tail-interval measure bound `1/(p (N+1)) - 1/(p (N+p)) ≤ 2/(p √n)` (`main.tex:643`). -/
theorem sub_inv_mul_tail_le_two_div_mul_sqrt {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) - 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤
      2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
  have hsub : 0 ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) := by positivity
  have h1 := inv_mul_sqrt_add_one_le hn hp
  have h2 : 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
    have hnn : 0 ≤ 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    rw [show 2 / ((p : ℝ) * Real.sqrt (n : ℝ)) =
      1 / ((p : ℝ) * Real.sqrt (n : ℝ)) + 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) by ring]
    linarith
  linarith

/-! ### 3. Circle-Method Chord Parameter `chordZ` Bounds -/

/-- Circle-method chord parameter `z(p, n, Φ) := p / n - i * p * Φ` (`main.tex:541`). -/
noncomputable def chordZ (p n : ℕ) (Φ : ℝ) : ℂ :=
  (p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)

/-- Definitional unfolding of `chordZ`. -/
theorem chordZ_def (p n : ℕ) (Φ : ℝ) :
    chordZ p n Φ = (p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ) := by rfl

/-- Real part of `chordZ p n Φ` equals `p / n` (`main.tex:597, 967`). -/
@[simp]
theorem chordZ_re (p n : ℕ) (Φ : ℝ) : (chordZ p n Φ).re = (p : ℝ) / (n : ℝ) := by
  rw [chordZ_def, sub_re, show (p : ℂ) / (n : ℂ) = (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
  rw [show Complex.I * (p : ℂ) * (Φ : ℂ) = (((p : ℝ) * Φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, mul_I_re]
  simp

/-- Imaginary part of `chordZ p n Φ` equals `-(p * Φ)`. -/
@[simp]
theorem chordZ_im (p n : ℕ) (Φ : ℝ) : (chordZ p n Φ).im = -((p : ℝ) * Φ) := by
  rw [chordZ_def, sub_im, show (p : ℂ) / (n : ℂ) = (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_im, zero_sub]
  rw [show Complex.I * (p : ℂ) * (Φ : ℂ) = (((p : ℝ) * Φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, mul_I_im]
  simp

/-- Positivity of `(chordZ p n Φ).re` and nonvanishing of `chordZ p n Φ` for `1 ≤ p, n`. -/
theorem chordZ_ne_zero {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (Φ : ℝ) : chordZ p n Φ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [chordZ_re, zero_re] at hre
  have hpos : (0 : ℝ) < (p : ℝ) / (n : ℝ) := by positivity
  linarith

/-- Slit-plane membership of `chordZ p n Φ` for `1 ≤ p, n`. -/
theorem chordZ_mem_slitPlane {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (Φ : ℝ) :
    chordZ p n Φ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [chordZ_re]; positivity))

/-- Exact norm formula `‖chordZ p n Φ‖ = √((p / n)^2 + (p * Φ)^2)`. -/
theorem norm_chordZ_eq (p n : ℕ) (Φ : ℝ) :
    ‖chordZ p n Φ‖ = Real.sqrt (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, chordZ_re, chordZ_im]
  simp [sq]

/-- Lower bound `p / n ≤ ‖chordZ p n Φ‖` (`main.tex:589`). -/
theorem div_le_norm_chordZ (p n : ℕ) (Φ : ℝ) : (p : ℝ) / (n : ℝ) ≤ ‖chordZ p n Φ‖ := by
  have h := Complex.re_le_norm (chordZ p n Φ)
  rwa [chordZ_re] at h

/-- Upper bound `‖chordZ p n Φ‖ ≤ √(2 / n)` on the Farey-scale interval
`|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))` (`main.tex:589`). -/
theorem norm_chordZ_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {Φ : ℝ}
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖chordZ p n Φ‖ ≤ Real.sqrt (2 / (n : ℝ)) := by
  rw [norm_chordZ_eq]
  refine Real.sqrt_le_sqrt ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpR_le : (p : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsq : p ^ 2 ≤ n := by
      rw [sq]
      exact (Nat.mul_le_mul hpN hpN).trans (Nat.sqrt_le n)
    exact_mod_cast hsq
  have hN1_gt : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have hnat : n < (Nat.sqrt n + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n
    exact_mod_cast hnat
  have h1 : ((p : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos, one_mul]
    nlinarith
  have h2 : ((p : ℝ) * Φ) ^ 2 ≤ 1 / (n : ℝ) := by
    have hpΦ_abs : |(p : ℝ) * Φ| ≤ 1 / ((Nat.sqrt n : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos hp_pos]
      calc (p : ℝ) * |Φ| ≤ (p : ℝ) * (1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) := by gcongr
        _ = 1 / ((Nat.sqrt n : ℝ) + 1) := by field_simp [hp_pos.ne']
    have hsq : ((p : ℝ) * Φ) ^ 2 ≤ (1 / ((Nat.sqrt n : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs ((p : ℝ) * Φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hpΦ_abs 2
    have hinv : (1 / ((Nat.sqrt n : ℝ) + 1)) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le hn_pos hN1_gt.le
    exact hsq.trans hinv
  rw [show 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
  linarith

/-- Upper bound `‖chordZ p n Φ‖ ≤ √(2 / n)` on `|Φ| ≤ 1 / (p * Real.sqrt n)`. -/
theorem norm_chordZ_le_of_le_inv_mul_sqrt {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * Real.sqrt (n : ℝ))) :
    ‖chordZ p n Φ‖ ≤ Real.sqrt (2 / (n : ℝ)) := by
  rw [norm_chordZ_eq]
  refine Real.sqrt_le_sqrt ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpR_le : (p : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsq : p ^ 2 ≤ n := by
      rw [sq]
      exact (Nat.mul_le_mul hpN hpN).trans (Nat.sqrt_le n)
    exact_mod_cast hsq
  have h1 : ((p : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos, one_mul]; nlinarith
  have h2 : ((p : ℝ) * Φ) ^ 2 ≤ 1 / (n : ℝ) := by
    have hpΦ_abs : |(p : ℝ) * Φ| ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [abs_mul, abs_of_pos hp_pos]
      calc (p : ℝ) * |Φ| ≤ (p : ℝ) * (1 / ((p : ℝ) * Real.sqrt (n : ℝ))) := by gcongr
        _ = 1 / Real.sqrt (n : ℝ) := by field_simp [hp_pos.ne']
    have hsq : ((p : ℝ) * Φ) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [← sq_abs ((p : ℝ) * Φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hpΦ_abs 2
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at hsq
    exact hsq
  rw [show 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
  linarith

private lemma norm_cpow_of_re_pos {z : ℂ} (hz : 0 < z.re) (s : ℝ) :
    ‖z ^ (s : ℂ)‖ = ‖z‖ ^ s := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hznn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, Real.rpow_def_of_pos hznn]
  congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]

/-- Power bound for `k = 1`: `‖(chordZ p n Φ) ^ ((1 : ℂ) / 2 - 1)‖ ≤ p ^ (-(1/2)) * n ^ (1/2)`
(`main.tex:593`). -/
theorem norm_chordZ_cpow_one_le {p n : ℕ} (_hp : 1 ≤ p) (_hn : 1 ≤ n) (Φ : ℝ) :
    ‖chordZ p n Φ ^ (((1 : ℕ) : ℂ) / 2 - 1)‖ ≤
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hre : 0 < (chordZ p n Φ).re := by rw [chordZ_re]; positivity
  rw [show (((1 : ℕ) : ℂ) / 2 - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_of_re_pos hre (-(1 / 2 : ℝ))]
  have hdiv : ((p : ℝ) / (n : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hp_pos.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    ring_nf
  rw [← hdiv]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_norm_chordZ p n Φ) (by norm_num)

/-- Power bound for `2 ≤ k`: `‖(chordZ p n Φ) ^ ((k : ℂ) / 2 - 1)‖ ≤ (2 / n) ^ (k / 4 - 1 / 2)`
on `|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))` (`main.tex:594`). -/
theorem norm_chordZ_cpow_le {k p n : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖chordZ p n Φ ^ ((k : ℂ) / 2 - 1)‖ ≤ (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) := by
  have hre : 0 < (chordZ p n Φ).re := by rw [chordZ_re]; positivity
  have hznn : 0 < ‖chordZ p n Φ‖ := norm_pos_iff.mpr (chordZ_ne_zero hp hn Φ)
  have hexp : ((k : ℂ) / 2 - 1) = ((((k : ℝ) / 2 - 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [hexp, norm_cpow_of_re_pos hre ((k : ℝ) / 2 - 1)]
  have hexp_nn : 0 ≤ (k : ℝ) / 2 - 1 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hrpow := Real.rpow_le_rpow hznn.le (norm_chordZ_le hp hn hpN hΦ) hexp_nn
  refine hrpow.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Exact real-part formula `Re(1 / chordZ p n Φ) = (p / n) / ((p / n)^2 + (p * Φ)^2)`. -/
theorem re_inv_chordZ_eq (p n : ℕ) (Φ : ℝ) :
    ((1 : ℂ) / chordZ p n Φ).re =
      ((p : ℝ) / (n : ℝ)) / (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, chordZ_re, chordZ_im]
  simp [sq]

/-- Lower bound `p / 2 ≤ Re(1 / chordZ p n Φ)` on `|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))`
(`main.tex:597, 967`). -/
theorem re_inv_chordZ_ge_half_mul {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    (p : ℝ) / 2 ≤ ((1 : ℂ) / chordZ p n Φ).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnorm := norm_chordZ_le hp hn hpN hΦ
  have hsq : ((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2 ≤ 2 / (n : ℝ) := by
    have hnorm_sq : ‖chordZ p n Φ‖ ^ 2 ≤ (Real.sqrt (2 / (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_chordZ_eq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hnorm_sq
    exact hnorm_sq
  have hden_pos : 0 < ((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2 := by
    have : 0 < ((p : ℝ) / (n : ℝ)) ^ 2 := by positivity
    linarith [sq_nonneg ((p : ℝ) * Φ)]
  rw [re_inv_chordZ_eq]
  calc (p : ℝ) / 2 = ((p : ℝ) / (n : ℝ)) / (2 / (n : ℝ)) := by field_simp [hn_pos.ne']
    _ ≤ ((p : ℝ) / (n : ℝ)) / (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hsq

/-- Upper bound `Re(1 / chordZ p n Φ) ≤ 4 * p` when `1 / (p * (N + p)) ≤ |Φ|` and `p ≤ N`.
(Note: the paper's literal claim `Re(1 / z) < p` at `Φ = 0` is false since `Re(1 / (p/n)) = n / p`,
so only `re_inv_chordZ_ge_half_mul` is used in `S_2`, `T_err`, and `S_1err`.) -/
theorem re_inv_chordZ_le_four_mul {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n)
    {Φ : ℝ} (hΦ : 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤ |Φ|) :
    ((1 : ℂ) / chordZ p n Φ).re ≤ 4 * (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hNp : (Nat.sqrt n : ℝ) + (p : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    have : (p : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hpN
    linarith
  have hN_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
    have : 1 ≤ Nat.sqrt n := hp.trans hpN
    positivity
  have hpΦ_ge : 1 / (2 * (Nat.sqrt n : ℝ)) ≤ |(p : ℝ) * Φ| := by
    rw [abs_mul, abs_of_pos hp_pos]
    calc 1 / (2 * (Nat.sqrt n : ℝ)) ≤ 1 / ((Nat.sqrt n : ℝ) + (p : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hNp
      _ = (p : ℝ) * (1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ)))) := by
          field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) * |Φ| := by gcongr
  have hpΦ_sq : 1 / (4 * (n : ℝ)) ≤ ((p : ℝ) * Φ) ^ 2 := by
    have hN2 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hsq : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
      exact_mod_cast hsq
    calc 1 / (4 * (n : ℝ)) ≤ 1 / (4 * (Nat.sqrt n : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = (1 / (2 * (Nat.sqrt n : ℝ))) ^ 2 := by ring
      _ ≤ ((p : ℝ) * Φ) ^ 2 := by
          rw [← sq_abs ((p : ℝ) * Φ)]
          exact pow_le_pow_left₀ (by positivity) hpΦ_ge 2
  have hden_ge : 1 / (4 * (n : ℝ)) ≤ ((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2 := by
    linarith [sq_nonneg ((p : ℝ) / (n : ℝ))]
  rw [re_inv_chordZ_eq]
  calc ((p : ℝ) / (n : ℝ)) / (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2)
      ≤ ((p : ℝ) / (n : ℝ)) / (1 / (4 * (n : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 4 * (p : ℝ) := by field_simp [hn_pos.ne']

/-- Main-exponential norm bound `‖exp(2π/p * z * (n - k/24))‖ ≤ exp(2π)` (`main.tex:605`). -/
theorem norm_exp_chord_main_mul_le (k : ℕ) {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (Φ : ℝ) :
    ‖Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24)))‖ ≤
      Real.exp (2 * Real.pi) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre :
      (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24))).re =
        2 * Real.pi / (p : ℝ) * ((p : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 24) := by
    have hcoeff : (2 * Real.pi / (p : ℂ)) = (((2 * Real.pi / (p : ℝ) : ℝ)) : ℂ) := by
      push_cast; rfl
    have hnk : ((n : ℂ) - (k : ℂ) / 24) = ((((n : ℝ) - (k : ℝ) / 24 : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcoeff, hnk, Complex.re_ofReal_mul, mul_comm (chordZ p n Φ), Complex.re_ofReal_mul,
      chordZ_re]
    ring
  rw [hre]
  have hsimp : 2 * Real.pi / (p : ℝ) * ((p : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 24) =
      2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) := by
    field_simp [hp_pos.ne', hn_pos.ne']
  rw [hsimp]
  have hle1 : 1 - (k : ℝ) / (24 * (n : ℝ)) ≤ 1 := by
    have : 0 ≤ (k : ℝ) / (24 * (n : ℝ)) := by positivity
    linarith
  nlinarith [Real.pi_pos]

/-- Post-transformation nome bound `‖exp(2π i τ₂)‖ ≤ exp(-π)` on
`|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))` (`main.tex:605, 967`). -/
theorem norm_q1_le_exp_neg_pi (h' : ℤ) {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)))‖ ≤
      Real.exp (-Real.pi) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre :
      (2 * Real.pi * Complex.I * (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ))).re =
        -(2 * Real.pi / (p : ℝ)) * ((1 : ℂ) / chordZ p n Φ).re := by
    have hsplit :
        2 * Real.pi * Complex.I * (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)) =
          ((2 * Real.pi * (h' : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I -
            ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * ((1 : ℂ) / chordZ p n Φ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit, sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub,
      Complex.re_ofReal_mul]
    ring
  rw [hre]
  have hge := re_inv_chordZ_ge_half_mul hp hn hpN hΦ
  calc -(2 * Real.pi / (p : ℝ)) * ((1 : ℂ) / chordZ p n Φ).re
      ≤ -(2 * Real.pi / (p : ℝ)) * ((p : ℝ) / 2) := by
        have hnn : 0 ≤ 2 * Real.pi / (p : ℝ) := by positivity
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hge hnn)
    _ = -Real.pi := by field_simp [hp_pos.ne']

/-- Combined chord factor bound
`‖exp(2π/p * z * (n - k/24) + kπ/(12 p z)) * q₁^r‖ ≤ exp(2π + kπ/24 - π r)`
for `r ≥ 1` and `k ≤ 12` on `|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))` without requiring `Re(1/z) < p`
(`main.tex:605` repaired). -/
theorem norm_exp_chord_main_mul_q1_pow_le {k r p n : ℕ} (hk : k ≤ 12) (hr : 1 ≤ r)
    (h' : ℤ) (hp : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {Φ : ℝ}
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p n Φ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ))) ^ r‖ ≤
      Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 24 - (r : ℝ) * Real.pi) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have harg :
      (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p n Φ) +
          (r : ℂ) * (2 * Real.pi * Complex.I *
            (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)))).re =
        2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) +
          ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) *
            ((1 : ℂ) / chordZ p n Φ).re := by
    have h1 :
        (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24))).re =
          2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) := by
      have hcoeff : (2 * Real.pi / (p : ℂ)) = (((2 * Real.pi / (p : ℝ) : ℝ)) : ℂ) := by
        push_cast; rfl
      have hnk : ((n : ℂ) - (k : ℂ) / 24) = ((((n : ℝ) - (k : ℝ) / 24 : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hcoeff, hnk, Complex.re_ofReal_mul, mul_comm (chordZ p n Φ), Complex.re_ofReal_mul,
        chordZ_re]
      field_simp [hp_pos.ne', hn_pos.ne']
    have h2 :
        ((k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p n Φ) +
            (r : ℂ) * (2 * Real.pi * Complex.I *
              (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)))).re =
          ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) *
            ((1 : ℂ) / chordZ p n Φ).re := by
      have hsplit :
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p n Φ) +
              (r : ℂ) * (2 * Real.pi * Complex.I *
                (((h' : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ))) =
            ((2 * (r : ℝ) * Real.pi * (h' : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I +
              ((((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) : ℝ) : ℂ) *
                ((1 : ℂ) / chordZ p n Φ) := by
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (2 * Real.pi * (r : ℂ) / ((p : ℂ) * chordZ p n Φ)) * hI2
      rw [hsplit, add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_add,
        Complex.re_ofReal_mul]
    rw [add_assoc, add_re, h1, h2]
  rw [harg]
  have hfirst : 2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) ≤ 2 * Real.pi := by
    have : 0 ≤ (k : ℝ) / (24 * (n : ℝ)) := by positivity
    nlinarith [Real.pi_pos]
  have hneg_coeff : (k : ℝ) / 12 - 2 * (r : ℝ) ≤ 0 := by
    have hkR : (k : ℝ) ≤ 12 := by exact_mod_cast hk
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hge := re_inv_chordZ_ge_half_mul hp hn hpN hΦ
  have hsecond :
      ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) * ((1 : ℂ) / chordZ p n Φ).re ≤
        ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) * ((p : ℝ) / 2) := by
    have hfac_nonpos : ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg_coeff (by positivity)
    exact mul_le_mul_of_nonpos_left hge hfac_nonpos
  have hsimp2 :
      ((k : ℝ) / 12 - 2 * (r : ℝ)) * (Real.pi / (p : ℝ)) * ((p : ℝ) / 2) =
        (k : ℝ) * Real.pi / 24 - (r : ℝ) * Real.pi := by
    field_simp [hp_pos.ne']; ring
  linarith

end Papers.arxiv_2304_06316
