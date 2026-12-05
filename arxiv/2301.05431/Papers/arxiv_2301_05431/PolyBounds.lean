module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Polynomial Bounds for `arXiv:2301.05431`

This module formalizes the real-analytic decreasing bound and polynomial square-nearness bound
from Section 2 of the paper:

1. `Papers.arxiv_2301_05431.lemma2_1`: monotonicity of $t \mapsto t + a/t$ on $[1, \sqrt{a})$
   for $a > 1$, together with the endpoint upper bounds `lemma2_1_le_one_add`
   and `lemma2_1_lt_one_add`.
2. `Papers.arxiv_2301_05431.polyPosThreshold`: the least positive integer threshold $m(F)$ such
   that $F(t) > 0$ for all integers $t \ge m(F)$ when $F \in \mathbb{Z}[t]$ has positive leading
   coefficient.
3. `Papers.arxiv_2301_05431.lem22Bound` and `Papers.arxiv_2301_05431.lemma2_2`: the upper
   bound $Y < Y_0$ for positive integer solutions $(X, Y)$ of $X^2 = F(Y)$ where
   $F = G^2 + R$ with $G$ monic of degree $n > 0$ and $\deg R < n$.

## Source correspondence

- `main.tex` (, ,
  , –, `arXiv:2301.05431`).
-/

public section

namespace Papers.arxiv_2301_05431

open Polynomial

section Lemma21

private lemma hasDerivAt_add_div {a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x + a / x) (1 - a / t ^ 2) t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ a / x) ((0 * t - a * 1) / t ^ 2) t :=
    (hasDerivAt_const t a).div (hasDerivAt_id t) ht
  have hsum : HasDerivAt (fun x : ℝ ↦ x + a / x) (1 + (0 * t - a * 1) / t ^ 2) t :=
    (hasDerivAt_id t).add hdiv
  convert hsum using 1
  ring

/-- For `a > 1`, the function `t ↦ t + a / t` is strictly decreasing on `[1, √a)` (`lem.2.1`). -/
theorem lemma2_1 {a : ℝ} (ha : 1 < a) :
    StrictAntiOn (fun t : ℝ ↦ t + a / t) (Set.Ico 1 (Real.sqrt a)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t + a / t) (Set.Ico 1 (Real.sqrt a)) :=
    continuousOn_id.add
      (continuousOn_const.div continuousOn_id fun t ht ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ 1 - a / t ^ 2)
    (convex_Ico 1 (Real.sqrt a)) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ico] at ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht.1)
    exact (hasDerivAt_add_div ht_ne).hasDerivWithinAt
  · rw [interior_Ico] at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hsq_lt : t ^ 2 < a := by
      have h1 : t ^ 2 < (Real.sqrt a) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg a]) ht.2
      rwa [Real.sq_sqrt (by linarith)] at h1
    have hdiv : 1 < a / t ^ 2 := (one_lt_div hsq_pos).mpr hsq_lt
    linarith

/-- Strict upper bound `t + a / t < 1 + a` for `1 < t < √a` (`lem.2.1`). -/
theorem lemma2_1_lt_one_add {a t : ℝ} (ha : 1 < a) (h1 : 1 < t) (ht : t < Real.sqrt a) :
    t + a / t < 1 + a := by
  have hsqrt : 1 < Real.sqrt a := Real.lt_sqrt_of_sq_lt (by simpa using ha)
  have hmem1 : (1 : ℝ) ∈ Set.Ico 1 (Real.sqrt a) := ⟨le_rfl, hsqrt⟩
  have hmemt : t ∈ Set.Ico 1 (Real.sqrt a) := ⟨h1.le, ht⟩
  simpa using lemma2_1 ha hmem1 hmemt h1

/-- Non-strict upper bound `t + a / t ≤ 1 + a` for `1 ≤ t < √a` (`lem.2.1`). -/
theorem lemma2_1_le_one_add {a t : ℝ} (ha : 1 < a) (h1 : 1 ≤ t) (ht : t < Real.sqrt a) :
    t + a / t ≤ 1 + a := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · exact (lemma2_1_lt_one_add ha hlt ht).le

end Lemma21

section PosThreshold

/-- If `F : ℤ[X]` has positive leading coefficient, then `F(t) > 0` holds for all integers
`t ≥ m` for some `m > 0` (`eq.2.1`). -/
theorem exists_pos_forall_eval_pos {F : ℤ[X]} (hF : 0 < F.leadingCoeff) :
    ∃ m : ℕ, 0 < m ∧ ∀ t : ℕ, m ≤ t → 0 < F.eval (t : ℤ) := by
  by_cases hdeg : F.natDegree = 0
  · refine ⟨1, one_pos, fun t _ ↦ ?_⟩
    have hC : F = C F.leadingCoeff := by
      have h0 := eq_C_of_natDegree_eq_zero hdeg
      simpa [leadingCoeff, hdeg] using h0
    rw [hC, eval_C]
    exact hF
  · set n := F.natDegree
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hdeg
    set M : ℤ := ∑ i ∈ Finset.range n, |F.coeff i|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨M.toNat + 1, Nat.succ_pos _, fun t ht ↦ ?_⟩
    have ht_ge : M + 1 ≤ (t : ℤ) := by
      have h1 : (M.toNat : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast ht
      linarith [Int.toNat_of_nonneg hM_nonneg]
    have ht_one : (1 : ℤ) ≤ (t : ℤ) := by linarith
    have heval : F.eval (t : ℤ) =
        (∑ i ∈ Finset.range n, F.coeff i * (t : ℤ) ^ i) + F.leadingCoeff * (t : ℤ) ^ n := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff]
    have hpow_nonneg : (0 : ℤ) ≤ (t : ℤ) ^ (n - 1) := pow_nonneg (by linarith) _
    have hpow_ge_one : (1 : ℤ) ≤ (t : ℤ) ^ (n - 1) := one_le_pow₀ ht_one
    have hlow : -(M * (t : ℤ) ^ (n - 1)) ≤ ∑ i ∈ Finset.range n, F.coeff i * (t : ℤ) ^ i := by
      dsimp only [M]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      have hpow_le : (t : ℤ) ^ i ≤ (t : ℤ) ^ (n - 1) := pow_le_pow_right₀ ht_one hi_le
      have hpow_i_nonneg : (0 : ℤ) ≤ (t : ℤ) ^ i := pow_nonneg (by linarith) _
      have h1 : -(|F.coeff i| * (t : ℤ) ^ (n - 1)) ≤ -(|F.coeff i| * (t : ℤ) ^ i) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
      have h2 : -(|F.coeff i| * (t : ℤ) ^ i) ≤ F.coeff i * (t : ℤ) ^ i := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) hpow_i_nonneg
      exact le_trans h1 h2
    have hlead : (M + 1) * (t : ℤ) ^ (n - 1) ≤ F.leadingCoeff * (t : ℤ) ^ n := by
      have hlc : (1 : ℤ) ≤ F.leadingCoeff := by omega
      have hpow_eq : (t : ℤ) ^ n = (t : ℤ) * (t : ℤ) ^ (n - 1) := by
        cases h : n with
        | zero => exact absurd h hdeg
        | succ k => simp [pow_succ']
      rw [hpow_eq]
      calc (M + 1) * (t : ℤ) ^ (n - 1)
          ≤ (t : ℤ) * (t : ℤ) ^ (n - 1) := mul_le_mul_of_nonneg_right ht_ge hpow_nonneg
        _ = 1 * ((t : ℤ) * (t : ℤ) ^ (n - 1)) := (one_mul _).symm
        _ ≤ F.leadingCoeff * ((t : ℤ) * (t : ℤ) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_right hlc (mul_nonneg (by linarith) hpow_nonneg)
    linarith

/-- The least positive integer `m` such that `F(t) > 0` for all integers `t ≥ m` (`eq.2.1`);
returns `0` when `F.leadingCoeff ≤ 0`. -/
noncomputable def polyPosThreshold (F : ℤ[X]) : ℕ := by
  classical
  exact if h : 0 < F.leadingCoeff then Nat.find (exists_pos_forall_eval_pos h) else 0

/-- Positivity of `polyPosThreshold F` when `0 < F.leadingCoeff`. -/
theorem polyPosThreshold_pos {F : ℤ[X]} (hF : 0 < F.leadingCoeff) :
    0 < polyPosThreshold F := by
  classical
  have hspec := Nat.find_spec (exists_pos_forall_eval_pos hF)
  simp [polyPosThreshold, hF, hspec.1]

/-- Universal positivity for `t ≥ polyPosThreshold F` when `0 < F.leadingCoeff`. -/
theorem polyPosThreshold_spec {F : ℤ[X]} (hF : 0 < F.leadingCoeff) {t : ℕ}
    (ht : polyPosThreshold F ≤ t) : 0 < F.eval (t : ℤ) := by
  classical
  have hspec := Nat.find_spec (exists_pos_forall_eval_pos hF)
  have ht' : Nat.find (exists_pos_forall_eval_pos hF) ≤ t := by
    simpa [polyPosThreshold, hF] using ht
  exact hspec.2 t ht'

/-- Upper bound on `polyPosThreshold F` from any valid threshold `m > 0`. -/
theorem polyPosThreshold_le_of {F : ℤ[X]} (hF : 0 < F.leadingCoeff) {m : ℕ} (hm : 0 < m)
    (h : ∀ t : ℕ, m ≤ t → 0 < F.eval (t : ℤ)) : polyPosThreshold F ≤ m := by
  classical
  have hfind : Nat.find (exists_pos_forall_eval_pos hF) ≤ m := Nat.find_min' _ ⟨hm, h⟩
  simpa [polyPosThreshold, hF] using hfind

/-- When `F.leadingCoeff ≤ 0`, `polyPosThreshold F = 0`. -/
theorem polyPosThreshold_of_nonpos {F : ℤ[X]} (hF : F.leadingCoeff ≤ 0) :
    polyPosThreshold F = 0 := by
  classical
  have hnot : ¬ 0 < F.leadingCoeff := not_lt.mpr hF
  simp [polyPosThreshold, hnot]

/-- A polynomial in `ℤ[X]` that is eventually positive on `ℕ` must have positive leading
coefficient. -/
theorem leadingCoeff_pos_of_eventually_pos {F : ℤ[X]} {m : ℕ}
    (h : ∀ t : ℕ, m ≤ t → 0 < F.eval (t : ℤ)) : 0 < F.leadingCoeff := by
  by_contra hle
  have hnonpos : F.leadingCoeff ≤ 0 := not_lt.mp hle
  rcases eq_or_lt_of_le hnonpos with hzero | hneg
  · have hF0 : F = 0 := leadingCoeff_eq_zero.mp hzero
    have hm := h m le_rfl
    simp [hF0] at hm
  · have hneg_pos : 0 < (-F).leadingCoeff := by
      rw [leadingCoeff_neg]
      exact neg_pos.mpr hneg
    rcases exists_pos_forall_eval_pos hneg_pos with ⟨m', _, hm'⟩
    have h1 := h (max m m') (le_max_left _ _)
    have h2 := hm' (max m m') (le_max_right _ _)
    rw [eval_neg] at h2
    linarith

/-- Exact characterization of `polyPosThreshold F`: if `m > 0`, `F(t) > 0` for all `t ≥ m`, and
either `m = 1` or `F(m - 1) ≤ 0`, then `polyPosThreshold F = m`. -/
theorem polyPosThreshold_eq_of {F : ℤ[X]} {m : ℕ} (hm : 0 < m)
    (h : ∀ t : ℕ, m ≤ t → 0 < F.eval (t : ℤ))
    (hmin : m = 1 ∨ F.eval ((m - 1 : ℕ) : ℤ) ≤ 0) : polyPosThreshold F = m := by
  have hF : 0 < F.leadingCoeff := leadingCoeff_pos_of_eventually_pos h
  apply le_antisymm (polyPosThreshold_le_of hF hm h)
  rcases hmin with rfl | hprev
  · exact polyPosThreshold_pos hF
  · by_contra hlt
    have hle : polyPosThreshold F ≤ m - 1 := Nat.le_sub_one_of_lt (not_le.mp hlt)
    have hpos := polyPosThreshold_spec hF hle
    linarith

/-- If `F(t) > 0` for all `t ≥ 1`, then `polyPosThreshold F = 1`. -/
theorem polyPosThreshold_eq_one_of {F : ℤ[X]} (h : ∀ t : ℕ, 1 ≤ t → 0 < F.eval (t : ℤ)) :
    polyPosThreshold F = 1 :=
  polyPosThreshold_eq_of one_pos h (Or.inl rfl)

end PosThreshold

section Lemma22

/-- Auxiliary degree and leading-coefficient helpers for Lemma 2.2 and explicit equations. -/
theorem monic_X_pow_add_of_natDegree_lt {n : ℕ} {P : ℤ[X]} (hP : P.natDegree < n) :
    (X ^ n + P).Monic := by
  apply monic_X_pow_add
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hP)

/-- `X ^ n - P` is monic when `P.natDegree < n`. -/
theorem monic_X_pow_sub_of_natDegree_lt {n : ℕ} {P : ℤ[X]} (hP : P.natDegree < n) :
    (X ^ n - P).Monic := by
  rw [sub_eq_add_neg]
  exact monic_X_pow_add_of_natDegree_lt (by simpa [natDegree_neg] using hP)

/-- Degree of `X ^ n + P` when `P.natDegree < n`. -/
theorem natDegree_X_pow_add_of_natDegree_lt {n : ℕ} {P : ℤ[X]} (hP : P.natDegree < n) :
    (X ^ n + P).natDegree = n := by
  have hdeg : P.degree < (X ^ n : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hP)
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/-- Degree of `X ^ n - P` when `P.natDegree < n`. -/
theorem natDegree_X_pow_sub_of_natDegree_lt {n : ℕ} {P : ℤ[X]} (hP : P.natDegree < n) :
    (X ^ n - P).natDegree = n := by
  rw [sub_eq_add_neg]
  exact natDegree_X_pow_add_of_natDegree_lt (by simpa [natDegree_neg] using hP)

/-- Degree of `C c * X ^ l + P` when `c ≠ 0` and `P.natDegree < l`. -/
theorem natDegree_C_mul_X_pow_add_of_natDegree_lt {l : ℕ} {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hP : P.natDegree < l) : (C c * X ^ l + P).natDegree = l := by
  have hdeg_main : (C c * X ^ l).degree = (l : WithBot ℕ) := by
    rw [degree_C_mul_X_pow l hc]
  have hdeg : P.degree < (C c * X ^ l).degree := by
    rw [hdeg_main]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hP)
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_C_mul_X_pow l c hc]

/-- Leading coefficient of `C c * X ^ l + P` when `c ≠ 0` and `P.natDegree < l`. -/
theorem leadingCoeff_C_mul_X_pow_add_of_natDegree_lt {l : ℕ} {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hP : P.natDegree < l) : (C c * X ^ l + P).leadingCoeff = c := by
  have hdeg : P.degree < (C c * X ^ l).degree := by
    rw [degree_C_mul_X_pow l hc]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hP)
  rw [leadingCoeff_add_of_degree_lt' hdeg, leadingCoeff_C_mul_X_pow]

/-- Degree of `C c * X ^ l - P` when `c ≠ 0` and `P.natDegree < l`. -/
theorem natDegree_C_mul_X_pow_sub_of_natDegree_lt {l : ℕ} {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hP : P.natDegree < l) : (C c * X ^ l - P).natDegree = l := by
  rw [sub_eq_add_neg]
  exact natDegree_C_mul_X_pow_add_of_natDegree_lt hc (by simpa [natDegree_neg] using hP)

/-- Leading coefficient of `C c * X ^ l - P` when `c ≠ 0` and `P.natDegree < l`. -/
theorem leadingCoeff_C_mul_X_pow_sub_of_natDegree_lt {l : ℕ} {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hP : P.natDegree < l) : (C c * X ^ l - P).leadingCoeff = c := by
  rw [sub_eq_add_neg]
  exact leadingCoeff_C_mul_X_pow_add_of_natDegree_lt hc (by simpa [natDegree_neg] using hP)

/-- Leading coefficient of `2 * G - R` equals `2` when `G` is monic of degree `n` and
`R.natDegree < n`. -/
theorem leadingCoeff_two_mul_sub {n : ℕ} {G R : ℤ[X]} (hG_deg : G.natDegree = n)
    (hG_monic : G.Monic) (hR_deg : R.natDegree < n) : (2 * G - R).leadingCoeff = 2 := by
  have h2G_eq : (2 : ℤ[X]) * G = G * C 2 := by
    rw [mul_comm, show (2 : ℤ[X]) = C (2 : ℤ) by norm_num]
  have h2G_ne : (2 : ℤ[X]) * G ≠ 0 := by
    rw [h2G_eq]
    exact mul_ne_zero hG_monic.ne_zero (C_ne_zero.mpr (by norm_num))
  have h2G_deg : (2 * G).degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree h2G_ne, h2G_eq, natDegree_mul_C (by norm_num), hG_deg]
  have hR_deg_lt : (-R).degree < (2 * G).degree := by
    rw [h2G_deg, degree_neg]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hR_deg)
  rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt' hR_deg_lt, h2G_eq]
  have hlc_ne : G.leadingCoeff * (C (2 : ℤ)).leadingCoeff ≠ 0 := by
    rw [hG_monic.leadingCoeff, leadingCoeff_C]
    norm_num
  rw [leadingCoeff_mul' hlc_ne, hG_monic.leadingCoeff, leadingCoeff_C, one_mul]

/-- Positivity of `(2 * G - R).leadingCoeff` under the hypotheses of Lemma 2.2. -/
theorem leadingCoeff_two_mul_sub_pos {n : ℕ} {G R : ℤ[X]} (hG_deg : G.natDegree = n)
    (hG_monic : G.Monic) (hR_deg : R.natDegree < n) : 0 < (2 * G - R).leadingCoeff := by
  rw [leadingCoeff_two_mul_sub hG_deg hG_monic hR_deg]
  norm_num

/-- Leading coefficient of `2 * G + R - 1` equals `2` when `G` is monic of degree `n` and
`R.natDegree < n`. -/
theorem leadingCoeff_two_mul_add_sub_one {n : ℕ} (hn : 0 < n) {G R : ℤ[X]}
    (hG_deg : G.natDegree = n) (hG_monic : G.Monic) (hR_deg : R.natDegree < n) :
    (2 * G + R - 1).leadingCoeff = 2 := by
  have h2G_eq : (2 : ℤ[X]) * G = G * C 2 := by
    rw [mul_comm, show (2 : ℤ[X]) = C (2 : ℤ) by norm_num]
  have h2G_ne : (2 : ℤ[X]) * G ≠ 0 := by
    rw [h2G_eq]
    exact mul_ne_zero hG_monic.ne_zero (C_ne_zero.mpr (by norm_num))
  have h2G_deg : (2 * G).degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree h2G_ne, h2G_eq, natDegree_mul_C (by norm_num), hG_deg]
  have hR1_deg : (R - 1).degree < (2 * G).degree := by
    rw [h2G_deg]
    refine lt_of_le_of_lt (degree_sub_le R 1) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hR_deg)
    · rw [degree_one]
      exact WithBot.coe_lt_coe.mpr hn
  have heq : 2 * G + R - 1 = 2 * G + (R - 1) := by ring
  rw [heq, leadingCoeff_add_of_degree_lt' hR1_deg, h2G_eq]
  have hlc_ne : G.leadingCoeff * (C (2 : ℤ)).leadingCoeff ≠ 0 := by
    rw [hG_monic.leadingCoeff, leadingCoeff_C]
    norm_num
  rw [leadingCoeff_mul' hlc_ne, hG_monic.leadingCoeff, leadingCoeff_C, one_mul]

/-- Positivity of `(2 * G + R - 1).leadingCoeff` under the hypotheses of Lemma 2.2. -/
theorem leadingCoeff_two_mul_add_sub_one_pos {n : ℕ} (hn : 0 < n) {G R : ℤ[X]}
    (hG_deg : G.natDegree = n) (hG_monic : G.Monic) (hR_deg : R.natDegree < n) :
    0 < (2 * G + R - 1).leadingCoeff := by
  rw [leadingCoeff_two_mul_add_sub_one hn hG_deg hG_monic hR_deg]
  norm_num

/-- Positivity of `(-R).leadingCoeff` when `R.leadingCoeff < 0`. -/
theorem leadingCoeff_neg_pos {R : ℤ[X]} (hR : R.leadingCoeff < 0) :
    0 < (-R).leadingCoeff := by
  rw [leadingCoeff_neg]
  exact neg_pos.mpr hR

/-- The upper bound `Y₀` in Lemma 2.2 (`eq.2.5`). -/
noncomputable def lem22Bound (G R : ℤ[X]) : ℕ :=
  if 0 < R.leadingCoeff then
    max (polyPosThreshold G) (max (polyPosThreshold R) (polyPosThreshold (2 * G - R)))
  else
    max (polyPosThreshold G) (max (polyPosThreshold (-R)) (polyPosThreshold (2 * G + R - 1)))

/-- Definitional equality for `lem22Bound`. -/
theorem lem22Bound_def (G R : ℤ[X]) :
    lem22Bound G R =
      if 0 < R.leadingCoeff then
        max (polyPosThreshold G) (max (polyPosThreshold R) (polyPosThreshold (2 * G - R)))
      else
        max (polyPosThreshold G)
          (max (polyPosThreshold (-R)) (polyPosThreshold (2 * G + R - 1))) := by
  rfl

/-- Formula for `lem22Bound` when `0 < R.leadingCoeff`. -/
@[simp]
theorem lem22Bound_of_leadingCoeff_pos {G R : ℤ[X]} (hR : 0 < R.leadingCoeff) :
    lem22Bound G R =
      max (polyPosThreshold G) (max (polyPosThreshold R) (polyPosThreshold (2 * G - R))) := by
  rw [lem22Bound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hR h)]

/-- Formula for `lem22Bound` when `R.leadingCoeff ≤ 0`. -/
@[simp]
theorem lem22Bound_of_leadingCoeff_nonpos {G R : ℤ[X]} (hR : R.leadingCoeff ≤ 0) :
    lem22Bound G R =
      max (polyPosThreshold G)
        (max (polyPosThreshold (-R)) (polyPosThreshold (2 * G + R - 1))) := by
  rw [lem22Bound_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hR))]

/-- Formula for `lem22Bound` when `R.leadingCoeff < 0`. -/
theorem lem22Bound_of_leadingCoeff_neg {G R : ℤ[X]} (hR : R.leadingCoeff < 0) :
    lem22Bound G R =
      max (polyPosThreshold G)
        (max (polyPosThreshold (-R)) (polyPosThreshold (2 * G + R - 1))) :=
  lem22Bound_of_leadingCoeff_nonpos hR.le

/-- Lemma 2.2 (`lem.2.2`): if `F = G ^ 2 + R` with `G` monic of degree `n > 0` and `R ≠ 0` of
degree `< n`, then every positive integer solution `(X, Y)` to `X ^ 2 = F(Y)` satisfies
`Y < lem22Bound G R`. -/
theorem lemma2_2 {n : ℕ} (hn : 0 < n) {F G R : ℤ[X]} (hG_deg : G.natDegree = n)
    (hG_monic : G.Monic) (hR_ne : R ≠ 0) (hR_deg : R.natDegree < n) (hF : F = G ^ 2 + R)
    {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (hXY : (X : ℤ) ^ 2 = F.eval (Y : ℤ)) :
    Y < lem22Bound G R := by
  cases Y with
  | zero => exact absurd hY (lt_irrefl 0)
  | succ k =>
  set m : ℕ := k + 1
  change (X : ℤ) ^ 2 = F.eval (m : ℤ) at hXY
  by_contra hle
  have hY_ge : lem22Bound G R ≤ m := not_lt.mp hle
  have hG_lc : 0 < G.leadingCoeff := by rw [hG_monic.leadingCoeff]; exact one_pos
  set g : ℤ := G.eval (m : ℤ)
  set r : ℤ := R.eval (m : ℤ)
  have hXY_eq : (X : ℤ) ^ 2 = g ^ 2 + r := by
    dsimp only [g, r]
    rw [hXY, hF, eval_add, eval_pow]
  have hR_lc_ne : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR_ne
  rcases lt_trichotomy R.leadingCoeff 0 with hR_neg | hR_zero | hR_pos
  · rw [lem22Bound_of_leadingCoeff_neg hR_neg] at hY_ge
    have hmG : polyPosThreshold G ≤ m := le_trans (le_max_left _ _) hY_ge
    have hmR : polyPosThreshold (-R) ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY_ge
    have hm2G : polyPosThreshold (2 * G + R - 1) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY_ge
    have hg_pos : 0 < g := polyPosThreshold_spec hG_lc hmG
    have hnegr_pos : 0 < (-R).eval (m : ℤ) :=
      polyPosThreshold_spec (leadingCoeff_neg_pos hR_neg) hmR
    have h2GR_pos : 0 < (2 * G + R - 1).eval (m : ℤ) :=
      polyPosThreshold_spec (leadingCoeff_two_mul_add_sub_one_pos hn hG_deg hG_monic hR_deg) hm2G
    rw [eval_neg] at hnegr_pos
    have h2GR_val : 0 < 2 * g + r - 1 := by
      dsimp only [g, r]
      simpa [eval_sub, eval_add, eval_mul, eval_ofNat, eval_one] using h2GR_pos
    set A : ℤ := g + (X : ℤ)
    set B : ℤ := g - (X : ℤ)
    have hAB : A * B = -r := by
      dsimp only [A, B]
      linarith
    have hA_pos : 0 < A := by dsimp only [A]; omega
    have hB_pos : 0 < B := by nlinarith
    have hBA_lt : B < A := by dsimp only [A, B]; omega
    have hA_ge3 : 3 ≤ A := by dsimp only [A, B] at hB_pos ⊢; omega
    have ha_gt : (1 : ℝ) < ((-r : ℤ) : ℝ) := by
      have h1 : (1 : ℤ) < -r := by nlinarith
      exact_mod_cast h1
    have ht_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
    have ht_lt_sqrt : (B : ℝ) < Real.sqrt ((-r : ℤ) : ℝ) := by
      apply Real.lt_sqrt_of_sq_lt
      have hsq_z : B ^ 2 < -r := by nlinarith
      exact_mod_cast hsq_z
    have hlem21 := lemma2_1_le_one_add ha_gt ht_ge1 ht_lt_sqrt
    have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hB_pos)
    have hAB_r : (A : ℝ) * (B : ℝ) = ((-r : ℤ) : ℝ) := by exact_mod_cast hAB
    have hsum_eq : (B : ℝ) + ((-r : ℤ) : ℝ) / (B : ℝ) = 2 * (g : ℝ) := by
      rw [← hAB_r, mul_div_cancel_right₀ _ hB_ne]
      have hAB_sum : B + A = 2 * g := by dsimp only [A, B]; ring
      exact_mod_cast hAB_sum
    rw [hsum_eq, Int.cast_neg] at hlem21
    have hcontra : 2 * g + r - 1 ≤ 0 := by
      have hr : ((2 * g + r - 1 : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
      exact_mod_cast hr
    linarith
  · exact absurd hR_zero hR_lc_ne
  · rw [lem22Bound_of_leadingCoeff_pos hR_pos] at hY_ge
    have hmG : polyPosThreshold G ≤ m := le_trans (le_max_left _ _) hY_ge
    have hmR : polyPosThreshold R ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY_ge
    have hm2G : polyPosThreshold (2 * G - R) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY_ge
    have hg_pos : 0 < g := polyPosThreshold_spec hG_lc hmG
    have hr_pos : 0 < r := polyPosThreshold_spec hR_pos hmR
    have h2GR_pos : 0 < (2 * G - R).eval (m : ℤ) :=
      polyPosThreshold_spec (leadingCoeff_two_mul_sub_pos hG_deg hG_monic hR_deg) hm2G
    have h2GR_val : 0 < 2 * g - r := by
      dsimp only [g, r]
      simpa [eval_sub, eval_mul, eval_ofNat] using h2GR_pos
    set A : ℤ := (X : ℤ) + g
    set B : ℤ := (X : ℤ) - g
    have hAB : A * B = r := by
      dsimp only [A, B]
      linarith
    have hA_pos : 0 < A := by dsimp only [A]; omega
    have hB_pos : 0 < B := by nlinarith
    have hr_gt : 2 * g < r := by
      calc 2 * g
          < 2 * g + B := by linarith
        _ = A := by dsimp only [A, B]; ring
        _ ≤ A * B := le_mul_of_one_le_right hA_pos.le (by omega)
        _ = r := hAB
    linarith

end Lemma22

end Papers.arxiv_2301_05431
