module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy R. Bossoto, "A Continued Fraction-Hyperbola based Attack on RSA
   cryptosystem", arXiv:2304.03957 (v1), https://arxiv.org/abs/2304.03957v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Papers.arxiv_2304_03957.Defs

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Continued-Fraction Perturbation Attack on the RSA Hyperbola

This module formalizes the continued-fraction perturbation theory for the hyperbola points $P_3$
and $P_4$ associated with an RSA modulus $n = pq$: the reduced coordinate ratios of $P_3$ and
$P_4$, the denominator inequality $3\alpha_{j3} < \alpha_{j4}$, the Diophantine approximation bound
$\left|(\alpha_{i4}/\alpha_{j4} + \delta) - \alpha_{i3}/\alpha_{j3}\right| < 1/(2\alpha_{j3}^2)$
and resulting convergent recovery via Legendre's theorem, the two-term continuant recurrence for
simple continued fractions, and the exact base-$10$ leading-zeros law for $1/\alpha_{j3}$.

## Main declarations

* `Papers.arxiv_2304_03957.IsUnorderedRSAModulus.pointRatio_rsaPoint3_num_den`,
  `IsUnorderedRSAModulus.pointRatio_rsaPoint4_num_den`,
  `IsRSAModulus.orthogVec_rsaPoint3_and_factor_sum`: reduced numerators and denominators of
  $x_{P_3}/y_{P_3}$ and $x_{P_4}/y_{P_4}$, orthogonality $\langle X_{\alpha_{j3}}, P_3 \rangle = 0$,
  and prime-factor recovery $\alpha_{i3} + \alpha_{j3} = q$.
* `Papers.arxiv_2304_03957.three_mul_pointRatioDen_rsaPoint3_lt`: the inequality
  $3\alpha_{j3} < \alpha_{j4}$ for every RSA modulus.
* `Papers.arxiv_2304_03957.perturbation_error_lt_inv_two_sq`,
  `exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real`,
  `terminates_and_exists_convs_eq_rsaPoint3_ratio_of_mem_Ioc_rat`,
  `exists_perturbation_convergent_rsaPoint3_ratio`: universal-in-$\delta$ and existential forms of
  convergent recovery of $\alpha_{i3}/\alpha_{j3}$ from $\alpha_{i4}/\alpha_{j4} + \delta$.
* `Papers.arxiv_2304_03957.cfRecP`, `cfRecQ`, `cfPartQuot`,
  `genContFract_of_nums_dens_eq_cfRec`: two-term continuant recurrences matching
  `GenContFract.of` numerators, denominators, and convergents prior to termination.
* `Papers.arxiv_2304_03957.perturbation_upper_bound_rearrangement`,
  `inv_pointRatioDen_rsaPoint3_bounds`, `inv_pointRatioDen_rsaPoint3_decimal_zeros`: rearrangement
  of the upper perturbation bound and the strict base-$10$ leading-zeros law for $1/\alpha_{j3}$.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, Section 2.2 (lines 396–466): `\label{lemm}` (lines 400–408),
  `\label{principal}` (lines 409–432), the continued-fraction recurrence remark (lines 433–441),
  and the perturbation and decimal-zero discussion with `\label{table:alphaj3}` (lines 443–465) of
  `arXiv:2304.03957v1`.

## Formalization Notes

* On line 447, the discussion writes $0 < 1/\alpha_{j3} < 0.5$, whereas for the smallest ordered
  RSA modulus $n = 15 = 3 \cdot 5$ ($q = 5$, $\alpha_{j3} = 2$) one has $1/\alpha_{j3} = 1/2$, as
  explicitly listed in the first column of Table 2 on line 456; thus $1/\alpha_{j3} \le 1/2$ holds
  across all ordered RSA moduli, with strict inequality if and only if $q > 5$.
* On lines 463–464, the heuristic digit-count relation $(d_3 = \lfloor k/2 \rfloor + 1)$ for
  $\alpha_{j3}$ in terms of the base-$10$ digit count $k$ of $\alpha_{j4}$ holds when
  $10^{\lfloor k/2 \rfloor} \le \alpha_{j3} < 10^{\lfloor k/2 \rfloor + 1}$ (such as $n = 15$ and
  $n = 14893$), while universally $\lfloor k/2 \rfloor \le d_3 \le k$ for all ordered RSA moduli.
-/

public section

namespace Papers.arxiv_2304_03957

/-! ### Reduced coordinate ratios of $P_3$ and $P_4$ and factor recovery -/

private lemma odd_of_prime_gt_two {m : ℕ} (hm : m.Prime) (hgt : 2 < m) : m % 2 = 1 := by
  by_contra hne
  rcases hm.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h1 | h2 <;> omega

private lemma pointRatio_num_den_of_coprime {P : ℤ × ℤ} {a b : ℕ}
    (hx : 0 < P.1) (hy : 0 < P.2) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hrat : (P.1 : ℚ) / (P.2 : ℚ) = (a : ℚ) / (b : ℚ)) :
    pointRatioNum P = a ∧ pointRatioDen P = b := by
  obtain ⟨hcopP, _, hdenP, hdivP⟩ := pointRatioNum_div_pointRatioDen hx hy
  have hdenP_ne : (pointRatioDen P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenP.ne'
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hmul_rat : (pointRatioNum P : ℚ) * (b : ℚ) = (a : ℚ) * (pointRatioDen P : ℚ) :=
    (div_eq_div_iff hdenP_ne hb_ne).mp (hdivP.trans hrat)
  have hmul : pointRatioNum P * b = a * pointRatioDen P := by exact_mod_cast hmul_rat
  have hdvd1 : pointRatioDen P ∣ b := hcopP.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hdvd2 : b ∣ pointRatioDen P := hcop.symm.dvd_of_dvd_mul_left ⟨pointRatioNum P, by linarith⟩
  have hden_eq : pointRatioDen P = b := Nat.dvd_antisymm hdvd1 hdvd2
  rw [hden_eq] at hmul
  exact ⟨Nat.eq_of_mul_eq_mul_right hb hmul, hden_eq⟩

private lemma ratio_num_den_odd_factor (c m : ℕ) (hc : 0 < c) (hm_gt : 2 < m) (hm_odd : m % 2 = 1) :
    let P : ℤ × ℤ := ((c : ℤ) * ((m : ℤ) + 1) ^ 2, (c : ℤ) * ((m : ℤ) ^ 2 - 1))
    pointRatioNum P = (m + 1) / 2 ∧ pointRatioDen P = (m - 1) / 2 := by
  intro P
  set k : ℕ := (m - 1) / 2
  have hm_eq : m = 2 * k + 1 := by omega
  have hk_pos : 0 < k := by omega
  have hmp1 : (m + 1) / 2 = k + 1 := by omega
  have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm_gt
  have hx : 0 < P.1 := by dsimp [P]; positivity
  have hy : 0 < P.2 := mul_pos hcZ (by nlinarith)
  have hyQ_ne : (P.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  have hkQ_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hrat : (P.1 : ℚ) / (P.2 : ℚ) = ((k + 1 : ℕ) : ℚ) / (k : ℚ) := by
    rw [div_eq_div_iff hyQ_ne hkQ_ne]
    dsimp [P]
    rw [hm_eq]
    push_cast
    ring
  rw [hmp1]
  exact pointRatio_num_den_of_coprime hx hy hk_pos (by simp) hrat

/-- Reduced numerator and denominator of $x_{P_3}/y_{P_3}$ for an unordered RSA modulus $n = pq$:
$\alpha_{i3} = (q + 1)/2$, $\alpha_{j3} = (q - 1)/2$, $\alpha_{i3} = \alpha_{j3} + 1$,
$2\alpha_{j3} + 1 = q$, and $\alpha_{j3} = \alpha_3$. -/
theorem IsUnorderedRSAModulus.pointRatio_rsaPoint3_num_den {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    pointRatioNum (rsaPoint3 p q) = (q + 1) / 2 ∧
      pointRatioDen (rsaPoint3 p q) = (q - 1) / 2 ∧
      pointRatioNum (rsaPoint3 p q) = pointRatioDen (rsaPoint3 p q) + 1 ∧
      2 * pointRatioDen (rsaPoint3 p q) + 1 = q ∧
      (pointRatioDen (rsaPoint3 p q) : ℤ) = rsaAlphaSeq n p q 3 := by
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨_, hq, hp_gt, hq_gt, _, _⟩
  have hq_odd : q % 2 = 1 := odd_of_prime_gt_two hq hq_gt
  have hP3 : rsaPoint3 p q = ((p : ℤ) * ((q : ℤ) + 1) ^ 2, (p : ℤ) * ((q : ℤ) ^ 2 - 1)) :=
    Prod.ext (rsaPoint3_fst p q) (rsaPoint3_snd p q)
  obtain ⟨hnum, hden⟩ := ratio_num_den_odd_factor p q (by omega) hq_gt hq_odd
  rw [← hP3] at hnum hden
  refine ⟨hnum, hden, by omega, by omega, ?_⟩
  rw [rsaAlphaSeq_three, hden]
  omega

/-- Reduced numerator and denominator of $x_{P_4}/y_{P_4}$ for an unordered RSA modulus $n = pq$:
$\alpha_{i4} = (n + 1)/2$, $\alpha_{j4} = (n - 1)/2$, $\alpha_{i4} = \alpha_{j4} + 1$,
$2\alpha_{j4} + 1 = n$, and $\alpha_{j4} = \alpha_4$. -/
theorem IsUnorderedRSAModulus.pointRatio_rsaPoint4_num_den {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    pointRatioNum (rsaPoint4 n) = (n + 1) / 2 ∧
      pointRatioDen (rsaPoint4 n) = (n - 1) / 2 ∧
      pointRatioNum (rsaPoint4 n) = pointRatioDen (rsaPoint4 n) + 1 ∧
      2 * pointRatioDen (rsaPoint4 n) + 1 = n ∧
      (pointRatioDen (rsaPoint4 n) : ℤ) = rsaAlphaSeq n p q 4 := by
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp_gt, hq_gt, _, hn_eq⟩
  have hn_odd : n % 2 = 1 := by
    rw [hn_eq, Nat.mul_mod, odd_of_prime_gt_two hp hp_gt, odd_of_prime_gt_two hq hq_gt]
  have hP4 : rsaPoint4 n = ((1 : ℕ) * ((n : ℤ) + 1) ^ 2, (1 : ℕ) * ((n : ℤ) ^ 2 - 1)) := by
    ext <;> simp
  obtain ⟨hnum, hden⟩ := ratio_num_den_odd_factor 1 n zero_lt_one (by nlinarith) hn_odd
  rw [← hP4] at hnum hden
  refine ⟨hnum, hden, by omega, by omega, ?_⟩
  rw [rsaAlphaSeq_four, hden]
  omega

/-- Reduced numerator and denominator identities for $x_{P_3}/y_{P_3}$ under an ordered RSA
modulus $n = pq$. -/
theorem IsRSAModulus.pointRatio_rsaPoint3_num_den {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint3 p q) = (q + 1) / 2 ∧
      pointRatioDen (rsaPoint3 p q) = (q - 1) / 2 ∧
      pointRatioNum (rsaPoint3 p q) = pointRatioDen (rsaPoint3 p q) + 1 ∧
      2 * pointRatioDen (rsaPoint3 p q) + 1 = q ∧
      (pointRatioDen (rsaPoint3 p q) : ℤ) = rsaAlphaSeq n p q 3 :=
  h.isUnorderedRSAModulus.pointRatio_rsaPoint3_num_den

/-- Reduced numerator and denominator identities for $x_{P_4}/y_{P_4}$ under an ordered RSA
modulus $n = pq$. -/
theorem IsRSAModulus.pointRatio_rsaPoint4_num_den {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint4 n) = (n + 1) / 2 ∧
      pointRatioDen (rsaPoint4 n) = (n - 1) / 2 ∧
      pointRatioNum (rsaPoint4 n) = pointRatioDen (rsaPoint4 n) + 1 ∧
      2 * pointRatioDen (rsaPoint4 n) + 1 = n ∧
      (pointRatioDen (rsaPoint4 n) : ℤ) = rsaAlphaSeq n p q 4 :=
  h.isUnorderedRSAModulus.pointRatio_rsaPoint4_num_den

/-- For an unordered RSA modulus $n = pq$, the covector $X_{\alpha_{j3}}$ is orthogonal to $P_3$
and $\alpha_{i3} + \alpha_{j3} = q$ recovers the prime factor $q$ of $n$. -/
theorem IsUnorderedRSAModulus.orthogVec_rsaPoint3_and_factor_sum {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    dotProd (orthogVec (pointRatioDen (rsaPoint3 p q) : ℤ)) (rsaPoint3 p q) = 0 ∧
      pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) = q := by
  obtain ⟨_, _, hnum_eq, htwo, _⟩ := h.pointRatio_rsaPoint3_num_den
  refine ⟨?_, by omega⟩
  rw [dotProd_orthogVec, rsaPoint3_fst, rsaPoint3_snd]
  have hqZ : (q : ℤ) = 2 * (pointRatioDen (rsaPoint3 p q) : ℤ) + 1 := by exact_mod_cast htwo.symm
  rw [hqZ]
  ring

/-- For an ordered RSA modulus $n = pq$, the covector $X_{\alpha_{j3}}$ is orthogonal to $P_3$ and
$\alpha_{i3} + \alpha_{j3} = q$ recovers the prime factor $q$ of $n$. -/
theorem IsRSAModulus.orthogVec_rsaPoint3_and_factor_sum {n p q : ℕ} (h : IsRSAModulus n p q) :
    dotProd (orthogVec (pointRatioDen (rsaPoint3 p q) : ℤ)) (rsaPoint3 p q) = 0 ∧
      pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) = q :=
  h.isUnorderedRSAModulus.orthogVec_rsaPoint3_and_factor_sum

private lemma pointRatio_rsaPoint3_eq_div {n p q : ℕ} (h : IsUnorderedRSAModulus n p q) :
    ((pointRatioNum (rsaPoint3 p q) : ℚ) / (pointRatioDen (rsaPoint3 p q) : ℚ)) =
      pointRatio (rsaPoint3 p q) := by
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨_, _, hp_gt, hq_gt, _, _⟩
  have hpZ : (0 : ℤ) < p := by omega
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq_gt
  have hx : 0 < (rsaPoint3 p q).1 := by rw [rsaPoint3_fst]; positivity
  have hy : 0 < (rsaPoint3 p q).2 := by rw [rsaPoint3_snd]; exact mul_pos hpZ (by nlinarith)
  rw [pointRatio_apply]
  exact (pointRatioNum_div_pointRatioDen hx hy).2.2.2

/-! ### Denominator separation $3\alpha_{j3} < \alpha_{j4}$ -/

/-- For every unordered RSA modulus $n = pq$, the reduced denominators of $x_{P_3}/y_{P_3}$ and
$x_{P_4}/y_{P_4}$ satisfy $3\alpha_{j3} < \alpha_{j4}$. -/
theorem three_mul_pointRatioDen_rsaPoint3_lt_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    3 * pointRatioDen (rsaPoint3 p q) < pointRatioDen (rsaPoint4 n) := by
  obtain ⟨_, _, _, hq_eq, _⟩ := h.pointRatio_rsaPoint3_num_den
  obtain ⟨_, _, _, hn_eq, _⟩ := h.pointRatio_rsaPoint4_num_den
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨_, _, hp_gt, _, _, hn_mul⟩
  -- Following the paper's chain: 3 ≤ p gives 3 * q ≤ p * q = n < n + 2, so 3 * (q - 1) < n - 1.
  have h3q_le_n : 3 * q ≤ n := hn_mul ▸ Nat.mul_le_mul_right q hp_gt
  have h3q_lt : 3 * q < n + 2 := by omega
  have h3qm1_lt : 3 * (q - 1) < n - 1 := by omega
  omega

/-- For every ordered RSA modulus $n = pq$, the reduced denominators satisfy
$3\alpha_{j3} < \alpha_{j4}$. -/
theorem three_mul_pointRatioDen_rsaPoint3_lt {n p q : ℕ} (h : IsRSAModulus n p q) :
    3 * pointRatioDen (rsaPoint3 p q) < pointRatioDen (rsaPoint4 n) :=
  three_mul_pointRatioDen_rsaPoint3_lt_unordered h.isUnorderedRSAModulus

/-- Sequence form $3\alpha_3 < \alpha_4$ of the denominator separation for an unordered RSA
modulus $n = pq$. -/
theorem three_mul_rsaAlphaSeq_three_lt_four_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    3 * rsaAlphaSeq n p q 3 < rsaAlphaSeq n p q 4 := by
  rw [← h.pointRatio_rsaPoint3_num_den.2.2.2.2, ← h.pointRatio_rsaPoint4_num_den.2.2.2.2]
  exact_mod_cast three_mul_pointRatioDen_rsaPoint3_lt_unordered h

/-- Sequence form $3\alpha_3 < \alpha_4$ of the denominator separation for an ordered RSA modulus
$n = pq$. -/
theorem three_mul_rsaAlphaSeq_three_lt_four {n p q : ℕ} (h : IsRSAModulus n p q) :
    3 * rsaAlphaSeq n p q 3 < rsaAlphaSeq n p q 4 :=
  three_mul_rsaAlphaSeq_three_lt_four_unordered h.isUnorderedRSAModulus

/-! ### Perturbation bounds and convergent recovery via Legendre's theorem -/

/-- For every unordered RSA modulus $n = pq$, the perturbation interval
$\left((\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}),\,
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})\right]$ lies strictly in $(0, \infty)$
and is nonempty. -/
theorem perturbation_interval_pos_unordered {n p q : ℕ} (h : IsUnorderedRSAModulus n p q) :
    0 < ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) ∧
      ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) <
      (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) := by
  have h3lt := three_mul_pointRatioDen_rsaPoint3_lt_unordered h
  obtain ⟨_, hden3, _, _, _⟩ := h.pointRatio_rsaPoint3_num_den
  rw [isUnorderedRSAModulus_iff] at h
  have hαj3_pos : 0 < pointRatioDen (rsaPoint3 p q) := by omega
  have hlt : pointRatioDen (rsaPoint3 p q) < pointRatioDen (rsaPoint4 n) := by omega
  have hαj4_pos : 0 < pointRatioDen (rsaPoint4 n) := by omega
  have hprod_pos : (0 : ℚ) < (pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q) := by
    positivity
  have hsub_pos : (0 : ℚ) < (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q) :=
    sub_pos.mpr (Nat.cast_lt.mpr hlt)
  exact ⟨div_pos hsub_pos hprod_pos, div_lt_div_of_pos_right (by linarith) hprod_pos⟩

/-- For any real perturbation $\delta$ in
$\left((\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}),\,
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})\right]$ under an unordered RSA modulus,
$\delta > 0$, $(\alpha_{i4}/\alpha_{j4} + \delta) - \alpha_{i3}/\alpha_{j3} > 0$, and
$\left|(\alpha_{i4}/\alpha_{j4} + \delta) - \alpha_{i3}/\alpha_{j3}\right| <
1 / (2\alpha_{j3}^2)$. -/
theorem perturbation_error_lt_inv_two_sq_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) {δ : ℝ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q))) :
    0 < ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) ∧
      0 < δ ∧
      0 < ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ) -
        (pointRatioNum (rsaPoint3 p q) : ℝ) / pointRatioDen (rsaPoint3 p q) ∧
      |((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ) -
        (pointRatioNum (rsaPoint3 p q) : ℝ) / pointRatioDen (rsaPoint3 p q)| <
        1 / (2 * (pointRatioDen (rsaPoint3 p q) : ℝ) ^ 2) := by
  set αi3 : ℝ := (pointRatioNum (rsaPoint3 p q) : ℝ)
  set αj3 : ℝ := (pointRatioDen (rsaPoint3 p q) : ℝ)
  set αi4 : ℝ := (pointRatioNum (rsaPoint4 n) : ℝ)
  set αj4 : ℝ := (pointRatioDen (rsaPoint4 n) : ℝ)
  obtain ⟨_, hden3, hnum3_eq, _, _⟩ := h.pointRatio_rsaPoint3_num_den
  obtain ⟨_, _, hnum4_eq, _, _⟩ := h.pointRatio_rsaPoint4_num_den
  have h3lt_nat := three_mul_pointRatioDen_rsaPoint3_lt_unordered h
  rw [isUnorderedRSAModulus_iff] at h
  have hαj3_pos : 0 < αj3 := Nat.cast_pos.mpr (by omega)
  have hαj4_pos : 0 < αj4 := Nat.cast_pos.mpr (by omega)
  have h3lt : 3 * αj3 < αj4 := by dsimp [αj3, αj4]; exact_mod_cast h3lt_nat
  have hαi3_eq : αi3 = αj3 + 1 := by dsimp [αi3, αj3]; exact_mod_cast hnum3_eq
  have hαi4_eq : αi4 = αj4 + 1 := by dsimp [αi4, αj4]; exact_mod_cast hnum4_eq
  have hprod_pos : 0 < αj4 * αj3 := mul_pos hαj4_pos hαj3_pos
  have hlower_pos : 0 < (αj4 - αj3) / (αj4 * αj3) := div_pos (by linarith) hprod_pos
  have hδ_pos : 0 < δ := hlower_pos.trans hδ_lower
  -- Step 1: 0 < δ * αj4 * αj3 - (αj4 - αj3) ≤ 1.
  have hmul_gt : αj4 - αj3 < δ * (αj4 * αj3) := (div_lt_iff₀ hprod_pos).mp hδ_lower
  have hmul_le : δ * (αj4 * αj3) ≤ 1 + αj4 - αj3 := (le_div_iff₀ hprod_pos).mp hδ_upper
  set Δ : ℝ := δ * (αj4 * αj3) - (αj4 - αj3)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hΔ_le : Δ ≤ 1 := by dsimp [Δ]; linarith
  -- Step 2: 0 < 2 * αj3 * (αj3 * αi4 + δ * αj4 * αj3 - αj4 * αi3) < αj4.
  have hΔ_ident : αj3 * αi4 + δ * αj4 * αj3 - αj4 * αi3 = Δ := by
    dsimp [Δ]; rw [hαi3_eq, hαi4_eq]; ring
  have htwo_lt : 2 * αj3 * (αj3 * αi4 + δ * αj4 * αj3 - αj4 * αi3) < αj4 := by
    rw [hΔ_ident]; nlinarith
  -- Step 3: divide by αj4 * αj3 > 0.
  have hdiff_eq : (αi4 / αj4 + δ) - αi3 / αj3 =
      (αj3 * αi4 + δ * αj4 * αj3 - αj4 * αi3) / (αj4 * αj3) := by
    field_simp
  have hdiff_pos : 0 < (αi4 / αj4 + δ) - αi3 / αj3 := by
    rw [hdiff_eq, hΔ_ident]; exact div_pos hΔ_pos hprod_pos
  have habs_lt : |(αi4 / αj4 + δ) - αi3 / αj3| < 1 / (2 * αj3 ^ 2) := by
    rw [abs_of_pos hdiff_pos, hdiff_eq, div_lt_div_iff₀ hprod_pos (by positivity)]
    nlinarith
  exact ⟨hlower_pos, hδ_pos, hdiff_pos, habs_lt⟩

/-- Ordered RSA modulus specialization of the Diophantine error bound
$\left|(\alpha_{i4}/\alpha_{j4} + \delta) - \alpha_{i3}/\alpha_{j3}\right| <
1 / (2\alpha_{j3}^2)$. -/
theorem perturbation_error_lt_inv_two_sq {n p q : ℕ} (h : IsRSAModulus n p q) {δ : ℝ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q))) :
    0 < ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) ∧
      0 < δ ∧
      0 < ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ) -
        (pointRatioNum (rsaPoint3 p q) : ℝ) / pointRatioDen (rsaPoint3 p q) ∧
      |((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ) -
        (pointRatioNum (rsaPoint3 p q) : ℝ) / pointRatioDen (rsaPoint3 p q)| <
        1 / (2 * (pointRatioDen (rsaPoint3 p q) : ℝ) ^ 2) :=
  perturbation_error_lt_inv_two_sq_unordered h.isUnorderedRSAModulus hδ_lower hδ_upper

/-- Universal real-perturbation convergent theorem for an unordered RSA modulus: for every
$\delta \in \mathbb{R}$ in
$\left((\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}),\,
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})\right]$, the reduced fraction
$\alpha_{i3}/\alpha_{j3}$ is a convergent of $\alpha_{i4}/\alpha_{j4} + \delta$ under both
`GenContFract.of` and `Real.convergent`. -/
theorem exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) {δ : ℝ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q))) :
    (∃ k : ℕ, (GenContFract.of
          ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
        (((pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) : ℚ) : ℝ)) ∧
      ∃ k : ℕ,
        ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ).convergent k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) := by
  obtain ⟨_, _, _, herr⟩ := perturbation_error_lt_inv_two_sq_unordered h hδ_lower hδ_upper
  set r₃ : ℚ := (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q)
  have hr₃_den : r₃.den = pointRatioDen (rsaPoint3 p q) := by
    dsimp [r₃]
    rw [pointRatio_rsaPoint3_eq_div h, pointRatioDen_def]
  have hr₃_cast :
      (r₃ : ℝ) = (pointRatioNum (rsaPoint3 p q) : ℝ) / pointRatioDen (rsaPoint3 p q) := by
    dsimp [r₃]; push_cast; rfl
  have hleg :
      |((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ) - (r₃ : ℝ)| <
        1 / (2 * (r₃.den : ℝ) ^ 2) := by
    rwa [hr₃_cast, hr₃_den]
  obtain ⟨k₁, hk₁⟩ := Real.exists_convs_eq_rat hleg
  obtain ⟨k₂, hk₂⟩ := Real.exists_rat_eq_convergent hleg
  exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂.symm⟩⟩

/-- Universal real-perturbation convergent theorem for an ordered RSA modulus $n = pq$. -/
theorem exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real {n p q : ℕ}
    (h : IsRSAModulus n p q) {δ : ℝ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q))) :
    (∃ k : ℕ, (GenContFract.of
          ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
        (((pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) : ℚ) : ℝ)) ∧
      ∃ k : ℕ,
        ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ).convergent k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) :=
  exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real_unordered
    h.isUnorderedRSAModulus hδ_lower hδ_upper

private lemma ratCast_genContFract_of_convs (ξ : ℚ) (k : ℕ) :
    (((GenContFract.of ξ).convs k : ℚ) : ℝ) = (GenContFract.of (ξ : ℝ)).convs k := by
  induction k generalizing ξ with
  | zero =>
    simp only [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor, Rat.floor_cast,
      Rat.cast_intCast]
  | succ k ih =>
    have hfract : (((Int.fract ξ)⁻¹ : ℚ) : ℝ) = (Int.fract (ξ : ℝ))⁻¹ := by
      rw [Rat.cast_inv, Int.fract, Int.fract, Rat.cast_sub, Rat.floor_cast, Rat.cast_intCast]
    rw [GenContFract.convs_succ, GenContFract.convs_succ, Rat.floor_cast, Rat.cast_add,
      Rat.cast_intCast, Rat.cast_div, Rat.cast_one, ih (Int.fract ξ)⁻¹, hfract]

/-- Rational-perturbation terminating continued-fraction theorem for an unordered RSA modulus:
for every $\delta \in \mathbb{Q}$ in
$\left((\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}),\,
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})\right]$, the simple continued fraction
of $\xi = \alpha_{i4}/\alpha_{j4} + \delta$ over $\mathbb{Q}$ terminates and admits indices
$k \le m$ such that `(GenContFract.of ξ).TerminatedAt m`, `(GenContFract.of ξ).convs m = ξ`, and
`(GenContFract.of ξ).convs k = α_{i3} / α_{j3}`. -/
theorem terminates_and_exists_convs_eq_rsaPoint3_ratio_of_mem_Ioc_rat_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) {δ : ℚ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q))) :
    let ξ : ℚ := (pointRatioNum (rsaPoint4 n) : ℚ) / pointRatioDen (rsaPoint4 n) + δ
    (GenContFract.of ξ).Terminates ∧
      (∃ k : ℕ, (GenContFract.of ξ).convs k =
        (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q)) ∧
      ∃ k m : ℕ, k ≤ m ∧ (GenContFract.of ξ).TerminatedAt m ∧ (GenContFract.of ξ).convs m = ξ ∧
        (GenContFract.of ξ).convs k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) := by
  intro ξ
  have hδ_lower_real : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < (δ : ℝ) := by
    exact_mod_cast hδ_lower
  have hδ_upper_real : (δ : ℝ) ≤
      (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) := by
    exact_mod_cast hδ_upper
  obtain ⟨⟨k₀, hk₀⟩, _⟩ :=
    exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real_unordered h hδ_lower_real hδ_upper_real
  have hξ_cast :
      (ξ : ℝ) = (pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + (δ : ℝ) := by
    dsimp [ξ]; push_cast; rfl
  rw [← hξ_cast, ← ratCast_genContFract_of_convs ξ k₀] at hk₀
  have hk₀_rat : (GenContFract.of ξ).convs k₀ =
      (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) :=
    Rat.cast_injective hk₀
  obtain ⟨m₀, hm₀⟩ := GenContFract.terminates_of_rat ξ
  have hm := GenContFract.terminated_stable (Nat.le_max_right k₀ m₀) hm₀
  exact ⟨⟨m₀, hm₀⟩, ⟨k₀, hk₀_rat⟩, ⟨k₀, max k₀ m₀, Nat.le_max_left k₀ m₀, hm,
    (GenContFract.of_correctness_of_terminatedAt hm).symm, hk₀_rat⟩⟩

/-- Ordered RSA modulus specialization of terminating rational continued-fraction convergent
recovery. -/
theorem terminates_and_exists_convs_eq_rsaPoint3_ratio_of_mem_Ioc_rat {n p q : ℕ}
    (h : IsRSAModulus n p q) {δ : ℚ}
    (hδ_lower : ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) < δ)
    (hδ_upper : δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q))) :
    let ξ : ℚ := (pointRatioNum (rsaPoint4 n) : ℚ) / pointRatioDen (rsaPoint4 n) + δ
    (GenContFract.of ξ).Terminates ∧
      (∃ k : ℕ, (GenContFract.of ξ).convs k =
        (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q)) ∧
      ∃ k m : ℕ, k ≤ m ∧ (GenContFract.of ξ).TerminatedAt m ∧ (GenContFract.of ξ).convs m = ξ ∧
        (GenContFract.of ξ).convs k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) :=
  terminates_and_exists_convs_eq_rsaPoint3_ratio_of_mem_Ioc_rat_unordered
    h.isUnorderedRSAModulus hδ_lower hδ_upper

/-- Existential perturbation theorem for an unordered RSA modulus $n = pq$: there exists a rational
perturbation $\delta$ satisfying
$0 < (\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}) < \delta \le
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})$ such that $\alpha_{i3}/\alpha_{j3}$ is
a convergent of $\alpha_{i4}/\alpha_{j4} + \delta$ over $\mathbb{Q}$ and over $\mathbb{R}$. -/
theorem exists_perturbation_convergent_rsaPoint3_ratio_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    ∃ δ : ℚ,
      0 < ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) ∧
        ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) < δ ∧
        δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) ∧
        (∃ k : ℕ, (GenContFract.of
            ((pointRatioNum (rsaPoint4 n) : ℚ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q)) ∧
        (∃ k : ℕ, (GenContFract.of
            ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
          (((pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) : ℚ) : ℝ)) ∧
        ∃ k : ℕ,
          ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ).convergent k =
            (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) := by
  obtain ⟨hpos, hlt⟩ := perturbation_interval_pos_unordered h
  set δ₀ : ℚ := (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
    ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q))
  have hle : δ₀ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) := le_rfl
  obtain ⟨_, hk_rat, _⟩ :=
    terminates_and_exists_convs_eq_rsaPoint3_ratio_of_mem_Ioc_rat_unordered h hlt hle
  have hlt_real : ((pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
      ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) < (δ₀ : ℝ) := by
    exact_mod_cast hlt
  have hle_real : (δ₀ : ℝ) ≤
      (1 + (pointRatioDen (rsaPoint4 n) : ℝ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℝ) * pointRatioDen (rsaPoint3 p q)) := by
    exact_mod_cast hle
  obtain ⟨hk_real_gcf, hk_real_conv⟩ :=
    exists_convergent_eq_rsaPoint3_ratio_of_mem_Ioc_real_unordered h hlt_real hle_real
  exact ⟨δ₀, hpos, hlt, hle, hk_rat, hk_real_gcf, hk_real_conv⟩

/-- Existential perturbation theorem for an ordered RSA modulus $n = pq$: there exists a rational
perturbation $\delta$ satisfying
$0 < (\alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3}) < \delta \le
(1 + \alpha_{j4} - \alpha_{j3})/(\alpha_{j4}\alpha_{j3})$ such that $\alpha_{i3}/\alpha_{j3}$ is
a convergent of $\alpha_{i4}/\alpha_{j4} + \delta$ over $\mathbb{Q}$ and over $\mathbb{R}$. -/
theorem exists_perturbation_convergent_rsaPoint3_ratio {n p q : ℕ} (h : IsRSAModulus n p q) :
    ∃ δ : ℚ,
      0 < ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) ∧
        ((pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) < δ ∧
        δ ≤ (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) ∧
        (∃ k : ℕ, (GenContFract.of
            ((pointRatioNum (rsaPoint4 n) : ℚ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
          (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q)) ∧
        (∃ k : ℕ, (GenContFract.of
            ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ)).convs k =
          (((pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) : ℚ) : ℝ)) ∧
        ∃ k : ℕ,
          ((pointRatioNum (rsaPoint4 n) : ℝ) / pointRatioDen (rsaPoint4 n) + δ).convergent k =
            (pointRatioNum (rsaPoint3 p q) : ℚ) / pointRatioDen (rsaPoint3 p q) :=
  exists_perturbation_convergent_rsaPoint3_ratio_unordered h.isUnorderedRSAModulus

/-- Concrete intended-domain verification on $n = 15 = 3 \cdot 5$: with $\alpha_{i4}/\alpha_{j4} =
8/7$ and upper-endpoint perturbation $\delta = 3/7$, the perturbed ratio $11/7 = [1; 1, 1, 3]$ has
second convergent $3/2 = \alpha_{i3}/\alpha_{j3}$, recovering $3 + 2 = 5$. -/
theorem rsa15_convergent_benchmark :
    IsRSAModulus 15 3 5 ∧
      pointRatioNum (rsaPoint3 3 5) = 3 ∧ pointRatioDen (rsaPoint3 3 5) = 2 ∧
      pointRatioNum (rsaPoint4 15) = 8 ∧ pointRatioDen (rsaPoint4 15) = 7 ∧
      ((11 / 7 : ℝ)).convergent 2 = 3 / 2 ∧
      (GenContFract.of (11 / 7 : ℚ)).convs 2 = 3 / 2 := by
  have h15 : IsRSAModulus 15 3 5 := by
    rw [isRSAModulus_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hn3, hd3, _, _, _⟩ := h15.pointRatio_rsaPoint3_num_den
  obtain ⟨hn4, hd4, _, _, _⟩ := h15.pointRatio_rsaPoint4_num_den
  have hfl1 : ⌊(11 / 7 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  have hfl2 : ⌊(4 / 7 : ℝ)⁻¹⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  have hfl3 : ⌊(3 / 4 : ℝ)⁻¹⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  have hfr1 : Int.fract (11 / 7 : ℝ) = 4 / 7 := by rw [Int.fract, hfl1]; norm_num
  have hfr2 : Int.fract ((4 / 7 : ℝ)⁻¹) = 3 / 4 := by rw [Int.fract, hfl2]; norm_num
  have hconv_real : ((11 / 7 : ℝ)).convergent 2 = 3 / 2 := by
    simp only [Real.convergent_succ, Real.convergent_zero, hfl1, hfr1, hfl2, hfr2, hfl3]
    norm_num
  have hconv_rat : (GenContFract.of (11 / 7 : ℚ)).convs 2 = 3 / 2 := by
    apply Rat.cast_injective (α := ℝ)
    rw [ratCast_genContFract_of_convs]
    push_cast
    rw [Real.convs_eq_convergent, hconv_real]
    norm_num
  exact ⟨h15, by omega, by omega, by omega, by omega, hconv_real, hconv_rat⟩

/-! ### Simple continued-fraction continuant recurrences -/

/-- Shifted numerator continuant sequence with initial terms $p_{-2} = 0$ (at index $0$),
$p_{-1} = 1$ (at index $1$), and $p_k = a_k p_{k-1} + p_{k-2}$ for all $k \ge 0$ (at index
$k + 2$). -/
def cfRecPAux (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => a k * cfRecPAux a (k + 1) + cfRecPAux a k

/-- Shifted denominator continuant sequence with initial terms $q_{-2} = 1$ (at index $0$),
$q_{-1} = 0$ (at index $1$), and $q_k = a_k q_{k-1} + q_{k-2}$ for all $k \ge 0$ (at index
$k + 2$). -/
def cfRecQAux (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 => a k * cfRecQAux a (k + 1) + cfRecQAux a k

@[simp] theorem cfRecPAux_zero (a : ℕ → ℤ) : cfRecPAux a 0 = 0 := by rfl
@[simp] theorem cfRecPAux_one (a : ℕ → ℤ) : cfRecPAux a 1 = 1 := by rfl
@[simp] theorem cfRecPAux_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfRecPAux a (k + 2) = a k * cfRecPAux a (k + 1) + cfRecPAux a k := by rfl

@[simp] theorem cfRecQAux_zero (a : ℕ → ℤ) : cfRecQAux a 0 = 1 := by rfl
@[simp] theorem cfRecQAux_one (a : ℕ → ℤ) : cfRecQAux a 1 = 0 := by rfl
@[simp] theorem cfRecQAux_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfRecQAux a (k + 2) = a k * cfRecQAux a (k + 1) + cfRecQAux a k := by rfl

/-- Numerator continuant sequence $p_k$ for a simple continued fraction $[a_0, a_1, \dots]$:
$p_0 = a_0$, $p_1 = a_1 a_0 + 1$, and $p_{k+2} = a_{k+2} p_{k+1} + p_k$. -/
def cfRecP (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | 1 => a 1 * a 0 + 1
  | k + 2 => a (k + 2) * cfRecP a (k + 1) + cfRecP a k

/-- Denominator continuant sequence $q_k$ for a simple continued fraction $[a_0, a_1, \dots]$:
$q_0 = 1$, $q_1 = a_1$, and $q_{k+2} = a_{k+2} q_{k+1} + q_k$. -/
def cfRecQ (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a 1
  | k + 2 => a (k + 2) * cfRecQ a (k + 1) + cfRecQ a k

@[simp] theorem cfRecP_zero (a : ℕ → ℤ) : cfRecP a 0 = a 0 := by rfl
@[simp] theorem cfRecP_one (a : ℕ → ℤ) : cfRecP a 1 = a 1 * a 0 + 1 := by rfl
@[simp] theorem cfRecP_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfRecP a (k + 2) = a (k + 2) * cfRecP a (k + 1) + cfRecP a k := by rfl

@[simp] theorem cfRecQ_zero (a : ℕ → ℤ) : cfRecQ a 0 = 1 := by rfl
@[simp] theorem cfRecQ_one (a : ℕ → ℤ) : cfRecQ a 1 = a 1 := by rfl
@[simp] theorem cfRecQ_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfRecQ a (k + 2) = a (k + 2) * cfRecQ a (k + 1) + cfRecQ a k := by rfl

/-- Equivalence of `cfRecP` and `cfRecQ` with the shifted sequences initialized by
$p_{-2} = 0$, $p_{-1} = 1$ and $q_{-2} = 1$, $q_{-1} = 0$. -/
theorem cfRecP_cfRecQ_eq_aux (a : ℕ → ℤ) (k : ℕ) :
    cfRecP a k = cfRecPAux a (k + 2) ∧ cfRecQ a k = cfRecQAux a (k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · change cfRecP a (k + 2) = cfRecPAux a ((k + 2) + 2) ∧
        cfRecQ a (k + 2) = cfRecQAux a ((k + 2) + 2)
      obtain ⟨hp1, hq1⟩ := ih (k + 1) (by omega)
      obtain ⟨hp0, hq0⟩ := ih k (by omega)
      exact ⟨by rw [cfRecP_add_two, hp1, hp0, cfRecPAux_add_two a (k + 2)],
        by rw [cfRecQ_add_two, hq1, hq0, cfRecQAux_add_two a (k + 2)]⟩

/-- Integer partial quotients $a_k$ of the simple continued fraction `GenContFract.of v`:
$a_0 = \lfloor v \rfloor$, and for $k \ge 1$, $a_k$ is the integer part of step $k$ of
`GenContFract.IntFractPair.stream v` (or $0$ once the stream terminates). -/
def cfPartQuot {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K] (v : K) : ℕ → ℤ
  | 0 => ⌊v⌋
  | k + 1 =>
    match GenContFract.IntFractPair.stream v (k + 1) with
    | some ifp => ifp.b
    | none => 0

@[simp]
theorem cfPartQuot_zero {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K] (v : K) :
    cfPartQuot v 0 = ⌊v⌋ := by rfl

theorem cfPartQuot_succ {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]
    (v : K) (k : ℕ) :
    cfPartQuot v (k + 1) =
      match GenContFract.IntFractPair.stream v (k + 1) with
      | some ifp => ifp.b
      | none => 0 := by rfl

private lemma of_s_get_eq_cfPartQuot {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]
    {v : K} {m : ℕ} (hnot : ¬ (GenContFract.of v).TerminatedAt m) :
    (GenContFract.of v).s.get? m = some ⟨1, (cfPartQuot v (m + 1) : K)⟩ := by
  rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none] at hnot
  obtain ⟨ifp, hstream⟩ := Option.ne_none_iff_exists'.mp hnot
  rw [cfPartQuot_succ, hstream]
  exact GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream

/-- Prior to termination (`k = 0` or `¬ (GenContFract.of v).TerminatedAt (k - 1)`), the numerators
`(GenContFract.of v).nums k`, denominators `(GenContFract.of v).dens k`, and convergents
`(GenContFract.of v).convs k` coincide with the two-term continuant recurrences `cfRecP` and
`cfRecQ` evaluated on `cfPartQuot v`. -/
theorem genContFract_of_nums_dens_eq_cfRec {K : Type*} [DivisionRing K] [LinearOrder K]
    [FloorRing K] (v : K) (k : ℕ)
    (hactive : k = 0 ∨ ¬ (GenContFract.of v).TerminatedAt (k - 1)) :
    (GenContFract.of v).nums k = (cfRecP (cfPartQuot v) k : K) ∧
      (GenContFract.of v).dens k = (cfRecQ (cfPartQuot v) k : K) ∧
      (GenContFract.of v).convs k =
        (cfRecP (cfPartQuot v) k : K) / (cfRecQ (cfPartQuot v) k : K) := by
  suffices hnd : (GenContFract.of v).nums k = (cfRecP (cfPartQuot v) k : K) ∧
      (GenContFract.of v).dens k = (cfRecQ (cfPartQuot v) k : K) from
    ⟨hnd.1, hnd.2, by rw [GenContFract.conv_eq_num_div_den, hnd.1, hnd.2]⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · have hs0 := of_s_get_eq_cfPartQuot (hactive.resolve_left (Nat.succ_ne_zero 0))
      rw [GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0]
      simp
    · have hnot_m1 : ¬ (GenContFract.of v).TerminatedAt (m + 1) :=
        hactive.resolve_left (Nat.succ_ne_zero (m + 1))
      have hnot_m : ¬ (GenContFract.of v).TerminatedAt m := fun hm ↦
        hnot_m1 (GenContFract.terminated_stable (Nat.le_succ m) hm)
      have hact_m : m = 0 ∨ ¬ (GenContFract.of v).TerminatedAt (m - 1) := by
        rcases m with _ | m'
        · exact Or.inl rfl
        · exact Or.inr fun hm' ↦ hnot_m (GenContFract.terminated_stable (Nat.le_succ m') hm')
      obtain ⟨hnum1, hden1⟩ := ih (m + 1) (by omega) (Or.inr hnot_m)
      obtain ⟨hnum0, hden0⟩ := ih m (by omega) hact_m
      have hs := of_s_get_eq_cfPartQuot hnot_m1
      rw [GenContFract.nums_recurrence hs hnum0 hnum1,
        GenContFract.dens_recurrence hs hden0 hden1, cfRecP_add_two, cfRecQ_add_two]
      push_cast
      simp

/-! ### Perturbation upper-bound rearrangement and base-$10$ leading zeros of $1/\alpha_{j3}$ -/

/-- Rearrangement and strict positivity of the upper perturbation bound for an unordered RSA
modulus $n = pq$:
$\frac{1 + \alpha_{j4} - \alpha_{j3}}{\alpha_{j4}\alpha_{j3}} =
\frac{1 + \alpha_{j4}}{\alpha_{j4}\alpha_{j3}} - \frac{1}{\alpha_{j4}} =
\frac{1 + \alpha_{j4}}{\alpha_{j4}} \cdot \frac{1}{\alpha_{j3}} - \frac{1}{\alpha_{j4}} > 0$. -/
theorem perturbation_upper_bound_rearrangement_unordered {n p q : ℕ}
    (h : IsUnorderedRSAModulus n p q) :
    (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) =
      (1 + (pointRatioDen (rsaPoint4 n) : ℚ)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) -
        1 / (pointRatioDen (rsaPoint4 n) : ℚ) ∧
      (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) =
        ((1 + (pointRatioDen (rsaPoint4 n) : ℚ)) / pointRatioDen (rsaPoint4 n)) *
            (1 / pointRatioDen (rsaPoint3 p q)) -
          1 / (pointRatioDen (rsaPoint4 n) : ℚ) ∧
      0 < (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) := by
  obtain ⟨hpos, hlt⟩ := perturbation_interval_pos_unordered h
  have h3lt := three_mul_pointRatioDen_rsaPoint3_lt_unordered h
  obtain ⟨_, hden3, _, _, _⟩ := h.pointRatio_rsaPoint3_num_den
  rw [isUnorderedRSAModulus_iff] at h
  have h3_ne : (pointRatioDen (rsaPoint3 p q) : ℚ) ≠ 0 := by
    exact_mod_cast (show pointRatioDen (rsaPoint3 p q) ≠ 0 by omega)
  have h4_ne : (pointRatioDen (rsaPoint4 n) : ℚ) ≠ 0 := by
    exact_mod_cast (show pointRatioDen (rsaPoint4 n) ≠ 0 by omega)
  exact ⟨by field_simp, by field_simp, hpos.trans hlt⟩

/-- Ordered RSA modulus specialization of the upper perturbation bound rearrangement and strict
positivity. -/
theorem perturbation_upper_bound_rearrangement {n p q : ℕ} (h : IsRSAModulus n p q) :
    (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
        ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) =
      (1 + (pointRatioDen (rsaPoint4 n) : ℚ)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) -
        1 / (pointRatioDen (rsaPoint4 n) : ℚ) ∧
      (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) =
        ((1 + (pointRatioDen (rsaPoint4 n) : ℚ)) / pointRatioDen (rsaPoint4 n)) *
            (1 / pointRatioDen (rsaPoint3 p q)) -
          1 / (pointRatioDen (rsaPoint4 n) : ℚ) ∧
      0 < (1 + (pointRatioDen (rsaPoint4 n) : ℚ) - pointRatioDen (rsaPoint3 p q)) /
          ((pointRatioDen (rsaPoint4 n) : ℚ) * pointRatioDen (rsaPoint3 p q)) :=
  perturbation_upper_bound_rearrangement_unordered h.isUnorderedRSAModulus

private lemma five_le_q_of_isRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) : 5 ≤ q := by
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, hq, _, _, _⟩
  by_contra hlt5
  have hq4 : q = 4 := by omega
  rw [hq4] at hq
  norm_num at hq

/-- For every ordered RSA modulus $n = pq$, one has $0 < 1/\alpha_{j3} \le 1/2$, with strict
inequality $1/\alpha_{j3} < 1/2$ if and only if $5 < q$. -/
theorem inv_pointRatioDen_rsaPoint3_bounds {n p q : ℕ} (h : IsRSAModulus n p q) :
    0 < (1 : ℚ) / pointRatioDen (rsaPoint3 p q) ∧
      (1 : ℚ) / pointRatioDen (rsaPoint3 p q) ≤ 1 / 2 ∧
      ((1 : ℚ) / pointRatioDen (rsaPoint3 p q) < 1 / 2 ↔ 5 < q) := by
  have hq5 := five_le_q_of_isRSAModulus h
  obtain ⟨_, hden3, _, hq_eq, _⟩ := h.pointRatio_rsaPoint3_num_den
  have h2_le : 2 ≤ pointRatioDen (rsaPoint3 p q) := by omega
  have hposQ : (0 : ℚ) < pointRatioDen (rsaPoint3 p q) := by
    exact_mod_cast (show 0 < pointRatioDen (rsaPoint3 p q) by omega)
  refine ⟨div_pos one_pos hposQ, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2_le),
    ?_⟩
  rw [one_div_lt_one_div hposQ (by norm_num)]
  norm_cast
  omega

private lemma ten_pow_mod_three (r : ℕ) : 10 ^ r % 3 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => omega

/-- Because $2 \cdot 10^r + 1 \equiv 0 \pmod{3}$ and $q > 3$ is prime, $\alpha_{j3} = (q - 1)/2$
never equals a power of $10$ for any ordered RSA modulus $n = pq$. -/
theorem pointRatioDen_rsaPoint3_ne_ten_pow {n p q : ℕ} (h : IsRSAModulus n p q) (r : ℕ) :
    pointRatioDen (rsaPoint3 p q) ≠ 10 ^ r := by
  have hq5 := five_le_q_of_isRSAModulus h
  obtain ⟨_, _, _, hq_eq, _⟩ := h.pointRatio_rsaPoint3_num_den
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, hq, _, _, _⟩
  intro heq
  rw [heq] at hq_eq
  have h10 := ten_pow_mod_three r
  have hmod : q % 3 = 0 := by omega
  rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod) with h1 | h3 <;> omega

/-- Exact base-$10$ leading-zeros law for $1/\alpha_{j3}$: for every ordered RSA modulus $n = pq$,
letting $d$ be the base-$10$ digit length of $\alpha_{j3}$, one has $1 \le d$, strict two-sided
bounds $1/10^d < 1/\alpha_{j3} < 1/10^{d-1}$, $\lfloor 10^r / \alpha_{j3} \rfloor = 0$ for all
$r < d$, and $1 \le \lfloor 10^d / \alpha_{j3} \rfloor \le 9$, so the decimal expansion of
$1/\alpha_{j3}$ has literally $d - 1$ leading zeros after the decimal point. -/
theorem inv_pointRatioDen_rsaPoint3_decimal_zeros {n p q : ℕ} (h : IsRSAModulus n p q) :
    let αj3 := pointRatioDen (rsaPoint3 p q)
    let d := (Nat.digits 10 αj3).length
    1 ≤ d ∧
      (1 : ℚ) / 10 ^ d < (1 : ℚ) / αj3 ∧
      (1 : ℚ) / αj3 < (1 : ℚ) / 10 ^ (d - 1) ∧
      (∀ r < d, ⌊(10 : ℚ) ^ r / αj3⌋ = 0) ∧
      1 ≤ ⌊(10 : ℚ) ^ d / αj3⌋ ∧ ⌊(10 : ℚ) ^ d / αj3⌋ ≤ 9 := by
  intro αj3 d
  have hq5 := five_le_q_of_isRSAModulus h
  obtain ⟨_, hden3, _, _, _⟩ := h.pointRatio_rsaPoint3_num_den
  have hαj3_ge2 : 2 ≤ αj3 := by dsimp [αj3]; omega
  have hd_pos : 1 ≤ d :=
    Nat.succ_le_of_lt (List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)))
  have hlt_pow : αj3 < 10 ^ d := (Nat.digits_length_le_iff (by norm_num) αj3).mp le_rfl
  have hle_pow : 10 ^ (d - 1) ≤ αj3 :=
    (Nat.lt_digits_length_iff (by norm_num) αj3).mp (by omega)
  have hgt_pow : 10 ^ (d - 1) < αj3 :=
    lt_of_le_of_ne hle_pow (pointRatioDen_rsaPoint3_ne_ten_pow h (d - 1)).symm
  have hαj3_posQ : (0 : ℚ) < αj3 := by exact_mod_cast (show 0 < αj3 by omega)
  have hinv_lower : (1 : ℚ) / 10 ^ d < (1 : ℚ) / αj3 :=
    (one_div_lt_one_div (by positivity) hαj3_posQ).mpr (by exact_mod_cast hlt_pow)
  have hinv_upper : (1 : ℚ) / αj3 < (1 : ℚ) / 10 ^ (d - 1) :=
    (one_div_lt_one_div hαj3_posQ (by positivity)).mpr (by exact_mod_cast hgt_pow)
  have hzeros : ∀ r < d, ⌊(10 : ℚ) ^ r / αj3⌋ = 0 := by
    intro r hr
    rw [Int.floor_eq_iff]
    have hpow_le : 10 ^ r ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_lt : (10 : ℚ) ^ r < αj3 := by exact_mod_cast lt_of_le_of_lt hpow_le hgt_pow
    exact ⟨by positivity, by simpa using (div_lt_one hαj3_posQ).mpr hpow_lt⟩
  have hfirst_ge : 1 ≤ ⌊(10 : ℚ) ^ d / αj3⌋ := by
    rw [Int.le_floor]
    simpa using (one_le_div hαj3_posQ).mpr (by exact_mod_cast hlt_pow.le)
  have hfirst_le : ⌊(10 : ℚ) ^ d / αj3⌋ ≤ 9 := by
    have hlt10 : ⌊(10 : ℚ) ^ d / αj3⌋ < (10 : ℤ) := by
      rw [Int.floor_lt]
      have hpow_eq : 10 ^ ((d - 1) + 1) = 10 ^ (d - 1) * 10 := pow_succ 10 (d - 1)
      rw [Nat.sub_add_cancel hd_pos] at hpow_eq
      have h10_mul : 10 ^ d < 10 * αj3 := by linarith
      have h10_mulQ : (10 : ℚ) ^ d < 10 * (αj3 : ℚ) := by exact_mod_cast h10_mul
      exact (div_lt_iff₀ hαj3_posQ).mpr (by simpa using h10_mulQ)
    omega
  exact ⟨hd_pos, hinv_lower, hinv_upper, hzeros, hfirst_ge, hfirst_le⟩

/-- Universal base-$10$ digit-length bounds between $\alpha_{j3}$ and $\alpha_{j4}$ for any ordered
RSA modulus $n = pq$, together with the exact range characterizing
$(10\text{-digits of }\alpha_{j3}) = \lfloor k/2 \rfloor + 1$. -/
theorem digits_length_pointRatioDen_rsaPoint3_bounds {n p q : ℕ} (h : IsRSAModulus n p q) :
    let αj3 := pointRatioDen (rsaPoint3 p q)
    let αj4 := pointRatioDen (rsaPoint4 n)
    let d₃ := (Nat.digits 10 αj3).length
    let k₄ := (Nat.digits 10 αj4).length
    k₄ / 2 ≤ d₃ ∧ d₃ ≤ k₄ ∧
      (d₃ = k₄ / 2 + 1 ↔ 10 ^ (k₄ / 2) ≤ αj3 ∧ αj3 < 10 ^ (k₄ / 2 + 1)) := by
  intro αj3 αj4 d₃ k₄
  obtain ⟨_, _, _, hq_eq, _⟩ := h.pointRatio_rsaPoint3_num_den
  obtain ⟨_, _, _, hn_eq, _⟩ := h.pointRatio_rsaPoint4_num_den
  have h3lt : 3 * αj3 < αj4 := three_mul_pointRatioDen_rsaPoint3_lt h
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, _, hpq, hn_mul⟩
  have hαj3_lt : αj3 < 10 ^ d₃ := (Nat.digits_length_le_iff (by norm_num) αj3).mp le_rfl
  have hαj4_lt : αj4 < 10 ^ k₄ := (Nat.digits_length_le_iff (by norm_num) αj4).mp le_rfl
  have hd3_le_k4 : d₃ ≤ k₄ := (Nat.digits_length_le_iff (by norm_num) αj3).mpr (by omega)
  have hq_lt : q < 2 * 10 ^ d₃ := by omega
  have hn_lt_q2 : n < q ^ 2 := by rw [hn_mul, sq]; exact Nat.mul_lt_mul_of_pos_right hpq (by omega)
  have hq2_lt : q ^ 2 < 4 * 10 ^ (2 * d₃) := by
    have hpow_sq : (2 * 10 ^ d₃) ^ 2 = 4 * 10 ^ (2 * d₃) := by ring
    exact hpow_sq ▸ Nat.pow_lt_pow_left hq_lt (by norm_num)
  have hαj4_lt_pow : αj4 < 10 ^ (2 * d₃ + 1) := by
    have hpow_step : 10 ^ (2 * d₃ + 1) = 10 * 10 ^ (2 * d₃) := by ring
    omega
  have hk4_le : k₄ ≤ 2 * d₃ + 1 := (Nat.digits_length_le_iff (by norm_num) αj4).mpr hαj4_lt_pow
  refine ⟨by omega, hd3_le_k4, ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  · exact (Nat.lt_digits_length_iff (by norm_num) αj3).mp (by omega)
  · exact (Nat.digits_length_le_iff (by norm_num) αj3).mp (by omega)
  · have hlt1 : k₄ / 2 < d₃ := (Nat.lt_digits_length_iff (by norm_num) αj3).mpr h1
    have hle2 : d₃ ≤ k₄ / 2 + 1 := (Nat.digits_length_le_iff (by norm_num) αj3).mpr h2
    omega

/-- Concrete decimal-zero checks on $n = 15 = 3 \cdot 5$ ($\alpha_{j3} = 2$, $0$ leading zeros,
first decimal digit $5$) and $n = 14893 = 53 \cdot 281$ ($\alpha_{j3} = 140$, $2$ leading zeros,
first nonzero decimal digit $7$). -/
theorem decimal_zeros_table_benchmarks :
    (Nat.digits 10 (pointRatioDen (rsaPoint3 3 5))).length - 1 = 0 ∧
      ⌊(10 : ℚ) ^ 1 / pointRatioDen (rsaPoint3 3 5)⌋ = 5 ∧
      IsRSAModulus 14893 53 281 ∧
      pointRatioDen (rsaPoint3 53 281) = 140 ∧
      (Nat.digits 10 (pointRatioDen (rsaPoint3 53 281))).length - 1 = 2 ∧
      ⌊(10 : ℚ) ^ 3 / pointRatioDen (rsaPoint3 53 281)⌋ = 7 ∧
      (Nat.digits 10 (pointRatioDen (rsaPoint3 53 281))).length =
        (Nat.digits 10 (pointRatioDen (rsaPoint4 14893))).length / 2 + 1 := by
  have h14893 : IsRSAModulus 14893 53 281 := by
    rw [isRSAModulus_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hd15 : pointRatioDen (rsaPoint3 3 5) = 2 := rsa15_convergent_benchmark.2.2.1
  obtain ⟨_, hd3_raw, _, _, _⟩ := h14893.pointRatio_rsaPoint3_num_den
  obtain ⟨_, hd4_raw, _, _, _⟩ := h14893.pointRatio_rsaPoint4_num_den
  have hd14893 : pointRatioDen (rsaPoint3 53 281) = 140 := by omega
  have hd4_14893 : pointRatioDen (rsaPoint4 14893) = 7446 := by omega
  have hlen2 : (Nat.digits 10 2).length = 1 := by decide
  have hlen140 : (Nat.digits 10 140).length = 3 := by decide
  have hlen7446 : (Nat.digits 10 7446).length = 4 := by
    have hle : (Nat.digits 10 7446).length ≤ 4 :=
      (Nat.digits_length_le_iff (by norm_num) 7446).mpr (by norm_num)
    have hgt : 3 < (Nat.digits 10 7446).length :=
      (Nat.lt_digits_length_iff (by norm_num) 7446).mpr (by norm_num)
    omega
  rw [hd15, hd14893, hd4_14893, hlen2, hlen140, hlen7446]
  exact ⟨rfl, Int.floor_eq_iff.mpr (by norm_num), h14893, rfl, rfl,
    Int.floor_eq_iff.mpr (by norm_num), rfl⟩

/-- Counterexample on the Table 1 RSA modulus $n = 35 = 5 \cdot 7$: $\alpha_{j4} = 17$ has $k = 2$
base-$10$ digits while $\alpha_{j3} = 3$ has $1 \ne \lfloor 2 / 2 \rfloor + 1 = 2$ base-$10$
digits. -/
theorem digits_length_pointRatioDen_rsaPoint3_35_ne :
    IsRSAModulus 35 5 7 ∧
      pointRatioDen (rsaPoint3 5 7) = 3 ∧
      pointRatioDen (rsaPoint4 35) = 17 ∧
      (Nat.digits 10 (pointRatioDen (rsaPoint3 5 7))).length = 1 ∧
      (Nat.digits 10 (pointRatioDen (rsaPoint4 35))).length = 2 ∧
      (Nat.digits 10 (pointRatioDen (rsaPoint3 5 7))).length ≠
        (Nat.digits 10 (pointRatioDen (rsaPoint4 35))).length / 2 + 1 := by
  have h35 : IsRSAModulus 35 5 7 := by
    rw [isRSAModulus_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨_, hd3_raw, _, _, _⟩ := h35.pointRatio_rsaPoint3_num_den
  obtain ⟨_, hd4_raw, _, _, _⟩ := h35.pointRatio_rsaPoint4_num_den
  have hd3 : pointRatioDen (rsaPoint3 5 7) = 3 := by omega
  have hd4 : pointRatioDen (rsaPoint4 35) = 17 := by omega
  rw [hd3, hd4]
  exact ⟨h35, rfl, rfl, by decide, by decide, by decide⟩

end Papers.arxiv_2304_03957

end
