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

public import Papers.arxiv_2304_03957.HyperbolaAlgebra

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Systems, Ratio Monotonicity, and Reduced-Fraction Identities

This module completes the algebraic theory of $\mathcal{B}_n(x, y)|_{x \ge 4n}$ for an RSA modulus
$n = pq$, building on `Papers.arxiv_2304_03957.HyperbolaAlgebra`:

* Polynomial coordinate expansions of $P_0, P_1, P_2, P_3, P_4$ in terms of $(\alpha_2, \alpha_3,
  \alpha_4)$, together with genuine-carrier counterexamples for the sign/transposition
  discrepancies in the unedited formulas of $P_1$ and $P_2$.
* Rational chord addition $P_2 + P_3 = P_4$ on $y^2 = x^2 - 4nx$, the coupled polynomial system in
  $(\alpha_2, \alpha_3)$ (with $+ 4\alpha_2^3$ restored in the abscissa equation alongside a
  universal discrepancy theorem), and the exact symmetric polynomial system in
  $(P, S) = (\alpha_2\alpha_3, \alpha_2 + \alpha_3)$ over both $\mathbb{Z}$ and $\mathbb{Q}$.
* Strict monotonicity of $\alpha_i$ and $\alpha_i / (\alpha_i + 1)$ on $\{0, 2, 3, 4\}$, strict
  antitonicity of $x_{P_i} / y_{P_i}$ on $\{2, 3, 4\}$, the exact condition $q < p^2$ for
  $x_{P_2} / y_{P_2} < x_{P_1} / y_{P_1}$, and the rational divisor parametrization
  $P(\alpha(\tau)) \in \{P_0, P_2, P_3, P_4\}$ for $\tau \in \mathrm{Div}(n)$.
* Unconditional proofs of the reduced-fraction formulas for $x_{P_k} / y_{P_k}$ ($k \in \{1, 2, 3,
  4\}$), establishing $\alpha_{i1} + \alpha_{j1} = \alpha_{i3} + \alpha_{j3} = q$ and
  $\alpha_{ik} + \alpha_{jk} \in \{p, q, n\}$ for every ordered RSA modulus $n = pq$, plus
  concrete numerical benchmarks for $n = 15$ and $n = 14893$.

## Main declarations

* `Papers.arxiv_2304_03957.rsaPoint0_eq_alpha_poly`,
  `Papers.arxiv_2304_03957.rsaPoint1_eq_alpha_poly`,
  `Papers.arxiv_2304_03957.rsaPoint2_eq_alpha_poly`,
  `Papers.arxiv_2304_03957.rsaPoint3_eq_alpha_poly`,
  `Papers.arxiv_2304_03957.rsaPoint4_eq_alpha_poly`: polynomial expansions of $P_0, \dots, P_4$.
* `Papers.arxiv_2304_03957.hyperbolaGroupAdd_rsaPoint2_rsaPoint3`,
  `Papers.arxiv_2304_03957.rsaAlpha_system_a`,
  `Papers.arxiv_2304_03957.rsaAlpha_system_b_repaired`,
  `Papers.arxiv_2304_03957.rsaAlpha_system_c`,
  `Papers.arxiv_2304_03957.rsaSym_system_int`,
  `Papers.arxiv_2304_03957.rsaSym_system_rat`: hyperbola group law $P_2 + P_3 = P_4$ and
  polynomial systems in $(\alpha_2, \alpha_3)$ and $(P, S)$.
* `Papers.arxiv_2304_03957.rsaAlphaSeq_div_succ_strictMonoOn`,
  `Papers.arxiv_2304_03957.pointRatio_rsaPointSeq_strictAntiOn`,
  `Papers.arxiv_2304_03957.pointRatio_rsaPoint2_lt_rsaPoint1_iff`,
  `Papers.arxiv_2304_03957.hyperbolaParamPoint_of_mem_divisors`: slope/ratio monotonicity and
  divisor parametrization.
* `Papers.arxiv_2304_03957.pointRatioNum_Den_rsaPoint1`..`pointRatioNum_Den_rsaPoint4`,
  `Papers.arxiv_2304_03957.pointRatioNum_add_pointRatioDen_rsaPoint1_eq_rsaPoint3`,
  `Papers.arxiv_2304_03957.pointRatioNum_add_pointRatioDen_mem_factors`,
  `Papers.arxiv_2304_03957.coprime_ratio_sum_of_rsaPoints`: unconditional proof of Conjecture 1.4.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, Section 1 (lines 180–214 and 253–370) of `arXiv:2304.03957v1`:
  Theorem 1.3 items (5)–(9) (lines 180–212 and 253–308), Conjecture 1.4 (lines 311–314, proved
  unconditionally here), Example 1.5 and Table 1 (lines 315–357), and coordinate-ratio ordering
  and asymptotic discussion (lines 369–370).

## Formalization Notes

* Statement discrepancies in `Attack_Hyperbola_RSA.tex` (`arXiv:2304.03957v1`), documented in
  `README.md#formalization-notes`:
  1. In Theorem 1.3(5) (lines 182–184 and 258), the ordinate $4\alpha_2^2 - 4\alpha_3^2 +
     4\alpha_2 - 4\alpha_3$ displayed for $P_1$ is the negative of $q^2 - p^2 > 0$ (lying outside
     $\mathcal{B}_n|_{x \ge 4n}$ for $p < q$, and negating the ratio $(\alpha_3 + \alpha_2 + 1) /
     (\alpha_3 - \alpha_2)$ of Theorem 1.3(2) for all distinct odd primes $p \ne q$), and the
     polynomials displayed for $P_2$ and $P_3$ are transposed relative to $\langle X_{\alpha_2},
     P_2 \rangle = 0$ and $\langle X_{\alpha_3}, P_3 \rangle = 0$. See
     `rsaPoint1_verbatim_snd_lt_zero_and_not_mem`, `pointRatio_rsaPoint1_verbatim_ne_alpha`, and
     `rsaPoint2_verbatim_dotProd_ne_zero`.
  2. In Theorem 1.3(6)(b) (lines 193 and 281), the expanded $(\alpha_2, \alpha_3)$ polynomial
     omits $+ 4\alpha_2^3$ inside the outer factor of $4$, undershooting $n(n + 1)^2$ by
     $16\alpha_2^3 > 0$ ($3824 \ne 3840$ at $n = 15 = 3 \times 5$), whereas the symmetric $(P, S)$
     equation on lines 203 and 290 retains $4S^3$ and holds verbatim. See
     `rsaAlpha_system_b_repaired` and `rsaAlpha_system_b_verbatim_lt`.
-/

public section

namespace Papers.arxiv_2304_03957

/-! ### Polynomial coordinate expansions and source discrepancy counterexamples -/

/-- Polynomial expansion $P_0 = (16\alpha_2\alpha_3 + 8\alpha_2 + 8\alpha_3 + 4, 0)$ for an RSA
modulus $n = pq$. -/
theorem rsaPoint0_eq_alpha_poly {n p q : ℕ} (h : IsRSAModulus n p q) :
    rsaPoint0 n =
      (16 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 +
          8 * rsaAlphaSeq n p q 2 + 8 * rsaAlphaSeq n p q 3 + 4,
        0) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  have hn_z : (n : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast h.2.2.2.2
  refine Prod.ext ?_ ?_
  · rw [rsaPoint0_fst, hn_z, hp_eq, hq_eq]; ring
  · simp

/-- Polynomial expansion $P_1 = (4\alpha_2^2 + 8\alpha_2\alpha_3 + 4\alpha_3^2 + 8\alpha_2 +
8\alpha_3 + 4,\, 4\alpha_3^2 - 4\alpha_2^2 + 4\alpha_3 - 4\alpha_2)$ for an RSA modulus
$n = pq$. -/
theorem rsaPoint1_eq_alpha_poly {n p q : ℕ} (h : IsRSAModulus n p q) :
    rsaPoint1 p q =
      (4 * rsaAlphaSeq n p q 2 ^ 2 + 8 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 +
          4 * rsaAlphaSeq n p q 3 ^ 2 + 8 * rsaAlphaSeq n p q 2 + 8 * rsaAlphaSeq n p q 3 + 4,
        4 * rsaAlphaSeq n p q 3 ^ 2 - 4 * rsaAlphaSeq n p q 2 ^ 2 +
          4 * rsaAlphaSeq n p q 3 - 4 * rsaAlphaSeq n p q 2) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  refine Prod.ext ?_ ?_
  · rw [rsaPoint1_fst, hp_eq, hq_eq]; ring
  · rw [rsaPoint1_snd, hp_eq, hq_eq]; ring

/-- Polynomial expansion $P_2 = (8\alpha_2^2\alpha_3 + 4\alpha_2^2 + 16\alpha_2\alpha_3 +
8\alpha_2 + 8\alpha_3 + 4,\, 8\alpha_2^2\alpha_3 + 4\alpha_2^2 + 8\alpha_2\alpha_3 + 4\alpha_2)$
for an RSA modulus $n = pq$. -/
theorem rsaPoint2_eq_alpha_poly {n p q : ℕ} (h : IsRSAModulus n p q) :
    rsaPoint2 p q =
      (8 * rsaAlphaSeq n p q 2 ^ 2 * rsaAlphaSeq n p q 3 + 4 * rsaAlphaSeq n p q 2 ^ 2 +
          16 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 + 8 * rsaAlphaSeq n p q 2 +
          8 * rsaAlphaSeq n p q 3 + 4,
        8 * rsaAlphaSeq n p q 2 ^ 2 * rsaAlphaSeq n p q 3 + 4 * rsaAlphaSeq n p q 2 ^ 2 +
          8 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 + 4 * rsaAlphaSeq n p q 2) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  refine Prod.ext ?_ ?_
  · rw [rsaPoint2_fst, hp_eq, hq_eq]; ring
  · rw [rsaPoint2_snd, hp_eq, hq_eq]; ring

/-- Polynomial expansion $P_3 = (8\alpha_2\alpha_3^2 + 16\alpha_2\alpha_3 + 4\alpha_3^2 +
8\alpha_2 + 8\alpha_3 + 4,\, 8\alpha_2\alpha_3^2 + 8\alpha_2\alpha_3 + 4\alpha_3^2 + 4\alpha_3)$
for an RSA modulus $n = pq$. -/
theorem rsaPoint3_eq_alpha_poly {n p q : ℕ} (h : IsRSAModulus n p q) :
    rsaPoint3 p q =
      (8 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 ^ 2 +
          16 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 + 4 * rsaAlphaSeq n p q 3 ^ 2 +
          8 * rsaAlphaSeq n p q 2 + 8 * rsaAlphaSeq n p q 3 + 4,
        8 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 ^ 2 +
          8 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 + 4 * rsaAlphaSeq n p q 3 ^ 2 +
          4 * rsaAlphaSeq n p q 3) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  refine Prod.ext ?_ ?_
  · rw [rsaPoint3_fst, hp_eq, hq_eq]; ring
  · rw [rsaPoint3_snd, hp_eq, hq_eq]; ring

/-- Polynomial expansion $P_4 = (4\alpha_4^2 + 8\alpha_4 + 4,\, 4\alpha_4^2 + 4\alpha_4)$ for an
RSA modulus $n = pq$. -/
theorem rsaPoint4_eq_alpha_poly {n p q : ℕ} (h : IsRSAModulus n p q) :
    rsaPoint4 n = (4 * rsaAlphaSeq n p q 4 ^ 2 + 8 * rsaAlphaSeq n p q 4 + 4,
      4 * rsaAlphaSeq n p q 4 ^ 2 + 4 * rsaAlphaSeq n p q 4) := by
  obtain ⟨_, _, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  refine Prod.ext ?_ ?_
  · rw [rsaPoint4_fst, hn_eq]; ring
  · rw [rsaPoint4_snd, hn_eq]; ring

/-- Counterexample to the reversed-sign ordinate $4\alpha_2^2 - 4\alpha_3^2 + 4\alpha_2 -
4\alpha_3$: for every ordered RSA modulus $n = pq$ ($p < q$), that ordinate is strictly negative,
so the resulting pair lies outside $\mathcal{B}_n(x, y)|_{x \ge 4n}$ (evaluating to $(64, -16)$ at
$n = 15, p = 3, q = 5$). -/
theorem rsaPoint1_verbatim_snd_lt_zero_and_not_mem {n p q : ℕ} (h : IsRSAModulus n p q) :
    let α₂ := rsaAlphaSeq n p q 2
    let α₃ := rsaAlphaSeq n p q 3
    let P₁' : ℤ × ℤ :=
      (4 * α₂ ^ 2 + 8 * α₂ * α₃ + 4 * α₃ ^ 2 + 8 * α₂ + 8 * α₃ + 4,
        4 * α₂ ^ 2 - 4 * α₃ ^ 2 + 4 * α₂ - 4 * α₃)
    P₁'.2 < 0 ∧ P₁' ∉ hyperbolaUpperSet (n : ℤ) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, _⟩
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
  have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hα_lt : rsaAlphaSeq n p q 2 < rsaAlphaSeq n p q 3 := by omega
  have hα_pos : 0 < rsaAlphaSeq n p q 2 := by omega
  have hy_neg :
      4 * rsaAlphaSeq n p q 2 ^ 2 - 4 * rsaAlphaSeq n p q 3 ^ 2 +
          4 * rsaAlphaSeq n p q 2 - 4 * rsaAlphaSeq n p q 3 < 0 := by
    nlinarith
  refine ⟨hy_neg, fun hmem ↦ ?_⟩
  rw [mem_hyperbolaUpperSet_iff] at hmem
  linarith [hmem.2.1]

/-- Counterexample independent of factor ordering: for any distinct odd primes $p \ne q$
(`IsUnorderedRSAModulus n p q`), the pair with ordinate $4\alpha_2^2 - 4\alpha_3^2 + 4\alpha_2 -
4\alpha_3$ has coordinate ratio strictly unequal to $(\alpha_3 + \alpha_2 + 1) / (\alpha_3 -
\alpha_2)$. -/
theorem pointRatio_rsaPoint1_verbatim_ne_alpha {n p q : ℕ} (h : IsUnorderedRSAModulus n p q) :
    let α₂ := rsaAlphaSeq n p q 2
    let α₃ := rsaAlphaSeq n p q 3
    pointRatio
        (4 * α₂ ^ 2 + 8 * α₂ * α₃ + 4 * α₃ ^ 2 + 8 * α₂ + 8 * α₃ + 4,
          4 * α₂ ^ 2 - 4 * α₃ ^ 2 + 4 * α₂ - 4 * α₃) ≠
      ((α₃ : ℚ) + (α₂ : ℚ) + 1) / ((α₃ : ℚ) - (α₂ : ℚ)) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h
  rw [isUnorderedRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hq2, hpq_ne, _⟩
  dsimp only
  set α₂ := rsaAlphaSeq n p q 2
  set α₃ := rsaAlphaSeq n p q 3
  have hα2_pos : (0 : ℤ) < α₂ := by
    have : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    omega
  have hα3_pos : (0 : ℤ) < α₃ := by
    have : (2 : ℤ) < (q : ℤ) := by exact_mod_cast hq2
    omega
  have hα_ne : α₂ ≠ α₃ := by
    intro heq
    have hpq_z : (p : ℤ) = (q : ℤ) := by linarith
    exact hpq_ne (Int.ofNat.inj hpq_z)
  have hsub_ne : (α₃ : ℚ) - (α₂ : ℚ) ≠ 0 := by
    intro h0
    have : (α₃ : ℚ) = (α₂ : ℚ) := sub_eq_zero.mp h0
    exact hα_ne (Int.cast_injective this.symm)
  have hsum_pos : (0 : ℚ) < (α₃ : ℚ) + (α₂ : ℚ) + 1 := by
    have : (0 : ℚ) < (α₂ : ℚ) := by exact_mod_cast hα2_pos
    have : (0 : ℚ) < (α₃ : ℚ) := by exact_mod_cast hα3_pos
    linarith
  have hy_fact :
      4 * α₂ ^ 2 - 4 * α₃ ^ 2 + 4 * α₂ - 4 * α₃ = 4 * (α₂ - α₃) * (α₃ + α₂ + 1) := by ring
  have hy_ne : ((4 * α₂ ^ 2 - 4 * α₃ ^ 2 + 4 * α₂ - 4 * α₃ : ℤ) : ℚ) ≠ 0 := by
    rw [hy_fact]
    push_cast
    have hdiff_ne' : (α₂ : ℚ) - (α₃ : ℚ) ≠ 0 := fun h0 ↦ hsub_ne (by linarith)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hdiff_ne') hsum_pos.ne'
  rw [pointRatio_apply]
  intro heq
  have hcross := (div_eq_div_iff hy_ne hsub_ne).mp heq
  push_cast at hcross
  have hzero : 8 * ((α₃ : ℚ) - (α₂ : ℚ)) * ((α₃ : ℚ) + (α₂ : ℚ) + 1) ^ 2 = 0 := by linarith
  have hmul_ne : 8 * ((α₃ : ℚ) - (α₂ : ℚ)) * ((α₃ : ℚ) + (α₂ : ℚ) + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsub_ne) (pow_ne_zero 2 hsum_pos.ne')
  exact hmul_ne hzero

/-- Counterexample to the transposed $P_2$ polynomial $(8\alpha_2\alpha_3^2 + 16\alpha_2\alpha_3 +
4\alpha_3^2 + 8\alpha_2 + 8\alpha_3 + 4,\, 8\alpha_2\alpha_3^2 + 8\alpha_2\alpha_3 + 4\alpha_3^2 +
4\alpha_3)$: for every ordered RSA modulus $n = pq$, its inner product with $X_{\alpha_2}$ is
strictly positive, and equals $36 \ne 0$ at $n = 15, p = 3, q = 5$. -/
theorem rsaPoint2_verbatim_dotProd_ne_zero :
    (∀ {n p q : ℕ}, IsRSAModulus n p q →
      let α₂ := rsaAlphaSeq n p q 2
      let α₃ := rsaAlphaSeq n p q 3
      0 < dotProd (orthogVec α₂)
        (8 * α₂ * α₃ ^ 2 + 16 * α₂ * α₃ + 4 * α₃ ^ 2 + 8 * α₂ + 8 * α₃ + 4,
          8 * α₂ * α₃ ^ 2 + 8 * α₂ * α₃ + 4 * α₃ ^ 2 + 4 * α₃)) ∧
    dotProd (orthogVec (rsaAlphaSeq 15 3 5 2))
      (8 * rsaAlphaSeq 15 3 5 2 * rsaAlphaSeq 15 3 5 3 ^ 2 +
          16 * rsaAlphaSeq 15 3 5 2 * rsaAlphaSeq 15 3 5 3 +
          4 * rsaAlphaSeq 15 3 5 3 ^ 2 + 8 * rsaAlphaSeq 15 3 5 2 +
          8 * rsaAlphaSeq 15 3 5 3 + 4,
        8 * rsaAlphaSeq 15 3 5 2 * rsaAlphaSeq 15 3 5 3 ^ 2 +
          8 * rsaAlphaSeq 15 3 5 2 * rsaAlphaSeq 15 3 5 3 +
          4 * rsaAlphaSeq 15 3 5 3 ^ 2 + 4 * rsaAlphaSeq 15 3 5 3) = 36 := by
  refine ⟨fun {n p q} h ↦ ?_, by simp⟩
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, _⟩
  dsimp only
  set α₂ := rsaAlphaSeq n p q 2
  set α₃ := rsaAlphaSeq n p q 3
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
  have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hα2_pos : 0 < α₂ := by omega
  have hα_lt : α₂ < α₃ := by omega
  simp only [dotProd_apply, orthogVec_fst, orthogVec_snd]
  have hfact :
      -α₂ * (8 * α₂ * α₃ ^ 2 + 16 * α₂ * α₃ + 4 * α₃ ^ 2 + 8 * α₂ + 8 * α₃ + 4) +
          (α₂ + 1) * (8 * α₂ * α₃ ^ 2 + 8 * α₂ * α₃ + 4 * α₃ ^ 2 + 4 * α₃) =
        4 * (2 * α₂ + 1) * (α₃ + 1) * (α₃ - α₂) := by ring
  rw [hfact]
  have h1 : 0 < 2 * α₂ + 1 := by omega
  have h2 : 0 < α₃ + 1 := by omega
  have h3 : 0 < α₃ - α₂ := by omega
  positivity

/-! ### Hyperbola group addition $P_2 + P_3 = P_4$ and coupled polynomial systems -/

/-- Under the rational hyperbola addition law on $y^2 = x^2 - 4nx$, the sum of $P_2$ and $P_3$
equals $P_4$ for every RSA modulus $n = pq$. -/
theorem hyperbolaGroupAdd_rsaPoint2_rsaPoint3 {n p q : ℕ} (h : IsRSAModulus n p q) :
    hyperbolaGroupAdd (n : ℤ) (rsaPoint2 p q) (rsaPoint3 p q) =
      (((rsaPoint4 n).1 : ℚ), ((rsaPoint4 n).2 : ℚ)) := by
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_eq⟩
  have hn_pos : 0 < n := by nlinarith
  have hn_ne : (n : ℚ) ≠ 0 := by positivity
  have hn_q : (n : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hn_eq
  rw [hyperbolaGroupAdd_def]
  simp only [rsaPoint2_fst, rsaPoint2_snd, rsaPoint3_fst, rsaPoint3_snd, rsaPoint4_fst,
    rsaPoint4_snd]
  refine Prod.ext ?_ ?_
  · dsimp
    push_cast
    field_simp [hn_ne]
    rw [hn_q]
    ring
  · dsimp
    push_cast
    field_simp [hn_ne]
    rw [hn_q]
    ring

/-- Bilinear factorization equation $4\alpha_2\alpha_3 + 2(\alpha_2 + \alpha_3) + 1 = n$ for an
RSA modulus $n = pq$. -/
theorem rsaAlpha_system_a {n p q : ℕ} (h : IsRSAModulus n p q) :
    4 * rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3 +
      2 * (rsaAlphaSeq n p q 2 + rsaAlphaSeq n p q 3) + 1 = (n : ℤ) := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  have hn_z : (n : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast h.2.2.2.2
  rw [hn_z, hp_eq, hq_eq]
  ring

/-- Repaired degree-six abscissa equation for $x_{P_2 + P_3} = x_{P_4} = (n + 1)^2$ in terms of
$(\alpha_2, \alpha_3)$, restoring the symmetric cubic term $+ 4\alpha_2^3$ inside the outer factor
of $4$. -/
theorem rsaAlpha_system_b_repaired {n p q : ℕ} (h : IsRSAModulus n p q) :
    let α₂ := rsaAlphaSeq n p q 2
    let α₃ := rsaAlphaSeq n p q 3
    let nz : ℤ := n
    4 * (16 * α₂ ^ 3 * α₃ ^ 3 + 32 * α₂ ^ 3 * α₃ ^ 2 + 32 * α₂ ^ 2 * α₃ ^ 3 +
          20 * α₂ ^ 3 * α₃ + 68 * α₂ ^ 2 * α₃ ^ 2 + 20 * α₂ * α₃ ^ 3 -
          2 * α₂ ^ 2 * α₃ * nz - 2 * α₂ * α₃ ^ 2 * nz + 46 * α₂ ^ 2 * α₃ +
          46 * α₂ * α₃ ^ 2 + 4 * α₂ ^ 3 + 4 * α₃ ^ 3 - α₂ ^ 2 * nz -
          8 * α₂ * α₃ * nz - α₃ ^ 2 * nz + 10 * α₂ ^ 2 + 34 * α₂ * α₃ +
          10 * α₃ ^ 2 - 4 * α₂ * nz - 4 * α₃ * nz + nz ^ 2 + 8 * α₂ +
          8 * α₃ - 2 * nz + 2) = nz * (nz + 1) ^ 2 := by
  have hn_sys := rsaAlpha_system_a h
  dsimp only
  rw [← hn_sys]
  ring

/-- Counterexample to the $(\alpha_2, \alpha_3)$ abscissa equation when $+ 4\alpha_2^3$ is
omitted: for every RSA modulus $n = pq$, the unedited polynomial falls strictly short of
$n(n + 1)^2$ by $16\alpha_2^3 > 0$, evaluating to $3824 \ne 3840$ at $n = 15, p = 3, q = 5$. -/
theorem rsaAlpha_system_b_verbatim_lt {n p q : ℕ} (h : IsRSAModulus n p q) :
    let α₂ := rsaAlphaSeq n p q 2
    let α₃ := rsaAlphaSeq n p q 3
    let nz : ℤ := n
    let lhs :=
      4 * (16 * α₂ ^ 3 * α₃ ^ 3 + 32 * α₂ ^ 3 * α₃ ^ 2 + 32 * α₂ ^ 2 * α₃ ^ 3 +
            20 * α₂ ^ 3 * α₃ + 68 * α₂ ^ 2 * α₃ ^ 2 + 20 * α₂ * α₃ ^ 3 -
            2 * α₂ ^ 2 * α₃ * nz - 2 * α₂ * α₃ ^ 2 * nz + 46 * α₂ ^ 2 * α₃ +
            46 * α₂ * α₃ ^ 2 + 4 * α₃ ^ 3 - α₂ ^ 2 * nz - 8 * α₂ * α₃ * nz -
            α₃ ^ 2 * nz + 10 * α₂ ^ 2 + 34 * α₂ * α₃ + 10 * α₃ ^ 2 -
            4 * α₂ * nz - 4 * α₃ * nz + nz ^ 2 + 8 * α₂ + 8 * α₃ - 2 * nz + 2)
    nz * (nz + 1) ^ 2 - lhs = 16 * α₂ ^ 3 ∧ lhs < nz * (nz + 1) ^ 2 := by
  have hrep := rsaAlpha_system_b_repaired h
  obtain ⟨hp_eq, _, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast h.2.2.1
  have hα2_pos : 0 < rsaAlphaSeq n p q 2 := by omega
  have hpos : 0 < 16 * rsaAlphaSeq n p q 2 ^ 3 := by positivity
  dsimp only at hrep ⊢
  exact ⟨by linarith [hrep], by linarith [hrep, hpos]⟩

/-- Explicit evaluation at $n = 15 = 3 \times 5$ confirming that the unedited abscissa polynomial
equals $3824$ whereas $15 \times (15 + 1)^2 = 3840$. -/
theorem rsaAlpha_system_b_verbatim_fifteen :
    let α₂ := rsaAlphaSeq 15 3 5 2
    let α₃ := rsaAlphaSeq 15 3 5 3
    let nz : ℤ := 15
    4 * (16 * α₂ ^ 3 * α₃ ^ 3 + 32 * α₂ ^ 3 * α₃ ^ 2 + 32 * α₂ ^ 2 * α₃ ^ 3 +
          20 * α₂ ^ 3 * α₃ + 68 * α₂ ^ 2 * α₃ ^ 2 + 20 * α₂ * α₃ ^ 3 -
          2 * α₂ ^ 2 * α₃ * nz - 2 * α₂ * α₃ ^ 2 * nz + 46 * α₂ ^ 2 * α₃ +
          46 * α₂ * α₃ ^ 2 + 4 * α₃ ^ 3 - α₂ ^ 2 * nz - 8 * α₂ * α₃ * nz -
          α₃ ^ 2 * nz + 10 * α₂ ^ 2 + 34 * α₂ * α₃ + 10 * α₃ ^ 2 -
          4 * α₂ * nz - 4 * α₃ * nz + nz ^ 2 + 8 * α₂ + 8 * α₃ - 2 * nz + 2) = 3824 ∧
      (15 : ℤ) * ((15 : ℤ) + 1) ^ 2 = 3840 := by
  simp

/-- Ordinate group-law polynomial identity $y_{P_2 + P_3} = y_{P_4} = n^2 - 1$ in terms of
$(\alpha_2, \alpha_3)$ for an RSA modulus $n = pq$. -/
theorem rsaAlpha_system_c {n p q : ℕ} (h : IsRSAModulus n p q) :
    let α₂ := rsaAlphaSeq n p q 2
    let α₃ := rsaAlphaSeq n p q 3
    let nz : ℤ := n
    4 * (8 * α₂ ^ 2 * α₃ ^ 2 + 12 * α₂ ^ 2 * α₃ + 12 * α₂ * α₃ ^ 2 + 4 * α₂ ^ 2 +
          18 * α₂ * α₃ + 4 * α₃ ^ 2 - α₂ * nz - α₃ * nz + 6 * α₂ + 6 * α₃ - nz + 2) *
        (2 * α₂ * α₃ + α₂ + α₃) = nz * (nz ^ 2 - 1) := by
  have hn_sys := rsaAlpha_system_a h
  dsimp only
  rw [← hn_sys]
  ring

/-- Symmetric polynomial system over $\mathbb{Z}$ satisfied by $P = \alpha_2\alpha_3$ and
$S = \alpha_2 + \alpha_3$ for an RSA modulus $n = pq$. -/
theorem rsaSym_system_int {n p q : ℕ} (h : IsRSAModulus n p q) :
    let P := rsaAlphaSeq n p q 2 * rsaAlphaSeq n p q 3
    let S := rsaAlphaSeq n p q 2 + rsaAlphaSeq n p q 3
    let nz : ℤ := n
    4 * P + 2 * S + 1 = nz ∧
      4 * (16 * P ^ 3 + 4 * S ^ 3 + (32 * S + 28) * P ^ 2 +
            (20 * P + 10 - nz) * S ^ 2 + (34 - 2 * nz) * P * S +
            (14 - 6 * nz) * P + (8 - 4 * nz) * S) =
        nz * (nz + 1) ^ 2 - 4 * nz ^ 2 + 8 * nz - 8 ∧
      4 * (8 * P ^ 2 + 4 * S ^ 2 + 12 * P * S + 10 * P +
            (6 - nz) * S - nz + 2) * (2 * P + S) =
        nz * (nz ^ 2 - 1) := by
  have hn_sys := rsaAlpha_system_a h
  dsimp only
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← hn_sys]; ring
  · rw [← hn_sys]; ring

/-- Symmetric polynomial system over $\mathbb{Q}$ satisfied by $P = \alpha_2\alpha_3$ and
$S = \alpha_2 + \alpha_3$ for an RSA modulus $n = pq$. -/
theorem rsaSym_system_rat {n p q : ℕ} (h : IsRSAModulus n p q) :
    let P : ℚ := (rsaAlphaSeq n p q 2 : ℚ) * (rsaAlphaSeq n p q 3 : ℚ)
    let S : ℚ := (rsaAlphaSeq n p q 2 : ℚ) + (rsaAlphaSeq n p q 3 : ℚ)
    let nq : ℚ := n
    4 * P + 2 * S + 1 = nq ∧
      16 * P ^ 3 + 4 * S ^ 3 + (32 * S + 28) * P ^ 2 +
          (20 * P + 10 - nq) * S ^ 2 + (34 - 2 * nq) * P * S +
          (14 - 6 * nq) * P + (8 - 4 * nq) * S =
        nq * (nq + 1) ^ 2 / 4 - nq ^ 2 + 2 * nq - 2 ∧
      (8 * P ^ 2 + 4 * S ^ 2 + 12 * P * S + 10 * P +
          (6 - nq) * S - nq + 2) * (2 * P + S) =
        nq * (nq ^ 2 - 1) / 4 := by
  have hn_sys : 4 * (rsaAlphaSeq n p q 2 : ℚ) * (rsaAlphaSeq n p q 3 : ℚ) +
      2 * ((rsaAlphaSeq n p q 2 : ℚ) + (rsaAlphaSeq n p q 3 : ℚ)) + 1 = (n : ℚ) := by
    exact_mod_cast rsaAlpha_system_a h
  dsimp only
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← hn_sys]; ring
  · rw [← hn_sys]; ring

/-! ### Slope monotonicity, ratio ordering, and divisor parametrization -/

/-- Strict monotonicity of the parameter sequence $\alpha_0 < \alpha_2 < \alpha_3 < \alpha_4$ on
$\{0, 2, 3, 4\}$ for an ordered RSA modulus $n = pq$. -/
theorem rsaAlphaSeq_strictMonoOn {n p q i j : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({0, 2, 3, 4} : Finset ℕ)) (hj : j ∈ ({0, 2, 3, 4} : Finset ℕ)) (hij : i < j) :
    rsaAlphaSeq n p q i < rsaAlphaSeq n p q j := by
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  have h0 : rsaAlphaSeq n p q 0 = 0 := rsaAlphaSeq_zero n p q
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_mul⟩
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
  have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hqn_z : (q : ℤ) < (n : ℤ) := by
    have : q < n := by rw [hn_mul]; nlinarith
    exact_mod_cast this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> omega

/-- Strict monotonicity of $\alpha_i / (\alpha_i + 1)$ for $i < j$ in $\{0, 2, 3, 4\}$ when
$n = pq$ is an ordered RSA modulus. -/
theorem rsaAlphaSeq_div_succ_strictMonoOn {n p q i j : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({0, 2, 3, 4} : Finset ℕ)) (hj : j ∈ ({0, 2, 3, 4} : Finset ℕ)) (hij : i < j) :
    (rsaAlphaSeq n p q i : ℚ) / ((rsaAlphaSeq n p q i : ℚ) + 1) <
      (rsaAlphaSeq n p q j : ℚ) / ((rsaAlphaSeq n p q j : ℚ) + 1) := by
  have hlt : rsaAlphaSeq n p q i < rsaAlphaSeq n p q j := rsaAlphaSeq_strictMonoOn h hi hj hij
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  have h0 : rsaAlphaSeq n p q 0 = 0 := rsaAlphaSeq_zero n p q
  have h1 := h
  rw [isRSAModulus_iff] at h1
  rcases h1 with ⟨_, _, hp2, hpq, hn_mul⟩
  have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
  have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hn_z : (0 : ℤ) < (n : ℤ) := by
    have : 0 < n := by rw [hn_mul]; nlinarith
    exact_mod_cast this
  have hnonneg : 0 ≤ rsaAlphaSeq n p q i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  have hi_q : (0 : ℚ) ≤ (rsaAlphaSeq n p q i : ℚ) := by exact_mod_cast hnonneg
  have hlt_q : (rsaAlphaSeq n p q i : ℚ) < (rsaAlphaSeq n p q j : ℚ) := by exact_mod_cast hlt
  have hden_i : (0 : ℚ) < (rsaAlphaSeq n p q i : ℚ) + 1 := by linarith
  have hden_j : (0 : ℚ) < (rsaAlphaSeq n p q j : ℚ) + 1 := by linarith
  rw [div_lt_div_iff₀ hden_i hden_j]
  nlinarith

/-- For each $i \in \{2, 3, 4\}$, the coordinate ratio $x_{P_i} / y_{P_i}$ equals
$(\alpha_i + 1) / \alpha_i$, so $x_{P_i} / y_{P_i} - 1 = 1 / \alpha_i$. -/
theorem pointRatio_rsaPointSeq_sub_one {n p q i : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({2, 3, 4} : Finset ℕ)) :
    pointRatio (rsaPointSeq n p q i) - 1 = 1 / (rsaAlphaSeq n p q i : ℚ) := by
  have hi0 : i ∈ ({0, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  have hsnd := rsaPointSeq_snd_eq_fst_mul_alpha h hi0
  have hα_pos : 0 < rsaAlphaSeq n p q i := by
    have h0_mem : (0 : ℕ) ∈ ({0, 2, 3, 4} : Finset ℕ) := by simp
    have hi_pos : 0 < i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    simpa using rsaAlphaSeq_strictMonoOn h h0_mem hi0 hi_pos
  have hα_q_pos : (0 : ℚ) < (rsaAlphaSeq n p q i : ℚ) := by exact_mod_cast hα_pos
  have hx_pos : (0 : ℤ) < (rsaPointSeq n p q i).1 := by
    rw [isRSAModulus_iff] at h
    rcases h with ⟨_, _, hp2, hpq, hn_mul⟩
    have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    have hq_z : (2 : ℤ) < (q : ℤ) := by exact_mod_cast lt_trans hp2 hpq
    have hn_z : (0 : ℤ) < (n : ℤ) := by
      have : 0 < n := by rw [hn_mul]; nlinarith
      exact_mod_cast this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp only [rsaPointSeq_two, rsaPointSeq_three, rsaPointSeq_four, rsaPoint2_fst,
        rsaPoint3_fst, rsaPoint4_fst] <;>
      positivity
  have hx_ne : ((rsaPointSeq n p q i).1 : ℚ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  have hden_ne : (rsaAlphaSeq n p q i : ℚ) + 1 ≠ 0 := by linarith
  rw [pointRatio_apply, hsnd]
  field_simp [hx_ne, hα_q_pos.ne', hden_ne]
  ring

/-- Strict antitonicity $x_{P_4} / y_{P_4} < x_{P_3} / y_{P_3} < x_{P_2} / y_{P_2}$ of the
coordinate ratios on $\{2, 3, 4\}$ for an ordered RSA modulus $n = pq$. -/
theorem pointRatio_rsaPointSeq_strictAntiOn {n p q i j : ℕ} (h : IsRSAModulus n p q)
    (hi : i ∈ ({2, 3, 4} : Finset ℕ)) (hj : j ∈ ({2, 3, 4} : Finset ℕ)) (hij : i < j) :
    pointRatio (rsaPointSeq n p q j) < pointRatio (rsaPointSeq n p q i) := by
  have hsub_i := pointRatio_rsaPointSeq_sub_one h hi
  have hsub_j := pointRatio_rsaPointSeq_sub_one h hj
  have hi0 : i ∈ ({0, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto
  have hj0 : j ∈ ({0, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  have h0_mem : (0 : ℕ) ∈ ({0, 2, 3, 4} : Finset ℕ) := by simp
  have hi_pos : 0 < i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
  have hαi_pos : (0 : ℚ) < (rsaAlphaSeq n p q i : ℚ) := by
    exact_mod_cast (by simpa using rsaAlphaSeq_strictMonoOn h h0_mem hi0 hi_pos :
      0 < rsaAlphaSeq n p q i)
  have hlt_q : (rsaAlphaSeq n p q i : ℚ) < (rsaAlphaSeq n p q j : ℚ) := by
    exact_mod_cast rsaAlphaSeq_strictMonoOn h hi0 hj0 hij
  have hinv : 1 / (rsaAlphaSeq n p q j : ℚ) < 1 / (rsaAlphaSeq n p q i : ℚ) :=
    one_div_lt_one_div_of_lt hαi_pos hlt_q
  linarith

/-- For an ordered RSA modulus $n = pq$, the coordinate ratio of $P_1$ exceeds that of $P_2$ if
and only if $q < p^2$. -/
theorem pointRatio_rsaPoint2_lt_rsaPoint1_iff {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatio (rsaPoint2 p q) < pointRatio (rsaPoint1 p q) ↔ q < p ^ 2 := by
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, _⟩
  have hp_q : (2 : ℚ) < (p : ℚ) := by exact_mod_cast hp2
  have hpq_q : (p : ℚ) < (q : ℚ) := by exact_mod_cast hpq
  have h1 : pointRatio (rsaPoint1 p q) = ((q : ℚ) + (p : ℚ)) / ((q : ℚ) - (p : ℚ)) := by
    rw [pointRatio_apply, rsaPoint1_fst, rsaPoint1_snd]
    push_cast
    have hsub_ne : (q : ℚ) - (p : ℚ) ≠ 0 := by linarith
    have hsq_ne : (q : ℚ) ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by nlinarith
    rw [div_eq_div_iff hsq_ne hsub_ne]
    ring
  have h2 : pointRatio (rsaPoint2 p q) = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [pointRatio_apply, rsaPoint2_fst, rsaPoint2_snd]
    push_cast
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    have hy2_ne : (q : ℚ) * ((p : ℚ) ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (by linarith) (by nlinarith)
    rw [div_eq_div_iff hy2_ne hp1_ne]
    ring
  rw [h1, h2, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor
  · intro hlt
    have hq_lt : (q : ℚ) < (p : ℚ) ^ 2 := by nlinarith
    exact_mod_cast hq_lt
  · intro hlt
    have hq_lt : (q : ℚ) < (p : ℚ) ^ 2 := by exact_mod_cast hlt
    nlinarith

/-- Boundary values $\alpha(1) = 0$ and $\alpha(n) = (n - 1) / 2$ of `alphaOfDivisor`. -/
theorem alphaOfDivisor_one_and_self (n : ℕ) :
    alphaOfDivisor 1 = 0 ∧ alphaOfDivisor n = ((n : ℤ) - 1) / 2 := by
  simp [alphaOfDivisor_def]

/-- Evaluating the rational parametrization `hyperbolaParamPoint n (alphaOfDivisor τ)` at the four
divisors $\tau \in \{1, p, q, n\}$ of an RSA modulus $n = pq$ recovers $P_0, P_2, P_3, P_4$. -/
theorem hyperbolaParamPoint_rsaDivisors {n p q : ℕ} (h : IsRSAModulus n p q) :
    hyperbolaParamPoint n (alphaOfDivisor 1) =
        (((rsaPoint0 n).1 : ℚ), ((rsaPoint0 n).2 : ℚ)) ∧
      hyperbolaParamPoint n (alphaOfDivisor p) =
        (((rsaPoint2 p q).1 : ℚ), ((rsaPoint2 p q).2 : ℚ)) ∧
      hyperbolaParamPoint n (alphaOfDivisor q) =
        (((rsaPoint3 p q).1 : ℚ), ((rsaPoint3 p q).2 : ℚ)) ∧
      hyperbolaParamPoint n (alphaOfDivisor n) =
        (((rsaPoint4 n).1 : ℚ), ((rsaPoint4 n).2 : ℚ)) := by
  obtain ⟨hp_eq, hq_eq, hn_eq⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_mul⟩
  have hp_α : alphaOfDivisor p = rsaAlphaSeq n p q 2 := by rw [alphaOfDivisor_def, rsaAlphaSeq_two]
  have hq_α : alphaOfDivisor q = rsaAlphaSeq n p q 3 := by
    rw [alphaOfDivisor_def, rsaAlphaSeq_three]
  have hn_α : alphaOfDivisor n = rsaAlphaSeq n p q 4 := by rw [alphaOfDivisor_def, rsaAlphaSeq_four]
  have hp_q : (p : ℚ) = 2 * (alphaOfDivisor p : ℚ) + 1 := by rw [hp_α]; exact_mod_cast hp_eq
  have hq_q : (q : ℚ) = 2 * (alphaOfDivisor q : ℚ) + 1 := by rw [hq_α]; exact_mod_cast hq_eq
  have hn_q : (n : ℚ) = 2 * (alphaOfDivisor n : ℚ) + 1 := by rw [hn_α]; exact_mod_cast hn_eq
  have hn_prod : (n : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hn_mul
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hp_ne : (p : ℚ) ≠ 0 := by positivity
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := by rw [hn_prod]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [alphaOfDivisor_def, hyperbolaParamPoint_def, rsaPoint0_fst, rsaPoint0_snd]
    norm_num
  · rw [hyperbolaParamPoint_def, rsaPoint2_fst, rsaPoint2_snd, ← hp_q, hn_prod]
    refine Prod.ext ?_ ?_ <;> (dsimp; push_cast; field_simp [hp_ne]; rw [hp_q]; ring)
  · rw [hyperbolaParamPoint_def, rsaPoint3_fst, rsaPoint3_snd, ← hq_q, hn_prod]
    refine Prod.ext ?_ ?_ <;> (dsimp; push_cast; field_simp [hq_ne]; rw [hq_q]; ring)
  · rw [hyperbolaParamPoint_def, rsaPoint4_fst, rsaPoint4_snd, ← hn_q]
    refine Prod.ext ?_ ?_ <;> (dsimp; push_cast; field_simp [hn_ne]; rw [hn_q]; ring)

/-- For every divisor $\tau \in \mathrm{Div}(n)$ of an RSA modulus $n = pq$, the integer parameter
$\alpha = (\tau - 1) / 2$ satisfies $0 \le \alpha$ and `hyperbolaParamPoint n α` has integer
coordinates belonging to the algebraic subset $\{P_0, P_2, P_3, P_4\} \subseteq
\mathcal{B}_n(x, y)|_{x \ge 4n}$. -/
theorem hyperbolaParamPoint_of_mem_divisors {n p q τ : ℕ} (h : IsRSAModulus n p q)
    (hτ : τ ∈ Nat.divisors n) :
    0 ≤ alphaOfDivisor τ ∧
      ∃ Q ∈ rsaAlgSubset n p q,
        Q ∈ hyperbolaUpperSet (n : ℤ) ∧
          hyperbolaParamPoint n (alphaOfDivisor τ) = ((Q.1 : ℚ), (Q.2 : ℚ)) := by
  have hparam := hyperbolaParamPoint_rsaDivisors h
  have hfin := hyperbolaUpperFinset_of_isRSAModulus h
  have h1 := h
  rw [isRSAModulus_iff] at h1
  rcases h1 with ⟨hp, hq, hp2, hpq, hn_eq⟩
  have hn_pos : 1 ≤ n := by nlinarith
  have hdiv_n : τ ∈ ({1, p, q, n} : Finset ℕ) := by
    rw [Nat.mem_divisors] at hτ
    rcases hτ with ⟨hτ_dvd, _⟩
    rw [hn_eq, Nat.dvd_mul] at hτ_dvd
    rcases hτ_dvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hp.eq_one_or_self_of_dvd d₁ hd₁ with rfl | hd₁_eq <;>
      rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | hd₂_eq
    · left; rfl
    · right; right; left; rw [hd₂_eq]; ring
    · right; left; rw [hd₁_eq]; ring
    · right; right; right; rw [hd₁_eq, hd₂_eq, hn_eq]
  have hupper : ∀ Q ∈ rsaAlgSubset n p q, Q ∈ hyperbolaUpperSet (n : ℤ) := by
    intro Q hQ
    rw [← mem_hyperbolaUpperFinset_iff hn_pos, hfin]
    rw [rsaAlgSubset_def] at hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ ⊢
    tauto
  have hτ_ge1 : (1 : ℤ) ≤ (τ : ℤ) := by
    have hτ_pos : 1 ≤ τ := Nat.pos_of_mem_divisors hτ
    exact_mod_cast hτ_pos
  have hα_nonneg : 0 ≤ alphaOfDivisor τ := by
    rw [alphaOfDivisor_def]
    omega
  refine ⟨hα_nonneg, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv_n
  rcases hdiv_n with hτ_eq | hτ_eq | hτ_eq | hτ_eq
  · rw [hτ_eq]
    have hmem : rsaPoint0 n ∈ rsaAlgSubset n p q := by rw [rsaAlgSubset_def]; simp
    exact ⟨rsaPoint0 n, hmem, hupper _ hmem, hparam.1⟩
  · rw [hτ_eq]
    have hmem : rsaPoint2 p q ∈ rsaAlgSubset n p q := by rw [rsaAlgSubset_def]; simp
    exact ⟨rsaPoint2 p q, hmem, hupper _ hmem, hparam.2.1⟩
  · rw [hτ_eq]
    have hmem : rsaPoint3 p q ∈ rsaAlgSubset n p q := by rw [rsaAlgSubset_def]; simp
    exact ⟨rsaPoint3 p q, hmem, hupper _ hmem, hparam.2.2.1⟩
  · rw [hτ_eq]
    have hmem : rsaPoint4 n ∈ rsaAlgSubset n p q := by rw [rsaAlgSubset_def]; simp
    exact ⟨rsaPoint4 n, hmem, hupper _ hmem, hparam.2.2.2⟩

/-! ### Unconditional reduced-fraction identities and numerical benchmarks -/

private lemma coprime_num_den_unique {u₁ v₁ u₂ v₂ : ℕ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hcop₁ : Nat.Coprime u₁ v₁) (hcop₂ : Nat.Coprime u₂ v₂)
    (heq : (u₁ : ℚ) / (v₁ : ℚ) = (u₂ : ℚ) / (v₂ : ℚ)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hv₁_ne : (v₁ : ℚ) ≠ 0 := by positivity
  have hv₂_ne : (v₂ : ℚ) ≠ 0 := by positivity
  have hmul_q : (u₁ : ℚ) * (v₂ : ℚ) = (u₂ : ℚ) * (v₁ : ℚ) :=
    (div_eq_div_iff hv₁_ne hv₂_ne).mp heq
  have hmul : u₁ * v₂ = u₂ * v₁ := by exact_mod_cast hmul_q
  have hu_eq : u₁ = u₂ :=
    Nat.dvd_antisymm
      (hcop₁.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right u₁ v₂))
      (hcop₂.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right u₂ v₁))
  subst hu_eq
  have hv_eq : v₁ = v₂ :=
    Nat.dvd_antisymm
      (hcop₁.symm.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_left v₁ u₁))
      (hcop₂.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left v₂ u₁))
  exact ⟨rfl, hv_eq⟩

private lemma pointRatioNum_Den_eq_of_coprime {P : ℤ × ℤ} {u v : ℕ} (hx : 0 < P.1) (hy : 0 < P.2)
    (hv : 0 < v) (hcop : Nat.Coprime u v) (hrat : (P.1 : ℚ) / (P.2 : ℚ) = (u : ℚ) / (v : ℚ)) :
    pointRatioNum P = u ∧ pointRatioDen P = v := by
  obtain ⟨hcopP, _, hden_pos, hP_rat⟩ := pointRatioNum_div_pointRatioDen hx hy
  exact coprime_num_den_unique hden_pos hv hcopP hcop (hP_rat.trans hrat)

/-- Exact reduced numerator $(q + p) / 2$ and reduced denominator $(q - p) / 2$ of $x_{P_1} /
y_{P_1}$ for an ordered RSA modulus $n = pq$. -/
theorem pointRatioNum_Den_rsaPoint1 {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint1 p q) = (q + p) / 2 ∧
      pointRatioDen (rsaPoint1 p q) = (q - p) / 2 := by
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp2, hpq, _⟩
  set u := (q + p) / 2
  set v := (q - p) / 2
  have hu : 2 * u = q + p := by omega
  have hv : 2 * v = q - p := by omega
  have huv_add : u + v = q := by omega
  have huv_sub : u - v = p := by omega
  have hv_pos : 0 < v := by omega
  have hcop : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd u v
    have hgu : g ∣ u := Nat.gcd_dvd_left u v
    have hgv : g ∣ v := Nat.gcd_dvd_right u v
    have hgq : g ∣ q := huv_add ▸ Nat.dvd_add hgu hgv
    have hgp : g ∣ p := huv_sub ▸ Nat.dvd_sub hgu hgv
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
    exact Nat.dvd_one.mp (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hgp hgq)
  have hp_pos : 0 < p := by omega
  have hx : 0 < (rsaPoint1 p q).1 := by rw [rsaPoint1_fst]; positivity
  have hy_raw : (0 : ℤ) < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
    have hp_z : (0 : ℤ) < (p : ℤ) := by positivity
    nlinarith
  have hy : 0 < (rsaPoint1 p q).2 := by rw [rsaPoint1_snd]; exact hy_raw
  refine pointRatioNum_Den_eq_of_coprime hx hy hv_pos hcop ?_
  rw [rsaPoint1_fst, rsaPoint1_snd]
  have hy_ne : (((q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy_raw.ne'
  have hv_ne : (v : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hy_ne hv_ne]
  have hu_q : (q : ℚ) + (p : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu.symm
  have hv_q : (q : ℚ) - (p : ℚ) = 2 * (v : ℚ) := by
    have : ((q - p : ℕ) : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv.symm
    rwa [Nat.cast_sub hpq.le] at this
  push_cast
  have hcomm : (p : ℚ) + (q : ℚ) = (q : ℚ) + (p : ℚ) := by ring
  have hsq : (q : ℚ) ^ 2 - (p : ℚ) ^ 2 = ((q : ℚ) + (p : ℚ)) * ((q : ℚ) - (p : ℚ)) := by ring
  rw [hcomm, hsq, hu_q, hv_q]
  ring

/-- Exact reduced numerator $(p + 1) / 2$ and reduced denominator $(p - 1) / 2$ of $x_{P_2} /
y_{P_2}$ for an ordered RSA modulus $n = pq$. -/
theorem pointRatioNum_Den_rsaPoint2 {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint2 p q) = (p + 1) / 2 ∧
      pointRatioDen (rsaPoint2 p q) = (p - 1) / 2 := by
  obtain ⟨hp_eq, _, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨hp, _, hp2, hpq, _⟩
  set u := (p + 1) / 2
  set v := (p - 1) / 2
  have hu : 2 * u = p + 1 := by omega
  have hv : 2 * v = p - 1 := by omega
  have hv_pos : 0 < v := by omega
  have hcop : Nat.Coprime u v := by
    have : u = v + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left v)
  have hq_pos : 0 < q := by omega
  have hx : 0 < (rsaPoint2 p q).1 := by rw [rsaPoint2_fst]; positivity
  have hy_raw : (0 : ℤ) < (q : ℤ) * ((p : ℤ) ^ 2 - 1) := by
    have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    have hq_z : (0 : ℤ) < (q : ℤ) := by positivity
    nlinarith
  have hy : 0 < (rsaPoint2 p q).2 := by rw [rsaPoint2_snd]; exact hy_raw
  refine pointRatioNum_Den_eq_of_coprime hx hy hv_pos hcop ?_
  rw [rsaPoint2_fst, rsaPoint2_snd]
  have hy_ne : (((q : ℤ) * ((p : ℤ) ^ 2 - 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy_raw.ne'
  have hv_ne : (v : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hy_ne hv_ne]
  have hu_q : (p : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast hu.symm
  have hv_q : (p : ℚ) - 1 = 2 * (v : ℚ) := by
    have : ((p - 1 : ℕ) : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv.symm
    rwa [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at this
  push_cast
  have hp2_sub : (p : ℚ) ^ 2 - 1 = ((p : ℚ) + 1) * ((p : ℚ) - 1) := by ring
  rw [hp2_sub, hu_q, hv_q]
  ring

/-- Exact reduced numerator $(q + 1) / 2$ and reduced denominator $(q - 1) / 2$ of $x_{P_3} /
y_{P_3}$ for an ordered RSA modulus $n = pq$. -/
theorem pointRatioNum_Den_rsaPoint3 {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint3 p q) = (q + 1) / 2 ∧
      pointRatioDen (rsaPoint3 p q) = (q - 1) / 2 := by
  obtain ⟨_, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, hq, hp2, hpq, _⟩
  have hq2 : 2 < q := lt_trans hp2 hpq
  set u := (q + 1) / 2
  set v := (q - 1) / 2
  have hu : 2 * u = q + 1 := by omega
  have hv : 2 * v = q - 1 := by omega
  have hv_pos : 0 < v := by omega
  have hcop : Nat.Coprime u v := by
    have : u = v + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left v)
  have hp_pos : 0 < p := by omega
  have hx : 0 < (rsaPoint3 p q).1 := by rw [rsaPoint3_fst]; positivity
  have hy_raw : (0 : ℤ) < (p : ℤ) * ((q : ℤ) ^ 2 - 1) := by
    have hp_z : (0 : ℤ) < (p : ℤ) := by positivity
    have hq_z : (2 : ℤ) < (q : ℤ) := by exact_mod_cast hq2
    nlinarith
  have hy : 0 < (rsaPoint3 p q).2 := by rw [rsaPoint3_snd]; exact hy_raw
  refine pointRatioNum_Den_eq_of_coprime hx hy hv_pos hcop ?_
  rw [rsaPoint3_fst, rsaPoint3_snd]
  have hy_ne : (((p : ℤ) * ((q : ℤ) ^ 2 - 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy_raw.ne'
  have hv_ne : (v : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hy_ne hv_ne]
  have hu_q : (q : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast hu.symm
  have hv_q : (q : ℚ) - 1 = 2 * (v : ℚ) := by
    have : ((q - 1 : ℕ) : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv.symm
    rwa [Nat.cast_sub hq.one_lt.le, Nat.cast_one] at this
  push_cast
  have hq2_sub : (q : ℚ) ^ 2 - 1 = ((q : ℚ) + 1) * ((q : ℚ) - 1) := by ring
  rw [hq2_sub, hu_q, hv_q]
  ring

/-- Exact reduced numerator $(n + 1) / 2$ and reduced denominator $(n - 1) / 2$ of $x_{P_4} /
y_{P_4}$ for an ordered RSA modulus $n = pq$. -/
theorem pointRatioNum_Den_rsaPoint4 {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint4 n) = (n + 1) / 2 ∧
      pointRatioDen (rsaPoint4 n) = (n - 1) / 2 := by
  obtain ⟨_, _, hn_eq_α⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_eq⟩
  have hn2 : 2 < n := by rw [hn_eq]; nlinarith
  set u := (n + 1) / 2
  set v := (n - 1) / 2
  have hu : 2 * u = n + 1 := by omega
  have hv : 2 * v = n - 1 := by omega
  have hv_pos : 0 < v := by omega
  have hcop : Nat.Coprime u v := by
    have : u = v + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left v)
  have hx : 0 < (rsaPoint4 n).1 := by rw [rsaPoint4_fst]; positivity
  have hy_raw : (0 : ℤ) < (n : ℤ) ^ 2 - 1 := by
    have hn_z : (2 : ℤ) < (n : ℤ) := by exact_mod_cast hn2
    nlinarith
  have hy : 0 < (rsaPoint4 n).2 := by rw [rsaPoint4_snd]; exact hy_raw
  refine pointRatioNum_Den_eq_of_coprime hx hy hv_pos hcop ?_
  rw [rsaPoint4_fst, rsaPoint4_snd]
  have hy_ne : (((n : ℤ) ^ 2 - 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hy_raw.ne'
  have hv_ne : (v : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hy_ne hv_ne]
  have hu_q : (n : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast hu.symm
  have hv_q : (n : ℚ) - 1 = 2 * (v : ℚ) := by
    have : ((n - 1 : ℕ) : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv.symm
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  push_cast
  have hn2_sub : (n : ℚ) ^ 2 - 1 = ((n : ℚ) + 1) * ((n : ℚ) - 1) := by ring
  rw [hn2_sub, hu_q, hv_q]
  ring

/-- For every ordered RSA modulus $n = pq$, the reduced numerator and denominator of $x_{P_1} /
y_{P_1}$ and of $x_{P_3} / y_{P_3}$ have equal sum $q$. -/
theorem pointRatioNum_add_pointRatioDen_rsaPoint1_eq_rsaPoint3 {n p q : ℕ}
    (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint1 p q) + pointRatioDen (rsaPoint1 p q) =
        pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) ∧
      pointRatioNum (rsaPoint1 p q) + pointRatioDen (rsaPoint1 p q) = q := by
  obtain ⟨hn1, hd1⟩ := pointRatioNum_Den_rsaPoint1 h
  obtain ⟨hn3, hd3⟩ := pointRatioNum_Den_rsaPoint3 h
  obtain ⟨hp_eq, hq_eq, _⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  have hpq : p < q := h.2.2.2.1
  rw [hn1, hd1, hn3, hd3]
  omega

/-- For every ordered RSA modulus $n = pq$ and every point $P \in \{P_1, P_2, P_3, P_4\}$, the sum
of the reduced numerator and denominator of $x_P / y_P$ lies in $\{p, q, n\}$. -/
theorem pointRatioNum_add_pointRatioDen_mem_factors {n p q : ℕ} (h : IsRSAModulus n p q)
    {P : ℤ × ℤ}
    (hP : P ∈ ({rsaPoint1 p q, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} : Finset (ℤ × ℤ))) :
    pointRatioNum P + pointRatioDen P ∈ ({p, q, n} : Finset ℕ) := by
  obtain ⟨hn1, hd1⟩ := pointRatioNum_Den_rsaPoint1 h
  obtain ⟨hn2, hd2⟩ := pointRatioNum_Den_rsaPoint2 h
  obtain ⟨hn3, hd3⟩ := pointRatioNum_Den_rsaPoint3 h
  obtain ⟨hn4, hd4⟩ := pointRatioNum_Den_rsaPoint4 h
  obtain ⟨hp_eq, hq_eq, hn_eq_α⟩ := rsaUnorderedFactors_eq_alpha h.isUnorderedRSAModulus
  rw [isRSAModulus_iff] at h
  rcases h with ⟨_, _, hp2, hpq, hn_eq⟩
  have hn2 : 2 < n := by rw [hn_eq]; nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP ⊢
  rcases hP with rfl | rfl | rfl | rfl
  · right; left; omega
  · left; omega
  · right; left; omega
  · right; right; omega

/-- Unconditional resolution of the coprime coordinate-ratio sum identities: for any coprime
nonnegative integer representations $\alpha_{ik} / \alpha_{jk} = x_{P_k} / y_{P_k}$ on an ordered
RSA modulus $n = pq$, one has $\alpha_{i1} + \alpha_{j1} = \alpha_{i3} + \alpha_{j3}$ and
$\alpha_{ik} + \alpha_{jk} \in \{p, q, n\}$ for all $P_k \in \{P_1, P_2, P_3, P_4\}$. -/
theorem coprime_ratio_sum_of_rsaPoints {n p q : ℕ} (h : IsRSAModulus n p q) :
    (∀ {αi1 αj1 αi3 αj3 : ℕ},
      Nat.Coprime αi1 αj1 → Nat.Coprime αi3 αj3 →
        pointRatio (rsaPoint1 p q) = (αi1 : ℚ) / (αj1 : ℚ) →
        pointRatio (rsaPoint3 p q) = (αi3 : ℚ) / (αj3 : ℚ) →
        αi1 + αj1 = αi3 + αj3) ∧
    (∀ P ∈ ({rsaPoint1 p q, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} : Finset (ℤ × ℤ)),
      ∀ {αi αj : ℕ}, Nat.Coprime αi αj → pointRatio P = (αi : ℚ) / (αj : ℚ) →
        αi + αj ∈ ({p, q, n} : Finset ℕ)) := by
  have hpos_pts :
      ∀ P ∈ ({rsaPoint1 p q, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} : Finset (ℤ × ℤ)),
        0 < P.1 ∧ 0 < P.2 := by
    have h1 := h
    rw [isRSAModulus_iff] at h1
    rcases h1 with ⟨_, _, hp2, hpq, hn_eq⟩
    have hp_z : (2 : ℤ) < (p : ℤ) := by exact_mod_cast hp2
    have hpq_z : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
    have hn_z : (2 : ℤ) < (n : ℤ) := by
      have : 2 < n := by rw [hn_eq]; nlinarith
      exact_mod_cast this
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;>
      simp only [rsaPoint1_fst, rsaPoint1_snd, rsaPoint2_fst, rsaPoint2_snd, rsaPoint3_fst,
        rsaPoint3_snd, rsaPoint4_fst, rsaPoint4_snd] <;>
      exact ⟨by nlinarith, by nlinarith⟩
  have heq_num_den :
      ∀ {P : ℤ × ℤ},
        P ∈ ({rsaPoint1 p q, rsaPoint2 p q, rsaPoint3 p q, rsaPoint4 n} : Finset (ℤ × ℤ)) →
        ∀ {αi αj : ℕ}, Nat.Coprime αi αj → pointRatio P = (αi : ℚ) / (αj : ℚ) →
          αi = pointRatioNum P ∧ αj = pointRatioDen P := by
    intro P hP αi αj hcop hrat
    obtain ⟨hx, hy⟩ := hpos_pts P hP
    rw [pointRatio_apply] at hrat
    have hαj_pos : 0 < αj := by
      by_contra h0
      have hαj0 : αj = 0 := by omega
      rw [hαj0, Nat.cast_zero, div_zero] at hrat
      have hlhs_pos : (0 : ℚ) < (P.1 : ℚ) / (P.2 : ℚ) := by
        have hx_q : (0 : ℚ) < (P.1 : ℚ) := by exact_mod_cast hx
        have hy_q : (0 : ℚ) < (P.2 : ℚ) := by exact_mod_cast hy
        positivity
      linarith
    obtain ⟨hu, hv⟩ := pointRatioNum_Den_eq_of_coprime hx hy hαj_pos hcop hrat
    exact ⟨hu.symm, hv.symm⟩
  refine ⟨?_, ?_⟩
  · intro αi1 αj1 αi3 αj3 hcop1 hcop3 hrat1 hrat3
    obtain ⟨rfl, rfl⟩ := heq_num_den (by simp) hcop1 hrat1
    obtain ⟨rfl, rfl⟩ := heq_num_den (by simp) hcop3 hrat3
    exact (pointRatioNum_add_pointRatioDen_rsaPoint1_eq_rsaPoint3 h).1
  · intro P hP αi αj hcop hrat
    obtain ⟨rfl, rfl⟩ := heq_num_den hP hcop hrat
    exact pointRatioNum_add_pointRatioDen_mem_factors h hP

/-- Concrete hyperbola enumeration and reduced coordinate ratios for the smallest RSA benchmark
$n = 15 = 3 \times 5$: $\mathcal{B}_{15}(x, y)|_{x \ge 60} = \{(60, 0), (64, 16), (80, 40),
(108, 72), (256, 224)\}$ with reduced fraction pairs $(4, 1), (2, 1), (3, 2), (8, 7)$. -/
theorem hyperbolaUpperFinset_fifteen_and_ratios :
    hyperbolaUpperFinset 15 = {(60, 0), (64, 16), (80, 40), (108, 72), (256, 224)} ∧
      (pointRatioNum (64, 16), pointRatioDen (64, 16)) = (4, 1) ∧
      (pointRatioNum (80, 40), pointRatioDen (80, 40)) = (2, 1) ∧
      (pointRatioNum (108, 72), pointRatioDen (108, 72)) = (3, 2) ∧
      (pointRatioNum (256, 224), pointRatioDen (256, 224)) = (8, 7) := by
  have h15 : IsRSAModulus 15 3 5 := by rw [isRSAModulus_iff]; norm_num
  have hp0 : rsaPoint0 15 = (60, 0) := Prod.ext (by simp) (by simp)
  have hp1 : rsaPoint1 3 5 = (64, 16) := Prod.ext (by simp) (by simp)
  have hp2 : rsaPoint2 3 5 = (80, 40) := Prod.ext (by simp) (by simp)
  have hp3 : rsaPoint3 3 5 = (108, 72) := Prod.ext (by simp) (by simp)
  have hp4 : rsaPoint4 15 = (256, 224) := Prod.ext (by simp) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hyperbolaUpperFinset_of_isRSAModulus h15, hp0, hp1, hp2, hp3, hp4]
  · have h := pointRatioNum_Den_rsaPoint1 h15
    rw [← hp1, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint2 h15
    rw [← hp2, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint3 h15
    rw [← hp3, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint4 h15
    rw [← hp4, h.1, h.2]

/-- Concrete hyperbola enumeration and reduced coordinate ratios for the RSA benchmark
$n = 14893 = 53 \times 281$ with reduced fraction pairs $(167, 114)$, $(27, 26)$, $(141, 140)$,
and $(7447, 7446)$. -/
theorem hyperbolaUpperFinset_14893_and_ratios :
    IsRSAModulus 14893 53 281 ∧
      hyperbolaUpperFinset 14893 =
        {(59572, 0), (111556, 76152), (819396, 789048), (4214772, 4184880),
          (221831236, 221801448)} ∧
      (pointRatioNum (111556, 76152), pointRatioDen (111556, 76152)) = (167, 114) ∧
      (pointRatioNum (819396, 789048), pointRatioDen (819396, 789048)) = (27, 26) ∧
      (pointRatioNum (4214772, 4184880), pointRatioDen (4214772, 4184880)) = (141, 140) ∧
      (pointRatioNum (221831236, 221801448), pointRatioDen (221831236, 221801448)) =
        (7447, 7446) := by
  have hmod : IsRSAModulus 14893 53 281 := by rw [isRSAModulus_iff]; norm_num
  have hp0 : rsaPoint0 14893 = (59572, 0) := Prod.ext (by simp) (by simp)
  have hp1 : rsaPoint1 53 281 = (111556, 76152) := Prod.ext (by simp) (by simp)
  have hp2 : rsaPoint2 53 281 = (819396, 789048) := Prod.ext (by simp) (by simp)
  have hp3 : rsaPoint3 53 281 = (4214772, 4184880) := Prod.ext (by simp) (by simp)
  have hp4 : rsaPoint4 14893 = (221831236, 221801448) := Prod.ext (by simp) (by simp)
  refine ⟨hmod, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyperbolaUpperFinset_of_isRSAModulus hmod, hp0, hp1, hp2, hp3, hp4]
  · have h := pointRatioNum_Den_rsaPoint1 hmod
    rw [← hp1, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint2 hmod
    rw [← hp2, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint3 hmod
    rw [← hp3, h.1, h.2]
  · have h := pointRatioNum_Den_rsaPoint4 hmod
    rw [← hp4, h.1, h.2]

end Papers.arxiv_2304_03957

end
