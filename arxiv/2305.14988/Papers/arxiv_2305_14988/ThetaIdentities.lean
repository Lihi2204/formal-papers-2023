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

public import Papers.arxiv_2305_14988.ThetaTools

/-!
# Section 2 Theta-Function Identities for $S_i(q)$ and $V_i(q)$

This module formalizes Section 2 (Theorems 2.1, 2.2, and 2.3) of Shraddha Rajkhowa and Nipen
Saikia, *"Some Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight,
and Vanishing Coefficients"* (`arXiv:2305.14988v1`), under standard Lean axioms.

## Main declarations

* **Theorem 2.1 on general complete normed fields**:
  `Papers.arxiv_2305_14988.thm_2_1_i_root` through
  `Papers.arxiv_2305_14988.thm_2_1_vi_root`,
  `Papers.arxiv_2305_14988.thm_2_1_vii_intermediate_root`,
  `Papers.arxiv_2305_14988.thm_2_1_vii_root`, and the repaired
  `Papers.arxiv_2305_14988.thm_2_1_viii_repaired_root`.
* **Theorem 2.1 real specializations ($0 < q < 1$) and erratum counterexample**:
  `Papers.arxiv_2305_14988.thm_2_1_i` through `Papers.arxiv_2305_14988.thm_2_1_vii`,
  `Papers.arxiv_2305_14988.thm_2_1_viii_repaired`,
  `Papers.arxiv_2305_14988.thm_2_1_viii_literal_false_for_all_pos`, and
  `Papers.arxiv_2305_14988.thm_2_1_viii_literal_false_at_one_fourth`.
* **Theorem 2.2 over any complete normed field**:
  `Papers.arxiv_2305_14988.thm_2_2_i` through `Papers.arxiv_2305_14988.thm_2_2_viii`.
* **Theorem 2.3 over any complete normed field**:
  `Papers.arxiv_2305_14988.V1_mul_V1_neg`, `Papers.arxiv_2305_14988.V2_mul_V2_neg`,
  `Papers.arxiv_2305_14988.V3_mul_V3_neg`, `Papers.arxiv_2305_14988.thm_2_3_i`,
  `Papers.arxiv_2305_14988.thm_2_3_i_even`, `Papers.arxiv_2305_14988.thm_2_3_i_odd`,
  `Papers.arxiv_2305_14988.thm_2_3_ii`, `Papers.arxiv_2305_14988.thm_2_3_iii`,
  `Papers.arxiv_2305_14988.thm_2_3_iii_even`, and
  `Papers.arxiv_2305_14988.thm_2_3_iii_odd`.

## Source correspondence

* `main.tex` (`arXiv:2305.14988v1`), Section 2 (lines 190--284):
  * Theorem 2.1 (`\label{y1}`, lines 192--246): `thm_2_1_i_root`--`thm_2_1_viii_repaired_root` and
    `thm_2_1_i`--`thm_2_1_viii_repaired`; intermediate equation `(2.20)` (`\eqref{y44}`):
    `thm_2_1_vii_intermediate_root`.
  * Theorem 2.2 (`\label{yy1}`, lines 249--259): `thm_2_2_i`--`thm_2_2_viii`.
  * Theorem 2.3 (`\label{r2}`, lines 261--283): `thm_2_3_i`--`thm_2_3_iii`.

## Formalization Notes

* In `arXiv:2305.14988v1`, Theorem 2.1(viii) (line 201) prints $\psi(q)$ in the denominator instead
  of $\psi(-q)$. The repaired identity is proved in `thm_2_1_viii_repaired_root` and
  `thm_2_1_viii_repaired`, and the printed formula is refuted for every $0 < q < 1$ in
  `thm_2_1_viii_literal_false_for_all_pos` (and concretely at $q = 1/4$ in
  `thm_2_1_viii_literal_false_at_one_fourth`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_14988

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma norm_neg_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖-q ^ m‖ < 1 := by
  simpa using norm_pow_lt_one_pos hq hm

private lemma thetaQuot_pow_inv_sub {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {S x : 𝕜} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hS : S = x ^ k * ramanujanTheta (-x ^ (l - k)) (-x ^ (5 * k + 3 * l)) /
      ramanujanTheta (-x ^ (3 * k + l)) (-x ^ (k + 3 * l))) :
    1 / S - S =
      thetaPhi (x ^ (k + l)) * ramanujanTheta (-x ^ (2 * k)) (-x ^ (2 * l)) /
        (x ^ k * thetaPsi (x ^ (2 * (k + l))) *
          ramanujanTheta (-x ^ (l - k)) (-x ^ (3 * k + l))) := by
  have ha : x ^ k ≠ 0 := pow_ne_zero k hx0
  have hab : ‖x ^ k * (-x ^ l)‖ < 1 := by
    rw [show x ^ k * (-x ^ l) = -x ^ (k + l) by rw [mul_neg, ← pow_add]]
    exact norm_neg_pow_lt_one_pos hx1 (by omega)
  have h1 : -x ^ l / x ^ k = -x ^ (l - k) := by
    rw [neg_div]; congr 1; rw [div_eq_iff ha, ← pow_add, Nat.sub_add_cancel hkl.le]
  have h2 : (x ^ k) ^ 5 * (-x ^ l) ^ 3 = -x ^ (5 * k + 3 * l) := by
    rw [Odd.neg_pow (by decide), mul_neg, ← pow_mul, ← pow_mul, ← pow_add,
      mul_comm k 5, mul_comm l 3]
  have h3 : (x ^ k) ^ 3 * (-x ^ l) = -x ^ (3 * k + l) := by
    rw [mul_neg, ← pow_mul, ← pow_add, mul_comm k 3]
  have h4 : x ^ k * (-x ^ l) ^ 3 = -x ^ (k + 3 * l) := by
    rw [Odd.neg_pow (by decide), mul_neg, ← pow_mul, ← pow_add, mul_comm l 3]
  have hU : ramanujanTheta (-x ^ l / x ^ k) ((x ^ k) ^ 5 * (-x ^ l) ^ 3) ≠ 0 := by
    rw [h1, h2]
    exact ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hx1 (by omega))
      (norm_neg_pow_lt_one_pos hx1 (by omega))
  have hW : ramanujanTheta ((x ^ k) ^ 3 * (-x ^ l)) (x ^ k * (-x ^ l) ^ 3) ≠ 0 := by
    rw [h3, h4]
    exact ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hx1 (by omega))
      (norm_neg_pow_lt_one_pos hx1 (by omega))
  have hS' : S = x ^ k * ramanujanTheta (-x ^ l / x ^ k) ((x ^ k) ^ 5 * (-x ^ l) ^ 3) /
      ramanujanTheta ((x ^ k) ^ 3 * (-x ^ l)) (x ^ k * (-x ^ l) ^ 3) := by
    rwa [h1, h2, h3, h4]
  have h := thetaQuot_inv_sub ha hab hU hW hS'
  have hphi : -x ^ k * (-x ^ l) = x ^ (k + l) := by rw [neg_mul_neg, ← pow_add]
  have ha2 : -(x ^ k) ^ 2 = -x ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hb2 : -(-x ^ l) ^ 2 = -x ^ (2 * l) := by rw [neg_sq, ← pow_mul, mul_comm l 2]
  have hab2 : (x ^ k) ^ 2 * (-x ^ l) ^ 2 = x ^ (2 * (k + l)) := by
    rw [neg_sq, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rwa [hphi, hab2, ha2, hb2, h1, h3] at h

private lemma thetaQuot_pow_inv_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {S x : 𝕜} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hS : S = x ^ k * ramanujanTheta (-x ^ (l - k)) (-x ^ (5 * k + 3 * l)) /
      ramanujanTheta (-x ^ (3 * k + l)) (-x ^ (k + 3 * l))) :
    1 / S + S =
      thetaPhi (-x ^ (k + l)) * ramanujanTheta (x ^ (2 * k)) (x ^ (2 * l)) /
        (x ^ k * thetaPsi (x ^ (2 * (k + l))) *
          ramanujanTheta (-x ^ (l - k)) (-x ^ (3 * k + l))) := by
  have ha : x ^ k ≠ 0 := pow_ne_zero k hx0
  have hab : ‖x ^ k * (-x ^ l)‖ < 1 := by
    rw [show x ^ k * (-x ^ l) = -x ^ (k + l) by rw [mul_neg, ← pow_add]]
    exact norm_neg_pow_lt_one_pos hx1 (by omega)
  have h1 : -x ^ l / x ^ k = -x ^ (l - k) := by
    rw [neg_div]; congr 1; rw [div_eq_iff ha, ← pow_add, Nat.sub_add_cancel hkl.le]
  have h2 : (x ^ k) ^ 5 * (-x ^ l) ^ 3 = -x ^ (5 * k + 3 * l) := by
    rw [Odd.neg_pow (by decide), mul_neg, ← pow_mul, ← pow_mul, ← pow_add,
      mul_comm k 5, mul_comm l 3]
  have h3 : (x ^ k) ^ 3 * (-x ^ l) = -x ^ (3 * k + l) := by
    rw [mul_neg, ← pow_mul, ← pow_add, mul_comm k 3]
  have h4 : x ^ k * (-x ^ l) ^ 3 = -x ^ (k + 3 * l) := by
    rw [Odd.neg_pow (by decide), mul_neg, ← pow_mul, ← pow_add, mul_comm l 3]
  have hU : ramanujanTheta (-x ^ l / x ^ k) ((x ^ k) ^ 5 * (-x ^ l) ^ 3) ≠ 0 := by
    rw [h1, h2]
    exact ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hx1 (by omega))
      (norm_neg_pow_lt_one_pos hx1 (by omega))
  have hW : ramanujanTheta ((x ^ k) ^ 3 * (-x ^ l)) (x ^ k * (-x ^ l) ^ 3) ≠ 0 := by
    rw [h3, h4]
    exact ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hx1 (by omega))
      (norm_neg_pow_lt_one_pos hx1 (by omega))
  have hS' : S = x ^ k * ramanujanTheta (-x ^ l / x ^ k) ((x ^ k) ^ 5 * (-x ^ l) ^ 3) /
      ramanujanTheta ((x ^ k) ^ 3 * (-x ^ l)) (x ^ k * (-x ^ l) ^ 3) := by
    rwa [h1, h2, h3, h4]
  have h := thetaQuot_inv_add ha hab hU hW hS'
  have hphi : x ^ k * (-x ^ l) = -x ^ (k + l) := by rw [mul_neg, ← pow_add]
  have hab2 : (x ^ k) ^ 2 * (-x ^ l) ^ 2 = x ^ (2 * (k + l)) := by
    rw [neg_sq, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have ha2 : (x ^ k) ^ 2 = x ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hb2 : (-x ^ l) ^ 2 = x ^ (2 * l) := by rw [neg_sq, ← pow_mul, mul_comm l 2]
  rwa [hphi, hab2, ha2, hb2, h1, h3] at h

/-! ### Theorem 2.1 on General Complete Normed Fields -/

section Theorem2_1_Root

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Reciprocal-difference theta identity for `S1Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_1(r^4) - S_1(r^4) = \frac{\phi(r^{14}) \mathfrak{f}(-r^2, -r^{26})}
{r \psi(r^{28}) \mathfrak{f}(-r^{12}, -r^{16})}$. -/
theorem thm_2_1_i_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S1Root r - S1Root r =
      thetaPhi (r ^ 14) * ramanujanTheta (-r ^ 2) (-r ^ 26) /
        (r * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 12) (-r ^ 16)) := by
  simpa [pow_one] using thetaQuot_pow_inv_sub hr0 hr1 (k := 1) (l := 13) (by decide) (by decide)
    (by simpa [pow_one] using S1Root_eq_ramanujanTheta_div hr1)

/-- Reciprocal-sum theta identity for `S1Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_1(r^4) + S_1(r^4) = \frac{\phi(-r^{14}) \mathfrak{f}(r^2, r^{26})}
{r \psi(r^{28}) \mathfrak{f}(-r^{12}, -r^{16})}$. -/
theorem thm_2_1_ii_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S1Root r + S1Root r =
      thetaPhi (-r ^ 14) * ramanujanTheta (r ^ 2) (r ^ 26) /
        (r * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 12) (-r ^ 16)) := by
  simpa [pow_one] using thetaQuot_pow_inv_add hr0 hr1 (k := 1) (l := 13) (by decide) (by decide)
    (by simpa [pow_one] using S1Root_eq_ramanujanTheta_div hr1)

/-- Reciprocal-difference theta identity for `S2Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_2(r^4) - S_2(r^4) = \frac{\phi(r^{14}) \mathfrak{f}(-r^6, -r^{22})}
{r^3 \psi(r^{28}) \mathfrak{f}(-r^8, -r^{20})}$. -/
theorem thm_2_1_iii_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S2Root r - S2Root r =
      thetaPhi (r ^ 14) * ramanujanTheta (-r ^ 6) (-r ^ 22) /
        (r ^ 3 * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 8) (-r ^ 20)) := by
  simpa using thetaQuot_pow_inv_sub hr0 hr1 (k := 3) (l := 11) (by decide) (by decide)
    (S2Root_eq_ramanujanTheta_div hr1)

/-- Reciprocal-sum theta identity for `S2Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_2(r^4) + S_2(r^4) = \frac{\phi(-r^{14}) \mathfrak{f}(r^6, r^{22})}
{r^3 \psi(r^{28}) \mathfrak{f}(-r^8, -r^{20})}$. -/
theorem thm_2_1_iv_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S2Root r + S2Root r =
      thetaPhi (-r ^ 14) * ramanujanTheta (r ^ 6) (r ^ 22) /
        (r ^ 3 * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 8) (-r ^ 20)) := by
  simpa using thetaQuot_pow_inv_add hr0 hr1 (k := 3) (l := 11) (by decide) (by decide)
    (S2Root_eq_ramanujanTheta_div hr1)

/-- Reciprocal-difference theta identity for `S3Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_3(r^4) - S_3(r^4) = \frac{\phi(r^{14}) \mathfrak{f}(-r^{10}, -r^{18})}
{r^5 \psi(r^{28}) \mathfrak{f}(-r^4, -r^{24})}$. -/
theorem thm_2_1_v_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S3Root r - S3Root r =
      thetaPhi (r ^ 14) * ramanujanTheta (-r ^ 10) (-r ^ 18) /
        (r ^ 5 * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 4) (-r ^ 24)) := by
  simpa using thetaQuot_pow_inv_sub hr0 hr1 (k := 5) (l := 9) (by decide) (by decide)
    (S3Root_eq_ramanujanTheta_div hr1)

/-- Reciprocal-sum theta identity for `S3Root` over any complete normed field `𝕜`: for
$r \ne 0$ and $\lVert r \rVert < 1$,
$1 / S_3(r^4) + S_3(r^4) = \frac{\phi(-r^{14}) \mathfrak{f}(r^{10}, r^{18})}
{r^5 \psi(r^{28}) \mathfrak{f}(-r^4, -r^{24})}$. -/
theorem thm_2_1_vi_root {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    1 / S3Root r + S3Root r =
      thetaPhi (-r ^ 14) * ramanujanTheta (r ^ 10) (r ^ 18) /
        (r ^ 5 * thetaPsi (r ^ 28) * ramanujanTheta (-r ^ 4) (-r ^ 24)) := by
  simpa using thetaQuot_pow_inv_add hr0 hr1 (k := 5) (l := 9) (by decide) (by decide)
    (S3Root_eq_ramanujanTheta_div hr1)

/-- Intermediate septic-product identity for the reciprocal-difference triple product over any
complete normed field `𝕜`: for $s \ne 0$ and $\lVert s \rVert < 1$,
$\prod_{i=1}^3 (1 / S_i(s^4) - S_i(s^4)) =
\frac{\phi(s^{14})^3 \psi(s^{14}) \chi(-s^2)}{s^9 \psi(s^{28})^3 f(-s^4)}$. -/
theorem thm_2_1_vii_intermediate_root {s : 𝕜} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (1 / S1Root s - S1Root s) * (1 / S2Root s - S2Root s) * (1 / S3Root s - S3Root s) =
      thetaPhi (s ^ 14) ^ 3 * thetaPsi (s ^ 14) * thetaChi (-s ^ 2) /
        (s ^ 9 * thetaPsi (s ^ 28) ^ 3 * thetaFNeg (s ^ 4)) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one_pos hs1 two_pos
  have hns2 : ‖-s ^ 2‖ < 1 := by simpa using hs2
  have hs4 : ‖s ^ 4‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  have hs28 : ‖s ^ 28‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  rw [thm_2_1_i_root hs0 hs1, thm_2_1_iii_root hs0 hs1, thm_2_1_v_root hs0 hs1]
  have hnum :
      ramanujanTheta (-s ^ 2) (-s ^ 26) * ramanujanTheta (-s ^ 6) (-s ^ 22) *
          ramanujanTheta (-s ^ 10) (-s ^ 18) =
        thetaChi (-s ^ 2) * thetaPsi (s ^ 14) * thetaFNeg (s ^ 28) ^ 2 := by
    have h := theta_septic_prod_odd hns2
    rw [show (-s ^ 2) ^ 13 = -s ^ 26 by ring, show (-s ^ 2) ^ 3 = -s ^ 6 by ring,
      show (-s ^ 2) ^ 11 = -s ^ 22 by ring, show (-s ^ 2) ^ 5 = -s ^ 10 by ring,
      show (-s ^ 2) ^ 9 = -s ^ 18 by ring, show -(-s ^ 2) ^ 7 = s ^ 14 by ring,
      show (-s ^ 2) ^ 14 = s ^ 28 by ring] at h
    exact h
  have hden :
      ramanujanTheta (-s ^ 12) (-s ^ 16) * ramanujanTheta (-s ^ 8) (-s ^ 20) *
          ramanujanTheta (-s ^ 4) (-s ^ 24) =
        thetaFNeg (s ^ 4) * thetaFNeg (s ^ 28) ^ 2 := by
    have h := theta_septic_prod_neg hs4
    rw [show -(s ^ 4) ^ 6 = -s ^ 24 by ring, show -(s ^ 4) ^ 2 = -s ^ 8 by ring,
      show -(s ^ 4) ^ 5 = -s ^ 20 by ring, show -(s ^ 4) ^ 3 = -s ^ 12 by ring,
      show -(s ^ 4) ^ 4 = -s ^ 16 by ring, show (s ^ 4) ^ 7 = s ^ 28 by ring] at h
    linear_combination h
  have hf_ne : thetaFNeg (s ^ 28) ≠ 0 := thetaFNeg_ne_zero hs28
  have hf4_ne : thetaFNeg (s ^ 4) ≠ 0 := thetaFNeg_ne_zero hs4
  have hpsi_ne : thetaPsi (s ^ 28) ≠ 0 := thetaPsi_ne_zero hs28
  have hcomb :
      thetaPhi (s ^ 14) * ramanujanTheta (-s ^ 2) (-s ^ 26) /
          (s * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 12) (-s ^ 16)) *
        (thetaPhi (s ^ 14) * ramanujanTheta (-s ^ 6) (-s ^ 22) /
          (s ^ 3 * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 8) (-s ^ 20))) *
        (thetaPhi (s ^ 14) * ramanujanTheta (-s ^ 10) (-s ^ 18) /
          (s ^ 5 * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 4) (-s ^ 24))) =
        thetaPhi (s ^ 14) ^ 3 *
          (ramanujanTheta (-s ^ 2) (-s ^ 26) * ramanujanTheta (-s ^ 6) (-s ^ 22) *
            ramanujanTheta (-s ^ 10) (-s ^ 18)) /
          (s ^ 9 * thetaPsi (s ^ 28) ^ 3 *
            (ramanujanTheta (-s ^ 12) (-s ^ 16) * ramanujanTheta (-s ^ 8) (-s ^ 20) *
              ramanujanTheta (-s ^ 4) (-s ^ 24))) := by
    ring
  rw [hcomb, hnum, hden]
  field_simp [hs0, hf_ne, hf4_ne, hpsi_ne]

/-- Reciprocal-difference triple-product identity for $S_1, S_2, S_3$ over any complete normed
field `𝕜`: for
$s \ne 0$ and $\lVert s \rVert < 1$,
$\prod_{i=1}^3 (1 / S_i(s^4) - S_i(s^4)) =
\frac{\phi(s^{14})^3 \psi(s^{14})}{s^9 \psi(s^{28})^3 \psi(s^2)}$. -/
theorem thm_2_1_vii_root {s : 𝕜} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (1 / S1Root s - S1Root s) * (1 / S2Root s - S2Root s) * (1 / S3Root s - S3Root s) =
      thetaPhi (s ^ 14) ^ 3 * thetaPsi (s ^ 14) /
        (s ^ 9 * thetaPsi (s ^ 28) ^ 3 * thetaPsi (s ^ 2)) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one_pos hs1 two_pos
  have hns2 : ‖-s ^ 2‖ < 1 := by simpa using hs2
  have hs4 : ‖s ^ 4‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  have hs28 : ‖s ^ 28‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  rw [thm_2_1_vii_intermediate_root hs0 hs1]
  have hrat : thetaFNeg (s ^ 4) = thetaPsi (s ^ 2) * thetaChi (-s ^ 2) := by
    have h := thetaFNeg_sq_div_thetaChi_neg hs2
    rw [show (s ^ 2) ^ 2 = s ^ 4 by ring] at h
    exact (div_eq_iff (thetaChi_ne_zero hns2)).mp h
  have hchi_ne : thetaChi (-s ^ 2) ≠ 0 := thetaChi_ne_zero hns2
  have hpsi2_ne : thetaPsi (s ^ 2) ≠ 0 := thetaPsi_ne_zero hs2
  have hpsi28_ne : thetaPsi (s ^ 28) ≠ 0 := thetaPsi_ne_zero hs28
  rw [hrat]
  field_simp [hs0, hchi_ne, hpsi2_ne, hpsi28_ne]

/-- Reciprocal-sum triple-product identity for $S_1, S_2, S_3$ over any complete normed field `𝕜`:
for $s \ne 0$ and $\lVert s \rVert < 1$,
$\prod_{i=1}^3 (1 / S_i(s^4) + S_i(s^4)) =
\frac{\phi(-s^{14})^3 \psi(-s^{14})}{s^9 \psi(s^{28})^3 \psi(-s^2)}$,
with denominator factor $\psi(-s^2)$. -/
theorem thm_2_1_viii_repaired_root {s : 𝕜} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (1 / S1Root s + S1Root s) * (1 / S2Root s + S2Root s) * (1 / S3Root s + S3Root s) =
      thetaPhi (-s ^ 14) ^ 3 * thetaPsi (-s ^ 14) /
        (s ^ 9 * thetaPsi (s ^ 28) ^ 3 * thetaPsi (-s ^ 2)) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one_pos hs1 two_pos
  have hns2 : ‖-s ^ 2‖ < 1 := by simpa using hs2
  have hs4 : ‖s ^ 4‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  have hs28 : ‖s ^ 28‖ < 1 := norm_pow_lt_one_pos hs1 (by decide)
  rw [thm_2_1_ii_root hs0 hs1, thm_2_1_iv_root hs0 hs1, thm_2_1_vi_root hs0 hs1]
  have hnum :
      ramanujanTheta (s ^ 2) (s ^ 26) * ramanujanTheta (s ^ 6) (s ^ 22) *
          ramanujanTheta (s ^ 10) (s ^ 18) =
        thetaChi (s ^ 2) * thetaPsi (-s ^ 14) * thetaFNeg (s ^ 28) ^ 2 := by
    have h := theta_septic_prod_odd hs2
    rw [show (s ^ 2) ^ 13 = s ^ 26 by ring, show (s ^ 2) ^ 3 = s ^ 6 by ring,
      show (s ^ 2) ^ 11 = s ^ 22 by ring, show (s ^ 2) ^ 5 = s ^ 10 by ring,
      show (s ^ 2) ^ 9 = s ^ 18 by ring, show -(s ^ 2) ^ 7 = -s ^ 14 by ring,
      show (s ^ 2) ^ 14 = s ^ 28 by ring] at h
    exact h
  have hden :
      ramanujanTheta (-s ^ 12) (-s ^ 16) * ramanujanTheta (-s ^ 8) (-s ^ 20) *
          ramanujanTheta (-s ^ 4) (-s ^ 24) =
        thetaFNeg (s ^ 4) * thetaFNeg (s ^ 28) ^ 2 := by
    have h := theta_septic_prod_neg hs4
    rw [show -(s ^ 4) ^ 6 = -s ^ 24 by ring, show -(s ^ 4) ^ 2 = -s ^ 8 by ring,
      show -(s ^ 4) ^ 5 = -s ^ 20 by ring, show -(s ^ 4) ^ 3 = -s ^ 12 by ring,
      show -(s ^ 4) ^ 4 = -s ^ 16 by ring, show (s ^ 4) ^ 7 = s ^ 28 by ring] at h
    linear_combination h
  have hrat : thetaFNeg (s ^ 4) = thetaPsi (-s ^ 2) * thetaChi (s ^ 2) := by
    have h := thetaFNeg_sq_div_thetaChi hs2
    rw [show (s ^ 2) ^ 2 = s ^ 4 by ring] at h
    exact (div_eq_iff (thetaChi_ne_zero hs2)).mp h
  have hf_ne : thetaFNeg (s ^ 28) ≠ 0 := thetaFNeg_ne_zero hs28
  have hchi_ne : thetaChi (s ^ 2) ≠ 0 := thetaChi_ne_zero hs2
  have hpsi_neg_ne : thetaPsi (-s ^ 2) ≠ 0 := thetaPsi_ne_zero hns2
  have hpsi28_ne : thetaPsi (s ^ 28) ≠ 0 := thetaPsi_ne_zero hs28
  have hcomb :
      thetaPhi (-s ^ 14) * ramanujanTheta (s ^ 2) (s ^ 26) /
          (s * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 12) (-s ^ 16)) *
        (thetaPhi (-s ^ 14) * ramanujanTheta (s ^ 6) (s ^ 22) /
          (s ^ 3 * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 8) (-s ^ 20))) *
        (thetaPhi (-s ^ 14) * ramanujanTheta (s ^ 10) (s ^ 18) /
          (s ^ 5 * thetaPsi (s ^ 28) * ramanujanTheta (-s ^ 4) (-s ^ 24))) =
        thetaPhi (-s ^ 14) ^ 3 *
          (ramanujanTheta (s ^ 2) (s ^ 26) * ramanujanTheta (s ^ 6) (s ^ 22) *
            ramanujanTheta (s ^ 10) (s ^ 18)) /
          (s ^ 9 * thetaPsi (s ^ 28) ^ 3 *
            (ramanujanTheta (-s ^ 12) (-s ^ 16) * ramanujanTheta (-s ^ 8) (-s ^ 20) *
              ramanujanTheta (-s ^ 4) (-s ^ 24))) := by
    ring
  rw [hcomb, hnum, hden, hrat]
  field_simp [hs0, hf_ne, hchi_ne, hpsi_neg_ne, hpsi28_ne]

end Theorem2_1_Root

/-! ### Theorem 2.1 Real Specializations and Literal-(viii) Counterexample -/

section Theorem2_1_Real

private lemma rpow_quarter_pow {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (x : ℝ)
    (hx : (n : ℝ) / 4 = x) : (q ^ (1 / 4 : ℝ)) ^ n = q ^ x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq, ← hx]
  ring_nf

private lemma rpow_quarter_pow_nat {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (q ^ (1 / 4 : ℝ)) ^ (4 * k) = q ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_natCast q k]
  congr 1; push_cast; ring

private lemma rpow_quarter_ne_zero {q : ℝ} (hq0 : 0 < q) : q ^ (1 / 4 : ℝ) ≠ 0 :=
  (Real.rpow_pos_of_pos hq0 _).ne'

private lemma norm_rpow_quarter_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ‖q ^ (1 / 4 : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
  exact Real.rpow_lt_one hq0.le hq1 (by norm_num)

private lemma sqrt_ne_zero_of_pos {q : ℝ} (hq0 : 0 < q) : Real.sqrt q ≠ 0 :=
  (Real.sqrt_pos.mpr hq0).ne'

private lemma norm_sqrt_lt_one {q : ℝ} (hq1 : q < 1) :
    ‖Real.sqrt q‖ < 1 := by
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg q)]
  exact (Real.sqrt_lt' one_pos).mpr (by simpa using hq1)

private lemma sqrt_pow_two_mul {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (Real.sqrt q) ^ (2 * k) = q ^ k := by
  rw [pow_mul, Real.sq_sqrt hq]

private lemma sqrt_pow_nine {q : ℝ} (hq : 0 ≤ q) :
    (Real.sqrt q) ^ 9 = q ^ (9 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

/-- Reciprocal-difference theta identity for `S1Real` over real $0 < q < 1$:
$1 / S_1(q) - S_1(q) = \frac{\phi(q^{7/2}) \mathfrak{f}(-q^{1/2}, -q^{13/2})}
{q^{1/4} \psi(q^7) \mathfrak{f}(-q^3, -q^4)}$. -/
theorem thm_2_1_i {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S1Real q - S1Real q =
      thetaPhi (q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (-q ^ (1 / 2 : ℝ)) (-q ^ (13 / 2 : ℝ)) /
        (q ^ (1 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q ^ 3) (-q ^ 4)) := by
  rw [S1Real_def, thm_2_1_i_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 2 (1 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 26 (13 / 2 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 12 = q ^ 3 from rpow_quarter_pow_nat hq0.le 3,
    show (q ^ (1 / 4 : ℝ)) ^ 16 = q ^ 4 from rpow_quarter_pow_nat hq0.le 4]

/-- Reciprocal-sum theta identity for `S1Real` over real $0 < q < 1$:
$1 / S_1(q) + S_1(q) = \frac{\phi(-q^{7/2}) \mathfrak{f}(q^{1/2}, q^{13/2})}
{q^{1/4} \psi(q^7) \mathfrak{f}(-q^3, -q^4)}$. -/
theorem thm_2_1_ii {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S1Real q + S1Real q =
      thetaPhi (-q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (q ^ (1 / 2 : ℝ)) (q ^ (13 / 2 : ℝ)) /
        (q ^ (1 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q ^ 3) (-q ^ 4)) := by
  rw [S1Real_def, thm_2_1_ii_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 2 (1 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 26 (13 / 2 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 12 = q ^ 3 from rpow_quarter_pow_nat hq0.le 3,
    show (q ^ (1 / 4 : ℝ)) ^ 16 = q ^ 4 from rpow_quarter_pow_nat hq0.le 4]

/-- Reciprocal-difference theta identity for `S2Real` over real $0 < q < 1$:
$1 / S_2(q) - S_2(q) = \frac{\phi(q^{7/2}) \mathfrak{f}(-q^{3/2}, -q^{11/2})}
{q^{3/4} \psi(q^7) \mathfrak{f}(-q^2, -q^5)}$. -/
theorem thm_2_1_iii {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S2Real q - S2Real q =
      thetaPhi (q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (-q ^ (3 / 2 : ℝ)) (-q ^ (11 / 2 : ℝ)) /
        (q ^ (3 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q ^ 2) (-q ^ 5)) := by
  rw [S2Real_def, thm_2_1_iii_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 6 (3 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 22 (11 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 3 (3 / 4 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 8 = q ^ 2 from rpow_quarter_pow_nat hq0.le 2,
    show (q ^ (1 / 4 : ℝ)) ^ 20 = q ^ 5 from rpow_quarter_pow_nat hq0.le 5]

/-- Reciprocal-sum theta identity for `S2Real` over real $0 < q < 1$:
$1 / S_2(q) + S_2(q) = \frac{\phi(-q^{7/2}) \mathfrak{f}(q^{3/2}, q^{11/2})}
{q^{3/4} \psi(q^7) \mathfrak{f}(-q^2, -q^5)}$. -/
theorem thm_2_1_iv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S2Real q + S2Real q =
      thetaPhi (-q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (q ^ (3 / 2 : ℝ)) (q ^ (11 / 2 : ℝ)) /
        (q ^ (3 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q ^ 2) (-q ^ 5)) := by
  rw [S2Real_def, thm_2_1_iv_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 6 (3 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 22 (11 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 3 (3 / 4 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 8 = q ^ 2 from rpow_quarter_pow_nat hq0.le 2,
    show (q ^ (1 / 4 : ℝ)) ^ 20 = q ^ 5 from rpow_quarter_pow_nat hq0.le 5]

/-- Reciprocal-difference theta identity for `S3Real` over real $0 < q < 1$:
$1 / S_3(q) - S_3(q) = \frac{\phi(q^{7/2}) \mathfrak{f}(-q^{5/2}, -q^{9/2})}
{q^{5/4} \psi(q^7) \mathfrak{f}(-q, -q^6)}$. -/
theorem thm_2_1_v {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S3Real q - S3Real q =
      thetaPhi (q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (-q ^ (5 / 2 : ℝ)) (-q ^ (9 / 2 : ℝ)) /
        (q ^ (5 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q) (-q ^ 6)) := by
  rw [S3Real_def, thm_2_1_v_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 10 (5 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 18 (9 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 5 (5 / 4 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 4 = q by simpa using rpow_quarter_pow_nat hq0.le 1,
    show (q ^ (1 / 4 : ℝ)) ^ 24 = q ^ 6 from rpow_quarter_pow_nat hq0.le 6]

/-- Reciprocal-sum theta identity for `S3Real` over real $0 < q < 1$:
$1 / S_3(q) + S_3(q) = \frac{\phi(-q^{7/2}) \mathfrak{f}(q^{5/2}, q^{9/2})}
{q^{5/4} \psi(q^7) \mathfrak{f}(-q, -q^6)}$. -/
theorem thm_2_1_vi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / S3Real q + S3Real q =
      thetaPhi (-q ^ (7 / 2 : ℝ)) *
          ramanujanTheta (q ^ (5 / 2 : ℝ)) (q ^ (9 / 2 : ℝ)) /
        (q ^ (5 / 4 : ℝ) * thetaPsi (q ^ 7) * ramanujanTheta (-q) (-q ^ 6)) := by
  rw [S3Real_def, thm_2_1_vi_root (rpow_quarter_ne_zero hq0) (norm_rpow_quarter_lt_one hq0 hq1),
    rpow_quarter_pow hq0.le 14 (7 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 10 (5 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 18 (9 / 2 : ℝ) (by norm_num),
    rpow_quarter_pow hq0.le 5 (5 / 4 : ℝ) (by norm_num),
    show (q ^ (1 / 4 : ℝ)) ^ 28 = q ^ 7 from rpow_quarter_pow_nat hq0.le 7,
    show (q ^ (1 / 4 : ℝ)) ^ 4 = q by simpa using rpow_quarter_pow_nat hq0.le 1,
    show (q ^ (1 / 4 : ℝ)) ^ 24 = q ^ 6 from rpow_quarter_pow_nat hq0.le 6]

/-- Reciprocal-difference triple-product identity for `S1Real`, `S2Real`, `S3Real` over real
$0 < q < 1$:
$\prod_{i=1}^3 (1 / S_i(q^2) - S_i(q^2)) =
\frac{\phi(q^7)^3 \psi(q^7)}{q^{9/2} \psi(q^{14})^3 \psi(q)}$. -/
theorem thm_2_1_vii {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 / S1Real (q ^ 2) - S1Real (q ^ 2)) *
        (1 / S2Real (q ^ 2) - S2Real (q ^ 2)) *
        (1 / S3Real (q ^ 2) - S3Real (q ^ 2)) =
      thetaPhi (q ^ 7) ^ 3 * thetaPsi (q ^ 7) /
        (q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi q) := by
  rw [S1Real_sq_eq_S1Root_sqrt hq0.le, S2Real_sq_eq_S2Root_sqrt hq0.le,
    S3Real_sq_eq_S3Root_sqrt hq0.le,
    thm_2_1_vii_root (sqrt_ne_zero_of_pos hq0) (norm_sqrt_lt_one hq1),
    show (Real.sqrt q) ^ 14 = q ^ 7 from sqrt_pow_two_mul hq0.le 7,
    sqrt_pow_nine hq0.le,
    show (Real.sqrt q) ^ 28 = q ^ 14 from sqrt_pow_two_mul hq0.le 14,
    Real.sq_sqrt hq0.le]

/-- Reciprocal-sum triple-product identity for `S1Real`, `S2Real`, `S3Real` over real
$0 < q < 1$:
$\prod_{i=1}^3 (1 / S_i(q^2) + S_i(q^2)) =
\frac{\phi(-q^7)^3 \psi(-q^7)}{q^{9/2} \psi(q^{14})^3 \psi(-q)}$,
with denominator factor $\psi(-q)$. -/
theorem thm_2_1_viii_repaired {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 / S1Real (q ^ 2) + S1Real (q ^ 2)) *
        (1 / S2Real (q ^ 2) + S2Real (q ^ 2)) *
        (1 / S3Real (q ^ 2) + S3Real (q ^ 2)) =
      thetaPhi (-q ^ 7) ^ 3 * thetaPsi (-q ^ 7) /
        (q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi (-q)) := by
  rw [S1Real_sq_eq_S1Root_sqrt hq0.le, S2Real_sq_eq_S2Root_sqrt hq0.le,
    S3Real_sq_eq_S3Root_sqrt hq0.le,
    thm_2_1_viii_repaired_root (sqrt_ne_zero_of_pos hq0) (norm_sqrt_lt_one hq1),
    show (Real.sqrt q) ^ 14 = q ^ 7 from sqrt_pow_two_mul hq0.le 7,
    sqrt_pow_nine hq0.le,
    show (Real.sqrt q) ^ 28 = q ^ 14 from sqrt_pow_two_mul hq0.le 14,
    Real.sq_sqrt hq0.le]

/-- Counterexample family showing that replacing $\psi(-q)$ by $\psi(q)$ in the denominator of
the reciprocal-sum triple-product identity fails for every real $0 < q < 1$. -/
theorem thm_2_1_viii_literal_false_for_all_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 / S1Real (q ^ 2) + S1Real (q ^ 2)) *
        (1 / S2Real (q ^ 2) + S2Real (q ^ 2)) *
        (1 / S3Real (q ^ 2) + S3Real (q ^ 2)) ≠
      thetaPhi (-q ^ 7) ^ 3 * thetaPsi (-q ^ 7) /
        (q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi q) := by
  rw [thm_2_1_viii_repaired hq0 hq1]
  intro heq
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hnqn : ‖-q‖ < 1 := by simpa using hqn
  have hnq7 : ‖-q ^ 7‖ < 1 := norm_neg_pow_lt_one_pos hqn (by decide)
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hqn (by decide)
  have hnum_ne : thetaPhi (-q ^ 7) ^ 3 * thetaPsi (-q ^ 7) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (thetaPhi_ne_zero hnq7)) (thetaPsi_ne_zero hnq7)
  have hbase_ne : q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hq0 _).ne' (pow_ne_zero 3 (thetaPsi_ne_zero hq14))
  have hpsi_neg_ne : thetaPsi (-q) ≠ 0 := thetaPsi_ne_zero hnqn
  have hpsi_pos_ne : thetaPsi q ≠ 0 := thetaPsi_ne_zero hqn
  have hden1_ne : q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi (-q) ≠ 0 :=
    mul_ne_zero hbase_ne hpsi_neg_ne
  have hden2_ne : q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi q ≠ 0 :=
    mul_ne_zero hbase_ne hpsi_pos_ne
  have hcross :
      thetaPhi (-q ^ 7) ^ 3 * thetaPsi (-q ^ 7) *
          (q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi q) =
        thetaPhi (-q ^ 7) ^ 3 * thetaPsi (-q ^ 7) *
          (q ^ (9 / 2 : ℝ) * thetaPsi (q ^ 14) ^ 3 * thetaPsi (-q)) := by
    rwa [div_eq_div_iff hden1_ne hden2_ne] at heq
  have hpsi_eq : thetaPsi q = thetaPsi (-q) := by
    have h1 := mul_left_cancel₀ hnum_ne hcross
    exact mul_left_cancel₀ hbase_ne h1
  exact (thetaPsi_neg_lt_thetaPsi hq0 hq1).ne hpsi_eq.symm

/-- Concrete counterexample at $q = 1 / 4$ showing that replacing $\psi(-q)$ by $\psi(q)$ in the
denominator of the reciprocal-sum triple-product identity fails. -/
theorem thm_2_1_viii_literal_false_at_one_fourth :
    (1 / S1Real ((1 / 4 : ℝ) ^ 2) + S1Real ((1 / 4 : ℝ) ^ 2)) *
        (1 / S2Real ((1 / 4 : ℝ) ^ 2) + S2Real ((1 / 4 : ℝ) ^ 2)) *
        (1 / S3Real ((1 / 4 : ℝ) ^ 2) + S3Real ((1 / 4 : ℝ) ^ 2)) ≠
      thetaPhi (-(1 / 4 : ℝ) ^ 7) ^ 3 * thetaPsi (-(1 / 4 : ℝ) ^ 7) /
        ((1 / 4 : ℝ) ^ (9 / 2 : ℝ) * thetaPsi ((1 / 4 : ℝ) ^ 14) ^ 3 *
          thetaPsi (1 / 4 : ℝ)) :=
  thm_2_1_viii_literal_false_for_all_pos (by norm_num) (by norm_num)

end Theorem2_1_Real

/-! ### Theorem 2.2 over General Complete Normed Fields -/

section Theorem2_2

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Reciprocal-difference theta identity for `V1` over any complete normed field `𝕜`: for $q \ne 0$
and
$\lVert q \rVert < 1$,
$1 / V_1(q) - V_1(q) = \frac{\phi(q^7) \mathfrak{f}(-q^6, -q^8)}
{q^3 \psi(q^{14}) \mathfrak{f}(-q, -q^{13})}$. -/
theorem thm_2_2_i {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V1 q - V1 q =
      thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 6) (-q ^ 8) /
        (q ^ 3 * thetaPsi (q ^ 14) * ramanujanTheta (-q) (-q ^ 13)) := by
  simpa [pow_one] using thetaQuot_pow_inv_sub hq0 hq1 (k := 3) (l := 4) (by decide) (by decide)
    (by simpa [pow_one] using V1_eq_ramanujanTheta_div hq1)

/-- Reciprocal-sum theta identity for `V1` over any complete normed field `𝕜`: for $q \ne 0$ and
$\lVert q \rVert < 1$,
$1 / V_1(q) + V_1(q) = \frac{\phi(-q^7) \mathfrak{f}(q^6, q^8)}
{q^3 \psi(q^{14}) \mathfrak{f}(-q, -q^{13})}$. -/
theorem thm_2_2_ii {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V1 q + V1 q =
      thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 6) (q ^ 8) /
        (q ^ 3 * thetaPsi (q ^ 14) * ramanujanTheta (-q) (-q ^ 13)) := by
  simpa [pow_one] using thetaQuot_pow_inv_add hq0 hq1 (k := 3) (l := 4) (by decide) (by decide)
    (by simpa [pow_one] using V1_eq_ramanujanTheta_div hq1)

/-- Reciprocal-difference theta identity for `V2` over any complete normed field `𝕜`: for $q \ne 0$
and
$\lVert q \rVert < 1$,
$1 / V_2(q) - V_2(q) = \frac{\phi(q^7) \mathfrak{f}(-q^4, -q^{10})}
{q^2 \psi(q^{14}) \mathfrak{f}(-q^3, -q^{11})}$. -/
theorem thm_2_2_iii {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V2 q - V2 q =
      thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 4) (-q ^ 10) /
        (q ^ 2 * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 3) (-q ^ 11)) := by
  simpa using thetaQuot_pow_inv_sub hq0 hq1 (k := 2) (l := 5) (by decide) (by decide)
    (V2_eq_ramanujanTheta_div hq1)

/-- Reciprocal-sum theta identity for `V2` over any complete normed field `𝕜`: for $q \ne 0$ and
$\lVert q \rVert < 1$,
$1 / V_2(q) + V_2(q) = \frac{\phi(-q^7) \mathfrak{f}(q^4, q^{10})}
{q^2 \psi(q^{14}) \mathfrak{f}(-q^3, -q^{11})}$. -/
theorem thm_2_2_iv {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V2 q + V2 q =
      thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 4) (q ^ 10) /
        (q ^ 2 * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 3) (-q ^ 11)) := by
  simpa using thetaQuot_pow_inv_add hq0 hq1 (k := 2) (l := 5) (by decide) (by decide)
    (V2_eq_ramanujanTheta_div hq1)

/-- Reciprocal-difference theta identity for `V3` over any complete normed field `𝕜`: for $q \ne 0$
and
$\lVert q \rVert < 1$,
$1 / V_3(q) - V_3(q) = \frac{\phi(q^7) \mathfrak{f}(-q^2, -q^{12})}
{q \psi(q^{14}) \mathfrak{f}(-q^5, -q^9)}$. -/
theorem thm_2_2_v {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V3 q - V3 q =
      thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 2) (-q ^ 12) /
        (q * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 5) (-q ^ 9)) := by
  simpa [pow_one] using thetaQuot_pow_inv_sub hq0 hq1 (k := 1) (l := 6) (by decide) (by decide)
    (by simpa [pow_one] using V3_eq_ramanujanTheta_div hq1)

/-- Reciprocal-sum theta identity for `V3` over any complete normed field `𝕜`: for $q \ne 0$ and
$\lVert q \rVert < 1$,
$1 / V_3(q) + V_3(q) = \frac{\phi(-q^7) \mathfrak{f}(q^2, q^{12})}
{q \psi(q^{14}) \mathfrak{f}(-q^5, -q^9)}$. -/
theorem thm_2_2_vi {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / V3 q + V3 q =
      thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 2) (q ^ 12) /
        (q * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 5) (-q ^ 9)) := by
  simpa [pow_one] using thetaQuot_pow_inv_add hq0 hq1 (k := 1) (l := 6) (by decide) (by decide)
    (by simpa [pow_one] using V3_eq_ramanujanTheta_div hq1)

/-- Reciprocal-difference triple-product identity for `V1`, `V2`, `V3` over any complete normed
field `𝕜`: for $q \ne 0$ and
$\lVert q \rVert < 1$,
$\prod_{i=1}^3 (1 / V_i(q) - V_i(q)) =
\frac{\phi(q^7)^3 \psi(q)}{q^6 \psi(q^{14})^3 \psi(q^7)}$. -/
theorem thm_2_2_vii {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (1 / V1 q - V1 q) * (1 / V2 q - V2 q) * (1 / V3 q - V3 q) =
      thetaPhi (q ^ 7) ^ 3 * thetaPsi q /
        (q ^ 6 * thetaPsi (q ^ 14) ^ 3 * thetaPsi (q ^ 7)) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq1
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq1 two_pos
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_pos hq1 (by decide)
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hq1 (by decide)
  rw [thm_2_2_i hq0 hq1, thm_2_2_iii hq0 hq1, thm_2_2_v hq0 hq1]
  have hnum :
      ramanujanTheta (-q ^ 6) (-q ^ 8) * ramanujanTheta (-q ^ 4) (-q ^ 10) *
          ramanujanTheta (-q ^ 2) (-q ^ 12) =
        thetaFNeg (q ^ 2) * thetaFNeg (q ^ 14) ^ 2 := by
    have h := theta_septic_prod_neg hq2
    rw [show -(q ^ 2) ^ 6 = -q ^ 12 by ring, show -(q ^ 2) ^ 2 = -q ^ 4 by ring,
      show -(q ^ 2) ^ 5 = -q ^ 10 by ring, show -(q ^ 2) ^ 3 = -q ^ 6 by ring,
      show -(q ^ 2) ^ 4 = -q ^ 8 by ring, show (q ^ 2) ^ 7 = q ^ 14 by ring] at h
    linear_combination h
  have hden :
      ramanujanTheta (-q) (-q ^ 13) * ramanujanTheta (-q ^ 3) (-q ^ 11) *
          ramanujanTheta (-q ^ 5) (-q ^ 9) =
        thetaChi (-q) * thetaPsi (q ^ 7) * thetaFNeg (q ^ 14) ^ 2 := by
    have h := theta_septic_prod_odd hnq
    rw [show (-q) ^ 13 = -q ^ 13 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
      show (-q) ^ 11 = -q ^ 11 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
      show (-q) ^ 9 = -q ^ 9 by ring, show -(-q) ^ 7 = q ^ 7 by ring,
      show (-q) ^ 14 = q ^ 14 by ring] at h
    exact h
  have hrat : thetaFNeg (q ^ 2) = thetaPsi q * thetaChi (-q) :=
    (div_eq_iff (thetaChi_ne_zero hnq)).mp (thetaFNeg_sq_div_thetaChi_neg hq1)
  have hf_ne : thetaFNeg (q ^ 14) ≠ 0 := thetaFNeg_ne_zero hq14
  have hchi_ne : thetaChi (-q) ≠ 0 := thetaChi_ne_zero hnq
  have hpsi7_ne : thetaPsi (q ^ 7) ≠ 0 := thetaPsi_ne_zero hq7
  have hpsi14_ne : thetaPsi (q ^ 14) ≠ 0 := thetaPsi_ne_zero hq14
  have hcomb :
      thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 6) (-q ^ 8) /
          (q ^ 3 * thetaPsi (q ^ 14) * ramanujanTheta (-q) (-q ^ 13)) *
        (thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 4) (-q ^ 10) /
          (q ^ 2 * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 3) (-q ^ 11))) *
        (thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 2) (-q ^ 12) /
          (q * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 5) (-q ^ 9))) =
        thetaPhi (q ^ 7) ^ 3 *
          (ramanujanTheta (-q ^ 6) (-q ^ 8) * ramanujanTheta (-q ^ 4) (-q ^ 10) *
            ramanujanTheta (-q ^ 2) (-q ^ 12)) /
          (q ^ 6 * thetaPsi (q ^ 14) ^ 3 *
            (ramanujanTheta (-q) (-q ^ 13) * ramanujanTheta (-q ^ 3) (-q ^ 11) *
              ramanujanTheta (-q ^ 5) (-q ^ 9))) := by
    ring
  rw [hcomb, hnum, hden, hrat]
  field_simp [hq0, hf_ne, hchi_ne, hpsi7_ne, hpsi14_ne]

/-- Reciprocal-sum triple-product identity for `V1`, `V2`, `V3` over any complete normed field `𝕜`:
for $q \ne 0$ and
$\lVert q \rVert < 1$,
$\prod_{i=1}^3 (1 / V_i(q) + V_i(q)) =
\frac{\phi(-q^7)^3 \phi(-q^{14})}{q^6 \psi(q^{14})^3 \psi(q^7) \chi(-q^2) \chi(-q)}$. -/
theorem thm_2_2_viii {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (1 / V1 q + V1 q) * (1 / V2 q + V2 q) * (1 / V3 q + V3 q) =
      thetaPhi (-q ^ 7) ^ 3 * thetaPhi (-q ^ 14) /
        (q ^ 6 * thetaPsi (q ^ 14) ^ 3 * thetaPsi (q ^ 7) *
          thetaChi (-q ^ 2) * thetaChi (-q)) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq1
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq1 two_pos
  have hnq2 : ‖-q ^ 2‖ < 1 := by simpa using hq2
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_pos hq1 (by decide)
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hq1 (by decide)
  rw [thm_2_2_ii hq0 hq1, thm_2_2_iv hq0 hq1, thm_2_2_vi hq0 hq1]
  have hnum :
      ramanujanTheta (q ^ 6) (q ^ 8) * ramanujanTheta (q ^ 4) (q ^ 10) *
          ramanujanTheta (q ^ 2) (q ^ 12) =
        thetaFNeg (q ^ 14) ^ 2 * thetaPhi (-q ^ 14) / thetaChi (-q ^ 2) := by
    have h := theta_septic_prod_pos hq2
    rw [show (q ^ 2) ^ 6 = q ^ 12 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (q ^ 2) ^ 5 = q ^ 10 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring,
      show (q ^ 2) ^ 4 = q ^ 8 by ring, show (q ^ 2) ^ 7 = q ^ 14 by ring] at h
    linear_combination h
  have hden :
      ramanujanTheta (-q) (-q ^ 13) * ramanujanTheta (-q ^ 3) (-q ^ 11) *
          ramanujanTheta (-q ^ 5) (-q ^ 9) =
        thetaChi (-q) * thetaPsi (q ^ 7) * thetaFNeg (q ^ 14) ^ 2 := by
    have h := theta_septic_prod_odd hnq
    rw [show (-q) ^ 13 = -q ^ 13 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
      show (-q) ^ 11 = -q ^ 11 by ring, show (-q) ^ 5 = -q ^ 5 by ring,
      show (-q) ^ 9 = -q ^ 9 by ring, show -(-q) ^ 7 = q ^ 7 by ring,
      show (-q) ^ 14 = q ^ 14 by ring] at h
    exact h
  have hf_ne : thetaFNeg (q ^ 14) ≠ 0 := thetaFNeg_ne_zero hq14
  have hchi_ne : thetaChi (-q) ≠ 0 := thetaChi_ne_zero hnq
  have hchi2_ne : thetaChi (-q ^ 2) ≠ 0 := thetaChi_ne_zero hnq2
  have hpsi7_ne : thetaPsi (q ^ 7) ≠ 0 := thetaPsi_ne_zero hq7
  have hpsi14_ne : thetaPsi (q ^ 14) ≠ 0 := thetaPsi_ne_zero hq14
  have hcomb :
      thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 6) (q ^ 8) /
          (q ^ 3 * thetaPsi (q ^ 14) * ramanujanTheta (-q) (-q ^ 13)) *
        (thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 4) (q ^ 10) /
          (q ^ 2 * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 3) (-q ^ 11))) *
        (thetaPhi (-q ^ 7) * ramanujanTheta (q ^ 2) (q ^ 12) /
          (q * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 5) (-q ^ 9))) =
        thetaPhi (-q ^ 7) ^ 3 *
          (ramanujanTheta (q ^ 6) (q ^ 8) * ramanujanTheta (q ^ 4) (q ^ 10) *
            ramanujanTheta (q ^ 2) (q ^ 12)) /
          (q ^ 6 * thetaPsi (q ^ 14) ^ 3 *
            (ramanujanTheta (-q) (-q ^ 13) * ramanujanTheta (-q ^ 3) (-q ^ 11) *
              ramanujanTheta (-q ^ 5) (-q ^ 9))) := by
    ring
  rw [hcomb, hnum, hden]
  field_simp [hq0, hf_ne, hchi_ne, hchi2_ne, hpsi7_ne, hpsi14_ne]

end Theorem2_2

/-! ### Theorem 2.3 over General Complete Normed Fields -/

section Theorem2_3

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Base product identity $V_1(q) V_1(-q) = -V_1(q^2)$ for $\lVert q \rVert < 1$. -/
theorem V1_mul_V1_neg {q : 𝕜} (hq : ‖q‖ < 1) : V1 q * V1 (-q) = -V1 (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq28 : ‖q ^ 28‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hnq28 : ‖-q ^ 28‖ < 1 := by simpa using hq28
  rw [V1_eq_ramanujanTheta_div hq, V1_eq_ramanujanTheta_div hnq, V1_eq_ramanujanTheta_div hq2,
    neg_neg, show -(-q) ^ 27 = q ^ 27 by ring, show -(-q) ^ 13 = q ^ 13 by ring,
    show -(-q) ^ 15 = q ^ 15 by ring, show (-q) ^ 3 = -q ^ 3 by ring,
    show -(q ^ 2) ^ 27 = -q ^ 54 by ring, show -(q ^ 2) ^ 13 = -q ^ 26 by ring,
    show -(q ^ 2) ^ 15 = -q ^ 30 by ring, show (q ^ 2) ^ 3 = q ^ 6 by ring]
  have hnum : ramanujanTheta q (q ^ 27) * ramanujanTheta (-q) (-q ^ 27) =
      ramanujanTheta (-q ^ 2) (-q ^ 54) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q) (b := q ^ 27)
      (by rwa [show q * q ^ 27 = q ^ 28 by ring])
    rwa [show -(q ^ 27) ^ 2 = -q ^ 54 by ring, show -q * q ^ 27 = -q ^ 28 by ring] at h
  have hden : ramanujanTheta (q ^ 13) (q ^ 15) * ramanujanTheta (-q ^ 13) (-q ^ 15) =
      ramanujanTheta (-q ^ 26) (-q ^ 30) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q ^ 13) (b := q ^ 15)
      (by rwa [show q ^ 13 * q ^ 15 = q ^ 28 by ring])
    rwa [show -(q ^ 13) ^ 2 = -q ^ 26 by ring, show -(q ^ 15) ^ 2 = -q ^ 30 by ring,
      show -q ^ 13 * q ^ 15 = -q ^ 28 by ring] at h
  have hphi_ne : thetaPhi (-q ^ 28) ≠ 0 := thetaPhi_ne_zero hnq28
  have hd_ne : ramanujanTheta (-q ^ 26) (-q ^ 30) ≠ 0 :=
    ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hq (by decide))
      (norm_neg_pow_lt_one_pos hq (by decide))
  have hcomb :
      q ^ 3 * ramanujanTheta (-q) (-q ^ 27) / ramanujanTheta (-q ^ 13) (-q ^ 15) *
        (-q ^ 3 * ramanujanTheta q (q ^ 27) / ramanujanTheta (q ^ 13) (q ^ 15)) =
        -(q ^ 6 * (ramanujanTheta q (q ^ 27) * ramanujanTheta (-q) (-q ^ 27)) /
          (ramanujanTheta (q ^ 13) (q ^ 15) * ramanujanTheta (-q ^ 13) (-q ^ 15))) := by
    ring
  rw [hcomb, hnum, hden]
  field_simp [hphi_ne, hd_ne]

/-- Base product identity $V_2(q) V_2(-q) = V_2(q^2)$ for $\lVert q \rVert < 1$. -/
theorem V2_mul_V2_neg {q : 𝕜} (hq : ‖q‖ < 1) : V2 q * V2 (-q) = V2 (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq28 : ‖q ^ 28‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hnq28 : ‖-q ^ 28‖ < 1 := by simpa using hq28
  rw [V2_eq_ramanujanTheta_div hq, V2_eq_ramanujanTheta_div hnq, V2_eq_ramanujanTheta_div hq2,
    show -(-q) ^ 3 = q ^ 3 by ring, show -(-q) ^ 25 = q ^ 25 by ring,
    show -(-q) ^ 11 = q ^ 11 by ring, show -(-q) ^ 17 = q ^ 17 by ring,
    show (-q) ^ 2 = q ^ 2 by ring, show -(q ^ 2) ^ 3 = -q ^ 6 by ring,
    show -(q ^ 2) ^ 25 = -q ^ 50 by ring, show -(q ^ 2) ^ 11 = -q ^ 22 by ring,
    show -(q ^ 2) ^ 17 = -q ^ 34 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  have hnum : ramanujanTheta (q ^ 3) (q ^ 25) * ramanujanTheta (-q ^ 3) (-q ^ 25) =
      ramanujanTheta (-q ^ 6) (-q ^ 50) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q ^ 3) (b := q ^ 25)
      (by rwa [show q ^ 3 * q ^ 25 = q ^ 28 by ring])
    rwa [show -(q ^ 3) ^ 2 = -q ^ 6 by ring, show -(q ^ 25) ^ 2 = -q ^ 50 by ring,
      show -q ^ 3 * q ^ 25 = -q ^ 28 by ring] at h
  have hden : ramanujanTheta (q ^ 11) (q ^ 17) * ramanujanTheta (-q ^ 11) (-q ^ 17) =
      ramanujanTheta (-q ^ 22) (-q ^ 34) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q ^ 11) (b := q ^ 17)
      (by rwa [show q ^ 11 * q ^ 17 = q ^ 28 by ring])
    rwa [show -(q ^ 11) ^ 2 = -q ^ 22 by ring, show -(q ^ 17) ^ 2 = -q ^ 34 by ring,
      show -q ^ 11 * q ^ 17 = -q ^ 28 by ring] at h
  have hphi_ne : thetaPhi (-q ^ 28) ≠ 0 := thetaPhi_ne_zero hnq28
  have hd_ne : ramanujanTheta (-q ^ 22) (-q ^ 34) ≠ 0 :=
    ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hq (by decide))
      (norm_neg_pow_lt_one_pos hq (by decide))
  have hcomb :
      q ^ 2 * ramanujanTheta (-q ^ 3) (-q ^ 25) / ramanujanTheta (-q ^ 11) (-q ^ 17) *
        (q ^ 2 * ramanujanTheta (q ^ 3) (q ^ 25) / ramanujanTheta (q ^ 11) (q ^ 17)) =
        q ^ 4 * (ramanujanTheta (q ^ 3) (q ^ 25) * ramanujanTheta (-q ^ 3) (-q ^ 25)) /
          (ramanujanTheta (q ^ 11) (q ^ 17) * ramanujanTheta (-q ^ 11) (-q ^ 17)) := by
    ring
  rw [hcomb, hnum, hden]
  field_simp [hphi_ne, hd_ne]

/-- Base product identity $V_3(q) V_3(-q) = -V_3(q^2)$ for $\lVert q \rVert < 1$. -/
theorem V3_mul_V3_neg {q : 𝕜} (hq : ‖q‖ < 1) : V3 q * V3 (-q) = -V3 (q ^ 2) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq28 : ‖q ^ 28‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hnq28 : ‖-q ^ 28‖ < 1 := by simpa using hq28
  rw [V3_eq_ramanujanTheta_div hq, V3_eq_ramanujanTheta_div hnq, V3_eq_ramanujanTheta_div hq2,
    show -(-q) ^ 5 = q ^ 5 by ring, show -(-q) ^ 23 = q ^ 23 by ring,
    show -(-q) ^ 9 = q ^ 9 by ring, show -(-q) ^ 19 = q ^ 19 by ring,
    show -(q ^ 2) ^ 5 = -q ^ 10 by ring, show -(q ^ 2) ^ 23 = -q ^ 46 by ring,
    show -(q ^ 2) ^ 9 = -q ^ 18 by ring, show -(q ^ 2) ^ 19 = -q ^ 38 by ring]
  have hnum : ramanujanTheta (q ^ 5) (q ^ 23) * ramanujanTheta (-q ^ 5) (-q ^ 23) =
      ramanujanTheta (-q ^ 10) (-q ^ 46) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q ^ 5) (b := q ^ 23)
      (by rwa [show q ^ 5 * q ^ 23 = q ^ 28 by ring])
    rwa [show -(q ^ 5) ^ 2 = -q ^ 10 by ring, show -(q ^ 23) ^ 2 = -q ^ 46 by ring,
      show -q ^ 5 * q ^ 23 = -q ^ 28 by ring] at h
  have hden : ramanujanTheta (q ^ 9) (q ^ 19) * ramanujanTheta (-q ^ 9) (-q ^ 19) =
      ramanujanTheta (-q ^ 18) (-q ^ 38) * thetaPhi (-q ^ 28) := by
    have h := ramanujanTheta_mul_neg (a := q ^ 9) (b := q ^ 19)
      (by rwa [show q ^ 9 * q ^ 19 = q ^ 28 by ring])
    rwa [show -(q ^ 9) ^ 2 = -q ^ 18 by ring, show -(q ^ 19) ^ 2 = -q ^ 38 by ring,
      show -q ^ 9 * q ^ 19 = -q ^ 28 by ring] at h
  have hphi_ne : thetaPhi (-q ^ 28) ≠ 0 := thetaPhi_ne_zero hnq28
  have hd_ne : ramanujanTheta (-q ^ 18) (-q ^ 38) ≠ 0 :=
    ramanujanTheta_ne_zero (norm_neg_pow_lt_one_pos hq (by decide))
      (norm_neg_pow_lt_one_pos hq (by decide))
  have hcomb :
      q * ramanujanTheta (-q ^ 5) (-q ^ 23) / ramanujanTheta (-q ^ 9) (-q ^ 19) *
        (-q * ramanujanTheta (q ^ 5) (q ^ 23) / ramanujanTheta (q ^ 9) (q ^ 19)) =
        -(q ^ 2 * (ramanujanTheta (q ^ 5) (q ^ 23) * ramanujanTheta (-q ^ 5) (-q ^ 23)) /
          (ramanujanTheta (q ^ 9) (q ^ 19) * ramanujanTheta (-q ^ 9) (-q ^ 19))) := by
    ring
  rw [hcomb, hnum, hden]
  field_simp [hphi_ne, hd_ne]

/-- Power product identity for `V1` over any complete normed field `𝕜`: for $\lVert q \rVert < 1$
and $n \in \mathbb{N}$, $V_1(q)^n V_1(-q)^n = V_1(q^2)^n$ if $n$ is even and $-V_1(q^2)^n$ if
$n$ is odd. -/
theorem thm_2_3_i {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    V1 q ^ n * V1 (-q) ^ n = if Even n then V1 (q ^ 2) ^ n else -V1 (q ^ 2) ^ n := by
  rw [← mul_pow, V1_mul_V1_neg hq]
  split_ifs with h
  · exact h.neg_pow _
  · exact (Nat.not_even_iff_odd.mp h).neg_pow _

/-- Even-exponent product identity $V_1(q)^n V_1(-q)^n = V_1(q^2)^n$ for $n \equiv 0 \pmod{2}$. -/
theorem thm_2_3_i_even {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n % 2 = 0) :
    V1 q ^ n * V1 (-q) ^ n = V1 (q ^ 2) ^ n := by
  rw [thm_2_3_i hq n]
  simp only [Nat.even_iff, hn, ↓reduceIte]

/-- Odd-exponent product identity $V_1(q)^n V_1(-q)^n = -V_1(q^2)^n$ for $n \equiv 1 \pmod{2}$. -/
theorem thm_2_3_i_odd {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n % 2 = 1) :
    V1 q ^ n * V1 (-q) ^ n = -V1 (q ^ 2) ^ n := by
  rw [thm_2_3_i hq n]
  have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
  simp only [hodd, ↓reduceIte]

/-- Power product identity for `V2` over any complete normed field `𝕜`: for $\lVert q \rVert < 1$
and $n \in \mathbb{N}$, $V_2(q)^n V_2(-q)^n = V_2(q^2)^n$. -/
theorem thm_2_3_ii {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    V2 q ^ n * V2 (-q) ^ n = V2 (q ^ 2) ^ n := by
  rw [← mul_pow, V2_mul_V2_neg hq]

/-- Power product identity for `V3` over any complete normed field `𝕜`: for $\lVert q \rVert < 1$
and $n \in \mathbb{N}$, $V_3(q)^n V_3(-q)^n = V_3(q^2)^n$ if $n$ is even and $-V_3(q^2)^n$ if
$n$ is odd. -/
theorem thm_2_3_iii {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    V3 q ^ n * V3 (-q) ^ n = if Even n then V3 (q ^ 2) ^ n else -V3 (q ^ 2) ^ n := by
  rw [← mul_pow, V3_mul_V3_neg hq]
  split_ifs with h
  · exact h.neg_pow _
  · exact (Nat.not_even_iff_odd.mp h).neg_pow _

/-- Even-exponent product identity $V_3(q)^n V_3(-q)^n = V_3(q^2)^n$ for $n \equiv 0 \pmod{2}$. -/
theorem thm_2_3_iii_even {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n % 2 = 0) :
    V3 q ^ n * V3 (-q) ^ n = V3 (q ^ 2) ^ n := by
  rw [thm_2_3_iii hq n]
  simp only [Nat.even_iff, hn, ↓reduceIte]

/-- Odd-exponent product identity $V_3(q)^n V_3(-q)^n = -V_3(q^2)^n$ for $n \equiv 1 \pmod{2}$. -/
theorem thm_2_3_iii_odd {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n % 2 = 1) :
    V3 q ^ n * V3 (-q) ^ n = -V3 (q ^ 2) ^ n := by
  rw [thm_2_3_iii hq n]
  have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
  simp only [hodd, ↓reduceIte]

end Theorem2_3

end Papers.arxiv_2305_14988
