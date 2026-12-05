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

public import Papers.arxiv_2305_14988.PartitionsBasic
public import Papers.arxiv_2305_14988.ThetaIdentities

/-!
# Colored Partition Identities of Order Twenty-Eight

This module formalizes the modulo-$28$ colored partition identities of Section 3 ("Some
partition-theoretic results", lines 298--357 of `main.tex`) of Shraddha Rajkhowa and Nipen Saikia,
*Some Identities of Ramanujan's $q$-Continued Fractions of Order Fourteen and Twenty-Eight, and
Vanishing Coefficients* (`arXiv:2305.14988v1`), deriving the generating-function identities
directly from the Section 2 theta-function identities `thm_2_1_i_root` and `thm_2_2_i` under
standard Lean axioms.

## Main declarations

- **First modulo-$28$ colored partition identity (`C1`, `C2`, `C3`)**:
  `Papers.arxiv_2305_14988.c1Weight`, `Papers.arxiv_2305_14988.c2Weight`,
  `Papers.arxiv_2305_14988.c3Weight`, `Papers.arxiv_2305_14988.C1`,
  `Papers.arxiv_2305_14988.C2`, `Papers.arxiv_2305_14988.C3`,
  `Papers.arxiv_2305_14988.c1LiteralWeight`, `Papers.arxiv_2305_14988.c2LiteralWeight`,
  `Papers.arxiv_2305_14988.C1Literal`, `Papers.arxiv_2305_14988.C2Literal`,
  `Papers.arxiv_2305_14988.qPochhammerPair_order14_quotient_sub_eq_zero`,
  `Papers.arxiv_2305_14988.qPochhammerPair_c1_c2_c3_gf_eq_zero`,
  `Papers.arxiv_2305_14988.tsum_C1_mul_pow`, `Papers.arxiv_2305_14988.tsum_C2_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_C3_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_C1_sub_C2_sub_C3_eq_zero`,
  `Papers.arxiv_2305_14988.C1_eq_C2_add_C3`,
  `Papers.arxiv_2305_14988.C1_sub_C2_sub_C3_eq_zero`,
  `Papers.arxiv_2305_14988.C1Literal_eq_C1_of_lt`,
  `Papers.arxiv_2305_14988.C2Literal_eq_C2_of_lt`,
  `Papers.arxiv_2305_14988.C1_seven`, `Papers.arxiv_2305_14988.C2_six`,
  `Papers.arxiv_2305_14988.C3_seven`,
  `Papers.arxiv_2305_14988.C1Literal_fourteen_sub_C2Literal_sub_C3`,
  `Papers.arxiv_2305_14988.C1Literal_fourteen_sub_ne_zero`.
- **Second modulo-$28$ colored partition identity (`D1`, `D2`, `D3`)**:
  `Papers.arxiv_2305_14988.d1Weight`, `Papers.arxiv_2305_14988.d2Weight`,
  `Papers.arxiv_2305_14988.d3Weight`, `Papers.arxiv_2305_14988.D1`,
  `Papers.arxiv_2305_14988.D2`, `Papers.arxiv_2305_14988.D3`,
  `Papers.arxiv_2305_14988.d1LiteralWeight`, `Papers.arxiv_2305_14988.d2LiteralWeight`,
  `Papers.arxiv_2305_14988.D1Literal`, `Papers.arxiv_2305_14988.D2Literal`,
  `Papers.arxiv_2305_14988.qPochhammerPair_d1_d2_d3_gf_eq_zero`,
  `Papers.arxiv_2305_14988.tsum_D1_mul_pow`, `Papers.arxiv_2305_14988.tsum_D2_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_D3_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_D1_sub_D2_sub_D3_eq_zero`,
  `Papers.arxiv_2305_14988.D1_eq_D3_of_lt_six`,
  `Papers.arxiv_2305_14988.D1_eq_D2_add_D3`,
  `Papers.arxiv_2305_14988.D1_sub_D2_sub_D3_eq_zero`,
  `Papers.arxiv_2305_14988.D1Literal_eq_D1_of_lt`,
  `Papers.arxiv_2305_14988.D2Literal_eq_D2_of_lt`,
  `Papers.arxiv_2305_14988.D1_six`, `Papers.arxiv_2305_14988.D3_six`,
  `Papers.arxiv_2305_14988.D1Literal_fourteen_sub_D2Literal_sub_D3`,
  `Papers.arxiv_2305_14988.D1Literal_fourteen_sub_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2305.14988v1`), Section 3 (lines 298--357):
  - Theorem 3.1 (`\label{y2}`, `\eqref{y3}`, `\eqref{y4}`, `\eqref{y5}`, Table 1):
    `c1Weight`, `c2Weight`, `c3Weight`, `C1`, `C2`, `C3`,
    `qPochhammerPair_order14_quotient_sub_eq_zero`, `qPochhammerPair_c1_c2_c3_gf_eq_zero`,
    `tsum_C1_sub_C2_sub_C3_eq_zero`, `C1_sub_C2_sub_C3_eq_zero`, `C1_eq_C2_add_C3`,
    `C1_seven`, `C2_six`, `C3_seven`, `C1Literal_seven_sub_C2Literal_six_sub_C3_seven`.
  - Theorem 3.2 (`\label{y12}`, `\eqref{y13}`, `\eqref{y14}`, Table 2):
    `d1Weight`, `d2Weight`, `d3Weight`, `D1`, `D2`, `D3`,
    `qPochhammerPair_d1_d2_d3_gf_eq_zero`, `tsum_D1_sub_D2_sub_D3_eq_zero`,
    `D1_eq_D3_of_lt_six`, `D1_sub_D2_sub_D3_eq_zero`, `D1_eq_D2_add_D3`,
    `D1_six`, `D3_six`, `D1Literal_six_sub_D2Literal_zero_sub_D3_six`.

## Formalization Notes

In `arXiv:2305.14988v1`, the paired notation $(q^{r\pm}; q^t)_\infty := (q^r, q^{t-r}; q^t)_\infty$
at the self-inverse residue $r = 14$, $t = 28$ evaluates to $(q^{14}; q^{28})_\infty^2$, so the
generating-function factors $(q^{14\pm}; q^{28})_\infty^2$ in `\eqref{y4}` and `\eqref{y13}` equal
$(q^{14}; q^{28})_\infty^4$ and assign four colors (not two) to parts congruent to
$14 \pmod{28}$. Under the literal two-color wording of Theorem 3.1 (`C1Literal`, `C2Literal`) and
Theorem 3.2 (`D1Literal`, `D2Literal`), both identities hold for $n < 14$
(`C1Literal_sub_C2Literal_sub_C3_eq_zero_of_lt`, `D1Literal_sub_D2Literal_sub_D3_eq_zero_of_lt`)
and fail first at $n = 14$: `C1Literal 14 - C2Literal 13 - C3 14 = 9 - 4 - 7 = -2`
(`C1Literal_fourteen_sub_C2Literal_sub_C3`) and
`D1Literal 14 - D2Literal 8 - D3 14 = 37 - 1 - 38 = -2`
(`D1Literal_fourteen_sub_D2Literal_sub_D3`), whereas with four colors on $14 \pmod{28}$ we have
`C1 14 = 11 = 4 + 7` and `D1 14 = 39 = 1 + 38`, and both identities hold for all $n \ge 1$ and
$n \ge 6$ respectively. Note also a minor typographical slip in line 304 of `main.tex`, where
$(q^{14\pm}, q^{48})_\infty^2$ is written for $(q^{14\pm}; q^{28})_\infty^2$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_14988

open scoped BigOperators

/-! ### Analytic bridge from Section 2 theta identities to modulo-$28$ $q$-Pochhammer pairs -/

section ThetaToPartitionGF

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammerInf_fourteen_mul_sub {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {r : ℕ} (hr : r ≤ 14) :
    TauCeti.qPochhammerInf (q ^ r) (q ^ 14) * TauCeti.qPochhammerInf (q ^ (14 - r)) (q ^ 14) =
      qPochhammerPair q r 28 * qPochhammerPair q (14 - r) 28 := by
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hev1 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ r) hq14
  have hev2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ (14 - r)) hq14
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring, ← pow_add,
    show r + 14 = 28 - (14 - r) by omega] at hev1
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring, ← pow_add, show 14 - r + 14 = 28 - r by omega] at hev2
  rw [hev1, hev2, qPochhammerPair_def, qPochhammerPair_def]; ring

private lemma ramanujanTheta_neg_fourteen_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {r s : ℕ} (hr : r ≤ 14) (hs : s ≤ 14) :
    ramanujanTheta (-q ^ r) (-q ^ (14 - r)) / ramanujanTheta (-q ^ s) (-q ^ (14 - s)) =
      (qPochhammerPair q r 28 * qPochhammerPair q (14 - r) 28) /
        (qPochhammerPair q s 28 * qPochhammerPair q (14 - s) 28) := by
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hprod : ∀ k ≤ 14, (-q ^ k) * (-q ^ (14 - k)) = q ^ 14 := fun k hk ↦ by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_of_le hk]
  have hr14 := hprod r hr
  have hs14 := hprod s hs
  have hne : TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq14 hq14
  rw [ramanujanTheta_eq_qPochhammerInf (hr14.symm ▸ hq14),
    ramanujanTheta_eq_qPochhammerInf (hs14.symm ▸ hq14), hr14, hs14,
    neg_neg, neg_neg, neg_neg, neg_neg,
    qPochhammerInf_fourteen_mul_sub hq hr, qPochhammerInf_fourteen_mul_sub hq hs,
    mul_div_mul_right _ _ hne]

private lemma thetaPhi_seven_div_thetaPsi_fourteen {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi (q ^ 7) / thetaPsi (q ^ 14) =
      qPochhammerPair q 14 28 ^ 2 / qPochhammerPair q 7 28 ^ 2 := by
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hq28 : ‖q ^ 28‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hphi := thetaPhi_eq_qPochhammerInf hq7
  rw [show (q ^ 7) ^ 2 = q ^ 14 by ring] at hphi
  have hpsi := thetaPsi_eq_qPochhammerInf_div hq14
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring] at hpsi
  have hev14 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 14) hq14
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring, show q ^ 14 * q ^ 14 = q ^ 28 by ring] at hev14
  have hev7 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 7) hq14
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring, show q ^ 7 * q ^ 14 = q ^ 21 by ring] at hev7
  have hpair7 : TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) = qPochhammerPair q 7 28 := by
    rw [qPochhammerPair_def, show 28 - 7 = 21 by decide, hev7]
  have hsq7 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 7) hq14
  rw [show (q ^ 7) ^ 2 = q ^ 14 by ring, show (q ^ 14) ^ 2 = q ^ 28 by ring, hpair7] at hsq7
  have h7_ne : qPochhammerPair q 7 28 ≠ 0 := qPochhammerPair_ne_zero hq (by decide) (by decide)
  have h14_28_ne : TauCeti.qPochhammerInf (q ^ 14) (q ^ 28) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq28 hq14
  rw [div_eq_div_iff (thetaPsi_ne_zero hq14) (pow_ne_zero 2 h7_ne), hphi, hpsi, hev14,
    qPochhammerPair_fourteen_twentyEight_sq]
  have hcomb :
      TauCeti.qPochhammerInf (-q ^ 7) (q ^ 14) ^ 2 *
          (TauCeti.qPochhammerInf (q ^ 14) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 28) (q ^ 28)) *
          qPochhammerPair q 7 28 ^ 2 =
        (qPochhammerPair q 7 28 * TauCeti.qPochhammerInf (-q ^ 7) (q ^ 14)) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 28) *
          TauCeti.qPochhammerInf (q ^ 28) (q ^ 28) := by
    ring
  rw [hcomb, ← hsq7]
  field_simp [h14_28_ne]

private lemma S1Root_eq_qPochhammerPair_of_sq {𝕜 : Type*} [NormedField 𝕜] {u q : 𝕜}
    (huq : u ^ 2 = q) :
    S1Root u = u * qPochhammerPair q 6 28 / qPochhammerPair q 8 28 := by
  have hpow : ∀ k : ℕ, u ^ (2 * k) = q ^ k := fun k ↦ by rw [pow_mul, huq]
  rw [S1Root_def, qPochhammerPair_def, qPochhammerPair_def,
    show u ^ 12 = q ^ 6 from hpow 6, show u ^ 44 = q ^ (28 - 6) from hpow 22,
    show u ^ 16 = q ^ 8 from hpow 8, show u ^ 40 = q ^ (28 - 8) from hpow 20,
    show u ^ 56 = q ^ 28 from hpow 28]

private lemma V1_eq_qPochhammerPair {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    V1 q = q ^ 3 * qPochhammerPair q 1 28 / qPochhammerPair q 13 28 := by
  rw [V1_def, qPochhammerPair_def, qPochhammerPair_def, pow_one]

private lemma qPochhammerPair_order14_quotient_sub_eq_zero_of_sq {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {u q : 𝕜} (huq : u ^ 2 = q) (hq : ‖q‖ < 1) :
    qPochhammerPair q 8 28 / qPochhammerPair q 6 28 -
        q * (qPochhammerPair q 6 28 / qPochhammerPair q 8 28) -
        (qPochhammerPair q 1 28 * qPochhammerPair q 13 28 * qPochhammerPair q 14 28 ^ 2) /
          (qPochhammerPair q 6 28 * qPochhammerPair q 8 28 * qPochhammerPair q 7 28 ^ 2) = 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hq0 : q = 0 := by simpa using huq.symm
    subst hq0; simp [qPochhammerPair_def]
  · have hu1 : ‖u‖ < 1 := by
      by_contra! hge
      have hsq : 1 ≤ ‖u‖ ^ 2 := one_le_pow₀ hge
      rw [← norm_pow, huq] at hsq; linarith
    have hpow : ∀ k : ℕ, u ^ (2 * k) = q ^ k := fun k ↦ by rw [pow_mul, huq]
    have hthm := thm_2_1_i_root hu0 hu1
    rw [S1Root_eq_qPochhammerPair_of_sq huq,
      show u ^ 14 = q ^ 7 from hpow 7, huq, show u ^ 26 = q ^ 13 from hpow 13,
      show u ^ 28 = q ^ 14 from hpow 14, show u ^ 12 = q ^ 6 from hpow 6,
      show u ^ 16 = q ^ 8 from hpow 8] at hthm
    have hrhs_split :
        thetaPhi (q ^ 7) * ramanujanTheta (-q) (-q ^ 13) /
            (u * thetaPsi (q ^ 14) * ramanujanTheta (-q ^ 6) (-q ^ 8)) =
          (1 / u) * ((thetaPhi (q ^ 7) / thetaPsi (q ^ 14)) *
            (ramanujanTheta (-q) (-q ^ 13) / ramanujanTheta (-q ^ 6) (-q ^ 8))) := by
      ring
    have htheta := ramanujanTheta_neg_fourteen_div hq (by decide : 1 ≤ 14) (by decide : 6 ≤ 14)
    rw [pow_one] at htheta
    rw [hrhs_split, thetaPhi_seven_div_thetaPsi_fourteen hq, htheta] at hthm
    have h6 := qPochhammerPair_ne_zero hq (by decide : 0 < 6) (by decide : 6 < 28)
    have h7 := qPochhammerPair_ne_zero hq (by decide : 0 < 7) (by decide : 7 < 28)
    have h8 := qPochhammerPair_ne_zero hq (by decide : 0 < 8) (by decide : 8 < 28)
    have hmul := congrArg (u * ·) hthm
    have hlhs :
        u * (1 / (u * qPochhammerPair q 6 28 / qPochhammerPair q 8 28) -
            u * qPochhammerPair q 6 28 / qPochhammerPair q 8 28) =
          qPochhammerPair q 8 28 / qPochhammerPair q 6 28 -
            q * (qPochhammerPair q 6 28 / qPochhammerPair q 8 28) := by
      field_simp [hu0, h6, h8]
      linear_combination -(qPochhammerPair q 6 28 ^ 2) * huq
    have hrhs :
        u * ((1 / u) * (qPochhammerPair q 14 28 ^ 2 / qPochhammerPair q 7 28 ^ 2 *
            (qPochhammerPair q 1 28 * qPochhammerPair q (14 - 1) 28 /
              (qPochhammerPair q 6 28 * qPochhammerPair q (14 - 6) 28)))) =
          qPochhammerPair q 1 28 * qPochhammerPair q 13 28 * qPochhammerPair q 14 28 ^ 2 /
            (qPochhammerPair q 6 28 * qPochhammerPair q 8 28 * qPochhammerPair q 7 28 ^ 2) := by
      field_simp [hu0, h6, h7, h8]
    exact sub_eq_zero.mpr (hlhs.symm.trans (hmul.trans hrhs))

private lemma exists_sq_eq_ofReal (q : ℝ) : ∃ u : ℂ, u ^ 2 = (q : ℂ) := by
  by_cases hq : 0 ≤ q
  · refine ⟨(Real.sqrt q : ℂ), ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq]
  · refine ⟨(Real.sqrt (-q) : ℂ) * Complex.I, ?_⟩
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.I_sq]
    push_cast; ring

private lemma ofReal_qPochhammerPair {q : ℝ} (hq : |q| < 1) (r t : ℕ) (ht : 0 < t) :
    ((qPochhammerPair q r t : ℝ) : ℂ) = qPochhammerPair (q : ℂ) r t := by
  have hqt : |q ^ t| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq ht.ne'
  have hof : ∀ a : ℝ,
      ((TauCeti.qPochhammerInf a (q ^ t) : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (a : ℂ) ((q ^ t : ℝ) : ℂ) := fun a ↦ by
    have hqR : ‖q ^ t‖ < 1 := by rwa [Real.norm_eq_abs]
    have hqC : ‖((q ^ t : ℝ) : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hqt
    exact tendsto_nhds_unique
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (TauCeti.tendsto_qPochhammer hqR a)).congr fun m ↦
          TauCeti.map_qPochhammer Complex.ofRealHom a (q ^ t) m)
      (TauCeti.tendsto_qPochhammer hqC (a : ℂ))
  rw [qPochhammerPair_def, qPochhammerPair_def, Complex.ofReal_mul, hof, hof, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_pow]

end ThetaToPartitionGF

/-- Analytic modulo-$28$ $q$-Pochhammer quotient identity
$\frac{(q^{8\pm}; q^{28})_\infty}{(q^{6\pm}; q^{28})_\infty} -
q \frac{(q^{6\pm}; q^{28})_\infty}{(q^{8\pm}; q^{28})_\infty} -
\frac{(q^{1\pm, 13\pm}; q^{28})_\infty (q^{14\pm}; q^{28})_\infty^2}
{(q^{6\pm, 8\pm}; q^{28})_\infty (q^{7\pm}; q^{28})_\infty^2} = 0$
for real $q$ with $|q| < 1$, obtained directly from `thm_2_1_i_root`. -/
theorem qPochhammerPair_order14_quotient_sub_eq_zero {q : ℝ} (hq : |q| < 1) :
    qPochhammerPair q 8 28 / qPochhammerPair q 6 28 -
        q * (qPochhammerPair q 6 28 / qPochhammerPair q 8 28) -
        (qPochhammerPair q 1 28 * qPochhammerPair q 13 28 * qPochhammerPair q 14 28 ^ 2) /
          (qPochhammerPair q 6 28 * qPochhammerPair q 8 28 * qPochhammerPair q 7 28 ^ 2) = 0 := by
  obtain ⟨u, hu⟩ := exists_sq_eq_ofReal q
  have hC := qPochhammerPair_order14_quotient_sub_eq_zero_of_sq hu
    (by simpa [Complex.norm_real] using hq)
  refine Complex.ofReal_injective ?_
  push_cast
  simp only [ofReal_qPochhammerPair hq _ 28 (by decide)]
  exact hC

/-- Divided modulo-$28$ $q$-Pochhammer generating-function identity
$\frac{1}{(q^{6\pm, 14\pm}; q^{28})_\infty^2 (q^{1\pm, 13\pm}; q^{28})_\infty} -
\frac{q}{(q^{8\pm, 14\pm}; q^{28})_\infty^2 (q^{1\pm, 13\pm}; q^{28})_\infty} -
\frac{1}{(q^{6\pm, 7\pm, 8\pm}; q^{28})_\infty^2} = 0$
for real $q$ with $|q| < 1$. -/
theorem qPochhammerPair_c1_c2_c3_gf_eq_zero {q : ℝ} (hq : |q| < 1) :
    1 / (qPochhammerPair q 6 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
          qPochhammerPair q 1 28 * qPochhammerPair q 13 28) -
        q / (qPochhammerPair q 8 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
          qPochhammerPair q 1 28 * qPochhammerPair q 13 28) -
        1 / (qPochhammerPair q 6 28 ^ 2 * qPochhammerPair q 7 28 ^ 2 *
          qPochhammerPair q 8 28 ^ 2) = 0 := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hne : ∀ r : ℕ, 0 < r → r < 28 → qPochhammerPair q r 28 ≠ 0 :=
    fun _ hr hrt ↦ qPochhammerPair_ne_zero hqn hr hrt
  have hy3 := qPochhammerPair_order14_quotient_sub_eq_zero hq
  field_simp [hne 1 (by decide) (by decide), hne 6 (by decide) (by decide),
    hne 7 (by decide) (by decide), hne 8 (by decide) (by decide),
    hne 13 (by decide) (by decide), hne 14 (by decide) (by decide)] at hy3 ⊢
  linear_combination hy3

/-- Modulo-$28$ $q$-Pochhammer generating-function identity
$\frac{1}{(q^{1\pm, 14\pm}; q^{28})_\infty^2 (q^{6\pm, 8\pm}; q^{28})_\infty} -
\frac{q^6}{(q^{13\pm, 14\pm}; q^{28})_\infty^2 (q^{6\pm, 8\pm}; q^{28})_\infty} -
\frac{1}{(q^{1\pm, 7\pm, 13\pm}; q^{28})_\infty^2} = 0$
over any complete normed field `𝕜` on $\lVert q \rVert < 1$, obtained directly from `thm_2_2_i`. -/
theorem qPochhammerPair_d1_d2_d3_gf_eq_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / (qPochhammerPair q 1 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
          qPochhammerPair q 6 28 * qPochhammerPair q 8 28) -
        q ^ 6 / (qPochhammerPair q 13 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
          qPochhammerPair q 6 28 * qPochhammerPair q 8 28) -
        1 / (qPochhammerPair q 1 28 ^ 2 * qPochhammerPair q 7 28 ^ 2 *
          qPochhammerPair q 13 28 ^ 2) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [qPochhammerPair_def]
  · have hthm := thm_2_2_i hq0 hq
    rw [V1_eq_qPochhammerPair q] at hthm
    have hrhs_split :
        thetaPhi (q ^ 7) * ramanujanTheta (-q ^ 6) (-q ^ 8) /
            (q ^ 3 * thetaPsi (q ^ 14) * ramanujanTheta (-q) (-q ^ 13)) =
          (1 / q ^ 3) * ((thetaPhi (q ^ 7) / thetaPsi (q ^ 14)) *
            (ramanujanTheta (-q ^ 6) (-q ^ 8) / ramanujanTheta (-q) (-q ^ 13))) := by
      ring
    have htheta := ramanujanTheta_neg_fourteen_div hq (by decide : 6 ≤ 14) (by decide : 1 ≤ 14)
    rw [pow_one] at htheta
    rw [hrhs_split, thetaPhi_seven_div_thetaPsi_fourteen hq, htheta] at hthm
    have hne : ∀ r : ℕ, 0 < r → r < 28 → qPochhammerPair q r 28 ≠ 0 :=
      fun _ hr hrt ↦ qPochhammerPair_ne_zero hq hr hrt
    field_simp [hq0, hne 1 (by decide) (by decide), hne 6 (by decide) (by decide),
      hne 7 (by decide) (by decide), hne 8 (by decide) (by decide),
      hne 13 (by decide) (by decide), hne 14 (by decide) (by decide)] at hthm ⊢
    linear_combination hthm

/-! ### Private base-case helpers for finite-support colored partition evaluation -/

private lemma weightedPartitionCount_zero_base (n : ℕ) :
    (if n = 0 then 1 else 0) = Combinatorics.weightedPartitionCount (fun _ ↦ 0) n :=
  (Combinatorics.weightedPartitionCount_zero_fun n).symm

private lemma weightedPartitionCount_one_base (n : ℕ) :
    (1 : ℕ) = Combinatorics.weightedPartitionCount (fun k ↦ if k = 1 then 1 else 0) n := by
  simpa using (Combinatorics.weightedPartitionCount_singleton_one le_rfl n).symm

private lemma weightedPartitionCount_two_base (n : ℕ) :
    n + 1 = Combinatorics.weightedPartitionCount (fun k ↦ if k = 1 then 2 else 0) n := by
  have h := Combinatorics.weightedPartitionCount_singleton_one (by decide : 1 ≤ 2) n
  rw [show 2 + n - 1 = n + 1 by omega, Nat.choose_succ_self_right] at h
  exact h.symm

private lemma eval_weighted_fin {α α₀ : ℕ → ℕ} {f : ℕ → ℕ}
    (hf : ∀ k, f k = Combinatorics.weightedPartitionCount α₀ k)
    {parts : List ℕ} (hparts : ∀ m ∈ parts, 0 < m) {n : ℕ}
    (hfin : ∀ k : Fin (n + 1), 1 ≤ k.val → α k.val = addPartsWeight α₀ parts k.val) :
    Combinatorics.weightedPartitionCount α n = addPartsEval f parts n :=
  weightedPartitionCount_eq_addPartsEval hf hparts fun m hm1 hmn ↦ hfin ⟨m, by omega⟩ hm1

/-! ### First modulo-$28$ colored partition identity (`C1`, `C2`, `C3`) -/

/-- Repaired generating-function-faithful color multiplicity sequence for $C_1(n)$: parts
congruent to $\pm 1, \pm 13 \pmod{28}$ have $1$ color, parts congruent to $\pm 6 \pmod{28}$ have
$2$ colors, and parts congruent to $14 \pmod{28}$ have $4$ colors. -/
def c1Weight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
  else if m % 28 = 6 ∨ m % 28 = 22 then 2
  else if m % 28 = 14 then 4 else 0

/-- Definitional unfolding of `c1Weight`. -/
theorem c1Weight_def (m : ℕ) :
    c1Weight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
      else if m % 28 = 6 ∨ m % 28 = 22 then 2
      else if m % 28 = 14 then 4 else 0 := by
  rfl

/-- Repaired generating-function-faithful color multiplicity sequence for $C_2(n)$: parts
congruent to $\pm 1, \pm 13 \pmod{28}$ have $1$ color, parts congruent to $\pm 8 \pmod{28}$ have
$2$ colors, and parts congruent to $14 \pmod{28}$ have $4$ colors. -/
def c2Weight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
  else if m % 28 = 8 ∨ m % 28 = 20 then 2
  else if m % 28 = 14 then 4 else 0

/-- Definitional unfolding of `c2Weight`. -/
theorem c2Weight_def (m : ℕ) :
    c2Weight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
      else if m % 28 = 8 ∨ m % 28 = 20 then 2
      else if m % 28 = 14 then 4 else 0 := by
  rfl

/-- Color multiplicity sequence for $C_3(n)$: parts congruent to $\pm 6, \pm 7, \pm 8 \pmod{28}$
each have $2$ colors. -/
def c3Weight (m : ℕ) : ℕ :=
  if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 7 ∨ m % 28 = 21 ∨ m % 28 = 8 ∨ m % 28 = 20 then 2 else 0

/-- Definitional unfolding of `c3Weight`. -/
theorem c3Weight_def (m : ℕ) :
    c3Weight m =
      if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 7 ∨ m % 28 = 21 ∨ m % 28 = 8 ∨ m % 28 = 20 then 2
      else 0 := by
  rfl

/-- Literal prose color multiplicity sequence for $C_1(n)$, assigning $2$ colors (rather than $4$)
to parts congruent to $14 \pmod{28}$. -/
def c1LiteralWeight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
  else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 14 then 2 else 0

/-- Definitional unfolding of `c1LiteralWeight`. -/
theorem c1LiteralWeight_def (m : ℕ) :
    c1LiteralWeight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
      else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 14 then 2 else 0 := by
  rfl

/-- Literal prose color multiplicity sequence for $C_2(n)$, assigning $2$ colors (rather than $4$)
to parts congruent to $14 \pmod{28}$. -/
def c2LiteralWeight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
  else if m % 28 = 8 ∨ m % 28 = 20 ∨ m % 28 = 14 then 2 else 0

/-- Definitional unfolding of `c2LiteralWeight`. -/
theorem c2LiteralWeight_def (m : ℕ) :
    c2LiteralWeight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 13 ∨ m % 28 = 15 then 1
      else if m % 28 = 8 ∨ m % 28 = 20 ∨ m % 28 = 14 then 2 else 0 := by
  rfl

/-- Generating-function-faithful colored partition count $C_1(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition c1Weight n`. -/
noncomputable def C1 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition c1Weight n)

/-- Definitional unfolding of `C1`. -/
theorem C1_def (n : ℕ) : C1 n = Fintype.card (Combinatorics.ColoredPartition c1Weight n) := by
  rfl

@[simp, grind =]
theorem C1_eq_weightedPartitionCount (n : ℕ) :
    C1 n = Combinatorics.weightedPartitionCount c1Weight n :=
  Combinatorics.card_coloredPartition c1Weight n

/-- Generating-function-faithful colored partition count $C_2(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition c2Weight n`. -/
noncomputable def C2 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition c2Weight n)

/-- Definitional unfolding of `C2`. -/
theorem C2_def (n : ℕ) : C2 n = Fintype.card (Combinatorics.ColoredPartition c2Weight n) := by
  rfl

@[simp, grind =]
theorem C2_eq_weightedPartitionCount (n : ℕ) :
    C2 n = Combinatorics.weightedPartitionCount c2Weight n :=
  Combinatorics.card_coloredPartition c2Weight n

/-- Colored partition count $C_3(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition c3Weight n`. -/
noncomputable def C3 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition c3Weight n)

/-- Definitional unfolding of `C3`. -/
theorem C3_def (n : ℕ) : C3 n = Fintype.card (Combinatorics.ColoredPartition c3Weight n) := by
  rfl

@[simp, grind =]
theorem C3_eq_weightedPartitionCount (n : ℕ) :
    C3 n = Combinatorics.weightedPartitionCount c3Weight n :=
  Combinatorics.card_coloredPartition c3Weight n

/-- Literal two-color prose partition count `C1Literal n`. -/
noncomputable def C1Literal (n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition c1LiteralWeight n)

/-- Definitional unfolding of `C1Literal`. -/
theorem C1Literal_def (n : ℕ) :
    C1Literal n = Fintype.card (Combinatorics.ColoredPartition c1LiteralWeight n) := by
  rfl

@[simp, grind =]
theorem C1Literal_eq_weightedPartitionCount (n : ℕ) :
    C1Literal n = Combinatorics.weightedPartitionCount c1LiteralWeight n :=
  Combinatorics.card_coloredPartition c1LiteralWeight n

/-- Literal two-color prose partition count `C2Literal n`. -/
noncomputable def C2Literal (n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition c2LiteralWeight n)

/-- Definitional unfolding of `C2Literal`. -/
theorem C2Literal_def (n : ℕ) :
    C2Literal n = Fintype.card (Combinatorics.ColoredPartition c2LiteralWeight n) := by
  rfl

@[simp, grind =]
theorem C2Literal_eq_weightedPartitionCount (n : ℕ) :
    C2Literal n = Combinatorics.weightedPartitionCount c2LiteralWeight n :=
  Combinatorics.card_coloredPartition c2LiteralWeight n

private lemma c1Weight_eq_sum (m : ℕ) :
    c1Weight m = pairCongrWeight 2 6 28 m + pairCongrWeight 2 14 28 m +
      pairCongrWeight 1 1 28 m + pairCongrWeight 1 13 28 m := by
  simp only [c1Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 1 ∨ r.val % 28 = 27 ∨ r.val % 28 = 13 ∨ r.val % 28 = 15 then 1
        else if r.val % 28 = 6 ∨ r.val % 28 = 22 then 2
        else if r.val % 28 = 14 then 4 else 0) =
      (if r.val % 28 = 6 % 28 then 2 else 0) + (if r.val % 28 = (28 - 6) % 28 then 2 else 0) +
      ((if r.val % 28 = 14 % 28 then 2 else 0) + (if r.val % 28 = (28 - 14) % 28 then 2 else 0)) +
      ((if r.val % 28 = 1 % 28 then 1 else 0) + (if r.val % 28 = (28 - 1) % 28 then 1 else 0)) +
      ((if r.val % 28 = 13 % 28 then 1 else 0) +
        (if r.val % 28 = (28 - 13) % 28 then 1 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma c2Weight_eq_sum (m : ℕ) :
    c2Weight m = pairCongrWeight 2 8 28 m + pairCongrWeight 2 14 28 m +
      pairCongrWeight 1 1 28 m + pairCongrWeight 1 13 28 m := by
  simp only [c2Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 1 ∨ r.val % 28 = 27 ∨ r.val % 28 = 13 ∨ r.val % 28 = 15 then 1
        else if r.val % 28 = 8 ∨ r.val % 28 = 20 then 2
        else if r.val % 28 = 14 then 4 else 0) =
      (if r.val % 28 = 8 % 28 then 2 else 0) + (if r.val % 28 = (28 - 8) % 28 then 2 else 0) +
      ((if r.val % 28 = 14 % 28 then 2 else 0) + (if r.val % 28 = (28 - 14) % 28 then 2 else 0)) +
      ((if r.val % 28 = 1 % 28 then 1 else 0) + (if r.val % 28 = (28 - 1) % 28 then 1 else 0)) +
      ((if r.val % 28 = 13 % 28 then 1 else 0) +
        (if r.val % 28 = (28 - 13) % 28 then 1 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma c3Weight_eq_sum (m : ℕ) :
    c3Weight m = pairCongrWeight 2 6 28 m + pairCongrWeight 2 7 28 m +
      pairCongrWeight 2 8 28 m := by
  simp only [c3Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 6 ∨ r.val % 28 = 22 ∨ r.val % 28 = 7 ∨ r.val % 28 = 21 ∨
          r.val % 28 = 8 ∨ r.val % 28 = 20 then 2 else 0) =
      (if r.val % 28 = 6 % 28 then 2 else 0) + (if r.val % 28 = (28 - 6) % 28 then 2 else 0) +
      ((if r.val % 28 = 7 % 28 then 2 else 0) + (if r.val % 28 = (28 - 7) % 28 then 2 else 0)) +
      ((if r.val % 28 = 8 % 28 then 2 else 0) +
        (if r.val % 28 = (28 - 8) % 28 then 2 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma hasPolyWeightGrowth_c1Weight : Combinatorics.HasPolyWeightGrowth c1Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 4).mono fun m _ ↦ by
    rw [c1Weight_def]; split_ifs <;> omega

private lemma hasPolyWeightGrowth_c2Weight : Combinatorics.HasPolyWeightGrowth c2Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 4).mono fun m _ ↦ by
    rw [c2Weight_def]; split_ifs <;> omega

private lemma hasPolyWeightGrowth_c3Weight : Combinatorics.HasPolyWeightGrowth c3Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 2).mono fun m _ ↦ by
    rw [c3Weight_def]; split_ifs <;> omega

/-- Analytic generating function for $C_1(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_C1_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C1 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 6 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
        qPochhammerPair q 1 28 * qPochhammerPair q 13 28) := by
  simp_rw [C1_eq_weightedPartitionCount]
  exact tsum_four_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) c1Weight_eq_sum hq

/-- Analytic generating function for $C_2(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_C2_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C2 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 8 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
        qPochhammerPair q 1 28 * qPochhammerPair q 13 28) := by
  simp_rw [C2_eq_weightedPartitionCount]
  exact tsum_four_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) c2Weight_eq_sum hq

/-- Analytic generating function for $C_3(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_C3_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (C3 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 6 28 ^ 2 * qPochhammerPair q 7 28 ^ 2 *
        qPochhammerPair q 8 28 ^ 2) := by
  simp_rw [C3_eq_weightedPartitionCount]
  exact tsum_three_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) c3Weight_eq_sum hq

/-- Power-series identity $\sum_{n=0}^\infty C_1(n) q^n - q \sum_{n=0}^\infty C_2(n) q^n -
\sum_{n=0}^\infty C_3(n) q^n = 0$ for real $q$ with $|q| < 1$. -/
theorem tsum_C1_sub_C2_sub_C3_eq_zero {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (C1 n : ℝ) * q ^ n) - q * (∑' n : ℕ, (C2 n : ℝ) * q ^ n) -
      (∑' n : ℕ, (C3 n : ℝ) * q ^ n) = 0 := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [tsum_C1_mul_pow hqn, tsum_C2_mul_pow hqn, tsum_C3_mul_pow hqn, mul_one_div]
  exact qPochhammerPair_c1_c2_c3_gf_eq_zero hq

/-- Repaired first modulo-$28$ colored partition identity in additive `ℕ` form: for every
$n \ge 1$, $C_1(n) = C_2(n - 1) + C_3(n)$. -/
theorem C1_eq_C2_add_C3 {n : ℕ} (hn : 1 ≤ n) : C1 n = C2 (n - 1) + C3 n := by
  have h := (eq_add_shifted_of_tsum_eq_zero hasPolyWeightGrowth_c1Weight
    hasPolyWeightGrowth_c2Weight hasPolyWeightGrowth_c3Weight 1
    (fun q hq ↦ by
      simpa only [pow_one, C1_eq_weightedPartitionCount, C2_eq_weightedPartitionCount,
        C3_eq_weightedPartitionCount] using tsum_C1_sub_C2_sub_C3_eq_zero hq)).2 n hn
  simpa only [C1_eq_weightedPartitionCount, C2_eq_weightedPartitionCount,
    C3_eq_weightedPartitionCount] using h

/-- Repaired first modulo-$28$ colored partition identity in `ℤ`-difference form: for every
$n \ge 1$, $C_1(n) - C_2(n - 1) - C_3(n) = 0$. -/
theorem C1_sub_C2_sub_C3_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (C1 n : ℤ) - C2 (n - 1) - C3 n = 0 := by
  rw [C1_eq_C2_add_C3 hn]; push_cast; ring

/-- For $n < 14$, the literal two-color count `C1Literal n` agrees with `C1 n` because no part of
size $\le 13$ is congruent to $14 \pmod{28}$. -/
theorem C1Literal_eq_C1_of_lt {n : ℕ} (hn : n < 14) : C1Literal n = C1 n := by
  rw [C1Literal_eq_weightedPartitionCount, C1_eq_weightedPartitionCount]
  refine Combinatorics.weightedPartitionCount_congr fun m hm1 hmn ↦ ?_
  have hm14 : m % 28 ≠ 14 := by rw [Nat.mod_eq_of_lt (by omega : m < 28)]; omega
  rw [c1LiteralWeight_def, c1Weight_def]; split_ifs with h1 h2 h3 <;> omega

/-- For $n < 14$, the literal two-color count `C2Literal n` agrees with `C2 n`. -/
theorem C2Literal_eq_C2_of_lt {n : ℕ} (hn : n < 14) : C2Literal n = C2 n := by
  rw [C2Literal_eq_weightedPartitionCount, C2_eq_weightedPartitionCount]
  refine Combinatorics.weightedPartitionCount_congr fun m hm1 hmn ↦ ?_
  have hm14 : m % 28 ≠ 14 := by rw [Nat.mod_eq_of_lt (by omega : m < 28)]; omega
  rw [c2LiteralWeight_def, c2Weight_def]; split_ifs with h1 h2 h3 <;> omega

/-- For $1 \le n < 14$, the literal two-color relation $C_1^{\mathrm{lit}}(n) -
C_2^{\mathrm{lit}}(n - 1) - C_3(n) = 0$ holds. -/
theorem C1Literal_sub_C2Literal_sub_C3_eq_zero_of_lt {n : ℕ} (hn1 : 1 ≤ n) (hn14 : n < 14) :
    (C1Literal n : ℤ) - C2Literal (n - 1) - C3 n = 0 := by
  rw [C1Literal_eq_C1_of_lt hn14, C2Literal_eq_C2_of_lt (by omega), C1_sub_C2_sub_C3_eq_zero hn1]

/-- Evaluation $C_1(7) = 3$ ($6_r + 1$, $6_g + 1$, and $1^7$). -/
theorem C1_seven : C1 7 = 3 := by
  rw [C1_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_one_base (parts := [6, 6]) (by decide) (by decide)]
  rfl

/-- Evaluation $C_2(6) = 1$ ($1^6$). -/
theorem C2_six : C2 6 = 1 := by
  rw [C2_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_one_base (parts := []) (by decide) (by decide)]
  rfl

/-- Evaluation $C_3(7) = 2$ ($7_r$ and $7_g$). -/
theorem C3_seven : C3 7 = 2 := by
  rw [C3_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_zero_base (parts := [7, 7, 6, 6])
      (by decide) (by decide)]
  rfl

/-- Evaluation `C1Literal 7 = 3` at $n = 7$. -/
theorem C1Literal_seven : C1Literal 7 = 3 := by
  rw [C1Literal_eq_C1_of_lt (by decide), C1_seven]

/-- Evaluation `C2Literal 6 = 1` at $n = 6$. -/
theorem C2Literal_six : C2Literal 6 = 1 := by
  rw [C2Literal_eq_C2_of_lt (by decide), C2_six]

/-- Verification of the illustrated $n = 7$ case: `C1Literal 7 - C2Literal 6 - C3 7 = 0`. -/
theorem C1Literal_seven_sub_C2Literal_six_sub_C3_seven :
    (C1Literal 7 : ℤ) - C2Literal 6 - C3 7 = 0 := by
  rw [C1Literal_seven, C2Literal_six, C3_seven]; rfl

/-- Repaired evaluation $C_1(14) = 11$ (including $4$ single-part partitions of size $14$). -/
theorem C1_fourteen : C1 14 = 11 := by
  rw [C1_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_one_base (parts := [14, 14, 14, 14, 13, 6, 6])
      (by decide) (by decide)]
  rfl

/-- Literal two-color evaluation `C1Literal 14 = 9` at $n = 14$. -/
theorem C1Literal_fourteen : C1Literal 14 = 9 := by
  rw [C1Literal_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_one_base (parts := [14, 14, 13, 6, 6])
      (by decide) (by decide)]
  rfl

/-- Evaluation $C_2(13) = 4$. -/
theorem C2_thirteen : C2 13 = 4 := by
  rw [C2_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_one_base (parts := [13, 8, 8]) (by decide) (by decide)]
  rfl

/-- Literal two-color evaluation `C2Literal 13 = 4` at $n = 13$. -/
theorem C2Literal_thirteen : C2Literal 13 = 4 := by
  rw [C2Literal_eq_C2_of_lt (by decide), C2_thirteen]

/-- Evaluation $C_3(14) = 7$. -/
theorem C3_fourteen : C3 14 = 7 := by
  rw [C3_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_zero_base (parts := [8, 8, 7, 7, 6, 6])
      (by decide) (by decide)]
  rfl

/-- Exact discrepancy of the literal two-color statement at $n = 14$:
`C1Literal 14 - C2Literal (14 - 1) - C3 14 = -2`. -/
theorem C1Literal_fourteen_sub_C2Literal_sub_C3 :
    (C1Literal 14 : ℤ) - C2Literal (14 - 1) - C3 14 = -2 := by
  rw [C1Literal_fourteen, show 14 - 1 = 13 by rfl, C2Literal_thirteen, C3_fourteen]; rfl

/-- Counterexample witness at $n = 14$: the literal two-color difference is nonzero. -/
theorem C1Literal_fourteen_sub_ne_zero :
    (C1Literal 14 : ℤ) - C2Literal (14 - 1) - C3 14 ≠ 0 := by
  rw [C1Literal_fourteen_sub_C2Literal_sub_C3]; decide

/-- Counterexample witness in `ℕ` at $n = 14$: `C1Literal 14 ≠ C2Literal (14 - 1) + C3 14`. -/
theorem C1Literal_fourteen_ne_add : C1Literal 14 ≠ C2Literal (14 - 1) + C3 14 := by
  rw [C1Literal_fourteen, show 14 - 1 = 13 by rfl, C2Literal_thirteen, C3_fourteen]; decide

/-! ### Second modulo-$28$ colored partition identity (`D1`, `D2`, `D3`) -/

/-- Repaired generating-function-faithful color multiplicity sequence for $D_1(n)$: parts
congruent to $\pm 1 \pmod{28}$ have $2$ colors, parts congruent to $\pm 6, \pm 8 \pmod{28}$ have
$1$ color, and parts congruent to $14 \pmod{28}$ have $4$ colors. -/
def d1Weight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 then 2
  else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
  else if m % 28 = 14 then 4 else 0

/-- Definitional unfolding of `d1Weight`. -/
theorem d1Weight_def (m : ℕ) :
    d1Weight m =
      if m % 28 = 1 ∨ m % 28 = 27 then 2
      else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
      else if m % 28 = 14 then 4 else 0 := by
  rfl

/-- Repaired generating-function-faithful color multiplicity sequence for $D_2(n)$: parts
congruent to $\pm 6, \pm 8 \pmod{28}$ have $1$ color, parts congruent to $\pm 13 \pmod{28}$ have
$2$ colors, and parts congruent to $14 \pmod{28}$ have $4$ colors. -/
def d2Weight (m : ℕ) : ℕ :=
  if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
  else if m % 28 = 13 ∨ m % 28 = 15 then 2
  else if m % 28 = 14 then 4 else 0

/-- Definitional unfolding of `d2Weight`. -/
theorem d2Weight_def (m : ℕ) :
    d2Weight m =
      if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
      else if m % 28 = 13 ∨ m % 28 = 15 then 2
      else if m % 28 = 14 then 4 else 0 := by
  rfl

/-- Color multiplicity sequence for $D_3(n)$: parts congruent to $\pm 1, \pm 7, \pm 13 \pmod{28}$
each have $2$ colors. -/
def d3Weight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 7 ∨ m % 28 = 21 ∨ m % 28 = 13 ∨ m % 28 = 15 then 2
  else 0

/-- Definitional unfolding of `d3Weight`. -/
theorem d3Weight_def (m : ℕ) :
    d3Weight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 7 ∨ m % 28 = 21 ∨ m % 28 = 13 ∨ m % 28 = 15 then 2
      else 0 := by
  rfl

/-- Literal prose color multiplicity sequence for $D_1(n)$, assigning $2$ colors (rather than $4$)
to parts congruent to $14 \pmod{28}$. -/
def d1LiteralWeight (m : ℕ) : ℕ :=
  if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 14 then 2
  else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1 else 0

/-- Definitional unfolding of `d1LiteralWeight`. -/
theorem d1LiteralWeight_def (m : ℕ) :
    d1LiteralWeight m =
      if m % 28 = 1 ∨ m % 28 = 27 ∨ m % 28 = 14 then 2
      else if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1 else 0 := by
  rfl

/-- Literal prose color multiplicity sequence for $D_2(n)$, assigning $2$ colors (rather than $4$)
to parts congruent to $14 \pmod{28}$. -/
def d2LiteralWeight (m : ℕ) : ℕ :=
  if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
  else if m % 28 = 13 ∨ m % 28 = 15 ∨ m % 28 = 14 then 2 else 0

/-- Definitional unfolding of `d2LiteralWeight`. -/
theorem d2LiteralWeight_def (m : ℕ) :
    d2LiteralWeight m =
      if m % 28 = 6 ∨ m % 28 = 22 ∨ m % 28 = 8 ∨ m % 28 = 20 then 1
      else if m % 28 = 13 ∨ m % 28 = 15 ∨ m % 28 = 14 then 2 else 0 := by
  rfl

/-- Generating-function-faithful colored partition count $D_1(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition d1Weight n`. -/
noncomputable def D1 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition d1Weight n)

/-- Definitional unfolding of `D1`. -/
theorem D1_def (n : ℕ) : D1 n = Fintype.card (Combinatorics.ColoredPartition d1Weight n) := by
  rfl

@[simp, grind =]
theorem D1_eq_weightedPartitionCount (n : ℕ) :
    D1 n = Combinatorics.weightedPartitionCount d1Weight n :=
  Combinatorics.card_coloredPartition d1Weight n

/-- Generating-function-faithful colored partition count $D_2(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition d2Weight n`. -/
noncomputable def D2 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition d2Weight n)

/-- Definitional unfolding of `D2`. -/
theorem D2_def (n : ℕ) : D2 n = Fintype.card (Combinatorics.ColoredPartition d2Weight n) := by
  rfl

@[simp, grind =]
theorem D2_eq_weightedPartitionCount (n : ℕ) :
    D2 n = Combinatorics.weightedPartitionCount d2Weight n :=
  Combinatorics.card_coloredPartition d2Weight n

/-- Colored partition count $D_3(n)$, defined as the cardinality of
`Combinatorics.ColoredPartition d3Weight n`. -/
noncomputable def D3 (n : ℕ) : ℕ := Fintype.card (Combinatorics.ColoredPartition d3Weight n)

/-- Definitional unfolding of `D3`. -/
theorem D3_def (n : ℕ) : D3 n = Fintype.card (Combinatorics.ColoredPartition d3Weight n) := by
  rfl

@[simp, grind =]
theorem D3_eq_weightedPartitionCount (n : ℕ) :
    D3 n = Combinatorics.weightedPartitionCount d3Weight n :=
  Combinatorics.card_coloredPartition d3Weight n

/-- Literal two-color prose partition count `D1Literal n`. -/
noncomputable def D1Literal (n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition d1LiteralWeight n)

/-- Definitional unfolding of `D1Literal`. -/
theorem D1Literal_def (n : ℕ) :
    D1Literal n = Fintype.card (Combinatorics.ColoredPartition d1LiteralWeight n) := by
  rfl

@[simp, grind =]
theorem D1Literal_eq_weightedPartitionCount (n : ℕ) :
    D1Literal n = Combinatorics.weightedPartitionCount d1LiteralWeight n :=
  Combinatorics.card_coloredPartition d1LiteralWeight n

/-- Literal two-color prose partition count `D2Literal n`. -/
noncomputable def D2Literal (n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition d2LiteralWeight n)

/-- Definitional unfolding of `D2Literal`. -/
theorem D2Literal_def (n : ℕ) :
    D2Literal n = Fintype.card (Combinatorics.ColoredPartition d2LiteralWeight n) := by
  rfl

@[simp, grind =]
theorem D2Literal_eq_weightedPartitionCount (n : ℕ) :
    D2Literal n = Combinatorics.weightedPartitionCount d2LiteralWeight n :=
  Combinatorics.card_coloredPartition d2LiteralWeight n

private lemma d1Weight_eq_sum (m : ℕ) :
    d1Weight m = pairCongrWeight 2 1 28 m + pairCongrWeight 2 14 28 m +
      pairCongrWeight 1 6 28 m + pairCongrWeight 1 8 28 m := by
  simp only [d1Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 1 ∨ r.val % 28 = 27 then 2
        else if r.val % 28 = 6 ∨ r.val % 28 = 22 ∨ r.val % 28 = 8 ∨ r.val % 28 = 20 then 1
        else if r.val % 28 = 14 then 4 else 0) =
      (if r.val % 28 = 1 % 28 then 2 else 0) + (if r.val % 28 = (28 - 1) % 28 then 2 else 0) +
      ((if r.val % 28 = 14 % 28 then 2 else 0) + (if r.val % 28 = (28 - 14) % 28 then 2 else 0)) +
      ((if r.val % 28 = 6 % 28 then 1 else 0) + (if r.val % 28 = (28 - 6) % 28 then 1 else 0)) +
      ((if r.val % 28 = 8 % 28 then 1 else 0) +
        (if r.val % 28 = (28 - 8) % 28 then 1 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma d2Weight_eq_sum (m : ℕ) :
    d2Weight m = pairCongrWeight 2 13 28 m + pairCongrWeight 2 14 28 m +
      pairCongrWeight 1 6 28 m + pairCongrWeight 1 8 28 m := by
  simp only [d2Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 6 ∨ r.val % 28 = 22 ∨ r.val % 28 = 8 ∨ r.val % 28 = 20 then 1
        else if r.val % 28 = 13 ∨ r.val % 28 = 15 then 2
        else if r.val % 28 = 14 then 4 else 0) =
      (if r.val % 28 = 13 % 28 then 2 else 0) + (if r.val % 28 = (28 - 13) % 28 then 2 else 0) +
      ((if r.val % 28 = 14 % 28 then 2 else 0) + (if r.val % 28 = (28 - 14) % 28 then 2 else 0)) +
      ((if r.val % 28 = 6 % 28 then 1 else 0) + (if r.val % 28 = (28 - 6) % 28 then 1 else 0)) +
      ((if r.val % 28 = 8 % 28 then 1 else 0) +
        (if r.val % 28 = (28 - 8) % 28 then 1 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma d3Weight_eq_sum (m : ℕ) :
    d3Weight m = pairCongrWeight 2 1 28 m + pairCongrWeight 2 7 28 m +
      pairCongrWeight 2 13 28 m := by
  simp only [d3Weight_def, pairCongrWeight_def, congrPartWeight_def]
  have hfin : ∀ r : Fin 28,
      (if r.val % 28 = 1 ∨ r.val % 28 = 27 ∨ r.val % 28 = 7 ∨ r.val % 28 = 21 ∨
          r.val % 28 = 13 ∨ r.val % 28 = 15 then 2 else 0) =
      (if r.val % 28 = 1 % 28 then 2 else 0) + (if r.val % 28 = (28 - 1) % 28 then 2 else 0) +
      ((if r.val % 28 = 7 % 28 then 2 else 0) + (if r.val % 28 = (28 - 7) % 28 then 2 else 0)) +
      ((if r.val % 28 = 13 % 28 then 2 else 0) +
        (if r.val % 28 = (28 - 13) % 28 then 2 else 0)) := by decide
  simpa only [Nat.mod_mod] using hfin ⟨m % 28, Nat.mod_lt m (by decide)⟩

private lemma hasPolyWeightGrowth_d1Weight : Combinatorics.HasPolyWeightGrowth d1Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 4).mono fun m _ ↦ by
    rw [d1Weight_def]; split_ifs <;> omega

private lemma hasPolyWeightGrowth_d2Weight : Combinatorics.HasPolyWeightGrowth d2Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 4).mono fun m _ ↦ by
    rw [d2Weight_def]; split_ifs <;> omega

private lemma hasPolyWeightGrowth_d3Weight : Combinatorics.HasPolyWeightGrowth d3Weight :=
  (Combinatorics.hasPolyWeightGrowth_const 2).mono fun m _ ↦ by
    rw [d3Weight_def]; split_ifs <;> omega

/-- Analytic generating function for $D_1(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_D1_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D1 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 1 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
        qPochhammerPair q 6 28 * qPochhammerPair q 8 28) := by
  simp_rw [D1_eq_weightedPartitionCount]
  exact tsum_four_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) d1Weight_eq_sum hq

/-- Analytic generating function for $D_2(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_D2_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D2 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 13 28 ^ 2 * qPochhammerPair q 14 28 ^ 2 *
        qPochhammerPair q 6 28 * qPochhammerPair q 8 28) := by
  simp_rw [D2_eq_weightedPartitionCount]
  exact tsum_four_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) d2Weight_eq_sum hq

/-- Analytic generating function for $D_3(n)$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem tsum_D3_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D3 n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q 1 28 ^ 2 * qPochhammerPair q 7 28 ^ 2 *
        qPochhammerPair q 13 28 ^ 2) := by
  simp_rw [D3_eq_weightedPartitionCount]
  exact tsum_three_pairCongrWeight_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) d3Weight_eq_sum hq

/-- Power-series identity $\sum_{n=0}^\infty D_1(n) q^n - q^6 \sum_{n=0}^\infty D_2(n) q^n -
\sum_{n=0}^\infty D_3(n) q^n = 0$ over any complete normed field `𝕜` on $\lVert q \rVert < 1$. -/
theorem tsum_D1_sub_D2_sub_D3_eq_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D1 n : 𝕜) * q ^ n) - q ^ 6 * (∑' n : ℕ, (D2 n : 𝕜) * q ^ n) -
      (∑' n : ℕ, (D3 n : 𝕜) * q ^ n) = 0 := by
  rw [tsum_D1_mul_pow hq, tsum_D2_mul_pow hq, tsum_D3_mul_pow hq, mul_one_div]
  exact qPochhammerPair_d1_d2_d3_gf_eq_zero hq

/-- Low-degree equality $D_1(n) = D_3(n)$ for all $n < 6$ (since both allow only two-colored parts
of size $1$ below $6$). -/
theorem D1_eq_D3_of_lt_six {n : ℕ} (hn : n < 6) : D1 n = D3 n := by
  have h := (eq_add_shifted_of_tsum_eq_zero hasPolyWeightGrowth_d1Weight
    hasPolyWeightGrowth_d2Weight hasPolyWeightGrowth_d3Weight 6
    (fun q hq ↦ by
      have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
      simpa only [D1_eq_weightedPartitionCount, D2_eq_weightedPartitionCount,
        D3_eq_weightedPartitionCount] using tsum_D1_sub_D2_sub_D3_eq_zero hqn)).1 n hn
  simpa only [D1_eq_weightedPartitionCount, D3_eq_weightedPartitionCount] using h

/-- Repaired second modulo-$28$ colored partition identity in additive `ℕ` form: for every
$n \ge 6$, $D_1(n) = D_2(n - 6) + D_3(n)$. -/
theorem D1_eq_D2_add_D3 {n : ℕ} (hn : 6 ≤ n) : D1 n = D2 (n - 6) + D3 n := by
  have h := (eq_add_shifted_of_tsum_eq_zero hasPolyWeightGrowth_d1Weight
    hasPolyWeightGrowth_d2Weight hasPolyWeightGrowth_d3Weight 6
    (fun q hq ↦ by
      have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
      simpa only [D1_eq_weightedPartitionCount, D2_eq_weightedPartitionCount,
        D3_eq_weightedPartitionCount] using tsum_D1_sub_D2_sub_D3_eq_zero hqn)).2 n hn
  simpa only [D1_eq_weightedPartitionCount, D2_eq_weightedPartitionCount,
    D3_eq_weightedPartitionCount] using h

/-- Repaired second modulo-$28$ colored partition identity in `ℤ`-difference form: for every
$n \ge 6$, $D_1(n) - D_2(n - 6) - D_3(n) = 0$. -/
theorem D1_sub_D2_sub_D3_eq_zero {n : ℕ} (hn : 6 ≤ n) :
    (D1 n : ℤ) - D2 (n - 6) - D3 n = 0 := by
  rw [D1_eq_D2_add_D3 hn]; push_cast; ring

/-- For $n < 14$, the literal two-color count `D1Literal n` agrees with `D1 n`. -/
theorem D1Literal_eq_D1_of_lt {n : ℕ} (hn : n < 14) : D1Literal n = D1 n := by
  rw [D1Literal_eq_weightedPartitionCount, D1_eq_weightedPartitionCount]
  refine Combinatorics.weightedPartitionCount_congr fun m hm1 hmn ↦ ?_
  have hm14 : m % 28 ≠ 14 := by rw [Nat.mod_eq_of_lt (by omega : m < 28)]; omega
  rw [d1LiteralWeight_def, d1Weight_def]; split_ifs with h1 h2 h3 <;> omega

/-- For $n < 14$, the literal two-color count `D2Literal n` agrees with `D2 n`. -/
theorem D2Literal_eq_D2_of_lt {n : ℕ} (hn : n < 14) : D2Literal n = D2 n := by
  rw [D2Literal_eq_weightedPartitionCount, D2_eq_weightedPartitionCount]
  refine Combinatorics.weightedPartitionCount_congr fun m hm1 hmn ↦ ?_
  have hm14 : m % 28 ≠ 14 := by rw [Nat.mod_eq_of_lt (by omega : m < 28)]; omega
  rw [d2LiteralWeight_def, d2Weight_def]; split_ifs with h1 h2 h3 <;> omega

/-- For $6 \le n < 14$, the literal two-color relation $D_1^{\mathrm{lit}}(n) -
D_2^{\mathrm{lit}}(n - 6) - D_3(n) = 0$ holds. -/
theorem D1Literal_sub_D2Literal_sub_D3_eq_zero_of_lt {n : ℕ} (hn6 : 6 ≤ n) (hn14 : n < 14) :
    (D1Literal n : ℤ) - D2Literal (n - 6) - D3 n = 0 := by
  rw [D1Literal_eq_D1_of_lt hn14, D2Literal_eq_D2_of_lt (by omega), D1_sub_D2_sub_D3_eq_zero hn6]

/-- Evaluation $D_1(6) = 8$ ($6$ together with the $7$ two-colored partitions of $1^6$). -/
theorem D1_six : D1 6 = 8 := by
  rw [D1_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_two_base (parts := [6]) (by decide) (by decide)]
  rfl

/-- Evaluation $D_2(0) = 1$. -/
theorem D2_zero : D2 0 = 1 := by simp

/-- Evaluation $D_3(6) = 7$ (the $7$ two-colored partitions of $1^6$). -/
theorem D3_six : D3 6 = 7 := by
  rw [D3_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_two_base (parts := []) (by decide) (by decide)]
  rfl

/-- Evaluation `D1Literal 6 = 8` at $n = 6$. -/
theorem D1Literal_six : D1Literal 6 = 8 := by
  rw [D1Literal_eq_D1_of_lt (by decide), D1_six]

/-- Evaluation `D2Literal 0 = 1` at $n = 0$. -/
theorem D2Literal_zero : D2Literal 0 = 1 := by simp

/-- Verification of the illustrated $n = 6$ case: `D1Literal 6 - D2Literal 0 - D3 6 = 0`. -/
theorem D1Literal_six_sub_D2Literal_zero_sub_D3_six :
    (D1Literal 6 : ℤ) - D2Literal 0 - D3 6 = 0 := by
  rw [D1Literal_six, D2Literal_zero, D3_six]; rfl

/-- Repaired evaluation $D_1(14) = 39$ (including $4$ single-part partitions of size $14$). -/
theorem D1_fourteen : D1 14 = 39 := by
  rw [D1_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_two_base (parts := [14, 14, 14, 14, 8, 6])
      (by decide) (by decide)]
  rfl

/-- Literal two-color evaluation `D1Literal 14 = 37` at $n = 14$. -/
theorem D1Literal_fourteen : D1Literal 14 = 37 := by
  rw [D1Literal_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_two_base (parts := [14, 14, 8, 6])
      (by decide) (by decide)]
  rfl

/-- Evaluation $D_2(8) = 1$. -/
theorem D2_eight : D2 8 = 1 := by
  rw [D2_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_zero_base (parts := [8, 6]) (by decide) (by decide)]
  rfl

/-- Literal two-color evaluation `D2Literal 8 = 1` at $n = 8$. -/
theorem D2Literal_eight : D2Literal 8 = 1 := by
  rw [D2Literal_eq_D2_of_lt (by decide), D2_eight]

/-- Evaluation $D_3(14) = 38$. -/
theorem D3_fourteen : D3 14 = 38 := by
  rw [D3_eq_weightedPartitionCount,
    eval_weighted_fin weightedPartitionCount_two_base (parts := [13, 13, 7, 7])
      (by decide) (by decide)]
  rfl

/-- Exact discrepancy of the literal two-color statement at $n = 14$:
`D1Literal 14 - D2Literal (14 - 6) - D3 14 = -2`. -/
theorem D1Literal_fourteen_sub_D2Literal_sub_D3 :
    (D1Literal 14 : ℤ) - D2Literal (14 - 6) - D3 14 = -2 := by
  rw [D1Literal_fourteen, show 14 - 6 = 8 by rfl, D2Literal_eight, D3_fourteen]; rfl

/-- Counterexample witness at $n = 14$: the literal two-color difference is nonzero. -/
theorem D1Literal_fourteen_sub_ne_zero :
    (D1Literal 14 : ℤ) - D2Literal (14 - 6) - D3 14 ≠ 0 := by
  rw [D1Literal_fourteen_sub_D2Literal_sub_D3]; decide

/-- Counterexample witness in `ℕ` at $n = 14$: `D1Literal 14 ≠ D2Literal (14 - 6) + D3 14`. -/
theorem D1Literal_fourteen_ne_add : D1Literal 14 ≠ D2Literal (14 - 6) + D3 14 := by
  rw [D1Literal_fourteen, show 14 - 6 = 8 by rfl, D2Literal_eight, D3_fourteen]; decide

end Papers.arxiv_2305_14988
