module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.FiniteFieldCheckers

/-!
# Section 5 Example 2: $\mathbb{F}_9\mathcal{R}$-Skew Cyclic Code of Length $(49, 36)$

Formalization of Section 5 Example 2 (`arXiv:2305.10404v1`, lines 413–471) and Table 1 Row 2
(`\label{tab2}`, line 496) of Om Prakash, Shikha Patel, and Habibul Islam,
*"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*, under
standard Lean axioms:

1. **Commutative $\mathbb{F}_9[x]$ factorizations**: explicit 5-factor decomposition of
   $x^{49} - 1$ over $\mathbb{F}_9$ (`X_pow_49_sub_one_factorization_ex2`), divisibility
   $f(x) \mid x^{49} - 1$ and $f(x) f^*(x) \mid x^{49} - 1$ for
   $f(x) = x^3 + w^3 x^2 + w^5 x + 2$, and the degree-7 weight-2 witness
   $q_{\mathrm{wt2}}(x) f(x) = x^7 - 1$.
2. **Skew $\mathbb{F}_9[x;\Theta]$ factorizations and skew-adjoint conditions**: explicit
   factorizations $x^{36} - 1 = h_i(x) g_i(x)$, skew adjoints $h_i^\dagger(x)$, and right
   divisibility $x^{36} - 1 \mid_R h_i^\dagger(x) h_i(x)$ for $i = 1, 2$.
3. **Classical and CSS quantum parameters & refutation of $d = 4$**: construction of `codeEx2` of
   length $(49, 36)$, verification of $[121, 114, 2]_9$ (`hasCodeParameters_mixedGrayCode_codeEx2`)
   and $[[121, 107, 2]]_9$ (`hasQuantumParameters_cssCode_codeEx2`), and refutations of the claimed
   $[121, 114, 4]_9$ and $[[121, 107, 4]]_9$ parameters as well as superiority over Edel's
   $[[121, 106, 4]]_9$ code.

## Main declarations

* `Papers.arxiv_2305_10404.fEx2`, `Papers.arxiv_2305_10404.f1Ex2`,
  `Papers.arxiv_2305_10404.f2Ex2`, `Papers.arxiv_2305_10404.qwt2Ex2`,
  `Papers.arxiv_2305_10404.X_pow_49_sub_one_factorization_ex2`,
  `Papers.arxiv_2305_10404.fEx2_dvd_X_pow_49_sub_one`,
  `Papers.arxiv_2305_10404.fEx2_reverse_eq`, `Papers.arxiv_2305_10404.fEx2_mul_reverse_dvd`.
* `Papers.arxiv_2305_10404.g1Ex2`, `Papers.arxiv_2305_10404.g2Ex2`,
  `Papers.arxiv_2305_10404.h1Ex2`, `Papers.arxiv_2305_10404.h2Ex2`,
  `Papers.arxiv_2305_10404.h1DaggerEx2`, `Papers.arxiv_2305_10404.h2DaggerEx2`,
  `Papers.arxiv_2305_10404.q1DaggerEx2`, `Papers.arxiv_2305_10404.q2DaggerEx2`,
  `Papers.arxiv_2305_10404.h1Ex2_mul_g1Ex2`, `Papers.arxiv_2305_10404.h2Ex2_mul_g2Ex2`,
  `Papers.arxiv_2305_10404.skewDagger_h1Ex2_eq`, `Papers.arxiv_2305_10404.skewDagger_h2Ex2_eq`,
  `Papers.arxiv_2305_10404.skewDagger_h1Ex2_mul_h1Ex2`,
  `Papers.arxiv_2305_10404.skewDagger_h2Ex2_mul_h2Ex2`.
* `Papers.arxiv_2305_10404.codeEx2`, `Papers.arxiv_2305_10404.basisF9`,
  `Papers.arxiv_2305_10404.finrank_mixedGrayCode_codeEx2`,
  `Papers.arxiv_2305_10404.hasCodeParameters_mixedGrayCode_codeEx2`,
  `Papers.arxiv_2305_10404.not_hasCodeParameters_mixedGrayCode_codeEx2_four`,
  `Papers.arxiv_2305_10404.hasMixedGrayCSSCode_codeEx2`,
  `Papers.arxiv_2305_10404.cssMinDist_codeEx2_eq_two`,
  `Papers.arxiv_2305_10404.hasQuantumParameters_cssCode_codeEx2`,
  `Papers.arxiv_2305_10404.not_hasQuantumParameters_cssCode_codeEx2_four`,
  `Papers.arxiv_2305_10404.not_isBetterQuantumCode_codeEx2_edel`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 5, Example 2 (lines 413–471), Gray-map matrix (`\label{eq3}`, lines 433–440), and
  Table 1, Row 2 (`\label{tab2}`, line 496).
* Note: In `arXiv:2305.10404v1`, Section 5 Example 2 (lines 440 and 469–470) and Table 1 Row 2
  (line 496) claim $\varphi(\mathcal{C})$ is $[121, 114, 4]_9$ and the CSS quantum code is
  $[[121, 107, 4]]_9$ (improving on Edel's $[[121, 106, 4]]_9$ code). In fact,
  $q_{\mathrm{wt2}}(x) f(x) = x^7 - 1$ in $\mathbb{F}_9[x]$ and $f_7 - 1 \cdot f_0 = -2 \ne 0$,
  so $(x^7 - 1, 0)$ yields a weight-$2$ codeword in $\varphi(\mathcal{C}) \setminus
  \varphi(\mathcal{C})^\perp$. Thus the true parameters are $[121, 114, 2]_9$ and
  $[[121, 107, 2]]_9$, which is not better than $[[121, 106, 4]]_9$
  (`not_hasCodeParameters_mixedGrayCode_codeEx2_four`,
  `not_hasQuantumParameters_cssCode_codeEx2_four`, `not_isBetterQuantumCode_codeEx2_edel`).
-/

public section

namespace Papers.arxiv_2305_10404

open Matrix TauCeti TauCeti.OreExtension
open scoped Polynomial Papers.arxiv_2305_10404

/-! ### 1. Commutative $\mathbb{F}_9[x]$ polynomials and factorizations ($\alpha = 49$) -/

section CommutativeEx2

/-- Generator polynomial $f(x) = x^3 + w^3 x^2 + w^5 x + 2 \in \mathbb{F}_9[x]$. -/
noncomputable def fEx2 : F9[X] :=
  Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
    Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2

/-- Definitional expansion of `fEx2`. -/
theorem fEx2_def :
    fEx2 = Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2 := by rfl

/-- Linear factor $f_1(x) = x + 2 \in \mathbb{F}_9[x]$. -/
noncomputable def f1Ex2 : F9[X] := Polynomial.X + Polynomial.C 2

/-- Definitional expansion of `f1Ex2`. -/
theorem f1Ex2_def : f1Ex2 = Polynomial.X + Polynomial.C 2 := by rfl

/-- Cubic Frobenius-conjugate factor $f_2(x) = x^3 + w x^2 + w^7 x + 2 \in \mathbb{F}_9[x]$. -/
noncomputable def f2Ex2 : F9[X] :=
  Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
    Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2

/-- Definitional expansion of `f2Ex2`. -/
theorem f2Ex2_def :
    f2Ex2 = Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
      Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2 := by rfl

/-- Degree-$4$ cofactor $q_{\mathrm{wt2}}(x) = x^4 + w^7 x^3 + 2 x^2 + w^5 x + 1$ of
$x^7 - 1$ by $f(x)$. -/
noncomputable def qwt2Ex2 : F9[X] :=
  Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 3 +
    Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 5) * Polynomial.X + 1

/-- Definitional expansion of `qwt2Ex2`. -/
theorem qwt2Ex2_def :
    qwt2Ex2 = Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 3 +
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 5) * Polynomial.X + 1 := by rfl

private def fEx2Coeff (k : ℕ) : F9 :=
  if k < 4 then match k with | 3 => 1 | 2 => F9.w ^ 3 | 1 => F9.w ^ 5 | 0 => 2 | _ => 0 else 0

private def f2Ex2Coeff (k : ℕ) : F9 :=
  if k < 4 then match k with | 3 => 1 | 2 => F9.w | 1 => F9.w ^ 7 | 0 => 2 | _ => 0 else 0

private def qwt2Ex2Coeff (k : ℕ) : F9 :=
  if k < 5 then
    match k with | 4 => 1 | 3 => F9.w ^ 7 | 2 => 2 | 1 => F9.w ^ 5 | 0 => 1 | _ => 0
  else 0

private lemma coeff_polyOfCoeff {F : Type*} [Field F] {p : F[X]} {D : ℕ} {c : ℕ → F}
    (hp : p = polyOfCoeff D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) (k : ℕ) :
    p.coeff k = c k := by
  rw [hp, polyOfCoeff_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < D + 1
  · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
    exact (hc k (by omega)).symm

private lemma fEx2_eq_sum : fEx2 = polyOfCoeff 3 fEx2Coeff := by
  rw [fEx2_def, polyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    fEx2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, one_mul, mul_one]

private lemma f2Ex2_eq_sum : f2Ex2 = polyOfCoeff 3 f2Ex2Coeff := by
  rw [f2Ex2_def, polyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    f2Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, one_mul, mul_one]

private lemma qwt2Ex2_eq_sum : qwt2Ex2 = polyOfCoeff 4 qwt2Ex2Coeff := by
  rw [qwt2Ex2_def, polyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    qwt2Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, one_mul]

/-- The generator polynomial `fEx2` has natural degree `3`. -/
theorem natDegree_fEx2 : fEx2.natDegree = 3 :=
  natDegree_polyOfCoeff_eq fEx2_eq_sum (fun m hm ↦ by simp [fEx2Coeff, show ¬ m < 4 by omega])
    (by decide)

/-- Explicit factorization $q_{\mathrm{wt2}}(x) f(x) = x^7 - 1$ in $\mathbb{F}_9[x]$. -/
theorem qwt2Ex2_mul_fEx2 : qwt2Ex2 * fEx2 = Polynomial.X ^ 7 - 1 :=
  commPoly_mul_eq_X_pow_sub_one (M := 7) (Dp := 4) (Dq := 3)
    qwt2Ex2_eq_sum (fun m hm ↦ by simp [qwt2Ex2Coeff, show ¬ m < 5 by omega])
    fEx2_eq_sum (fun m hm ↦ by simp [fEx2Coeff, show ¬ m < 4 by omega]) (by decide) (by decide)

/-- Product identity $f_1(x) f_2(x) = q_{\mathrm{wt2}}(x)$ in $\mathbb{F}_9[x]$. -/
theorem f1Ex2_mul_f2Ex2 : f1Ex2 * f2Ex2 = qwt2Ex2 := by
  have h3 : F9.w + 2 = F9.w ^ 7 := by decide
  have h2 : F9.w ^ 7 + 2 * F9.w = 2 := by decide
  have h1 : (2 : F9) + 2 * F9.w ^ 7 = F9.w ^ 5 := by decide
  have h0 : (2 : F9) * 2 = 1 := by decide
  rw [f1Ex2_def, f2Ex2_def, qwt2Ex2_def]
  calc (Polynomial.X + Polynomial.C (2 : F9)) *
        (Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
          Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2)
      = Polynomial.X ^ 4 + Polynomial.C (F9.w + 2) * Polynomial.X ^ 3 +
          Polynomial.C (F9.w ^ 7 + 2 * F9.w) * Polynomial.X ^ 2 +
          Polynomial.C (2 + 2 * F9.w ^ 7) * Polynomial.X + Polynomial.C (2 * 2) := by
          simp only [map_add, map_mul, map_ofNat]
          ring
    _ = Polynomial.X ^ 4 + Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 3 +
          Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (F9.w ^ 5) * Polynomial.X + 1 := by
          rw [h3, h2, h1, h0, map_one]

/-- Degree-$7$ three-factor factorization $f_1(x) f_2(x) f(x) = x^7 - 1$ in $\mathbb{F}_9[x]$. -/
theorem f1Ex2_mul_f2Ex2_mul_fEx2 : f1Ex2 * f2Ex2 * fEx2 = Polynomial.X ^ 7 - 1 := by
  rw [f1Ex2_mul_f2Ex2, qwt2Ex2_mul_fEx2]

/-- Five-factor decomposition of $x^{49} - 1$ in $\mathbb{F}_9[x]$. -/
theorem X_pow_49_sub_one_factorization_ex2 :
    (Polynomial.X + Polynomial.C (2 : F9)) *
      (Polynomial.X ^ 3 + Polynomial.C F9.w * Polynomial.X ^ 2 +
        Polynomial.C (F9.w ^ 7) * Polynomial.X + Polynomial.C 2) *
      (Polynomial.X ^ 3 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 2 +
        Polynomial.C (F9.w ^ 5) * Polynomial.X + Polynomial.C 2) *
      (Polynomial.X ^ 21 + Polynomial.C F9.w * Polynomial.X ^ 14 +
        Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 7 + Polynomial.C 2) *
      (Polynomial.X ^ 21 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 14 +
        Polynomial.C (F9.w ^ 5) * Polynomial.X ^ 7 + Polynomial.C 2) =
      Polynomial.X ^ 49 - 1 := by
  have hf1_sub : f1Ex2 = Polynomial.X - 1 := by
    rw [f1Ex2_def, show (2 : F9) = -1 by decide, map_neg, map_one, sub_eq_add_neg]
  have h7 : (Polynomial.X - 1 : F9[X]) * f2Ex2 * fEx2 = Polynomial.X ^ 7 - 1 := by
    rw [← hf1_sub, f1Ex2_mul_f2Ex2_mul_fEx2]
  have hcomp := congrArg (fun p : F9[X] ↦ p.comp (Polynomial.X ^ 7)) h7
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp, ← pow_mul] at hcomp
  have hf2_comp :
      f2Ex2.comp (Polynomial.X ^ 7) =
        Polynomial.X ^ 21 + Polynomial.C F9.w * Polynomial.X ^ 14 +
          Polynomial.C (F9.w ^ 7) * Polynomial.X ^ 7 + Polynomial.C 2 := by
    rw [f2Ex2_def]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← pow_mul]
  have hf_comp :
      fEx2.comp (Polynomial.X ^ 7) =
        Polynomial.X ^ 21 + Polynomial.C (F9.w ^ 3) * Polynomial.X ^ 14 +
          Polynomial.C (F9.w ^ 5) * Polynomial.X ^ 7 + Polynomial.C 2 := by
    rw [fEx2_def]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← pow_mul]
  have h7_eq : (Polynomial.X : F9[X]) ^ 7 - 1 = f1Ex2 * f2Ex2 * fEx2 :=
    f1Ex2_mul_f2Ex2_mul_fEx2.symm
  rw [h7_eq, hf2_comp, hf_comp] at hcomp
  simpa only [f1Ex2_def, f2Ex2_def, fEx2_def] using hcomp

/-- `fEx2` divides $x^{49} - 1$ in $\mathbb{F}_9[x]$. -/
theorem fEx2_dvd_X_pow_49_sub_one : fEx2 ∣ Polynomial.X ^ 49 - 1 :=
  dvd_trans ⟨qwt2Ex2, by rw [mul_comm, qwt2Ex2_mul_fEx2]⟩
    (X_pow_sub_one_dvd_of_dvd (by decide : 7 ∣ 49))

/-- Reciprocal polynomial identity $f^*(x) = 2 f_2(x)$ in $\mathbb{F}_9[x]$. -/
theorem fEx2_reverse_eq : fEx2.reverse = Polynomial.C 2 * f2Ex2 := by
  have hf := coeff_polyOfCoeff fEx2_eq_sum (fun m hm ↦ by simp [fEx2Coeff, show ¬ m < 4 by omega])
  have hf2 := coeff_polyOfCoeff f2Ex2_eq_sum
    (fun m hm ↦ by simp [f2Ex2Coeff, show ¬ m < 4 by omega])
  ext k : 2
  rw [Polynomial.coeff_reverse, natDegree_fEx2, Polynomial.coeff_C_mul]
  by_cases hk : k < 4
  · rw [Polynomial.revAt_le (by omega), hf, hf2]
    have hdec : ∀ j : Fin 4, fEx2Coeff (3 - (j : ℕ)) = 2 * f2Ex2Coeff (j : ℕ) := by decide
    exact hdec ⟨k, hk⟩
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), hf, hf2,
      show fEx2Coeff k = 0 by simp [fEx2Coeff, hk],
      show f2Ex2Coeff k = 0 by simp [f2Ex2Coeff, hk], mul_zero]

/-- Dual-containing condition $f(x) f^*(x) \mid x^{49} - 1$ in $\mathbb{F}_9[x]$. -/
theorem fEx2_mul_reverse_dvd : fEx2 * fEx2.reverse ∣ Polynomial.X ^ 49 - 1 := by
  rw [fEx2_reverse_eq]
  have hmul : (fEx2 * (Polynomial.C (2 : F9) * f2Ex2)) * (Polynomial.C 2 * f1Ex2) =
      Polynomial.X ^ 7 - 1 := by
    calc (fEx2 * (Polynomial.C (2 : F9) * f2Ex2)) * (Polynomial.C 2 * f1Ex2)
        = (Polynomial.C (2 : F9) * Polynomial.C 2) * (f1Ex2 * f2Ex2 * fEx2) := by ring
      _ = Polynomial.C ((2 : F9) * 2) * (Polynomial.X ^ 7 - 1) := by
          rw [← Polynomial.C_mul, f1Ex2_mul_f2Ex2_mul_fEx2]
      _ = Polynomial.X ^ 7 - 1 := by
          rw [show (2 : F9) * 2 = 1 by decide, map_one, one_mul]
  exact dvd_trans ⟨Polynomial.C 2 * f1Ex2, hmul.symm⟩
    (X_pow_sub_one_dvd_of_dvd (by decide : 7 ∣ 49))

end CommutativeEx2

/-! ### 2. Skew $\mathbb{F}_9[x;\Theta]$ factorizations and adjoint conditions ($\beta = 36$) -/

section SkewEx2

/-- First component skew generator $g_1(x) = w^6 x^2 + x + 1 \in \mathbb{F}_9[x;\Theta]$. -/
noncomputable def g1Ex2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 6) * X ^ 2 + X + 1

/-- Definitional expansion of `g1Ex2`. -/
theorem g1Ex2_def : g1Ex2 = C (F9.w ^ 6) * X ^ 2 + X + 1 := by rfl

/-- Second component skew generator $g_2(x) = w^2 x^2 + x + 1 \in \mathbb{F}_9[x;\Theta]$. -/
noncomputable def g2Ex2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 2) * X ^ 2 + X + 1

/-- Definitional expansion of `g2Ex2`. -/
theorem g2Ex2_def : g2Ex2 = C (F9.w ^ 2) * X ^ 2 + X + 1 := by rfl

/-- Left cofactor $h_1(x)$ of $x^{36} - 1 = h_1(x) g_1(x)$ in $\mathbb{F}_9[x;\Theta]$. -/
noncomputable def h1Ex2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 2) * X ^ 34 + C 2 * X ^ 33 + C (F9.w ^ 7) * X ^ 32 + C 2 * X ^ 31 + X ^ 30 +
    C (F9.w ^ 6) * X ^ 28 + X ^ 27 + C (F9.w ^ 3) * X ^ 26 + X ^ 25 + C 2 * X ^ 24 +
    C (F9.w ^ 2) * X ^ 22 + C 2 * X ^ 21 + C (F9.w ^ 7) * X ^ 20 + C 2 * X ^ 19 + X ^ 18 +
    C (F9.w ^ 6) * X ^ 16 + X ^ 15 + C (F9.w ^ 3) * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
    C (F9.w ^ 2) * X ^ 10 + C 2 * X ^ 9 + C (F9.w ^ 7) * X ^ 8 + C 2 * X ^ 7 + X ^ 6 +
    C (F9.w ^ 6) * X ^ 4 + X ^ 3 + C (F9.w ^ 3) * X ^ 2 + X + C 2

/-- Definitional expansion of `h1Ex2`. -/
theorem h1Ex2_def :
    h1Ex2 =
      C (F9.w ^ 2) * X ^ 34 + C 2 * X ^ 33 + C (F9.w ^ 7) * X ^ 32 + C 2 * X ^ 31 + X ^ 30 +
        C (F9.w ^ 6) * X ^ 28 + X ^ 27 + C (F9.w ^ 3) * X ^ 26 + X ^ 25 + C 2 * X ^ 24 +
        C (F9.w ^ 2) * X ^ 22 + C 2 * X ^ 21 + C (F9.w ^ 7) * X ^ 20 + C 2 * X ^ 19 + X ^ 18 +
        C (F9.w ^ 6) * X ^ 16 + X ^ 15 + C (F9.w ^ 3) * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
        C (F9.w ^ 2) * X ^ 10 + C 2 * X ^ 9 + C (F9.w ^ 7) * X ^ 8 + C 2 * X ^ 7 + X ^ 6 +
        C (F9.w ^ 6) * X ^ 4 + X ^ 3 + C (F9.w ^ 3) * X ^ 2 + X + C 2 := by rfl

/-- Left cofactor $h_2(x)$ of $x^{36} - 1 = h_2(x) g_2(x)$ in $\mathbb{F}_9[x;\Theta]$. -/
noncomputable def h2Ex2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 6) * X ^ 34 + C 2 * X ^ 33 + C (F9.w ^ 5) * X ^ 32 + C 2 * X ^ 31 + X ^ 30 +
    C (F9.w ^ 2) * X ^ 28 + X ^ 27 + C F9.w * X ^ 26 + X ^ 25 + C 2 * X ^ 24 +
    C (F9.w ^ 6) * X ^ 22 + C 2 * X ^ 21 + C (F9.w ^ 5) * X ^ 20 + C 2 * X ^ 19 + X ^ 18 +
    C (F9.w ^ 2) * X ^ 16 + X ^ 15 + C F9.w * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
    C (F9.w ^ 6) * X ^ 10 + C 2 * X ^ 9 + C (F9.w ^ 5) * X ^ 8 + C 2 * X ^ 7 + X ^ 6 +
    C (F9.w ^ 2) * X ^ 4 + X ^ 3 + C F9.w * X ^ 2 + X + C 2

/-- Definitional expansion of `h2Ex2`. -/
theorem h2Ex2_def :
    h2Ex2 =
      C (F9.w ^ 6) * X ^ 34 + C 2 * X ^ 33 + C (F9.w ^ 5) * X ^ 32 + C 2 * X ^ 31 + X ^ 30 +
        C (F9.w ^ 2) * X ^ 28 + X ^ 27 + C F9.w * X ^ 26 + X ^ 25 + C 2 * X ^ 24 +
        C (F9.w ^ 6) * X ^ 22 + C 2 * X ^ 21 + C (F9.w ^ 5) * X ^ 20 + C 2 * X ^ 19 + X ^ 18 +
        C (F9.w ^ 2) * X ^ 16 + X ^ 15 + C F9.w * X ^ 14 + X ^ 13 + C 2 * X ^ 12 +
        C (F9.w ^ 6) * X ^ 10 + C 2 * X ^ 9 + C (F9.w ^ 5) * X ^ 8 + C 2 * X ^ 7 + X ^ 6 +
        C (F9.w ^ 2) * X ^ 4 + X ^ 3 + C F9.w * X ^ 2 + X + C 2 := by rfl

/-- Explicit skew adjoint $h_1^\dagger(x)$ in $\mathbb{F}_9[x;\Theta]$. -/
noncomputable def h1DaggerEx2 : SkewPoly F9 frobF9.toRingHom :=
  C 2 * X ^ 34 + X ^ 33 + C (F9.w ^ 3) * X ^ 32 + X ^ 31 + C (F9.w ^ 6) * X ^ 30 +
    X ^ 28 + C 2 * X ^ 27 + C (F9.w ^ 7) * X ^ 26 + C 2 * X ^ 25 + C (F9.w ^ 2) * X ^ 24 +
    C 2 * X ^ 22 + X ^ 21 + C (F9.w ^ 3) * X ^ 20 + X ^ 19 + C (F9.w ^ 6) * X ^ 18 +
    X ^ 16 + C 2 * X ^ 15 + C (F9.w ^ 7) * X ^ 14 + C 2 * X ^ 13 + C (F9.w ^ 2) * X ^ 12 +
    C 2 * X ^ 10 + X ^ 9 + C (F9.w ^ 3) * X ^ 8 + X ^ 7 + C (F9.w ^ 6) * X ^ 6 +
    X ^ 4 + C 2 * X ^ 3 + C (F9.w ^ 7) * X ^ 2 + C 2 * X + C (F9.w ^ 2)

/-- Definitional expansion of `h1DaggerEx2`. -/
theorem h1DaggerEx2_def :
    h1DaggerEx2 =
      C 2 * X ^ 34 + X ^ 33 + C (F9.w ^ 3) * X ^ 32 + X ^ 31 + C (F9.w ^ 6) * X ^ 30 +
        X ^ 28 + C 2 * X ^ 27 + C (F9.w ^ 7) * X ^ 26 + C 2 * X ^ 25 + C (F9.w ^ 2) * X ^ 24 +
        C 2 * X ^ 22 + X ^ 21 + C (F9.w ^ 3) * X ^ 20 + X ^ 19 + C (F9.w ^ 6) * X ^ 18 +
        X ^ 16 + C 2 * X ^ 15 + C (F9.w ^ 7) * X ^ 14 + C 2 * X ^ 13 + C (F9.w ^ 2) * X ^ 12 +
        C 2 * X ^ 10 + X ^ 9 + C (F9.w ^ 3) * X ^ 8 + X ^ 7 + C (F9.w ^ 6) * X ^ 6 +
        X ^ 4 + C 2 * X ^ 3 + C (F9.w ^ 7) * X ^ 2 + C 2 * X + C (F9.w ^ 2) := by rfl

/-- Explicit skew adjoint $h_2^\dagger(x)$ in $\mathbb{F}_9[x;\Theta]$. -/
noncomputable def h2DaggerEx2 : SkewPoly F9 frobF9.toRingHom :=
  C 2 * X ^ 34 + X ^ 33 + C F9.w * X ^ 32 + X ^ 31 + C (F9.w ^ 2) * X ^ 30 +
    X ^ 28 + C 2 * X ^ 27 + C (F9.w ^ 5) * X ^ 26 + C 2 * X ^ 25 + C (F9.w ^ 6) * X ^ 24 +
    C 2 * X ^ 22 + X ^ 21 + C F9.w * X ^ 20 + X ^ 19 + C (F9.w ^ 2) * X ^ 18 +
    X ^ 16 + C 2 * X ^ 15 + C (F9.w ^ 5) * X ^ 14 + C 2 * X ^ 13 + C (F9.w ^ 6) * X ^ 12 +
    C 2 * X ^ 10 + X ^ 9 + C F9.w * X ^ 8 + X ^ 7 + C (F9.w ^ 2) * X ^ 6 +
    X ^ 4 + C 2 * X ^ 3 + C (F9.w ^ 5) * X ^ 2 + C 2 * X + C (F9.w ^ 6)

/-- Definitional expansion of `h2DaggerEx2`. -/
theorem h2DaggerEx2_def :
    h2DaggerEx2 =
      C 2 * X ^ 34 + X ^ 33 + C F9.w * X ^ 32 + X ^ 31 + C (F9.w ^ 2) * X ^ 30 +
        X ^ 28 + C 2 * X ^ 27 + C (F9.w ^ 5) * X ^ 26 + C 2 * X ^ 25 + C (F9.w ^ 6) * X ^ 24 +
        C 2 * X ^ 22 + X ^ 21 + C F9.w * X ^ 20 + X ^ 19 + C (F9.w ^ 2) * X ^ 18 +
        X ^ 16 + C 2 * X ^ 15 + C (F9.w ^ 5) * X ^ 14 + C 2 * X ^ 13 + C (F9.w ^ 6) * X ^ 12 +
        C 2 * X ^ 10 + X ^ 9 + C F9.w * X ^ 8 + X ^ 7 + C (F9.w ^ 2) * X ^ 6 +
        X ^ 4 + C 2 * X ^ 3 + C (F9.w ^ 5) * X ^ 2 + C 2 * X + C (F9.w ^ 6) := by rfl

/-- Left quotient $q_1^\dagger(x)$ witnessing $h_1^\dagger(x) h_1(x) = q_1^\dagger(x)(x^{36}-1)$.
-/
noncomputable def q1DaggerEx2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 6) * X ^ 32 + C (F9.w ^ 5) * X ^ 31 + C F9.w * X ^ 30 + C (F9.w ^ 6) * X ^ 29 +
    C (F9.w ^ 7) * X ^ 28 + C (F9.w ^ 2) * X ^ 27 + C 2 * X ^ 26 + C 2 * X ^ 25 + C 2 * X ^ 24 +
    C (F9.w ^ 6) * X ^ 23 + C (F9.w ^ 7) * X ^ 22 + C (F9.w ^ 2) * X ^ 21 + C F9.w * X ^ 20 +
    C (F9.w ^ 7) * X ^ 19 + C (F9.w ^ 6) * X ^ 18 + C (F9.w ^ 2) * X ^ 14 + C F9.w * X ^ 13 +
    C (F9.w ^ 5) * X ^ 12 + C (F9.w ^ 2) * X ^ 11 + C (F9.w ^ 3) * X ^ 10 + C (F9.w ^ 6) * X ^ 9 +
    X ^ 8 + X ^ 7 + X ^ 6 + C (F9.w ^ 2) * X ^ 5 + C (F9.w ^ 3) * X ^ 4 +
    C (F9.w ^ 6) * X ^ 3 + C (F9.w ^ 5) * X ^ 2 + C (F9.w ^ 3) * X + C (F9.w ^ 2)

/-- Definitional expansion of `q1DaggerEx2`. -/
theorem q1DaggerEx2_def :
    q1DaggerEx2 =
      C (F9.w ^ 6) * X ^ 32 + C (F9.w ^ 5) * X ^ 31 + C F9.w * X ^ 30 + C (F9.w ^ 6) * X ^ 29 +
        C (F9.w ^ 7) * X ^ 28 + C (F9.w ^ 2) * X ^ 27 + C 2 * X ^ 26 + C 2 * X ^ 25 +
        C 2 * X ^ 24 + C (F9.w ^ 6) * X ^ 23 + C (F9.w ^ 7) * X ^ 22 + C (F9.w ^ 2) * X ^ 21 +
        C F9.w * X ^ 20 + C (F9.w ^ 7) * X ^ 19 + C (F9.w ^ 6) * X ^ 18 +
        C (F9.w ^ 2) * X ^ 14 + C F9.w * X ^ 13 + C (F9.w ^ 5) * X ^ 12 +
        C (F9.w ^ 2) * X ^ 11 + C (F9.w ^ 3) * X ^ 10 + C (F9.w ^ 6) * X ^ 9 +
        X ^ 8 + X ^ 7 + X ^ 6 + C (F9.w ^ 2) * X ^ 5 + C (F9.w ^ 3) * X ^ 4 +
        C (F9.w ^ 6) * X ^ 3 + C (F9.w ^ 5) * X ^ 2 + C (F9.w ^ 3) * X + C (F9.w ^ 2) := by rfl

/-- Left quotient $q_2^\dagger(x)$ witnessing $h_2^\dagger(x) h_2(x) = q_2^\dagger(x)(x^{36}-1)$.
-/
noncomputable def q2DaggerEx2 : SkewPoly F9 frobF9.toRingHom :=
  C (F9.w ^ 2) * X ^ 32 + C (F9.w ^ 7) * X ^ 31 + C (F9.w ^ 3) * X ^ 30 + C (F9.w ^ 2) * X ^ 29 +
    C (F9.w ^ 5) * X ^ 28 + C (F9.w ^ 6) * X ^ 27 + C 2 * X ^ 26 + C 2 * X ^ 25 + C 2 * X ^ 24 +
    C (F9.w ^ 2) * X ^ 23 + C (F9.w ^ 5) * X ^ 22 + C (F9.w ^ 6) * X ^ 21 + C (F9.w ^ 3) * X ^ 20 +
    C (F9.w ^ 5) * X ^ 19 + C (F9.w ^ 2) * X ^ 18 + C (F9.w ^ 6) * X ^ 14 + C (F9.w ^ 3) * X ^ 13 +
    C (F9.w ^ 7) * X ^ 12 + C (F9.w ^ 6) * X ^ 11 + C F9.w * X ^ 10 + C (F9.w ^ 2) * X ^ 9 +
    X ^ 8 + X ^ 7 + X ^ 6 + C (F9.w ^ 6) * X ^ 5 + C F9.w * X ^ 4 +
    C (F9.w ^ 2) * X ^ 3 + C (F9.w ^ 7) * X ^ 2 + C F9.w * X + C (F9.w ^ 6)

/-- Definitional expansion of `q2DaggerEx2`. -/
theorem q2DaggerEx2_def :
    q2DaggerEx2 =
      C (F9.w ^ 2) * X ^ 32 + C (F9.w ^ 7) * X ^ 31 + C (F9.w ^ 3) * X ^ 30 +
        C (F9.w ^ 2) * X ^ 29 + C (F9.w ^ 5) * X ^ 28 + C (F9.w ^ 6) * X ^ 27 + C 2 * X ^ 26 +
        C 2 * X ^ 25 + C 2 * X ^ 24 + C (F9.w ^ 2) * X ^ 23 + C (F9.w ^ 5) * X ^ 22 +
        C (F9.w ^ 6) * X ^ 21 + C (F9.w ^ 3) * X ^ 20 + C (F9.w ^ 5) * X ^ 19 +
        C (F9.w ^ 2) * X ^ 18 + C (F9.w ^ 6) * X ^ 14 + C (F9.w ^ 3) * X ^ 13 +
        C (F9.w ^ 7) * X ^ 12 + C (F9.w ^ 6) * X ^ 11 + C F9.w * X ^ 10 +
        C (F9.w ^ 2) * X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + C (F9.w ^ 6) * X ^ 5 + C F9.w * X ^ 4 +
        C (F9.w ^ 2) * X ^ 3 + C (F9.w ^ 7) * X ^ 2 + C F9.w * X + C (F9.w ^ 6) := by rfl

private def g1Ex2Coeff (k : ℕ) : F9 :=
  if k < 3 then match k with | 2 => F9.w ^ 6 | 1 => 1 | 0 => 1 | _ => 0 else 0

private def g2Ex2Coeff (k : ℕ) : F9 :=
  if k < 3 then match k with | 2 => F9.w ^ 2 | 1 => 1 | 0 => 1 | _ => 0 else 0

private def h1Ex2Coeff (k : ℕ) : F9 :=
  if k < 35 then
    match k % 12 with
    | 10 => F9.w ^ 2 | 9 => 2 | 8 => F9.w ^ 7 | 7 => 2 | 6 => 1
    | 4 => F9.w ^ 6 | 3 => 1 | 2 => F9.w ^ 3 | 1 => 1 | 0 => 2 | _ => 0
  else 0

private def h2Ex2Coeff (k : ℕ) : F9 :=
  if k < 35 then
    match k % 12 with
    | 10 => F9.w ^ 6 | 9 => 2 | 8 => F9.w ^ 5 | 7 => 2 | 6 => 1
    | 4 => F9.w ^ 2 | 3 => 1 | 2 => F9.w | 1 => 1 | 0 => 2 | _ => 0
  else 0

private def h1DaggerEx2Coeff (k : ℕ) : F9 :=
  if k < 35 then
    match k % 12 with
    | 10 => 2 | 9 => 1 | 8 => F9.w ^ 3 | 7 => 1 | 6 => F9.w ^ 6
    | 4 => 1 | 3 => 2 | 2 => F9.w ^ 7 | 1 => 2 | 0 => F9.w ^ 2 | _ => 0
  else 0

private def h2DaggerEx2Coeff (k : ℕ) : F9 :=
  if k < 35 then
    match k % 12 with
    | 10 => 2 | 9 => 1 | 8 => F9.w | 7 => 1 | 6 => F9.w ^ 2
    | 4 => 1 | 3 => 2 | 2 => F9.w ^ 5 | 1 => 2 | 0 => F9.w ^ 6 | _ => 0
  else 0

private def q1DaggerEx2Coeff (k : ℕ) : F9 :=
  if k < 33 then
    match k with
    | 32 => F9.w ^ 6 | 31 => F9.w ^ 5 | 30 => F9.w | 29 => F9.w ^ 6 | 28 => F9.w ^ 7
    | 27 => F9.w ^ 2 | 26 => 2 | 25 => 2 | 24 => 2 | 23 => F9.w ^ 6 | 22 => F9.w ^ 7
    | 21 => F9.w ^ 2 | 20 => F9.w | 19 => F9.w ^ 7 | 18 => F9.w ^ 6 | 14 => F9.w ^ 2
    | 13 => F9.w | 12 => F9.w ^ 5 | 11 => F9.w ^ 2 | 10 => F9.w ^ 3 | 9 => F9.w ^ 6
    | 8 => 1 | 7 => 1 | 6 => 1 | 5 => F9.w ^ 2 | 4 => F9.w ^ 3 | 3 => F9.w ^ 6
    | 2 => F9.w ^ 5 | 1 => F9.w ^ 3 | 0 => F9.w ^ 2 | _ => 0
  else 0

private def q2DaggerEx2Coeff (k : ℕ) : F9 :=
  if k < 33 then
    match k with
    | 32 => F9.w ^ 2 | 31 => F9.w ^ 7 | 30 => F9.w ^ 3 | 29 => F9.w ^ 2 | 28 => F9.w ^ 5
    | 27 => F9.w ^ 6 | 26 => 2 | 25 => 2 | 24 => 2 | 23 => F9.w ^ 2 | 22 => F9.w ^ 5
    | 21 => F9.w ^ 6 | 20 => F9.w ^ 3 | 19 => F9.w ^ 5 | 18 => F9.w ^ 2 | 14 => F9.w ^ 6
    | 13 => F9.w ^ 3 | 12 => F9.w ^ 7 | 11 => F9.w ^ 6 | 10 => F9.w | 9 => F9.w ^ 2
    | 8 => 1 | 7 => 1 | 6 => 1 | 5 => F9.w ^ 6 | 4 => F9.w | 3 => F9.w ^ 2
    | 2 => F9.w ^ 7 | 1 => F9.w | 0 => F9.w ^ 6 | _ => 0
  else 0

private lemma coeff_skewPolyOfCoeff {S : Type*} [Semiring S] {Θ : S →+* S} {p : SkewPoly S Θ}
    {D : ℕ} {c : ℕ → S} (hp : p = skewPolyOfCoeff Θ D c)
    (hc : ∀ k, D + 1 ≤ k → c k = 0) (k : ℕ) :
    p.coeff k = c k := by
  rw [hp, skewPolyOfCoeff_def, OreExtension.finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hk : k < D + 1
  · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
    exact (hc k (by omega)).symm

private lemma C_mul_X_skew_eq_monomial (a : F9) :
    (C a : SkewPoly F9 frobF9.toRingHom) * X = monomial 1 a := by
  rw [← pow_one (X : SkewPoly F9 frobF9.toRingHom), C_mul_X_pow_eq_monomial]

private lemma g1Ex2_eq_sum : g1Ex2 = skewPolyOfCoeff frobF9.toRingHom 2 g1Ex2Coeff := by
  rw [g1Ex2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    g1Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]
  simp only [X_eq_monomial, ← C_one, ← monomial_zero_left]

private lemma g2Ex2_eq_sum : g2Ex2 = skewPolyOfCoeff frobF9.toRingHom 2 g2Ex2Coeff := by
  rw [g2Ex2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    g2Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]
  simp only [X_eq_monomial, ← C_one, ← monomial_zero_left]

private lemma h1Ex2_eq_sum : h1Ex2 = skewPolyOfCoeff frobF9.toRingHom 34 h1Ex2Coeff := by
  rw [h1Ex2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    h1Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left, map_zero, add_zero]

private lemma h2Ex2_eq_sum : h2Ex2 = skewPolyOfCoeff frobF9.toRingHom 34 h2Ex2Coeff := by
  rw [h2Ex2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    h2Ex2Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [X_eq_monomial, ← monomial_zero_left, map_zero, add_zero]

private lemma h1DaggerEx2_eq_sum :
    h1DaggerEx2 = skewPolyOfCoeff frobF9.toRingHom 34 h1DaggerEx2Coeff := by
  rw [h1DaggerEx2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    h1DaggerEx2Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial, C_mul_X_skew_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [← monomial_zero_left, map_zero, add_zero]

private lemma h2DaggerEx2_eq_sum :
    h2DaggerEx2 = skewPolyOfCoeff frobF9.toRingHom 34 h2DaggerEx2Coeff := by
  rw [h2DaggerEx2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    h2DaggerEx2Coeff, Nat.reduceAdd, Nat.reduceLT, Nat.reduceMod, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial, C_mul_X_skew_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [← monomial_zero_left, map_zero, add_zero]

private lemma q1DaggerEx2_eq_sum :
    q1DaggerEx2 = skewPolyOfCoeff frobF9.toRingHom 32 q1DaggerEx2Coeff := by
  rw [q1DaggerEx2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    q1DaggerEx2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial, C_mul_X_skew_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [← monomial_zero_left, map_zero, add_zero]

private lemma q2DaggerEx2_eq_sum :
    q2DaggerEx2 = skewPolyOfCoeff frobF9.toRingHom 32 q2DaggerEx2Coeff := by
  rw [q2DaggerEx2_def, skewPolyOfCoeff_def]
  simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
    q2DaggerEx2Coeff, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  simp only [C_mul_X_pow_eq_monomial, C_mul_X_skew_eq_monomial]
  simp only [X_pow_eq_monomial]
  simp only [← monomial_zero_left, map_zero, add_zero]

/-- Explicit factorization $h_1(x) g_1(x) = x^{36} - 1$ in $\mathbb{F}_9[x;\Theta]$. -/
theorem h1Ex2_mul_g1Ex2 : h1Ex2 * g1Ex2 = X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF9_iterate (M := 36) (Dp := 34) (Dq := 2)
    h1Ex2_eq_sum (fun m hm ↦ by simp [h1Ex2Coeff, show ¬ m < 35 by omega])
    g1Ex2_eq_sum (fun m hm ↦ by simp [g1Ex2Coeff, show ¬ m < 3 by omega]) (by decide) (by decide)

/-- Explicit factorization $h_2(x) g_2(x) = x^{36} - 1$ in $\mathbb{F}_9[x;\Theta]$. -/
theorem h2Ex2_mul_g2Ex2 : h2Ex2 * g2Ex2 = X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF9_iterate (M := 36) (Dp := 34) (Dq := 2)
    h2Ex2_eq_sum (fun m hm ↦ by simp [h2Ex2Coeff, show ¬ m < 35 by omega])
    g2Ex2_eq_sum (fun m hm ↦ by simp [g2Ex2Coeff, show ¬ m < 3 by omega]) (by decide) (by decide)

/-- Natural degree of `g1Ex2` is `2`. -/
theorem natDegree_g1Ex2 : g1Ex2.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g1Ex2_eq_sum
    (fun m hm ↦ by simp [g1Ex2Coeff, show ¬ m < 3 by omega]) (by decide)

/-- Natural degree of `g2Ex2` is `2`. -/
theorem natDegree_g2Ex2 : g2Ex2.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g2Ex2_eq_sum
    (fun m hm ↦ by simp [g2Ex2Coeff, show ¬ m < 3 by omega]) (by decide)

/-- Natural degree of `h1Ex2` is `34`. -/
theorem natDegree_h1Ex2 : h1Ex2.natDegree = 34 :=
  natDegree_skewPolyOfCoeff_eq h1Ex2_eq_sum
    (fun m hm ↦ by simp [h1Ex2Coeff, show ¬ m < 35 by omega]) (by decide)

/-- Natural degree of `h2Ex2` is `34`. -/
theorem natDegree_h2Ex2 : h2Ex2.natDegree = 34 :=
  natDegree_skewPolyOfCoeff_eq h2Ex2_eq_sum
    (fun m hm ↦ by simp [h2Ex2Coeff, show ¬ m < 35 by omega]) (by decide)

/-- The skew adjoint `skewDagger frobF9.toRingHom h1Ex2` equals `h1DaggerEx2`. -/
theorem skewDagger_h1Ex2_eq : skewDagger frobF9.toRingHom h1Ex2 = h1DaggerEx2 := by
  have hc1 := coeff_skewPolyOfCoeff h1Ex2_eq_sum
    (fun m hm ↦ by simp [h1Ex2Coeff, show ¬ m < 35 by omega])
  have hcd := coeff_skewPolyOfCoeff h1DaggerEx2_eq_sum
    (fun m hm ↦ by simp [h1DaggerEx2Coeff, show ¬ m < 35 by omega])
  apply OreExtension.ext
  intro k
  rw [coeff_skewDagger, natDegree_h1Ex2, hcd k]
  by_cases hk : k < 35
  · rw [ite_eq_left_iff.mpr (fun hn ↦ by omega), hc1, frobF9_iterate]
    have hdec : ∀ j : Fin 35,
        (if (j : ℕ) % 2 = 0 then h1Ex2Coeff (34 - (j : ℕ))
          else frobF9 (h1Ex2Coeff (34 - (j : ℕ)))) = h1DaggerEx2Coeff (j : ℕ) := by decide
    exact hdec ⟨k, hk⟩
  · rw [ite_eq_right_iff.mpr (fun hle ↦ by omega),
      show h1DaggerEx2Coeff k = 0 by simp [h1DaggerEx2Coeff, hk]]

/-- The skew adjoint `skewDagger frobF9.toRingHom h2Ex2` equals `h2DaggerEx2`. -/
theorem skewDagger_h2Ex2_eq : skewDagger frobF9.toRingHom h2Ex2 = h2DaggerEx2 := by
  have hc2 := coeff_skewPolyOfCoeff h2Ex2_eq_sum
    (fun m hm ↦ by simp [h2Ex2Coeff, show ¬ m < 35 by omega])
  have hcd := coeff_skewPolyOfCoeff h2DaggerEx2_eq_sum
    (fun m hm ↦ by simp [h2DaggerEx2Coeff, show ¬ m < 35 by omega])
  apply OreExtension.ext
  intro k
  rw [coeff_skewDagger, natDegree_h2Ex2, hcd k]
  by_cases hk : k < 35
  · rw [ite_eq_left_iff.mpr (fun hn ↦ by omega), hc2, frobF9_iterate]
    have hdec : ∀ j : Fin 35,
        (if (j : ℕ) % 2 = 0 then h2Ex2Coeff (34 - (j : ℕ))
          else frobF9 (h2Ex2Coeff (34 - (j : ℕ)))) = h2DaggerEx2Coeff (j : ℕ) := by decide
    exact hdec ⟨k, hk⟩
  · rw [ite_eq_right_iff.mpr (fun hle ↦ by omega),
      show h2DaggerEx2Coeff k = 0 by simp [h2DaggerEx2Coeff, hk]]

/-- Right divisibility $h_1^\dagger(x) h_1(x) = q_1^\dagger(x) (x^{36} - 1)$ in
$\mathbb{F}_9[x;\Theta]$. -/
theorem skewDagger_h1Ex2_mul_h1Ex2 :
    skewDagger frobF9.toRingHom h1Ex2 * h1Ex2 = q1DaggerEx2 * (X ^ 36 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF9_iterate (M := 36) (Dh := 34) (Dq := 32)
    h1Ex2_eq_sum (fun m hm ↦ by simp [h1Ex2Coeff, show ¬ m < 35 by omega]) natDegree_h1Ex2
    q1DaggerEx2_eq_sum (fun m hm ↦ by simp [q1DaggerEx2Coeff, show ¬ m < 33 by omega])
    (by decide) (by decide)

/-- Right divisibility $h_2^\dagger(x) h_2(x) = q_2^\dagger(x) (x^{36} - 1)$ in
$\mathbb{F}_9[x;\Theta]$. -/
theorem skewDagger_h2Ex2_mul_h2Ex2 :
    skewDagger frobF9.toRingHom h2Ex2 * h2Ex2 = q2DaggerEx2 * (X ^ 36 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF9_iterate (M := 36) (Dh := 34) (Dq := 32)
    h2Ex2_eq_sum (fun m hm ↦ by simp [h2Ex2Coeff, show ¬ m < 35 by omega]) natDegree_h2Ex2
    q2DaggerEx2_eq_sum (fun m hm ↦ by simp [q2DaggerEx2Coeff, show ¬ m < 33 by omega])
    (by decide) (by decide)

end SkewEx2

/-! ### 3. Mixed code, Gray parameters, CSS quantum code, and refutation of $d = 4$ -/

section CodeAndQuantumEx2

/-- First-block cyclic code $\mathcal{C}' = \langle f(x) \rangle$ of length $49$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx2Alpha : LinearCode F9 (Fin 49) :=
  TauCeti.cyclicCodeOfGenPoly 49 fEx2

/-- Definitional expansion of `codeEx2Alpha`. -/
theorem codeEx2Alpha_def : codeEx2Alpha = TauCeti.cyclicCodeOfGenPoly 49 fEx2 := by rfl

/-- First component skew cyclic code $\mathcal{C}_1 = \langle g_1(x) \rangle$ of length $36$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx2Beta1 : LinearCode F9 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g1Ex2

/-- Definitional expansion of `codeEx2Beta1`. -/
theorem codeEx2Beta1_def :
    codeEx2Beta1 = skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g1Ex2 := by rfl

/-- Second component skew cyclic code $\mathcal{C}_2 = \langle g_2(x) \rangle$ of length $36$ over
$\mathbb{F}_9$. -/
noncomputable def codeEx2Beta2 : LinearCode F9 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g2Ex2

/-- Definitional expansion of `codeEx2Beta2`. -/
theorem codeEx2Beta2_def :
    codeEx2Beta2 = skewCyclicCodeOfGenPoly frobF9.toRingHom 36 g2Ex2 := by rfl

/-- Skew cyclic code $\mathscr{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$ of length $36$
over $\mathcal{R} = \mathbb{F}_9[u]/\langle u^2 - u\rangle$. -/
noncomputable def codeEx2Beta : LinearCode (IdempRing F9) (Fin 36) :=
  ringCodeFromComps codeEx2Beta1 codeEx2Beta2

/-- Definitional expansion of `codeEx2Beta`. -/
theorem codeEx2Beta_def : codeEx2Beta = ringCodeFromComps codeEx2Beta1 codeEx2Beta2 := by rfl

/-- Separable mixed code $\mathcal{C} = \mathcal{C}' \otimes \mathscr{C}$ of length $(49, 36)$
over $\mathbb{F}_9\mathcal{R}$. -/
noncomputable def codeEx2 : MixedLinearCode F9 49 36 :=
  mixedCodeProd codeEx2Alpha codeEx2Beta

/-- Definitional expansion of `codeEx2`. -/
theorem codeEx2_def : codeEx2 = mixedCodeProd codeEx2Alpha codeEx2Beta := by rfl

/-- `codeEx2` is separable. -/
theorem isSeparableMixedCode_codeEx2 : IsSeparableMixedCode codeEx2 :=
  isSeparableMixedCode_mixedCodeProd codeEx2Alpha codeEx2Beta

/-- The Gray-image code $\varphi_M(\mathcal{C})$ of length $121$ over $\mathbb{F}_9$ has dimension
$114 = 46 + 34 + 34$. -/
theorem finrank_mixedGrayCode_codeEx2 :
    Module.finrank F9 (mixedGrayCode (benchmarkMatrix F9) codeEx2) = 114 := by
  rw [codeEx2_def, codeEx2Alpha_def, codeEx2Beta_def, codeEx2Beta1_def, codeEx2Beta2_def,
    finrank_mixedGrayCode_cyclic_skew two_ne_zero_F9 fEx2_dvd_X_pow_49_sub_one
      ⟨h1Ex2, h1Ex2_mul_g1Ex2⟩ ⟨h2Ex2, h2Ex2_mul_g2Ex2⟩,
    natDegree_fEx2, natDegree_g1Ex2, natDegree_g2Ex2]

/-- The Gray-image code $\varphi_M(\mathcal{C})$ has $9^{114}$ codewords. -/
theorem natCard_mixedGrayCode_codeEx2 :
    Nat.card (mixedGrayCode (benchmarkMatrix F9) codeEx2) = 9 ^ 114 := by
  rw [Module.natCard_eq_pow_finrank (K := F9), finrank_mixedGrayCode_codeEx2,
    Nat.card_eq_fintype_card, card_F9]

private lemma fEx2_dvd_X_pow_7_sub_C_one :
    fEx2 ∣ Polynomial.X ^ 7 - Polynomial.C (1 : F9) :=
  ⟨qwt2Ex2, by rw [mul_comm, qwt2Ex2_mul_fEx2, map_one]⟩

private lemma fEx2_coeff_7_sub_coeff_0_ne :
    fEx2.coeff 7 - (1 : F9) * fEx2.coeff 0 ≠ 0 := by
  have hc := coeff_polyOfCoeff fEx2_eq_sum
    (fun m hm ↦ by simp [fEx2Coeff, show ¬ m < 4 by omega])
  rw [hc 7, hc 0]
  decide

/-- Exact classical linear-code parameters $[121, 114, 2]_9$ for
`mixedGrayCode (benchmarkMatrix F9) codeEx2`. -/
theorem hasCodeParameters_mixedGrayCode_codeEx2 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeEx2) 114 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo
    (Θ := frobF9.toRingHom) (α := 49) (β := 36) two_ne_zero_F9
    fEx2_dvd_X_pow_49_sub_one (by rw [natDegree_fEx2]; decide) (by rw [natDegree_fEx2]; decide)
    ⟨h1Ex2, h1Ex2_mul_g1Ex2⟩ (by rw [natDegree_g1Ex2]; decide)
    ⟨h2Ex2, h2Ex2_mul_g2Ex2⟩ (by rw [natDegree_g2Ex2]; decide)
    (by decide : 0 < 7) (by decide : 7 < 49) (one_ne_zero)
    fEx2_dvd_X_pow_7_sub_C_one fEx2_coeff_7_sub_coeff_0_ne
  rwa [natDegree_fEx2, natDegree_g1Ex2, natDegree_g2Ex2] at h

/-- Exact minimum Hamming distance of `mixedGrayCode (benchmarkMatrix F9) codeEx2` is `2`. -/
theorem hammingMinDist_mixedGrayCode_codeEx2 :
    (mixedGrayCode (benchmarkMatrix F9) codeEx2 :
      Set (Fin (49 + 2 * 36) → F9)).hammingMinDist = 2 :=
  hasCodeParameters_mixedGrayCode_codeEx2.2

/-- Refutation of the claimed $[121, 114, 4]_9$ classical parameters for
`mixedGrayCode (benchmarkMatrix F9) codeEx2`. -/
theorem not_hasCodeParameters_mixedGrayCode_codeEx2_four :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F9) codeEx2) 114 4 := by
  intro h
  have hd := h.2
  rw [hammingMinDist_mixedGrayCode_codeEx2] at hd
  omega

/-- Canonical $\mathbb{F}_3$-basis `(1, w)` of `F9`. -/
noncomputable def basisF9 : Module.Basis (Fin 2) (ZMod 3) F9 :=
  QuadraticAlgebra.basis (1 : ZMod 3) 1

/-- Definitional expansion of `basisF9`. -/
theorem basisF9_def : basisF9 = QuadraticAlgebra.basis (1 : ZMod 3) 1 := by rfl

private lemma frobF9_iterate_36 : frobF9.toRingHom^[36] = RingHom.id F9 := by
  ext z : 1
  rw [frobF9_iterate]
  simp

/-- Existence of the CSS quantum code constructed from `codeEx2` and `benchmarkMatrix F9`. -/
theorem hasMixedGrayCSSCode_codeEx2 :
    HasMixedGrayCSSCode basisF9 (FiniteField.traceDualBasis 3 basisF9)
      (benchmarkMatrix F9) codeEx2 := by
  rw [codeEx2_def, codeEx2Alpha_def, codeEx2Beta_def, codeEx2Beta1_def, codeEx2Beta2_def]
  exact quantum_code_of_cyclic_and_skew_rightDvd
    (FiniteField.isTraceDualBasis_traceDualBasis 3 basisF9) frobF9 frobF9_iterate_36
    two_ne_zero_F9 benchmarkMatrix_mul_transpose fEx2_dvd_X_pow_49_sub_one fEx2_mul_reverse_dvd
    h1Ex2_mul_g1Ex2 h2Ex2_mul_g2Ex2 ⟨q1DaggerEx2, skewDagger_h1Ex2_mul_h1Ex2.symm⟩
    ⟨q2DaggerEx2, skewDagger_h2Ex2_mul_h2Ex2.symm⟩

private lemma cssParams_codeEx2 :
    let φC := mixedGrayCode (benchmarkMatrix F9) codeEx2
    cssMinDist φC φC = 2 ∧
      HasQuantumParameters (cssCode basisF9 φC φC) basisF9
        (FiniteField.traceDualBasis 3 basisF9) 107 2 := by
  have h := hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo
    (FiniteField.isTraceDualBasis_traceDualBasis 3 basisF9) two_ne_zero_F9 frobF9
    (α := 49) (β := 36) frobF9_iterate_36 fEx2_dvd_X_pow_49_sub_one
    (by rw [natDegree_fEx2]; decide) (by rw [natDegree_fEx2]; decide) fEx2_mul_reverse_dvd
    h1Ex2_mul_g1Ex2 (by rw [natDegree_g1Ex2]; decide)
    h2Ex2_mul_g2Ex2 (by rw [natDegree_g2Ex2]; decide)
    ⟨q1DaggerEx2, skewDagger_h1Ex2_mul_h1Ex2.symm⟩
    ⟨q2DaggerEx2, skewDagger_h2Ex2_mul_h2Ex2.symm⟩
    (by decide : 0 < 7) (by decide : 7 < 49) one_ne_zero
    fEx2_dvd_X_pow_7_sub_C_one fEx2_coeff_7_sub_coeff_0_ne
    (by rw [natDegree_fEx2, natDegree_g1Ex2, natDegree_g2Ex2]; decide)
  rwa [natDegree_fEx2, natDegree_g1Ex2, natDegree_g2Ex2] at h

/-- Exact CSS minimum distance of `mixedGrayCode (benchmarkMatrix F9) codeEx2` is `2`. -/
theorem cssMinDist_codeEx2_eq_two :
    cssMinDist (mixedGrayCode (benchmarkMatrix F9) codeEx2)
      (mixedGrayCode (benchmarkMatrix F9) codeEx2) = 2 :=
  cssParams_codeEx2.1

/-- Exact CSS quantum code parameters $[[121, 107, 2]]_9$ for `codeEx2`. -/
theorem hasQuantumParameters_cssCode_codeEx2 :
    HasQuantumParameters
      (cssCode basisF9 (mixedGrayCode (benchmarkMatrix F9) codeEx2)
        (mixedGrayCode (benchmarkMatrix F9) codeEx2))
      basisF9 (FiniteField.traceDualBasis 3 basisF9) 107 2 :=
  cssParams_codeEx2.2

/-- Refutation of the claimed $[[121, 107, 4]]_9$ quantum parameters for `codeEx2`. -/
theorem not_hasQuantumParameters_cssCode_codeEx2_four :
    ¬ HasQuantumParameters
        (cssCode basisF9 (mixedGrayCode (benchmarkMatrix F9) codeEx2)
          (mixedGrayCode (benchmarkMatrix F9) codeEx2))
        basisF9 (FiniteField.traceDualBasis 3 basisF9) 107 4 := by
  intro h
  have hd := h.2
  rw [hasQuantumParameters_cssCode_codeEx2.2] at hd
  omega

/-- Because the true CSS distance is `2 < 4`, the obtained code `[[121, 107, 2]]_9` does not
improve on the comparison code `[[121, 106, 4]]_9`. -/
theorem not_isBetterQuantumCode_codeEx2_edel :
    ¬ IsBetterQuantumCode 121 107 2 121 106 4 := by
  rintro ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> omega

end CodeAndQuantumEx2

end Papers.arxiv_2305_10404
