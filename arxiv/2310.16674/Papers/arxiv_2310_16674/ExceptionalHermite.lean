module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# $X_m$-Hermite Exceptional Orthogonal Polynomials (`arxiv-2310.16674`)

Formalizes Section II.1 of C. Quesne, *Connecting exceptional orthogonal polynomials of different
kind*, J. Math. Phys. 65 (2024), `arXiv:2310.16674` (`main.tex`),
including the Gamma-ratio monic Jacobi pole disproof, type-III $X_m$-Hermite
polynomials `xHermiteIII` and real-coefficient `xHermiteIIIReal`, monicity and
degree theorems (including odd-`m` non-monicity), the Miki--Tsujimoto differential-operator
representation, and the Marquette--Quesne conversion `marquetteHermite`.

## Main declarations

* `Papers.arxiv_2310_16674.jacobiPoly_gamma_pole_disproof`
* `Papers.arxiv_2310_16674.xHermiteIII`, `xHermiteIII_def`, `xHermiteIII_zero`,
  `xHermiteIII_of_ge`, `xHermiteIII_of_missing`, `monic_xHermiteIII`, `natDegree_xHermiteIII`,
  `xHermiteIII_odd_not_monic`
* `Papers.arxiv_2310_16674.xHermiteIIIReal`, `xHermiteIIIReal_def`, `xHermiteIIIReal_zero`,
  `xHermiteIIIReal_map`, `monic_xHermiteIIIReal`, `natDegree_xHermiteIIIReal`
* `Papers.arxiv_2310_16674.xHermiteIII_miki_operator`
* `Papers.arxiv_2310_16674.marquetteHermite`, `marquetteHermite_def`, `marquetteHermite_zero`,
  `marquetteHermite_zero_eq`, `marquetteHermite_eq_xHermiteIII`

## Source correspondence

* `main.tex`, Section II (`\label{eq:monic}`,
  lines 77--120).

## Formalization Notes

* `jacobiPoly_gamma_pole_disproof` and `xHermiteIII_odd_not_monic` witness the parameter poles and
  even-codimension condition documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset PaperLib.Polynomial Polynomial
open scoped Nat

namespace Papers.arxiv_2310_16674

/-! ### Section 1: Monic Jacobi Gamma Pole Disproof -/

section MonicBridges

/-- Pole disproof for the Gamma-ratio monic Jacobi conversion: at `n = 1, α = 0, β = -2`
(where `n + α + β + 1 = 0`), `Real.Gamma 0 = 0` annihilates the Gamma ratio while
`jacobiPoly ℝ 0 (-2) 1 = 1 ≠ 0`. -/
theorem jacobiPoly_gamma_pole_disproof :
    ((1 : ℕ) : ℝ) + (0 : ℝ) + (-2 : ℝ) + 1 = 0 ∧
      jacobiPoly ℝ 0 (-2) 1 ≠
        C (Real.Gamma (2 * ((1 : ℕ) : ℝ) + 0 + (-2) + 1) /
            (2 ^ 1 * ((1 : ℕ)! : ℝ) * Real.Gamma (((1 : ℕ) : ℝ) + 0 + (-2) + 1))) *
          monicJacobi ℝ 0 (-2) 1 := by
  refine ⟨by norm_num, ?_⟩
  have h0 : ((1 : ℕ) : ℝ) + 0 + (-2) + 1 = 0 := by norm_num
  rw [h0, Real.Gamma_zero, mul_zero, div_zero, map_zero, zero_mul, jacobiPoly_one]
  intro heq
  have hev := congrArg (eval 0) heq
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero] at hev
  norm_num at hev

end MonicBridges

/-! ### Section 2: $X_m$-Hermite Polynomials -/

section XHermite

/-- The type-III $X_m$-Hermite exceptional orthogonal polynomial `\hat{H}_n^{(\mathrm{III},m)}` in
`ℂ[X]`, equal to `1` for `n = 0`, `0` on the `m` missing degrees `1 ≤ n ≤ m`, and
`\mathrm{i}^m (H_m(\mathrm{i} X) H_{n-m}(X) + \mathrm{i} (m/2) H_{m-1}(\mathrm{i} X) H_{n-m-1}(X))`
(in monic Hermite normalization) for `n ≥ m + 1`. -/
noncomputable def xHermiteIII (m n : ℕ) : ℂ[X] :=
  if n = 0 then 1
  else if m + 1 ≤ n then
    C (Complex.I ^ m) *
      ((monicHermite ℂ m).comp (C Complex.I * X) * monicHermite ℂ (n - m) +
        C (Complex.I * ((m : ℂ) / 2)) * (monicHermite ℂ (m - 1)).comp (C Complex.I * X) *
          monicHermite ℂ (n - m - 1))
  else 0

/-- Definitional expansion of `xHermiteIII`. -/
theorem xHermiteIII_def (m n : ℕ) :
    xHermiteIII m n =
      if n = 0 then 1
      else if m + 1 ≤ n then
        C (Complex.I ^ m) *
          ((monicHermite ℂ m).comp (C Complex.I * X) * monicHermite ℂ (n - m) +
            C (Complex.I * ((m : ℂ) / 2)) * (monicHermite ℂ (m - 1)).comp (C Complex.I * X) *
              monicHermite ℂ (n - m - 1))
      else 0 :=
  rfl

/-- At degree `0`, `xHermiteIII m 0 = 1`. -/
@[simp, grind =]
theorem xHermiteIII_zero (m : ℕ) : xHermiteIII m 0 = 1 := by
  simp [xHermiteIII_def]

/-- Explicit branch of `xHermiteIII m n` for `m + 1 ≤ n`. -/
theorem xHermiteIII_of_ge {m n : ℕ} (hn : m + 1 ≤ n) :
    xHermiteIII m n =
      C (Complex.I ^ m) *
        ((monicHermite ℂ m).comp (C Complex.I * X) * monicHermite ℂ (n - m) +
          C (Complex.I * ((m : ℂ) / 2)) * (monicHermite ℂ (m - 1)).comp (C Complex.I * X) *
            monicHermite ℂ (n - m - 1)) := by
  have hn0 : n ≠ 0 := by omega
  simp [xHermiteIII_def, hn0, hn]

/-- On the `m` missing degrees `1 ≤ n ≤ m`, `xHermiteIII m n` vanishes. -/
theorem xHermiteIII_of_missing {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    xHermiteIII m n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ m + 1 ≤ n := by omega
  simp [xHermiteIII_def, hn0, hnot]

private lemma leadingCoeff_monicHermite_comp_I_mul_X (m : ℕ) :
    ((monicHermite ℂ m).comp (C Complex.I * X)).natDegree = m ∧
      ((monicHermite ℂ m).comp (C Complex.I * X)).leadingCoeff = Complex.I ^ m := by
  have hIX_nd : (C Complex.I * X).natDegree = 1 := by
    rw [natDegree_C_mul Complex.I_ne_zero, natDegree_X]
  have hIX_lc : (C Complex.I * X).leadingCoeff = Complex.I := by
    rw [leadingCoeff_C_mul_X]
  have hnd : ((monicHermite ℂ m).comp (C Complex.I * X)).natDegree = m := by
    rw [natDegree_comp, natDegree_monicHermite, hIX_nd, mul_one]
  have hlc : ((monicHermite ℂ m).comp (C Complex.I * X)).leadingCoeff = Complex.I ^ m := by
    rw [leadingCoeff_comp (by rw [hIX_nd]; exact one_ne_zero),
      (monic_monicHermite ℂ m).leadingCoeff, hIX_lc, natDegree_monicHermite, one_mul]
  exact ⟨hnd, hlc⟩

private lemma xHermiteIII_leadingCoeff_degree {m n : ℕ} (hn : m + 1 ≤ n) :
    (xHermiteIII m n).natDegree = n ∧
      (xHermiteIII m n).leadingCoeff = (-1 : ℂ) ^ m := by
  rw [xHermiteIII_of_ge hn]
  have hm := leadingCoeff_monicHermite_comp_I_mul_X m
  have hm1 := leadingCoeff_monicHermite_comp_I_mul_X (m - 1)
  let A : ℂ[X] := (monicHermite ℂ m).comp (C Complex.I * X) * monicHermite ℂ (n - m)
  let B : ℂ[X] := C (Complex.I * ((m : ℂ) / 2)) *
    (monicHermite ℂ (m - 1)).comp (C Complex.I * X) * monicHermite ℂ (n - m - 1)
  have hA_ne : A ≠ 0 := by
    apply mul_ne_zero
    · exact fun h ↦ by
        have hlc := hm.2
        rw [h, leadingCoeff_zero] at hlc
        exact pow_ne_zero m Complex.I_ne_zero hlc.symm
    · exact monicHermite_ne_zero ℂ (n - m)
  have hA_lc : A.leadingCoeff = Complex.I ^ m := by
    dsimp [A]
    rw [leadingCoeff_mul, hm.2, (monic_monicHermite ℂ (n - m)).leadingCoeff, mul_one]
  have hA_nd : A.natDegree = n := by
    dsimp [A]
    have h1 : (monicHermite ℂ m).comp (C Complex.I * X) ≠ 0 := fun h ↦ by
      have hlc := hm.2; rw [h, leadingCoeff_zero] at hlc
      exact pow_ne_zero m Complex.I_ne_zero hlc.symm
    rw [natDegree_mul h1 (monicHermite_ne_zero ℂ (n - m)), hm.1, natDegree_monicHermite]
    omega
  have hA_deg : A.degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hA_ne, hA_nd]
  have hB_deg : B.degree < A.degree := by
    rw [hA_deg]
    dsimp [B]
    have hdeg_le : (C (Complex.I * ((m : ℂ) / 2)) *
        (monicHermite ℂ (m - 1)).comp (C Complex.I * X) *
          monicHermite ℂ (n - m - 1)).degree ≤
        ((m - 1 + (n - m - 1) : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      have h1 : (C (Complex.I * ((m : ℂ) / 2)) *
          (monicHermite ℂ (m - 1)).comp (C Complex.I * X)).degree ≤
          ((m - 1 : ℕ) : WithBot ℕ) := by
        have hd1 : ((monicHermite ℂ (m - 1)).comp (C Complex.I * X)).degree ≤
            ((m - 1 : ℕ) : WithBot ℕ) := by
          calc ((monicHermite ℂ (m - 1)).comp (C Complex.I * X)).degree
              ≤ (((monicHermite ℂ (m - 1)).comp (C Complex.I * X)).natDegree : WithBot ℕ) :=
                degree_le_natDegree
            _ = ((m - 1 : ℕ) : WithBot ℕ) := by rw [hm1.1]
        simpa only [zero_add] using
          degree_mul_le_of_le (degree_C_le (a := Complex.I * ((m : ℂ) / 2))) hd1
      have h2 : (monicHermite ℂ (n - m - 1)).degree = ((n - m - 1 : ℕ) : WithBot ℕ) :=
        degree_monicHermite ℂ (n - m - 1)
      rw [h2]
      push_cast
      exact add_le_add h1 le_rfl
    refine lt_of_le_of_lt hdeg_le ?_
    exact_mod_cast (by omega : m - 1 + (n - m - 1) < n)
  have hsum_deg : (A + B).degree = (n : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt hB_deg, hA_deg]
  have hsum_nd : (A + B).natDegree = n := natDegree_eq_of_degree_eq_some hsum_deg
  have hsum_lc : (A + B).leadingCoeff = Complex.I ^ m := by
    rw [add_comm, leadingCoeff_add_of_degree_lt hB_deg, hA_lc]
  have hIm : Complex.I ^ m ≠ 0 := pow_ne_zero m Complex.I_ne_zero
  have hnd : (C (Complex.I ^ m) * (A + B)).natDegree = n := by
    rw [natDegree_C_mul hIm, hsum_nd]
  have hlc : (C (Complex.I ^ m) * (A + B)).leadingCoeff = (-1 : ℂ) ^ m := by
    rw [leadingCoeff_mul, leadingCoeff_C, hsum_lc, ← mul_pow, Complex.I_mul_I]
  exact ⟨hnd, hlc⟩

/-- For even codimension `m`, `xHermiteIII m n` is monic on every valid degree `n = 0 ∨ m + 1 ≤ n`.
-/
theorem monic_xHermiteIII {m n : ℕ} (hm : Even m) (hn : n = 0 ∨ m + 1 ≤ n) :
    (xHermiteIII m n).Monic := by
  rcases hn with rfl | hn
  · simp
  · rw [Monic, (xHermiteIII_leadingCoeff_degree hn).2]
    exact hm.neg_one_pow

/-- For every `n = 0` or `m + 1 ≤ n`, `(xHermiteIII m n).natDegree = n` (unconditionally in `m`). -/
theorem natDegree_xHermiteIII {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) :
    (xHermiteIII m n).natDegree = n := by
  rcases hn with rfl | hn
  · simp
  · exact (xHermiteIII_leadingCoeff_degree hn).1

/-- Sharpness witness for `Even m` in `monic_xHermiteIII`: when `m = 1` is odd,
`xHermiteIII 1 2` has leading coefficient `-1` and is therefore not monic. -/
theorem xHermiteIII_odd_not_monic :
    (xHermiteIII 1 2).leadingCoeff = -1 ∧ ¬ (xHermiteIII 1 2).Monic := by
  have hlc : (xHermiteIII 1 2).leadingCoeff = -1 := by
    simpa using (xHermiteIII_leadingCoeff_degree (m := 1) (n := 2) (by omega)).2
  refine ⟨hlc, fun hmon ↦ ?_⟩
  rw [Monic, hlc] at hmon
  norm_num at hmon

/-- Real polynomial model of the even-codimension type-III $X_{2k}$-Hermite polynomial
`xHermiteIIIReal k n : ℝ[X]` matching `xHermiteIII (2 * k) n` via the quadratic Hermite--Laguerre
transformations (`\widehat{H}_{2k}(iX) = (-1)^k \widehat{L}_k^{(-1/2)}(-X^2)` and
`\widehat{H}_{2k-1}(iX) = i (-1)^{k-1} X \widehat{L}_{k-1}^{(1/2)}(-X^2)`). -/
noncomputable def xHermiteIIIReal (k n : ℕ) : ℝ[X] :=
  if n = 0 then 1
  else if 2 * k + 1 ≤ n then
    C ((-1 : ℝ) ^ k) *
      ((monicLaguerre ℝ (-(1 / 2 : ℝ)) k).comp (-X ^ 2) * monicHermite ℝ (n - 2 * k) -
        C (k : ℝ) * X *
          (if 1 ≤ k then (monicLaguerre ℝ (1 / 2 : ℝ) (k - 1)).comp (-X ^ 2) else 0) *
          monicHermite ℝ (n - 2 * k - 1))
  else 0

/-- Definitional expansion of `xHermiteIIIReal`. -/
theorem xHermiteIIIReal_def (k n : ℕ) :
    xHermiteIIIReal k n =
      if n = 0 then 1
      else if 2 * k + 1 ≤ n then
        C ((-1 : ℝ) ^ k) *
          ((monicLaguerre ℝ (-(1 / 2 : ℝ)) k).comp (-X ^ 2) * monicHermite ℝ (n - 2 * k) -
            C (k : ℝ) * X *
              (if 1 ≤ k then (monicLaguerre ℝ (1 / 2 : ℝ) (k - 1)).comp (-X ^ 2) else 0) *
              monicHermite ℝ (n - 2 * k - 1))
      else 0 :=
  rfl

/-- At degree `0`, `xHermiteIIIReal k 0 = 1`. -/
@[simp, grind =]
theorem xHermiteIIIReal_zero (k : ℕ) : xHermiteIIIReal k 0 = 1 := by
  simp [xHermiteIIIReal_def]

/-- Embedding `xHermiteIIIReal k n` into `ℂ[X]` agrees with `xHermiteIII (2 * k) n`. -/
theorem xHermiteIIIReal_map (k n : ℕ) :
    (xHermiteIIIReal k n).map (algebraMap ℝ ℂ) = xHermiteIII (2 * k) n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn : 2 * k + 1 ≤ n
  · rw [xHermiteIIIReal_def, ite_eq_right hn0, ite_eq_left hn, xHermiteIII_of_ge hn]
    have hI2 : (C Complex.I * X : ℂ[X]) ^ 2 = -X ^ 2 := by
      have hII : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      linear_combination X ^ 2 * hII
    have heven : (monicHermite ℂ (2 * k)).comp (C Complex.I * X) =
        ((monicLaguerre ℝ (-(1 / 2 : ℝ)) k).comp (-X ^ 2)).map (algebraMap ℝ ℂ) := by
      have hq := congrArg (·.comp (C Complex.I * X))
        (monicHermite_two_mul_eq_monicLaguerre_comp_sq ℂ k)
      rw [comp_assoc, pow_comp, X_comp, hI2] at hq
      rw [hq, Polynomial.map_comp, map_monicLaguerre, Polynomial.map_neg, Polynomial.map_pow,
        Polynomial.map_X]
      congr 1; simp
    have hIpow : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
      rw [pow_mul, Complex.I_sq]
    have hmap_H1 : (monicHermite ℝ (n - 2 * k)).map (algebraMap ℝ ℂ) =
        monicHermite ℂ (n - 2 * k) := map_monicHermite (algebraMap ℝ ℂ) (n - 2 * k)
    have hmap_H2 : (monicHermite ℝ (n - 2 * k - 1)).map (algebraMap ℝ ℂ) =
        monicHermite ℂ (n - 2 * k - 1) := map_monicHermite (algebraMap ℝ ℂ) (n - 2 * k - 1)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero, pow_zero,
        mul_zero, zero_div]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
      simp only [map_one, add_zero]
      rw [mul_zero] at heven hmap_H1
      rw [heven, hmap_H1]
    · have hk1 : 1 ≤ k := hk
      have h2k : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      have hodd : C (Complex.I * (((2 * k : ℕ) : ℂ) / 2)) *
          (monicHermite ℂ (2 * k - 1)).comp (C Complex.I * X) =
          -C ((k : ℂ)) * X *
            (((monicLaguerre ℝ (1 / 2 : ℝ) (k - 1)).comp (-X ^ 2)).map (algebraMap ℝ ℂ)) := by
        have hq := congrArg (·.comp (C Complex.I * X))
          (monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq ℂ (k - 1))
        rw [← h2k, mul_comp, X_comp, comp_assoc, pow_comp, X_comp, hI2] at hq
        rw [hq, Polynomial.map_comp, map_monicLaguerre, Polynomial.map_neg, Polynomial.map_pow,
          Polynomial.map_X]
        have hc : C (Complex.I * (((2 * k : ℕ) : ℂ) / 2)) * (C Complex.I * X) =
            -C (k : ℂ) * X := by
          have hII : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by
            rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
          have h2 : C (((2 * k : ℕ) : ℂ) / 2) = C (k : ℂ) := by
            congr 1; push_cast; ring
          rw [map_mul, ← h2]
          linear_combination C (((2 * k : ℕ) : ℂ) / 2) * X * hII
        have hm12 : (algebraMap ℝ ℂ) (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
        rw [hm12]
        linear_combination ((monicLaguerre ℂ (1 / 2 : ℂ) (k - 1)).comp (-X ^ 2)) * hc
      rw [ite_eq_left hk1]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        heven, hmap_H1, hmap_H2]
      have hk_eq : (algebraMap ℝ ℂ) (k : ℝ) = (k : ℂ) := by simp
      have hsign : (algebraMap ℝ ℂ) ((-1 : ℝ) ^ k) = Complex.I ^ (2 * k) := by
        rw [hIpow, map_pow, map_neg, map_one]
      rw [hk_eq, hsign]
      linear_combination -C (Complex.I ^ (2 * k)) * monicHermite ℂ (n - 2 * k - 1) * hodd
  · rw [xHermiteIIIReal_def, ite_eq_right hn0, ite_eq_right hn, xHermiteIII_def,
      ite_eq_right hn0, ite_eq_right hn, Polynomial.map_zero]

/-- For every `n = 0 ∨ 2 * k + 1 ≤ n`, `xHermiteIIIReal k n` is monic. -/
theorem monic_xHermiteIIIReal {k n : ℕ} (hn : n = 0 ∨ 2 * k + 1 ≤ n) :
    (xHermiteIIIReal k n).Monic := by
  have hmonC : ((xHermiteIIIReal k n).map (algebraMap ℝ ℂ)).Monic := by
    rw [xHermiteIIIReal_map]
    exact monic_xHermiteIII (even_two_mul k) hn
  rwa [Monic, leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,
    ← map_one (algebraMap ℝ ℂ), (algebraMap ℝ ℂ).injective.eq_iff] at hmonC

/-- For every `n = 0 ∨ 2 * k + 1 ≤ n`, `(xHermiteIIIReal k n).natDegree = n`. -/
theorem natDegree_xHermiteIIIReal {k n : ℕ} (hn : n = 0 ∨ 2 * k + 1 ≤ n) :
    (xHermiteIIIReal k n).natDegree = n := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, xHermiteIIIReal_map]
  exact natDegree_xHermiteIII hn

/-- Miki--Tsujimoto differential-operator representation of `xHermiteIII m n` for `m + 1 ≤ n`:
`\hat{H}_n^{(\mathrm{III},m)} = -(1/2) \mathrm{i}^m (H_m(\mathrm{i} X)(\partial_X - 2X)H_{n-m-1}`
`- (\partial_X H_m(\mathrm{i} X)) H_{n-m-1})`. -/
theorem xHermiteIII_miki_operator {m n : ℕ} (hn : m + 1 ≤ n) :
    xHermiteIII m n =
      -C (Complex.I ^ m / 2) *
        ((monicHermite ℂ m).comp (C Complex.I * X) *
            (derivative (monicHermite ℂ (n - m - 1)) - 2 * X * monicHermite ℂ (n - m - 1)) -
          derivative ((monicHermite ℂ m).comp (C Complex.I * X)) *
            monicHermite ℂ (n - m - 1)) := by
  rw [xHermiteIII_of_ge hn, derivative_sub_two_X_mul_monicHermite,
    show n - m - 1 + 1 = n - m by omega, derivative_comp, derivative_monicHermite,
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one, mul_comp, C_comp]
  have hhalf : (-C (Complex.I ^ m / 2) : ℂ[X]) * (-2) = C (Complex.I ^ m) := by
    rw [← C_ofNat, neg_mul_neg, ← map_mul]
    congr 1; ring
  have hsec : (-C (Complex.I ^ m / 2) : ℂ[X]) * (-(C Complex.I * C (m : ℂ))) =
      C (Complex.I ^ m) * C (Complex.I * ((m : ℂ) / 2)) := by
    rw [neg_mul_neg, ← map_mul, ← map_mul, ← map_mul]
    congr 1; ring
  have hlhs : -C (Complex.I ^ m / 2) *
      ((monicHermite ℂ m).comp (C Complex.I * X) * (-2 * monicHermite ℂ (n - m)) -
        C Complex.I * (C (m : ℂ) * (monicHermite ℂ (m - 1)).comp (C Complex.I * X)) *
          monicHermite ℂ (n - m - 1)) =
      (-C (Complex.I ^ m / 2) * (-2)) *
        ((monicHermite ℂ m).comp (C Complex.I * X) * monicHermite ℂ (n - m)) +
      (-C (Complex.I ^ m / 2) * -(C Complex.I * C (m : ℂ))) *
        ((monicHermite ℂ (m - 1)).comp (C Complex.I * X) * monicHermite ℂ (n - m - 1)) := by
    ring
  rw [hlhs, hhalf, hsec]
  ring

/-- Marquette--Quesne type-III $X_m$-Hermite polynomial `y_n^{(m)}` defined directly in terms of
classical physicists' Hermite polynomials `physicistsHermite`. -/
noncomputable def marquetteHermite (m n : ℕ) : ℂ[X] :=
  if n = 0 then 1
  else if m + 1 ≤ n then
    C (Complex.I ^ m) *
      (((physicistsHermite m).map (Int.castRingHom ℂ)).comp (C Complex.I * X) *
          (derivative ((physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ)) -
            2 * X * (physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ)) -
        derivative (((physicistsHermite m).map (Int.castRingHom ℂ)).comp (C Complex.I * X)) *
          (physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ))
  else 0

/-- Definitional expansion of `marquetteHermite`. -/
theorem marquetteHermite_def (m n : ℕ) :
    marquetteHermite m n =
      if n = 0 then 1
      else if m + 1 ≤ n then
        C (Complex.I ^ m) *
          (((physicistsHermite m).map (Int.castRingHom ℂ)).comp (C Complex.I * X) *
              (derivative ((physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ)) -
                2 * X * (physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ)) -
            derivative (((physicistsHermite m).map (Int.castRingHom ℂ)).comp (C Complex.I * X)) *
              (physicistsHermite (n - m - 1)).map (Int.castRingHom ℂ))
      else 0 :=
  rfl

/-- At `n = 0`, `marquetteHermite m 0 = xHermiteIII m 0`. -/
@[simp, grind =]
theorem marquetteHermite_zero (m : ℕ) : marquetteHermite m 0 = 1 := by
  simp [marquetteHermite_def]

/-- Degree-zero conversion between `marquetteHermite` and `xHermiteIII`. -/
theorem marquetteHermite_zero_eq (m : ℕ) : marquetteHermite m 0 = xHermiteIII m 0 := by
  simp

/-- Normalization conversion between `marquetteHermite` and `xHermiteIII`: for `m + 1 ≤ n`,
`marquetteHermite m n = -C ((2 : ℂ) ^ n) * xHermiteIII m n`. -/
theorem marquetteHermite_eq_xHermiteIII {m n : ℕ} (hn : m + 1 ≤ n) :
    marquetteHermite m n = -C ((2 : ℂ) ^ n) * xHermiteIII m n := by
  have hn0 : n ≠ 0 := by omega
  rw [marquetteHermite_def, ite_eq_right hn0, ite_eq_left hn, xHermiteIII_miki_operator hn,
    physicistsHermite_map_eq_two_pow_mul_monicHermite ℂ m,
    physicistsHermite_map_eq_two_pow_mul_monicHermite ℂ (n - m - 1),
    mul_comp, C_comp, derivative_C_mul, derivative_C_mul]
  have h1 : -C ((2 : ℂ) ^ n) * -C (Complex.I ^ m / 2) =
      C (Complex.I ^ m) * (C ((2 : ℂ) ^ m) * C ((2 : ℂ) ^ (n - m - 1))) := by
    rw [neg_mul_neg, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hpow : (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m - 1) = (2 : ℂ) ^ (n - 1) := by
      rw [← pow_add, show m + (n - m - 1) = n - 1 by omega]
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hpow]; nth_rw 1 [hn_eq]; rw [pow_succ]; field_simp
  have hsplit : (C ((2 : ℂ) ^ m) * (monicHermite ℂ m).comp (C Complex.I * X) *
      (C ((2 : ℂ) ^ (n - m - 1)) * derivative (monicHermite ℂ (n - m - 1)) -
        2 * X * (C ((2 : ℂ) ^ (n - m - 1)) * monicHermite ℂ (n - m - 1))) -
      C ((2 : ℂ) ^ m) * derivative ((monicHermite ℂ m).comp (C Complex.I * X)) *
        (C ((2 : ℂ) ^ (n - m - 1)) * monicHermite ℂ (n - m - 1))) =
      (C ((2 : ℂ) ^ m) * C ((2 : ℂ) ^ (n - m - 1))) *
        ((monicHermite ℂ m).comp (C Complex.I * X) *
            (derivative (monicHermite ℂ (n - m - 1)) - 2 * X * monicHermite ℂ (n - m - 1)) -
          derivative ((monicHermite ℂ m).comp (C Complex.I * X)) *
            monicHermite ℂ (n - m - 1)) := by
    ring
  rw [hsplit]
  let D : ℂ[X] := (monicHermite ℂ m).comp (C Complex.I * X) *
      (derivative (monicHermite ℂ (n - m - 1)) - 2 * X * monicHermite ℂ (n - m - 1)) -
    derivative ((monicHermite ℂ m).comp (C Complex.I * X)) * monicHermite ℂ (n - m - 1)
  change C (Complex.I ^ m) * (C ((2 : ℂ) ^ m) * C ((2 : ℂ) ^ (n - m - 1)) * D) =
    -C ((2 : ℂ) ^ n) * (-C (Complex.I ^ m / 2) * D)
  rw [← mul_assoc (C (Complex.I ^ m)), ← mul_assoc (-C ((2 : ℂ) ^ n)), h1]

end XHermite

end Papers.arxiv_2310_16674
