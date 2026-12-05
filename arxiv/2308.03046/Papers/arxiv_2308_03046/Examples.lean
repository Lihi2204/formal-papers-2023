module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjeev Kumar, Jitender Singh, "On a factorization result of Stefanescu--II", arXiv:2308.03046
(v1), https://arxiv.org/abs/2308.03046v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2308.03046/README.md. -/

public import Papers.arxiv_2308_03046.MainTheorems
public import Papers.arxiv_2308_03046.ZLocalDVR

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Worked Examples

Formalization of the two worked examples from Section 1 of
S. Kumar and J. Singh, *On a factorization result of \c{S}tef\u{a}nescu--II* (`arXiv:2308.03046v1`,
lines 126–152).

## Main declarations

- `Examples.exampleOnePoly`: the polynomial
  $X = a_0 + p^{n-4} a_1 x + p^{n(n-3)-1}(a_2 x^2 + a_n x^n) \in \mathbb{Z}[x]$ ($p$ prime,
  $n \ge 5$, $a_0, a_1, a_2, a_n \in \{1, \dots, p - 1\}$).
- `Examples.exampleOne_thmOne_hypotheses`, `Examples.exampleOne_thmOne`: verification of the
  secant slopes $m_2 = 0$, $m_1 = n - 3$, $m_0 = n - 3 - 1/n$, $e(X) = m_1$ ($s = 1$),
  $d = u = n - 1$, $(n - s)/d = 1$, and application of Theorem 1 over $\mathbb{Z}_{(p)}$.
- `Examples.exampleOne_irreducible_or_factor_natDegree_eq`,
  `Examples.exampleOne_int_conclusion`: full verification of Example 1's stated conclusion (either
  irreducible or having a factor of degree $n - 1$ over $\mathbb{Z}_{(p)}[x]$, and the
  corresponding $\mathbb{Z}[x]$ statement) via complex root counts (`TauCeti.rouche_add`), complex
  conjugate pairing, and $p$-adic leading-coefficient valuation bounds.
- `Examples.exampleTwoPoly`: the monic polynomial
  $Y_d = p^{d+1} + p^{d-1} x^{d+1} + x^{d(d+1)} \in \mathbb{Z}[x]$ ($p$ prime, $d \ge 2$).
- `Examples.exampleTwo_thmTwo_hypotheses`, `Examples.exampleTwo_zLocal`, `Examples.exampleTwo`:
  verification of $m_{d+1} = -1/(d+1)$, $m_0 = -1/d$, $e(Y_d) = m_{d+1}$ ($s = d + 1$),
  $u = (d-1)(d+1) \ge 2$, $\gcd = d - 1 \mid u$, application of Theorem 2 over
  $\mathbb{Z}_{(p)}[x]$, and lifting via Gauss's lemma to $\mathbb{Z}[x]$.

## Source correspondence

- `Article-II-SKJS-2023v1.tex`, Section 1, Example 1 (lines 126–140):
  `Examples.exampleOnePoly`, `Examples.exampleOne_thmOne_hypotheses`, `Examples.exampleOne_thmOne`,
  `Examples.exampleOne_irreducible_or_factor_natDegree_eq`, `Examples.exampleOne_int_conclusion`.
- `Article-II-SKJS-2023v1.tex`, Section 1, Example 2 (lines 141–152):
  `Examples.exampleTwoPoly`, `Examples.exampleTwo_thmTwo_hypotheses`,
  `Examples.exampleTwo_zLocal`, `Examples.exampleTwo`.
-/

public section

open Complex Metric Polynomial

namespace Papers.arxiv_2308_03046

open Polynomial ZLocalDVR

namespace Examples

section ExampleOneDefs

/-- The integer polynomial
$a_0 + p^{n-4} a_1 x + p^{n(n-3)-1}(a_2 x^2 + a_n x^n) \in \mathbb{Z}[x]$. -/
noncomputable def exampleOnePoly (p n : ℕ) (a₀ a₁ a₂ aₙ : ℤ) : ℤ[X] :=
  C a₀ + C ((p : ℤ) ^ (n - 4) * a₁) * X +
    C ((p : ℤ) ^ (n * (n - 3) - 1)) * (C a₂ * X ^ 2 + C aₙ * X ^ n)

/-- Definitional unfolding of `Examples.exampleOnePoly`. -/
theorem exampleOnePoly_def (p n : ℕ) (a₀ a₁ a₂ aₙ : ℤ) :
    exampleOnePoly p n a₀ a₁ a₂ aₙ =
      C a₀ + C ((p : ℤ) ^ (n - 4) * a₁) * X +
        C ((p : ℤ) ^ (n * (n - 3) - 1)) * (C a₂ * X ^ 2 + C aₙ * X ^ n) := (rfl)

private lemma exampleOnePoly_expand (p n : ℕ) (a₀ a₁ a₂ aₙ : ℤ) :
    exampleOnePoly p n a₀ a₁ a₂ aₙ =
      C a₀ + C ((p : ℤ) ^ (n - 4) * a₁) * X +
        C ((p : ℤ) ^ (n * (n - 3) - 1) * a₂) * X ^ 2 +
        C ((p : ℤ) ^ (n * (n - 3) - 1) * aₙ) * X ^ n := by
  rw [exampleOnePoly_def]
  simp only [mul_add, ← mul_assoc, ← map_mul]
  ring

/-- Constant coefficient of `exampleOnePoly` when `5 ≤ n`. -/
theorem exampleOnePoly_coeff_zero {p n : ℕ} (hn : 5 ≤ n) (a₀ a₁ a₂ aₙ : ℤ) :
    (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 0 = a₀ := by
  rw [exampleOnePoly_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [show (0 : ℕ) ≠ n by omega]

/-- Degree-1 coefficient of `exampleOnePoly` when `5 ≤ n`. -/
theorem exampleOnePoly_coeff_one {p n : ℕ} (hn : 5 ≤ n) (a₀ a₁ a₂ aₙ : ℤ) :
    (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 1 = (p : ℤ) ^ (n - 4) * a₁ := by
  rw [exampleOnePoly_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [show (1 : ℕ) ≠ n by omega]

/-- Degree-2 coefficient of `exampleOnePoly` when `5 ≤ n`. -/
theorem exampleOnePoly_coeff_two {p n : ℕ} (hn : 5 ≤ n) (a₀ a₁ a₂ aₙ : ℤ) :
    (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 2 = (p : ℤ) ^ (n * (n - 3) - 1) * a₂ := by
  rw [exampleOnePoly_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [show (2 : ℕ) ≠ n by omega]

/-- Degree-`n` coefficient of `exampleOnePoly` when `5 ≤ n`. -/
theorem exampleOnePoly_coeff_n {p n : ℕ} (hn : 5 ≤ n) (a₀ a₁ a₂ aₙ : ℤ) :
    (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff n = (p : ℤ) ^ (n * (n - 3) - 1) * aₙ := by
  rw [exampleOnePoly_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [show n ≠ 0 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 2 by omega]

/-- All coefficients of `exampleOnePoly` away from `{0, 1, 2, n}` vanish. -/
theorem exampleOnePoly_coeff_of_not_mem {p n i : ℕ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hi2 : i ≠ 2)
    (hin : i ≠ n) (a₀ a₁ a₂ aₙ : ℤ) :
    (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff i = 0 := by
  rw [exampleOnePoly_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [hi0, hi1.symm, hi2, hin]

/-- Degree of `exampleOnePoly` when `p ≠ 0`, `5 ≤ n`, and `aₙ ≠ 0`. -/
theorem exampleOnePoly_natDegree {p n : ℕ} (hp : p ≠ 0) (hn : 5 ≤ n) {a₀ a₁ a₂ aₙ : ℤ}
    (haₙ : aₙ ≠ 0) : (exampleOnePoly p n a₀ a₁ a₂ aₙ).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [exampleOnePoly_expand]
    compute_degree!; omega
  · rw [exampleOnePoly_coeff_n hn]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp)) haₙ

end ExampleOneDefs

section ExampleOneNewton

/-- Verification of the primitivity, degree, secant slope, Newton index, slope-GCD, and slope-gap
identities for `exampleOnePoly` over $\mathbb{Z}_{(p)}$ when $p$ is prime, $n \ge 5$, and
$a_0, a_1, a_2, a_n \in \{1, \dots, p - 1\}$. -/
theorem exampleOne_thmOne_hypotheses {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) {a₀ a₁ a₂ aₙ : ℤ}
    (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p) (ha₂ : 1 ≤ a₂ ∧ a₂ < p)
    (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    let f := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (algebraMap ℤ (ZLocal p))
    let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
    f.IsPrimitive ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 ∧
      Polynomial.newtonSlopeAt f v 2 = (0 : ℚ) ∧
      Polynomial.newtonSlopeAt f v 1 = ((n - 3 : ℕ) : ℚ) ∧
      Polynomial.newtonSlopeAt f v 0 = (((n - 3 : ℕ) : ℚ) - 1 / (n : ℚ)) ∧
      (∀ i < f.natDegree, i ≠ 1 →
        Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v 1) ∧
      Polynomial.newtonIndex f v = Polynomial.newtonSlopeAt f v 1 ∧
      Polynomial.newtonSlopeGap f v 1 = ((n - 1 : ℕ) : ℚ) ∧
      Polynomial.slopeGcd f v 1 = n - 1 ∧
      (f.natDegree - 1) / Polynomial.slopeGcd f v 1 = 1 := by
  have hp : Nat.Prime p := Fact.out
  let f₀ := exampleOnePoly p n a₀ a₁ a₂ aₙ
  let f := f₀.map (algebraMap ℤ (ZLocal p))
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
  have hinj : Function.Injective (algebraMap ℤ (ZLocal p)) :=
    IsLocalization.injective (ZLocal p) (intPrimeIdeal p).primeCompl_le_nonZeroDivisors
  have hf_deg0 : f₀.natDegree = n := exampleOnePoly_natDegree hp.ne_zero hn (by omega)
  have hf_deg : f.natDegree = n := (natDegree_map_eq_of_injective hinj f₀).trans hf_deg0
  have hp_ndvd0 : ¬ (p : ℤ) ∣ a₀ := fun h ↦ by have := Int.le_of_dvd (by omega) h; omega
  have hp_ndvd1 : ¬ (p : ℤ) ∣ a₁ := fun h ↦ by have := Int.le_of_dvd (by omega) h; omega
  have hp_ndvd2 : ¬ (p : ℤ) ∣ a₂ := fun h ↦ by have := Int.le_of_dvd (by omega) h; omega
  have hp_ndvdn : ¬ (p : ℤ) ∣ aₙ := fun h ↦ by have := Int.le_of_dvd (by omega) h; omega
  have hf_prim : f.IsPrimitive :=
    isPrimitive_map_zLocal_of_not_dvd_coeff p (i := 0) (by rwa [exampleOnePoly_coeff_zero hn])
  have hc0 : f.coeff 0 = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ 0 * a₀) := by
    rw [coeff_map, exampleOnePoly_coeff_zero hn, pow_zero, one_mul]
  have hc1 : f.coeff 1 = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (n - 4) * a₁) := by
    rw [coeff_map, exampleOnePoly_coeff_one hn]
  have hc2 : f.coeff 2 = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (n * (n - 3) - 1) * a₂) := by
    rw [coeff_map, exampleOnePoly_coeff_two hn]
  have hcn : f.coeff n = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (n * (n - 3) - 1) * aₙ) := by
    rw [coeff_map, exampleOnePoly_coeff_n hn]
  have hlead : f.leadingCoeff = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (n * (n - 3) - 1) * aₙ) := by
    rw [leadingCoeff, hf_deg, hcn]
  have hf0_ne : f.coeff 0 ≠ 0 := by
    rw [hc0, pow_zero, one_mul]
    exact (map_ne_zero_iff _ hinj).mpr (by omega)
  have hv0 : v (f.coeff 0) = (0 : ℤ) :=
    hc0 ▸ dvrIntAddVal_algebraMap_pow_mul p 0 hp_ndvd0
  have hv1 : v (f.coeff 1) = ((n - 4 : ℕ) : ℤ) :=
    hc1 ▸ dvrIntAddVal_algebraMap_pow_mul p (n - 4) hp_ndvd1
  have hv2 : v (f.coeff 2) = ((n * (n - 3) - 1 : ℕ) : ℤ) :=
    hc2 ▸ dvrIntAddVal_algebraMap_pow_mul p (n * (n - 3) - 1) hp_ndvd2
  have hvn : v f.leadingCoeff = ((n * (n - 3) - 1 : ℕ) : ℤ) :=
    hlead ▸ dvrIntAddVal_algebraMap_pow_mul p (n * (n - 3) - 1) hp_ndvdn
  have hm_ge : 1 ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
  have hm_diff : (((n * (n - 3) - 1 : ℕ) : ℤ) - ((n - 4 : ℕ) : ℤ)) =
      ((n - 1 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) := by
    have hsub1 : ((n * (n - 3) - 1 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) - 1 := by
      rw [Nat.cast_sub hm_ge, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
    have hsub2 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsub1, hsub2, hn1, hn3]
    ring
  have hm2 : Polynomial.newtonSlopeAt f v 2 = (0 : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by omega) hvn hv2, hf_deg, sub_self]
    simp
  have hm1 : Polynomial.newtonSlopeAt f v 1 = ((n - 3 : ℕ) : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by omega) hvn hv1, hf_deg, hm_diff, WithBot.coe_eq_coe]
    have hne : (((n - 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  have hm0 : Polynomial.newtonSlopeAt f v 0 = (((n - 3 : ℕ) : ℚ) - 1 / (n : ℚ)) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by omega) hvn hv0, hf_deg, WithBot.coe_eq_coe]
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub1 : (((n * (n - 3) - 1 : ℕ) : ℤ) : ℚ) = (n : ℚ) * ((n - 3 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub hm_ge, Nat.cast_mul]
      push_cast
      ring
    rw [Nat.sub_zero, sub_zero, hsub1]
    field_simp
  have hmax : ∀ i < f.natDegree, i ≠ 1 →
      Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v 1 := by
    intro i hi hne
    rw [hf_deg] at hi
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hm0, hm1, WithBot.coe_lt_coe]
      have hpos : (0 : ℚ) < 1 / (n : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
      linarith
    rcases eq_or_ne i 2 with rfl | hi2
    · rw [hm2, hm1, WithBot.coe_lt_coe]
      have h3 : (0 : ℚ) < ((n - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      exact h3
    · have hci : f.coeff i = 0 := by
        rw [coeff_map, exampleOnePoly_coeff_of_not_mem hi0 hne hi2 hi.ne, map_zero]
      rw [Polynomial.newtonSlopeAt_of_coeff_eq_zero f v hci, hm1]
      exact WithBot.bot_lt_coe _
  have hidx : Polynomial.newtonIndex f v = Polynomial.newtonSlopeAt f v 1 :=
    Polynomial.newtonIndex_eq_of_strict_max (hf_deg ▸ by omega) hmax
  have hgap : Polynomial.newtonSlopeGap f v 1 = ((n - 1 : ℕ) : ℚ) := by
    rw [Polynomial.newtonSlopeGap_def, hm1, hm0, hf_deg, WithBot.coe_eq_coe]
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have hgcd : Polynomial.slopeGcd f v 1 = n - 1 := by
    rw [Polynomial.slopeGcd_eq_of_eq_coe hv1 hvn, hf_deg]
    have hsub : ((n - 4 : ℕ) : ℤ) - ((n * (n - 3) - 1 : ℕ) : ℤ) =
        -(((n - 1 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ)) := by linarith [hm_diff]
    have hn1 : ((n : ℤ) - (1 : ℕ)) = ((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub, hn1, Int.gcd_def, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast]
    exact Nat.gcd_eq_right (dvd_mul_right (n - 1) (n - 3))
  have hdiv : (f.natDegree - 1) / Polynomial.slopeGcd f v 1 = 1 := by
    rw [hf_deg, hgcd, Nat.div_self (by omega)]
  exact ⟨hf_prim, hf_deg, hf0_ne, hm2, hm1, hm0, hmax, hidx, hgap, hgcd, hdiv⟩

/-- Direct application of `Polynomial.theoremOne` to `exampleOnePoly` over $\mathbb{Z}_{(p)}$
(where $(n - s)/d = 1$). -/
theorem exampleOne_thmOne {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) {a₀ a₁ a₂ aₙ : ℤ}
    (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p) (ha₂ : 1 ≤ a₂ ∧ a₂ < p)
    (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    let f := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (algebraMap ℤ (ZLocal p))
    Irreducible f ∨ ∃ f₁ f₂ : (ZLocal p)[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      1 ∣ f₁.natDegree := by
  obtain ⟨_, hdeg, hf0, _, _, _, hmax, _, hgap, hgcd, hdiv⟩ :=
    exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ
  rcases Polynomial.theoremOne hf0 (by omega) (by omega) hmax (by simp [hgap, hgcd]) with
      hirr | ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg1⟩
  · exact .inl hirr
  · refine .inr ⟨f₁, f₂, hmul, hnu1, hnu2, ?_⟩
    rcases hdeg1 with h0 | hd
    · rw [h0]; exact dvd_zero _
    · rwa [hdiv] at hd

end ExampleOneNewton

section ExampleOneStrong

private lemma analyticOrderNatAt_eval_eq_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w ↦ P.eval w) z = P.rootMultiplicity z := by
  let k := P.rootMultiplicity z
  let Q := P /ₘ (X - C z) ^ k
  have hQ_ne : Q.eval z ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero z hP
  have hsplit : (fun w ↦ P.eval w) = (fun w : ℂ ↦ w - z) ^ k * (fun w ↦ Q.eval w) := by
    funext w
    have h := congrArg (eval w) (pow_mul_divByMonic_rootMultiplicity_eq P z)
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    exact h.symm
  have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := by fun_prop
  have hlin_ord : analyticOrderAt (fun w : ℂ ↦ w - z) z = (1 : ℕ) := by
    rw [hlin_an.analyticOrderAt_eq_natCast]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun w ↦ by simp⟩
  have hpow_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - z) ^ k) z := hlin_an.pow k
  have hpow_fin : analyticOrderAt ((fun w : ℂ ↦ w - z) ^ k) z ≠ ⊤ := by
    rw [analyticOrderAt_pow hlin_an k, hlin_ord, Nat.cast_one, nsmul_one]
    exact ENat.natCast_ne_top _
  have hQ_an : AnalyticAt ℂ (fun w ↦ Q.eval w) z :=
    AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
  have hQ_ord : analyticOrderAt (fun w ↦ Q.eval w) z = 0 :=
    hQ_an.analyticOrderAt_eq_zero.mpr hQ_ne
  have hQ_fin : analyticOrderAt (fun w ↦ Q.eval w) z ≠ ⊤ := by
    rw [hQ_ord]; exact ENat.zero_ne_top
  rw [hsplit, analyticOrderNatAt_mul hpow_an hQ_an hpow_fin hQ_fin,
    analyticOrderNatAt_pow hlin_an k, analyticOrderNatAt, hlin_ord, ENat.toNat_natCast,
    smul_eq_mul, mul_one, analyticOrderNatAt, hQ_ord, ENat.toNat_zero, add_zero]

private lemma finsum_ball_analyticOrderNatAt_eval (P : ℂ[X]) (hP : P ≠ 0) (R : ℝ) :
    ∃ in_lo out_lo : Multiset ℂ, P.roots = in_lo + out_lo ∧
      (∀ z ∈ in_lo, z ∈ ball (0 : ℂ) R) ∧ (∀ z ∈ out_lo, z ∉ ball (0 : ℂ) R) ∧
      in_lo.card = ∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z := by
  classical
  let in_lo := P.roots.filter (· ∈ ball (0 : ℂ) R)
  let out_lo := P.roots.filter (· ∉ ball (0 : ℂ) R)
  let S : Finset ℂ := in_lo.toFinset
  have hfinsum : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z) =
      ∑ z ∈ S, analyticOrderNatAt (fun w ↦ P.eval w) z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨hzb, hznz⟩ := hz
      rw [Function.mem_support, analyticOrderNatAt_eval_eq_rootMultiplicity P hP z,
        ← Polynomial.count_roots] at hznz
      exact (Multiset.mem_toFinset).mpr
        (Multiset.mem_filter.mpr ⟨Multiset.count_pos.mp (Nat.pos_of_ne_zero hznz), hzb⟩)
    · exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have hcard : in_lo.card =
      ∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z := by
    rw [hfinsum]
    calc in_lo.card
        = ∑ z ∈ S, in_lo.count z := (Multiset.toFinset_sum_count_eq in_lo).symm
      _ = ∑ z ∈ S, P.roots.count z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzb : z ∈ ball (0 : ℂ) R := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
          exact Multiset.count_filter_of_pos hzb
      _ = ∑ z ∈ S, analyticOrderNatAt (fun w ↦ P.eval w) z :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [analyticOrderNatAt_eval_eq_rootMultiplicity P hP z, ← Polynomial.count_roots]
  exact ⟨in_lo, out_lo, (Multiset.filter_add_not _ _).symm,
    fun z hz ↦ (Multiset.mem_filter.mp hz).2, fun z hz ↦ (Multiset.mem_filter.mp hz).2, hcard⟩

private lemma finsum_ball_analyticOrderNatAt_eval_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (R : ℝ) :
    (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ (P * Q).eval w) z) =
      (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ P.eval w) z) +
        (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ Q.eval w) z) := by
  classical
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  obtain ⟨in_PQ, out_PQ, h_PQ, h_in_PQ, h_out_PQ, hc_PQ⟩ :=
    finsum_ball_analyticOrderNatAt_eval (P * Q) hPQ R
  obtain ⟨in_P, out_P, h_P, h_in_P, h_out_P, hc_P⟩ :=
    finsum_ball_analyticOrderNatAt_eval P hP R
  obtain ⟨in_Q, out_Q, h_Q, h_in_Q, h_out_Q, hc_Q⟩ :=
    finsum_ball_analyticOrderNatAt_eval Q hQ R
  have hroots : (P * Q).roots = P.roots + Q.roots := roots_mul hPQ
  have hfilter : ((P * Q).roots.filter (· ∈ ball (0 : ℂ) R)) =
      (P.roots.filter (· ∈ ball (0 : ℂ) R)) + (Q.roots.filter (· ∈ ball (0 : ℂ) R)) := by
    rw [hroots, Multiset.filter_add]
  have h1 : in_PQ = (P * Q).roots.filter (· ∈ ball (0 : ℂ) R) := by
    rw [h_PQ, Multiset.filter_add,
      Multiset.filter_eq_self.mpr h_in_PQ,
      Multiset.filter_eq_nil.mpr h_out_PQ, add_zero]
  have h2 : in_P = P.roots.filter (· ∈ ball (0 : ℂ) R) := by
    rw [h_P, Multiset.filter_add,
      Multiset.filter_eq_self.mpr h_in_P,
      Multiset.filter_eq_nil.mpr h_out_P, add_zero]
  have h3 : in_Q = Q.roots.filter (· ∈ ball (0 : ℂ) R) := by
    rw [h_Q, Multiset.filter_add,
      Multiset.filter_eq_self.mpr h_in_Q,
      Multiset.filter_eq_nil.mpr h_out_Q, add_zero]
  rw [← hc_PQ, ← hc_P, ← hc_Q, h1, h2, h3, hfilter, Multiset.card_add]

private noncomputable def exampleOneLoRadius (p n : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) ^ (2 - ((n * (n - 3) : ℕ) : ℤ)))

private lemma exampleOne_inner_term_bounds {p n : ℕ} (hp : p.Prime) (hn : 5 ≤ n) {a₁ aₙ : ℤ}
    (ha₁ : 1 ≤ a₁ ∧ a₁ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    let R := exampleOneLoRadius p n
    0 < R ∧ R ≤ 1 ∧
      (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R < 1 / 4 ∧
      (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * R ^ n < 1 / 4 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hm_ge_n : 10 ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
  have hm_ge_2n_n : 2 * n ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
  set m : ℕ := n * (n - 3)
  have hm_ge : 10 ≤ m := hm_ge_n
  have hm_ge_2n : 2 * n ≤ m := hm_ge_2n_n
  let R := exampleOneLoRadius p n
  have hR_sq : R ^ 2 = (p : ℝ) ^ (2 - (m : ℤ)) :=
    Real.sq_sqrt (zpow_nonneg hp_pos.le _)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (zpow_pos hp_pos _)
  have hR_le1 : R ≤ 1 := by
    dsimp [R, exampleOneLoRadius]
    rw [Real.sqrt_le_one]
    exact zpow_le_one_of_nonpos₀ hp_gt1.le (by omega)
  have hterm1 : (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R < 1 / 4 := by
    have hsq : ((p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hpow : ((p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R) ^ 2 =
          (a₁ : ℝ) ^ 2 * ((p : ℝ) ^ (2 * ((n - 4 : ℕ) : ℤ)) * (p : ℝ) ^ (2 - (m : ℤ))) := by
        calc ((p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R) ^ 2
            = (a₁ : ℝ) ^ 2 * (((p : ℝ) ^ (n - 4)) ^ 2 * R ^ 2) := by ring
          _ = (a₁ : ℝ) ^ 2 * ((p : ℝ) ^ (2 * ((n - 4 : ℕ) : ℤ)) *
                (p : ℝ) ^ (2 - (m : ℤ))) := by
              rw [hR_sq, ← pow_mul, mul_comm (n - 4) 2, ← zpow_natCast, Nat.cast_mul]
              push_cast
              rfl
      have hexp : 2 * ((n - 4 : ℕ) : ℤ) + (2 - (m : ℤ)) ≤ -6 := by omega
      have ha1_sq : (a₁ : ℝ) ^ 2 < (p : ℝ) ^ (2 : ℤ) := by
        have h1 : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₁)
        have h2 : (a₁ : ℝ) < (p : ℝ) := by exact_mod_cast ha₁.2
        simpa [zpow_two] using sq_lt_sq' (by linarith) h2
      have hcomb : (a₁ : ℝ) ^ 2 * (p : ℝ) ^ (2 * ((n - 4 : ℕ) : ℤ) + (2 - (m : ℤ))) ≤
          (a₁ : ℝ) ^ 2 * (p : ℝ) ^ (-6 : ℤ) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact zpow_le_zpow_right₀ hp_gt1.le hexp
      have hlt_p : (a₁ : ℝ) ^ 2 * (p : ℝ) ^ (-6 : ℤ) <
          (p : ℝ) ^ (2 : ℤ) * (p : ℝ) ^ (-6 : ℤ) :=
        mul_lt_mul_of_pos_right ha1_sq (zpow_pos hp_pos _)
      have hp_bound : (p : ℝ) ^ (-4 : ℤ) ≤ (1 / 16 : ℝ) := by
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hinv : ((p : ℝ) ^ (4 : ℕ))⁻¹ ≤ ((2 : ℝ) ^ (4 : ℕ))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2p 4)
        calc (p : ℝ) ^ (-4 : ℤ) = ((p : ℝ) ^ (4 : ℕ))⁻¹ := by
              rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
          _ ≤ ((2 : ℝ) ^ (4 : ℕ))⁻¹ := hinv
          _ = 1 / 16 := by norm_num
      rw [hpow, ← zpow_add₀ hp_pos.ne']
      calc (a₁ : ℝ) ^ 2 * (p : ℝ) ^ (2 * ((n - 4 : ℕ) : ℤ) + (2 - (m : ℤ)))
          ≤ (a₁ : ℝ) ^ 2 * (p : ℝ) ^ (-6 : ℤ) := hcomb
        _ < (p : ℝ) ^ (2 : ℤ) * (p : ℝ) ^ (-6 : ℤ) := hlt_p
        _ = (p : ℝ) ^ (-4 : ℤ) := by rw [← zpow_add₀ hp_pos.ne']; norm_num
        _ ≤ 1 / 16 := hp_bound
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hterm2 : (p : ℝ) ^ (m - 1) * (aₙ : ℝ) * R ^ n < 1 / 4 := by
    have hRn_le : R ^ n ≤ R ^ 4 := pow_le_pow_of_le_one hR_pos.le hR_le1 (by omega)
    have hR4 : R ^ 4 = (p : ℝ) ^ (4 - 2 * (m : ℤ)) := by
      calc R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ = ((p : ℝ) ^ (2 - (m : ℤ))) ^ 2 := by rw [hR_sq]
        _ = ((p : ℝ) ^ (2 - (m : ℤ))) ^ ((2 : ℕ) : ℤ) := (zpow_natCast _ 2).symm
        _ = (p : ℝ) ^ ((2 - (m : ℤ)) * 2) := (zpow_mul _ _ _).symm
        _ = (p : ℝ) ^ (4 - 2 * (m : ℤ)) := by congr 1; ring
    have han_lt : (aₙ : ℝ) < (p : ℝ) := by exact_mod_cast haₙ.2
    have han_pos : (0 : ℝ) < (aₙ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < aₙ)
    have hpow_z : (p : ℝ) ^ (m - 1) = (p : ℝ) ^ ((m : ℤ) - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (by omega)]
      simp
    have hle1 : (p : ℝ) ^ (m - 1) * (aₙ : ℝ) * R ^ n ≤
        (p : ℝ) ^ ((m : ℤ) - 1) * (aₙ : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) := by
      rw [← hR4, ← hpow_z]
      exact mul_le_mul_of_nonneg_left hRn_le (by positivity)
    have hlt2 : (p : ℝ) ^ ((m : ℤ) - 1) * (aₙ : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) <
        (p : ℝ) ^ ((m : ℤ) - 1) * (p : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left han_lt (zpow_pos hp_pos _))
        (zpow_pos hp_pos _)
    have hsimpl : (p : ℝ) ^ ((m : ℤ) - 1) * (p : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) =
        (p : ℝ) ^ (4 - (m : ℤ)) := by
      calc (p : ℝ) ^ ((m : ℤ) - 1) * (p : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ))
          = (p : ℝ) ^ ((m : ℤ) - 1) * (p : ℝ) ^ (1 : ℤ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) := by
            rw [zpow_one]
        _ = (p : ℝ) ^ (((m : ℤ) - 1) + 1 + (4 - 2 * (m : ℤ))) := by
            rw [← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne']
        _ = (p : ℝ) ^ (4 - (m : ℤ)) := by congr 1; ring
    have hexp_le : (4 - (m : ℤ)) ≤ -6 := by omega
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_bound : (p : ℝ) ^ (-6 : ℤ) < 1 / 4 := by
      have hinv : ((p : ℝ) ^ (6 : ℕ))⁻¹ ≤ ((2 : ℝ) ^ (6 : ℕ))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2p 6)
      calc (p : ℝ) ^ (-6 : ℤ) = ((p : ℝ) ^ (6 : ℕ))⁻¹ := by
            rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        _ ≤ ((2 : ℝ) ^ (6 : ℕ))⁻¹ := hinv
        _ < 1 / 4 := by norm_num
    calc (p : ℝ) ^ (m - 1) * (aₙ : ℝ) * R ^ n
        ≤ (p : ℝ) ^ ((m : ℤ) - 1) * (aₙ : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) := hle1
      _ < (p : ℝ) ^ ((m : ℤ) - 1) * (p : ℝ) * (p : ℝ) ^ (4 - 2 * (m : ℤ)) := hlt2
      _ = (p : ℝ) ^ (4 - (m : ℤ)) := hsimpl
      _ ≤ (p : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ hp_gt1.le hexp_le
      _ < 1 / 4 := hp_bound
  exact ⟨hR_pos, hR_le1, hterm1, hterm2⟩

private lemma exampleOne_inner_rouche_and_no_real {p n : ℕ} (hp : p.Prime) (hn : 5 ≤ n)
    {a₀ a₁ a₂ aₙ : ℤ} (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p)
    (ha₂ : 1 ≤ a₂ ∧ a₂ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    let R := exampleOneLoRadius p n
    let X_ℂ := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℂ)
    let X_ℝ := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℝ)
    0 < R ∧
      (∀ x : ℝ, |x| ≤ R → 0 < X_ℝ.eval x) ∧
      (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ X_ℂ.eval w) z) = 2 := by
  let R := exampleOneLoRadius p n
  let X₀ := exampleOnePoly p n a₀ a₁ a₂ aₙ
  let X_ℂ := X₀.map (Int.castRingHom ℂ)
  let X_ℝ := X₀.map (Int.castRingHom ℝ)
  obtain ⟨hR_pos, _, hterm1, hterm2⟩ := exampleOne_inner_term_bounds hp hn ha₁ haₙ
  have hpos_real : ∀ x : ℝ, |x| ≤ R → 0 < X_ℝ.eval x := by
    intro x hx
    have hX_eval : X_ℝ.eval x =
        (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * x +
          (p : ℝ) ^ (n * (n - 3) - 1) * ((a₂ : ℝ) * x ^ 2 + (aₙ : ℝ) * x ^ n) := by
      dsimp [X_ℝ, X₀, exampleOnePoly]
      simp
    have ha1_nn : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₁)
    have han_nn : (0 : ℝ) ≤ (aₙ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ aₙ)
    have hx1 : -(1 / 4 : ℝ) < (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * x := by
      have habs : |(p : ℝ) ^ (n - 4) * (a₁ : ℝ) * x| < 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (n - 4)),
          abs_of_nonneg ha1_nn]
        exact (mul_le_mul_of_nonneg_left hx (mul_nonneg (by positivity) ha1_nn)).trans_lt hterm1
      linarith [(abs_lt.mp habs).1]
    have hxn : -(1 / 4 : ℝ) < (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * x ^ n := by
      have habs : |(p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * x ^ n| < 1 / 4 := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (n * (n - 3) - 1)),
          abs_of_nonneg han_nn, abs_pow]
        have hpow : |x| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg x) hx n
        exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) han_nn)).trans_lt hterm2
      linarith [(abs_lt.mp habs).1]
    have ha0_ge : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀.1
    have hquad_nn : 0 ≤ (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * x ^ 2 := by
      have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₂)
      positivity
    rw [hX_eval]
    linarith
  let P_dom : ℂ[X] := C ((p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ)) * X ^ 2
  let f_dom : ℂ → ℂ := fun w ↦ P_dom.eval w
  let g_pert : ℂ → ℂ := fun w ↦
    (a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * w + (p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * w ^ n
  have hsum : ∀ w : ℂ, f_dom w + g_pert w = X_ℂ.eval w := by
    intro w
    dsimp [f_dom, P_dom, g_pert, X_ℂ, X₀, exampleOnePoly]
    simp
    ring
  have hf_an : AnalyticOnNhd ℂ f_dom (closedBall 0 R) := fun w _ ↦ by
    dsimp [f_dom, P_dom]; simp only [eval_mul, eval_C, eval_pow, eval_X]; fun_prop
  have hg_an : AnalyticOnNhd ℂ g_pert (closedBall 0 R) := fun w _ ↦ by
    dsimp [g_pert]; fun_prop
  have hbound : ∀ w ∈ sphere (0 : ℂ) R, ‖g_pert w‖ < ‖f_dom w‖ := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hm_ge1 : 1 ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
    have hR_sq : R ^ 2 = (p : ℝ) ^ (2 - ((n * (n - 3) : ℕ) : ℤ)) :=
      Real.sq_sqrt (zpow_nonneg hp_pos.le _)
    have hf_norm : ‖f_dom w‖ = (p : ℝ) * (a₂ : ℝ) := by
      dsimp [f_dom, P_dom]
      simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_intCast, hw]
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ a₂)), hR_sq, ← zpow_natCast,
        Nat.cast_sub hm_ge1]
      calc (p : ℝ) ^ (((n * (n - 3) : ℕ) : ℤ) - 1) * (a₂ : ℝ) *
              (p : ℝ) ^ (2 - ((n * (n - 3) : ℕ) : ℤ))
          = (p : ℝ) ^ ((((n * (n - 3) : ℕ) : ℤ) - 1) + (2 - ((n * (n - 3) : ℕ) : ℤ))) *
              (a₂ : ℝ) := by
            rw [mul_right_comm, ← zpow_add₀ hp_pos.ne']
        _ = (p : ℝ) ^ (1 : ℤ) * (a₂ : ℝ) := by congr 2; ring
        _ = (p : ℝ) * (a₂ : ℝ) := by rw [zpow_one]
    have hf_ge : (p : ℝ) ≤ ‖f_dom w‖ := by
      rw [hf_norm]
      have ha2_ge : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂.1
      nlinarith
    have hg_le : ‖g_pert w‖ ≤ (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R +
        (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * R ^ n := by
      have ha0_nn : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₀)
      have ha1_nn : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₁)
      have han_nn : (0 : ℝ) ≤ (aₙ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ aₙ)
      calc ‖g_pert w‖
          ≤ ‖(a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * w‖ +
              ‖(p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * w ^ n‖ := norm_add_le _ _
        _ ≤ ‖(a₀ : ℂ)‖ + ‖(p : ℂ) ^ (n - 4) * (a₁ : ℂ) * w‖ +
              ‖(p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * w ^ n‖ := by
            gcongr; exact norm_add_le _ _
        _ = (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * R +
              (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * R ^ n := by
            simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast, hw,
              abs_of_nonneg ha0_nn, abs_of_nonneg ha1_nn, abs_of_nonneg han_nn]
    have ha0_le : (a₀ : ℝ) ≤ (p : ℝ) - 1 := by exact_mod_cast (by omega : a₀ ≤ (p : ℤ) - 1)
    linarith
  have hrouche := TauCeti.rouche_add hf_an hg_an hbound
  have hsum_fun : (fun w ↦ f_dom w + g_pert w) = fun w ↦ X_ℂ.eval w := funext hsum
  rw [hsum_fun] at hrouche
  have hP_ne : P_dom ≠ 0 := by
    refine mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Int.cast_ne_zero.mpr (by omega)))) (pow_ne_zero _ X_ne_zero)
  obtain ⟨in_P, out_P, hP_split, _, hP_out, hP_card⟩ :=
    finsum_ball_analyticOrderNatAt_eval P_dom hP_ne R
  have hroots : P_dom.roots = 2 • {(0 : ℂ)} := by
    dsimp [P_dom]
    rw [roots_C_mul _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Int.cast_ne_zero.mpr (by omega))), roots_X_pow]
  have hout_empty : out_P = 0 := Multiset.eq_zero_of_forall_notMem fun z hz ↦ by
    have hz_mem : z ∈ P_dom.roots := hP_split ▸ Multiset.mem_add.mpr (.inr hz)
    rw [hroots, Multiset.mem_nsmul] at hz_mem
    have hz0 : z = 0 := Multiset.mem_singleton.mp hz_mem.2
    exact hP_out z hz (hz0 ▸ mem_ball_self hR_pos)
  have hP_count : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt f_dom z) = 2 := by
    rw [← hP_card]
    have hin_eq : in_P = 2 • {(0 : ℂ)} := by
      rw [hout_empty, add_zero] at hP_split
      exact hP_split.symm.trans hroots
    rw [hin_eq]
    simp
  exact ⟨hR_pos, hpos_real, hrouche.symm.trans hP_count⟩

private lemma exampleOne_outer_root_bound {p n : ℕ} (hp : p.Prime) (hn : 5 ≤ n)
    {a₀ a₁ a₂ aₙ : ℤ} (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p)
    (ha₂ : 1 ≤ a₂ ∧ a₂ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p) {z : ℂ}
    (hz : ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℂ)).eval z = 0) :
    ‖z‖ < Real.sqrt p := by
  by_contra hge
  push Not at hge
  set r : ℝ := ‖z‖
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt p :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hp_gt1
  have hr_ge_sqrt : Real.sqrt p ≤ r := hge
  have hr_pos : 0 < r := hsqrt_gt1.trans_le hr_ge_sqrt |>.trans_le' zero_le_one
  have hr_ge1 : 1 ≤ r := hsqrt_gt1.le.trans hr_ge_sqrt
  have hr2_ge_p : (p : ℝ) ≤ r ^ 2 := by
    calc (p : ℝ) = (Real.sqrt p) ^ 2 := (Real.sq_sqrt hp_pos.le).symm
      _ ≤ r ^ 2 := sq_le_sq' (by linarith) hr_ge_sqrt
  have hm_ge : 10 ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
  have hlead_ge : (p : ℝ) ^ (n * (n - 3)) * Real.sqrt p * r ^ 2 ≤
      ‖(p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * z ^ n‖ := by
    have han_ge : (1 : ℝ) ≤ (aₙ : ℝ) := by exact_mod_cast haₙ.1
    have hr_pow : r ^ 3 ≤ r ^ (n - 2) := pow_le_pow_right₀ hr_ge1 (by omega)
    have hr3_ge : (p : ℝ) * Real.sqrt p ≤ r ^ 3 := by
      calc (p : ℝ) * Real.sqrt p ≤ r ^ 2 * r :=
            mul_le_mul hr2_ge_p hr_ge_sqrt (by positivity) (by positivity)
        _ = r ^ 3 := by ring
    have hrn : r ^ n = r ^ (n - 2) * r ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    have hpm : (p : ℝ) ^ (n * (n - 3)) = (p : ℝ) ^ (n * (n - 3) - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n * (n - 3))]
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (aₙ : ℝ))]
    calc (p : ℝ) ^ (n * (n - 3)) * Real.sqrt p * r ^ 2
        = (p : ℝ) ^ (n * (n - 3) - 1) * 1 * ((p : ℝ) * Real.sqrt p * r ^ 2) := by rw [hpm]; ring
      _ ≤ (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * (r ^ (n - 2) * r ^ 2) := by
          gcongr
          exact hr3_ge.trans hr_pow
      _ = (p : ℝ) ^ (n * (n - 3) - 1) * (aₙ : ℝ) * r ^ n := by rw [← hrn]
  have hrest_lt : ‖(a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z +
      (p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2‖ < (p : ℝ) ^ (n * (n - 3)) * r ^ 2 := by
    have ha0_nn : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₀)
    have ha1_nn : (0 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₁)
    have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a₂)
    have ha0_lt : (a₀ : ℝ) < (p : ℝ) := by exact_mod_cast ha₀.2
    have ha1_lt : (a₁ : ℝ) < (p : ℝ) := by exact_mod_cast ha₁.2
    have ha2_le : (a₂ : ℝ) ≤ (p : ℝ) - 1 := by exact_mod_cast (by omega : a₂ ≤ (p : ℤ) - 1)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have ha0_b : (a₀ : ℝ) < 1 / 2 * ((p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2) := by
      have hp8 : (4 : ℝ) ≤ (p : ℝ) ^ (n * (n - 3) - 2) := by
        have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        exact h4.trans (pow_le_pow_right₀ hp_gt1.le (by omega))
      have h1 : (p : ℝ) < 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) := by
        calc (p : ℝ) < (p : ℝ) * (1 / 2 * 4) := by linarith
          _ ≤ (p : ℝ) * (1 / 2 * (p : ℝ) ^ (n * (n - 3) - 2)) := by gcongr
          _ = 1 / 2 * ((p : ℝ) ^ (n * (n - 3) - 2) * (p : ℝ)) := by ring
          _ = 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) := by
              rw [← pow_succ, show n * (n - 3) - 2 + 1 = n * (n - 3) - 1 by omega]
      calc (a₀ : ℝ) < (p : ℝ) := ha0_lt
        _ < 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) := h1
        _ ≤ 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2 := by
            have : 1 ≤ r ^ 2 := one_le_pow₀ hr_ge1
            nlinarith [pow_nonneg hp_pos.le (n * (n - 3) - 1)]
        _ = 1 / 2 * ((p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2) := by ring
    have ha1_b : (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r <
        1 / 2 * ((p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2) := by
      have hpow_le : (p : ℝ) ^ (n - 3) ≤ (p : ℝ) ^ (n * (n - 3) - 8) := by
        refine pow_le_pow_right₀ hp_gt1.le ?_
        have hk : (n - 3) + 8 ≤ n * (n - 3) := by nlinarith [show 2 ≤ n - 3 by omega]
        omega
      have hp7 : (2 : ℝ) < 1 / 2 * (p : ℝ) ^ 7 := by
        have h128 : (128 : ℝ) ≤ (p : ℝ) ^ 7 := by
          calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
            _ ≤ (p : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hp_ge2 7
        linarith
      have hcoef : (p : ℝ) ^ (n - 4) * (a₁ : ℝ) < 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) := by
        calc (p : ℝ) ^ (n - 4) * (a₁ : ℝ)
            < (p : ℝ) ^ (n - 4) * (p : ℝ) := by gcongr
          _ = (p : ℝ) ^ (n - 3) := by
              rw [← pow_succ, show n - 4 + 1 = n - 3 by omega]
          _ ≤ (p : ℝ) ^ (n * (n - 3) - 8) := hpow_le
          _ < (1 / 2 * (p : ℝ) ^ 7) * (p : ℝ) ^ (n * (n - 3) - 8) := by
              have hpos8 : 0 < (p : ℝ) ^ (n * (n - 3) - 8) := pow_pos hp_pos _
              nlinarith
          _ = 1 / 2 * ((p : ℝ) ^ 7 * (p : ℝ) ^ (n * (n - 3) - 8)) := by ring
          _ = 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) := by
              rw [← pow_add, show 7 + (n * (n - 3) - 8) = n * (n - 3) - 1 by omega]
      calc (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r
          < 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) * r := by gcongr
        _ ≤ 1 / 2 * (p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2 := by
            have : r ≤ r ^ 2 := le_self_pow₀ hr_ge1 (by decide)
            gcongr
        _ = 1 / 2 * ((p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2) := by ring
    have htri : ‖(a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z +
        (p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2‖ ≤
        (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r +
          (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * r ^ 2 := by
      calc ‖_‖ ≤ ‖(a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z‖ +
              ‖(p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(a₀ : ℂ)‖ + ‖(p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z‖ +
              ‖(p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ = (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r +
              (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * r ^ 2 := by
            simp [r, abs_of_nonneg ha0_nn, abs_of_nonneg ha1_nn, abs_of_nonneg ha2_nn]
    have hsum_b : (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r +
        (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * r ^ 2 <
        (p : ℝ) ^ (n * (n - 3)) * r ^ 2 := by
      have hpm : (p : ℝ) ^ (n * (n - 3)) = (p : ℝ) ^ (n * (n - 3) - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n * (n - 3))]
      have ha2_b : (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * r ^ 2 ≤
          (p : ℝ) ^ (n * (n - 3) - 1) * ((p : ℝ) - 1) * r ^ 2 := by gcongr
      calc (a₀ : ℝ) + (p : ℝ) ^ (n - 4) * (a₁ : ℝ) * r +
            (p : ℝ) ^ (n * (n - 3) - 1) * (a₂ : ℝ) * r ^ 2
          < (p : ℝ) ^ (n * (n - 3) - 1) * r ^ 2 +
              (p : ℝ) ^ (n * (n - 3) - 1) * ((p : ℝ) - 1) * r ^ 2 := by linarith
        _ = (p : ℝ) ^ (n * (n - 3)) * r ^ 2 := by rw [hpm]; ring
    exact htri.trans_lt hsum_b
  have heval : ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℂ)).eval z =
      ((a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z +
        (p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2) +
      (p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * z ^ n := by
    simp [exampleOnePoly]; ring
  rw [heval] at hz
  have hnorm_eq : ‖(p : ℂ) ^ (n * (n - 3) - 1) * (aₙ : ℂ) * z ^ n‖ =
      ‖(a₀ : ℂ) + (p : ℂ) ^ (n - 4) * (a₁ : ℂ) * z +
        (p : ℂ) ^ (n * (n - 3) - 1) * (a₂ : ℂ) * z ^ 2‖ := by
    rw [eq_neg_of_add_eq_zero_right hz, norm_neg]
  have hcmp : (p : ℝ) ^ (n * (n - 3)) * r ^ 2 <
      (p : ℝ) ^ (n * (n - 3)) * Real.sqrt p * r ^ 2 := by
    have hpos_m : 0 < (p : ℝ) ^ (n * (n - 3)) * r ^ 2 := by positivity
    calc (p : ℝ) ^ (n * (n - 3)) * r ^ 2
        = ((p : ℝ) ^ (n * (n - 3)) * r ^ 2) * 1 := (mul_one _).symm
      _ < ((p : ℝ) ^ (n * (n - 3)) * r ^ 2) * Real.sqrt p := by gcongr
      _ = (p : ℝ) ^ (n * (n - 3)) * Real.sqrt p * r ^ 2 := by ring
  linarith [hlead_ge, hrest_lt, hnorm_eq, hcmp]

private lemma exampleOne_factor_lead_bound {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    {a₀ a₁ a₂ aₙ : ℤ} (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p)
    (ha₂ : 1 ≤ a₂ ∧ a₂ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p)
    {g h : ℤ[X]} (hmul : exampleOnePoly p n a₀ a₁ a₂ aₙ = g * h) (hg : 2 ≤ g.natDegree) :
    |(g.leadingCoeff : ℝ)| ≤ (p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) := by
  have hp : Nat.Prime p := Fact.out
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
  have hinj : Function.Injective (algebraMap ℤ (ZLocal p)) :=
    IsLocalization.injective (ZLocal p) (intPrimeIdeal p).primeCompl_le_nonZeroDivisors
  have hv_top : ∀ x : ZLocal p, v x = ⊤ → x = 0 := fun _ hx ↦
    IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx
  let f₀ := exampleOnePoly p n a₀ a₁ a₂ aₙ
  let f := f₀.map (algebraMap ℤ (ZLocal p))
  let g_l := g.map (algebraMap ℤ (ZLocal p))
  let h_l := h.map (algebraMap ℤ (ZLocal p))
  have hf_mul : f = g_l * h_l := by rw [← Polynomial.map_mul, ← hmul]
  have hg_deg_l : g_l.natDegree = g.natDegree := natDegree_map_eq_of_injective hinj g
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have hfc0 : (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 0 = 0 := by
      rw [hmul, h0, mul_zero, coeff_zero]
    rw [exampleOnePoly_coeff_zero hn] at hfc0
    omega
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree)
  have hf_lead : f₀.leadingCoeff = (p : ℤ) ^ (n * (n - 3) - 1) * aₙ := by
    rw [leadingCoeff, exampleOnePoly_natDegree hp.ne_zero hn (by omega),
      exampleOnePoly_coeff_n hn]
  have hlead_mul : g.leadingCoeff * h.leadingCoeff = (p : ℤ) ^ (n * (n - 3) - 1) * aₙ := by
    rw [← leadingCoeff_mul, ← hmul, hf_lead]
  have hv_g0 : v (g_l.coeff 0) = 0 := by
    have hc0_mul : g_l.coeff 0 * h_l.coeff 0 = f.coeff 0 := by rw [hf_mul, mul_coeff_zero]
    have hf_c0_u : IsUnit (f.coeff 0) := by
      rw [coeff_map, exampleOnePoly_coeff_zero hn]
      exact isUnit_algebraMap_of_pos_lt p (by omega) (by omega)
    exact IsDiscreteValuationRing.dvrIntAddVal_eq_zero_iff.mpr
      (isUnit_of_mul_isUnit_left (hc0_mul.symm ▸ hf_c0_u))
  have hv_g_lead_le : v g_l.leadingCoeff ≤ ((g.natDegree * (n - 3) : ℕ) : ℤ) := by
    obtain ⟨_, _, _, _, hm1, _, _, hidx, _, _, _⟩ :=
      exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ
    have hle_idx : Polynomial.newtonIndex g_l v ≤ ((n - 3 : ℕ) : ℚ) := by
      rcases eq_or_ne h_l.natDegree 0 with hh0' | hhn0
      · have hc_h : h_l = C (h_l.coeff 0) := eq_C_of_natDegree_eq_zero hh0'
        have hf_eq' : f = g_l * C (h_l.coeff 0) := by conv_lhs => rw [hf_mul, hc_h]
        have hlc_h : IsUnit (h_l.coeff 0) := by
          have hc0_mul : g_l.coeff 0 * h_l.coeff 0 = f.coeff 0 := by rw [hf_mul, mul_coeff_zero]
          have hf_c0_u : IsUnit (f.coeff 0) := by
            rw [coeff_map, exampleOnePoly_coeff_zero hn]
            exact isUnit_algebraMap_of_pos_lt p (by omega) (by omega)
          exact isUnit_of_mul_isUnit_right (hc0_mul.symm ▸ hf_c0_u)
        have hidx_eq : Polynomial.newtonIndex g_l v = Polynomial.newtonIndex f v := by
          have hg_c : ∀ i, v ((g_l * C (h_l.coeff 0)).coeff i) = v (g_l.coeff i) := fun i ↦ by
            rw [mul_comm, coeff_C_mul, v.map_mul,
              IsDiscreteValuationRing.dvrIntAddVal_eq_zero_iff.mpr hlc_h, zero_add]
          have hdeg_eq : (g_l * C (h_l.coeff 0)).natDegree = g_l.natDegree := by
            rw [mul_comm, natDegree_C_mul hlc_h.ne_zero]
          have hlead_val : v (g_l * C (h_l.coeff 0)).leadingCoeff = v g_l.leadingCoeff := by
            rw [leadingCoeff, hdeg_eq, hg_c g_l.natDegree, ← leadingCoeff]
          have hslope_eq : ∀ i, Polynomial.newtonSlopeAt (g_l * C (h_l.coeff 0)) v i =
              Polynomial.newtonSlopeAt g_l v i :=
            fun i ↦ by rw [Polynomial.newtonSlopeAt_def, Polynomial.newtonSlopeAt_def,
              hdeg_eq, hlead_val, hg_c i]
          rw [hf_eq', Polynomial.newtonIndex_def, Polynomial.newtonIndex_def, hdeg_eq]
          exact (Finset.sup_congr rfl fun i _ ↦ hslope_eq i).symm
        rw [hidx_eq, hidx, hm1]
      · have hh1 : 1 ≤ h_l.natDegree := Nat.pos_of_ne_zero hhn0
        have hmul_idx :=
          hf_mul ▸ Polynomial.newtonIndex_mul hv_top (by omega : 1 ≤ g_l.natDegree) hh1
        have hgle : Polynomial.newtonIndex g_l v ≤ Polynomial.newtonIndex f v :=
          hmul_idx ▸ le_max_left _ _
        rwa [hidx, hm1] at hgle
    have hgl_lead_ne : g_l.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (by rw [hg_deg_l]; omega : 0 < g_l.natDegree))
    obtain ⟨vgl, hvgl⟩ := WithTop.ne_top_iff_exists.mp (mt (hv_top _) hgl_lead_ne)
    replace hvgl : v g_l.leadingCoeff = vgl := hvgl.symm
    have hs0 : Polynomial.newtonSlopeAt g_l v 0 ≤ ((n - 3 : ℕ) : ℚ) :=
      (Polynomial.newtonSlopeAt_le_newtonIndex g_l v (by omega)).trans hle_idx
    rw [Polynomial.newtonSlopeAt_le_coe_iff (by omega) hvgl hv_g0 _, hg_deg_l,
      Nat.sub_zero] at hs0
    have hz_le : vgl ≤ (g.natDegree : ℤ) * ((n - 3 : ℕ) : ℤ) := by
      have hq : ((vgl : ℤ) : ℚ) ≤ (((g.natDegree * (n - 3) : ℕ) : ℤ) : ℚ) := by
        push_cast at hs0 ⊢; linarith
      exact_mod_cast hq
    rw [hvgl]
    exact_mod_cast hz_le
  set L : ℕ := g.leadingCoeff.natAbs
  have hL_ne : L ≠ 0 := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg0)
  set s : ℕ := L.factorization p
  set u : ℕ := ordCompl[p] L
  have hL_fac : p ^ s * u = L := Nat.ordProj_mul_ordCompl_eq_self L p
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hL_ne
  have hcop : Nat.Coprime (p ^ (n * (n - 3) - 1)) u :=
    (hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left _
  have hL_dvd : L ∣ p ^ (n * (n - 3) - 1) * aₙ.natAbs := by
    have hd : g.leadingCoeff ∣ (p : ℤ) ^ (n * (n - 3) - 1) * aₙ := ⟨h.leadingCoeff, hlead_mul.symm⟩
    have hd_nat := Int.natAbs_dvd_natAbs.mpr hd
    simpa [L, Int.natAbs_mul, Int.natAbs_pow] using hd_nat
  have hd_u : u ∣ L := ⟨p ^ s, by rw [← hL_fac, mul_comm]⟩
  have hu_dvd : u ∣ aₙ.natAbs := hcop.symm.dvd_of_dvd_mul_left (hd_u.trans hL_dvd)
  have hu_le : u ≤ p - 1 := (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hu_dvd).trans
    (by omega)
  have hs_le : s ≤ g.natDegree * (n - 3) := by
    have hp_s_dvd : (p : ℤ) ^ s ∣ g.leadingCoeff := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact ⟨u, hL_fac.symm⟩
    obtain ⟨w, hw⟩ := hp_s_dvd
    have hv_ge : ((s : ℤ) : WithTop ℤ) ≤ v g_l.leadingCoeff := by
      have hgl_eq : g_l.leadingCoeff =
          (algebraMap ℤ (ZLocal p) p) ^ s * algebraMap ℤ (ZLocal p) w := by
        dsimp [g_l]
        rw [leadingCoeff_map_of_injective hinj g, hw, map_mul, map_pow]
      rw [hgl_eq, v.map_mul, v.map_pow, dvrIntAddVal_algebraMap_p p, nsmul_one]
      exact le_add_of_le_of_nonneg le_rfl (IsDiscreteValuationRing.dvrIntAddVal_nonneg _)
    have hle_z := hv_ge.trans hv_g_lead_le
    rw [WithTop.coe_le_coe] at hle_z
    exact_mod_cast hle_z
  have habs_eq : |(g.leadingCoeff : ℝ)| = (L : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hp_gt1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  rw [habs_eq, ← hL_fac, Nat.cast_mul, Nat.cast_pow]
  calc (p : ℝ) ^ s * (u : ℝ)
      ≤ (p : ℝ) ^ (g.natDegree * (n - 3)) * (u : ℝ) := by gcongr
    _ ≤ (p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) := by
        gcongr; exact_mod_cast (by omega : (u : ℤ) ≤ (p : ℤ) - 1)

private lemma exampleOne_factor_absurd_two_inner_roots {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    {a₀ a₁ a₂ aₙ : ℤ} (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p)
    (ha₂ : 1 ≤ a₂ ∧ a₂ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p)
    {g h : ℤ[X]} (hmul : exampleOnePoly p n a₀ a₁ a₂ aₙ = g * h)
    (hg_lo : 2 ≤ g.natDegree) (hg_hi : g.natDegree ≤ n - 2)
    (hinner : (∑ᶠ z ∈ ball (0 : ℂ) (exampleOneLoRadius p n),
      analyticOrderNatAt (fun w ↦ (g.map (Int.castRingHom ℂ)).eval w) z) = 2) : False := by
  classical
  have hp : Nat.Prime p := Fact.out
  let R_lo := exampleOneLoRadius p n
  let R_hi := Real.sqrt p
  let g_ℂ := g.map (Int.castRingHom ℂ)
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree)
  have hg_ne_ℂ : g_ℂ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg0
  have hg_c0_ne : g.coeff 0 ≠ 0 := fun h0 ↦ by
    have hfc0 : (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 0 = 0 := by
      rw [hmul, mul_coeff_zero, h0, zero_mul]
    rw [exampleOnePoly_coeff_zero hn] at hfc0
    omega
  have hsplits : g_ℂ.Splits := IsAlgClosed.splits g_ℂ
  have hcoeff0 : g_ℂ.coeff 0 = (-1) ^ g_ℂ.natDegree * g_ℂ.leadingCoeff * g_ℂ.roots.prod :=
    hsplits.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hg_deg_ℂ : g_ℂ.natDegree = g.natDegree := natDegree_map_eq_of_injective Int.cast_injective g
  have hnorm_c0 :
      |(g.coeff 0 : ℝ)| = |(g.leadingCoeff : ℝ)| * (g_ℂ.roots.map fun z ↦ ‖z‖).prod := by
    have h1 := congrArg norm hcoeff0
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Multiset.norm_prod] at h1
    have hinj_c : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
    simpa [g_ℂ, coeff_map, leadingCoeff_map_of_injective hinj_c g, Complex.norm_intCast] using h1
  obtain ⟨in_lo, out_lo, hpart, h_in_ball, _, hcard_in⟩ :=
    finsum_ball_analyticOrderNatAt_eval g_ℂ hg_ne_ℂ R_lo
  have hcard_in' : Multiset.card in_lo = 2 := hcard_in.trans hinner
  have hcard_sum : Multiset.card g_ℂ.roots = Multiset.card in_lo + Multiset.card out_lo := by
    rw [hpart, Multiset.card_add]
  have hcard_roots : Multiset.card g_ℂ.roots = g.natDegree := by
    rw [hsplits.natDegree_eq_card_roots.symm, hg_deg_ℂ]
  have hcard_out : Multiset.card out_lo = g.natDegree - 2 := by omega
  have hR_lo_nn : 0 ≤ R_lo := Real.sqrt_nonneg _
  have hR_hi_pos : 0 < R_hi := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hprod_in : (in_lo.map fun z ↦ ‖z‖).prod ≤ R_lo ^ 2 := by
    have hle : (in_lo.map fun z ↦ ‖z‖).prod ≤ (in_lo.map fun _ ↦ R_lo).prod :=
      Multiset.prod_map_le_prod_map₀ (fun z : ℂ ↦ ‖z‖) (fun _ ↦ R_lo)
        (fun z _ ↦ norm_nonneg z) fun z hz ↦ (mem_ball_zero_iff.mp (h_in_ball z hz)).le
    simpa only [Multiset.map_const', Multiset.prod_replicate, hcard_in'] using hle
  have hprod_out : (out_lo.map fun z ↦ ‖z‖).prod ≤ R_hi ^ (g.natDegree - 2) := by
    have hle : (out_lo.map fun z ↦ ‖z‖).prod ≤ (out_lo.map fun _ ↦ R_hi).prod :=
      Multiset.prod_map_le_prod_map₀ (fun z : ℂ ↦ ‖z‖) (fun _ ↦ R_hi)
        (fun z _ ↦ norm_nonneg z) fun z hz ↦ by
          have hz_mem : z ∈ g_ℂ.roots := hpart ▸ Multiset.mem_add.mpr (.inr hz)
          have hz_root : g_ℂ.IsRoot z := isRoot_of_mem_roots hz_mem
          have hX_root : ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℂ)).eval z = 0 := by
            rw [hmul, Polynomial.map_mul, eval_mul, hz_root.eq_zero, zero_mul]
          exact (exampleOne_outer_root_bound hp hn ha₀ ha₁ ha₂ haₙ hX_root).le
    simpa only [Multiset.map_const', Multiset.prod_replicate, hcard_out] using hle
  have hprod_all : (g_ℂ.roots.map fun z ↦ ‖z‖).prod ≤ R_lo ^ 2 * R_hi ^ (g.natDegree - 2) := by
    rw [hpart, Multiset.map_add, Multiset.prod_add]
    exact mul_le_mul hprod_in hprod_out (Multiset.prod_map_nonneg fun z _ ↦ norm_nonneg z)
      (pow_nonneg hR_lo_nn 2)
  have hlead_b := exampleOne_factor_lead_bound hn ha₀ ha₁ ha₂ haₙ hmul hg_lo
  have hle_c0 : |(g.coeff 0 : ℝ)| ≤
      (p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) *
        (R_lo ^ 2 * R_hi ^ (g.natDegree - 2)) := by
    rw [hnorm_c0]
    exact mul_le_mul hlead_b hprod_all (Multiset.prod_map_nonneg fun z _ ↦ norm_nonneg z)
      ((abs_nonneg _).trans hlead_b)
  have hsq_ge : (1 : ℝ) ≤ |(g.coeff 0 : ℝ)| ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(g.coeff 0 : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast Int.natAbs_pos.mpr hg_c0_ne
    exact one_le_pow₀ h1
  have hsq_lt : (|(g.coeff 0 : ℝ)|) ^ 2 < 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    set m : ℕ := n * (n - 3)
    have hR_lo_sq : R_lo ^ 2 = (p : ℝ) ^ (2 - (m : ℤ)) :=
      Real.sq_sqrt (zpow_nonneg hp_pos.le _)
    have hR_hi_sq : R_hi ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    have hsq1 : |(g.coeff 0 : ℝ)| ^ 2 ≤ ((p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) *
        (R_lo ^ 2 * R_hi ^ (g.natDegree - 2))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle_c0 2
    have hpow_simp : ((p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) *
        (R_lo ^ 2 * R_hi ^ (g.natDegree - 2))) ^ 2 =
        ((p : ℝ) - 1) ^ 2 *
          (p : ℝ) ^ (2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3)) + 2 * (2 - (m : ℤ)) +
            ((g.natDegree - 2 : ℕ) : ℤ)) := by
      have hrh : (R_hi ^ (g.natDegree - 2)) ^ 2 = (p : ℝ) ^ ((g.natDegree - 2 : ℕ) : ℤ) := by
        calc (R_hi ^ (g.natDegree - 2)) ^ 2 = (R_hi ^ 2) ^ (g.natDegree - 2) := by ring
          _ = (p : ℝ) ^ (g.natDegree - 2) := by rw [hR_hi_sq]
          _ = (p : ℝ) ^ ((g.natDegree - 2 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      have hrlo4 : (R_lo ^ 2) ^ 2 = (p : ℝ) ^ (2 * (2 - (m : ℤ))) := by
        rw [hR_lo_sq, ← zpow_natCast _ 2, ← zpow_mul, mul_comm]
        simp only [Nat.cast_ofNat]
      have hpg : ((p : ℝ) ^ (g.natDegree * (n - 3))) ^ 2 =
          (p : ℝ) ^ (2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3))) := by
        rw [← zpow_natCast (p : ℝ), ← zpow_natCast _ 2, ← zpow_mul, mul_comm]
        push_cast [Nat.cast_sub (by omega : 3 ≤ n)]
        rfl
      calc ((p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) *
            (R_lo ^ 2 * R_hi ^ (g.natDegree - 2))) ^ 2
          = ((p : ℝ) - 1) ^ 2 * (((p : ℝ) ^ (g.natDegree * (n - 3))) ^ 2 * (R_lo ^ 2) ^ 2 *
              (R_hi ^ (g.natDegree - 2)) ^ 2) := by ring
        _ = ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ (2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3))) *
              (p : ℝ) ^ (2 * (2 - (m : ℤ))) *
              (p : ℝ) ^ ((g.natDegree - 2 : ℕ) : ℤ)) := by rw [hpg, hrlo4, hrh]
        _ = ((p : ℝ) - 1) ^ 2 *
              (p : ℝ) ^ (2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3)) + 2 * (2 - (m : ℤ)) +
                ((g.natDegree - 2 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne']
    have hexp_le : 2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3)) + 2 * (2 - (m : ℤ)) +
        ((g.natDegree - 2 : ℕ) : ℤ) ≤ -3 := by
      have hm_z : (m : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
        dsimp [m]
        push_cast [Nat.cast_sub (by omega : 3 ≤ n)]
        ring
      have hcast : ((g.natDegree - 2 : ℕ) : ℤ) = (g.natDegree : ℤ) - 2 := by
        rw [Nat.cast_sub hg_lo]; simp
      have hdiff : (n : ℤ) - (g.natDegree : ℤ) ≥ 2 := by omega
      have hn3 : (n : ℤ) - 3 ≥ 2 := by omega
      rw [hm_z, hcast]
      nlinarith
    have hlt_p : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (-3 : ℤ) < 1 := by
      have hp1 : ((p : ℝ) - 1) ^ 2 < (p : ℝ) ^ 2 := by
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        nlinarith
      calc ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (-3 : ℤ)
          < (p : ℝ) ^ (2 : ℤ) * (p : ℝ) ^ (-3 : ℤ) := by
            gcongr; simpa [zpow_two] using hp1
        _ = (p : ℝ) ^ (-1 : ℤ) := by rw [← zpow_add₀ hp_pos.ne']; norm_num
        _ = (p : ℝ)⁻¹ := zpow_neg_one _
        _ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    calc |(g.coeff 0 : ℝ)| ^ 2
        ≤ ((p : ℝ) ^ (g.natDegree * (n - 3)) * ((p : ℝ) - 1) *
            (R_lo ^ 2 * R_hi ^ (g.natDegree - 2))) ^ 2 := hsq1
      _ = ((p : ℝ) - 1) ^ 2 *
            (p : ℝ) ^ (2 * ((g.natDegree : ℤ) * ((n : ℤ) - 3)) + 2 * (2 - (m : ℤ)) +
              ((g.natDegree - 2 : ℕ) : ℤ)) := hpow_simp
      _ ≤ ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (-3 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp_gt1.le hexp_le) (sq_nonneg _)
      _ < 1 := hlt_p
  linarith

private lemma exampleOne_no_mid_factor {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) {a₀ a₁ a₂ aₙ : ℤ}
    (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p) (ha₂ : 1 ≤ a₂ ∧ a₂ < p)
    (haₙ : 1 ≤ aₙ ∧ aₙ < p) {g h : ℤ[X]} (hmul : exampleOnePoly p n a₀ a₁ a₂ aₙ = g * h)
    (hg_lo : 2 ≤ g.natDegree) (hg_hi : g.natDegree ≤ n - 2) : False := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hdeg_f : (exampleOnePoly p n a₀ a₁ a₂ aₙ).natDegree = n :=
    exampleOnePoly_natDegree hp.ne_zero hn (by omega)
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree)
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have : (exampleOnePoly p n a₀ a₁ a₂ aₙ).coeff 0 = 0 := by rw [hmul, h0, mul_zero, coeff_zero]
    rw [exampleOnePoly_coeff_zero hn] at this; omega
  have hdeg_add : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg0 hh0, ← hmul, hdeg_f]
  have hh_lo : 2 ≤ h.natDegree := by omega
  have hh_hi : h.natDegree ≤ n - 2 := by omega
  obtain ⟨hR_pos, hpos_real, hcount2⟩ :=
    exampleOne_inner_rouche_and_no_real hp hn ha₀ ha₁ ha₂ haₙ
  let R := exampleOneLoRadius p n
  let X_ℂ := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℂ)
  let g_ℂ := g.map (Int.castRingHom ℂ)
  let h_ℂ := h.map (Int.castRingHom ℂ)
  have hg_ne_ℂ : g_ℂ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg0
  have hh_ne_ℂ : h_ℂ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hh0
  have hX_ne : X_ℂ ≠ 0 := by
    intro h0
    have : X_ℂ.coeff 0 = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, exampleOnePoly_coeff_zero hn] at this
    exact absurd (Int.cast_eq_zero.mp this) (by omega)
  have hmul_ℂ : X_ℂ = g_ℂ * h_ℂ := by
    dsimp [X_ℂ, g_ℂ, h_ℂ]
    rw [hmul, Polynomial.map_mul]
  have hcard_sum :
      (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ g_ℂ.eval w) z) +
        (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ h_ℂ.eval w) z) = 2 := by
    rw [← finsum_ball_analyticOrderNatAt_eval_mul hg_ne_ℂ hh_ne_ℂ R, ← hmul_ℂ]
    exact hcount2
  have hne_one : ∀ P : ℤ[X], P ∣ exampleOnePoly p n a₀ a₁ a₂ aₙ →
      (∑ᶠ z ∈ ball (0 : ℂ) R,
        analyticOrderNatAt (fun w ↦ (P.map (Int.castRingHom ℂ)).eval w) z) ≠ 1 := by
    intro P ⟨Q, hPQ⟩ h1
    have hP_ne : P.map (Int.castRingHom ℂ) ≠ 0 := fun h0 ↦ hX_ne (by
      dsimp [X_ℂ]; rw [hPQ, Polynomial.map_mul, h0, zero_mul])
    obtain ⟨in_P, out_P, hP_split, hP_in, hP_out, hP_card⟩ :=
      finsum_ball_analyticOrderNatAt_eval (P.map (Int.castRingHom ℂ)) hP_ne R
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp (hP_card.trans h1)
    have hz_mem : z ∈ in_P := by rw [hz]; exact Multiset.mem_singleton_self z
    have hz_ball : z ∈ ball (0 : ℂ) R := hP_in z hz_mem
    have hz_root : z ∈ (P.map (Int.castRingHom ℂ)).roots :=
      hP_split ▸ Multiset.mem_add.mpr (.inl hz_mem)
    have hz_norm : ‖z‖ < R := mem_ball_zero_iff.mp hz_ball
    have hz_P : (P.map (Int.castRingHom ℂ)).eval z = 0 := (isRoot_of_mem_roots hz_root).eq_zero
    have hz_X : X_ℂ.eval z = 0 := by
      dsimp [X_ℂ]; rw [hPQ, Polynomial.map_mul, eval_mul, hz_P, zero_mul]
    have hz_im : z.im ≠ 0 := by
      intro him
      have hzr : z = (z.re : ℂ) := Complex.ext rfl him
      have hre_abs : |z.re| ≤ R := by
        rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hz_norm
        exact hz_norm.le
      have hreal_zero : ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℝ)).eval z.re =
          0 := by
        have heval_eq :
            Complex.ofReal
                (((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℝ)).eval z.re) =
              X_ℂ.eval (z.re : ℂ) := by
          dsimp [X_ℂ, exampleOnePoly]
          simp
        exact Complex.ofReal_eq_zero.mp (heval_eq.trans (hzr ▸ hz_X))
      exact (hpos_real z.re hre_abs).ne' hreal_zero
    have hconj_P : (P.map (Int.castRingHom ℂ)).eval ((starRingEnd ℂ) z) = 0 := by
      have hR : P.map (Int.castRingHom ℂ) =
          (P.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_map]; congr 1
      rw [hR, eval_map_algebraMap, aeval_conj]
      have h0 : aeval z (P.map (Int.castRingHom ℝ)) = 0 := by
        rwa [← eval_map_algebraMap, ← hR]
      rw [h0, map_zero]
    have hconj_root : (starRingEnd ℂ) z ∈ (P.map (Int.castRingHom ℂ)).roots :=
      (mem_roots hP_ne).mpr hconj_P
    have hconj_in : (starRingEnd ℂ) z ∈ in_P := by
      rw [hP_split, Multiset.mem_add] at hconj_root
      refine hconj_root.resolve_right fun h_out ↦ hP_out _ h_out ?_
      simpa [mem_ball_zero_iff] using hz_norm
    rw [hz, Multiset.mem_singleton] at hconj_in
    exact hz_im (Complex.conj_eq_iff_im.mp hconj_in)
  have hg_ne1 := hne_one g ⟨h, hmul⟩
  have hh_ne1 := hne_one h ⟨g, hmul.trans (mul_comm g h)⟩
  rcases Nat.lt_trichotomy
      (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ g_ℂ.eval w) z) 1 with
    hg0' | hg1' | hg2'
  · have hg_z : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ g_ℂ.eval w) z) = 0 := by
      omega
    have hh2 : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ h_ℂ.eval w) z) = 2 := by
      omega
    exact exampleOne_factor_absurd_two_inner_roots hn ha₀ ha₁ ha₂ haₙ
      (hmul.trans (mul_comm g h)) hh_lo hh_hi hh2
  · exact hg_ne1 hg1'
  · have hg2 : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (fun w ↦ g_ℂ.eval w) z) = 2 := by
      omega
    exact exampleOne_factor_absurd_two_inner_roots hn ha₀ ha₁ ha₂ haₙ hmul hg_lo hg_hi hg2

/-- Over $\mathbb{Z}_{(p)}$, `exampleOnePoly` (for $p$ prime, $n \ge 5$, and
$a_0, a_1, a_2, a_n \in \{1, \dots, p - 1\}$) is either irreducible or admits a proper non-unit
factor of degree `n - 1` (with complementary factor of degree `1`). -/
theorem exampleOne_irreducible_or_factor_natDegree_eq {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    {a₀ a₁ a₂ aₙ : ℤ} (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p)
    (ha₂ : 1 ≤ a₂ ∧ a₂ < p) (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    let f := (exampleOnePoly p n a₀ a₁ a₂ aₙ).map (algebraMap ℤ (ZLocal p))
    Irreducible f ∨ ∃ f₁ f₂ : (ZLocal p)[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      f₁.natDegree = n - 1 := by
  by_cases hirr : Irreducible ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (algebraMap ℤ (ZLocal p)))
  · exact .inl hirr
  right
  obtain ⟨hf_prim, hdeg, hf0, _, _, _, _, _, _, _, _⟩ :=
    exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ
  have hf_nu : ¬ IsUnit ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (algebraMap ℤ (ZLocal p))) :=
    fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨f₁, f₂, hmul, hnu1, hnu2⟩ := hirr hf_nu
  have hf1_ne : f₁ ≠ 0 := fun h0 ↦ hf0 (by simp [hmul, h0])
  have hf2_ne : f₂ ≠ 0 := fun h0 ↦ hf0 (by simp [hmul, h0])
  have hf1_pos : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    have hC := eq_C_of_natDegree_eq_zero h0
    exact hnu1 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
      ⟨f₂, by conv_lhs => rw [hmul, hC]⟩))
  have hf2_pos : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    have hC := eq_C_of_natDegree_eq_zero h0
    exact hnu2 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
      ⟨f₁, by conv_lhs => rw [hmul, mul_comm, hC]⟩))
  have hdeg_add : f₁.natDegree + f₂.natDegree = n := by
    rw [← natDegree_mul hf1_ne hf2_ne, ← hmul, hdeg]
  have hf₀_ne : exampleOnePoly p n a₀ a₁ a₂ aₙ ≠ 0 := fun h0 ↦ by
    have := exampleOnePoly_coeff_zero (p := p) hn a₀ a₁ a₂ aₙ
    rw [h0, coeff_zero] at this; omega
  obtain ⟨g, h, hmul_int, hdg, hdh⟩ :=
    exists_mul_eq_of_map_zLocal_eq_mul p hf₀_ne hf1_ne hf2_ne hmul
  have hnot_mid : ¬ (2 ≤ f₁.natDegree ∧ f₁.natDegree ≤ n - 2) := fun ⟨hlo, hhi⟩ ↦
    exampleOne_no_mid_factor hn ha₀ ha₁ ha₂ haₙ hmul_int (hdg ▸ hlo) (hdg ▸ hhi)
  rcases (by omega : f₁.natDegree = 1 ∨ f₁.natDegree = n - 1) with h1 | hn1
  · refine ⟨f₂, f₁, hmul.trans (mul_comm f₁ f₂), hnu2, hnu1, by omega⟩
  · exact ⟨f₁, f₂, hmul, hnu1, hnu2, hn1⟩

/-- Integer and rational factorization dichotomy for `exampleOnePoly`: for $p$ prime, $n \ge 5$,
and $a_0, a_1, a_2, a_n \in \{1, \dots, p - 1\}$, `exampleOnePoly` is either irreducible in
$\mathbb{Q}[x]$ or factors in $\mathbb{Z}[x]$ with factors of degrees `n - 1` and `1`;
moreover, in $\mathbb{Z}[x]$ it is either irreducible or admits a proper non-unit factor whose
degree is divisible by `n - 1`. -/
theorem exampleOne_int_conclusion {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) {a₀ a₁ a₂ aₙ : ℤ}
    (ha₀ : 1 ≤ a₀ ∧ a₀ < p) (ha₁ : 1 ≤ a₁ ∧ a₁ < p) (ha₂ : 1 ≤ a₂ ∧ a₂ < p)
    (haₙ : 1 ≤ aₙ ∧ aₙ < p) :
    (Irreducible ((exampleOnePoly p n a₀ a₁ a₂ aₙ).map (Int.castRingHom ℚ)) ∨
      ∃ g h : ℤ[X], exampleOnePoly p n a₀ a₁ a₂ aₙ = g * h ∧
        g.natDegree = n - 1 ∧ h.natDegree = 1) ∧
    (Irreducible (exampleOnePoly p n a₀ a₁ a₂ aₙ) ∨
      ∃ g h : ℤ[X], exampleOnePoly p n a₀ a₁ a₂ aₙ = g * h ∧
        ¬ IsUnit g ∧ ¬ IsUnit h ∧ n - 1 ∣ g.natDegree) := by
  have hp : Nat.Prime p := Fact.out
  let X₀ := exampleOnePoly p n a₀ a₁ a₂ aₙ
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by
    have := exampleOnePoly_coeff_zero (p := p) hn a₀ a₁ a₂ aₙ
    rw [show exampleOnePoly p n a₀ a₁ a₂ aₙ = 0 from h0, coeff_zero] at this; omega
  have hX₀_deg : X₀.natDegree = n := exampleOnePoly_natDegree hp.ne_zero hn (by omega)
  rcases exampleOne_irreducible_or_factor_natDegree_eq hn ha₀ ha₁ ha₂ haₙ with hirr |
      ⟨f₁, f₂, hmul, _, _, hn1⟩
  · have hprim_loc : (X₀.map (algebraMap ℤ (ZLocal p))).IsPrimitive :=
      (exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ).1
    have hirr_q : Irreducible (X₀.map (Int.castRingHom ℚ)) := by
      rw [← map_zLocalToRat_eq_map_intCast p X₀]
      exact (irreducible_zLocal_iff_irreducible_rat p hprim_loc).mp hirr
    refine ⟨.inl hirr_q, ?_⟩
    by_cases hunit_c : IsUnit X₀.content
    · left
      have hprim_int : X₀.IsPrimitive := by
        rw [isPrimitive_iff_content_eq_one, ← normalize_content, normalize_eq_one]
        exact hunit_c
      exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim_int).mpr hirr_q
    · right
      refine ⟨C X₀.content, X₀.primPart, X₀.eq_C_content_mul_primPart,
        mt isUnit_C.mp hunit_c, fun hu ↦ ?_, by simp⟩
      have h0 := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_primPart, hX₀_deg] at h0
      omega
  · have hf1_ne : f₁ ≠ 0 := fun h0 ↦ by
      have hfc0 : (X₀.map (algebraMap ℤ (ZLocal p))).coeff 0 = 0 := by
        rw [hmul, h0, zero_mul, coeff_zero]
      exact (exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ).2.2.1 hfc0
    have hf2_ne : f₂ ≠ 0 := fun h0 ↦ by
      have hfc0 : (X₀.map (algebraMap ℤ (ZLocal p))).coeff 0 = 0 := by
        rw [hmul, h0, mul_zero, coeff_zero]
      exact (exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ).2.2.1 hfc0
    have hf_deg : (X₀.map (algebraMap ℤ (ZLocal p))).natDegree = n :=
      (exampleOne_thmOne_hypotheses hn ha₀ ha₁ ha₂ haₙ).2.1
    have hf2_deg : f₂.natDegree = 1 := by
      have hsum : (X₀.map (algebraMap ℤ (ZLocal p))).natDegree = f₁.natDegree + f₂.natDegree := by
        rw [hmul, natDegree_mul hf1_ne hf2_ne]
      omega
    obtain ⟨g, h, hgh, hdg, hdh⟩ := exists_mul_eq_of_map_zLocal_eq_mul p hX₀_ne hf1_ne hf2_ne hmul
    have hng : ¬ IsUnit g := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    have hnh : ¬ IsUnit h := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    exact ⟨.inr ⟨g, h, hgh, hdg.trans hn1, hdh.trans hf2_deg⟩,
      .inr ⟨g, h, hgh, hng, hnh, by rw [hdg, hn1]⟩⟩

end ExampleOneStrong

section ExampleTwo

/-- The integer polynomial $p^{d+1} + p^{d-1} x^{d+1} + x^{d(d+1)} \in \mathbb{Z}[x]$. -/
noncomputable def exampleTwoPoly (p d : ℕ) : ℤ[X] :=
  C ((p : ℤ) ^ (d + 1)) + C ((p : ℤ) ^ (d - 1)) * X ^ (d + 1) + X ^ (d * (d + 1))

/-- Definitional unfolding of `Examples.exampleTwoPoly`. -/
theorem exampleTwoPoly_def (p d : ℕ) :
    exampleTwoPoly p d =
      C ((p : ℤ) ^ (d + 1)) + C ((p : ℤ) ^ (d - 1)) * X ^ (d + 1) + X ^ (d * (d + 1)) := (rfl)

/-- `exampleTwoPoly` is monic when `2 ≤ d`. -/
theorem exampleTwoPoly_monic (p : ℕ) {d : ℕ} (hd : 2 ≤ d) : (exampleTwoPoly p d).Monic := by
  rw [exampleTwoPoly_def]
  have hlt1 : (C ((p : ℤ) ^ (d + 1))).natDegree < d * (d + 1) := by
    rw [natDegree_C]
    nlinarith
  have hlt2 : (C ((p : ℤ) ^ (d - 1)) * X ^ (d + 1)).natDegree < d * (d + 1) := by
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_X_pow]
    nlinarith
  have hlt : (C ((p : ℤ) ^ (d + 1)) + C ((p : ℤ) ^ (d - 1)) * X ^ (d + 1)).natDegree <
      (X ^ (d * (d + 1)) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt (max_lt hlt1 hlt2)
  exact (monic_X_pow (d * (d + 1))).add_of_right (degree_lt_degree hlt)

/-- Degree of `exampleTwoPoly` when `2 ≤ d`. -/
theorem exampleTwoPoly_natDegree (p : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (exampleTwoPoly p d).natDegree = d * (d + 1) := by
  rw [exampleTwoPoly_def]
  have hlt : (C ((p : ℤ) ^ (d + 1)) + C ((p : ℤ) ^ (d - 1)) * X ^ (d + 1)).natDegree <
      d * (d + 1) := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [natDegree_C]; nlinarith
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; nlinarith)
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlt),
    natDegree_X_pow]

/-- Constant coefficient of `exampleTwoPoly` when `2 ≤ d`. -/
theorem exampleTwoPoly_coeff_zero (p : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (exampleTwoPoly p d).coeff 0 = (p : ℤ) ^ (d + 1) := by
  rw [exampleTwoPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  simp [show (0 : ℕ) ≠ d * (d + 1) by nlinarith]

/-- Degree-`(d + 1)` coefficient of `exampleTwoPoly` when `2 ≤ d`. -/
theorem exampleTwoPoly_coeff_d_add_one (p : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (exampleTwoPoly p d).coeff (d + 1) = (p : ℤ) ^ (d - 1) := by
  rw [exampleTwoPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  simp [show d + 1 ≠ d * (d + 1) by nlinarith]

/-- All coefficients of `exampleTwoPoly` away from `{0, d + 1, d * (d + 1)}` vanish. -/
theorem exampleTwoPoly_coeff_of_not_mem (p d j : ℕ) (hj0 : j ≠ 0) (hj1 : j ≠ d + 1)
    (hjn : j ≠ d * (d + 1)) : (exampleTwoPoly p d).coeff j = 0 := by
  rw [exampleTwoPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  simp [hj0, hj1, hjn]

/-- Verification of the primitivity, degree, secant slope, Newton index, slope-GCD, and slope-gap
identities for `exampleTwoPoly` over $\mathbb{Z}_{(p)}$ when $p$ is prime and $d \ge 2$. -/
theorem exampleTwo_thmTwo_hypotheses (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    let f := (exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p))
    let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
    let s : ℕ := d + 1
    f.IsPrimitive ∧ f.natDegree = d * (d + 1) ∧ f.coeff 0 ≠ 0 ∧ s < f.natDegree ∧
      Polynomial.newtonSlopeAt f v s = (-1 / ((d + 1 : ℕ) : ℚ) : ℚ) ∧
      Polynomial.newtonSlopeAt f v 0 = (-1 / (d : ℚ) : ℚ) ∧
      (∀ i < f.natDegree, i ≠ s →
        Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v s) ∧
      Polynomial.newtonIndex f v = Polynomial.newtonSlopeAt f v s ∧
      Polynomial.newtonSlopeGap f v s = (((d - 1) * (d + 1) : ℕ) : ℚ) ∧
      Polynomial.slopeGcd f v s = d - 1 ∧
      2 ≤ (d - 1) * (d + 1) ∧
      Polynomial.slopeGcd f v s ∣ (d - 1) * (d + 1) ∧
      Polynomial.slopeGcd f v s < (d - 1) * (d + 1) ∧
      (f.natDegree - s) / Polynomial.slopeGcd f v s = d + 1 ∧
      ((d - 1) * (d + 1)) / Polynomial.slopeGcd f v s = d + 1 := by
  have hp : Nat.Prime p := Fact.out
  let f₀ := exampleTwoPoly p d
  let f := f₀.map (algebraMap ℤ (ZLocal p))
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
  let s : ℕ := d + 1
  have hinj : Function.Injective (algebraMap ℤ (ZLocal p)) :=
    IsLocalization.injective (ZLocal p) (intPrimeIdeal p).primeCompl_le_nonZeroDivisors
  have hf_monic : f.Monic := (exampleTwoPoly_monic p hd).map (algebraMap ℤ (ZLocal p))
  have hf_prim : f.IsPrimitive := hf_monic.isPrimitive
  have hf_deg : f.natDegree = d * (d + 1) :=
    (natDegree_map_eq_of_injective hinj f₀).trans (exampleTwoPoly_natDegree p hd)
  have hs_lt : s < f.natDegree := by rw [hf_deg]; dsimp [s]; nlinarith
  have hc0 : f.coeff 0 = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (d + 1) * 1) := by
    rw [coeff_map, exampleTwoPoly_coeff_zero p hd, mul_one]
  have hcs : f.coeff s = algebraMap ℤ (ZLocal p) ((p : ℤ) ^ (d - 1) * 1) := by
    rw [coeff_map, exampleTwoPoly_coeff_d_add_one p hd, mul_one]
  have hlead : f.leadingCoeff = 1 := hf_monic.leadingCoeff
  have hf0_ne : f.coeff 0 ≠ 0 := by
    rw [hc0, mul_one]
    exact (map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
  have hp_ndvd1 : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have := Int.le_of_dvd one_pos h
    have := hp.two_le
    omega
  have hv0 : v (f.coeff 0) = ((d + 1 : ℕ) : ℤ) :=
    hc0 ▸ dvrIntAddVal_algebraMap_pow_mul p (d + 1) hp_ndvd1
  have hvs : v (f.coeff s) = ((d - 1 : ℕ) : ℤ) :=
    hcs ▸ dvrIntAddVal_algebraMap_pow_mul p (d - 1) hp_ndvd1
  have hvn : v f.leadingCoeff = (0 : ℤ) := by
    rw [hlead, v.map_one]; rfl
  have hsub_s : f.natDegree - s = (d - 1) * (d + 1) := by
    rw [hf_deg]
    dsimp [s]
    calc d * (d + 1) - (d + 1) = d * (d + 1) - 1 * (d + 1) := by rw [one_mul]
      _ = (d - 1) * (d + 1) := (Nat.sub_mul d 1 (d + 1)).symm
  have hms : Polynomial.newtonSlopeAt f v s = (-1 / ((d + 1 : ℕ) : ℚ) : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe hs_lt hvn hvs, hsub_s, WithBot.coe_eq_coe]
    have h1 : (((d - 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (((d + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  have hm0 : Polynomial.newtonSlopeAt f v 0 = (-1 / (d : ℚ) : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by omega) hvn hv0, hf_deg, Nat.sub_zero,
      WithBot.coe_eq_coe]
    have h1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (((d + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  have hmax : ∀ i < f.natDegree, i ≠ s →
      Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v s := by
    intro i hi hne
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hm0, hms, WithBot.coe_lt_coe]
      have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [neg_div, neg_div, neg_lt_neg_iff, one_div_lt_one_div hd1_pos hd_pos]
      push_cast
      linarith
    · have hci : f.coeff i = 0 := by
        rw [coeff_map, exampleTwoPoly_coeff_of_not_mem p d i hi0 hne (hf_deg ▸ hi).ne, map_zero]
      rw [Polynomial.newtonSlopeAt_of_coeff_eq_zero f v hci, hms]
      exact WithBot.bot_lt_coe _
  have hidx : Polynomial.newtonIndex f v = Polynomial.newtonSlopeAt f v s :=
    Polynomial.newtonIndex_eq_of_strict_max hs_lt hmax
  have hgap : Polynomial.newtonSlopeGap f v s = (((d - 1) * (d + 1) : ℕ) : ℚ) := by
    rw [Polynomial.newtonSlopeGap_eq_coe_int (by omega) hs_lt hv0 hvs hvn, hsub_s, hf_deg,
      WithBot.coe_eq_coe]
    have hd1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [hd1]
    ring
  have hgcd : Polynomial.slopeGcd f v s = d - 1 := by
    have hsub_sz : (f.natDegree : ℤ) - (s : ℤ) = (((d - 1) * (d + 1) : ℕ) : ℤ) := by
      rw [← Int.ofNat_sub hs_lt.le, hsub_s]
    rw [Polynomial.slopeGcd_eq_of_eq_coe hvs hvn, hsub_sz, sub_zero, Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_left (dvd_mul_right _ _)
  have hu_ge2 : 2 ≤ (d - 1) * (d + 1) := by nlinarith [show 1 ≤ d - 1 by omega]
  have hd_dvd_u : Polynomial.slopeGcd f v s ∣ (d - 1) * (d + 1) := by
    rw [hgcd]; exact dvd_mul_right _ _
  have hd_lt_u : Polynomial.slopeGcd f v s < (d - 1) * (d + 1) := by
    rw [hgcd]; nlinarith [show 1 ≤ d - 1 by omega]
  have hdiv_ns : (f.natDegree - s) / Polynomial.slopeGcd f v s = d + 1 := by
    rw [hsub_s, hgcd, Nat.mul_div_cancel_left _ (by omega)]
  have hdiv_u : ((d - 1) * (d + 1)) / Polynomial.slopeGcd f v s = d + 1 := by
    rw [hgcd, Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨hf_prim, hf_deg, hf0_ne, hs_lt, hms, hm0, hmax, hidx, hgap, hgcd,
    hu_ge2, hd_dvd_u, hd_lt_u, hdiv_ns, hdiv_u⟩

/-- Application of `Polynomial.theoremTwo` to `exampleTwoPoly` over $\mathbb{Z}_{(p)}$. -/
theorem exampleTwo_zLocal (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    let f := (exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p))
    Irreducible f ∨
      (∃ f₁ f₂ : (ZLocal p)[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
        d + 1 ∣ f₁.natDegree) ∨
      (∃ f₁ f₂ : (ZLocal p)[X], f = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        ∃ α₁ α₂ : ℕ, 1 ≤ α₁ ∧ α₁ ≤ d ∧ 1 ≤ α₂ ∧ α₂ ≤ d ∧ α₁ + α₂ = d + 1 ∧
          ((d + 1 : ℕ) : ℤ) ∣ (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) := by
  obtain ⟨hf_prim, hdeg, hf0, hs_lt, _, _, hmax, _, hgap, hgcd, hu_ge2, hd_dvd_u, hd_lt_u,
    hdiv_ns, hdiv_u⟩ := exampleTwo_thmTwo_hypotheses p hd
  have hcond : if d + 1 = 0 then
      Polynomial.slopeGcd ((exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p)))
        (IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)) 0 = 1
    else ∃ u : ℕ, 2 ≤ u ∧
      Polynomial.newtonSlopeGap ((exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p)))
        (IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)) (d + 1) = (u : ℚ) ∧
      Polynomial.slopeGcd ((exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p)))
        (IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)) (d + 1) ∣ u ∧
      Polynomial.slopeGcd ((exampleTwoPoly p d).map (algebraMap ℤ (ZLocal p)))
        (IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)) (d + 1) < u := by
    simp only [show d + 1 ≠ 0 by omega, ↓reduceIte]
    exact ⟨(d - 1) * (d + 1), hu_ge2, hgap, hd_dvd_u, hd_lt_u⟩
  rcases Polynomial.theoremTwo hf0 (by omega) hs_lt hmax hcond with
      hirr | ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg1⟩ |
      ⟨_, u', hgap', f₁, f₂, hmul, hf1, hf2, α₁, α₂, h1, h1u, h2, h2u, hsum, hdvd⟩
  · exact .inl hirr
  · refine .inr (.inl ⟨f₁, f₂, hmul, hnu1, hnu2, ?_⟩)
    rcases hdeg1 with h0 | hdvd1
    · rw [h0]; exact dvd_zero _
    · rwa [hdiv_ns] at hdvd1
  · have hu_eq : u' = (d - 1) * (d + 1) := by
      have hq : ((u' : ℚ) : WithBot ℚ) = (((d - 1) * (d + 1) : ℕ) : ℚ) := hgap'.symm.trans hgap
      exact_mod_cast WithBot.coe_eq_coe.mp hq
    subst hu_eq
    rw [hdiv_u] at h1u h2u hsum
    rw [hdiv_ns] at hdvd
    exact .inr (.inr ⟨f₁, f₂, hmul, hf1, hf2, α₁, α₂, h1, by omega, h2, by omega, hsum, hdvd⟩)

/-- For prime $p$ and $d \ge 2$, the monic polynomial
$p^{d+1} + p^{d-1} x^{d+1} + x^{d(d+1)} \in \mathbb{Z}[x]$ is either irreducible in
$\mathbb{Z}[x]$, or admits a proper non-unit factor in $\mathbb{Z}[x]$ whose degree is a
multiple of $d + 1$, or factors as $f_1 f_2$ in $\mathbb{Z}[x]$ with $1 \le \deg f_1, \deg f_2$
and $(d + 1) \mid (\alpha_2 \deg f_1 - \alpha_1 \deg f_2)$ for some
$\alpha_1, \alpha_2 \in \{1, \dots, d\}$ with $\alpha_1 + \alpha_2 = d + 1$. -/
theorem exampleTwo (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    let Y := exampleTwoPoly p d
    Irreducible Y ∨
      (∃ f₁ f₂ : ℤ[X], Y = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧ d + 1 ∣ f₁.natDegree) ∨
      (∃ f₁ f₂ : ℤ[X], Y = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        ∃ α₁ α₂ : ℕ, 1 ≤ α₁ ∧ α₁ ≤ d ∧ 1 ≤ α₂ ∧ α₂ ≤ d ∧ α₁ + α₂ = d + 1 ∧
          ((d + 1 : ℕ) : ℤ) ∣ (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) := by
  let Y := exampleTwoPoly p d
  have hY_monic : Y.Monic := exampleTwoPoly_monic p hd
  have hY_prim : Y.IsPrimitive := hY_monic.isPrimitive
  have hY_ne : Y ≠ 0 := hY_monic.ne_zero
  have hf_prim : (Y.map (algebraMap ℤ (ZLocal p))).IsPrimitive :=
    (exampleTwo_thmTwo_hypotheses p hd).1
  have hf0_ne := (exampleTwo_thmTwo_hypotheses p hd).2.2.1
  rcases exampleTwo_zLocal p hd with hirr | ⟨f₁, f₂, hmul, hnu1, hnu2, hdvd⟩ |
      ⟨f₁, f₂, hmul, hf1, hf2, α₁, α₂, h1, h1u, h2, h2u, hsum, hdvd⟩
  · exact .inl ((irreducible_int_iff_irreducible_zLocal p hY_prim hf_prim).mpr hirr)
  · have hf1_ne : f₁ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
    have hf2_ne : f₂ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
    have hf1_pos : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hC := eq_C_of_natDegree_eq_zero h0
      exact hnu1 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
        ⟨f₂, by conv_lhs => rw [hmul, hC]⟩))
    have hf2_pos : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hC := eq_C_of_natDegree_eq_zero h0
      exact hnu2 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
        ⟨f₁, by conv_lhs => rw [hmul, mul_comm, hC]⟩))
    obtain ⟨g₁, g₂, hmul_int, hdg₁, hdg₂⟩ :=
      exists_mul_eq_of_map_zLocal_eq_mul p hY_ne hf1_ne hf2_ne hmul
    have hng₁ : ¬ IsUnit g₁ := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    have hng₂ : ¬ IsUnit g₂ := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    exact .inr (.inl ⟨g₁, g₂, hmul_int, hng₁, hng₂, hdg₁ ▸ hdvd⟩)
  · have hf1_ne : f₁ ≠ 0 := ne_zero_of_natDegree_gt hf1
    have hf2_ne : f₂ ≠ 0 := ne_zero_of_natDegree_gt hf2
    obtain ⟨g₁, g₂, hmul_int, hdg₁, hdg₂⟩ :=
      exists_mul_eq_of_map_zLocal_eq_mul p hY_ne hf1_ne hf2_ne hmul
    exact .inr (.inr ⟨g₁, g₂, hmul_int, hdg₁ ▸ hf1, hdg₂ ▸ hf2,
      α₁, α₂, h1, h1u, h2, h2u, hsum, hdg₁ ▸ hdg₂ ▸ hdvd⟩)

end ExampleTwo

end Examples

end Papers.arxiv_2308_03046
