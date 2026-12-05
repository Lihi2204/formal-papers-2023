module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.RamanujanPsi11
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2303_17729.AuxiliarySeries
public import Papers.arxiv_2303_17729.BaxterEquations
public import Papers.arxiv_2303_17729.SpectralEquivalence
public import Papers.arxiv_2303_17729.UnilateralSeries
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rogers--Ramanujan-Type Bilateral Identities from Baxter's $TQ$-Equation

Formalizes Eqs. (20)–(23) and the $N = 1, S = 0$ Ramanujan ${}_1\psi_1$ specialization (Abstract
and line 222) of Sergey Sergeev's *Bethe Ansatz and Rogers-Ramanujan-type identities*
(`arXiv:2303.17729v1`):

1. **Bilateral $q$-hypergeometric identity** (Eq. 20): combining the unilateral expansions of
   `UnilateralSeries` with the Wronskian identities for $Q(x)$ yields the bilateral
   $\mathbb{Z}$-series evaluation in terms of the Wronskian $\Theta(x)$.
2. **Specialization $N = 1, S = 0, Q(x) = 1$ to Ramanujan's ${}_1\psi_1$ summation** (Abstract and
   line 222): recovers Ramanujan's bilateral ${}_1\psi_1$ identity and explicitly determines the
   theta normalization constant
   $\Theta_0 = (q; q)_\infty (\xi^2; q)_\infty /
     ((q \omega \xi; q)_\infty (q \xi / \omega; q)_\infty)$
   for $z_0 = \omega^{-1}$, extended globally to $\mathbb{C} \setminus \{0\}$ by analytic
   continuation.
3. **General bilateral $q$-difference system** (Eqs. 21–23): defines $\psi(x)$ and $W(x)$ and
   establishes both $q$-shift equations
   $\psi(x) = z \prod_k \frac{1 - x/a_k}{1 - x/b_k} \psi(q x)$ and
   $W(x) = z \frac{(-x)^N}{\prod_k a_k} W(q x)$.

## Main declarations

* `Papers.arxiv_2303_17729.bilateralSummand`: summand of the bilateral $q$-hypergeometric
  series of Eq. (20).
* `Papers.arxiv_2303_17729.bilateral_qHypergeometric_identity`,
  `Papers.arxiv_2303_17729.tsum_bilateral_qHypergeometric_identity`: bilateral $\mathbb{Z}$-sum
  identity Eq. (20).
* `Papers.arxiv_2303_17729.ramanujan_psi11_specialization_N1_S0`,
  `Papers.arxiv_2303_17729.wronskianTheta_N1_S0_eq`,
  `Papers.arxiv_2303_17729.ramanujan_psi11_eq_betheAnsatz_N1_S0`: $N = 1, S = 0, Q = 1$
  specialization to Ramanujan's ${}_1\psi_1$ summation, general $(a, b, q, z)$ parameter
  realization, and explicit evaluation of $\Theta_0$.
* `Papers.arxiv_2303_17729.generalBilateralSummand`,
  `Papers.arxiv_2303_17729.generalBilateralPsi`,
  `Papers.arxiv_2303_17729.generalBilateralPsi_qShift`,
  `Papers.arxiv_2303_17729.generalBilateralW`,
  `Papers.arxiv_2303_17729.generalBilateralPsi_eq_div`,
  `Papers.arxiv_2303_17729.generalBilateralW_qShift`: general bilateral series $\psi(x)$,
  pole-cleared function $W(x)$, division form, and $q$-difference equations Eqs. (21)–(23).
* `Papers.arxiv_2303_17729.bilateralSummand_eq_generalBilateralSummand`,
  `Papers.arxiv_2303_17729.generalBilateralW_specialization_eq`,
  `Papers.arxiv_2303_17729.generalBilateralW_specialization_theta_factorization`: termwise
  and $W(x)$ specializations of Eq. (21) to Eq. (20) and Jacobi $\theta$-product factorization
  of specialized $W(x)$.

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Abstract (lines 88–94) & line 222: `ramanujan_psi11_specialization_N1_S0`,
    `wronskianTheta_N1_S0_eq`, `ramanujan_psi11_eq_betheAnsatz_N1_S0`.
  * Eq. (`\label{RR}`), lines 217–221: `bilateralSummand`,
    `bilateral_qHypergeometric_identity`, `tsum_bilateral_qHypergeometric_identity`,
    `bilateralSummand_eq_generalBilateralSummand`, `generalBilateralW_specialization_eq`.
  * Eqs. (`\label{RRgen}`), (22), (23), lines 225–237: `generalBilateralSummand`,
    `generalBilateralPsi`, `generalBilateralPsi_qShift`, `generalBilateralW`,
    `generalBilateralPsi_eq_div`, `generalBilateralW_qShift`.
  * Line 238: `generalBilateralW_specialization_theta_factorization`.

Note: the negative-index half of Eq. (20) uses the repaired Eq. (19) from `UnilateralSeries`
(`hasSum_auxHPrime_qPochhammer`).
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Bilateral $q$-hypergeometric identity (Eq. 20) -/

/-- Summand of the bilateral $q$-hypergeometric series of Eq. (20) (`main.tex` lines 218–219):
\[
  \frac{(\omega q^S \xi^N)^n}{Q(q^{n-1} x) Q(q^n x)}
    \left(\frac{(x / \xi; q)_n}{(\xi x; q)_n}\right)^N \qquad (n \in \mathbb{Z}).
\] -/
noncomputable def bilateralSummand (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) (x : ℂ)
    (n : ℤ) : ℂ :=
  (ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ (n - 1) * x) * Q.eval (q ^ n * x)) *
    (qPochhammerInt (x / ξ) q n / qPochhammerInt (ξ * x) q n) ^ N

/-- Unapplied defining formula for `bilateralSummand`. -/
theorem bilateralSummand_def (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) (x : ℂ) :
    bilateralSummand Q q ξ ω N S x = fun n : ℤ ↦
      (ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ (n - 1) * x) * Q.eval (q ^ n * x)) *
        (qPochhammerInt (x / ξ) q n / qPochhammerInt (ξ * x) q n) ^ N := by
  rfl

/-- Evaluation of `bilateralSummand` at $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem bilateralSummand_apply (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) (x : ℂ) (n : ℤ) :
    bilateralSummand Q q ξ ω N S x n =
      (ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ (n - 1) * x) * Q.eval (q ^ n * x)) *
        (qPochhammerInt (x / ξ) q n / qPochhammerInt (ξ * x) q n) ^ N := by
  rfl

private lemma bilateralSummand_neg_add_one_eq {Q : Polynomial ℂ} {q ξ ω x : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hx : x ≠ 0) (hξ : ξ ≠ 0) (m : ℕ) :
    bilateralSummand Q q ξ ω N S x (-(m + 1 : ℤ)) =
      q ^ S / (x ^ S * x ^ S) *
        ((ω⁻¹ * q ^ S * ξ ^ N) ^ (m + 1) /
          (dualPoly Q S (q ^ (-((m + 1 : ℕ) : ℤ)) * (x / q)) *
            dualPoly Q S (q ^ (1 - ((m + 1 : ℕ) : ℤ)) * (x / q))) *
          (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
            TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) ^ N) := by
  rw [bilateralSummand_apply, qPochhammerInt_div_eq_psi11Ratio hq0]
  have hpsi : QCalculus.psi11Ratio (x / ξ) (ξ * x) q (-(m + 1 : ℤ)) =
      (ξ ^ 2) ^ (m + 1) *
        (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
          TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) := by
    rw [QCalculus.psi11Ratio_neg_add_one]
    have hprod_fac : ∀ c : ℂ, c ≠ 0 →
        (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - c)) =
          (-c) ^ (m + 1) * TauCeti.qPochhammer (q / c) q (m + 1) := fun c hc ↦ by
      have hconst : (-c) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (-c) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [TauCeti.qPochhammer_def, hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      field_simp [hc]
      ring
    rw [hprod_fac (ξ * x) (mul_ne_zero hξ hx), hprod_fac (x / ξ) (div_ne_zero hx hξ)]
    have harg1 : q / (ξ * x) = (ξ * (x / q))⁻¹ := by field_simp [hq0, hx, hξ]
    have harg2 : q / (x / ξ) = ξ / (x / q) := by field_simp [hq0, hx, hξ]
    rw [harg1, harg2]
    have hrat : (-(ξ * x)) ^ (m + 1) / (-(x / ξ)) ^ (m + 1) = (ξ ^ 2) ^ (m + 1) := by
      rw [← div_pow]; congr 1; field_simp [hx, hξ]
    rw [mul_div_mul_comm, hrat]
  rw [hpsi, mul_pow]
  have hz1 : q ^ (-(m + 1 : ℤ) - 1) * x = q ^ (-((m + 1 : ℕ) : ℤ)) * (x / q) := by
    rw [show (-(m + 1 : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) + -1 by omega, zpow_add₀ hq0, zpow_neg_one]
    ring
  have hz2 : q ^ (-(m + 1 : ℤ)) * x = q ^ (1 - ((m + 1 : ℕ) : ℤ)) * (x / q) := by
    rw [show (1 - ((m + 1 : ℕ) : ℤ)) = (-(m + 1 : ℤ)) - -1 by omega, zpow_sub₀ hq0, zpow_neg_one]
    field_simp [hq0]
  rw [hz1, hz2, dualPoly_apply, dualPoly_apply]
  set y1 : ℂ := q ^ (-((m + 1 : ℕ) : ℤ)) * (x / q)
  set y2 : ℂ := q ^ (1 - ((m + 1 : ℕ) : ℤ)) * (x / q)
  have hy1_pow : y1 ^ S * y2 ^ S =
      (q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ * (x ^ S * x ^ S) := by
    dsimp only [y1, y2]
    have he1 : q ^ (-((m + 1 : ℕ) : ℤ)) * (x / q) = (q⁻¹) ^ (m + 1) * q⁻¹ * x := by
      rw [zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv]; ring
    have he2 : q ^ (1 - ((m + 1 : ℕ) : ℤ)) * (x / q) = (q⁻¹) ^ (m + 1) * x := by
      rw [show (1 - ((m + 1 : ℕ) : ℤ)) = 1 + -((m + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ hq0, zpow_one, zpow_neg, zpow_natCast, inv_pow]
      field_simp [hq0]
    have hq_comm : (q⁻¹ ^ (m + 1)) ^ S = (q ^ S)⁻¹ ^ (m + 1) := by
      rw [← pow_mul, mul_comm (m + 1) S, pow_mul, inv_pow, ← inv_pow]
    rw [he1, he2, mul_pow, mul_pow, mul_pow, hq_comm, inv_pow q S]; ring
  have hy1S : y1 ^ S ≠ 0 :=
    pow_ne_zero S (mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hx hq0))
  have hy2S : y2 ^ S ≠ 0 :=
    pow_ne_zero S (mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero hx hq0))
  have hpow_main : (ω * q ^ S * ξ ^ N) ^ (-(m + 1 : ℤ)) * ((ξ ^ 2) ^ (m + 1)) ^ N =
      (ω⁻¹) ^ (m + 1) * (q ^ S)⁻¹ ^ (m + 1) * (ξ ^ N) ^ (m + 1) := by
    have hξ2 : ((ξ ^ 2) ^ (m + 1)) ^ N = (ξ ^ N) ^ (m + 1) * (ξ ^ N) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      mul_pow, mul_pow, mul_inv, mul_inv, inv_pow, inv_pow, hξ2]
    field_simp [pow_ne_zero (m + 1) (pow_ne_zero N hξ)]
  have hdiv_dual : (Q.eval y1 * Q.eval y2)⁻¹ =
      (y1 ^ S * y2 ^ S)⁻¹ * ((Q.eval y1 / y1 ^ S) * (Q.eval y2 / y2 ^ S))⁻¹ := by
    field_simp [hy1S, hy2S]
  rw [div_eq_mul_inv ((ω * q ^ S * ξ ^ N) ^ _),
    div_eq_mul_inv ((ω⁻¹ * q ^ S * ξ ^ N) ^ _), hdiv_dual, hy1_pow]
  have hqS : q ^ S ≠ 0 := pow_ne_zero S hq0
  have hinv_y : ((q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ * (x ^ S * x ^ S))⁻¹ =
      (q ^ S) ^ (m + 1) * (q ^ S) ^ (m + 1) * q ^ S * (x ^ S * x ^ S)⁻¹ := by
    rw [mul_inv, mul_inv, mul_inv, inv_pow, inv_inv, inv_inv]
  have hcancel : (q ^ S)⁻¹ ^ (m + 1) * (q ^ S) ^ (m + 1) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (m + 1) hqS)]
  calc (ω * q ^ S * ξ ^ N) ^ (-(m + 1 : ℤ)) *
          (((q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ ^ (m + 1) * (q ^ S)⁻¹ * (x ^ S * x ^ S))⁻¹ *
            (Q.eval y1 / y1 ^ S * (Q.eval y2 / y2 ^ S))⁻¹) *
          (((ξ ^ 2) ^ (m + 1)) ^ N *
            (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
              TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) ^ N)
      = ((ω * q ^ S * ξ ^ N) ^ (-(m + 1 : ℤ)) * ((ξ ^ 2) ^ (m + 1)) ^ N) *
          ((q ^ S) ^ (m + 1) * (q ^ S) ^ (m + 1) * q ^ S * (x ^ S * x ^ S)⁻¹ *
            (Q.eval y1 / y1 ^ S * (Q.eval y2 / y2 ^ S))⁻¹) *
          (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
            TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) ^ N := by rw [hinv_y]; ring
    _ = (q ^ S * (x ^ S * x ^ S)⁻¹) *
          ((ω⁻¹ ^ (m + 1) * ((q ^ S)⁻¹ ^ (m + 1) * (q ^ S) ^ (m + 1)) *
              (q ^ S) ^ (m + 1) * (ξ ^ N) ^ (m + 1)) *
            (Q.eval y1 / y1 ^ S * (Q.eval y2 / y2 ^ S))⁻¹ *
            (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
              TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) ^ N) := by rw [hpow_main]; ring
    _ = q ^ S / (x ^ S * x ^ S) *
          ((ω⁻¹ * q ^ S * ξ ^ N) ^ (m + 1) *
            (Q.eval y1 / y1 ^ S * (Q.eval y2 / y2 ^ S))⁻¹ *
            (TauCeti.qPochhammer ((ξ * (x / q))⁻¹) q (m + 1) /
              TauCeti.qPochhammer (ξ / (x / q)) q (m + 1)) ^ N) := by
          rw [hcancel, mul_one, mul_pow (ω⁻¹ * q ^ S) (ξ ^ N), mul_pow ω⁻¹ (q ^ S),
            div_eq_mul_inv (q ^ S) (x ^ S * x ^ S)]

/-- **Eq. (20)** (`HasSum` form, `\label{RR}`, `main.tex` lines 218–220): combining the unilateral
$q$-hypergeometric expansions of $H(x / q)$ and $H'(x)$ with the Wronskian decomposition of $Q(x)$
gives the bilateral $\mathbb{Z}$-sum identity
\[
  \sum_{n \in \mathbb{Z}} \frac{(\omega q^S \xi^N)^n}{Q(q^{n-1} x) Q(q^n x)}
    \left(\frac{(x / \xi; q)_n}{(\xi x; q)_n}\right)^N
  = \frac{(q / x)^S}{\kappa (1 - \omega q^S \xi^N)(1 - \omega^{-1} q^S \xi^N)}
      \frac{\Theta(x)}{(\xi x; q)_\infty^N (q \xi / x; q)_\infty^N}.
\] -/
theorem bilateral_qHypergeometric_identity {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hκ : Q.coeff S ≠ 0) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    {x : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1)
    (hQx : ∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0) :
    HasSum (bilateralSummand Q q ξ ω N S x)
      ((q / x) ^ S / (Q.coeff S * (1 - ω * q ^ S * ξ ^ N) * (1 - ω⁻¹ * q ^ S * ξ ^ N)) *
        (wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x /
          ((TauCeti.qPochhammerInf (ξ * x) q) ^ N *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N))) := by
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'
  have hQx_nat : ∀ n : ℕ, Q.eval (q ^ n * x) ≠ 0 := fun n ↦ by simpa using hQx n
  have hQx_div : Q.eval (x / q) ≠ 0 := by
    have hm1 := hQx (-1)
    rwa [zpow_neg_one, inv_mul_eq_div] at hm1
  have hQx0 : Q.eval x ≠ 0 := by simpa using hQx 0
  have hs_pos : HasSum (fun n : ℕ ↦ bilateralSummand Q q ξ ω N S x n)
      (auxH t N S q ξ ω (x / q) /
        ((1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) *
          (TauCeti.qPochhammerInf (ξ * x) q) ^ N)) := by
    refine (hasSum_auxH_qPochhammer hq0 hq1 hγ₀ hres (isTransferMatrix_iff.mp ht).2.2.1
      hQ0 hTQ hξ hξx_pos hQx_nat hQx_div).congr_fun fun n ↦ ?_
    simp
  have hxq : x / q ≠ 0 := div_ne_zero hx hq0
  have hξ_xq : ∀ n : ℕ, q ^ n * ξ / (x / q) ≠ 1 := fun n ↦ by
    have h := hξx_neg n
    rwa [pow_succ, show q ^ n * q * ξ / x = q ^ n * ξ / (x / q) by field_simp [hq0]] at h
  have hQ_xq : ∀ n : ℕ, Q.eval (q ^ (1 - (n : ℤ)) * (x / q)) ≠ 0 := fun n ↦ by
    have h := hQx (-(n : ℤ))
    rwa [show q ^ (1 - (n : ℤ)) * (x / q) = q ^ (-(n : ℤ)) * x by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_one]; field_simp [hq0]]
  have hs_prime_raw := hasSum_auxHPrime_qPochhammer hq0 hq1 hω hγ₀' hres' ht hQdeg hκ hTQ
    hxq hξ hξ_xq hQ_xq
  have hq_mul_xq : q * (x / q) = x := mul_div_cancel₀ x hq0
  have hξ_div_xq : ξ / (x / q) = q * ξ / x := by field_simp [hq0]
  rw [hq_mul_xq, hξ_div_xq] at hs_prime_raw
  have hs_shift := (hasSum_nat_add_iff' 1).mpr hs_prime_raw
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul,
    sub_zero, zpow_one, hq_mul_xq, TauCeti.qPochhammer_zero, div_self one_ne_zero,
    one_pow, mul_one] at hs_shift
  have hs_neg : HasSum (fun m : ℕ ↦ bilateralSummand Q q ξ ω N S x (-(m + 1 : ℤ)))
      (q ^ S / (x ^ S * x ^ S) *
        (auxHPrime t N S q ξ ω x /
          (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * dualPoly Q S x *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) -
          1 / (dualPoly Q S (x / q) * dualPoly Q S x))) := by
    refine (hs_shift.mul_left (q ^ S / (x ^ S * x ^ S))).congr_fun fun m ↦ ?_
    rw [← hξ_div_xq]
    exact bilateralSummand_neg_add_one_eq (Q := Q) (ω := ω) (N := N) (S := S) hq0 hx hξ m
  have hcomb := hs_pos.of_nat_of_neg_add_one hs_neg
  convert hcomb using 1
  have hw1 := wronskianHQ_eq hq0 hq1 hres (isTransferMatrix_iff.mp ht).2.2.1 hQ0 hTQ x
  have hw2 := wronskianHPrimeQPrime_eq hq0 hq1 hω ht hres' hQdeg hTQ hx
  rw [dualPoly_apply, dualPoly_apply] at hw2 ⊢
  have hp1_ne : (TauCeti.qPochhammerInf (ξ * x) q) ^ N ≠ 0 :=
    pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_pos k
      rwa [show ξ * x * q ^ k = ξ * q ^ k * x by ring])
  have hp2_ne : (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N ≠ 0 :=
    pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_neg k
      rwa [show q * ξ / x * q ^ k = q ^ (k + 1) * ξ / x by rw [pow_succ]; ring])
  have hd1 : 1 - ω * q ^ S * ξ ^ N ≠ 0 := one_sub_ne_zero_of_norm_lt_one hγ₀
  have hd2 : 1 - ω⁻¹ * q ^ S * ξ ^ N ≠ 0 := one_sub_ne_zero_of_norm_lt_one hγ₀'
  have hxS : x ^ S ≠ 0 := pow_ne_zero S hx
  have hqS : q ^ S ≠ 0 := pow_ne_zero S hq0
  have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  let P1 : ℂ := (1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N
  let P2 : ℂ := Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
    (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N
  have hP1_ne : P1 ≠ 0 := mul_ne_zero hd1 hp1_ne
  have hP2_ne : P2 ≠ 0 := mul_ne_zero (mul_ne_zero hκ hd2) hp2_ne
  have hP1_eq : P1 = auxH t N S q ξ ω (x / q) * Q.eval x -
      ω * q ^ S * (ξ - x) ^ N * auxH t N S q ξ ω x * Q.eval (x / q) := hw1.symm
  have hP2_eq : x ^ S * P2 =
      q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
        ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x := by
    have hm := congrArg (fun z : ℂ ↦ x ^ S * z) hw2.symm
    rw [div_pow] at hm
    calc x ^ S * P2
        = x ^ S * (auxHPrime t N S q ξ ω x * (Q.eval (x / q) / (x ^ S / q ^ S)) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              (Q.eval x / x ^ S)) := hm
      _ = auxHPrime t N S q ξ ω x * (x ^ S * (Q.eval (x / q) * q ^ S / x ^ S)) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) *
              (x ^ S * (Q.eval x / x ^ S)) := by
          rw [div_div_eq_mul_div]
          ring
      _ = q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) -
            ω⁻¹ * q ^ S * (ξ - q / x) ^ N * auxHPrime t N S q ξ ω (x / q) * Q.eval x := by
          rw [mul_div_cancel₀ _ hxS, mul_div_cancel₀ _ hxS]
          ring
  have hnum : auxH t N S q ξ ω (x / q) * Q.eval x * (x ^ S * P2) +
      q ^ S * auxHPrime t N S q ξ ω x * Q.eval (x / q) * P1 - P1 * (x ^ S * P2) =
      q ^ S * Q.eval x * Q.eval (x / q) *
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x := by
    rw [hP1_eq, hP2_eq, wronskianTheta_apply]
    linear_combination
      -(q ^ S * q ^ S * (ξ - x) ^ N * (ξ - q / x) ^ N * Q.eval x * Q.eval (x / q) *
        auxHPrime t N S q ξ ω (x / q) * auxH t N S q ξ ω x) * hω_inv
  have hlhs : (q / x) ^ S / (Q.coeff S * (1 - ω * q ^ S * ξ ^ N) * (1 - ω⁻¹ * q ^ S * ξ ^ N)) *
      (wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x /
        ((TauCeti.qPochhammerInf (ξ * x) q) ^ N *
          (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)) =
      (q ^ S * wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x) /
        (P1 * (x ^ S * P2)) := by
    dsimp only [P1, P2]
    rw [div_pow, div_mul_div_comm, div_mul_eq_mul_div, div_div]
    congr 1
    ring
  have hrhs1 : auxH t N S q ξ ω (x / q) /
      ((1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) =
      auxH t N S q ξ ω (x / q) / (Q.eval (x / q) * P1) := by
    dsimp only [P1]; congr 1; ring
  have hrhs2 : q ^ S / (x ^ S * x ^ S) *
      (auxHPrime t N S q ξ ω x /
          (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * (Q.eval x / x ^ S) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N) -
        1 / ((Q.eval (x / q) / (x / q) ^ S) * (Q.eval x / x ^ S))) =
      (q ^ S * auxHPrime t N S q ξ ω x) / (Q.eval x * (x ^ S * P2)) -
        1 / (Q.eval (x / q) * Q.eval x) := by
    have ht1 : q ^ S / (x ^ S * x ^ S) *
        (auxHPrime t N S q ξ ω x /
          (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * (Q.eval x / x ^ S) *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)) =
        (q ^ S * auxHPrime t N S q ξ ω x) / (Q.eval x * (x ^ S * P2)) := by
      rw [show Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * (Q.eval x / x ^ S) *
          (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N = (Q.eval x * P2) / x ^ S by
        dsimp only [P2]; ring, div_div_eq_mul_div, div_mul_div_comm]
      exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero hxS hxS) (mul_ne_zero hQx0 hP2_ne))
        (mul_ne_zero hQx0 (mul_ne_zero hxS hP2_ne))).mpr (by ring)
    have ht2 : q ^ S / (x ^ S * x ^ S) *
        (1 / ((Q.eval (x / q) / (x / q) ^ S) * (Q.eval x / x ^ S))) =
        1 / (Q.eval (x / q) * Q.eval x) := by
      have hden_prod : (Q.eval (x / q) / (x / q) ^ S) * (Q.eval x / x ^ S) =
          (Q.eval (x / q) * q ^ S * Q.eval x) / (x ^ S * x ^ S) := by
        rw [div_pow, div_div_eq_mul_div, div_mul_div_comm]
      rw [hden_prod, one_div_div, div_mul_div_comm]
      exact (div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hxS hxS) (mul_ne_zero (mul_ne_zero hQx_div hqS) hQx0))
        (mul_ne_zero hQx_div hQx0)).mpr (by ring)
    rw [mul_sub, ht1, ht2]
  rw [hlhs, hrhs1, hrhs2,
    div_sub_div _ _ (mul_ne_zero hQx0 (mul_ne_zero hxS hP2_ne)) (mul_ne_zero hQx_div hQx0),
    div_add_div _ _ (mul_ne_zero hQx_div hP1_ne)
      (mul_ne_zero (mul_ne_zero hQx0 (mul_ne_zero hxS hP2_ne)) (mul_ne_zero hQx_div hQx0))]
  exact (div_eq_div_iff (mul_ne_zero hP1_ne (mul_ne_zero hxS hP2_ne))
    (mul_ne_zero (mul_ne_zero hQx_div hP1_ne)
      (mul_ne_zero (mul_ne_zero hQx0 (mul_ne_zero hxS hP2_ne))
        (mul_ne_zero hQx_div hQx0)))).mpr
    (by linear_combination -(Q.eval x * Q.eval (x / q) * P1 * (x ^ S * P2)) * hnum)

/-- **Eq. (20)** (`tsum` form, `\label{RR}`, `main.tex` lines 218–220): `∑'` evaluation of the
bilateral $q$-hypergeometric series `bilateralSummand`. -/
theorem tsum_bilateral_qHypergeometric_identity {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hκ : Q.coeff S ≠ 0) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    {x : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1)
    (hQx : ∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0) :
    (∑' n : ℤ, bilateralSummand Q q ξ ω N S x n) =
      (q / x) ^ S / (Q.coeff S * (1 - ω * q ^ S * ξ ^ N) * (1 - ω⁻¹ * q ^ S * ξ ^ N)) *
        (wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x /
          ((TauCeti.qPochhammerInf (ξ * x) q) ^ N *
            (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N)) :=
  (bilateral_qHypergeometric_identity hq0 hq1 hω hγ₀ hγ₀' ht hQdeg hQ0 hκ hTQ
    hx hξ hξx_pos hξx_neg hQx).tsum_eq

/-! ### Specialization $N = 1, S = 0, Q(x) = 1$ to Ramanujan's ${}_1\psi_1$ summation -/

private lemma baxterTQ_N1_S0 (q ξ ω : ℂ) :
    IsTransferMatrix 1 0 q ξ ω (C (1 + ω * ξ) - C (ω + ξ) * X) ∧
      BaxterTQEquation (C (1 + ω * ξ) - C (ω + ξ) * X) 1 q ξ ω 1 0 := by
  have hTQ : BaxterTQEquation (C (1 + ω * ξ) - C (ω + ξ) * X) 1 q ξ ω 1 0 := by
    rw [baxterTQEquation_iff]; intro x
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, pow_one, pow_zero]; ring
  refine ⟨isTransferMatrix_iff.mpr ⟨le_rfl, ?_, by simp, ?_⟩, hTQ⟩
  · rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      (by rw [natDegree_neg]; exact (natDegree_C_mul_le _ X).trans (by simp)))
  · rw [coeff_sub, coeff_C, coeff_C_mul_X]; simp

/-- **Abstract & line 222 ($N = 1, S = 0, Q(x) = 1$ specialization to Ramanujan's ${}_1\psi_1$
summation)**: for $t(x) = (1 + \omega \xi) - (\omega + \xi) x$ and $Q(x) = 1$, the bilateral
series `bilateralSummand 1 q ξ ω 1 0 x` coincides termwise with Ramanujan's ${}_1\psi_1$ series
$\sum_{n \in \mathbb{Z}} \frac{(x / \xi; q)_n}{(\xi x; q)_n} (\omega \xi)^n$, sums to
\[
  \frac{(\omega x; q)_\infty (q / (\omega x); q)_\infty (q; q)_\infty (\xi^2; q)_\infty}
       {(\omega \xi; q)_\infty (\xi / \omega; q)_\infty (\xi x; q)_\infty (q \xi / x; q)_\infty},
\]
and evaluates the Wronskian $\Theta(x)$ with explicit normalization constant
$\Theta_0 = (q; q)_\infty (\xi^2; q)_\infty /
  \bigl((q \omega \xi; q)_\infty (q \xi / \omega; q)_\infty\bigr)$
at the single Bethe/theta root $z_0 = \omega^{-1}$. -/
theorem ramanujan_psi11_specialization_N1_S0 {q ξ ω x : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hξ : ξ ≠ 0)
    (hγ₀ : ‖ω * ξ‖ < 1) (hγ₀' : ‖ω⁻¹ * ξ‖ < 1) (hx : x ≠ 0)
    (hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1) :
    let t := C (1 + ω * ξ) - C (ω + ξ) * X
    (∀ n : ℤ, bilateralSummand 1 q ξ ω 1 0 x n =
        QCalculus.psi11Ratio (x / ξ) (ξ * x) q n * (ω * ξ) ^ n) ∧
      HasSum (bilateralSummand 1 q ξ ω 1 0 x)
        (TauCeti.qPochhammerInf (ω * x) q * TauCeti.qPochhammerInf (q / (ω * x)) q *
          TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
        (TauCeti.qPochhammerInf (ω * ξ) q * TauCeti.qPochhammerInf (ξ / ω) q *
          TauCeti.qPochhammerInf (ξ * x) q * TauCeti.qPochhammerInf (q * ξ / x) q)) ∧
      wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
          (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
          TauCeti.qTheta q (x / ω⁻¹) := by
  intro t
  have hterm : ∀ n : ℤ, bilateralSummand 1 q ξ ω 1 0 x n =
      QCalculus.psi11Ratio (x / ξ) (ξ * x) q n * (ω * ξ) ^ n := fun n ↦ by
    rw [bilateralSummand_apply, qPochhammerInt_div_eq_psi11Ratio hq0]; simp [mul_comm]
  have ha0 : x / ξ ≠ 0 := div_ne_zero hx hξ
  have hbz : ‖ξ * x‖ < ‖(x / ξ) * (ω * ξ)‖ := by
    rw [show (x / ξ) * (ω * ξ) = ω * x by field_simp [hξ],
      show ξ * x = (ω⁻¹ * ξ) * (ω * x) by field_simp [hω], norm_mul]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right hγ₀' (norm_pos_iff.mpr (mul_ne_zero hω hx))
  have hb_inf : TauCeti.qPochhammerInf (ξ * x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_pos k; rwa [show ξ * x * q ^ k = ξ * q ^ k * x by ring]
  have hqa_eq : q / (x / ξ) = q * ξ / x := by field_simp [hx, hξ]
  have hqa_inf' : TauCeti.qPochhammerInf (q * ξ / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_neg k
      rwa [show q * ξ / x * q ^ k = q ^ (k + 1) * ξ / x by rw [pow_succ]; ring]
  have hpsi_sum :=
    QCalculus.hasSum_ramanujan_psi11 hq0 hq1 ha0 hbz hγ₀ hb_inf (hqa_eq.symm ▸ hqa_inf')
  rw [show x / ξ * (ω * ξ) = ω * x by field_simp [hξ],
    show ξ * x / (x / ξ) = ξ ^ 2 by field_simp [hx, hξ],
    show ξ * x / (ω * x) = ξ / ω by field_simp [hx, hω], hqa_eq] at hpsi_sum
  have hs_ramanujan : HasSum (bilateralSummand 1 q ξ ω 1 0 x)
      (TauCeti.qPochhammerInf (ω * x) q * TauCeti.qPochhammerInf (q / (ω * x)) q *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
      (TauCeti.qPochhammerInf (ω * ξ) q * TauCeti.qPochhammerInf (ξ / ω) q *
        TauCeti.qPochhammerInf (ξ * x) q * TauCeti.qPochhammerInf (q * ξ / x) q)) :=
    hpsi_sum.congr_fun fun n ↦ hterm n
  obtain ⟨ht_mat, hTQ⟩ := baxterTQ_N1_S0 q ξ ω
  have hγ₀_10 : ‖ω * q ^ 0 * ξ ^ 1‖ < 1 := by rwa [pow_zero, mul_one, pow_one]
  have hγ₀'_10 : ‖ω⁻¹ * q ^ 0 * ξ ^ 1‖ < 1 := by rwa [pow_zero, mul_one, pow_one]
  have hs_baxter := bilateral_qHypergeometric_identity hq0 hq1 hω hγ₀_10 hγ₀'_10 ht_mat
    (by simp : (1 : Polynomial ℂ).natDegree ≤ 0) (by simp) (by simp) hTQ hx hξ
    hξx_pos hξx_neg (fun _ ↦ by simp)
  have heq_sums := hs_baxter.unique hs_ramanujan
  simp only [pow_zero, pow_one, coeff_one, ↓reduceIte, one_mul, mul_one] at heq_sums
  have hshift1 : TauCeti.qPochhammerInf (ω * ξ) q =
      (1 - ω * ξ) * TauCeti.qPochhammerInf (q * ω * ξ) q := by
    simpa [show ω * ξ * q = q * ω * ξ by ring] using
      TauCeti.qPochhammerInf_eq_mul_shift hq1 (ω * ξ)
  have hshift2 : TauCeti.qPochhammerInf (ξ / ω) q =
      (1 - ω⁻¹ * ξ) * TauCeti.qPochhammerInf (q * ξ / ω) q := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ / ω)
    rwa [show 1 - ξ / ω = 1 - ω⁻¹ * ξ by ring, show ξ / ω * q = q * ξ / ω by ring] at hs
  have htheta_eq : TauCeti.qTheta q (x / ω⁻¹) =
      TauCeti.qPochhammerInf (ω * x) q * TauCeti.qPochhammerInf (q / (ω * x)) q := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1 (x / ω⁻¹),
      show x / ω⁻¹ = ω * x by field_simp [hω], show q * (ω * x)⁻¹ = q / (ω * x) by ring]
  have hd1 : 1 - ω * ξ ≠ 0 := one_sub_ne_zero_of_norm_lt_one hγ₀
  have hd2 : 1 - ω⁻¹ * ξ ≠ 0 := one_sub_ne_zero_of_norm_lt_one hγ₀'
  have hΘ_eq : wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
        (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
        TauCeti.qTheta q (x / ω⁻¹) := by
    rw [hshift1, hshift2, ← htheta_eq] at heq_sums
    set P_inf : ℂ := TauCeti.qPochhammerInf (ξ * x) q * TauCeti.qPochhammerInf (q * ξ / x) q
    set D_ω : ℂ := (1 - ω * ξ) * (1 - ω⁻¹ * ξ)
    have hDP_ne : D_ω * P_inf ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero hb_inf hqa_inf')
    have hlhs_simp : 1 / ((1 - ω * ξ) * (1 - ω⁻¹ * ξ)) *
        (wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x / P_inf) =
        wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x / (D_ω * P_inf) := by
      change 1 / D_ω * _ = _; rw [div_mul_div_comm, one_mul]
    have hrhs_simp : TauCeti.qTheta q (x / ω⁻¹) * TauCeti.qPochhammerInf q q *
          TauCeti.qPochhammerInf (ξ ^ 2) q /
        (((1 - ω * ξ) * TauCeti.qPochhammerInf (q * ω * ξ) q) *
          ((1 - ω⁻¹ * ξ) * TauCeti.qPochhammerInf (q * ξ / ω) q) *
          TauCeti.qPochhammerInf (ξ * x) q * TauCeti.qPochhammerInf (q * ξ / x) q) =
        ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
          (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
          TauCeti.qTheta q (x / ω⁻¹)) / (D_ω * P_inf) := by
      dsimp only [D_ω, P_inf]; rw [div_mul_eq_mul_div, div_div]; congr 1 <;> ring
    have heq' : wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x /
        (D_ω * P_inf) = ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
          (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
          TauCeti.qTheta q (x / ω⁻¹)) / (D_ω * P_inf) := by
      rw [← hlhs_simp, ← hrhs_simp]; exact heq_sums
    have hmul_eq := congrArg (fun z : ℂ ↦ z * (D_ω * P_inf)) heq'
    rwa [div_mul_cancel₀ _ hDP_ne, div_mul_cancel₀ _ hDP_ne] at hmul_eq
  exact ⟨hterm, hs_ramanujan, hΘ_eq⟩

/-- Global evaluation of the $N = 1, S = 0$ Wronskian $\Theta(x)$ across all $x \in \mathbb{C}
\setminus \{0\}$ (including removable poles of the bilateral summand) by analytic continuation
from `ramanujan_psi11_specialization_N1_S0`. -/
theorem wronskianTheta_N1_S0_eq {q ξ ω x : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hξ : ξ ≠ 0)
    (hγ₀ : ‖ω * ξ‖ < 1) (hγ₀' : ‖ω⁻¹ * ξ‖ < 1) (hx : x ≠ 0) :
    let t := C (1 + ω * ξ) - C (ω + ξ) * X
    wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
        (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
        TauCeti.qTheta q (x / ω⁻¹) := by
  intro t
  have hξ_lt : ‖ξ‖ < 1 := by
    have hsq : ‖ξ‖ ^ 2 < 1 := by
      rw [← norm_pow, show ξ ^ 2 = (ω * ξ) * (ω⁻¹ * ξ) by field_simp [hω], norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hγ₀.le).trans_lt hγ₀'
    nlinarith [norm_nonneg ξ]
  have hγ₀_10 : ‖ω * q ^ 0 * ξ ^ 1‖ < 1 := by rwa [pow_zero, mul_one, pow_one]
  have hγ₀'_10 : ‖ω⁻¹ * q ^ 0 * ξ ^ 1‖ < 1 := by rwa [pow_zero, mul_one, pow_one]
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀_10
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'_10
  let Θ₀ : ℂ := TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
    (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)
  have hL : AnalyticOnNhd ℂ
      (wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0) {0}ᶜ :=
    (differentiableOn_wronskianTheta t 1 0 hq0 hq1 hres hres').analyticOnNhd
      isOpen_compl_singleton
  have hR : AnalyticOnNhd ℂ (fun y : ℂ ↦ Θ₀ * TauCeti.qTheta q (y / ω⁻¹)) {0}ᶜ := by
    have hθ : DifferentiableOn ℂ (fun y : ℂ ↦ TauCeti.qTheta q (y / ω⁻¹)) {0}ᶜ :=
      (TauCeti.differentiableOn_qTheta hq1).comp (differentiableOn_id.div_const ω⁻¹)
        fun y hy ↦ div_ne_zero hy (inv_ne_zero hω)
    exact ((differentiableOn_const Θ₀).mul hθ).analyticOnNhd isOpen_compl_singleton
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Complex.basisOneI.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_fin]; norm_num
  have hpre : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : ℂ)).isPreconnected
  let U : Set ℂ := {y : ℂ | ‖q * ξ‖ < ‖y‖ ∧ ‖ξ * y‖ < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (continuous_const.mul continuous_id).norm continuous_const)
  have h1U : (1 : ℂ) ∈ U := by
    refine ⟨?_, by simpa using hξ_lt⟩
    rw [norm_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt hξ_lt
  have hev : wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 =ᶠ[𝓝 1]
      fun y : ℂ ↦ Θ₀ * TauCeti.qTheta q (y / ω⁻¹) := by
    filter_upwards [hU_open.mem_nhds h1U] with y ⟨hy1, hy2⟩
    have hy0 : y ≠ 0 := norm_pos_iff.mp ((norm_nonneg (q * ξ)).trans_lt hy1)
    have hy_pos : ∀ n : ℕ, ξ * q ^ n * y ≠ 1 := fun n h1 ↦ by
      have hlt : ‖ξ * q ^ n * y‖ < 1 := by
        rw [show ξ * q ^ n * y = (ξ * y) * q ^ n by ring, norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hy2
      rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hy_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / y ≠ 1 := fun n h1 ↦ by
      have hlt : ‖q ^ (n + 1) * ξ / y‖ < 1 := by
        rw [pow_succ', show q * q ^ n * ξ / y = (q * ξ / y) * q ^ n by ring,
          norm_mul, norm_div, norm_pow]
        exact (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt
          ((div_lt_one (norm_pos_iff.mpr hy0)).mpr hy1)
      rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
    exact (ramanujan_psi11_specialization_N1_S0 hq0 hq1 hω hξ hγ₀ hγ₀' hy0 hy_pos hy_neg).2.2
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hpre
    (one_ne_zero : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ)) hev hx

/-! ### General bilateral $q$-difference equations for $\psi(x)$ and $W(x)$ (Eqs. 21–23) -/

/-- Summand of the general bilateral basic hypergeometric series of Eq. (21) (`\label{RRgen}`,
`main.tex` line 227):
$z^n f(q^n x) \prod_{k=0}^{N-1} \frac{(x / a_k; q)_n}{(x / b_k; q)_n}$. -/
noncomputable def generalBilateralSummand (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) (n : ℤ) : ℂ :=
  z ^ n * f (q ^ n * x) *
    ∏ k : Fin N, (qPochhammerInt (x / a k) q n / qPochhammerInt (x / b k) q n)

/-- Unapplied defining formula for `generalBilateralSummand`. -/
theorem generalBilateralSummand_def (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) :
    generalBilateralSummand f q z a b x = fun n : ℤ ↦
      z ^ n * f (q ^ n * x) *
        ∏ k : Fin N, (qPochhammerInt (x / a k) q n / qPochhammerInt (x / b k) q n) := by
  rfl

/-- Evaluation of `generalBilateralSummand` at $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalBilateralSummand_apply (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) (n : ℤ) :
    generalBilateralSummand f q z a b x n =
      z ^ n * f (q ^ n * x) *
        ∏ k : Fin N, (qPochhammerInt (x / a k) q n / qPochhammerInt (x / b k) q n) := by
  rfl

/-- **Eq. (21)** (`\label{RRgen}`, `main.tex` lines 226–227): the general bilateral series
$\psi(x) = \sum_{n \in \mathbb{Z}} z^n f(q^n x)
  \prod_{k=0}^{N-1} \frac{(x / a_k; q)_n}{(x / b_k; q)_n}$. -/
noncomputable def generalBilateralPsi (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℤ, generalBilateralSummand f q z a b x n

/-- Unapplied defining series expansion of `generalBilateralPsi`. -/
theorem generalBilateralPsi_def (f : ℂ → ℂ) (q z : ℂ) {N : ℕ} (a b : Fin N → ℂ) :
    generalBilateralPsi f q z a b =
      fun x : ℂ ↦ ∑' n : ℤ, generalBilateralSummand f q z a b x n := by
  rfl

/-- Evaluation of `generalBilateralPsi` at $x \in \mathbb{C}$. -/
@[simp]
theorem generalBilateralPsi_apply (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) :
    generalBilateralPsi f q z a b x =
      ∑' n : ℤ, z ^ n * f (q ^ n * x) *
        ∏ k : Fin N, (qPochhammerInt (x / a k) q n / qPochhammerInt (x / b k) q n) := by
  rfl

/-- **Eq. (22)** (`main.tex` line 232): $q$-difference equation for `generalBilateralPsi`,
$\psi(x) = z \bigl(\prod_{k=0}^{N-1} \frac{1 - x / a_k}{1 - x / b_k}\bigr) \psi(q x)$,
obtained by reindexing $n \mapsto m + 1$ in the bilateral $\mathbb{Z}$-sum. -/
theorem generalBilateralPsi_qShift (f : ℂ → ℂ) {q z : ℂ} (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    {N : ℕ} {a b : Fin N → ℂ} {x : ℂ}
    (ha : ∀ k : Fin N, 1 - x / a k ≠ 0) (hb : ∀ k : Fin N, 1 - x / b k ≠ 0)
    (hsum : Summable (generalBilateralSummand f q z a b (q * x))) :
    generalBilateralPsi f q z a b x =
      z * (∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))) *
        generalBilateralPsi f q z a b (q * x) := by
  let c : ℂ := z * ∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))
  have hshift_term : ∀ m : ℤ, generalBilateralSummand f q z a b x (m + 1) =
      c * generalBilateralSummand f q z a b (q * x) m := fun m ↦ by
    dsimp only [generalBilateralSummand, c]
    have hqm : q ^ (m + 1) * x = q ^ m * (q * x) := by rw [zpow_add_one₀ hq0]; ring
    have hzm : z ^ (m + 1) = z * z ^ m := by rw [zpow_add_one₀ hz0]; ring
    have hprod : (∏ k : Fin N,
          (qPochhammerInt (x / a k) q (m + 1) / qPochhammerInt (x / b k) q (m + 1))) =
        (∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))) *
          ∏ k : Fin N,
            (qPochhammerInt (q * x / a k) q m / qPochhammerInt (q * x / b k) q m) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [qPochhammerInt_add_one_eq_mul_shift hq0 (ha k) m,
        qPochhammerInt_add_one_eq_mul_shift hq0 (hb k) m,
        show q * (x / a k) = q * x / a k by ring,
        show q * (x / b k) = q * x / b k by ring, mul_div_mul_comm]
    rw [hzm, hqm, hprod]; ring
  have hs_shifted : HasSum (fun m : ℤ ↦ generalBilateralSummand f q z a b x (m + 1))
      (c * generalBilateralPsi f q z a b (q * x)) :=
    (hsum.hasSum.mul_left c).congr_fun fun m ↦ hshift_term m
  have hs_x : HasSum (generalBilateralSummand f q z a b x)
      (c * generalBilateralPsi f q z a b (q * x)) :=
    ((Equiv.addRight (1 : ℤ)).hasSum_iff).mp hs_shifted
  exact hs_x.tsum_eq

/-- **Eq. (21)** (`\label{RRgen}`, `main.tex` line 228): the pole-cleared function
$W(x) = \psi(x) \prod_{k=0}^{N-1} (x / b_k; q)_\infty (q a_k / x; q)_\infty$. -/
noncomputable def generalBilateralW (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) : ℂ :=
  generalBilateralPsi f q z a b x *
    ∏ k : Fin N,
      (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q)

/-- Unapplied defining formula for `generalBilateralW`. -/
theorem generalBilateralW_def (f : ℂ → ℂ) (q z : ℂ) {N : ℕ} (a b : Fin N → ℂ) :
    generalBilateralW f q z a b = fun x : ℂ ↦
      generalBilateralPsi f q z a b x *
        ∏ k : Fin N,
          (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q) := by
  rfl

/-- Factorization of `generalBilateralW` as `generalBilateralPsi` times its $q$-Pochhammer
denominator product. -/
theorem generalBilateralW_eq_mul (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) :
    generalBilateralW f q z a b x =
      generalBilateralPsi f q z a b x *
        ∏ k : Fin N,
          (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q) := by
  rfl

/-- Fully expanded evaluation of `generalBilateralW` at $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem generalBilateralW_apply (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ) :
    generalBilateralW f q z a b x =
      (∑' n : ℤ, z ^ n * f (q ^ n * x) *
          ∏ k : Fin N, (qPochhammerInt (x / a k) q n / qPochhammerInt (x / b k) q n)) *
        ∏ k : Fin N,
          (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q) := by
  rfl

/-- **Eq. (23)** (`main.tex` line 236): theta-type $q$-difference equation for `generalBilateralW`,
$W(x) = z \frac{(-x)^N}{\prod_{k=0}^{N-1} a_k} W(q x)$. -/
theorem generalBilateralW_qShift (f : ℂ → ℂ) {q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) {N : ℕ} {a b : Fin N → ℂ} {x : ℂ} (hx : x ≠ 0)
    (ha0 : ∀ k : Fin N, a k ≠ 0) (ha : ∀ k : Fin N, 1 - x / a k ≠ 0)
    (hb : ∀ k : Fin N, 1 - x / b k ≠ 0)
    (hsum : Summable (generalBilateralSummand f q z a b (q * x))) :
    generalBilateralW f q z a b x =
      z * ((-x) ^ N / ∏ k : Fin N, a k) * generalBilateralW f q z a b (q * x) := by
  rw [generalBilateralW_eq_mul, generalBilateralW_eq_mul,
    generalBilateralPsi_qShift f hq0 hz0 ha hb hsum]
  have hfactor : (∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))) *
      (∏ k : Fin N,
        (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q)) =
      ((-x) ^ N / ∏ k : Fin N, a k) *
        ∏ k : Fin N, (TauCeti.qPochhammerInf (q * x / b k) q *
          TauCeti.qPochhammerInf (q * a k / (q * x)) q) := by
    have hpow_prod : (-x) ^ N / (∏ k : Fin N, a k) = ∏ k : Fin N, (-x / a k) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_mul_distrib, hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsb := TauCeti.qPochhammerInf_eq_mul_shift hq1 (x / b k)
    rw [show x / b k * q = q * x / b k by ring] at hsb
    have hsa := TauCeti.qPochhammerInf_eq_mul_shift hq1 (a k / x)
    rw [show a k / x * q = q * a k / x by ring] at hsa
    rw [hsb, show q * a k / (q * x) = a k / x by field_simp [hq0, hx], hsa,
      show 1 - x / a k = (-x / a k) * (1 - a k / x) by field_simp [hx, ha0 k]; ring]
    have hb_ne : 1 - x / b k ≠ 0 := hb k
    field_simp [hb_ne]
  calc z * (∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))) *
          generalBilateralPsi f q z a b (q * x) *
          ∏ k : Fin N,
            (TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q)
      = z * generalBilateralPsi f q z a b (q * x) *
          ((∏ k : Fin N, ((1 - x / a k) / (1 - x / b k))) *
            ∏ k : Fin N,
              (TauCeti.qPochhammerInf (x / b k) q *
                TauCeti.qPochhammerInf (q * a k / x) q)) := by ring
    _ = z * generalBilateralPsi f q z a b (q * x) *
          (((-x) ^ N / ∏ k : Fin N, a k) *
            ∏ k : Fin N, (TauCeti.qPochhammerInf (q * x / b k) q *
              TauCeti.qPochhammerInf (q * a k / (q * x)) q)) := by rw [hfactor]
    _ = z * ((-x) ^ N / ∏ k : Fin N, a k) *
          (generalBilateralPsi f q z a b (q * x) *
            ∏ k : Fin N, (TauCeti.qPochhammerInf (q * x / b k) q *
              TauCeti.qPochhammerInf (q * a k / (q * x)) q)) := by ring

/-- Division form of Eq. (21) (`\label{RRgen}`, `main.tex` line 228):
\[
  \psi(x) = \frac{W(x)}{\prod_{k=0}^{N-1} (x / b_k; q)_\infty (q a_k / x; q)_\infty}
\]
whenever the denominator product is nonzero. -/
theorem generalBilateralPsi_eq_div (f : ℂ → ℂ) (q z : ℂ) {N : ℕ}
    (a b : Fin N → ℂ) (x : ℂ)
    (hden : (∏ k : Fin N,
      (TauCeti.qPochhammerInf (x / b k) q *
        TauCeti.qPochhammerInf (q * a k / x) q)) ≠ 0) :
    generalBilateralPsi f q z a b x =
      generalBilateralW f q z a b x /
        ∏ k : Fin N,
          (TauCeti.qPochhammerInf (x / b k) q *
            TauCeti.qPochhammerInf (q * a k / x) q) := by
  rw [generalBilateralW_eq_mul, mul_div_cancel_right₀ _ hden]

/-- For $q \ne 0$, termwise specialization of `generalBilateralSummand` (`\label{RRgen}`,
`main.tex` line 227) to `bilateralSummand` (`\label{RR}`, `main.tex` line 218) via
$z = \omega q^S \xi^N$, $f(y) = (Q(y/q) Q(y))^{-1}$, $a_k = \xi$, and $b_k = \xi^{-1}$. -/
theorem bilateralSummand_eq_generalBilateralSummand (Q : Polynomial ℂ) {q : ℂ}
    (hq0 : q ≠ 0) (ξ ω : ℂ) (N S : ℕ) (x : ℂ) (n : ℤ) :
    bilateralSummand Q q ξ ω N S x n =
      generalBilateralSummand (fun y : ℂ ↦ (Q.eval (y / q) * Q.eval y)⁻¹) q
        (ω * q ^ S * ξ ^ N) (fun _ : Fin N ↦ ξ) (fun _ : Fin N ↦ ξ⁻¹) x n := by
  simp only [bilateralSummand_apply, generalBilateralSummand_apply]
  have hq : q ^ n * x / q = q ^ (n - 1) * x := by
    rw [div_eq_mul_inv, mul_right_comm, ← zpow_sub_one₀ hq0 n]
  have hξ : x / ξ⁻¹ = ξ * x := by rw [div_inv_eq_mul, mul_comm]
  rw [hq, hξ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_eq_mul_inv]

/-- Specialization of `generalBilateralW` (`\label{RRgen}`, `main.tex` line 228) under the
parameters of Eq. (20) (`\label{RR}`), identifying $W(x)$ with the scalar multiple
$\frac{(q / x)^S}{\kappa (1 - \omega q^S \xi^N)(1 - \omega^{-1} q^S \xi^N)} \Theta(x)$
of the Wronskian $\Theta(x)$. -/
theorem generalBilateralW_specialization_eq {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hκ : Q.coeff S ≠ 0) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    {x : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1)
    (hQx : ∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0) :
    generalBilateralW (fun y : ℂ ↦ (Q.eval (y / q) * Q.eval y)⁻¹) q
        (ω * q ^ S * ξ ^ N) (fun _ : Fin N ↦ ξ) (fun _ : Fin N ↦ ξ⁻¹) x =
      (q / x) ^ S / (Q.coeff S * (1 - ω * q ^ S * ξ ^ N) * (1 - ω⁻¹ * q ^ S * ξ ^ N)) *
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x := by
  have hpsi :
      generalBilateralPsi (fun y : ℂ ↦ (Q.eval (y / q) * Q.eval y)⁻¹) q
          (ω * q ^ S * ξ ^ N) (fun _ : Fin N ↦ ξ) (fun _ : Fin N ↦ ξ⁻¹) x =
        ∑' n : ℤ, bilateralSummand Q q ξ ω N S x n := by
    rw [generalBilateralPsi_def]
    exact tsum_congr fun n ↦ (bilateralSummand_eq_generalBilateralSummand Q hq0 ξ ω N S x n).symm
  have htsum := tsum_bilateral_qHypergeometric_identity hq0 hq1 hω hγ₀ hγ₀' ht hQdeg hQ0
    hκ hTQ hx hξ hξx_pos hξx_neg hQx
  have hprod :
      (∏ _k : Fin N,
        (TauCeti.qPochhammerInf (x / ξ⁻¹) q * TauCeti.qPochhammerInf (q * ξ / x) q)) =
      (TauCeti.qPochhammerInf (ξ * x) q) ^ N * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N := by
    rw [show x / ξ⁻¹ = ξ * x by rw [div_inv_eq_mul, mul_comm],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have hp1_ne : (TauCeti.qPochhammerInf (ξ * x) q) ^ N ≠ 0 :=
    pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_pos k
      rwa [show ξ * x * q ^ k = ξ * q ^ k * x by ring])
  have hp2_ne : (TauCeti.qPochhammerInf (q * ξ / x) q) ^ N ≠ 0 :=
    pow_ne_zero N (TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx_neg k
      rwa [show q * ξ / x * q ^ k = q ^ (k + 1) * ξ / x by rw [pow_succ]; ring])
  rw [generalBilateralW_eq_mul, hpsi, htsum, hprod, mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero hp1_ne hp2_ne)]

/-- Theta-function factorization of the specialized pole-cleared function $W(x)$ (`main.tex`
line 238): under the Bethe-Ansatz / Baxter $TQ$-specialization of Eq. (21) to Eq. (20), when
$N \ge 1$ and $\Theta \not\equiv 0$, $W(x)$ factors explicitly in terms of the Jacobi
$\theta$-product $\Theta_0 \prod_{k=0}^{N-1} \theta_q(x / z_k)$ with
$\prod_{k=0}^{N-1} z_k = \omega^{-1}$. -/
theorem generalBilateralW_specialization_theta_factorization {t Q : Polynomial ℂ} {q ξ ω : ℂ}
    {N S : ℕ} (hN : 1 ≤ N) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0)
    (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hQ0 : Q.eval 0 = 1)
    (hκ : Q.coeff S ≠ 0) (hTQ : BaxterTQEquation t Q q ξ ω N S)
    (hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x₀ ≠ 0) :
    ∃ (Θ₀ : ℂ) (z : Fin N → ℂ),
      Θ₀ ≠ 0 ∧ (∀ k : Fin N, z k ≠ 0) ∧ (∏ k : Fin N, z k) = ω⁻¹ ∧
        ∀ {x : ℂ}, x ≠ 0 → ξ ≠ 0 →
          (∀ n : ℕ, ξ * q ^ n * x ≠ 1) →
          (∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1) →
          (∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0) →
          generalBilateralW (fun y : ℂ ↦ (Q.eval (y / q) * Q.eval y)⁻¹) q
              (ω * q ^ S * ξ ^ N) (fun _ : Fin N ↦ ξ) (fun _ : Fin N ↦ ξ⁻¹) x =
            (q / x) ^ S /
              (Q.coeff S * (1 - ω * q ^ S * ξ ^ N) * (1 - ω⁻¹ * q ^ S * ξ ^ N)) *
              (Θ₀ * ∏ k : Fin N, TauCeti.qTheta q (x / z k)) := by
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'
  obtain ⟨Θ₀, z, hΘ₀, hz_ne, hz_prod, hΘ_prod⟩ :=
    wronskianTheta_theta_factorization hN hq0 hq1 hω ht hres hres' hne
  refine ⟨Θ₀, z, hΘ₀, hz_ne, hz_prod, fun hx hξ hξx_pos hξx_neg hQx ↦ ?_⟩
  rw [generalBilateralW_specialization_eq hq0 hq1 hω hγ₀ hγ₀' ht hQdeg hQ0 hκ hTQ
    hx hξ hξx_pos hξx_neg hQx, hΘ_prod _ hx]

/-- **Abstract (`main.tex` lines 88–94)**: for any complex parameters $(a, b, q, z)$ in the
convergence regime of Ramanujan's ${}_1\psi_1$ summation ($a \ne 0$, $b \ne 0$, $q \ne 0$,
$\lVert q \rVert < 1$, $\lVert b \rVert < \lVert a z \rVert$, $\lVert z \rVert < 1$,
$(b; q)_\infty \ne 0$, $(q / a; q)_\infty \ne 0$), choosing $\xi^2 = b / a$, $x = a \xi$, and
$\omega = z / \xi$ realizes the ${}_1\psi_1$ series termwise as the $N = 1, S = 0, Q(x) = 1$
Bethe-Ansatz bilateral sum `bilateralSummand 1 q ξ ω 1 0 x` and yields Ramanujan's ${}_1\psi_1$
summation identity. -/
theorem ramanujan_psi11_eq_betheAnsatz_N1_S0 {a b q z : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hbz : ‖b‖ < ‖a * z‖) (hz1 : ‖z‖ < 1)
    (hb_inf : TauCeti.qPochhammerInf b q ≠ 0) (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    ∃ ξ ω x : ℂ, ξ ≠ 0 ∧ ω ≠ 0 ∧ x ≠ 0 ∧
      (∀ n : ℤ, QCalculus.psi11Ratio a b q n * z ^ n = bilateralSummand 1 q ξ ω 1 0 x n) ∧
      HasSum (fun n : ℤ ↦ QCalculus.psi11Ratio a b q n * z ^ n)
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b / (a * z)) q)) := by
  obtain ⟨ξ, hξ_sq⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (n := 2) (by norm_num)
  have hξ0 : ξ ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hξ_sq
    exact div_ne_zero hb0 ha0 hξ_sq.symm
  let x : ℂ := a * ξ
  let ω : ℂ := z / ξ
  have hx0 : x ≠ 0 := mul_ne_zero ha0 hξ0
  have haz_pos : 0 < ‖a * z‖ := (norm_nonneg b).trans_lt hbz
  have haz0 : a * z ≠ 0 := norm_pos_iff.mp haz_pos
  have hz0 : z ≠ 0 := right_ne_zero_of_mul haz0
  have hω0 : ω ≠ 0 := div_ne_zero hz0 hξ0
  have hx_div_ξ : x / ξ = a := by dsimp only [x]; exact mul_div_cancel_right₀ a hξ0
  have hξ_mul_x : ξ * x = b := by
    calc ξ * x = a * ξ ^ 2 := by dsimp only [x]; ring
      _ = a * (b / a) := by rw [hξ_sq]
      _ = b := mul_div_cancel₀ b ha0
  have hω_mul_ξ : ω * ξ = z := by dsimp only [ω]; exact div_mul_cancel₀ z hξ0
  have hω_mul_x : ω * x = a * z := by dsimp only [ω, x]; field_simp [hξ0]
  have hξ_div_ω : ξ / ω = b / (a * z) := by
    calc ξ / ω = ξ ^ 2 / z := by dsimp only [ω]; field_simp [hξ0, hz0]
      _ = (b / a) / z := by rw [hξ_sq]
      _ = b / (a * z) := div_div b a z
  have hqξ_div_x : q * ξ / x = q / a := by dsimp only [x]; field_simp [hξ0, ha0]
  have hω_inv_ξ : ω⁻¹ * ξ = b / (a * z) := by rw [inv_mul_eq_div, hξ_div_ω]
  have hγ₀ : ‖ω * ξ‖ < 1 := by rwa [hω_mul_ξ]
  have hγ₀' : ‖ω⁻¹ * ξ‖ < 1 := by
    rw [hω_inv_ξ, norm_div]
    exact (div_lt_one haz_pos).mpr hbz
  have hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1 := by
    intro n hn
    have hbn : b * q ^ n = 1 := by
      calc b * q ^ n = (ξ * x) * q ^ n := by rw [hξ_mul_x]
        _ = ξ * q ^ n * x := by ring
        _ = 1 := hn
    have hpoch0 : TauCeti.qPochhammer b q (n + 1) = 0 :=
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, hbn⟩
    have hinf0 : TauCeti.qPochhammerInf b q = 0 := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 b (n + 1), hpoch0, zero_mul]
    exact hb_inf hinf0
  have hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1 := by
    intro n hn
    have hqan : (q / a) * q ^ n = 1 := by
      calc (q / a) * q ^ n = (q * ξ / x) * q ^ n := by rw [hqξ_div_x]
        _ = q ^ (n + 1) * ξ / x := by rw [pow_succ]; ring
        _ = 1 := hn
    have hpoch0 : TauCeti.qPochhammer (q / a) q (n + 1) = 0 :=
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, hqan⟩
    have hinf0 : TauCeti.qPochhammerInf (q / a) q = 0 := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q / a) (n + 1), hpoch0, zero_mul]
    exact hqa_inf hinf0
  obtain ⟨hterm, hsum, _⟩ :=
    ramanujan_psi11_specialization_N1_S0 hq0 hq1 hω0 hξ0 hγ₀ hγ₀' hx0 hξx_pos hξx_neg
  rw [hx_div_ξ, hξ_mul_x, hω_mul_ξ] at hterm
  rw [hω_mul_x, hξ_sq, hω_mul_ξ, hξ_div_ω, hξ_mul_x, hqξ_div_x] at hsum
  refine ⟨ξ, ω, x, hξ0, hω0, hx0, fun n ↦ (hterm n).symm, ?_⟩
  convert hsum.congr_fun (fun n ↦ (hterm n).symm) using 1
  ring

end Papers.arxiv_2303_17729
