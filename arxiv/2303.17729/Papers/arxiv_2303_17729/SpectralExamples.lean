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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2303_17729.AuxiliarySeries
public import Papers.arxiv_2303_17729.BaxterEquations
public import Papers.arxiv_2303_17729.RogersRamanujanIdentities
public import Papers.arxiv_2303_17729.SpectralCandidate
public import Papers.arxiv_2303_17729.SpectralConverse
public import Papers.arxiv_2303_17729.SpectralEquivalence
public import Papers.arxiv_2303_17729.UnilateralSeries
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Constructive Witnesses and Erratum Counterexample

Explicit constructive witnesses and counterexamples for Sergey Sergeev's *Bethe Ansatz and
Rogers-Ramanujan-type identities* (`arXiv:2303.17729v1`):

* `Papers.arxiv_2303_17729.baxterTQ_spin_one_witness`: joint witness at $N = 1, S = 1, q = 1/4,
  \xi = 1/8, \omega = -1, Q(x) = 1 - x, t(x) = \frac{31}{32}(1 + x), x = 1/2$.
* `Papers.arxiv_2303_17729.printed_eq19_counterexample`: compiling counterexample at $N = 1,
  S = 1, q = 1/4, \xi = 1/8, \omega = -1, Q(x) = 1 - x, t(x) = \frac{31}{32}(1 + x), x = 2$ for
  the printed $+n$ exponent denominator in `main.tex` line 214 (`README.md#formalization-notes` §1).
* `Papers.arxiv_2303_17729.spectralBAE2_converse_N1_witness`: $N = 1, S = 0, q = 1/4,
  \xi = 1/2, \omega = 1, z = ![1]$ converse spectral witness with strictly positive real
  Pochhammer summands.
* `Papers.arxiv_2303_17729.spectralBAE2_converse_N2_witness`: multi-site ($N = 2, S = 0$)
  disjoint 2-orbit witness at $q = 1/16, \xi = 1/4, \omega = -1, Q = 1,
  t(x) = \frac{15}{16}(1 - x^2), z = ![1, -1]$.
* `Papers.arxiv_2303_17729.spectralBAE2_converse_N1_full_witness`: full converse spectral
  witness at $N = 1, S = 0, q = 1/4, \xi = 1/2, \omega = 1, Q = 1, t(x) = \frac{3}{2}(1 - x),
  z = ![1]$ inhabiting `spectralBAE2_implies_baxterTQEquation_full`.
* `Papers.arxiv_2303_17729.spectralBAE2_converse_N2_full_witness`: multi-site ($N = 2, S = 0$)
  full converse spectral witness at $q = 1/16, \xi = 1/4, \omega = -1, Q = 1,
  t(x) = \frac{15}{16}(1 - x^2), z = ![1, -1]$ inhabiting
  `spectralBAE2_implies_baxterTQEquation_full`.
* `Papers.arxiv_2303_17729.ramanujan_psi11_and_generalBilateral_witness`: constructive joint
  non-vacuity witness at $N = 1, S = 0, q = 1/4, \xi = 1/2, \omega = 3/4, x = 1/3$ inhabiting
  `ramanujan_psi11_specialization_N1_S0`, `generalBilateralPsi_qShift`,
  `generalBilateralW_qShift`, `generalBilateralPsi_eq_div`, and
  `generalBilateralW_specialization_eq`.
* `Papers.arxiv_2303_17729.spectralBAE2_roots_equivalence_witness`: constructive joint
  non-vacuity witness inhabiting `mkTransferPoly_injective`,
  `exists_roots_spectralBAE2_of_baxterTQEquation`,
  `spectralBAE2_implies_baxterTQEquation_of_roots`, `spectralBAE2_iff_eliminated_kappaPrime`
  ($N = 2, S = 0$), `generalBilateralW_specialization_theta_factorization` ($N = 2, S = 0, x = 2$),
  `existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots` ($N = 1, S = 1, w = ![1]$), and
  `ramanujan_psi11_eq_betheAnsatz_N1_S0` ($a = 1/2, b = 1/8, q = 1/4, z = 1/3$).

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (`\label{TQ1}`), Eq. (`\label{BAE}`), Eq. (`\label{RR}`): `baxterTQ_spin_one_witness`,
    `spectralBAE2_roots_equivalence_witness`.
  * Line 214 (unilateral expansion of $H'(q x)$): `printed_eq19_counterexample`.
  * Eq. (`\label{BAE2}`), lines 193–202: `spectralBAE2_converse_N1_witness`,
    `spectralBAE2_converse_N2_witness`, `spectralBAE2_converse_N1_full_witness`,
    `spectralBAE2_converse_N2_full_witness`, `spectralBAE2_roots_equivalence_witness`.
  * Abstract (lines 88–94) & Eqs. (`\label{RR}`), (`\label{RRgen}`), (22)–(23), lines 217–238:
    `ramanujan_psi11_and_generalBilateral_witness`, `spectralBAE2_roots_equivalence_witness`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Auxiliary norm and transfer-matrix helpers -/

private lemma small_mul_pow_ne_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    a * q ^ n ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [norm_mul, norm_pow, norm_one] at hn
  have hle : ‖a‖ * ‖q‖ ^ n ≤ ‖a‖ :=
    mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq)
  linarith

private lemma pow_mul_small_ne_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    q ^ n * a ≠ 1 := by
  rw [mul_comm]
  exact small_mul_pow_ne_one ha hq n

private lemma quarter_zpow_mul_half_ne_one (n : ℤ) : (1 / 4 : ℂ) ^ n * (1 / 2) ≠ 1 := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_mul, norm_zpow, norm_one] at hnorm
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hnorm
    have hle : ‖(1 / 4 : ℂ)‖ ^ k * ‖(1 / 2 : ℂ)‖ ≤ 1 * (1 / 2 : ℝ) :=
      mul_le_mul (pow_le_one₀ (norm_nonneg _) (by norm_num)) (by norm_num)
        (norm_nonneg _) zero_le_one
    linarith
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
      show ((1 / 4 : ℝ) ^ (k + 1))⁻¹ = (4 : ℝ) ^ (k + 1) by rw [one_div, inv_pow, inv_inv],
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hnorm
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos k)
    linarith

private lemma unit_omega_param_bounds (q ξ ω : ℂ) {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hξ0 : ξ ≠ 0) (hξ1 : ‖ξ‖ < 1) (hω1 : ‖ω‖ = 1)
    (hN : 1 ≤ N) :
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      ‖ω * q ^ S * ξ ^ N‖ < 1 ∧ ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1 := by
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hqS : ‖q‖ ^ S ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
  have hξN : ‖ξ‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg ξ) hξ1 (by omega)
  have h1 : ‖ω * q ^ S * ξ ^ N‖ < 1 := by
    rw [norm_mul, norm_mul, hω1, one_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) hqS).trans_lt hξN
  have h2 : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, hω1, inv_one, one_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) hqS).trans_lt hξN
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, h1, h2⟩

private lemma spinOne_transfer_props :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 8
    let ω : ℂ := -1
    let Q : Polynomial ℂ := 1 - X
    let t : Polynomial ℂ := C (31 / 32) * (1 + X)
    Q.natDegree = 1 ∧ Q.eval 0 = 1 ∧ Q.coeff 1 ≠ 0 ∧ Q.Separable ∧
      IsTransferMatrix 1 1 q ξ ω t ∧ BaxterTQEquation t Q q ξ ω 1 1 := by
  intro q ξ ω Q t
  have hQdeg : Q.natDegree = 1 := by
    dsimp only [Q]
    rw [show (1 - X : Polynomial ℂ) = -(X - C 1) by simp [sub_eq_add_neg, add_comm],
      natDegree_neg, natDegree_X_sub_C]
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  have hQc1 : Q.coeff 1 ≠ 0 := by
    dsimp only [Q]; rw [coeff_sub, coeff_one, coeff_X]; norm_num
  have hQsep : Q.Separable := by
    dsimp only [Q, Polynomial.Separable]; exact ⟨0, -1, by simp⟩
  have ht_deg : t.natDegree ≤ 1 := by
    dsimp only [t]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
  have ht0 : t.coeff 0 = 1 + ω * q ^ 1 * ξ ^ 1 := by
    dsimp only [t, q, ξ, ω]; simp; norm_num
  have ht1 : t.coeff 1 = (-1 : ℂ) ^ 1 * (ω + q ^ 1 * ξ ^ 1) := by
    dsimp only [t, q, ξ, ω]; simp [coeff_one]; norm_num
  have ht : IsTransferMatrix 1 1 q ξ ω t := isTransferMatrix_iff.mpr ⟨le_rfl, ht_deg, ht0, ht1⟩
  have hTQ : BaxterTQEquation t Q q ξ ω 1 1 := by
    rw [baxterTQEquation_iff]; intro y; dsimp only [t, Q, q, ξ, ω]
    simp only [eval_mul, eval_C, eval_add, eval_one, eval_X, eval_sub, pow_one]; ring
  exact ⟨hQdeg, hQ0, hQc1, hQsep, ht, hTQ⟩

/-! ### 1. Spin-one joint witness (`N = 1, S = 1`) -/

/-- Constructive joint non-vacuity witness at $N = 1$, $S = 1$, $q = 1 / 4$, $\xi = 1 / 8$,
$\omega = -1$, $Q(x) = 1 - x$, $t(x) = \frac{31}{32}(1 + x)$, and $x = 1 / 2$, inhabiting
`IsTransferMatrix`, `BaxterTQEquation`, `BetheAnsatzEquations`, and
`bilateral_qHypergeometric_identity`. -/
theorem baxterTQ_spin_one_witness :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 8
    let ω : ℂ := -1
    let Q : Polynomial ℂ := 1 - X
    let t : Polynomial ℂ := C (31 / 32) * (1 + X)
    let x : ℂ := 1 / 2
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      ‖ω * q ^ 1 * ξ ^ 1‖ < 1 ∧ ‖ω⁻¹ * q ^ 1 * ξ ^ 1‖ < 1 ∧
      Q.natDegree = 1 ∧ Q.eval 0 = 1 ∧ Q.coeff 1 ≠ 0 ∧ Q.Separable ∧
      IsTransferMatrix 1 1 q ξ ω t ∧ BaxterTQEquation t Q q ξ ω 1 1 ∧
      BetheAnsatzEquations Q q ξ ω 1 1 ∧
      x ≠ 0 ∧ (∀ n : ℕ, ξ * q ^ n * x ≠ 1) ∧ (∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1) ∧
      (∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0) ∧
      HasSum (bilateralSummand Q q ξ ω 1 1 x)
        ((q / x) ^ 1 / (Q.coeff 1 * (1 - ω * q ^ 1 * ξ ^ 1) * (1 - ω⁻¹ * q ^ 1 * ξ ^ 1)) *
          (wronskianTheta (auxH t 1 1 q ξ ω) (auxHPrime t 1 1 q ξ ω) q ξ 1 1 x /
            ((TauCeti.qPochhammerInf (ξ * x) q) ^ 1 *
              (TauCeti.qPochhammerInf (q * ξ / x) q) ^ 1))) := by
  intro q ξ ω Q t x
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀'⟩ := unit_omega_param_bounds q ξ ω (N := 1) (S := 1)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [ξ]) (by norm_num [ξ]) (by norm_num [ω])
    le_rfl
  obtain ⟨hQdeg, hQ0, hQc1, hQsep, ht, hTQ⟩ := spinOne_transfer_props
  have hBAE : BetheAnsatzEquations Q q ξ ω 1 1 := by
    rw [betheAnsatzEquations_iff]; intro y hy
    have h := (baxterTQEquation_iff.mp hTQ) y; rw [hy, mul_zero] at h; exact h.symm
  have hx0 : x ≠ 0 := by norm_num [x]
  have hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1 := fun n ↦ by
    rw [show ξ * q ^ n * x = (ξ * x) * q ^ n by ring]
    exact small_mul_pow_ne_one (by norm_num [ξ, x]) hq1.le n
  have hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1 := fun n ↦ by
    rw [show q ^ (n + 1) * ξ / x = (q * ξ / x) * q ^ n by rw [pow_succ']; ring]
    exact small_mul_pow_ne_one (by norm_num [q, ξ, x]) hq1.le n
  have hQx : ∀ n : ℤ, Q.eval (q ^ n * x) ≠ 0 := fun n ↦ by
    dsimp only [Q, q, x]; rw [eval_sub, eval_one, eval_X, sub_ne_zero]
    exact (quarter_zpow_mul_half_ne_one n).symm
  have hsum := bilateral_qHypergeometric_identity hq0 hq1 hω0 hγ₀ hγ₀' ht hQdeg.le hQ0 hQc1 hTQ
    hx0 hξ0 hξx_pos hξx_neg hQx
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀', hQdeg, hQ0, hQc1, hQsep, ht, hTQ, hBAE,
    hx0, hξx_pos, hξx_neg, hQx, hsum⟩

/-! ### 2. Counterexample to printed Eq. (19) (`main.tex` line 214) -/

/-- Compiling counterexample for `README.md#formalization-notes` §1 (`main.tex` line 214):
at $N = 1$, $S = 1$, $q = 1 / 4$, $\xi = 1 / 8$, $\omega = -1$, $Q(x) = 1 - x$,
$t(x) = \frac{31}{32}(1 + x)$, and $x = 2$, all standing and local hypotheses of the unilateral
$H'(q x)$ expansion hold, the printed series converges, and $H'(q x)$ is strictly unequal to the
printed right-hand side with denominator $Q'(q^{n+1} x) Q'(q^n x)$. -/
theorem printed_eq19_counterexample :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 8
    let ω : ℂ := -1
    let Q : Polynomial ℂ := 1 - X
    let t : Polynomial ℂ := C (31 / 32) * (1 + X)
    let x : ℂ := 2
    1 ≤ (1 : ℕ) ∧ q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      ‖ω * q ^ 1 * ξ ^ 1‖ < 1 ∧ ‖ω⁻¹ * q ^ 1 * ξ ^ 1‖ < 1 ∧
      IsTransferMatrix 1 1 q ξ ω t ∧
      Q.natDegree = 1 ∧ Q.eval 0 = 1 ∧ Q.coeff 1 ≠ 0 ∧
      BaxterTQEquation t Q q ξ ω 1 1 ∧
      x ≠ 0 ∧ (∀ n : ℕ, q ^ n * ξ / x ≠ 1) ∧
      (∀ n : ℕ, Q.eval (q ^ (1 - (n : ℤ)) * x) ≠ 0) ∧
      (∀ n : ℕ, dualPoly Q 1 (q ^ (n + 1) * x) ≠ 0 ∧ dualPoly Q 1 (q ^ n * x) ≠ 0) ∧
      Summable (fun n : ℕ ↦
        (ω⁻¹ * q ^ 1 * ξ ^ 1) ^ n /
          (dualPoly Q 1 (q ^ (n + 1) * x) * dualPoly Q 1 (q ^ n * x)) *
          (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ 1) ∧
      auxHPrime t 1 1 q ξ ω (q * x) ≠
        Q.coeff 1 * (1 - ω⁻¹ * q ^ 1 * ξ ^ 1) * dualPoly Q 1 (q * x) *
          (TauCeti.qPochhammerInf (ξ / x) q) ^ 1 *
          ∑' n : ℕ,
            (ω⁻¹ * q ^ 1 * ξ ^ 1) ^ n /
              (dualPoly Q 1 (q ^ (n + 1) * x) * dualPoly Q 1 (q ^ n * x)) *
              (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ 1 := by
  intro q ξ ω Q t x
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀'⟩ := unit_omega_param_bounds q ξ ω (N := 1) (S := 1)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [ξ]) (by norm_num [ξ]) (by norm_num [ω])
    le_rfl
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'
  obtain ⟨hQdeg, hQ0, hQc1, _, ht, hTQ⟩ := spinOne_transfer_props
  have hx0 : x ≠ 0 := by norm_num [x]
  have hξx : ∀ n : ℕ, q ^ n * ξ / x ≠ 1 := fun n ↦ by
    rw [show q ^ n * ξ / x = q ^ n * (ξ / x) by ring]
    exact pow_mul_small_ne_one (by norm_num [ξ, x]) hq1.le n
  have hQx_neg : ∀ n : ℕ, Q.eval (q ^ (1 - (n : ℤ)) * x) ≠ 0 := fun n ↦ by
    dsimp only [Q, q, x]; rw [eval_sub, eval_one, eval_X, sub_ne_zero]
    cases n with
    | zero => norm_num
    | succ k =>
      intro h
      have hnorm := congrArg norm h
      rw [show (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) by omega, zpow_neg, zpow_natCast, norm_mul,
        norm_inv, norm_pow, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
        show ((1 / 4 : ℝ) ^ k)⁻¹ = (4 : ℝ) ^ k by rw [one_div, inv_pow, inv_inv],
        show ‖(2 : ℂ)‖ = 2 by norm_num, norm_one] at hnorm
      have hge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  have hqnx_ne : ∀ n : ℕ, q ^ n * x ≠ 0 ∧ q ^ n * x ≠ 1 := fun n ↦ by
    dsimp only [q, x]; refine ⟨mul_ne_zero (pow_ne_zero n hq0) hx0, ?_⟩
    cases n with
    | zero => norm_num
    | succ m =>
      rw [pow_succ', show (1 / 4 : ℂ) * (1 / 4) ^ m * 2 = (1 / 4 : ℂ) ^ m * (1 / 4 * 2) by ring]
      exact pow_mul_small_ne_one (by norm_num : ‖(1 / 4 : ℂ) * 2‖ < 1) hq1.le m
  have hdual_pos : ∀ n : ℕ, dualPoly Q 1 (q ^ (n + 1) * x) ≠ 0 ∧ dualPoly Q 1 (q ^ n * x) ≠ 0 :=
    fun n ↦ by
      have h1 := hqnx_ne (n + 1)
      have h0 := hqnx_ne n
      simp only [Q, dualPoly_apply, pow_one, eval_sub, eval_one, eval_X]
      exact ⟨div_ne_zero (sub_ne_zero.mpr h1.2.symm) h1.1,
        div_ne_zero (sub_ne_zero.mpr h0.2.symm) h0.1⟩
  let u_pr : ℕ → ℂ := fun n ↦
    (ω⁻¹ * q ^ 1 * ξ ^ 1) ^ n / (dualPoly Q 1 (q ^ (n + 1) * x) * dualPoly Q 1 (q ^ n * x)) *
      (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ 1
  let u_rep : ℕ → ℂ := fun n ↦
    (ω⁻¹ * q ^ 1 * ξ ^ 1) ^ n /
      (dualPoly Q 1 (q ^ (-(n : ℤ)) * x) * dualPoly Q 1 (q ^ (1 - (n : ℤ)) * x)) *
      (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ 1
  have hpoch_zero : ∀ n ∉ Finset.range 2, TauCeti.qPochhammer ((ξ * x)⁻¹) q n = 0 := by
    intro n hn; rw [Finset.mem_range, not_lt] at hn
    exact TauCeti.qPochhammer_eq_zero_iff.mpr ⟨1, by omega, by norm_num [ξ, x, q]⟩
  have hu_pr_zero : ∀ n ∉ Finset.range 2, u_pr n = 0 := fun n hn ↦ by
    dsimp only [u_pr]; rw [hpoch_zero n hn]; simp
  have hu_rep_zero : ∀ n ∉ Finset.range 2, u_rep n = 0 := fun n hn ↦ by
    dsimp only [u_rep]; rw [hpoch_zero n hn]; simp
  have hsummable_pr : Summable u_pr := summable_of_ne_finset_zero hu_pr_zero
  have hsum_pr : ∑' n : ℕ, u_pr n = u_pr 0 + u_pr 1 := by
    rw [tsum_eq_sum hu_pr_zero, Finset.sum_range_succ, Finset.sum_range_one]
  have hsum_rep : ∑' n : ℕ, u_rep n = u_rep 0 + u_rep 1 := by
    rw [tsum_eq_sum hu_rep_zero, Finset.sum_range_succ, Finset.sum_range_one]
  have hrep_eq := auxHPrime_eq_tsum_qPochhammer hq0 hq1 hω0 hγ₀' hres' ht hQdeg.le hQc1 hTQ hx0 hξ0
    hξx hQx_neg
  have hp_inf_ne : TauCeti.qPochhammerInf (ξ / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [ξ, x])
  have hQqx_ne : dualPoly Q 1 (q * x) ≠ 0 := by
    simpa only [zero_add, pow_one] using (hdual_pos 0).1
  have hpref_ne : Q.coeff 1 * (1 - ω⁻¹ * q ^ 1 * ξ ^ 1) * dualPoly Q 1 (q * x) *
      (TauCeti.qPochhammerInf (ξ / x) q) ^ 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hQc1 (one_sub_ne_zero_of_norm_lt_one hγ₀')) hQqx_ne)
      (pow_ne_zero 1 hp_inf_ne)
  have hne : auxHPrime t 1 1 q ξ ω (q * x) ≠
      Q.coeff 1 * (1 - ω⁻¹ * q ^ 1 * ξ ^ 1) * dualPoly Q 1 (q * x) *
        (TauCeti.qPochhammerInf (ξ / x) q) ^ 1 * ∑' n : ℕ, u_pr n := by
    rw [hrep_eq]
    change _ * ∑' n : ℕ, u_rep n ≠ _ * ∑' n : ℕ, u_pr n
    rw [hsum_rep, hsum_pr]
    intro heq
    have hsum_eq := mul_left_cancel₀ hpref_ne heq
    dsimp only [u_rep, u_pr, q, ξ, ω, Q, x] at hsum_eq
    simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, neg_zero, sub_zero, zpow_zero,
      zpow_one, one_mul, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, dualPoly_apply,
      eval_sub, eval_one, eval_X, zpow_neg, one_div] at hsum_eq
    norm_num at hsum_eq
  exact ⟨le_rfl, hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀', ht, hQdeg, hQ0, hQc1, hTQ, hx0, hξx,
    hQx_neg, hdual_pos, hsummable_pr, hne⟩

/-! ### 3. Converse spectral witness at $N = 1, S = 0$ -/

/-- Constructive non-vacuity witness at $N = 1$, $S = 0$, $q = 1 / 4$, $\xi = 1 / 2$, $\omega = 1$,
$Q(x) = 1$, $t(x) = \frac{3}{2}(1 - x)$, and $z = ![1]$, jointly inhabiting
`baxterTQEquation_implies_spectralBAE2` and `spectralBAE2_implies_baxterTQEquation` with
$\xi \ne 0$ and strictly positive real Pochhammer summands for $H(q^n)$ and $H'(q^{-n})$. -/
theorem spectralBAE2_converse_N1_witness :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 2
    let ω : ℂ := 1
    let Q : Polynomial ℂ := 1
    let t : Polynomial ℂ := C (3 / 2) - C (3 / 2) * X
    let z : Fin 1 → ℂ := ![1]
    let κ' : ℂ := Q.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 1) / (1 - ω * q ^ 0 * ξ ^ 1)
    let Θ_0 : ℂ := TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
      (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)
    let r_q : ℝ := 1 / 4
    let r_ξ : ℝ := 1 / 2
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      1 - ω * q ^ 0 * ξ ^ 1 ≠ 0 ∧ IsTransferMatrix 1 0 q ξ ω t ∧
      BaxterTQEquation t Q q ξ ω 1 0 ∧
      (∀ n : ℕ, 1 ≤ n → ω * q ^ (0 + n) * ξ ^ 1 ≠ 1) ∧
      (∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (0 + n) * ξ ^ 1 ≠ 1) ∧
      Θ_0 ≠ 0 ∧ (∀ k : Fin 1, z k ≠ 0) ∧
      (∀ j k : Fin 1, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k) ∧
      (∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
          Θ_0 * ∏ k : Fin 1, TauCeti.qTheta q (x / z k)) ∧
      SpectralBAE2 (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ κ' 1 0 z ∧
      (∀ n m : ℕ, 0 < (1 / 2 : ℝ) ^ m *
        (TauCeti.qPochhammer (r_q ^ (n + 1) / r_ξ) r_q m /
          TauCeti.qPochhammer (r_ξ * r_q ^ (n + 1)) r_q m)) ∧
      (∀ n m : ℕ, 0 < (1 / 2 : ℝ) ^ m *
        (TauCeti.qPochhammer ((r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹) r_q m /
          TauCeti.qPochhammer (r_ξ / r_q ^ (-(n + 1 : ℤ))) r_q m)) ∧
      (∀ k : Fin 1, ∀ n : ℕ,
        auxH t 1 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
          (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 1 0 q ξ ω (q ^ n * z k) ≠ 0)) ∧
      (∀ k : Fin 1, ∀ n : ℕ,
        auxHPrime t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
          (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
            auxH t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) ∧
      ∃ Q' : Polynomial ℂ, Q'.natDegree ≤ 0 ∧ BaxterTQEquation t Q' q ξ ω 1 0 ∧
        ∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x ≠ 0 →
          Q'.eval x =
            spectralCandidate (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ ω κ' 1 0 x := by
  intro q ξ ω Q t z κ' Θ_0 r_q r_ξ
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀'⟩ := unit_omega_param_bounds q ξ ω (N := 1) (S := 0)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [ξ]) (by norm_num [ξ]) (by norm_num [ω])
    le_rfl
  have hden := one_sub_ne_zero_of_norm_lt_one hγ₀
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'
  have ht_deg : t.natDegree ≤ 1 := by
    dsimp only [t]; rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      (by rw [natDegree_neg]; exact (natDegree_C_mul_le _ _).trans (by simp)))
  have ht0 : t.coeff 0 = 1 + ω * q ^ 0 * ξ ^ 1 := by dsimp [t, q, ξ, ω]; simp; norm_num
  have ht1 : t.coeff 1 = (-1 : ℂ) ^ 1 * (ω + q ^ 0 * ξ ^ 1) := by dsimp [t, q, ξ, ω]; simp; norm_num
  have ht : IsTransferMatrix 1 0 q ξ ω t := isTransferMatrix_iff.mpr ⟨le_rfl, ht_deg, ht0, ht1⟩
  have hTQ : BaxterTQEquation t Q q ξ ω 1 0 := by
    rw [baxterTQEquation_iff]; intro x; dsimp only [t, Q, q, ξ, ω]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, pow_zero, pow_one, one_mul, mul_one]
    ring
  have hΘ0 : Θ_0 ≠ 0 := div_ne_zero
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [ξ])))
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [q, ξ, ω]))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [q, ξ, ω])))
  have hz_ne : ∀ k : Fin 1, z k ≠ 0 := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; norm_num [z]
  have hz_disj : ∀ j k : Fin 1, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k := fun j k hjk ↦
    False.elim (hjk (Subsingleton.elim j k))
  have hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
        Θ_0 * ∏ k : Fin 1, TauCeti.qTheta q (x / z k) := fun x hx ↦ by
    have ht_form : t = C (1 + ω * ξ) - C (ω + ξ) * X := by dsimp [t, ξ, ω]; norm_num
    have hwr := wronskianTheta_N1_S0_eq hq0 hq1 hω0 hξ0 (by simpa using hγ₀)
      (by simpa using hγ₀') hx
    rw [← ht_form] at hwr; simpa [Θ_0, z, ω, Fin.prod_univ_one] using hwr
  have hz_root : ∀ k : Fin 1,
      wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 (z k) = 0 := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    rw [hΘ_prod (z 0) (hz_ne 0), Fin.prod_univ_one, div_self (hz_ne 0), TauCeti.qTheta_one,
      mul_zero]
  have hBAE2 := baxterTQEquation_implies_spectralBAE2 hq0 hq1 hω0 ht hres hres' hden
    (by simp [Q] : Q.natDegree ≤ 0) (by simp [Q]) hTQ hz_ne hz_root
  have hpos_up : ∀ n m : ℕ, 0 < (1 / 2 : ℝ) ^ m *
      (TauCeti.qPochhammer (r_q ^ (n + 1) / r_ξ) r_q m /
        TauCeti.qPochhammer (r_ξ * r_q ^ (n + 1)) r_q m) := fun n m ↦ by
    have hq_pow : r_q ^ (n + 1) ≤ (1 / 4 : ℝ) :=
      pow_le_of_le_one (by norm_num [r_q]) (by norm_num [r_q]) (Nat.succ_ne_zero n)
    have h1 : r_q ^ (n + 1) / r_ξ < 1 := by dsimp [r_ξ] at *; linarith
    have h2 : r_ξ * r_q ^ (n + 1) < 1 := by dsimp [r_ξ] at *; linarith
    exact mul_pos (by positivity) (div_pos
      (TauCeti.qPochhammer_pos h1 (by norm_num [r_q]) (by norm_num [r_q]) m)
      (TauCeti.qPochhammer_pos h2 (by norm_num [r_q]) (by norm_num [r_q]) m))
  have hpos_down : ∀ n m : ℕ, 0 < (1 / 2 : ℝ) ^ m *
      (TauCeti.qPochhammer ((r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹) r_q m /
        TauCeti.qPochhammer (r_ξ / r_q ^ (-(n + 1 : ℤ))) r_q m) := fun n m ↦ by
    have hq_ge : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos n)
    have hinv_eq : r_q ^ (-(n + 1 : ℤ)) = (4 : ℝ) ^ (n + 1) := by
      dsimp only [r_q]
      rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div,
        inv_pow, inv_inv]
    have h1 : (r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹ < 1 := by
      rw [hinv_eq]
      have hge2 : (2 : ℝ) ≤ r_ξ * (4 : ℝ) ^ (n + 1) := by dsimp [r_ξ]; linarith
      have hle_half : (r_ξ * (4 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / 2 := by
        calc (r_ξ * (4 : ℝ) ^ (n + 1))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hge2
          _ = 1 / 2 := by norm_num
      linarith
    have h2 : r_ξ / r_q ^ (-(n + 1 : ℤ)) < 1 := by
      rw [hinv_eq, div_lt_one (by positivity)]; dsimp [r_ξ]; linarith
    exact mul_pos (by positivity) (div_pos
      (TauCeti.qPochhammer_pos h1 (by norm_num [r_q]) (by norm_num [r_q]) m)
      (TauCeti.qPochhammer_pos h2 (by norm_num [r_q]) (by norm_num [r_q]) m))
  have h_up : ∀ k : Fin 1, ∀ n : ℕ,
      auxH t 1 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 1 0 q ξ ω (q ^ n * z k) ≠ 0) := by
    intro k n; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; left
    let x : ℂ := q ^ (n + 1)
    have hxq : x / q = q ^ n * z 0 := by
      dsimp only [x, z]; rw [Matrix.cons_val_zero, pow_succ', mul_div_cancel_left₀ _ hq0, mul_one]
    have hξx : ∀ m : ℕ, ξ * q ^ m * x ≠ 1 := fun m ↦ by
      rw [show ξ * q ^ m * x = (ξ * x) * q ^ m by ring]
      refine small_mul_pow_ne_one ?_ hq1.le m
      have hxn : ‖x‖ ≤ 1 := by dsimp [x]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq1.le
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hxn).trans_lt hξ1
    have hs := hasSum_auxH_qPochhammer hq0 hq1 hγ₀ hres (by simpa [Q] using ht0) (by simp [Q])
      hTQ hξ0 hξx (fun _ ↦ by simp [Q]) (by simp [Q])
    have heq_sum := auxH_eq_tsum_qPochhammer hq0 hq1 hγ₀ hres (by simpa [Q] using ht0) (by simp [Q])
      hTQ hξ0 hξx (fun _ ↦ by simp [Q]) (by simp [Q])
    rw [hxq] at heq_sum
    let u_r : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ m *
      (TauCeti.qPochhammer (r_q ^ (n + 1) / r_ξ) r_q m /
        TauCeti.qPochhammer (r_ξ * r_q ^ (n + 1)) r_q m)
    have hu_cast : ∀ m : ℕ,
        (ω * q ^ 0 * ξ ^ 1) ^ m / (Q.eval (q ^ ((m : ℤ) - 1) * x) * Q.eval (q ^ m * x)) *
          (TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m) ^ 1 =
          (u_r m : ℂ) := fun m ↦ by
      rw [show ω * q ^ 0 * ξ ^ 1 = ((1 / 2 : ℝ) : ℂ) by dsimp [ω, q, ξ]; push_cast; norm_num,
        show x / ξ = ((r_q ^ (n + 1) / r_ξ : ℝ) : ℂ) by
          dsimp [x, q, ξ, r_q, r_ξ]; push_cast; norm_num,
        show ξ * x = ((r_ξ * r_q ^ (n + 1) : ℝ) : ℂ) by
          dsimp [x, q, ξ, r_q, r_ξ]; push_cast; norm_num,
        show q = (r_q : ℂ) by dsimp [q, r_q]; push_cast; norm_num]
      simp only [Q, eval_one, mul_one, div_one, pow_one]
      rw [← Complex.ofRealHom_eq_coe (r_q ^ (n + 1) / r_ξ),
        ← Complex.ofRealHom_eq_coe (r_ξ * r_q ^ (n + 1)), ← Complex.ofRealHom_eq_coe r_q,
        ← TauCeti.map_qPochhammer, ← TauCeti.map_qPochhammer]
      dsimp only [u_r]; simp [Complex.ofRealHom_eq_coe]
    have hsum_r : Summable u_r := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.summable (hs.summable.congr hu_cast)
    have htsum_ge : 1 ≤ ∑' m : ℕ, u_r m := by
      have h0 : u_r 0 = 1 := by simp [u_r]
      rw [← h0]; exact hsum_r.le_tsum 0 fun m _ ↦ (hpos_up n m).le
    have htsum_c_ne : (∑' m : ℕ, (ω * q ^ 0 * ξ ^ 1) ^ m /
        (Q.eval (q ^ ((m : ℤ) - 1) * x) * Q.eval (q ^ m * x)) *
          (TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m) ^ 1) ≠ 0 := by
      simp_rw [hu_cast]; rw [← Complex.ofReal_tsum]; exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hinf_ne : TauCeti.qPochhammerInf (ξ * x) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq1 fun m ↦ by
        rw [show ξ * x * q ^ m = ξ * q ^ m * x by ring]; exact hξx m
    rw [heq_sum]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hden (by simp [Q])) (pow_ne_zero 1 hinf_ne))
      htsum_c_ne
  have h_down : ∀ k : Fin 1, ∀ n : ℕ,
      auxHPrime t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0) := by
    intro k n; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; left
    let x' : ℂ := q ^ (-(n + 1 : ℤ))
    have hx'0 : x' ≠ 0 := zpow_ne_zero _ hq0
    have hqx' : q * x' = q ^ (-(n : ℤ)) * z 0 := by
      dsimp only [x', z]; rw [Matrix.cons_val_zero, mul_one,
        show (-(n : ℤ)) = 1 + -(n + 1 : ℤ) by omega, zpow_add₀ hq0, zpow_one]
    have hξx' : ∀ m : ℕ, q ^ m * ξ / x' ≠ 1 := fun m ↦ by
      rw [show q ^ m * ξ / x' = q ^ m * (ξ / x') by ring]
      refine pow_mul_small_ne_one ?_ hq1.le m
      have hx'_ge : 1 ≤ ‖x'‖ := by
        dsimp only [x']
        rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, norm_zpow, zpow_neg, zpow_natCast,
          one_le_inv₀ (pow_pos (norm_pos_iff.mpr hq0) _)]
        exact pow_le_one₀ (norm_nonneg _) hq1.le
      rw [norm_div]; exact (div_le_self (norm_nonneg _) hx'_ge).trans_lt hξ1
    have hs := hasSum_auxHPrime_qPochhammer hq0 hq1 hω0 hγ₀' hres' ht (by simp [Q])
      (by simp [Q]) hTQ hx'0 hξ0 hξx' (fun _ ↦ by simp [Q])
    have heq_sum := auxHPrime_eq_tsum_qPochhammer hq0 hq1 hω0 hγ₀' hres' ht (by simp [Q])
      (by simp [Q]) hTQ hx'0 hξ0 hξx' (fun _ ↦ by simp [Q])
    rw [hqx'] at heq_sum
    let v_r : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ m *
      (TauCeti.qPochhammer ((r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹) r_q m /
        TauCeti.qPochhammer (r_ξ / r_q ^ (-(n + 1 : ℤ))) r_q m)
    have hv_cast : ∀ m : ℕ,
        (ω⁻¹ * q ^ 0 * ξ ^ 1) ^ m /
            (dualPoly Q 0 (q ^ (-(m : ℤ)) * x') * dualPoly Q 0 (q ^ (1 - (m : ℤ)) * x')) *
          (TauCeti.qPochhammer ((ξ * x')⁻¹) q m / TauCeti.qPochhammer (ξ / x') q m) ^ 1 =
          (v_r m : ℂ) := fun m ↦ by
      have hx'_c : x' = ((r_q ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) := by dsimp [x', q, r_q]; push_cast; rfl
      rw [show ω⁻¹ * q ^ 0 * ξ ^ 1 = ((1 / 2 : ℝ) : ℂ) by dsimp [ω, q, ξ]; push_cast; norm_num,
        show (ξ * x')⁻¹ = (((r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹ : ℝ) : ℂ) by
          rw [hx'_c]; dsimp [ξ, r_ξ]; push_cast; norm_num,
        show ξ / x' = ((r_ξ / r_q ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) by
          rw [hx'_c]; dsimp [ξ, r_ξ]; push_cast; norm_num,
        show q = (r_q : ℂ) by dsimp [q, r_q]; push_cast; norm_num]
      simp only [Q, dualPoly_apply, eval_one, pow_zero, div_one, mul_one, pow_one]
      rw [← Complex.ofRealHom_eq_coe ((r_ξ * r_q ^ (-(n + 1 : ℤ)))⁻¹),
        ← Complex.ofRealHom_eq_coe (r_ξ / r_q ^ (-(n + 1 : ℤ))), ← Complex.ofRealHom_eq_coe r_q,
        ← TauCeti.map_qPochhammer, ← TauCeti.map_qPochhammer]
      dsimp only [v_r]; simp [Complex.ofRealHom_eq_coe]
    have hsum_r : Summable v_r := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.summable (hs.summable.congr hv_cast)
    have htsum_ge : 1 ≤ ∑' m : ℕ, v_r m := by
      have h0 : v_r 0 = 1 := by simp [v_r]
      rw [← h0]; exact hsum_r.le_tsum 0 fun m _ ↦ (hpos_down n m).le
    have htsum_c_ne : (∑' m : ℕ,
        (ω⁻¹ * q ^ 0 * ξ ^ 1) ^ m /
            (dualPoly Q 0 (q ^ (-(m : ℤ)) * x') * dualPoly Q 0 (q ^ (1 - (m : ℤ)) * x')) *
          (TauCeti.qPochhammer ((ξ * x')⁻¹) q m / TauCeti.qPochhammer (ξ / x') q m) ^ 1) ≠ 0 := by
      simp_rw [hv_cast]; rw [← Complex.ofReal_tsum]; exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hinf_ne : TauCeti.qPochhammerInf (ξ / x') q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq1 fun m ↦ by
        rw [show ξ / x' * q ^ m = q ^ m * ξ / x' by ring]; exact hξx' m
    rw [heq_sum]
    repeat apply mul_ne_zero
    · exact by simp [Q]
    · exact one_sub_ne_zero_of_norm_lt_one hγ₀'
    · exact by simp [Q]
    · exact pow_ne_zero 1 hinf_ne
    · exact htsum_c_ne
  have hconv := spectralBAE2_implies_baxterTQEquation hq0 hq1 hω0 ht hres hres' hΘ0 hz_ne hz_disj
    hΘ_prod hBAE2 h_up h_down
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, hden, ht, hTQ, hres, hres', hΘ0, hz_ne, hz_disj, hΘ_prod,
    hBAE2, hpos_up, hpos_down, h_up, h_down, hconv⟩

/-! ### 4. Multi-site converse spectral witness at $N = 2, S = 0$ -/

private lemma dualTransferPoly_N2_S0_eq :
    dualTransferPoly (C (15 / 16 : ℂ) * (1 - X ^ 2)) (-1) 2 = C (15 / 16 : ℂ) * (1 - X ^ 2) := by
  ext k
  rw [dualTransferPoly_def, coeff_C_mul, finsetSum_coeff]
  rcases k with _ | _ | _ | k
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, coeff_C_mul, coeff_sub, coeff_one, coeff_X_pow]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, coeff_C_mul, coeff_sub, coeff_one, coeff_X_pow]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, coeff_C_mul, coeff_sub, coeff_one, coeff_X_pow]
    norm_num
  · have h0 : ∑ j ∈ Finset.range 3,
        (C ((C (15 / 16 : ℂ) * (1 - X ^ 2)).coeff (2 - j)) * X ^ j).coeff (k + 3) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    have hdeg : (C (15 / 16 : ℂ) * (1 - X ^ 2)).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    rw [h0, mul_zero, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))]

private lemma auxHPrime_N2_S0_eq_auxH_inv (x : ℂ) :
    auxHPrime (C (15 / 16 : ℂ) * (1 - X ^ 2)) 2 0 (1 / 16) (1 / 4) (-1) x =
      auxH (C (15 / 16 : ℂ) * (1 - X ^ 2)) 2 0 (1 / 16) (1 / 4) (-1) x⁻¹ := by
  rw [auxHPrime_def, dualTransferPoly_N2_S0_eq, show (-1 : ℂ)⁻¹ = -1 by norm_num]

private lemma transfer_N2_S0_props :
    IsTransferMatrix 2 0 (1 / 16) (1 / 4) (-1) (C (15 / 16 : ℂ) * (1 - X ^ 2)) ∧
      BaxterTQEquation (C (15 / 16 : ℂ) * (1 - X ^ 2)) 1 (1 / 16) (1 / 4) (-1) 2 0 := by
  have ht_deg : (C (15 / 16 : ℂ) * (1 - X ^ 2)).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
  have ht0 :
      (C (15 / 16 : ℂ) * (1 - X ^ 2)).coeff 0 = 1 + (-1) * (1 / 16 : ℂ) ^ 0 * (1 / 4) ^ 2 := by
    simp only [coeff_C_mul, coeff_sub, coeff_one, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte]
    norm_num
  have ht2 : (C (15 / 16 : ℂ) * (1 - X ^ 2)).coeff 2 =
      (-1 : ℂ) ^ 2 * (-1 + (1 / 16 : ℂ) ^ 0 * (1 / 4) ^ 2) := by
    simp only [coeff_C_mul, coeff_sub, coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, coeff_X_pow]
    norm_num
  have ht := isTransferMatrix_iff.mpr ⟨by omega, ht_deg, ht0, ht2⟩
  have hTQ : BaxterTQEquation (C (15 / 16 : ℂ) * (1 - X ^ 2)) 1 (1 / 16) (1 / 4) (-1) 2 0 := by
    rw [baxterTQEquation_iff]; intro y
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, pow_zero, mul_one]; ring
  exact ⟨ht, hTQ⟩

private lemma wronskianTheta_N2_S0_formula {x : ℂ} (hx : x ≠ 0) :
    let q : ℂ := 1 / 16
    let ξ : ℂ := 1 / 4
    let ω : ℂ := -1
    let t : Polynomial ℂ := C (15 / 16) * (1 - X ^ 2)
    wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x =
      (1 + ξ ^ 2) *
        (auxHPrime t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
          x ^ 2 * auxH t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ 2) := by
  intro q ξ ω t
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hω0 : ω ≠ 0 := by norm_num [ω]
  have hres := res_ne_one_of_norm_lt_one hq1 (by norm_num [q, ξ, ω] : ‖ω * q ^ 0 * ξ ^ 2‖ < 1)
  have hres' := res_ne_one_of_norm_lt_one hq1 (by norm_num [q, ξ, ω] : ‖ω⁻¹ * q ^ 0 * ξ ^ 2‖ < 1)
  obtain ⟨ht, hTQ⟩ := transfer_N2_S0_props
  have ht0 := (isTransferMatrix_iff.mp ht).2.2.1
  have hw1 := wronskianHQ_eq hq0 hq1 hres ht0 (by simp) hTQ x
  have hw2 := wronskianHPrimeQPrime_eq hq0 hq1 hω0 ht hres' (by simp) hTQ hx
  rw [Polynomial.coeff_one] at hw2
  simp only [↓reduceIte] at hw2
  simp only [eval_one, dualPoly_apply, pow_zero, div_one, mul_one] at hw1 hw2
  have h1ω : 1 - ω * ξ ^ 2 = 1 + ξ ^ 2 := by dsimp [ω]; ring
  have h1ω' : 1 - ω⁻¹ * ξ ^ 2 = 1 + ξ ^ 2 := by dsimp [ω]; norm_num
  rw [h1ω, show ω = -1 from rfl] at hw1
  rw [h1ω', show ω⁻¹ = -1 by dsimp [ω]; norm_num] at hw2
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ / x)
  rw [show ξ / x * q = q * ξ / x by ring] at hshift
  have hfac : (ξ - x) ^ 2 * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ 2 =
      x ^ 2 * (TauCeti.qPochhammerInf (ξ / x) q) ^ 2 := by
    have hlin : (ξ - x) ^ 2 = x ^ 2 * (1 - ξ / x) ^ 2 := by
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx; field_simp [hx2]; ring
    calc (ξ - x) ^ 2 * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ 2
        = x ^ 2 * ((1 - ξ / x) * TauCeti.qPochhammerInf (q * ξ / x) q) ^ 2 := by
          rw [hlin, mul_pow]; ring
      _ = x ^ 2 * (TauCeti.qPochhammerInf (ξ / x) q) ^ 2 := by rw [← hshift]
  have hH_xq : auxH t 2 0 q ξ ω (x / q) =
      (1 + ξ ^ 2) * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
        (ξ - x) ^ 2 * auxH t 2 0 q ξ ω x := by
    dsimp only [q, ξ, ω, t] at *; linear_combination hw1
  have hH'_xq : (ξ - q / x) ^ 2 * auxHPrime t 2 0 q ξ ω (x / q) =
      (1 + ξ ^ 2) * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ 2 - auxHPrime t 2 0 q ξ ω x := by
    dsimp only [q, ξ, ω, t] at *; linear_combination hw2
  rw [wronskianTheta_apply, pow_zero, one_mul, hH_xq]
  calc auxHPrime t 2 0 q ξ ω x * ((1 + ξ ^ 2) * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
          (ξ - x) ^ 2 * auxH t 2 0 q ξ ω x) -
        (ξ - x) ^ 2 * (ξ - q / x) ^ 2 * auxHPrime t 2 0 q ξ ω (x / q) * auxH t 2 0 q ξ ω x
      = (1 + ξ ^ 2) * auxHPrime t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
          (ξ - x) ^ 2 * auxH t 2 0 q ξ ω x *
            (auxHPrime t 2 0 q ξ ω x + (ξ - q / x) ^ 2 * auxHPrime t 2 0 q ξ ω (x / q)) := by ring
    _ = (1 + ξ ^ 2) * (auxHPrime t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
          (ξ - x) ^ 2 * (TauCeti.qPochhammerInf (q * ξ / x) q) ^ 2 * auxH t 2 0 q ξ ω x) := by
          rw [hH'_xq]; ring
    _ = (1 + ξ ^ 2) * (auxHPrime t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ * x) q) ^ 2 -
          x ^ 2 * auxH t 2 0 q ξ ω x * (TauCeti.qPochhammerInf (ξ / x) q) ^ 2) := by
          rw [hfac]; ring

private lemma auxH_N2_S0_shift_ne_zero (s : ℝ) (hs : s = 1 ∨ s = -1) (n : ℕ) :
    auxH (C (15 / 16 : ℂ) * (1 - X ^ 2)) 2 0 (1 / 16) (1 / 4) (-1)
      ((1 / 16 : ℂ) ^ n * (s : ℂ)) ≠ 0 := by
  let q : ℂ := 1 / 16
  let ξ : ℂ := 1 / 4
  let ω : ℂ := -1
  let t : Polynomial ℂ := C (15 / 16) * (1 - X ^ 2)
  let x : ℂ := q ^ (n + 1) * (s : ℂ)
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hξ0 : ξ ≠ 0 := by norm_num [ξ]
  have hγ₀ : ‖ω * q ^ 0 * ξ ^ 2‖ < 1 := by norm_num [q, ξ, ω]
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀
  obtain ⟨ht, hTQ⟩ := transfer_N2_S0_props
  have ht0 := (isTransferMatrix_iff.mp ht).2.2.1
  have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx_norm : ‖x‖ ≤ 1 / 16 := by
    dsimp only [x, q]
    rw [norm_mul, norm_pow, hs_norm, mul_one, show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  have hξx : ∀ m : ℕ, ξ * q ^ m * x ≠ 1 := fun m ↦ by
    rw [show ξ * q ^ m * x = (ξ * x) * q ^ m by ring]
    refine small_mul_pow_ne_one ?_ hq1.le m
    rw [norm_mul, show ‖ξ‖ = 1 / 4 by norm_num [ξ]]; linarith
  have hxq : x / q = q ^ n * (s : ℂ) := by
    dsimp only [x]; rw [pow_succ', mul_assoc, mul_div_cancel_left₀ _ hq0]
  let u : ℕ → ℂ := fun m ↦
    (ω * q ^ 0 * ξ ^ 2) ^ m /
        ((1 : Polynomial ℂ).eval (q ^ ((m : ℤ) - 1) * x) * (1 : Polynomial ℂ).eval (q ^ m * x)) *
      (TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m) ^ 2
  have hs_sum := hasSum_auxH_qPochhammer hq0 hq1 hγ₀ hres ht0 (by simp) hTQ hξ0 hξx
    (fun _ ↦ by simp) (by simp)
  have heq_sum := auxH_eq_tsum_qPochhammer hq0 hq1 hγ₀ hres ht0 (by simp) hTQ hξ0 hξx
    (fun _ ↦ by simp) (by simp)
  rw [hxq] at heq_sum
  have hq_r : (0 : ℝ) < 1 / 16 := by norm_num
  have hpow_le : (1 / 16 : ℝ) ^ (n + 1) ≤ 1 / 16 :=
    pow_le_of_le_one hq_r.le (by norm_num) (Nat.succ_ne_zero n)
  have hfac_le : ∀ k : ℕ, ‖1 - (x / ξ) * q ^ k‖ / ‖1 - (ξ * x) * q ^ k‖ ≤ 5 / 4 := fun k ↦ by
    have hk1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ hq_r.le (by norm_num)
    have hkn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ k := pow_nonneg hq_r.le k
    have ha_le : (4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k ≤ 1 / 4 := by
      calc (4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k ≤ 4 * (1 / 16) * 1 := by gcongr
        _ = 1 / 4 := by norm_num
    rcases hs with rfl | rfl
    · have hba : (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k ≤
          4 * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k := by nlinarith [pow_nonneg hq_r.le (n + 1)]
      rw [show 1 - (x / ξ) * q ^ k =
          (((1 - 4 * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k : ℝ)) : ℂ) by
          dsimp [x, q, ξ]; push_cast; ring,
        show 1 - (ξ * x) * q ^ k =
          (((1 - (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k : ℝ)) : ℂ) by
          dsimp [x, q, ξ]; push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_pos (by linarith)]
      have hdiv : (1 - 4 * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k) /
          (1 - (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hbn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k := by positivity
      rw [show 1 - (x / ξ) * q ^ k =
          (((1 + 4 * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k : ℝ)) : ℂ) by
          dsimp [x, q, ξ]; push_cast; ring,
        show 1 - (ξ * x) * q ^ k =
          (((1 + (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ (n + 1) * (1 / 16 : ℝ) ^ k : ℝ)) : ℂ) by
          dsimp [x, q, ξ]; push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hpoch_bound : ∀ m : ℕ,
      ‖TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m‖ ≤ (5 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← div_mul_div_comm, norm_mul,
        pow_succ]
      exact mul_le_mul ih (by rw [norm_div]; exact hfac_le m) (by positivity) (by positivity)
  have hbound : ∀ m : ℕ, ‖u m‖ ≤ (25 / 256 : ℝ) ^ m := fun m ↦ by
    have hcoeff : ‖(ω * q ^ 0 * ξ ^ 2) ^ m /
        ((1 : Polynomial ℂ).eval (q ^ ((m : ℤ) - 1) * x) *
          (1 : Polynomial ℂ).eval (q ^ m * x))‖ = (1 / 16 : ℝ) ^ m := by
      simp only [eval_one, mul_one, div_one, norm_pow]; congr 1; norm_num [ω, q, ξ]
    have hsq : ‖(TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m) ^ 2‖ ≤
        (25 / 16 : ℝ) ^ m := by
      rw [norm_pow]
      calc ‖TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m‖ ^ 2
          ≤ ((5 / 4 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpoch_bound m) 2
        _ = (25 / 16 : ℝ) ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    dsimp only [u]; rw [norm_mul, hcoeff]
    calc (1 / 16 : ℝ) ^ m *
          ‖(TauCeti.qPochhammer (x / ξ) q m / TauCeti.qPochhammer (ξ * x) q m) ^ 2‖
        ≤ (1 / 16 : ℝ) ^ m * (25 / 16 : ℝ) ^ m := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (25 / 256 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hgeom : Summable (fun m : ℕ ↦ (25 / 256 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (25 / 256 : ℝ) < 1)).comp_injective
      Nat.succ_injective
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖u (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hbound (m + 1)) hgeom
  have htail_lt : ‖∑' m : ℕ, u (m + 1)‖ < 1 := by
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    have h2 := hnorm_sum.tsum_le_tsum (fun m ↦ hbound (m + 1)) hgeom
    have h3 : ∑' m : ℕ, (25 / 256 : ℝ) ^ (m + 1) = 25 / 231 := by
      simp_rw [pow_succ', tsum_mul_left]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (25 / 256 : ℝ) < 1)]; norm_num
    linarith
  have hu0 : u 0 = 1 := by simp [u]
  have hu_sum : Summable u := hs_sum.summable
  have htsum_ne : ∑' m : ℕ, u m ≠ 0 := by
    intro h0
    change ∑' m : ℕ, u m = 0 at h0
    rw [hu_sum.tsum_eq_zero_add, hu0] at h0
    have hneg : ∑' m : ℕ, u (m + 1) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hneg, norm_neg, norm_one] at htail_lt
    exact lt_irrefl 1 htail_lt
  have hinf_ne : TauCeti.qPochhammerInf (ξ * x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun m ↦ by
      rw [show ξ * x * q ^ m = ξ * q ^ m * x by ring]; exact hξx m
  rw [heq_sum]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hγ₀) (by simp))
    (pow_ne_zero 2 hinf_ne)) htsum_ne

/-- Multi-site ($N = 2, S = 0$) disjoint 2-orbit witness at $q = 1 / 16$, $\xi = 1 / 4$,
$\omega = -1$, $Q(x) = 1$, $t(x) = \frac{15}{16}(1 - x^2)$, and $z = ![1, -1]$, jointly
inhabiting every hypothesis and conclusion of `spectralBAE2_implies_baxterTQEquation`. -/
theorem spectralBAE2_converse_N2_witness :
    let q : ℂ := 1 / 16
    let ξ : ℂ := 1 / 4
    let ω : ℂ := -1
    let Q : Polynomial ℂ := 1
    let t : Polynomial ℂ := C (15 / 16) * (1 - X ^ 2)
    let z : Fin 2 → ℂ := ![1, -1]
    let κ' : ℂ := Q.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 2) / (1 - ω * q ^ 0 * ξ ^ 2)
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      IsTransferMatrix 2 0 q ξ ω t ∧
      BaxterTQEquation t Q q ξ ω 2 0 ∧
      (∀ n : ℕ, 1 ≤ n → ω * q ^ (0 + n) * ξ ^ 2 ≠ 1) ∧
      (∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (0 + n) * ξ ^ 2 ≠ 1) ∧
      (∃ Θ_0 : ℂ, Θ_0 ≠ 0 ∧
        (∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x =
            Θ_0 * ∏ k : Fin 2, TauCeti.qTheta q (x / z k)) ∧
        (∀ k : Fin 2, z k ≠ 0) ∧
        (∀ j k : Fin 2, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k) ∧
        SpectralBAE2 (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ κ' 2 0 z ∧
        (∀ k : Fin 2, ∀ n : ℕ,
          auxH t 2 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
            (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 2 0 q ξ ω (q ^ n * z k) ≠ 0)) ∧
        (∀ k : Fin 2, ∀ n : ℕ,
          auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
            (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
              auxH t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) ∧
        ∃ Q' : Polynomial ℂ, Q'.natDegree ≤ 0 ∧ BaxterTQEquation t Q' q ξ ω 2 0 ∧
          ∀ x : ℂ, x ≠ 0 →
            wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x ≠ 0 →
            Q'.eval x =
              spectralCandidate (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ ω κ' 2 0 x) := by
  intro q ξ ω Q t z κ'
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, hγ₀, hγ₀'⟩ := unit_omega_param_bounds q ξ ω (N := 2) (S := 0)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [ξ]) (by norm_num [ξ]) (by norm_num [ω])
    (by omega)
  have hden := one_sub_ne_zero_of_norm_lt_one hγ₀
  have hres := res_ne_one_of_norm_lt_one hq1 hγ₀
  have hres' := res_ne_one_of_norm_lt_one hq1 hγ₀'
  obtain ⟨ht, hTQ⟩ := transfer_N2_S0_props
  have ht0 := (isTransferMatrix_iff.mp ht).2.2.1
  let Θ : ℂ → ℂ := wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0
  have hΘ_one : Θ 1 = 0 := by
    dsimp only [Θ]; rw [wronskianTheta_N2_S0_formula (by norm_num : (1 : ℂ) ≠ 0)]
    have hH'1 : auxHPrime t 2 0 q ξ ω 1 = auxH t 2 0 q ξ ω 1 := by
      simpa [q, ξ, ω, t] using auxHPrime_N2_S0_eq_auxH_inv 1
    rw [hH'1, one_pow, one_mul, mul_one, div_one, sub_self, mul_zero]
  have hΘ_neg_one : Θ (-1) = 0 := by
    dsimp only [Θ]; rw [wronskianTheta_N2_S0_formula (by norm_num : (-1 : ℂ) ≠ 0)]
    have hH'm1 : auxHPrime t 2 0 q ξ ω (-1) = auxH t 2 0 q ξ ω (-1) := by
      simpa [q, ξ, ω, t] using auxHPrime_N2_S0_eq_auxH_inv (-1)
    rw [hH'm1, neg_one_sq, one_mul, show ξ / -1 = ξ * -1 by ring, sub_self, mul_zero]
  have hH_four : auxH t 2 0 q ξ ω 4 ≠ 0 := by
    have hξx : ∀ m : ℕ, ξ * q ^ m * (1 / 4 : ℂ) ≠ 1 := fun m ↦ by
      rw [show ξ * q ^ m * (1 / 4 : ℂ) = (ξ * (1 / 4)) * q ^ m by ring]
      exact small_mul_pow_ne_one (by norm_num [ξ]) hq1.le m
    have heq := auxH_eq_tsum_qPochhammer hq0 hq1 hγ₀ hres ht0 (by simp) hTQ hξ0 hξx
      (fun _ ↦ by simp) (by simp)
    rw [show (1 / 4 : ℂ) / q = 4 by norm_num [q]] at heq
    have hts : ∑' m : ℕ, (ω * q ^ 0 * ξ ^ 2) ^ m /
        ((1 : Polynomial ℂ).eval (q ^ ((m : ℤ) - 1) * (1 / 4)) *
          (1 : Polynomial ℂ).eval (q ^ m * (1 / 4))) *
        (TauCeti.qPochhammer ((1 / 4 : ℂ) / ξ) q m /
          TauCeti.qPochhammer (ξ * (1 / 4)) q m) ^ 2 = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨k, rfl⟩
        rw [show (1 / 4 : ℂ) / ξ = 1 by norm_num [ξ], TauCeti.qPochhammer_one_left_succ,
          zero_div, zero_pow two_ne_zero, mul_zero]
    rw [heq, hts, mul_one]
    exact mul_ne_zero (mul_ne_zero hden (by simp)) (pow_ne_zero 2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [ξ])))
  have hΘ_four : Θ 4 ≠ 0 := by
    dsimp only [Θ]; rw [wronskianTheta_N2_S0_formula (by norm_num : (4 : ℂ) ≠ 0)]
    rw [show ξ * 4 = 1 by norm_num [ξ], TauCeti.qPochhammerInf_one_left, zero_pow two_ne_zero,
      mul_zero, zero_sub, mul_neg]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num [ξ]) (mul_ne_zero (mul_ne_zero (by norm_num)
      hH_four) (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1
        (by norm_num [ξ])))))
  obtain ⟨Θ_raw, w, hΘ_raw_ne, hw_ne, hw_prod, hΘ_w⟩ :=
    wronskianTheta_theta_factorization (by omega : 1 ≤ 2) hq0 hq1 hω0 ht hres hres'
      ⟨4, by norm_num, hΘ_four⟩
  obtain ⟨k₀, m₀, hwk₀⟩ : ∃ k₀ : Fin 2, ∃ m₀ : ℤ, w k₀ = q ^ (-m₀) := by
    have h0 := hΘ_w 1 one_ne_zero
    change Θ 1 = _ at h0
    rw [hΘ_one, Fin.prod_univ_two] at h0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hΘ_raw_ne) with hL | hR
    · obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero one_ne_zero (hw_ne 0))).mp hL
      rw [div_eq_iff (hw_ne 0)] at hm
      exact ⟨0, m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hm.symm⟩
    · obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero one_ne_zero (hw_ne 1))).mp hR
      rw [div_eq_iff (hw_ne 1)] at hm
      exact ⟨1, m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hm.symm⟩
  obtain ⟨k₁, m₁, hwk₁⟩ : ∃ k₁ : Fin 2, ∃ m₁ : ℤ, w k₁ = -(q ^ (-m₁)) := by
    have h0 := hΘ_w (-1) (by norm_num)
    change Θ (-1) = _ at h0
    rw [hΘ_neg_one, Fin.prod_univ_two] at h0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hΘ_raw_ne) with hL | hR
    · obtain ⟨m, hm⟩ :=
        (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero (by norm_num) (hw_ne 0))).mp hL
      rw [div_eq_iff (hw_ne 0)] at hm
      have h1 : q ^ m * (-w 0) = 1 := by rw [mul_neg, ← hm, neg_neg]
      exact ⟨0, m, by rw [zpow_neg, ← neg_inj, neg_neg]; exact eq_inv_of_mul_eq_one_right h1⟩
    · obtain ⟨m, hm⟩ :=
        (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero (by norm_num) (hw_ne 1))).mp hR
      rw [div_eq_iff (hw_ne 1)] at hm
      have h1 : q ^ m * (-w 1) = 1 := by rw [mul_neg, ← hm, neg_neg]
      exact ⟨1, m, by rw [zpow_neg, ← neg_inj, neg_neg]; exact eq_inv_of_mul_eq_one_right h1⟩
  have hk_ne : k₀ ≠ k₁ := by
    intro heq; rw [← heq, hwk₀] at hwk₁
    have hq_c : q = ((1 / 16 : ℝ) : ℂ) := by dsimp [q]; push_cast; norm_num
    rw [hq_c, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_neg] at hwk₁
    have hreal := Complex.ofReal_inj.mp hwk₁
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 16) (-m₀),
      zpow_pos (by norm_num : (0 : ℝ) < 1 / 16) (-m₁)]
  have hw_pair : w k₀ * w k₁ = -1 := by
    rw [Fin.prod_univ_two, show ω⁻¹ = -1 by norm_num [ω]] at hw_prod
    fin_cases k₀ <;> fin_cases k₁
    · exact False.elim (hk_ne rfl)
    · exact hw_prod
    · rw [mul_comm]; exact hw_prod
    · exact False.elim (hk_ne rfl)
  have hm_eq : m₁ = -m₀ := by
    rw [hwk₀, hwk₁, mul_neg, neg_inj, ← zpow_add₀ hq0] at hw_pair
    have hnorm := congrArg norm hw_pair
    rw [norm_zpow, norm_one] at hnorm
    have hnq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rcases lt_trichotomy (-m₀ + -m₁) 0 with hlt | _ | hgt
    · have hex : 1 ≤ (-(-m₀ + -m₁)).toNat := by omega
      rw [show (-m₀ + -m₁) = -(((-(-m₀ + -m₁)).toNat : ℤ)) by omega, zpow_neg, zpow_natCast]
        at hnorm
      have hlt1 := pow_lt_one₀ hnq_pos.le hq1 (by omega : (-(-m₀ + -m₁)).toNat ≠ 0)
      have hgt1 := (one_lt_inv₀ (pow_pos hnq_pos _)).mpr hlt1
      linarith
    · omega
    · rw [show (-m₀ + -m₁) = (((-m₀ + -m₁).toNat : ℕ) : ℤ) by omega, zpow_natCast] at hnorm
      have hlt1 := pow_lt_one₀ hnq_pos.le hq1 (by omega : (-m₀ + -m₁).toNat ≠ 0)
      linarith
  let c₀ : ℂ := (-1 : ℂ) ^ m₀ * q ^ (-(m₀ * (m₀ - 1) / 2))
  let c₁ : ℂ := (-1 : ℂ) ^ (-m₀) * q ^ (-((-m₀) * (-m₀ - 1) / 2))
  let Θ_0 : ℂ := Θ_raw * c₀ * c₁ * (-1 : ℂ) ^ m₀
  have hΘ0 : Θ_0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hΘ_raw_ne
      (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0)))
      (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0)))
      (zpow_ne_zero _ (by norm_num))
  have hΘ_prod : ∀ x : ℂ, x ≠ 0 → Θ x = Θ_0 * ∏ k : Fin 2, TauCeti.qTheta q (x / z k) := by
    intro x hx
    change wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x = _
    rw [hΘ_w x hx]
    have hperm : ∏ k : Fin 2, TauCeti.qTheta q (x / w k) =
        TauCeti.qTheta q (x / w k₀) * TauCeti.qTheta q (x / w k₁) := by
      rw [Fin.prod_univ_two]
      fin_cases k₀ <;> fin_cases k₁
      · exact False.elim (hk_ne rfl)
      · rfl
      · exact mul_comm _ _
      · exact False.elim (hk_ne rfl)
    have hdiv0 : x / w k₀ = q ^ m₀ * x := by
      rw [hwk₀, div_eq_mul_inv, ← zpow_neg, neg_neg, mul_comm]
    have hdiv1 : x / w k₁ = q ^ (-m₀) * (-x) := by
      rw [hwk₁, hm_eq, neg_neg, div_neg, div_eq_mul_inv, ← zpow_neg, mul_comm, neg_mul_eq_mul_neg]
    have hq0_th := TauCeti.qTheta_zpow_mul hq1 hq0 hx m₀
    have hq1_th := TauCeti.qTheta_zpow_mul hq1 hq0 (neg_ne_zero.mpr hx) (-m₀)
    rw [neg_neg] at hq1_th
    have hxz : x ^ (-m₀) * (-x) ^ m₀ = (-1 : ℂ) ^ m₀ := by
      rw [neg_eq_neg_one_mul x, mul_zpow, zpow_neg, mul_comm ((-1 : ℂ) ^ m₀) (x ^ m₀),
        ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero m₀ hx), one_mul]
    rw [hperm, hdiv0, hdiv1, hq0_th, hq1_th, Fin.prod_univ_two]
    have hz_eval : z 0 = 1 ∧ z 1 = -1 := ⟨rfl, rfl⟩
    rw [hz_eval.1, hz_eval.2, div_one, div_neg, div_one]
    dsimp only [Θ_0, c₀, c₁]
    calc Θ_raw *
          ((-1 : ℂ) ^ m₀ * q ^ (-(m₀ * (m₀ - 1) / 2)) * x ^ (-m₀) * TauCeti.qTheta q x *
            ((-1 : ℂ) ^ (-m₀) * q ^ (-((-m₀) * (-m₀ - 1) / 2)) * (-x) ^ m₀ *
              TauCeti.qTheta q (-x)))
        = Θ_raw * ((-1 : ℂ) ^ m₀ * q ^ (-(m₀ * (m₀ - 1) / 2))) *
            ((-1 : ℂ) ^ (-m₀) * q ^ (-((-m₀) * (-m₀ - 1) / 2))) *
            (x ^ (-m₀) * (-x) ^ m₀) * (TauCeti.qTheta q x * TauCeti.qTheta q (-x)) := by ring
      _ = Θ_raw * ((-1 : ℂ) ^ m₀ * q ^ (-(m₀ * (m₀ - 1) / 2))) *
            ((-1 : ℂ) ^ (-m₀) * q ^ (-((-m₀) * (-m₀ - 1) / 2))) * (-1 : ℂ) ^ m₀ *
            (TauCeti.qTheta q x * TauCeti.qTheta q (-x)) := by rw [hxz]
  have hz_ne : ∀ k : Fin 2, z k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [z]
  have hz_disj : ∀ j k : Fin 2, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k := fun j k hjk m heq ↦ by
    have hq_c : q = ((1 / 16 : ℝ) : ℂ) := by dsimp [q]; push_cast; norm_num
    rw [hq_c, ← Complex.ofReal_zpow] at heq
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · have hreal : (1 : ℝ) = -((1 / 16 : ℝ) ^ m) := Complex.ofReal_inj.mp (by simpa [z] using heq)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 16) m]
    · have hreal : (-1 : ℝ) = (1 / 16 : ℝ) ^ m := Complex.ofReal_inj.mp (by simpa [z] using heq)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 16) m]
    · exact hjk rfl
  have hz_root : ∀ k : Fin 2, Θ (z k) = 0 := fun k ↦ by
    rw [hΘ_prod (z k) (hz_ne k), Fin.prod_univ_two]
    fin_cases k <;> simp [z, TauCeti.qTheta_one]
  have hBAE2 := baxterTQEquation_implies_spectralBAE2 hq0 hq1 hω0 ht hres hres' hden
    (by simp [Q] : Q.natDegree ≤ 0) (by simp [Q]) hTQ hz_ne hz_root
  have h_up : ∀ k : Fin 2, ∀ n : ℕ,
      auxH t 2 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 2 0 q ξ ω (q ^ n * z k) ≠ 0) := by
    intro k n; left; fin_cases k
    · simpa [q, ξ, ω, t, z] using auxH_N2_S0_shift_ne_zero 1 (Or.inl rfl) n
    · simpa [q, ξ, ω, t, z] using auxH_N2_S0_shift_ne_zero (-1) (Or.inr rfl) n
  have h_down : ∀ k : Fin 2, ∀ n : ℕ,
      auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0) := by
    intro k n; left; fin_cases k
    · change auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * 1) ≠ 0
      rw [mul_one,
        show auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ))) = auxH t 2 0 q ξ ω (q ^ (-(n : ℤ)))⁻¹ by
          simpa [q, ξ, ω, t] using auxHPrime_N2_S0_eq_auxH_inv (q ^ (-(n : ℤ))),
        zpow_neg, zpow_natCast, inv_inv]
      simpa [q, ξ, ω, t] using auxH_N2_S0_shift_ne_zero 1 (Or.inl rfl) n
    · change auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * -1) ≠ 0
      rw [show auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * -1) =
            auxH t 2 0 q ξ ω (q ^ (-(n : ℤ)) * -1)⁻¹ by
          simpa [q, ξ, ω, t] using auxHPrime_N2_S0_eq_auxH_inv (q ^ (-(n : ℤ)) * -1),
        show (q ^ (-(n : ℤ)) * -1)⁻¹ = q ^ n * ((-1 : ℝ) : ℂ) by
          rw [zpow_neg, zpow_natCast, mul_neg_one, inv_neg, inv_inv]; push_cast; ring]
      simpa [q, ξ, ω, t] using auxH_N2_S0_shift_ne_zero (-1) (Or.inr rfl) n
  have hconv := spectralBAE2_implies_baxterTQEquation hq0 hq1 hω0 ht hres hres' hΘ0 hz_ne hz_disj
    hΘ_prod hBAE2 h_up h_down
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, ht, hTQ, hres, hres', Θ_0, hΘ0, hΘ_prod, hz_ne, hz_disj,
    hBAE2, h_up, h_down, hconv⟩

/-! ### 5. Full converse spectral witnesses and Ramanujan / general bilateral witness -/

/-- Full converse spectral witness at $N = 1$, $S = 0$, $q = 1 / 4$, $\xi = 1 / 2$, $\omega = 1$,
$Q(x) = 1$, $t(x) = \frac{3}{2}(1 - x)$, and $z = ![1]$, inhabiting every hypothesis and
conclusion of `spectralBAE2_implies_baxterTQEquation_full`. -/
theorem spectralBAE2_converse_N1_full_witness :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 2
    let ω : ℂ := 1
    let Q : Polynomial ℂ := 1
    let t : Polynomial ℂ := C (3 / 2) - C (3 / 2) * X
    let z : Fin 1 → ℂ := ![1]
    let κ' : ℂ := Q.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 1) / (1 - ω * q ^ 0 * ξ ^ 1)
    let Θ_0 : ℂ := TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
      (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      1 - ω * q ^ 0 * ξ ^ 1 ≠ 0 ∧ IsTransferMatrix 1 0 q ξ ω t ∧
      BaxterTQEquation t Q q ξ ω 1 0 ∧
      (∀ n : ℕ, 1 ≤ n → ω * q ^ (0 + n) * ξ ^ 1 ≠ 1) ∧
      (∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (0 + n) * ξ ^ 1 ≠ 1) ∧
      Θ_0 ≠ 0 ∧ (∀ k : Fin 1, z k ≠ 0) ∧
      (∀ j k : Fin 1, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k) ∧
      (∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
          Θ_0 * ∏ k : Fin 1, TauCeti.qTheta q (x / z k)) ∧
      SpectralBAE2 (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ κ' 1 0 z ∧
      (∀ k : Fin 1, ∀ n : ℕ,
        auxH t 1 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
          (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 1 0 q ξ ω (q ^ n * z k) ≠ 0)) ∧
      (∀ k : Fin 1, ∀ n : ℕ,
        auxHPrime t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
          (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
            auxH t 1 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) ∧
      ∃ Q' : Polynomial ℂ, Q'.natDegree ≤ 0 ∧ Q'.eval 0 = 1 ∧
        BaxterTQEquation t Q' q ξ ω 1 0 ∧ BetheAnsatzEquations Q' q ξ ω 1 0 ∧
        Q'.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 1) = (1 - ω * q ^ 0 * ξ ^ 1) * κ' ∧
        (κ' ≠ 0 → 1 - ω⁻¹ * q ^ 0 * ξ ^ 1 ≠ 0 → Q'.natDegree = 0) ∧
        ∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x ≠ 0 →
          Q'.eval x =
            spectralCandidate (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ ω κ' 1 0 x := by
  intro q ξ ω Q t z κ' Θ_0
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, hden, ht, hTQ, hres, hres', hΘ0, hz_ne, hz_disj, hΘ_prod,
    hBAE2, _, _, h_up, h_down, _⟩ := spectralBAE2_converse_N1_witness
  have hconv := spectralBAE2_implies_baxterTQEquation_full hq0 hq1 hω0 ht hres hres' hden hΘ0
    hz_ne hz_disj hΘ_prod hBAE2 h_up h_down
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, hden, ht, hTQ, hres, hres', hΘ0, hz_ne, hz_disj, hΘ_prod,
    hBAE2, h_up, h_down, hconv⟩

/-- Multi-site ($N = 2, S = 0$) full converse spectral witness at $q = 1 / 16$, $\xi = 1 / 4$,
$\omega = -1$, $Q(x) = 1$, $t(x) = \frac{15}{16}(1 - x^2)$, and $z = ![1, -1]$, jointly
inhabiting every hypothesis and conclusion of `spectralBAE2_implies_baxterTQEquation_full`. -/
theorem spectralBAE2_converse_N2_full_witness :
    let q : ℂ := 1 / 16
    let ξ : ℂ := 1 / 4
    let ω : ℂ := -1
    let Q : Polynomial ℂ := 1
    let t : Polynomial ℂ := C (15 / 16) * (1 - X ^ 2)
    let z : Fin 2 → ℂ := ![1, -1]
    let κ' : ℂ := Q.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 2) / (1 - ω * q ^ 0 * ξ ^ 2)
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ξ ≠ 0 ∧ ‖ξ‖ < 1 ∧ ω ≠ 0 ∧
      1 - ω * q ^ 0 * ξ ^ 2 ≠ 0 ∧
      IsTransferMatrix 2 0 q ξ ω t ∧
      BaxterTQEquation t Q q ξ ω 2 0 ∧
      (∀ n : ℕ, 1 ≤ n → ω * q ^ (0 + n) * ξ ^ 2 ≠ 1) ∧
      (∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (0 + n) * ξ ^ 2 ≠ 1) ∧
      (∃ Θ_0 : ℂ, Θ_0 ≠ 0 ∧
        (∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x =
            Θ_0 * ∏ k : Fin 2, TauCeti.qTheta q (x / z k)) ∧
        (∀ k : Fin 2, z k ≠ 0) ∧
        (∀ j k : Fin 2, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k) ∧
        SpectralBAE2 (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ κ' 2 0 z ∧
        (∀ k : Fin 2, ∀ n : ℕ,
          auxH t 2 0 q ξ ω (q ^ n * z k) ≠ 0 ∨
            (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t 2 0 q ξ ω (q ^ n * z k) ≠ 0)) ∧
        (∀ k : Fin 2, ∀ n : ℕ,
          auxHPrime t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
            (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
              auxH t 2 0 q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0)) ∧
        ∃ Q' : Polynomial ℂ, Q'.natDegree ≤ 0 ∧ Q'.eval 0 = 1 ∧
          BaxterTQEquation t Q' q ξ ω 2 0 ∧ BetheAnsatzEquations Q' q ξ ω 2 0 ∧
          Q'.coeff 0 * ω * (1 - ω⁻¹ * q ^ 0 * ξ ^ 2) = (1 - ω * q ^ 0 * ξ ^ 2) * κ' ∧
          (κ' ≠ 0 → 1 - ω⁻¹ * q ^ 0 * ξ ^ 2 ≠ 0 → Q'.natDegree = 0) ∧
          ∀ x : ℂ, x ≠ 0 →
            wronskianTheta (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ 2 0 x ≠ 0 →
            Q'.eval x =
              spectralCandidate (auxH t 2 0 q ξ ω) (auxHPrime t 2 0 q ξ ω) q ξ ω κ' 2 0 x) := by
  intro q ξ ω Q t z κ'
  obtain ⟨hq0, hq1, hξ0, hξ1, hω0, ht, hTQ, hres, hres', Θ_0, hΘ0, hΘ_prod, hz_ne, hz_disj,
    hBAE2, h_up, h_down, _⟩ := spectralBAE2_converse_N2_witness
  have hden : 1 - ω * q ^ 0 * ξ ^ 2 ≠ 0 := by norm_num [ω, q, ξ]
  have hconv := spectralBAE2_implies_baxterTQEquation_full hq0 hq1 hω0 ht hres hres' hden hΘ0
    hz_ne hz_disj hΘ_prod hBAE2 h_up h_down
  exact ⟨hq0, hq1, hξ0, hξ1, hω0, hden, ht, hTQ, hres, hres', Θ_0, hΘ0, hΘ_prod, hz_ne, hz_disj,
    hBAE2, h_up, h_down, hconv⟩

/-- Constructive joint non-vacuity witness at $N = 1$, $S = 0$, $q = 1 / 4$, $\xi = 1 / 2$,
$\omega = 3 / 4$, and $x = 1 / 3$ (with $|\omega \xi| = 3 / 8 < 1$ and
$|\omega^{-1} \xi| = 2 / 3 < 1$), jointly inhabiting `ramanujan_psi11_specialization_N1_S0`,
`generalBilateralPsi_qShift`, `generalBilateralW_qShift`, `generalBilateralPsi_eq_div`, and
`generalBilateralW_specialization_eq` for $f = 1$, $z = \omega \xi$, $a = ![\xi]$,
and $b = ![\xi^{-1}]$. -/
theorem ramanujan_psi11_and_generalBilateral_witness :
    let q : ℂ := 1 / 4
    let ξ : ℂ := 1 / 2
    let ω : ℂ := 3 / 4
    let x : ℂ := 1 / 3
    let t : Polynomial ℂ := C (1 + ω * ξ) - C (ω + ξ) * X
    let f : ℂ → ℂ := fun _ ↦ 1
    let z : ℂ := ω * ξ
    let a : Fin 1 → ℂ := ![ξ]
    let b : Fin 1 → ℂ := ![ξ⁻¹]
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ω ≠ 0 ∧ ξ ≠ 0 ∧ ‖ω * ξ‖ < 1 ∧ ‖ω⁻¹ * ξ‖ < 1 ∧
      x ≠ 0 ∧ (∀ n : ℕ, ξ * q ^ n * x ≠ 1) ∧ (∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1) ∧
      z ≠ 0 ∧ (∀ k : Fin 1, a k ≠ 0) ∧
      (∀ k : Fin 1, 1 - x / a k ≠ 0) ∧ (∀ k : Fin 1, 1 - x / b k ≠ 0) ∧
      Summable (generalBilateralSummand f q z a b (q * x)) ∧
      (∏ k : Fin 1,
        TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q) ≠ 0 ∧
      HasSum (bilateralSummand 1 q ξ ω 1 0 x)
        (TauCeti.qPochhammerInf (ω * x) q * TauCeti.qPochhammerInf (q / (ω * x)) q *
          TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
        (TauCeti.qPochhammerInf (ω * ξ) q * TauCeti.qPochhammerInf (ξ / ω) q *
          TauCeti.qPochhammerInf (ξ * x) q * TauCeti.qPochhammerInf (q * ξ / x) q)) ∧
      wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x =
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (ξ ^ 2) q /
          (TauCeti.qPochhammerInf (q * ω * ξ) q * TauCeti.qPochhammerInf (q * ξ / ω) q)) *
          TauCeti.qTheta q (x / ω⁻¹) ∧
      generalBilateralPsi f q z a b x =
        (z * ∏ k : Fin 1, (1 - x / a k) / (1 - x / b k)) *
          generalBilateralPsi f q z a b (q * x) ∧
      generalBilateralW f q z a b x =
        z * ((-x) ^ 1 / ∏ k : Fin 1, a k) * generalBilateralW f q z a b (q * x) ∧
      generalBilateralPsi f q z a b x =
        generalBilateralW f q z a b x /
          ∏ k : Fin 1,
            TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q ∧
      generalBilateralW f q z a b x =
        (q / x) ^ 0 /
          ((1 : Polynomial ℂ).coeff 0 * (1 - ω * q ^ 0 * ξ ^ 1) * (1 - ω⁻¹ * q ^ 0 * ξ ^ 1)) *
            wronskianTheta (auxH t 1 0 q ξ ω) (auxHPrime t 1 0 q ξ ω) q ξ 1 0 x := by
  intro q ξ ω x t f z a b
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hω : ω ≠ 0 := by norm_num [ω]
  have hξ : ξ ≠ 0 := by norm_num [ξ]
  have hγ₀ : ‖ω * ξ‖ < 1 := by norm_num [ω, ξ]
  have hγ₀' : ‖ω⁻¹ * ξ‖ < 1 := by norm_num [ω, ξ]
  have hx : x ≠ 0 := by norm_num [x]
  have hξx_pos : ∀ n : ℕ, ξ * q ^ n * x ≠ 1 := fun n ↦ by
    rw [show ξ * q ^ n * x = (ξ * x) * q ^ n by ring]
    exact small_mul_pow_ne_one (by norm_num [ξ, x]) hq1.le n
  have hξx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / x ≠ 1 := fun n ↦ by
    rw [show q ^ (n + 1) * ξ / x = (q * ξ / x) * q ^ n by rw [pow_succ']; ring]
    exact small_mul_pow_ne_one (by norm_num [q, ξ, x]) hq1.le n
  obtain ⟨_, hram_sum, hram_wr⟩ :=
    ramanujan_psi11_specialization_N1_S0 hq0 hq1 hω hξ hγ₀ hγ₀' hx hξx_pos hξx_neg
  have hz0 : z ≠ 0 := mul_ne_zero hω hξ
  have ha0 : ∀ k : Fin 1, a k ≠ 0 := fun k ↦ by fin_cases k; exact hξ
  have ha : ∀ k : Fin 1, 1 - x / a k ≠ 0 := fun k ↦ by fin_cases k; norm_num [a, x, ξ]
  have hb : ∀ k : Fin 1, 1 - x / b k ≠ 0 := fun k ↦ by fin_cases k; norm_num [b, x, ξ]
  have ht_deg : t.natDegree ≤ 1 := by
    dsimp only [t]; rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      (by rw [natDegree_neg]; exact (natDegree_C_mul_le _ X).trans (by simp)))
  have ht0 : t.coeff 0 = 1 + ω * q ^ 0 * ξ ^ 1 := by dsimp [t, q, ξ, ω]; simp
  have ht1 : t.coeff 1 = (-1 : ℂ) ^ 1 * (ω + q ^ 0 * ξ ^ 1) := by
    dsimp [t, q, ξ, ω]
    simp only [coeff_C, coeff_C_mul_X, one_ne_zero, ↓reduceIte]
    norm_num
  have ht : IsTransferMatrix 1 0 q ξ ω t := isTransferMatrix_iff.mpr ⟨le_rfl, ht_deg, ht0, ht1⟩
  have hTQ : BaxterTQEquation t 1 q ξ ω 1 0 := by
    rw [baxterTQEquation_iff]; intro y; dsimp only [t]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, pow_zero, pow_one, mul_one]
    ring
  have hγ₀_NS : ‖ω * q ^ 0 * ξ ^ 1‖ < 1 := by simpa using hγ₀
  have hγ₀'_NS : ‖ω⁻¹ * q ^ 0 * ξ ^ 1‖ < 1 := by simpa using hγ₀'
  have hξqx_pos : ∀ n : ℕ, ξ * q ^ n * (q * x) ≠ 1 := fun n ↦ by
    rw [show ξ * q ^ n * (q * x) = (ξ * (q * x)) * q ^ n by ring]
    exact small_mul_pow_ne_one (by norm_num [ξ, q, x]) hq1.le n
  have hξqx_neg : ∀ n : ℕ, q ^ (n + 1) * ξ / (q * x) ≠ 1 := fun n ↦ by
    rcases n with _ | m
    · norm_num [q, ξ, x]
    · rw [show q ^ (m + 1 + 1) * ξ / (q * x) = (q * ξ / x) * q ^ m by
        rw [pow_succ', pow_succ']; field_simp [hq0]]
      exact small_mul_pow_ne_one (by norm_num [q, ξ, x]) hq1.le m
  have hsum_bi_qx := (bilateral_qHypergeometric_identity hq0 hq1 hω hγ₀_NS hγ₀'_NS ht
    (by simp) (by simp) (by simp) hTQ (mul_ne_zero hq0 hx) hξ hξqx_pos hξqx_neg
    (fun _ ↦ by simp)).summable
  have hsum_qx : Summable (generalBilateralSummand f q z a b (q * x)) :=
    hsum_bi_qx.congr fun n ↦ by
      rw [bilateralSummand_eq_generalBilateralSummand 1 hq0 ξ ω 1 0 (q * x) n]
      have hf_eq : (fun y ↦ (Polynomial.eval (y / q) (1 : Polynomial ℂ) *
          Polynomial.eval y (1 : Polynomial ℂ))⁻¹) = f := by ext y; simp [f]
      have hz_eq : ω * q ^ 0 * ξ ^ 1 = z := by simp [z]
      have ha_eq : (fun _ : Fin 1 ↦ ξ) = a := by ext k; fin_cases k; rfl
      have hb_eq : (fun _ : Fin 1 ↦ ξ⁻¹) = b := by ext k; fin_cases k; rfl
      rw [hf_eq, hz_eq, ha_eq, hb_eq]
  have hden_prod : (∏ k : Fin 1,
      TauCeti.qPochhammerInf (x / b k) q * TauCeti.qPochhammerInf (q * a k / x) q) ≠ 0 := by
    rw [Fin.prod_univ_one]
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [x, b, ξ]))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [q, a, ξ, x]))
  have hpsi_q := generalBilateralPsi_qShift f hq0 hz0 ha hb hsum_qx
  have hw_q := generalBilateralW_qShift f hq0 hq1 hz0 hx ha0 ha hb hsum_qx
  have hpsi_div := generalBilateralPsi_eq_div f q z a b x hden_prod
  have hw_spec := generalBilateralW_specialization_eq hq0 hq1 hω hγ₀_NS hγ₀'_NS ht
    (by simp) (by simp) (by simp) hTQ hx hξ hξx_pos hξx_neg (fun _ ↦ by simp)
  have hf_eq : (fun y ↦ (Polynomial.eval (y / q) (1 : Polynomial ℂ) *
      Polynomial.eval y (1 : Polynomial ℂ))⁻¹) = f := by ext y; simp [f]
  have hz_eq : ω * q ^ 0 * ξ ^ 1 = z := by simp [z]
  have ha_eq : (fun _ : Fin 1 ↦ ξ) = a := by ext k; fin_cases k; rfl
  have hb_eq : (fun _ : Fin 1 ↦ ξ⁻¹) = b := by ext k; fin_cases k; rfl
  conv_lhs at hw_spec => rw [hf_eq, hz_eq, ha_eq, hb_eq]
  exact ⟨hq0, hq1, hω, hξ, hγ₀, hγ₀', hx, hξx_pos, hξx_neg, hz0, ha0, ha, hb,
    hsum_qx, hden_prod, hram_sum, hram_wr, hpsi_q, hw_q, hpsi_div, hw_spec⟩

/-! ### 6. Root-based spectral equivalence, Bethe-root TQ uniqueness, and Ramanujan witness -/

/-- Constructive joint non-vacuity witness inhabiting the root-based spectral equivalence,
$\kappa'$-elimination, $\theta$-factorization of $W(x)$, Bethe-root $TQ$-existence/uniqueness, and
general-parameter Ramanujan ${}_1\psi_1$ specialization:
1. At $N = 2, S = 0, q = 1 / 16, \xi = 1 / 4, \omega = -1, Q = 1$,
   $t(x) = \frac{15}{16}(1 - x^2), z = ![1, -1], x = 2$: inhabits `mkTransferPoly_injective`,
   `exists_roots_spectralBAE2_of_baxterTQEquation`,
   `spectralBAE2_implies_baxterTQEquation_of_roots`, `spectralBAE2_iff_eliminated_kappaPrime`
   (including the explicit $k = 1$ vs. $k = 0$ ratio equality), and
   `generalBilateralW_specialization_theta_factorization` (both universally and at $x = 2$).
2. At $N = 1, S = 1, q = 1 / 4, \xi = 1 / 8, \omega = -1, w = ![1]$: inhabits
   `existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots` for
   $Q(x) = \prod_{j : \mathrm{Fin}\, 1} (1 - w_j^{-1} x)$.
3. At $a = 1 / 2, b = 1 / 8, q = 1 / 4, z = 1 / 3$: inhabits all convergence hypotheses and
   conclusions of `ramanujan_psi11_eq_betheAnsatz_N1_S0`. -/
theorem spectralBAE2_roots_equivalence_witness :
    let q₁ : ℂ := 1 / 16
    let ξ₁ : ℂ := 1 / 4
    let ω₁ : ℂ := -1
    let Q₁ : Polynomial ℂ := 1
    let t₁ : Polynomial ℂ := C (15 / 16) * (1 - X ^ 2)
    let z₁ : Fin 2 → ℂ := ![1, -1]
    let x₁ : ℂ := 2
    let κ'₁ : ℂ := Q₁.coeff 0 * ω₁ * (1 - ω₁⁻¹ * q₁ ^ 0 * ξ₁ ^ 2) / (1 - ω₁ * q₁ ^ 0 * ξ₁ ^ 2)
    let q₂ : ℂ := 1 / 4
    let ξ₂ : ℂ := 1 / 8
    let ω₂ : ℂ := -1
    let w₂ : Fin 1 → ℂ := ![1]
    let Q₂ : Polynomial ℂ := ∏ j : Fin 1, (1 - C (w₂ j)⁻¹ * X)
    let a₃ : ℂ := 1 / 2
    let b₃ : ℂ := 1 / 8
    let q₃ : ℂ := 1 / 4
    let z₃ : ℂ := 1 / 3
    Function.Injective (mkTransferPoly 2 0 q₁ ξ₁ ω₁) ∧
      (∃ (Θ₀ : ℂ) (z : Fin 2 → ℂ),
        Θ₀ ≠ 0 ∧ (∀ k : Fin 2, z k ≠ 0) ∧ (∏ k : Fin 2, z k) = ω₁⁻¹ ∧
          (∀ x : ℂ, x ≠ 0 →
            wronskianTheta (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ 2 0 x =
              Θ₀ * ∏ k : Fin 2, TauCeti.qTheta q₁ (x / z k)) ∧
          SpectralBAE2 (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ κ'₁ 2 0 z) ∧
      (∃ Q' : Polynomial ℂ, Q'.natDegree ≤ 0 ∧ Q'.eval 0 = 1 ∧
        BaxterTQEquation t₁ Q' q₁ ξ₁ ω₁ 2 0 ∧ BetheAnsatzEquations Q' q₁ ξ₁ ω₁ 2 0 ∧
        Q'.coeff 0 * ω₁ * (1 - ω₁⁻¹ * q₁ ^ 0 * ξ₁ ^ 2) = (1 - ω₁ * q₁ ^ 0 * ξ₁ ^ 2) * κ'₁ ∧
        (κ'₁ ≠ 0 → 1 - ω₁⁻¹ * q₁ ^ 0 * ξ₁ ^ 2 ≠ 0 → Q'.natDegree = 0) ∧
        ∀ x : ℂ, x ≠ 0 →
          wronskianTheta (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ 2 0 x ≠ 0 →
          Q'.eval x =
            spectralCandidate (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁)
              q₁ ξ₁ ω₁ κ'₁ 2 0 x) ∧
      ((∃ κ' : ℂ,
          SpectralBAE2 (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ κ' 2 0 z₁) ↔
        ∀ k : Fin 2,
          -(auxHPrime t₁ 2 0 q₁ ξ₁ ω₁ (z₁ k) * (TauCeti.qPochhammerInf (ξ₁ * z₁ k) q₁) ^ 2) /
              ((z₁ k) ^ 0 * (-z₁ k) ^ 2 * auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ k) *
                (TauCeti.qPochhammerInf (ξ₁ / z₁ k) q₁) ^ 2) =
            -(auxHPrime t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 0) * (TauCeti.qPochhammerInf (ξ₁ * z₁ 0) q₁) ^ 2) /
              ((z₁ 0) ^ 0 * (-z₁ 0) ^ 2 * auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 0) *
                (TauCeti.qPochhammerInf (ξ₁ / z₁ 0) q₁) ^ 2)) ∧
      (-(auxHPrime t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 1) * (TauCeti.qPochhammerInf (ξ₁ * z₁ 1) q₁) ^ 2) /
          ((z₁ 1) ^ 0 * (-z₁ 1) ^ 2 * auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 1) *
            (TauCeti.qPochhammerInf (ξ₁ / z₁ 1) q₁) ^ 2) =
        -(auxHPrime t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 0) * (TauCeti.qPochhammerInf (ξ₁ * z₁ 0) q₁) ^ 2) /
          ((z₁ 0) ^ 0 * (-z₁ 0) ^ 2 * auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ 0) *
            (TauCeti.qPochhammerInf (ξ₁ / z₁ 0) q₁) ^ 2)) ∧
      (∃ (Θ₀ : ℂ) (z : Fin 2 → ℂ),
        Θ₀ ≠ 0 ∧ (∀ k : Fin 2, z k ≠ 0) ∧ (∏ k : Fin 2, z k) = ω₁⁻¹ ∧
          generalBilateralW (fun y : ℂ ↦ (Q₁.eval (y / q₁) * Q₁.eval y)⁻¹) q₁
              (ω₁ * q₁ ^ 0 * ξ₁ ^ 2) (fun _ : Fin 2 ↦ ξ₁) (fun _ : Fin 2 ↦ ξ₁⁻¹) x₁ =
            (q₁ / x₁) ^ 0 /
              (Q₁.coeff 0 * (1 - ω₁ * q₁ ^ 0 * ξ₁ ^ 2) * (1 - ω₁⁻¹ * q₁ ^ 0 * ξ₁ ^ 2)) *
              (Θ₀ * ∏ k : Fin 2, TauCeti.qTheta q₁ (x₁ / z k))) ∧
      (Q₂.natDegree = 1 ∧ Q₂.eval 0 = 1 ∧ Q₂.Separable ∧
        ∃! t : Polynomial ℂ, IsTransferMatrix 1 1 q₂ ξ₂ ω₂ t ∧ BaxterTQEquation t Q₂ q₂ ξ₂ ω₂ 1 1) ∧
      (a₃ ≠ 0 ∧ b₃ ≠ 0 ∧ q₃ ≠ 0 ∧ ‖q₃‖ < 1 ∧ ‖b₃‖ < ‖a₃ * z₃‖ ∧ ‖z₃‖ < 1 ∧
        TauCeti.qPochhammerInf b₃ q₃ ≠ 0 ∧ TauCeti.qPochhammerInf (q₃ / a₃) q₃ ≠ 0 ∧
        ∃ ξ ω x : ℂ, ξ ≠ 0 ∧ ω ≠ 0 ∧ x ≠ 0 ∧
          (∀ n : ℤ, QCalculus.psi11Ratio a₃ b₃ q₃ n * z₃ ^ n = bilateralSummand 1 q₃ ξ ω 1 0 x n) ∧
          HasSum (fun n : ℤ ↦ QCalculus.psi11Ratio a₃ b₃ q₃ n * z₃ ^ n)
            (TauCeti.qPochhammerInf q₃ q₃ * TauCeti.qPochhammerInf (b₃ / a₃) q₃ *
              TauCeti.qPochhammerInf (a₃ * z₃) q₃ * TauCeti.qPochhammerInf (q₃ / (a₃ * z₃)) q₃ /
            (TauCeti.qPochhammerInf b₃ q₃ * TauCeti.qPochhammerInf (q₃ / a₃) q₃ *
              TauCeti.qPochhammerInf z₃ q₃ * TauCeti.qPochhammerInf (b₃ / (a₃ * z₃)) q₃))) := by
  intro q₁ ξ₁ ω₁ Q₁ t₁ z₁ x₁ κ'₁ q₂ ξ₂ ω₂ w₂ Q₂ a₃ b₃ q₃ z₃
  have hinj := mkTransferPoly_injective (S := 0) (by omega : 1 ≤ 2) q₁ ξ₁ ω₁
  obtain ⟨hq0, hq1, hξ0, _, hω0, ht, hTQ, hres, hres', Θ_0, hΘ0, hΘ_prod, hz_ne, hz_disj,
    hBAE2, h_up, h_down, _⟩ := spectralBAE2_converse_N2_witness
  have hden : 1 - ω₁ * q₁ ^ 0 * ξ₁ ^ 2 ≠ 0 := by norm_num [ω₁, q₁, ξ₁]
  have hne : ∃ x₀ : ℂ, x₀ ≠ 0 ∧
      wronskianTheta (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ 2 0 x₀ ≠ 0 := by
    refine ⟨4, by norm_num, ?_⟩
    rw [hΘ_prod 4 (by norm_num), Fin.prod_univ_two]
    refine mul_ne_zero hΘ0 (mul_ne_zero ?_ ?_)
    · intro h0
      obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (by norm_num [z₁])).mp h0
      rw [show (![1, -1] : Fin 2 → ℂ) 0 = 1 from rfl, div_one,
        show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_zpow,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hm
      have hreal := Complex.ofReal_inj.mp hm
      cases m with
      | ofNat k =>
        rcases k with _ | k
        · norm_num at hreal
        · rw [Int.ofNat_eq_natCast, zpow_natCast] at hreal
          have hle : (1 / 16 : ℝ) ^ (k + 1) ≤ 1 / 16 :=
            pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
          linarith
      | negSucc k =>
        rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
          show ((1 / 16 : ℝ) ^ (k + 1))⁻¹ = (16 : ℝ) ^ (k + 1) by rw [one_div, inv_pow, inv_inv]]
          at hreal
        have hge : (16 : ℝ) ≤ (16 : ℝ) ^ (k + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_pos k)
        linarith
    · intro h0
      obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (by norm_num [z₁])).mp h0
      rw [show (![1, -1] : Fin 2 → ℂ) 1 = -1 from rfl, div_neg, div_one,
        show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_zpow,
        show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num] at hm
      have hreal := Complex.ofReal_inj.mp hm
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 16) m]
  have hroots := exists_roots_spectralBAE2_of_baxterTQEquation hq0 hq1 hω0 ht hres hres' hden
    (by simp) (by simp) hTQ hne
  have hz_prod : (∏ k : Fin 2, z₁ k) = ω₁⁻¹ := by rw [Fin.prod_univ_two]; norm_num [z₁, ω₁]
  have hz_root : ∀ k : Fin 2,
      wronskianTheta (auxH t₁ 2 0 q₁ ξ₁ ω₁) (auxHPrime t₁ 2 0 q₁ ξ₁ ω₁) q₁ ξ₁ 2 0 (z₁ k) = 0 :=
    fun k ↦ by
      rw [hΘ_prod (z₁ k) (hz_ne k), Fin.prod_univ_two]
      fin_cases k <;> simp [z₁, TauCeti.qTheta_one]
  have hconv_roots := spectralBAE2_implies_baxterTQEquation_of_roots hq0 hq1 hω0 ht hres hres' hden
    hne hz_ne hz_disj hz_prod hz_root hBAE2 h_up h_down
  have hden_elim : ∀ k : Fin 2,
      (z₁ k) ^ 0 * (-z₁ k) ^ 2 * auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ k) *
        (TauCeti.qPochhammerInf (ξ₁ / z₁ k) q₁) ^ 2 ≠ 0 := fun k ↦ by
    have hH_zk : auxH t₁ 2 0 q₁ ξ₁ ω₁ (z₁ k) ≠ 0 := by
      fin_cases k
      · simpa [q₁, ξ₁, ω₁, t₁, z₁] using auxH_N2_S0_shift_ne_zero 1 (Or.inl rfl) 0
      · simpa [q₁, ξ₁, ω₁, t₁, z₁] using auxH_N2_S0_shift_ne_zero (-1) (Or.inr rfl) 0
    have hpoch_zk : (TauCeti.qPochhammerInf (ξ₁ / z₁ k) q₁) ^ 2 ≠ 0 := by
      fin_cases k <;> exact pow_ne_zero 2
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [ξ₁, z₁]))
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero 2 (neg_ne_zero.mpr (hz_ne k)))) hH_zk)
      hpoch_zk
  have helim := spectralBAE2_iff_eliminated_kappaPrime (H' := auxHPrime t₁ 2 0 q₁ ξ₁ ω₁)
    (by omega : 1 ≤ 2) hden_elim
  have helim_k1 := (helim.mp ⟨κ'₁, hBAE2⟩) 1
  have hγ₀ : ‖ω₁ * q₁ ^ 0 * ξ₁ ^ 2‖ < 1 := by norm_num [ω₁, q₁, ξ₁]
  have hγ₀' : ‖ω₁⁻¹ * q₁ ^ 0 * ξ₁ ^ 2‖ < 1 := by norm_num [ω₁, q₁, ξ₁]
  obtain ⟨Θ₀_w, z_w, hΘ₀_w, hz_w_ne, hz_w_prod, hW_all⟩ :=
    generalBilateralW_specialization_theta_factorization (by omega : 1 ≤ 2) hq0 hq1 hω0 hγ₀ hγ₀'
      ht (by simp) (by simp) (by simp) hTQ hne
  have hW_x1 := hW_all (x := x₁) (by dsimp [x₁]; norm_num) hξ0
    (fun n ↦ by
      rw [show ξ₁ * q₁ ^ n * x₁ = (ξ₁ * x₁) * q₁ ^ n by ring]
      exact small_mul_pow_ne_one (by norm_num [ξ₁, x₁]) hq1.le n)
    (fun n ↦ by
      rw [show q₁ ^ (n + 1) * ξ₁ / x₁ = (q₁ * ξ₁ / x₁) * q₁ ^ n by rw [pow_succ']; ring]
      exact small_mul_pow_ne_one (by norm_num [q₁, ξ₁, x₁]) hq1.le n)
    (fun _ ↦ by simp)
  have hroots2 := existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots
    (N := 1) (S := 1) (q := q₂) (ξ := ξ₂) (ω := ω₂) (w := w₂)
    le_rfl (by dsimp [q₂]; norm_num) (fun j ↦ by fin_cases j; dsimp [w₂]; norm_num)
    (fun i j _ ↦ Subsingleton.elim i j)
    (fun j ↦ by
      fin_cases j
      simp only [Fin.prod_univ_one, eval_sub, eval_one, eval_mul, eval_C, eval_X, pow_one]
      dsimp only [w₂, q₂, ξ₂, ω₂]
      norm_num)
  have ha3 : a₃ ≠ 0 := by norm_num [a₃]
  have hb3 : b₃ ≠ 0 := by norm_num [b₃]
  have hq3 : q₃ ≠ 0 := by norm_num [q₃]
  have hq3_1 : ‖q₃‖ < 1 := by norm_num [q₃]
  have hbz3 : ‖b₃‖ < ‖a₃ * z₃‖ := by norm_num [a₃, b₃, z₃]
  have hz3_1 : ‖z₃‖ < 1 := by norm_num [z₃]
  have hb3_inf : TauCeti.qPochhammerInf b₃ q₃ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3_1 (by norm_num [b₃])
  have hqa3_inf : TauCeti.qPochhammerInf (q₃ / a₃) q₃ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3_1 (by norm_num [q₃, a₃])
  have hram3 := ramanujan_psi11_eq_betheAnsatz_N1_S0 ha3 hb3 hq3 hq3_1 hbz3 hz3_1 hb3_inf hqa3_inf
  exact ⟨hinj, hroots, hconv_roots, helim, helim_k1,
    ⟨Θ₀_w, z_w, hΘ₀_w, hz_w_ne, hz_w_prod, hW_x1⟩, hroots2,
    ha3, hb3, hq3, hq3_1, hbz3, hz3_1, hb3_inf, hqa3_inf, hram3⟩

end Papers.arxiv_2303_17729
