module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2304_01738.UqSl2ClebschGordan
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Tactic

/-!
# Basic Hypergeometric ${}_3\varphi_2$ Representation of $U_q(\mathfrak{sl}_2)$ q-CG Symbols

This module formalizes Eqs. (13)--(15) in Section 2 of
Ayaz Ahmed, P. Ramadevi, and Shoaib Akhtar, *Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$*
(`arXiv:2304.01738`), expressing the Kirillov--Reshetikhin closed-form $U_q(\mathfrak{sl}_2)$
quantum Clebsch--Gordan symbol (`uqSl2QCG`) as a terminating ${}_3\varphi_2$ basic hypergeometric
series (`QCalculus.phi32`) for all admissible quantum numbers.

## Main declarations

- `Papers.arxiv_2304_01738.qPochhammer_sq_eq_prod_qNumber`: conversion between $q$-Pochhammer
  symbols $(s^{2M}; s^2)_k$ and products of symmetric quantum integers $[M + r]_q$.
- `Papers.arxiv_2304_01738.uqSl2QCG_eq_phi32`: Atakishiyev--Suslov ${}_3\varphi_2$ basic
  hypergeometric identity (`\label{hyp-g-su2qcg}`, Eq. (15)) for all admissible
  `IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM` under `PosQParam s (twoJ1 + twoJ2 + 1)`
  ($q = s^2$), covering both real $q = e^\hbar$ ($s > 0, s \neq 1$) and $k$-th roots of unity
  $s = e^{i\pi/k}$ ($k > 2j_1 + 2j_2 + 1$).

## Source correspondence

- `main.tex`:
  - Eqs. (13)--(14): `qPochhammer_sq_eq_prod_qNumber`
  - Eq. (15) (`\label{hyp-g-su2qcg}`, lines 234--238): `uqSl2QCG_eq_phi32`

## Formalization Notes

None for the ${}_3\varphi_2$ basic hypergeometric representation.
-/

@[expose] public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Atakishiyev--Suslov ${}_3\varphi_2$ hypergeometric identity -/

private lemma complex_sqrt_of_real_nonneg_hyp {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  simp

/-- Conversion between $q$-Pochhammer symbols $(s^{2M}; s^2)_k$ and symmetric quantum numbers
for integer shifts $M \in \mathbb{Z}$. -/
theorem qPochhammer_sq_eq_prod_qNumber {s : ℂ} (hs0 : s ≠ 0) (hd : s - s⁻¹ ≠ 0)
    (M : ℤ) (k : ℕ) :
    TauCeti.qPochhammer (s ^ (2 * M)) (s ^ 2) k =
      (-1 : ℂ) ^ k * (s - s⁻¹) ^ k * s ^ ((k : ℤ) * M + ((k * (k - 1) / 2 : ℕ) : ℤ)) *
        ∏ r ∈ Finset.range k, qNumber s (M + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ih, Finset.prod_range_succ, pow_succ, pow_succ]
    have hstep : 1 - s ^ (2 * M) * (s ^ 2) ^ k =
        (-1 : ℂ) * (s - s⁻¹) * s ^ (M + (k : ℤ)) * qNumber s (M + (k : ℤ)) := by
      have hq_def := qNumber_def s (M + (k : ℤ))
      rw [hq_def]
      have h1 : s ^ (M + (k : ℤ)) * s ^ (M + (k : ℤ)) = s ^ (2 * M) * (s ^ 2) ^ k := by
        rw [← zpow_add₀ hs0, ← zpow_natCast (s ^ 2) k, ← zpow_ofNat s 2, ← zpow_mul,
          ← zpow_add₀ hs0]
        congr 1
        ring
      have h2 : s ^ (M + (k : ℤ)) * s ^ (-(M + (k : ℤ))) = 1 := by
        rw [← zpow_add₀ hs0, add_neg_cancel, zpow_zero]
      have hs2_ne : s ^ 2 - 1 ≠ 0 := by
        intro h
        apply hd
        field_simp [hs0]
        rw [h, mul_zero]
      field_simp [hd, hs2_ne]
      calc (1 - s ^ (2 * M) * (s ^ 2) ^ k)
          = -(s ^ (M + (k : ℤ)) * s ^ (M + (k : ℤ))) +
              s ^ (M + (k : ℤ)) * s ^ (-(M + (k : ℤ))) := by rw [h1, h2]; ring
        _ = -(s ^ (M + (k : ℤ)) * (s ^ (M + (k : ℤ)) - s ^ (-(M + (k : ℤ))))) := by ring
    have hexp : s ^ ((k : ℤ) * M + ((k * (k - 1) / 2 : ℕ) : ℤ)) * s ^ (M + (k : ℤ)) =
        s ^ (((k + 1 : ℕ) : ℤ) * M + (((k + 1) * k / 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hs0]
      congr 1
      have hdiv : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ m =>
          have hm1 : m + 1 - 1 = m := by omega
          have hm2 : m + 1 + 1 = m + 2 := rfl
          rw [hm1, hm2]
          have hev : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
          have hev2 : 2 ∣ (m + 2) * (m + 1) := by
            have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [this]
            exact dvd_add hev (dvd_mul_right 2 _)
          rcases hev with ⟨q1, hq1⟩
          rcases hev2 with ⟨q2, hq2⟩
          rw [hq1, hq2, Nat.mul_div_cancel_left _ (by decide),
            Nat.mul_div_cancel_left _ (by decide)]
          have hlin : q2 = q1 + (m + 1) := by linarith
          omega
      rw [hdiv]
      push_cast
      ring
    calc (-1 : ℂ) ^ k * (s - s⁻¹) ^ k * s ^ ((k : ℤ) * M + ((k * (k - 1) / 2 : ℕ) : ℤ)) *
          (∏ r ∈ Finset.range k, qNumber s (M + ↑r)) * (1 - s ^ (2 * M) * (s ^ 2) ^ k)
        = (-1 : ℂ) ^ k * -1 * ((s - s⁻¹) ^ k * (s - s⁻¹)) *
            (s ^ ((k : ℤ) * M + ((k * (k - 1) / 2 : ℕ) : ℤ)) * s ^ (M + (k : ℤ))) *
            ((∏ r ∈ Finset.range k, qNumber s (M + ↑r)) * qNumber s (M + ↑k)) := by
          rw [hstep]; ring
      _ = (-1 : ℂ) ^ k * -1 * ((s - s⁻¹) ^ k * (s - s⁻¹)) *
            s ^ (((k + 1 : ℕ) : ℤ) * M + (((k + 1) * k / 2 : ℕ) : ℤ)) *
            ((∏ r ∈ Finset.range k, qNumber s (M + ↑r)) * qNumber s (M + ↑k)) := by
          rw [hexp]

private lemma prod_range_qNumber_neg_sub {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    {n k : ℕ} (hk : k ≤ n) (hn : n ≤ N) :
    ∏ r ∈ Finset.range k, qNumber s (-((n : ℤ)) + (r : ℤ)) =
      (-1 : ℂ) ^ k * (qFactorial s n / qFactorial s (n - k)) := by
  induction k with
  | zero => simp [div_self (hs.qFactorial_ne_zero hn)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_lt hk), pow_succ]
    have hq : qNumber s (-((n : ℤ)) + (k : ℤ)) = -qNumber s (((n - (k + 1) : ℕ) : ℤ) + 1) := by
      have : -((n : ℤ)) + (k : ℤ) = -(((n - (k + 1) : ℕ) : ℤ) + 1) := by omega
      rw [this, qNumber_neg]
    have hfac : qFactorial s (n - k) =
        qFactorial s (n - (k + 1)) * qNumber s (((n - (k + 1) : ℕ) : ℤ) + 1) := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this, qFactorial_succ]
    have hne1 := hs.qFactorial_ne_zero (n := n - (k + 1)) (by omega)
    have hne2 : qNumber s (((n - (k + 1) : ℕ) : ℤ) + 1) ≠ 0 := by
      rw [show (((n - (k + 1) : ℕ) : ℤ) + 1) = ((n - (k + 1) + 1 : ℕ) : ℤ) by omega]
      exact hs.qNumber_ne_zero (by omega) (by omega)
    rw [hq, hfac]
    field_simp [hne1, hne2]

private lemma prod_range_qNumber_succ_add {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (n k : ℕ) (hnk : n + k ≤ N) :
    ∏ r ∈ Finset.range k, qNumber s (((n : ℤ) + 1) + (r : ℤ)) =
      qFactorial s (n + k) / qFactorial s n := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero, Nat.add_zero, div_self (hs.qFactorial_ne_zero (n := n) (by omega))]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega), show n + (k + 1) = (n + k) + 1 by omega,
      qFactorial_succ]
    have hne := hs.qFactorial_ne_zero (n := n) (by omega)
    have harg : ((n : ℤ) + 1) + (k : ℤ) = ((n + k : ℕ) : ℤ) + 1 := by omega
    rw [harg]
    field_simp [hne]

/-- Core ${}_3\varphi_2$ term conversion for shifted summation indices $r \le \min(A, A_1)$ where
$A + A_1 - (B_1 + 1) + C - (D + 1) = (2j + 2m + 2)/2 - 1$. -/
private lemma phi32_term_eq_qFactorial_ratio {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (twoJ : ℕ) (twoM : ℤ) (h_even : (2 : ℤ) ∣ ((twoJ : ℤ) + twoM + 2))
    (A A1 B1 C D r : ℕ) (hrA : r ≤ A) (hrA1 : r ≤ A1) (hrC : r ≤ C)
    (hAN : A ≤ N) (hA1N : A1 ≤ N) (hB1rN : B1 + r ≤ N) (hCN : C ≤ N) (hDrN : D + r ≤ N)
    (h_ident : -((A : ℕ) : ℤ) - ((A1 : ℕ) : ℤ) + ((B1 : ℤ) + 1) + 2 -
      (1 - ((C : ℕ) : ℤ) + ((D : ℤ) + 1)) = ((twoJ : ℤ) + twoM + 2) / 2) :
    let q : ℂ := s ^ 2
    QCalculus.basicHypergeomTerm
        ![q ^ (-((A : ℕ) : ℂ)), q ^ (-((A1 : ℕ) : ℂ)), q ^ (((B1 + 1 : ℕ) : ℂ))]
        ![q ^ (-((C : ℕ) : ℂ)), q ^ (((D + 1 : ℕ) : ℂ))] q q r =
      (qFactorial s A * qFactorial s A1 * qFactorial s D / (qFactorial s B1 * qFactorial s C)) *
        ((-1 : ℂ) ^ r * s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
          qFactorial s (C - r) * qFactorial s (B1 + r) /
          (qFactorial s r * qFactorial s (A - r) * qFactorial s (D + r) *
            qFactorial s (A1 - r))) := by
  intro q
  have hs0 : s ≠ 0 := hs.ne_zero
  have hd_s : s - s⁻¹ ≠ 0 := hs.sub_inv_ne_zero
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have hexp0 : ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 := rfl
  rw [hexp0, zpow_zero, mul_one]
  have hpow_zpow (M : ℤ) : q ^ (M : ℂ) = s ^ (2 * M) := by
    rw [Complex.cpow_intCast, show q = s ^ 2 from rfl, ← zpow_ofNat s 2, ← zpow_mul]
  have hp1 : TauCeti.qPochhammer (q ^ (-((A : ℕ) : ℂ))) q r =
      (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (qFactorial s A / qFactorial s (A - r)) := by
    have harg : q ^ (-((A : ℕ) : ℂ)) = s ^ (2 * (-((A : ℕ) : ℤ))) := by
      simpa using hpow_zpow (-((A : ℕ) : ℤ))
    rw [harg, qPochhammer_sq_eq_prod_qNumber hs0 hd_s, prod_range_qNumber_neg_sub hs hrA hAN]
    calc (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          ((-1 : ℂ) ^ r * (qFactorial s A / qFactorial s (A - r)))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (s - s⁻¹) ^ r *
            s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s A / qFactorial s (A - r)) := by ring
      _ = (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s A / qFactorial s (A - r)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hp2 : TauCeti.qPochhammer (q ^ (-((A1 : ℕ) : ℂ))) q r =
      (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (qFactorial s A1 / qFactorial s (A1 - r)) := by
    have harg : q ^ (-((A1 : ℕ) : ℂ)) = s ^ (2 * (-((A1 : ℕ) : ℤ))) := by
      simpa using hpow_zpow (-((A1 : ℕ) : ℤ))
    rw [harg, qPochhammer_sq_eq_prod_qNumber hs0 hd_s, prod_range_qNumber_neg_sub hs hrA1 hA1N]
    calc (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          ((-1 : ℂ) ^ r * (qFactorial s A1 / qFactorial s (A1 - r)))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (s - s⁻¹) ^ r *
            s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s A1 / qFactorial s (A1 - r)) := by ring
      _ = (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s A1 / qFactorial s (A1 - r)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hp3 : TauCeti.qPochhammer (q ^ (((B1 + 1 : ℕ) : ℂ))) q r =
      (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
        s ^ ((r : ℤ) * ((B1 : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (qFactorial s (B1 + r) / qFactorial s B1) := by
    have harg : q ^ (((B1 + 1 : ℕ) : ℂ)) = s ^ (2 * ((B1 : ℤ) + 1)) := by
      simpa using hpow_zpow ((B1 : ℤ) + 1)
    rw [harg, qPochhammer_sq_eq_prod_qNumber hs0 hd_s, prod_range_qNumber_succ_add hs B1 r hB1rN]
  have hp4 : TauCeti.qPochhammer q q r =
      (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
        s ^ ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ)) * qFactorial s r := by
    have harg : q = s ^ (2 * (1 : ℤ)) := by simp [q]
    conv_lhs => arg 1; rw [harg]
    rw [qPochhammer_sq_eq_prod_qNumber hs0 hd_s]
    congr 1
    rw [qFactorial_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  have hp5 : TauCeti.qPochhammer (q ^ (-((C : ℕ) : ℂ))) q r =
      (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (qFactorial s C / qFactorial s (C - r)) := by
    have harg : q ^ (-((C : ℕ) : ℂ)) = s ^ (2 * (-((C : ℕ) : ℤ))) := by
      simpa using hpow_zpow (-((C : ℕ) : ℤ))
    rw [harg, qPochhammer_sq_eq_prod_qNumber hs0 hd_s, prod_range_qNumber_neg_sub hs hrC hCN]
    calc (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          ((-1 : ℂ) ^ r * (qFactorial s C / qFactorial s (C - r)))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (s - s⁻¹) ^ r *
            s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s C / qFactorial s (C - r)) := by ring
      _ = (s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
            (qFactorial s C / qFactorial s (C - r)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hp6 : TauCeti.qPochhammer (q ^ (((D + 1 : ℕ) : ℂ))) q r =
      (-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
        s ^ ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (qFactorial s (D + r) / qFactorial s D) := by
    have harg : q ^ (((D + 1 : ℕ) : ℂ)) = s ^ (2 * ((D : ℤ) + 1)) := by
      simpa using hpow_zpow ((D : ℤ) + 1)
    rw [harg, qPochhammer_sq_eq_prod_qNumber hs0 hd_s, prod_range_qNumber_succ_add hs D r hDrN]
  rw [hp1, hp2, hp3, hp4, hp5, hp6]
  have hs_pow :
      s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * ((B1 : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) * q ^ r /
      (s ^ ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ))) =
      s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) := by
    have hqr : q ^ r = s ^ (2 * (r : ℤ)) := by
      rw [show q = s ^ 2 from rfl, ← zpow_natCast (s ^ 2) r, ← zpow_ofNat s 2, ← zpow_mul]
    rw [hqr, ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0,
      ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_sub₀ hs0]
    have h_lin :
        ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ) +
          ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) +
          ((r : ℤ) * ((B1 : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) + 2 * (r : ℤ)) -
        ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ) +
          ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) +
          ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ))) =
        (r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2 := by
      rcases h_even with ⟨m_half, hm_half⟩
      rw [hm_half, show (r : ℤ) * (2 * m_half) = 2 * ((r : ℤ) * m_half) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      rw [hm_half, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)] at h_ident
      linear_combination (r : ℤ) * h_ident
    rw [h_lin]
  have hne_sdiff : (s - s⁻¹) ^ r ≠ 0 := pow_ne_zero r hd_s
  have hne_neg1 : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hne_B1 := hs.qFactorial_ne_zero (n := B1) (by omega)
  have hne_C := hs.qFactorial_ne_zero hCN
  have hne_D := hs.qFactorial_ne_zero (n := D) (by omega)
  have hne_r := hs.qFactorial_ne_zero (n := r) (by omega)
  have hne_Ar := hs.qFactorial_ne_zero (n := A - r) (by omega)
  have hne_A1r := hs.qFactorial_ne_zero (n := A1 - r) (by omega)
  have hne_Cr := hs.qFactorial_ne_zero (n := C - r) (by omega)
  have hne_Dr := hs.qFactorial_ne_zero hDrN
  have hne_sp1 : s ^ ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have hne_sp2 : s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hs0
  have hne_sp3 : s ^ ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hs0
  calc ((s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          (qFactorial s A / qFactorial s (A - r)) *
        ((s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          (qFactorial s A1 / qFactorial s (A1 - r))) *
        ((-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * ((B1 : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          (qFactorial s (B1 + r) / qFactorial s B1))) /
      ((-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ)) * qFactorial s r *
        ((s - s⁻¹) ^ r * s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          (qFactorial s C / qFactorial s (C - r)) *
        ((-1 : ℂ) ^ r * (s - s⁻¹) ^ r *
          s ^ ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
          (qFactorial s (D + r) / qFactorial s D)))) * q ^ r
    = (s ^ ((r : ℤ) * (-((A : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * (-((A1 : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * ((B1 : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)) * q ^ r /
      (s ^ ((r : ℤ) * 1 + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * (-((C : ℕ) : ℤ)) + ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        s ^ ((r : ℤ) * ((D : ℤ) + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)))) *
      ((qFactorial s A * qFactorial s A1 * qFactorial s D / (qFactorial s B1 * qFactorial s C)) *
      ((-1 : ℂ) ^ r * qFactorial s (C - r) * qFactorial s (B1 + r) /
        (qFactorial s r * qFactorial s (A - r) * qFactorial s (D + r) *
          qFactorial s (A1 - r)))) := by
        field_simp [hne_sdiff, hne_neg1, hne_B1, hne_C, hne_D, hne_r, hne_Ar, hne_A1r,
          hne_Cr, hne_Dr, hne_sp1, hne_sp2, hne_sp3]
        have hneg1 : ((-1 : ℂ) ^ r) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hs_inv : (s ^ 2 - 1) / s = s - s⁻¹ := by
          field_simp [hs0]
        rw [hneg1, hs_inv, mul_assoc ((s - s⁻¹) ^ r), mul_assoc ((s - s⁻¹) ^ r),
          mul_assoc ((s - s⁻¹) ^ r), mul_div_cancel_left₀ _ (pow_ne_zero r hd_s)]
        ring
  _ = _ := by rw [hs_pow]; ring

/-- **Atakishiyev--Suslov ${}_3\varphi_2$ hypergeometric representation** (`\label{hyp-g-su2qcg}`,
Eq. (15)): expresses the $U_q(\mathfrak{sl}_2)$ q-CG symbol as a terminating ${}_3\varphi_2$ basic
hypergeometric series (`QCalculus.phi32`) for **all** admissible arguments `IsValidSl2QCGArgs`
and `PosQParam s (twoJ1 + twoJ2 + 1)` ($q = s^2$, covering both positive real $s \neq 1$ and
principal $2k$-th roots of unity $s = e^{i\pi/k}$ with $k > 2j_1 + 2j_2 + 1$):
- when $j_2 - j + m_1 \ge 0$ (`0 ≤ twoJ2 - twoJ + twoM1`), this is Eq. (15) directly with bottom
  parameter $q^{j_2 - j + m_1 + 1}$;
- when $j_2 - j + m_1 < 0$ (`twoJ2 - twoJ + twoM1 < 0`), shifting the summation variable by
  $k_{\min} = j - j_2 - m_1 > 0$ yields the regularized terminating ${}_3\varphi_2$ series with
  bottom parameter $q^{k_{\min} + 1}$. -/
theorem uqSl2QCG_eq_phi32 {s : ℂ} (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ)
    (hs : PosQParam s (twoJ1 + twoJ2 + 1))
    (hvalid : IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM) :
    let q : ℂ := s ^ 2
    let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
    let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
    let a2 := (((twoJ2 : ℤ) - twoM2) / 2).toNat
    let b2 := (((twoJ2 : ℤ) + twoM2) / 2).toNat
    let a := (((twoJ : ℤ) - twoM) / 2).toNat
    let b := (((twoJ : ℤ) + twoM) / 2).toNat
    let c0 := (((twoJ1 : ℤ) + twoJ2 - twoJ) / 2).toNat
    let c1 := (((twoJ : ℤ) + twoJ1 - twoJ2) / 2).toNat
    let c2 := (((twoJ : ℤ) + twoJ2 - twoJ1) / 2).toNat
    let csum := (((twoJ : ℤ) + twoJ1 + twoJ2) / 2).toNat + 1
    let c := (((twoJ2 : ℤ) + twoJ - twoM1) / 2).toNat
    let d := (((twoJ2 : ℤ) - twoJ + twoM1) / 2).toNat
    let kMin := (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat
    let expo : ℂ :=
      (((twoJ2 : ℂ) * (twoJ2 + 2) - (twoJ1 : ℂ) * (twoJ1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
        ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8
    uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM =
      if 0 ≤ (twoJ2 : ℤ) - twoJ + twoM1 then
        (-1 : ℂ) ^ a1 * q ^ expo *
          Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s b *
              qFactorial s b1 * qFactorial s a2 /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s a * qFactorial s a1 * qFactorial s b2)) *
          (qFactorial s c / qFactorial s d) *
          QCalculus.phi32 (q ^ (-((a : ℕ) : ℂ))) (q ^ (-((a1 : ℕ) : ℂ)))
            (q ^ (((b1 + 1 : ℕ) : ℂ))) (q ^ (-((c : ℕ) : ℂ))) (q ^ (((d + 1 : ℕ) : ℂ))) q q
      else
        (-1 : ℂ) ^ (a1 + kMin) * q ^ expo *
          s ^ ((kMin : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
          Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 * qFactorial s a2 *
              qFactorial s b * qFactorial s a /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s b1 * qFactorial s b2)) *
          (qFactorial s (c - kMin) * qFactorial s (b1 + kMin) /
            (qFactorial s kMin * qFactorial s (a - kMin) * qFactorial s (a1 - kMin))) *
          QCalculus.phi32 (q ^ (-((a - kMin : ℕ) : ℂ))) (q ^ (-((a1 - kMin : ℕ) : ℂ)))
            (q ^ (((b1 + kMin + 1 : ℕ) : ℂ))) (q ^ (-((c - kMin : ℕ) : ℂ)))
            (q ^ (((kMin + 1 : ℕ) : ℂ))) q q := by
  intro q a1 b1 a2 b2 a b c0 c1 c2 csum c d kMin expo
  have hs0 : s ≠ 0 := hs.ne_zero
  have hq0 : q ≠ 0 := pow_ne_zero 2 hs0
  have hvalid' := hvalid
  rcases hvalid with ⟨hm_eq, htri1, htri2, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm_lo, hm_hi, hd1, hd2,
    hdj⟩
  have hdiff_le : -(twoJ : ℤ) ≤ (twoJ1 : ℤ) - twoJ2 ∧ (twoJ1 : ℤ) - twoJ2 ≤ twoJ := by
    cases abs_cases ((twoJ1 : ℤ) - twoJ2) <;> constructor <;> omega
  have hcsum_le : csum ≤ twoJ1 + twoJ2 + 1 := by
    dsimp only [csum]
    have : (twoJ : ℤ) + twoJ1 + twoJ2 ≤ 2 * ((twoJ1 : ℤ) + twoJ2) := by omega
    omega
  have hc0_le : c0 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [c0]; omega
  have hc1_le : c1 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [c1]; omega
  have hc2_le : c2 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [c2]; omega
  have ha_le : a ≤ twoJ1 + twoJ2 + 1 := by dsimp only [a]; omega
  have hb_le : b ≤ twoJ1 + twoJ2 + 1 := by dsimp only [b]; omega
  have ha1_le : a1 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [a1]; omega
  have hb1_le : b1 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [b1]; omega
  have ha2_le : a2 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [a2]; omega
  have hb2_le : b2 ≤ twoJ1 + twoJ2 + 1 := by dsimp only [b2]; omega
  have ha_eq : (a : ℤ) = ((twoJ : ℤ) - twoM) / 2 := Int.toNat_of_nonneg (by omega)
  have ha1_eq : (a1 : ℤ) = ((twoJ1 : ℤ) - twoM1) / 2 := Int.toNat_of_nonneg (by omega)
  have hb1_eq : (b1 : ℤ) = ((twoJ1 : ℤ) + twoM1) / 2 := Int.toNat_of_nonneg (by omega)
  have hc_eq : (c : ℤ) = ((twoJ2 : ℤ) + twoJ - twoM1) / 2 := Int.toNat_of_nonneg (by omega)
  have hc_le : c ≤ twoJ1 + twoJ2 + 1 := by dsimp only [c]; omega
  have h_even : (2 : ℤ) ∣ ((twoJ : ℤ) + twoM + 2) := by omega
  have ha_le_c : a ≤ c := by omega
  rw [uqSl2QCG_def, ite_eq_left_iff.mpr fun h ↦ absurd hvalid' h]
  split_ifs with hd_nonneg
  · have hd_eq : (d : ℤ) = ((twoJ2 : ℤ) - twoJ + twoM1) / 2 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg hd_nonneg (by norm_num))
    have hd_le : d ≤ twoJ1 + twoJ2 + 1 := by dsimp only [d]; omega
    have ha_inv : q ^ (-((a : ℕ) : ℂ)) = (q ^ a)⁻¹ := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
    have ha1_inv : q ^ (-((a1 : ℕ) : ℂ)) = (q ^ a1)⁻¹ := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
    have hphi_trunc :
        QCalculus.phi32 (q ^ (-((a : ℕ) : ℂ))) (q ^ (-((a1 : ℕ) : ℂ)))
          (q ^ (((b1 + 1 : ℕ) : ℂ))) (q ^ (-((c : ℕ) : ℂ))) (q ^ (((d + 1 : ℕ) : ℂ))) q q =
        ∑ k ∈ Finset.Icc 0 (min a a1),
          QCalculus.basicHypergeomTerm
            ![q ^ (-((a : ℕ) : ℂ)), q ^ (-((a1 : ℕ) : ℂ)), q ^ (((b1 + 1 : ℕ) : ℂ))]
            ![q ^ (-((c : ℕ) : ℂ)), q ^ (((d + 1 : ℕ) : ℂ))] q q k := by
      rw [QCalculus.phi32_def,
        QCalculus.basicHypergeom_eq_sum_range_of_inv_pow _ hq0 q a 0 ha_inv]
      symm
      have hrange : Finset.Icc 0 (min a a1) = Finset.range (min a a1 + 1) := by ext k; simp
      rw [hrange]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      exact QCalculus.basicHypergeomTerm_eq_zero_of_lt _ hq0 q (by omega) 1 ha1_inv
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 0 (min a a1)) :
        QCalculus.basicHypergeomTerm
          ![q ^ (-((a : ℕ) : ℂ)), q ^ (-((a1 : ℕ) : ℂ)), q ^ (((b1 + 1 : ℕ) : ℂ))]
          ![q ^ (-((c : ℕ) : ℂ)), q ^ (((d + 1 : ℕ) : ℂ))] q q k =
        (qFactorial s a * qFactorial s a1 * qFactorial s d / (qFactorial s b1 * qFactorial s c)) *
          ((-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
            qFactorial s ((((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ)).toNat) *
            qFactorial s (b1 + k) /
            (qFactorial s k * qFactorial s (a - k) *
              qFactorial s ((((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ)).toNat) *
              qFactorial s (a1 - k))) := by
      rw [Finset.mem_Icc] at hk
      have hka : k ≤ a := hk.2.trans (Nat.min_le_left a a1)
      have hka1 : k ≤ a1 := hk.2.trans (Nat.min_le_right a a1)
      have hkc : k ≤ c := hka.trans ha_le_c
      have hidx_c : (((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ)).toNat = c - k := by
        have : ((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ) = ((c - k : ℕ) : ℤ) := by omega
        rw [this, Int.toNat_natCast]
      have hidx_d : (((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ)).toNat = d + k := by
        have : ((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ) = ((d + k : ℕ) : ℤ) := by omega
        rw [this, Int.toNat_natCast]
      rw [hidx_c, hidx_d]
      exact phi32_term_eq_qFactorial_ratio hs twoJ twoM h_even a a1 b1 c d k hka hka1 hkc
        ha_le ha1_le (by omega) hc_le (by omega) (by omega)
    rw [hphi_trunc, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hkMin0 : kMin = 0 := Int.toNat_of_nonpos (by omega)
    have hsum_eq : uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM =
        ∑ k ∈ Finset.Icc 0 (min a a1),
          (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
            qFactorial s ((((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ)).toNat) *
            qFactorial s (b1 + k) /
            (qFactorial s k * qFactorial s (a - k) *
              qFactorial s ((((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ)).toNat) *
              qFactorial s (a1 - k)) := by
      rw [uqSl2QCGSum_def]
      dsimp only
      rw [show (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat = kMin from rfl, hkMin0]
    rw [hsum_eq]
    have h_sqrt_rel :
        Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 * qFactorial s a2 *
              qFactorial s b * qFactorial s a /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s b1 * qFactorial s b2)) =
        Complex.sqrt
            (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s b *
              qFactorial s b1 * qFactorial s a2 /
              (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
                qFactorial s a * qFactorial s a1 * qFactorial s b2)) *
          (qFactorial s a * qFactorial s a1 / qFactorial s b1) := by
      have hq_pos := hs.qNumber_re_pos (m := twoJ + 1) (by omega) (by omega)
      have hc0_pos := hs.qFactorial_re_pos hc0_le
      have hb_pos := hs.qFactorial_re_pos hb_le
      have ha2_pos := hs.qFactorial_re_pos ha2_le
      have hcsum_pos := hs.qFactorial_re_pos hcsum_le
      have hc1_pos := hs.qFactorial_re_pos hc1_le
      have hc2_pos := hs.qFactorial_re_pos hc2_le
      have hb2_pos := hs.qFactorial_re_pos hb2_le
      have hfa_pos := hs.qFactorial_re_pos ha_le
      have hfa1_pos := hs.qFactorial_re_pos ha1_le
      have hfb1_pos := hs.qFactorial_re_pos hb1_le
      set qj_re : ℝ := (qNumber s ((twoJ + 1 : ℕ) : ℤ)).re
      have hqj_eq : qNumber s ((twoJ : ℤ) + 1) = (qj_re : ℂ) := by
        rw [show ((twoJ : ℤ) + 1) = ((twoJ + 1 : ℕ) : ℤ) by omega]
        exact hs.qNumber_eq_re (by omega)
      set R1_re : ℝ := qj_re * (qFactorial s c0).re * (qFactorial s a1).re * (qFactorial s a2).re *
          (qFactorial s b).re * (qFactorial s a).re /
          ((qFactorial s csum).re * (qFactorial s c1).re * (qFactorial s c2).re *
            (qFactorial s b1).re * (qFactorial s b2).re)
      set R2_re : ℝ := qj_re * (qFactorial s c0).re * (qFactorial s b).re * (qFactorial s b1).re *
          (qFactorial s a2).re /
          ((qFactorial s csum).re * (qFactorial s c1).re * (qFactorial s c2).re *
            (qFactorial s a).re * (qFactorial s a1).re * (qFactorial s b2).re)
      set F_re : ℝ := (qFactorial s a).re * (qFactorial s a1).re / (qFactorial s b1).re
      have hR2_nonneg : 0 ≤ R2_re := div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq_pos.le hc0_pos.le) hb_pos.le)
          hfb1_pos.le) ha2_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcsum_pos.le hc1_pos.le)
          hc2_pos.le) hfa_pos.le) hfa1_pos.le) hb2_pos.le)
      have hF_nonneg : 0 ≤ F_re := div_nonneg (mul_nonneg hfa_pos.le hfa1_pos.le) hfb1_pos.le
      have hR1_eq : qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 *
          qFactorial s a2 * qFactorial s b * qFactorial s a /
          (qFactorial s csum * qFactorial s c1 * qFactorial s c2 * qFactorial s b1 *
            qFactorial s b2) = (R1_re : ℂ) := by
        dsimp only [R1_re]
        conv_lhs =>
          rw [hqj_eq, hs.qFactorial_eq_re hc0_le, hs.qFactorial_eq_re ha1_le,
            hs.qFactorial_eq_re ha2_le, hs.qFactorial_eq_re hb_le, hs.qFactorial_eq_re ha_le,
            hs.qFactorial_eq_re hcsum_le, hs.qFactorial_eq_re hc1_le, hs.qFactorial_eq_re hc2_le,
            hs.qFactorial_eq_re hb1_le, hs.qFactorial_eq_re hb2_le,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_div]
      have hR2_eq : qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s b *
          qFactorial s b1 * qFactorial s a2 /
          (qFactorial s csum * qFactorial s c1 * qFactorial s c2 * qFactorial s a *
            qFactorial s a1 * qFactorial s b2) = (R2_re : ℂ) := by
        dsimp only [R2_re]
        conv_lhs =>
          rw [hqj_eq, hs.qFactorial_eq_re hc0_le, hs.qFactorial_eq_re hb_le,
            hs.qFactorial_eq_re hb1_le, hs.qFactorial_eq_re ha2_le, hs.qFactorial_eq_re hcsum_le,
            hs.qFactorial_eq_re hc1_le, hs.qFactorial_eq_re hc2_le, hs.qFactorial_eq_re ha_le,
            hs.qFactorial_eq_re ha1_le, hs.qFactorial_eq_re hb2_le,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_div]
      have hF_eq : qFactorial s a * qFactorial s a1 / qFactorial s b1 = (F_re : ℂ) := by
        dsimp only [F_re]
        conv_lhs =>
          rw [hs.qFactorial_eq_re ha_le, hs.qFactorial_eq_re ha1_le, hs.qFactorial_eq_re hb1_le,
            ← Complex.ofReal_mul, ← Complex.ofReal_div]
      have hR1_eq_re : R1_re = R2_re * F_re ^ 2 := by
        dsimp only [R1_re, R2_re, F_re]
        field_simp [hfa_pos.ne', hfa1_pos.ne', hfb1_pos.ne']
      rw [hR1_eq, hR2_eq, hF_eq, hR1_eq_re,
        complex_sqrt_of_real_nonneg_hyp (mul_nonneg hR2_nonneg (sq_nonneg F_re)),
        complex_sqrt_of_real_nonneg_hyp hR2_nonneg, ← Complex.ofReal_mul,
        Real.sqrt_mul hR2_nonneg, Real.sqrt_sq hF_nonneg]
    rw [uqSl2QCGPrefactor_def]
    dsimp only
    rw [h_sqrt_rel]
    have hne_c := hs.qFactorial_ne_zero hc_le
    have hne_d := hs.qFactorial_ne_zero hd_le
    have hne_b1 := hs.qFactorial_ne_zero hb1_le
    set S := ∑ k ∈ Finset.Icc 0 (min a a1),
      (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
        qFactorial s ((((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ)).toNat) *
        qFactorial s (b1 + k) /
        (qFactorial s k * qFactorial s (a - k) *
          qFactorial s ((((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ)).toNat) *
          qFactorial s (a1 - k))
    set R := Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s b *
        qFactorial s b1 * qFactorial s a2 /
        (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
          qFactorial s a * qFactorial s a1 * qFactorial s b2))
    have hres : (-1 : ℂ) ^ a1 * q ^ expo *
          (R * (qFactorial s a * qFactorial s a1 / qFactorial s b1)) * S =
        (-1 : ℂ) ^ a1 * q ^ expo * R * (qFactorial s c / qFactorial s d) *
          ((qFactorial s a * qFactorial s a1 * qFactorial s d /
            (qFactorial s b1 * qFactorial s c)) * S) := by
      field_simp [hne_c, hne_d, hne_b1]
    exact hres
  · have hkMin_eq : (kMin : ℤ) = ((twoJ : ℤ) - twoJ2 - twoM1) / 2 :=
      Int.toNat_of_nonneg (by omega)
    have hkMin_sum : ((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (kMin : ℤ) = 0 := by omega
    have hkMin_le : kMin ≤ twoJ1 + twoJ2 + 1 := by dsimp only [kMin]; omega
    have hkMin_le_a : kMin ≤ a := by omega
    have hkMin_le_a1 : kMin ≤ a1 := by omega
    have hkMin_le_c : kMin ≤ c := hkMin_le_a.trans ha_le_c
    set A := a - kMin
    set A1 := a1 - kMin
    set B1 := b1 + kMin
    set C := c - kMin
    set D := kMin
    have hA_le : A ≤ twoJ1 + twoJ2 + 1 := Nat.le_trans (Nat.sub_le _ _) ha_le
    have hA1_le : A1 ≤ twoJ1 + twoJ2 + 1 := Nat.le_trans (Nat.sub_le _ _) ha1_le
    have hC_le : C ≤ twoJ1 + twoJ2 + 1 := Nat.le_trans (Nat.sub_le _ _) hc_le
    have hB1A_le : B1 + min A A1 ≤ twoJ1 + twoJ2 + 1 := by
      dsimp only [B1, A, A1]
      omega
    have hDA_le : D + min A A1 ≤ twoJ1 + twoJ2 + 1 := by
      dsimp only [D, A, A1]
      omega
    have hA_inv : q ^ (-((A : ℕ) : ℂ)) = (q ^ A)⁻¹ := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
    have hA1_inv : q ^ (-((A1 : ℕ) : ℂ)) = (q ^ A1)⁻¹ := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
    have hphi_trunc :
        QCalculus.phi32 (q ^ (-((A : ℕ) : ℂ))) (q ^ (-((A1 : ℕ) : ℂ)))
          (q ^ (((B1 + 1 : ℕ) : ℂ))) (q ^ (-((C : ℕ) : ℂ))) (q ^ (((D + 1 : ℕ) : ℂ))) q q =
        ∑ r ∈ Finset.Icc 0 (min A A1),
          QCalculus.basicHypergeomTerm
            ![q ^ (-((A : ℕ) : ℂ)), q ^ (-((A1 : ℕ) : ℂ)), q ^ (((B1 + 1 : ℕ) : ℂ))]
            ![q ^ (-((C : ℕ) : ℂ)), q ^ (((D + 1 : ℕ) : ℂ))] q q r := by
      rw [QCalculus.phi32_def,
        QCalculus.basicHypergeom_eq_sum_range_of_inv_pow _ hq0 q A 0 hA_inv]
      symm
      have hrange : Finset.Icc 0 (min A A1) = Finset.range (min A A1 + 1) := by ext r; simp
      rw [hrange]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.min_le_left _ _) 1))
        fun r hr hnot ↦ ?_
      rw [Finset.mem_range] at hr hnot
      exact QCalculus.basicHypergeomTerm_eq_zero_of_lt _ hq0 q (by omega) 1 hA1_inv
    have hterm (r : ℕ) (hr : r ∈ Finset.Icc 0 (min A A1)) :
        QCalculus.basicHypergeomTerm
          ![q ^ (-((A : ℕ) : ℂ)), q ^ (-((A1 : ℕ) : ℂ)), q ^ (((B1 + 1 : ℕ) : ℂ))]
          ![q ^ (-((C : ℕ) : ℂ)), q ^ (((D + 1 : ℕ) : ℂ))] q q r =
        (qFactorial s A * qFactorial s A1 * qFactorial s D / (qFactorial s B1 * qFactorial s C)) *
          ((-1 : ℂ) ^ r * s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
            qFactorial s (C - r) * qFactorial s (B1 + r) /
            (qFactorial s r * qFactorial s (A - r) * qFactorial s (D + r) *
              qFactorial s (A1 - r))) := by
      rw [Finset.mem_Icc] at hr
      have hrA : r ≤ A := hr.2.trans (Nat.min_le_left A A1)
      have hrA1 : r ≤ A1 := hr.2.trans (Nat.min_le_right A A1)
      have hrC : r ≤ C := hrA.trans (Nat.sub_le_sub_right ha_le_c kMin)
      have h_id : -((A : ℕ) : ℤ) - ((A1 : ℕ) : ℤ) + ((B1 : ℤ) + 1) + 2 -
          (1 - ((C : ℕ) : ℤ) + ((D : ℤ) + 1)) = ((twoJ : ℤ) + twoM + 2) / 2 := by
        dsimp only [A, A1, B1, C, D]; omega
      exact phi32_term_eq_qFactorial_ratio hs twoJ twoM h_even A A1 B1 C D r hrA hrA1 hrC
        hA_le hA1_le (le_trans (Nat.add_le_add_left hr.2 B1) hB1A_le) hC_le
        (le_trans (Nat.add_le_add_left hr.2 D) hDA_le) h_id
    rw [hphi_trunc, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_shift :
        uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM =
          (-1 : ℂ) ^ kMin * s ^ ((kMin : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
            ∑ r ∈ Finset.Icc 0 (min A A1),
              (-1 : ℂ) ^ r * s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
                qFactorial s (C - r) * qFactorial s (B1 + r) /
                (qFactorial s r * qFactorial s (A - r) * qFactorial s (D + r) *
                  qFactorial s (A1 - r)) := by
      rw [uqSl2QCGSum_def]
      dsimp only
      rw [show (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat = kMin from rfl, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - kMin) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨Nat.zero_le _, le_min
          (Nat.sub_le_sub_right (hk.2.trans (Nat.min_le_left _ _)) _)
          (Nat.sub_le_sub_right (hk.2.trans (Nat.min_le_right _ _)) _)⟩
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_Icc] at hk1 hk2
        have h1 : k1 - kMin + kMin = k2 - kMin + kMin := congrArg (· + kMin) heq
        rwa [Nat.sub_add_cancel hk1.1, Nat.sub_add_cancel hk2.1] at h1
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hr_a : kMin + r ≤ a :=
          (Nat.le_sub_iff_add_le' hkMin_le_a).mp (hr.2.trans (Nat.min_le_left A A1))
        have hr_a1 : kMin + r ≤ a1 :=
          (Nat.le_sub_iff_add_le' hkMin_le_a1).mp (hr.2.trans (Nat.min_le_right A A1))
        refine ⟨kMin + r, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, le_min hr_a hr_a1⟩,
          Nat.add_sub_cancel_left _ _⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        set r := k - kMin
        have hk_eq : k = kMin + r := (Nat.add_sub_of_le hk.1).symm
        have hr_le : r ≤ min A A1 := le_min
          (Nat.sub_le_sub_right (hk.2.trans (Nat.min_le_left _ _)) _)
          (Nat.sub_le_sub_right (hk.2.trans (Nat.min_le_right _ _)) _)
        have hkr_c : kMin + r ≤ c :=
          hk_eq ▸ (hk.2.trans (Nat.min_le_left _ _)).trans ha_le_c
        have hidx_c : (((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ)).toNat = C - r := by
          have hcz : ((twoJ2 : ℤ) + twoJ - twoM1) / 2 - (k : ℕ) = ((C - r : ℕ) : ℤ) := by
            rw [← hc_eq, hk_eq, Nat.cast_sub ((Nat.le_sub_iff_add_le' hkMin_le_c).mpr hkr_c)]
            push_cast [hkMin_le_c]
            ring
          rw [hcz, Int.toNat_natCast]
        have hidx_d : (((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ)).toNat = r := by
          have hdz : ((twoJ2 : ℤ) - twoJ + twoM1) / 2 + (k : ℕ) = (r : ℤ) := by
            rw [hk_eq, Nat.cast_add, ← add_assoc, hkMin_sum, zero_add]
          rw [hdz, Int.toNat_natCast]
        have hfac_b1 : b1 + k = B1 + r := by rw [hk_eq, add_assoc]
        have hfac_a : a - k = A - r := by rw [hk_eq, Nat.sub_add_eq]
        have hfac_a1 : a1 - k = A1 - r := by rw [hk_eq, Nat.sub_add_eq]
        have hfac_k : k = D + r := hk_eq
        rw [hidx_c, hidx_d, hfac_b1, hfac_a, hfac_a1, hfac_k]
        have hs_split :
            s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) =
              s ^ ((kMin : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
              s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) := by
          rcases h_even with ⟨m_half, hm_half⟩
          rw [hm_half,
            show (k : ℤ) * (2 * m_half) = 2 * ((k : ℤ) * m_half) by ring,
            show (kMin : ℤ) * (2 * m_half) = 2 * ((kMin : ℤ) * m_half) by ring,
            show (r : ℤ) * (2 * m_half) = 2 * ((r : ℤ) * m_half) by ring,
            Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
            Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
            Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
            ← zpow_add₀ hs0]
          congr 1
          have hk_z : (k : ℤ) = (kMin : ℤ) + (r : ℤ) := by exact_mod_cast hk_eq
          rw [hk_z]
          ring
        have hs_split' :
            s ^ (((kMin + r : ℕ) : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) =
              s ^ ((kMin : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
              s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) := hk_eq ▸ hs_split
        rw [pow_add, hs_split']
        have hne_r := hs.qFactorial_ne_zero (le_trans hr_le (Nat.min_le_left _ _ |>.trans hA_le))
        have hne_Ar := hs.qFactorial_ne_zero (le_trans (Nat.sub_le A r) hA_le)
        have hne_Dr := hs.qFactorial_ne_zero (le_trans (Nat.add_le_add_left hr_le D) hDA_le)
        have hne_A1r := hs.qFactorial_ne_zero (le_trans (Nat.sub_le A1 r) hA1_le)
        field_simp [hne_r, hne_Ar, hne_Dr, hne_A1r]
        dsimp only [D]
        ring
    rw [hsum_shift, uqSl2QCGPrefactor_def]
    dsimp only
    have hne_C := hs.qFactorial_ne_zero hC_le
    have hne_B1 := hs.qFactorial_ne_zero (le_trans (Nat.le_add_right B1 _) hB1A_le)
    have hne_D := hs.qFactorial_ne_zero hkMin_le
    have hne_A := hs.qFactorial_ne_zero hA_le
    have hne_A1 := hs.qFactorial_ne_zero hA1_le
    set S := ∑ r ∈ Finset.Icc 0 (min A A1),
      (-1 : ℂ) ^ r * s ^ ((r : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
        qFactorial s (C - r) * qFactorial s (B1 + r) /
        (qFactorial s r * qFactorial s (A - r) * qFactorial s (D + r) * qFactorial s (A1 - r))
    set R := Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 * qFactorial s a2 *
        qFactorial s b * qFactorial s a /
        (qFactorial s csum * qFactorial s c1 * qFactorial s c2 * qFactorial s b1 * qFactorial s b2))
    have hres : (-1 : ℂ) ^ a1 * q ^ expo * R *
          ((-1 : ℂ) ^ kMin * s ^ ((kMin : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) * S) =
        (-1 : ℂ) ^ (a1 + D) * q ^ expo *
          s ^ ((D : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) * R *
          (qFactorial s C * qFactorial s B1 / (qFactorial s D * qFactorial s A * qFactorial s A1)) *
          ((qFactorial s A * qFactorial s A1 * qFactorial s D /
            (qFactorial s B1 * qFactorial s C)) * S) := by
      rw [pow_add]
      dsimp only [D]
      have hne_kMin : qFactorial s kMin ≠ 0 := hne_D
      field_simp [hne_C, hne_B1, hne_kMin, hne_A, hne_A1]
    exact hres

end Papers.arxiv_2304_01738
