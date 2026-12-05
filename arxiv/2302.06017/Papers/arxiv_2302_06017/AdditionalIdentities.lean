module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "On the q-binomial
   identities involving the Legendre symbol modulo 3", arXiv:2302.06017,
   https://arxiv.org/abs/2302.06017, DOI: https://doi.org/10.1016/j.disc.2023.113824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.AsymmetricJacobi
public import PaperLib.NumberTheory.QSeries.BilateralBailey
public import PaperLib.NumberTheory.LegendreSymbol.Eisenstein

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 3: Additional Modulo-3 $q$-Binomial and $q$-Series Identities

Formalization of Section 3 of Alexander Berkovich, *"On the $q$-binomial identities involving the
Legendre symbol modulo $3$"* (`arXiv:2302.06017`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_06017.poly_identity_y`: finite $q$-binomial identity for
  $(-1)^j \left(\frac{j+1}{3}\right) q^{\binom{j}{2}}$.
* `Papers.arxiv_2302_06017.series_identity_y`: infinite $q$-series identity derived from
  `poly_identity_y` via Bailey's lemma ($a = 1$) and Watson's quintuple product identity.
* `Papers.arxiv_2302_06017.poly_identity_z`: finite $q$-binomial identity for
  $(-1)^j \left(\frac{j}{3}\right) q^{\binom{j}{2}}$.
* `Papers.arxiv_2302_06017.series_identity_z`: infinite $q$-series identity derived from
  `poly_identity_z` via Bailey's lemma ($a = 1$) and Watson's quintuple product identity.
* `Papers.arxiv_2302_06017.legendreSym_three_cycle_vanishing`: three-cycle vanishing
  $\left(\frac{j}{3}\right) + \left(\frac{j+1}{3}\right) + \left(\frac{j+2}{3}\right) = 0$.
* `Papers.arxiv_2302_06017.poly_identity_xy`: sum of `poly_identity_y` and `poly_identity_z`.
* `Papers.arxiv_2302_06017.series_identity_w`: infinite $q$-series identity derived from
  `poly_identity_xy` divided by $1 + q$.
* `Papers.arxiv_2302_06017.section_three_nonvacuity_witness`: joint intended-domain
  non-vacuity witness at $q = 1 / 2$ and $L = 2$.

## Source correspondence

* `main.tex` lines 487--491: `poly_identity_y`.
* `main.tex` lines 492--497: `series_identity_y`.
* `main.tex` lines 500--504: `poly_identity_z`.
* `main.tex` lines 505--510: `series_identity_z`.
* `main.tex` lines 513--516: `legendreSym_three_cycle_vanishing`.
* `main.tex` lines 518--522: `poly_identity_xy`.
* `main.tex` lines 523--528: `series_identity_w`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06017

/-! ### Cyclotomic and finite $q$-Pochhammer helper lemmas -/

private noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_ne_zero : omega3 ≠ 0 :=
  Complex.exp_ne_zero _

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  dsimp only [omega3]
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨1, by push_cast; ring⟩

private lemma omega3_sub_inv_ne_zero : omega3 - omega3⁻¹ ≠ 0 := by
  have h1 := ZMod.legendreSym_three_eq_exp_sub_inv 1
  change (legendreSym 3 1 : ℂ) = (omega3 ^ (1 : ℤ) - omega3⁻¹ ^ (1 : ℤ)) / (omega3 - omega3⁻¹)
    at h1
  have hl : legendreSym 3 1 = 1 := by
    rw [ZMod.legendreSym_three_eq_ite]
    decide
  rw [hl, Int.cast_one, zpow_one, zpow_one] at h1
  intro h0
  rw [h0, div_zero] at h1
  exact one_ne_zero h1

private lemma omega3_sq_add : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hfac : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    linear_combination omega3_cube
  rcases mul_eq_zero.mp hfac with h1 | h0
  · exfalso
    have h1' : omega3 = 1 := sub_eq_zero.mp h1
    exact omega3_sub_inv_ne_zero (by rw [h1', inv_one, sub_self])
  · exact h0

private lemma omega3_inv : omega3⁻¹ = omega3 ^ 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination omega3_cube)

private lemma omega3_inv_sq : omega3⁻¹ ^ 2 = omega3 := by
  rw [omega3_inv]
  linear_combination omega3 * omega3_cube

private lemma qPochhammer_omega3_mul (a q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (a * omega3) q k *
        TauCeti.qPochhammer (a * omega3⁻¹) q k *
        TauCeti.qPochhammer a q k =
      TauCeti.qPochhammer (a ^ 3) (q ^ 3) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ]
    have hstep : ∀ x : ℂ, (1 - x * omega3) * (1 - x * omega3⁻¹) * (1 - x) = 1 - x ^ 3 := by
      intro x
      have h1 : omega3 + omega3⁻¹ = -1 := by
        rw [omega3_inv]
        linear_combination omega3_sq_add
      have h2 : omega3 * omega3⁻¹ = 1 := mul_inv_cancel₀ omega3_ne_zero
      calc
        (1 - x * omega3) * (1 - x * omega3⁻¹) * (1 - x)
          = (1 - x * (omega3 + omega3⁻¹) + x ^ 2 * (omega3 * omega3⁻¹)) * (1 - x) := by ring
        _ = (1 - x * (-1) + x ^ 2 * 1) * (1 - x) := by rw [h1, h2]
        _ = 1 - x ^ 3 := by ring
    have hx3 : (a * q ^ k) ^ 3 = a ^ 3 * (q ^ 3) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 3]
    calc
      TauCeti.qPochhammer (a * omega3) q k * (1 - a * omega3 * q ^ k) *
          (TauCeti.qPochhammer (a * omega3⁻¹) q k * (1 - a * omega3⁻¹ * q ^ k)) *
          (TauCeti.qPochhammer a q k * (1 - a * q ^ k))
        = (TauCeti.qPochhammer (a * omega3) q k *
              TauCeti.qPochhammer (a * omega3⁻¹) q k * TauCeti.qPochhammer a q k) *
            ((1 - (a * q ^ k) * omega3) * (1 - (a * q ^ k) * omega3⁻¹) *
              (1 - (a * q ^ k))) := by
          ring
      _ = TauCeti.qPochhammer (a ^ 3) (q ^ 3) k * (1 - a ^ 3 * (q ^ 3) ^ k) := by
          rw [ih, hstep (a * q ^ k), hx3]

private lemma qPochhammer_omega3_mul_div {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k =
      TauCeti.qPochhammer (q ^ 3) (q ^ 3) k / TauCeti.qPochhammer q q k := by
  have hne : TauCeti.qPochhammer q q k ≠ 0 := QSeries.A2Bailey.qPochhammer_self_ne_zero hq k
  exact eq_div_of_mul_eq hne (qPochhammer_omega3_mul q q k)

private lemma two_mul_int_mul_pred_div_two_add (j : ℤ) :
    2 * (j * (j - 1) / 2) + j = j ^ 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self j).two_dvd
  rw [show j * (j - 1) / 2 = m by omega]
  linear_combination -hm

private lemma sum_zBinom_half_shift {q u : ℂ} (hq0 : q ≠ 0) (hu0 : u ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * u ^ j * q ^ (j * (j - 1) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
      TauCeti.qPochhammer u q L * TauCeti.qPochhammer (q * u⁻¹) q (L + 1) := by
  let t : ℂ := q ^ (1 / 2 : ℂ)
  have ht2 : t ^ 2 = q := by
    dsimp only [t]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    apply hq0
    rw [← ht2, h, zero_pow two_ne_zero]
  let x : ℂ := -u / t
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu0) ht0
  have h := QAnalogue.sum_zBinom_sq_mul_zpow_sub_eq_qPochhammer t hx0 L (L + 1)
  have htx : -t * x = u := by
    dsimp only [x]
    field_simp [ht0]
  have htdx : -t / x = q * u⁻¹ := by
    dsimp only [x]
    rw [← ht2]
    field_simp [ht0, hu0]
  rw [ht2, htx, htdx] at h
  rw [← h]
  have hIcc : Finset.Icc (-((L + 1 : ℕ) : ℤ)) L = Finset.Icc (-(L : ℤ) - 1) L := by
    congr 1
    push_cast
    ring
  rw [hIcc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hleft : ((L + (L + 1) : ℕ) : ℤ) = 2 * (L : ℤ) + 1 := by
    push_cast
    ring
  rw [hleft]
  congr 1
  have hqpow : q ^ (j * (j - 1) / 2) = t ^ (2 * (j * (j - 1) / 2)) := by
    rw [← ht2, ← zpow_natCast t 2, ← zpow_mul, Nat.cast_ofNat]
  have hxpow : x ^ j = (-1 : ℂ) ^ j * u ^ j * t ^ (-j) := by
    have hxmul : x = (-1 : ℂ) * u * t⁻¹ := by
      dsimp only [x]
      ring
    rw [hxmul, mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
  have hcomb : t ^ (j ^ 2) * t ^ (-j) = t ^ (2 * (j * (j - 1) / 2)) := by
    rw [← zpow_add₀ ht0, ← two_mul_int_mul_pred_div_two_add j]
    congr 1
    ring
  calc
    (-1 : ℂ) ^ j * u ^ j * q ^ (j * (j - 1) / 2)
      = (-1 : ℂ) ^ j * u ^ j * t ^ (2 * (j * (j - 1) / 2)) := by rw [hqpow]
    _ = (-1 : ℂ) ^ j * u ^ j * (t ^ (j ^ 2) * t ^ (-j)) := by rw [hcomb]
    _ = t ^ (j ^ 2) * ((-1 : ℂ) ^ j * u ^ j * t ^ (-j)) := by ring
    _ = t ^ (j ^ 2) * x ^ j := by rw [hxpow]

private lemma qPochhammer_pair_succ {q u : ℂ} (k : ℕ) :
    TauCeti.qPochhammer u q (k + 1) * TauCeti.qPochhammer (q * u⁻¹) q ((k + 1) + 1) =
      (1 - u) * (1 - q ^ (k + 1) * u⁻¹) * (1 - q ^ (k + 2) * u⁻¹) *
        (TauCeti.qPochhammer (q * u) q k * TauCeti.qPochhammer (q * u⁻¹) q k) := by
  rw [TauCeti.qPochhammer_succ_left u q k, mul_comm u q,
    TauCeti.qPochhammer_succ (q * u⁻¹) q (k + 1), TauCeti.qPochhammer_succ (q * u⁻¹) q k]
  have h1 : q * u⁻¹ * q ^ k = q ^ (k + 1) * u⁻¹ := by rw [pow_succ']; ring
  have h2 : q * u⁻¹ * q ^ (k + 1) = q ^ (k + 2) * u⁻¹ := by rw [pow_succ' q (k + 1)]; ring
  rw [h1, h2]
  ring

private lemma poly_factor_y (a q : ℂ) :
    (omega3 * (1 - omega3) * (1 - a * omega3⁻¹) * (1 - a * q * omega3⁻¹) -
        omega3⁻¹ * (1 - omega3⁻¹) * (1 - a * omega3) * (1 - a * q * omega3)) /
        (omega3 - omega3⁻¹) =
      2 + a * (1 + q) - a ^ 2 * q := by
  apply (div_eq_iff omega3_sub_inv_ne_zero).mpr
  have h1 : omega3 ^ 2 = -omega3 - 1 := by linear_combination omega3_sq_add
  have h4 : omega3 ^ 4 = omega3 := by linear_combination omega3 * omega3_cube
  have h5 : omega3 ^ 5 = -omega3 - 1 := by
    linear_combination omega3 ^ 2 * omega3_cube + h1
  rw [omega3_inv]
  ring_nf
  rw [h4, h5, h1]
  ring

private lemma poly_factor_z (a q : ℂ) :
    ((1 - omega3) * (1 - a * omega3⁻¹) * (1 - a * q * omega3⁻¹) -
        (1 - omega3⁻¹) * (1 - a * omega3) * (1 - a * q * omega3)) /
        (omega3 - omega3⁻¹) =
      -1 + a * (1 + q) + 2 * a ^ 2 * q := by
  apply (div_eq_iff omega3_sub_inv_ne_zero).mpr
  have h1 : omega3 ^ 2 = -omega3 - 1 := by linear_combination omega3_sq_add
  have h4 : omega3 ^ 4 = omega3 := by linear_combination omega3 * omega3_cube
  have h5 : omega3 ^ 5 = -omega3 - 1 := by
    linear_combination omega3 ^ 2 * omega3_cube + h1
  rw [omega3_inv]
  ring_nf
  rw [h4, h5, h1]
  ring

/-! ### Finite $q$-binomial identities -/

/-- Alternating polynomial $q$-binomial identity with $\left(\frac{j + 1}{3}\right)$ and exponent
$\binom{j}{2}$: for $q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$ and
$L \in \mathbb{N}$,
$$\sum_{j = -L - 1}^L (-1)^j \left(\frac{j + 1}{3}\right) q^{\binom{j}{2}} \binom{2L + 1}{L - j}_q
= \begin{cases} \frac{(q^3; q^3)_{L-1}}{(q; q)_{L-1}} (2 + q^L(1 + q) - q^{2L+1}), & L > 0, \\
1, & L = 0. \end{cases}$$ -/
theorem poly_identity_y {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j - 1) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
      if 0 < L then
        (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (L - 1) / TauCeti.qPochhammer q q (L - 1)) *
          (2 + q ^ L * (1 + q) - q ^ (2 * L + 1))
      else 1 := by
  cases L with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_sub, mul_zero, zero_add, lt_self_iff_false,
      ↓reduceIte]
    have hIcc : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have hleg0 : legendreSym 3 (-1 + 1) = 0 := by rw [ZMod.legendreSym_three_eq_ite]; decide
    have hleg1 : legendreSym 3 (0 + 1) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; decide
    rw [hleg0, hleg1]
    simp
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k)]
    simp only [Nat.add_sub_cancel]
    by_cases hq0 : q = 0
    · subst hq0
      have hsub : ({0, 1} : Finset ℤ) ⊆ Finset.Icc (-((k + 1 : ℕ) : ℤ) - 1) (k + 1 : ℕ) := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Icc]
        rcases hj with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub (fun j _ hjn ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hjn
        have hexp : j * (j - 1) / 2 ≠ 0 := by
          have : 2 ≤ j * (j - 1) := by
            rcases lt_or_gt_of_ne hjn.1 with h | h <;>
              rcases lt_or_gt_of_ne hjn.2 with h1 | h1 <;> nlinarith
          omega
        rw [zero_zpow _ hexp, mul_zero, zero_mul])]
      rw [Finset.sum_pair (by decide)]
      have hleg1 : legendreSym 3 (0 + 1) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; decide
      have hleg2 : legendreSym 3 (1 + 1) = -1 := by rw [ZMod.legendreSym_three_eq_ite]; decide
      rw [hleg1, hleg2]
      have hz0 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ) + 1)
          (((k + 1 : ℕ) : ℤ) - 0) = 1 := by
        rw [QAnalogue.zBinom_zero_base, ite_eq_left (by omega)]
      have hz1 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ) + 1)
          (((k + 1 : ℕ) : ℤ) - 1) = 1 := by
        rw [QAnalogue.zBinom_zero_base, ite_eq_left (by omega)]
      rw [hz0, hz1, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega),
        TauCeti.qPochhammer_zero_right]
      split_ifs <;> norm_num
    · have hterm : ∀ j : ℤ,
          (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j - 1) / 2) *
              QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j) =
            (omega3 * ((-1 : ℂ) ^ j * omega3 ^ j * q ^ (j * (j - 1) / 2) *
                QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j)) -
              omega3⁻¹ * ((-1 : ℂ) ^ j * omega3⁻¹ ^ j * q ^ (j * (j - 1) / 2) *
                QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j))) /
              (omega3 - omega3⁻¹) := fun j ↦ by
        have hleg := ZMod.legendreSym_three_eq_exp_sub_inv (j + 1)
        change (legendreSym 3 (j + 1) : ℂ) =
          (omega3 ^ (j + 1) - omega3⁻¹ ^ (j + 1)) / (omega3 - omega3⁻¹) at hleg
        rw [hleg, zpow_add_one₀ omega3_ne_zero, zpow_add_one₀ (inv_ne_zero omega3_ne_zero)]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        sum_zBinom_half_shift hq0 omega3_ne_zero (k + 1),
        sum_zBinom_half_shift hq0 (inv_ne_zero omega3_ne_zero) (k + 1),
        qPochhammer_pair_succ (u := omega3) k, qPochhammer_pair_succ (u := omega3⁻¹) k, inv_inv]
      rw [mul_comm (TauCeti.qPochhammer (q * omega3⁻¹) q k)
          (TauCeti.qPochhammer (q * omega3) q k),
        show (omega3 * ((1 - omega3) * (1 - q ^ (k + 1) * omega3⁻¹) *
              (1 - q ^ (k + 2) * omega3⁻¹) *
            (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k)) -
            omega3⁻¹ * ((1 - omega3⁻¹) * (1 - q ^ (k + 1) * omega3) * (1 - q ^ (k + 2) * omega3) *
              (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k))) /
            (omega3 - omega3⁻¹) =
          (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k) *
            ((omega3 * (1 - omega3) * (1 - q ^ (k + 1) * omega3⁻¹) *
                (1 - q ^ (k + 1) * q * omega3⁻¹) -
              omega3⁻¹ * (1 - omega3⁻¹) * (1 - q ^ (k + 1) * omega3) *
                (1 - q ^ (k + 1) * q * omega3)) / (omega3 - omega3⁻¹)) by
          rw [pow_succ' q (k + 1)]; ring,
        qPochhammer_omega3_mul_div hq k, poly_factor_y (q ^ (k + 1)) q,
        show (q ^ (k + 1)) ^ 2 * q = q ^ (2 * (k + 1) + 1) by rw [← pow_mul]; ring]

/-- Alternating polynomial $q$-binomial identity with $\left(\frac{j}{3}\right)$ and exponent
$\binom{j}{2}$: for $q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$ and
$L \in \mathbb{N}$,
$$\sum_{j = -L - 1}^L (-1)^j \left(\frac{j}{3}\right) q^{\binom{j}{2}} \binom{2L + 1}{L - j}_q
= \begin{cases} \frac{(q^3; q^3)_{L-1}}{(q; q)_{L-1}} (-1 + q^L(1 + q) + 2 q^{2L+1}), & L > 0, \\
q, & L = 0. \end{cases}$$ -/
theorem poly_identity_z {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (j - 1) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
      if 0 < L then
        (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (L - 1) / TauCeti.qPochhammer q q (L - 1)) *
          (-1 + q ^ L * (1 + q) + 2 * q ^ (2 * L + 1))
      else q := by
  cases L with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_sub, mul_zero, zero_add, lt_self_iff_false,
      ↓reduceIte]
    have hIcc : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have hlegm1 : legendreSym 3 (-1) = -1 := by rw [ZMod.legendreSym_three_eq_ite]; decide
    have hleg0 : legendreSym 3 0 = 0 := by rw [ZMod.legendreSym_three_eq_ite]; decide
    rw [hlegm1, hleg0]
    simp
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k)]
    simp only [Nat.add_sub_cancel]
    by_cases hq0 : q = 0
    · subst hq0
      have hsub : ({1} : Finset ℤ) ⊆ Finset.Icc (-((k + 1 : ℕ) : ℤ) - 1) (k + 1 : ℕ) := by
        intro j hj
        rw [Finset.mem_singleton] at hj
        subst hj
        rw [Finset.mem_Icc]
        omega
      have hleg0 : legendreSym 3 0 = 0 := by rw [ZMod.legendreSym_three_eq_ite]; decide
      rw [← Finset.sum_subset hsub (fun j _ hjn ↦ by
        rw [Finset.mem_singleton] at hjn
        by_cases hj0 : j = 0
        · subst hj0; rw [hleg0]; simp
        · have hexp : j * (j - 1) / 2 ≠ 0 := by
            have : 2 ≤ j * (j - 1) := by
              rcases lt_or_gt_of_ne hj0 with h | h <;>
                rcases lt_or_gt_of_ne hjn with h1 | h1 <;> nlinarith
            omega
          rw [zero_zpow _ hexp, mul_zero, zero_mul])]
      rw [Finset.sum_singleton]
      have hleg1 : legendreSym 3 1 = 1 := by rw [ZMod.legendreSym_three_eq_ite]; decide
      rw [hleg1]
      have hz1 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ) + 1)
          (((k + 1 : ℕ) : ℤ) - 1) = 1 := by
        rw [QAnalogue.zBinom_zero_base, ite_eq_left (by omega)]
      rw [hz1, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega),
        TauCeti.qPochhammer_zero_right]
      split_ifs <;> norm_num
    · have hterm : ∀ j : ℤ,
          (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (j - 1) / 2) *
              QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j) =
            ((-1 : ℂ) ^ j * omega3 ^ j * q ^ (j * (j - 1) / 2) *
                QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j) -
              (-1 : ℂ) ^ j * omega3⁻¹ ^ j * q ^ (j * (j - 1) / 2) *
                QAnalogue.zBinom q (2 * ((k + 1 : ℕ) : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - j)) /
              (omega3 - omega3⁻¹) := fun j ↦ by
        have hleg := ZMod.legendreSym_three_eq_exp_sub_inv j
        change (legendreSym 3 j : ℂ) =
          (omega3 ^ j - omega3⁻¹ ^ j) / (omega3 - omega3⁻¹) at hleg
        rw [hleg]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_div, Finset.sum_sub_distrib,
        sum_zBinom_half_shift hq0 omega3_ne_zero (k + 1),
        sum_zBinom_half_shift hq0 (inv_ne_zero omega3_ne_zero) (k + 1),
        qPochhammer_pair_succ (u := omega3) k, qPochhammer_pair_succ (u := omega3⁻¹) k, inv_inv]
      rw [mul_comm (TauCeti.qPochhammer (q * omega3⁻¹) q k)
          (TauCeti.qPochhammer (q * omega3) q k),
        show ((1 - omega3) * (1 - q ^ (k + 1) * omega3⁻¹) * (1 - q ^ (k + 2) * omega3⁻¹) *
            (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k) -
            (1 - omega3⁻¹) * (1 - q ^ (k + 1) * omega3) * (1 - q ^ (k + 2) * omega3) *
              (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k)) /
            (omega3 - omega3⁻¹) =
          (TauCeti.qPochhammer (q * omega3) q k * TauCeti.qPochhammer (q * omega3⁻¹) q k) *
            (((1 - omega3) * (1 - q ^ (k + 1) * omega3⁻¹) * (1 - q ^ (k + 1) * q * omega3⁻¹) -
              (1 - omega3⁻¹) * (1 - q ^ (k + 1) * omega3) * (1 - q ^ (k + 1) * q * omega3)) /
              (omega3 - omega3⁻¹)) by
          rw [pow_succ' q (k + 1)]; ring,
        qPochhammer_omega3_mul_div hq k, poly_factor_z (q ^ (k + 1)) q]
      congr 1
      rw [← pow_mul]
      ring

/-- Complete three-cycle vanishing for the Legendre symbol modulo $3$:
$\left(\frac{j}{3}\right) + \left(\frac{j + 1}{3}\right) + \left(\frac{j + 2}{3}\right) = 0$. -/
theorem legendreSym_three_cycle_vanishing (j : ℤ) :
    legendreSym 3 j + legendreSym 3 (j + 1) + legendreSym 3 (j + 2) = 0 :=
  ZMod.legendreSym_three_cycle_sum j

/-- Alternating polynomial $q$-binomial identity with $\left(\frac{j + 2}{3}\right)$, obtained by
adding `poly_identity_y` and `poly_identity_z` via `legendreSym_three_cycle_vanishing`:
$$\sum_{j = -L - 1}^L (-1)^{j+1} \left(\frac{j + 2}{3}\right) q^{\binom{j}{2}}
\binom{2L + 1}{L - j}_q
= \begin{cases} \frac{(q^3; q^3)_{L-1}}{(q; q)_{L-1}} (1 + q^{2L+1} + 2 q^L (1 + q)), & L > 0, \\
1 + q, & L = 0. \end{cases}$$ -/
theorem poly_identity_xy {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
      if 0 < L then
        (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (L - 1) / TauCeti.qPochhammer q q (L - 1)) *
          (1 + q ^ (2 * L + 1) + 2 * q ^ L * (1 + q))
      else 1 + q := by
  have hsum := congrArg₂ (· + ·) (poly_identity_y hq L) (poly_identity_z hq L)
  rw [← Finset.sum_add_distrib] at hsum
  have hlhs :
      (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          ((-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j - 1) / 2) *
              QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) +
            (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (j - 1) / 2) *
              QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j))) =
        ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcyc : (legendreSym 3 j : ℂ) + (legendreSym 3 (j + 1) : ℂ) =
        -(legendreSym 3 (j + 2) : ℂ) := by
      have h0 : ((legendreSym 3 j + legendreSym 3 (j + 1) + legendreSym 3 (j + 2) : ℤ) : ℂ) =
          0 := by
        rw [legendreSym_three_cycle_vanishing j, Int.cast_zero]
      push_cast at h0
      linear_combination h0
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination (-1 : ℂ) ^ j * q ^ (j * (j - 1) / 2) *
      QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) * hcyc
  rw [hlhs] at hsum
  refine hsum.trans ?_
  split_ifs <;> ring

/-! ### Infinite-series Bailey and quintuple-product helper lemmas -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := fun h ↦ by
  have hlt := norm_pow_lt_one_pos hq (Nat.succ_ne_zero m)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_add_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : 1 + q ≠ 0 := fun h ↦ by
  have hq1 : q = -1 := eq_neg_of_add_eq_zero_right h
  rw [hq1, norm_neg, norm_one] at hq
  exact lt_irrefl 1 hq

private lemma mul_pred_div_two_nonneg (j : ℤ) : 0 ≤ j * (j - 1) / 2 := by
  have h : 0 ≤ j * (j - 1) := by rcases le_or_gt j 0 with hj | hj <;> nlinarith
  omega

private lemma sq_add_self_nonneg (j : ℤ) : 0 ≤ j ^ 2 + j := by
  have hfac : j ^ 2 + j = j * (j + 1) := by ring
  rw [hfac]
  rcases le_or_gt 0 j with hj | hj
  · positivity
  · exact mul_nonneg_of_nonpos_of_nonpos hj.le (by omega)

private lemma two_mul_exp_add_sq_add (j : ℤ) :
    j * (j - 1) / 2 + (j ^ 2 + j) = j * (3 * j + 1) / 2 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self j).two_dvd
  have hb : 2 ∣ j * (3 * j + 1) := by
    rw [show j * (3 * j + 1) = j * (j - 1) + 2 * (j ^ 2 + j) by ring]
    exact dvd_add (Int.even_mul_pred_self j).two_dvd (dvd_mul_right 2 _)
  obtain ⟨b, hb'⟩ := hb
  rw [show j * (j - 1) / 2 = a by omega, show j * (3 * j + 1) / 2 = b by omega]
  have h2 : 2 * (a + (j ^ 2 + j)) = 2 * b := by linear_combination -ha + hb'
  omega

private lemma zpow_half_add_sq (q : ℂ) (j : ℤ) :
    q ^ (j * (j - 1) / 2) * q ^ (j ^ 2 + j) = q ^ (j * (3 * j + 1) / 2) := by
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, j * (j - 1) / 2 = (m₁ : ℤ) :=
    ⟨(j * (j - 1) / 2).toNat, (Int.toNat_of_nonneg (mul_pred_div_two_nonneg j)).symm⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, j ^ 2 + j = (m₂ : ℤ) :=
    ⟨(j ^ 2 + j).toNat, (Int.toNat_of_nonneg (sq_add_self_nonneg j)).symm⟩
  have hadd : j * (3 * j + 1) / 2 = ((m₁ + m₂ : ℕ) : ℤ) := by
    have heq := two_mul_exp_add_sq_add j
    omega
  rw [hm₁, hm₂, hadd, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]

private lemma norm_legendreSym_three_le (j : ℤ) : ‖(legendreSym 3 j : ℂ)‖ ≤ 1 := by
  rw [ZMod.legendreSym_three_eq_ite]
  split_ifs <;> norm_num

private lemma norm_qpow_half_le {q : ℂ} (hq : ‖q‖ < 1) (j : ℤ) :
    ‖q ^ (j * (j - 1) / 2)‖ ≤ 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j * (j - 1) / 2 = (m : ℤ) :=
    ⟨(j * (j - 1) / 2).toNat, (Int.toNat_of_nonneg (mul_pred_div_two_nonneg j)).symm⟩
  rw [hm, zpow_natCast, norm_pow]
  exact pow_le_one₀ (norm_nonneg q) hq.le

private lemma norm_neg_one_zpow_mul_leg_mul_qpow_le {q : ℂ} (hq : ‖q‖ < 1) (e s j : ℤ) :
    ‖(-1 : ℂ) ^ (j + e) * (legendreSym 3 (j + s) : ℂ) * q ^ (j * (j - 1) / 2)‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  calc
    ‖(legendreSym 3 (j + s) : ℂ)‖ * ‖q ^ (j * (j - 1) / 2)‖ ≤ 1 * 1 :=
      mul_le_mul (norm_legendreSym_three_le _) (norm_qpow_half_le hq j)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma exists_norm_bailey_F_bound {q : ℂ} (hq : ‖q‖ < 1) (f0 : ℂ) {P : ℕ → ℂ}
    {M : ℝ} (hP : ∀ k : ℕ, ‖P k‖ ≤ M) :
    ∃ B : ℝ, ∀ r : ℕ,
      ‖if 0 < r then
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (r - 1) / TauCeti.qPochhammer q q (r - 1)) *
            P (r - 1)
        else f0‖ ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := QCalculus.exists_norm_inv_qPochhammer_le hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq (by norm_num)
  let B0 : ℝ := Real.exp (‖q ^ 3‖ / (1 - ‖q ^ 3‖)) * C
  refine ⟨max ‖f0‖ (B0 * M), fun r ↦ ?_⟩
  cases r with
  | zero => simp only [lt_self_iff_false, ↓reduceIte]; exact le_max_left _ _
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel, norm_mul, div_eq_mul_inv]
    have hrat :
        ‖TauCeti.qPochhammer (q ^ 3) (q ^ 3) k * (TauCeti.qPochhammer q q k)⁻¹‖ ≤ B0 := by
      rw [norm_mul]
      exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp (q ^ 3) hq3 k) (hC k)
        (norm_nonneg _) (Real.exp_pos _).le
    exact (mul_le_mul hrat (hP k) (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le hC_pos.le)).trans (le_max_right _ _)

private lemma bailey_a1_split_one_add {q : ℂ} (hq : ‖q‖ < 1) {α : ℤ → ℂ} {F : ℕ → ℂ}
    (hpair : QCalculus.IsBilateralBaileyPair q 1 α F)
    (hF_bd : ∃ B : ℝ, ∀ r : ℕ, ‖F r‖ ≤ B) (hα_bd : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B) :
    F 0 + ∑' r : ℕ,
        q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
          F (r + 1) =
      (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ * ∑' j : ℤ, α j * q ^ (j ^ 2 + j) := by
  have hb := QCalculus.tsum_bilateral_bailey_iter_of_bounded hq (le_refl 1) Nat.zero_lt_one
    hpair hF_bd hα_bd
  have hs := QCalculus.summable_norm_bilateralBaileyIterInfTerm_of_bounded hq 1
    Nat.zero_lt_one hF_bd
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have hterm : ∀ r : ℕ,
      QCalculus.bilateralBaileyIterInfTerm q 1 F Nat.zero_lt_one (e.symm r) =
        q ^ (r ^ 2 + r) * (TauCeti.qPochhammer q q (2 * r + 1))⁻¹ * F r := fun r ↦ by
    rw [QCalculus.bilateralBaileyIterInfTerm_apply, Fin.prod_univ_zero, mul_one,
      Fin.sum_univ_one]
    have h0 : QCalculus.partialTailSum (e.symm r) 0 = r := by
      change QCalculus.partialTailSum (fun _ : Fin 1 ↦ r) ⟨0, Nat.zero_lt_one⟩ = r
      rw [QCalculus.partialTailSum_zero Nat.zero_lt_one, Fin.sum_univ_one]
    have hlast : (e.symm r) ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ = r := rfl
    rw [h0, hlast, one_mul,
      show 2 * (r : ℤ) + (1 : ℕ) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
      QSeries.A2Bailey.invQPoch_natCast]
  have hsN : Summable fun r : ℕ ↦
      q ^ (r ^ 2 + r) * (TauCeti.qPochhammer q q (2 * r + 1))⁻¹ * F r :=
    (e.symm.summable_iff.mpr hs.of_norm).congr hterm
  have hlhs_eq :
      (∑' n : Fin 1 → ℕ, QCalculus.bilateralBaileyIterInfTerm q 1 F Nat.zero_lt_one n) =
        F 0 * (1 - q)⁻¹ + ∑' r : ℕ,
          q ^ ((r + 1) ^ 2 + (r + 1)) * (TauCeti.qPochhammer q q (2 * (r + 1) + 1))⁻¹ *
            F (r + 1) := by
    rw [← e.symm.tsum_eq, tsum_congr hterm, hsN.tsum_eq_zero_add]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, pow_zero,
      mul_zero, one_mul]
    rw [TauCeti.qPochhammer_one, mul_comm _ (F 0)]
  have h1q : 1 - q ≠ 0 := by simpa only [zero_add, pow_one] using one_sub_pow_succ_ne_zero hq 0
  have hshift : TauCeti.qPochhammerInf q q = (1 - q) * TauCeti.qPochhammerInf (q ^ 2) q := by
    simpa only [sq] using TauCeti.qPochhammerInf_eq_mul_shift hq q
  have hmul := congrArg ((1 - q) * ·) hb
  rw [hlhs_eq, mul_add, ← mul_assoc, mul_comm (1 - q) (F 0), mul_assoc (F 0),
    mul_inv_cancel₀ h1q, mul_one, ← tsum_mul_left] at hmul
  have htail :
      (∑' r : ℕ, (1 - q) *
          (q ^ ((r + 1) ^ 2 + (r + 1)) * (TauCeti.qPochhammer q q (2 * (r + 1) + 1))⁻¹ *
            F (r + 1))) =
        ∑' r : ℕ,
          q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
            F (r + 1) := by
    refine tsum_congr fun r ↦ ?_
    rw [TauCeti.qPochhammer_succ_left q q (2 * (r + 1)), ← sq, mul_inv,
      mul_comm (1 - q)⁻¹ (TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)))⁻¹]
    calc
      (1 - q) * (q ^ ((r + 1) ^ 2 + (r + 1)) *
          ((TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)))⁻¹ * (1 - q)⁻¹) * F (r + 1))
        = ((1 - q) * (1 - q)⁻¹) *
            (q ^ ((r + 1) ^ 2 + (r + 1)) *
              (TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)))⁻¹ * F (r + 1)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h1q, one_mul, div_eq_mul_inv]
  have hrhs_eq :
      (1 - q) * ((TauCeti.qPochhammerInf q q)⁻¹ *
          ∑' j : ℤ, α j * q ^ (((1 : ℕ) : ℤ) * (j ^ 2 + ((1 : ℕ) : ℤ) * j))) =
        (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ * ∑' j : ℤ, α j * q ^ (j ^ 2 + j) := by
    rw [hshift, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1q, one_mul]
    congr 1
    exact tsum_congr fun j ↦ by simp only [Nat.cast_one, one_mul]
  rw [htail, hrhs_eq] at hmul
  exact hmul

private lemma summable_neg_one_zpow_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2) := by
  have hs := QCalculus.summable_norm_zpow_quad_mul_of_bounded hq (le_refl 1) Nat.zero_lt_one
    (α := fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ (j * (j - 1) / 2)) ⟨1, fun j ↦ by
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      exact norm_qpow_half_le hq j⟩
  refine hs.of_norm.congr fun j ↦ ?_
  rw [Nat.cast_one, one_mul, one_mul, mul_assoc, zpow_half_add_sq q j]

private lemma neg_one_zpow_three_mul (k : ℤ) : (-1 : ℂ) ^ (3 * k) = (-1 : ℂ) ^ k := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul, zpow_two]
    norm_num

private lemma two_dvd_pent_sub (k : ℤ) : 2 ∣ k * (3 * k - 1) := by
  rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private lemma two_dvd_pent_add (k : ℤ) : 2 ∣ k * (3 * k + 1) := by
  rw [show k * (3 * k + 1) = k * (k - 1) + 2 * (k ^ 2 + k) by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private lemma qpow_pent_mul {q : ℂ} (hq0 : q ≠ 0) (c : ℤ) (d : ℕ) (a₁ a₂ b₂ : ℤ)
    (h1 : 2 ∣ a₁) (h2 : 2 ∣ a₂) (he : 2 * c + 9 * a₁ + 2 * (d : ℤ) * b₂ = a₂) :
    q ^ c * ((q ^ 9) ^ (a₁ / 2) * (q ^ d) ^ b₂) = q ^ (a₂ / 2) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have h2 : 2 * (c + (9 * u + (d : ℤ) * b₂)) = 2 * v := by
    linear_combination he - 9 * hu + hv
  rw [show a₁ / 2 = u by omega, show a₂ / 2 = v by omega,
    ← zpow_natCast q 9, ← zpow_mul, Nat.cast_ofNat,
    ← zpow_natCast q d, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
    show c + (9 * u + (d : ℤ) * b₂) = v by linarith]

private def negSubOneEquiv : ℤ ≃ ℤ where
  toFun k := -k - 1
  invFun k := -k - 1
  left_inv k := by dsimp only; omega
  right_inv k := by dsimp only; omega

private lemma theta_y_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
      QCalculus.quintupleProduct (q ^ 2) (q ^ 9) := by
  let f : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2)
  have hf := summable_neg_one_zpow_pentagonal hq
  have hmul :
      (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
        ∑' j : ℤ, (legendreSym 3 (j + 1) : ℂ) * f j := tsum_congr fun j ↦ by dsimp only [f]; ring
  rw [hmul, QCalculus.tsum_legendreSym_three_mul hf 1]
  have hs1 :
      (∑' k : ℤ, f (3 * k + 1 - 1)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k - 1) / 2) * (q ^ 2) ^ (3 * k) := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    rw [show 3 * k + 1 - 1 = 3 * k by omega, neg_one_zpow_three_mul, mul_assoc ((-1 : ℂ) ^ k)]
    congr 1
    simpa only [zpow_zero, one_mul] using (qpow_pent_mul hq0 0 2 _ _ (3 * k)
      (two_dvd_pent_sub k) (two_dvd_pent_add (3 * k)) (by ring)).symm
  have hs2 :
      -(∑' k : ℤ, f (-3 * k - 1 - 1)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k + 1) / 2) * (q ^ 2) ^ (3 * k + 1) := by
    rw [← tsum_neg, ← negSubOneEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, negSubOneEquiv]
    rw [Equiv.coe_fn_mk, show -3 * (-k - 1) - 1 - 1 = 3 * k + 1 by omega,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_three_mul,
      show -((-1 : ℂ) ^ k * (-1) * q ^ ((3 * k + 1) * (3 * (3 * k + 1) + 1) / 2)) =
        (-1 : ℂ) ^ k * q ^ ((3 * k + 1) * (3 * (3 * k + 1) + 1) / 2) by ring,
      mul_assoc ((-1 : ℂ) ^ k)]
    congr 1
    simpa only [zpow_zero, one_mul] using (qpow_pent_mul hq0 0 2 _ _ (3 * k + 1)
      (two_dvd_pent_add k) (two_dvd_pent_add (3 * k + 1)) (by ring)).symm
  rw [sub_eq_add_neg, hs1, hs2]
  exact QCalculus.tsum_quintuple_product_add (norm_pow_lt_one_pos hq (by norm_num))
    (pow_ne_zero 2 hq0)

private lemma theta_z_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
      q * QCalculus.quintupleProduct (q ^ 4) (q ^ 9) := by
  let f : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j * (3 * j + 1) / 2)
  have hf := summable_neg_one_zpow_pentagonal hq
  have hmul :
      (∑' j : ℤ, (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
        ∑' j : ℤ, (legendreSym 3 (j + 0) : ℂ) * f j :=
    tsum_congr fun j ↦ by dsimp only [f]; rw [add_zero]; ring
  rw [hmul, QCalculus.tsum_legendreSym_three_mul hf 0]
  have hs1 :
      (∑' k : ℤ, f (3 * k + 1 - 0)) =
        ∑' k : ℤ,
          q * ((-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k + 1) / 2) * (q ^ 4) ^ (3 * k + 1)) := by
    rw [← negSubOneEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, negSubOneEquiv]
    rw [Equiv.coe_fn_mk, sub_zero, show 3 * (-k - 1) + 1 = -(3 * k + 2) by omega,
      neg_one_zpow_neg, show 3 * k + 2 = 3 * k + 1 + 1 by omega,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_three_mul,
      show (-1 : ℂ) ^ k * (-1) * (-1) * q ^ (-(3 * k + 1 + 1) * (3 * -(3 * k + 1 + 1) + 1) / 2) =
        (-1 : ℂ) ^ k * q ^ (-(3 * k + 1 + 1) * (3 * -(3 * k + 1 + 1) + 1) / 2) by ring,
      show q * ((-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k + 1) / 2) * (q ^ 4) ^ (3 * k + 1)) =
        (-1 : ℂ) ^ k * (q ^ (1 : ℤ) * ((q ^ 9) ^ (k * (3 * k + 1) / 2) * (q ^ 4) ^ (3 * k + 1)))
        by rw [zpow_one]; ring]
    congr 1
    exact (qpow_pent_mul hq0 1 4 _ _ (3 * k + 1)
      (two_dvd_pent_add k) (two_dvd_pent_add (-(3 * k + 1 + 1))) (by ring)).symm
  have hs2 :
      -(∑' k : ℤ, f (-3 * k - 1 - 0)) =
        ∑' k : ℤ, q * ((-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k - 1) / 2) * (q ^ 4) ^ (3 * k)) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    rw [sub_zero, show -3 * k - 1 = -(3 * k + 1) by omega, neg_one_zpow_neg,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_three_mul,
      show -((-1 : ℂ) ^ k * (-1) * q ^ (-(3 * k + 1) * (3 * -(3 * k + 1) + 1) / 2)) =
        (-1 : ℂ) ^ k * q ^ (-(3 * k + 1) * (3 * -(3 * k + 1) + 1) / 2) by ring,
      show q * ((-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k - 1) / 2) * (q ^ 4) ^ (3 * k)) =
        (-1 : ℂ) ^ k * (q ^ (1 : ℤ) * ((q ^ 9) ^ (k * (3 * k - 1) / 2) * (q ^ 4) ^ (3 * k)))
        by rw [zpow_one]; ring]
    congr 1
    exact (qpow_pent_mul hq0 1 4 _ _ (3 * k)
      (two_dvd_pent_sub k) (two_dvd_pent_add (-(3 * k + 1))) (by ring)).symm
  rw [sub_eq_add_neg, hs1, hs2, add_comm, tsum_mul_left, tsum_mul_left, ← mul_add,
    QCalculus.tsum_quintuple_product_add (norm_pow_lt_one_pos hq (by norm_num))
      (pow_ne_zero 4 hq0)]

private lemma theta_w_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' j : ℤ, (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
      QCalculus.quintupleProduct q (q ^ 9) := by
  let g : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ (j + 1) * q ^ (j * (3 * j + 1) / 2)
  have hg : Summable g :=
    (summable_neg_one_zpow_pentagonal hq).neg.congr fun j ↦ by
      dsimp only [g]; rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  have hmul :
      (∑' j : ℤ, (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (3 * j + 1) / 2)) =
        ∑' j : ℤ, (legendreSym 3 (j + 2) : ℂ) * g j := tsum_congr fun j ↦ by dsimp only [g]; ring
  rw [hmul, QCalculus.tsum_legendreSym_three_mul hg 2]
  have hs1 :
      (∑' k : ℤ, g (3 * k + 1 - 2)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k + 1) / 2) * q ^ (3 * k + 1) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [Equiv.neg_apply, show 3 * (-k) + 1 - 2 + 1 = -(3 * k) by omega,
      show 3 * (-k) + 1 - 2 = -(3 * k + 1) by omega, neg_one_zpow_neg, neg_one_zpow_three_mul,
      mul_assoc ((-1 : ℂ) ^ k)]
    congr 1
    simpa only [zpow_zero, one_mul, pow_one] using (qpow_pent_mul hq0 0 1 _ _ (3 * k + 1)
      (two_dvd_pent_add k) (two_dvd_pent_add (-(3 * k + 1))) (by ring)).symm
  have hs2 :
      -(∑' k : ℤ, g (-3 * k - 1 - 2)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 9) ^ (k * (3 * k - 1) / 2) * q ^ (3 * k) := by
    rw [← tsum_neg, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [Equiv.subRight_apply, show -3 * (k - 1) - 1 - 2 + 1 = -(3 * k) + 1 by omega,
      show -3 * (k - 1) - 1 - 2 = -(3 * k) by omega,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_neg, neg_one_zpow_three_mul,
      show -((-1 : ℂ) ^ k * (-1) * q ^ (-(3 * k) * (3 * -(3 * k) + 1) / 2)) =
        (-1 : ℂ) ^ k * q ^ (-(3 * k) * (3 * -(3 * k) + 1) / 2) by ring,
      mul_assoc ((-1 : ℂ) ^ k)]
    congr 1
    simpa only [zpow_zero, one_mul, pow_one] using (qpow_pent_mul hq0 0 1 _ _ (3 * k)
      (two_dvd_pent_sub k) (two_dvd_pent_add (-(3 * k))) (by ring)).symm
  rw [sub_eq_add_neg, hs1, hs2, add_comm]
  exact QCalculus.tsum_quintuple_product_add (norm_pow_lt_one_pos hq (by norm_num)) hq0

private lemma norm_quad_poly_le {q : ℂ} (hq : ‖q‖ < 1) (a b : ℂ) (k : ℕ) :
    ‖a + q ^ (k + 1) * (1 + q) + b * q ^ (2 * (k + 1) + 1)‖ ≤ ‖a‖ + 2 + ‖b‖ := by
  have h1 : ‖q ^ (k + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h2 : ‖q ^ (2 * (k + 1) + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h3 : ‖1 + q‖ ≤ 2 := (norm_add_le 1 q).trans (by rw [norm_one]; linarith)
  calc
    ‖a + q ^ (k + 1) * (1 + q) + b * q ^ (2 * (k + 1) + 1)‖
      ≤ (‖a‖ + ‖q ^ (k + 1)‖ * ‖1 + q‖) + ‖b‖ * ‖q ^ (2 * (k + 1) + 1)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ (‖a‖ + 1 * 2) + ‖b‖ * 1 := by gcongr
    _ = ‖a‖ + 2 + ‖b‖ := by ring

private lemma bailey_ratio_series_eq {q : ℂ} (hq : ‖q‖ < 1) {α : ℤ → ℂ} {P : ℕ → ℂ}
    (f0 : ℂ) {M : ℝ}
    (hpair : ∀ L : ℕ,
      (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          α j * QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j)) =
        if 0 < L then
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (L - 1) / TauCeti.qPochhammer q q (L - 1)) *
            P (L - 1)
        else f0)
    (hP : ∀ k : ℕ, ‖P k‖ ≤ M) (hα : ∃ B : ℝ, ∀ j : ℤ, ‖α j‖ ≤ B) :
    f0 + ∑' r : ℕ,
        q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) * P r =
      (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ * ∑' j : ℤ, α j * q ^ (j ^ 2 + j) := by
  let F : ℕ → ℂ := fun L ↦
    if 0 < L then
      (TauCeti.qPochhammer (q ^ 3) (q ^ 3) (L - 1) / TauCeti.qPochhammer q q (L - 1)) * P (L - 1)
    else f0
  have hp : QCalculus.IsBilateralBaileyPair q 1 α F := by
    rw [QCalculus.isBilateralBaileyPair_iff]
    intro L
    exact (hpair L).symm
  have hF_bd := exists_norm_bailey_F_bound hq f0 (P := P) hP
  have hb := bailey_a1_split_one_add hq hp hF_bd hα
  have hF0 : F 0 = f0 := rfl
  have hFsucc : ∀ r : ℕ, F (r + 1) =
      (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) * P r := fun r ↦ by
    dsimp only [F]
    rw [ite_eq_left (Nat.succ_pos r), Nat.add_sub_cancel]
  rw [hF0] at hb
  simp_rw [hFsucc, ← mul_assoc] at hb
  exact hb

/-! ### Infinite $q$-series identities -/

/-- Infinite $q$-series identity derived from `poly_identity_y` via Bailey's lemma ($a = 1$)
and Watson's quintuple product identity: for $\lVert q \rVert < 1$,
$$1 + \sum_{r \ge 1} \frac{q^{r^2 + r}}{(q^2; q)_{2r}} \frac{(q^3; q^3)_{r-1}}{(q; q)_{r-1}}
(2 + q^r(1 + q) - q^{1 + 2r})
= \frac{(q^9, -q^2, -q^7; q^9)_\infty (q^5, q^{13}; q^{18})_\infty}{(q^2; q)_\infty}.$$ -/
theorem series_identity_y {q : ℂ} (hq : ‖q‖ < 1) :
    1 + ∑' r : ℕ,
        q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
          (2 + q ^ (r + 1) * (1 + q) - q ^ (1 + 2 * (r + 1))) =
      (TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 9) *
          TauCeti.qPochhammerInf (-q ^ 7) (q ^ 9) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 18) *
          TauCeti.qPochhammerInf (q ^ 13) (q ^ 18)) /
        TauCeti.qPochhammerInf (q ^ 2) q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_congr (fun r ↦ by rw [zero_pow (by positivity), zero_div, zero_mul, zero_mul]),
      tsum_zero, add_zero]
    simp
  · let α : ℤ → ℂ := fun j ↦
      (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j - 1) / 2)
    let P : ℕ → ℂ := fun r ↦ 2 + q ^ (r + 1) * (1 + q) - q ^ (1 + 2 * (r + 1))
    have hb := bailey_ratio_series_eq hq (α := α) (P := P) 1
      (fun L ↦ by
        have hpy := poly_identity_y (one_sub_pow_succ_ne_zero hq) L
        cases L with
        | zero => simpa [α] using hpy
        | succ k => simpa [α, P, add_comm 1 (2 * (k + 1))] using hpy)
      (fun k ↦ by
        rw [show P k = 2 + q ^ (k + 1) * (1 + q) + (-1) * q ^ (2 * (k + 1) + 1) by
          dsimp only [P]; rw [add_comm 1 (2 * (k + 1))]; ring]
        exact norm_quad_poly_le hq 2 (-1) k)
      ⟨1, fun j ↦ by simpa only [add_zero] using norm_neg_one_zpow_mul_leg_mul_qpow_le hq 0 1 j⟩
    have htheta : (∑' j : ℤ, α j * q ^ (j ^ 2 + j)) =
        QCalculus.quintupleProduct (q ^ 2) (q ^ 9) := by
      rw [← theta_y_eq hq hq0]
      exact tsum_congr fun j ↦ by dsimp only [α]; rw [mul_assoc, zpow_half_add_sq]
    rw [hb, htheta, div_eq_mul_inv, mul_comm _ (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹,
      QCalculus.quintupleProduct_def]
    congr 1
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    rw [show -q ^ 9 / q ^ 2 = -q ^ 7 by field_simp [hq2_ne],
      show q ^ 9 / (q ^ 2) ^ 2 = q ^ 5 by field_simp [hq2_ne],
      show q ^ 9 * (q ^ 2) ^ 2 = q ^ 13 by ring, show (q ^ 9) ^ 2 = q ^ 18 by ring]
    ring

/-- Infinite $q$-series identity derived from `poly_identity_z` via Bailey's lemma ($a = 1$)
and Watson's quintuple product identity: for $\lVert q \rVert < 1$,
$$1 + \sum_{r \ge 1} \frac{q^{r^2 + r - 1}}{(q^2; q)_{2r}} \frac{(q^3; q^3)_{r-1}}{(q; q)_{r-1}}
(-1 + q^r(1 + q) + 2 q^{2r+1})
= \frac{(q^9, -q^4, -q^5; q^9)_\infty (q, q^{17}; q^{18})_\infty}{(q^2; q)_\infty}.$$ -/
theorem series_identity_z {q : ℂ} (hq : ‖q‖ < 1) :
    1 + ∑' r : ℕ,
        q ^ ((r + 1) ^ 2 + (r + 1) - 1) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
          (-1 + q ^ (r + 1) * (1 + q) + 2 * q ^ (2 * (r + 1) + 1)) =
      (TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 9) *
          TauCeti.qPochhammerInf (-q ^ 5) (q ^ 9) * TauCeti.qPochhammerInf q (q ^ 18) *
          TauCeti.qPochhammerInf (q ^ 17) (q ^ 18)) /
        TauCeti.qPochhammerInf (q ^ 2) q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_congr (fun r ↦ by
      have h1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
      rw [zero_pow (by omega), zero_div, zero_mul, zero_mul]), tsum_zero, add_zero]
    simp
  · let α : ℤ → ℂ := fun j ↦
      (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (j - 1) / 2)
    let P : ℕ → ℂ := fun r ↦ -1 + q ^ (r + 1) * (1 + q) + 2 * q ^ (2 * (r + 1) + 1)
    have hb := bailey_ratio_series_eq hq (α := α) (P := P) q
      (fun L ↦ by
        have hpz := poly_identity_z (one_sub_pow_succ_ne_zero hq) L
        cases L with
        | zero => simpa [α] using hpz
        | succ k => simpa [α, P] using hpz)
      (fun k ↦ norm_quad_poly_le hq (-1) 2 k)
      ⟨1, fun j ↦ by simpa only [add_zero] using norm_neg_one_zpow_mul_leg_mul_qpow_le hq 0 0 j⟩
    have htheta : (∑' j : ℤ, α j * q ^ (j ^ 2 + j)) =
        q * QCalculus.quintupleProduct (q ^ 4) (q ^ 9) := by
      rw [← theta_z_eq hq hq0]
      exact tsum_congr fun j ↦ by dsimp only [α]; rw [mul_assoc, zpow_half_add_sq]
    rw [htheta] at hb
    have hdiv := congrArg (q⁻¹ * ·) hb
    rw [mul_add, inv_mul_cancel₀ hq0, ← tsum_mul_left] at hdiv
    have hlhs :
        (∑' r : ℕ, q⁻¹ *
            (q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
              (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) * P r)) =
          ∑' r : ℕ,
            q ^ ((r + 1) ^ 2 + (r + 1) - 1) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
              (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
              (-1 + q ^ (r + 1) * (1 + q) + 2 * q ^ (2 * (r + 1) + 1)) := by
      refine tsum_congr fun r ↦ ?_
      have hpos : 1 ≤ (r + 1) ^ 2 + (r + 1) := by nlinarith
      have hpow : q⁻¹ * q ^ ((r + 1) ^ 2 + (r + 1)) = q ^ ((r + 1) ^ 2 + (r + 1) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      dsimp only [P]
      calc
        q⁻¹ * (q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
            (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
            (-1 + q ^ (r + 1) * (1 + q) + 2 * q ^ (2 * (r + 1) + 1)))
          = (q⁻¹ * q ^ ((r + 1) ^ 2 + (r + 1))) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
              (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
              (-1 + q ^ (r + 1) * (1 + q) + 2 * q ^ (2 * (r + 1) + 1)) := by ring
        _ = _ := by rw [hpow]
    have hrhs :
        q⁻¹ * ((TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ *
            (q * QCalculus.quintupleProduct (q ^ 4) (q ^ 9))) =
          (TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 9) *
              TauCeti.qPochhammerInf (-q ^ 5) (q ^ 9) * TauCeti.qPochhammerInf q (q ^ 18) *
              TauCeti.qPochhammerInf (q ^ 17) (q ^ 18)) /
            TauCeti.qPochhammerInf (q ^ 2) q := by
      have hq4_ne : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
      calc
        q⁻¹ * ((TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ *
            (q * QCalculus.quintupleProduct (q ^ 4) (q ^ 9)))
          = (q⁻¹ * q) * (QCalculus.quintupleProduct (q ^ 4) (q ^ 9) *
              (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹) := by ring
        _ = QCalculus.quintupleProduct (q ^ 4) (q ^ 9) / TauCeti.qPochhammerInf (q ^ 2) q := by
            rw [inv_mul_cancel₀ hq0, one_mul, div_eq_mul_inv]
        _ = _ := by
            rw [QCalculus.quintupleProduct_def,
              show -q ^ 9 / q ^ 4 = -q ^ 5 by field_simp [hq4_ne],
              show q ^ 9 / (q ^ 4) ^ 2 = q by field_simp [hq4_ne],
              show q ^ 9 * (q ^ 4) ^ 2 = q ^ 17 by ring, show (q ^ 9) ^ 2 = q ^ 18 by ring]
            congr 1
            ring
    rw [hlhs, hrhs] at hdiv
    exact hdiv

/-- Infinite $q$-series identity derived from `poly_identity_xy` divided by $1 + q$ via Bailey's
lemma ($a = 1$) and Watson's quintuple product identity: for $\lVert q \rVert < 1$,
$$1 + \sum_{r \ge 1} \frac{q^{r^2 + r}}{(q^2; q)_{2r}} \frac{(q^3; q^3)_{r-1}}{(q; q)_{r-1}}
\left(\frac{1 + q^{1 + 2r}}{1 + q} + 2 q^r\right)
= \frac{(q^9, -q^8, -q^{10}; q^9)_\infty (q^7, q^{11}; q^{18})_\infty}{(q^2; q)_\infty}.$$ -/
theorem series_identity_w {q : ℂ} (hq : ‖q‖ < 1) :
    1 + ∑' r : ℕ,
        q ^ ((r + 1) ^ 2 + (r + 1)) / TauCeti.qPochhammer (q ^ 2) q (2 * (r + 1)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 3) r / TauCeti.qPochhammer q q r) *
          ((1 + q ^ (1 + 2 * (r + 1))) / (1 + q) + 2 * q ^ (r + 1)) =
      (TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 9) *
          TauCeti.qPochhammerInf (-q ^ 10) (q ^ 9) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 18) *
          TauCeti.qPochhammerInf (q ^ 11) (q ^ 18)) /
        TauCeti.qPochhammerInf (q ^ 2) q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_congr (fun r ↦ by rw [zero_pow (by positivity), zero_div, zero_mul, zero_mul]),
      tsum_zero, add_zero]
    simp
  · have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_norm_lt_one hq
    let α : ℤ → ℂ := fun j ↦
      ((-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2)) / (1 + q)
    let P : ℕ → ℂ := fun r ↦ (1 + q ^ (1 + 2 * (r + 1))) / (1 + q) + 2 * q ^ (r + 1)
    have hb := bailey_ratio_series_eq hq (α := α) (P := P) 1
      (fun L ↦ by
        have hxy := congrArg (· / (1 + q)) (poly_identity_xy (one_sub_pow_succ_ne_zero hq) L)
        rw [Finset.sum_div] at hxy
        have hlhs :
            (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
                (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2) *
                  QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) / (1 + q)) =
              ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
                α j * QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) - j) :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [α]; ring
        rw [hlhs] at hxy
        refine hxy.trans ?_
        cases L with
        | zero => simp [div_self h1q]
        | succ k =>
          dsimp only [P]
          rw [ite_eq_left (Nat.succ_pos k), ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel,
            add_comm (2 * (k + 1)) 1]
          field_simp [h1q])
      (fun k ↦ by
        have h1 : ‖q ^ (k + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
        have h2 : ‖q ^ (1 + 2 * (k + 1))‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
        have hnum : ‖1 + q ^ (1 + 2 * (k + 1))‖ ≤ 2 :=
          (norm_add_le 1 _).trans (by rw [norm_one]; linarith)
        rw [show P k = (1 + q ^ (1 + 2 * (k + 1))) * (1 + q)⁻¹ + 2 * q ^ (k + 1) by
          dsimp only [P]; rw [div_eq_mul_inv]]
        calc
          ‖(1 + q ^ (1 + 2 * (k + 1))) * (1 + q)⁻¹ + 2 * q ^ (k + 1)‖
            ≤ ‖1 + q ^ (1 + 2 * (k + 1))‖ * ‖(1 + q)⁻¹‖ + ‖(2 : ℂ)‖ * ‖q ^ (k + 1)‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
              exact (norm_mul _ _).le
          _ ≤ 2 * ‖(1 + q)⁻¹‖ + 2 * 1 := by gcongr; norm_num
          _ = 2 * ‖(1 + q)⁻¹‖ + 2 := by ring)
      ⟨‖(1 + q)⁻¹‖, fun j ↦ by
        dsimp only [α]
        rw [div_eq_mul_inv, norm_mul]
        calc
          ‖(-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2)‖ *
              ‖(1 + q)⁻¹‖
            ≤ 1 * ‖(1 + q)⁻¹‖ := mul_le_mul_of_nonneg_right
                (norm_neg_one_zpow_mul_leg_mul_qpow_le hq 1 2 j) (norm_nonneg _)
          _ = ‖(1 + q)⁻¹‖ := one_mul _⟩
    have htheta : (∑' j : ℤ, α j * q ^ (j ^ 2 + j)) =
        (1 + q)⁻¹ * QCalculus.quintupleProduct q (q ^ 9) := by
      rw [← theta_w_eq hq hq0, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp only [α]
      rw [div_eq_mul_inv, mul_right_comm _ (1 + q)⁻¹, mul_assoc _ _ (q ^ (j ^ 2 + j)),
        zpow_half_add_sq]
      ring
    have hq9 : ‖q ^ 9‖ < 1 := norm_pow_lt_one_pos hq (by norm_num)
    have hshift : TauCeti.qPochhammerInf (-q) (q ^ 9) =
        (1 + q) * TauCeti.qPochhammerInf (-q ^ 10) (q ^ 9) := by
      have hs := TauCeti.qPochhammerInf_eq_mul_shift hq9 (-q)
      rwa [sub_neg_eq_add, show -q * q ^ 9 = -q ^ 10 by ring] at hs
    rw [hb, htheta, div_eq_mul_inv, mul_comm _ (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹]
    congr 1
    rw [QCalculus.quintupleProduct_def, hshift,
      show -q ^ 9 / q = -q ^ 8 by field_simp [hq0],
      show q ^ 9 / q ^ 2 = q ^ 7 by field_simp [hq0],
      show q ^ 9 * q ^ 2 = q ^ 11 by ring, show (q ^ 9) ^ 2 = q ^ 18 by ring]
    calc
      (1 + q)⁻¹ * (TauCeti.qPochhammerInf (-q ^ 8) (q ^ 9) *
          ((1 + q) * TauCeti.qPochhammerInf (-q ^ 10) (q ^ 9)) *
          TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 18) *
          TauCeti.qPochhammerInf (q ^ 11) (q ^ 18))
        = ((1 + q)⁻¹ * (1 + q)) *
            (TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 9) *
              TauCeti.qPochhammerInf (-q ^ 10) (q ^ 9) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 18) *
              TauCeti.qPochhammerInf (q ^ 11) (q ^ 18)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h1q, one_mul]

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness at $q = 1 / 2 \in \mathbb{C}$ and $L = 2$:
confirms $\lVert 1 / 2 \rVert < 1$, $1 - (1 / 2)^{m+1} \ne 0$ for all $m \in \mathbb{N}$,
$1 + 1 / 2 \ne 0$, and nonvanishing of both sides of `poly_identity_y`, `poly_identity_z`,
`poly_identity_xy`, and all numerators and denominators of `series_identity_y`,
`series_identity_z`, and `series_identity_w`. -/
theorem section_three_nonvacuity_witness :
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧ (∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) ∧ 1 + q ≠ 0 ∧
      (∑ j ∈ Finset.Icc (-(2 : ℤ) - 1) 2,
          (-1 : ℂ) ^ j * (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j - 1) / 2) *
            QAnalogue.zBinom q (2 * (2 : ℤ) + 1) ((2 : ℤ) - j)) = 525 / 128 ∧
      (525 / 128 : ℂ) ≠ 0 ∧
      (∑ j ∈ Finset.Icc (-(2 : ℤ) - 1) 2,
          (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) * q ^ (j * (j - 1) / 2) *
            QAnalogue.zBinom q (2 * (2 : ℤ) + 1) ((2 : ℤ) - j)) = -63 / 64 ∧
      (-63 / 64 : ℂ) ≠ 0 ∧
      (∑ j ∈ Finset.Icc (-(2 : ℤ) - 1) 2,
          (-1 : ℂ) ^ (j + 1) * (legendreSym 3 (j + 2) : ℂ) * q ^ (j * (j - 1) / 2) *
            QAnalogue.zBinom q (2 * (2 : ℤ) + 1) ((2 : ℤ) - j)) = 399 / 128 ∧
      (399 / 128 : ℂ) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 2) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 9) *
        TauCeti.qPochhammerInf (-q ^ 7) (q ^ 9) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 18) *
        TauCeti.qPochhammerInf (q ^ 13) (q ^ 18) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 9) *
        TauCeti.qPochhammerInf (-q ^ 5) (q ^ 9) * TauCeti.qPochhammerInf q (q ^ 18) *
        TauCeti.qPochhammerInf (q ^ 17) (q ^ 18) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 9) *
        TauCeti.qPochhammerInf (-q ^ 10) (q ^ 9) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 18) *
        TauCeti.qPochhammerInf (q ^ 11) (q ^ 18) ≠ 0 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq_ne : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_norm_lt_one hq
  have hq_ratio : TauCeti.qPochhammer (q ^ 3) (q ^ 3) 1 / TauCeti.qPochhammer q q 1 = 7 / 4 := by
    rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]
    norm_num [q]
  have hy := poly_identity_y hq_ne 2
  have hz := poly_identity_z hq_ne 2
  have hxy := poly_identity_xy hq_ne 2
  rw [ite_eq_left (by decide), show 2 - 1 = 1 from rfl, hq_ratio] at hy hz hxy
  simp only [Nat.cast_ofNat] at hy hz hxy
  have hq9 : ‖q ^ 9‖ < 1 := by norm_num [q]
  have hq18 : ‖q ^ 18‖ < 1 := by norm_num [q]
  refine ⟨hq, hq_ne, h1q, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q]), ?_, ?_, ?_⟩
  · rw [hy]; norm_num [q]
  · rw [hz]; norm_num [q]
  · rw [hxy]; norm_num [q]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;>
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by assumption) (by norm_num [q])
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;>
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by assumption) (by norm_num [q])
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;>
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by assumption) (by norm_num [q])

end Papers.arxiv_2302_06017
