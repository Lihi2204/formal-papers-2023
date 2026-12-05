module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "On an exponential power sum", arXiv:2303.10853,
   https://arxiv.org/abs/2303.10853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2303_10853.BinomialChains

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Exponential Power Sums and Main Recurrence

This module formalizes the exponential power sum identity of Section 2 of *On an exponential power
sum* (`arXiv:2303.10853`):

1. **Exponential power sums**: `expPowerSum p k m`
   ($f(p) = \sum_{s=1}^{k-1} s^p e^{-2\pi i m s / k}$) and `posExpPowerSum p k m`
   ($g(p) = \sum_{s=1}^{k-1} s^p e^{2\pi i m s / k}$).
2. **Binomial-shift recurrence**: `expPowerSum_eq_rec`, relating `expPowerSum p k m` to
   `(-1) ^ p * posExpPowerSum p k m` and lower-degree `expPowerSum a k m` (`a < p`), along with
   its recursive binomial-chain expansion `expPowerSum_chain_expansion`.
3. **Main proposition (`expPowerSum_eq_main`)**: For positive integers `k, p` with `¬ (k : ℤ) ∣ m`,
   `expPowerSum p k m` equals
   `-k ^ p + ∑ a ∈ range p, (-1) ^ (p - a) * (p.choose a) * k ^ a * posExpPowerSum (p - a) k m`.
4. **Divisibility specialization (`natPowerSum_sub_eq_sum`)**: When `(k : ℤ) ∣ m`,
   `∑ s ∈ Ico 1 k, s ^ p` equals `k ^ p * (k - 1)` plus
   `∑ a ∈ range p, (-1) ^ (p - a) * (p.choose a) * k ^ a *`
   `∑ s ∈ Ico 1 k, s ^ (p - a)`.

## Main declarations

- `Papers.arxiv_2303_10853.expPowerSum`, `Papers.arxiv_2303_10853.posExpPowerSum`,
  `Papers.arxiv_2303_10853.expPowerSum_def`, `Papers.arxiv_2303_10853.posExpPowerSum_def`.
- `Papers.arxiv_2303_10853.expPowerSum_eq_rec`.
- `Papers.arxiv_2303_10853.chainCoeff`, `Papers.arxiv_2303_10853.chainCoeff_def`,
  `Papers.arxiv_2303_10853.expPowerSum_chain_expansion`,
  `Papers.arxiv_2303_10853.expPowerSum_eq_sum_posExpPowerSum`.
- `Papers.arxiv_2303_10853.posExpPowerSum_zero_of_not_dvd`,
  `Papers.arxiv_2303_10853.posExpPowerSum_zero_of_dvd`.
- `Papers.arxiv_2303_10853.expPowerSum_eq_main`,
  `Papers.arxiv_2303_10853.expPowerSum_two_three_one_eq_main`.
- `Papers.arxiv_2303_10853.expPowerSum_eq_natPowerSum_of_dvd`,
  `Papers.arxiv_2303_10853.posExpPowerSum_eq_natPowerSum_of_dvd`,
  `Papers.arxiv_2303_10853.natPowerSum_sub_eq_sum`.

## Source correspondence

Source file: `main.tex` (Section 2):

- Proposition 2.1 (lines 119–123): `expPowerSum_eq_main`,
  `expPowerSum_two_three_one_eq_main`.
- Eq. (3) (lines 150–160): `expPowerSum_eq_rec`.
- Lines 161–176: `chainCoeff`, `expPowerSum_chain_expansion`.
- Lines 206–213: `posExpPowerSum_zero_of_not_dvd`, `expPowerSum_eq_main`.
- Eq. (6) (lines 215–218): `posExpPowerSum_zero_of_dvd`,
  `natPowerSum_sub_eq_sum`.
-/

public section

open scoped Finset Nat Real

namespace Papers.arxiv_2303_10853

/-- Exponential power sum with negative exponent:
`f(p) = ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k)`. -/
noncomputable def expPowerSum (p k : ℕ) (m : ℤ) : ℂ :=
  ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k)

/-- Definitional unfolding of `expPowerSum`. -/
theorem expPowerSum_def (p k : ℕ) (m : ℤ) :
    expPowerSum p k m =
      ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k) := by
  rfl

/-- Exponential power sum with positive exponent:
`g(p) = ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (2 * π * Complex.I * m * s / k)`. -/
noncomputable def posExpPowerSum (p k : ℕ) (m : ℤ) : ℂ :=
  ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (2 * π * Complex.I * m * s / k)

/-- Definitional unfolding of `posExpPowerSum`. -/
theorem posExpPowerSum_def (p k : ℕ) (m : ℤ) :
    posExpPowerSum p k m =
      ∑ s ∈ Finset.Ico 1 k, (s : ℂ) ^ p * Complex.exp (2 * π * Complex.I * m * s / k) := by
  rfl

private theorem posExpPowerSum_shift_eq (p k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    posExpPowerSum p k m =
      ∑ s ∈ Finset.Ico 1 k, ((k : ℂ) - s) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k) := by
  rw [posExpPowerSum]
  refine Finset.sum_bij (fun s _ ↦ k - s)
    (fun s hs ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega))
    (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
    (fun s hs ↦ ⟨k - s, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by
      rw [Finset.mem_Ico] at hs; omega⟩)
    (fun s hs ↦ ?_)
  have hle : s ≤ k := (Finset.mem_Ico.mp hs).2.le
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((k - s : ℕ) : ℂ) = (k : ℂ) - s := Nat.cast_sub hle
  have hsub2 : (k : ℂ) - ((k - s : ℕ) : ℂ) = s := by
    rw [hcast]
    ring
  have hexp : -2 * π * Complex.I * m * ((k - s : ℕ) : ℂ) / k =
      (((-m : ℤ) : ℂ) * (2 * π * Complex.I)) + (2 * π * Complex.I * m * s / k) := by
    rw [hcast]
    push_cast
    field_simp [hk0]
    ring
  rw [hsub2, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Binomial-shift recurrence relating `expPowerSum p k m` to `posExpPowerSum p k m` and lower
powers `expPowerSum a k m` (`a < p`). -/
theorem expPowerSum_eq_rec (p k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    expPowerSum p k m =
      (-1 : ℂ) ^ p * posExpPowerSum p k m +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m := by
  have hshift := posExpPowerSum_shift_eq p k hk m
  have hbinom :
      posExpPowerSum p k m =
        (-1 : ℂ) ^ p * expPowerSum p k m +
          ∑ a ∈ Finset.range p, (-1 : ℂ) ^ a * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
            expPowerSum a k m := by
    rw [hshift]
    have hsplit : ∀ s ∈ Finset.Ico 1 k,
        ((k : ℂ) - s) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k) =
          (-1 : ℂ) ^ p * ((s : ℂ) ^ p * Complex.exp (-2 * π * Complex.I * m * s / k)) +
            ∑ a ∈ Finset.range p, (-1 : ℂ) ^ a * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
              ((s : ℂ) ^ a * Complex.exp (-2 * π * Complex.I * m * s / k)) := by
      intro s _
      have hsub : ((k : ℂ) - s) ^ p = (-(s : ℂ) + k) ^ p := by ring_nf
      rw [hsub, add_pow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hneg : (-(s : ℂ)) ^ p = (-1 : ℂ) ^ p * (s : ℂ) ^ p := by
        rw [← neg_one_mul (s : ℂ), mul_pow]
      rw [hneg, add_mul, Finset.sum_mul, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hnega : (-(s : ℂ)) ^ a = (-1 : ℂ) ^ a * (s : ℂ) ^ a := by
          rw [← neg_one_mul (s : ℂ), mul_pow]
        rw [hnega]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
    rfl
  have hmul : (-1 : ℂ) ^ p * posExpPowerSum p k m =
      expPowerSum p k m +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m := by
    rw [hbinom, mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 from by norm_num, one_pow, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_add]
    ring
  have hnegsum :
      - ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m =
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_succ]
    ring
  calc
    expPowerSum p k m = (-1 : ℂ) ^ p * posExpPowerSum p k m -
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m := by rw [hmul]; ring
    _ = (-1 : ℂ) ^ p * posExpPowerSum p k m +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          expPowerSum a k m := by rw [sub_eq_add_neg, hnegsum]

/-- Alternating binomial-chain coefficient summing `(-1) ^ (p + r + 1) * binomialChainProd p q r`
over all strictly decreasing `r`-tuples in `{q + 1, ..., p - 1}`. -/
def chainCoeff (p q : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (p - q), (-1 : ℤ) ^ (p + r + 1) *
    ∑ f : strictDecTupleIn q p r, (binomialChainProd p q r f.1 : ℤ)

/-- Definitional unfolding of `chainCoeff`. -/
theorem chainCoeff_def (p q : ℕ) :
    chainCoeff p q =
      ∑ r ∈ Finset.range (p - q), (-1 : ℤ) ^ (p + r + 1) *
        ∑ f : strictDecTupleIn q p r, (binomialChainProd p q r f.1 : ℤ) := by
  rfl

private theorem chainCoeff_eq (p q : ℕ) (hq : q < p) :
    chainCoeff p q = (-1 : ℤ) ^ q * (p.choose q : ℤ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [chainCoeff, Nat.sub_zero]
    have hp1 : 1 ≤ p := hq
    have h0 := sum_alternating_binomialChainProd_zero hp1
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine congrArg ((-1 : ℤ) ^ (p + r + 1) * ·) ?_
    exact Fintype.sum_equiv (strictDecTupleInZeroEquiv p r)
      (fun g : strictDecTupleIn 0 p r ↦ (binomialChainProd p 0 r g.1 : ℤ))
      (fun f : strictDecTuple r p ↦ (binomialChainProd p 0 r f.1 : ℤ))
      fun g ↦ by rw [strictDecTupleInZeroEquiv_apply_coe]
  · let a := p - q
    have ha : 1 ≤ a := by omega
    have hap : a ≤ p := Nat.sub_le p q
    have hpa : p - a = q := by omega
    have hch : p.choose a = p.choose q := Nat.choose_symm_of_eq_add (by omega)
    have hsum := sum_alternating_binomialChainProd ha hap
    rw [hpa, hch] at hsum
    exact hsum

/-- Inductive binomial-chain expansion of `expPowerSum p k m` in terms of `posExpPowerSum q k m`
for `q ≤ p` with integer coefficients `chainCoeff p q`. -/
theorem expPowerSum_chain_expansion :
    ∀ (p k : ℕ), 1 ≤ k → ∀ (m : ℤ),
      expPowerSum p k m =
        (-1 : ℂ) ^ p * posExpPowerSum p k m +
          ∑ q ∈ Finset.range p,
            (chainCoeff p q : ℂ) * (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro k hk m
    rw [expPowerSum_eq_rec p k hk m]
    congr 1
    have hsub :
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
            expPowerSum a k m =
          ∑ a ∈ Finset.range p,
            ((-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (-1 : ℂ) ^ a *
                (k : ℂ) ^ (p - a) * posExpPowerSum a k m +
              ∑ q ∈ Finset.range a,
                ((-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (chainCoeff a q : ℂ)) *
                  (k : ℂ) ^ (p - q) * posExpPowerSum q k m) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hap : a < p := Finset.mem_range.mp ha
      rw [ih a hap k hk m, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqa : q < a := Finset.mem_range.mp hq
        have hpow : (k : ℂ) ^ (p - a) * (k : ℂ) ^ (a - q) = (k : ℂ) ^ (p - q) := by
          rw [← pow_add, show p - a + (a - q) = p - q by omega]
        calc
          (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
              ((chainCoeff a q : ℂ) * (k : ℂ) ^ (a - q) * posExpPowerSum q k m)
            = ((-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (chainCoeff a q : ℂ)) *
                ((k : ℂ) ^ (p - a) * (k : ℂ) ^ (a - q)) * posExpPowerSum q k m := by ring
          _ = ((-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (chainCoeff a q : ℂ)) *
                (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by rw [hpow]
    rw [hsub, Finset.sum_add_distrib]
    let doubleTerm : ℕ → ℕ → ℂ := fun a q ↦
      ((-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) * (chainCoeff a q : ℂ)) *
        (k : ℂ) ^ (p - q) * posExpPowerSum q k m
    have hswap :
        ∑ a ∈ Finset.range p, ∑ q ∈ Finset.range a, doubleTerm a q =
          ∑ q ∈ Finset.range p, ∑ a ∈ Finset.Ioo q p, doubleTerm a q := by
      have hL :
          ∑ a ∈ Finset.range p, ∑ q ∈ Finset.range a, doubleTerm a q =
            ∑ aq ∈ (Finset.range p).sigma Finset.range, doubleTerm aq.1 aq.2 := by
        simpa using (Finset.sum_sigma (Finset.range p) Finset.range
          (fun aq : Σ _ : ℕ, ℕ ↦ doubleTerm aq.1 aq.2)).symm
      have hR :
          ∑ q ∈ Finset.range p, ∑ a ∈ Finset.Ioo q p, doubleTerm a q =
            ∑ qa ∈ (Finset.range p).sigma (fun q ↦ Finset.Ioo q p), doubleTerm qa.2 qa.1 := by
        simpa using (Finset.sum_sigma (Finset.range p) (fun q ↦ Finset.Ioo q p)
          (fun qa : Σ _ : ℕ, ℕ ↦ doubleTerm qa.2 qa.1)).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun aq _ ↦ (⟨aq.2, aq.1⟩ : Σ _ : ℕ, ℕ))
        (fun aq haq ↦ by
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at haq
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_trans haq.2 haq.1),
            Finset.mem_Ioo.mpr ⟨haq.2, haq.1⟩⟩)
        (fun aq₁ _ aq₂ _ h ↦ by
          cases aq₁
          cases aq₂
          cases h
          rfl)
        (fun qa hqa ↦ by
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hqa
          exact ⟨⟨qa.2, qa.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hqa.2.2,
            Finset.mem_range.mpr hqa.2.1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqp : q < p := Finset.mem_range.mp hq
    have hsplit : chainCoeff p q =
        (-1 : ℤ) ^ (p + 1) * (p.choose q : ℤ) +
          ∑ a ∈ Finset.Ioo q p, (-1 : ℤ) ^ (p + a + 1) * (p.choose a : ℤ) * chainCoeff a q :=
      sum_alternating_binomialChainProd_split hqp
    have hsign_head : (-1 : ℂ) ^ (p + q + 1) * (-1 : ℂ) ^ q = (-1 : ℂ) ^ (p + 1) := by
      rw [← pow_add, show p + q + 1 + q = p + 1 + 2 * q by omega, pow_add, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 from by norm_num, one_pow, mul_one]
    have hhead :
        (-1 : ℂ) ^ (p + q + 1) * (p.choose q : ℂ) * (-1 : ℂ) ^ q *
            (k : ℂ) ^ (p - q) * posExpPowerSum q k m =
          ((-1 : ℂ) ^ (p + 1) * (p.choose q : ℂ)) * (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by
      calc
        (-1 : ℂ) ^ (p + q + 1) * (p.choose q : ℂ) * (-1 : ℂ) ^ q *
            (k : ℂ) ^ (p - q) * posExpPowerSum q k m
          = ((-1 : ℂ) ^ (p + q + 1) * (-1 : ℂ) ^ q * (p.choose q : ℂ)) *
              (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by ring
        _ = ((-1 : ℂ) ^ (p + 1) * (p.choose q : ℂ)) *
              (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by rw [hsign_head]
    have htail :
        ∑ a ∈ Finset.Ioo q p, doubleTerm a q =
          (∑ a ∈ Finset.Ioo q p, (-1 : ℂ) ^ (p + a + 1) * (p.choose a : ℂ) *
              (chainCoeff a q : ℂ)) *
            (k : ℂ) ^ (p - q) * posExpPowerSum q k m := by
      simp only [doubleTerm, Finset.sum_mul]
    rw [hhead, htail, ← add_mul, ← add_mul]
    congr 2
    have hsplitC := congrArg (Int.cast (R := ℂ)) hsplit
    push_cast at hsplitC
    exact hsplitC.symm

/-- Direct closed form of `expPowerSum p k m` in terms of `posExpPowerSum q k m` (`q ≤ p`) for any
`k ≥ 1`, `p : ℕ`, and `m : ℤ`: `expPowerSum p k m` equals
`(-1) ^ p * posExpPowerSum p k m` plus
`∑ a ∈ Finset.range p, (-1) ^ a * (p.choose a) * k ^ (p - a) * posExpPowerSum a k m`. -/
theorem expPowerSum_eq_sum_posExpPowerSum (p k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    expPowerSum p k m =
      (-1 : ℂ) ^ p * posExpPowerSum p k m +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ a * (p.choose a : ℂ) * (k : ℂ) ^ (p - a) *
          posExpPowerSum a k m := by
  rw [expPowerSum_chain_expansion p k hk m]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : q < p := Finset.mem_range.mp hq
  rw [chainCoeff_eq p q hqp]
  push_cast
  rfl

/-- Evaluation of the degree-`0` positive exponential power sum `posExpPowerSum 0 k m`:
when `¬ (k : ℤ) ∣ m` (and `1 ≤ k`), the geometric sum over `s ∈ Finset.Ico 1 k` equals `-1`. -/
theorem posExpPowerSum_zero_of_not_dvd {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hnd : ¬ (k : ℤ) ∣ m) :
    posExpPowerSum 0 k m = -1 := by
  rw [posExpPowerSum]
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * m / k)
  have hterm : ∀ s ∈ Finset.Ico 1 k,
      (s : ℂ) ^ 0 * Complex.exp (2 * π * Complex.I * m * s / k) = ζ ^ s := by
    intro s _
    rw [pow_zero, one_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζk : ζ ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (2 * π * Complex.I * m / k) = (m : ℂ) * (2 * π * Complex.I) := by
      field_simp [hk0]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hζ1 : ζ ≠ 1 := by
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨n, hn⟩
    have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm_eq : (m : ℂ) / k = n := by
      apply mul_right_cancel₀ h2piI
      calc
        ((m : ℂ) / k) * (2 * π * Complex.I) = 2 * π * Complex.I * m / k := by ring
        _ = n * (2 * π * Complex.I) := hn
    have hmk : (m : ℂ) = (n : ℂ) * k := (div_eq_iff hk0).mp hm_eq
    have hmkZ : m = n * k := by
      have hmk' : ((m : ℤ) : ℂ) = ((n * (k : ℤ) : ℤ) : ℂ) := by push_cast; exact hmk
      exact Int.cast_injective hmk'
    exact hnd ⟨n, by linarith⟩
  have hgeom : (∑ s ∈ Finset.range k, ζ ^ s) = 0 := by
    have hmul := geom_sum_mul ζ k
    rw [hζk, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, pow_zero] at hgeom
  exact eq_neg_of_add_eq_zero_right hgeom

/-- Evaluation of `posExpPowerSum 0 k m` when `(k : ℤ) ∣ m`: every exponential term equals `1`,
so the sum equals `(k - 1 : ℕ)`. -/
theorem posExpPowerSum_zero_of_dvd {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hdvd : (k : ℤ) ∣ m) :
    posExpPowerSum 0 k m = ((k - 1 : ℕ) : ℂ) := by
  rw [posExpPowerSum]
  rcases hdvd with ⟨q, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ s ∈ Finset.Ico 1 k,
      (s : ℂ) ^ 0 * Complex.exp (2 * π * Complex.I * ((k : ℤ) * q : ℤ) * s / k) = 1 := by
    intro s _
    have hexp : 2 * π * Complex.I * ((k : ℤ) * q : ℤ) * s / k =
        (((q * (s : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I)) := by
      push_cast
      have : (2 * π * Complex.I * ((k : ℂ) * (q : ℂ)) * (s : ℂ)) / (k : ℂ) =
          (q : ℂ) * (s : ℂ) * (2 * π * Complex.I) := by
        field_simp [hk0]
      exact this
    rw [pow_zero, one_mul, hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

private theorem expPowerSum_split_zero_term {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (m : ℤ) :
    expPowerSum p k m =
      (k : ℂ) ^ p * posExpPowerSum 0 k m +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p - a) * (p.choose a : ℂ) * (k : ℂ) ^ a *
          posExpPowerSum (p - a) k m := by
  rw [expPowerSum_eq_sum_posExpPowerSum p k hk m, Finset.sum_range_eq_add_Ico _ hp,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
  have hflip :
      ∑ q ∈ Finset.Ico 1 p, (-1 : ℂ) ^ q * (p.choose q : ℂ) * (k : ℂ) ^ (p - q) *
          posExpPowerSum q k m =
        ∑ a ∈ Finset.Ico 1 p, (-1 : ℂ) ^ (p - a) * (p.choose a : ℂ) * (k : ℂ) ^ a *
          posExpPowerSum (p - a) k m := by
    refine Finset.sum_bij (fun q _ ↦ p - q)
      (fun q hq ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hq; omega))
      (fun q₁ hq₁ q₂ hq₂ h ↦ by rw [Finset.mem_Ico] at hq₁ hq₂; omega)
      (fun a ha ↦ ⟨p - a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega), by
        rw [Finset.mem_Ico] at ha; omega⟩)
      (fun q hq ↦ ?_)
    have hqp : q ≤ p := (Finset.mem_Ico.mp hq).2.le
    rw [Nat.sub_sub_self hqp, Nat.choose_symm hqp]
  rw [hflip, Finset.sum_range_eq_add_Ico _ hp, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_zero, mul_one]
  ring

/-- Main exponential power sum identity: for positive integers `k, p` (`1 ≤ k`, `1 ≤ p`) and
`m : ℤ` with `¬ (k : ℤ) ∣ m`, `expPowerSum p k m` equals
`-k ^ p + ∑ a ∈ Finset.range p, (-1) ^ (p - a) * (p.choose a) * k ^ a * posExpPowerSum (p - a) k m`.
-/
theorem expPowerSum_eq_main {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) {m : ℤ}
    (hnd : ¬ (k : ℤ) ∣ m) :
    expPowerSum p k m =
      -(k : ℂ) ^ p +
        ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p - a) * (p.choose a : ℂ) * (k : ℂ) ^ a *
          posExpPowerSum (p - a) k m := by
  rw [expPowerSum_split_zero_term hp hk m, posExpPowerSum_zero_of_not_dvd hk hnd, mul_neg_one]

/-- Concrete non-degenerate specialization of `expPowerSum_eq_main` at `(p, k, m) = (2, 3, 1)`
(where `1 ≤ 2`, `1 ≤ 3`, and `¬ (3 : ℤ) ∣ 1` hold jointly):
`expPowerSum 2 3 1 = -9 + posExpPowerSum 2 3 1 - 6 * posExpPowerSum 1 3 1`. -/
theorem expPowerSum_two_three_one_eq_main :
    expPowerSum 2 3 1 = -9 + posExpPowerSum 2 3 1 - 6 * posExpPowerSum 1 3 1 := by
  have h := expPowerSum_eq_main (p := 2) (k := 3) (m := 1) (by decide) (by decide) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  linear_combination h

/-- When `(k : ℤ) ∣ m`, `expPowerSum p k m` reduces to the integer power sum
`∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p`. -/
theorem expPowerSum_eq_natPowerSum_of_dvd (p k : ℕ) (hk : 1 ≤ k) {m : ℤ} (hdvd : (k : ℤ) ∣ m) :
    expPowerSum p k m = ((∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p : ℤ) : ℂ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expPowerSum]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hexp : -2 * π * Complex.I * ((k : ℂ) * (q : ℂ)) * (s : ℂ) / (k : ℂ) =
      (((-(q * (s : ℤ)) : ℤ) : ℂ) * (2 * π * Complex.I)) := by
    push_cast
    field_simp [hk0]
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Positive exponential power sum specialization when `(k : ℤ) ∣ m`. -/
theorem posExpPowerSum_eq_natPowerSum_of_dvd (p k : ℕ) (hk : 1 ≤ k) {m : ℤ} (hdvd : (k : ℤ) ∣ m) :
    posExpPowerSum p k m = ((∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p : ℤ) : ℂ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [posExpPowerSum]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hexp : 2 * π * Complex.I * ((k : ℂ) * (q : ℂ)) * (s : ℂ) / (k : ℂ) =
      (((q * (s : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I)) := by
    push_cast
    field_simp [hk0]
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Divisibility specialization of the exponential power sum identity: for `1 ≤ p` and `1 ≤ k`,
`∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p` equals `k ^ p * (k - 1)` plus
`∑ a ∈ Finset.range p, (-1) ^ (p - a) * (p.choose a) * k ^ a *`
`∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ (p - a)`. -/
theorem natPowerSum_sub_eq_sum {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p =
      (k : ℤ) ^ p * ((k - 1 : ℕ) : ℤ) +
        ∑ a ∈ Finset.range p, (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) * (k : ℤ) ^ a *
          ∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ (p - a) := by
  have hdvd : (k : ℤ) ∣ (0 : ℤ) := dvd_zero (k : ℤ)
  have h := expPowerSum_split_zero_term hp hk (0 : ℤ)
  rw [expPowerSum_eq_natPowerSum_of_dvd p k hk hdvd, posExpPowerSum_zero_of_dvd hk hdvd] at h
  have hsum :
      ∑ a ∈ Finset.range p, (-1 : ℂ) ^ (p - a) * (p.choose a : ℂ) * (k : ℂ) ^ a *
          posExpPowerSum (p - a) k 0 =
        ((∑ a ∈ Finset.range p, (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) * (k : ℤ) ^ a *
            ∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ (p - a) : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [posExpPowerSum_eq_natPowerSum_of_dvd (p - a) k hk hdvd]
    push_cast
    rfl
  rw [hsum] at h
  have hcast :
      ((∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ p : ℤ) : ℂ) =
        (((k : ℤ) ^ p * ((k - 1 : ℕ) : ℤ) +
          ∑ a ∈ Finset.range p, (-1 : ℤ) ^ (p - a) * (p.choose a : ℤ) * (k : ℤ) ^ a *
            ∑ s ∈ Finset.Ico 1 k, (s : ℤ) ^ (p - a) : ℤ) : ℂ) := by
    push_cast at h ⊢
    exact h
  exact Int.cast_injective hcast

end Papers.arxiv_2303_10853
