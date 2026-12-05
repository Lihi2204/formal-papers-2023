module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Alternative combinatorial sum
   for the probability mass function of the Poisson distribution of order $k$",
   arXiv:2310.08615, https://arxiv.org/abs/2310.08615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonOrderK
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Alternative Combinatorial Sum for the PMF of the Poisson Distribution of Order $k$

Formalizes S. R. Mane, *"Alternative combinatorial sum for the probability mass function of the
Poisson distribution of order $k$"* (`arXiv:2310.08615`), under standard Lean axioms, building on
Adelson compound Poisson laws, Kwon–Philippou polynomials (`ProbabilityTheory.poissonOrderKPoly`),
and the Poisson distribution of order $k$ (`ProbabilityTheory.poissonOrderKMeasure`).

## Main declarations

- **Adelson PGF & Kwon–Philippou PMF**: `adelsonPgf`, `adelsonPgf_eq`, `poissonOrderKPgf`,
  `poissonOrderKPgf_eq`, `kwonPhilippouPmf`, `kwonPhilippouPmf_eq_sum`,
  `kwonPhilippouPmf_eq_sum_pos`, `kwonPhilippouPmf_zero`.
- **Basic polynomial properties (Facts 1–4)**: `kwonPhilippouPoly_zero`,
  `kwonPhilippouPoly_coeff_zero_of_pos`, `kwonPhilippouPoly_natDegree_and_leadingCoeff`,
  `kwonPhilippouPoly_lowest_power`, `kwonPhilippouPoly_X_pow_dvd`,
  `kwonPhilippouPoly_eval_pos_of_pos`.
- **Kostadinova–Minkova Theorem 1**: `kmPoly`, `kmSum`, `kmPoly_eval`,
  `kmPoly_eq_poissonOrderKPoly`, `poissonOrderKMeasure_real_singleton_eq_kmPoly`,
  `kwonPhilippouPmf_eq_kmSum`, `kwonPhilippouPmf_eq_km_le`, `kwonPhilippouPmf_eq_km_block`.
- **Mane's alternative combinatorial sum**: `manePoly`, `maneSum`, `manePoly_eval`,
  `mane_index_bounds`, `mane_block_quot_eq`, `mane_block_bounds`,
  `manePoly_eq_poissonOrderKPoly`, `manePoly_eq_kmPoly`, `kmSum_eq_maneSum`,
  `poissonOrderKMeasure_real_singleton_eq_manePoly`, `kwonPhilippouPmf_eq_maneSum`,
  `kwonPhilippouPmf_eq_mane_le`, `kwonPhilippouPmf_eq_mane_block`.
- **Cancellation-free lowest-power structure**: `manePoly_firstSum_term_degree_ge`,
  `manePoly_secondSum_term_degree_ge`, `manePoly_coeff_eq_zero_of_lt`, `manePoly_X_pow_dvd`,
  `manePoly_innerSum_eq_zero_of_lt`.
- **Order-two validation ($k = 2$, $n = 0, \dots, 8$)**: `poissonOrderKPoly_two_eq`,
  `manePoly_two_zero`–`manePoly_two_eight`.

## Source correspondence (`main.tex`)

- `eq:Adelson_pgf`, `eq:KP_pmf`, Facts 1–4: `adelsonPgf_eq`, `poissonOrderKPgf_eq`,
  `kwonPhilippouPmf_eq_sum`, `kwonPhilippouPoly_*`.
- `eq:KM_Thm1`: `kmPoly`, `kmSum`, `kmPoly_eq_poissonOrderKPoly`, `kwonPhilippouPmf_eq_km_le`,
  `kwonPhilippouPmf_eq_km_block`.
- `eq:KM_pmf_me` & lowest-power remarks: `manePoly`, `maneSum`, `manePoly_eq_poissonOrderKPoly`,
  `kwonPhilippouPmf_eq_mane_le`, `kwonPhilippouPmf_eq_mane_block`, `manePoly_coeff_eq_zero_of_lt`,
  `manePoly_innerSum_eq_zero_of_lt`.
- `eq:pmf_k2`, `eq:poly_k2`, $n = 1, \dots, 8$: `poissonOrderKPoly_two_eq`, `manePoly_two_*`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2310_08615

/-! ### Adelson PGF, Kwon–Philippou PMF, and Basic Polynomial Facts -/

/-- Probability generating function of an Adelson compound Poisson distribution on `ℕ`. -/
def adelsonPgf (a : ℕ →₀ ℝ≥0) (x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id (ProbabilityTheory.adelsonCompoundPoissonMeasure a) x

/-- Definitional unfolding of `adelsonPgf`. -/
theorem adelsonPgf_def (a : ℕ →₀ ℝ≥0) (x : ℝ) : adelsonPgf a x =
    TauCeti.Probability.pgf id (ProbabilityTheory.adelsonCompoundPoissonMeasure a) x := rfl

/-- Explicit exponential formula for the Adelson compound Poisson PGF. -/
theorem adelsonPgf_eq (a : ℕ →₀ ℝ≥0) (x : ℝ) :
    adelsonPgf a x = Real.exp (-∑ i ∈ a.support, (a i : ℝ)) *
      Real.exp (∑ i ∈ a.support, (a i : ℝ) * x ^ i) := by
  rw [adelsonPgf_def]; exact ProbabilityTheory.pgf_adelsonCompoundPoissonMeasure a x

/-- Probability generating function of the Poisson distribution of order `k` and rate `r`. -/
def poissonOrderKPgf (k : ℕ) (r : ℝ≥0) (x : ℝ) : ℝ :=
  adelsonPgf (ProbabilityTheory.poissonOrderKWeights k r) x

/-- Definitional unfolding of `poissonOrderKPgf`. -/
theorem poissonOrderKPgf_def (k : ℕ) (r : ℝ≥0) (x : ℝ) :
    poissonOrderKPgf k r x = adelsonPgf (ProbabilityTheory.poissonOrderKWeights k r) x := rfl

/-- Explicit exponential formula for the PGF of the Poisson distribution of order `k`. -/
theorem poissonOrderKPgf_eq (k : ℕ) (r : ℝ≥0) (x : ℝ) :
    poissonOrderKPgf k r x =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, x ^ j) := by
  rw [poissonOrderKPgf_def, adelsonPgf_def, ← ProbabilityTheory.poissonOrderKMeasure_def]
  exact ProbabilityTheory.pgf_poissonOrderKMeasure k r x

/-- Explicit PGF formula for the Poisson distribution of order `k` with `0 < lam`. -/
theorem poissonOrderKPgf_eq_real (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    poissonOrderKPgf k lam.toNNReal x =
      Real.exp (-(k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, x ^ j) := by
  rw [poissonOrderKPgf_eq, Real.coe_toNNReal lam hlam.le]

/-- PMF of the Poisson distribution of order `k` with rate `r : ℝ≥0` at `n : ℕ`. -/
def kwonPhilippouPmf (k : ℕ) (r : ℝ≥0) (n : ℕ) : ℝ :=
  (ProbabilityTheory.poissonOrderKMeasure k r).real {n}

/-- Definitional unfolding of `kwonPhilippouPmf`. -/
theorem kwonPhilippouPmf_def (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf k r n = (ProbabilityTheory.poissonOrderKMeasure k r).real {n} := rfl

/-- Polynomial form of the Kwon–Philippou probability mass function. -/
theorem kwonPhilippouPmf_eq_eval (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf k r n =
      Real.exp (-(k : ℝ) * (r : ℝ)) * (ProbabilityTheory.poissonOrderKPoly k n).eval (r : ℝ) := by
  rw [kwonPhilippouPmf_def]; exact ProbabilityTheory.poissonOrderKMeasure_real_singleton k r n

/-- Probability mass at `0` for the Poisson distribution of order `k` and rate `r`. -/
theorem kwonPhilippouPmf_zero (k : ℕ) (r : ℝ≥0) :
    kwonPhilippouPmf k r 0 = Real.exp (-(k : ℝ) * (r : ℝ)) := by
  rw [kwonPhilippouPmf_def]; exact ProbabilityTheory.poissonOrderKMeasure_real_singleton_zero k r

/-- Multinomial sum representation of `kwonPhilippouPmf` for `r : ℝ≥0`. -/
theorem kwonPhilippouPmf_eq_sum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf k r n = Real.exp (-(k : ℝ) * (r : ℝ)) *
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n),
        (r : ℝ) ^ (∑ j : Fin k, m j) / ∏ j : Fin k, ((m j).factorial : ℝ) := by
  rw [kwonPhilippouPmf_eq_eval, ProbabilityTheory.poissonOrderKPoly_def, Polynomial.eval_finsetSum]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_div, inv_mul_eq_div]

/-- Multinomial sum representation of `kwonPhilippouPmf` for positive real rate `lam`. -/
theorem kwonPhilippouPmf_eq_sum_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    kwonPhilippouPmf k lam.toNNReal n = Real.exp (-(k : ℝ) * lam) *
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n),
        lam ^ (∑ j : Fin k, m j) / ∏ j : Fin k, ((m j).factorial : ℝ) := by
  rw [kwonPhilippouPmf_eq_sum, Real.coe_toNNReal lam hlam.le]

/-- At `n = 0`, the Kwon–Philippou polynomial equals `1` for every order `k`. -/
theorem kwonPhilippouPoly_zero (k : ℕ) : ProbabilityTheory.poissonOrderKPoly k 0 = 1 :=
  ProbabilityTheory.poissonOrderKPoly_zero k

/-- For every `n > 0`, the Kwon–Philippou polynomial has zero constant term. -/
theorem kwonPhilippouPoly_coeff_zero_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (ProbabilityTheory.poissonOrderKPoly k n).coeff 0 = 0 :=
  ProbabilityTheory.poissonOrderKPoly_coeff_zero_of_pos k hn

/-- For `k ≥ 1` and `n > 0`, the Kwon–Philippou polynomial has degree `n` and leading coefficient
`1 / n!`. -/
theorem kwonPhilippouPoly_natDegree_and_leadingCoeff {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (ProbabilityTheory.poissonOrderKPoly k n).natDegree = n ∧
      (ProbabilityTheory.poissonOrderKPoly k n).coeff n = 1 / (n.factorial : ℝ) :=
  ⟨ProbabilityTheory.poissonOrderKPoly_natDegree hk hn,
    ProbabilityTheory.poissonOrderKPoly_coeff_self k hk⟩

/-- For `k ≥ 1` and `r * k + 1 ≤ n ≤ (r + 1) * k`, the lowest nonzero power in the
Kwon–Philippou polynomial is `X ^ (r + 1)`. -/
theorem kwonPhilippouPoly_lowest_power {k n r : ℕ} (hk : 1 ≤ k)
    (hn_lo : r * k + 1 ≤ n) (hn_hi : n ≤ (r + 1) * k) :
    (∀ d < r + 1, (ProbabilityTheory.poissonOrderKPoly k n).coeff d = 0) ∧
      0 < (ProbabilityTheory.poissonOrderKPoly k n).coeff (r + 1) :=
  ⟨fun _ hd => ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_lt hn_lo hd,
    ProbabilityTheory.poissonOrderKPoly_coeff_succ_pos hk hn_lo hn_hi⟩

/-- For `r * k + 1 ≤ n`, `X ^ (r + 1)` divides the Kwon–Philippou polynomial. -/
theorem kwonPhilippouPoly_X_pow_dvd {k n r : ℕ} (hn_lo : r * k + 1 ≤ n) :
    Polynomial.X ^ (r + 1) ∣ ProbabilityTheory.poissonOrderKPoly k n := by
  rw [Polynomial.X_pow_dvd_iff]
  exact fun _ hd => ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_lt hn_lo hd

/-- For `k ≥ 1` and `lam > 0`, the Kwon–Philippou polynomial is strictly positive at `lam`. -/
theorem kwonPhilippouPoly_eval_pos_of_pos {k n : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    0 < (ProbabilityTheory.poissonOrderKPoly k n).eval lam := by
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_iff.mpr (ProbabilityTheory.poissonOrderKPoly_natDegree_le k n))]
  have hnonneg : ∀ d ∈ Finset.range (n + 1),
      0 ≤ (ProbabilityTheory.poissonOrderKPoly k n).coeff d * lam ^ d := by
    intro d _
    have hc : 0 ≤ (ProbabilityTheory.poissonOrderKPoly k n).coeff d := by
      rw [ProbabilityTheory.poissonOrderKPoly_coeff]
      exact Finset.sum_nonneg fun _ _ => by positivity
    exact mul_nonneg hc (pow_nonneg hlam.le d)
  have hpos : 0 < (ProbabilityTheory.poissonOrderKPoly k n).coeff n * lam ^ n := by
    rw [ProbabilityTheory.poissonOrderKPoly_coeff_self k hk]; positivity
  exact hpos.trans_le (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-! ### Generating Power-Series Alternating Identity -/

private lemma sum_Icc_X_pow_mul_one_sub (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j) * (1 - Polynomial.X) =
      Polynomial.X * (1 - Polynomial.X ^ k) := by
  have hsum : ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j =
      Polynomial.X * ∑ j ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1)
      (fun j hj => by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj => by
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩)
      (fun j hj => by rw [Finset.mem_Icc] at hj; rw [← pow_succ', Nat.sub_add_cancel hj.1])
  rw [hsum, mul_assoc, geom_sum_mul_neg]

private lemma generating_pow_eq_powerSeries (k d : ℕ) :
    (((∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j) ^ d : Polynomial ℤ) :
        PowerSeries ℤ) =
      PowerSeries.X ^ d * (1 - PowerSeries.X ^ k) ^ d * (PowerSeries.invOneSubPow ℤ d).val := by
  set P : Polynomial ℤ := ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j
  have hps : (P : PowerSeries ℤ) * (1 - PowerSeries.X) =
      PowerSeries.X * (1 - PowerSeries.X ^ k) := by
    have hcongr := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (sum_Icc_X_pow_mul_one_sub k)
    simpa only [map_mul, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X] using hcongr
  have hpow : (P : PowerSeries ℤ) ^ d * (1 - PowerSeries.X) ^ d =
      PowerSeries.X ^ d * (1 - PowerSeries.X ^ k) ^ d := by rw [← mul_pow, hps, mul_pow]
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ) ^ d *
      (PowerSeries.invOneSubPow ℤ d).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; exact (PowerSeries.invOneSubPow ℤ d).inv_val
  rw [Polynomial.coe_pow (R := ℤ) d, ← mul_one ((P : PowerSeries ℤ) ^ d)]
  nth_rw 1 [← hinv]
  rw [← mul_assoc, hpow]

private lemma one_sub_X_pow_pow_eq (k d : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        PowerSeries.C ((-1 : ℤ) ^ i * (d.choose i : ℤ)) * PowerSeries.X ^ (i * k) := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm k i,
    show (-1 : PowerSeries ℤ) ^ i = PowerSeries.C ((-1 : ℤ) ^ i) by simp,
    show (d.choose i : PowerSeries ℤ) = PowerSeries.C (d.choose i : ℤ) by simp,
    mul_right_comm, ← map_mul]

private lemma poissonOrderKPoly_coeff_eq_alternating_sum (k n d : ℕ) (hd : 1 ≤ d) :
    (ProbabilityTheory.poissonOrderKPoly k n).coeff d =
      ∑ i ∈ Finset.range (d + 1), if d + i * k ≤ n then
        (-1 : ℝ) ^ i * ((n - i * k - 1).choose (d - 1) : ℝ) /
          ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) else 0 := by
  have hgen := ProbabilityTheory.poissonOrderKPoly_coeff_eq_generating k n d
  set P : Polynomial ℤ := ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j
  have hcoeff_int : (P ^ d).coeff n = ∑ i ∈ Finset.range (d + 1), if d + i * k ≤ n then
      (-1 : ℤ) ^ i * (d.choose i : ℤ) * ((n - i * k - 1).choose (d - 1) : ℤ) else 0 := by
    rw [← Polynomial.coeff_coe, generating_pow_eq_powerSeries, mul_assoc,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [one_sub_X_pow_pow_eq, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hik hle hle
      · rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ d hd,
          PowerSeries.coeff_mk, show d - 1 + (n - d - i * k) = n - i * k - 1 by omega]
      · omega
      · omega
      · rw [mul_zero]
    · exact (Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)).symm
  have hcast : (((P ^ d).coeff n : ℤ) : ℝ) = ∑ i ∈ Finset.range (d + 1),
      if d + i * k ≤ n then (-1 : ℝ) ^ i * (d.choose i : ℝ) *
        ((n - i * k - 1).choose (d - 1) : ℝ) else 0 := by
    rw [hcoeff_int, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> push_cast <;> rfl
  have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [show (ProbabilityTheory.poissonOrderKPoly k n).coeff d =
      (((P ^ d).coeff n : ℤ) : ℝ) / (d.factorial : ℝ) by
        rw [← hgen, mul_div_cancel_left₀ _ hd_ne], hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  split_ifs with hle
  · have hfac : (d.choose i : ℝ) * (i.factorial : ℝ) * ((d - i).factorial : ℝ) =
        (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
    have hprod_ne : (i.factorial : ℝ) * ((d - i).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_comm, div_eq_div_iff hprod_ne hd_ne, ← hfac]; ring
  · exact zero_div _

private lemma poissonOrderKPoly_coeff_eq_head_sub_tail (k n d : ℕ) (hd : 1 ≤ d) :
    (ProbabilityTheory.poissonOrderKPoly k n).coeff d =
      (if d ≤ n then ((n - 1).choose (d - 1) : ℝ) / (d.factorial : ℝ) else 0) -
        ∑ i ∈ Finset.Icc 1 d, if d + i * k ≤ n then
          (-1 : ℝ) ^ (i - 1) * ((n - i * k - 1).choose (d - 1) : ℝ) /
            ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) else 0 := by
  rw [poissonOrderKPoly_coeff_eq_alternating_sum k n d hd]
  conv_lhs => rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
  have hhead : (if d + 0 * k ≤ n then (-1 : ℝ) ^ 0 * ((n - 0 * k - 1).choose (d - 1) : ℝ) /
        (((0 : ℕ).factorial : ℝ) * ((d - 0).factorial : ℝ)) else 0) =
      if d ≤ n then ((n - 1).choose (d - 1) : ℝ) / (d.factorial : ℝ) else 0 := by simp
  have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := by
    ext i; simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [hhead, hIco, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  by_cases hle : d + i * k ≤ n
  · have hsign : (-1 : ℝ) ^ i = -((-1 : ℝ) ^ (i - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
      ring
    simp only [ite_eq_left hle, hsign]; ring
  · simp [hle]

/-! ### Helper Evaluation & Coefficient Lemmas -/

private lemma eval_sum_C_div_factorial_mul_X_pow (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ s, Polynomial.C (a j / (j.factorial : ℝ)) * Polynomial.X ^ j).eval x =
      ∑ j ∈ s, a j * (x ^ j / (j.factorial : ℝ)) := by
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

private lemma coeff_sum_C_div_factorial_mul_X_pow (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ s, Polynomial.C (a j / (j.factorial : ℝ)) * Polynomial.X ^ j).coeff d =
      if d ∈ s then a d / (d.factorial : ℝ) else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]

private lemma coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow (i : ℕ) (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ) :
    (Polynomial.X ^ i *
        ∑ j ∈ s, Polynomial.C (a j / (j.factorial : ℝ)) * Polynomial.X ^ j).coeff d =
      if i ≤ d ∧ d - i ∈ s then a (d - i) / ((d - i).factorial : ℝ) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hid : i ≤ d
  · rw [coeff_sum_C_div_factorial_mul_X_pow]; by_cases hmem : d - i ∈ s <;> simp [hid, hmem]
  · simp [hid]

private lemma coeff_zero_sum_smul_X_pow_mul_sum (I : Finset ℕ) (hpos : ∀ i ∈ I, 1 ≤ i)
    (c : ℕ → ℝ) (s : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) :
    (∑ i ∈ I, c i • (Polynomial.X ^ i *
        ∑ j ∈ s i, Polynomial.C (a i j / (j.factorial : ℝ)) * Polynomial.X ^ j)).coeff 0 = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi1 : 1 ≤ i := hpos i hi
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow,
    ite_eq_right (by omega), mul_zero]

/-! ### Kostadinova–Minkova Theorem 1 -/

/-- Kostadinova–Minkova combinatorial polynomial of order `k` and index `n`, partitioned into
blocks of length `k + 1`. -/
def kmPoly (k n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1
  else if n ≤ k then
    ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j
  else
    (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 (n / (k + 1)), ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
        (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
            Polynomial.X ^ j)

/-- Definitional unfolding of `kmPoly`. -/
theorem kmPoly_def (k n : ℕ) :
    kmPoly k n = if n = 0 then 1
      else if n ≤ k then
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j
      else
        (∑ j ∈ Finset.Icc 1 n,
            Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
          ∑ i ∈ Finset.Icc 1 (n / (k + 1)), ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
            (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
              Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) /
                (j.factorial : ℝ)) * Polynomial.X ^ j) := rfl

/-- At `n = 0`, `kmPoly k 0 = 1`. -/
@[simp, grind =]
theorem kmPoly_zero (k : ℕ) : kmPoly k 0 = 1 := by rw [kmPoly_def, ite_eq_left rfl]

/-- For `1 ≤ n ≤ k`, `kmPoly k n` reduces to a single sum over `j ∈ {1, ..., n}`. -/
theorem kmPoly_of_le {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n ≤ k) :
    kmPoly k n = ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j := by
  rw [kmPoly_def, ite_eq_right (by omega), ite_eq_left hnk]

/-- For `k < n`, `kmPoly k n` expands into the two-sum Kostadinova–Minkova formula. -/
theorem kmPoly_of_gt {k n : ℕ} (hkn : k < n) :
    kmPoly k n = (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 (n / (k + 1)), ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
        (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
            Polynomial.X ^ j) := by
  rw [kmPoly_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma km_block_div {k n ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ k) (hn : n = ℓ * (k + 1) + m) :
    k < n ∧ n / (k + 1) = ℓ := by
  refine ⟨by nlinarith, ?_⟩
  rw [hn, mul_comm ℓ (k + 1), Nat.mul_add_div (Nat.succ_pos k),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le hm), add_zero]

/-- Block form of `kmPoly` when `n = ℓ * (k + 1) + m` with `1 ≤ ℓ` and `m ≤ k`. -/
theorem kmPoly_of_block {k n ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ k) (hn : n = ℓ * (k + 1) + m) :
    kmPoly k n = (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 ℓ, ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
        (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
            Polynomial.X ^ j) := by
  rcases km_block_div hℓ hm hn with ⟨hkn, hdiv⟩; rw [kmPoly_of_gt hkn, hdiv]

/-- Evaluated Kostadinova–Minkova combinatorial sum at `x : ℝ`. -/
def kmSum (k n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1
  else if n ≤ k then
    ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))
  else
    (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 (n / (k + 1)), (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))

/-- Definitional unfolding of `kmSum`. -/
theorem kmSum_def (k n : ℕ) (x : ℝ) : kmSum k n x = if n = 0 then 1
    else if n ≤ k then
      ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))
    else
      (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 (n / (k + 1)), (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
            ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) :=
  rfl

/-- At `n = 0`, `kmSum k 0 x = 1`. -/
@[simp, grind =]
theorem kmSum_zero (k : ℕ) (x : ℝ) : kmSum k 0 x = 1 := by rw [kmSum_def, ite_eq_left rfl]

/-- For `1 ≤ n ≤ k`, `kmSum k n x` reduces to a single sum over `j ∈ {1, ..., n}`. -/
theorem kmSum_of_le {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n ≤ k) (x : ℝ) : kmSum k n x =
    ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rw [kmSum_def, ite_eq_right (by omega), ite_eq_left hnk]

/-- For `k < n`, `kmSum k n x` expands into the two-sum Kostadinova–Minkova expression. -/
theorem kmSum_of_gt {k n : ℕ} (hkn : k < n) (x : ℝ) : kmSum k n x =
    (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 (n / (k + 1)), (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rw [kmSum_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Block form of `kmSum` when `n = ℓ * (k + 1) + m` with `1 ≤ ℓ` and `m ≤ k`. -/
theorem kmSum_of_block {k n ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ k) (hn : n = ℓ * (k + 1) + m)
    (x : ℝ) : kmSum k n x =
    (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 ℓ, (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
          ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rcases km_block_div hℓ hm hn with ⟨hkn, hdiv⟩; rw [kmSum_of_gt hkn, hdiv]

/-- Evaluation of `kmPoly k n` at `x : ℝ` equals `kmSum k n x`. -/
theorem kmPoly_eval (k n : ℕ) (x : ℝ) : (kmPoly k n).eval x = kmSum k n x := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hnk : n ≤ k
    · rw [kmPoly_of_le (Nat.pos_of_ne_zero hn0) hnk, kmSum_of_le (Nat.pos_of_ne_zero hn0) hnk,
        eval_sum_C_div_factorial_mul_X_pow]
    · have hkn : k < n := lt_of_not_ge hnk
      rw [kmPoly_of_gt hkn, kmSum_of_gt hkn, Polynomial.eval_sub,
        eval_sum_C_div_factorial_mul_X_pow, Polynomial.eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, eval_sum_C_div_factorial_mul_X_pow]; ring

/-- Kostadinova–Minkova polynomial identity: `kmPoly k n` equals the Kwon–Philippou polynomial
`poissonOrderKPoly k n` for every `k, n : ℕ`. -/
theorem kmPoly_eq_poissonOrderKPoly (k n : ℕ) :
    kmPoly k n = ProbabilityTheory.poissonOrderKPoly k n := by
  by_cases hn0 : n = 0
  · subst hn0; rw [kmPoly_zero, ProbabilityTheory.poissonOrderKPoly_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    ext d
    by_cases hd0 : d = 0
    · subst hd0
      rw [ProbabilityTheory.poissonOrderKPoly_coeff_zero_of_pos k hn_pos]
      by_cases hnk : n ≤ k
      · rw [kmPoly_of_le hn_pos hnk, coeff_sum_C_div_factorial_mul_X_pow]; simp
      · rw [kmPoly_of_gt (lt_of_not_ge hnk), Polynomial.coeff_sub,
          coeff_sum_C_div_factorial_mul_X_pow,
          coeff_zero_sum_smul_X_pow_mul_sum _ (fun i hi => (Finset.mem_Icc.mp hi).1)]; simp
    · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rw [poissonOrderKPoly_coeff_eq_head_sub_tail k n d hd_pos]
      by_cases hnk : n ≤ k
      · rw [kmPoly_of_le hn_pos hnk, coeff_sum_C_div_factorial_mul_X_pow]
        have htail0 : ∑ i ∈ Finset.Icc 1 d, (if d + i * k ≤ n then
            (-1 : ℝ) ^ (i - 1) * ((n - i * k - 1).choose (d - 1) : ℝ) /
              ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          rw [ite_eq_right (by nlinarith : ¬ d + i * k ≤ n)]
        simp [Finset.mem_Icc, hd_pos, htail0]
      · have hkn : k < n := lt_of_not_ge hnk
        rw [kmPoly_of_gt hkn, Polynomial.coeff_sub, coeff_sum_C_div_factorial_mul_X_pow,
          Polynomial.finsetSum_coeff]
        simp only [Finset.mem_Icc, hd_pos, true_and]
        congr 1
        set A : Finset ℕ := Finset.Icc 1 (n / (k + 1))
        set B : Finset ℕ := Finset.Icc 1 d
        set f : ℕ → ℝ := fun i => if d + i * k ≤ n then
          (-1 : ℝ) ^ (i - 1) * ((n - i * k - 1).choose (d - 1) : ℝ) /
            ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) else 0
        have hLHS1 :
            ∑ i ∈ A, (((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
              (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
                Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) /
                  (j.factorial : ℝ)) * Polynomial.X ^ j)).coeff d = ∑ i ∈ A ∩ B, f i := by
          have hsub :
              ∑ i ∈ A, (((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
                (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
                  Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) /
                    (j.factorial : ℝ)) * Polynomial.X ^ j)).coeff d =
              ∑ i ∈ A ∩ B, (((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
                (Polynomial.X ^ i * ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
                  Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) /
                    (j.factorial : ℝ)) * Polynomial.X ^ j)).coeff d := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun i hiA hiAB => ?_
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiA).1
            have hnot : ¬ i ≤ d := fun hd =>
              hiAB (Finset.mem_inter.mpr ⟨hiA, Finset.mem_Icc.mpr ⟨hi1, hd⟩⟩)
            rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
              coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow,
              ite_eq_right (fun h => hnot h.1), mul_zero]
          rw [hsub]
          refine Finset.sum_congr rfl fun i hi => ?_
          rcases Finset.mem_inter.mp hi with ⟨hiA, hiB⟩
          have hi_ub : i ≤ n / (k + 1) := (Finset.mem_Icc.mp hiA).2
          have hid : i ≤ d := (Finset.mem_Icc.mp hiB).2
          have hik_le : i * (k + 1) ≤ n :=
            (Nat.mul_le_mul_right (k + 1) hi_ub).trans (Nat.div_mul_le_self n (k + 1))
          have hmul : i * (k + 1) = i * k + i := by ring
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow]
          simp only [Finset.mem_Icc, f]
          by_cases hle : d + i * k ≤ n
          · rw [ite_eq_left ⟨hid, Nat.zero_le _, by omega⟩, ite_eq_left hle,
              show n - i * (k + 1) + i - 1 = n - i * k - 1 by omega,
              show d - i + i - 1 = d - 1 by omega]; ring
          · rw [ite_eq_right (by omega), ite_eq_right hle, mul_zero]
        have hRHS : ∑ i ∈ B, f i = ∑ i ∈ A ∩ B, f i := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right fun i hiB hiAB => ?_
          rcases Finset.mem_Icc.mp hiB with ⟨hi1, hid⟩
          have hgt : n / (k + 1) < i := by
            by_contra hle
            exact hiAB (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, hiB⟩)
          have hmul : n < i * (k + 1) := by
            simpa [Nat.succ_eq_add_one] using (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hgt
          have hmul2 : i * (k + 1) = i * k + i := by ring
          simp only [f, ite_eq_right (by omega : ¬ d + i * k ≤ n)]
        exact hLHS1.trans hRHS.symm

/-- Kostadinova–Minkova probability mass function in polynomial form. -/
theorem poissonOrderKMeasure_real_singleton_eq_kmPoly (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (ProbabilityTheory.poissonOrderKMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) * (kmPoly k n).eval (r : ℝ) := by
  rw [ProbabilityTheory.poissonOrderKMeasure_real_singleton, kmPoly_eq_poissonOrderKPoly k n]

/-- Kostadinova–Minkova probability mass function in evaluated sum form. -/
theorem kwonPhilippouPmf_eq_kmSum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf k r n = Real.exp (-(k : ℝ) * (r : ℝ)) * kmSum k n (r : ℝ) := by
  rw [kwonPhilippouPmf_def, poissonOrderKMeasure_real_singleton_eq_kmPoly k, kmPoly_eval]

/-- Kostadinova–Minkova PMF in the initial range `1 ≤ n ≤ k` for positive real rate `lam`. -/
theorem kwonPhilippouPmf_eq_km_le {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n ≤ k)
    {lam : ℝ} (hlam : 0 < lam) :
    kwonPhilippouPmf k lam.toNNReal n = Real.exp (-(k : ℝ) * lam) *
      ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) := by
  rw [kwonPhilippouPmf_eq_kmSum k, kmSum_of_le hn0 hnk, Real.coe_toNNReal lam hlam.le]

/-- Block form of the Kostadinova–Minkova PMF for `n = ℓ * (k + 1) + m` with `1 ≤ ℓ`, `m ≤ k`,
and positive real rate `lam`. -/
theorem kwonPhilippouPmf_eq_km_block {k n ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ k)
    (hn : n = ℓ * (k + 1) + m) {lam : ℝ} (hlam : 0 < lam) :
    kwonPhilippouPmf k lam.toNNReal n =
      Real.exp (-(k : ℝ) * lam) *
        ((∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
          ∑ i ∈ Finset.Icc 1 ℓ, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
            ∑ j ∈ Finset.Icc 0 (n - i * (k + 1)),
              ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) *
                (lam ^ j / (j.factorial : ℝ))) := by
  rw [kwonPhilippouPmf_eq_kmSum k, kmSum_of_block hℓ hm hn, Real.coe_toNNReal lam hlam.le]

/-! ### Mane's Alternative Combinatorial Sum -/

/-- Mane's alternative combinatorial polynomial of order `k` and index `n`, partitioned into blocks
of length `k` via `r = (n - 1) / k`. -/
def manePoly (k n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1
  else if n ≤ k then
    ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j
  else
    let r := (n - 1) / k
    (∑ j ∈ Finset.Icc (r + 1) n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
        (Polynomial.X ^ i * ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
          Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
            Polynomial.X ^ j)

/-- Definitional unfolding of `manePoly`. -/
theorem manePoly_def (k n : ℕ) :
    manePoly k n = if n = 0 then 1
      else if n ≤ k then
        ∑ j ∈ Finset.Icc 1 n,
          Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j
      else
        let r := (n - 1) / k
        (∑ j ∈ Finset.Icc (r + 1) n,
            Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
          ∑ i ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
            (Polynomial.X ^ i * ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
              Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
                Polynomial.X ^ j) := rfl

/-- At `n = 0`, `manePoly k 0 = 1`. -/
@[simp, grind =]
theorem manePoly_zero (k : ℕ) : manePoly k 0 = 1 := by rw [manePoly_def, ite_eq_left rfl]

/-- For `1 ≤ n ≤ k`, `manePoly k n` reduces to the single sum over `j ∈ {1, ..., n}`. -/
theorem manePoly_of_le {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n ≤ k) : manePoly k n =
    ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j := by
  rw [manePoly_def, ite_eq_right (by omega), ite_eq_left hnk]

/-- For `k < n`, `manePoly k n` expands into Mane's two-sum block-`k` polynomial. -/
theorem manePoly_of_gt {k n : ℕ} (hkn : k < n) :
    manePoly k n = (∑ j ∈ Finset.Icc ((n - 1) / k + 1) n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 ((n - 1) / k), ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
        (Polynomial.X ^ i * ∑ j ∈ Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1),
          Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
            Polynomial.X ^ j) := by
  rw [manePoly_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Index-safety bounds for Mane's sum: for `k ≥ 1`, `k < n`, and `1 ≤ i ≤ (n - 1) / k`,
`1 ≤ i * k`, `i * k + 1 ≤ n`, and `1 ≤ (n - 1) / k + 1 - i`. -/
theorem mane_index_bounds {k n i : ℕ} (hk : 1 ≤ k) (hn : k < n)
    (hi1 : 1 ≤ i) (hir : i ≤ (n - 1) / k) :
    1 ≤ i * k ∧ i * k + 1 ≤ n ∧ 1 ≤ (n - 1) / k + 1 - i := by
  have hik : i * k ≤ ((n - 1) / k) * k := Nat.mul_le_mul_right k hir
  have hdiv : ((n - 1) / k) * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
  have hpos : 1 ≤ i * k := Nat.mul_pos hi1 hk; omega

/-- Quotient for blocks of length `k`: if `1 ≤ m ≤ k`, then `(r * k + m - 1) / k = r`. -/
theorem mane_block_quot_eq {k r m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (r * k + m - 1) / k = r := by
  have hk_pos : 0 < k := lt_of_lt_of_le hm1 hmk
  have heq : r * k + m - 1 = k * r + (m - 1) := by rw [Nat.mul_comm r k]; omega
  rw [heq, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), add_zero]

/-- Block containment for `r = (n - 1) / k`: for `k ≥ 1` and `n > 0`,
`n ∈ [r * k + 1, (r + 1) * k]`. -/
theorem mane_block_bounds {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    ((n - 1) / k) * k + 1 ≤ n ∧ n ≤ ((n - 1) / k + 1) * k := by
  have h1 : ((n - 1) / k) * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
  have h2 : n - 1 < ((n - 1) / k + 1) * k := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (n - 1) hk
  omega

/-- Block form of `manePoly` when `n = r * k + m` with `1 ≤ r` and `1 ≤ m ≤ k`. -/
theorem manePoly_of_block {k n r m : ℕ} (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hn : n = r * k + m) : manePoly k n = (∑ j ∈ Finset.Icc (r + 1) n,
      Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) * Polynomial.X ^ j) -
    ∑ i ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
      (Polynomial.X ^ i * ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
        Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
          Polynomial.X ^ j) := by
  rw [manePoly_of_gt (by nlinarith : k < n), hn, mane_block_quot_eq hm1 hmk]

/-- Evaluated form of Mane's alternative combinatorial sum at `x : ℝ`. -/
def maneSum (k n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1
  else if n ≤ k then
    ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))
  else
    let r := (n - 1) / k
    (∑ j ∈ Finset.Icc (r + 1) n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
          ((n - i * k - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))

/-- Definitional unfolding of `maneSum`. -/
theorem maneSum_def (k n : ℕ) (x : ℝ) : maneSum k n x = if n = 0 then 1
    else if n ≤ k then
      ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))
    else let r := (n - 1) / k
      (∑ j ∈ Finset.Icc (r + 1) n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
        ∑ i ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
            ((n - i * k - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := rfl

/-- At `n = 0`, `maneSum k 0 x = 1`. -/
@[simp, grind =]
theorem maneSum_zero (k : ℕ) (x : ℝ) : maneSum k 0 x = 1 := by rw [maneSum_def, ite_eq_left rfl]

/-- For `1 ≤ n ≤ k`, `maneSum k n x` reduces to a single sum over `j ∈ {1, ..., n}`. -/
theorem maneSum_of_le {k n : ℕ} (hn0 : 1 ≤ n) (hnk : n ≤ k) (x : ℝ) : maneSum k n x =
    ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rw [maneSum_def, ite_eq_right (by omega), ite_eq_left hnk]

/-- For `k < n`, `maneSum k n x` expands into Mane's two-sum expression. -/
theorem maneSum_of_gt {k n : ℕ} (hkn : k < n) (x : ℝ) : maneSum k n x =
    (∑ j ∈ Finset.Icc ((n - 1) / k + 1) n,
        ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 ((n - 1) / k), (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1),
          ((n - i * k - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rw [maneSum_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Block form of `maneSum` when `n = r * k + m` with `1 ≤ r` and `1 ≤ m ≤ k`. -/
theorem maneSum_of_block {k n r m : ℕ} (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hn : n = r * k + m) (x : ℝ) : maneSum k n x =
    (∑ j ∈ Finset.Icc (r + 1) n, ((n - 1).choose (j - 1) : ℝ) * (x ^ j / (j.factorial : ℝ))) -
      ∑ i ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (i - 1) * (x ^ i / (i.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
          ((n - i * k - 1).choose (j + i - 1) : ℝ) * (x ^ j / (j.factorial : ℝ)) := by
  rw [maneSum_of_gt (by nlinarith : k < n), hn, mane_block_quot_eq hm1 hmk]

/-- Evaluation of `manePoly k n` at `x : ℝ` equals `maneSum k n x`. -/
theorem manePoly_eval (k n : ℕ) (x : ℝ) : (manePoly k n).eval x = maneSum k n x := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hnk : n ≤ k
    · rw [manePoly_of_le (Nat.pos_of_ne_zero hn0) hnk,
        maneSum_of_le (Nat.pos_of_ne_zero hn0) hnk, eval_sum_C_div_factorial_mul_X_pow]
    · have hkn : k < n := lt_of_not_ge hnk
      rw [manePoly_of_gt hkn, maneSum_of_gt hkn, Polynomial.eval_sub,
        eval_sum_C_div_factorial_mul_X_pow, Polynomial.eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, eval_sum_C_div_factorial_mul_X_pow]; ring

/-! ### Cancellation-Free / Lowest-Power Structure of `manePoly` -/

/-- Every summand `X ^ j` in the leading sum of `manePoly` has degree at least `(n - 1) / k + 1`
(and hence zero coefficient in degrees `d < (n - 1) / k + 1`). -/
theorem manePoly_firstSum_term_degree_ge {k n j : ℕ}
    (hj : j ∈ Finset.Icc ((n - 1) / k + 1) n) :
    (n - 1) / k + 1 ≤ j ∧ ∀ d < (n - 1) / k + 1,
      (Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j.factorial : ℝ)) *
        Polynomial.X ^ j).coeff d = 0 := by
  have hj_lo : (n - 1) / k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact ⟨hj_lo, fun d hd => by rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]⟩

/-- Every summand `X ^ i * X ^ j` in the subtracted sum of `manePoly` has degree
`i + j ≥ (n - 1) / k + 1` (and hence zero coefficient in degrees `d < (n - 1) / k + 1`). -/
theorem manePoly_secondSum_term_degree_ge {k n i j : ℕ}
    (hi : i ∈ Finset.Icc 1 ((n - 1) / k))
    (hj : j ∈ Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1)) :
    (n - 1) / k + 1 ≤ i + j ∧ ∀ d < (n - 1) / k + 1,
      (Polynomial.X ^ i *
        (Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
          Polynomial.X ^ j)).coeff d = 0 := by
  have hir : i ≤ (n - 1) / k := (Finset.mem_Icc.mp hi).2
  have hj_lo : (n - 1) / k + 1 - i ≤ j := (Finset.mem_Icc.mp hj).1
  refine ⟨by omega, fun d hd => ?_⟩
  rw [← mul_assoc, mul_comm (Polynomial.X ^ i), mul_assoc, ← pow_add,
    Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Direct syntactic lower-degree vanishing: for `n > 0` and any `d < (n - 1) / k + 1`,
`(manePoly k n).coeff d = 0` without term-by-term cancellation. -/
theorem manePoly_coeff_eq_zero_of_lt {k n d : ℕ} (hn : 0 < n) (hd : d < (n - 1) / k + 1) :
    (manePoly k n).coeff d = 0 := by
  by_cases hnk : n ≤ k
  · have hq : (n - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq, zero_add, Nat.lt_one_iff] at hd; subst hd
    rw [manePoly_of_le hn hnk, coeff_sum_C_div_factorial_mul_X_pow]; simp
  · have hkn : k < n := lt_of_not_ge hnk
    rw [manePoly_of_gt hkn, Polynomial.coeff_sub, coeff_sum_C_div_factorial_mul_X_pow,
      Polynomial.finsetSum_coeff]
    have hc1 : (if d ∈ Finset.Icc ((n - 1) / k + 1) n then
        ((n - 1).choose (d - 1) : ℝ) / (d.factorial : ℝ) else 0) = 0 :=
      ite_eq_right fun hmem => absurd (Finset.mem_Icc.mp hmem).1 (not_le_of_gt hd)
    have hc2 : ∑ i ∈ Finset.Icc 1 ((n - 1) / k),
        (((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
          (Polynomial.X ^ i * ∑ j ∈ Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1),
            Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
              Polynomial.X ^ j)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hir : i ≤ (n - 1) / k := (Finset.mem_Icc.mp hi).2
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow, ite_eq_right, mul_zero]
      rintro ⟨_, hmem⟩
      have hlo := (Finset.mem_Icc.mp hmem).1; omega
    rw [hc1, hc2, sub_zero]

/-- For `n > 0`, `X ^ ((n - 1) / k + 1)` divides `manePoly k n`. -/
theorem manePoly_X_pow_dvd {k n : ℕ} (hn : 0 < n) :
    Polynomial.X ^ ((n - 1) / k + 1) ∣ manePoly k n := by
  rw [Polynomial.X_pow_dvd_iff]
  exact fun _ hd => manePoly_coeff_eq_zero_of_lt hn hd

/-- Empty inner sum condition: whenever `n - i * k - 1 < (n - 1) / k + 1 - i`, the inner
summation interval in `manePoly` is empty and the inner sum vanishes. -/
theorem manePoly_innerSum_eq_zero_of_lt {k n i : ℕ}
    (hlt : n - i * k - 1 < (n - 1) / k + 1 - i) :
    Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1) = ∅ ∧
      (∑ j ∈ Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1),
        Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
          Polynomial.X ^ j) = 0 := by
  have hempty : Finset.Icc ((n - 1) / k + 1 - i) (n - i * k - 1) = ∅ :=
    Finset.Icc_eq_empty_of_lt hlt
  exact ⟨hempty, by rw [hempty, Finset.sum_empty]⟩

/-! ### Equivalence of Mane's Sum, Kostadinova–Minkova Theorem 1, and the Kwon–Philippou PMF -/

/-- Mane's polynomial identity: for `k ≥ 1`, `manePoly k n` equals `poissonOrderKPoly k n`. -/
theorem manePoly_eq_poissonOrderKPoly (k n : ℕ) (hk : 1 ≤ k) :
    manePoly k n = ProbabilityTheory.poissonOrderKPoly k n := by
  by_cases hn0 : n = 0
  · subst hn0; rw [manePoly_zero, ProbabilityTheory.poissonOrderKPoly_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hnk : n ≤ k
    · rw [manePoly_of_le hn_pos hnk, ← kmPoly_of_le hn_pos hnk, kmPoly_eq_poissonOrderKPoly k n]
    · have hkn : k < n := lt_of_not_ge hnk
      set r := (n - 1) / k
      have hbounds : r * k + 1 ≤ n ∧ n ≤ (r + 1) * k := mane_block_bounds hk hn_pos
      have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      ext d
      by_cases hdr : d < r + 1
      · rw [manePoly_coeff_eq_zero_of_lt hn_pos hdr,
          ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_lt hbounds.1 hdr]
      · have hd_ge : (n - 1) / k + 1 ≤ d := le_of_not_gt hdr
        have hd_pos : 1 ≤ d := by omega
        rw [poissonOrderKPoly_coeff_eq_head_sub_tail k n d hd_pos, manePoly_of_gt hkn,
          Polynomial.coeff_sub, coeff_sum_C_div_factorial_mul_X_pow, Polynomial.finsetSum_coeff]
        simp only [Finset.mem_Icc, hd_ge, true_and]
        congr 1
        set f : ℕ → ℝ := fun i => if d + i * k ≤ n then
          (-1 : ℝ) ^ (i - 1) * ((n - i * k - 1).choose (d - 1) : ℝ) /
            ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) else 0
        have htail_eq :
            ∑ i ∈ Finset.Icc 1 r, (((-1 : ℝ) ^ (i - 1) / (i.factorial : ℝ)) •
              (Polynomial.X ^ i * ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
                Polynomial.C (((n - i * k - 1).choose (j + i - 1) : ℝ) / (j.factorial : ℝ)) *
                  Polynomial.X ^ j)).coeff d = ∑ i ∈ Finset.Icc 1 r, f i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
          have hid : i ≤ d := by omega
          have hlo : r + 1 - i ≤ d - i := by omega
          have hib := mane_index_bounds hk hkn hi1 hir
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            coeff_X_pow_mul_sum_C_div_factorial_mul_X_pow]
          simp only [Finset.mem_Icc, f]
          by_cases hle : d + i * k ≤ n
          · rw [ite_eq_left ⟨hid, hlo, by omega⟩, ite_eq_left hle,
              show d - i + i - 1 = d - 1 by omega]; ring
          · rw [ite_eq_right hle]
            have hch : (n - i * k - 1).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            split_ifs <;> simp [hch, show d - i + i - 1 = d - 1 by omega]
        rw [htail_eq]
        refine Finset.sum_subset (fun i hi => by
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩; exact Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
          fun i hiB hiA => ?_
        rcases Finset.mem_Icc.mp hiB with ⟨hi1, _⟩
        have hgt : r < i := by
          by_contra hle; exact hiA (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
        have hmul : (r + 1) * k ≤ i * k := Nat.mul_le_mul_right k hgt
        simp only [f, ite_eq_right (by omega : ¬ d + i * k ≤ n)]

/-- Direct equivalence between Mane's polynomial and Kostadinova–Minkova's polynomial. -/
theorem manePoly_eq_kmPoly (k n : ℕ) (hk : 1 ≤ k) : manePoly k n = kmPoly k n := by
  rw [manePoly_eq_poissonOrderKPoly k n hk, kmPoly_eq_poissonOrderKPoly k n]

/-- Direct equivalence between Kostadinova–Minkova's and Mane's evaluated sums. -/
theorem kmSum_eq_maneSum (k n : ℕ) (hk : 1 ≤ k) (x : ℝ) : kmSum k n x = maneSum k n x := by
  rw [← kmPoly_eval, ← manePoly_eval, manePoly_eq_kmPoly k n hk]

/-- Mane's alternative combinatorial sum formula for the PMF in polynomial form. -/
theorem poissonOrderKMeasure_real_singleton_eq_manePoly (k : ℕ) (hk : 1 ≤ k) (r : ℝ≥0) (n : ℕ) :
    (ProbabilityTheory.poissonOrderKMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) * (manePoly k n).eval (r : ℝ) := by
  rw [ProbabilityTheory.poissonOrderKMeasure_real_singleton, manePoly_eq_poissonOrderKPoly k n hk]

/-- Mane's alternative combinatorial sum formula for the PMF in evaluated sum form. -/
theorem kwonPhilippouPmf_eq_maneSum (k : ℕ) (hk : 1 ≤ k) (r : ℝ≥0) (n : ℕ) :
    kwonPhilippouPmf k r n = Real.exp (-(k : ℝ) * (r : ℝ)) * maneSum k n (r : ℝ) := by
  rw [kwonPhilippouPmf_def, poissonOrderKMeasure_real_singleton_eq_manePoly k hk, manePoly_eval]

/-- Mane's PMF in the initial range `1 ≤ n ≤ k` for positive real rate `lam`. -/
theorem kwonPhilippouPmf_eq_mane_le {k n : ℕ} (hk : 1 ≤ k) (hn0 : 1 ≤ n) (hnk : n ≤ k)
    {lam : ℝ} (hlam : 0 < lam) :
    kwonPhilippouPmf k lam.toNNReal n = Real.exp (-(k : ℝ) * lam) *
      ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ)) := by
  rw [kwonPhilippouPmf_eq_maneSum k hk, maneSum_of_le hn0 hnk, Real.coe_toNNReal lam hlam.le]

/-- Block form of Mane's PMF for `n = r * k + m` with `1 ≤ r`, `1 ≤ m ≤ k`, and `0 < lam`. -/
theorem kwonPhilippouPmf_eq_mane_block {k n r m : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hn : n = r * k + m) {lam : ℝ} (hlam : 0 < lam) :
    kwonPhilippouPmf k lam.toNNReal n =
      Real.exp (-(k : ℝ) * lam) *
        ((∑ j ∈ Finset.Icc (r + 1) n,
            ((n - 1).choose (j - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) -
          ∑ i ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (i - 1) * (lam ^ i / (i.factorial : ℝ)) *
            ∑ j ∈ Finset.Icc (r + 1 - i) (n - i * k - 1),
              ((n - i * k - 1).choose (j + i - 1) : ℝ) * (lam ^ j / (j.factorial : ℝ))) := by
  rw [kwonPhilippouPmf_eq_maneSum k hk, maneSum_of_block hr hm1 hmk hn,
    Real.coe_toNNReal lam hlam.le]

/-! ### Order-Two Validation (`k = 2`) -/

/-- Closed-form sum for the Kwon–Philippou polynomial of order `2`. -/
theorem poissonOrderKPoly_two_eq (n : ℕ) :
    ProbabilityTheory.poissonOrderKPoly 2 n = ∑ j ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((1 : ℝ) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ))) *
        Polynomial.X ^ (n - j) := by
  rw [ProbabilityTheory.poissonOrderKPoly_def]
  refine (Finset.sum_bij (fun j _ => ![n - 2 * j, j])
    (fun j hj => by
      have hj_le : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp; omega⟩, ?_⟩
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
    (fun _ _ _ _ h => by
      simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using congr_fun h 1)
    (fun m hm => by
      rw [Finset.mem_filter] at hm
      have hsum : m 0 + 2 * m 1 = n := by simpa [Fin.sum_univ_two] using hm.2
      refine ⟨m 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext i; revert i; rw [Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by omega, trivial⟩)
    (fun j hj => by
      have hj_le : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsum : (∑ i : Fin 2, ![n - 2 * j, j] i) = n - j := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; omega
      have hprod : (∏ i : Fin 2, ((![n - 2 * j, j] i).factorial : ℝ)) =
          ((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ) := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      rw [hsum, hprod])).symm

private lemma manePoly_two_eq_sum (n : ℕ) :
    manePoly 2 n = ∑ j ∈ Finset.range (n / 2 + 1),
      Polynomial.C ((1 : ℝ) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ))) *
        Polynomial.X ^ (n - j) := by
  rw [manePoly_eq_poissonOrderKPoly 2 n (by omega), poissonOrderKPoly_two_eq]

/-- Validation check for `k = 2, n = 0`. -/
theorem manePoly_two_zero : manePoly 2 0 = 1 := manePoly_zero 2

/-- Validation check for `k = 2, n = 1`. -/
theorem manePoly_two_one : manePoly 2 1 = Polynomial.X := by rw [manePoly_two_eq_sum]; simp

/-- Validation check for `k = 2, n = 2`. -/
theorem manePoly_two_two :
    manePoly 2 2 = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]

/-- Validation check for `k = 2, n = 3`. -/
theorem manePoly_two_three :
    manePoly 2 3 = Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; norm_num

/-- Validation check for `k = 2, n = 4`. -/
theorem manePoly_two_four : manePoly 2 4 = Polynomial.C (1 / 24 : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; norm_num

/-- Validation check for `k = 2, n = 5`. -/
theorem manePoly_two_five : manePoly 2 5 = Polynomial.C (1 / 120 : ℝ) * Polynomial.X ^ 5 +
    Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 4 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 3 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; norm_num

/-- Validation check for `k = 2, n = 6`. -/
theorem manePoly_two_six : manePoly 2 6 = Polynomial.C (1 / 720 : ℝ) * Polynomial.X ^ 6 +
    Polynomial.C (1 / 24 : ℝ) * Polynomial.X ^ 5 + Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; simp only [← map_mul]; norm_num

/-- Validation check for `k = 2, n = 7`. -/
theorem manePoly_two_seven : manePoly 2 7 = Polynomial.C (1 / 5040 : ℝ) * Polynomial.X ^ 7 +
    Polynomial.C (1 / 120 : ℝ) * Polynomial.X ^ 6 + Polynomial.C (1 / 12 : ℝ) * Polynomial.X ^ 5 +
    Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 4 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; simp only [← map_mul]; norm_num

/-- Validation check for `k = 2, n = 8`. -/
theorem manePoly_two_eight : manePoly 2 8 = Polynomial.C (1 / 40320 : ℝ) * Polynomial.X ^ 8 +
    Polynomial.C (1 / 720 : ℝ) * Polynomial.X ^ 7 + Polynomial.C (1 / 48 : ℝ) * Polynomial.X ^ 6 +
    Polynomial.C (1 / 12 : ℝ) * Polynomial.X ^ 5 +
    Polynomial.C (1 / 24 : ℝ) * Polynomial.X ^ 4 := by
  rw [manePoly_two_eq_sum]; simp [Finset.sum_range_succ]; simp only [← map_mul]; norm_num

end Papers.arxiv_2310_08615
