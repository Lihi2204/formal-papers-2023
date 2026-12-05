module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import Papers.arxiv_2302_02582.WienerCosineAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Preconditioner and Fixed-Point Map Setup in `CosSeq`

This module fixes the rational scaling parameter `τR` (`τR_def`) and modal symbol `muR`
(`muR_def`), constructs the finite-mode rational center profile `(Phi0Seq, Psi0Seq, Q0Seq)`, the
finite-rank + diagonal spectral preconditioner `applyP` (`applyP_injective`) and linearization error
`linErr` (`eq_linErr_sub_applyP_modes`), establishes residual bounds on `F0a0Seq` and `paSeq`, and
defines the fixed-point map `mapT` on `StateSpace := CosSeq × CosSeq × CosSeq` (`rBall = 7 / 200`)
with remainder Lipschitz bounds `remR1_lip` and `remR2_lip`.
-/

public section

open Filter Metric Real Set

noncomputable section

namespace Papers.arxiv_2302_02582

open scoped Papers.arxiv_2302_02582

private lemma natAbs_cast_real (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-! ### 1. Rational Parameters, Modal Multiplier `muR`, and `ℤ`-Verified Bounds -/

/-- Small perturbation scale `τ = 1 / 10`. -/
def τR : ℝ := (1 / 10 : ℝ)

lemma τR_def : τR = (1 / 10 : ℝ) := by rfl

lemma τR_pos : 0 < τR := by norm_num [τR]

lemma τR_pow_nonneg (k : ℕ) : 0 ≤ τR ^ k := pow_nonneg τR_pos.le k

private def a0Z : ℕ → ℤ
  | 1 => 259 | 2 => -136 | 3 => 36 | 4 => -9 | 5 => 2 | _ => 0

private def psi0Z : ℕ → ℤ
  | 0 => -83479 | 1 => 103600 | 2 => -13600 | 3 => 1600 | 4 => -225 | 5 => 32 | _ => 0

private def minvZ : Fin 5 → Fin 5 → ℤ
  | 0, 0 => 198 | 0, 1 => -293 | 0, 2 => 111 | 0, 3 => -37 | 0, 4 => 10
  | 1, 0 => -293 | 1, 1 => -2 | 1, 2 => -43 | 1, 3 => 11 | 1, 4 => -3
  | 2, 0 => 111 | 2, 1 => -43 | 2, 2 => -71 | 2, 3 => 4 | 2, 4 => -2
  | 3, 0 => -37 | 3, 1 => 11 | 3, 2 => 4 | 3, 3 => -47 | 3, 4 => 3
  | 4, 0 => 10 | 4, 1 => -3 | 4, 2 => -2 | 4, 3 => 3 | 4, 4 => -29

private def bIntZ : Fin 5 → Fin 5 → ℤ
  | 0, 0 => 0 | 0, 1 => -3 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
  | 1, 0 => -3 | 1, 1 => -3 | 1, 2 => -3 | 1, 3 => 1 | 1, 4 => 0
  | 2, 0 => 1 | 2, 1 => -3 | 2, 2 => -10 | 2, 3 => -3 | 2, 4 => 1
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => -3 | 3, 3 => -21 | 3, 4 => -2
  | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => -2 | 4, 4 => -35

/-- Diagonal modal symbol `-(25 / 16) n² + 4 - 4 / n²`. -/
def muR (n : ℕ) : ℝ := -(25 / 16 : ℝ) * (n : ℝ) ^ 2 + 4 - 4 / (n : ℝ) ^ 2

lemma muR_def (n : ℕ) : muR n = -(25 / 16 : ℝ) * (n : ℝ) ^ 2 + 4 - 4 / (n : ℝ) ^ 2 := by rfl

private def mu3600Z : ℕ → ℤ
  | 1 => -5625 | 2 => -11700 | 3 => -37825 | 4 => -76500 | 5 => -126801 | _ => 0

private lemma muR_eq_mu3600Z {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    muR k = (mu3600Z k : ℝ) / 3600 := by
  have hcas : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcas with rfl | rfl | rfl | rfl | rfl <;> norm_num [muR, mu3600Z]

private lemma minvZ_left_approx :
    ∀ j : Fin 5, ∑ i : Fin 5, Int.natAbs ((if i = j then (1000 : ℤ) else 0) -
      ∑ k : Fin 5, bIntZ i k * minvZ k j) ≤ 500 := by decide

private lemma minvZ_col_norm_le : ∀ j : Fin 5, ∑ i : Fin 5, Int.natAbs (minvZ i j) ≤ 649 := by
  decide

lemma muR_neg_of_six_le {n : ℕ} (hn : 6 ≤ n) : muR n ≤ -52 := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : 0 < 4 / (n : ℝ) ^ 2 := by positivity
  linarith [muR_def n]

private lemma muR_ne_zero_of_six_le {n : ℕ} (hn : 6 ≤ n) : muR n ≠ 0 := by
  linarith [muR_neg_of_six_le hn]

private lemma inv_abs_muR_le_of_six_le {n : ℕ} (hn : 6 ≤ n) : |muR n|⁻¹ ≤ (52 : ℝ)⁻¹ := by
  have hle := muR_neg_of_six_le hn
  exact inv_anti₀ (by norm_num) (by rw [abs_of_neg (by linarith)]; linarith)

private lemma muR_eq_rat_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    muR n = -((25 * (n : ℝ) ^ 4 - 64 * (n : ℝ) ^ 2 + 64) / (16 * (n : ℝ) ^ 2)) ∧
      ((25 * n ^ 4 - 64 * n ^ 2 + 64 : ℕ) : ℝ) =
        25 * (n : ℝ) ^ 4 - 64 * (n : ℝ) ^ 2 + 64 ∧
      25 * (n : ℝ) ^ 4 - 64 * (n : ℝ) ^ 2 + 64 ≠ 0 := by
  have hle : 64 * n ^ 2 ≤ 25 * n ^ 4 := by
    have h1 : 64 ≤ 25 * n ^ 2 := by nlinarith
    nlinarith [Nat.zero_le (n ^ 2)]
  have hcast : ((25 * n ^ 4 - 64 * n ^ 2 + 64 : ℕ) : ℝ) =
      25 * (n : ℝ) ^ 4 - 64 * (n : ℝ) ^ 2 + 64 := by
    rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 25 * (n : ℝ) ^ 4 - 64 * (n : ℝ) ^ 2 + 64 := by
    have hsq : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, hcast, hpos.ne'⟩
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [muR]; field_simp; ring

lemma sq_le_neg_muR_of_six_le {n : ℕ} (hn : 6 ≤ n) : (n : ℝ) ^ 2 ≤ -muR n := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : 0 ≤ 4 / (n : ℝ) ^ 2 := by positivity
  rw [muR_def]; nlinarith

private def convUnitZ (m l n : ℕ) : ℕ :=
  (if m + l = n then 1 else 0) + (if (if m ≤ l then l - m else m - l) = n then 1 else 0)

private lemma convUnitZ_eq (m l n : ℕ) :
    (convUnitZ m l n : ℝ) =
      (if m + l = n then (1 : ℝ) else 0) + (if natDist m l = n then (1 : ℝ) else 0) := by
  simp [convUnitZ, natDist_def]

private def linErrColZ (j n : ℕ) : ℤ × ℕ :=
  if hn5 : n ≤ 5 then
    let num := (if n = j then (3600000 : ℤ) else 0) -
      ∑ k : Fin 5, minvZ ⟨n - 1, by omega⟩ k *
        ((if (k : ℕ) + 1 = j then mu3600Z j else 0) -
          36 * ∑ m ∈ Finset.Icc 1 5, a0Z m * (convUnitZ m j (k + 1) : ℤ))
    (num, 3600000)
  else
    let num := -(4 : ℤ) * (n : ℤ) ^ 2 *
      ∑ m ∈ Finset.Icc 1 5, a0Z m * (convUnitZ m j n : ℤ)
    (num, 25 * (25 * n ^ 4 - 64 * n ^ 2 + 64))

private lemma linErrColZ_den_pos :
    ∀ j ∈ Finset.Icc 1 10, ∀ n ∈ Finset.Icc 1 15, 0 < (linErrColZ j n).2 := by decide

private lemma linErrColZ_norm_le :
    ∀ j ∈ Finset.Icc 1 10, ∑ n ∈ Finset.Icc 1 15,
      ((linErrColZ j n).1.natAbs * 1000000 + (linErrColZ j n).2 - 1) /
        (linErrColZ j n).2 ≤ 425000 := by decide

private lemma a0Z_norm_eq : ∑ n ∈ Finset.Icc 1 5, Int.natAbs (a0Z n) = 442 := by decide
private lemma a0Z_max_le : ∀ n ∈ Finset.Icc 1 5, Int.natAbs (a0Z n) ≤ 259 := by decide
private lemma psi0Z_eval_zero_eq : ∑ n ∈ Finset.range 6, psi0Z n = 7928 := by decide
private lemma psi0Z_norm_eq : ∑ n ∈ Finset.range 6, Int.natAbs (psi0Z n) = 202536 := by decide
private lemma psi0Z_zero_check :
    psi0Z 0 * 10000 = -400000000 - 2 * ∑ n ∈ Finset.Icc 1 5, a0Z n * a0Z n * 2500 := by decide
private lemma psi0Z_succ_check :
    ∀ n ∈ Finset.Icc 1 5, psi0Z n * (n : ℤ) ^ 2 = 400 * a0Z n := by decide

private def a0SqZ (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 5, ∑ l ∈ Finset.Icc 1 5, a0Z m * a0Z l * (convUnitZ m l n : ℤ)

private def a0ApplyPZ (n : ℕ) : ℤ :=
  if 1 ≤ n then
    if hn5 : n ≤ 5 then ∑ k : Fin 5, minvZ ⟨n - 1, by omega⟩ k * a0Z (k + 1) else 0
  else 0

private lemma a0ApplyPZ_norm_eq : ∑ n ∈ Finset.Icc 1 5, (a0ApplyPZ n).natAbs = 218095 := by decide

private def F0a0ApplyPZ (n : ℕ) : ℤ × ℕ :=
  if hn5 : n ≤ 5 then
    let num := ∑ k : Fin 5, minvZ ⟨n - 1, by omega⟩ k *
      (mu3600Z (k + 1) * a0Z (k + 1) - 18 * a0SqZ (k + 1))
    (num, 720000000)
  else ((n : ℤ) ^ 2 * a0SqZ n, 2500 * (25 * n ^ 4 - 64 * n ^ 2 + 64))

private def paZ (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 5, ∑ l ∈ Finset.range 6, a0Z m * psi0Z l * (convUnitZ m l n : ℤ)

private def mul3600DivSq : Fin 5 → ℤ
  | 0 => 3600 | 1 => 900 | 2 => 400 | 3 => 225 | 4 => 144

private def op4PaApplyPZ (n : ℕ) : ℤ × ℕ :=
  if hn5 : n ≤ 5 then
    let num := ∑ k : Fin 5, minvZ ⟨n - 1, by omega⟩ k * mul3600DivSq k * paZ (k + 1)
    (num, 36000000000000000)
  else (-(16 : ℤ) * paZ n, 10000000000 * (25 * n ^ 4 - 64 * n ^ 2 + 64))

private lemma F0a0ApplyPZ_den_pos :
    ∀ n ∈ Finset.Icc 1 10, 0 < (F0a0ApplyPZ n).2 := by decide

private lemma F0a0ApplyPZ_norm_le :
    ∑ n ∈ Finset.Icc 1 10, ((F0a0ApplyPZ n).1.natAbs * 1000000 + (F0a0ApplyPZ n).2 - 1) /
      (F0a0ApplyPZ n).2 ≤ 3900 := by decide

private lemma op4PaApplyPZ_den_pos :
    ∀ n ∈ Finset.Icc 1 10, 0 < (op4PaApplyPZ n).2 := by decide

private lemma op4PaApplyPZ_norm_le :
    ∑ n ∈ Finset.Icc 1 10, ((op4PaApplyPZ n).1.natAbs * 1000000 + (op4PaApplyPZ n).2 - 1) /
      (op4PaApplyPZ n).2 ≤ 4500 := by decide

private lemma paZ_zero_eq : paZ 0 = 28741689 := by decide
private lemma paZ_norm_eq : ∑ n ∈ Finset.range 11, Int.natAbs (paZ n) = 179041824 := by decide

/-! ### 2. Center Profiles in `CosSeq` and Preconditioner Bounds -/

/-- 5-mode rational center profile `a₀` for the prey perturbation `Φ = -1 + a`. -/
def a0Seq : CosSeq :=
  mkCosSeq (fun n ↦ (a0Z n : ℝ) / 200)
    (summable_abs_of_finite_support (N := 6) fun n hn ↦ by
      have : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 := by omega
      simp [a0Z, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2])

private lemma a0Seq_apply (n : ℕ) : cosAt a0Seq n = (a0Z n : ℝ) / 200 := cosAt_mkCosSeq _ _ n

lemma a0Seq_supp {n : ℕ} (hn : 6 ≤ n) : cosAt a0Seq n = 0 := by
  have : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 := by omega
  simp [a0Seq_apply, a0Z, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]

lemma a0Seq_zero : cosAt a0Seq 0 = 0 := by simp [a0Seq_apply, a0Z]

lemma a0Seq_max_le (n : ℕ) : |cosAt a0Seq n| ≤ 1295 / 1000 := by
  by_cases hn0 : n = 0
  · subst hn0; rw [a0Seq_zero]; norm_num
  · by_cases hn5 : n ≤ 5
    · have hq : (Int.natAbs (a0Z n) : ℝ) ≤ 259 := by
        exact_mod_cast a0Z_max_le n (Finset.mem_Icc.mpr ⟨by omega, hn5⟩)
      rw [a0Seq_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 200), ← natAbs_cast_real]
      linarith
    · rw [a0Seq_supp (by omega)]; norm_num

lemma a0Seq_norm : ‖a0Seq‖ = 221 / 100 := by
  rw [cosSeq_norm_eq_Icc a0Seq a0Seq_zero (fun _ hn ↦ a0Seq_supp hn)]
  have hsum : ∑ n ∈ Finset.Icc 1 5, |cosAt a0Seq n| =
      (∑ n ∈ Finset.Icc 1 5, (Int.natAbs (a0Z n) : ℝ)) / 200 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [a0Seq_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 200), natAbs_cast_real]
  have hq : ∑ n ∈ Finset.Icc 1 5, (Int.natAbs (a0Z n) : ℝ) = 442 := by exact_mod_cast a0Z_norm_eq
  rw [hsum, hq]; norm_num

lemma a0Seq_eval_zero_sub_pi : cosEval a0Seq 0 - cosEval a0Seq π = 297 / 100 := by
  rw [cosEval_zero_sub_pi_of_supp (N := 6) (fun _ hn ↦ a0Seq_supp hn)]
  simp [Finset.sum_range_succ, a0Seq_apply, a0Z]; norm_num

private lemma norm_unit0_add_of_zero {c : CosSeq} (a : ℝ) (hc0 : cosAt c 0 = 0) :
    ‖a • cosUnit 0 + c‖ = |a| + ‖c‖ := by
  rw [cosSeq_norm_eq, (cosSeq_summable_abs (a • cosUnit 0 + c)).tsum_eq_zero_add]
  simp only [cosAt_add, cosAt_smul, cosUnit_apply, Nat.add_one_ne_zero, ↓reduceIte,
    mul_one, mul_zero, hc0, add_zero, zero_add]
  rw [cosSeq_norm_eq, (cosSeq_summable_abs c).tsum_eq_zero_add, hc0, abs_zero, zero_add]

/-- Approximate prey-perturbation center profile `Φ₀ = -1 + a₀`. -/
def Phi0Seq : CosSeq := -(cosUnit 0) + a0Seq

lemma Phi0Seq_def : Phi0Seq = -(cosUnit 0) + a0Seq := by rfl

lemma Phi0Seq_norm : ‖Phi0Seq‖ = 321 / 100 := by
  rw [Phi0Seq, ← neg_one_smul ℝ (cosUnit 0), norm_unit0_add_of_zero (-1) a0Seq_zero, a0Seq_norm]
  norm_num

/-- Approximate denominator-inverse profile `Q₀ = 2 - a₀`. -/
def Q0Seq : CosSeq := (2 : ℝ) • cosUnit 0 - a0Seq

lemma Q0Seq_def : Q0Seq = (2 : ℝ) • cosUnit 0 - a0Seq := by rfl

lemma Q0Seq_norm : ‖Q0Seq‖ = 421 / 100 := by
  rw [Q0Seq, sub_eq_add_neg, norm_unit0_add_of_zero 2 (by rw [cosAt_neg, a0Seq_zero, neg_zero]),
    norm_neg, a0Seq_norm]
  norm_num

/-- 5-mode rational center profile `Ψ₀` for the predator perturbation. -/
def Psi0Seq : CosSeq :=
  mkCosSeq (fun n ↦ (psi0Z n : ℝ) / 10000)
    (summable_abs_of_finite_support (N := 6) fun n hn ↦ by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 := by omega
      simp [psi0Z, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2])

private lemma Psi0Seq_apply (n : ℕ) : cosAt Psi0Seq n = (psi0Z n : ℝ) / 10000 :=
  cosAt_mkCosSeq _ _ n

private lemma Psi0Seq_supp {n : ℕ} (hn : 6 ≤ n) : cosAt Psi0Seq n = 0 := by
  have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 := by omega
  simp [Psi0Seq_apply, psi0Z, this.1, this.2.1, this.2.2.1, this.2.2.2.1,
    this.2.2.2.2.1, this.2.2.2.2.2]

lemma Psi0Seq_norm : ‖Psi0Seq‖ = 25317 / 1250 := by
  rw [cosSeq_norm_eq_sum Psi0Seq (N := 6) (fun _ hn ↦ Psi0Seq_supp hn)]
  have hsum : ∑ n ∈ Finset.range 6, |cosAt Psi0Seq n| =
      (∑ n ∈ Finset.range 6, (Int.natAbs (psi0Z n) : ℝ)) / 10000 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Psi0Seq_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), natAbs_cast_real]
  have hq : ∑ n ∈ Finset.range 6, (Int.natAbs (psi0Z n) : ℝ) = 202536 := by
    exact_mod_cast psi0Z_norm_eq
  rw [hsum, hq]; norm_num

lemma Psi0Seq_eval_zero : cosEval Psi0Seq 0 = 991 / 1250 := by
  rw [cosEval_zero, tsum_eq_sum (s := Finset.range 6) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; exact Psi0Seq_supp hn]
  have hsum : ∑ n ∈ Finset.range 6, cosAt Psi0Seq n =
      (∑ n ∈ Finset.range 6, (psi0Z n : ℝ)) / 10000 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ Psi0Seq_apply n
  have hq : ∑ n ∈ Finset.range 6, (psi0Z n : ℝ) = 7928 := by exact_mod_cast psi0Z_eval_zero_eq
  rw [hsum, hq]; norm_num

lemma Psi0Seq_eval_zero_sub_pi : cosEval Psi0Seq 0 - cosEval Psi0Seq π = 26308 / 1250 := by
  rw [cosEval_zero_sub_pi_of_supp (N := 6) (fun _ hn ↦ Psi0Seq_supp hn)]
  simp [Finset.sum_range_succ, Psi0Seq_apply, psi0Z]; norm_num

lemma Psi0Seq_zero_eq_a0 : cosAt Psi0Seq 0 = -4 - 4 * cosAt (a0Seq ⋆ a0Seq) 0 := by
  rw [cosConv_zero_apply, a0Seq_zero, zero_mul, zero_add]
  have hs : ∑' n : ℕ, cosAt a0Seq (n + 1) * cosAt a0Seq (n + 1) =
      ∑ n ∈ Finset.range 5, (cosAt a0Seq (n + 1)) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 5)]
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
    · intro n hn; rw [Finset.mem_range, not_lt] at hn; simp [a0Seq_supp (by omega : 6 ≤ n + 1)]
  have h5 : Finset.Icc 1 5 = (Finset.range 5).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
  have hq : (psi0Z 0 : ℝ) * 10000 =
      -400000000 - 2 * ∑ n ∈ Finset.Icc 1 5, (a0Z n : ℝ) * (a0Z n : ℝ) * 2500 := by
    exact_mod_cast psi0Z_zero_check
  rw [h5, Finset.sum_map] at hq
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one] at hq
  have hsum_eq : ∑ x ∈ Finset.range 5, (cosAt a0Seq (x + 1)) ^ 2 =
      (∑ x ∈ Finset.range 5, (a0Z (x + 1) : ℝ) * (a0Z (x + 1) : ℝ) * 2500) / 100000000 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [a0Seq_apply]; ring
  rw [hs, Psi0Seq_apply, hsum_eq]; linarith

lemma Psi0Seq_succ_eq_a0 {n : ℕ} (hn1 : 1 ≤ n) :
    cosAt Psi0Seq n = (8 / (n : ℝ) ^ 2) * cosAt a0Seq n := by
  by_cases hn5 : n ≤ 5
  · have hq : (psi0Z n : ℝ) * (n : ℝ) ^ 2 = 400 * (a0Z n : ℝ) := by
      exact_mod_cast psi0Z_succ_check n (Finset.mem_Icc.mpr ⟨hn1, hn5⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [Psi0Seq_apply, a0Seq_apply]; field_simp; linarith
  · rw [Psi0Seq_supp (by omega), a0Seq_supp (by omega), mul_zero]

private lemma sum_Icc15_eq_Fin5 (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 5, g n = ∑ k : Fin 5, g ((k : ℕ) + 1) := by
  refine Finset.sum_nbij' (fun n ↦ ⟨(n - 1) % 5, Nat.mod_lt _ (by norm_num)⟩)
    (fun k : Fin 5 ↦ (k : ℕ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1; have hn5 := (Finset.mem_Icc.mp hn).2
    simp [Nat.mod_eq_of_lt (by omega : n - 1 < 5)]; omega
  · intro k _; ext; simp [Nat.mod_eq_of_lt k.isLt]
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1; have hn5 := (Finset.mem_Icc.mp hn).2
    simp [Nat.mod_eq_of_lt (by omega : n - 1 < 5), show n - 1 + 1 = n by omega]

/-- Approximate inverse preconditioner `P` on `CosSeq` (modes `1..5` via `minvZ`, tail `1/muR`). -/
def applyP (v : CosSeq) : CosSeq :=
  mkCosSeq (fun n ↦
    if n = 0 then 0
    else if hn5 : n ≤ 5 then
      ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) * cosAt v (k + 1)
    else cosAt v n / muR n)
    (by
      have hs_tail : Summable (fun n : ℕ ↦
          |if n = 0 then 0 else if n ≤ 5 then 0 else cosAt v n / muR n|) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
          ((cosSeq_summable_abs v).mul_left (1 / 52))
        split_ifs with hn0 hn5
        · simp
        · simp
        · rw [abs_div, div_eq_inv_mul, one_div]
          exact mul_le_mul_of_nonneg_right (inv_abs_muR_le_of_six_le (by omega)) (abs_nonneg _)
      refine hs_tail.congr_atTop (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩)
      simp [show n ≠ 0 by omega, show ¬ n ≤ 5 by omega])

private lemma applyP_apply (v : CosSeq) (n : ℕ) :
    cosAt (applyP v) n =
      if n = 0 then 0
      else if hn5 : n ≤ 5 then
        ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) * cosAt v (k + 1)
      else cosAt v n / muR n := cosAt_mkCosSeq _ _ n

lemma applyP_sub (v₁ v₂ : CosSeq) : applyP v₁ - applyP v₂ = applyP (v₁ - v₂) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, applyP_apply]
  split_ifs <;>
    [ring; (rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring); ring]

lemma applyP_add (v₁ v₂ : CosSeq) : applyP v₁ + applyP v₂ = applyP (v₁ + v₂) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_add, applyP_apply]
  split_ifs <;>
    [ring; (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring); ring]

lemma applyP_smul (r : ℝ) (v : CosSeq) : applyP (r • v) = r • applyP v := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_smul, applyP_apply]
  split_ifs <;> [ring; (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring); ring]

lemma applyP_norm_le (v : CosSeq) : ‖applyP v‖ ≤ (649 / 1000 : ℝ) * ‖v‖ := by
  rw [cosSeq_norm_eq]
  have h15 : ∑ n ∈ Finset.Icc 1 5, |cosAt (applyP v) n| ≤
      (649 / 1000 : ℝ) * ∑ k : Fin 5, |cosAt v (k + 1)| := by
    have htri : ∑ n ∈ Finset.Icc 1 5, |cosAt (applyP v) n| ≤
        ∑ n ∈ Finset.Icc 1 5, ∑ k : Fin 5,
          |(minvZ ⟨(n - 1) % 5, Nat.mod_lt _ (by norm_num)⟩ k : ℝ) / 1000| *
            |cosAt v (k + 1)| := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 := (Finset.mem_Icc.mp hn).1; have hn5 := (Finset.mem_Icc.mp hn).2
      have hmod : (n - 1) % 5 = n - 1 := Nat.mod_eq_of_lt (by omega)
      simp only [applyP_apply, show n ≠ 0 by omega, ↓reduceIte, hn5, ↓reduceDIte]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, show (⟨n - 1, by omega⟩ : Fin 5) = ⟨(n - 1) % 5, Nat.mod_lt _ (by norm_num)⟩
        from Fin.ext hmod.symm]
    have heqv : (∑ n ∈ Finset.Icc 1 5, ∑ k : Fin 5,
          |(minvZ ⟨(n - 1) % 5, Nat.mod_lt _ (by norm_num)⟩ k : ℝ) / 1000| *
            |cosAt v (k + 1)|) =
        ∑ k : Fin 5, (∑ i : Fin 5, |(minvZ i k : ℝ) / 1000|) * |cosAt v (k + 1)| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, sum_Icc15_eq_Fin5]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.mod_eq_of_lt i.isLt]
    refine htri.trans (heqv.le.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hq : ∑ i : Fin 5, (Int.natAbs (minvZ i k) : ℝ) ≤ 649 := by
      exact_mod_cast minvZ_col_norm_le k
    have hsum_eq : ∑ i : Fin 5, |(minvZ i k : ℝ) / 1000| =
        (∑ i : Fin 5, (Int.natAbs (minvZ i k) : ℝ)) / 1000 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), natAbs_cast_real]
    rw [hsum_eq]; linarith
  have hsplit := (cosSeq_summable_abs (applyP v)).sum_add_tsum_compl (s := Finset.range 6)
  have hv_split := (cosSeq_summable_abs v).sum_add_tsum_compl (s := Finset.range 6)
  have hhead_ap : ∑ n ∈ Finset.range 6, |cosAt (applyP v) n| =
      ∑ n ∈ Finset.Icc 1 5, |cosAt (applyP v) n| := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 6),
      show |cosAt (applyP v) 0| = 0 by simp [applyP_apply], zero_add,
      show Finset.Ico 1 6 = Finset.Icc 1 5 by decide]
  have hhead_v : ∑ k : Fin 5, |cosAt v (k + 1)| ≤ ∑ n ∈ Finset.range 6, |cosAt v n| := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 6),
      show Finset.Ico 1 6 = Finset.Icc 1 5 by decide, sum_Icc15_eq_Fin5]
    linarith [abs_nonneg (cosAt v 0)]
  have htail_ap : ∑' x : ↑(Finset.range 6 : Set ℕ)ᶜ, |cosAt (applyP v) x| ≤
      (649 / 1000 : ℝ) * ∑' x : ↑(Finset.range 6 : Set ℕ)ᶜ, |cosAt v x| := by
    have hs1 : Summable fun x : ↑(Finset.range 6 : Set ℕ)ᶜ ↦ |cosAt (applyP v) x| :=
      (cosSeq_summable_abs (applyP v)).subtype _
    have hs2 : Summable fun x : ↑(Finset.range 6 : Set ℕ)ᶜ ↦
        (649 / 1000 : ℝ) * |cosAt v x| := ((cosSeq_summable_abs v).subtype _).mul_left _
    calc ∑' x : ↑(Finset.range 6 : Set ℕ)ᶜ, |cosAt (applyP v) x|
        ≤ ∑' x : ↑(Finset.range 6 : Set ℕ)ᶜ, (649 / 1000 : ℝ) * |cosAt v x| := by
          refine hs1.tsum_le_tsum (fun ⟨n, hn⟩ ↦ ?_) hs2
          have hn' : 6 ≤ n := by
            rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hn; exact hn
          simp only [applyP_apply, show n ≠ 0 by omega, ↓reduceIte, show ¬ n ≤ 5 by omega,
            ↓reduceDIte]
          have hinv : |muR n|⁻¹ ≤ 649 / 1000 := (inv_abs_muR_le_of_six_le hn').trans (by norm_num)
          rw [abs_div, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      _ = (649 / 1000 : ℝ) * ∑' x : ↑(Finset.range 6 : Set ℕ)ᶜ, |cosAt v x| :=
          ((cosSeq_summable_abs v).subtype _).tsum_mul_left _
  rw [← hsplit, hhead_ap, cosSeq_norm_eq v, ← hv_split]
  linarith [add_le_add (h15.trans (mul_le_mul_of_nonneg_left hhead_v (by norm_num))) htail_ap]

lemma applyP_injective {v : CosSeq} (hv0 : cosAt v 0 = 0) (hv : applyP v = 0) : v = 0 := by
  refine cosSeq_ext fun n ↦ ?_; rw [cosAt_zero]
  by_cases hn0 : n = 0
  · subst hn0; exact hv0
  · by_cases hn5 : n ≤ 5
    · let x : Fin 5 → ℝ := fun k ↦ cosAt v (k + 1)
      have hx_minv : ∀ i : Fin 5, ∑ k : Fin 5, ((minvZ i k : ℝ) / 1000) * x k = 0 := fun i ↦ by
        have hi : cosAt (applyP v) (i.1 + 1) = 0 := by rw [hv, cosAt_zero]
        simpa [applyP_apply, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≤ 5 by omega, x] using hi
      have hx_le : ∑ j : Fin 5, |x j| ≤ (1 / 2 : ℝ) * ∑ j : Fin 5, |x j| := by
        calc ∑ j : Fin 5, |x j|
            = ∑ i : Fin 5, |x i - ∑ k : Fin 5, (bIntZ i k : ℝ) *
                (∑ j : Fin 5, ((minvZ k j : ℝ) / 1000) * x j)| :=
              Finset.sum_congr rfl fun i _ ↦ by simp [hx_minv]
          _ = ∑ i : Fin 5, |∑ j : Fin 5, ((if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin 5, (bIntZ i k : ℝ) * ((minvZ k j : ℝ) / 1000)) * x j| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1; simp_rw [Finset.mul_sum]
              simp only [sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; congr 1
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, |(if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin 5, (bIntZ i k : ℝ) * ((minvZ k j : ℝ) / 1000)| * |x j| :=
              Finset.sum_le_sum fun i _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
          _ = ∑ j : Fin 5, (∑ i : Fin 5, |(if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin 5, (bIntZ i k : ℝ) * ((minvZ k j : ℝ) / 1000)|) * |x j| := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
          _ ≤ ∑ j : Fin 5, (1 / 2 : ℝ) * |x j| := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hq : ∑ i : Fin 5, (Int.natAbs ((if i = j then (1000 : ℤ) else 0) -
                  ∑ k : Fin 5, bIntZ i k * minvZ k j) : ℝ) ≤ 500 := by
                exact_mod_cast minvZ_left_approx j
              have hsum_eq : ∑ i : Fin 5, |(if i = j then (1 : ℝ) else 0) -
                  ∑ k : Fin 5, (bIntZ i k : ℝ) * ((minvZ k j : ℝ) / 1000)| =
                  (∑ i : Fin 5, (Int.natAbs ((if i = j then (1000 : ℤ) else 0) -
                    ∑ k : Fin 5, bIntZ i k * minvZ k j) : ℝ)) / 1000 := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [natAbs_cast_real]; push_cast
                have hrew : (if i = j then (1 : ℝ) else 0) -
                    ∑ k : Fin 5, (bIntZ i k : ℝ) * ((minvZ k j : ℝ) / 1000) =
                    ((if i = j then (1000 : ℝ) else 0) -
                      ∑ k : Fin 5, (bIntZ i k : ℝ) * (minvZ k j : ℝ)) / 1000 := by
                  rw [_root_.sub_div, Finset.sum_div]; congr 1
                  · split_ifs <;> norm_num
                  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
                rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
              rw [hsum_eq]; linarith
          _ = (1 / 2 : ℝ) * ∑ j : Fin 5, |x j| := (Finset.mul_sum ..).symm
      have hx0 : ∑ j : Fin 5, |x j| = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hxj : ∀ j : Fin 5, x j = 0 := fun j ↦ abs_eq_zero.mp (le_antisymm
        ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)).trans hx0.le)
        (abs_nonneg _))
      simpa [x, show n - 1 + 1 = n by omega] using hxj ⟨n - 1, by omega⟩
    · have hn_ap : cosAt (applyP v) n = 0 := by rw [hv, cosAt_zero]
      simp only [applyP_apply, hn0, ↓reduceIte, hn5, ↓reduceDIte, div_eq_zero_iff] at hn_ap
      exact hn_ap.resolve_right (muR_ne_zero_of_six_le (by omega))

private lemma a0Seq_conv_zero_of_tail {h : CosSeq} (hh : ∀ m, m ≤ 10 → cosAt h m = 0)
    {n : ℕ} (hn5 : n ≤ 5) : cosAt (a0Seq ⋆ h) n = 0 :=
  cosConv_apply_eq_zero_of_disjoint (M := 6) (N := 10) (fun _ hm ↦ a0Seq_supp hm) hh fun m hm l hl ↦
    ⟨by omega, by simp only [natDist_def, show m ≤ l by omega, ↓reduceIte]; omega⟩

/-- Linearization residual `I - P ∘ L` for the prey equation on high modes `n ≥ 1`. -/
def linErr (h : CosSeq) : CosSeq :=
  mkCosSeq (fun n ↦
    if n = 0 then 0
    else if hn5 : n ≤ 5 then
      cosAt h n - ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) *
        (muR (k + 1) * cosAt h (k + 1) - 4 * cosAt (a0Seq ⋆ highPart h) (k + 1))
    else (4 / muR n) * cosAt (a0Seq ⋆ highPart h) n)
    (by
      have hs_tail : Summable (fun n : ℕ ↦
          |if n = 0 then 0 else if n ≤ 5 then 0
            else (4 / muR n) * cosAt (a0Seq ⋆ highPart h) n|) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
          ((cosSeq_summable_abs (a0Seq ⋆ highPart h)).mul_left (4 / 52))
        split_ifs with hn0 hn5
        · simp
        · simp
        · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h4 : 4 / |muR n| ≤ 4 / 52 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_abs_muR_le_of_six_le (by omega)) (by norm_num)
          exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      refine hs_tail.congr_atTop (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩)
      simp [show n ≠ 0 by omega, show ¬ n ≤ 5 by omega])

private lemma linErr_apply (h : CosSeq) (n : ℕ) :
    cosAt (linErr h) n =
      if n = 0 then 0
      else if hn5 : n ≤ 5 then
        cosAt h n - ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) *
          (muR (k + 1) * cosAt h (k + 1) - 4 * cosAt (a0Seq ⋆ highPart h) (k + 1))
      else (4 / muR n) * cosAt (a0Seq ⋆ highPart h) n := cosAt_mkCosSeq _ _ n

lemma linErr_zero : linErr (0 : CosSeq) = 0 := cosSeq_ext fun n ↦ by
  simp only [linErr_apply, highPart_zero, cosConv_zero_right, cosAt_zero, mul_zero, sub_zero]
  split_ifs <;> simp

lemma linErr_sub (h₁ h₂ : CosSeq) : linErr h₁ - linErr h₂ = linErr (h₁ - h₂) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, linErr_apply]
  split_ifs
  · ring
  · rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← highPart_sub, cosConv_sub_right, cosAt_sub]; ring
  · rw [← highPart_sub, cosConv_sub_right, cosAt_sub]; ring

private lemma linErr_add (h₁ h₂ : CosSeq) : linErr (h₁ + h₂) = linErr h₁ + linErr h₂ := by
  have hsub := linErr_sub (h₁ + h₂) h₂
  simp only [add_sub_cancel_right] at hsub
  simpa [sub_add_cancel] using congrArg (· + linErr h₂) hsub

private lemma linErr_smul (r : ℝ) (h : CosSeq) : linErr (r • h) = r • linErr h := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_smul, linErr_apply, highPart_smul, cosConv_smul_right]
  split_ifs
  · ring
  · rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

private lemma linErr_highPart (h : CosSeq) : linErr (highPart h) = linErr h := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [linErr_apply, highPart_idem]
  split_ifs with hn0 hn5
  · rfl
  · simp [highPart_apply, hn0]
  · rfl

private lemma linErr_cosUnit_apply_eq {j n : ℕ} (hj1 : 1 ≤ j) (_hj10 : j ≤ 10)
    (hn1 : 1 ≤ n) (_hn15 : n ≤ 15) :
    cosAt (linErr (cosUnit j)) n =
      ((linErrColZ j n).1 : ℝ) / ((linErrColZ j n).2 : ℝ) := by
  have hhp : highPart (cosUnit j) = cosUnit j := cosSeq_ext fun m ↦ by
    rw [highPart_apply, cosUnit_apply]; split_ifs <;> first | omega | rfl
  have hconv : ∀ k : ℕ, cosAt (a0Seq ⋆ cosUnit j) k =
      (∑ m ∈ Finset.Icc 1 5, (a0Z m : ℝ) * (convUnitZ m j k : ℝ)) / 400 := by
    intro k
    rw [cosConv_finite_support_eq a0Seq (cosUnit j) (M₁ := 6) (M₂ := j + 1)
      (fun _ hm ↦ a0Seq_supp hm) (fun l hl ↦ by simp [cosUnit_apply, show l ≠ j by omega])]
    have hj_mem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    have hinner : ∀ m ∈ Finset.range 6,
        ∑ l ∈ Finset.range (j + 1), (cosAt a0Seq m * cosAt (cosUnit j) l / 2) *
          ((if m + l = k then (1 : ℝ) else 0) + (if natDist m l = k then (1 : ℝ) else 0)) =
        ((a0Z m : ℝ) * (convUnitZ m j k : ℝ)) / 400 := by
      intro m _
      rw [Finset.sum_eq_single j]
      · simp only [cosUnit_apply, ↓reduceIte, mul_one, a0Seq_apply, convUnitZ_eq]; ring
      · intro l _ hlj; simp [cosUnit_apply, hlj]
      · intro hnot; exact (hnot hj_mem).elim
    rw [Finset.sum_congr rfl hinner, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 6),
      show ((a0Z 0 : ℝ) * (convUnitZ 0 j k : ℝ)) / 400 = 0 by simp [a0Z], zero_add,
      show Finset.Ico 1 6 = Finset.Icc 1 5 by decide, ← Finset.sum_div]
  have hn0 : n ≠ 0 := by omega
  rw [linErr_apply, hhp]; simp only [hn0, ↓reduceIte]
  by_cases hn5 : n ≤ 5
  · simp only [hn5, ↓reduceDIte, linErrColZ]; push_cast
    have hsum_eq : ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) *
          (muR (k + 1) * cosAt (cosUnit j) (k + 1) - 4 * cosAt (a0Seq ⋆ cosUnit j) (k + 1)) =
        (∑ k : Fin 5, (minvZ ⟨n - 1, by omega⟩ k : ℝ) *
          ((if k + 1 = j then (mu3600Z j : ℝ) else 0) -
            36 * ∑ m ∈ Finset.Icc 1 5, (a0Z m : ℝ) * (convUnitZ m j (k + 1) : ℝ))) / 3600000 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cosUnit_apply, hconv (k + 1)]
      by_cases hkj : k + 1 = j
      · have hj5 : j ≤ 5 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hkj).elim, ite_eq_left_iff.mpr fun h ↦ (h hkj).elim,
          ← hkj, muR_eq_mu3600Z (by omega) (by omega), hkj]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hkj h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]; ring
    rw [hsum_eq, cosUnit_apply]; by_cases hnj : n = j <;> simp only [hnj, ↓reduceIte] <;> ring
  · have hn6 : 6 ≤ n := by omega
    obtain ⟨hmu, hcast, hden_ne⟩ := muR_eq_rat_of_six_le hn6
    simp only [hn5, ↓reduceDIte, linErrColZ]; rw [Nat.cast_mul, Nat.cast_ofNat, hcast]; push_cast
    rw [hconv n, hmu]; have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp; ring

private lemma linErr_cosUnit_supp {j n : ℕ} (_hj1 : 1 ≤ j) (_hj10 : j ≤ 10) (hn16 : 16 ≤ n) :
    cosAt (linErr (cosUnit j)) n = 0 := by
  have hhp : highPart (cosUnit j) = cosUnit j := cosSeq_ext fun m ↦ by
    rw [highPart_apply, cosUnit_apply]; split_ifs <;> first | omega | rfl
  rw [linErr_apply, hhp]
  simp only [show n ≠ 0 by omega, ↓reduceIte, show ¬ n ≤ 5 by omega, ↓reduceDIte]
  have hzero : cosAt (a0Seq ⋆ cosUnit j) n = 0 := by
    rw [cosConv_finite_support_eq a0Seq (cosUnit j) (M₁ := 6) (M₂ := j + 1)
      (fun _ hm ↦ a0Seq_supp hm) (fun l hl ↦ by simp [cosUnit_apply, show l ≠ j by omega])]
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_range] at hm hl
    have := natDist_le_max m l
    simp [show m + l ≠ n by omega, show natDist m l ≠ n by omega]
  rw [hzero, mul_zero]

private lemma linErr_cosUnit_norm_le {j : ℕ} (hj1 : 1 ≤ j) (hj10 : j ≤ 10) :
    ‖linErr (cosUnit j)‖ ≤ 17 / 40 := by
  have hjmem := Finset.mem_Icc.mpr ⟨hj1, hj10⟩
  have hle := cosSeq_norm_le_of_ceil (N := 15) (M := 425000) (linErrColZ j)
    (by simp [linErr_apply]) (fun _ hn ↦ linErr_cosUnit_supp hj1 hj10 hn)
    (fun n hn ↦ linErrColZ_den_pos j hjmem n hn)
    (fun n hn ↦ linErr_cosUnit_apply_eq hj1 hj10 (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    (linErrColZ_norm_le j hjmem)
  linarith

private lemma linErr_tail_norm_le {h : CosSeq} (hh : ∀ m, m ≤ 10 → cosAt h m = 0) :
    ‖linErr h‖ ≤ (17 / 40 : ℝ) * ‖h‖ := by
  have hhp : highPart h = h := cosSeq_ext fun m ↦ by
    rw [highPart_apply]
    split_ifs with hm0
    · subst hm0; exact (hh 0 (by omega)).symm
    · rfl
  have hle5 : ∀ n, n ≤ 5 → cosAt (linErr h) n = 0 := fun n hn5 ↦ by
    rw [linErr_apply, hhp]; split_ifs with hn0
    · rfl
    · have h1 := hh n (by omega)
      have hsum : ∑ k : Fin 5, ((minvZ ⟨n - 1, by omega⟩ k : ℝ) / 1000) *
          (muR (k + 1) * cosAt h (k + 1) - 4 * cosAt (a0Seq ⋆ h) (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk1 := hh (k + 1) (by omega)
          have hconv := a0Seq_conv_zero_of_tail hh (n := (k : ℕ) + 1) (by omega)
          simp [hk1, hconv]
      linarith
  rw [cosSeq_norm_eq]
  have hs_abs : Summable (fun n : ℕ ↦ (1 / 13 : ℝ) * |cosAt (a0Seq ⋆ h) n|) :=
    (cosSeq_summable_abs (a0Seq ⋆ h)).mul_left (1 / 13)
  calc ∑' n : ℕ, |cosAt (linErr h) n|
      ≤ ∑' n : ℕ, (1 / 13 : ℝ) * |cosAt (a0Seq ⋆ h) n| := by
        refine (cosSeq_summable_abs (linErr h)).tsum_le_tsum (fun n ↦ ?_) hs_abs
        by_cases hn5 : n ≤ 5
        · rw [hle5 n hn5, abs_zero]; positivity
        · rw [linErr_apply, hhp]
          simp only [show n ≠ 0 by omega, ↓reduceIte, hn5, ↓reduceDIte, abs_mul, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h4 : 4 / |muR n| ≤ 1 / 13 := by
            rw [div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_left (inv_abs_muR_le_of_six_le (by omega))
              (by norm_num)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    _ = (1 / 13 : ℝ) * ‖a0Seq ⋆ h‖ := by rw [_root_.tsum_mul_left, ← cosSeq_norm_eq]
    _ ≤ (1 / 13 : ℝ) * (‖a0Seq‖ * ‖h‖) := by gcongr; exact cosConv_norm_le a0Seq h
    _ = (17 / 100 : ℝ) * ‖h‖ := by rw [a0Seq_norm]; ring
    _ ≤ (17 / 40 : ℝ) * ‖h‖ := by gcongr; norm_num

lemma linErr_norm_le (h : CosSeq) : ‖linErr h‖ ≤ (17 / 40 : ℝ) * ‖h‖ := by
  let hHead : CosSeq := ∑ j ∈ Finset.Icc 1 10, (cosAt h j) • cosUnit j
  let hTail : CosSeq := highPart h - hHead
  have hHead_apply : ∀ n, cosAt hHead n = if 1 ≤ n ∧ n ≤ 10 then cosAt h n else 0 := fun n ↦ by
    dsimp [hHead]; rw [cosAt_sum]
    by_cases hn : 1 ≤ n ∧ n ≤ 10
    · rw [Finset.sum_eq_single n]
      · simp [cosUnit_apply, hn]
      · intro j _ hjn; simp [cosUnit_apply, show n ≠ j by omega]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr hn)).elim
    · rw [ite_eq_right_iff.mpr fun h1 ↦ (hn h1).elim]
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [cosUnit_apply, show n ≠ j from fun hnj ↦ hn (hnj ▸ Finset.mem_Icc.mp hj)]
  have hTail_supp : ∀ m, m ≤ 10 → cosAt hTail m = 0 := fun m hm10 ↦ by
    simp only [hTail, cosAt_sub, highPart_apply, hHead_apply]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp [hm0, show 1 ≤ m by omega, hm10]
  have hdecomp : linErr h =
      (∑ j ∈ Finset.Icc 1 10, (cosAt h j) • linErr (cosUnit j)) + linErr hTail := by
    have hh : linErr h = linErr (hHead + hTail) := by
      have h_eq : highPart (hHead + hTail) = highPart h := cosSeq_ext fun n ↦ by
        simp only [highPart_apply, hTail, cosAt_add, cosAt_sub]; split_ifs <;> ring
      rw [← linErr_highPart h, ← linErr_highPart (hHead + hTail), h_eq]
    rw [hh, linErr_add]; congr 1
    dsimp [hHead]; induction (Finset.Icc 1 10) using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, linErr_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, linErr_add, linErr_smul, ih]
  have hHead_norm : ‖hHead‖ = ∑ j ∈ Finset.Icc 1 10, |cosAt h j| := by
    rw [cosSeq_norm_eq_Icc (N := 10) hHead (by simp [hHead_apply]) (fun n hn ↦ by
      rw [hHead_apply]; split_ifs with h1 <;> [omega; rfl])]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; simp [hHead_apply, hj.1, hj.2]
  have hnorm_sum : ‖hHead‖ + ‖hTail‖ ≤ ‖h‖ := by
    have hsplit := (cosSeq_summable_abs hTail).sum_add_tsum_compl (s := Finset.range 11)
    have hh_split := (cosSeq_summable_abs h).sum_add_tsum_compl (s := Finset.range 11)
    have h0_tail : ∑ n ∈ Finset.range 11, |cosAt hTail n| = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_range] at hn; rw [hTail_supp n (by omega), abs_zero]
    have htail_eq : ∑' x : ↑(Finset.range 11 : Set ℕ)ᶜ, |cosAt hTail x| =
        ∑' x : ↑(Finset.range 11 : Set ℕ)ᶜ, |cosAt h x| := by
      refine tsum_congr fun ⟨n, hn⟩ ↦ ?_
      rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hn
      simp [hTail, highPart_apply, hHead_apply, show n ≠ 0 by omega,
        show ¬ (1 ≤ n ∧ n ≤ 10) by omega]
    have hrange : ∑ n ∈ Finset.range 11, |cosAt h n| =
        |cosAt h 0| + ∑ j ∈ Finset.Icc 1 10, |cosAt h j| := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 11),
        show Finset.Ico 1 11 = Finset.Icc 1 10 by decide]
    have hTail_norm : ‖hTail‖ =
        (∑' n : ℕ, |cosAt h n|) - |cosAt h 0| - ∑ j ∈ Finset.Icc 1 10, |cosAt h j| := by
      rw [cosSeq_norm_eq, ← hsplit, h0_tail, zero_add, htail_eq]; linarith [hh_split, hrange]
    rw [hHead_norm, hTail_norm, cosSeq_norm_eq]; linarith [abs_nonneg (cosAt h 0)]
  calc ‖linErr h‖
      = ‖(∑ j ∈ Finset.Icc 1 10, (cosAt h j) • linErr (cosUnit j)) + linErr hTail‖ := by
        rw [hdecomp]
    _ ≤ ‖∑ j ∈ Finset.Icc 1 10, (cosAt h j) • linErr (cosUnit j)‖ + ‖linErr hTail‖ :=
        norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.Icc 1 10, ‖(cosAt h j) • linErr (cosUnit j)‖) + (17 / 40 : ℝ) * ‖hTail‖ := by
        gcongr
        · exact norm_sum_le _ _
        · exact linErr_tail_norm_le hTail_supp
    _ ≤ (∑ j ∈ Finset.Icc 1 10, |cosAt h j| * (17 / 40 : ℝ)) + (17 / 40 : ℝ) * ‖hTail‖ := by
        gcongr with j hj
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (linErr_cosUnit_norm_le (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2) (abs_nonneg _)
    _ = (17 / 40 : ℝ) * (‖hHead‖ + ‖hTail‖) := by rw [hHead_norm, ← Finset.sum_mul]; ring
    _ ≤ (17 / 40 : ℝ) * ‖h‖ := mul_le_mul_of_nonneg_left hnorm_sum (by norm_num)

lemma eq_linErr_sub_applyP_modes {z h rhs1 : CosSeq} (hh : h = highPart z)
    (heq : h = linErr z - applyP rhs1) {n : ℕ} (hn1 : 1 ≤ n) :
    muR n * cosAt h n - 4 * cosAt (a0Seq ⋆ h) n + cosAt rhs1 n = 0 := by
  have hlin_h : linErr z = linErr h := by rw [hh, linErr_highPart]
  have hhp_idem : highPart h = h := by rw [hh, highPart_idem]
  have h_mode_ge6 : ∀ {m : ℕ}, 6 ≤ m →
      muR m * cosAt h m - 4 * cosAt (a0Seq ⋆ h) m + cosAt rhs1 m = 0 := by
    intro m hm6
    have hm_eq := congrArg (fun c : CosSeq ↦ cosAt c m) heq
    rw [cosAt_sub, linErr_apply, applyP_apply, ← hh] at hm_eq
    simp only [show m ≠ 0 by omega, ↓reduceIte, show ¬ m ≤ 5 by omega, ↓reduceDIte] at hm_eq
    have hmu_ne : muR m ≠ 0 := muR_ne_zero_of_six_le hm6
    field_simp [hmu_ne] at hm_eq
    linarith
  let w : CosSeq := mkCosSeq
    (fun m ↦ if m = 0 then 0 else muR m * cosAt h m - 4 * cosAt (a0Seq ⋆ h) m + cosAt rhs1 m)
    (summable_abs_of_finite_support (N := 6) fun m hm ↦ by
      simp only [show m ≠ 0 by omega, ↓reduceIte]; exact h_mode_ge6 hm)
  have haw : applyP w = 0 := by
    refine cosSeq_ext fun m ↦ ?_
    rw [cosAt_zero, applyP_apply]
    split_ifs with hm0 hm5
    · rfl
    · have hlm : cosAt (linErr z) m = cosAt h m - ∑ k : Fin 5,
          ((minvZ ⟨m - 1, by omega⟩ k : ℝ) / 1000) *
            (muR (k + 1) * cosAt h (k + 1) - 4 * cosAt (a0Seq ⋆ h) (k + 1)) := by
        rw [hlin_h, linErr_apply]
        simp only [hm0, ↓reduceIte, hm5, ↓reduceDIte, hhp_idem]
      have hapm : cosAt (applyP rhs1) m = ∑ k : Fin 5,
          ((minvZ ⟨m - 1, by omega⟩ k : ℝ) / 1000) * cosAt rhs1 (k + 1) := by
        rw [applyP_apply]; simp only [hm0, ↓reduceIte, hm5, ↓reduceDIte]
      have hhm : cosAt h m = cosAt (linErr z) m - cosAt (applyP rhs1) m := by
        rw [← cosAt_sub, ← heq]
      have hw_eq : ∑ k : Fin 5, ((minvZ ⟨m - 1, by omega⟩ k : ℝ) / 1000) * cosAt w (k + 1) =
          ∑ k : Fin 5, ((minvZ ⟨m - 1, by omega⟩ k : ℝ) / 1000) *
            (muR (k + 1) * cosAt h (k + 1) - 4 * cosAt (a0Seq ⋆ h) (k + 1)) +
          ∑ k : Fin 5, ((minvZ ⟨m - 1, by omega⟩ k : ℝ) / 1000) * cosAt rhs1 (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w, cosAt_mkCosSeq, show (k : ℕ) + 1 ≠ 0 by omega, ↓reduceIte]; ring
      linarith
    · have hm6 : 6 ≤ m := by omega
      simp [w, cosAt_mkCosSeq, hm0, h_mode_ge6 hm6]
  have hw0_eq : w = 0 := applyP_injective (by simp [w, cosAt_mkCosSeq]) haw
  simpa [w, cosAt_mkCosSeq, show n ≠ 0 by omega] using congrArg (fun c : CosSeq ↦ cosAt c n) hw0_eq

/-! ### 3. Residual Estimates on `F0a0Seq` and `paSeq` -/

private lemma a0Seq_conv_range6_apply (c : CosSeq) (hc : ∀ l, 6 ≤ l → cosAt c l = 0) (n : ℕ) :
    cosAt (a0Seq ⋆ c) n = (∑ m ∈ Finset.Icc 1 5, ∑ l ∈ Finset.range 6,
      (a0Z m : ℝ) * cosAt c l * (convUnitZ m l n : ℝ)) / 400 := by
  rw [cosConv_finite_support_eq a0Seq c (M₁ := 6) (M₂ := 6) (fun _ hm ↦ a0Seq_supp hm) hc]
  have hset : Finset.range 6 = insert 0 (Finset.Icc 1 5) := by decide
  nth_rw 1 [hset]
  rw [Finset.sum_insert (by decide), a0Seq_zero]
  simp only [zero_mul, zero_div, zero_add, Finset.sum_const_zero]
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [a0Seq_apply, convUnitZ_eq]; ring

private lemma a0Seq_conv_self_supp {n : ℕ} (hn11 : 11 ≤ n) : cosAt (a0Seq ⋆ a0Seq) n = 0 := by
  rw [cosConv_finite_support_eq a0Seq a0Seq (M₁ := 6) (M₂ := 6)
    (fun _ hm ↦ a0Seq_supp hm) (fun _ hl ↦ a0Seq_supp hl)]
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.mem_range] at hm hl
  have := natDist_le_max m l
  simp [show m + l ≠ n by omega, show natDist m l ≠ n by omega]

/-- Quadratic residual `L(a₀) - 2 a₀ ⋆ a₀` on modes `n ≥ 1`. -/
def F0a0Seq : CosSeq :=
  mkCosSeq (fun n ↦ if n = 0 then 0 else muR n * cosAt a0Seq n - 2 * cosAt (a0Seq ⋆ a0Seq) n)
    (summable_abs_of_finite_support (N := 11) fun n hn ↦ by
      simp only [show n ≠ 0 by omega, ↓reduceIte, a0Seq_supp (by omega : 6 ≤ n), mul_zero,
        a0Seq_conv_self_supp hn, sub_self])

lemma F0a0Seq_apply (n : ℕ) :
    cosAt F0a0Seq n =
      if n = 0 then 0 else muR n * cosAt a0Seq n - 2 * cosAt (a0Seq ⋆ a0Seq) n :=
  cosAt_mkCosSeq _ _ n

private lemma a0Seq_conv_self_apply (n : ℕ) :
    cosAt (a0Seq ⋆ a0Seq) n = (a0SqZ n : ℝ) / 80000 := by
  rw [a0Seq_conv_range6_apply a0Seq (fun _ hl ↦ a0Seq_supp hl) n, a0SqZ]
  have hset : Finset.range 6 = insert 0 (Finset.Icc 1 5) := by decide
  have hcongr : ∀ m ∈ Finset.Icc 1 5, ∑ l ∈ Finset.range 6,
      (a0Z m : ℝ) * cosAt a0Seq l * (convUnitZ m l n : ℝ) =
      (∑ l ∈ Finset.Icc 1 5, (a0Z m : ℝ) * (a0Z l : ℝ) * (convUnitZ m l n : ℝ)) / 200 := by
    intro m _
    rw [hset, Finset.sum_insert (by decide), a0Seq_zero, mul_zero, zero_mul, zero_add,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [a0Seq_apply]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]; push_cast; ring

private lemma applyP_F0a0Seq_supp {n : ℕ} (hn11 : 11 ≤ n) : cosAt (applyP F0a0Seq) n = 0 := by
  rw [applyP_apply]
  simp [show n ≠ 0 by omega, show ¬ n ≤ 5 by omega, F0a0Seq_apply, a0Seq_supp (by omega : 6 ≤ n),
    a0Seq_conv_self_supp hn11]

private lemma applyP_F0a0Seq_apply_eq {n : ℕ} (hn1 : 1 ≤ n) (_hn10 : n ≤ 10) :
    cosAt (applyP F0a0Seq) n = ((F0a0ApplyPZ n).1 : ℝ) / ((F0a0ApplyPZ n).2 : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [applyP_apply]; simp only [hn0, ↓reduceIte]
  by_cases hn5 : n ≤ 5
  · simp only [hn5, ↓reduceDIte, F0a0ApplyPZ]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (k : ℕ) + 1 ≠ 0 := by omega
    rw [F0a0Seq_apply, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
      muR_eq_mu3600Z (by omega) (by omega), a0Seq_apply, a0Seq_conv_self_apply]
    ring
  · have hn6 : 6 ≤ n := by omega
    obtain ⟨hmu, hcast, hden_ne⟩ := muR_eq_rat_of_six_le hn6
    simp only [hn5, ↓reduceDIte, F0a0ApplyPZ]; rw [Nat.cast_mul, Nat.cast_ofNat, hcast]; push_cast
    rw [F0a0Seq_apply, ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim, a0Seq_supp (by omega),
      mul_zero, zero_sub, a0Seq_conv_self_apply, hmu]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp; ring

lemma applyP_F0a0Seq_norm_le : ‖applyP F0a0Seq‖ ≤ 39 / 10000 := by
  have hle := cosSeq_norm_le_of_ceil (N := 10) (M := 3900) F0a0ApplyPZ
    (by simp [applyP_apply]) (fun _ hn ↦ applyP_F0a0Seq_supp hn)
    F0a0ApplyPZ_den_pos
    (fun n hn ↦ applyP_F0a0Seq_apply_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    F0a0ApplyPZ_norm_le
  linarith

lemma applyP_a0Seq_norm : ‖applyP a0Seq‖ = 218095 / 200000 := by
  have hsupp : ∀ n, 6 ≤ n → cosAt (applyP a0Seq) n = 0 := fun n hn6 ↦ by
    rw [applyP_apply]; simp [show n ≠ 0 by omega, show ¬ n ≤ 5 by omega, a0Seq_supp hn6]
  rw [cosSeq_norm_eq_Icc (applyP a0Seq) (by simp [applyP_apply]) hsupp]
  have hsum : ∑ n ∈ Finset.Icc 1 5, |cosAt (applyP a0Seq) n| =
      (∑ n ∈ Finset.Icc 1 5, ((a0ApplyPZ n).natAbs : ℝ)) / 200000 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 := (Finset.mem_Icc.mp hn).1; have hn5 := (Finset.mem_Icc.mp hn).2
    have heq : cosAt (applyP a0Seq) n = (a0ApplyPZ n : ℝ) / 200000 := by
      rw [applyP_apply]
      simp only [show n ≠ 0 by omega, ↓reduceIte, hn5, ↓reduceDIte, a0ApplyPZ, hn1, a0Seq_apply]
      push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 200000), natAbs_cast_real]
  have hq : ∑ n ∈ Finset.Icc 1 5, ((a0ApplyPZ n).natAbs : ℝ) = 218095 := by
    exact_mod_cast a0ApplyPZ_norm_eq
  rw [hsum, hq]

/-- Leading quadratic product `a₀ ⋆ Ψ₀` appearing in the predator remainder `R₂`. -/
def paSeq : CosSeq := a0Seq ⋆ Psi0Seq

lemma paSeq_def : paSeq = a0Seq ⋆ Psi0Seq := by rfl

private lemma paSeq_apply_eq (n : ℕ) : cosAt paSeq n = (paZ n : ℝ) / 4000000 := by
  rw [paSeq, a0Seq_conv_range6_apply Psi0Seq (fun _ hl ↦ Psi0Seq_supp hl) n, paZ]
  have hcongr : ∀ m ∈ Finset.Icc 1 5, ∑ l ∈ Finset.range 6,
      (a0Z m : ℝ) * cosAt Psi0Seq l * (convUnitZ m l n : ℝ) =
      (∑ l ∈ Finset.range 6, (a0Z m : ℝ) * (psi0Z l : ℝ) * (convUnitZ m l n : ℝ)) / 10000 := by
    intro m _; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Psi0Seq_apply]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]; push_cast; ring

private lemma paSeq_supp {n : ℕ} (hn11 : 11 ≤ n) : cosAt paSeq n = 0 := by
  rw [paSeq_apply_eq]
  have h0 : paZ n = 0 := Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun l hl ↦ by
    rw [Finset.mem_Icc] at hm; rw [Finset.mem_range] at hl
    have := natDist_le_max m l
    simp [convUnitZ, show m + l ≠ n by omega, show (if m ≤ l then l - m else m - l) ≠ n
      from by rw [← natDist_def]; omega]
  simp [h0]

lemma paSeq_zero : cosAt paSeq 0 = (28741689 / 4000000 : ℝ) := by
  rw [paSeq_apply_eq, show (paZ 0 : ℝ) = 28741689 by exact_mod_cast paZ_zero_eq]

lemma paSeq_norm_eq : ‖paSeq‖ = 179041824 / 4000000 := by
  rw [cosSeq_norm_eq_sum paSeq (N := 11) (fun _ hn ↦ paSeq_supp hn)]
  have hsum : ∑ n ∈ Finset.range 11, |cosAt paSeq n| =
      (∑ n ∈ Finset.range 11, (Int.natAbs (paZ n) : ℝ)) / 4000000 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [paSeq_apply_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4000000), natAbs_cast_real]
  have hq : ∑ n ∈ Finset.range 11, (Int.natAbs (paZ n) : ℝ) = 179041824 := by
    exact_mod_cast paZ_norm_eq
  rw [hsum, hq]

private lemma applyP_op4_pa_tau4_supp {n : ℕ} (hn11 : 11 ≤ n) :
    cosAt (applyP (op4 (τR ^ 4 • paSeq))) n = 0 := by
  rw [applyP_apply]
  simp [show n ≠ 0 by omega, show ¬ n ≤ 5 by omega, op4_apply, cosAt_smul, paSeq_supp hn11]

private lemma applyP_op4_pa_tau4_apply_eq {n : ℕ} (hn1 : 1 ≤ n) (_hn10 : n ≤ 10) :
    cosAt (applyP (op4 (τR ^ 4 • paSeq))) n =
      ((op4PaApplyPZ n).1 : ℝ) / ((op4PaApplyPZ n).2 : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [applyP_apply]; simp only [hn0, ↓reduceIte]
  by_cases hn5 : n ≤ 5
  · simp only [hn5, ↓reduceDIte, op4PaApplyPZ]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (k : ℕ) + 1 ≠ 0 := by omega
    rw [op4_apply, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, cosAt_smul, paSeq_apply_eq, τR]
    fin_cases k <;> simp [mul3600DivSq] <;> ring
  · have hn6 : 6 ≤ n := by omega
    obtain ⟨hmu, hcast, hden_ne⟩ := muR_eq_rat_of_six_le hn6
    simp only [hn5, ↓reduceDIte, op4PaApplyPZ]; rw [Nat.cast_mul, Nat.cast_ofNat, hcast]; push_cast
    rw [op4_apply, ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim, cosAt_smul, paSeq_apply_eq, τR, hmu]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp; ring

lemma applyP_op4_pa_tau4_norm_le :
    ‖applyP (op4 (τR ^ 4 • paSeq))‖ ≤ 45 / 10000 := by
  have hle := cosSeq_norm_le_of_ceil (N := 10) (M := 4500) op4PaApplyPZ
    (by simp [applyP_apply]) (fun _ hn ↦ applyP_op4_pa_tau4_supp hn)
    op4PaApplyPZ_den_pos
    (fun n hn ↦ applyP_op4_pa_tau4_apply_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    op4PaApplyPZ_norm_le
  linarith

/-! ### 4. Contraction Mapping on `(CosSeq)³` and Fixed-Point Verification -/

/-- Product Banach space `(δΦ, δΨ, δQ)` for the fixed-point iteration. -/
abbrev StateSpace : Type := CosSeq × CosSeq × CosSeq

/-- Contraction ball radius `7 / 200` around `0 : StateSpace`. -/
def rBall : ℝ := 7 / 200

lemma rBall_def : rBall = 7 / 200 := by rfl

private lemma state_norm_le {z : StateSpace} {r : ℝ} (h1 : ‖z.1‖ ≤ r) (h2 : ‖z.2.1‖ ≤ r)
    (h3 : ‖z.2.2‖ ≤ r) : ‖z‖ ≤ r :=
  max_le h1 (max_le h2 h3)

lemma state_bounds_of_mem {z : StateSpace} (hz : z ∈ closedBall (0 : StateSpace) rBall) :
    ‖z.1‖ ≤ rBall ∧ ‖z.2.1‖ ≤ rBall ∧ ‖z.2.2‖ ≤ rBall := by
  rw [mem_closedBall_zero_iff] at hz
  exact ⟨(le_max_left _ _).trans hz, (le_max_left _ _).trans ((le_max_right _ _).trans hz),
    (le_max_right _ _).trans ((le_max_right _ _).trans hz)⟩

private lemma state_diff_bounds (z₁ z₂ : StateSpace) :
    ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ ∧ ‖z₁.2.1 - z₂.2.1‖ ≤ ‖z₁ - z₂‖ ∧
      ‖z₁.2.2 - z₂.2.2‖ ≤ ‖z₁ - z₂‖ :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Prey profile `Φ(z) = Φ₀ + δΦ`. -/
def statePhi (z : StateSpace) : CosSeq := Phi0Seq + z.1

lemma statePhi_def (z : StateSpace) : statePhi z = Phi0Seq + z.1 := by rfl

lemma statePhi_eq (z : StateSpace) :
    statePhi z = -(cosUnit 0) + (a0Seq + z.1) := cosSeq_ext fun _ ↦ by
  simp only [statePhi_def, Phi0Seq_def, cosAt_add, cosAt_neg]; ring

/-- Predator profile `Ψ(z) = Ψ₀ + 22 δΨ`. -/
def statePsi (z : StateSpace) : CosSeq := Psi0Seq + (22 : ℝ) • z.2.1

lemma statePsi_def (z : StateSpace) : statePsi z = Psi0Seq + (22 : ℝ) • z.2.1 := by rfl

/-- Denominator-inverse perturbation `Q(z) = Q₀ + 2 δQ`. -/
def stateQ (z : StateSpace) : CosSeq := Q0Seq + (2 : ℝ) • z.2.2

lemma stateQ_def (z : StateSpace) : stateQ z = Q0Seq + (2 : ℝ) • z.2.2 := by rfl

/-- Rescaled denominator perturbation `H(z) = (Φ - 1) + τ⁶ (1 + τ⁴ Ψ)`. -/
def stateH (z : StateSpace) : CosSeq :=
  (statePhi z - cosUnit 0) + (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z)

lemma stateH_def (z : StateSpace) :
    stateH z = (statePhi z - cosUnit 0) + (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) := by rfl

/-- Higher-order remainder `R₁(z)` in the prey steady-state equation. -/
def remR1 (z : StateSpace) : CosSeq :=
  -((1 / 2 : ℝ) * τR ^ 6) • stateQ z -
    (τR ^ 10) • ((4 : ℝ) • ((statePhi z ⋆ statePhi z) ⋆ statePhi z) +
      statePhi z ⋆ statePsi z + (1 / 2 : ℝ) • (stateQ z ⋆ statePsi z)) -
    (τR ^ 16) • (statePhi z ⋆ stateQ z) -
    (τR ^ 20) • ((statePhi z ⋆ stateQ z) ⋆ statePsi z)

lemma remR1_def (z : StateSpace) :
    remR1 z = -((1 / 2 : ℝ) * τR ^ 6) • stateQ z -
      (τR ^ 10) • ((4 : ℝ) • ((statePhi z ⋆ statePhi z) ⋆ statePhi z) +
        statePhi z ⋆ statePsi z + (1 / 2 : ℝ) • (stateQ z ⋆ statePsi z)) -
      (τR ^ 16) • (statePhi z ⋆ stateQ z) -
      (τR ^ 20) • ((statePhi z ⋆ stateQ z) ⋆ statePsi z) := by rfl

/-- Higher-order remainder `R₂(z)` in the predator steady-state equation. -/
def remR2 (z : StateSpace) : CosSeq :=
  -(τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
    (τR ^ 10) • (stateH z ⋆ stateQ z) +
    (τR ^ 4) • ((a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2) ⋆ statePsi z) +
    (2 * τR ^ 10) • (statePhi z ⋆ stateQ z) +
    (2 * τR ^ 14) • ((statePhi z ⋆ stateQ z) ⋆ statePsi z)

lemma remR2_def (z : StateSpace) :
    remR2 z = -(τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
      (τR ^ 10) • (stateH z ⋆ stateQ z) +
      (τR ^ 4) • ((a0Seq + (2 : ℝ) • z.1 + (2 : ℝ) • z.2.2) ⋆ statePsi z) +
      (2 * τR ^ 10) • (statePhi z ⋆ stateQ z) +
      (2 * τR ^ 14) • ((statePhi z ⋆ stateQ z) ⋆ statePsi z) := by rfl

/-- Zero-mode prey update `-(R₂(z))₀`. -/
def nextDa0 (z : StateSpace) : ℝ := -(cosAt (remR2 z) 0)

lemma nextDa0_def (z : StateSpace) : nextDa0 z = -(cosAt (remR2 z) 0) := by rfl

/-- High-mode prey update `linErr(δΦ) - applyP(rhs₁(z))`. -/
def nextDPhiHigh (z : StateSpace) : CosSeq :=
  let dPhih := highPart z.1
  let rhs1 := F0a0Seq - (2 : ℝ) • highPart (dPhih ⋆ dPhih) -
    (4 * nextDa0 z) • (a0Seq + dPhih) + highPart (remR1 z) - op4 (remR2 z)
  linErr z.1 - applyP rhs1

lemma nextDPhiHigh_def (z : StateSpace) :
    nextDPhiHigh z = linErr z.1 - applyP (F0a0Seq -
      (2 : ℝ) • highPart (highPart z.1 ⋆ highPart z.1) -
      (4 * nextDa0 z) • (a0Seq + highPart z.1) + highPart (remR1 z) - op4 (remR2 z)) := by rfl

lemma nextDPhiHigh_zero_apply (z : StateSpace) : cosAt (nextDPhiHigh z) 0 = 0 := by
  simp [nextDPhiHigh_def, cosAt_sub, linErr_apply, applyP_apply]

/-- Full prey component of `mapT`. -/
def nextDPhi (z : StateSpace) : CosSeq := (nextDa0 z) • cosUnit 0 + nextDPhiHigh z

lemma nextDPhi_def (z : StateSpace) :
    nextDPhi z = (nextDa0 z) • cosUnit 0 + nextDPhiHigh z := by rfl

/-- Predator component of `mapT`. -/
def nextDPsi (z : StateSpace) : CosSeq :=
  let aNew := a0Seq + nextDPhi z
  let psi0New : ℝ :=
    -4 + 8 * nextDa0 z - 4 * cosAt (aNew ⋆ aNew) 0 + 2 * cosAt (remR1 z) 0
  (1 / 22 : ℝ) • ((psi0New - cosAt Psi0Seq 0) • cosUnit 0 + (2 : ℝ) • op4 (nextDPhi z + remR2 z))

lemma nextDPsi_def (z : StateSpace) :
    nextDPsi z = (1 / 22 : ℝ) • (((-4 + 8 * nextDa0 z -
      4 * cosAt ((a0Seq + nextDPhi z) ⋆ (a0Seq + nextDPhi z)) 0 +
      2 * cosAt (remR1 z) 0) - cosAt Psi0Seq 0) • cosUnit 0 +
      (2 : ℝ) • op4 (nextDPhi z + remR2 z)) := by rfl

/-- Denominator-inverse component of `mapT`. -/
def nextDQ (z : StateSpace) : CosSeq :=
  (1 / 2 : ℝ) • (-z.1 - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
    (τR ^ 10) • (stateH z ⋆ stateQ z))

lemma nextDQ_def (z : StateSpace) :
    nextDQ z = (1 / 2 : ℝ) • (-z.1 - (τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z) -
      (τR ^ 10) • (stateH z ⋆ stateQ z)) := by rfl

/-- Contraction operator `T(z) = (nextDPhi z, nextDPsi z, nextDQ z)` on `StateSpace`. -/
def mapT (z : StateSpace) : StateSpace := (nextDPhi z, nextDPsi z, nextDQ z)

lemma mapT_def (z : StateSpace) : mapT z = (nextDPhi z, nextDPsi z, nextDQ z) := by rfl

lemma state_norm_bounds {z : StateSpace} (hz : z ∈ closedBall (0 : StateSpace) rBall) :
    ‖statePhi z‖ ≤ 325 / 100 ∧ ‖statePsi z‖ ≤ 211 / 10 ∧
      ‖stateQ z‖ ≤ 43 / 10 ∧ ‖stateH z‖ ≤ 426 / 100 := by
  obtain ⟨h1, h2, h3⟩ := state_bounds_of_mem hz
  have hP : ‖statePhi z‖ ≤ 325 / 100 := by
    calc ‖Phi0Seq + z.1‖ ≤ ‖Phi0Seq‖ + ‖z.1‖ := norm_add_le _ _
      _ ≤ 321 / 100 + rBall := by rw [Phi0Seq_norm]; gcongr
      _ ≤ 325 / 100 := by norm_num [rBall]
  have hS : ‖statePsi z‖ ≤ 211 / 10 := by
    calc ‖Psi0Seq + (22 : ℝ) • z.2.1‖ ≤ ‖Psi0Seq‖ + ‖(22 : ℝ) • z.2.1‖ := norm_add_le _ _
      _ ≤ 25317 / 1250 + 22 * rBall := by
        rw [Psi0Seq_norm]; exact add_le_add le_rfl (norm_smul_le_of_nonneg (by norm_num) h2)
      _ ≤ 211 / 10 := by norm_num [rBall]
  have hQ : ‖stateQ z‖ ≤ 43 / 10 := by
    calc ‖Q0Seq + (2 : ℝ) • z.2.2‖ ≤ ‖Q0Seq‖ + ‖(2 : ℝ) • z.2.2‖ := norm_add_le _ _
      _ ≤ 421 / 100 + 2 * rBall := by
        rw [Q0Seq_norm]; exact add_le_add le_rfl (norm_smul_le_of_nonneg (by norm_num) h3)
      _ ≤ 43 / 10 := by norm_num [rBall]
  have hH : ‖stateH z‖ ≤ 426 / 100 := by
    have hPe : ‖statePhi z - cosUnit 0‖ ≤ 425 / 100 :=
      (norm_sub_le _ _).trans (by rw [cosUnit_norm]; linarith)
    have h1s : ‖cosUnit 0 + (τR ^ 4) • statePsi z‖ ≤ 11 / 10 := by
      refine (norm_add_le _ _).trans ?_
      rw [cosUnit_norm, norm_smul_pos (τR_pow_nonneg 4), τR]; linarith
    have htail : ‖(τR ^ 6) • (cosUnit 0 + (τR ^ 4) • statePsi z)‖ ≤ 1 / 100000 :=
      (norm_smul_le_of_nonneg (τR_pow_nonneg 6) h1s).trans (by rw [τR]; norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  exact ⟨hP, hS, hQ, hH⟩

lemma state_lip_bounds (z₁ z₂ : StateSpace) :
    ‖statePhi z₁ - statePhi z₂‖ ≤ ‖z₁ - z₂‖ ∧
      ‖statePsi z₁ - statePsi z₂‖ ≤ 22 * ‖z₁ - z₂‖ ∧
      ‖stateQ z₁ - stateQ z₂‖ ≤ 2 * ‖z₁ - z₂‖ ∧
      ‖stateH z₁ - stateH z₂‖ ≤ (11 / 10 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨hd1, hd2, hd3⟩ := state_diff_bounds z₁ z₂
  have hP : ‖statePhi z₁ - statePhi z₂‖ ≤ ‖z₁ - z₂‖ :=
    (show statePhi z₁ - statePhi z₂ = z₁.1 - z₂.1 from
      cosSeq_ext fun _ ↦ by simp [statePhi]) ▸ hd1
  have hS : ‖statePsi z₁ - statePsi z₂‖ ≤ 22 * ‖z₁ - z₂‖ :=
    (show statePsi z₁ - statePsi z₂ = (22 : ℝ) • (z₁.2.1 - z₂.2.1) from
      cosSeq_ext fun _ ↦ by simp [statePsi]; ring) ▸ norm_smul_le_of_nonneg (by norm_num) hd2
  have hQ : ‖stateQ z₁ - stateQ z₂‖ ≤ 2 * ‖z₁ - z₂‖ :=
    (show stateQ z₁ - stateQ z₂ = (2 : ℝ) • (z₁.2.2 - z₂.2.2) from
      cosSeq_ext fun _ ↦ by simp [stateQ]; ring) ▸ norm_smul_le_of_nonneg (by norm_num) hd3
  have hH : ‖stateH z₁ - stateH z₂‖ ≤ (11 / 10 : ℝ) * ‖z₁ - z₂‖ := by
    rw [show stateH z₁ - stateH z₂ =
        (statePhi z₁ - statePhi z₂) + (τR ^ 10) • (statePsi z₁ - statePsi z₂) from
      cosSeq_ext fun _ ↦ by simp [stateH, statePsi]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_pos (τR_pow_nonneg 10), τR]; nlinarith [norm_nonneg (z₁ - z₂)]
  exact ⟨hP, hS, hQ, hH⟩

lemma remR1_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖remR1 z₁ - remR1 z₂‖ ≤ (1 / 10000 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨hP₁, hS₁, hQ₁, _⟩ := state_norm_bounds hz₁
  obtain ⟨hP₂, hS₂, hQ₂, _⟩ := state_norm_bounds hz₂
  obtain ⟨hd1, hd2, hd3, _⟩ := state_lip_bounds z₁ z₂
  let d := ‖z₁ - z₂‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hPsq : ‖statePhi z₁ ⋆ statePhi z₁ - statePhi z₂ ⋆ statePhi z₂‖ ≤ (65 / 10 : ℝ) * d :=
    (cosConv_sub_norm_le hd1 hd1 hP₂ hP₁).trans (by nlinarith)
  have hP2 : ‖statePhi z₂ ⋆ statePhi z₂‖ ≤ (325 / 100) * (325 / 100) :=
    (cosConv_norm_le _ _).trans (mul_le_mul hP₂ hP₂ (norm_nonneg _) (by norm_num))
  have hPcube : ‖(statePhi z₁ ⋆ statePhi z₁) ⋆ statePhi z₁ -
      (statePhi z₂ ⋆ statePhi z₂) ⋆ statePhi z₂‖ ≤ 32 * d :=
    (cosConv_sub_norm_le hPsq hd1 hP2 hP₁).trans (by nlinarith)
  have hPS : ‖statePhi z₁ ⋆ statePsi z₁ - statePhi z₂ ⋆ statePsi z₂‖ ≤ 93 * d :=
    (cosConv_sub_norm_le hd1 hd2 hP₂ hS₁).trans (by nlinarith)
  have hQS : ‖stateQ z₁ ⋆ statePsi z₁ - stateQ z₂ ⋆ statePsi z₂‖ ≤ 137 * d :=
    (cosConv_sub_norm_le hd3 hd2 hQ₂ hS₁).trans (by nlinarith)
  have hPQ : ‖statePhi z₁ ⋆ stateQ z₁ - statePhi z₂ ⋆ stateQ z₂‖ ≤ 11 * d :=
    (cosConv_sub_norm_le hd1 hd3 hP₂ hQ₁).trans (by nlinarith)
  have hPQ2 : ‖statePhi z₂ ⋆ stateQ z₂‖ ≤ (325 / 100) * (43 / 10) :=
    (cosConv_norm_le _ _).trans (mul_le_mul hP₂ hQ₂ (norm_nonneg _) (by norm_num))
  have hPQS : ‖(statePhi z₁ ⋆ stateQ z₁) ⋆ statePsi z₁ -
      (statePhi z₂ ⋆ stateQ z₂) ⋆ statePsi z₂‖ ≤ 540 * d :=
    (cosConv_sub_norm_le hPQ hd2 hPQ2 hS₁).trans (by nlinarith)
  let t1 := -((1 / 2 : ℝ) * τR ^ 6) • (stateQ z₁ - stateQ z₂)
  let t2 := -((τR ^ 10) • ((4 : ℝ) • ((statePhi z₁ ⋆ statePhi z₁) ⋆ statePhi z₁ -
      (statePhi z₂ ⋆ statePhi z₂) ⋆ statePhi z₂) +
      (statePhi z₁ ⋆ statePsi z₁ - statePhi z₂ ⋆ statePsi z₂) +
      (1 / 2 : ℝ) • (stateQ z₁ ⋆ statePsi z₁ - stateQ z₂ ⋆ statePsi z₂)))
  let t3 := -((τR ^ 16) • (statePhi z₁ ⋆ stateQ z₁ - statePhi z₂ ⋆ stateQ z₂))
  let t4 := -((τR ^ 20) • ((statePhi z₁ ⋆ stateQ z₁) ⋆ statePsi z₁ -
      (statePhi z₂ ⋆ stateQ z₂) ⋆ statePsi z₂))
  have hsub : remR1 z₁ - remR1 z₂ = t1 + t2 + t3 + t4 := cosSeq_ext fun _ ↦ by
    simp only [t1, t2, t3, t4, remR1, cosAt_sub, cosAt_add, cosAt_neg, cosAt_smul]; ring
  have ht1 : ‖t1‖ ≤ (1 / 2 : ℝ) * τR ^ 6 * (2 * d) :=
    norm_neg_smul_le_of_nonneg (mul_nonneg (by norm_num) (τR_pow_nonneg 6)) hd3
  have ht2 : ‖t2‖ ≤ τR ^ 10 * (4 * (32 * d) + 93 * d + (1 / 2 : ℝ) * (137 * d)) := by
    dsimp only [t2]; rw [norm_neg, norm_smul_pos (τR_pow_nonneg 10)]
    have h4 := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) hPcube
    have hqs := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hQS
    exact mul_le_mul_of_nonneg_left ((norm_add3_le _ _ _).trans (by linarith)) (τR_pow_nonneg 10)
  have ht3 : ‖t3‖ ≤ τR ^ 16 * (11 * d) := by
    dsimp only [t3]; rw [norm_neg]; exact norm_smul_le_of_nonneg (τR_pow_nonneg 16) hPQ
  have ht4 : ‖t4‖ ≤ τR ^ 20 * (540 * d) := by
    dsimp only [t4]; rw [norm_neg]; exact norm_smul_le_of_nonneg (τR_pow_nonneg 20) hPQS
  calc ‖remR1 z₁ - remR1 z₂‖
      ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := hsub ▸ norm_add4_le t1 t2 t3 t4
    _ ≤ ((1 / 2 : ℝ) * τR ^ 6 * 2 + τR ^ 10 * (4 * 32 + 93 + (1 / 2 : ℝ) * 137) +
          τR ^ 16 * 11 + τR ^ 20 * 540) * d := by linarith
    _ ≤ (1 / 10000 : ℝ) * d := mul_le_mul_of_nonneg_right (by rw [τR]; norm_num) hd0

lemma remR2_lip {z₁ z₂ : StateSpace} (hz₁ : z₁ ∈ closedBall (0 : StateSpace) rBall)
    (hz₂ : z₂ ∈ closedBall (0 : StateSpace) rBall) :
    ‖remR2 z₁ - remR2 z₂‖ ≤ (14 / 1000 : ℝ) * ‖z₁ - z₂‖ ∧
      |cosAt (remR2 z₁ - remR2 z₂) 0| ≤ (56 / 10000 : ℝ) * ‖z₁ - z₂‖ := by
  obtain ⟨_, hS₁, hQ₁, _⟩ := state_norm_bounds hz₁
  obtain ⟨hP₂, _, hQ₂, hH₂⟩ := state_norm_bounds hz₂
  obtain ⟨hz₂1, _, hz₂3⟩ := state_bounds_of_mem hz₂
  obtain ⟨hPdiff, hSdiff, hQdiff, hHdiff⟩ := state_lip_bounds z₁ z₂
  let d := ‖z₁ - z₂‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hHQ : ‖stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂‖ ≤ 14 * d :=
    (cosConv_sub_norm_le hHdiff hQdiff hH₂ hQ₁).trans (by nlinarith)
  have hPQ : ‖statePhi z₁ ⋆ stateQ z₁ - statePhi z₂ ⋆ stateQ z₂‖ ≤ 11 * d :=
    (cosConv_sub_norm_le hPdiff hQdiff hP₂ hQ₁).trans (by nlinarith)
  have hPQ2 : ‖statePhi z₂ ⋆ stateQ z₂‖ ≤ (325 / 100) * (43 / 10) :=
    (cosConv_norm_le _ _).trans (mul_le_mul hP₂ hQ₂ (norm_nonneg _) (by norm_num))
  have hPQS : ‖(statePhi z₁ ⋆ stateQ z₁) ⋆ statePsi z₁ -
      (statePhi z₂ ⋆ stateQ z₂) ⋆ statePsi z₂‖ ≤ 540 * d :=
    (cosConv_sub_norm_le hPQ hSdiff hPQ2 hS₁).trans (by nlinarith)
  let W₁ : CosSeq := a0Seq + (2 : ℝ) • z₁.1 + (2 : ℝ) • z₁.2.2
  let W₂ : CosSeq := a0Seq + (2 : ℝ) • z₂.1 + (2 : ℝ) • z₂.2.2
  have hW_norm : ‖W₂‖ ≤ 235 / 100 := by
    have h21 := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz₂1
    have h23 := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz₂3
    have htri := norm_add3_le a0Seq ((2 : ℝ) • z₂.1) ((2 : ℝ) • z₂.2.2)
    rw [a0Seq_norm] at htri; rw [rBall] at h21 h23; linarith
  have hW_diff : ‖W₁ - W₂‖ ≤ 4 * d := by
    have heq : W₁ - W₂ = (2 : ℝ) • (z₁.1 - z₂.1) + (2 : ℝ) • (z₁.2.2 - z₂.2.2) :=
      cosSeq_ext fun _ ↦ by simp [W₁, W₂]; ring
    have h1 := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (state_diff_bounds z₁ z₂).1
    have h2 := norm_smul_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (state_diff_bounds z₁ z₂).2.2
    exact heq ▸ (norm_add_le _ _).trans (by linarith)
  have hWS : ‖W₁ ⋆ statePsi z₁ - W₂ ⋆ statePsi z₂‖ ≤ 137 * d :=
    (cosConv_sub_norm_le hW_diff hSdiff hW_norm hS₁).trans (by nlinarith)
  let t1 := -(τR ^ 10) • (statePsi z₁ - statePsi z₂)
  let t2 := -((τR ^ 10) • (stateH z₁ ⋆ stateQ z₁ - stateH z₂ ⋆ stateQ z₂))
  let t3 := (τR ^ 4) • (W₁ ⋆ statePsi z₁ - W₂ ⋆ statePsi z₂)
  let t4 := (2 * τR ^ 10) • (statePhi z₁ ⋆ stateQ z₁ - statePhi z₂ ⋆ stateQ z₂)
  let t5 := (2 * τR ^ 14) • ((statePhi z₁ ⋆ stateQ z₁) ⋆ statePsi z₁ -
      (statePhi z₂ ⋆ stateQ z₂) ⋆ statePsi z₂)
  have hsub_eq : remR2 z₁ - remR2 z₂ = t1 + t2 + t3 + t4 + t5 := cosSeq_ext fun _ ↦ by
    simp only [t1, t2, t3, t4, t5, remR2, W₁, W₂, cosAt_sub, cosAt_add, cosAt_neg, cosAt_smul]
    ring
  have ht1 : ‖t1‖ ≤ τR ^ 10 * (22 * d) := norm_neg_smul_le_of_nonneg (τR_pow_nonneg 10) hSdiff
  have ht2 : ‖t2‖ ≤ τR ^ 10 * (14 * d) := by
    dsimp only [t2]; rw [norm_neg]; exact norm_smul_le_of_nonneg (τR_pow_nonneg 10) hHQ
  have ht3 : ‖t3‖ ≤ τR ^ 4 * (137 * d) := norm_smul_le_of_nonneg (τR_pow_nonneg 4) hWS
  have ht4 : ‖t4‖ ≤ 2 * τR ^ 10 * (11 * d) := norm_smul_le_of_nonneg (by positivity) hPQ
  have ht5 : ‖t5‖ ≤ 2 * τR ^ 14 * (540 * d) := norm_smul_le_of_nonneg (by positivity) hPQS
  have hnorm_bound : ‖remR2 z₁ - remR2 z₂‖ ≤ (14 / 1000 : ℝ) * d := by
    calc ‖remR2 z₁ - remR2 z₂‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := hsub_eq ▸ norm_add5_le ..
      _ ≤ (τR ^ 10 * 22 + τR ^ 10 * 14 + τR ^ 4 * 137 +
            2 * τR ^ 10 * 11 + 2 * τR ^ 14 * 540) * d := by linarith
      _ ≤ (14 / 1000 : ℝ) * d := mul_le_mul_of_nonneg_right (by rw [τR]; norm_num) hd0
  refine ⟨hnorm_bound, ?_⟩
  have hWS_zero : |cosAt (W₁ ⋆ statePsi z₁ - W₂ ⋆ statePsi z₂) 0| ≤ 55 * d := by
    have heq : cosAt (W₁ ⋆ statePsi z₁ - W₂ ⋆ statePsi z₂) 0 =
        cosAt ((W₁ - W₂) ⋆ statePsi z₁) 0 + cosAt (W₂ ⋆ (statePsi z₁ - statePsi z₂)) 0 := by
      have hall : W₁ ⋆ statePsi z₁ - W₂ ⋆ statePsi z₂ =
          (W₁ - W₂) ⋆ statePsi z₁ + W₂ ⋆ (statePsi z₁ - statePsi z₂) := by
        rw [cosConv_sub_left, cosConv_sub_right]; abel
      rw [hall, cosAt_add]
    have hS0 : |cosAt (statePsi z₁) 0| ≤ 92 / 10 := by
      have hp0 : |cosAt Psi0Seq 0| ≤ 83479 / 10000 := by rw [Psi0Seq_apply, psi0Z]; norm_num
      have hz0 := (abs_cosAt_le_norm z₁.2.1 0).trans (state_bounds_of_mem hz₁).2.1
      calc |cosAt (statePsi z₁) 0|
          = |cosAt Psi0Seq 0 + 22 * cosAt z₁.2.1 0| := by simp [statePsi]
        _ ≤ |cosAt Psi0Seq 0| + |22 * cosAt z₁.2.1 0| := abs_add_le _ _
        _ = |cosAt Psi0Seq 0| + 22 * |cosAt z₁.2.1 0| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
        _ ≤ 92 / 10 := by rw [rBall] at hz0; linarith
    have hS1 : ∀ n : ℕ, |cosAt (statePsi z₁) (n + 1)| ≤ 2 * (92 / 10) := fun n ↦ by
      have hp : |cosAt Psi0Seq (n + 1)| ≤ 103600 / 10000 := by
        by_cases hn5 : n + 1 ≤ 5
        · have hq : ∀ m ∈ Finset.Icc 1 5, Int.natAbs (psi0Z m) ≤ 103600 := by decide
          have h1 : (Int.natAbs (psi0Z (n + 1)) : ℝ) ≤ 103600 := by
            exact_mod_cast hq (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn5⟩)
          rw [Psi0Seq_apply, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 10000), ← natAbs_cast_real]
          linarith
        · rw [Psi0Seq_supp (by omega)]; norm_num
      have hz1 := (abs_cosAt_le_norm z₁.2.1 (n + 1)).trans (state_bounds_of_mem hz₁).2.1
      calc |cosAt (statePsi z₁) (n + 1)|
          = |cosAt Psi0Seq (n + 1) + 22 * cosAt z₁.2.1 (n + 1)| := by simp [statePsi]
        _ ≤ |cosAt Psi0Seq (n + 1)| + |22 * cosAt z₁.2.1 (n + 1)| := abs_add_le _ _
        _ = |cosAt Psi0Seq (n + 1)| + 22 * |cosAt z₁.2.1 (n + 1)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
        _ ≤ 2 * (92 / 10) := by rw [rBall] at hz1; linarith
    have ht1' : |cosAt ((W₁ - W₂) ⋆ statePsi z₁) 0| ≤ (92 / 10) * (4 * d) := by
      rw [cosConv_comm]
      exact (abs_cosConv_zero_le hS0 hS1).trans (mul_le_mul_of_nonneg_left hW_diff (by norm_num))
    have hW2_0 : |cosAt W₂ 0| ≤ 72 / 100 := by
      have h1 := (abs_cosAt_le_norm z₂.1 0).trans hz₂1
      have h2 := (abs_cosAt_le_norm z₂.2.2 0).trans hz₂3
      simp only [W₂, cosAt_add, cosAt_smul, a0Seq_zero, zero_add]
      calc |2 * cosAt z₂.1 0 + 2 * cosAt z₂.2.2 0|
          ≤ |2 * cosAt z₂.1 0| + |2 * cosAt z₂.2.2 0| := abs_add_le _ _
        _ = 2 * |cosAt z₂.1 0| + 2 * |cosAt z₂.2.2 0| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 72 / 100 := by rw [rBall] at h1 h2; linarith
    have hW2_1 : ∀ n : ℕ, |cosAt W₂ (n + 1)| ≤ 2 * (72 / 100) := fun n ↦ by
      have h1 := (abs_cosAt_le_norm z₂.1 (n + 1)).trans hz₂1
      have h2 := (abs_cosAt_le_norm z₂.2.2 (n + 1)).trans hz₂3
      have ha := a0Seq_max_le (n + 1)
      simp only [W₂, cosAt_add, cosAt_smul]
      calc |cosAt a0Seq (n + 1) + 2 * cosAt z₂.1 (n + 1) + 2 * cosAt z₂.2.2 (n + 1)|
          ≤ |cosAt a0Seq (n + 1) + 2 * cosAt z₂.1 (n + 1)| + |2 * cosAt z₂.2.2 (n + 1)| :=
            abs_add_le _ _
        _ ≤ |cosAt a0Seq (n + 1)| + |2 * cosAt z₂.1 (n + 1)| + |2 * cosAt z₂.2.2 (n + 1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |cosAt a0Seq (n + 1)| + 2 * |cosAt z₂.1 (n + 1)| + 2 * |cosAt z₂.2.2 (n + 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (72 / 100) := by rw [rBall] at h1 h2; linarith
    have ht2' : |cosAt (W₂ ⋆ (statePsi z₁ - statePsi z₂)) 0| ≤ (72 / 100) * (22 * d) :=
      (abs_cosConv_zero_le hW2_0 hW2_1).trans (mul_le_mul_of_nonneg_left hSdiff (by norm_num))
    rw [heq]; rw [← mul_assoc] at ht1' ht2'; norm_num at ht1' ht2'
    linarith [abs_add_le (cosAt ((W₁ - W₂) ⋆ statePsi z₁) 0)
      (cosAt (W₂ ⋆ (statePsi z₁ - statePsi z₂)) 0)]
  have ha1 : |cosAt t1 0| ≤ τR ^ 10 * (22 * d) := (abs_cosAt_le_norm t1 0).trans ht1
  have ha2 : |cosAt t2 0| ≤ τR ^ 10 * (14 * d) := (abs_cosAt_le_norm t2 0).trans ht2
  have ha3 : |cosAt t3 0| ≤ τR ^ 4 * (55 * d) := by
    dsimp only [t3]; rw [cosAt_smul, abs_mul, abs_of_nonneg (τR_pow_nonneg 4)]
    exact mul_le_mul_of_nonneg_left hWS_zero (τR_pow_nonneg 4)
  have ha4 : |cosAt t4 0| ≤ 2 * τR ^ 10 * (11 * d) := (abs_cosAt_le_norm t4 0).trans ht4
  have ha5 : |cosAt t5 0| ≤ 2 * τR ^ 14 * (540 * d) := (abs_cosAt_le_norm t5 0).trans ht5
  rw [hsub_eq, cosAt_add, cosAt_add, cosAt_add, cosAt_add]
  have htri : |cosAt t1 0 + cosAt t2 0 + cosAt t3 0 + cosAt t4 0 + cosAt t5 0| ≤
      |cosAt t1 0| + |cosAt t2 0| + |cosAt t3 0| + |cosAt t4 0| + |cosAt t5 0| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  calc |cosAt t1 0 + cosAt t2 0 + cosAt t3 0 + cosAt t4 0 + cosAt t5 0|
      ≤ (τR ^ 10 * 22 + τR ^ 10 * 14 + τR ^ 4 * 55 + 2 * τR ^ 10 * 11 +
          2 * τR ^ 14 * 540) * d := by linarith
    _ ≤ (56 / 10000 : ℝ) * d := mul_le_mul_of_nonneg_right (by rw [τR]; norm_num) hd0

end Papers.arxiv_2302_02582
