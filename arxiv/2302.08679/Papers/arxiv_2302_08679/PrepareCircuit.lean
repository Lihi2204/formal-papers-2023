module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2302_08679.PauliNorms

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_08679.PrepareGates

/-!
# Hierarchical `Prepare` Rotation Angles and Repaired Square-Root LCU Pair (Section 3.1)

This module instantiates the Table 1–3 hierarchical circuit (`PrepareGates.lean`) with both:
1. the paper's literal rotation angles Eqs. (26)–(31) (`main.tex:224–227, 240–241`), proving they
   prepare `∑_x α_x |x⟩` (linear in `α_x`) and disproving symmetric LCU compatibility; and
2. the repaired square-root LCU pair `(lcuPrepareCircuitL, lcuPrepareCircuitR)` on the exact same
   Table 2–3 circuit architecture, proving `conj((B_L |0⟩)_x) * (B_R |0⟩)_x = α_x / s_Pauli(n, θ)`
   for every rank `n ≥ 1`, angle `θ : ℝ`, and `x : Fin (2 * n) → Bool`.

## Main definitions

* `Papers.arxiv_2302_08679.paperPrepareTheta1`, `paperPrepareThetaK`, `paperPrepareCircuit`:
  the paper's literal rotation angles Eqs. (26)–(31) and `2n`-qubit circuit.
* `Papers.arxiv_2302_08679.lcuPrepareTheta1`, `lcuPrepareThetaK`, `lcuPrepareCircuitL`,
  `lcuPrepareCircuitR`: the repaired square-root LCU state-preparation pair `(B_L, B_R)`.

## Main results

* `Papers.arxiv_2302_08679.paperPrepareAngles_double_eq`: exact match of Eqs. (30)–(31) with
  the doubles formulas Eqs. (26)–(29) at `n = 2`.
* `Papers.arxiv_2302_08679.paperPrepareCircuit_run_zero`: proves `paperPrepareCircuit` prepares
  `∑_x α_x |x⟩` for every `n ≥ 1` and `θ : ℝ`.
* `Papers.arxiv_2302_08679.paperPrepare_symmetric_lcu_ne_ucc`: concrete counterexample showing
  `paperPrepareCircuit` cannot serve as a symmetric LCU state-preparation oracle.
* `Papers.arxiv_2302_08679.lcuPrepareCircuit_conj_mul_eq`: proves `(B_L, B_R)` realizes exact
  LCU weights `α_x / s_Pauli(n, θ)` for every `n ≥ 1`, `θ : ℝ`, and `x : Fin (2 * n) → Bool`.
-/

public section

namespace Papers.arxiv_2302_08679

open Cslib.Quantum

private theorem sqrt_two_inv_pow (k : ℕ) :
    ((Real.sqrt 2)⁻¹ : ℝ) ^ k = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity), mul_inv]

/-! ### 1. Paper's literal Table 1–3 angles (Eqs. 26–31) and linear-amplitude preparation -/

/-- First rotation angle `Θ₁ = arcsin(-sin θ / √(2^(2n-1)))` (Eq. (30), `main.tex:240`). -/
noncomputable def paperPrepareTheta1 (n : ℕ) (θ : ℝ) : ℝ :=
  Real.arcsin (-(1 / Real.sqrt ((2 : ℝ) ^ (2 * n - 1))) * Real.sin θ)

/-- `k`-th rotation angle `Θ_k` (`2 ≤ k ≤ 2n`) from Eq. (31) (`main.tex:241`):
`Θ_k = arcsin((cos θ - 1) / √(2^(2n-2+k) - 2^k + 2 + 2 cos^2 θ + (2^k - 4) cos θ))`. -/
noncomputable def paperPrepareThetaK (n k : ℕ) (θ : ℝ) : ℝ :=
  Real.arcsin ((Real.cos θ - 1) /
    Real.sqrt ((2 : ℝ) ^ (2 * n - 2 + k) - (2 : ℝ) ^ k + 2 +
      2 * Real.cos θ ^ 2 + ((2 : ℝ) ^ k - 4) * Real.cos θ))

/-- The paper's literal `2n`-qubit `Prepare` circuit (Tables 1 and 3, Eqs. (26)–(31)). -/
noncomputable def paperPrepareCircuit (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : Circuit (2 * n) :=
  hierarchicalPrepareCircuit (2 * n) (by omega) true
    (paperPrepareTheta1 n θ)
    (fun j ↦ paperPrepareThetaK n (j.val + 2) θ)

/-- **Exact match of Eqs. (30)–(31) with the rank-2 doubles formulas Eqs. (26)–(29)**
(`main.tex:224–227, 240–241`). -/
theorem paperPrepareAngles_double_eq (θ : ℝ) :
    paperPrepareTheta1 2 θ = Real.arcsin (-(Real.sqrt 2 / 4) * Real.sin θ) ∧
    paperPrepareThetaK 2 2 θ =
      Real.arcsin ((Real.cos θ - 1) / Real.sqrt (14 + 2 * Real.cos θ ^ 2)) ∧
    paperPrepareThetaK 2 3 θ =
      Real.arcsin ((Real.sqrt 2 / 2) *
        ((Real.cos θ - 1) / Real.sqrt (13 + Real.cos θ ^ 2 + 2 * Real.cos θ))) ∧
    paperPrepareThetaK 2 4 θ =
      Real.arcsin ((Real.sqrt 2 / 2) *
        ((Real.cos θ - 1) / Real.sqrt (25 + Real.cos θ ^ 2 + 6 * Real.cos θ))) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt8 : Real.sqrt ((2 : ℝ) ^ 3) = 2 * Real.sqrt 2 := by
    have h8 : (2 : ℝ) ^ 3 = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold paperPrepareTheta1
    congr 1
    have h8 : Real.sqrt ((2 : ℝ) ^ (2 * 2 - 1)) = 2 * Real.sqrt 2 := hsqrt8
    rw [h8]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
    linear_combination 2 * Real.sin θ * hsq2
  · unfold paperPrepareThetaK
    congr 2; norm_num
  · unfold paperPrepareThetaK
    congr 1
    have hfac : (2 : ℝ) ^ (2 * 2 - 2 + 3) - (2 : ℝ) ^ 3 + 2 + 2 * Real.cos θ ^ 2 +
        ((2 : ℝ) ^ 3 - 4) * Real.cos θ = 2 * (13 + Real.cos θ ^ 2 + 2 * Real.cos θ) := by
      norm_num; ring
    rw [hfac, Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hden : Real.sqrt (13 + Real.cos θ ^ 2 + 2 * Real.cos θ) ≠ 0 := by
      have hgt : 0 < 13 + Real.cos θ ^ 2 + 2 * Real.cos θ := by
        nlinarith [Real.neg_one_le_cos θ, sq_nonneg (Real.cos θ + 1)]
      positivity
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs2 hden) (mul_ne_zero two_ne_zero hden)]
    linear_combination -(Real.cos θ - 1) * Real.sqrt (13 + Real.cos θ ^ 2 + 2 * Real.cos θ) * hsq2
  · unfold paperPrepareThetaK
    congr 1
    have hfac : (2 : ℝ) ^ (2 * 2 - 2 + 4) - (2 : ℝ) ^ 4 + 2 + 2 * Real.cos θ ^ 2 +
        ((2 : ℝ) ^ 4 - 4) * Real.cos θ = 2 * (25 + Real.cos θ ^ 2 + 6 * Real.cos θ) := by
      norm_num; ring
    rw [hfac, Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hden : Real.sqrt (25 + Real.cos θ ^ 2 + 6 * Real.cos θ) ≠ 0 := by
      have hgt : 0 < 25 + Real.cos θ ^ 2 + 6 * Real.cos θ := by
        nlinarith [Real.neg_one_le_cos θ, sq_nonneg (Real.cos θ + 3)]
      positivity
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs2 hden) (mul_ne_zero two_ne_zero hden)]
    linear_combination -(Real.cos θ - 1) * Real.sqrt (25 + Real.cos θ ^ 2 + 6 * Real.cos θ) * hsq2

/-- Remaining squared `ℓ₂`-mass on the all-zero prefix of length `k` (`1 ≤ k ≤ 2n`) for the
linear-amplitude `Prepare` state `∑_x α_x |x⟩`. -/
private noncomputable def paperTailMass (n k : ℕ) (θ : ℝ) : ℝ :=
  (1 + (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 +
    ((2 : ℝ) ^ (2 * n - k) - 1) * ((Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2

private theorem paperTailMass_eq_denom (n k : ℕ) (hn : 1 ≤ n) (hk2 : k ≤ 2 * n) (θ : ℝ) :
    paperTailMass n k θ =
      ((2 : ℝ) ^ (2 * n - 2 + (k + 1)) - (2 : ℝ) ^ (k + 1) + 2 +
        2 * Real.cos θ ^ 2 + ((2 : ℝ) ^ (k + 1) - 4) * Real.cos θ) /
      ((2 : ℝ) ^ (2 * n - 1) * (2 : ℝ) ^ (k + 1) / 2) := by
  have hM : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hpow1 : (2 : ℝ) ^ (2 * n - 2 + (k + 1)) = (2 : ℝ) ^ (2 * n - 1) * (2 : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (2 : ℝ) ^ (2 * n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  have hpow3 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    have : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow4 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
  unfold paperTailMass
  have h2k' : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hM, h2k, h2k']
  rw [hpow1, hpow4]
  have hmul : (2 : ℝ) ^ (2 * n - k) = (2 * (2 : ℝ) ^ (2 * n - 1)) / (2 : ℝ) ^ k := by
    rw [eq_div_iff h2k', hpow2, hpow3]
  rw [hmul]
  field_simp [h2k']
  ring

private theorem paperTailMass_pos (n k : ℕ) (hn : 1 ≤ n) (hk2 : k ≤ 2 * n - 1) (θ : ℝ) :
    0 < paperTailMass n k θ := by
  unfold paperTailMass
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
  have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - k) := by
    have h1 : 1 ≤ 2 * n - k := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ (2 * n - k) := pow_le_pow_right₀ (by norm_num) h1
  by_cases hcos : Real.cos θ = 1
  · rw [hcos]; norm_num
  · have hne : (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hcos) (ne_of_gt hMpos)
    have hsq1 : 0 ≤ (1 + (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_nonneg _
    have hsq2 : 0 < ((Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith

private theorem paperTailMass_step (n k : ℕ) (hn : 1 ≤ n) (hk2 : k ≤ 2 * n - 1) (θ : ℝ) :
    paperTailMass n k θ -
      (2 : ℝ) ^ (2 * n - 1 - k) * ((Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 =
      paperTailMass n (k + 1) θ := by
  unfold paperTailMass
  have hsplit : (2 : ℝ) ^ (2 * n - k) = 2 * (2 : ℝ) ^ (2 * n - (k + 1)) := by
    have : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have heq : 2 * n - 1 - k = 2 * n - (k + 1) := by omega
  rw [hsplit, heq]
  ring

private theorem paperTailMass_one (n : ℕ) (θ : ℝ) :
    paperTailMass n 1 θ = 1 - Real.sin θ ^ 2 / (2 : ℝ) ^ (2 * n - 1) := by
  unfold paperTailMass
  have hM : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hM]
  linear_combination (2 : ℝ) ^ (2 * n - 1) * hsc

/-- **Exact amplitude theorem for the paper's literal Table 1–3 `Prepare` circuit**
(Table 1, Eqs. (26)–(31)):
for every rank `n ≥ 1`, angle `θ : ℝ`, and `y : Fin (2 * n) → Bool`,
`paperPrepareCircuit n hn θ` prepares the exact linear-amplitude state `∑_y α_y |y⟩`. -/
theorem paperPrepareCircuit_run_zero (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (y : Fin (2 * n) → Bool) :
    (Circuit.run (paperPrepareCircuit n hn θ) (fun _ ↦ false)).ofLp y =
      uccPauliCoeff n hn θ y := by
  rw [paperPrepareCircuit, hierarchicalPrepareCircuit_run_zero]
  set M : ℝ := (2 : ℝ) ^ (2 * n - 1)
  have hMpos : 0 < M := by positivity
  have hMge2 : (2 : ℝ) ≤ M := by
    have : 1 ≤ 2 * n - 1 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) this
  have hsin1_bdd : |-(1 / Real.sqrt M) * Real.sin θ| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_one_div, abs_of_pos (Real.sqrt_pos.mpr hMpos)]
    have h1 : 1 / Real.sqrt M ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hMpos)]
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt (by linarith)
    calc (1 / Real.sqrt M) * |Real.sin θ| ≤ 1 * 1 :=
          mul_le_mul h1 (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hsin1 : Real.sin (paperPrepareTheta1 n θ) = -(1 / Real.sqrt M) * Real.sin θ :=
    Real.sin_arcsin (neg_le_of_abs_le hsin1_bdd) (le_of_abs_le hsin1_bdd)
  have hcos1 : Real.cos (paperPrepareTheta1 n θ) = Real.sqrt (paperTailMass n 1 θ) := by
    rw [paperPrepareTheta1, Real.cos_arcsin, paperTailMass_one n θ]
    congr 1
    rw [mul_pow, neg_sq, _root_.one_div_pow, Real.sq_sqrt (le_of_lt hMpos)]
    ring
  have hsinK (j : Fin (2 * n - 1)) :
      Real.sin (paperPrepareThetaK n (j.val + 2) θ) =
        ((Real.cos θ - 1) / M) * Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val)) /
          Real.sqrt (paperTailMass n (j.val + 1) θ) := by
    have hmass_eq := paperTailMass_eq_denom n (j.val + 1) hn (by omega) θ
    have hmass_pos := paperTailMass_pos n (j.val + 1) hn (by omega) θ
    have hD_eq : (2 : ℝ) ^ (2 * n - 2 + (j.val + 2)) - (2 : ℝ) ^ (j.val + 2) + 2 +
        2 * Real.cos θ ^ 2 + ((2 : ℝ) ^ (j.val + 2) - 4) * Real.cos θ =
        paperTailMass n (j.val + 1) θ * (M * (2 : ℝ) ^ (j.val + 2) / 2) := by
      have hden_pos : (0 : ℝ) < M * (2 : ℝ) ^ (j.val + 2) / 2 := by positivity
      rw [hmass_eq, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
    have harg_eq : (Real.cos θ - 1) / Real.sqrt ((2 : ℝ) ^ (2 * n - 2 + (j.val + 2)) -
        (2 : ℝ) ^ (j.val + 2) + 2 + 2 * Real.cos θ ^ 2 + ((2 : ℝ) ^ (j.val + 2) - 4) * Real.cos θ) =
        ((Real.cos θ - 1) / M) * Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val)) /
          Real.sqrt (paperTailMass n (j.val + 1) θ) := by
      rw [hD_eq, Real.sqrt_mul (le_of_lt hmass_pos)]
      have hpow_rel : M * (2 : ℝ) ^ (j.val + 2) / 2 * (2 : ℝ) ^ (2 * n - 2 - j.val) = M ^ 2 := by
        have h1 : (2 : ℝ) ^ (j.val + 2) / 2 = (2 : ℝ) ^ (j.val + 1) := by
          rw [pow_succ]; ring
        rw [mul_div_assoc, h1, mul_assoc, ← pow_add]
        have hexp : j.val + 1 + (2 * n - 2 - j.val) = 2 * n - 1 := by omega
        rw [hexp, sq]
      have hsqrt_rel : Real.sqrt (M * (2 : ℝ) ^ (j.val + 2) / 2) *
          Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val)) = M := by
        rw [← Real.sqrt_mul (by positivity), hpow_rel, Real.sqrt_sq (le_of_lt hMpos)]
      have hs1 : Real.sqrt (paperTailMass n (j.val + 1) θ) ≠ 0 := by positivity
      have hs2 : Real.sqrt (M * (2 : ℝ) ^ (j.val + 2) / 2) ≠ 0 := by positivity
      field_simp [hs1, hs2, ne_of_gt hMpos]
      rw [mul_assoc (Real.cos θ - 1), hsqrt_rel]
    have harg_sq_le : (((Real.cos θ - 1) / M) * Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val)) /
        Real.sqrt (paperTailMass n (j.val + 1) θ)) ^ 2 ≤ 1 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hmass_pos),
        div_le_one hmass_pos]
      have hstep := paperTailMass_step n (j.val + 1) hn (by omega) θ
      have hnext_nn : 0 ≤ paperTailMass n (j.val + 2) θ := by
        unfold paperTailMass
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n - (j.val + 2)) := one_le_pow₀ (by norm_num)
        have hsq1 : 0 ≤ (1 + (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_nonneg _
        nlinarith
      have heq : 2 * n - 1 - (j.val + 1) = 2 * n - 2 - j.val := by omega
      rw [heq] at hstep
      linarith
    have harg_abs : |((Real.cos θ - 1) / M) * Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val)) /
        Real.sqrt (paperTailMass n (j.val + 1) θ)| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]; calc
        Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt harg_sq_le
        _ = 1 := by simp
    unfold paperPrepareThetaK
    rw [harg_eq, Real.sin_arcsin (neg_le_of_abs_le harg_abs) (le_of_abs_le harg_abs)]
  have hcosK (j : Fin (2 * n - 1)) :
      Real.cos (paperPrepareThetaK n (j.val + 2) θ) =
        Real.sqrt (paperTailMass n (j.val + 2) θ) /
          Real.sqrt (paperTailMass n (j.val + 1) θ) := by
    have hmass_pos := paperTailMass_pos n (j.val + 1) hn (by omega) θ
    have hsin_eq := hsinK j
    have hcos_nn : 0 ≤ Real.cos (paperPrepareThetaK n (j.val + 2) θ) :=
      Real.cos_arcsin_nonneg _
    have hsq_eq : Real.cos (paperPrepareThetaK n (j.val + 2) θ) ^ 2 =
        paperTailMass n (j.val + 2) θ / paperTailMass n (j.val + 1) θ := by
      have hsc := Real.sin_sq_add_cos_sq (paperPrepareThetaK n (j.val + 2) θ)
      have hstep := paperTailMass_step n (j.val + 1) hn (by omega) θ
      have heq : 2 * n - 1 - (j.val + 1) = 2 * n - 2 - j.val := by omega
      rw [heq] at hstep
      rw [hsin_eq, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (le_of_lt hmass_pos)] at hsc
      rw [eq_div_iff (ne_of_gt hmass_pos)]
      have h1 : Real.cos (paperPrepareThetaK n (j.val + 2) θ) ^ 2 =
          1 - ((Real.cos θ - 1) / M) ^ 2 * (2 : ℝ) ^ (2 * n - 2 - j.val) /
            paperTailMass n (j.val + 1) θ := by linarith
      rw [h1, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hmass_pos)]
      linarith
    have hnext_nn : 0 ≤ paperTailMass n (j.val + 2) θ := by
      unfold paperTailMass
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n - (j.val + 2)) := one_le_pow₀ (by norm_num)
      have hsq1 : 0 ≤ (1 + (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ((Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1)) ^ 2 := sq_nonneg _
      nlinarith
    rw [← Real.sqrt_sq hcos_nn, hsq_eq, Real.sqrt_div hnext_nn]
  have htelescope : ∀ (r : ℕ) (hr : r ≤ 2 * n - 1),
      Real.cos (paperPrepareTheta1 n θ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < r),
          Real.cos (paperPrepareThetaK n (j.val + 2) θ)) =
      Real.sqrt (paperTailMass n (r + 1) θ) := by
    intro r
    induction r with
    | zero =>
      intro _; simp [hcos1]
    | succ r ih =>
      intro hr
      have hfilt : (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < r + 1) =
          insert ⟨r, by omega⟩
            (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < r) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp), ← mul_assoc, mul_comm (Real.cos _), mul_assoc,
        ih (by omega), hcosK ⟨r, by omega⟩]
      have hpos := paperTailMass_pos n (r + 1) hn (by omega) θ
      exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hpos))
  by_cases hy0 : y = fun _ ↦ false
  · rw [ite_eq_left hy0, hy0, uccPauliCoeff_zero]
    have hreal : (Real.cos (paperPrepareTheta1 n θ) : ℂ) *
        ∏ j : Fin (2 * n - 1), (Real.cos (paperPrepareThetaK n (j.val + 2) θ) : ℂ) =
        ((Real.cos (paperPrepareTheta1 n θ) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < 2 * n - 1),
            Real.cos (paperPrepareThetaK n (j.val + 2) θ) : ℝ) : ℂ) := by
      have hfilt : (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < 2 * n - 1) =
          Finset.univ := by ext j; simp
      rw [hfilt, Complex.ofReal_mul, Complex.ofReal_prod]
    rw [hreal, htelescope (2 * n - 1) le_rfl]
    have hlast_mass : paperTailMass n (2 * n) θ = (1 + (Real.cos θ - 1) / M) ^ 2 := by
      unfold paperTailMass; simp [M]
    have hlast_nn : 0 ≤ 1 + (Real.cos θ - 1) / M := by
      have hcos_ge := Real.neg_one_le_cos θ
      have hdiv : -1 ≤ (Real.cos θ - 1) / M := by
        rw [le_div_iff₀ hMpos]; linarith
      linarith
    have hidx : 2 * n - 1 + 1 = 2 * n := by omega
    rw [hidx, hlast_mass, Real.sqrt_sq hlast_nn]
    simp [M]
  · rw [ite_eq_right hy0]
    by_cases hhead : y ⟨0, by omega⟩ = true
    · rw [ite_eq_left hhead, uccPauliCoeff_of_head_true n hn θ hhead]
      simp only [↓reduceIte, hsin1]
      rw [sqrt_two_inv_pow]
      have hreal_prod : (-(1 / Real.sqrt M) * Real.sin θ) * (Real.sqrt M)⁻¹ =
          -(Real.sin θ / M) := by
        have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hMpos)
        have hsM : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
        field_simp [hsM, ne_of_gt hMpos]
        rw [hsq]; ring
      have hmul : -Complex.I * ((-(1 / Real.sqrt M) * Real.sin θ : ℝ) : ℂ) *
          (((Real.sqrt M)⁻¹ : ℝ) : ℂ) =
          -Complex.I * (((-(1 / Real.sqrt M) * Real.sin θ) * (Real.sqrt M)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, hreal_prod, Complex.ofReal_neg, Complex.ofReal_div]
      simp only [M, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    · rw [ite_eq_right hhead]
      have hhead_f : y ⟨0, by omega⟩ = false := by cases hy : y ⟨0, by omega⟩ <;> simp_all
      rw [uccPauliCoeff_of_head_false_ne_zero n hn θ hhead_f hy0]
      have hex : ∃ k : Fin (2 * n - 1), y ⟨k.val + 1, by omega⟩ = true := by
        by_contra hnone
        push Not at hnone
        apply hy0; funext j
        by_cases hj0 : j.val = 0
        · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hhead_f
        · have := hnone ⟨j.val - 1, by omega⟩
          have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp; omega)
          rw [hidx] at this; cases hy : y j <;> simp_all
      let S := Finset.univ.filter fun k : Fin (2 * n - 1) ↦ y ⟨k.val + 1, by omega⟩ = true
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := S.min' hSne
      have hk₀_mem : y ⟨k₀.val + 1, by omega⟩ = true := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hk₀_min : ∀ j : Fin (2 * n - 1), j < k₀ → y ⟨j.val + 1, by omega⟩ = false := by
        intro j hj
        by_contra hne
        have ht : y ⟨j.val + 1, by omega⟩ = true := by
          cases hy : y ⟨j.val + 1, by omega⟩ <;> simp_all
        have hle := S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        exact not_lt_of_ge hle hj
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left ⟨hk₀_min, hk₀_mem⟩]
        have hfilt : (Finset.univ.filter (· < k₀)) =
            Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < k₀.val := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        rw [hfilt]
        have hprod_real : (Real.cos (paperPrepareTheta1 n θ) : ℂ) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
              (Real.cos (paperPrepareThetaK n (j.val + 2) θ) : ℂ)) *
            (Real.sin (paperPrepareThetaK n (k₀.val + 2) θ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) =
            (((Real.cos (paperPrepareTheta1 n θ) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
                Real.cos (paperPrepareThetaK n (j.val + 2) θ))) *
              Real.sin (paperPrepareThetaK n (k₀.val + 2) θ) *
              ((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) := by
          simp [Complex.ofReal_prod]
        rw [hprod_real, htelescope k₀.val (le_of_lt k₀.isLt), hsinK k₀, sqrt_two_inv_pow]
        have hmass_pos := paperTailMass_pos n (k₀.val + 1) hn (by omega) θ
        have hs1 : Real.sqrt (paperTailMass n (k₀.val + 1) θ) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hmass_pos)
        have hs2 : Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - k₀.val)) ≠ 0 := by positivity
        have hsimp : Real.sqrt (paperTailMass n (k₀.val + 1) θ) *
            (((Real.cos θ - 1) / M) * Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - k₀.val)) /
              Real.sqrt (paperTailMass n (k₀.val + 1) θ)) *
            (Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - k₀.val)))⁻¹ = (Real.cos θ - 1) / M := by
          field_simp [hs1, hs2]
        rw [hsimp]
        simp [M]
      · intro k _ hkne
        rw [ite_eq_right]
        rintro ⟨hpre, hval⟩
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · rw [hk₀_min k hlt] at hval; simp at hval
        · rw [hpre k₀ hgt] at hk₀_mem; simp at hk₀_mem
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Repaired square-root LCU `Prepare` pair `(B_L, B_R)` on the exact same circuit -/

/-- Repaired first rotation angle `Θ̃₁ = arcsin(√(|sin θ| / s_Pauli(n, θ)))` for exact
square-root LCU amplitude preparation on the Table 2–3 circuit architecture. -/
noncomputable def lcuPrepareTheta1 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ))

/-- Repaired `k`-th rotation angle (`2 ≤ k ≤ 2n`) for exact square-root LCU amplitude
preparation: `Θ̃_k = arcsin(√(2^(2n-k)(1 - cos θ) / (2^(2n-1) + (2^(2n-k+1) - 2)(1 - cos θ))))`. -/
noncomputable def lcuPrepareThetaK (n k : ℕ) (θ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt ((2 : ℝ) ^ (2 * n - k) * (1 - Real.cos θ) /
    ((2 : ℝ) ^ (2 * n - 1) + ((2 : ℝ) ^ (2 * n - k + 1) - 2) * (1 - Real.cos θ))))

/-- Left square-root LCU `Prepare` circuit `B_L` on `2n` ancilla qubits (all nonnegative
amplitudes `√(‖α_x‖ / s_Pauli(n, θ))`, exact Table 2–3 architecture). -/
noncomputable def lcuPrepareCircuitL (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : Circuit (2 * n) :=
  hierarchicalPrepareCircuit (2 * n) (by omega) false
    (lcuPrepareTheta1 n hn θ)
    (fun j ↦ lcuPrepareThetaK n (j.val + 2) θ)

/-- Right signed square-root LCU `Prepare` circuit `B_R` on `2n` ancilla qubits (same Table 2–3
architecture, encoding the exact phase of `α_x` via the signs of the rotation angles). -/
noncomputable def lcuPrepareCircuitR (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : Circuit (2 * n) :=
  hierarchicalPrepareCircuit (2 * n) (by omega) true
    ((if 0 ≤ Real.sin θ then -1 else 1) * lcuPrepareTheta1 n hn θ)
    (fun j ↦ -lcuPrepareThetaK n (j.val + 2) θ)

/-- Remaining `ℓ₁`-mass on the all-zero prefix of length `k` (`1 ≤ k ≤ 2n`) divided by
`s_Pauli(n, θ)`. -/
private noncomputable def lcuTailMass (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (θ : ℝ) : ℝ :=
  (1 + ((2 : ℝ) ^ (2 * n - k) - 2) / (2 : ℝ) ^ (2 * n - 1) * (1 - Real.cos θ)) /
    uccPauliL1Norm n hn θ

private theorem lcuTailMass_pos (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n - 1) (θ : ℝ) :
    0 < lcuTailMass n hn k θ := by
  unfold lcuTailMass
  have hs_pos : 0 < uccPauliL1Norm n hn θ :=
    lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - k) := by
    have : 1 ≤ 2 * n - k := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ (2 * n - k) := pow_le_pow_right₀ (by norm_num) this
  have hcos : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hnum : 0 < 1 + ((2 : ℝ) ^ (2 * n - k) - 2) / (2 : ℝ) ^ (2 * n - 1) * (1 - Real.cos θ) := by
    have hnonneg : 0 ≤ ((2 : ℝ) ^ (2 * n - k) - 2) / (2 : ℝ) ^ (2 * n - 1) * (1 - Real.cos θ) :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) hcos
    linarith
  exact div_pos hnum hs_pos

private theorem lcuTailMass_nonneg_last (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    0 ≤ lcuTailMass n hn (2 * n) θ := by
  unfold lcuTailMass
  have hs_pos : 0 < uccPauliL1Norm n hn θ :=
    lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  have hMge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
    have : 1 ≤ 2 * n - 1 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) this
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
  have hcos_ge := Real.neg_one_le_cos θ
  refine div_nonneg ?_ (le_of_lt hs_pos)
  simp only [Nat.sub_self, pow_zero]
  have hdiv : (1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1) ≤ 1 := by
    rw [div_le_one hMpos]; linarith
  have hrew : 1 + (1 - 2) / (2 : ℝ) ^ (2 * n - 1) * (1 - Real.cos θ) =
      1 - (1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1) := by ring
  linarith

private theorem lcuTailMass_one (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    lcuTailMass n hn 1 θ = 1 - |Real.sin θ| / uccPauliL1Norm n hn θ := by
  unfold lcuTailMass
  have hs_pos : 0 < uccPauliL1Norm n hn θ :=
    lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  have hs_eq := uccPauliL1Norm_eq n hn θ
  have hM2 : (2 : ℝ) ^ (2 * n - 1) = 2 * (2 : ℝ) ^ (2 * n - 2) := by
    have : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2pow : (2 : ℝ) ^ (2 * n - 2) ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (ne_of_gt hs_pos), hs_eq]
  rw [hM2, inv_pow]
  field_simp [h2pow]

private theorem lcuTailMass_step (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n - 1) (θ : ℝ) :
    lcuTailMass n hn k θ -
      (2 : ℝ) ^ (2 * n - 1 - k) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
        uccPauliL1Norm n hn θ =
      lcuTailMass n hn (k + 1) θ := by
  unfold lcuTailMass
  have hsplit : (2 : ℝ) ^ (2 * n - k) = 2 * (2 : ℝ) ^ (2 * n - (k + 1)) := by
    have : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have heq : 2 * n - 1 - k = 2 * n - (k + 1) := by omega
  rw [hsplit, heq]
  ring

private theorem lcuPrepare_trig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    Real.sin (lcuPrepareTheta1 n hn θ) = Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) ∧
    Real.cos (lcuPrepareTheta1 n hn θ) = Real.sqrt (lcuTailMass n hn 1 θ) ∧
    (∀ j : Fin (2 * n - 1),
      Real.sin (lcuPrepareThetaK n (j.val + 2) θ) =
        Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
          uccPauliL1Norm n hn θ) / Real.sqrt (lcuTailMass n hn (j.val + 1) θ) ∧
      Real.cos (lcuPrepareThetaK n (j.val + 2) θ) =
        Real.sqrt (lcuTailMass n hn (j.val + 2) θ) /
          Real.sqrt (lcuTailMass n hn (j.val + 1) θ)) := by
  have hs_pos : 0 < uccPauliL1Norm n hn θ :=
    lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  have hmass1_pos := lcuTailMass_pos n hn 1 (by omega) θ
  have hsin1_le : |Real.sin θ| / uccPauliL1Norm n hn θ ≤ 1 := by
    have h1 := lcuTailMass_one n hn θ; linarith
  have hsq1_le : Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) ≤ 1 := by
    calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsin1_le
      _ = 1 := by simp
  have hsin1 : Real.sin (lcuPrepareTheta1 n hn θ) =
      Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (|Real.sin θ| / uccPauliL1Norm n hn θ)]) hsq1_le
  have hcos1 : Real.cos (lcuPrepareTheta1 n hn θ) = Real.sqrt (lcuTailMass n hn 1 θ) := by
    rw [lcuPrepareTheta1, Real.cos_arcsin,
      Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt hs_pos)), lcuTailMass_one n hn θ]
  refine ⟨hsin1, hcos1, fun j => ?_⟩
  have hm_pos := lcuTailMass_pos n hn (j.val + 1) (by omega) θ
  have hm_next_nn : 0 ≤ lcuTailMass n hn (j.val + 2) θ := by
    by_cases hlast : j.val + 2 = 2 * n
    · rw [hlast]; exact lcuTailMass_nonneg_last n hn θ
    · exact le_of_lt (lcuTailMass_pos n hn (j.val + 2) (by omega) θ)
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
  have hcos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hratio : (2 : ℝ) ^ (2 * n - (j.val + 2)) * (1 - Real.cos θ) /
      ((2 : ℝ) ^ (2 * n - 1) + ((2 : ℝ) ^ (2 * n - (j.val + 2) + 1) - 2) * (1 - Real.cos θ)) =
      ((2 : ℝ) ^ (2 * n - 2 - j.val) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
        uccPauliL1Norm n hn θ) / lcuTailMass n hn (j.val + 1) θ := by
    unfold lcuTailMass
    have hexp2 : 2 * n - (j.val + 2) + 1 = 2 * n - (j.val + 1) := by omega
    have hexp1 : 2 * n - (j.val + 2) = 2 * n - 2 - j.val := by omega
    rw [hexp2, hexp1]
    have hden_ne : (2 : ℝ) ^ (2 * n - 1) +
        ((2 : ℝ) ^ (2 * n - (j.val + 1)) - 2) * (1 - Real.cos θ) ≠ 0 := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - (j.val + 1)) := by
        have : 1 ≤ 2 * n - (j.val + 1) := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
          _ ≤ (2 : ℝ) ^ (2 * n - (j.val + 1)) := pow_le_pow_right₀ (by norm_num) this
      nlinarith
    have hnum_ne : 1 + ((2 : ℝ) ^ (2 * n - (j.val + 1)) - 2) / (2 : ℝ) ^ (2 * n - 1) *
        (1 - Real.cos θ) ≠ 0 := by
      have := hm_pos; unfold lcuTailMass at this
      exact ne_of_gt ((div_pos_iff_of_pos_right hs_pos).mp this)
    field_simp [ne_of_gt hs_pos, ne_of_gt hMpos, hden_ne, hnum_ne]
  have hstep := lcuTailMass_step n hn (j.val + 1) (by omega) θ
  have heq : 2 * n - 1 - (j.val + 1) = 2 * n - 2 - j.val := by omega
  have hadd : j.val + 1 + 1 = j.val + 2 := by omega
  rw [heq, hadd] at hstep
  have hrat_le : ((2 : ℝ) ^ (2 * n - 2 - j.val) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
      uccPauliL1Norm n hn θ) / lcuTailMass n hn (j.val + 1) θ ≤ 1 := by
    rw [div_le_one hm_pos]; linarith
  have hrat_nn : 0 ≤ ((2 : ℝ) ^ (2 * n - 2 - j.val) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
      uccPauliL1Norm n hn θ) := by positivity
  have hsinK : Real.sin (lcuPrepareThetaK n (j.val + 2) θ) =
      Real.sqrt ((2 : ℝ) ^ (2 * n - 2 - j.val) * ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) /
        uccPauliL1Norm n hn θ) / Real.sqrt (lcuTailMass n hn (j.val + 1) θ) := by
    unfold lcuPrepareThetaK
    have hsqrt_nn : 0 ≤ Real.sqrt (((2 : ℝ) ^ (2 * n - 2 - j.val) *
        ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) / uccPauliL1Norm n hn θ) /
        lcuTailMass n hn (j.val + 1) θ) := Real.sqrt_nonneg _
    rw [hratio, Real.sin_arcsin (by linarith) (by
      calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrat_le
        _ = 1 := by simp), Real.sqrt_div hrat_nn]
  have hcosK : Real.cos (lcuPrepareThetaK n (j.val + 2) θ) =
      Real.sqrt (lcuTailMass n hn (j.val + 2) θ) / Real.sqrt (lcuTailMass n hn (j.val + 1) θ) := by
    unfold lcuPrepareThetaK
    rw [hratio, Real.cos_arcsin, Real.sq_sqrt (div_nonneg hrat_nn (le_of_lt hm_pos))]
    have hsub : 1 - ((2 : ℝ) ^ (2 * n - 2 - j.val) *
        ((1 - Real.cos θ) / (2 : ℝ) ^ (2 * n - 1)) / uccPauliL1Norm n hn θ) /
        lcuTailMass n hn (j.val + 1) θ =
        lcuTailMass n hn (j.val + 2) θ / lcuTailMass n hn (j.val + 1) θ := by
      rw [← hstep]; field_simp [ne_of_gt hm_pos]
    rw [hsub, Real.sqrt_div hm_next_nn]
  exact ⟨hsinK, hcosK⟩

/-- **Exact square-root LCU amplitude preparation theorem** (repaired Section 3.1 / Eq. (22)):
for every rank `n ≥ 1`, angle `θ : ℝ`, and ancilla index `y : Fin (2 * n) → Bool`, the repaired
Table 2–3 circuit pair `(lcuPrepareCircuitL, lcuPrepareCircuitR)` satisfies
`conj((B_L |0⟩)_y) * (B_R |0⟩)_y = α_y / s_Pauli(n, θ)`. -/
theorem lcuPrepareCircuit_conj_mul_eq (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (y : Fin (2 * n) → Bool) :
    star ((Circuit.run (lcuPrepareCircuitL n hn θ) (fun _ ↦ false)).ofLp y) *
      (Circuit.run (lcuPrepareCircuitR n hn θ) (fun _ ↦ false)).ofLp y =
      uccPauliCoeff n hn θ y / (uccPauliL1Norm n hn θ : ℂ) := by
  rw [lcuPrepareCircuitL, lcuPrepareCircuitR,
    hierarchicalPrepareCircuit_run_zero, hierarchicalPrepareCircuit_run_zero]
  obtain ⟨hsin1, hcos1, hK⟩ := lcuPrepare_trig n hn θ
  have hs_pos : 0 < uccPauliL1Norm n hn θ :=
    lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  set M : ℝ := (2 : ℝ) ^ (2 * n - 1)
  have hMpos : 0 < M := by positivity
  have htelescope : ∀ (r : ℕ) (hr : r ≤ 2 * n - 1),
      Real.cos (lcuPrepareTheta1 n hn θ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < r),
          Real.cos (lcuPrepareThetaK n (j.val + 2) θ)) =
      Real.sqrt (lcuTailMass n hn (r + 1) θ) := by
    intro r
    induction r with
    | zero => intro _; simp [hcos1]
    | succ r ih =>
      intro hr
      have hfilt : (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < r + 1) =
          insert ⟨r, by omega⟩
            (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < r) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp), ← mul_assoc, mul_comm (Real.cos _), mul_assoc,
        ih (by omega), (hK ⟨r, by omega⟩).2]
      have hpos := lcuTailMass_pos n hn (r + 1) (by omega) θ
      exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hpos))
  by_cases hy0 : y = fun _ ↦ false
  · rw [ite_eq_left hy0, ite_eq_left hy0, hy0, uccPauliCoeff_zero]
    have hcos_even : ∀ j : Fin (2 * n - 1),
        Real.cos (-lcuPrepareThetaK n (j.val + 2) θ) =
          Real.cos (lcuPrepareThetaK n (j.val + 2) θ) := fun j => Real.cos_neg _
    have hcos1_even : Real.cos ((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
        lcuPrepareTheta1 n hn θ) = Real.cos (lcuPrepareTheta1 n hn θ) := by
      split_ifs <;> simp [Real.cos_neg]
    simp only [hcos_even, hcos1_even]
    have hreal : (Real.cos (lcuPrepareTheta1 n hn θ) : ℂ) *
        ∏ j : Fin (2 * n - 1), (Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℂ) =
        ((Real.sqrt (lcuTailMass n hn (2 * n) θ) : ℝ) : ℂ) := by
      have hfilt : (Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < 2 * n - 1) =
          Finset.univ := by ext j; simp
      have h1 : (Real.cos (lcuPrepareTheta1 n hn θ) : ℂ) *
          ∏ j : Fin (2 * n - 1), (Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℂ) =
          ((Real.cos (lcuPrepareTheta1 n hn θ) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < 2 * n - 1),
              Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℝ) : ℂ) := by
        rw [hfilt, Complex.ofReal_mul, Complex.ofReal_prod]
      rw [h1, htelescope (2 * n - 1) le_rfl]
      have hidx : 2 * n - 1 + 1 = 2 * n := by omega
      rw [hidx]
    rw [hreal, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (lcuTailMass_nonneg_last n hn θ)]
    unfold lcuTailMass
    simp only [Nat.sub_self, pow_zero]
    have hnum : 1 + (1 - 2) / (2 : ℝ) ^ (2 * n - 1) * (1 - Real.cos θ) =
        1 + (Real.cos θ - 1) / (2 : ℝ) ^ (2 * n - 1) := by ring
    rw [hnum, Complex.ofReal_div]
    push_cast
    ring
  · rw [ite_eq_right hy0, ite_eq_right hy0]
    by_cases hhead : y ⟨0, by omega⟩ = true
    · rw [ite_eq_left hhead, ite_eq_left hhead, uccPauliCoeff_of_head_true n hn θ hhead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsin1_sgn : Real.sin ((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
          lcuPrepareTheta1 n hn θ) =
          (if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) * Real.sin (lcuPrepareTheta1 n hn θ) := by
        split_ifs <;> simp [Real.sin_neg]
      rw [hsin1_sgn, hsin1]
      have hpow_sq : (((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1)) *
          (((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1)) = M⁻¹ := by
        rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]
      have hsq_sin : Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) *
          Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) =
          |Real.sin θ| / uccPauliL1Norm n hn θ :=
        Real.mul_self_sqrt (div_nonneg (abs_nonneg _) (le_of_lt hs_pos))
      have hsgn_abs : -((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) * |Real.sin θ|) = Real.sin θ := by
        by_cases h0 : 0 ≤ Real.sin θ
        · rw [ite_eq_left h0, abs_of_nonneg h0]; ring
        · rw [ite_eq_right h0, abs_of_neg (not_le.mp h0)]; ring
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hre : (Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1) : ℝ) : ℂ) *
          (-Complex.I * (((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
              Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1) : ℝ) : ℂ)) =
          Complex.I *
            (((-((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
              (Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ) *
                Real.sqrt (|Real.sin θ| / uccPauliL1Norm n hn θ))) *
              ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1)) *
                (((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 1))) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hre, hsq_sin, hpow_sq]
      have hcombine : -((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
          (|Real.sin θ| / uccPauliL1Norm n hn θ)) * M⁻¹ =
          Real.sin θ / M / uccPauliL1Norm n hn θ := by
        have : -((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
            (|Real.sin θ| / uccPauliL1Norm n hn θ)) =
            (-((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) * |Real.sin θ|)) /
              uccPauliL1Norm n hn θ := by ring
        rw [this, hsgn_abs]; ring
      rw [hcombine, Complex.ofReal_div, Complex.ofReal_div]
      simp only [M, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    · rw [ite_eq_right hhead, ite_eq_right hhead]
      have hhead_f : y ⟨0, by omega⟩ = false := by cases hy : y ⟨0, by omega⟩ <;> simp_all
      rw [uccPauliCoeff_of_head_false_ne_zero n hn θ hhead_f hy0]
      have hex : ∃ k : Fin (2 * n - 1), y ⟨k.val + 1, by omega⟩ = true := by
        by_contra hnone
        push Not at hnone
        apply hy0; funext j
        by_cases hj0 : j.val = 0
        · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hhead_f
        · have := hnone ⟨j.val - 1, by omega⟩
          have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp; omega)
          rw [hidx] at this; cases hy : y j <;> simp_all
      let S := Finset.univ.filter fun k : Fin (2 * n - 1) ↦ y ⟨k.val + 1, by omega⟩ = true
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := S.min' hSne
      have hk₀_mem : y ⟨k₀.val + 1, by omega⟩ = true := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hk₀_min : ∀ j : Fin (2 * n - 1), j < k₀ → y ⟨j.val + 1, by omega⟩ = false := by
        intro j hj
        by_contra hne
        have ht : y ⟨j.val + 1, by omega⟩ = true := by
          cases hy : y ⟨j.val + 1, by omega⟩ <;> simp_all
        exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)) hj
      rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
      · rw [ite_eq_left ⟨hk₀_min, hk₀_mem⟩, ite_eq_left ⟨hk₀_min, hk₀_mem⟩]
        have hcos_even : ∀ j : Fin (2 * n - 1),
            Real.cos (-lcuPrepareThetaK n (j.val + 2) θ) =
              Real.cos (lcuPrepareThetaK n (j.val + 2) θ) := fun j => Real.cos_neg _
        have hcos1_even : Real.cos ((if 0 ≤ Real.sin θ then (-1 : ℝ) else 1) *
            lcuPrepareTheta1 n hn θ) = Real.cos (lcuPrepareTheta1 n hn θ) := by
          split_ifs <;> simp [Real.cos_neg]
        simp only [hcos_even, hcos1_even, Real.sin_neg]
        have hfilt : (Finset.univ.filter (· < k₀)) =
            Finset.univ.filter fun j : Fin (2 * n - 1) ↦ j.val < k₀.val := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        rw [hfilt]
        have hL_real : (Real.cos (lcuPrepareTheta1 n hn θ) : ℂ) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
              (Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℂ)) *
            (Real.sin (lcuPrepareThetaK n (k₀.val + 2) θ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) =
            ((Real.sqrt ((1 - Real.cos θ) / M / uccPauliL1Norm n hn θ) : ℝ) : ℂ) := by
          have h1 : (Real.cos (lcuPrepareTheta1 n hn θ) : ℂ) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
                (Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℂ)) *
              (Real.sin (lcuPrepareThetaK n (k₀.val + 2) θ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) =
              (((Real.cos (lcuPrepareTheta1 n hn θ) *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
                  Real.cos (lcuPrepareThetaK n (j.val + 2) θ)) *
                Real.sin (lcuPrepareThetaK n (k₀.val + 2) θ) *
                ((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) := by
            simp [Complex.ofReal_prod]
          rw [h1, htelescope k₀.val (le_of_lt k₀.isLt), (hK k₀).1, sqrt_two_inv_pow]
          congr 1
          have hmass_pos := lcuTailMass_pos n hn (k₀.val + 1) (by omega) θ
          rw [mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hmass_pos)),
            mul_div_assoc, Real.sqrt_mul (by positivity), mul_comm (Real.sqrt ((2 : ℝ) ^ _)),
            mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        have hR_real : (Real.cos (lcuPrepareTheta1 n hn θ) : ℂ) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ j.val < k₀.val),
              (Real.cos (lcuPrepareThetaK n (j.val + 2) θ) : ℂ)) *
            ((-Real.sin (lcuPrepareThetaK n (k₀.val + 2) θ) : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * n - 2 - k₀.val) : ℝ) : ℂ) =
            -(((Real.sqrt ((1 - Real.cos θ) / M / uccPauliL1Norm n hn θ) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_neg, mul_neg, neg_mul, hL_real]
        rw [hL_real, hR_real, Complex.star_def, Complex.conj_ofReal, mul_neg,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by
            exact div_nonneg (div_nonneg (by linarith [Real.cos_le_one θ]) (le_of_lt hMpos))
              (le_of_lt hs_pos)), Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_one]
        simp only [M, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sub,
          Complex.ofReal_one]
        ring
      · intro k _ hkne; rw [ite_eq_right]; rintro ⟨hpre, hval⟩
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · rw [hk₀_min k hlt] at hval; simp at hval
        · rw [hpre k₀ hgt] at hk₀_mem; simp at hk₀_mem
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hkne; rw [ite_eq_right]; rintro ⟨hpre, hval⟩
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · rw [hk₀_min k hlt] at hval; simp at hval
        · rw [hpre k₀ hgt] at hk₀_mem; simp at hk₀_mem
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Counterexample showing the paper's linear-amplitude `Prepare` circuit fails symmetric LCU**
(`main.tex:184, 198, 224–227`): for `n = 2` and `θ = π / 2`, plugging `paperPrepareCircuit` into
`(B† ⊗ 1) Select(U) (B ⊗ 1)` yields squared real coefficients `‖α_x‖^2` on the `XY` sector
(`1 / 64`), whereas a valid LCU block encoding of `exp((π / 2)(A - A†))` requires purely imaginary
`XY` weights `(i / 8) / s`. -/
theorem paperPrepare_symmetric_lcu_ne_ucc :
    let B := paperPrepareCircuit 2 (by omega) (Real.pi / 2)
    let x_xy : Fin 4 → Bool := ![true, false, false, false]
    star ((Circuit.run B (fun _ ↦ false)).ofLp x_xy) *
        (Circuit.run B (fun _ ↦ false)).ofLp x_xy = (1 / 64 : ℂ) ∧
      ∀ s : ℝ, s ≠ 0 →
        star ((Circuit.run B (fun _ ↦ false)).ofLp x_xy) *
          (Circuit.run B (fun _ ↦ false)).ofLp x_xy ≠
        uccPauliCoeff 2 (by omega) (Real.pi / 2) x_xy / (s : ℂ) := by
  intro B x_xy
  have hrun : (Circuit.run B (fun _ ↦ false)).ofLp x_xy = Complex.I / 8 := by
    rw [paperPrepareCircuit_run_zero, uccPauliCoeff_of_head_true 2 (by omega) (Real.pi / 2) rfl,
      Real.sin_pi_div_two]
    norm_num
  have hsq : star ((Circuit.run B (fun _ ↦ false)).ofLp x_xy) *
      (Circuit.run B (fun _ ↦ false)).ofLp x_xy = (1 / 64 : ℂ) := by
    rw [hrun]
    simp only [star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    linear_combination -(1 / 64 : ℂ) * Complex.I_sq
  refine ⟨hsq, fun s _ heq => ?_⟩
  rw [hsq, uccPauliCoeff_of_head_true 2 (by omega) (Real.pi / 2) rfl, Real.sin_pi_div_two] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_one, mul_one, Complex.div_re, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at hre
  norm_num at hre

end Papers.arxiv_2302_08679
