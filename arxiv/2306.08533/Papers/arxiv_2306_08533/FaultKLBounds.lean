module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2306_08533.FaultApproximations

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Relative-Entropy Malfunction Positivity, Radical Identity, and Counterexamples

This module establishes positivity, antitonicity in the consecutive-zero window length `κ`,
exact radical-rational algebraic form, sign-inversion and summation-limit counterexamples, and
active `[Nontrivial]` parameter witnesses for `Papers.arxiv_2306_08533.malfunctionKLApprox`
from Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
Probability* (`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.malfunctionKLApprox_pos`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_pos_sub`: strict positivity of
  `malfunctionKLApprox` in the regime `0 < ε ≤ (κ + 1) / (2 * n)` and
  `sMax + κ + 1 < 2 * (t + 1)`.
* `Papers.arxiv_2306_08533.malfunctionKLApprox_anti_kappa`: antitonicity of
  `malfunctionKLApprox` with respect to the consecutive-zero threshold `κ`.
* `Papers.arxiv_2306_08533.two_pow_neg_mul_relEntropyRate_lambda1_eq_sqrt`,
  `Papers.arxiv_2306_08533.two_pow_neg_mul_relEntropyRate_lambda2_eq`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_eq_rational_sqrt`: exact rational and square-root
  evaluation of the exponential KL terms for rational parameters `ε`.
* `Papers.arxiv_2306_08533.malfunctionKLApprox_neg_of_lambda2_le_eps`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_neg_counterexample`: proof that Equation (5)
  becomes strictly negative whenever `(t + 1) / n ≤ ε < 1`, instantiated at the Section 4
  parameters `(16384, 14, 72, 6, 72)` and `ε = 1 / 200`.
* `Papers.arxiv_2306_08533.malfunctionKLApprox_sum_limit_ne`: strict gap between the
  `sMax = t - κ = 66` and `sMax = t = 72` summation limits at `(16384, 14, 72, 6)` and
  `ε = 25 / 10000`.
* `Papers.arxiv_2306_08533.exists_bch_kl_parameter_witness`: `[Nontrivial]` parameter witness
  inhabiting the joint hypotheses of the KL positivity, antitonicity, Chernoff--Sanov, and
  radical-evaluation theorems.

## Source correspondence

Formalizes the analytic properties and Section 4 parameter regimes of Equation (5) in
`esbm010821.tex` (`arXiv:2306.08533v1`), Section 2.2 (lines
130–138) and Section 4 (lines 207–219).

## Formalization Notes

* **Sign inversion of Eq. (5) when $\lambda_2 \le \varepsilon$** (`esbm010821.tex`, line 132
  & Section 4, Fig. 4, line 214): Because $p \mapsto E(p, \varepsilon)$ is strictly decreasing
  on $(0, \varepsilon]$, whenever $\lambda_1 < \lambda_2 \le \varepsilon < 1$ every summand of
  Eq. (5) is strictly negative (`malfunctionKLApprox_neg_of_lambda2_le_eps`). For the
  $(n, m, t, \kappa) = (16384, 14, 72, 6)$ parameters of Fig. 4,
  $\lambda_2 = 73/16384 \approx 0.004456$, so at $\varepsilon = 1/200 = 0.005$ inside Fig. 4's
  $[10^{-5}, 10^{-2}]$ range Eq. (5) is strictly negative
  (`malfunctionKLApprox_neg_counterexample`), whereas the log-scale plot in Fig. 4 displays
  $|P_{\mathrm{mf}}|$ for $\varepsilon \ge 0.005$.
* **Summation upper limit $s \le t$ in Eqs. (4)–(5) vs. $s \le t - \kappa$ in Section 4**
  (`esbm010821.tex`, lines 127, 132 vs. lines 207, 214): Eqs. (4)–(5) write $\sum_{s=0}^t$,
  whereas Heuristic 1 ($v + \kappa \le t$) and the Section 4 numerical values sum over
  $0 \le s \le t - \kappa$, separated by a strict gap (`malfunctionKLApprox_sum_limit_ne`).
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset Real

/-! ### 1. Positivity, Antitonicity, and Radical-Rational Representation -/

section KLPositivityAndRadicalForm

/-- Strict positivity of `malfunctionKLApprox n m t κ sMax ε` whenever
`0 < ε ≤ (κ + 1) / (2 * n)`, `sMax + κ + 1 < 2 * (t + 1)`, and `t + 1 < n`. -/
theorem malfunctionKLApprox_pos {n m t κ sMax : ℕ} {ε : ℝ}
    (hε0 : 0 < ε)
    (hεκ : ε ≤ ((κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    (hst : sMax + κ + 1 < 2 * (t + 1))
    (htn : t + 1 < n) :
    0 < malfunctionKLApprox n m t κ sMax ε := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn : sMax + κ + 1 < 2 * n := by omega
  have hlam2_lt : malfunctionLambda2 n t < 1 := by
    rw [malfunctionLambda2_def, div_lt_one hn0]
    exact Nat.cast_lt.mpr htn
  have hterm_pos : ∀ s ∈ Finset.range (sMax + 1),
      0 < (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) -
        (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε) := by
    intro s hs
    have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    obtain ⟨hε1, h1_lt⟩ := malfunctionLambda1_bounds hεκ hs_le hsn
    have hε_lt : ε < 1 := hε1.trans_lt h1_lt
    have h12 : malfunctionLambda1 n s κ < malfunctionLambda2 n t :=
      malfunctionLambda1_lt_lambda2 (by omega) (by omega)
    have hkl : relEntropyRate (malfunctionLambda1 n s κ) ε <
        relEntropyRate (malfunctionLambda2 n t) ε := by
      rw [relEntropyRate_def, relEntropyRate_def]
      exact InformationTheory.binKL2_strictMonoOn_right hε0 hε_lt
        ⟨hε1, h1_lt⟩ ⟨hε1.trans h12.le, hlam2_lt⟩ h12
    have hexp : -(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε <
        -(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε :=
      mul_lt_mul_of_neg_left hkl (neg_lt_zero.mpr hn0)
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp)
  rw [malfunctionKLApprox_def]
  refine mul_pos (zpow_pos (by norm_num) _) (Finset.sum_pos' ?_ ?_)
  · intro s hs
    exact mul_nonneg (Nat.cast_nonneg _) (hterm_pos s hs).le
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos sMax), ?_⟩
    simpa using hterm_pos 0 (Finset.mem_range.mpr (Nat.succ_pos sMax))

/-- Strict positivity of `malfunctionKLApprox` over the early-stopped range `sMax = t - κ`
when `1 ≤ κ ≤ t` and `t + 1 < n`. -/
theorem malfunctionKLApprox_pos_sub {n m t κ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε)
    (hεκ : ε ≤ ((κ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    (hκ1 : 1 ≤ κ) (hκt : κ ≤ t) (htn : t + 1 < n) :
    0 < malfunctionKLApprox n m t κ (t - κ) ε :=
  malfunctionKLApprox_pos hε0 hεκ (by omega) htn

/-- Antitonicity of `malfunctionKLApprox n m t κ sMax ε` with respect to `κ` when
`0 < ε ≤ (κ₁ + 1) / (2 * n)`, `κ₁ ≤ κ₂`, and `sMax + κ₂ + 1 < 2 * n`. -/
theorem malfunctionKLApprox_anti_kappa {n m t κ₁ κ₂ sMax : ℕ} {ε : ℝ}
    (hε0 : 0 < ε)
    (hεκ : ε ≤ ((κ₁ + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
    (hκ : κ₁ ≤ κ₂)
    (hsn : sMax + κ₂ + 1 < 2 * n) :
    malfunctionKLApprox n m t κ₂ sMax ε ≤ malfunctionKLApprox n m t κ₁ sMax ε := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn₁ : sMax + κ₁ + 1 < 2 * n := by omega
  rw [malfunctionKLApprox_def, malfunctionKLApprox_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_) (zpow_nonneg (by norm_num) _)
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  obtain ⟨hε1, h1_lt⟩ := malfunctionLambda1_bounds hεκ hs_le hsn₁
  obtain ⟨-, h2_lt⟩ := malfunctionLambda1_bounds (hεκ.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (by positivity))) hs_le hsn
  have hε_lt : ε < 1 := hε1.trans_lt h1_lt
  have h12 : malfunctionLambda1 n s κ₁ ≤ malfunctionLambda1 n s κ₂ := by
    rw [malfunctionLambda1_def, malfunctionLambda1_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have hkl : relEntropyRate (malfunctionLambda1 n s κ₁) ε ≤
      relEntropyRate (malfunctionLambda1 n s κ₂) ε := by
    rw [relEntropyRate_def, relEntropyRate_def]
    exact (InformationTheory.binKL2_strictMonoOn_right hε0 hε_lt).monotoneOn
      ⟨hε1, h1_lt⟩ ⟨hε1.trans h12, h2_lt⟩ h12
  have hexp : -(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ₂) ε ≤
      -(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ₁) ε :=
    mul_le_mul_of_nonpos_left hkl (neg_nonpos.mpr hn0.le)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private lemma rpow_half_natCast_eq_sqrt {A : ℝ} (hA : 0 ≤ A) (a : ℕ) :
    A ^ ((a : ℝ) / 2) = Real.sqrt (A ^ a) := by
  have hpow : 0 ≤ A ^ ((a : ℝ) / 2) := Real.rpow_nonneg hA _
  rw [← Real.sqrt_sq hpow, ← Real.rpow_natCast (A ^ ((a : ℝ) / 2)) 2,
    ← Real.rpow_mul hA, show ((a : ℝ) / 2) * ((2 : ℕ) : ℝ) = (a : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Radical-rational evaluation of `2 ^ (-n * relEntropyRate (malfunctionLambda1 n s κ) ε)`
for `0 < ε < 1` and `s + κ + 1 < 2 * n`. -/
theorem two_pow_neg_mul_relEntropyRate_lambda1_eq_sqrt {n s κ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hsn : s + κ + 1 < 2 * n) :
    (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) =
      Real.sqrt
        ((2 * (n : ℝ) * ε / ((s + κ + 1 : ℕ) : ℝ)) ^ (s + κ + 1) *
          (2 * (n : ℝ) * (1 - ε) / ((2 * n - s - κ - 1 : ℕ) : ℝ)) ^
            (2 * n - s - κ - 1)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < malfunctionLambda1 n s κ := by
    rw [malfunctionLambda1_def]
    positivity
  have hp1 : malfunctionLambda1 n s κ < 1 := by
    rw [malfunctionLambda1_def, div_lt_one (by positivity)]
    exact_mod_cast hsn
  rw [relEntropyRate_def, InformationTheory.two_pow_neg_mul_binKL2_eq hp0 hp1 hε0 hε1]
  let a : ℕ := s + κ + 1
  let b : ℕ := 2 * n - s - κ - 1
  have hab : a + b = 2 * n := by omega
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_cast : (b : ℝ) = 2 * (n : ℝ) - (a : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hab
    push_cast at h
    linarith
  have h1lam : 1 - malfunctionLambda1 n s κ = (b : ℝ) / (2 * (n : ℝ)) := by
    rw [malfunctionLambda1_def, hb_cast]
    field_simp [hn0.ne']
    ring
  have hbase1 : ε / malfunctionLambda1 n s κ = 2 * (n : ℝ) * ε / (a : ℝ) := by
    rw [malfunctionLambda1_def]
    field_simp [hn0.ne', ha0.ne']
    rfl
  have hbase2 : (1 - ε) / (1 - malfunctionLambda1 n s κ) = 2 * (n : ℝ) * (1 - ε) / (b : ℝ) := by
    rw [h1lam]
    field_simp [hn0.ne', hb0.ne']
  have hexp1 : (n : ℝ) * malfunctionLambda1 n s κ = (a : ℝ) / 2 := by
    rw [malfunctionLambda1_def]
    field_simp [hn0.ne']
    rfl
  have hexp2 : (n : ℝ) * (1 - malfunctionLambda1 n s κ) = (b : ℝ) / 2 := by
    rw [h1lam]
    field_simp [hn0.ne']
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  rw [hbase1, hbase2, hexp1, hexp2,
    rpow_half_natCast_eq_sqrt (by positivity) a,
    rpow_half_natCast_eq_sqrt (by positivity) b,
    ← Real.sqrt_mul (by positivity)]

/-- Exact rational-power evaluation of
`2 ^ (-n * relEntropyRate (malfunctionLambda2 n t) ε)` for `0 < ε < 1` and `t + 1 < n`. -/
theorem two_pow_neg_mul_relEntropyRate_lambda2_eq {n t : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (htn : t + 1 < n) :
    (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε) =
      ((n : ℝ) * ε / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) *
        ((n : ℝ) * (1 - ε) / ((n - t - 1 : ℕ) : ℝ)) ^ (n - t - 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < malfunctionLambda2 n t := by
    rw [malfunctionLambda2_def]
    positivity
  have hp1 : malfunctionLambda2 n t < 1 := by
    rw [malfunctionLambda2_def, div_lt_one hn0]
    exact Nat.cast_lt.mpr htn
  rw [relEntropyRate_def, InformationTheory.two_pow_neg_mul_binKL2_eq hp0 hp1 hε0 hε1]
  let c : ℕ := t + 1
  let d : ℕ := n - t - 1
  have hcd : c + d = n := by omega
  have hc0 : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_cast : (d : ℝ) = (n : ℝ) - (c : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hcd
    push_cast at h
    linarith
  have h1lam : 1 - malfunctionLambda2 n t = (d : ℝ) / (n : ℝ) := by
    rw [malfunctionLambda2_def, hd_cast]
    field_simp [hn0.ne']
    ring
  have hbase1 : ε / malfunctionLambda2 n t = (n : ℝ) * ε / (c : ℝ) := by
    rw [malfunctionLambda2_def]
    field_simp [hn0.ne', hc0.ne']
    rfl
  have hbase2 : (1 - ε) / (1 - malfunctionLambda2 n t) = (n : ℝ) * (1 - ε) / (d : ℝ) := by
    rw [h1lam]
    field_simp [hn0.ne', hd0.ne']
  have hexp1 : (n : ℝ) * malfunctionLambda2 n t = (c : ℝ) := by
    rw [malfunctionLambda2_def]
    field_simp [hn0.ne']
    rfl
  have hexp2 : (n : ℝ) * (1 - malfunctionLambda2 n t) = (d : ℝ) := by
    rw [h1lam]
    field_simp [hn0.ne']
  rw [hbase1, hbase2, hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast]

/-- Exact radical-rational evaluation of `malfunctionKLApprox` for `0 < ε < 1`,
`sMax + κ + 1 < 2 * n`, and `t + 1 < n`. -/
theorem malfunctionKLApprox_eq_rational_sqrt {n m t κ sMax : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n) :
    malfunctionKLApprox n m t κ sMax ε =
      (2 : ℝ) ^ (-(m * t : ℤ)) *
        ∑ s ∈ Finset.range (sMax + 1),
          (n.choose s : ℝ) *
            (Real.sqrt
              ((2 * (n : ℝ) * ε / ((s + κ + 1 : ℕ) : ℝ)) ^ (s + κ + 1) *
                (2 * (n : ℝ) * (1 - ε) / ((2 * n - s - κ - 1 : ℕ) : ℝ)) ^
                  (2 * n - s - κ - 1)) -
              ((n : ℝ) * ε / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) *
                ((n : ℝ) * (1 - ε) / ((n - t - 1 : ℕ) : ℝ)) ^ (n - t - 1)) := by
  rw [malfunctionKLApprox_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [two_pow_neg_mul_relEntropyRate_lambda1_eq_sqrt hε0 hε1 (by omega),
    two_pow_neg_mul_relEntropyRate_lambda2_eq hε0 hε1 htn]

end KLPositivityAndRadicalForm

/-! ### 2. Sharp Counterexamples and Active Parameter Witness -/

section CounterexamplesAndWitness

/-- Whenever `0 < n`, `sMax + κ + 1 < 2 * (t + 1)`, and `(t + 1) / n ≤ ε < 1`, every summand
of `malfunctionKLApprox` is strictly negative because `p ↦ relEntropyRate p ε` is strictly
antitone on `(0, ε]`. -/
theorem malfunctionKLApprox_neg_of_lambda2_le_eps {n m t κ sMax : ℕ} {ε : ℝ}
    (hn : 0 < n)
    (hst : sMax + κ + 1 < 2 * (t + 1))
    (hlam2 : ((t + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ε)
    (hε1 : ε < 1) :
    malfunctionKLApprox n m t κ sMax ε < 0 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hlam2
  have hlam2_le : malfunctionLambda2 n t ≤ ε := by
    rwa [malfunctionLambda2_def]
  have hterm_neg : ∀ s ∈ Finset.range (sMax + 1),
      (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε) -
        (2 : ℝ) ^ (-(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε) < 0 := by
    intro s hs
    have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1_pos : 0 < malfunctionLambda1 n s κ := by
      rw [malfunctionLambda1_def]
      positivity
    have h12 : malfunctionLambda1 n s κ < malfunctionLambda2 n t :=
      malfunctionLambda1_lt_lambda2 hn (by omega)
    have hkl : relEntropyRate (malfunctionLambda2 n t) ε <
        relEntropyRate (malfunctionLambda1 n s κ) ε := by
      rw [relEntropyRate_def, relEntropyRate_def]
      exact InformationTheory.binKL2_strictAntiOn_left hε0 hε1
        ⟨h1_pos, h12.le.trans hlam2_le⟩ ⟨h1_pos.trans h12, hlam2_le⟩ h12
    have hexp : -(n : ℝ) * relEntropyRate (malfunctionLambda1 n s κ) ε <
        -(n : ℝ) * relEntropyRate (malfunctionLambda2 n t) ε :=
      mul_lt_mul_of_neg_left hkl (neg_lt_zero.mpr hn0)
    exact sub_neg.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp)
  rw [malfunctionKLApprox_def, ← neg_pos, ← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_pos (zpow_pos (by norm_num) _) (Finset.sum_pos' ?_ ?_)
  · intro s hs
    rw [← mul_neg]
    exact mul_nonneg (Nat.cast_nonneg _) (neg_pos.mpr (hterm_neg s hs)).le
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos sMax), ?_⟩
    simpa using neg_pos.mpr (hterm_neg 0 (Finset.mem_range.mpr (Nat.succ_pos sMax)))

/-- Counterexample showing that for `(n, m, t, κ, sMax) = (16384, 14, 72, 6, 72)` and
crossover probability `ε = 5 / 10 ^ 3 = 1 / 200`, the relative-entropy approximation evaluates to
a strictly negative real number. -/
theorem malfunctionKLApprox_neg_counterexample :
    malfunctionKLApprox 16384 14 72 6 72 (5 / 10 ^ 3) < 0 :=
  malfunctionKLApprox_neg_of_lambda2_le_eps (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma relEntropyRate_lambda1_74_lt_lambda2 :
    relEntropyRate (malfunctionLambda1 16384 67 6) (25 / 10 ^ 4) <
      relEntropyRate (malfunctionLambda2 16384 72) (25 / 10 ^ 4) := by
  let ε : ℝ := 25 / 10 ^ 4
  let p₁ : ℝ := malfunctionLambda1 16384 67 6
  let p₂ : ℝ := malfunctionLambda2 16384 72
  have hp₁_val : p₁ = 74 / 32768 := by
    dsimp only [p₁]
    rw [malfunctionLambda1_def]
    norm_num
  have hp₂_val : p₂ = 73 / 16384 := by
    dsimp only [p₂]
    rw [malfunctionLambda2_def]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : InformationTheory.binaryKLDiv p₁ ε ≤ (p₁ - ε) ^ 2 / (ε * (1 - ε)) := by
    rw [InformationTheory.binaryKLDiv_def]
    have h1 : Real.log (p₁ / ε) ≤ p₁ / ε - 1 :=
      Real.log_le_sub_one_of_pos (by rw [hp₁_val]; norm_num)
    have h2 : Real.log ((1 - p₁) / (1 - ε)) ≤ (1 - p₁) / (1 - ε) - 1 :=
      Real.log_le_sub_one_of_pos (by rw [hp₁_val]; norm_num)
    have hp₁_nn : 0 ≤ p₁ := by rw [hp₁_val]; norm_num
    have h1p₁_nn : 0 ≤ 1 - p₁ := by rw [hp₁_val]; norm_num
    calc
      p₁ * Real.log (p₁ / ε) + (1 - p₁) * Real.log ((1 - p₁) / (1 - ε))
          ≤ p₁ * (p₁ / ε - 1) + (1 - p₁) * ((1 - p₁) / (1 - ε) - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hp₁_nn)
              (mul_le_mul_of_nonneg_left h2 h1p₁_nn)
      _ = (p₁ - ε) ^ 2 / (ε * (1 - ε)) := by
            have hε0 : ε ≠ 0 := by norm_num
            have h1ε0 : 1 - ε ≠ 0 := by norm_num
            field_simp [hε0, h1ε0]
            ring
  have hlog_x : (10 : ℝ) / 21 ≤ Real.log (p₂ / ε) := by
    have hsq : ((21 : ℝ) / 16) ^ 2 ≤ p₂ / ε := by
      rw [hp₂_val]
      norm_num
    have hinv : 1 - ((21 : ℝ) / 16)⁻¹ ≤ Real.log ((21 : ℝ) / 16) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have hle : Real.log (((21 : ℝ) / 16) ^ 2) ≤ Real.log (p₂ / ε) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at hle
    linarith
  have hlog_y : 1 - ((1 - p₂) / (1 - ε))⁻¹ ≤ Real.log ((1 - p₂) / (1 - ε)) :=
    Real.one_sub_inv_le_log_of_pos (by rw [hp₂_val]; norm_num)
  have hlower :
      p₂ * ((10 : ℝ) / 21) + (1 - p₂) * (1 - ((1 - p₂) / (1 - ε))⁻¹) ≤
        InformationTheory.binaryKLDiv p₂ ε := by
    rw [InformationTheory.binaryKLDiv_def]
    have hp₂_nn : 0 ≤ p₂ := by rw [hp₂_val]; norm_num
    have h1p₂_nn : 0 ≤ 1 - p₂ := by rw [hp₂_val]; norm_num
    exact add_le_add (mul_le_mul_of_nonneg_left hlog_x hp₂_nn)
      (mul_le_mul_of_nonneg_left hlog_y h1p₂_nn)
  have hgap : (p₁ - ε) ^ 2 / (ε * (1 - ε)) <
      p₂ * ((10 : ℝ) / 21) + (1 - p₂) * (1 - ((1 - p₂) / (1 - ε))⁻¹) := by
    rw [hp₁_val, hp₂_val]
    norm_num
  rw [relEntropyRate_def, relEntropyRate_def,
     InformationTheory.binKL2_def, InformationTheory.binKL2_def]
  exact div_lt_div_of_pos_right (hupper.trans_lt (hgap.trans_le hlower)) hlog2

/-- Counterexample showing a strict discrepancy between the `sMax = t - κ = 66` sum and the
`sMax = t = 72` sum at `(n, m, t, κ) = (16384, 14, 72, 6)` and `ε = 25 / 10 ^ 4`. -/
theorem malfunctionKLApprox_sum_limit_ne :
    malfunctionKLApprox 16384 14 72 6 66 (25 / 10 ^ 4) <
      malfunctionKLApprox 16384 14 72 6 72 (25 / 10 ^ 4) := by
  set ε : ℝ := 25 / 10 ^ 4
  let term : ℕ → ℝ := fun s ↦
    (16384 : ℕ).choose s *
      ((2 : ℝ) ^ (-(16384 : ℝ) * relEntropyRate (malfunctionLambda1 16384 s 6) ε) -
        (2 : ℝ) ^ (-(16384 : ℝ) * relEntropyRate (malfunctionLambda2 16384 72) ε))
  have hterm_pos : ∀ s ∈ Finset.Ico 67 73, 0 < term s := by
    intro s hs
    obtain ⟨hs67, hs73⟩ := Finset.mem_Ico.mp hs
    have h1_pos : 0 < malfunctionLambda1 16384 67 6 := by
      rw [malfunctionLambda1_def]
      norm_num
    have hs_le_ε : malfunctionLambda1 16384 s 6 ≤ ε := by
      rw [malfunctionLambda1_def]
      have hcast : ((s + 6 + 1 : ℕ) : ℝ) ≤ 79 := by exact_mod_cast (by omega : s + 6 + 1 ≤ 79)
      have hε_eq : ε = 25 / 10000 := by dsimp [ε]; norm_num
      linarith
    have h67_le_s : malfunctionLambda1 16384 67 6 ≤ malfunctionLambda1 16384 s 6 := by
      rw [malfunctionLambda1_def, malfunctionLambda1_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)
    have hkl_anti : relEntropyRate (malfunctionLambda1 16384 s 6) ε ≤
        relEntropyRate (malfunctionLambda1 16384 67 6) ε := by
      rw [relEntropyRate_def, relEntropyRate_def]
      exact (InformationTheory.binKL2_strictAntiOn_left (by norm_num) (by norm_num)).antitoneOn
        ⟨h1_pos, h67_le_s.trans hs_le_ε⟩ ⟨h1_pos.trans_le h67_le_s, hs_le_ε⟩ h67_le_s
    have hkl_lt : relEntropyRate (malfunctionLambda1 16384 s 6) ε <
        relEntropyRate (malfunctionLambda2 16384 72) ε :=
      hkl_anti.trans_lt relEntropyRate_lambda1_74_lt_lambda2
    have hexp : -(16384 : ℝ) * relEntropyRate (malfunctionLambda2 16384 72) ε <
        -(16384 : ℝ) * relEntropyRate (malfunctionLambda1 16384 s 6) ε := by
      linarith
    have hdiff : 0 < (2 : ℝ) ^ (-(16384 : ℝ) * relEntropyRate (malfunctionLambda1 16384 s 6) ε) -
        (2 : ℝ) ^ (-(16384 : ℝ) * relEntropyRate (malfunctionLambda2 16384 72) ε) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp)
    have hch : (0 : ℝ) < ((16384 : ℕ).choose s : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact mul_pos hch hdiff
  have hsplit :
      (∑ s ∈ Finset.range (72 + 1), term s) =
        (∑ s ∈ Finset.range (66 + 1), term s) + ∑ s ∈ Finset.Ico 67 73, term s := by
    rw [← Finset.sum_range_add_sum_Ico term (by omega : 66 + 1 ≤ 72 + 1)]
  have htail_pos : 0 < ∑ s ∈ Finset.Ico 67 73, term s :=
    Finset.sum_pos hterm_pos ⟨67, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  rw [malfunctionKLApprox_def, malfunctionKLApprox_def]
  change (2 : ℝ) ^ (-(14 * 72 : ℤ)) * ∑ s ∈ Finset.range (66 + 1), term s <
    (2 : ℝ) ^ (-(14 * 72 : ℤ)) * ∑ s ∈ Finset.range (72 + 1), term s
  rw [hsplit]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ htail_pos) (zpow_pos (by norm_num) _)

/-- Active `[Nontrivial]` parameter witness certifying that the joint hypotheses of
`malfunctionKLApprox_pos`, `malfunctionKLApprox_anti_kappa`,
`malfunctionBinomialApprox_posSum_le_klApprox`, and `malfunctionKLApprox_eq_rational_sqrt` are
inhabited at `(n, m, t, κ₁, κ₂, sMax) = (1024, 10, 17, 4, 6, 11)` and `ε = 1 / 10 ^ 3`. -/
theorem exists_bch_kl_parameter_witness :
    let ε : ℝ := 1 / 10 ^ 3
    0 < ε ∧
      ε ≤ ((4 + 1 : ℕ) : ℝ) / (2 * (1024 : ℝ)) ∧
      11 + 6 + 1 < 2 * (17 + 1) ∧
      17 + 1 < 1024 ∧
      0 < malfunctionKLApprox 1024 10 17 6 11 ε ∧
      malfunctionKLApprox 1024 10 17 6 11 ε ≤ malfunctionKLApprox 1024 10 17 4 11 ε := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact malfunctionKLApprox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact malfunctionKLApprox_anti_kappa (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CounterexamplesAndWitness

end Papers.arxiv_2306_08533

end
