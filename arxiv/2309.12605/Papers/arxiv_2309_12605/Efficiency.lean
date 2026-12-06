module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Jie Liu, Yong Xu, James C. N. Yang,
   Wen-Bin Yu, Lian-Hua Chi, "Privacy-Preserving Quantum Two-Party Geometric Intersection",
   arXiv:2309.12605v1, https://arxiv.org/abs/2309.12605, DOI:
   https://doi.org/10.32604/cmc.2019.03551. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Cost and Asymptotic Efficiency Analysis (`arXiv:2309.12605v1`)

This module formalizes Section 3.3 and Table 1 of Wen-Jie Liu, Yong Xu, James C. N. Yang,
Wen-Bin Yu, and Lian-Hua Chi, *Privacy-Preserving Quantum Two-Party Geometric Intersection*
(`arXiv:2309.12605v1`, `paper.md:226-242`).

## Main definitions

* `atallahDuCost`: `4 * M ^ 2 * R` classical bits (`paper.md:228, 237`).
* `qinEtAlCost`: `2 * (M ^ 2 + N ^ 2) * R` classical bits (`paper.md:228, 238`).
* `pqgiStep1Qubits`, `pqgiStep2Qubits`, `pqgiTotalQubits`: exact qubit counts `m + r`,
  `m + n + 2r`, and their sum `2m + n + 3r` (`paper.md:230`).
* `paperClaimedTotalQubits`: the paper's printed formula `2m + n + 4r` (`paper.md:230, 239`).

## Main results

* `pqgiTotalQubits_eq`: `(m + r) + (m + n + 2r) = 2m + n + 3r`.
* `pqgiTotalQubits_lt_paperClaimed`: refutes the printed coefficient `4` in Table 1 and
  `paper.md:230` whenever `R > 1`.
* `pqgiTotalQubits_le_logb`, `pqgiTotalQubits_isBigO_log`: logarithmic bound `O(log(M N R))`.
* `atallahDuCost_isBigO`, `qinEtAlCost_isBigO`: classical comparison complexities from Table 1.
* `pqgiTotalQubits_isLittleO_qinEtAl`: exponential asymptotic improvement `o((M² + N²) R)`.
-/

public section

namespace Papers.arxiv_2309_12605

open Asymptotics Filter

/-! ### Communication Cost Definitions (Section 3.3 and Table 1) -/

/-- Classical bit communication cost `4 M² R` of Atallah–Du (2001) (`paper.md:228, 237`). -/
def atallahDuCost (M R : ℕ) : ℕ :=
  4 * M ^ 2 * R

/-- Classical bit communication cost `2 (M² + N²) R` of Qin et al. (2014) (`paper.md:228, 238`). -/
def qinEtAlCost (M N R : ℕ) : ℕ :=
  2 * (M ^ 2 + N ^ 2) * R

/-- Number of qubits transmitted by Alice in Step 1: `m + r = ⌈log₂ M⌉ + ⌈log₂ R⌉`
(`paper.md:230`). -/
def pqgiStep1Qubits (M R : ℕ) : ℕ :=
  Nat.clog 2 M + Nat.clog 2 R

/-- Number of qubits transmitted by Bob in Step 2: `m + n + 2r = ⌈log₂ M⌉ + ⌈log₂ N⌉ + 2⌈log₂ R⌉`
(`paper.md:230`). -/
def pqgiStep2Qubits (M N R : ℕ) : ℕ :=
  Nat.clog 2 M + Nat.clog 2 N + 2 * Nat.clog 2 R

/-- Total number of qubits transmitted in the PQGI protocol: Step 1 plus Step 2 (`paper.md:230`). -/
def pqgiTotalQubits (M N R : ℕ) : ℕ :=
  pqgiStep1Qubits M R + pqgiStep2Qubits M N R

/-- The printed formula `2⌈log₂ M⌉ + ⌈log₂ N⌉ + 4⌈log₂ R⌉` from Section 3.3 and Table 1
(`paper.md:230, 239`). -/
def paperClaimedTotalQubits (M N R : ℕ) : ℕ :=
  2 * Nat.clog 2 M + Nat.clog 2 N + 4 * Nat.clog 2 R

/-! ### Exact Qubit Count and Formalization Note Counterexample -/

/-- **Exact PQGI qubit count (`paper.md:230`)**: adding `(m + r)` from Step 1 and `(m + n + 2r)`
from Step 2 gives `2⌈log₂ M⌉ + ⌈log₂ N⌉ + 3⌈log₂ R⌉`. -/
theorem pqgiTotalQubits_eq (M N R : ℕ) :
    pqgiTotalQubits M N R = 2 * Nat.clog 2 M + Nat.clog 2 N + 3 * Nat.clog 2 R := by
  unfold pqgiTotalQubits pqgiStep1Qubits pqgiStep2Qubits
  omega

/-- Exact discrepancy between the true qubit sum and the printed Table 1 formula: they differ by
`⌈log₂ R⌉`. -/
theorem pqgiTotalQubits_add_clog_eq_paperClaimed (M N R : ℕ) :
    pqgiTotalQubits M N R + Nat.clog 2 R = paperClaimedTotalQubits M N R := by
  rw [pqgiTotalQubits_eq, paperClaimedTotalQubits]
  omega

/-- **Formalization note disproof of Table 1 / `paper.md:230` arithmetic**: for every `R > 1`,
`pqgiTotalQubits M N R < paperClaimedTotalQubits M N R` (the `⌈log₂ R⌉` coefficient is `3`, not
`4`). -/
theorem pqgiTotalQubits_lt_paperClaimed (M N : ℕ) {R : ℕ} (hR : 1 < R) :
    pqgiTotalQubits M N R < paperClaimedTotalQubits M N R := by
  have hr : 0 < Nat.clog 2 R := Nat.clog_pos (by norm_num) hR
  have hsum := pqgiTotalQubits_add_clog_eq_paperClaimed M N R
  omega

/-- Concrete Section 3.1 witness (`M = 4, N = 4, R = 16`): `pqgiTotalQubits 4 4 16 = 18`,
whereas `paperClaimedTotalQubits 4 4 16 = 22`. -/
theorem example_pqgiTotalQubits_ne_claimed :
    pqgiTotalQubits 4 4 16 = 18 ∧
      paperClaimedTotalQubits 4 4 16 = 22 ∧
      pqgiTotalQubits 4 4 16 ≠ paperClaimedTotalQubits 4 4 16 := by
  decide

/-! ### Non-Asymptotic and Asymptotic Bounds (`O(log(M N R))` vs Classical Protocols) -/

/-- Upper bound `⌈log₂ k⌉ ≤ log₂ k + 1` for every `k ≥ 1`. -/
theorem clog_two_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 k + 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    simp
  · have hgt : 1 < k := by omega
    have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hgt
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hle
      push Not at hle
      have hclog : Nat.clog 2 k ≤ Nat.clog 2 k - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hlt
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 k - 1)) < Real.logb 2 k :=
      Real.logb_lt_logb (by norm_num) (by positivity) hlt_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one] at hlog
    linarith

/-- Explicit non-asymptotic logarithmic bound: for `M, N, R ≥ 1`,
`pqgiTotalQubits M N R ≤ 3 log₂(M N R) + 6`. -/
theorem pqgiTotalQubits_le_logb {M N R : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hR : 1 ≤ R) :
    (pqgiTotalQubits M N R : ℝ) ≤ 3 * Real.logb 2 ((M : ℝ) * N * R) + 6 := by
  rw [pqgiTotalQubits_eq]
  push_cast
  have h1 := clog_two_le_logb_add_one hM
  have h2 := clog_two_le_logb_add_one hN
  have h3 := clog_two_le_logb_add_one hR
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMN0 : (M : ℝ) * N ≠ 0 := mul_ne_zero hM0 hN0
  have hlog : Real.logb 2 ((M : ℝ) * N * R) =
      Real.logb 2 M + Real.logb 2 N + Real.logb 2 R := by
    rw [Real.logb_mul hMN0 hR0, Real.logb_mul hM0 hN0]
  have hMnn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  have hNnn : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  linarith

/-- **Table 1 asymptotic complexity of Atallah–Du (`paper.md:228, 237`)**:
`4 M² R = O(M² R)`. -/
theorem atallahDuCost_isBigO :
    (fun p : ℕ × ℕ => (atallahDuCost p.1 p.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 * p.2) := by
  refine IsBigO.of_bound 4 ?_
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [atallahDuCost, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

/-- **Table 1 asymptotic complexity of Qin et al. (`paper.md:228, 238`)**:
`2 (M² + N²) R = O((M² + N²) R)`. -/
theorem qinEtAlCost_isBigO :
    (fun p : ℕ × ℕ × ℕ => (qinEtAlCost p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ => ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2) * p.2.2) := by
  refine IsBigO.of_bound 2 ?_
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [qinEtAlCost, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

/-- **Table 1 asymptotic complexity of the PQGI protocol (`paper.md:230, 239`)**:
`pqgiTotalQubits M N R = O(log(M N R))` as `M, N, R → ∞`. -/
theorem pqgiTotalQubits_isBigO_log :
    (fun p : ℕ × ℕ × ℕ => (pqgiTotalQubits p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ => Real.log ((p.1 : ℝ) * p.2.1 * p.2.2)) := by
  refine IsBigO.of_bound (9 / Real.log 2) ?_
  rw [Filter.eventually_atTop]
  refine ⟨(2, 2, 2), fun ⟨M, N, R⟩ h => ?_⟩
  rcases h with ⟨hM, hN, hR⟩
  dsimp only at hM hN hR
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : (2 : ℝ) ≤ (M : ℝ) * N * R := by
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
    have hMN : (4 : ℝ) ≤ (M : ℝ) * N := by nlinarith
    nlinarith
  have hlogb_ge_one : 1 ≤ Real.logb 2 ((M : ℝ) * N * R) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hprod
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) * N * R) :=
    Real.log_nonneg (by linarith)
  have hub := pqgiTotalQubits_le_logb hM1 hN1 hR1
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hlog_nn]
  have h9 : (pqgiTotalQubits M N R : ℝ) ≤ 9 * Real.logb 2 ((M : ℝ) * N * R) := by linarith
  simpa [Real.logb, div_mul_eq_mul_div, mul_div_assoc] using h9

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hsqrt
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

private theorem two_sqrt_le_mul {x y K : ℝ} (hK : 0 < K) (hx : 0 ≤ x)
    (hsqrt : K < Real.sqrt x) (hxy : x ≤ y) :
    2 * Real.sqrt x ≤ (2 / K) * y := by
  have hsq : K * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hsqrt.le (Real.sqrt_nonneg _)
  have h1 : K * Real.sqrt x ≤ y := by
    nlinarith [Real.sq_sqrt hx]
  have h2 : Real.sqrt x ≤ y / K := (le_div_iff₀ hK).mpr (by linarith)
  linarith [show (2 / K) * y = 2 * (y / K) by ring]

/-- **Asymptotic communication advantage over Qin et al. (`paper.md:230-241`)**:
the PQGI qubit communication complexity is strictly smaller asymptotically than the classical
`2 (M² + N²) R` cost: `pqgiTotalQubits M N R = o(qinEtAlCost M N R)` as `M, N, R → ∞`. -/
theorem pqgiTotalQubits_isLittleO_qinEtAl :
    (fun p : ℕ × ℕ × ℕ => (pqgiTotalQubits p.1 p.2.1 p.2.2 : ℝ)) =o[atTop]
      (fun p : ℕ × ℕ × ℕ => (qinEtAlCost p.1 p.2.1 p.2.2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 27 / (c * Real.log 2)
  have hK : 0 < K := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (K ^ 2))
  refine ⟨(B, B, B), fun ⟨M, N, R⟩ h => ?_⟩
  rcases h with ⟨hMB, hNB, hRB⟩
  dsimp only at hMB hNB hRB
  have hB2 : (2 : ℝ) < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hBK2 : K ^ 2 < B := lt_of_le_of_lt (le_max_right _ _) hB
  have hM2 : (2 : ℝ) ≤ M := by linarith [show (B : ℝ) ≤ M by exact_mod_cast hMB]
  have hN2 : (2 : ℝ) ≤ N := by linarith [show (B : ℝ) ≤ N by exact_mod_cast hNB]
  have hR2 : (2 : ℝ) ≤ R := by linarith [show (B : ℝ) ≤ R by exact_mod_cast hRB]
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hsqrtM : K < Real.sqrt M :=
    (Real.lt_sqrt hK.le).mpr (lt_of_lt_of_le hBK2 (by exact_mod_cast hMB))
  have hsqrtN : K < Real.sqrt N :=
    (Real.lt_sqrt hK.le).mpr (lt_of_lt_of_le hBK2 (by exact_mod_cast hNB))
  have hsqrtR : K < Real.sqrt R :=
    (Real.lt_sqrt hK.le).mpr (lt_of_lt_of_le hBK2 (by exact_mod_cast hRB))
  have hprod : (2 : ℝ) ≤ (M : ℝ) * N * R := by
    have hMN : (4 : ℝ) ≤ (M : ℝ) * N := by nlinarith
    nlinarith
  have hlogb_ge_one : 1 ≤ Real.logb 2 ((M : ℝ) * N * R) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hprod
  have h9 : (pqgiTotalQubits M N R : ℝ) ≤ 9 / Real.log 2 * Real.log ((M : ℝ) * N * R) := by
    have hub := pqgiTotalQubits_le_logb hM1 hN1 hR1
    have h9' : (pqgiTotalQubits M N R : ℝ) ≤ 9 * Real.logb 2 ((M : ℝ) * N * R) := by linarith
    simpa [Real.logb, div_mul_eq_mul_div, mul_div_assoc] using h9'
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hlog_sum :
      Real.log ((M : ℝ) * N * R) ≤ 2 * Real.sqrt M + 2 * Real.sqrt N + 2 * Real.sqrt R := by
    rw [Real.log_mul (mul_ne_zero hMpos.ne' hNpos.ne') hRpos.ne',
      Real.log_mul hMpos.ne' hNpos.ne']
    linarith [log_le_two_sqrt hMpos, log_le_two_sqrt hNpos, log_le_two_sqrt hRpos]
  have hcost : (qinEtAlCost M N R : ℝ) = 2 * ((M : ℝ) ^ 2 + (N : ℝ) ^ 2) * R := by
    simp [qinEtAlCost]
  have hMsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hM_bound : 2 * Real.sqrt M ≤ (2 / K) * ((M : ℝ) ^ 2 * R) :=
    two_sqrt_le_mul hK hMpos.le hsqrtM (by nlinarith)
  have hN_bound : 2 * Real.sqrt N ≤ (2 / K) * ((N : ℝ) ^ 2 * R) :=
    two_sqrt_le_mul hK hNpos.le hsqrtN (by nlinarith)
  have hR_bound : 2 * Real.sqrt R ≤ (2 / K) * ((M : ℝ) ^ 2 * R) :=
    two_sqrt_le_mul hK hRpos.le hsqrtR (by nlinarith)
  have hsum_bound :
      2 * Real.sqrt M + 2 * Real.sqrt N + 2 * Real.sqrt R ≤
        (3 / K) * (2 * ((M : ℝ) ^ 2 + (N : ℝ) ^ 2) * R) := by
    have hpos_M : 0 ≤ (2 / K) * ((M : ℝ) ^ 2 * R) := by positivity
    have hpos_N : 0 ≤ (2 / K) * ((N : ℝ) ^ 2 * R) := by positivity
    have halg :
        (3 / K) * (2 * ((M : ℝ) ^ 2 + (N : ℝ) ^ 2) * R) =
          3 * ((2 / K) * ((M : ℝ) ^ 2 * R)) + 3 * ((2 / K) * ((N : ℝ) ^ 2 * R)) := by ring
    linarith
  have hcoeff : (9 / Real.log 2) * (3 / K) = c := by
    dsimp only [K]
    field_simp [hc.ne', hlog2.ne']
    ring
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hcost]
  calc
    (pqgiTotalQubits M N R : ℝ) ≤ 9 / Real.log 2 * Real.log ((M : ℝ) * N * R) := h9
    _ ≤ 9 / Real.log 2 * (2 * Real.sqrt M + 2 * Real.sqrt N + 2 * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hlog_sum (by positivity)
    _ ≤ 9 / Real.log 2 * ((3 / K) * (2 * ((M : ℝ) ^ 2 + (N : ℝ) ^ 2) * R)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = c * (2 * ((M : ℝ) ^ 2 + (N : ℝ) ^ 2) * R) := by
        rw [← mul_assoc, hcoeff]

end Papers.arxiv_2309_12605
